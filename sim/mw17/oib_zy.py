"""Owner-installer-blocks observation on frozen 505 CUT words and histories.

Unique core events, event/target observations and static W/a links are different
units. D always means original stored cert.D = FULL E[k+1:] + [z], including
its terminal attempted tile. Physical attachment is solely core.replay_literal.
"""
import argparse
from collections import Counter, defaultdict
import gzip
import hashlib
import json
from pathlib import Path
import sys

if __package__ in (None,''):
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]));__package__='sim.mw17'
from . import k_edge_fates_zx as F, cut_population_zw as Z, win_seed_zv as W
from ..core import canonicalized,replay_literal
from ..results import snapshot


def physical_word(S,word):
    return [(p,W.full(S,t)) for p,t in W.hosts._word(word)]


def member_metadata(S,H,full,cs,ranks):
    result={}
    for n,c in full.items():
        D=physical_word(S,c['D']);E=physical_word(S,c['E']);terminal=physical_word(S,[c['z']])
        result[str(n)]=dict(member=n,leaf=c['leaf'],i=c['i'],j=c['j'],k=c['k'],c=cs[n],
            printed_rank=ranks[n],D=D,D_sha256=Z.digest(D),
            D_literal_definition_matches=D==E[c['k']+1:]+terminal,
            D_definition='original FULL E[k+1:] followed by terminal attempted tile z',
            native_prefix_through_k_matches=physical_word(S,H[n][:c['k']+1])==E[:c['k']+1])
    return result


def owner_index(S,H,cut,cs,ks):
    """Index all potential owner/target pairs; no kW filter and no first-only witness."""
    requests=defaultdict(list);owners=defaultdict(list);native=[dict(P) for P in H]
    for p,c in cut.items():
        for b,(site,t) in enumerate(W.hosts._word(c['E'])):
            if ks[p]<b<=cs[p]:requests[site].append((p,b,W.full(S,t)))
        for a,(site,t) in enumerate(W.hosts._word(c['E'])):
            owners[site,W.full(S,t)].append((p,a))
    index={}
    for key,links in owners.items():
        site,owner=key;targets=[]
        for p,b,request in requests.get(site,[]):
            if owner==request:continue
            if site in native[p] and W.full(S,native[p][site])!=owner:continue
            static=[(w,a) for w,a in links if w!=p]
            targets.append(dict(P=p,b=b,owner_vs_native='OFF_P' if site not in native[p] else 'NATIVE',static=static))
        if targets:index[key]=targets
    return index


def snapshot_state(alpha,births):
    return dict(assembly=[[p,t] for p,t in alpha.items()],births=[[p,b] for p,b in births.items()])


def core_step(S,ps,H,cut,alpha,births,z,stage):
    before=F.conflicts(S,alpha,H[z],births)
    if before:return alpha,births,dict(member=z,action='SKIPPED',blockers=before),[]
    replay=replay_literal(ps,W.hosts._word(cut[z]['E']),initial=alpha)
    if replay['stop'] and replay['stop']['action']!='WRONG_OWNER':raise ValueError('INVALID_CORE_REPLAY')
    after=dict(births)
    for ev in replay['events']:
        if ev['action']=='GROW':
            after[tuple(ev['position'])]=dict(kind='REPLAY',stage=stage,member=z,
                leaf=cut[z]['leaf'],own_index=ev['index'],type=ev['requested_type'],
                birth_ordinal=len(after)-len(ps.seed))
    step=dict(member=z,action='REPLAY',reached=len(replay['retained_word'])-1,stop=replay['stop'],
        fresh_births=sum(e['action']=='GROW' for e in replay['events']))
    return replay['assembly'],after,step,[e for e in replay['events'] if e['action'] in ('GROW','AGREE')]


def observe(S,H,full,cut,cs,ranks,routes,*,expected_graph=None):
    ps=canonicalized(S.physical_system);ks=[full[n]['k'] for n in range(len(H))]
    metadata=member_metadata(S,H,full,cs,ranks);index=owner_index(S,H,cut,cs,ks)
    E={n:W.hosts._word(c['E']) for n,c in full.items()};EP={n:physical_word(S,c['E']) for n,c in full.items()}
    records=[];contexts={};relations={};geometries={};histories=[];anomalies=[];failure_contexts=set()
    for n,m in metadata.items():
        if not m['D_literal_definition_matches']:anomalies.append(dict(kind='ORIGINAL_D_DEFINITION_MISMATCH',member=int(n)))
        if not m['native_prefix_through_k_matches']:anomalies.append(dict(kind='ORIGINAL_NATIVE_PREFIX_MISMATCH',member=int(n)))
    sets={'kW_ge_kP':set(),'kW_lt_kP':set()};counts=Counter()
    for targets in index.values():
        for target in targets:
            for w,a in target['static']:
                p=target['P'];key='kW_ge_kP' if ks[w]>=ks[p] else 'kW_lt_kP'
                sets[key].add((w,p));counts[key]+=1
    coverage_audit={key:dict(ordered_edges=len(sets[key]),position_witnesses=counts[key]) for key in sets}
    if expected_graph is not None:
        for key in sets:
            saved=expected_graph[key]
            match=sets[key]==set(map(tuple,saved['edges'])) and counts[key]==saved['position_witnesses']
            coverage_audit[key].update(status='MATCH' if match else 'MISMATCH',expected_ordered_edges=saved['ordered_edges'],expected_position_witnesses=saved['position_witnesses'])
            if not match:anomalies.append(dict(kind='505_STATIC_OWNER_COVERAGE_MISMATCH',partition=key))
    D={n:physical_word(S,c['D']) for n,c in full.items()};contact_cache={}
    def static_relation(z,ap,w,a):
        key=f'{z}:{ap}|{w}:{a}'
        if key not in relations:
            cm=lambda n:(full[n]['i'],full[n]['j'],full[n]['leaf'],full[n]['k'])
            relations[key]=dict(Z=z,a_prime=ap,W=w,a=a,
                endpoint_full_equal=EP[z][ap]==EP[w][a],same_literal_index=ap==a,
                E_Z_prefix_equals_E_W_prefix=ap==a and EP[z][:ap+1]==EP[w][:a+1],
                same_selected_pair=(full[z]['i'],full[z]['j'])==(full[w]['i'],full[w]['j']),
                same_leaf=full[z]['leaf']==full[w]['leaf'],same_k=ks[z]==ks[w],
                same_original_D=D[z]==D[w],same_call_pair_leaf_k_D=cm(z)==cm(w) and D[z]==D[w],
                kZ_vs_kW=F.relation(ks[z],ks[w]))
        return key
    def geom(z,p):
        key=f'{z}->{p}'
        if key not in geometries:
            g=F.geometry(S,H,ks,ranks,z,p,0,0,H[p][0][0])
            for field in ('owner_region','b_vs_kP','owner_vs_native'):g.pop(field)
            geometries[key]=g
        return key
    def decorated_blockers(p,z,ap,b,alpha,births,stage):
        blockers=F.conflicts(S,alpha,H[p],births)
        if (p,b) not in contact_cache:
            native_sites={pos:n for n,(pos,t) in enumerate(H[p])}
            def anchor(j):
                pos,t=E[p][j];n=native_sites.get(pos)
                return dict(E_P_index=j,position=pos,P_native_index=n,
                    same_full_type=n is not None and W.full(S,H[p][n][1])==W.full(S,t))
            neighbourhood=[anchor(j) for j in (b-1,b,b+1) if 0<=j<len(E[p])]
            left=next((j for j in range(b,-1,-1) if E[p][j][0] in native_sites),None)
            right=next((j for j in range(b,len(E[p])) if E[p][j][0] in native_sites),None)
            bracket=dict(at_or_before_b=None if left is None else anchor(left),at_or_after_b=None if right is None else anchor(right))
            contact_cache[p,b]=(neighbourhood,bracket)
        neighbourhood,bracket=contact_cache[p,b]
        for blocker in blockers:
            pos=tuple(blocker['position']);birth=blocker['birth'];born=birth.get('member')==z
            zi=next((n for n,(q,t) in enumerate(E[z]) if q==pos and W.full(S,t)==W.full(S,blocker['owner_type'])),None)
            blocker.update(born_by_Z=born,born_by_Z_member=born,born_in_this_Z_replay=born and birth.get('stage')==stage,Z_birth_index=birth.get('own_index') if born else None,
                born_at_cZ=born and birth.get('own_index')==cs[z],
                Z_birth_index_vs_owner_event=None if not born else F.relation(birth['own_index'],ap),
                Z_word_index_if_same_full_tile=zi,
                Z_word_index_vs_owner_event=None if zi is None else F.relation(zi,ap),
                native_index_vs_b_numeric=F.relation(blocker['native_index'],b),
                native_index_vs_b_neighbourhood=[dict(anchor=a,relation=None if a['P_native_index'] is None else F.relation(blocker['native_index'],a['P_native_index'])) for a in neighbourhood],
                native_index_vs_contact_bracket={name:None if a is None else F.relation(blocker['native_index'],a['P_native_index']) for name,a in bracket.items()})
        return blockers,neighbourhood,bracket
    def observe_events(hid,mode,stage,z,before_alpha,before_births,alpha,births,step,events,processed,event_lookup,*,birth_history_id=None,capture_empty=False):
        context_id=f'{hid}:{stage}'
        birth_history_id=hid if birth_history_id is None else birth_history_id
        stage_records=[]
        for event in events:
            site=tuple(event['position']);ap=event['index'];owner=W.full(S,event['requested_type'])
            targets=index.get((site,owner),[])
            core_id=f'{hid}:{stage}:{z}:{ap}:{event["action"]}'
            for target in targets:
                p,b=target['P'],target['b'];event_target_id=f'{core_id}:P{p}:b{b}'
                before=F.conflicts(S,before_alpha,H[p],before_births)
                after,neighbourhood,bracket=decorated_blockers(p,z,ap,b,alpha,births,stage)
                for blocker in before+after:blocker['birth_history_id']=birth_history_id
                links=[dict(W=w,a=a,relation_id=static_relation(z,ap,w,a),kW_vs_kP=F.relation(ks[w],ks[p])) for w,a in target['static']]
                owner_birth=births[site];row=dict(history_id=hid,mode=mode,stage=stage,Z=z,a_prime=ap,
                    action=event['action'],core_event_id=core_id,event_target_id=event_target_id,P=p,b=b,
                    x_position=site,x_type=event['requested_type'],x_fulltype=owner,requested_fulltype=W.full(S,E[p][b][1]),
                    owner_vs_native=target['owner_vs_native'],owner_birth=owner_birth,owner_birth_history_id=birth_history_id,
                    context_id=context_id,static_links=links,geometry_Z_P_id=geom(z,p),
                    kZ=ks[z],kP=ks[p],kZ_vs_kP=F.relation(ks[z],ks[p]),
                    Z_event_region='NATIVE_PREFIX' if ap<=ks[z] else 'D_REGION_OF_E',
                    Z_is_P=False if z!=p else True,P_processed_before_Z=p in processed,
                    P_compatible_before_Z=not before,before_blockers=before,after_blockers=after,
                    first_after_blocker=after[0] if after else None,b_neighbourhood=neighbourhood,native_contact_bracket=bracket,
                    OIB_holds=bool(after),newly_blocked=not before and bool(after),
                    actual_birth_index_equals_event_index=owner_birth.get('own_index')==ap,
                    agreement_is_birth=False if event['action']=='AGREE' else True)
                if not any(link['W']==z and link['a']==ap for link in links):
                    anomalies.append(dict(kind='MISSING_Z_STATIC_LINK',event_target_id=event_target_id))
                if owner_birth.get('kind')=='SEED':anomalies.append(dict(kind='SEED_POTENTIAL_OWNER',event_target_id=event_target_id))
                if row['newly_blocked'] and any(not (bl['born_by_Z'] and bl['birth'].get('stage')==stage) for bl in after):
                    anomalies.append(dict(kind='NEW_BLOCKER_NOT_GROW_BORN_Z',event_target_id=event_target_id))
                stage_records.append(row);event_lookup[stage,z,ap,event['action'],p,b]=event_target_id
                if mode=='K-ORDER' and not after:failure_contexts.add(context_id)
        if stage_records or capture_empty:
            contexts[context_id]=dict(history_id=hid,mode=mode,stage=stage,Z=z,
                before=snapshot_state(before_alpha,before_births),after=snapshot_state(alpha,births),step=step)
            records.extend(stage_records)
        return stage_records
    for route in routes:
        hid=route['id'];mode=route['mode'];alpha=dict(ps.seed)
        births={p:dict(kind='SEED',type=t) for p,t in alpha.items()};logs=[];event_lookup={};processed=set()
        history_event_start=len(records)
        for stage,z in enumerate(route['order']):
            before_alpha=alpha;before_births=births
            alpha,births,step,events=core_step(S,ps,H,cut,alpha,births,z,stage);logs.append(step)
            if mode=='LOSING' and step['action']=='SKIPPED':raise ValueError('SAVED_LOSING_ROUTE_SKIPPED_MEMBER')
            context_id=f'{hid}:{stage}'
            observe_events(hid,mode,stage,z,before_alpha,before_births,alpha,births,step,events,processed,event_lookup)
            processed.add(z)
        terminal=[]
        for saved in route.get('remaining',[]):
            p=saved['member'];before=F.conflicts(S,alpha,H[p],births)
            if before:raise ValueError('SAVED_TERMINAL_TARGET_BLOCKED')
            replay=replay_literal(ps,W.hosts._word(cut[p]['E']),initial=alpha);stop=replay['stop']
            if not stop or stop['action']!='WRONG_OWNER' or stop['index']!=saved['b']:raise ValueError('505_TERMINAL_STOP_MISMATCH')
            site=tuple(stop['position']);birth=births[site]
            if (site!=tuple(saved['position']) or W.full(S,stop['owner_type'])!=tuple(saved['owner_fulltype']) or
                W.full(S,stop['requested_type'])!=tuple(saved['requested_fulltype']) or
                (birth.get('member'),birth.get('own_index'),birth.get('stage'))!=(saved['owner_birth']['member'],saved['owner_birth']['own_index'],saved['owner_birth']['stage'])):
                raise ValueError('505_TERMINAL_OWNER_OR_BIRTH_MISMATCH')
            if any(e['action']=='GROW' for e in replay['events']):raise ValueError('505_TERMINAL_ATTEMPT_GREW')
            key=(birth['stage'],birth['member'],birth['own_index'],'GROW',p,saved['b'])
            event_id=event_lookup.get(key)
            matching=next((r for r in records[history_event_start:] if r['event_target_id']==event_id),None)
            if matching is None or matching['OIB_holds']:raise ValueError('ACTUAL_STOP_MISSING_FAILING_BIRTH_EVENT')
            probe_hid=f'{hid}:TERMINAL_PROBE:P{p}'
            probe_events=[e for e in replay['events'] if e['action']=='AGREE']
            probe_step=dict(member=p,action='REPLAY',reached=len(replay['retained_word'])-1,stop=stop,fresh_births=0)
            probe_rows=observe_events(probe_hid,'LOSING_TERMINAL_PROBE',len(route['order']),p,
                alpha,births,replay['assembly'],births,probe_step,probe_events,processed,event_lookup,birth_history_id=hid,capture_empty=True)
            terminal.append(dict(probe_history_id=probe_hid,probe_event_targets=len(probe_rows),
                probe_event_target_ids=[r['event_target_id'] for r in probe_rows],P=p,b=saved['b'],position=site,owner_birth=birth,owner_fulltype=W.full(S,stop['owner_type']),
                request_fulltype=W.full(S,stop['requested_type']),installer_event_target_id=event_id,
                OIB_failed_after_installer=True,terminal_probe_stop=stop,saved_505=saved))
        selected=[r for r in records[history_event_start:] if r['history_id']==hid]
        histories.append(dict(id=hid,mode=mode,order=route['order'],steps=logs,terminal_stops=terminal,
            event_target_count=len(selected),core_events_with_targets=len({r['core_event_id'] for r in selected}),
            static_link_count=sum(len(r['static_links']) for r in selected),
            OIB_counts=dict(Counter('HOLDS' if r['OIB_holds'] else 'FAILS' for r in selected)),
            state_505=route.get('state'),remaining_505_count=len(route.get('remaining',[]))))
    failures=[r for r in records if r['mode']=='K-ORDER' and not r['OIB_holds']]
    modes={}
    for mode in ('K-ORDER','LOSING','LOSING_TERMINAL_PROBE'):
        rs=[r for r in records if r['mode']==mode]
        modes[mode]=dict(event_targets=len(rs),core_events_with_targets=len({r['core_event_id'] for r in rs}),
            static_links=sum(len(r['static_links']) for r in rs),
            counts=dict(Counter(f'{r["action"]}|before_compatible={r["P_compatible_before_Z"]}|'+('HOLDS' if r['OIB_holds'] else 'FAILS') for r in rs)))
    return dict(status='ERROR_INVARIANT' if anomalies else 'MEASURED',events=records,contexts=contexts,
        static_relations=relations,geometry_Z_P=geometries,members=metadata,histories=histories,
        modes=modes,static_coverage_audit=coverage_audit,coverage_anomalies=anomalies,events_count=len(records),K_ORDER_failure_count=len(failures),
        failure_support=dict(failures=failures,contexts={key:contexts[key] for key in sorted(failure_contexts)},
            natives=H if failures else [],original_calls=full if failures else {},cut_calls=cut if failures else {},
            scope='INSTANCE, LOCAL-ONLY; same-run snapshots after each entire Z replay'),
        D_definition='original stored FULL cert.D = E[k+1:] + [z], terminal attempted tile included; D_REGION_OF_E is indices>k in replay E')


def admit(vector,prior):
    raw=vector['raw_FULL'];S,H,cut,cs,binding=W.unpack(raw,cut_at_own_conflict=True);full=binding['full_original_calls']
    model=Z.raw_model(raw);census=Z.raw_census(raw);ranks,status=Z.I.printed_ranks(S,Z.rank_census_view(census,H))
    if ranks is None:raise ValueError('PRINTED_ORDER_UNAVAILABLE: '+status)
    idmodel={k:model.get(k) for k in ('table_NESW','rank','seed','K','m','h','ell2','zone','code_exception_words','code_policy')}
    digest=Z.digest({'constructor':raw.get('constructor_provenance'),'physics_frame_policy':idmodel,'H':census['words'],
        'original_full_certificates':full,'original_c':cs,'printed_ranks':ranks})
    if digest!=prior['source_vector_digest']:raise ValueError('505_VECTOR_DIGEST_MISMATCH')
    if cs!=dict(vector['original_own_conflicts']['__ordered_map__']):raise ValueError('505_ORIGINAL_C_MISMATCH')
    stored=dict(vector['cut_replay_words']['__ordered_map__'])
    if any(snapshot(c['E'])!=stored[n] for n,c in cut.items()):raise ValueError('505_CUT_WORD_MISMATCH')
    order=sorted(range(len(H)),key=lambda n:(full[n]['k'],ranks[n],n))
    if order!=prior['orders']['K-ORDER']['order']:raise ValueError('505_K_ORDER_MISMATCH')
    return S,H,full,cut,cs,ranks,order,model,raw.get('constructor_provenance')


def check_failure_support(frozen):
    """Check saved failure contexts through the shared core only."""
    S=Z.system(frozen['model'],frozen['constructor']);ps=canonicalized(S.physical_system)
    H=[W.hosts._word(P) for P in frozen['natives']]
    def restore(mapping):
        return dict(mapping['__ordered_map__']) if '__ordered_map__' in mapping else {int(n):c for n,c in mapping.items()}
    cut=restore(frozen['cut_calls']);cache={}
    for row in frozen['failures']:
        cid=row['context_id'];context=frozen['contexts'][cid];z=row['Z']
        if cid not in cache:
            before=context['before'];alpha={tuple(p):t for p,t in before['assembly']}
            births={tuple(p):b for p,b in before['births']}
            after,ab,step,events=core_step(S,ps,H,cut,alpha,births,z,row['stage'])
            if snapshot(snapshot_state(after,ab))!=snapshot(context['after']):raise ValueError('FAILURE_CONTEXT_AFTER_MISMATCH')
            if snapshot(step)!=snapshot(context['step']):raise ValueError('FAILURE_CONTEXT_STEP_MISMATCH')
            cache[cid]=(after,ab,events)
        alpha,births,events=cache[cid]
        event=next((e for e in events if e['index']==row['a_prime'] and e['action']==row['action']),None)
        if event is None or W.full(S,event['requested_type'])!=tuple(row['x_fulltype']):raise ValueError('FAILURE_EVENT_MISMATCH')
        if F.conflicts(S,alpha,H[row['P']],births):raise ValueError('FAILURE_TARGET_BLOCKED')
        if row['OIB_holds']:raise ValueError('FAILURE_MARKED_HOLDS')
    return len(frozen['failures'])


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rows',type=Path,required=True);parser.add_argument('--vector-root',type=Path,action='append',required=True)
    parser.add_argument('--loss-details',type=Path,required=True);parser.add_argument('--out',type=Path,required=True)
    parser.add_argument('--source-commit',required=True);args=parser.parse_args();Z.trusted_integer_json()
    if args.out.exists():raise FileExistsError(args.out)
    args.out.mkdir(parents=True)
    with gzip.open(args.rows,'rt') as stream:prior=[json.loads(line) for line in stream]
    losses=json.loads(gzip.decompress(args.loss_details.read_bytes()))['losses'];byuid={r['uid']:r for r in losses}
    selected=[r for r in prior if r['status']=='ADMITTED' and any(g['ordered_edges'] for g in r['static_cut_graph'].values())]
    if len(selected)!=74 or len(losses)!=40 or len(byuid)!=40 or sum(len(r['dead_states']) for r in losses)!=68 or sum(len(d['remaining']) for r in losses for d in r['dead_states'])!=296:raise ValueError('505_FROZEN_DOMAIN_UNIT_MISMATCH')
    if not set(byuid)<=set(r['uid'] for r in selected):raise ValueError('LOSS_HOST_OUTSIDE_ANY_STATIC_DOMAIN')
    summaries=[]
    for old in selected:
        vector,input_id=F.load_frozen_vector(old,args.vector_root)
        S,H,full,cut,cs,ranks,order,model,constructor=admit(vector,old)
        routes=[dict(id='K-ORDER',mode='K-ORDER',order=order)]
        loss=byuid.get(old['uid'])
        if loss:
            if input_id['sha256']!=loss['source_vector_sha256']:raise ValueError('505_LOSS_VECTOR_SHA_MISMATCH')
            for n,dead in enumerate(loss['dead_states']):routes.append(dict(id=f'LOSING:{n}:state{dead["state"]}',mode='LOSING',order=dead['canonical_route'],remaining=dead['remaining'],state=dead['state']))
        result=observe(S,H,full,cut,cs,ranks,routes,expected_graph=old['static_cut_graph'])
        result.update(uid=old['uid'],source_vector_digest=old['source_vector_digest'],vector_input=input_id,
            geometry=old['geometry'],coverage=old['coverage'],source_commit=args.source_commit,H=len(H))
        result['failure_support'].update(model=model,constructor=constructor,vector_input=input_id)
        actual_stops=sum(step.get('stop') is not None for step in result['histories'][0]['steps'])
        if actual_stops!=old['orders']['K-ORDER']['stop_count']:raise ValueError('505_K_ORDER_STOP_PARITY_MISMATCH')
        name=hashlib.sha256(old['uid'].encode()).hexdigest()[:24]+'.json.gz';Z.write_json(args.out/name,result)
        summaries.append({k:v for k,v in result.items() if k not in ('events','contexts','static_relations','geometry_Z_P','members','failure_support')})
    actual_routes=sum(h['mode']=='LOSING' for r in summaries for h in r['histories'])
    actual_stops=sum(len(h['terminal_stops']) for r in summaries for h in r['histories'])
    accepted=all(r['status']=='MEASURED' for r in summaries) and actual_routes==68 and actual_stops==296
    Z.write_json(args.out/'summary.json',dict(status='MEASURED' if accepted else 'ERROR_INVARIANT',source_commit=args.source_commit,source_sha256=W.source_pins(),rows=summaries,
        rows_input_sha256=hashlib.sha256(args.rows.read_bytes()).hexdigest(),loss_details_sha256=hashlib.sha256(args.loss_details.read_bytes()).hexdigest(),
        any_static_K_order_pointers=len(selected),losing_pointers=len(losses),losing_routes=actual_routes,actual_terminal_stops=actual_stops,expected_losing_routes=68,expected_terminal_stops=296,
        no_generator_census_DAG_search_or_new_calls=True,scope='LOCAL-ONLY exact frozen505 original calls/CUT schedules and saved canonical losing routes'))
    return 0 if accepted else 1

if __name__=='__main__':raise SystemExit(main())
