"""Frozen full-call classes, cross-native conflict and isolated prefix probes.

Only saved K-ORDER/productive routes are replayed. A class-first diagnostic
replays one existing max-compatible member's CUT from that saved prefix;
its output assembly is never propagated into any recorded history.
"""
import argparse
from collections import Counter,defaultdict
import gzip
import hashlib
import json
from pathlib import Path
import sys

if __package__ in (None,''):
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]));__package__='sim.mw17'
from . import oib_zy as O, k_edge_fates_zx as F, cut_population_zw as Z, win_seed_zv as W, observe as V
from ..core import canonicalized,replay_literal
from ..results import snapshot


def load_rows(path):
    with gzip.open(path,'rt') as stream:
        for line in stream:yield json.loads(line)


def call_classes(S,H,full,cs,ranks,korder):
    groups={};classes={};membership={};identities={}
    for n in range(len(H)):
        c=full[n];D=O.physical_word(S,c['D']);E=O.physical_word(S,c['E'])
        identity=dict(i=c['i'],j=c['j'],leaf=c['leaf'],k=c['k'],D=D,E=E);key=Z.digest(identity)
        if key in identities and identities[key]!=identity:raise ValueError('CALL_CLASS_IDENTITY_HASH_COLLISION')
        identities[key]=identity
        if key not in groups:
            cid=f'C{len(groups):04d}';groups[key]=cid
            classes[cid]=dict(id=cid,identity_sha256=key,members=[],i=c['i'],j=c['j'],leaf=c['leaf'],k=c['k'],
                FULL_E_sha256=Z.digest(E),original_D_sha256=Z.digest(D))
        cid=groups[key];membership[n]=cid;classes[cid]['members'].append(n)
    position={n:i for i,n in enumerate(korder)}
    for c in classes.values():
        ns=c['members'];places=sorted(position[n] for n in ns);cuts={str(n):cs[n] for n in ns}
        c.update(size=len(ns),c_by_member=cuts,c_min=min(cuts.values()),c_max=max(cuts.values()),
            distinct_c=sorted(set(cuts.values())),K_order_positions=places,
            K_order_contiguous=places[-1]-places[0]+1==len(places),
            K_order_blocks=1+sum(b!=a+1 for a,b in zip(places,places[1:])))
    return classes,membership


def native_side(S,H,ks,z,p):
    A,B=H[z],H[p];gz=Z.I.engine.ell_glue(A,S.ell2);gp=Z.I.engine.ell_glue(B,S.ell2)
    base=dict(Z=z,P=p,ell_Z=gz,ell_P=gp,P_on_Z_priority_side=None,
        convention='O=Z,current=P; P geometric priority uses negative right_priority_old_vs_current; never printed family rank')
    if not gz or not gp or any(gz[k]!=gp[k] for k in ('col2','y','sign')):
        return dict(base,status='NO_SHARED_ELL')
    stage=dict(O=A,P=B,old_F=A,current_F=B,f=gz['index'],p=gp['index'],cutoff=ks[z])
    source=V.side_relation(S,stage,internal_computation=True)['original']
    status=source['status'];dz=source.get('older_divergence_index');dp=source.get('current_divergence_index')
    if status=='EXHAUSTION' and source.get('older_exhausted') and source.get('current_exhausted'):status='NO_DIVERGENCE'
    flag=None
    if status=='GEOMETRIC_TURN' and source['right_priority_old_vs_current'] is not None:
        flag=source['right_priority_old_vs_current']<0
    return dict(base,status=status,Z_divergence_index=dz,P_divergence_index=dp,
        Z_divergence_vs_kZ=None if dz is None else F.relation(dz,ks[z]),
        P_divergence_vs_kP=None if dp is None else F.relation(dp,ks[p]),
        P_on_Z_priority_side=flag,source=source)


def first_full_conflict(S,E,P):
    native={pos:(n,t) for n,(pos,t) in enumerate(P)}
    return next(((d,pos,t,native[pos][0],native[pos][1]) for d,(pos,t) in enumerate(W.hosts._word(E))
        if pos in native and W.full(S,t)!=W.full(S,native[pos][1])),None)


def physical_prefix_coverage(S,E,alpha):
    for n,(pos,t) in enumerate(W.hosts._word(E)):
        if pos not in alpha or W.full(S,alpha[pos])!=W.full(S,t):
            return dict(physical_prefix_length=n,first_uncovered_index=n,position=pos,
                reason='MISSING' if pos not in alpha else 'WRONG_FULL_TYPE',requested_fulltype=W.full(S,t),
                actual_fulltype=None if pos not in alpha else W.full(S,alpha[pos]))
    return dict(physical_prefix_length=len(E),first_uncovered_index=None,reason='COMPLETE_FULL_E_PREFIX')


def P_turn_reference(order,terminal_members,p):
    if p in order:return dict(status='RECORDED_TURN',index=order.index(p))
    if p in terminal_members:return dict(status='RECORDED_TERMINAL_PROBE',index=len(order))
    return dict(status='NO_RECORDED_P_TURN',index=None)


def cross_conflict(S,H,full,cs,classes,membership,z,p):
    E=W.hosts._word(full[z]['E']);hit=first_full_conflict(S,E,H[p])
    if hit is None:return dict(status='NO_FULL_CONFLICT',Z=z,P=p,class_id=membership[z],d_star=None)
    d,site,t,np,nt=hit;Ys=[]
    for y in classes[membership[z]]['members']:
        matches=[(n,u) for n,(pos,u) in enumerate(H[y]) if pos==site]
        ny,yt=matches[0] if matches else (None,None)
        Ys.append(dict(Y=y,cY=cs[y],d_star_equals_cY=d==cs[y],Y_native_index=ny,
            Y_native_fulltype=None if yt is None else W.full(S,yt),
            Y_native_fulltype_equals_P=None if yt is None else W.full(S,yt)==W.full(S,nt)))
    p_request=next(((j,u) for j,(pos,u) in enumerate(W.hosts._word(full[p]['E'])) if pos==site),None)
    return dict(status='FULL_CONFLICT',Z=z,P=p,class_id=membership[z],d_star=d,d_star_vs_cZ=F.relation(d,cs[z]),
        position=site,E_Z_fulltype=W.full(S,t),P_native_index=np,P_native_fulltype=W.full(S,nt),
        E_P_request_index_at_conflict=None if p_request is None else p_request[0],
        E_P_request_fulltype_at_conflict=None if p_request is None else W.full(S,p_request[1]),
        class_native_contacts=Ys)


def selected_max(members,cs,ranks):
    if not members:return dict(max_c=None,witness_Y=None,members=[])
    maximum=max(cs[n] for n in members)
    y=min((n for n in members if cs[n]==maximum),key=lambda n:(ranks[n],n))
    return dict(max_c=maximum,witness_Y=y,members=sorted(members))


def history_state(S,H,cut,history):
    """Reproduce just this saved order; no probe results enter these states."""
    ps=canonicalized(S.physical_system);alpha=dict(ps.seed)
    births={p:dict(kind='SEED',type=t) for p,t in alpha.items()};before=[];logs=[]
    for stage,n in enumerate(history['order']):
        before.append((alpha,births))
        alpha,births,step,_=O.core_step(S,ps,H,cut,alpha,births,n,stage);logs.append(step)
    if snapshot(logs)!=snapshot(history['steps']):raise ValueError('510_SAVED_HISTORY_STEP_MISMATCH')
    return before,(alpha,births),logs


def analyse(S,H,full,cut,cs,ranks,korder,host510,event_rows):
    classes,member_class=call_classes(S,H,full,cs,ranks,korder);ks=[full[n]['k'] for n in range(len(H))]
    ps=canonicalized(S.physical_system);crosses={};sides={};probes={};probe_contexts={};analysed=[];terminal=[];history_reports=[];no_conflict=[]
    if 'events_count' in host510 and len(event_rows)!=host510['events_count']:raise ValueError('510_HOST_EVENT_COUNT_MISMATCH')
    by_history=defaultdict(list)
    for row in event_rows:by_history[row['history_id']].append(row)
    cache_word={n:W.hosts._word(c['E']) for n,c in full.items()}
    def cross(z,p):
        key=f'{z}->{p}'
        if key not in crosses:crosses[key]=cross_conflict(S,H,full,cs,classes,member_class,z,p)
        return key,crosses[key]
    def side(z,p):
        key=f'{z}->{p}'
        if key not in sides:sides[key]=native_side(S,H,ks,z,p)
        return key
    for history in host510['histories']:
        hid=history['id'];mode=history['mode'];order=history['order']
        if len(set(order))!=len(order):raise ValueError('SAVED_PRODUCTIVE_ORDER_REPEATS_MEMBER')
        states,end,logs=history_state(S,H,cut,history);turn={n:i for i,n in enumerate(order)}
        first={cid:next((i for i,n in enumerate(order) if member_class[n]==cid),None) for cid in classes}
        remaining={r['P'] for r in history['terminal_stops']};max_cache={}
        def p_turn(p):
            ref=P_turn_reference(order,remaining,p);index=ref['index']
            return dict(ref,state=None if index is None else end if index==len(order) else states[index])
        def maxima_before(cid,p):
            if (cid,p) in max_cache:return max_cache[cid,p]
            info=p_turn(p);limit=info['index'];source='BEFORE_RECORDED_P' if limit is not None else 'ROUTE_END_ONLY'
            stop=len(order) if limit is None else limit;members=[n for n in order[:stop] if member_class[n]==cid]
            replayed=[n for n in members if logs[turn[n]]['action']=='REPLAY'];skipped=[n for n in members if logs[turn[n]]['action']=='SKIPPED']
            alpha=end[0] if limit is None else info['state'][0]
            current=[n for n in members if W.compatible(S,alpha,H[n])]
            reaches=[(logs[turn[n]]['reached'],n) for n in replayed]
            coverage=physical_prefix_coverage(S,full[classes[cid]['members'][0]]['E'],alpha)
            stats=dict(visited=selected_max(members,cs,ranks),replayed_at_own_turn=selected_max(replayed,cs,ranks),
                skipped=selected_max(skipped,cs,ranks),still_compatible_at_reference=selected_max(current,cs,ranks),
                maximum_actual_retained_index=max((d for d,n in reaches),default=None),retained_by_member={str(n):d for d,n in reaches},physical_prefix_coverage_at_reference=coverage)
            if limit is None:
                empty=dict(visited=selected_max([],cs,ranks),replayed_at_own_turn=selected_max([],cs,ranks),
                    skipped=selected_max([],cs,ranks),still_compatible_at_reference=selected_max([],cs,ranks),
                    maximum_actual_retained_index=None,retained_by_member={},physical_prefix_coverage_at_reference=None)
                max_cache[cid,p]=dict(empty,P_turn_status=info['status'],P_turn_index=None,maxima_scope='NO_RECORDED_P_TURN',route_end_only=stats)
            else:max_cache[cid,p]=dict(stats,P_turn_status=info['status'],P_turn_index=limit,maxima_scope=source,route_end_only=None)
            return max_cache[cid,p]
        def local_probe(cid):
            pid=f'{hid}:{cid}';at=first[cid]
            if pid in probes:return pid
            if at is None:
                probes[pid]=dict(id=pid,history_id=hid,class_id=cid,status='NO_RECORDED_CLASS_TURN',first_stage=None)
                return pid
            alpha,births=states[at];compatible=[n for n in classes[cid]['members'] if W.compatible(S,alpha,H[n])]
            maximum=selected_max(compatible,cs,ranks);y=maximum['witness_Y']
            base=dict(id=pid,history_id=hid,class_id=cid,first_stage=at,first_recorded_member=order[at],compatible_class=maximum,
                witness_Y_visited_in_saved_order=y in turn if y is not None else None,
                scope='LOCAL_PREFIX_PROBE_ONLY; existing Y CUT from fixed saved class-first state; not propagated into any order')
            probe_contexts[pid]=dict(before=O.snapshot_state(alpha,births),history_id=hid,class_id=cid,stage=at)
            if y is None:probes[pid]=dict(base,status='NO_COMPATIBLE_CLASS_MEMBER');return pid
            r=replay_literal(ps,W.hosts._word(cut[y]['E']),initial=alpha)
            if r['stop'] and r['stop']['action']!='WRONG_OWNER':raise ValueError('INVALID_CLASS_FIRST_LOCAL_PROBE')
            pb=dict(births)
            for ev in r['events']:
                if ev['action']=='GROW':pb[tuple(ev['position'])]=dict(kind='LOCAL_PROBE',member=y,own_index=ev['index'],stage=at)
            probe_contexts[pid]['after']=O.snapshot_state(r['assembly'],pb)
            probes[pid]=dict(base,status='PROBED',stop=r['stop'],retained_index=len(r['retained_word'])-1,
                grows=sum(e['action']=='GROW' for e in r['events']),agreements=sum(e['action']=='AGREE' for e in r['events']))
            return pid
        def decorate(z,p,ap,b):
            cid=member_class[z];ck,c=cross(z,p);pid=local_probe(cid);probe=probes[pid];maximum=maxima_before(cid,p)
            d=c['d_star'];result=dict(cross_conflict_id=ck,native_side_id=side(z,p),class_id=cid,
                d_star=d,d_star_vs_owner_index=None if d is None else F.relation(d,ap),
                d_star_vs_visited_max_c=None if d is None or maximum['visited']['max_c'] is None else F.relation(d,maximum['visited']['max_c']),
                d_star_vs_replayed_max_c=None if d is None or maximum['replayed_at_own_turn']['max_c'] is None else F.relation(d,maximum['replayed_at_own_turn']['max_c']),
                d_star_vs_actual_retained_max=None if d is None or maximum['maximum_actual_retained_index'] is None else F.relation(d,maximum['maximum_actual_retained_index']),
                before_P=maximum,local_probe_id=pid)
            if d is not None:
                site=c['position'];x=cache_word[p][b][0];q=c['E_P_request_index_at_conflict'];Pinfo=p_turn(p)
                present=None
                if Pinfo['state'] is not None:
                    alpha=Pinfo['state'][0];present=site in alpha and W.full(S,alpha[site])==tuple(c['E_Z_fulltype'])
                result.update(conflict_coordinate_minus_owner=(site[0]-x[0],site[1]-x[1]),conflict_is_owner_coordinate=site==x,
                    E_P_index_at_conflict_vs_b=None if q is None else F.relation(q,b),conflict_tile_present_before_P=present,
                    physical_full_prefix_covers_d_star_at_reference=None if maximum['physical_prefix_coverage_at_reference'] is None else maximum['physical_prefix_coverage_at_reference']['physical_prefix_length']>d)
            if maximum['route_end_only'] is not None:
                end_ref=maximum['route_end_only'];end_max=end_ref['visited']['max_c']
                result['d_star_vs_route_end_visited_max_c']=None if d is None or end_max is None else F.relation(d,end_max)
                result['physical_full_prefix_covers_d_star_at_route_end']=None if d is None else end_ref['physical_prefix_coverage_at_reference']['physical_prefix_length']>d
            if probe['status']=='PROBED':
                context=probe_contexts[pid];ba={tuple(pos):t for pos,t in context['before']['assembly']};bb={tuple(pos):birth for pos,birth in context['before']['births']}
                aa={tuple(pos):t for pos,t in context['after']['assembly']};ab={tuple(pos):birth for pos,birth in context['after']['births']}
                blockers=F.conflicts(S,aa,H[p],ab);prior=F.conflicts(S,ba,H[p],bb)
                maxc=probe['compatible_class']['max_c']
                result['local_diagnostic']=dict(status='PROBED',P_compatible_before=not prior,P_blocked_after=bool(blockers),after_blockers=blockers,
                    static_d_star_le_compatible_max=None if d is None else d<=maxc,
                    probe_reached_d_star=None if d is None else probe['retained_index']>=d,
                    Y=probe['compatible_class']['witness_Y'],max_c=maxc,
                    interpretation='Local fixed-prefix diagnostic only; no conclusion about a new global batched schedule')
            else:result['local_diagnostic']=dict(status=probe['status'],static_d_star_le_compatible_max=None)
            return result
        event_start=len(analysed)
        for original in by_history.get(hid,[]):
            z,p,ap,b=original['Z'],original['P'],original['a_prime'],original['b'];at=original['stage']
            if at>=len(order) or order[at]!=z or logs[at]['action']!='REPLAY' or ap>logs[at]['reached']:
                raise ValueError('510_EVENT_REPLAY_IDENTITY_MISMATCH')
            pos,t=cache_word[z][ap];reqpos,reqtype=cache_word[p][b];ba,bb=states[at]
            after_state=states[at+1] if at+1<len(order) else end
            actual_action='AGREE' if pos in ba else 'GROW'
            if (pos!=tuple(original['x_position']) or W.full(S,t)!=tuple(original['x_fulltype']) or pos!=reqpos or
                W.full(S,reqtype)!=tuple(original['requested_fulltype']) or actual_action!=original['action'] or
                bool(F.conflicts(S,ba,H[p],bb))==original['P_compatible_before_Z'] or
                bool(F.conflicts(S,after_state[0],H[p],after_state[1]))!=original['OIB_holds'] or
                snapshot(after_state[1][pos])!=snapshot(original['owner_birth'])):
                raise ValueError('510_EVENT_PHYSICAL_OR_STATE_MISMATCH')
            row=dict(original,enclosure=decorate(z,p,ap,b))
            row['enclosure']['installer_actual_reached_index']=logs[original['stage']].get('reached')
            analysed.append(row)
            if row['enclosure']['d_star'] is None:no_conflict.append(dict(kind='EVENT_TARGET',history_id=hid,event_target_id=row['event_target_id'],Z=z,P=p,cross_conflict_id=row['enclosure']['cross_conflict_id']))
        for saved in history['terminal_stops']:
            birth=saved['owner_birth'];z,p,ap,b=birth['member'],saved['P'],birth['own_index'],saved['b']
            row=dict(saved,history_id=hid,mode='LOSING_TERMINAL_STOP',terminal_probe_endpoint_stage=len(order),had_prior_recorded_P_turn=p in turn,recorded_P_turn_stage=turn.get(p),enclosure=decorate(z,p,ap,b))
            terminal.append(row)
            if row['enclosure']['d_star'] is None:no_conflict.append(dict(kind='TERMINAL_STOP',history_id=hid,P=p,b=b,Z=z,cross_conflict_id=row['enclosure']['cross_conflict_id']))
        history_reports.append(dict(id=hid,mode=mode,order=order,event_targets=len(analysed)-event_start,terminal_stops=len(history['terminal_stops']),
            first_class_stage={cid:index for cid,index in first.items() if index is not None}))
    if len(analysed)!=len(event_rows):raise ValueError('510_EVENT_HISTORY_COVERAGE_MISMATCH')
    return dict(status='MEASURED',classes=classes,class_by_member={str(n):cid for n,cid in member_class.items()},
        events=analysed,terminal_stops=terminal,cross_conflicts=crosses,native_sides=sides,
        local_probes=probes,probe_contexts=probe_contexts,histories=history_reports,
        no_conflict_support=dict(cases=no_conflict,natives=H if no_conflict else [],
            original_calls=full if no_conflict else {},scope='Original FULL word/native comparisons; no new calls or order'),
        class_count=len(classes),member_count=len(H),event_targets=len(analysed),terminal_stop_count=len(terminal),
        no_full_conflict_event_targets=sum(r['enclosure']['d_star'] is None for r in analysed),
        no_full_conflict_terminal_stops=sum(r['enclosure']['d_star'] is None for r in terminal),
        probe_interpretation='Every probe starts at its own saved original prefix. Probe outputs never propagate or compose into a new order.')


def check_no_conflict_support(frozen):
    S=Z.system(frozen['model'],frozen['constructor']);H=[W.hosts._word(P) for P in frozen['natives']]
    raw=frozen['original_calls'];full=dict(raw['__ordered_map__']) if '__ordered_map__' in raw else {int(n):c for n,c in raw.items()}
    for case in frozen['cases']:
        if first_full_conflict(S,full[case['Z']]['E'],H[case['P']]) is not None:raise ValueError('NO_CONFLICT_FIXTURE_CHANGED')
    return len(frozen['cases'])


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('rows','loss-details','oib-events','oib-hosts','out'):p.add_argument('--'+name,type=Path,required=True)
    p.add_argument('--vector-root',type=Path,action='append',required=True);p.add_argument('--source-commit',required=True)
    args=p.parse_args();Z.trusted_integer_json()
    if args.out.exists():raise FileExistsError(args.out)
    args.out.mkdir(parents=True);prior={r['uid']:r for r in load_rows(args.rows)}
    event_map=defaultdict(list);ids=set()
    for wrapped in load_rows(args.oib_events):
        uid,row=wrapped['uid'],wrapped['row'];key=(uid,row['event_target_id'])
        if key in ids:raise ValueError('DUPLICATE_510_EVENT_TARGET')
        ids.add(key);event_map[uid].append(row)
    if len(ids)!=5483:raise ValueError('510_EVENT_TARGET_DOMAIN_MISMATCH')
    losses=json.loads(gzip.decompress(args.loss_details.read_bytes()))['losses'];loss_by_uid={r['uid']:r for r in losses}
    expected_uids={r['uid'] for r in prior.values() if r['status']=='ADMITTED' and any(part['ordered_edges'] for part in r['static_cut_graph'].values())}
    summaries=[];seen=set();total_stops=0;total_losing=0
    for host in load_rows(args.oib_hosts):
        uid=host['uid'];old=prior[uid]
        if uid in seen:raise ValueError('DUPLICATE_510_HOST')
        seen.add(uid)
        if host['status']!='MEASURED' or host['coverage_anomalies']:raise ValueError('510_INPUT_NOT_ACCEPTED')
        vector,input_id=F.load_frozen_vector(old,args.vector_root)
        S,H,full,cut,cs,ranks,korder,model,constructor=O.admit(vector,old)
        if input_id['sha256']!=host['vector_input']['sha256'] or old['source_vector_digest']!=host['source_vector_digest']:raise ValueError('505_510_VECTOR_IDENTITY_MISMATCH')
        if host['histories'][0]['order']!=korder:raise ValueError('510_K_ORDER_MISMATCH')
        losing=[h for h in host['histories'] if h['mode']=='LOSING'];saved=loss_by_uid.get(uid,{}).get('dead_states',[])
        if len(losing)!=len(saved):raise ValueError('505_510_LOSING_ROUTE_COVERAGE_MISMATCH')
        for h,d in zip(losing,saved):
            if h['order']!=d['canonical_route'] or snapshot([r['saved_505'] for r in h['terminal_stops']])!=snapshot(d['remaining']):raise ValueError('505_510_LOSING_ROUTE_MISMATCH')
        result=analyse(S,H,full,cut,cs,ranks,korder,host,event_map[uid])
        result.update(uid=uid,geometry=old['geometry'],coverage=old['coverage'],vector_input=input_id,
            source_vector_digest=old['source_vector_digest'],source_commit=args.source_commit)
        result['no_conflict_support'].update(model=model,constructor=constructor,vector_input=input_id)
        total_stops+=result['terminal_stop_count'];total_losing+=len(losing)
        name=hashlib.sha256(uid.encode()).hexdigest()[:24]+'.json.gz';Z.write_json(args.out/name,result)
        summaries.append({k:v for k,v in result.items() if k not in ('events','terminal_stops','cross_conflicts','native_sides','local_probes','probe_contexts','no_conflict_support')})
    if seen!=expected_uids or len(seen)!=74 or total_losing!=68 or total_stops!=296 or set(event_map)-seen:raise ValueError('FROZEN_510_UNIT_COVERAGE_MISMATCH')
    Z.write_json(args.out/'summary.json',dict(status='MEASURED',rows=summaries,source_commit=args.source_commit,source_sha256=W.source_pins(),
        frozen_units=dict(hosts=74,default_orders=74,losing_routes=68,event_targets=5483,terminal_stops=296),
        input_sha256={name:hashlib.sha256(getattr(args,name).read_bytes()).hexdigest() for name in ('rows','loss_details','oib_events','oib_hosts')},
        no_new_calls_population_orders_DAG_or_search=True,probe_states_not_propagated=True))
    return 0

if __name__=='__main__':raise SystemExit(main())
