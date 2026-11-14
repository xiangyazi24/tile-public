"""Frozen 505 CUT-edge observer and bounded k-consistent permutation search.

No census, call constructor or population generator is invoked. Every physical
transition delegates to core.replay_literal. Output is scoped measurement data.
"""
import argparse
from collections import Counter, deque
import gzip
import hashlib
import json
from pathlib import Path
import sys
import time

if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
    __package__ = 'sim.mw17'
from . import win_seed_zv as W, cut_population_zw as Z
from ..core import canonicalized, replay_literal
from ..results import snapshot


def relation(a, b):
    return 'LT' if a < b else 'EQ' if a == b else 'GT'


def conflicts(S, alpha, native, births):
    """All current native conflicts, in native index order; first is canonical."""
    return [dict(native_index=i, position=p, native_type=t,
                 owner_type=alpha[p], owner_fulltype=W.full(S, alpha[p]),
                 birth=births[p])
            for i, (p, t) in enumerate(native)
            if p in alpha and W.full(S, alpha[p]) != W.full(S, t)]


def advance(S, ps, H, calls, alpha, births, n, stage):
    blocked = conflicts(S, alpha, H[n], births)
    if blocked:
        return alpha, births, dict(member=n, action='SKIPPED', blockers=blocked,
                                  first_blocker=blocked[0], reached=-1)
    r = replay_literal(ps, W.hosts._word(calls[n]['E']), initial=alpha)
    if r['stop'] and r['stop']['action'] != 'WRONG_OWNER':
        raise ValueError('INVALID_CORE_REPLAY: ' + str(r['stop']))
    after = dict(births)
    for event in r['events']:
        if event['action'] == 'GROW':
            after[tuple(event['position'])] = dict(kind='REPLAY', member=n,
                                                 own_index=event['index'], stage=stage)
    stop = r['stop']
    return r['assembly'], after, dict(member=n, action='REPLAY', reached=len(r['retained_word'])-1,
        stop=stop, stop_birth=None if stop is None else after[tuple(stop['position'])],
        fresh_births=sum(e['action']=='GROW' for e in r['events']))


def geometry(S, H, ks, ranks, w, p, a, b, site):
    A, B = H[w], H[p]
    physical = lambda node: (node[0], W.full(S, node[1]))
    d = 0
    while d < min(len(A), len(B)) and physical(A[d]) == physical(B[d]):
        d += 1
    dw = d if d < len(A) else None
    dp = d if d < len(B) else None
    gw, gp = Z.I.engine.ell_glue(A, S.ell2), Z.I.engine.ell_glue(B, S.ell2)
    shared = False;shared_glue=False;shared_full=False
    if gw and gp:
        i, j = gw['index'], gp['index']
        shared = (gw['sign'] == gp['sign'] and
                  [x[0] for x in A[i:i+2]] == [x[0] for x in B[j:j+2]])
        direction='E' if gw['sign']>0 else 'W'
        shared_glue=shared and S.port(A[i][1],direction)==S.port(B[j][1],direction)
        shared_full=shared and [physical(x) for x in A[i:i+2]]==[physical(x) for x in B[j:j+2]]
    aligned = dict(status='NOT_SHARED')
    if shared:
        i,j=gw['index'],gp['index'];offset=0
        while i+offset<len(A) and j+offset<len(B) and physical(A[i+offset])==physical(B[j+offset]):
            offset+=1
        wi,pj=i+offset,j+offset
        state='DIVERGENCE' if wi<len(A) and pj<len(B) else 'IDENTICAL_SUFFIX' if wi==len(A) and pj==len(B) else 'EXHAUSTION'
        aligned=dict(status=state,offset=offset,W_index=wi if wi<len(A) else None,
            P_index=pj if pj<len(B) else None,
            W_vs_kW=relation(wi,ks[w]) if wi<len(A) else None,
            P_vs_kP=relation(pj,ks[p]) if pj<len(B) else None)
    native = dict(B)
    return dict(owner_region='NATIVE_PREFIX' if a <= ks[w] else 'D_W',
        b_vs_kP=relation(b, ks[p]), owner_vs_native='OFF_P' if site not in native else 'NATIVE',
        shared_visible_ell_edge=shared, shared_visible_ell_glue=shared_glue, shared_visible_ell_full_pair=shared_full, ell_W=gw, ell_P=gp, aligned_ell_divergence=aligned,
        native_order=relation(ranks[w], ranks[p]), common_full_prefix_length=d,
        divergence_W=dw, divergence_P=dp,
        divergence_W_vs_kW=None if dw is None else relation(dw, ks[w]),
        divergence_P_vs_kP=None if dp is None else relation(dp, ks[p]),
        divergence_convention='first unequal positioned full tile; exhausted side has no divergence index')


def occurrences(S, H, calls, cs, ks, ranks):
    """The exact 505 static predicate, retaining every (a,b), not first only."""
    words = {i: W.hosts._word(c['E']) for i, c in calls.items()}
    on = [{pos: W.full(S, t) for pos, t in P} for P in H]
    requests = {}
    for p, E in words.items():
        for b, (site, t) in enumerate(E):
            requests.setdefault(site, []).append((p, b, W.full(S, t)))
    rows = []
    for w, E in words.items():
        for a, (site, t) in enumerate(E):
            owner = W.full(S, t)
            for p, b, request in requests.get(site, []):
                if w == p or ks[w] > ks[p] or owner == request:
                    continue
                if site in on[p] and on[p][site] != owner:
                    continue
                rows.append(dict(edge_id=f'{w}->{p}', occurrence_id=f'{w}->{p}:{a}:{b}',
                    W=w, P=p, a=a, b=b, kW=ks[w], kP=ks[p], cW=cs[w], cP=cs[p],
                    b_vs_cP=relation(b, cs[p]), kW_vs_kP=relation(ks[w],ks[p]), position=site,
                    owner_fulltype=owner, requested_fulltype=request,
                    geometry=geometry(S,H,ks,ranks,w,p,a,b,site)))
    return rows


def observe_order(S, H, calls, order, rows, *, captures=None):
    ps = canonicalized(S.physical_system)
    alpha = dict(ps.seed)
    births = {p:dict(kind='SEED', type=t) for p,t in alpha.items()}
    steps = {}; by_target = {}
    for row in rows:
        by_target.setdefault(row['P'], []).append(row)
    log = [];capture_members={r[k] for r in rows for k in ('W','P')}
    for stage, p in enumerate(order):
        if captures is not None and p in capture_members:
            captures[p]=dict(stage=stage,assembly=[[pos,t] for pos,t in alpha.items()],
                births=[[pos,birth] for pos,birth in births.items()])
        blocked = conflicts(S,alpha,H[p],births)
        for row in by_target.get(p, []):
            w, a, b = row['W'], row['a'], row['b']; ws=steps.get(w)
            site=tuple(row['position']); present=site in alpha and W.full(S,alpha[site])==row['owner_fulltype']
            row['at_P'] = dict(stage=stage,W_step=ws,owner_present=present,
                actual_owner_birth=births.get(site),P_blockers=blocked,
                owner_born_by_W=present and births[site].get('member')==w and births[site].get('own_index')==a)
            if blocked:
                fate='I_P_ALREADY_BLOCKED'
            elif ws is None:
                fate='OTHER_W_NOT_YET_SCHEDULED'
            elif ws['action']=='SKIPPED':
                fate='II_W_SKIPPED'
            elif ws['reached']<a:
                fate='III_W_STOPPED_BEFORE_a'
            else:
                fate='OWNER_REACHED_PENDING_P'
            row['fate']=fate
        alpha,births,step=advance(S,ps,H,calls,alpha,births,p,stage)
        steps[p]=step;log.append(step)
        for row in by_target.get(p, []):
            if row['fate']=='OWNER_REACHED_PENDING_P':
                if step['reached'] < row['b'] and (not step['stop'] or step['stop']['index']<row['b']):
                    row['fate']='V_P_STOPPED_EARLIER_THAN_b' if step['stop'] else 'IV_ENDS_AT_cP_WITHOUT_b'
                elif step['stop'] and step['stop']['index']==row['b']:
                    row['fate']='V_ACTUAL_STOP_AT_b'
                else:
                    row['fate']='V_OTHER'
            row['P_step']=step
    return dict(order=order,steps=log,stop_count=sum(s.get('stop') is not None for s in log),
                blocks_H=all(not W.compatible(S,alpha,P) for P in H))


def tie_search(S,H,calls,ks,rows,*,states_cap=4096,transitions_cap=32768,seconds=8):
    """Existence before P's turn, with no blocker removal.

    Main witnesses ask for the physical full-type owner at a compatible P turn,
    regardless of birth source. Retained indices preserve the separate earlier-W
    predicate under memoization. Stage equals processed-set cardinality.
    Search is exhaustive only if
    its queue empties. FOUND survives a later cap; unresolved rows are UNKNOWN.
    """
    wanted={r['occurrence_id']:r for r in rows if r['fate']=='I_P_ALREADY_BLOCKED'}
    if not wanted:
        return dict(status='NOT_REQUIRED',states=0,transitions=0,results={})
    by_target={}
    for oid,row in wanted.items():by_target.setdefault(row['P'],[]).append((oid,row))
    ps=canonicalized(S.physical_system);alpha=dict(ps.seed)
    births={p:dict(kind='SEED',type=t) for p,t in alpha.items()}
    queue=deque([(alpha,births,frozenset(),(),[])])
    def key(alpha,done,reaches):
        return W.state_key(S,alpha),tuple(sorted(done)),reaches
    seen={key(alpha,frozenset(),())}; found={};found_w={};transitions=0;pruned=0;cap=None;start=time.process_time()
    while queue:
        if time.process_time()-start>=seconds:cap='CPU_SECONDS';break
        alpha,births,done,reaches,route=queue.popleft()
        reached=dict(reaches)
        remaining=set(range(len(H)))-done
        if not remaining:continue
        if not any(p in remaining and W.compatible(S,alpha,H[p]) for p in by_target):
            pruned+=1;continue
        k=min(ks[n] for n in remaining)
        for p in sorted(n for n in remaining if ks[n]==k):
            if transitions>=transitions_cap:cap='TRANSITIONS';break
            if time.process_time()-start>=seconds:cap='CPU_SECONDS';break
            child,cb,step=advance(S,ps,H,calls,alpha,births,p,len(done))
            for oid,r in by_target.get(p,[]) if step['action']=='REPLAY' else []:
                if oid in found and oid in found_w:continue
                site=tuple(r['position']);birth=births.get(site,{})
                if (site in alpha and W.full(S,alpha[site])==r['owner_fulltype']):
                    # Extend by remaining k order for a full permutation witness.
                    fullroute=route+[p]+sorted(remaining-{p},key=lambda n:(ks[n],n))
                    witness=dict(status='FOUND',prefix_before_P=route,full_order=fullroute,P_actual_replay=step,
                                   before_P_assembly=[[pos,t,W.full(S,t)] for pos,t in sorted(alpha.items())],
                                   owner_birth=birth,owner_born_by_W=birth.get('member')==r['W'] and birth.get('own_index')==r['a'],
                                   W_earlier_reached_a=reached.get(r['W'],-1)>=r['a'],W_reached=reached.get(r['W'],-1),P=p,W=r['W'],a=r['a'])
                    found.setdefault(oid,witness)
                    if witness['W_earlier_reached_a']:found_w.setdefault(oid,witness)
            transitions+=1
            nd=done|{p};nr=tuple(sorted(list(reaches)+[(p,step['reached'])]));ck=key(child,nd,nr)
            if ck not in seen:
                if len(seen)>=states_cap:cap='STATES';break
                seen.add(ck);queue.append((child,cb,nd,nr,route+[p]))
        if cap:break
    results={oid:found.get(oid,dict(status='UNKNOWN' if cap else 'ABSENT_EXHAUSTIVE')) for oid in wanted}
    secondary={oid:found_w.get(oid,dict(status='UNKNOWN' if cap else 'ABSENT_EXHAUSTIVE')) for oid in wanted}
    return dict(status='UNKNOWN_CAP' if cap else 'COMPLETE',cap_reason=cap,states=len(seen),
        transitions=transitions,monotone_blocked_target_prunes=pruned,CPU_seconds=time.process_time()-start,results=results,earlier_W_results=secondary,
        unresolved_occurrences=sum(r['status']=='UNKNOWN' for r in results.values()),
        quantified_domain='all permutations with nondecreasing original k; skip incompatible natives; exact CUT words',
        owner_requirement='physical full-type owner present at compatible P turn; actual birth and earlier-W reach reported separately; no deletion')


def cell_key(row):
    """Stable reported geometry partition; full indices remain in occurrence."""
    g=row['geometry'];aligned=g['aligned_ell_divergence']
    return '|'.join(str(v) for v in (row['fate'],row['kW_vs_kP'],g['owner_region'],
        g['b_vs_kP'],row['b_vs_cP'],g['owner_vs_native'],g['shared_visible_ell_edge'],g['shared_visible_ell_glue'],
        g['native_order'],aligned['status'],aligned.get('W_vs_kW'),aligned.get('P_vs_kP')))


def measure(vector,prior,**caps):
    raw=vector['raw_FULL'];S,H,calls,cs,binding=W.unpack(raw,cut_at_own_conflict=True)
    ks=[calls[i]['k'] for i in range(len(H))]
    if cs!=dict(vector['original_own_conflicts']['__ordered_map__']):
        raise ValueError('FROZEN_ORIGINAL_CONFLICT_MISMATCH')
    for i,c in calls.items():
        if snapshot(c['E'])!=dict(vector['cut_replay_words']['__ordered_map__'])[i]:raise ValueError('FROZEN_CUT_WORD_MISMATCH')
    census=Z.raw_census(raw)
    ranks,status=Z.I.printed_ranks(S,Z.rank_census_view(census,H))
    if ranks is None:raise ValueError('PRINTED_ORDER_UNAVAILABLE: '+status)
    model=Z.raw_model(raw)
    identity_model={k:model.get(k) for k in ('table_NESW','rank','seed','K','m','h','ell2','zone','code_exception_words','code_policy')}
    actual_digest=Z.digest({'constructor':raw.get('constructor_provenance'),'physics_frame_policy':identity_model,
        'H':census['words'],'original_full_certificates':binding['full_original_calls'],'original_c':cs,'printed_ranks':ranks})
    if actual_digest!=prior['source_vector_digest']:raise ValueError('505_VECTOR_DIGEST_MISMATCH')
    expected=prior['orders']['K-ORDER']['order']
    order=sorted(range(len(H)),key=lambda n:(ks[n],ranks[n],n))
    if expected!=order:raise ValueError('FROZEN_K_ORDER_MISMATCH')
    prefix_audit=[]
    for n,P in enumerate(H):
        E=W.hosts._word(calls[n]['E']);k=ks[n]
        mismatches=[dict(index=i,native=None if i>=len(P) else P[i],replay=None if i>=len(E) else E[i])
            for i in range(k+1) if i>=len(P) or i>=len(E) or
            (P[i][0],W.full(S,P[i][1]))!=(E[i][0],W.full(S,E[i][1]))]
        prefix_audit.append(dict(member=n,k=k,status='MISMATCH' if mismatches else 'MATCH',mismatches=mismatches))
    rows=occurrences(S,H,calls,cs,ks,ranks)
    frozen_graph=prior['static_cut_graph']
    expected_edges={tuple(edge) for edge in frozen_graph['kW_lt_kP']['edges']}
    expected_edges.update((w,p) for w,p in frozen_graph['kW_ge_kP']['edges'] if ks[w]==ks[p])
    if {(r['W'],r['P']) for r in rows}!=expected_edges:raise ValueError('505_STATIC_EDGE_COVERAGE_MISMATCH')
    if sum(r['kW']<r['kP'] for r in rows)!=frozen_graph['kW_lt_kP']['position_witnesses']:
        raise ValueError('505_STRICT_OCCURRENCE_COVERAGE_MISMATCH')
    captures={}
    observed=observe_order(S,H,calls,order,rows,captures=captures)
    if observed['stop_count']!=prior['orders']['K-ORDER']['stop_count']:
        raise ValueError('505_K_ORDER_STOP_PARITY_MISMATCH')
    ties=tie_search(S,H,calls,ks,rows,**caps)
    for r in rows:
        r['tie_existence']=ties['results'].get(r['occurrence_id'],{'status':'NOT_REQUESTED'})
        r['tie_earlier_W_existence']=ties.get('earlier_W_results',{}).get(r['occurrence_id'],{'status':'NOT_REQUESTED'})
        r['geometry_cell']=cell_key(r)
    cells={}
    for r in rows:
        cell=cells.setdefault(r['geometry_cell'],dict(occurrences=0,edges=set(),fixture_occurrence=r['occurrence_id']))
        cell['occurrences']+=1;cell['edges'].add(r['edge_id'])
    for cell in cells.values():cell['ordered_edges']=len(cell.pop('edges'))
    chosen={cell['fixture_occurrence'] for cell in cells.values()}
    fixture_rows=[r for r in rows if r['occurrence_id'] in chosen]
    fixture_members={r[k] for r in fixture_rows for k in ('W','P')}
    fixture_support=dict(model=Z.raw_model(raw),constructor=raw.get('constructor_provenance'),
        stages={str(n):captures[n] for n in fixture_members},
        natives={str(n):H[n] for n in fixture_members},
        calls={str(n):calls[n] for n in fixture_members},ranks=ranks,k_original=ks,
        occurrences=fixture_rows,scope='frozen pre-stage assembly core replay; seed reachability supplied by recorded K-ORDER capture')
    return dict(uid=prior['uid'],status='MEASURED',source_vector_digest=prior['source_vector_digest'],
        fixture_support=fixture_support,native_prefix_audit=prefix_audit,geometry_cells=cells,H=len(H),geometry=prior['geometry'],coverage=prior['coverage'],K_ORDER=observed,
        occurrence_count=len(rows),ordered_edge_count=len({r['edge_id'] for r in rows}),occurrences=rows,
        fate_occurrences=dict(Counter(r['fate'] for r in rows)),tie_search=ties,
        violations_b_le_kP=[r['occurrence_id'] for r in rows if r['b']<=r['kP']])


def check_cell_fixture(fixture):
    """Replay frozen pre-stage snapshots only, then recompute edge geometry."""
    S=Z.system(fixture['model'],fixture['constructor'])
    ps=canonicalized(S.physical_system)
    H={int(n):W.hosts._word(P) for n,P in fixture['natives'].items()}
    calls={int(n):c for n,c in fixture['calls'].items()}
    rankdata=fixture['ranks']
    ranks=dict(rankdata['__ordered_map__']) if '__ordered_map__' in rankdata else {int(n):v for n,v in rankdata.items()}
    verdicts=[]
    for row in fixture['occurrences']:
        for role,expected in [('P',row['P_step']),('W',row['at_P']['W_step'])]:
            n=row[role]
            if expected is None:continue
            frozen=fixture['stages'][str(n)]
            alpha={tuple(pos):t for pos,t in frozen['assembly']}
            births={tuple(pos):birth for pos,birth in frozen['births']}
            _,_,step=advance(S,ps,H,calls,alpha,births,n,frozen['stage'])
            if snapshot(step)!=snapshot(expected):raise ValueError('CELL_FIXTURE_STAGE_MISMATCH: '+role)
        p=row['P'];frozen=fixture['stages'][str(p)]
        alpha={tuple(pos):t for pos,t in frozen['assembly']}
        births={tuple(pos):birth for pos,birth in frozen['births']}
        ws=row['at_P']['W_step'];step=row['P_step']
        if conflicts(S,alpha,H[p],births):fate='I_P_ALREADY_BLOCKED'
        elif ws is None:fate='OTHER_W_NOT_YET_SCHEDULED'
        elif ws['action']=='SKIPPED':fate='II_W_SKIPPED'
        elif ws['reached']<row['a']:fate='III_W_STOPPED_BEFORE_a'
        elif step['reached']<row['b'] and (not step['stop'] or step['stop']['index']<row['b']):
            fate='V_P_STOPPED_EARLIER_THAN_b' if step['stop'] else 'IV_ENDS_AT_cP_WITHOUT_b'
        elif step['stop'] and step['stop']['index']==row['b']:fate='V_ACTUAL_STOP_AT_b'
        else:fate='V_OTHER'
        if fate!=row['fate']:raise ValueError('CELL_FIXTURE_FATE_MISMATCH')
        g=geometry(S,H,fixture['k_original'],ranks,row['W'],row['P'],row['a'],row['b'],tuple(row['position']))
        if snapshot(g)!=snapshot(row['geometry']):raise ValueError('CELL_FIXTURE_GEOMETRY_MISMATCH')
        if cell_key(dict(row,geometry=g))!=row['geometry_cell']:raise ValueError('CELL_FIXTURE_KEY_MISMATCH')
        verdicts.append(row['geometry_cell'])
    return verdicts


def load_frozen_vector(prior,roots):
    """Latest recovery root first; consume archived bytes without reconstruction."""
    available=[root/prior['frozen_vector'] for root in roots if (root/prior['frozen_vector']).is_file()]
    if not available:raise FileNotFoundError(prior['frozen_vector'])
    path=available[0];data=path.read_bytes()
    return json.loads(gzip.decompress(data)),dict(path=str(path),bytes=len(data),sha256=hashlib.sha256(data).hexdigest())


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--rows',type=Path,required=True);p.add_argument('--vector-root',type=Path,action='append',required=True)
    p.add_argument('--out',type=Path,required=True);p.add_argument('--source-commit',required=True)
    p.add_argument('--states-cap',type=int,default=4096);p.add_argument('--transitions-cap',type=int,default=32768)
    p.add_argument('--seconds',type=float,default=8);p.add_argument('--only-uid',action='append')
    args=p.parse_args();Z.trusted_integer_json()
    if args.out.exists():raise FileExistsError(args.out)
    args.out.mkdir(parents=True)
    with gzip.open(args.rows,'rt') as f:prior=[json.loads(line) for line in f]
    summary=[]
    for old in prior:
        if args.only_uid and old['uid'] not in args.only_uid:continue
        if old['status']!='ADMITTED':
            summary.append(dict(uid=old['uid'],status='EXCLUDED_505',prior_status=old['status']));continue
        # The 505 static graph partitions >= and <; select all <= witnesses later.
        graph=old['static_cut_graph']
        needs=bool(graph['kW_lt_kP']['ordered_edges'] or any(old['k_original'][w]==old['k_original'][q] for w,q in graph['kW_ge_kP']['edges']))
        if not needs:
            summary.append(dict(uid=old['uid'],status='ZERO_STATIC_LE_K_EDGES_505',source_vector_digest=old['source_vector_digest'],geometry=old['geometry'],coverage=old['coverage']));continue
        vector,input_identity=load_frozen_vector(old,args.vector_root)
        result=measure(vector,old,states_cap=args.states_cap,transitions_cap=args.transitions_cap,seconds=args.seconds)
        result['vector_input']=input_identity
        result['source_commit']=args.source_commit
        name=hashlib.sha256(old['uid'].encode()).hexdigest()[:24]+'.json.gz'
        Z.write_json(args.out/name,result)
        summary.append({k:v for k,v in result.items() if k not in ('occurrences','K_ORDER','fixture_support')})
    Z.write_json(args.out/'summary.json',dict(source_commit=args.source_commit,rows_input_sha256=hashlib.sha256(args.rows.read_bytes()).hexdigest(),
        rows=summary,source_sha256=W.source_pins(),caps=dict(states=args.states_cap,transitions=args.transitions_cap,CPU_seconds=args.seconds),
        no_generator_or_census=True,scope='LOCAL-ONLY frozen 505 pointers; physical-owner tie existence with separate earlier-W provenance'))
    return 0

if __name__=='__main__':raise SystemExit(main())
