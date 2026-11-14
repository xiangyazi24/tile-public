"""Call-key inheritance on original FULL frozen 505 vectors, no new calls.

Maximal prefix s is a tile index. In particular s==j does not include the
receiver at j+1. Actual REP membership is engine.rep_pairs, with independent
literal-index visibility/direction/label/metric details retained as diagnostics.
"""
import argparse
from collections import Counter, defaultdict
import gzip
import hashlib
import json
from pathlib import Path
import sys
import time

if __package__ in (None, ''):
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]));__package__='sim.mw17'
from . import k_edge_fates_zx as F, cut_population_zw as Z, win_seed_zv as W
from ..results import snapshot


def maximal_prefix(S, E, Q):
    s=-1
    for n,(a,b) in enumerate(zip(E,Q)):
        if a[0]!=b[0] or W.full(S,a[1])!=W.full(S,b[1]):break
        s=n
    return s


def pair_detail(S,Q,i,j,catalog=None):
    """Catalog is authoritative; literal checklist never substitutes for it."""
    engine=Z.I.engine
    if catalog is None:catalog,g=engine.rep_pairs(S,Q,S.m)
    else:catalog,g=catalog
    eps=None if g is None else g['sign'];edges={}
    for name,n in [('i',i),('j',j)]:
        edge=dict(index=n,available=n+1<len(Q))
        if edge['available']:
            (p,t),(q,u)=Q[n:n+2];dx=q[0]-p[0];dy=q[1]-p[1]
            horizontal=dy==0 and abs(dx)==1
            edge.update(sender=Q[n],receiver=Q[n+1],horizontal=horizontal,
                direction=engine.heading(p,q),visible=engine.visible(Q,n) if horizontal else False,
                hiding_edges=engine.ray_hit(p[0]+q[0],p[1],Q) if horizontal else [],
                direction_matches_sign=eps is not None and horizontal and (dx>0)==(eps>0),
                beyond_ell=eps is not None and eps*(2*p[0]-S.ell2)>0,
                after_selected_ell=g is not None and n>g['index'],
                sender_label=S.port(t,'E' if eps==1 else 'W') if eps is not None else None)
        edges[name]=edge
    delta=None if max(i,j)>=len(Q) else (Q[j][0][0]-Q[i][0][0],Q[j][0][1]-Q[i][0][1])
    return dict(actual_REP=any(p['i']==i and p['j']==j for p in catalog),actual_ell=g,
        REP_catalog_size=len(catalog),indices=[i,j],edges=edges,i_lt_j=i<j,delta=delta,
        both_visible=all(e.get('visible') is True for e in edges.values()),
        same_direction=all(e.get('direction_matches_sign') is True for e in edges.values()),
        same_sender_label=edges['i'].get('sender_label')==edges['j'].get('sender_label') if all(e['available'] for e in edges.values()) else False,
        horizontal_metric=delta is not None and eps is not None and eps*delta[0]>=3*S.m,
        vertical_metric=delta is not None and abs(delta[1])<=3*S.m,
        threshold_3m=3*S.m)


def native_transfer(S,A,Q,i,j,old,new):
    endpoints={}
    for n in sorted({i,i+1,j,j+1}):
        a=None if n>=len(A) else (A[n][0],W.full(S,A[n][1]))
        b=None if n>=len(Q) else (Q[n][0],W.full(S,Q[n][1]))
        endpoints[str(n)]=dict(W_native=a,Q_native=b,equal=a is not None and a==b)
    oldg,newg=old['actual_ell'],new['actual_ell']
    return dict(endpoints=endpoints,all_positioned_full_endpoints_equal=all(v['equal'] for v in endpoints.values()),
        sender_labels_equal={name:old['edges'][name].get('sender_label')==new['edges'][name].get('sender_label')
            if old['edges'][name]['available'] and new['edges'][name]['available'] else False for name in ('i','j')},
        directions_equal={name:old['edges'][name].get('direction')==new['edges'][name].get('direction')
            if old['edges'][name]['available'] and new['edges'][name]['available'] else False for name in ('i','j')},
        selected_ell_sign_equal=oldg is not None and newg is not None and oldg['sign']==newg['sign'],
        interpretation='Q actual REP at literal indices can refer to different physical edges from W native')


def metadata(c):
    return {k:c[k] for k in ('leaf','i','j','k')}


def inherited_rows(S,H,calls,cs,ranks,*,seconds=30,pairs_cap=1000000):
    start=time.process_time();records=[];cap=None
    native_keys=[[(p,W.full(S,t)) for p,t in Q] for Q in H]
    roots=defaultdict(list)
    for q,key in enumerate(native_keys):roots[key[0]].append(q)
    catalogs={};details={}
    def detail(q,i,j):
        if q not in catalogs:catalogs[q]=Z.I.engine.rep_pairs(S,H[q],S.m)
        if (q,i,j) not in details:details[q,i,j]=pair_detail(S,H[q],i,j,catalogs[q])
        return details[q,i,j]
    for w,c in calls.items():
        E=W.hosts._word(c['E']);ek=[(p,W.full(S,t)) for p,t in E]
        wm=metadata(c);wd=detail(w,wm['i'],wm['j'])
        if not wd['actual_REP']:raise ValueError('ORIGINAL_W_SELECTED_PAIR_NOT_REP: '+str(w))
        for q in roots.get(ek[0],[]):
            if q==w:continue
            if time.process_time()-start>=seconds:cap='CPU_SECONDS';break
            if len(records)>=pairs_cap:cap='PAIRS';break
            # Root lookup already guarantees s>=0; full equality includes aliases.
            s=-1
            for n,(a,b) in enumerate(zip(ek,native_keys[q])):
                if a!=b:break
                s=n
            qm=metadata(calls[q]);qd=detail(q,wm['i'],wm['j'])
            i,j,k=wm['i'],wm['j'],wm['k'];delta=qm['k']-k
            row=dict(W=w,Q=q,s=s,cW=cs[w],s_le_cW=s<=cs[w],
                s_vs_cW=F.relation(s,cs[w]),s_vs_kW=F.relation(s,k),s_vs_iW=F.relation(s,i),s_vs_jW=F.relation(s,j),
                W_call=wm,Q_call=qm,kQ_minus_kW=delta,W_printed_rank=ranks[w],Q_printed_rank=ranks[q],printed_order=F.relation(ranks[w],ranks[q]),
                W_original_native_pair=wd,Q_inherited_pair=qd,
                W_pair_is_Q_selected=(i,j)==(qm['i'],qm['j']),
                E_prefix_contains_i_j_receivers=s>=j+1,
                native_pair_transfer=native_transfer(S,H[w],H[q],i,j,wd,qd),
                requested_s_ge_jW=s>=j,requested_kW_lt_s_lt_jW=k<s<j,
                s_eq_jW=s==j,s_ge_jW_plus_one=s>=j+1,
                key_increase_instance=s>=k and delta>0)
            records.append(row)
        if cap:break
    bins={}
    for name,predicate in [('s_ge_jW',lambda r:r['requested_s_ge_jW']),
                           ('s_eq_jW',lambda r:r['s_eq_jW']),
                           ('s_ge_jW_plus_one',lambda r:r['s_ge_jW_plus_one']),
                           ('kW_lt_s_lt_jW',lambda r:r['requested_kW_lt_s_lt_jW'])]:
        subset=[r for r in records if predicate(r)]
        bins[name]=dict(pairs=len(subset),kQ_minus_kW=dict(Counter(str(r['kQ_minus_kW']) for r in subset)),
            both_visible=dict(Counter(str(r['Q_inherited_pair']['both_visible']) for r in subset)),
            actual_REP=dict(Counter(str(r['Q_inherited_pair']['actual_REP']) for r in subset)),
            selected_pair=dict(Counter(str(r['W_pair_is_Q_selected']) for r in subset)))
    return dict(status='UNKNOWN_CAP' if cap else 'MEASURED',cap_reason=cap,CPU_seconds=time.process_time()-start,
        rows=records,pair_count=len(records),bins=bins,instance_count=sum(r['key_increase_instance'] for r in records),
        pair_loss_count=sum(not r['Q_inherited_pair']['actual_REP'] for r in records),
        quantified_domain='all distinct ordered W,Q with original FULL E_W/native-Q maximal positioned-full common prefix s>=0',
        caps=dict(CPU_seconds=seconds,pairs=pairs_cap))


def measure(vector,prior,**caps):
    raw=vector['raw_FULL'];S,H,calls,cs,binding=W.unpack(raw)
    ranks,status=Z.I.printed_ranks(S,Z.rank_census_view(Z.raw_census(raw),H))
    if ranks is None:raise ValueError('PRINTED_ORDER_UNAVAILABLE: '+status)
    model=Z.raw_model(raw)
    identity_model={k:model.get(k) for k in ('table_NESW','rank','seed','K','m','h','ell2','zone','code_exception_words','code_policy')}
    digest=Z.digest({'constructor':raw.get('constructor_provenance'),'physics_frame_policy':identity_model,
        'H':Z.raw_census(raw)['words'],'original_full_certificates':calls,'original_c':cs,'printed_ranks':ranks})
    if digest!=prior['source_vector_digest']:raise ValueError('505_VECTOR_DIGEST_MISMATCH')
    if cs!=dict(vector['original_own_conflicts']['__ordered_map__']):raise ValueError('505_ORIGINAL_C_MISMATCH')
    result=inherited_rows(S,H,calls,cs,ranks,**caps)
    result.update(uid=prior['uid'],source_vector_digest=digest,H=len(H),geometry=prior['geometry'],coverage=prior['coverage'])
    # Full words/model for every key-increase INSTANCE; shared once per host.
    indices={r[k] for r in result['rows'] if r['key_increase_instance'] for k in ('W','Q')}
    result['instances']=dict(model=model,constructor=raw.get('constructor_provenance'),
        natives={str(n):H[n] for n in indices},original_calls={str(n):calls[n] for n in indices},
        rows=[r for r in result['rows'] if r['key_increase_instance']],verdict='INSTANCE, LOCAL-ONLY')
    return result


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--rows',type=Path,required=True);p.add_argument('--vector-root',type=Path,action='append',required=True)
    p.add_argument('--out',type=Path,required=True);p.add_argument('--source-commit',required=True)
    p.add_argument('--seconds',type=float,default=30);p.add_argument('--pairs-cap',type=int,default=1000000)
    args=p.parse_args();Z.trusted_integer_json()
    if args.out.exists():raise FileExistsError(args.out)
    args.out.mkdir(parents=True);summary=[]
    with gzip.open(args.rows,'rt') as stream:
        for old in map(json.loads,stream):
            if old['status']!='ADMITTED':
                summary.append(dict(uid=old['uid'],status='EXCLUDED_505',prior_status=old['status']));continue
            vector,input_identity=F.load_frozen_vector(old,args.vector_root)
            result=measure(vector,old,seconds=args.seconds,pairs_cap=args.pairs_cap)
            result['vector_input']=input_identity
            result['source_commit']=args.source_commit
            name=hashlib.sha256(old['uid'].encode()).hexdigest()[:24]+'.json.gz';Z.write_json(args.out/name,result)
            summary.append({k:v for k,v in result.items() if k not in ('rows','instances')})
    Z.write_json(args.out/'summary.json',dict(source_commit=args.source_commit,source_sha256=W.source_pins(),
        rows_input_sha256=hashlib.sha256(args.rows.read_bytes()).hexdigest(),rows=summary,
        caps=dict(CPU_seconds=args.seconds,pairs=args.pairs_cap),no_generator_or_census=True,
        scope='LOCAL-ONLY original FULL frozen 505 calls; s is inclusive tile index'))
    return 0

if __name__=='__main__':raise SystemExit(main())
