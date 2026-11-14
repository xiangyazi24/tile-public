"""Four fixed post-fork copy-offset variants, preserving the accepted control.

The local face compiler preserves inherited positive faces for retained types
and applies declared global type aliases before adding the new native edges.
Pair glue names are both a; no artificial a/b naming contradiction is used.
All physical/call/closure decisions remain in existing maintained routines.
"""
import argparse
import hashlib
import json
from pathlib import Path
import signal
import subprocess
import sys
import time
if __package__ in (None,''):
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]));__package__='sim.mw17'
from . import engine,hosts,observe,shift4_zs,postfork_zt as zt,unequal_zu as zu,nonp4_zu4
from .east_preflight_zs2 import expand
from ..results import snapshot


def build(base,recipe):
    O=hosts._word(base['paths']['O']);oldP=hosts._word(base['paths']['P']);end=next(n for n,(p,t) in enumerate(oldP) if p==(8,0))
    overrides={tuple(map(int,p.split(','))):t for p,t in recipe['types_at'].items()}
    P=oldP[:end+1]+[(p,overrides.get(p,'ZV'+str(n))) for n,p in enumerate(expand(recipe['waypoints'])[1:])]
    seed=hosts._word(base['seed']);aliases={'C047':'Portal'} if recipe['alias_old_first_to_portal'] else {}
    apply=lambda A:[(p,aliases.get(t,t)) for p,t in A]
    O,P,seed=map(apply,(O,P,seed));names=list(dict.fromkeys(t for p,t in seed+O+P));parent={(t,d):(t,d) for t in names for d in range(4)};used=set()
    def find(a):
        while parent[a]!=a:parent[a]=parent[parent[a]];a=parent[a]
        return a
    def union(a,b):
        ra,rb=find(a),find(b)
        if ra!=rb:parent[rb]=ra
    existing={}
    for t,row in base['table_NESW'].items():
        mapped=aliases.get(t,t)
        if mapped not in names:continue
        for d,label in enumerate(row):
            if label is not None:
                face=(mapped,d);used.add(face)
                if label in existing:union(face,existing[label])
                else:existing[label]=face
    for A in (seed,[seed[0]]+O,[seed[0]]+P):
        for a,b in zip(A,A[1:]):
            d='NESW'.index(engine.heading(a[0],b[0]));x,y=(a[1],d),(b[1],(d+2)%4);union(x,y);used.update((x,y))
    oi,oj=[next(n for n,(p,t) in enumerate(O) if p==pos) for pos in ((0,0),(6,0))]
    pi,pj=[next(n for n,(p,t) in enumerate(P) if p==pos) for pos in ((0,0),tuple(recipe['cutoff']))]
    labels={find((O[oi][1],1)):'a'};labels[find((P[pj][1],1))]='a'
    rows={t:[None]*4 for t in names}
    for t in names:
        for d in range(4):
            if (t,d) in used:
                root=find((t,d));labels.setdefault(root,'zv-private-'+str(len(labels)));rows[t][d]=labels[root]
    triple=lambda A:[[p[0],p[1],t] for p,t in A]
    case=dict(base);case.update(id='ZV-'+recipe['id'],table_NESW=rows,rank={t:n for n,t in enumerate(names)},seed=triple(seed),
        K=len({tuple(row) for row in rows.values()}),paths={'O':triple(O),'P':triple(P)},
        global_type_aliases=aliases,recipe=recipe,scope='fixed local seed/words; neither actual-H nor frozen-frame admission')
    case['designated_pairs']={'old':{'i':oi,'j':oj,'delta':[6,0]},'current':{'i':pi,'j':pj,'delta':list(engine.sub(P[pj][0],P[pi][0]))}}
    return case


def enrich(case,row):
    current=row.get('calls',{}).get('current',{}).get('certificate',{});replay=row.get('current_historical_replay',{});stop=replay.get('stop')
    P=hosts._word(case['paths']['P']);j=case['designated_pairs']['current']['j']
    actual_k=row.get('actual_cutoff',current.get('k'))
    offset=None if not stop or stop.get('index') is None else stop['index']-j
    row['first_wrong_tested_j_offset']=offset if stop and stop['action']=='WRONG_OWNER' else None
    row['actual_first_wrong_copy_offset']=row['first_wrong_tested_j_offset'] if current.get('leaf')=='P4' else None
    row['actual_offset_at_least_two']=None if row['actual_first_wrong_copy_offset'] is None else row['actual_first_wrong_copy_offset']>=2
    row['current_call_is_not_fabricated_P4']=current.get('leaf')
    if stop:row['P_presence_at_first_terminal_stop']=[{'index':n,'type':t,'in_tested_j_prefix':n<=j,
        'in_actual_native_prefix':None if actual_k is None else n<=actual_k} for n,(p,t) in enumerate(P) if p==stop['position']]
    row['all_zv_target_fields']=row.get('all_target_fields') is True and row['actual_offset_at_least_two'] is True
    row['actual_k_vs_tested_j']={'actual_k':actual_k,'tested_j':j}
    return row


def baseline_k3(accepted):
    """Literal C3 fields against the ACCEPTED H2 P4, not closed old P8a k."""
    raw=accepted['attempts'][4];S=shift4_zs.system(raw['model']);O=hosts._word(raw['model']['paths']['O'])
    c=raw['calls']['old']['certificate'];E=hosts._word(c['E']);C=hosts._word(raw['installed_H']['words']['C3'])
    r=next((n for n,(a,b) in enumerate(zip(E,C)) if a[0]!=b[0] or not observe._type_equal(S,a[1],b[1])),min(len(E),len(C)))-1
    ref=E[r+1] if r+1<len(E) else (tuple(c['z'][0]),c['z'][1]);hin=engine.heading(C[r-1][0],C[r][0]);d=engine.heading(C[r][0],C[r+1][0]);dr=engine.heading(C[r][0],ref[0])
    k=c['k'];g=engine.ell_glue(C,S.ell2);go=engine.ell_glue(O,S.ell2)
    return {'source_scope':'reused accepted H2 old P4 and admitted C3, no fresh call search',
        'old_pair':{'i':c['i'],'j':c['j']},'family_cutoff':k,'closed_old_P8a_cutoff_is_distinct':raw['closed_calls']['O']['calls'][0]['certificate']['k'],
        'old_reference_length':len(E),'shared_fulltype_reference_tiles':r+1,'departure_index':r,
        'incoming':hin,'candidate_direction':d,'reference_direction':dr,'reference_successor':ref,
        'epsilon_priority_ranks':[engine.turn_rank(hin,d,c['eps']),engine.turn_rank(hin,dr,c['eps'])],
        'priority_departure':engine.later(hin,d,dr,c['eps']),
        'old_cutoff_hiding_edges':engine.ray_hit(O[k][0][0]+O[k+1][0][0],O[k][0][1],C),
        'selected_ell':g,'selected_edge_matches_old':g is not None and go is not None and C[g['index']:g['index']+2]==O[go['index']:go['index']+2],
        'native_validation':hosts.native_validation(S,C),'first_height':observe._first_h_membership(S,C),
        'simple':len({p for p,t in C})==len(C),'C3_tiles':len(C)}


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--out',required=True);p.add_argument('--seconds',type=float,default=480);p.add_argument('--wall-seconds',type=float,default=540);a=p.parse_args();root=Path(__file__).resolve().parents[2]
    specpath=root/'sim/fixtures/hosts/receiver_offset_zv.json';spec=json.loads(specpath.read_text());raw=nonp4_zu4.load_pinned(root,spec['base_receipt']);accepted=json.loads(raw);base=accepted['attempts'][4]['model'];target=Path(a.out)
    if target.exists():raise ValueError('refusing receipt overwrite')
    target.parent.mkdir(parents=True,exist_ok=True);started=time.process_time();out={'status':'UNKNOWN_IN_PROGRESS','source_commit':subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip(),
        'driver_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'recipe_sha256':hashlib.sha256(specpath.read_bytes()).hexdigest(),
        'accepted_offset1_control':spec['base_receipt'],'baseline_C3_K3':baseline_k3(accepted),'attempts':[]}
    def save():target.write_text(json.dumps(snapshot(out),sort_keys=True,indent=2)+'\n')
    def stop(signum,frame):raise RuntimeError('UNKNOWN_WALL_DEADLINE')
    signal.signal(signal.SIGALRM,stop);signal.setitimer(signal.ITIMER_REAL,a.wall_seconds);save()
    try:
        for recipe in spec['attempts']:
            if time.process_time()-started>=a.seconds:break
            out['active_attempt']=recipe['id'];save()
            try:case=build(base,recipe);row=enrich(case,zt.attempt(case,deadline=started+a.seconds))
            except (ValueError,KeyError,TypeError,RuntimeError,AssertionError,IndexError,MemoryError) as error:
                row={'id':recipe['id'],'status':'UNKNOWN','error':type(error).__name__+': '+str(error)};out['attempts'].append(row);save()
                if 'UNKNOWN_WALL_DEADLINE' in str(error):break
                continue
            out['attempts'].append(row);save()
        out.update(status=zt.aggregate_status(out['attempts'],len(spec['attempts'])),CPU_seconds=time.process_time()-started);save()
    finally:signal.setitimer(signal.ITIMER_REAL,0)


if __name__=='__main__':main()
