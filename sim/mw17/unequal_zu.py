"""Fixed unequal-displacement attempts with measured contact/ancestor ledgers.

No search or new growth semantics: compilation and actual calls/replays are
the maintained zt path. Ancestor chains are only retained recurrence steps,
not hypothetical common multiples beyond the recorded words.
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
from . import postfork_zt as zt,shift4_zs,engine,hosts,observe
from .east_preflight_zs2 import expand
from ..results import snapshot


def build_case(base,recipe,zone):
    """Declared fifth seed is compiled separately, never used as a fake path."""
    if recipe.get('seed_blocker_completion'):
        modified=dict(base);O=hosts._word(base['paths']['O']);end=next(n for n,node in enumerate(O) if node[0]==(8,0))
        O=O[:end+1]+[(p,'ZUOLD'+str(n)) for n,p in enumerate(expand(recipe['old_tail_waypoints'])[1:])]
        modified['paths']=dict(base['paths'],O=[[p[0],p[1],t] for p,t in O]);case=zt.build(modified,recipe)
        rows=case['table_NESW'];rank=case['rank'];positions=expand(recipe['seed_waypoints']);seed=[(positions[0],'Seed')]
        for n,p in enumerate(positions[1:]):
            t='ZU_SEED'+str(n);rows[t]=[None]*4;rank[t]=len(rank);seed.append((p,t))
        for n,(a,b) in enumerate(zip(seed,seed[1:])):
            direction=engine.heading(a[0],b[0]);d='NESW'.index(direction);label='zu-seed-edge-'+str(n)
            if rows[a[1]][d] is not None or rows[b[1]][(d+2)%4] is not None:raise ValueError('declared seed port collision')
            rows[a[1]][d]=label;rows[b[1]][(d+2)%4]=label
        case['seed']=[[p[0],p[1],t] for p,t in seed];case['native_seed_parent']=base['native_seed_parent']
        priority=recipe['rank_copy_later_than_native'];at=lambda p:next(t for q,t in O if q==tuple(p))
        copy,native=at(priority['copy_old_position']),at(priority['native_old_position'])
        low,high=sorted((rank[copy],rank[native]));rank[copy],rank[native]=high,low
        case['seed_completion_scope']='Declared connected multi-tile LOCAL seed, not frozen-frame cross seed'
        case['rank_completion']=dict(priority,copy_type=copy,native_type=native,copy_rank=rank[copy],native_rank=rank[native])
        case['K']=len({tuple(row) for row in rows.values()});case['native_word']=case['paths']['O']
    else:case=zt.build(base,recipe)
    case['id']='UNEQUAL-'+recipe['id'];case['zone']=recipe.get('zone',zone)
    return case


def occupants(S,position,P,F,Q,j):
    """Preserve all memberships; a copied reference index is not native P."""
    return {'position':position,'seed':S.seed.get(position),
        'P':[{'index':n,'type':t,'fullrow':S.types[t],'in_native_call_prefix':n<=j,
              'relative_to_tested_j':'BEFORE' if n<j else 'AT' if n==j else 'AFTER'} for n,(p,t) in enumerate(P) if p==position],
        'old_F':[{'index':n,'type':t,'fullrow':S.types[t]} for n,(p,t) in enumerate(F) if p==position],
        'current_word':[{'index':n,'type':t,'fullrow':S.types[t],'phase':'NATIVE_PREFIX' if n<=j else 'PUMP_COPY'} for n,(p,t) in enumerate(Q) if p==position]}


def recurrence_chain(S,word,index,pair):
    """Follow only actual earlier fulltype-equal, translated stored nodes."""
    L=pair['j']-pair['i'];delta=tuple(pair['delta']);result=[]
    if L<=0:return {'status':'UNSUPPLIED_NONPOSITIVE_PERIOD','nodes':result}
    if not 0<=index<len(word):return {'status':'UNSUPPLIED_INDEX','nodes':result}
    n=index;depth=0
    while True:
        result.append({'index':n,'position':word[n][0],'type':word[n][1],'depth':depth,
            'phase':'NATIVE_PREFIX' if n<=pair['j'] else 'PUMP_COPY'})
        if n<=pair['j']:return {'status':'REACHED_NATIVE_PREFIX','nodes':result}
        earlier=n-L
        if earlier<0 or word[earlier][0]!=engine.sub(word[n][0],delta) or not observe._type_equal(S,word[earlier][1],word[n][1]):
            return {'status':'UNSUPPLIED_RECURRENCE_NOT_VERIFIED','nodes':result}
        n=earlier;depth+=1


def target_ledger(S,row,P,target):
    old=row.get('calls',{}).get('old',{}).get('certificate',{});oldpair=row['model']['designated_pairs']['old']
    pair=row['model']['designated_pairs']['current'];j=pair['j'];F=row.get('old_replay',{}).get('retained_word',[])
    diagnostic=row.get('formal_P3_diagnostic',{});Q=diagnostic.get('word',[])
    dO=tuple(oldpair['delta']);dP=tuple(pair['delta'])
    positions={'target':target,'minus_current_delta':engine.sub(target,dP),'minus_old_delta':engine.sub(target,dO)}
    out={'positions':{name:occupants(S,p,P,F,Q,j) for name,p in positions.items()},'unequal_displacements':dO!=dP,
        'old_leaf':old.get('leaf'),'old_actual_cutoff':old.get('k'),'current_actual_cutoff':row.get('actual_cutoff'),
        'old_target_membership':[{'index':r,'type':t,'phase':'NATIVE_PREFIX' if old.get('k') is not None and r<=old['k'] else 'COPIED_SUFFIX'} for r,(p,t) in enumerate(F) if p==target],
        'current_target_included_indices':[n for n,(p,t) in enumerate(Q) if p==target],
        'current_target_is_excluded_proposal':diagnostic.get('proposal',[None])[0]==target,
        'current_provenance_scope':diagnostic.get('admission_scope','UNSUPPLIED_NO_PUMP'),
        'old_ancestor_chains':[],'current_ancestor_chains':[]}
    if old.get('leaf')=='P4':
        out['old_ancestor_chains']=[recurrence_chain(S,F,r,oldpair) for r,(p,t) in enumerate(F) if p==target and r>old['k']]
    out['current_ancestor_chains']=[recurrence_chain(S,Q,n,pair) for n,(p,t) in enumerate(Q) if p==target and n>j]
    common=[]
    for a in out['old_ancestor_chains']:
        for b in out['current_ancestor_chains']:
            for x in a['nodes']:
                for y in b['nodes']:
                    if x['depth']>0 and y['depth']>0 and x['position']==y['position']:
                        common.append({'position':x['position'],'old_depth':x['depth'],'current_depth':y['depth'],
                            'old_index':x['index'],'current_index':y['index'],'fulltype_agreement':observe._type_equal(S,x['type'],y['type'])})
    out['iterated_ancestor_observation']={'status':'WITNESSED_COMMON_RECORDED_ANCESTOR' if common else 'NONE_IN_RECORDED_CHAINS' if out['old_ancestor_chains'] and out['current_ancestor_chains'] else 'UNSUPPLIED_CHAIN_PROVENANCE',
        'common_nodes':common,'scope':'only supported finite stored chains; no unobserved algebraic multiples'}
    return out


def enrich(case,row,target):
    S=shift4_zs.system(case);P=hosts._word(case['paths']['P']);F=row.get('old_replay',{}).get('retained_word',[])
    row['declared_target']=target_ledger(S,row,P,target)
    replay=row.get('formal_P3_diagnostic',{}).get('historical_replay',{})
    events=[e for e in replay.get('events',[]) if any(p==e.get('position') for p,t in F)]
    def owner(e):
        pos=e['position'];return {'request_index':e['index'],'position':pos,'action':e['action'],
            'requested_type':e.get('requested_type'),'owner_type':e.get('owner_type'),
            'old_F_indices':[r for r,(p,t) in enumerate(F) if p==pos],
            'P_indices':[n for n,(p,t) in enumerate(P) if p==pos]}
    row['first_old_F_contact']=owner(events[0]) if events else None
    j=case['designated_pairs']['current']['j'];oldk=row.get('calls',{}).get('old',{}).get('certificate',{}).get('k')
    after=next((e for e in events if e['index'] is not None and e['index']>j),None)
    copied=next((e for e in events if oldk is not None and any(p==e.get('position') and r>oldk for r,(p,t) in enumerate(F))),None)
    row['first_old_F_contact_after_current_j']=owner(after) if after else None
    row['first_old_copied_suffix_contact']=owner(copied) if copied else None
    wrong=next((e for e in events if e['action']=='WRONG_OWNER'),None)
    row['first_old_F_wrong_owner']=owner(wrong) if wrong else None
    row['historical_contact_scope']=row.get('formal_P3_diagnostic',{}).get('admission_scope','UNSUPPLIED_NATIVE_OR_OLD_CALL_FAILURE')
    stop=replay.get('stop');row['first_terminal_historical_stop']=None if stop is None else owner(stop)
    if wrong:row['measured_wrong_owner_target_ledger']=target_ledger(S,row,P,wrong['position'])
    row['declared_target_is_not_measured_stop_inference']=True
    return row


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--out',required=True);p.add_argument('--seconds',type=float,default=480);p.add_argument('--wall-seconds',type=float,default=540);a=p.parse_args()
    root=Path(__file__).resolve().parents[2];folder=root/'sim/fixtures/hosts';specpath=folder/'unequal_attempts_zu.json';spec=json.loads(specpath.read_text());basebytes=(folder/spec['base_fixture']).read_bytes()
    if hashlib.sha256(basebytes).hexdigest()!=spec['base_sha256']:raise ValueError('SHIFT base pin mismatch')
    target=Path(a.out)
    if target.exists():raise ValueError('refusing receipt overwrite')
    target.parent.mkdir(parents=True,exist_ok=True);base=json.loads(basebytes);started=time.process_time()
    out={'status':'UNKNOWN_IN_PROGRESS','source_commit':subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip(),
        'driver_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'recipes_sha256':hashlib.sha256(specpath.read_bytes()).hexdigest(),'attempts':[]}
    def save():target.write_text(json.dumps(snapshot(out),sort_keys=True,indent=2)+'\n')
    def stop(signum,frame):raise RuntimeError('UNKNOWN_WALL_DEADLINE')
    signal.signal(signal.SIGALRM,stop);signal.setitimer(signal.ITIMER_REAL,a.wall_seconds);save()
    try:
        for recipe in spec['attempts']:
            if time.process_time()-started>=a.seconds:break
            out['active_attempt']=recipe['id'];save()
            try:
                case=build_case(base,recipe,spec['zone'])
                if tuple(case['designated_pairs']['current']['delta'])==tuple(case['designated_pairs']['old']['delta']):raise ValueError('equal displacement forbidden in zu')
                row=enrich(case,zt.attempt(case,deadline=started+a.seconds),tuple(recipe['target']))
            except (ValueError,KeyError,TypeError,RuntimeError,AssertionError,IndexError,MemoryError) as error:
                row={'id':recipe['id'],'status':'UNKNOWN','error':type(error).__name__+': '+str(error)}
                out['attempts'].append(row);save()
                if 'UNKNOWN_WALL_DEADLINE' in str(error):break
                continue
            out['attempts'].append(row);save()
        out.update(status=zt.aggregate_status(out['attempts'],len(spec['attempts'])),cpu_seconds=time.process_time()-started);save()
    finally:signal.setitimer(signal.ITIMER_REAL,0)


if __name__=='__main__':main()
