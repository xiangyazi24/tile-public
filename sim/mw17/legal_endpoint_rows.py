"""Connected seed endcaps for a complete-old endpoint P8a row.

Only original blank SEED faces gain bonds. Native path profiles and all old
positive glue equalities are preserved. Blocking one saved word is measured
separately from the shared whole-assembly confinement query.
"""
import argparse,copy,gzip,hashlib,json,resource,signal,subprocess,sys,time
from pathlib import Path
if __package__ in (None,''):
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]));__package__='sim.mw17'
def source_manifest():
    return {str(p):hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(Path(__file__).resolve().parents[1].rglob('*.py'))}
BOOT=source_manifest()
from . import actual_history,closure,complete_old_rows,engine,hosts,shift4_zs
from ..core import replay_literal
from ..results import snapshot,digest
BASE=Path(__file__).resolve().parents[1]/'fixtures/hosts/carrier-rows/460-P12.json'
VARIANTS=('endcap','right-wall')


def repair_host(variant='endcap'):
    """Two fixed connected seed repairs; the inherited above-h seed is explicit."""
    if variant not in VARIANTS:raise ValueError('unsupported fixed recipe')
    raw=BASE.read_bytes();model=json.loads(raw);out=copy.deepcopy(model)
    top=-2 if variant=='endcap' else 4
    chain=[(15,-4),(16,-4)]+[(16,y) for y in range(-3,top+1)]
    seed={(x,y):t for x,y,t in out['seed']};table=out['table_NESW'];used={g for r in table.values() for g in r if g is not None}
    for n,p in enumerate(chain[1:]):
        if p in seed:raise ValueError('new blocker overlaps original seed')
        typ='EndpointSeed'+str(n)
        if typ in table:raise ValueError('new seed type name collision')
        table[typ]=[None]*4;out['rank'][typ]=len(out['rank']);seed[p]=typ;out['seed'].append([*p,typ])
    for n,(p,q) in enumerate(zip(chain,chain[1:])):
        d='NESW'.index(engine.heading(p,q));opposite=(d+2)%4
        a,b=table[seed[p]],table[seed[q]]
        glue=a[d]
        if glue is None:
            glue='EndpointSeedBond'+str(n)
            if glue in used:raise ValueError('private seed glue already exists')
            used.add(glue);a[d]=glue
        if b[opposite] is not None and b[opposite]!=glue:raise ValueError('seed receiver face conflict')
        b[opposite]=glue
    for typ,row in model['table_NESW'].items():
        for d,glue in enumerate(row):
            if glue is not None and out['table_NESW'][typ][d]!=glue:raise AssertionError('old positive face changed')
    for path in model['paths'].values():
        for x,y,t in path:
            if table[t]!=model['table_NESW'][t]:raise AssertionError('native word full type changed')
    out.update(id='461-P'+str(VARIANTS.index(variant)+1),K=len({tuple(r) for r in table.values()}),
               scope='LOCAL_ONLY connected endpoint seed repair; original native full types preserved; no confinement/frame claim')
    out['design'].update(repair=variant,added_seed_chain=[list(p) for p in chain],
        repair_scope='New seed cells only; inherited cap y6 above h5 retained and reported',
        saved_escape_intercept=[16,-2],original_positive_faces_preserved=True,
        native_full_types_preserved=True,source_comparator='460-P12')
    out['provenance'].update(base_fixture=str(BASE.name),base_fixture_sha256=hashlib.sha256(raw).hexdigest(),
        builder='sim/mw17/legal_endpoint_rows.py:repair_host')
    return out


def saved_east_ray(model):
    """Literal old escape formula, not a new escape search or assumed current call."""
    P=hosts._word(model['paths']['P']);prefix=P[:10]
    private=hosts._word(model['paths']['P'])[13:20]
    shifted=[(engine.sub(p,(3,0)),t) for p,t in private]
    return prefix+shifted+[((x,-2),('C','E2','J')[(x-8)%3]) for x in range(8,18)]


def describe(model):
    return {'name':model['id'],'types':model['table_NESW'],'rank':model['rank'],
      'seed':{str(x)+','+str(y):t for x,y,t in model['seed']},
      **{k:model[k] for k in ('m','h','ell2','zone')}}


def path_boundary(S,*,node_cap=20000,seconds=1):
    """All-root positive simple paths to death/first exit, with no interior h stop.

    At temperature1 every first outside production tile has a positive simple
    ancestry path from the full seed. Thus COMPLETE with no exit is a boundary
    certificate, not a complete whole-assembly graph. The original system and
    zone are unchanged; only a shallow observer copy gets an unreachable height.
    """
    if S.box is None or S.physical_system.temperature!=1:
        return {'status':'UNKNOWN_UNSUPPORTED_BOUNDARY_MODEL'}
    if any(not S.inbox(p) for p in S.seed):
        return {'status':'SEED_ALREADY_OUTSIDE','seed_outside':next(p for p in S.seed if not S.inbox(p))}
    view=copy.copy(S);view.h=S.box[3]+1
    assert view.physical_system is S.physical_system and view.types is S.types and view.seed is S.seed
    census=actual_history.local_first_height(view,node_cap=node_cap,seconds=seconds,max_words=2000)
    out={'status':'UNKNOWN_PATH_BOUNDARY_CAP','original_h':S.h,'observer_sentinel_h':view.h,
         'zone_box':S.box,'physical_system_identity_same':True,'seed_and_table_identity_same':True,
         'path_census':census,'scope':'all-root all-simple-path boundary only, NOT assembly-graph completeness or original first-h catalog'}
    if census['status']!='COMPLETE_LOCAL_H':return out
    if census['zone_cut_prefixes']==0:
        return dict(out,status='COMPLETE_PATH_BOUNDARY_NO_EXIT',
                    production_boundary_verdict='CONFINED_BY_TEMPERATURE_ONE_ANCESTRY')
    # The maintained System.census supplies literal first-exit words; no new DFS.
    try:_,escapes,_,_,_=view.census(cap=node_cap,stop_on_zone_exit=True)
    except RuntimeError as error:return dict(out,status='UNKNOWN_EXIT_WITNESS_CAP',error=str(error))
    if not escapes:return dict(out,status='UNKNOWN_EXIT_WITNESS_UNSUPPLIED')
    word=escapes[0]['path'];replay=replay_literal(S.physical_system,word)
    checked=replay['stop'] is None and all(S.inbox(p) for p,t in word[:-1]) and not S.inbox(word[-1][0])
    return dict(out,status='CHECKED_PATH_EXIT' if checked else 'UNKNOWN_EXIT_VALIDATION',
                production_boundary_verdict='ESCAPE' if checked else 'UNKNOWN',
                first_outside_word=word,literal_replay=replay)


def _canonical(S):
    reps={}
    for t in sorted(S.types,key=lambda t:(S.rank[t],t)):reps.setdefault(tuple(S.types[t][d] for d in 'NESW'),t)
    return lambda t:reps[tuple(S.types[t][d] for d in 'NESW')]


def deviation_boundary(S,P,*,node_cap=2000000,seconds=60,stop_at_first=True):
    """The all-root path boundary of path_boundary, ordered by first deviation from P.

    Every positive simple seed-rooted path equals P[0..a] followed by a first
    tile other than P[a+1] (a=-1: another seed root), or is a prefix of P. The
    subtrees are explored in increasing a, each to death or first exit, with no
    interior h stop. The first exit found is the production leaving the zone
    whose ancestry departs from P earliest. Box and callable zones (flipped L)
    are both supported; a cap leaves UNKNOWN, never a certificate.
    """
    start=time.process_time();can=_canonical(S);P=[(tuple(p),t) for p,t in P]
    replay=replay_literal(S.physical_system,P)
    out={'status':'UNKNOWN_IN_PROGRESS','P_tiles':len(P),'P_literal_stop':replay['stop'],
         'scope':'all-root all-simple-path boundary ordered by deviation from P; temperature one; not an assembly graph'}
    if replay['stop'] is not None:return dict(out,status='UNKNOWN_P_NOT_PRODUCIBLE')
    if any(not S.inbox(p) for p in S.seed):return dict(out,status='SEED_ALREADY_OUTSIDE')
    key=[(p,can(t)) for p,t in P];used=set(S.seed);nodes=0;points=0;sizes=[];exits=[];status=None
    order=lambda n:(n[0],S.rank[n[1]])
    for a in range(-1,len(P)):
        if a>=0:
            p,t=P[a]
            if not S.inbox(p):
                exits.append({'deviation_index':a,'P_itself':True,'word':P[:a+1]});status='EXIT'
                if stop_at_first:break
            used.add(p);succ={(q,can(u)) for q,u in S.successors(P[a]) if q not in used}
        else:
            succ={(q,can(u)) for parent,(q,u) in S.seed_starts() if q not in used}
        alt=sorted(succ-({key[a+1]} if a+1<len(P) else set()),key=order)
        if alt:points+=1
        for root in alt:
            branch=[root];bused={root[0]};stack=[None];size=0
            while stack:
                if nodes>=node_cap or time.process_time()-start>=seconds:status='CAP';break
                if stack[-1] is None:
                    nodes+=1;size+=1;q,u=branch[-1]
                    if not S.inbox(q):
                        exits.append({'deviation_index':a,'P_itself':False,'word':P[:a+1]+list(branch)})
                        stack[-1]=iter(())
                        if stop_at_first:status='EXIT';break
                    else:
                        nxt={(r,can(w)) for r,w in S.successors(branch[-1]) if r not in used and r not in bused}
                        stack[-1]=iter(sorted(nxt,key=order))
                n=next(stack[-1],None)
                if n is None:stack.pop();bused.discard(branch.pop()[0]);continue
                branch.append(n);bused.add(n[0]);stack.append(None)
            sizes.append({'deviation_index':a,'root':root,'nodes':size})
            if status=='CAP' or (status=='EXIT' and stop_at_first):break
        if status=='CAP' or (status=='EXIT' and stop_at_first):break
    out.update(nodes=nodes,deviation_points=points,largest_subtrees=sorted(sizes,key=lambda r:-r['nodes'])[:5],
               cpu_seconds=time.process_time()-start,caps={'nodes':node_cap,'cpu_seconds':seconds})
    if status=='CAP':return dict(out,status='UNKNOWN_DEVIATION_BOUNDARY_CAP',exits_before_cap=len(exits))
    if not exits:return dict(out,status='COMPLETE_DEVIATION_BOUNDARY_NO_EXIT',
                             production_boundary_verdict='CONFINED_BY_TEMPERATURE_ONE_ANCESTRY')
    first=exits[0];word=first['word'];rep=replay_literal(S.physical_system,word)
    ok=rep['stop'] is None and all(S.inbox(p) for p,t in word[:-1]) and not S.inbox(word[-1][0])
    return dict(out,status='CHECKED_FIRST_EXIT' if ok else 'UNKNOWN_EXIT_VALIDATION',
                production_boundary_verdict='ESCAPE' if ok else 'UNKNOWN',exits_found=len(exits),
                first_exit={'deviation_index':first['deviation_index'],'P_itself':first['P_itself'],
                            'tiles':len(word),'last':word[-1],'branch_tiles':len(word)-first['deviation_index']-1,
                            'frontier_x_at_deviation':max([p[0] for p,t in P[:first['deviation_index']+1]] or [None]),
                            'pump':branch_pump(S,P,first['deviation_index'],word)},
                first_outside_word=word,literal_replay_stop=rep['stop'])


def branch_pump(S,P,a,word):
    """Translate structure of a deviating branch: for each P donor of its first tile's
    full type, the offset v and how long the branch stays the v-translate of P."""
    can=_canonical(S);B=word[a+1:]
    if not B:return None
    q,u=B[0];rows=[]
    for s,(p,t) in enumerate(P):
        if can(t)!=can(u) or s==a+1:continue
        v=engine.sub(q,p);n=0
        while n<len(B) and s+n<len(P) and B[n][0]==engine.add(P[s+n][0],v) and can(B[n][1])==can(P[s+n][1]):n+=1
        rows.append({'donor_index':s,'donor_site':list(p),'offset':list(v),'translate_tiles':n,
                     'direction':'forward' if s<=a else 'backward'})
    best=max(rows,key=lambda r:(r['translate_tiles'],-abs(r['offset'][0])-abs(r['offset'][1])),default=None)
    return {'first_branch_tile':[list(q),u],'donors':len(rows),'best':best,
            'branch_fully_translate':None if best is None else best['translate_tiles']==len(B)}


def measure(model,checkpoint=lambda r:None):
    S=shift4_zs.system(model);out={'id':model['id'],'model_sha256':digest(model),'status':'UNKNOWN_IN_PROGRESS'}
    ray=saved_east_ray(model);literal=replay_literal(S.physical_system,ray)
    out['saved_escape_block']={'word':ray,'literal_replay':literal,'scope':'this exact previously escaping word only'};checkpoint(out)
    # Independent shared whole-assembly exploration, including branches above h.
    out['production']=closure.enumerate_productions(describe(model),require_frame=False,
        states_cap=5000,edges_cap=25000,tiles_cap=256,seconds=2,validation_seconds=2,internal_computation=True)
    checkpoint(out)
    out['path_boundary']=path_boundary(S);checkpoint(out)
    out['endpoint_audit']=complete_old_rows.audit_model(model,
        {'census_seconds':1,'call_seconds':2,'phase_seconds':2,'ledger_search_seconds':.5},
        checkpoint=lambda r:checkpoint(dict(out,endpoint_audit=r)))
    out['status']='MEASURED_BOUNDED_LOCAL_REPAIR'
    checkpoint(out);return out


class Deadline(BaseException):pass


def main(argv=None):
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--host',required=True);p.add_argument('--out',required=True)
    p.add_argument('--source-commit',required=True);p.add_argument('--probe',action='store_true');a=p.parse_args(argv)
    target=Path(a.out)
    if target.exists():raise SystemExit('refusing overwrite')
    model=hosts.load_case3_host(a.host);before=source_manifest();started=time.process_time()
    rec={'source_commit':a.source_commit,'source_mode':'EXPLORATORY_WORKTREE' if a.probe else 'GREEN_OWN_SOURCE',
      'source_before_import':BOOT,'source_before':before,'input_sha256':hashlib.sha256(Path(a.host).read_bytes()).hexdigest()}
    def save(result):rec['result']=snapshot(result);target.write_text(json.dumps(rec,sort_keys=True,default=str)+'\n')
    def deadline(*args):raise Deadline('CPU_OR_WALL_LIMIT')
    resource.setrlimit(resource.RLIMIT_CPU,(8,10));signal.signal(signal.SIGXCPU,deadline)
    signal.signal(signal.SIGALRM,deadline);signal.alarm(45)
    try:measure(model,save)
    except Deadline as error:rec.setdefault('result',{})['status']='UNKNOWN_PROCESS_CAP';rec['error']=str(error)
    except Exception as error:rec.setdefault('result',{})['status']='UNKNOWN_API_ERROR';rec['error']=type(error).__name__+': '+str(error)
    finally:
        signal.alarm(0);rec['cpu_seconds']=time.process_time()-started;rec['source_after']=source_manifest()
        rec['status']='INVALIDATED_SOURCE_CHANGE' if not BOOT==before==rec['source_after'] else rec.get('result',{}).get('status','UNKNOWN')
        raw=(json.dumps(rec,sort_keys=True,default=str)+'\n').encode()
        if len(raw)>1048576:
            packed=gzip.compress(raw,mtime=0);assert gzip.decompress(packed)==raw;target=target.with_suffix(target.suffix+'.gz');target.write_bytes(packed)
            # Keep prior raw checkpoints recoverably out of the receipt commit set.
            if Path(a.out).exists():Path(a.out).rename(Path(a.out).with_suffix('.checkpoint-uncommitted'))
            target.with_suffix(target.suffix+'.binding.json').write_text(json.dumps({'decoded_bytes':len(raw),'decoded_sha256':hashlib.sha256(raw).hexdigest(),'gzip_sha256':hashlib.sha256(packed).hexdigest()},sort_keys=True)+'\n')
        else:target.write_bytes(raw)
    return 0
if __name__=='__main__':raise SystemExit(main())
