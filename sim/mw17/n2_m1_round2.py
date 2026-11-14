"""Bounded purpose-designed M1 round-two constructions and physical checks."""
import argparse
import gzip
import json
import subprocess
from pathlib import Path
from ..core import validate_word
from . import engine,harness,premises,zone_admission,observe
from . import n2_m1_construct as old,n2_pair_exhaust as exhaustive


def walk(corners):
    result=[tuple(corners[0])]
    for q in corners[1:]:result+=old._line(result[-1],tuple(q))
    return result


def compile_paths(name,H,K,repeats,m=8,N=16):
    """Compile shared sites to agreeing types; displayed K is not an installed F."""
    paths=dict(H=H,K=K);sites=sorted(set(H)|set(K))
    names={p:'R2T'+str(i) for i,p in enumerate(sites)}
    rows={names[p]:[None]*4 for p in sites}
    edges=sorted({tuple(sorted((a,b))) for P in paths.values() for a,b in zip(P,P[1:])})
    for n,(a,b) in enumerate(edges):
        f='NESW'.index(engine.heading(a,b))
        rows[names[a]][f]='R2g'+str(n);rows[names[b]][(f+2)%4]='R2g'+str(n)
    for label,pair in repeats.items():
        for a in pair:
            rows[names[a]][1]=label;rows[names[(a[0]+1,a[1])]][3]=label
    d=dict(name=name,types=rows,rank={t:i for i,t in enumerate(rows)},seed={'0,0':names[(0,0)]},m=m,h=10*m,ell2=3,
           zone=dict(kind='flippedL',m=m,N=N),generator=dict(family='purpose-designed-M1-round2',
           displayed_carrier_only=True,repeats=repeats,paths=paths))
    return d,{n:[(p,names[p]) for p in P[1:]] for n,P in paths.items()}


def designs():
    """Twenty-one named ideas, with no mutations or random parameter sweep."""
    r=7;x=112;a=32;b=72
    prefix=[(0,0),(2,0),(2,r),(18,r),(18,15),(x,15),(x,-1),(a,-1),(a,-6),(b,-6)]
    K=walk([(0,0),(2,0),(2,r),(136,r),(136,80)])
    reps={'R2REP':[(33,-6),(57,-6)]}
    def emit(tag,corners,note,carrier=K):
        d,w=compile_paths('M1R2-'+tag,walk(corners),carrier,reps)
        d['generator']['design_reason']=note;return d,w
    yield emit('west-return-above',prefix+[(b,-4),(26,-4),(26,r),(26,14),(88,14),(88,0),(136,0),(136,80)],
               'West return above pair, reentry west of descent: tests descent crossing.')
    yield emit('east-return-above',prefix+[(b,-4),(40,-4),(40,r),(40,14),(88,14),(88,0),(136,0),(136,80)],
               'Reentry east of descent but west of x: tests north return versus west approach.')
    yield emit('wide-west-return-below',prefix+[(b,-8),(26,-8),(26,r),(26,14),(88,14),(88,0),(136,0),(136,80)],
               '40-column eastward detour returns below pair: visibility control.')
    beyond=prefix+[(120,-6),(120,11),(40,11),(40,r),(40,0),(58,0),(58,9),(136,9),(136,80)]
    yield emit('past-exit-above-return',beyond,
               'Rise east of x and return west above K: tests exit from return pocket to arm.')
    bend=walk([(0,0),(2,0),(2,r),(50,r),(50,-7),(108,-7),(108,r),(136,r),(136,80)])
    yield emit('bent-K-lower-shelf',beyond,
               'Carrier closure dips below REP row, outside straight-carrier clear-ray argument.',bend)
    hook=walk([(0,0),(2,0),(2,r),(46,r),(46,-7),(124,-7),(124,13),(132,13),(132,r),(136,r),(136,80)])
    yield emit('bent-K-outer-hook',beyond,
               'Carrier hook passes below pair and around north leg: full contact scan needed.',hook)
    simple=[(0,0),(2,0),(2,r),(18,r),(18,15),(x,15),(x,-1),(32,-1),(32,-6),(136,-6),(136,80)]
    yield emit('simple-no-reentry-control',simple,
               'Simple first-h H with visible pair; no imposed reversed reentry, expressly a control.')
    from .zone_generators import independent_path_family
    d=independent_path_family(m=8,span=25,rise=5,delta_y=1);d['name']='M1R2-folded-period-control'
    d['generator']['design_reason']='Self-blocking folded visible period, no imposed reversed reentry.'
    word=[(tuple(p),t) for p,t in d['generator']['reference_word']]
    yield d,dict(H=word,K=word)
    # The upper cap blocks the shortened O tail at x111 before it exits.
    base=independent_path_family(m=8,span=25,rise=5,delta_y=1)
    points=[(0,0)]+[tuple(p) for p,t in base['generator']['reference_word']]
    cap=walk([(0,0),(0,14),(111,14),(111,13),(4,13),(4,0),(16,0)])
    O=cap+points[17:]
    desc,words=compile_paths('M1R2-fold-cap-y14-x111',O,O,{'R2REP':[(16,0),(41,1)]})
    desc['generator']['design_reason']='Upper prefix cap blocks shortened O arm at x111; actual folded E anchor.'
    yield desc,words
    # Each graft retains both folded periods. Returns hit actual lower bent
    # E_O segments, rather than an arbitrary displayed first-h carrier.
    for tag,return_y,exit_y,cap_end in [
            ('upper-fold-return',5,7,111),
            ('lower-fold-return',2,7,111),
            ('upper-fold-translated-cap',5,7,112),
            ('lower-fold-translated-cap',2,6,112)]:
        cap=walk([(0,0),(0,14),(cap_end,14),(cap_end,13),(4,13),(4,0),(16,0)])
        O=cap+points[17:]
        fork=O.index((70,13))
        H=O[:fork+1]+walk([(70,13),(70,8),(20,8),(20,-5),(22,-5),
             (28,-5),(28,-2),(58,-2),(58,-4),(46,-4),(46,-5),
             (80,-5),(80,return_y),(48,return_y),(48,exit_y),(136,exit_y),(136,80)])[1:]
        desc,words=compile_paths('M1R2-graft-'+tag,H,O,
            {'R2OREP':[(16,0),(41,1)],'R2HREP':[(22,-5),(46,-5)]})
        desc['generator']['design_reason']='Simple visible H fold grafted at actual cap E_O prefix; post-pair return to lower bent E_O. '+('Cap x112 tests shorter H arm obstruction.' if cap_end==112 else 'Cap x111 preserves anchor, leaves translated H arm column112 exposed.')
        yield desc,words

    H=walk([(0,0),(2,0),(2,7),(18,7),(18,15),(112,15),(112,-1),(32,-1),
            (32,-6),(120,-6),(120,-10),(90,-10),(90,-8),(80,-8),(80,-11),(204,-11),(204,120)])
    K=walk([(0,0),(2,0),(2,7),(18,7),(18,-8),(130,-8),(130,7),(112,7),(112,13),(204,13),(204,120)])
    d,w=compile_paths('M1R2-bent-K-simple-undercut',H,K,{'R2HREP':[(33,-6),(69,-6)]},m=12)
    d['generator']['design_reason']='Simple widened H keeps lowest return right of selected pair; bent displayed K undercuts pair ray and adds transverse contacts. No O pair: diagnostic only.'
    yield d,w

    # Two saved legal escapes motivated these lower-prefix blockers. This
    # is a geometric repair, not a seed extension: the seed remains (0,0).
    for tag,low_y,up_x in [('west-cap',-6,2),('west-cap-deep',-7,2)]:
        base=independent_path_family(m=8,span=25,rise=5,delta_y=1)
        points=[(0,0)]+[tuple(p) for p,t in base['generator']['reference_word']]
        cap=walk([(0,0),(0,low_y),(up_x,low_y),(up_x,14),(112,14),(112,13),(4,13),(4,0),(16,0)])
        O=cap+points[17:];fork=O.index((70,13))
        H=O[:fork+1]+walk([(70,13),(70,8),(20,8),(20,-5),(22,-5),
             (28,-5),(28,-2),(58,-2),(58,-4),(46,-4),(46,-5),
             (80,-5),(80,5),(48,5),(48,7),(136,7),(136,80)])[1:]
        d,w=compile_paths('M1R2-graft-'+tag,H,O,{'R2OREP':[(16,0),(41,1)],'R2HREP':[(22,-5),(46,-5)]})
        d['generator']['design_reason']='Seed-rooted lower prefix attempts to stop saved reverse branch escape at (0,-6), with upper x112 shortened-tail cap.'
        yield d,w

    # Moving the approach contact changes the mixed-period junction; changing
    # vertical period displacement tests whether the mixed arm escape survives.
    for tag,entry,dy in [('entry-left',14,0),('entry-upper-fold',24,0),
                          ('rising-H-period',20,1),('falling-H-period',20,-1)]:
        base=independent_path_family(m=8,span=25,rise=5,delta_y=1)
        points=[(0,0)]+[tuple(p) for p,t in base['generator']['reference_word']]
        cap=walk([(0,0),(0,-6),(2,-6),(2,14),(112,14),(112,13),(4,13),(4,0),(16,0)])
        O=cap+points[17:];fork=O.index((70,13));a=entry+2;b=a+24;y=-5+dy
        H=O[:fork+1]+walk([(70,13),(70,8),(entry,8),(entry,-5),(a,-5),
             (a+6,-5),(a+6,-2),(b+12,-2),(b+12,y+1),(b,y+1),(b,y),
             (80,y),(80,5),(48,5),(48,7),(136,7),(136,80)])[1:]
        d,w=compile_paths('M1R2-graft-'+tag,H,O,{'R2OREP':[(16,0),(41,1)],'R2HREP':[(a,-5),(b,y)]})
        d['generator']['design_reason']='Mixed-period escape repair: '+('move agreeing approach from O lower-prefix to upper fold or earlier prefix' if not dy else 'change H vertical period displacement to '+str(dy)+' against O dy1')
        yield d,w

    # One additional design authorized by the parent; third visible folded
    # period belongs to every intended common-tail native. Tail148 clears its
    # overshoot136; cap124 protects all shortened arm columns123/124.
    base=independent_path_family(m=8,span=25,rise=5,delta_y=1)
    points=[(0,0)]+[tuple(p) for p,t in base['generator']['reference_word']]
    cap=walk([(0,0),(0,-6),(2,-6),(2,14),(124,14),(124,13),(4,13),(4,0),(16,0)])
    O=cap+points[17:];fork=O.index((70,13))
    H=O[:fork+1]+walk([(70,13),(70,8),(24,8),(24,-5),(26,-5),
         (32,-5),(32,-2),(62,-2),(62,-4),(50,-4),(50,-5),
         (80,-5),(80,5),(48,5),(48,7),(136,7),(136,80)])[1:]
    common=walk([(100,7),(106,7),(106,10),(136,10),(136,9),(124,9),(124,8),(148,8),(148,80)])
    O=O[:O.index((100,1))+1]+walk([(100,1),(100,7)])[1:]+common[1:]
    H=H[:H.index((100,7))+1]+common[1:]
    d,w=compile_paths('M1R2-graft-shared-third-fold',H,O,{'R2OREP':[(16,0),(41,1)],
            'R2HREP':[(26,-5),(50,-5)],'R2TAILREP':[(100,7),(124,8)]})
    d['generator']['design_reason']='Repair empty REP domains by a third shared-tail folded visible period; tail148 and upper cap124 protect translated tails.'
    yield d,w


def displayed_check(S,word):
    try:return validate_word(S.physical_system,((0,0),S.seed[(0,0)]),word)
    except ValueError as exc:
        seen={};repeats=[]
        for i,(p,t) in enumerate(word):
            if p in seen:repeats.append(dict(position=p,first=seen[p],second=i))
            else:seen[p]=i
        return dict(status='REJECTED',reason=str(exc),repeated_sites=repeats)


def contact_shortcuts(S,H,K,*,after=-1):
    """All oriented agreeing-contact K splices, checked for simplicity and bonds.

    Handedness is evaluated at the first geometric fork. A type-only fork is
    UNKNOWN, and prevents claiming that all simple shortcuts turn right.
    """
    def signature(word):
        return tuple((p,tuple(S.port(t,d) for d in 'NESW')) for p,t in word)
    H_signature=signature(H)
    contacts=[(i,k) for i,a in enumerate(H) for k,b in enumerate(K) if a[0]==b[0] and observe._type_equal(S,a[1],b[1])];rows=[];seen_words=set()
    for i,k in contacts:
        for j,l in contacts:
            if not after<i<j or k==l:continue
            route=K[k:l+1] if k<l else list(reversed(K[l:k+1]))
            word=H[:i+1]+route[1:]+H[j+1:]
            if len(word)!=len({p for p,t in word}):continue
            word_signature=signature(word)
            if word_signature==H_signature or word_signature in seen_words:continue
            seen_words.add(word_signature)
            try:check=validate_word(S.physical_system,((0,0),S.seed[(0,0)]),word)
            except ValueError:continue
            first=next((q for q,(u,v) in enumerate(zip(H,word)) if u[0]!=v[0] or not observe._type_equal(S,u[1],v[1])),min(len(H),len(word)))
            side='UNKNOWN';turn={}
            if 0<first<min(len(H),len(word)):
                p=H[first-1][0]
                if H[first][0]==word[first][0]:side='TYPE_ONLY_MISMATCH'
                else:
                    incoming=engine.heading(H[first-2][0] if first>=2 else (0,0),p)
                    h_out=engine.heading(p,H[first][0]);w_out=engine.heading(p,word[first][0])
                    hr=engine.turn_rank(incoming,h_out,1);wr=engine.turn_rank(incoming,w_out,1)
                    turn=dict(incoming=incoming,H_out=h_out,shortcut_out=w_out,H_rank=hr,shortcut_rank=wr)
                    if hr is not None and wr is not None:
                        side='LEFT' if wr<hr else 'RIGHT' if wr>hr else 'SAME_DIRECTION'
            rows.append(dict(start_H=i,end_H=j,start_K=k,end_K=l,first_difference=first,side=side,turn=turn,physical=check['status']))
    return dict(scope='all oriented segments between all full typed contacts; simple positive seed-rooted splices',
                contacts=contacts,shortcuts=rows,left_count=sum(r['side']=='LEFT' for r in rows),
                all_right=bool(rows) and all(r['side']=='RIGHT' for r in rows))


def actual_t1(ctx,o):
    H=[(tuple(p),t) for p,t in o['H_word']];K=[(tuple(p),t) for p,t in o['F']]
    pair=ctx['calls'][o['H_item_pos'],o['hpi']]['pair']
    q=o['H_first_typed_fork']['q'];i,j=pair['i'],pair['j']
    cache=ctx.setdefault('_shortcut_audit_cache',{});key=(tuple(H),tuple(K),q)
    if key not in cache:cache[key]=contact_shortcuts(ctx['S'],H,K,after=q)
    c=cache[key]
    before=[a for a in c['contacts'] if q<a[0]<i];after=[a for a in c['contacts'] if a[0]>j]
    # The maintained observation supplies actual installed K, positive class,
    # inward fork, same class, order and H liveness.
    return dict(pair=pair,shortcut_audit=c,contact_before_pair=before,contact_after_pair=after,
                geometric_T1=bool(before and after and c['all_right']),
                strengthened_R=bool(before and after and c['all_right'] and o['b_le_mu']))


def save(path,obj):
    raw=(json.dumps(old._safe(obj),indent=1,default=list)+'\n').encode()
    if len(raw)>500000:
        path=Path(str(path)+'.gz')
        with gzip.open(path,'wb') as f:f.write(raw)
    else:path.write_bytes(raw)
    return path.name


def evaluate(d,w,out):
    out=Path(out);out.mkdir(parents=True,exist_ok=True);S=harness.from_json(d)
    zone=zone_admission.FlippedLZone(d['m'],d['zone']['N'])
    ad=zone_admission.check_simple_path_zone_admission(S.physical_system,zone,path_states_cap=30000,seconds=5)
    pairs,why=engine.rep_pairs(S,w['H'],S.m)
    raw=[k for k in range(len(w['H'])-1) if engine.heading(w['H'][k][0],w['H'][k+1][0])=='E' and S.port(w['H'][k][1],'E') in ('R2REP','R2OREP','R2HREP','R2TAILREP','repeat')]
    row=dict(name=d['name'],reason=d['generator']['design_reason'],admission=ad,
             displayed_H=displayed_check(S,w['H']),displayed_K=displayed_check(S,w['K']),
             first_h=bool(w['H'][-1][0][1]==S.h and all(p[1]!=S.h for p,t in w['H'][:-1])),
             selected_pair_candidates=pairs,raw_repeat_edges=raw,visibility=[dict(index=i,visible=engine.visible(w['H'],i)) for i in raw],
             literal_CLASS_COUNT=0,geometric_T1_count=0,strengthened_R_count=0,premises=premises.evaluate_system(d,ad,[],[],[],{}))
    if row['displayed_H']['status']=='MATCH' and row['displayed_K']['status']=='MATCH':
        q=next((i for i,(a,b) in enumerate(zip(w['H'],w['K'])) if a!=b),min(len(w['H']),len(w['K'])))
        row['displayed_shortcuts']=contact_shortcuts(S,w['H'],w['K'],after=q)
        row['displayed_shortcuts']['after_first_typed_fork']=q
    if ad['status']=='YES':
        ctx=exhaustive.prepare(d,admission=ad,census_cap=None)
        row['census']=dict(complete=ctx['H']['complete'],count=len(ctx['items']),reasons=ctx['reasons'])
        row['pair_calls']=exhaustive.raw_calls(ctx);row['premises']=exhaustive.premise_table(ctx)
        row['exhaust']={mode:exhaustive.exhaust(ctx,skip=mode=='skip',state_cap=128) for mode in ('skip','noskip')};row['actual_T1']={};row['exhaust_state_cap']=128
        domains=ctx['domains'];count=max((len(v) for v in domains),default=1)
        for mode in ('skip','noskip'):
            observations=[]
            for n in range(count):
                vec=[min(n,len(v)-1) for v in domains if v]
                if len(vec)!=len(domains):continue
                report=exhaustive.evaluate_system(ctx,vec,skip=mode=='skip')
                observations.extend(actual_t1(ctx,o) for o in report['observations'])
            row['actual_T1'][mode]=dict(observations=observations,coverage='covering pair vectors, not Cartesian assignments',
                geometric_T1_count=sum(v['geometric_T1'] for v in observations),strengthened_R_count=sum(v['strengthened_R'] for v in observations))
        row['geometric_T1_count']=sum(v['geometric_T1_count'] for v in row['actual_T1'].values())
        row['strengthened_R_count']=sum(v['strengthened_R_count'] for v in row['actual_T1'].values())
    row['source_revision']=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
    row['design_result']='NO_REALIZATION'
    row['broken_constraint']='zone admission '+ad['status'] if ad['status']!='YES' else 'see actual_T1 and premises'
    system=save(out/(d['name']+'-system.json'),d);result=save(out/(d['name']+'-result.json'),row)
    from .n2_round2_report import refresh
    refresh()
    return dict(name=d['name'],system=system,result=result,admission=ad['status'],first_exit=(ad.get('first_exit') or {}).get('placement'),
                displayed_H=row['displayed_H']['status'],first_h=row['first_h'],pair_count=len(pairs),visibility=row['visibility'],
                geometric_T1_count=row['geometric_T1_count'],strengthened_R_count=row['strengthened_R_count'])


def restore_prepared(description,row):
    """Rebuild complete H/order, reuse saved checked E calls without repumping."""
    S=harness.from_json(description)
    members,escapes,dead,prefixes,positions=S.census(cap=float('inf'),stop_on_zone_exit=False)
    items=engine.order_H(S,members)
    if len(items)!=row['census']['count'] or row['name']!=description['name']:
        raise ValueError('saved census identity differs')
    domains=[engine.rep_pairs(S,P,S.m)[0] for _,P,g in items]
    calls={(c['item_pos'],c['pair_index']):c for c in row['pair_calls']}
    for pos,domain in enumerate(domains):
        for pi,pair in enumerate(domain):
            if old._safe(pair)!=old._safe(calls[pos,pi]['pair']):
                raise ValueError('saved pair domain differs')
    reasons=list(row['census']['reasons'])
    return dict(description=description,admission=row['admission'],S=S,
                zone=zone_admission.FlippedLZone(description['m'],description['zone']['N']),
                H=dict(complete=True,status='COMPLETE',members=members,count=len(members),
                       prefixes=prefixes,positions=len(positions),stop_on_zone_exit=False),
                members=members,items=items,domains=domains,doms=domains,calls=calls,table=calls,
                complete=not reasons,reasons=reasons)


def complete_saved_noskip(result_path,seconds=120):
    """Only the saved no-skip exhaustion; SIGALRM bounds the whole operation."""
    import resource,signal,sys,time
    p=Path(result_path)
    with (gzip.open(p,'rt') if p.suffix=='.gz' else p.open()) as f:row=json.load(f)
    base=p.parent/(row['name']+'-system.json')
    if not base.exists():base=Path(str(base)+'.gz')
    with (gzip.open(base,'rt') if base.suffix=='.gz' else base.open()) as f:d=json.load(f)
    started=time.monotonic();last=dict(item_pos=None,pair_index=None)
    original=exhaustive._observations
    def observed(ctx,pos,alpha,carriers,pi,choices):
        last.update(item_pos=pos,pair_index=pi)
        return original(ctx,pos,alpha,carriers,pi,choices)
    def timeout(signum,frame):raise TimeoutError('no-skip completion exceeded '+str(seconds)+' seconds')
    before=signal.signal(signal.SIGALRM,timeout);signal.alarm(seconds)
    exhaustive._observations=observed
    try:
        ctx=restore_prepared(d,row)
        result=exhaustive.exhaust(ctx,skip=False,state_cap=128)
        report=dict(status=result['status'],result=result,last_stage=last)
    except TimeoutError as exc:
        report=dict(status='INCOMPLETE',reason=str(exc),last_stage=last)
    finally:
        exhaustive._observations=original;signal.alarm(0);signal.signal(signal.SIGALRM,before)
    report.update(elapsed_seconds=time.monotonic()-started,
                  max_rss_bytes=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss*(1 if sys.platform=='darwin' else 1024),
                  state_cap=128,time_cap_seconds=seconds,reused_saved_E_calls=True)
    save(p.parent/(row['name']+'-noskip-completion.json'),report)
    if report['status']=='COMPLETE':
        row['exhaust']['noskip']=report['result'];row['no_skip_completion']={k:v for k,v in report.items() if k!='result'}
        row['exhaust_state_cap']=dict(skip=32,noskip=128)
        save(p.parent/(row['name']+'-result.json'),row)
        from .n2_round2_report import refresh
        refresh()
    print(json.dumps({k:v for k,v in report.items() if k!='result'}),flush=True)
    return report


def run(out,index=None):
    result=[]
    for n,(d,w) in enumerate(designs()):
        if index is not None and n!=index:continue
        row=evaluate(d,w,out);result.append(row);print(json.dumps(row),flush=True)
    if index is None:save(Path(out)/'summary.json',dict(status='UNDECIDED',systems=result,literal_CLASS_COUNT=0))
    return result


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--out');p.add_argument('--index',type=int);p.add_argument('--complete-noskip')
    args=p.parse_args()
    if args.complete_noskip:complete_saved_noskip(args.complete_noskip)
    elif args.out:run(args.out,args.index)
    else:p.error('--out or --complete-noskip is required')
