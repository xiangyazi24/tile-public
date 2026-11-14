"""Purposeful M1 probes. Motif geometry never supplies native/class evidence."""
import json
from pathlib import Path
from . import engine, harness, premises, zone_admission, observe
from .n2_population import first_fork
from ..core import validate_word


def high_tail_obstruction(zone, point, delta):
    p,d=tuple(point),tuple(delta); q=engine.add(p,d)
    h=zone(p) and p[1]>=5*zone.m and abs(d[0])>=3*zone.m and abs(d[1])<=3*zone.m
    return dict(hypotheses=h,translated=q,outside=not zone(q),implication=not h or not zone(q))


def translated_hybrid(S,H,K,x,kx,ky,delta,*,seed_parent):
    """Validate a proposed translate, including seams, positivity and simplicity."""
    d=tuple(delta)
    if not (0<=x<len(H) and 0<=kx<=ky<len(K)):
        return dict(status='REJECTED',reason='indices')
    if K[kx]!=H[x] or K[ky]!=(engine.add(H[x][0],d),H[x][1]):
        return dict(status='REJECTED',reason='typed translation seam')
    word=H[:x+1]+K[kx+1:ky+1]+[(engine.add(p,d),t) for p,t in H[x+1:]]
    try:
        replay=validate_word(S.physical_system,seed_parent,word)
    except ValueError as exc:
        return dict(status='REJECTED',reason=str(exc),word=word)
    first=next((dict(index=i,tile=a) for i,a in enumerate(word) if not S.inbox(a[0])),None)
    return dict(status=replay['status'],validation=replay,word=word,first_exit=first)


def _line(a,b):
    if a[0]!=b[0] and a[1]!=b[1]:raise ValueError('nonaxial')
    dx=(b[0]>a[0])-(b[0]<a[0]);dy=(b[1]>a[1])-(b[1]<a[1])
    return [(a[0]+k*dx,a[1]+k*dy) for k in range(1,abs(b[0]-a[0])+abs(b[1]-a[1])+1)]


def build(m=4,*,extra_contact=True,upper_outside=False,return_above=False):
    if m<4:raise ValueError('m >= 4')
    r=m-1;x=14*m+2;y=3*m+2;w=11*m+2;z=13*m
    shared=[(0,0)]+_line((0,0),(2,0))+_line((2,0),(2,r))+_line((2,r),(2*m+2,r))
    top=2*m+1 if upper_outside else 2*m-1
    H=list(shared)+_line(shared[-1],(2*m+2,top))+_line((2*m+2,top),(x,top))
    return_y=2-m if return_above else -m
    corners=[(x,-1),(4*m+2,-1),(4*m+2,1-m),(8*m+2,1-m),(8*m+2,return_y),(y,return_y),(y,r),(y,2*m-2),(w,2*m-2),(w,1)]
    if extra_contact:corners += [(z,1),(z,m),(16*m+2,m),(16*m+2,10*m)]
    for q in corners:H+=_line(H[-1],q)
    O=shared+_line(shared[-1],(16*m+2,r))+_line((16*m+2,r),(16*m+2,10*m))
    paths=dict(H=H,O=O);names={p:f'T{k}' for k,p in enumerate(sorted(set(H)|set(O)))}
    rows={t:[None]*4 for t in names.values()}
    edges={tuple(sorted((a,b))) for P in paths.values() for a,b in zip(P,P[1:])}
    for k,(a,b) in enumerate(sorted(edges)):
        f='NESW'.index(engine.heading(a,b));rows[names[a]][f]=f'g{k}';rows[names[b]][(f+2)%4]=f'g{k}'
    for p in [(4*m+3,1-m),(7*m+3,1-m)]:
        rows[names[p]][1]='REP';rows[names[(p[0]+1,p[1])]][3]='REP'
    tag=f'M1-m{m}-'+('four-contact' if extra_contact else 'trapped-prefix')
    if upper_outside:tag+='-upper-outside'
    if return_above:tag+='-return-above'
    d=dict(name=tag,types=rows,
           seed={'0,0':names[(0,0)]},rank={t:i for i,t in enumerate(rows)},m=m,h=10*m,ell2=3,
           zone=dict(kind='flippedL',m=m,N=16))
    return d,{n:[(p,names[p]) for p in P[1:]] for n,P in paths.items()}


def geometry(S,H,K,pair):
    """Read actual typed contacts/pair; all-right is stronger than x,y,w motif."""
    cross=[]
    for i,a in enumerate(H):
        for k,b in enumerate(K):
            if a!=b or not (0<i<len(H)-1 and k<len(K)-1):continue
            hin=engine.heading(H[i-1][0],a[0]);hout=engine.heading(a[0],H[i+1][0])
            if hin==hout and hout in ('N','S') and engine.heading(b[0],K[k+1][0])=='E':cross.append((i,k,hout))
    i,j=pair['i'],pair['j'];ps,_=engine.rep_pairs(S,H,S.m)
    actual=any(p['i']==i and p['j']==j for p in ps)
    motifs=[dict(x=a,y=b,w=c) for a in cross for b in cross for c in cross
            if a[0]<i<j<b[0]<c[0] and (a[2],b[2],c[2])==('S','N','S') and b[1]<c[1]<a[1]]
    left=[]
    for a in cross:
        for b in cross:
            if a[0]>=b[0]:continue
            step=1 if b[1]>a[1] else -1
            route=K[a[1]:b[1]+1] if step==1 else list(reversed(K[b[1]:a[1]+1]))
            word=H[:a[0]+1]+route[1:]+H[b[0]+1:]
            if len(word)==len({p for p,t in word}) and ((a[2]=='S' and step==1) or (a[2]=='N' and step==-1)):
                left.append(dict(start=a,end=b))
    return dict(shortcut_scope='straight vertical crossings of eastward K only; not a universal all-contact predicate',motif=bool(motifs and actual),geometric_motif=bool(motifs),motifs=motifs,actual_REP_pair=actual,left_shortcuts=left,
                all_right=bool(motifs and actual and not left),first_h=bool(H and H[-1][0][1]==S.h and all(p[1]!=S.h for p,t in H[:-1])))


def class_predicate(ctx,observation,pair):
    """Require an actual exhaustive-schedule observation, not displayed words."""
    S=ctx['S'];hp=observation['H_item_pos'];op=observation['O_item_pos']
    H=[(tuple(p),t) for p,t in observation['H_word']];K=[(tuple(p),t) for p,t in observation['F']]
    raw=observation['alpha_before'];A=raw if isinstance(raw,dict) else {tuple(p):t for p,t in raw}
    items=ctx['items'];g=items[hp][2];og=items[op][2]
    geo=geometry(S,H,K,pair)
    installed=bool(K) and all(A.get(p)==t for p,t in K)
    same=bool(g and og and g['sign']==og['sign']==1 and g['y']==og['y'])
    gf=engine.ell_glue(K,S.ell2)
    fork=first_fork(S,H,K,g['index'],gf['index'],1) if g and gf else {}
    inward=fork.get('inward',False);q=fork.get('q',len(H))
    call=ctx.get('calls',{}).get((hp,observation.get('hpi')),{})
    actual_pair=call.get('pair')==pair
    EH=[(tuple(p),t) for p,t in call.get('certificate',{}).get('E',[])]
    def conflict(word,against):
        return next((i for i,(p,t) in enumerate(word) if p in against and not observe._type_equal(S,t,against[p])),None)
    b=conflict(EH,dict(K));mu=conflict(EH,dict(H))
    target=b is not None and mu is not None and b<=mu
    live=observe._compatible(S,A,H)
    prior=any(q<a['x'][0] for a in geo['motifs'])
    active=ctx.get('complete',False) and op<hp and items[hp][1]==H and installed and same and inward and prior and geo['motif'] and geo['first_h'] and live and target and actual_pair
    return dict(geo,activated=bool(active),all_right_activated=bool(active and geo['all_right']),
                installed=installed,same_visible_class=same,inward_before_x=bool(inward and prior),H_live=live,b=b,mu=mu,b_le_mu=target,selected_actual_pair=actual_pair)


def _safe(obj):
    if isinstance(obj,dict):return {str(k):_safe(v) for k,v in obj.items()}
    if isinstance(obj,(list,tuple,set)):return [_safe(v) for v in obj]
    return obj


def run(out):
    out=Path(out);out.mkdir(parents=True,exist_ok=True);summary=[]
    attempts=[(4,True,False,False),(5,True,False,False),(4,False,False,False),
              (4,True,True,False),(5,True,True,False),(4,False,True,False),(4,False,False,True)]
    for m,extra,upper,above in attempts:
        d,w=build(m,extra_contact=extra,upper_outside=upper,return_above=above);S=harness.from_json(d);z=zone_admission.FlippedLZone(m,16)
        ad=zone_admission.check_simple_path_zone_admission(S.physical_system,z,path_states_cap=20000,seconds=5)
        ps,_=engine.rep_pairs(S,w['H'],m)
        try:
            replay=validate_word(S.physical_system,((0,0),S.seed[(0,0)]),w['H'])
        except ValueError as exc:
            seen={};repeats=[]
            for k,a in enumerate(w['H']):
                if a[0] in seen:repeats.append(dict(position=a[0],first=seen[a[0]],second=k,first_tile=w['H'][seen[a[0]]][1],second_tile=a[1]))
                else:seen[a[0]]=k
            replay=dict(status='REJECTED',reason=str(exc),repeated_sites=repeats)
        raw_edges=[i for i in range(len(w['H'])-1) if engine.heading(w['H'][i][0],w['H'][i+1][0])=='E' and S.port(w['H'][i][1],'E')=='REP']
        raw_pairs=[dict(i=a,j=b) for a in raw_edges for b in raw_edges if a<b]
        row=dict(name=d['name'],admission=ad,premises=premises.evaluate_system(d,ad,[],[],[],{}),literal_CLASS_COUNT=0,
                 displayed_H_replay=replay,
                 conditional_geometry=[geometry(S,w['H'],w['O'],p) for p in raw_pairs],actual_pair_count=len(ps),
                 intended_pair_visibility=[dict(i=p['i'],j=p['j'],i_visible=engine.visible(w['H'],p['i']),j_visible=engine.visible(w['H'],p['j']),
                     shadows={str(k):[dict(index=a,col2=c,y=b,direction=di) for a,c,b,di in engine.hedges(w['H']) if c==sum((w['H'][k][0][0],w['H'][k+1][0][0])) and b<w['H'][k][0][1]] for k in (p['i'],p['j'])}) for p in raw_pairs],
                 missing_class_fields=['installed retained K','actual ordered census native','inward fork q<x','all-right geometry','actual visible REP pair'])
        if ad['status']=='YES':
            from . import n2_pair_exhaust as E
            ctx=E.prepare(d,admission=ad);row['exhaust']={mode:E.exhaust(ctx,skip=mode=='skip') for mode in ('skip','noskip')}
            row['premises']=E.premise_table(ctx)
        for suffix,obj in [('system',d),('result',row)]:
            (out/f'{d["name"]}-{suffix}.json').write_text(json.dumps(_safe(obj),indent=1,default=list)+'\n')
        summary.append(dict(name=d['name'],admission=ad['status'],first_exit=ad.get('first_exit'),motif=any(g['motif'] for g in row['conditional_geometry']),all_right=any(g['all_right'] for g in row['conditional_geometry'])))
    result=dict(verdict='UNDECIDED',literal_CLASS_COUNT=0,systems=summary)
    (out/'summary.json').write_text(json.dumps(result,indent=1,default=list)+'\n');return result
