"""Bounded purposeful M2 designs and literal off-path stop diagnostics."""
import argparse
import copy
import gzip
import json
import signal
from pathlib import Path

from . import engine, harness, observe, n2_pair_exhaust, premises, zone_pair_audit, zone_generators
from .n2_m2_construct import load_base, _left_shortcut, _line
from .n2_population import _word, first_fork
from .zone_admission import FlippedLZone, check_simple_path_zone_admission, check_lemma58_pair
from ..core import validate_word, replay_literal
from ..core.physical import ReplayValidationError

SOURCE_REVISION='2f479b6b850df502b991c6823645a0b041df99ce'


def physical_word_check(system,word):
    try:
        checked=validate_word(system,((0,11),'seed'),word)
        return {'status':checked['status']}
    except ReplayValidationError as exc:
        return {'status':'INVALID','stop':exc.replay_result['stop']}
    except ValueError as exc:
        return {'status':'INVALID','reason':str(exc)}


def source_diagnostic(description):
    """List all actual E_Y sites before mu outside both shortcut and H."""
    S = harness.from_json(description)
    members, *_ = S.census(cap=30000, stop_on_zone_exit=False)
    items = engine.order_H(S, members)
    paths = [m['path'] for m in members]
    calls = {}
    for p, (_, P, g) in enumerate(items):
        pairs, _ = engine.rep_pairs(S, P, S.m)
        calls[p] = [engine.lemma_510(S, paths, P, pair, g) for pair in pairs]
    rows = []
    for op, (_, O, _) in enumerate(items):
        if not calls[op]:
            continue
        K = calls[op][0]['E']
        for yp in range(len(items)):
            if yp==op:
                continue
            Y = items[yp][1]
            for hp in range(max(op,yp)+1, len(items)):
                H = items[hp][1]
                shortcut = _left_shortcut(S, Y, H, K)
                if not shortcut['holds']:
                    continue
                for pi, c in enumerate(calls[yp]):
                    E = c['E']; mu = zone_pair_audit._conflict(S, E, dict(Y))
                    if mu is None:
                        continue
                    off = [{'index':i, 'position':p, 'type':t}
                           for i, (p,t) in enumerate(E[:mu])
                           if p not in dict(Y) and p not in dict(H)]
                    rows.append(dict(O=op,Y=yp,H=hp,pair_index=pi,
                                     pair=c.get('i'), k=c.get('k'), mu=mu,
                                     off_both=off, shortcut=shortcut))
    return dict(native_count=len(items), rows=rows,
                any_off_both=any(r['off_both'] for r in rows))


def merge_junctions(description, groups):
    """Union compatible ports at named two-way junctions, preserving the seed."""
    d=copy.deepcopy(description)
    for group in groups:
        rows=[d['types'][t] for t in group]
        merged=[]
        for side in range(4):
            ports={r[side] for r in rows if r[side] is not None}
            if len(ports)>1:
                raise ValueError('incompatible junction ports')
            merged.append(next(iter(ports),None))
        d['types'][group[0]]=merged
        for t in group[1:]:
            del d['types'][t]
    d['rank']={t:i for i,t in enumerate(d['types'])}
    d['name']='r2-junction-'+'-'.join('+'.join(g) for g in groups)
    d['generator']={'family':'purposeful-shared-tail-junction-union','groups':groups}
    return d


def save_json(path,value):
    raw=(json.dumps(value,indent=2,default=list)+'\n').encode()
    compressed=Path(str(path)+'.gz')
    if len(raw)>500000 or compressed.exists():
        with gzip.open(compressed,'wb') as stream:
            stream.write(raw)
        if path.exists():
            path.write_text(json.dumps({'compressed_artifact':compressed.name},indent=2)+'\n')
        path=compressed
    else:
        path.write_bytes(raw)
    return str(path)


def friendly_carrier(description, *, target_x=134, crossing_x=184, top=23,
                     target_y=-6, crossing_y=-5):
    """A top-class seed branch with an agreeing crossing and its own tail cap.

    Its horizontal prefix at top caps the shortened private module tail at
    x176. The descent through the old shared tail reuses its actual full tile,
    adding north/south ports; no incompatible blocker is inserted there.
    """
    d=copy.deepcopy(description); S=harness.from_json(description)
    members,*_=S.census(cap=30000,stop_on_zone_exit=False)
    at_cross={t for member in members for p,t in member['path'] if p==(crossing_x,crossing_y)}
    if len(at_cross)!=1:
        raise ValueError('agreeing crossing is not unique')
    cross=at_cross.pop()
    prefix=[(0,11)]
    bottom=min(target_y,crossing_y)-1
    for p in [(0,top),(crossing_x,top),(crossing_x,bottom),
              (target_x,bottom),(target_x,target_y),(8,target_y),(8,-10)]:
        _line(prefix,p)
    mod=zone_generators.independent_path_family(m=12,span=36,rise=2,delta_y=0,N=16)
    word=[((0,0),'p0')]+[(tuple(p),t) for p,t in mod['generator']['reference_word']]
    word=[((p[0]+8,p[1]-10),t) for p,t in word]
    tail=next(i for i,(p,t) in enumerate(word) if p[0]==212 and p[1]>-10)
    word=word[:tail]+[((212,y),f'arm{y}') for y in range(-9,121)]
    points=prefix+[p for p,t in word[1:]]
    if len(points)!=len(set(points)):
        raise ValueError('carrier self-intersection')
    names=['seed']+[cross if p==(crossing_x,crossing_y) else f'R2Z{i}'
                    for i,p in enumerate(points[1:],1)]
    rows={t:[None]*4 for t in names if t not in d['types']}
    d['types'].update(rows)
    directions={(0,1):0,(1,0):1,(0,-1):2,(-1,0):3}
    offset=len(prefix)-1
    repeats={offset+i for i,(p,t) in enumerate(word[:-1])
             if t.startswith('p') and mod['types'][t][1]=='repeat'}
    for i,(a,b) in enumerate(zip(points,points[1:])):
        side=directions[b[0]-a[0],b[1]-a[1]]
        label='R2Zrepeat' if i in repeats else f'R2Ze{i}'
        for t,s in [(names[i],side),(names[i+1],(side+2)%4)]:
            if d['types'][t][s] is not None:
                raise ValueError('carrier route overwrites occupied port')
            d['types'][t][s]=label
    d['rank']={t:i for i,t in enumerate(d['types'])}
    d['name']=f'r2-friendly-x{target_x}-y{target_y}-cross{crossing_x}-{crossing_y}-top{top}'
    d['generator']=dict(family='purposeful-friendly-crossing-carrier',
        parent=description['generator'],target=[target_x,target_y],
        agreeing_crossing=[crossing_x,crossing_y],crossing_type=cross,
        intended_word=[[list(p),t] for p,t in zip(points[1:],names[1:])],
        cap=[176,top])
    return d


def cached_static_diagnostic(ctx):
    """Diagnose default shortcut geometry using calls already prepared."""
    S,items=ctx['S'],ctx['items']; rows=[]
    for op in range(len(items)):
        K=ctx['calls'][op,0]['certificate'].get('E',[])
        if not K:
            continue
        for yp in range(len(items)):
            if yp==op:
                continue
            Y=items[yp][1]
            for hp in range(max(op,yp)+1,len(items)):
                H=items[hp][1]
                shortcut=_left_shortcut(S,Y,H,K)
                if not shortcut['holds']:
                    continue
                E=ctx['calls'][yp,0]['certificate'].get('E',[])
                mu=zone_pair_audit._conflict(S,E,dict(Y))
                if mu is None:
                    continue
                off=[dict(index=i,position=p,type=t) for i,(p,t) in enumerate(E[:mu])
                     if tuple(p) not in dict(Y) and tuple(p) not in dict(H)]
                rows.append(dict(O=op,Y=yp,H=hp,mu_Y=mu,off_both=off))
    return rows


def analytic_shared_tail(description, *, guard=False, low=False, guard_south=False,
                         guard_raised=False,guard_end=212):
    """Compile the analytic P4 two-step off-path interval and optional native guard.

    Both receivers are one full tile. The pumped south route first requests
    (132,-7),(132,-8) away from Y, then conflicts with Y at (133,-8),
    and is stopped by its original prefix at (134,-8). A native guard leaves
    that earlier prefix leftwards and reaches (132,-8) before its own pair.
    """
    d=copy.deepcopy(description); d['types']['G091'][2]=None
    points=[(84,-4)]
    route=([(84,-5),(135,-5),(135,-10),(134,-10),(134,-7),(95,-7),(95,-8),
              (96,-8),(96,-10),(131,-10),(131,-8),(132,-8),
              (133,-8),(133,-11),(204,-11),(204,120)] if low else
           [(84,-3),(135,-3),(135,-8),(134,-8),(134,-5),(95,-5),(95,-6),
              (96,-6),(96,-8),(131,-8),(131,-6),(132,-6),
              (133,-6),(133,-9),(204,-9),(204,120)])
    for p in route:
        _line(points,p)
    if len(points)!=len(set(points)):
        raise ValueError('analytic tail self-intersects')
    baseline=-8 if low else -6
    names=['G091']+[('R2Areceiver' if p in ((96,baseline),(132,baseline)) else f'R2A{i}')
                    for i,p in enumerate(points[1:],1)]
    native=dict(zip(points,names))
    direction={(0,1):0,(1,0):1,(0,-1):2,(-1,0):3}
    def install(ps,ns,repeats):
        for name in ns:
            d['types'].setdefault(name,[None]*4)
        for i,(a,b) in enumerate(zip(ps,ps[1:])):
            side=direction[b[0]-a[0],b[1]-a[1]]; opp=(side+2)%4
            row,other=d['types'][ns[i]],d['types'][ns[i+1]]
            old={v for v in (row[side],other[opp]) if v is not None}
            if len(old)>1:
                raise ValueError('analytic branch bond mismatch')
            label=next(iter(old), repeats.get(i,f'{ns[i]}_edge{side}'))
            row[side]=other[opp]=label
    repeats={i:'R2Arepeat' for i,p in enumerate(points)
             if p in ((95,baseline),(131,baseline))}
    install(points,names,repeats)
    guard_word=None
    if guard:
        start=points.index((134,baseline-2))
        gp=points[:start+1]
        guard_route=([(132,-10),(132,-11),(80,-11),(80,-12),(140,-12),(140,-9),(144,-9)] if guard_raised else
                     [(132,-10),(132,-11),(80,-11),(80,-12),(144,-12)] if guard_south else
                     [(132,-10),(132,-9),(8,-9),(8,-12)] if low else
                     [(132,-8),(132,-9),(8,-9),(8,-12)])
        for p in guard_route:
            _line(gp,p)
        mod=zone_generators.independent_path_family(m=12,span=36,rise=2,delta_y=0,N=16)
        word=[((0,0),'p0')]+[(tuple(p),t) for p,t in mod['generator']['reference_word']]
        first,second=mod['generator']['repeat_edges']
        offset=len(gp)-1
        if guard_south:
            level=-9 if guard_raised else -12
            gp += [(p[0]+120,p[1]+level) for p,t in word[first+1:second+1]]
            repeat_indices={offset:'R2Grepeat',offset+second-first:'R2Grepeat'}
        else:
            gp += [(p[0]+8,p[1]-12) for p,t in word[1:second+1]]
            repeat_indices={offset+first:'R2Grepeat',offset+second:'R2Grepeat'}
        arm_floor=-9 if guard_raised else -12
        _line(gp,(guard_end,arm_floor)); _line(gp,(guard_end,120))
        if len(gp)!=len(set(gp)):
            raise ValueError('analytic guard self-intersects')
        gn=[native.get(p,f'R2G{i}') for i,p in enumerate(gp)]
        install(gp,gn,repeat_indices)
        guard_word=[[list(p),t] for p,t in zip(gp,gn)]
    d['rank']={t:i for i,t in enumerate(d['types'])}
    d['name']='r2-analytic-offpath'+('-native-guard' if guard else '-control')+('-low' if low else '')+('-south' if guard_south else '')+('-raised' if guard_raised else '')
    if guard_end!=212:
        d['name']+=f'-end{guard_end}'
    d['generator']=dict(family='purposeful-analytic-P4-offpath-native-guard',
        guard=guard,target=[132,baseline-2],intended_offpath=[[132,baseline-1],[132,baseline-2]],
        intended_conflict=[133,baseline-2],prefix_stop=[134,baseline-2],
        tail=[[list(p),t] for p,t in zip(points,names)],guard_word=guard_word)
    base_S=harness.from_json(description)
    members,*_=base_S.census(cap=30000,stop_on_zone_exit=False)
    original=engine.order_H(base_S,members)[1][1]
    cut=next(i for i,(p,t) in enumerate(original) if t=='G091')
    full=original[:cut]+list(zip(points,names))
    actual=harness.from_json(d)
    d['generator']['displayed_Y_word']=full
    d['generator']['displayed_Y_validation']=physical_word_check(actual.physical_system,full)
    if guard:
        full_guard=original[:cut]+[(tuple(p),t) for p,t in guard_word]
        d['generator']['displayed_Z_word']=full_guard
        d['generator']['displayed_Z_validation']=physical_word_check(actual.physical_system,full_guard)
    return d


def folded_shared_tail(description, *, floor=-11, rise=2, span=36):
    """Replace the old diagonally drifting shared-tail loop by a zero-dy fold.

    The old G093 is retained at the actual shared entrance (84,-6). A private
    descent places the folded module below the old west-going row. Its short
    arm alternative is capped by the original prefix, rather than a new seed.
    """
    d=copy.deepcopy(description)
    mod=zone_generators.independent_path_family(m=12,span=span,rise=rise,delta_y=0,N=16)
    word=[((0,0),'p0')]+[(tuple(p),t) for p,t in mod['generator']['reference_word']]
    # Replace the module's lead-in by the installed entrance and a descent.
    prefix=[(84,-6)]
    for p in [(84,floor),(96,floor)]:
        _line(prefix,p)
    first=mod['generator']['repeat_edges'][0]
    shift=96-word[first][0][0]
    suffix=[((p[0]+shift,p[1]+floor),t) for p,t in word[first+1:]]
    second=mod['generator']['repeat_edges'][1]
    fold=suffix[:second-first]
    points=prefix+[p for p,t in fold]
    _line(points,(204,floor)); _line(points,(204,120))
    if len(points)!=len(set(points)):
        raise ValueError('shared tail intersects itself')
    names=['G093']+[f'R2T{i}' for i in range(1,len(points))]
    d['types']['G093'][1]=None
    d['types'].update({t:[None]*4 for t in names[1:]})
    direction={(0,1):0,(1,0):1,(0,-1):2,(-1,0):3}
    repeats={len(prefix)-1,len(prefix)-1+second-first}
    for i,(a,b) in enumerate(zip(points,points[1:])):
        side=direction[b[0]-a[0],b[1]-a[1]]
        label='R2Trepeat' if i in repeats else f'R2Te{i}'
        if d['types'][names[i]][side] is not None:
            raise ValueError('tail entrance port occupied')
        d['types'][names[i]][side]=label
        d['types'][names[i+1]][(side+2)%4]=label
    d['rank']={t:i for i,t in enumerate(d['types'])}
    d['name']=f'r2-folded-tail-floor{floor}-rise{rise}-span{span}'
    d['generator']=dict(family='purposeful-new-zero-dy-shared-tail',floor=floor,
        rise=rise,span=span,repeat_indices=sorted(repeats),
        intended_tail=[[list(p),t] for p,t in zip(points,names)])
    return d


def share_fold_junction(description):
    """Share the straight approach to the fold's N/E geometric fork."""
    d=copy.deepcopy(description)
    first,second=d['generator']['repeat_indices']
    length=max(2,d['generator']['span']//4)
    replacement={}
    for i in range(1,length):
        a=d['types'][f'R2T{first+i}'][1]
        b=d['types'][f'R2T{second+i}'][1]
        replacement[b]=a
    for row in d['types'].values():
        for side,label in enumerate(row):
            row[side]=replacement.get(label,label)
    parent=d['generator']
    d=merge_junctions(d,[(f'R2T{first+i}',f'R2T{second+i}')
                         for i in range(1,length+1)])
    d['name']=description['name']+'-shared-junction'
    d['generator']=dict(parent,family='purposeful-fold-shared-geometric-junction',
        common_straight_length=length)
    return d


def capped_friendly_carrier(description, *, cap_x=100, target_x=134, arm_share=False,
                            arm_end=212):
    """Place a pre-entry vertical cap and reuse actual H/K crossing tiles."""
    d=copy.deepcopy(description); S=harness.from_json(description)
    members,*_=S.census(cap=30000,stop_on_zone_exit=False)
    items=engine.order_H(S,members)
    O,H=items[0][1],items[3][1]
    pairs,g=engine.rep_pairs(S,O,S.m)
    K=engine.lemma_510(S,[m['path'] for m in members],O,pairs[0],g)['E']
    agreeing=dict(K); agreeing.update(H)
    prefix=[(0,11)]
    route=([(0,23),(204,23),(204,-11),(target_x,-11),(target_x,-9),(8,-9),(8,-12)]
           if arm_share else [(0,23),(184,23),(184,22),(cap_x,22),(cap_x,-12),(184,-12),
              (184,-4),(target_x,-4),(target_x,-6),(128,-6),(128,-2),(144,-2)])
    for p in route:
        _line(prefix,p)
    mod=zone_generators.independent_path_family(m=12,span=36,rise=2,delta_y=0,N=16)
    word=[((0,0),'p0')]+[(tuple(p),t) for p,t in mod['generator']['reference_word']]
    first,second=mod['generator']['repeat_edges']
    if arm_share:
        # Include the private module lead-in from x8 to its first pair at32.
        points=prefix+[(p[0]+8,p[1]-12) for p,t in word[1:second+1]]
        repeat_start=len(prefix)-1+first
        _line(points,(arm_end,-12)); _line(points,(arm_end,120))
    else:
        points=prefix+[(p[0]+120,p[1]-2) for p,t in word[first+1:second+1]]
        repeat_start=len(prefix)-1
        _line(points,(212,-2)); _line(points,(212,120))
    if len(points)!=len(set(points)):
        seen=set()
        for p in points:
            if p in seen:
                raise ValueError('capped carrier self-intersects at '+str(p))
            seen.add(p)
    names=['seed']+[agreeing.get(p,f'R2C{i}') for i,p in enumerate(points[1:],1)]
    for name in names:
        d['types'].setdefault(name,[None]*4)
    repeats={repeat_start,repeat_start+second-first}
    directions={(0,1):0,(1,0):1,(0,-1):2,(-1,0):3}
    for i,(a,b) in enumerate(zip(points,points[1:])):
        side=directions[b[0]-a[0],b[1]-a[1]]; opposite=(side+2)%4
        row,other=d['types'][names[i]],d['types'][names[i+1]]
        old={v for v in (row[side],other[opposite]) if v is not None}
        if len(old)>1:
            raise ValueError('capped carrier incompatible crossing bond')
        label=next(iter(old), 'R2Crepeat' if i in repeats else f'R2Ce{i}')
        row[side]=other[opposite]=label
    d['rank']={t:i for i,t in enumerate(d['types'])}
    d['name']=(f'r2-shared-arm-target{target_x}-end{arm_end}' if arm_share else
               f'r2-capped-friendly-cap{cap_x}-target{target_x}')
    d['generator']=dict(family='purposeful-pre-entry-reverse-hybrid-cap',
        parent=description['generator'],cap_x=cap_x,target=[target_x,-10] if arm_share else [target_x,-6],
        actual_HK_crossings=[[list(p),agreeing[p]] for p in points if p in agreeing],
        intended_word=[[list(p),t] for p,t in zip(points[1:],names[1:])])
    return d


def literal_t2(ctx, measured):
    """Inspect actual installed prefixes, pre-stage liveness and strict off-path stop."""
    S=ctx['S']; stages=measured['schedule']['stages']; items=ctx['items']
    alpha=dict(S.seed); carriers={}; live={}; stops=[]
    for stage in stages:
        yp=stage['item_pos']; Y=items[yp][1]; gy=items[yp][2]
        live[yp]=observe._compatible(S,alpha,Y)
        if stage['action']!='REPLAY':
            continue
        call=measured['calls'][yp]
        E=_word(call['certificate']['E'])
        mu=zone_pair_audit._conflict(S,E,dict(Y))
        stop=stage.get('stop')
        if stop and stop.get('action')=='WRONG_OWNER':
            s=stop['index']; p,t=E[s]
            for zp,Z in carriers.items():
                if p not in dict(Z) or observe._type_equal(S,t,dict(Z)[p]):
                    continue
                gz=engine.ell_glue(Z,S.ell2)
                same=bool(gz and (gz['y'],gz['sign'])==(gy['y'],gy['sign']))
                fork=(first_fork(S,Y,Z,gy['index'],gz['index'],gy['sign'])
                      if gz else {'inward':False,'status':'NO_VISIBLE_CROSSING'})
                stops.append(dict(Y=yp,Z=zp,s=s,mu_Y=mu,position=p,
                    requested_type=t,carrier_type=dict(Z)[p],Y_live=live[yp],
                    strict=mu is not None and s<mu,off_Y=p not in dict(Y),
                    different_class=not same,Z_fork=fork,
                    exceptional_blocker=not same or not fork['inward']))
        F=_word(stage['retained_word']); carriers[yp]=F
        alpha.update(F)
    witnesses=[]
    for obs in measured['observations']:
        op,hp=obs['O'],obs['H']; H=items[hp][1]
        for stop in stops:
            yp=stop['Y']; p=stop['position']
            if not (yp<hp and op<hp and op!=yp and stop['Y_live'] and stop['strict'] and
                    stop['off_Y'] and p not in dict(H) and stop['exceptional_blocker']):
                continue
            gy,gh=items[yp][2],items[hp][2]
            if (gy['y'],gy['sign'])!=(gh['y'],gh['sign']) or gy['sign']<=0:
                continue
            K=carriers[op]
            shortcut=_left_shortcut(S,items[yp][1],H,K)
            if shortcut['holds']:
                witnesses.append(dict(stop,O=op,H=hp,H_live=obs['H_live'],
                    inward=obs['inward'],positive=obs['positive'],off_H=True,
                    shortcut=shortcut,b=obs['b'],mu_H=obs['mu_H'],
                    stronger_R_survivor=obs['b_le_mu']))
    return dict(status='REALIZED' if witnesses else 'NOT_REALIZED',
                witnesses=witnesses,stop_observations=stops)


def read_json(path):
    path=Path(path)
    if not path.exists():
        path=Path(str(path)+'.gz')
    with (gzip.open(path,'rt') if path.suffix=='.gz' else path.open()) as stream:
        value=json.load(stream)
    if isinstance(value,dict) and 'compressed_artifact' in value and 'name' not in value:
        return read_json(path.parent/value['compressed_artifact'])
    return value



def annotate_result(result):
    """Attach delivery metadata and the precise failure of a completed design."""
    result['source_revision']=SOURCE_REVISION
    result['maintained_uncommitted_modules']=['sim/mw17/n2_m2_round2.py','sim/mw17/n2_pair_exhaust.py']
    result['all_pair_premises']='selected default assignment per mode; exhaustive T3 is separate'
    if result.get('preparation',{}).get('complete') is False:
        result['all_pair_premises']='available default calls only; missing entries are unverified and no full assignment is asserted'
    if any('census cap' in reason for reason in result.get('preparation',{}).get('reasons',[])):
        result['native_count']=None
        result['H_census_status']='UNAVAILABLE; bounded engine census did not return H'
        result['pair_vacuity_note']='The checker HOLDS on an empty supplied list is not a verified native pair.'
    reasons=result.get('preparation',{}).get('reasons',[])
    if any('REP-domain time budget' in reason for reason in reasons):
        result['REP_domain_coverage']='INCOMPLETE; deadline left domains unavailable, not proved empty'
        for value in result.get('modes',{}).values():
            ex=value['exhaust']; ex['assignment_count']=None
            ex['reasons']=[reason.replace('empty REP domain','unverified REP domain')
                           for reason in ex['reasons']]
    if 'modes' in result:
        done=all(v['exhaust'].get('complete') for v in result['modes'].values())
        if any(v['status']=='UNAVAILABLE' for v in result['premises'].values()):
            done=False
        result['processing_status']='COMPLETE' if done else 'INCOMPLETE'
    elif result['admission']['status']=='NO':
        result['processing_status']='COMPLETE'
    elif result['admission']['status']=='UNKNOWN':
        result['processing_status']='INCOMPLETE'
    if result.get('processing_status')=='INCOMPLETE':
        result['stop_phase']=('REP-domain preparation' if any('REP-domain time budget' in r for r in reasons)
            else 'Lemma5.10 call preparation' if any('pair-call time budget' in r for r in reasons)
            else 'native census' if any('census cap' in r for r in reasons)
            else 'pair-domain availability' if any('empty REP domain' in r for r in reasons)
            else 'zone certificate validation' if any('zone admission' in r for r in reasons)
            else 'admission')
    name=result['name']; ad=result['admission']; design=result['design']
    coverage=result.get('REP_domain_coverage')
    empty_items=([r['item_pos'] for r in coverage if r['prepared'] and r['pair_count']==0]
                 if isinstance(coverage,list) else [])
    result['observed_empty_REP_items']=empty_items
    if ad['status']=='UNKNOWN':
        result['broken_constraint']='Admission incomplete: '+str(ad.get('reason',ad.get('cap_reason','bounded certificate unavailable')))+'. No escape or negative geometric conclusion.'
    elif ad['status']=='NO':
        at=(ad.get('first_exit') or {}).get('placement')
        why='Zone rejects the literal compiled inventory at '+str(at)+'.'
        if name=='r2-friendly-x134-cross184-top23':
            why+=' The new crossing permits backward copies of the old diagonal tail.'
        elif 'capped-friendly' in name:
            why+=' A repeated crossing type clones the added cap descent by (-36,-1).'
        elif 'shared-arm' in name:
            why+=' A mixed arm/tail path reaches the negative-y strip boundary.'
        elif name.endswith('-south'):
            why+=' The private period crosses H tail; its translated copy exposes a shifted H tail outlet.'
        z=design.get('displayed_Z_validation')
        if z and z['status']!='MATCH':
            why+=' The intended Z also repeats upstream support: '+str(z.get('stop'))+'.'
        result['broken_constraint']=why
    elif result.get('native_count')==2 and 'analytic' in name:
        result['broken_constraint']='Only original O natives survive census: the upper outer descent repeats the original west row at (135,-4); intended H/Y are absent.'
    elif name=='r2-analytic-offpath-control-low':
        result['broken_constraint']='Actual left shortcut has two off-H/off-Y P4 requests before mu, but no earlier retained guard; H is still blocked by Y return.'
    elif name in ('r2-junction-G096+G103','r2-folded-tail-floor-11-rise2-span36',
                  'r2-folded-tail-floor-11-rise2-span36-shared-junction'):
        stages=result['modes']['skip']['default_replay']['schedule']['stages']
        killer=stages[3]['killer']
        result['broken_constraint']=(f"Default intended H stage3 is SKIP: stage{killer['item_pos']} carrier installs {killer['owner_type']} at {killer['position']}, conflicting at H index{killer['native_index']}. "
            f"Y stage1 has stop={stages[1].get('stop')}; no strict pre-mu return stop is realized. H liveness already fails.")
    elif name=='r2-postpair-return-type-guard':
        result['broken_constraint']='Default candidate post-pair Z stage2 is already blocked: stage1 retains ordinary R2A103 at (96,-9), conflicting with its R2PostGuard native tile at index689. Skip installs no Z carrier; no-skip stops Z there, on its native support. Thus live-Z/off-Y guard delivery fails; ordinary Y still kills H at (133,-10).'
    elif result.get('preparation',{}).get('complete') is False:
        if isinstance(coverage,list) and coverage and all(r['prepared'] for r in coverage):
            total=sum(r['pair_count'] for r in coverage)
            count=len(result.get('all_pair_calls',[]))
            if empty_items:
                result['broken_constraint']=(f"Checked {result['native_count']} native words; {len(empty_items)} genuinely empty REP domains at items {empty_items}. "
                    f"The other domains contain {total} choices, with {count} calls prepared. The required pair-for-every-native premise fails; incomplete T3 gives no absence conclusion.")
                if '-common-pair' in name:
                    result['broken_constraint']+=' All 66 paths visit both new common-repeat edges, but the earlier westbound intake at y16 hides both downward rays; the common fold contributes no qualified REP pair.'
            else:
                result['broken_constraint']=(f"Checked {result['native_count']} native words and {total} REP choices; prepared {count} calls. "
                    'The bounded call phase is incomplete, so no target-absence conclusion. '+str(result['preparation']['reasons']))
        else:
            result['broken_constraint']='Pair-call coverage unavailable: '+str(result['preparation']['reasons'])
    elif any(v['status']=='UNAVAILABLE' for v in result['premises'].values()):
        result['broken_constraint']='Checked H / available calls retained; full nine-field premise audit pending. Bounded replay has no absence credit when incomplete.'
    else:
        result['broken_constraint']='No default T2 witness; see explicit stop records and exhaustive T3 coverage. H liveness/earlier carrier provenance remains unmet.'
    return result


def refresh_notes(output):
    output=Path(output); records={}
    for path in output.glob('*.result.json*'):
        raw=read_json(path)
        if 'design' not in raw or 'premises' not in raw:
            continue  # Frozen admission-only input, not a completed design row.
        row=annotate_result(raw)
        records[row['name']]=row
    lines=['# M2 round-two maintained constructions','',
        f'Completed physical designs: {len(records)} (lane cap 19). No random sweeps.',
        'T2 requires actual Z<Y<H chronology, live Y and H, positive same-class inward H/O, an actual left shortcut in installed F_O, strict s<mu(Y), and a stop site absent from both H and Y. O may follow Y but must precede H. T3 adds b<=mu(H).',
        'The saved T2 predicate runs on actual default replay in both modes; all-pair exhaustion certifies T3 coverage only. Finite-zone simulation FAILS gives literal CLASS-COUNT 0.','',
        'Correction to earlier progress messages: in controls16/17, 270 is the sum of choices in 54 nonempty domains, not evidence that all 66 domains are nonempty. There are 12 genuine empty domains: 2,4,8,10,12,16,35,37,41,43,45,49. The remote audit prepared all 270 available calls with no timeout and confirmed these missing pairs. Both new common-repeat sender edges occur in every native but are hidden by earlier lower edges, including the westbound intake at y16. There are zero qualified R2CMTrepeat calls. The common-tail construction therefore did not supply the intended visible pair.','',
        'Among those empty domains, items2/4/10/12 and their +33 counterparts bypass both older analytic/private repeat modules. Items8/16 and their +33 counterparts retain the old analytic repeat edges, but those rays are hidden as well. The saved REP-visibility-audit artifacts record all sender and shadow indices from the actual installed inventory and native words; no census or pair search was rerun.','',
        'The repaired analytic shared tail provides an admitted ten-native control with genuine P4 off-support requests. Its compact typed receipt records O0/Y1/H3, pair (687,727), delta (36,0), E indices729=(132,-9) and730=(132,-10), then mu=731 at(133,-10). Both sites are absent from actual Y and H; their first-conflict full types differ. H3 is SKIP, so this is an off-support result, not T2.','']
    for name,row in sorted(records.items()):
        modes={m:dict(complete=v['exhaust'].get('complete'),
                      assignments=v['exhaust'].get('assignment_count'),
                      targets=v['exhaust'].get('target_count'),
                      default_T2=v.get('T2',{}).get('status','unavailable'))
               for m,v in row.get('modes',{}).items()}
        lines.append(f"- {name}: zone {row['admission']['status']}; {row['broken_constraint']} Modes: {modes}.")
    lines += ['', 'Conditional shape obstructions:',
        '- On the eleven original source sites E_Y equals H in full type, so a monotone conflicting blocker there also kills H. Other sites are outside this local argument.',
        '- A shared port inserted into the old diagonal repeated type is available at translated copies as well. The cap100 trace exhibits its private descent one period lower; a coordinate cap alone does not control these copied routes.',
        '- The southern guard has a simple positive first-h native, but its private period contains an agreeing H-tail crossing. The copied crossing preserves the horizontal H outlet, producing a legal translated tail outside the strip. This obstruction applies when that copied outlet remains legally accessible; it is not a theorem about every guard.',
        '- A bottom-row descent plus westward target approach can enclose the proposed private tail. Several rejected routing drafts self-intersected before physical compilation and are not counted as systems.',
        '- The analytic control pocket P={(132,-9),(132,-10)} has one free neck at (132,-11) after removing Y/H support. A disjoint excursion beginning outside P after its last allowed support contact cannot both enter and leave through that neck simply. A guard sharing Y up to a boundary neighbor can instead enter P directly, so it is NOT excluded by the neck argument alone. The five actual direct boundary departures are each right of Y; only under the additional shared-Y-prefix hypothesis does that force Z after Y. See analytic-low-pocket-obstruction.json. This does not exclude a post-pair E_Z visit, arbitrary agreeing contacts, or blocked-Z guard delivery under no-skip.',
        '', 'No universal T2 obstruction or full theorem conclusion is claimed.']
    lines += ['', 'All 19 physical designs were tried. Remote 8661 finished controls13/16/17: their actual empty REP domains invalidate the pair-for-every-native premise; these are completed checks of failed controls, not untried inventories or pending timeouts.']
    for label,filename in [('M2 focused','focused-tests.log'),('Pair exhaustion','pair-exhaust-tests.log')]:
        path=output/filename
        if path.exists():
            text=path.read_text()
            run=next((line for line in text.splitlines() if line.startswith('Ran ')),'test log incomplete')
            lines.append(label+': '+run+'; '+('PASS' if text.rstrip().endswith('OK') else 'inspect log'))
    (output.parent/'m2-notes.md').write_text('\n'.join(lines)+'\n')


def write_offpath_receipt(description,result,output):
    """Save compact typed rows from already checked default calls and order."""
    receipt=[]
    replay=result.get('modes',{}).get('skip',{}).get('default_replay',{})
    for row in result.get('static_default_shortcuts',[]):
        if not row['off_both'] or row['O']!=0:
            continue
        yp,hp=row['Y'],row['H']
        Y,H=(_word(result['actual_order'][p]['word']) for p in (yp,hp))
        call=replay['calls'][yp]; E=_word(call['certificate']['E'])
        mu=row['mu_Y']; p,t=E[mu]
        receipt.append(dict(O=row['O'],Y=yp,H=hp,pair=call['pair'],
            leaf=call['certificate']['leaf'],mu_Y=mu,
            actual_H_turn_action=replay['schedule']['stages'][hp]['action'],
            off_both=[dict(r,full_type=description['types'][r['type']],
                absent_from_Y=tuple(r['position']) not in dict(Y),
                absent_from_H=tuple(r['position']) not in dict(H)) for r in row['off_both']],
            first_conflict=dict(position=p,E_type=t,E_full_type=description['types'][t],
                Y_type=dict(Y)[p],Y_full_type=description['types'][dict(Y)[p]])))
        if len(receipt)>=3:
            break
    if receipt:
        save_json(Path(output)/(result['name']+'.offpath-receipt.json'),receipt)
    return receipt


def analytic_pocket_obstruction(result,output):
    """Check the pocket cut and every possible direct boundary departure.

    The one-neck argument concerns an excursion starting outside P after its
    last allowed support contact, with no direct boundary-contact entry. A
    prefix ending on a boundary tile can enter P directly and exit the neck;
    its handedness is checked separately, not excluded by the cut argument.
    """
    items=result['actual_order']; Y=_word(items[1]['word']); H=_word(items[3]['word'])
    forbidden=set(dict(Y))|set(dict(H)); pocket={(132,-9),(132,-10)}
    boundary={}; rows=[]
    for p in sorted(pocket):
        adjacent=[]
        for dx,dy in ((0,1),(1,0),(0,-1),(-1,0)):
            q=(p[0]+dx,p[1]+dy)
            if q not in pocket and q not in forbidden:
                boundary[q]=True
            adjacent.append(dict(position=q,in_pocket=q in pocket,
                Y_type=dict(Y).get(q),H_type=dict(H).get(q)))
        rows.append(dict(position=p,absent_from_YH=p not in forbidden,neighbors=adjacent))
    entries=[]
    for row in rows:
        p=row['position']
        for neighbor in row['neighbors']:
            q=neighbor['position']
            if q not in dict(Y):
                continue
            i=next(i for i,(at,t) in enumerate(Y) if at==q)
            incoming=engine.heading(Y[i-1][0],q)
            native_rank=engine.turn_rank(incoming,engine.heading(q,Y[i+1][0]),1)
            guard_rank=engine.turn_rank(incoming,engine.heading(q,p),1)
            entries.append(dict(boundary_contact=q,pocket_entry=p,Y_index=i,
                incoming=incoming,Y_next=Y[i+1][0],Y_turn_rank=native_rank,
                guard_turn_rank=guard_rank,guard_is_left=guard_rank<native_rank))
    out=dict(scope='simple excursion starting outside pocket after last allowed Y/H contact; direct entry from a neighboring boundary contact is explicitly excluded',
        rows=rows,free_boundary=sorted(boundary),unique_neck=len(boundary)==1,
        seed_outside_pocket=(0,11) not in pocket,first_h_outside_pocket=True,
        conclusion='Under the stated excursion condition, entry and exit both use the unique free neck and repeat it. Boundary-start guards are outside that condition.',
        direct_boundary_entries=entries,
        all_direct_common_prefix_entries_are_right=all(not e['guard_is_left'] for e in entries),
        boundary_order_scope='If Z shares the actual Y prefix through the listed boundary contact and then directly enters P, its turn is right of Y and Z follows Y; this is not an order claim for arbitrary earlier contacts.',
        limitation='Post-pair E_Z may visit P without its native doing so. A blocked Z may also deliver a guard under no-skip before stopping at compatible boundary support. Neither is excluded.')
    save_json(Path(output)/'analytic-low-pocket-obstruction.json',out)
    return out


def audit_saved_rep_coverage(description,result,output):
    """Audit saved paths/domains only; do not enumerate H or recompute pairs."""
    S=harness.from_json(description)
    domains=result['REP_domains']
    empty=[i for i,domain in enumerate(domains) if not domain]
    common=[]; old_profiles=[]
    senders={(144,18),(180,18)}
    for pos,item in enumerate(result['actual_order']):
        P=_word(item['word']); edges=engine.hedges(P)
        def edge_record(i,c,y,d):
            shadow=engine.ray_hit(c,y,P)
            return dict(index=i,position=P[i][0],next=P[i+1][0],direction=d,
                label=S.port(P[i][1],d),visible=not shadow,
                shadow_edges=[dict(index=j,position=P[j][0],next=P[j+1][0]) for j in shadow])
        observed=[edge_record(i,c,y,d) for i,c,y,d in edges if P[i][0] in senders]
        common.append(dict(item_pos=pos,domain_size=len(domains[pos]),edges=observed))
        if pos in empty:
            labels={label:[edge_record(i,c,y,d) for i,c,y,d in edges
                           if d=='E' and S.port(P[i][1],'E')==label]
                    for label in ('R2Arepeat','R2Grepeat')}
            old_profiles.append(dict(item_pos=pos,old_repeat_edges=labels))
    labels={}
    for call in result['all_pair_calls']:
        label=call['pair']['label']; labels[label]=labels.get(label,0)+1
    artifact=dict(name=result['name'],scope='bounded read of saved complete H, REP domains and calls; no mathematical search rerun',
        H_count=len(domains),choice_count=sum(map(len,domains)),
        nonempty_domain_count=sum(bool(domain) for domain in domains),empty_items=empty,
        every_path_visits_two_common_edges=all(len(row['edges'])==2 for row in common),
        both_common_edges_hidden_on_every_path=all(len(row['edges'])==2 and
            all(not e['visible'] for e in row['edges']) for row in common),
        common_pair_call_count=labels.get('R2CMTrepeat',0),call_labels=labels,
        common_edge_visibility=common,empty_native_old_repeat_profiles=old_profiles,
        conclusion='The common fold is traversed but its sender edges are hidden by earlier lower edges, including the westbound intake at y16. It contributes no qualified REP pair. Other domains retain earlier pairs; genuinely empty domains still invalidate the all-native pair premise.')
    save_json(Path(output)/(result['name']+'.REP-visibility-audit.json'),artifact)
    return artifact


def freeze_survivors(ctx,result,output):
    """Freeze any positive geometry/strong survivor and replay it twice."""
    artifacts=[]
    for mode,value in result['modes'].items():
        targets=value['exhaust'].get('survivors',[])
        if not targets and not value['T2']['witnesses']:
            continue
        choices=(targets[0]['choices'] if targets else [])
        assignment=list(choices)+[0]*(len(ctx['items'])-len(choices))
        first=n2_pair_exhaust.evaluate_system(ctx,assignment,skip=mode=='skip')
        second=n2_pair_exhaust.evaluate_system(ctx,assignment,skip=mode=='skip')
        table=premises.evaluate_system(ctx['description'],ctx['admission'],ctx['H'],
            ctx['items'],first['calls'],first['schedule'])
        frozen=dict(description=ctx['description'],source_revision=SOURCE_REVISION,
            assignment=assignment,mode=mode,replay_one=first,replay_two=second,
            identical_replay=first==second,T2=literal_t2(ctx,first),HYPOTHESES=table)
        artifacts.append(save_json(Path(output)/(result['name']+'.'+mode+'.frozen.json'),frozen))
    return artifacts


def diagnose_available_skip(ctx):
    """Literal skip replay until the first LIVE native without a usable call.

    Missing-pair natives that are already blocked install nothing under skip;
    this conditional diagnostic supplies no pair-premise or all-choice credit.
    """
    S=ctx['S']; alpha=dict(S.seed); carriers={}; obs=[]; stages=[]; calls=[]
    unavailable=[]; halted=None
    for pos,(_,P,g) in enumerate(ctx['items']):
        call=ctx['calls'].get((pos,0),{'item_pos':pos,'status':'UNAVAILABLE'})
        calls.append(call)
        if not observe._compatible(S,alpha,P):
            stages.append(dict(item_pos=pos,action='SKIP'))
            if not n2_pair_exhaust.ok_call(call):
                unavailable.append(pos)
            continue
        if not n2_pair_exhaust.ok_call(call):
            halted=pos; stages.append(dict(item_pos=pos,action='UNAVAILABLE'))
            break
        obs.extend(n2_pair_exhaust._observations(ctx,pos,alpha,carriers,0,[0]*pos))
        scan=replay_literal(S.physical_system,_word(call['certificate']['E']),initial=alpha)
        stages.append(dict(item_pos=pos,action='REPLAY',stop=scan['stop'],retained_word=scan['retained_word']))
        alpha=scan['assembly']; carriers[pos]=scan['retained_word']
    measured=dict(schedule=dict(stages=stages),observations=obs,calls=calls)
    return dict(scope='default available calls; blocked unavailable natives skipped; halts at first live unavailable call',
        unavailable_blocked=unavailable,halted_live_unavailable=halted,
        partial_replay=measured,T2=literal_t2(ctx,measured),
        premise_credit=False)


def common_terminal_fold(description,order):
    """Route every observed arm tail through one additional low folded pair."""
    d=copy.deepcopy(description); heads={}
    for item in order:
        P=_word(item['word']); x=P[-1][0][0]
        t=next(t for p,t in reversed(P) if p==(x,16))
        heads.setdefault((x,16),set()).add(t)
    paths=[]
    for (x,y),types in heads.items():
        ps=[(x,16)]
        for p in [(100,16),(100,23),(200,23),(200,22),(104,22),(104,18),(144,18),
                  (153,18),(153,20),(198,20),(198,19),(180,19),(180,18),(208,18),(208,120)]:
            _line(ps,p)
        if len(ps)!=len(set(ps)):
            raise ValueError('terminal folded common path repeats')
        paths.append(ps)
    sites=sorted(set(p for ps in paths for p in ps))
    names={p:(sorted(heads[p])[0] if p in heads else f'R2CMT{i}') for i,p in enumerate(sites)}
    for p,types in heads.items():
        for t in types:
            d['types'][t][0]=None
    for t in names.values():
        d['types'].setdefault(t,[None]*4)
    directions={(0,1):0,(1,0):1,(0,-1):2,(-1,0):3}
    edges={tuple(sorted((a,b))) for ps in paths for a,b in zip(ps,ps[1:])}
    for i,(a,b) in enumerate(sorted(edges)):
        side=directions[b[0]-a[0],b[1]-a[1]]; opp=(side+2)%4
        label='R2CMTrepeat' if a in ((144,18),(180,18)) and b==(a[0]+1,a[1]) else f'R2CMTe{i}'
        for t in heads.get(a,{names[a]}):
            d['types'][t][side]=label
        for t in heads.get(b,{names[b]}):
            d['types'][t][opp]=label
    d['rank']={t:i for i,t in enumerate(d['types'])}
    d['name']=description['name']+'-common-pair'
    d['generator']=dict(family='purposeful-common-terminal-REP-repair',
        parent=description['generator'],heads=[[list(p),sorted(types)] for p,types in heads.items()],
        common_pair_senders=[[144,18],[180,18]],
        rationale='Every observed old arm is cut at y16 and enters shared fold before first h; upper prefix caps shortened arm172.')
    return d


def merge_common_heads(description):
    """Unify distinct incoming head glues, enabling actual new cross-binding."""
    d=copy.deepcopy(description); changes=[]
    for p,group in d['generator']['heads']:
        if len(group)<2:
            continue
        labels={d['types'][t][2] for t in group}
        if len(labels)<2:
            continue
        replacement='R2MergedHeadInput'+str(p[0])
        for row in d['types'].values():
            for side,label in enumerate(row):
                if label in labels:
                    row[side]=replacement
        changes.append(dict(position=p,types=group,old_S_glues=sorted(labels),new_glue=replacement))
    if not changes:
        raise ValueError('head merge would be only an existing alias')
    # Canonicalize the newly equal profiles before producing a trie: leaving
    # both legacy names makes the independent certificate checker see the same
    # physical child twice. This removes aliases after the real glue change.
    profiles={}; aliases={}; kept=[]
    for name in sorted(d['types'],key=lambda n:d['rank'][n]):
        profile=tuple(d['types'][name])
        if profile in profiles:
            aliases[name]=profiles[profile]
        else:
            profiles[profile]=name; kept.append(name)
    d['types']={name:d['types'][name] for name in kept}
    d['seed']={p:aliases.get(t,t) for p,t in d['seed'].items()}
    d['rank']={name:i for i,name in enumerate(kept)}
    d['name']+='-head-input-merge'
    d['generator']=dict(family='purposeful-common-head-transition-merge',
        parent=description['generator'],transition_changes=changes,removed_full_profile_aliases=aliases)
    return d


def postpair_guard_variant(description):
    """An earlier type-priority native delivers a different tile only in E_Z.

    Z's native differs from Y at (96,-9), whereas its pumping return copies
    that full type to off-native (132,-9). The added east outlet is terminal;
    it changes physical transitions and is not an alias of the old NS tile.
    """
    d=copy.deepcopy(description)
    word=_word(d['generator']['tail'])
    original=dict(word)[96,-9]
    row=copy.deepcopy(d['types'][original]); row[1]='R2PostGuardDeadEnd'
    d['types']['R2PostGuard']=row
    d['types']['R2PostGuardTip']=[None,None,None,'R2PostGuardDeadEnd']
    names=list(d['types']); names.remove('R2PostGuard')
    names.insert(names.index(original),'R2PostGuard')
    d['rank']={t:i for i,t in enumerate(names)}
    d['name']='r2-postpair-return-type-guard'
    d['generator']=dict(family='purposeful-postpair-carrier-guard',
        parent=description['generator'],native_difference=[96,-9],
        intended_return_guard=[132,-9],original_type=original,
        carrier_type='R2PostGuard',new_transition='east positive dead-end port',
        rationale='Guard is delivered by translated E_Z, not visited by the native; tests the route outside private-prefix pocket obstruction.')
    return d


def restore_default_context(description,result):
    """Restore saved complete census, recomputing only available default calls."""
    S=harness.from_json(description); zone=FlippedLZone(S.m,description['zone']['N'])
    items=[(i,_word(r['word']),r['visible_crossing'])
           for i,r in enumerate(result['actual_order'])]
    members=[dict(seed_parent=(0,11),path=P) for _,P,g in items]
    domains=[engine.rep_pairs(S,P,S.m)[0] for _,P,g in items]
    calls={}
    saved=result.get('selected_default_calls')
    for p,(_,P,g) in enumerate(items):
        if not domains[p]:
            continue
        if saved:
            calls[p,0]=saved[p]
            continue
        pair=domains[p][0]
        c=engine.lemma_510(S,[m['path'] for m in members],P,pair,g)
        calls[p,0]=dict(item_pos=p,original_H_id=p,pair_index=0,pair=pair,
            status='COMPLETE',permitted=n2_pair_exhaust.ord2.good(c),
            certificate={k:c[k] for k in n2_pair_exhaust._FIELDS if k in c},
            direct_pair_check=check_lemma58_pair(S.physical_system,P,pair['i'],pair['j'],zone,
                ell2=S.ell2,relaxed_l=True,seed_parent=((0,11),'seed')))
    return dict(description=description,S=S,zone=zone,items=items,members=members,
        H=dict(complete=True,status='COMPLETE',members=members,count=len(members)),
        domains=domains,calls=calls,complete=False,reasons=result['preparation']['reasons'],
        admission=result['admission'])


def bounded_exhaust(ctx,skip,seconds=30):
    def timeout(signum,frame):
        raise TimeoutError('bounded local assignment replay expired')
    old=signal.signal(signal.SIGALRM,timeout)
    signal.setitimer(signal.ITIMER_REAL,seconds)
    try:
        return n2_pair_exhaust.exhaust(ctx,skip=skip,state_cap=2000)
    except TimeoutError as exc:
        return dict(complete=False,status='INCOMPLETE',skip=skip,reasons=[str(exc)],
            assignment_count=None,target_count=None,target_exists=None,survivors=[],
            survivor_coverage='unavailable after timeout; no absence inference')
    finally:
        signal.setitimer(signal.ITIMER_REAL,0)
        signal.signal(signal.SIGALRM,old)


def investigate(description,output,seconds=12,*,admission=None,checked_trie=True,
                prepare_only=False,pair_seconds=120):
    output=Path(output); output.mkdir(parents=True,exist_ok=True)
    name=description['name']
    save_json(output/(name+'.description.json'),description)
    S=harness.from_json(description)
    if admission is None:
        admission=check_simple_path_zone_admission(S.physical_system,
            FlippedLZone(S.m,description['zone']['N']),path_states_cap=150000,seconds=seconds)
    print(json.dumps({'name':name,'phase':'ADMISSION','status':admission['status']}),flush=True)
    result=dict(name=name,design=description['generator'],admission=admission,
                literal_CLASS_COUNT=0)
    result['premises']=({k:{'status':'UNAVAILABLE','reason':'actual context preparation pending'}
        for k in ('zone','complete-H','pair','ell','arm','E-construction','seed','order','simulation')}
        if admission['status']=='YES' else premises.evaluate_system(description,admission,
            {'members':[]},[],[],{'stages':[]}))
    result['processing_status']='ADMISSION_COMPLETE'
    annotate_result(result)
    save_json(output/(name+'.result.json'),result)
    if admission['status']=='YES':
        print(json.dumps({'name':name,'phase':'PREPARE_CHECKED_TRIE' if checked_trie else 'PREPARE_CENSUS'}),flush=True)
        ctx=n2_pair_exhaust.prepare(description,admission=admission,
            census_from_admission=checked_trie,pair_seconds=pair_seconds)
        result['preparation']={k:ctx[k] for k in ('complete','reasons')}
        result['preparation']['census_source']=ctx.get('census_source','unavailable')
        result['preparation']['domain_unavailable']=ctx.get('domain_unavailable',[])
        result['REP_domain_coverage']=[dict(item_pos=p,prepared=p not in ctx.get('domain_unavailable',[]),
            pair_count=None if p in ctx.get('domain_unavailable',[]) else len(domain))
            for p,domain in enumerate(ctx['domains'])]
        result['all_pair_calls']=n2_pair_exhaust.raw_calls(ctx)
        result['REP_domains']=ctx['domains']
        result['native_count']=len(ctx['items'])
        result['checked_H']=ctx['H']
        result['actual_order']=[dict(item_pos=i,word=P,visible_crossing=g)
                                for i,(_,P,g) in enumerate(ctx['items'])]
        selected=[ctx['calls'].get((p,0),{'item_pos':p}) for p in range(len(ctx['items']))]
        result['selected_default_calls']=selected
        result['processing_status']='PREPARATION_CHECKPOINT'
        save_json(output/(name+'.result.json'),result)
        print(json.dumps({'name':name,'phase':'PREPARATION_CHECKPOINT',
            'H_count':len(ctx['members']),'ordered_count':len(ctx['items']),
            'domain_total':sum(len(x) for x in ctx['domains']),
            'prepared_calls':len(ctx['calls']),'complete':ctx['complete']}),flush=True)
        result['modes']={}
        for mode,skip in [('skip',True),('noskip',False)]:
            ex=(bounded_exhaust(ctx,skip) if prepare_only else
                n2_pair_exhaust.exhaust(ctx,skip=skip,state_cap=2000))
            result['modes'][mode]=dict(exhaust=ex)
            result['processing_status']='EXHAUST_'+mode.upper()+'_CHECKPOINT'
            save_json(output/(name+'.result.json'),result)
            print(json.dumps({'name':name,'phase':'EXHAUST_'+mode.upper(),
                'complete':ex['complete'],'targets':ex.get('target_count')}),flush=True)
        if prepare_only:
            result['premises']['zone']=ctx.get('zone_check',{'status':'UNAVAILABLE'})
            result['premise_statuses']={k:v['status'] for k,v in result['premises'].items()}
            annotate_result(result)
            result['processing_status']='INCOMPLETE'
            result['stop_phase']='full nine-field premise audit reserved for remote continuation'
            result['broken_constraint']='Checked H and prepared calls retained; local preparation/replay was bounded. Full premise audit remains unavailable; no target-absence conclusion.'
            save_json(output/(name+'.result.json'),result)
            refresh_notes(output)
            return result
        if ctx['complete']:
            result['static_default_shortcuts']=cached_static_diagnostic(ctx)
            for mode,skip in [('skip',True),('noskip',False)]:
                measured=n2_pair_exhaust.evaluate_system(ctx,[0]*len(ctx['items']),skip=skip)
                selected=measured['calls']
                result['modes'][mode].update(T2=literal_t2(ctx,measured),default_replay=measured)
                save_json(output/(name+'.result.json'),result)
                print(json.dumps({'name':name,'phase':'PREMISES_'+mode.upper()}),flush=True)
                table=premises.evaluate_system(description,admission,
                    ctx['H'],ctx['items'],selected,measured['schedule'])
                result['modes'][mode]['premises']=table
                result['premises']=table
                save_json(output/(name+'.result.json'),result)
            write_offpath_receipt(description,result,output)
            result['survivor_replays']=freeze_survivors(ctx,result,output)
        else:
            result['premises']=premises.evaluate_system(description,admission,ctx['H'],ctx['items'],
                selected,{'status':'UNKNOWN','stages':[]})
            if ctx['items']:
                result['conditional_available_skip']=diagnose_available_skip(ctx)
    result['premise_statuses']={k:v['status'] for k,v in result['premises'].items()}
    result['processing_status']='BOUNDED_ATTEMPT_COMPLETE'
    annotate_result(result)
    save_json(output/(name+'.result.json'),result)
    refresh_notes(output)
    return result


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--output',type=Path,default=Path('sim/validation/n2-m1m2-r2/m2'))
    ap.add_argument('--design',choices=['source','tail-union','friendly','capped-friendly','folded','folded-shared','fold-friendly','shared-arm','analytic','analytic-guard'],default='source')
    ap.add_argument('--target-x',type=int,default=134)
    ap.add_argument('--crossing-x',type=int,default=184)
    ap.add_argument('--floor',type=int,default=-11)
    ap.add_argument('--rise',type=int,default=2)
    ap.add_argument('--span',type=int,default=36)
    ap.add_argument('--cap-x',type=int,default=100)
    ap.add_argument('--target-y',type=int,default=-10)
    ap.add_argument('--arm-end',type=int,default=212)
    ap.add_argument('--low',action='store_true')
    ap.add_argument('--guard-south',action='store_true')
    ap.add_argument('--guard-raised',action='store_true')
    ap.add_argument('--prune-s4',action='store_true')
    ap.add_argument('--guard-end',type=int,default=212)
    ap.add_argument('--receipt-only')
    ap.add_argument('--annotate-only',action='store_true')
    ap.add_argument('--common-pair-source')
    ap.add_argument('--restore-default-source')
    ap.add_argument('--record-unfinished')
    ap.add_argument('--resume-checked-source')
    ap.add_argument('--merge-head-source')
    ap.add_argument('--postpair-guard',action='store_true')
    ap.add_argument('--prepare-only',action='store_true')
    ap.add_argument('--pair-seconds',type=float,default=120,
                    help='REP/call preparation budget; 0 disables it for remote continuation')
    ap.add_argument('--audit-rep-source')
    args=ap.parse_args()
    if args.pair_seconds<0:
        ap.error('pair-seconds must be nonnegative')
    pair_seconds=args.pair_seconds or None
    args.output.mkdir(parents=True,exist_ok=True)
    if args.audit_rep_source:
        name=args.audit_rep_source
        artifact=audit_saved_rep_coverage(read_json(args.output/(name+'.description.json')),
            read_json(args.output/(name+'.result.json')),args.output)
        print(json.dumps({k:artifact[k] for k in ('name','H_count','choice_count',
            'nonempty_domain_count','empty_items','both_common_edges_hidden_on_every_path','common_pair_call_count')}))
        return
    if args.postpair_guard:
        d=postpair_guard_variant(analytic_shared_tail(load_base(),low=True))
        out=investigate(d,args.output,pair_seconds=pair_seconds)
        from .n2_round2_report import refresh
        refresh()
        print(json.dumps({'name':out['name'],'preparation':out.get('preparation')}))
        return
    if args.merge_head_source:
        d=merge_common_heads(read_json(args.output/(args.merge_head_source+'.description.json')))
        out=investigate(d,args.output,seconds=30,pair_seconds=pair_seconds)
        from .n2_round2_report import refresh
        refresh()
        print(json.dumps({'name':out['name'],'admission':out['admission']['status'],
                          'preparation':out.get('preparation')}))
        return
    if args.resume_checked_source:
        name=args.resume_checked_source
        d=read_json(args.output/(name+'.description.json'))
        previous=read_json(args.output/(name+'.result.json'))
        if previous['admission']['status']!='YES':
            raise ValueError('checked resume needs actual YES admission')
        out=investigate(d,args.output,admission=previous['admission'],checked_trie=True,
                        prepare_only=args.prepare_only,pair_seconds=pair_seconds)
        from .n2_round2_report import refresh
        refresh()
        print(json.dumps({'name':name,'preparation':out['preparation']}))
        return
    if args.record_unfinished:
        name=args.record_unfinished
        d=read_json(args.output/(name+'.description.json'))
        ad=dict(status='UNKNOWN',reason='runner has not returned a usable admission receipt; no negative inference')
        r=dict(name=name,design=d['generator'],admission=ad,literal_CLASS_COUNT=0,
            processing_status='RUNNER_UNFINISHED',runner_handle=80200,
            premises=premises.evaluate_system(d,ad,{'members':[]},[],[],{'stages':[]}))
        r['premise_statuses']={k:v['status'] for k,v in r['premises'].items()}
        annotate_result(r); save_json(args.output/(name+'.result.json'),r)
        refresh_notes(args.output)
        from .n2_round2_report import refresh
        refresh()
        return
    if args.annotate_only:
        for path in args.output.glob('*.result.json*'):
            result=read_json(path)
            if 'design' not in result or 'premises' not in result:
                continue
            result=annotate_result(result)
            save_json(args.output/(result['name']+'.result.json'),result)
        refresh_notes(args.output)
        from .n2_round2_report import refresh
        refresh()
        return
    if args.common_pair_source:
        name=args.common_pair_source
        source=read_json(args.output/(name+'.description.json'))
        old=read_json(args.output/(name+'.result.json'))
        out=investigate(common_terminal_fold(source,old['actual_order']),args.output,seconds=30,
                        pair_seconds=pair_seconds)
        from .n2_round2_report import refresh
        refresh()
        print(json.dumps({'name':out['name'],'admission':out['admission']['status'],
                          'preparation':out.get('preparation')}))
        return
    if args.restore_default_source:
        name=args.restore_default_source
        source=read_json(args.output/(name+'.description.json'))
        result=read_json(args.output/(name+'.result.json'))
        ctx=restore_default_context(source,result)
        selected=[ctx['calls'].get((p,0),{'item_pos':p}) for p in range(len(ctx['items']))]
        result['selected_default_calls']=selected
        result['premises']=premises.evaluate_system(source,ctx['admission'],ctx['H'],ctx['items'],
            selected,{'status':'UNKNOWN','stages':[]})
        result['conditional_available_skip']=diagnose_available_skip(ctx)
        result['premise_statuses']={k:v['status'] for k,v in result['premises'].items()}
        annotate_result(result)
        save_json(args.output/(name+'.result.json'),result)
        refresh_notes(args.output)
        from .n2_round2_report import refresh
        refresh()
        print(json.dumps({'name':name,'premises':result['premise_statuses'],
            'conditional_stop':result['conditional_available_skip']['halted_live_unavailable'],
            'conditional_T2':result['conditional_available_skip']['T2']['status']}))
        return
    if args.receipt_only:
        name=args.receipt_only
        receipt=write_offpath_receipt(read_json(args.output/(name+'.description.json')),
            read_json(args.output/(name+'.result.json')),args.output)
        if name=='r2-analytic-offpath-control-low':
            analytic_pocket_obstruction(read_json(args.output/(name+'.result.json')),args.output)
        print(json.dumps(receipt))
        return
    if args.design=='source':
        out=source_diagnostic(load_base())
        save_json(args.output/'source-offpath.json',out)
        print(json.dumps({'native_count':out['native_count'],'rows':len(out['rows']),
                          'offpath_rows':sum(bool(r['off_both']) for r in out['rows'])}))
    else:
        d=merge_junctions(load_base(),[('G096','G103')])
        if args.design=='friendly':
            d=friendly_carrier(d,target_x=args.target_x,crossing_x=args.crossing_x)
        elif args.design=='capped-friendly':
            d=capped_friendly_carrier(d,cap_x=args.cap_x,target_x=args.target_x)
        elif args.design in ('folded','folded-shared'):
            d=folded_shared_tail(load_base(),floor=args.floor,rise=args.rise,span=args.span)
            if args.design=='folded-shared':
                d=share_fold_junction(d)
        elif args.design=='fold-friendly':
            d=share_fold_junction(folded_shared_tail(load_base(),floor=args.floor,
                                                  rise=args.rise,span=args.span))
            d=friendly_carrier(d,target_x=args.target_x,crossing_x=args.crossing_x,
                               target_y=args.target_y,crossing_y=args.floor)
        elif args.design=='shared-arm':
            d=share_fold_junction(folded_shared_tail(load_base()))
            d=capped_friendly_carrier(d,target_x=args.target_x,arm_share=True,
                                     arm_end=args.arm_end)
        elif args.design in ('analytic','analytic-guard'):
            base=load_base()
            if args.prune_s4:
                base['types']['S4'][0]=None
            d=analytic_shared_tail(base,guard=args.design=='analytic-guard',low=args.low,
                                  guard_south=args.guard_south,guard_raised=args.guard_raised,
                                  guard_end=args.guard_end)
            if args.prune_s4:
                d['name']+='-prune-S4N'
                d['generator']['removed_upstream_port']='S4.N'
        out=investigate(d,args.output,pair_seconds=pair_seconds)
        from .n2_round2_report import refresh
        refresh()
        print(json.dumps({'name':d['name'],'admission':out['admission']['status'],
                          'premises':out['premise_statuses'],'modes':list(out.get('modes',{}))}))


if __name__ == '__main__':
    main()
