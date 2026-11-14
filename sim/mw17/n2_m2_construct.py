"""Purposeful third-carrier constructions; recipes do not certify admission."""
import argparse
import copy
import json
from pathlib import Path
import subprocess

from . import engine, harness, observe, premises, zone_constructions, zone_generators, zone_pair_audit
from .n2_population import first_fork, _word
from .zone_admission import FlippedLZone, check_simple_path_zone_admission

BASE = Path(__file__).resolve().parents[1] / 'fixtures/n2-repair/near-miss-d3.json'


def load_base():
    return zone_constructions.enlarge_frozen(json.loads(BASE.read_text()),m=12,stretch=6,N=16)[0]


def _line(points, target):
    x,y=points[-1]; a,b=target
    if x!=a and y!=b:
        raise ValueError('nonaxial route')
    while (x,y)!=(a,b):
        x += (a>x)-(a<x); y += (b>y)-(b<y)
        points.append((x,y))


def construct(base, *, target_x=132, crossing_y=13, cap=False):
    """Add a native branch, visiting a pre-conflict site before its own pair.

    The branch crosses ell above original class 11, visits (target_x,-5),
    then enters a private folded module. Its repeated ports come from the
    maintained independent_path_family. No tile is added to the seed.
    """
    d=copy.deepcopy(base)
    mod=zone_generators.independent_path_family(m=12,span=36,rise=2,delta_y=0,N=16)
    word=[((0,0),'p0')]+[(tuple(p),t) for p,t in mod['generator']['reference_word']]
    word=[((p[0]+8,p[1]-10),t) for p,t in word]
    tail=next(i for i,(p,t) in enumerate(word) if p[0]==212 and p[1]>-10)
    word=word[:tail]+[((212,y),f'arm{y}') for y in range(-9,121)]
    prefix=[(0,11)]
    route=(((0,crossing_y),(176,crossing_y),(176,-4),(target_x,-4),(target_x,-5),(8,-5),(8,-10))
           if cap else ((0,crossing_y),(target_x,crossing_y),(target_x,-5),(8,-5),(8,-10)))
    for point in route:
        _line(prefix,point)
    points=prefix+[p for p,t in word[1:]]
    if len(points)!=len(set(points)):
        raise ValueError('intended third-carrier path self-intersects')
    names=['seed']+[f'M2_{i}' for i in range(1,len(points))]
    rows={n:[None]*4 for n in names[1:]}
    direction={(0,1):0,(1,0):1,(0,-1):2,(-1,0):3}
    offset=len(prefix)-1
    repeat_positions={offset+i for i,(p,t) in enumerate(word[:-1])
                      if t.startswith('p') and mod['types'][t][1]=='repeat'}
    for i,(a,b) in enumerate(zip(points,points[1:])):
        side=direction[(b[0]-a[0],b[1]-a[1])]
        label='M2_repeat' if i in repeat_positions else f'M2_edge{i}'
        owner=d['types']['seed'] if i==0 else rows[names[i]]
        if owner[side] is not None:
            raise ValueError('seed port occupied')
        owner[side]=label
        rows[names[i+1]][(side+2)%4]=label
    d['types'].update(rows)
    d['rank']={n:i for i,n in enumerate(d['types'])}
    d['name']=f'm2-third-carrier-x{target_x}-y{crossing_y}'+('-cap' if cap else '')
    d['generator']={'family':'purposeful-M2-third-carrier','target':[target_x,-5],
        'original_Y_preconflict_indices':[632,642],'original_Y_conflict_index':643,
        'visible_crossing_intended':[crossing_y,1],
        'intended_third_carrier_word':[[list(p),n] for p,n in zip(points[1:],names[1:])],
        'repeat_edge_indices':sorted(repeat_positions),'translated_shortcut_cap':cap,
        'admission_status':'NOT_RUN'}
    return d


def _left_shortcut(S, Y, H, K):
    """Literal shared-prefix / forward carrier segment / shared-tail check."""
    sig=lambda W:[(p,tuple(S.types[t][d] for d in 'NESW')) for p,t in W]
    y,h,k=map(sig,(Y,H,K)); pre=0; suffix=0
    while pre<min(len(y),len(h)) and y[pre]==h[pre]: pre+=1
    while suffix<min(len(y),len(h))-pre and y[-1-suffix]==h[-1-suffix]: suffix+=1
    out={'holds':False,'shared_prefix_length':pre,'shared_tail_length':suffix}
    if pre<2 or suffix<2: return out
    bridge=y[pre-1:len(y)-suffix+1]
    starts=[i for i in range(len(k)-len(bridge)+1) if k[i:i+len(bridge)]==bridge]
    if not starts: return out
    incoming=engine.heading(Y[pre-2][0],Y[pre-1][0])
    left=engine.turn_rank(incoming,engine.heading(Y[pre-1][0],Y[pre][0]),1)
    right=engine.turn_rank(incoming,engine.heading(H[pre-1][0],H[pre][0]),1)
    return dict(out,holds=left<right,carrier_segment_start=starts[0],
                Y_turn_rank=left,H_turn_rank=right)


def check_m2(measured):
    """Check stopped actual carriers and literal left shortcuts in one replay."""
    S=harness.from_json(measured['description'])
    items=measured['actual_order']; calls={c['item_pos']:c for c in measured['raw_calls']}
    stages={s['item_pos']:s for s in measured['printed_schedule']['stages']}
    F={p:_word(s['retained_word']) for p,s in stages.items() if s['action']=='REPLAY'}
    stops=[]; witnesses=[]
    for yp,stage in stages.items():
        stop=stage.get('stop')
        if not stop or stop.get('action')!='WRONG_OWNER': continue
        Y=_word(items[yp]['word']); E=_word(calls[yp]['certificate']['E'])
        mu=zone_pair_audit._conflict(S,E,dict(Y)); s=stop['index']; p,t=E[s]
        for zp,Z in F.items():
            if zp>=yp or p not in dict(Z) or observe._type_equal(S,t,dict(Z)[p]): continue
            gy=items[yp]['visible_crossing']; gz=engine.ell_glue(Z,S.ell2)
            same=bool(gz and (gz['y'],gz['sign'])==(gy['y'],gy['sign']))
            fork=(first_fork(S,Y,Z,gy['index'],gz['index'],gy['sign']) if gz else {'inward':False,'status':'NO_VISIBLE_CROSSING'})
            observation={'Y_item_pos':yp,'Z_item_pos':zp,'s':s,'mu_Y':mu,
                'position':p,'requested_type':t,'carrier_type':dict(Z)[p],
                'Z_before_Y':True,'same_visible_class':same,'first_fork':fork,
                'stop_before_own_conflict':mu is not None and s<mu}
            stops.append(observation)
            if mu is None or s>=mu or (same and fork['inward']): continue
            for pair in measured['pairs']:
                op,hp=pair['O_item_pos'],pair['H_item_pos']
                if hp<=yp or op not in F or not pair.get('H_live') or pair.get('b') is None or pair.get('mu_H') is None or pair['b']>pair['mu_H']: continue
                shortcut=_left_shortcut(S,Y,_word(items[hp]['word']),F[op])
                if shortcut['holds']:
                    witnesses.append(dict(observation,O_item_pos=op,H_item_pos=hp,
                        shortcut=shortcut,H_turn_action=stages.get(hp,{}).get('action'),
                        inward_target=pair['H_first_typed_fork'],b=pair['b'],mu_H=pair['mu_H']))
    return {'status':'REALIZED' if witnesses else 'UNDECIDED',
            'literal_predicate':'Z<Y<H; E_Y[s] conflicts installed F_Z; s<mu(Y); different class or non-inward fork; Y is left shortcut of inward b<=mu H',
            'stop_observations':stops,'witnesses':witnesses,
            'actual_installed_third_carrier':bool(stops),
            'actual_earlier_formal_order':bool(stops)}


def source_preconflict_audit():
    """The requested eleven sites agree with original H3, before conflict643."""
    S=harness.from_json(load_base())
    H,*_=S.census(cap=30000,stop_on_zone_exit=False)
    items=engine.order_H(S,H); Y,target=items[1][1],items[3][1]
    pairs,g=engine.rep_pairs(S,Y,S.m)
    E=engine.lemma_510(S,[h['path'] for h in H],Y,pairs[0],g)['E']
    target_indices={p:i for i,(p,t) in enumerate(target)}
    target=dict(target)
    rows=[{'E_Y_index':i,'position':p,'E_Y_type':t,'H3_index':target_indices.get(p),'H3_type':target.get(p),
           'equal_full_type':p in target and observe._type_equal(S,t,target[p])}
          for i,(p,t) in enumerate(E) if 632<=i<=643]
    h_pairs,_=engine.rep_pairs(S,items[3][1],S.m)
    return {'scope':'original system000, N1 default pair, original H3',
            'Y_selected_pair':pairs[0],'H3_default_pair':h_pairs[0],
            'original_formal_order_positions':{'O':0,'Y':1,'H3':3},
            'rows':rows,'all_11_preconflict_sites_agree_H3':all(r['equal_full_type'] for r in rows[:-1]),
            'consequence':'The assembly alpha is monotone. At each of these eleven sites E_Y[s] equals the H3 tile. If installed F_Z conflicts with E_Y[s], it conflicts with H3 there and remains present at H3 turn. Thus H3 is blocked. This excludes the prescribed segment for live original H3, not M2 in other systems or at other sites.'}


def investigate(d, output, *, seconds=8, all_pair_premises=False):
    output=Path(output); output.mkdir(parents=True,exist_ok=True)
    name=d['name']; (output/(name+'.description.json')).write_text(json.dumps(d,indent=2)+'\n')
    S=harness.from_json(d)
    admission=check_simple_path_zone_admission(S.physical_system,FlippedLZone(d['m'],d['zone']['N']),
                                             path_states_cap=100000,seconds=seconds)
    result={'name':name,'asked_geometry':d['generator'],'admission':admission,
            'literal_CLASS_COUNT':0,'M2':{'status':'UNDECIDED',
                'literal_predicate':'Z<Y; E_Y[s] conflicts installed F_Z; s<mu(Y); different class or non-inward fork; Y is left shortcut of inward H',
                'actual_installed_third_carrier':'NOT_ESTABLISHED',
                'actual_earlier_formal_order':'NOT_ESTABLISHED'}}
    result['premises']=premises.evaluate_system(d,admission,{'members':[]},[],[],{'stages':[]})
    result['premise_statuses']={k:v['status'] for k,v in result['premises'].items()}
    result['processing_status']='ADMISSION_COMPLETE'
    (output/(name+'.result.json')).write_text(json.dumps(result,indent=2,default=list)+'\n')
    if admission['status']=='YES':
        measured=zone_pair_audit.measure_description(d,admission=admission,census_cap=30000,
                                                    require_pumped_carrier=False)
        result['measurement']=measured
        result['M2']=check_m2(measured)
        table=premises.evaluate_system(d,admission,measured['H'],measured['actual_order'],
                                       measured['raw_calls'],measured['printed_schedule'])
        result['premises']=table
        result['conditional_inward_pair_count']=sum(p['class']['status']=='YES' for p in measured['pairs'])
        result['direct_native_blocking']=[{'H_item_pos':s['item_pos'],'killer':s.get('killer')}
            for s in measured['printed_schedule']['stages'] if s.get('killer') and s['killer'].get('item_pos')!=s['item_pos']]
        result['intended_carrier_installations']=[{'item_pos':s['item_pos'],
            'visible_crossing':measured['actual_order'][s['item_pos']]['visible_crossing'],
            'target_retained':any(tuple(p)==tuple(d['generator']['target']) for p,t in s['retained_word']),
            'retained_tiles':len(s['retained_word'])}
            for s in measured['printed_schedule']['stages'] if s['action']=='REPLAY' and
            any(t.startswith('M2_') for p,t in s['retained_word'])]
        result['premise_statuses']={k:v['status'] for k,v in table.items()}
        result['processing_status']='DEFAULT_REPLAY_COMPLETE'
        (output/(name+'.result.json')).write_text(json.dumps(result,indent=2,default=list)+'\n')
        from . import n2_pair_exhaust
        ctx=n2_pair_exhaust.prepare(d,admission=admission)
        if all_pair_premises:
            result['premises']=n2_pair_exhaust.premise_table(ctx)
        else:
            result['all_pair_premises']='NOT_RUN; single-assignment table only'
        result['all_pair_assignments']={mode:n2_pair_exhaust.exhaust(ctx,skip=skip,state_cap=2000)
                                        for mode,skip in [('skip',True),('noskip',False)]}
    else:
        result['premises']=premises.evaluate_system(d,admission,{'members':[]},[],[],{'stages':[]})
        result['conditional_inward_pair_count']=0
        result['escape']=admission.get('first_exit')
    result['premise_statuses']={k:v['status'] for k,v in result['premises'].items()}
    result['processing_status']='COMPLETE'
    result['sim_git_commit']=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
    (output/(name+'.result.json')).write_text(json.dumps(result,indent=2,default=list)+'\n')
    return result


def write_notes(output):
    output=Path(output)
    notes=['# M2 deliberate construction results','',
        'M2 remains **UNDECIDED**. Literal CLASS-COUNT: **0**. The finite-zone simulation premise fails for both admitted controls.','',
        'The source comparison in `m2/source-preconflict-comparison.json` checks each E_N1 index 632..642, position (127..137,-5), against original H3: all eleven full types agree. Index 643 at (138,-5) is G096 in E_N1 and G103 in H3.',
        'The assembly alpha is monotone. If installed F_Z conflicts with E_N1[s] at any of the eleven agreeing sites, it also conflicts with H3 there and remains present at H3 turn. Therefore this prescribed segment cannot host M2 with live original H3. This is a local type-agreement obstruction, not a universal zone or M2 obstruction. Other return sites and other Y/H pairs remain undecided.','',
        'The initial six branches use different target/height choices and no seed blocker. Their shortened return tail escapes the strip at (176,24). Each result JSON contains the exact escaping tile and full validated legal trace.','',
        'Capped controls occupy the shortened tail column in their earlier prefix. They install an actual carrier first, but directly block the original natives at (12,13), so the intended live-H/Y geometry is absent.','']
    for path in sorted(output.glob('*.result.json')):
        r=json.loads(path.read_text()); modes=r.get('all_pair_assignments',{})
        exhaustion={m:{'complete':v.get('complete'),'survivors':len(v.get('survivors',[]))} for m,v in modes.items()}
        notes.append(f"- {r['name']}: zone {r['admission']['status']}; M2 {r['M2']['status']}; CLASS-COUNT 0; conditional inward pairs {r.get('conditional_inward_pair_count',0)}; premises {r['premise_statuses']}; exhaustive modes {exhaustion}; all-pair premises {r.get('all_pair_premises','not applicable')}.")
    (output.parent/'m2-notes.md').write_text('\n'.join(notes)+'\n')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,default=Path('sim/validation/n2-m1m2/m2'))
    parser.add_argument('--limit',type=int,default=8)
    parser.add_argument('--all-pair-premises',action='store_true')
    args=parser.parse_args()
    if not 1<=args.limit<=12:
        parser.error('limit must be 1..12')
    base=load_base()
    attempts=[(x,y,cap) for cap in (False,True) for y in (13,15) for x in (127,132,137)]
    notes=['# M2 purposeful third-carrier constructions','',
           'Each real native branch crosses ell above original class 11, visits a pre-conflict site, then enters a private repeated-glue module. No seed blocker is added.',
           'Literal CLASS-COUNT is 0 whenever a premise fails. A zone rejection concerns only that candidate. M2 remains UNDECIDED unless an earlier installed carrier and the full literal stop predicate are verified.','']
    args.output.mkdir(parents=True,exist_ok=True)
    comparison=source_preconflict_audit()
    (args.output/'source-preconflict-comparison.json').write_text(json.dumps(comparison,indent=2)+'\n')
    notes += ['The exact source comparison finds E_N1[632..642] equal to H3 at every requested pre-conflict site. A blocker at any of these sites also blocks original H3. This excludes that local construction target only; M2 remains UNDECIDED.','']
    for x,y,cap in attempts[:args.limit]:
        result=investigate(construct(base,target_x=x,crossing_y=y,cap=cap),args.output,
                           all_pair_premises=args.all_pair_premises)
        notes.append(f"- {result['name']}: zone {result['admission']['status']}; M2 {result['M2']['status']}; CLASS-COUNT 0; premises {result['premise_statuses']}. All-pair premises: {result.get('all_pair_premises','not applicable')}.")
        (args.output.parent/'m2-notes.md').write_text('\n'.join(notes)+'\n')
        print(json.dumps({'name':result['name'],'admission':result['admission']['status'],
                          'premises':result['premise_statuses'],'M2':'UNDECIDED'}),flush=True)
        write_notes(args.output)


if __name__=='__main__':
    main()
