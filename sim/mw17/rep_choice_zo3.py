"""Bounded six-property REP-choice audit on the fixed 91b H3 control.

The six geometric predicates are evaluated at this fixture's frozen ell.
This is not a claim that the physical system satisfies the printed simulation
or complete-H premises. Raw leaves, paid escape witnesses, good finite-H3
records and unresolved computations have separate counters.
"""
import argparse
from collections import Counter
import hashlib
import itertools
import json
from pathlib import Path
import subprocess
import sys
import time
import signal

if __package__ in (None,''):
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]));__package__='sim.mw17'
from . import engine,history,hosts,harness,observe,ord2,exterior_hider_52,two_copy_31
from .stage_internal_zn import replay_stage,clauses
from ..core import semantic_hash
from ..results import digest,snapshot

BOUNDS=(60,600,6000,60000)
BASELINE={'old':(389,519),'current':(415,507)}


def six_properties(S,A,pair):
    """Literal Lemma5.8 conditions; deliberately no t>g.index restriction."""
    i,j=pair['i'],pair['j'];g=engine.ell_glue(A,S.ell2)
    if g is None or not 0<=i<j<len(A)-1:return {'legal':False,'reason':'indices or selected ell unavailable'}
    eps=g['sign'];di=engine.heading(A[i][0],A[i+1][0]);dj=engine.heading(A[j][0],A[j+1][0])
    dx,dy=engine.sub(A[j][0],A[i][0]);direction='E' if eps>0 else 'W'
    horizontal=di==direction and dj==direction
    glue_i=S.port(A[i][1],direction);glue_j=S.port(A[j][1],direction)
    checks={'1_sender_side_of_ell':eps*(2*A[i][0][0]-S.ell2)>0,
        '2_horizontal_distance':abs(dx)>=3*S.m,'3_direction_of_displacement':eps*dx>0,
        '4_both_visible_same_sign':horizontal and engine.visible(A,i) and engine.visible(A,j),
        '5_same_positive_glue':glue_i is not None and glue_i==glue_j and S.bonds(A[i],A[i+1]) and S.bonds(A[j],A[j+1]),
        '6_vertical_distance':abs(dy)<=3*S.m}
    return {'legal':all(checks.values()),'checks':checks,'i':i,'j':j,'delta':(dx,dy),
        'selected_ell':g,'OURS_both_after_selected_ell':i>g['index'] and j>g['index']}


def six_catalog(S,A):
    """Independent sorted(j,i) generator of the six predicates, without OURS index guard."""
    g=engine.ell_glue(A,S.ell2)
    if g is None:return
    eps=g['sign'];direction='E' if eps>0 else 'W'
    hs=[i for i,c,y,d in engine.hedges(A) if d==direction and engine.visible(A,i) and
        S.bonds(A[i],A[i+1]) and eps*(2*A[i][0][0]-S.ell2)>0]
    for offset,j in enumerate(hs):
        for i in hs[:offset]:
            dx,dy=engine.sub(A[j][0],A[i][0]);label=S.port(A[i][1],direction)
            if label is not None and label==S.port(A[j][1],direction) and eps*dx>=3*S.m and abs(dy)<=3*S.m:
                yield {'i':i,'j':j,'delta':(dx,dy),'label':label}


def compare_catalogs(S,A,*,deadline=None):
    """Exact sorted-stream comparison; no second million-entry set/list."""
    ours,g=engine.rep_pairs(S,A,S.m);ours.sort(key=lambda p:(p['j'],p['i']))
    stream=iter(six_catalog(S,A));other=next(stream,None);cursor=0;shared=onlysix=onlyours=0;first=[]
    hs=hashlib.sha256();ho=hashlib.sha256();complete=True
    while other is not None or cursor<len(ours):
        if deadline is not None and time.process_time()>=deadline:complete=False;break
        own=ours[cursor] if cursor<len(ours) else None
        key=lambda p:(p['j'],p['i'])
        if own is not None and other is not None and key(own)==key(other):
            shared+=1;hs.update(json.dumps([other['i'],other['j'],other['delta']],separators=(',',':')).encode()+b'\n')
            ho.update(json.dumps([own['i'],own['j'],own['delta']],separators=(',',':')).encode()+b'\n')
            if tuple(own['delta'])!=tuple(other['delta']) or own['label']!=other['label']:raise ValueError('matched catalog indices disagree on literal data')
            cursor+=1;other=next(stream,None)
        elif other is not None and (own is None or key(other)<key(own)):
            onlysix+=1;hs.update(json.dumps([other['i'],other['j'],other['delta']],separators=(',',':')).encode()+b'\n')
            if len(first)<8:first.append({'only':'SIX_PROPERTIES','pair':other})
            other=next(stream,None)
        else:
            onlyours+=1;ho.update(json.dumps([own['i'],own['j'],own['delta']],separators=(',',':')).encode()+b'\n')
            if len(first)<8:first.append({'only':'OURS_rep_pairs','pair':own})
            cursor+=1
    result={'status':'MATCH' if complete and not onlysix and not onlyours else 'MISMATCH' if complete else 'UNKNOWN_CPU_CAP',
        'complete':complete,'OURS_catalog_count':len(ours),'six_catalog_count':shared+onlysix if complete else None,
        'compared_shared':shared,'six_only':onlysix,'OURS_only':onlyours,'first_differences':first,
        'six_stream_sha256':hs.hexdigest(),'OURS_stream_sha256':ho.hexdigest(),
        'scope':'six geometric predicates at the frozen fixture ell, not printed simulation hypotheses'}
    del ours
    return result


def load(root):
    path=Path(root)/'sim/fixtures/hosts/exterior_hider_52_91b.json';data=path.read_bytes();raw=json.loads(data)
    case=exterior_hider_52.literal_case(raw);description=hosts._description(case);S=harness.from_json(description)
    words={k:hosts._word(raw['paths'][k]) for k in ('O','P','V')}
    binding={'fixture_sha256':hashlib.sha256(data).hexdigest(),'domain_sha256':digest(list(words.values())),
        'system_hash':semantic_hash(S.physical_system),
        'call_context_sha256':digest({'types':S.types,'rank':S.rank,'h':S.h,'ell2':S.ell2,'m':S.m,'zone':description['zone'],'box':S.box})}
    return S,words,binding


def call_with_bounds(S,H,A,pair):
    return history.lemma_510_bounded(S,H,A,pair,BOUNDS)


def paid_escape(S,A,c):
    kind=hosts.classify_call(c)
    if kind=='ESCAPE_P1':W=exterior_hider_52.pump_to_escape(A,c)
    elif kind=='ESCAPE_P7_COMPLETE':W=two_copy_31.backward_word(A,c)
    elif kind=='ESCAPE_P9_COMPLETE' and c.get('A_S') is not None:
        W=A[:c['j']+1]+[(engine.add(p,c['delta']),t) for p,t in c['A_S'][c['i']+1:]]
    else:return {'status':'UNSUPPLIED','reason':'no supported finite source expression for this leaf','raw_class':kind}
    if W is None:return {'status':'UNKNOWN','reason':'finite pump witness unavailable or capped','raw_class':kind}
    checked=hosts.escape_expression(S,W,'same fresh legal REP call; original full seed')
    if 'literal' in checked:checked['literal']={k:v for k,v in checked['literal'].items() if k!='word'}
    return {'status':'MATCH' if checked['status']=='ESCAPE_WITNESS' else 'UNKNOWN','raw_class':kind,
        'source_pair':{'i':c['i'],'j':c['j'],'delta':c['delta']},'word':W,'word_sha256':digest(W),'check':checked,
        'H_independent_P1':kind=='ESCAPE_P1','scope':'this concrete Conclusion1 word, not all raw escape records'}


def response_key(c):
    """Exact inputs consumed by the stage-clause/replay comparison.

    S,O,P,ell and domain are fixed externally. Equal E/k and good flags give
    identical maximal replays/alpha. z/D are also retained conservatively.
    Pair-specific copy/deletion facts are NOT lifted to every group member.
    """
    return digest({k:c.get(k) for k in ('E','k','z','D','leaf') }|{'flags':{k:c.get(k) for k in ord2.GOOD_FIELDS}})


def add_good(groups,c,pair,*,group_cap=64,member_cap=10000,scope='MARGINAL_SCANNED'):
    key=response_key(c)
    if sum(len(g['members']) for g in groups.values())>=member_cap:return False,'GOOD_MEMBER_CAP'
    if key not in groups:
        if len(groups)>=group_cap:return False,'GOOD_GROUP_CAP'
        groups[key]={'representative_certificate':c,'members':[],'multiplicity':0,'group_key':key}
    groups[key]['members'].append({'i':pair['i'],'j':pair['j'],'delta':tuple(pair['delta']),
        'certificate_sha256':digest(c),'scope':scope})
    groups[key]['multiplicity']+=1
    return True,None


def marginal(root,role,*,seconds=300,group_cap=64,member_cap=10000,checkpoint=None):
    started=time.process_time();S,words,binding=load(root);H=list(words.values());A=words['O' if role=='old' else 'P']
    result={'status':'UNKNOWN_IN_PROGRESS','mode':role,'binding':binding,'scope':'all six-property choices on fixed finite H3, subject to explicit caps',
        'groups':{},'counts':{},'marginal':{'complete':False,'examined':0,'selected_policy':'ALL_LEGAL_REP_CHOICES sorted(j,i)'},
        'complete_actual_H':False,'global_confinement':'UNKNOWN',
        'bounds':{'periods':BOUNDS,'CPU_seconds':seconds,'good_groups':group_cap,'good_members':member_cap}}
    last_save=[-float('inf')]
    def save(force=False):
        result['cpu_seconds']=time.process_time()-started
        if not force and time.monotonic()-last_save[0]<1:return
        if checkpoint:checkpoint(result)
        last_save[0]=time.monotonic()
    save(True)
    originals={k:{'native':hosts.native_validation(S,W),'first_h':observe._first_h_membership(S,W),'in_zone':all(S.inbox(p) for p,t in W)} for k,W in words.items()}
    result['originals']=originals
    if not all(v['native']['status']=='MATCH' and v['first_h']['status']=='MATCH' and v['in_zone'] for v in originals.values()):
        result.update(status='UNKNOWN',first_failure='ORIGINAL_PATH_PREMISE');save(True);return result
    first=next(six_catalog(S,A),None)
    if first is None:result.update(status='MEASURED',first_failure='NO_SIX_PROPERTY_PAIR');save(True);return result
    first_c,first_bound=call_with_bounds(S,H,A,first)
    result['first_legal_choice']={'pair':first,'six_properties':six_properties(S,A,first),'bound_used':first_bound,
        'raw_class':hosts.classify_call(first_c),'paid_escape':paid_escape(S,A,first_c)}
    if result['first_legal_choice']['paid_escape']['status']=='MATCH':result['global_confinement']='REFUTED_BY_THIS_PAID_LITERAL_WITNESS'
    result['first_legal_choice']['corridor_for_this_choice']='NOT_CONSTRUCTED_CONCLUSION1_ESCAPE' if result['first_legal_choice']['paid_escape']['status']=='MATCH' else 'UNKNOWN'
    save(True)
    i,j=BASELINE[role];baseline={'i':i,'j':j,'delta':engine.sub(A[j][0],A[i][0]),'label':S.port(A[i][1],'E')}
    bc,bb=call_with_bounds(S,H,A,baseline)
    result['separate_fresh_baseline']={'pair':baseline,'certificate':bc,'bound_used':bb,'good':ord2.good(bc),
        'six_properties':six_properties(S,A,baseline),'coverage':'separate control, not counted as marginal prefix until encountered there',
        'policy':'historical baseline pair only; no preceding choice coverage is credited by this separate call'}
    save(True)
    result['catalog_comparison']=compare_catalogs(S,A,deadline=started+seconds);save(True)
    counts=Counter();rolling=hashlib.sha256();examined=0;stop='CPU_CAP';last=None;reused=0
    for pair in six_catalog(S,A):
        if time.process_time()-started>=seconds:break
        result['marginal']['active_pair']=pair;save()
        try:
            if (pair['i'],pair['j'])==(first['i'],first['j']):c,bound=first_c,first_bound;reused+=1
            elif (pair['i'],pair['j'])==(i,j):c,bound=bc,bb;reused+=1
            else:c,bound=call_with_bounds(S,H,A,pair)
            kind=hosts.classify_call(c)
            if ord2.good(c):
                validation=hosts.native_validation(S,c['E'])
                if validation['status']!='MATCH' or not all(S.inbox(p) and p[1]!=S.h for p,t in c['E']):
                    kind='UNKNOWN_GOOD_RECORD_PHYSICAL_VALIDATION'
                else:
                    okay,reason=add_good(result['groups'],c,pair,group_cap=group_cap,member_cap=member_cap)
                    if not okay:kind='UNKNOWN_'+reason
            counts[kind]+=1;examined+=1;last=pair
            rolling.update(json.dumps(snapshot({'pair':pair,'class':kind,'bound':bound,
                'good':ord2.good(c),'response_key':response_key(c) if ord2.good(c) else None}),sort_keys=True,separators=(',',':')).encode()+b'\n')
            result['counts']=dict(counts);result['marginal'].update(examined=examined,last_settled_pair=last,classification_stream_sha256=rolling.hexdigest())
            if kind=='CAPPED_UNKNOWN' or kind.startswith('UNKNOWN_'):stop=kind;break
        except (ValueError,KeyError,TypeError,RuntimeError,AssertionError,IndexError,MemoryError) as error:
            stop='UNKNOWN_WALL_DEADLINE' if 'UNKNOWN_WALL_DEADLINE' in str(error) else 'UNKNOWN_CALL_ERROR'
            result['marginal']['error']=type(error).__name__+': '+str(error);break
    else:stop=None
    complete=stop is None;total=result['catalog_comparison'].get('six_catalog_count')
    result['marginal'].update(complete=complete,stop_reason=stop,examined=examined,
        unexamined_choices=None if total is None else total-examined,
        unresolved_examined=sum(n for k,n in counts.items() if k=='CAPPED_UNKNOWN' or k.startswith('UNKNOWN_')),
        separate_fresh_control_calls=2,control_calls_reused_in_prefix=reused,
        scope='contiguous six-catalog prefix; baseline and initial example reuse fresh exact calls but do not add prefix counts')
    result['raw_escape_validation_scope']='only first_legal_choice has independently paid literal witness; other raw leaf counts are not additional validated escapes'
    result['status']='MEASURED_COMPLETE_MARGINAL' if complete else 'UNKNOWN_PARTIAL_MARGINAL';save(True);return result


def normalize_cert(c):
    c=dict(c)
    for key in ('A','E','D','Q','W','A_R','A_S'):
        if c.get(key) is not None:c[key]=hosts._word(c[key])
    for key in ('z','z_Q','w','at'):
        if c.get(key) is not None:c[key]=hosts._word([c[key]])[0]
    if c.get('delta') is not None:c['delta']=tuple(c['delta'])
    return c


def group_choices(row):
    groups={key:dict(value,representative_certificate=normalize_cert(value['representative_certificate'])) for key,value in row['groups'].items()}
    baseline=row['separate_fresh_baseline'];c=normalize_cert(baseline['certificate']);key=response_key(c)
    pair=baseline['pair']
    if baseline['good'] and baseline['six_properties']['legal'] and not any((m['i'],m['j'])==(pair['i'],pair['j']) for g in groups.values() for m in g['members']):
        add_good(groups,c,pair,group_cap=len(groups)+1,member_cap=sum(len(g['members']) for g in groups.values())+1,scope='SEPARATE_BASELINE_NOT_MARGINAL_COVERAGE')
    frozen_pair=BASELINE[row['mode']]
    return dict(sorted(groups.items(),key=lambda item:(
        0 if any((m['i'],m['j'])==frozen_pair for m in item[1]['members']) else 1,item[0])))


def corridor_scope(predicates_hold,side,exit_splice_hides,*,dual_P4=None,exit_path=None):
    retained=side.get('retained',{})
    reversed_=retained.get('epsilon_priority_side')=='PRIORITY' if retained.get('status')=='GEOMETRIC_TURN' else None
    features=[predicates_hold,dual_P4,reversed_,exit_path,exit_splice_hides]
    return {'stage_predicates_hold':predicates_hold,'C9_reversed_local':reversed_,
        'dual_P4':dual_P4,'exit_splice_positive_simple_first_h':exit_path,'exit_splice_hides_old_cutoff':exit_splice_hides,
        'finite_corridor_features_survive':False if False in features else True if all(v is True for v in features) else None,
        'remaining_A_E_fields':'UNSUPPLIED_UNLESS_SEPARATELY_RECORDED',
        'scope':'stage predicates + dualP4 + first retained geometric priority reversal + legal literal exit-splice hider; global C9 not inferred'}


def cross(root,old_path,current_path,*,seconds=30,cross_cap=4096,checkpoint=None):
    started=time.process_time();S,words,binding=load(root);O,P=words['O'],words['P'];rows=[];input_bindings={}
    for role,path in (('old',old_path),('current',current_path)):
        data=Path(path).read_bytes();row=json.loads(data)
        if row['binding']!=binding or row['mode']!=role:raise ValueError('marginal source/domain/role binding mismatch')
        input_bindings[role]={'path':str(path),'sha256':hashlib.sha256(data).hexdigest()};rows.append(row)
    old,current=map(group_choices,rows);possible=len(old)*len(current);attempts=[];status='COMPLETE_COLLECTED_GROUP_CROSS'
    result={'status':'UNKNOWN_IN_PROGRESS','binding':binding,'input_receipts':input_bindings,'groups_old':len(old),'groups_current':len(current),
        'collected_group_pairs':possible,'full_choice_pair_count':None,'attempts':attempts,'caps':{'group_pairs':cross_cap,'CPU_seconds':seconds},
        'scope':'stage-response groups from bounded marginal audits plus explicit baseline; neither actual H nor all printed enclosing branches'}
    totals=[r.get('catalog_comparison',{}).get('six_catalog_count') for r in rows]
    if all(n is not None for n in totals):result['full_choice_pair_count']=totals[0]*totals[1]
    def save():
        result['cpu_seconds']=time.process_time()-started
        if checkpoint:checkpoint(result)
    save()
    for (ok,og),(pk,pg) in itertools.product(old.items(),current.items()):
        if len(attempts)>=cross_cap or time.process_time()-started>=seconds:status='UNKNOWN_COLLECTED_CROSS_CAP';break
        oc,pc=og['representative_certificate'],pg['representative_certificate'];item={'old_group':ok,'current_group':pk,
            'old_members':og['members'],'current_members':pg['members'],'member_choice_pairs':og['multiplicity']*pg['multiplicity']}
        try:
            stage,scans,alpha=replay_stage(S,O,P,oc,pc);ledger=clauses(S,stage,scans,False);values=dict(ledger['values'])
            values['4']=all(ord2.good(c) and hosts.native_validation(S,c['E'])['status']=='MATCH' and all(S.inbox(p) for p,t in c['E']) for c in (oc,pc))
            legal=all(six_properties(S,A,{'i':c['i'],'j':c['j']})['legal'] for A,c in ((O,oc),(P,pc)))
            values['8']=legal
            ours8=any((m['i'],m['j'])==BASELINE['old'] for m in og['members']) and any((m['i'],m['j'])==BASELINE['current'] for m in pg['members'])
            item.update(status='MEASURED',printed_choice_clauses=values,
                first_failed_printed_local_clause=next((k for k,v in values.items() if v is not True),None),
                stage_predicates_hold=all(v is True for v in values.values()),
                dual_P4=oc.get('leaf')=='P4' and pc.get('leaf')=='P4',
                OURS_FIRST_COMPLETE_pair_present_in_group=ours8,
                OURS_FIRST_COMPLETE_choice_pair_count=int(ours8),
                OURS_clause8_scope='only the original FIRST-COMPLETE pair combination, not all group members',
                replays=[{k:s.get(k) for k in ('strict','new_placements','stop','legal_prefix','current_compatible_after')} for s in scans],
                side_relation=ledger['side_relation'])
            hides=None;exit_path=None
            if item['stage_predicates_hold']:
                package=observe.intersection_package(S,stage,internal_computation=True)
                cutoff=oc['k'];col=O[cutoff][0][0]+O[cutoff+1][0][0];height=O[cutoff][0][1]
                F=stage['old_F'];positions={p:(n,t) for n,(p,t) in enumerate(F)}
                contacts=[(a,positions[p][0]) for a,(p,t) in enumerate(P) if p in positions and observe._type_equal(S,t,positions[p][1])]
                if contacts:
                    a,r=max(contacts);Q=F[:r+1]+P[a+1:];hits=engine.ray_hit(col,height,Q);hides=bool(hits)
                    native=hosts.native_validation(S,Q);first_h=observe._first_h_membership(S,Q)
                    exit_path=native['status']=='MATCH' and first_h['status']=='MATCH'
                    item['exit_splice']={'a_star':a,'r_star':r,'formula':'old_F[:r+1]+P[a+1:]',
                        'choice':'largest current index, then old index, among all P/old_F full-tile agreements',
                        'word_sha256':digest(Q),'tiles':len(Q),'native':native,'first_h':first_h,
                        'matches_package_primary_Q':(package.get('primary') or {}).get('Q')==Q}
                    item['exit_splice_cutoff_hiders']=[]
                    for n in hits:
                        membership=[]
                        for pos,t in Q[n:n+2]:
                            entry=positions.get(pos)
                            membership.append({'position':pos,'old_F_index':entry[0] if entry else None,
                                'same_fulltype':bool(entry and observe._type_equal(S,t,entry[1]))})
                        item['exit_splice_cutoff_hiders'].append({'edge_index_in_Q':n,'endpoints':Q[n:n+2],
                            'current_P_edge_index':a+n-r if n>=r else None,'old_F_endpoint_membership':membership})
                for entry in (package.get('primary'),package.get('alternate_retained')):
                    if isinstance(entry,dict) and entry.get('Q') is not None:
                        W=entry.pop('Q');entry['Q_binding']={'tiles':len(W),'word_sha256':digest(W)}
                item['intersection_package']=package
                hits=engine.ray_hit(col,height,P)
                item['whole_original_P_cutoff_hiders']=[{'edge_index':n,'endpoints':P[n:n+2]} for n in hits]
                item['first_hider_index']=min(hits) if hits else None
                item['lowest_hider_index']=min(hits,key=lambda n:(P[n][0][1],n)) if hits else None
            item['corridor_scope']=corridor_scope(item['stage_predicates_hold'],ledger['side_relation'],hides,
                dual_P4=item['dual_P4'],exit_path=exit_path)
            item['full_printed_stage_admission']='UNSUPPLIED: fixed H3 and frame are not complete printed simulation hypotheses'
        except (ValueError,KeyError,TypeError,RuntimeError,AssertionError,IndexError,MemoryError) as error:
            item.update(status='UNKNOWN',error=type(error).__name__+': '+str(error))
        attempts.append(item);save()
    result.update(status=status,collected_group_pairs_tested=len(attempts),
        all_legal_choice_pairs_scope='COMPLETE_ENUMERATED_RAW_CALL_CHOICES' if status=='COMPLETE_COLLECTED_GROUP_CROSS' and all(r['marginal']['complete'] for r in rows) and all(a['status']=='MEASURED' for a in attempts) else 'UNKNOWN_UNSEEN_OR_UNRESOLVED_CHOICES',
        escape_choices='paid fresh P1 examples are separate legal alternatives terminating the printed global argument; not an enclosing-reference stage')
    save();return result


def pending_clause6(old_groups,current_groups,measured,old_audits):
    """Only a verified incompatible old alpha excludes an untested pair.

    Clause6 is P-compatibility after the old replay. It cannot depend on the
    current reference, which has not yet been replayed. No other clause is
    assigned a truth value by this shortcut.
    """
    pending=[]
    for old,current in itertools.product(old_groups,current_groups):
        if (old,current) in measured:continue
        audit=old_audits.get(old,{})
        excluded=audit.get('validated') is True and audit.get('current_P_compatible') is False
        pending.append({'old_group':old,'current_group':current,
            'status':'EXCLUDED_CLAUSE_6' if excluded else 'UNKNOWN',
            'clause6':False if excluded else None,'other_stage_clauses':'NOT_EVALUATED'})
    return pending


def complete_clause6(root,old_path,current_path,cross_path,*,seconds=60,checkpoint=None):
    started=time.process_time();S,words,binding=load(root);O,P=words['O'],words['P'];rows=[];sources={}
    for role,path in (('old',old_path),('current',current_path),('cross',cross_path)):
        data=Path(path).read_bytes();row=json.loads(data)
        if row['binding']!=binding:raise ValueError('completion system/domain binding mismatch: '+role)
        if role!='cross' and row['mode']!=role:raise ValueError('completion marginal role mismatch')
        rows.append(row);sources[role]={'path':str(path),'sha256':hashlib.sha256(data).hexdigest()}
    old_row,current_row,cross_row=rows
    for role in ('old','current'):
        if cross_row['input_receipts'][role]['sha256']!=sources[role]['sha256']:
            raise ValueError('cross marginal artifact SHA mismatch: '+role)
    old,current=group_choices(old_row),group_choices(current_row);measured={}
    for n,item in enumerate(cross_row['attempts']):
        key=item['old_group'],item['current_group']
        if key in measured or key[0] not in old or key[1] not in current or item['status']!='MEASURED':
            raise ValueError('cross attempt duplicated, out of domain, or not MEASURED')
        measured[key]=n
    result={'status':'UNKNOWN_IN_PROGRESS','mode':'complete6','binding':binding,'input_receipts':sources,
        'old_group_count':len(old),'current_group_count':len(current),'collected_group_pairs':len(old)*len(current),
        'existing_full_cross_measurements':len(measured),'old_group_replay_audits':{},
        'all_REP_choice_universe':'UNKNOWN_PARTIAL_MARGINALS',
        'scope':'complete collected group classification using old-alpha clause6 only; no full-stage assertions for new exclusions'}
    def save():
        result['cpu_seconds']=time.process_time()-started
        if checkpoint:checkpoint(result)
    save()
    for key,group in old.items():
        if time.process_time()-started>=seconds:result['cap_reason']='CPU_CAP';break
        c=group['representative_certificate'];audit={'validated':False,'current_P_compatible':None}
        try:
            if c.get('A')!=O or not ord2.good(c):raise ValueError('old certificate original/good binding mismatch')
            if response_key(c)!=key:raise ValueError('old representative response hash mismatch')
            E=c['E'];native=hosts.native_validation(S,E)
            audit.update(native=native,E_sha256=digest(E),E_tiles=len(E))
            if native['status']!='MATCH':raise ValueError('old E is not a native seed-rooted path')
            retained,alpha=engine.replay(S,dict(S.seed),E)
            fullgrown=len(retained)==len(E) and all(p in alpha and observe._type_equal(S,t,alpha[p]) for p,t in E)
            audit.update(full_grown=fullgrown,retained_tiles=len(retained),alpha_sha256=digest(observe._tiles(alpha)),
                validated=fullgrown,current_P_compatible=observe._compatible(S,alpha,P) if fullgrown else None,
                scope='fresh shared-core maximal old replay from original full seed; independent of current reference')
        except (ValueError,KeyError,TypeError,RuntimeError,AssertionError,IndexError,MemoryError) as error:
            audit['error']=type(error).__name__+': '+str(error)
        result['old_group_replay_audits'][key]=audit;save()
    pending=pending_clause6(old,current,measured,result['old_group_replay_audits'])
    result['previously_untested_group_pairs']=pending
    unresolved_existing=sum(item.get('first_failed_printed_local_clause') is None and
        item.get('corridor_scope',{}).get('finite_corridor_features_survive') is None for item in cross_row['attempts'])
    result['counts']={'existing_full_cross_measurements':len(measured),
        'existing_corridor_features':sum(item.get('corridor_scope',{}).get('finite_corridor_features_survive') is True for item in cross_row['attempts']),
        'existing_first_failure_clause6':sum(item.get('first_failed_printed_local_clause')=='6' for item in cross_row['attempts']),
        'unresolved_existing_classifications':unresolved_existing,
        'new_uniform_clause6_exclusions':sum(item['status']=='EXCLUDED_CLAUSE_6' for item in pending),
        'unresolved_collected_pairs':unresolved_existing+sum(item['status']=='UNKNOWN' for item in pending)}
    result['collected_pair_classification_complete']=result['counts']['unresolved_collected_pairs']==0
    result['status']='COMPLETE_COLLECTED_CLASSIFICATION' if result['collected_pair_classification_complete'] else 'UNKNOWN_COLLECTED_CLASSIFICATION'
    result['new_exclusion_evidence_scope']='only clause6 false; clauses1-5/7-8, side and package not re-evaluated on these pairs'
    save();return result


def east_prefix_tables(A):
    bad=[0];maximum=[];running=-float('inf')
    for n,(pos,t) in enumerate(A):
        running=max(running,pos[0]);maximum.append(running)
        if n:
            before=A[n-1][0];bad.append(bad[-1]+int(pos!=(before[0]+1,before[1])))
    return bad,maximum


def straight_tail_checks(S,A,pair,bad,maximum,seed_max):
    """Uniform P1 proof guard, not an alternative attachment implementation.

    All i..j-1 steps E imply L=j-i=dx>0, dy=0. Matching output glue at i/j
    pays j -> translated(i+1); each later translated period has the same
    bonds. Every future tile has x=x_j+n, n>=1. Prefix/seed maxima exclude
    all old collisions, and strict x increase excludes copy/copy collisions.
    The fixed row cannot reach h; flippedL has a global finite x upper bound.
    """
    i,j=pair['i'],pair['j'];L=j-i;dx,dy=engine.sub(A[j][0],A[i][0]);x,y=A[j][0]
    seam=((x+1,y),A[i+1][1])
    checks={'all_period_steps_unit_E':bad[j]-bad[i]==0,
        'period_dx_equals_positive_length':dx==L and L>0,'period_dy_zero':dy==0,
        'seed_max_not_ahead':seed_max<=x,'native_prefix_max_not_ahead':maximum[j]<=x,
        'same_positive_outgoing_glue':S.port(A[i][1],'E') is not None and S.port(A[i][1],'E')==S.port(A[j][1],'E'),
        'translated_seam_core_bond':S.bonds(A[j],seam),'fixed_row_below_h':y<S.h}
    return {'certified':all(checks.values()),'checks':checks,'i':i,'j':j,'delta':(dx,dy),
        'period_length':L,'x_j':x,'row':y,'prefix_max_x':maximum[j],'seed_max_x':seed_max}


def tail_certificate(root,marginal_path,*,seconds=60,checkpoint=None):
    started=time.process_time();S,words,binding=load(root);data=Path(marginal_path).read_bytes();prior=json.loads(data)
    if prior['binding']!=binding or prior['mode'] not in ('old','current'):raise ValueError('tail marginal binding mismatch')
    role=prior['mode'];A=words['O' if role=='old' else 'P'];comp=prior['catalog_comparison']
    if not comp['complete'] or comp['status']!='MATCH':raise ValueError('tail requires complete exact six/OURS catalog comparison')
    count=prior['marginal']['examined'];boundary=prior['marginal'].get('last_settled_pair')
    if type(count) is not int or count<0:raise ValueError('invalid examined prefix length')
    raw=json.loads((Path(root)/'sim/fixtures/hosts/exterior_hider_52_91b.json').read_text())
    description=hosts._description(exterior_hider_52.literal_case(raw));zone=description['zone']
    if zone.get('kind')!='flippedL' or zone.get('m')!=S.m or type(zone.get('N')) is not int:
        raise ValueError('uniform horizontal bound unsupported for this zone')
    M=(zone['N']+3)*S.m-1;native=hosts.native_validation(S,A);first_h=observe._first_h_membership(S,A)
    if native['status']!='MATCH' or first_h['status']!='MATCH' or not all(S.inbox(p) for p,t in A):
        raise ValueError('tail original is not a positive simple in-zone first-h word')
    bad,maximum=east_prefix_tables(A);seed_max=max(p[0] for p in S.seed)
    result={'status':'UNKNOWN_IN_PROGRESS','mode':'tailcert','role':role,'binding':binding,
        'marginal_receipt':{'path':str(marginal_path),'sha256':hashlib.sha256(data).hexdigest()},
        'examined_raw_prefix':count,'global_zone_x_upper':M,'zone':zone,
        'original_validation':{'native':native,'first_h':first_h},'counterexamples':[],
        'scope':'uniform mathematical P1 certificate on unexamined six-property tail; no extra raw Lemma5.10 calls'}
    def save():
        result['cpu_seconds']=time.process_time()-started
        if checkpoint:checkpoint(result)
    save();sha=hashlib.sha256();seen=tail=failed=0;first=last=None;boundary_match=(count==0 and boundary is None);complete=True
    for ordinal,pair in enumerate(six_catalog(S,A)):
        if ordinal%1024==0 and time.process_time()-started>=seconds:complete=False;break
        sha.update(json.dumps([pair['i'],pair['j'],pair['delta']],separators=(',',':')).encode()+b'\n');seen+=1
        if ordinal==count-1:boundary_match=all(pair[k]==boundary[k] if k!='delta' else tuple(pair[k])==tuple(boundary[k]) for k in ('i','j','delta'))
        if ordinal<count:continue
        proof=straight_tail_checks(S,A,pair,bad,maximum,seed_max);tail+=1
        if first is None:first=pair
        last=pair
        if not proof['certified']:
            failed+=1
            if len(result['counterexamples'])<8:result['counterexamples'].append(dict(pair=pair,proof=proof))
    result.update(full_stream_complete=complete,full_stream_count=seen,unexamined_pairs_checked=tail,
        failed_tail_predicates=failed,last_raw_prefix_pair_matches=boundary_match,
        six_catalog_sha256=sha.hexdigest(),catalog_count_matches=seen==comp['six_catalog_count'],
        catalog_hash_matches=sha.hexdigest()==comp['six_stream_sha256'])
    uniform=complete and boundary_match and seen==comp['six_catalog_count'] and sha.hexdigest()==comp['six_stream_sha256'] and failed==0
    result['uniform_tail_predicates_hold']=uniform;save()
    examples=[]
    if uniform:
        for pair in [p for n,p in enumerate((first,last)) if p is not None and (n==0 or p!=first)]:
            j=pair['j'];steps=M+1-A[j][0][0]
            if steps<1 or j+1+steps>20000:examples.append({'pair':pair,'status':'UNSUPPLIED_EXAMPLE_BOUND'});continue
            W=A[:j+1]+[engine.pump_word(A,pair['i'],j,n) for n in range(j+1,j+1+steps)]
            checked=hosts.escape_expression(S,W,'uniform east-period certificate, no raw call')
            if 'literal' in checked:checked['literal']={k:v for k,v in checked['literal'].items() if k!='word'}
            examples.append({'pair':pair,'proof':straight_tail_checks(S,A,pair,bad,maximum,seed_max),
                'status':'MATCH' if checked['status']=='ESCAPE_WITNESS' else 'UNKNOWN','word':W,'word_sha256':digest(W),
                'whole_word_native':hosts.native_validation(S,W),'escape':checked})
    result['first_last_tail_core_examples']=examples
    examples_ok=not tail or bool(examples) and all(e['status']=='MATCH' and e.get('whole_word_native',{}).get('status')=='MATCH' for e in examples)
    result['representative_validation_complete']=examples_ok
    certified=uniform and examples_ok
    result['tail_mathematically_certified_P1']=certified
    unknown_prefix=sum(n for k,n in prior['counts'].items() if k=='CAPPED_UNKNOWN' or k.startswith('UNKNOWN_'))
    good_prefix=sum(prior['counts'].get(k,0) for k in ('ENCLOSING_P4_GOOD','ENCLOSING_P8a_GOOD','ENCLOSING_P9_GOOD'))
    members=sum(len(g['members']) for g in prior['groups'].values())
    result['prefix_accounting']={'sum_class_counts':sum(prior['counts'].values()),'examined':count,
        'unknown_examined':unknown_prefix,'raw_good_calls':good_prefix,'explicit_good_group_members':members}
    result['good_groups_exhaustive_in_fixed_H3']=certified and unknown_prefix==0 and sum(prior['counts'].values())==count and good_prefix==members
    result['raw_call_counts_unchanged']=True
    result['status']='CERTIFIED_UNEXAMINED_TAIL_P1' if certified else 'UNKNOWN_TAIL_CERTIFICATE';save();return result


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--mode',choices=('old','current','cross','complete6','tailcert'),required=True)
    p.add_argument('--out',required=True);p.add_argument('--old-receipt');p.add_argument('--current-receipt');p.add_argument('--seconds',type=float)
    p.add_argument('--cross-receipt')
    p.add_argument('--marginal-receipt')
    p.add_argument('--wall-seconds',type=float,default=540)
    p.add_argument('--group-cap',type=int,default=64);p.add_argument('--member-cap',type=int,default=10000);p.add_argument('--cross-cap',type=int,default=4096);a=p.parse_args()
    root=Path(__file__).resolve().parents[2];target=Path(a.out)
    if target.exists():raise ValueError('refusing receipt overwrite')
    target.parent.mkdir(parents=True,exist_ok=True)
    identity={'source_commit':subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip(),
        'driver_wall_seconds':a.wall_seconds,
        'source_sha256':{str(path.relative_to(root)):hashlib.sha256(path.read_bytes()).hexdigest() for path in (Path(__file__),Path(engine.__file__),Path(observe.__file__))}}
    def save(value):target.write_text(json.dumps(snapshot(dict(value,**identity)),sort_keys=True,indent=2)+'\n')
    def wall_stop(signum,frame):raise RuntimeError('UNKNOWN_WALL_DEADLINE')
    signal.signal(signal.SIGALRM,wall_stop);signal.setitimer(signal.ITIMER_REAL,a.wall_seconds)
    try:
        if a.mode=='tailcert':value=tail_certificate(root,a.marginal_receipt,seconds=a.seconds or 60,checkpoint=save)
        elif a.mode=='complete6':value=complete_clause6(root,a.old_receipt,a.current_receipt,a.cross_receipt,seconds=a.seconds or 60,checkpoint=save)
        elif a.mode=='cross':value=cross(root,a.old_receipt,a.current_receipt,seconds=a.seconds or 30,cross_cap=a.cross_cap,checkpoint=save)
        else:value=marginal(root,a.mode,seconds=a.seconds or 300,group_cap=a.group_cap,member_cap=a.member_cap,checkpoint=save)
    except (ValueError,KeyError,TypeError,RuntimeError,AssertionError,IndexError,MemoryError) as error:
        value=json.loads(target.read_text()) if target.exists() else {};value.update(status='UNKNOWN',error=type(error).__name__+': '+str(error));save(value);raise
    finally:signal.setitimer(signal.ITIMER_REAL,0)
    save(value)


if __name__=='__main__':main()
