"""Literal S54 TWO-COPY-31 and bounded maintained-engine reproduction.

The external host source is transcribed as data/construction only. No external
checker is imported. Direct selected-call evidence and canonical selection are
separate modes; neither supplies complete physical H or global confinement.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time
from unittest.mock import patch

if __package__ in (None,''):
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]));__package__='sim.mw17'
from . import engine,hosts,harness,observe,ord2
from ..core import replay_literal,legal_attachments
from ..results import digest,snapshot

TABLE='''Seed . r . .
Run . r . r
Fork pre r . r
Join down r . r
PreRise . top pre .
PreTurn . . down top
Access . cc . r
G1 rd q1 . cc
Target to . . q1
CopyC v0 cur to .
OldTopCorner . ot v0 .
OldTopH . ot . ot
OldTopEnd . . od ot
OldDown od . od .
OldToG od cc . .
B1 u1 . . q1
U1 u2 . u1 .
MidN u3 . u2 .
CurTopCorner . ct u3 .
CurTopH . ct . ct
CurTopEnd . . cv ct
ReturnCorner cv . . rt
ReturnH . rt . rt
ReturnDown . rt rd .
ReturnVert rd . rd .
OldActual . oh to .
OldTailH . oh . oh
OldTailCorner up . . oh
CurrentCorridor . cur . cur
UpCornerC up . . cur
UpV up . up .'''


def build_fixture():
    rows={parts[0]:[None if g=='.' else g for g in parts[1:]] for line in TABLE.splitlines() if (parts:=line.split())}
    K=len(set(tuple(r) for r in rows.values()));N=20*(K+1);ell2=2*K*7+11
    a=(ell2+1)//2+20;b=a+100;c=a+300;tower=2*N
    common=[[1,0,'Run'],[2,0,'Fork'],[3,0,'Join']]
    common += [[x,0,'Run'] for x in range(4,a-1)]+[[a-1,0,'Access'],[a,0,'G1']]
    common += [[a+1,0,'Target'],[a+1,1,'CopyC'],[a+1,2,'OldTopCorner']]
    common += [[x,2,'OldTopH'] for x in range(a+2,b-1)]
    common += [[b-1,2,'OldTopEnd'],[b-1,1,'OldDown'],[b-1,0,'OldToG'],[b,0,'G1']]
    common += [[b+1,0,'B1'],[b+1,1,'U1'],[b+1,2,'MidN'],[b+1,3,'CurTopCorner']]
    common += [[x,3,'CurTopH'] for x in range(b+2,c+3)]
    common += [[c+3,3,'CurTopEnd'],[c+3,2,'ReturnCorner'],[c+2,2,'ReturnH'],[c+1,2,'ReturnH'],
               [c,2,'ReturnDown'],[c,1,'ReturnVert'],[c,0,'G1'],[c+1,0,'Target']]
    O=common+[[c+1,1,'OldActual']]+[[x,1,'OldTailH'] for x in range(c+2,tower)]+[[tower,1,'OldTailCorner']]+[[tower,y,'UpV'] for y in range(2,21)]
    P=common[:2]+[[2,1,'PreRise'],[3,1,'PreTurn']]+common[2:]
    P += [[c+1,1,'CopyC']]+[[x,1,'CurrentCorridor'] for x in range(c+2,tower)]+[[tower,1,'UpCornerC']]+[[tower,y,'UpV'] for y in range(2,21)]
    return {'schema':'full-table-v1','id':'TWO-COPY-31','classification':'RELAXED_D2',
        'source':{'paper':'[historical locator omitted]','paper_sha256':'739fde92c680f1ff32085ed107bad69baf4c7435e70783114367a4696f8ea6b0',
            'host_commit':'3b335278ed1823309beda0036e266df0f3335930',
            'host_path':'[historical locator omitted]',
            'host_sha256':'f2ecbd75dc2dc3cb7e6bc0fddc222c68e16f141971ebfd0a1635273bff52c264',
            'runtime_external_engine_import':False},
        'table_NESW':rows,'rank':{name:n for n,name in enumerate(rows)},'seed':[[0,0,'Seed']],
        'K':K,'m':2,'N':N,'h':20,'ell2':ell2,'native_seed_parent':[0,0,'Seed'],
        'native_word':O,'displayed_first_h_words':{'old':O,'current':P},
        'designated_pairs':{'old':{'i':242,'j':558,'delta':[300,0]},
                            'current':{'i':348,'j':560,'delta':[200,0]},
                            'inherited':{'i':244,'j':560,'delta':[300,0]}},
        'scope':'literal D2 only; no complete H or all-production confinement'}


def backward_word(original,certificate):
    """Literal P6 expression, including the branch where engine omits W."""
    i,j=certificate['i'],certificate['j'];delta=tuple(certificate['delta'])
    if not 0<=i<j<len(original) or 'A_R' not in certificate:
        raise ValueError('source-bound P6 expression data missing')
    return original[:i+1]+[(engine.sub(p,delta),t) for p,t in certificate['A_R'][j+1:]]


def run_check(case,*,mode='selected',seconds=540,checkpoint=None):
    started=time.process_time();d=hosts._description(case);S=harness.from_json(d)
    O,P=(hosts._word(case['displayed_first_h_words'][k]) for k in ('old','current'));paths=[O,P]
    result={'status':'UNKNOWN_IN_PROGRESS','mode':mode,'scope':'RELAXED D2; complete H/global confinement not supplied',
            'checks':{},'domain_sha256':digest(paths),'canonical_policy':'NOT_RUN','calls':{}}
    def check(name,measured,expected):
        result['checks'][name]={'measured':measured,'expected':expected,'verdict':'MATCH' if measured==expected else 'MISMATCH'}
    def save():
        result['cpu_seconds']=time.process_time()-started
        if checkpoint:checkpoint(result)
    check('frame',observe.frame_checks(d)['holds'],True)
    result['originals']={}
    for name,word,expected in (('old',O,1316),('current',P,1318)):
        native=hosts.native_validation(S,word);membership=observe._first_h_membership(S,word)
        result['originals'][name]={'native':native,'first_h':membership,'in_Z':all(S.inbox(p) for p,t in word),'tiles':len(word)}
        check(name+'_physical_first_h',native['status']=='MATCH' and membership['status']=='MATCH' and result['originals'][name]['in_Z'],True)
        check(name+'_tiles',len(word),expected)
    save()
    if any(c['verdict']=='MISMATCH' for c in result['checks'].values()):
        result['status']='MISMATCH';save();return result
    catalogs={};gs={name:engine.ell_glue(word,S.ell2) for name,word in (('old',O),('current',P))}
    roles=('old','current') if mode=='selected' else (mode,)
    for name in roles:
        word=O if name=='old' else P;catalogs[name]=engine.rep_pairs(S,word,S.m)[0]
        check(name+'_REP_catalog_count',len(catalogs[name]),289909)
    if mode!='selected':
        name=mode;word=O if name=='old' else P;raw=engine.lemma_510
        progress={'pairs_started':0,'engine_invocations':0,'last_pair':None,'last_class':None,
                  'class_counts_current_final_or_provisional':{}};last_write=[0.];classes={}
        def tracked(system,H,A,pair,g,**kwargs):
            key=[pair['i'],pair['j']]
            if key!=progress['last_pair']:progress['pairs_started']+=1
            progress.update(last_pair=key,engine_invocations=progress['engine_invocations']+1,
                            requested_period_bound=kwargs.get('box_periods',60),last_class=None)
            result['canonical_progress']=progress
            if time.process_time()-last_write[0]>=1:save();last_write[0]=time.process_time()
            cert=raw(system,H,A,pair,g,**kwargs);kind=hosts.classify_call(cert);progress['last_class']=kind
            tuplekey=tuple(key);oldkind=classes.get(tuplekey);counts=progress['class_counts_current_final_or_provisional']
            if oldkind:counts[oldkind]-=1
            counts[kind]=counts.get(kind,0)+1;classes[tuplekey]=kind
            progress['pairs_with_returned_computation']=len(classes)
            progress['provisional_capped_pairs']=counts.get('CAPPED_UNKNOWN',0)
            return cert
        with patch.object(engine,'lemma_510',tracked):
            chosen,cert,summary=hosts.select_first_complete(S,paths,word,gs[name],catalogs[name],deadline=started+seconds)
        result.update(canonical_policy='FIRST-COMPLETE least(j,i), original fullseed/exact D2',selection=summary)
        expected=case['designated_pairs'][name]
        check(name+'_canonical_pair',None if chosen is None else [catalogs[name][chosen]['i'],catalogs[name][chosen]['j']],[expected['i'],expected['j']])
        check(name+'_canonical_calls',summary['pairs_examined'],23093 if name=='old' else 23094)
        expected_counts={'ESCAPE_P1':23092,'ENCLOSING_P4_GOOD':1}
        if name=='current':expected_counts['ESCAPE_P7_COMPLETE']=1
        check(name+'_canonical_leaf_counts',summary['class_counts'],expected_counts)
        result['status']='UNKNOWN' if summary['status'].startswith('UNKNOWN') else 'MATCH' if all(c['verdict']=='MATCH' for c in result['checks'].values()) else 'MISMATCH'
        save();return result
    selected={};indices={}
    for name,word in (('old',O),('current',P),('inherited',P)):
        pair=case['designated_pairs'][name];catalog=catalogs['old' if name=='old' else 'current']
        pi=next((n for n,q in enumerate(catalog) if (q['i'],q['j'])==(pair['i'],pair['j'])),None)
        check(name+'_actual_REP',pi is not None,True)
        if pi is None:continue
        cert=engine.lemma_510(S,paths,word,catalog[pi],gs['old' if name=='old' else 'current'],box_periods=600)
        selected[name]=cert;indices[name]=pi
        result['calls'][name]={'pair':catalog[pi],'catalog_index':pi,'certificate_sha256':digest(cert),
            'leaf':cert.get('leaf'),'reason':cert.get('reason'),'good':ord2.good(cert),
            'E_tiles':len(cert.get('E',[])),'Q_tiles':len(cert.get('Q',[])),
            'Rplus_size':cert.get('Rplus_size'),'r':cert.get('r'),'z_Q':cert.get('z_Q')}
        check(name+'_call_leaf',cert.get('leaf'),'ESCAPE' if name=='inherited' else 'P4')
        check(name+'_candidate_family_size',cert.get('Rplus_size'),1 if name=='inherited' else 0)
        if name!='inherited':check(name+'_all_good_flags',ord2.good(cert),True)
        else:
            check('inherited_call_not_good',ord2.good(cert),False)
            check('inherited_reason_P6',cert.get('reason','').startswith('P6:'),True)
            check('inherited_unique_P5_candidate_is_P',cert.get('A_R'),P)
    save()
    if not all(k in selected for k in ('old','current','inherited')):
        result['status']='MISMATCH';save();return result
    oc,cc,ic=(selected[k] for k in ('old','current','inherited'))
    inherited_word=backward_word(P,ic)
    inherited=hosts.escape_expression(S,inherited_word,'P[:i+1] + (actual A_R[j+1:] - delta)')
    result['inherited_P6_word']={'expression_check':inherited,'word_tiles':len(inherited_word),
                               'word_sha256':digest(inherited_word),'actual_W_stop':ic.get('W_stop')}
    check('inherited_P6_word_tiles',len(inherited_word),1002)
    check('inherited_P6_firstoutside',(inherited.get('literal',{}).get('first_outside_on_word') or {}).get('position'),[980,4])
    alpha=dict(S.seed);owners={p:{'kind':'seed'} for p in alpha};records=[];scans=[];Fs=[]
    for st,(word,cert) in enumerate(((O,oc),(P,cc))):
        before=dict(alpha)
        scan,alpha,owners,F=observe._scan(S,alpha,cert['E'],word,owners,'stage_F',owner_context={'records':records,'cert':cert})
        scans.append(scan);Fs.append(F)
        records.append({'P':word,'E':cert['E'],'F':F,'cert':cert,'stage':st})
        result.setdefault('replays',[]).append({k:scan.get(k) for k in ('strict','new_placements','stop','first_new_P_conflict','current_compatible_after','legal_prefix')})
        if st==0:alpha0=dict(alpha)
    check('old_retained_tiles',len(Fs[0]),561);check('current_new_births',scans[1]['new_placements'],2)
    check('old_Q_first_P3_hit',list(oc['z_Q'][0]),[544,2])
    check('current_Q_first_P3_hit',list(cc['z_Q'][0]),[544,2])
    check('old_two_copies',oc['Q'][559:561],[((544,0),'Target'),((544,1),'CopyC')])
    check('current_two_copies',cc['Q'][561:563],[((544,0),'B1'),((544,1),'U1')])
    check('current_strict_stop',scans[1]['strict'],True)
    stop=scans[1]['stop'] or {};check('current_stop_index',stop.get('index'),561)
    check('current_stop_owner_position',stop.get('position'),[544,0]);check('current_stop_owner_type',stop.get('owner_type'),'Target')
    check('current_request_type',stop.get('requested_type'),'B1')
    check('old_blocks_O',observe._compatible(S,alpha0,O),False)
    check('old_preserves_P',observe._compatible(S,alpha0,P),True)
    check('current_preserves_P',observe._compatible(S,alpha,P),True)
    check('final_assembly_tiles',len(alpha),564)
    check('all_replay_material_in_zone',all(S.inbox(p) and p[1]!=S.h for p in alpha),True)
    check('original_order',[r[0] for r in engine.order_H(S,[{'path':O},{'path':P}])],[0,1])
    stage={'O':O,'P':P,'old_F':Fs[0],'current_F':Fs[1],'old_E':oc['E'],'current_E':cc['E'],
           'p':gs['current']['index'],'f':gs['old']['index'],'cutoff':oc['k'],'alpha':alpha0}
    side=observe.side_relation(S,stage,internal_computation=True)
    package=observe.intersection_package(S,stage,internal_computation=True)
    result.update(side_relation=side,intersection_package=package,
                  stage_admission={'actual_H':'UNSUPPLIED','canonical_selection':'PENDING_SEPARATE_CANONICAL_RECEIPTS',
                                   'geometric_C9':'NOT_INFERRED_FROM_TYPE_PRIORITY','complete_history_binding':'UNSUPPLIED'})
    check('late_type_witness',[side['original']['older_divergence_index'],side['original']['current_divergence_index']],[560,562])
    check('original_comparison_kind',side['original']['status'],'TYPE_PRIORITY')
    result['C9_geometric_verdict']=(side['retained']['epsilon_priority_side']=='NON_PRIORITY'
        if side['retained']['status']=='GEOMETRIC_TURN' else None)
    result['forced_exit_splice_349']={'status':'NOT_APPLICABLE_UNLESS_GEOMETRIC_C9_FAILURE',
        'retained_comparison_status':side['retained']['status'],'scope':'type-priority or exhaustion is not geometric C9 false'}
    check('old_witness_not_carried',side['original_witness']['old_F_carries_witness_window'],False)
    old_witness_tile=O[560]
    check('old_complete_witness_absent_from_entire_F0',any(p==old_witness_tile[0] and observe._type_equal(S,t,old_witness_tile[1]) for p,t in Fs[0]),False)
    check('aligned_postell_agreement_through_old559_current561',all(a[0]==b[0] and observe._type_equal(S,a[1],b[1])
        for a,b in zip(O[221:560],P[223:562])),True)
    cmp=observe.compare_originals(S,P,O,oc['E'],Fs[0],stage['p'],stage['f'],oc['k'],alpha0)
    result['literal_G_b']=cmp
    for name,expected in (('printed_counts',(1095,358,737)),('postcut_counts',(757,20,737))):
        row=cmp[name];check(name,[row['common'],row['agreement'],row['conflict']],list(expected))
    check('G_b_postcut',cmp['gb_postcut'],False)
    shadow=[r for r in cmp['printed_common_positions'] if r['b']<=558]
    check('retained_shadow_counts',[len(shadow),sum(r['agreement'] for r in shadow),sum(not r['agreement'] for r in shadow)],[338,338,0])
    first_conflict=cmp['first_conflict']
    check('first_G_b_conflict',[first_conflict['a'],first_conflict['b'],cmp['cutoff_c']],[562,560,558])
    W=oc['E']+P[563:];result['omitted_W']={'physical':hosts.native_validation(S,W),
        'first_h':observe._first_h_membership(S,W),'alpha_compatible':observe._compatible(S,alpha,W),
        'in_zone':all(S.inbox(p) for p,t in W),'equals_intersection_Q':package.get('primary',{}).get('Q')==W}
    candidates,_=engine.candidate_family(S,[W],oc['E'],oc['z'],oc['k'],gs['old'],1)
    result['omitted_W']['old_candidate_member']=bool(candidates)
    check('W_positive_simple_firsth',result['omitted_W']['physical']['status']=='MATCH' and result['omitted_W']['first_h']['status']=='MATCH',True)
    check('W_old_EC_member',bool(candidates),True)
    positions={tuple(a+b for a,b in zip(p,step)) for p in alpha for step in S.physical_system.axes}-set(alpha)
    attachments=list(legal_attachments(S.physical_system,alpha));pm=dict(P)
    blockers=[r for r in attachments if tuple(r['position']) in pm and not observe._type_equal(S,r['type'],pm[tuple(r['position'])])]
    result['raw_one_placement_frontier']={'vacant_adjacent_positions':len(positions),'positive_attachments':len(attachments),'P_blockers':blockers,
        'scope':'raw physical frontier, no active-record admission'}
    check('frontier_vacant_positions',len(positions),1107);check('frontier_positive_attachments',len(attachments),10)
    check('frontier_only_P_blocker',[(r['position'],r['type']) for r in blockers],[((545,1),'UpCornerC')])
    result['seed_Run_escape']=hosts.escape_expression(S,[((x,0),'Run') for x in range(1,1287)],'original seed Run ray')
    check('seed_Run_firstoutside',(result['seed_Run_escape'].get('literal',{}).get('first_outside_on_word') or {}).get('position'),[1286,0])
    result['KERNEL_fixed_material']={'status':'NOT_REPRODUCED','reason':'no maintained exact adapter for Source recorded-period support graph; no new graph engine added',
        'as_source_gives':{'positions':1318,'typed_vertices':2120,'positive_edges':2090,'dead_end_departures':7}}
    result['D4']={'status':'AS_DOT_GIVES_NOT_RERUN','words':4,'calls':92376,'stages':1,'Case3_stages':0,
                  'scope':'source note only; no widened-domain chase'}
    result['full_observer_phase']='PENDING';save()
    ctx={'S':S,'m':S.m,'H':[{'path':O},{'path':P}],'Hpaths':paths,
         'items':engine.order_H(S,[{'path':O},{'path':P}]),
         'pairs':[catalogs['old'],catalogs['current']],
         'cache':{(0,indices['old']):oc,(1,indices['current']):cc}}
    vector=[indices['old'],indices['current']]
    coverage={'H':{'status':'MATCH','complete':False,'source_identity':digest(paths),'scope':'EXPLICIT_D2_ONLY'}}
    full=observe.observe_history(ctx,vector,selected_call_bounds=[600,600],catalog_pair_cap=1000000,
        pair_comparison_cap=2000000,coverage=coverage,
        hybrid_scope={'H_scope':'ENUMERATED_ONLY','INV_scope':'H_dom_ONLY','EC_scope':'H_dom_ONLY'},internal_computation=True)
    result['full_observer_phase']='COMPLETE'
    result['history']=full
    check('actual_finite_D2_Case3_observations',len(full['case3_observations']),1)
    result['finite_local_premises']=[{k:v for k,v in o['premises'].items() if k!='complete_H'} for o in full['case3_observations']]
    check('all_finite_local_Case3_premises',bool(result['finite_local_premises']) and
        all(v is True for flags in result['finite_local_premises'] for v in flags.values()),True)
    result['actual_call_bindings']=[{'current':o['current_call'],'older':o['older_call']} for o in full['case3_observations']]
    result['Case3_scope_evaluations']=hosts._scope_history(S,d,ctx,vector,full,'ENUMERATED_ONLY',coverage,[])
    result['stage_admission']['complete_history_binding']='RECOMPUTED_ORIGINAL_CALLS_EXPLICIT_D2'
    result['status']='MATCH' if all(c['verdict']=='MATCH' for c in result['checks'].values()) else 'MISMATCH'
    save();return result


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--fixture',default=str(Path(__file__).resolve().parents[1]/'fixtures/hosts/two_copy_31_90x.json'))
    p.add_argument('--mode',choices=('selected','old','current'),default='selected');p.add_argument('--seconds',type=float,default=540);p.add_argument('--out',required=True)
    a=p.parse_args();out=Path(a.out)
    if out.exists():raise ValueError('refusing receipt overwrite')
    out.parent.mkdir(parents=True,exist_ok=True);data=Path(a.fixture).read_bytes();case=json.loads(data)
    root=Path(__file__).resolve().parents[2]
    source={'source_commit':subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip(),
        'fixture_sha256':hashlib.sha256(data).hexdigest(),'driver_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    def save(result):out.write_text(json.dumps(snapshot(dict(result,**source)),sort_keys=True,indent=2)+'\n')
    try:result=run_check(case,mode=a.mode,seconds=a.seconds,checkpoint=save)
    except (ValueError,RuntimeError,MemoryError,AssertionError,KeyError,IndexError,TypeError) as error:
        result=json.loads(out.read_text()) if out.exists() else {}
        result.update(status='UNKNOWN',error=type(error).__name__+': '+str(error));save(result)
        raise
    save(result)
    print(json.dumps({'status':result['status'],'out':str(out),'mode':a.mode}))
    return 0 if result['status']=='MATCH' else 1


if __name__=='__main__':raise SystemExit(main())
