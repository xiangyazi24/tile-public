"""Maintained-core S58 H3 audit. External support supplies data, never rules.

The raw literal fixture is byte-identical to the published host.json; dot blanks
are explicitly converted here. Histories above observer caps are not admitted.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time
from unittest.mock import patch

if __package__ in (None,''):
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]));__package__='sim.mw17'
from . import engine,hosts,harness,observe,ord2,two_copy_31
from ..results import digest,snapshot

SOURCE={'commit':'834e15b001a740f22d1db30af8d3d94cbd411cee',
        'host_path':'[historical locator omitted]',
        'host_sha256':'745725aeaa565ebfc9187a44df8b28ab5b3f2cae495570615435f0c4334ae8ae',
        'literal_host_sha256':'22b8365d864bc46dae73c473ea0850cf07aeb21e555ef1872a3e5ec0deb72615'}


def literal_case(raw):
    f=raw['frame']
    return {'id':'EXTERIOR-HIDER-52','K':f['K'],'m':f['m'],'N':f['N'],'h':f['h'],'ell2':f['ell2'],
        'table_NESW':{t:[None if g=='.' else g for g in row] for t,row in raw['table_NESW'].items()},
        'rank':raw['rank'],'seed':raw['seed'],'native_word':raw['paths']['O'],
        'displayed_first_h_words':raw['paths']}


def pump_to_escape(A,cert,limit=20000):
    """Only the finite first-outside request returned by the maintained call."""
    at=cert.get('at')
    if not at or 'period bound' in cert.get('reason',''):return None
    word=list(A[:cert['j']+1])
    for n in range(cert['j']+1,limit):
        node=engine.pump_word(A,cert['i'],cert['j'],n);word.append(node)
        if node==at:return word
    return None


def run_check(raw,*,seconds=540,checkpoint=None):
    started=time.process_time();case=literal_case(raw);S=harness.from_json(hosts._description(case))
    words={k:hosts._word(v) for k,v in raw['paths'].items()};O,P,V=(words[k] for k in ('O','P','V'));H=[O,P,V]
    out={'status':'UNKNOWN_IN_PROGRESS','scope':'RELAXED exact H3={O,P,V}; no actual-H/global confinement admission',
         'source':SOURCE,'checks':{},'domain_sha256':digest(H),'calls':{},'escape_calls':[],
         'history_preflight':{'status':'UNKNOWN_OBSERVER_BUDGET_LIMIT','pair_comparison_cap':2000000,
             'required_per_word':{k:len(w)*(len(w)-1)//2 for k,w in words.items()},
             'reason':'existing observer ceiling preserved; no doomed full-history invocation'},
         'actual_stage_admission':'UNSUPPLIED_BOUNDED_OBSERVER_INTERFACE'}
    def check(name,measured,expected):out['checks'][name]={'verdict':'MATCH' if measured==expected else 'MISMATCH','measured':measured,'expected':expected}
    def save():
        out['cpu_seconds']=time.process_time()-started
        if checkpoint:checkpoint(out)
    check('frame',observe.frame_checks(hosts._description(case))['holds'],True)
    out['originals']={}
    for name,w in words.items():
        native=hosts.native_validation(S,w);first=observe._first_h_membership(S,w)
        out['originals'][name]={'native':native,'first_h':first,'in_zone':all(S.inbox(p) for p,t in w),'tiles':len(w)}
        check(name+'_physical_first_h',native['status']=='MATCH' and first['status']=='MATCH' and out['originals'][name]['in_zone'],True)
        check(name+'_word_tiles',len(w),2246 if name=='P' else 2206)
    save()
    if any(r['verdict']=='MISMATCH' for r in out['checks'].values()):out['status']='MISMATCH';save();return out
    check('displayed_order',[r[0] for r in engine.order_H(S,[{'path':w} for w in H])],[0,1,2])
    gs={k:engine.ell_glue(w,S.ell2) for k,w in words.items()}
    cache={};call_records={};witnesses={}
    for role,A,expected_pair,total in (('O',O,[389,519],143),('P',P,[415,507],129)):
        catalog,g=engine.rep_pairs(S,A,S.m);records={};original=engine.lemma_510
        progress={'role':role,'pairs_started':0,'engine_invocations':0,'last_pair':None};last=[0.]
        def tracked(system,domain,path,pair,glue,**kwargs):
            key=(pair['i'],pair['j'])
            if progress['last_pair']!=list(key):progress['pairs_started']+=1
            progress.update(last_pair=list(key),engine_invocations=progress['engine_invocations']+1,
                            requested_bound=kwargs.get('box_periods',60))
            out['canonical_progress']=progress
            if time.process_time()-last[0]>=1:save();last[0]=time.process_time()
            c=original(system,domain,path,pair,glue,**kwargs);records[key]=c
            return c
        with patch.object(engine,'lemma_510',tracked):
            pi,c,summary=hosts.select_first_complete(S,H,A,g,catalog,deadline=started+seconds)
        out['calls'][role]={'summary':summary,'catalog_size':len(catalog)}
        check(role+'_canonical_pair',None if pi is None else [catalog[pi]['i'],catalog[pi]['j']],expected_pair)
        check(role+'_canonical_calls',summary['pairs_examined'],total)
        if summary['status'].startswith('UNKNOWN') or c is None:
            out['status']='UNKNOWN';save();return out
        check(role+'_P4',c.get('leaf'),'P4');check(role+'_all_good_flags',ord2.good(c),True)
        check(role+'_empty_P4_family',c.get('Rplus_size'),0)
        cache[role]=c;call_records[role]=records
        out['calls'][role].update(certificate_sha256=digest(c),E_tiles=len(c['E']),
                                 excluded=c['z_Q'],P3_hits_source_prefix=c['P3_hits_seed_or_prefix'])
        save();del catalog
    for role,A in (('O',O),('P',P)):
        for pair,c in call_records[role].items():
            kind=hosts.classify_call(c)
            if not kind.startswith('ESCAPE'):continue
            word=pump_to_escape(A,c) if kind=='ESCAPE_P1' else two_copy_31.backward_word(A,c) if kind=='ESCAPE_P7_COMPLETE' else None
            row={'role':role,'pair':pair,'class':kind,'validation':'UNKNOWN'}
            if word is not None:
                key=digest(word)
                if key not in witnesses:witnesses[key]={'word':word,'check':hosts.escape_expression(S,word,'same actual canonical call data')}
                elif witnesses[key]['word']!=word:raise ValueError('witness digest collision')
                validated=witnesses[key]['check'];hit=validated.get('literal',{}).get('first_outside_on_word')
                row.update(word_sha256=key,word_tiles=len(word),validation='MATCH' if validated['status']=='ESCAPE_WITNESS' else 'UNKNOWN',first_outside=hit)
                if kind=='ESCAPE_P7_COMPLETE':
                    row['singleton_P5']=c.get('Rplus_size')==1
                    check(role+'_P6_singleton_'+str(pair),row['singleton_P5'],True)
                    check(role+'_P6_candidate_V_'+str(pair),c.get('A_R')==V,True)
                    check(role+'_P6_exit_'+str(pair),None if not hit else hit['position'],[2090,4])
            out['escape_calls'].append(row)
    out['escape_counts']={'logical_by_role_class':{role:dict(Counter(r['class'] for r in out['escape_calls'] if r['role']==role)) for role in ('O','P')},
        'certified_call_records':sum(r['validation']=='MATCH' for r in out['escape_calls']),
        'distinct_validated_word_hashes':len({r['word_sha256'] for r in out['escape_calls'] if r['validation']=='MATCH'}),
        'scope':'only listed calls through two FIRST-COMPLETE selections; no search or all-production census'}
    check('old_listed_escape_counts',out['escape_counts']['logical_by_role_class']['O'],{'ESCAPE_P1':128,'ESCAPE_P7_COMPLETE':14})
    check('current_listed_escape_counts',out['escape_counts']['logical_by_role_class']['P'],{'ESCAPE_P1':128})
    check('all_listed_escape_words_core_validated',all(r['validation']=='MATCH' for r in out['escape_calls']),True)
    out['distinct_escape_witnesses']={}
    for key,v in witnesses.items():
        checked=dict(v['check'])
        if 'literal' in checked:
            checked['literal']={k:value for k,value in checked['literal'].items() if k!='word'}
        out['distinct_escape_witnesses'][key]={'word':v['word'],'check':checked}
    oc,pc=cache['O'],cache['P'];alpha=dict(S.seed);owners={p:{'kind':'seed'} for p in alpha};records=[];Fs=[];scans=[]
    for st,A,c in ((0,O,oc),(1,P,pc)):
        scan,alpha,owners,F=observe._scan(S,alpha,c['E'],A,owners,'stage_F',owner_context={'records':records,'cert':c})
        Fs.append(F);scans.append(scan);records.append({'P':A,'E':c['E'],'F':F,'cert':c,'stage':st})
        if st==0:alpha0=dict(alpha)
    out['replays']=[{k:r.get(k) for k in ('strict','new_placements','stop','first_new_P_conflict','current_compatible_after','legal_prefix')} for r in scans]
    check('old_reference_and_retained_tiles',[len(oc['E']),len(Fs[0])],[531,531])
    check('current_reference_and_retained_tiles',[len(pc['E']),len(Fs[1])],[533,532])
    check('current_retained_exact_P_prefix',Fs[1]==P[:532],True)
    check('old_and_current_P3_source_contacts',[list(oc['z_Q'][0]),list(pc['z_Q'][0])],[[464,2],[464,2]])
    check('current_new_births',scans[1]['new_placements'],11)
    check('current_skipped_agreements',len(Fs[1])-scans[1]['new_placements'],521)
    stop=scans[1]['stop'];check('current_first_stop',[stop['index'],stop['position'],stop['requested_type'],stop['owner_type']],[532,[464,1],'Wrong','U'])
    check('owner_born_in_old_reference',None if not stop.get('owner_provenance') else stop['owner_provenance'].get('reference_index'),530)
    check('alpha0_blocks_O_V',[observe._compatible(S,alpha0,O),observe._compatible(S,alpha0,V)],[False,False])
    check('P_compatible_before_after',[observe._compatible(S,alpha0,P),observe._compatible(S,alpha,P)],[True,True])
    check('final_assembly_tiles',len(alpha),543)
    check('all_replay_in_zone_nowhere_h',all(S.inbox(p) and p[1]!=S.h for p in alpha),True)
    stage={'O':O,'P':P,'old_F':Fs[0],'current_F':Fs[1],'old_E':oc['E'],'current_E':pc['E'],
           'alpha':alpha0,'p':gs['P']['index'],'f':gs['O']['index'],'cutoff':oc['k']}
    side=observe.side_relation(S,stage,internal_computation=True);package=observe.intersection_package(S,stage,internal_computation=True)
    out.update(side_relation=side,intersection_package=package,literal_G_b=observe.compare_originals(S,P,O,oc['E'],Fs[0],stage['p'],stage['f'],oc['k'],alpha0))
    check('original_TYPE_PRIORITY',side['original']['status'],'TYPE_PRIORITY')
    check('late_original_witness',[side['original_witness']['older_successor_index'],side['original_witness']['current_successor_index']],[530,532])
    check('original_witness_after_cutoff',side['original_witness']['older_successor_index']>oc['k'],True)
    check('positioned_Actual_witness_absent_entire_old_F',
        any(p==(464,1) and observe._type_equal(S,t,'Actual') for p,t in Fs[0]),False)
    check('same_visible_positioned_fulltype_endpoints',
        all(a[0]==b[0] and observe._type_equal(S,a[1],b[1]) for a,b in zip(O[368:370],P[370:372])),True)
    check('C9_retained_GEOMETRIC',side['retained']['status'],'GEOMETRIC_TURN')
    check('C9_reversed',side['retained']['epsilon_priority_side'],'PRIORITY')
    check('distinct_q_original_retained',[package['q_original'],package['q_retained']],[532,523])
    check('sole_meeting_after_retained_divergence',
        [(r['current_index'],r['older_index'],r['position']) for r in package['alternate_retained']['agreements']],
        [(532,530,(464,1))])
    check('largest_agreement',[package['primary']['largest_agreement']['current_index'],package['primary']['largest_agreement']['older_index']],[532,530])
    Hexit=package['primary']['Q'];out['exit_splice']={'tiles':len(Hexit),'sha256':digest(Hexit),'fields':package['primary']['fields']}
    check('exit_splice_tiles',len(Hexit),2244);check('exit_splice_not_earlier',package['primary']['fields']['ORD2_earlier'],False)
    check('strict_P_before_exit_splice',[r[0] for r in engine.order_H(S,[{'path':P},{'path':Hexit}])],[0,1])
    visibility=observe.inspect_rep_visibility(S,O,Hexit,{k:oc[k] for k in ('i','j','delta')},gs['O'],internal_computation=True)
    out['exit_splice_visibility']=visibility
    check('both_cutoff_hider_indices',engine.ray_hit(909,0,Hexit),[551,555])
    low=visibility['lowest_hiding_edge'];check('lowest_hider',[low['edge_index'],low['endpoints'][0][0],low['endpoints'][1][0]],[555,(454,-2),(455,-2)])
    check('hider_outside_old_enclosure_endpoints',[bool(r['geometric_indices']) for r in low['endpoint_membership_on_O']],[False,False])
    check('hider_low_band_visible',[low['in_low_band'],low['whole_current_path_visible']],[True,True])
    post_contacts=[{'current_index':a,'old_index':b,'position':p} for a,(p,t) in enumerate(P) if a>532
                   for b,(q,u) in enumerate(Fs[0]) if p==q]
    events={'A_later_retained_contacts':post_contacts,
            'B_P_H_seed_clear_simple':all(hosts.native_validation(S,w)['status']=='MATCH' for w in (P,Hexit)),
            'C_lower_ell_crossings':[(n,y) for n,col,y,direction in engine.hedges(Hexit) if col==S.ell2 and y<gs['O']['y']],
            'D_current_designated_rays_preserved':[engine.visible(P,pc['i']),engine.visible(P,pc['j'])],
            'E_older_cutoff_visible':engine.visible(O,oc['j']),
            'hider_endpoint_meets_old_retained':[any(p==q for q,t in Fs[0]) for p,u in low['endpoints']],
            'hider_before_tower':max(p[0] for p,t in low['endpoints'])<2*case['N']}
    out['finite_obstruction_events']=events
    check('A_no_later_retained_contact',len(post_contacts),0)
    check('B_seed_clear_simple',events['B_P_H_seed_clear_simple'],True)
    check('C_no_lower_ell_crossing',events['C_lower_ell_crossings'],[])
    check('D_current_rays_preserved',events['D_current_designated_rays_preserved'],[True,True])
    check('E_old_cutoff_preserved',events['E_older_cutoff_visible'],True)
    check('free_exterior_hider',[events['hider_endpoint_meets_old_retained'],events['hider_before_tower']],[[False,False],True])
    W=V[:2]+[((2,1),'PreRise'),((3,1),'PreTurn')]+V[2:]
    out['omitted_W_construction']={'expression':'V[:2] + [PreRise@(2,1), PreTurn@(3,1)] + V[2:]',
                                 'source':'834e15b001a740f22d1db30af8d3d94cbd411cee:plans/conj14/case3/91b-support/check_wider_control.py',
                                 'word_sha256':digest(W),'word_tiles':len(W)}
    check('omitted_W_physical_firsth',hosts.native_validation(S,W)['status']=='MATCH' and observe._first_h_membership(S,W)['status']=='MATCH' and all(S.inbox(p) for p,t in W),True)
    c4=engine.lemma_510(S,[O,P,V,W],P,{'i':415,'j':507,'delta':(30,0),'label':'cr'},gs['P'],box_periods=600)
    B=two_copy_31.backward_word(P,c4);escape4=hosts.escape_expression(S,B,'H4 fixed current pair, actual selected A_R')
    out['H4_fixed_pair']={'leaf':c4.get('leaf'),'reason':c4.get('reason'),'Rplus_size':c4.get('Rplus_size'),
        'candidate_is_W':c4.get('A_R')==W,'W_stop':c4.get('W_stop'),'escape':escape4,
        'scope':'one fixed-pair enlargement; not H4 canonical coverage or H census'}
    check('H4_fixed_P6',[c4.get('leaf'),c4.get('reason','').startswith('P6:'),c4.get('Rplus_size'),c4.get('A_R')==W],['ESCAPE',True,1,True])
    check('H4_firstoutside',(escape4.get('literal',{}).get('first_outside_on_word') or {}).get('position'),[2090,4])
    out['status']='MATCH' if all(r['verdict']=='MATCH' for r in out['checks'].values()) else 'MISMATCH'
    save();return out


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--fixture',default=str(Path(__file__).resolve().parents[1]/'fixtures/hosts/exterior_hider_52_91b.json'))
    p.add_argument('--seconds',type=float,default=540);p.add_argument('--out',required=True);a=p.parse_args()
    target=Path(a.out)
    if target.exists():raise ValueError('refusing receipt overwrite')
    target.parent.mkdir(parents=True,exist_ok=True);data=Path(a.fixture).read_bytes()
    source={'source_commit':subprocess.check_output(['git','rev-parse','HEAD'],cwd=Path(__file__).resolve().parents[2],text=True).strip(),
            'fixture_sha256':hashlib.sha256(data).hexdigest(),'driver_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    if source['fixture_sha256']!=SOURCE['literal_host_sha256']:raise ValueError('published literal fixture identity mismatch')
    def save(result):target.write_text(json.dumps(snapshot(dict(result,**source)),sort_keys=True,indent=2)+'\n')
    try:out=run_check(json.loads(data),seconds=a.seconds,checkpoint=save)
    except (ValueError,KeyError,TypeError,AssertionError,RuntimeError,MemoryError,IndexError) as error:
        out=json.loads(target.read_text()) if target.exists() else {};out.update(status='UNKNOWN',error=type(error).__name__+': '+str(error));save(out);raise
    save(out);print(json.dumps({'status':out['status'],'out':str(target)}));return 0 if out['status']=='MATCH' else 1


if __name__=='__main__':raise SystemExit(main())
