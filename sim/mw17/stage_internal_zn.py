"""360 stage-internal producers on accepted 91b data and 90x regression.

H2 is selected afresh. H3 canonical coverage is reused only with exact accepted
receipt/fixture/core linkage plus freshly identical selected certificates.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time

if __package__ in (None,''):
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]));__package__='sim.mw17'
from . import engine,hosts,harness,observe,ord2,exterior_hider_52,two_copy_31
from ..results import digest,snapshot

PRIOR_SHA='6165e88deec852ec52a7b2fd9f3fa6211863880306f4d2cef9d0547d00752253'
PRIOR_SOURCE='22cd7f88d0cfb8edfc797aefbd07d7e3b3a06064'


def replay_stage(S,O,P,oc,pc):
    owners={pos:{'kind':'seed'} for pos in S.seed};alpha=dict(S.seed);records=[];Fs=[];scans=[]
    for n,A,c in ((0,O,oc),(1,P,pc)):
        scan,alpha,owners,F=observe._scan(S,alpha,c['E'],A,owners,'stage_F',owner_context={'records':records,'cert':c})
        scans.append(scan);Fs.append(F);records.append({'stage':n,'P':A,'E':c['E'],'F':F,'cert':c})
        if n==0:alpha0=dict(alpha)
    go,gp=engine.ell_glue(O,S.ell2),engine.ell_glue(P,S.ell2)
    stage={'O':O,'P':P,'old_E':oc['E'],'current_E':pc['E'],'old_F':Fs[0],'current_F':Fs[1],
           'old_cert':oc,'current_cert':pc,'alpha':alpha0,'p':gp['index'],'f':go['index'],'cutoff':oc['k']}
    return stage,scans,alpha


def clauses(S,stage,scans,policy_complete):
    O,P,F,G=(stage[k] for k in ('O','P','old_F','current_F'));oc,pc=stage['old_cert'],stage['current_cert'];alpha=stage['alpha']
    side=observe.side_relation(S,stage,internal_computation=True)
    witness=side['original_witness'];d=witness['current_successor_index']
    departure=next((n for n in range(min(len(G),len(P))) if G[n][0]!=P[n][0] or not observe._type_equal(S,G[n][1],P[n][1])),None)
    late=(witness['older_successor_index'] is not None and witness['older_successor_index']>oc['k']) or (departure is not None and d is not None and d>=departure)
    go,gp=engine.ell_glue(O,S.ell2),engine.ell_glue(P,S.ell2);stop=scans[1].get('stop')
    values={
      '1':all(observe._first_h_membership(S,A)['status']=='MATCH' and all(S.inbox(pos) for pos,t in A) for A in (O,P)),
      '2':bool(go and gp and all(go[k]==gp[k] for k in ('y','sign','col2')) and all(a[0]==b[0] and observe._type_equal(S,a[1],b[1]) for a,b in zip(O[go['index']:go['index']+2],P[gp['index']:gp['index']+2]))),
      '3':[r[0] for r in engine.order_H(S,[{'path':O},{'path':P}])]==[0,1] and late,
      '4':all(ord2.good(c) and c['leaf']=='P4' and hosts.native_validation(S,c['E'])['status']=='MATCH' and all(S.inbox(pos) for pos,t in c['E']) for c in (oc,pc)),
      '5':scans[0]['legal_prefix'] and not scans[0]['strict'] and not observe._compatible(S,alpha,O) and all(pos in alpha and observe._type_equal(S,t,alpha[pos]) for pos,t in F),
      '6':observe._compatible(S,alpha,P),
      '7':bool(scans[1]['legal_prefix'] and scans[1]['strict'] and stop and stop['reason']=='WRONG_OWNER' and any(list(pos)==stop['position'] and observe._type_equal(S,t,stop['owner_type']) for pos,t in F)),
      '8':policy_complete}
    return {'values':values,'first_failure':next((k for k,v in values.items() if v is not True),None),
            'scope':'eight finite displayed-domain local clauses; not actual H/global confinement',
            'side_relation':side,'current_F_departure':departure,
            'witness_boundary':{'current_witness_index':d,'first_current_F_departure':departure,
                'relation':None if d is None or departure is None else 'AFTER' if d>departure else 'AT' if d==departure else 'BEFORE',
                'nonshadowed_at_departure_is_late':d is not None and departure is not None and d==departure}}


def run(root,prior,*,seconds=500,checkpoint=None):
    started=time.process_time();root=Path(root)
    raw=json.loads((root/'sim/fixtures/hosts/exterior_hider_52_91b.json').read_text());case=exterior_hider_52.literal_case(raw)
    S=harness.from_json(hosts._description(case));words={k:hosts._word(v) for k,v in raw['paths'].items()};O,P,V=(words[k] for k in ('O','P','V'))
    result={'status':'UNKNOWN_IN_PROGRESS','source_fixture_sha256':hashlib.sha256((root/'sim/fixtures/hosts/exterior_hider_52_91b.json').read_bytes()).hexdigest(),
            'scope':'finite-domain H2/H3 producer measurement, no actual H/confinement claims','H2':{},'H3':{}}
    def save():
        result['cpu_seconds']=time.process_time()-started
        if checkpoint:checkpoint(result)
    save();certs={};selections={}
    for role,A in (('O',O),('P',P)):
        catalog,g=engine.rep_pairs(S,A,S.m);summary_progress={'role':role,'pairs_started':0,'last_pair':None};original=engine.lemma_510;last=[0.]
        def tracked(system,H,path,pair,glue,**kwargs):
            key=[pair['i'],pair['j']]
            if summary_progress['last_pair']!=key:summary_progress['pairs_started']+=1
            summary_progress.update(last_pair=key,period_bound=kwargs.get('box_periods',60));result['H2']['progress']=summary_progress
            if time.process_time()-last[0]>=1:save();last[0]=time.process_time()
            return original(system,H,path,pair,glue,**kwargs)
        from unittest.mock import patch
        with patch.object(engine,'lemma_510',tracked):
            pi,c,selection=hosts.select_first_complete(S,[O,P],A,g,catalog,deadline=started+seconds)
        selections[role]=selection;result['H2']['selections']=selections;save()
        if pi is None or selection['status'].startswith('UNKNOWN'):
            result['H2'].update(status='UNKNOWN',first_failure='FIRST_COMPLETE_UNRESOLVED');save();return result
        certs[role]=c
        result['H2'].setdefault('selected_certificates',{})[role]={'leaf':c.get('leaf'),'good':ord2.good(c),
            'i':c.get('i'),'j':c.get('j'),'k':c.get('k'),'delta':c.get('delta'),'certificate_sha256':digest(c)}
    if any(c.get('leaf')!='P4' for c in certs.values()):
        result['H2'].update(status='MEASURED',clauses={'first_failure':'4','values':{'4':False},
            'other_clauses':'NOT_EVALUATED_WITHOUT_DUAL_P4_REFERENCES'},
            producers={'status':'NOT_AN_ADMITTED_CONTROL_STAGE','first_failed_clause':'4'})
    else:
        stage,scans,alpha=replay_stage(S,O,P,certs['O'],certs['P']);ledger=clauses(S,stage,scans,True)
        result['H2'].update(status='MEASURED',clauses=ledger,replays=[{k:s.get(k) for k in ('strict','new_placements','stop','current_compatible_after','legal_prefix')} for s in scans])
        if ledger['first_failure'] is None:result['H2']['producers']=observe.stage_internal_candidates(S,stage,internal_computation=True)
        else:result['H2']['producers']={'status':'NOT_AN_ADMITTED_CONTROL_STAGE','first_failed_clause':ledger['first_failure']}
    save()
    selected={}
    for role,A,i,j in (('O',O,389,519),('P',P,415,507)):
        c=engine.lemma_510(S,[O,P,V],A,{'i':i,'j':j,'delta':(A[j][0][0]-A[i][0][0],A[j][0][1]-A[i][0][1]),'label':S.port(A[i][1],'E')},engine.ell_glue(A,S.ell2),box_periods=600)
        selected[role]=c
    prior_bytes=Path(prior).read_bytes();accepted=json.loads(prior_bytes)
    runtime={}
    for file in ('sim/mw17/engine.py','sim/mw17/hosts.py','sim/core/physical.py','sim/core/adapters.py','sim/mw17/harness.py'):
        old=subprocess.check_output(['git','show',PRIOR_SOURCE+':'+file],cwd=root)
        current=(root/file).read_bytes();runtime[file]={'matches_accepted_source':old==current,'sha256':hashlib.sha256(current).hexdigest()}
    binding={'accepted_receipt_sha256_matches':hashlib.sha256(prior_bytes).hexdigest()==PRIOR_SHA,
        'fixture_sha256_matches':accepted.get('fixture_sha256')==result['source_fixture_sha256'],
        'domain_matches':accepted.get('domain_sha256')==digest([O,P,V]),
        'canonical_first_good_prefixes':[accepted['calls'][r]['summary']['status']=='FIRST_GOOD_PREFIX_COMPLETE' for r in ('O','P')],
        'fresh_selected_certificate_matches':[digest(selected[r])==accepted['calls'][r]['certificate_sha256'] for r in ('O','P')],
        'runtime_linkage':runtime}
    good=binding['accepted_receipt_sha256_matches'] and binding['fixture_sha256_matches'] and binding['domain_matches'] and all(binding['canonical_first_good_prefixes']) and all(binding['fresh_selected_certificate_matches']) and all(v['matches_accepted_source'] for v in runtime.values())
    stage,scans,alpha=replay_stage(S,O,P,selected['O'],selected['P']);ledger=clauses(S,stage,scans,True if good else None)
    result['H3']={'status':'MEASURED','canonical_coverage_reuse':binding,'clauses':ledger,
                  'producers':observe.stage_internal_candidates(S,stage,internal_computation=True) if ledger['first_failure'] is None else {'status':'UNSUPPLIED','first_failed_clause':ledger['first_failure']}}
    save()
    c90=json.loads((root/'sim/fixtures/hosts/two_copy_31_90x.json').read_text());S90=harness.from_json(hosts._description(c90))
    A,B=(hosts._word(c90['displayed_first_h_words'][k]) for k in ('old','current'));c={}
    for role,word,i,j in (('O',A,242,558),('P',B,348,560)):
        pair={'i':i,'j':j,'delta':(word[j][0][0]-word[i][0][0],word[j][0][1]-word[i][0][1]),'label':S90.port(word[i][1],'E')}
        c[role]=engine.lemma_510(S90,[A,B],word,pair,engine.ell_glue(word,S90.ell2),box_periods=600)
    stage,_,_=replay_stage(S90,A,B,c['O'],c['P']);regression=observe.stage_internal_candidates(S90,stage,internal_computation=True)
    Q=regression['candidates'].get('Q_end');result['90x_endpoint_regression']={'indices':regression.get('Q_end_indices'),'Q_end':Q,
        'scope':'fresh two fixed accepted-pair calls; canonical coverage not rerun'}
    result['90x_endpoint_regression']['all_P4_ABC_hold']=bool(Q and all(Q['P4'][k] is True for k in ('P4_A_after_cutoff','P4_B_priority_departure','P4_C_cutoff_visible')))
    result['status']='MEASURED';save();return result


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--prior-91b',required=True);p.add_argument('--out',required=True);p.add_argument('--seconds',type=float,default=500);a=p.parse_args()
    target=Path(a.out)
    if target.exists():raise ValueError('refusing receipt overwrite')
    target.parent.mkdir(parents=True,exist_ok=True);root=Path(__file__).resolve().parents[2]
    identity={'source_commit':subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip(),
              'driver_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    def save(value):target.write_text(json.dumps(snapshot(dict(value,**identity)),sort_keys=True,indent=2)+'\n')
    try:result=run(root,a.prior_91b,seconds=a.seconds,checkpoint=save)
    except (ValueError,KeyError,TypeError,RuntimeError,AssertionError,MemoryError,IndexError) as error:
        value=json.loads(target.read_text()) if target.exists() else {};value.update(status='UNKNOWN',error=type(error).__name__+': '+str(error));save(value);raise
    save(result)


if __name__=='__main__':main()
