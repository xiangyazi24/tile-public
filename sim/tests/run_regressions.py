#!/usr/bin/env python3
"""Explicit remote fixture matrix; thirteen G3/PC1 rows plus physical closures.

Run only on an admitted compute node. Default unittest remains the tiny suite.
The frozen engine2 is loaded as test-only data, never by production modules.
"""
import argparse
import ast
import hashlib
import itertools
import json
import os
from pathlib import Path
import resource
import signal
import subprocess
import sys
import time
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent))
from _support import ROOT,oracle
from sim.mw17 import engine,harness,fixtures,history,_g3_builder
from sim.mw17.closure import enumerate_productions
from sim.mw17.provenance import publish_result
from sim.results import run_context,digest,validate_outcome
from independent_closure_193 import validate_graph

STOP=False
CURRENT=None

def clean(v):
    if isinstance(v,dict):return {k:clean(x) for k,x in v.items() if k not in {'seconds','_provenance'}}
    if isinstance(v,(tuple,list)):return [clean(x) for x in v]
    if isinstance(v,set):return sorted((clean(x) for x in v),key=repr)
    return v


def require_equal(actual,expected,label):
    if clean(actual)!=clean(expected):
        raise AssertionError(label+' mismatch: '+repr((clean(actual),clean(expected)))[:4000])


def require_subset(actual,expected,label='expected'):
    if isinstance(expected,dict):
        for k,v in expected.items():
            if k not in actual:raise AssertionError(label+'.'+k+' absent')
            require_subset(actual[k],v,label+'.'+k)
    elif isinstance(expected,list):
        if not isinstance(actual,(list,tuple)) or len(actual)!=len(expected):raise AssertionError(label+' length')
        for i,(a,b) in enumerate(zip(actual,expected)):require_subset(a,b,f'{label}[{i}]')
    else:require_equal(actual,expected,label)


def make_g3(key):
    if key=='PC1':return _g3_builder.PC1(),None
    variant,N,order=key.split('-');N=int(N[1:]);ell={30:10.5,210:150.5,440:152.5}[N]
    return _g3_builder.template(variant,N,ell,order=='AP')


def g3(key,out):
    old=oracle();S,info=make_g3(key)
    O=old.System(S.name,{n:tuple(row[d] for d in 'NESW') for n,row in S.types.items()},
                 S.seed,S.h,S.ell2,box=S.box,rank=S.rank,note=S.note,zone=S.zone,m=S.m)
    source_expected=json.loads((ROOT/'sim/expected/mw17/g3.json').read_text())
    expected=next(r for r in source_expected['validation']+source_expected['members'] if r['instance']==S.name)
    progress={'fixture':key,'status':'RUNNING','scopes':[]}
    def checkpoint(): (out/'progress.json').write_text(json.dumps(progress,sort_keys=True)+'\n')
    a=S.census(cap=2000000);b=O.census(cap=2000000);require_equal(a,b,'full ordered census')
    progress['scopes'].append('exact old/new first-h census incl parents/order/escapes/dead/positions');checkpoint()
    items=engine.order_H(S,a[0]);olditems=old.order_H(O,b[0]);require_equal(items,olditems,'ORD2')
    calls=[]
    for (n,P,g),(on,OP,og) in zip(items,olditems):
        pairs=engine.rep_pairs(S,P,S.m)[0];opairs=old.rep_pairs(O,OP,S.m)[0]
        require_equal(pairs,opairs,'REP ordered pairs')
        if pairs:
            c=engine.lemma_510(S,[r['path'] for r in a[0]],P,pairs[0],g)
            oc=old.lemma_510(O,[r['path'] for r in b[0]],OP,opairs[0],og)
            require_equal(c,oc,'actual pair-0 raw call');calls.append({'member':n,'leaf':c.get('leaf'),'pair':pairs[0]})
    progress['scopes'].append('exact old/new ORD2,allREP pairs and actual pair-0 complete raw calls');checkpoint()
    actual=engine.run_instance(S,m=S.m,census_cap=2000000)
    projection=dict(actual,H_count=actual['census']['H_count'],local_residual_count=len(actual.get('local_residuals',[])),path_checks=actual.get('paths',[]))
    if info is not None:projection['template']=info
    require_subset(projection,expected)
    (out/'maintained-report.json').write_text(json.dumps(actual,sort_keys=True,default=list)+'\n')
    progress['scopes'].append('maintained complete selected history/report against every compact frozen expected field')
    progress.update(status='MATCH',raw_calls=calls,expected_fields=list(expected),
                    old_full_run_instance_repeated=False,policy_preservation='AST comparison in unit suite',
                    known_scope='first-h paths and pair-0 legacy policy, not whole-production confinement',
                    aliases=harness.full_row_identity(harness.to_json(S,{'kind':'box','box':list(S.box)} if S.zone is None else {'kind':'flippedL','m':S.m,'N':int(key.split('-')[1][1:])})))
    return progress


def physical(key,out):
    d=fixtures.strict_slab_description() if key=='TERM278' else fixtures.description(key)
    result=enumerate_productions(d,states_cap=5000,edges_cap=25000,tiles_cap=512,
                               seconds=60,validation_seconds=60,require_frame=True,internal_computation=True)
    independent=validate_graph(d,result['raw'],seconds=60) if 'raw' in result else {'status':'UNKNOWN','reason':'no graph'}
    result['independent_validation']=independent
    (out/'closure.json').write_text(json.dumps(result,sort_keys=True,default=list)+'\n')
    if result['closure_status']!='COMPLETE' or independent['status']!='MATCH':return {'fixture':key,'status':'UNKNOWN','result':result,'reason':'whole closure or independent graph validation incomplete'}
    expected={'x185':(43,62,4),'f7-m3':(406,839,8),'TERM278':(20,19,1)}[key]
    s=result['raw']['summary'];require_equal((s['states'],s['edges'],s['terminal_states']),expected,key+' whole closure counts')
    require_equal(result['production_verdict'],'CONFINED',key+' confinement')
    return {'fixture':key,'status':'MATCH','whole_assembly_counts':expected,'result':result}


def comparison_sources(key):
    paths=['sim/tests/run_regressions.py']
    if key=='D8-CALLS':
        paths+=['sim/fixtures/mw17/d8/instance-input.json','sim/fixtures/mw17/d8/certificate.json',
                'sim/expected/mw17/d8-history.json','sim/tests/test_d8_saved.py']
    elif key in ('x185','f7-m3','TERM278'):
        paths+=['sim/tests/independent_closure_193.py','sim/fixtures/mw17/oracle/assembly_validate_193.py.txt']
        paths+= {'x185':['sim/fixtures/mw17/x185/control.json','sim/expected/mw17/x185.json'],
                 'f7-m3':['sim/fixtures/mw17/f7-m3/model.json','sim/expected/mw17/f7-m3-assembly.json'],
                 'TERM278':['sim/fixtures/mw17/strict-slab-278/builder.py.txt','sim/expected/mw17/strict-slab-278.txt']}[key]
    else:
        paths+=['sim/fixtures/mw17/g3/builder.py.txt','sim/mw17/_g3_builder.py',
                'sim/expected/mw17/g3.json','sim/fixtures/mw17/oracle/engine2.py.txt']
    return {p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in paths}


def member_system(key):
    if key=='D8-CALLS':return fixtures.system('d8')
    if key in ('x185','f7-m3','TERM278'):
        return harness.from_json(fixtures.strict_slab_description() if key=='TERM278' else fixtures.description(key))
    return make_g3(key)[0]


def certify_row(raw,args):
    sources=comparison_sources(args.case)
    configuration={'case':args.case,'member_cpu_seconds':args.member_seconds,
                   'address_space_bytes':int(1.5*1024**3),'census_cap':(2000 if args.case=='D8-CALLS' else None if args.case in ('x185','f7-m3','TERM278') else 2000000),
                   'lemma_510_box_periods':60,'exchange_search_cap':history.REAL_EXCHANGE.__defaults__[-1],
                   'physical_states_cap':5000,'physical_edges_cap':25000,'physical_tiles_cap':512,
                   'physical_seconds':60,'physical_validation_seconds':60,'independent_validation_seconds':60}
    context=run_context({'case':args.case,'source_files':sources},system=member_system(args.case),
        model_id='mw17-regression',policy_id='explicit-fixture-comparison',parameters=configuration,
        domain='one named fixture and the explicitly executed comparison slices',caps=configuration)
    matched=raw['status']=='MATCH'
    evidence_hash=digest(raw)
    scope=raw.get('scopes',raw.get('known_scope','named fixture comparison only'))
    fixture={'status':'PASS' if matched else raw['status'],'identity':'regression:'+args.case,
             'evidence_sha256':evidence_hash,'scope':scope,'source_files':sources}
    validation={'status':'MATCH' if matched else raw['status'],'identity':'frozen-source/expected comparison',
                'evidence_sha256':evidence_hash,'scope':scope,
                'artifact':{'container':'computation','path':[]},
                'validator_source_sha256':sources['sim/tests/run_regressions.py'],
                'independent_validator':raw.get('result',{}).get('independent_validation')}
    return publish_result(raw,context=context,fixture_test=fixture,evidence={
        'claim':'MATCH' if matched else raw['status'],'scope':scope,'witness_validation':validation,
        'coverage':{'complete':matched,'counts':{},'omitted_branches':['all-REP/error/cap/leaf matrix and paper-1 FIFO remain outside this suite'],
                    'stop_reasons':[] if matched else [raw.get('reason','comparison not MATCH')],
                    'required_components':[{'id':args.case,'required':True,'status':'MATCH' if matched else 'UNKNOWN'}]}})


def d8(out):
    S=fixtures.system('d8');ctx=history.prepare(S,m=2,census_cap=2000)
    expected=fixtures.read('d8/certificate.json')
    require_equal(len(ctx['items']),6,'D8 actual H count')
    require_equal([P for _,P,_ in ctx['items']],expected['complete_ordered_H'],'D8 actual ordered H')
    calls=[]
    for i,domain in enumerate(expected['all_calls']):
        actual=[history._cert(ctx,i,j) for j in range(len(ctx['pairs'][i]))]
        require_equal(len(actual),len(domain),'D8 actual raw-call count')
        for a,b in zip(actual,domain):
            require_subset(a,{k:b[k] for k in ['i','j','delta','leaf','E','k']},'D8 actual raw call')
        calls.append(len(actual))
    from test_d8_saved import SavedD8
    case=SavedD8('test_complete_saved_vector_tree');result=case.defaultTestResult();case.run(result)
    if result.errors or result.failures:raise AssertionError(str(result.errors+result.failures))
    return {'fixture':'D8-CALLS','status':'MATCH','actual_H':6,'actual_call_domain_lengths':calls,
            'saved_vector_replay':{'vectors':40,'terminal_histories':2},
            'scopes':['actual census/call regeneration','separate all40 saved-certificate histories']}


def child(args):
    resource.setrlimit(resource.RLIMIT_AS,(int(1.5*1024**3),int(1.5*1024**3)))
    resource.setrlimit(resource.RLIMIT_CPU,(args.member_seconds,args.member_seconds))
    out=Path(args.out);out.mkdir(parents=True,exist_ok=True);start=time.monotonic()
    try:
        if args.case=='D8-CALLS':result=d8(out)
        elif args.case in ('x185','f7-m3','TERM278'):result=physical(args.case,out)
        else:result=g3(args.case,out)
    except (RuntimeError,MemoryError) as error:result={'fixture':args.case,'status':'UNKNOWN','reason':repr(error)}
    except Exception as error:result={'fixture':args.case,'status':'MISMATCH','reason':repr(error)}
    result['elapsed_seconds']=time.monotonic()-start
    result=certify_row(result,args)
    (out/'result.json').write_text(json.dumps(result,sort_keys=True,default=list)+'\n')


def main():
    p=argparse.ArgumentParser();p.add_argument('--out',required=True);p.add_argument('--case');p.add_argument('--member-seconds',type=int,default=600);p.add_argument('--aggregate-seconds',type=int,default=3300);p.add_argument('--stop-file');args=p.parse_args()
    if args.case:child(args);return
    global CURRENT,STOP
    def stop(*_):
        global STOP
        STOP=True
        if CURRENT is not None and CURRENT.poll() is None:CURRENT.terminate()
    signal.signal(signal.SIGTERM,stop);signal.signal(signal.SIGINT,stop)
    cases=['D8-CALLS','x185','f7-m3','TERM278','PC1']+[f'{v}-N{N}-{order}' for v in ('T1','T2') for N in (30,210,440) for order in ('AP','PA')]
    out=Path(args.out);out.mkdir(parents=True,exist_ok=True);rows=[];start=time.monotonic()
    def stop_requested():
        return STOP or (args.stop_file is not None and Path(args.stop_file).exists())
    for key in cases:
        if stop_requested() or time.monotonic()-start>=args.aggregate_seconds:break
        target=out/key;target.mkdir(exist_ok=True)
        cap=max(1,min(args.member_seconds,int(args.aggregate_seconds-(time.monotonic()-start))))
        with (target/'stdout.txt').open('w') as so,(target/'stderr.txt').open('w') as se:
            CURRENT=subprocess.Popen([sys.executable,'-I',str(Path(__file__).resolve()),'--case',key,'--out',str(target),'--member-seconds',str(cap)],stdout=so,stderr=se)
            child_start=time.monotonic()
            while True:
                if stop_requested():
                    CURRENT.terminate()
                    try:CURRENT.wait(timeout=5)
                    except subprocess.TimeoutExpired:CURRENT.kill();CURRENT.wait()
                    rc='OPERATOR_STOP';break
                if time.monotonic()-child_start>=cap+5:
                    CURRENT.kill();CURRENT.wait();rc='WALL_CAP';break
                try:rc=CURRENT.wait(timeout=.25);break
                except subprocess.TimeoutExpired:pass
        result=None
        error=None
        if (target/'result.json').exists():
            try:
                result=json.loads((target/'result.json').read_text());validate_outcome(result)
            except (ValueError,TypeError,KeyError) as failure:
                error='invalid worker public envelope: '+repr(failure)
        if result is None or error or rc!=0:
            # A worker failure is a NEW unqualified observation. Never mutate a
            # prior certificate while keeping its old validation/artifact hash.
            failed={'fixture':key,'status':'UNKNOWN','reason':error or 'worker missing, failed or stopped',
                    'worker_exit':rc,'unaccepted_worker_report':result}
            member_args=argparse.Namespace(**dict(vars(args),case=key,member_seconds=cap))
            result=certify_row(failed,member_args)
        rows.append(result);(out/'completed.json').write_text(json.dumps(rows,sort_keys=True,default=list)+'\n')
    notstarted=cases[len(rows):]
    summary={'planned':len(cases),'completed':len(rows),'not_started':len(notstarted),'not_started_ids':notstarted,
             'signal_received':STOP,'stop_file_seen':bool(args.stop_file and Path(args.stop_file).exists()),'gate_success':not notstarted and all(r['claim']['status']=='MATCH' for r in rows),'unstarted_outcomes':[{'fixture':k,'status':'UNKNOWN','reason':'NOT_STARTED'} for k in notstarted],'elapsed_seconds':time.monotonic()-start,'rows':rows,
             'g3_planned':13,'g3_completed':sum(r['computation']['fixture'] in cases[4:] for r in rows)}
    matched=summary['gate_success'];sha=digest(summary)
    scope='conjunction of completed named comparison rows; no additional migration or full-domain claim'
    sources={key:comparison_sources(key) for key in cases}
    context=run_context(sources,systems={key:member_system(key) for key in cases},
        model_id='mw17-fixture-family',policy_id='sequential-isolated-regression-matrix',
        parameters=vars(args),domain=scope,caps={'aggregate_seconds':args.aggregate_seconds,
           'member_seconds':args.member_seconds,'member_grace_seconds':5,'rows':len(cases)})
    fixture={'status':'PASS' if matched else 'UNKNOWN','identity':'regression-matrix',
             'evidence_sha256':sha,'scope':scope}
    summary=publish_result(summary,context=context,fixture_test=fixture,evidence={
        'claim':'MATCH' if matched else 'UNKNOWN','scope':scope,
        'witness_validation':dict(fixture,identity='validated member-envelope conjunction',
            artifact={'container':'computation','path':[]},
            validator_source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()),
        'coverage':{'complete':matched,'counts':{'planned_rows':len(cases),'completed_rows':len(rows)},
            'omitted_branches':notstarted,'stop_reasons':[] if matched else ['matrix incomplete or comparison failed'],
            'required_components':[{'id':key,'required':True,'status':'MATCH' if i<len(rows) and rows[i]['claim']['status']=='MATCH' else 'UNKNOWN'} for i,key in enumerate(cases)]}})
    (out/'summary.json').write_text(json.dumps(summary,sort_keys=True,default=list)+'\n')
    if any(r['computation']['status']=='MISMATCH' for r in rows):sys.exit(1)
if __name__=='__main__':main()
