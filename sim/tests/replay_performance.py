#!/usr/bin/env python3
"""Batch-only F1 benchmark: two finite 5000-birth words, no full-size audit.

Default unittest discovery does not import/run this CLI. Full audit equality
and actual after-state stability are checked only on the tiny unit fixtures.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import sys
import time
from unittest.mock import patch
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent))
from _support import ROOT
import sim.core.physical as physical
from sim.core import PhysicalSystem,replay_literal
from sim.mw17.provenance import publish_result
from sim.results import run_context,digest


def benchmark(temperature,steps,max_seconds):
    system=PhysicalSystem(2,{'g':temperature},
        {'S':[None,'g',None,None],'R':[None,'g',None,'g']},{(0,0):'S'},temperature=temperature)
    word=[((i,0),'R') for i in range(1,steps+1)]
    begin_wall,begin_cpu=time.monotonic(),time.process_time()
    with patch.object(physical,'validate_assembly',wraps=physical.validate_assembly) as initial, \
         patch.object(physical,'validate_transition',wraps=physical.validate_transition) as full:
        result=replay_literal(system,word)
        initial_calls,full_calls=initial.call_count,full.call_count
    elapsed,cpu=time.monotonic()-begin_wall,time.process_time()-begin_cpu
    thresholds=[event['validation']['strength'] for event in result['events'] if event['action']=='GROW']
    checks={'all_steps_retained':result['retained_word']==word,
            'no_stop':result['stop'] is None,
            'all_births':len(thresholds)==steps,
            'all_local_thresholds_paid':len(thresholds)==steps and min(thresholds)>=temperature,
            'full_final_map':result['assembly']==dict([((0,0),'S')]+word),
            'initial_validation_exactly_once':initial_calls==1,
            'no_per_birth_full_audit':full_calls==0,
            'timing_budget':elapsed<=max_seconds,
            'correct_mode':result['audit_mode']=='initial_plus_local'}
    payload={'temperature':temperature,'steps':steps,'status':'MATCH' if all(checks.values()) else 'MISMATCH',
             'gate_success':all(checks.values()),'checks':checks,
             'replay_wall_seconds':elapsed,'replay_cpu_seconds':cpu,
             'initial_validation_calls':initial_calls,'full_transition_audit_calls':full_calls,
             'final_sites':len(result['assembly']),
             'retained_word_sha256':hashlib.sha256(json.dumps(result['retained_word'],separators=(',',':')).encode()).hexdigest(),
             'word_recipe':{'first':[1,0],'step':[1,0],'count':steps,'type':'R'},
             'model':{'dimension':2,'temperature':temperature,'glues':{'g':temperature},
                      'types':{'S':[None,'g',None,None],'R':[None,'g',None,'g']},'seed':[[[0,0],'S']]},
             'initial_validation':result['initial_validation'],
             'after_stability_basis':'nonnegative-cut fresh-attachment induction; no full-size min-cut audit',
             'initial_producibility':result['initial_producibility'],
             'scope':'finite seed-rooted literal word and cost contract; not confinement or complete production closure'}
    return system,payload


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--out',required=True)
    parser.add_argument('--steps',type=int,default=5000);parser.add_argument('--max-seconds',type=float,default=30)
    args=parser.parse_args()
    if not os.environ.get('BATCH_JOB_ID'):
        parser.error('5000-step performance probe runs only inside an admitted batch allocation')
    if args.steps!=5000 or args.max_seconds<=0:
        parser.error('this frozen regression requires exactly5000 steps and a positive time budget')
    resource.setrlimit(resource.RLIMIT_CPU,(120,120));resource.setrlimit(resource.RLIMIT_AS,(768*1024**2,768*1024**2))
    models,rows={},[]
    for temperature in (1,2):
        model,row=benchmark(temperature,args.steps,args.max_seconds)
        models[f'tau{temperature}']=model;rows.append(row)
    raw={'status':'MATCH' if all(r['gate_success'] for r in rows) else 'MISMATCH',
         'gate_success':all(r['gate_success'] for r in rows),'rows':rows,
         'full_size_audit_executed':False,'job_id':os.environ['BATCH_JOB_ID']}
    config={'steps':args.steps,'temperatures':[1,2],'audit':False,'max_seconds_each':args.max_seconds,
            'CPU_limit_seconds':120,'AS_MiB':768}
    sources={'sim/tests/replay_performance.py':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
             'sim/core/physical.py':hashlib.sha256((ROOT/'sim/core/physical.py').read_bytes()).hexdigest()}
    context=run_context({'models':{key:row['model'] for key,row in zip(models,rows)},'sources':sources},
        systems=models,model_id='atam-replay-performance',policy_id='initial-once-local-replay',parameters=config,
        domain='exactly two finite5000-placement words, tau1 andtau2',caps=config)
    matched=raw['gate_success'];scope='finite literal replay correctness, operation counts and timing only'
    evidence_hash=digest(raw)
    fixture={'status':'PASS' if matched else 'MISMATCH','identity':'F1-two5000-step-replays',
             'evidence_sha256':evidence_hash,'scope':scope,'source_files':sources}
    validation={'status':'MATCH' if matched else 'MISMATCH','identity':'explicit word/map/call-count/timing predicates',
                'evidence_sha256':evidence_hash,'scope':scope,
                'artifact':{'container':'computation','path':[]},'validator_source_sha256':sources['sim/tests/replay_performance.py']}
    public=publish_result(raw,context=context,fixture_test=fixture,evidence={
        'claim':'MATCH' if matched else 'MISMATCH','scope':scope,'witness_validation':validation,
        'coverage':{'complete':matched,'counts':{'finite_words':2,'placements_per_word':5000},
                    'omitted_branches':['all production closure','full-size audit/min-cut benchmark'],
                    'stop_reasons':[] if matched else ['performance/correctness predicate failed'],
                    'required_components':[{'id':f'tau{r["temperature"]}','required':True,
                                            'status':'MATCH' if r['gate_success'] else 'UNKNOWN'} for r in rows]}})
    out=Path(args.out);out.parent.mkdir(parents=True,exist_ok=True)
    out.write_text(json.dumps(public,sort_keys=True)+'\n')
    if not matched:sys.exit(1)
if __name__=='__main__':main()
