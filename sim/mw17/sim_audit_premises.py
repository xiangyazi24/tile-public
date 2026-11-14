"""DB61 bounded, hash-pinned per-row premise rechecks; never trusts row flags."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import signal
import time
from . import harness, premises
from ..core import validate_trace, replay_literal
from .zone_admission import FlippedLZone

NAMES = ('zone','complete-H','pair','ell','arm','E-construction','seed','order','simulation')


def sha(data):
    return hashlib.sha256(data).hexdigest()


def evidence_kind(value):
    if value['status'] != 'FAILS':
        return 'VERIFIED_LOCAL' if value['status'] == 'HOLDS' else 'CHANGED_HYPOTHESIS'
    if value.get('evidence_kind'):
        return value['evidence_kind']
    reason = value.get('reason','')
    witness = value.get('witness','')
    if isinstance(witness, str) and 'finite globally reachable support' in witness:
        return 'CONCRETE_COUNTEREXAMPLE'
    if any(x in reason for x in ('unverified','not established','rejected','could not','unavailable','invalid installed')):
        return 'UNAVAILABLE'
    return 'CONCRETE_COUNTEREXAMPLE'


def compact(value, key=''):
    if isinstance(value, dict):
        return {k:compact(v,k) for k,v in value.items()}
    if isinstance(value,(list,tuple)):
        if key in ('E','D','Q','A','W','path','missing_witness','extra_witness') and len(value)>20:
            data=json.dumps(value,sort_keys=True,separators=(',',':')).encode()
            return {'length':len(value),'sha256_canonical_json':sha(data),
                    'first_three':value[:3],'last_three':value[-3:],
                    'full_evidence':'reproduce from hash-pinned source row and maintained checker'}
        return [compact(v) for v in value]
    return value


def timeout_handler(*_):
    raise TimeoutError('per-row premise evaluation deadline exceeded')


def evaluate_row(path, seconds=30):
    started=time.monotonic()
    before=path.stat(); data=path.read_bytes(); after=path.stat()
    if (before.st_size,before.st_mtime_ns)!=(after.st_size,after.st_mtime_ns):
        raise RuntimeError('input changed while snapshotting: '+str(path))
    row=json.loads(data)
    old=signal.signal(signal.SIGALRM,timeout_handler)
    signal.setitimer(signal.ITIMER_REAL,seconds)
    try:
        checked=premises.evaluate_system(row['description'],row['admission'],
            row.get('H',{'members':[],'complete':False}),row.get('actual_order',[]),
            row.get('raw_calls',[]),row.get('printed_schedule',{}))
        if any(k not in row for k in ('H','actual_order','raw_calls','printed_schedule')):
            for name in ('complete-H','pair','E-construction','order'):
                checked[name]={'status':'FAILS','reason':'native/call/schedule evidence unavailable after zone rejection',
                               'evidence_kind':'UNAVAILABLE'}
            local=harness.from_json(row['description']);z=row['description']['zone']
            zone=FlippedLZone(z['m'],z['N'])
            checked['ell']=premises.check_ell(local.physical_system,zone,row['description']['ell2'],checked['pair'])
            checked['ell']['numeric_line_match']=(checked['ell'].get('actual_ell2')==checked['ell'].get('required_ell2'))
            checked['ell']['note']='The line mismatch is measured exactly; unavailable refers only to missing direct six-condition consequences.'
            trace=(row['admission'].get('first_exit') or {}).get('legal_trace')
            if trace:
                word=[(tuple(p),t) for p,t in trace]
                validated=validate_trace(local.physical_system,word)
                replay=replay_literal(local.physical_system,word,initial=local.seed)
                outside=[p for p,t in word if not zone(p)]
                if validated['status']=='MATCH' and replay['stop'] is None and outside:
                    witness={'trace_length':len(word),'trace_sha256':sha(json.dumps(word).encode()),
                             'first_outside':outside[0],'validated_trace_status':'MATCH','replay_stop':None}
                    checked['zone']={'status':'FAILS','reason':'independently replayed legal trace exits declared flipped-L zone',
                                     'evidence_kind':'CONCRETE_COUNTEREXAMPLE','witness':witness}
                    checked['simulation']={'status':'FAILS','reason':'legal zone escape excludes clean simulation in declared frame (not a claim about every different N/frame)',
                                           'evidence_kind':'CONCRETE_COUNTEREXAMPLE','witness':witness}
        execution='COMPLETE'
    except Exception as exc:
        checked={n:{'status':'FAILS','reason':'bounded evaluator evidence unavailable',
                    'evidence_kind':'UNAVAILABLE','error':type(exc).__name__+': '+str(exc)} for n in NAMES}
        execution='TIMEOUT' if isinstance(exc,TimeoutError) else 'ERROR'
    finally:
        signal.setitimer(signal.ITIMER_REAL,0); signal.signal(signal.SIGALRM,old)
    for value in checked.values():
        value['audit_evidence_kind']=evidence_kind(value)
    S=harness.from_json(row['description'])
    K=len(S.physical_system.types); N=row['description']['zone']['N']
    stages=row.get('printed_schedule',{}).get('stages',[])
    skips=[s.get('item_pos') for s in stages if s.get('action')=='SKIP']
    schedule={'status':'RELAXED' if skips else 'FAILS',
              'reason':('SKIP stages omit the printed unconditional retained-prefix recurrence' if skips else
                        'order checker alone does not verify exact printed alpha recurrence'),
              'evidence_kind':'CONCRETE_DEVIATION' if skips else 'UNAVAILABLE',
              'skip_positions':skips,'action_counts':dict(Counter(s.get('action') for s in stages)),
              'note':'order HOLDS checks ordered complete stage list, not exact recurrence or Case-3 antecedents'}
    return {'index':row.get('index'),'family':row.get('family'),'source':str(path),
            'source_sha256':sha(data),'source_size':len(data),'execution':execution,
            'seconds':round(time.monotonic()-started,4),'timeout_seconds':seconds,
            'hypotheses':compact(checked),'schedule_separate':schedule,
            'theorem_N_inequality':{'status':'HOLDS' if N>=10*K else 'FAILS',
                'actual_N':N,'physical_K':K,'required_minimum':10*K,
                'note':'Printed Theorem 6.1 quantifies all N>=10K; check_arm instead checks the proof choice N=10K. Neither numeric condition alone establishes universal simulation.'},
            'receiver_restriction': 'check_pairs additionally requires full receiver profiles equal; Lemma 5.8 lists equal glue types, not equal receiving tile types. Do not interpret a receiver-only rejection as a failure of its six printed conclusions.',
            'literal_class_member':all(v['status']=='HOLDS' for v in checked.values()) and N>=10*K and schedule['status']=='HOLDS',
            'literal_exclusion':([{'premise':k,'status':v['status']} for k,v in checked.items() if v['status']!='HOLDS'] + ([{'premise':'theorem_N_inequality','status':'FAILS'}] if N<10*K else []) + ([{'premise':'exact_schedule','status':schedule['status']}] if schedule['status']!='HOLDS' else []))}


def write_outputs(rows, output, label, sources):
    output.mkdir(parents=True,exist_ok=True)
    class_count=sum(r['literal_class_member'] for r in rows)
    counts={name:dict(Counter(r['hypotheses'][name]['status'] for r in rows)) for name in NAMES}
    counts['schedule_separate']=dict(Counter(r['schedule_separate']['status'] for r in rows))
    counts['theorem_N_inequality']=dict(Counter(r['theorem_N_inequality']['status'] for r in rows))
    payload={'rows':rows,'count':len(rows),'CLASS-COUNT':class_count,'counts':counts,'checker_source_sha256':sources,
             'classification_caution':'FAILS/UNAVAILABLE is missing evidence, not a mathematical refutation; CONCRETE_COUNTEREXAMPLE carries a witness. HOLDS is only the named local checker scope.'}
    target=output/(label+'.json');tmp=target.with_suffix('.tmp');tmp.write_text(json.dumps(payload,indent=2)+'\n');tmp.replace(target)
    lines=['# DB61 per-system premise audit',f'Rows: {len(rows)}. CLASS-COUNT: {class_count}.','',
           'Maintained `premises.evaluate_system` rechecks every row; source bytes and checker sources are hashed.',
           'FAILS/UNAVAILABLE means unproved, not disproved. Local HOLDS does not establish the theorem premises.',
           'The pair checker adds receiver-full-profile equality beyond the six printed conditions.',
           'The order checker does not certify the exact alpha recurrence; SKIP is reported separately.',
           'Printed Theorem 6.1 uses all N>=10K; the maintained arm checker uses proof-frame equality N=10K.','',
           '## Totals','```json',json.dumps(counts,indent=2),'```']
    for r in rows:
        lines += ['',f"## Row {r['index']} ({r['family']})",f"Source SHA256: `{r['source_sha256']}`; execution: {r['execution']}.", "HYPOTHESES:"]
        for name,value in r['hypotheses'].items():
            lines.append(f"- {name}: {value['status']} [{value['audit_evidence_kind']}] — {value['reason']}")
        lines += [f"- exact-schedule: {r['schedule_separate']['status']} — {r['schedule_separate']['reason']}",
                  f"- theorem-N>=10K: {r['theorem_N_inequality']['status']} (N={r['theorem_N_inequality']['actual_N']}, 10K={r['theorem_N_inequality']['required_minimum']})"]
    (output/(label+'.md')).write_text('\n'.join(lines)+'\n')
    return counts


def main():
    p=argparse.ArgumentParser();p.add_argument('input',type=Path);p.add_argument('output',type=Path)
    p.add_argument('--reuse',type=Path);p.add_argument('--limit',type=int);p.add_argument('--seconds',type=float,default=30);p.add_argument('--label',default='hypotheses')
    a=p.parse_args(); paths=sorted(a.input.glob('row-*.json'))
    if a.limit is not None:paths=paths[:a.limit]
    # Snapshot the list once: new producer files are never silently included.
    sources={str(p.relative_to(Path(__file__).parents[2])):sha(p.read_bytes())
             for p in sorted(Path(__file__).parents[1].rglob('*.py'))}
    cache={}
    if a.reuse:
        prior=json.loads(a.reuse.read_text())
        # Only wrapper changes are allowed; actual maintained checking sources must match.
        eligible=all(sources.get(k)==v for k,v in prior['checker_source_sha256'].items()
                     if k!='sim/mw17/sim_audit_premises.py')
        if eligible:
            cache={r['source_sha256']:r for r in prior['rows'] if r['execution']=='COMPLETE'}
    rows=[]
    for path in paths:
        digest=sha(path.read_bytes())
        row=cache.get(digest)
        if row is None: row=evaluate_row(path,a.seconds)
        else:
            row=dict(row,reused_exact_source_sha256=digest,reused_from=str(a.reuse))
        rows.append(row)
        write_outputs(rows,a.output,a.label,sources)
        print(json.dumps({'index':row['index'],'execution':row['execution'],
                          'hypotheses':{k:v['status'] for k,v in row['hypotheses'].items()}}),flush=True)
    print(json.dumps({'complete':True,'count':len(rows),'CLASS-COUNT':sum(r['literal_class_member'] for r in rows)}),flush=True)


if __name__=='__main__':main()
