"""Bounded maintained printed-order diagnostics; does not confer zone admission."""
import argparse
import json
from pathlib import Path
import signal
import time

from . import engine, harness, observe
from .n2_population import evaluate_description, first_fork
from .zone_constructions import enlarge_frozen


def _word(P):
    return [(tuple(p),t) for p,t in P]


def _conflict(S,E,P):
    positions=dict(P)
    return next((k for k,(p,t) in enumerate(E) if p in positions and
                 not observe._type_equal(S,t,positions[p])),None)


def pumped_departure(S,O,EO,cert,e):
    """Check actual Q prefix and formula at the first departed native node."""
    i,j=cert.get('i'),cert.get('j')
    Q=_word(cert.get('Q',[]))
    if not isinstance(i,int) or not isinstance(j,int) or j<=i:
        return {'status':'UNKNOWN','holds':False,'reason':'missing valid i,j'}
    if not Q:
        return {'status':'UNKNOWN','holds':False,'reason':'actual pumped Q unavailable'}
    def same(a,b):
        return a[0]==b[0] and observe._type_equal(S,a[1],b[1])
    available=j<e<len(Q) and e<len(EO) and e<len(O)
    prefix=available and all(same(a,b) for a,b in zip(EO[:e+1],Q[:e+1]))
    formula=available and same(EO[e],engine.pump_word(O,i,j,e))
    geometric=available and O[e][0]!=EO[e][0]
    return {'status':'MEASURED','holds':bool(prefix and formula and geometric),
            'after_j':e>j,'Q_prefix_matches':bool(prefix),'direct_pump_node_matches':bool(formula),
            'geometric_departure':bool(geometric),'departure_index':e,
            'leaf':cert.get('leaf'),'i':i,'j':j,'k':cert.get('k'),
            'branch_kind':{'P4':'pumped Q','P8a':'backward return','P9':'selected-native forward return'}.get(cert.get('leaf'),'unknown')}


def summarize_population(row):
    """Expose raw geometric witnesses independently of old full-frame rejection."""
    if not row.get('H',{}).get('complete'):
        return {'status':'UNKNOWN','reason':'enlarged H incomplete','candidates':[]}
    S=harness.from_json(row['description'])
    items=row.get('actual_order',[])
    raw={(r['item_pos'],r['pair_index']):r['certificate'] for r in row.get('raw_calls',[])}
    result=[]
    for run_index,run in enumerate(row.get('histories',[])):
        assignment=run.get('assignment',[])
        for stage in run.get('stages',[]):
            current=stage['item_pos']
            if current>=len(assignment):continue
            hc=raw.get((current,assignment[current]),{})
            if 'E' not in hc:continue
            H=_word(items[current]['word']); EH=_word(hc['E'])
            gh=engine.ell_glue(H,S.ell2)
            if gh is None:continue
            mu=_conflict(S,EH,H)
            for old in run.get('retained_records',[]):
                older=old['item_pos']
                if old['stage']>=stage['stage'] or older>=current:continue
                oc=raw.get((older,assignment[older]),{})
                if 'E' not in oc:continue
                O=_word(items[older]['word']);EO=_word(oc['E']);F=_word(old['F'])
                go=engine.ell_glue(O,S.ell2);gf=engine.ell_glue(F,S.ell2)
                if not go or not gf:continue
                carrier_class_matches=(gf['y'],gf['sign'])==(go['y'],go['sign'])==(gh['y'],gh['sign'])
                if not carrier_class_matches:continue
                departure=first_fork(S,O,EO,0,0,go['sign'])
                fork=first_fork(S,H,F,gh['index'],gf['index'],gh['sign'])
                e=departure['aligned_typed_length']
                native_departure=e<len(O) and e<len(EO) and O[e][0]!=EO[e][0]
                retained_departure=native_departure and e<len(F) and F[e][0]==EO[e][0] and observe._type_equal(S,F[e][1],EO[e][1])
                pumped=pumped_departure(S,O,EO,oc,e)
                pumped_retained=retained_departure and pumped['holds']
                b=_conflict(S,EH,F)
                final=dict(_word(run.get('final_alpha',[])))
                blocked=[not observe._compatible(S,final,_word(i['word'])) for i in items]
                result.append({'run_index':run_index,'O_item_pos':older,'H_item_pos':current,
                    'O_original_id':items[older]['original_H_id'],'H_original_id':items[current]['original_H_id'],
                    'retained_record_id':old['record_id'],'E_O_departure':departure,
                    'E_O_geometric_departure':native_departure,'departure_retained':retained_departure,
                    'pumped_departure':pumped,'pumped_departure_retained':pumped_retained,
                    'O_call_leaf':oc.get('leaf'),'O_call_pair':[oc.get('i'),oc.get('j')],
                    'carrier_visible_edge':gf,'native_O_visible_edge':go,'carrier_class_matches':carrier_class_matches,
                    'H_first_typed_fork':fork,'inward':fork['inward'],
                    'fork_on_retained_departed_branch':retained_departure and fork['r']>=e,
                    'fork_on_retained_pumped_branch':pumped_retained and fork['r']>=e,
                    'H_live':stage.get('action')=='REPLAY','H_stage_action':stage.get('action'),
                    'b':b,'mu_H':mu,'mu_definition':'first E_H index conflicting in full tile row with native H',
                    'b_lt_mu':None if b is None or mu is None else b<mu,
                    'b_le_mu':None if b is None or mu is None else b<=mu,
                    'H_actual_stop':stage.get('stop'),'H_compatible_observed_assembly':not blocked[current],
                    'schedule_complete':run.get('schedule_complete',False),
                    'every_native_blocked_final':all(blocked) if run.get('schedule_complete') else None,
                    'blocked_native_count_observed':sum(blocked),'native_count':len(items),
                    'zone_admission':'UNVERIFIED'})
    return {'status':'MEASURED','complete_H_count':row['H']['count'],'candidates':result,
            'inward_pumped_observation_count':sum(r['inward'] and r['fork_on_retained_pumped_branch'] for r in result),
            'system_has_inward_pumped_witness':any(r['inward'] and r['fork_on_retained_pumped_branch'] for r in result),
            'observation_count':len(result),
            'count_unit':'sampled assignment/stage/older-record observations; existence is one Boolean for this description',
            'scope':'bounded selected assignments; raw coverage fields control completeness'}


def run_diagnostic(description, *, seconds=90,census_cap=30000,pair_cap=1,assignment_cap=1,checkpoint_path=None):
    """Count a maintained physical census before bounded population evaluation."""
    out={'status':'UNKNOWN','description':description,'phase':'census','limits':{
        'seconds':seconds,'census_cap':census_cap,'pair_cap':pair_cap,'assignment_cap':assignment_cap}}
    start=time.monotonic()
    def alarm(*args):raise TimeoutError('diagnostic wall cap')
    previous=signal.signal(signal.SIGALRM,alarm);signal.alarm(seconds)
    try:
        S=harness.from_json(description)
        H,escapes,dead,prefixes,positions=S.census(cap=census_cap,stop_on_zone_exit=False)
        out['census']={'status':'COMPLETE','H_count':len(H),'prefixes':prefixes,'positions':len(positions),
                       'dead_paths':len(dead),'first_exit_paths':len(escapes),'stop_on_zone_exit':False}
        out['phase']='population'
        if checkpoint_path is not None:
            with Path(checkpoint_path).open('w') as stream:
                json.dump(out,stream,indent=2)
                stream.write('\n')
        row=evaluate_description(description,census_cap=census_cap,pair_cap=pair_cap,
            assignment_cap=assignment_cap,box_periods=60,pair_comparison_cap=2000000,run_selector=False,json_safe=False)
        out['raw_population']=row
        out['summary']=summarize_population(row)
        out['status']='MEASURED'
    except (TimeoutError,RuntimeError,RecursionError,MemoryError) as exc:
        out['error']=type(exc).__name__+': '+str(exc)
        if 'census' not in out:
            out['census']={'status':'UNKNOWN','complete':False,
                           'prefix_limit':census_cap,'reason':out['error']}
    finally:
        signal.alarm(0);signal.signal(signal.SIGALRM,previous)
    out['elapsed_seconds']=time.monotonic()-start
    return out


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('source',type=Path);ap.add_argument('--m',type=int,choices=[12,16],required=True)
    ap.add_argument('--seconds',type=int,default=90);ap.add_argument('--census-cap',type=int,default=30000)
    ap.add_argument('--pair-cap',type=int,default=1);ap.add_argument('--assignment-cap',type=int,default=1)
    ap.add_argument('--output',type=Path,required=True)
    args=ap.parse_args();s=args.m//2
    d,_=enlarge_frozen(json.loads(args.source.read_text()),args.m,stretch=s,N=32*s//args.m)
    row=run_diagnostic(d,seconds=args.seconds,census_cap=args.census_cap,
        pair_cap=args.pair_cap,assignment_cap=args.assignment_cap,
        checkpoint_path=args.output.with_suffix('.checkpoint.json'))
    compact={k:v for k,v in row.items() if k not in ('raw_population','description')}
    with args.output.with_suffix('.summary.json').open('w') as stream:
        json.dump(compact,stream,indent=2)
        stream.write('\n')
    with args.output.open('w') as stream:
        json.dump(row,stream,indent=2)
        stream.write('\n')


if __name__=='__main__':main()
