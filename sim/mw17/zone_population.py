"""Bounded relaxed-zone population; maintained physics, census and schedule only."""
import argparse
import copy
import hashlib
import json
import random
import signal
import time
from collections import Counter, defaultdict
from pathlib import Path

from . import generators, harness, mutate, observe, ord2
from .n2_population import _hash, _word
from .zone_admission import FlippedLZone, check_lemma58_pair
from .zone_constructions import enlarge_frozen
from .zone_schedule import run_diagnostic
from ..core import replay_literal, validate_word


def population(source, maximum=42):
    """Interleave baseline, physical contact edits and geometric outside controls.

    Recipe names are provenance only. The folded source has several native
    REP vectors; actual measured deltas are exported, never inferred by name.
    """
    bases = [(12, 6), (16, 8)] + [(m, max(1, m//2)) for m in range(8,21)
                                             if m not in (12,16)]
    groups = defaultdict(list)
    for m,s in bases:
        d,_ = enlarge_frozen(source,m,stretch=s,N=16)
        groups['enlarged-folded'].append(d)
    for family in ('diagonal-rep','folded-west','different-roots','vertical-control'):
        # These existing generators install actual diagonal/fold/two-root rows.
        # Their repeatable stem supplies outside controls, not admission credit.
        for m in (8,12,16,20):
            d=generators.n2_path_family(family,m=m)
            d.update(plan=False,h=10*m,ell2=3)
            d['zone']={'kind':'flippedL','m':m,'N':16}
            d['true_zone']=dict(d['zone'])
            groups[family].append(d)
    rng=random.Random(1729)
    for m,s in ((12,6),(16,8)):
        d,_=enlarge_frozen(source,m,stretch=s,N=16)
        for op in (mutate.op_private_contact,mutate.op_remove_reentry,mutate.op_port):
            for _ in range(3):
                child=mutate.mutate(d,rng,op=op,tries=4)
                if child:
                    groups['contact-mutations'].append(child[0])
    # First measure both priority bases, then each family before second passes.
    result=[]
    for _ in range(2):
        d=groups['enlarged-folded'].pop(0)
        result.append(('enlarged-folded',d))
    # Cover every family once, then the full m8..20 range before repeats.
    for family,rows in groups.items():
        if rows and len(result)<maximum:result.append((family,rows.pop(0)))
    while groups['enlarged-folded'] and len(result)<maximum:
        result.append(('enlarged-folded',groups['enlarged-folded'].pop(0)))
    while any(groups.values()) and len(result)<maximum:
        for family,rows in groups.items():
            if rows and len(result)<maximum:result.append((family,rows.pop(0)))
    return result[:maximum]


def printed_scan(description, raw, *, nonprinted_skip=False):
    """Replay every E in printed order; skipping requires explicit nonprinted flag."""
    if not raw.get('H',{}).get('complete'):
        return {'status':'UNKNOWN','reason':'incomplete H','survivors':[]}
    S=harness.from_json(description);items=raw.get('actual_order',[])
    runs=raw.get('histories',[])
    if not runs:return {'status':'UNKNOWN','reason':'no assignment','survivors':[]}
    vec=runs[0].get('assignment',[])
    if len(vec)!=len(items):return {'status':'UNKNOWN','reason':'incomplete assignment','survivors':[]}
    calls={(c['item_pos'],c['pair_index']):c for c in raw.get('raw_calls',[])}
    alpha=dict(S.seed);stages=[]
    for pos,item in enumerate(items):
        P=_word(item['word'])
        if nonprinted_skip and not observe._compatible(S,alpha,P):
            stages.append({'item_pos':pos,'action':'NONPRINTED_SKIP'});continue
        call=calls.get((pos,vec[pos]))
        if not call or not call['permitted'] or call['status']!='COMPLETE' or not ord2.good(call['certificate']):
            return {'status':'UNAVAILABLE','reason':'missing/invalid enclosing record; no later record replayed','stages':stages,
                    'first_unavailable_item':pos,'policy':'NONPRINTED_SKIP' if nonprinted_skip else 'SOURCE_EVERY_E','survivors':[]}
        scan=replay_literal(S.physical_system,_word(call['certificate']['E']),initial=alpha)
        if scan['stop'] and scan['stop']['action']=='NO_LEGAL_ATTACHMENT':
            return {'status':'UNKNOWN','reason':'illegal replay','stages':stages,'survivors':[]}
        alpha=scan['assembly']
        stages.append({'item_pos':pos,'action':'REPLAY','stop':scan['stop'],
                       'retained_word':scan['retained_word']})
    blocked=[not observe._compatible(S,alpha,_word(i['word'])) for i in items]
    return {'status':'COMPLETE','policy':'NONPRINTED_SKIP' if nonprinted_skip else 'SOURCE_EVERY_E','assignment':vec,'stages':stages,
            'blocked':blocked,'all_native_blocked':all(blocked),
            'survivors':[i for i,b in enumerate(blocked) if not b],
            'final_alpha':sorted(alpha.items())}


def compact_population(raw):
    """Retain replay inputs, never serialize quadratic observer analyses.

    Native words, selected pair domains and literal Q/E are retained. Repeated
    assembly snapshots, pairwise analyses and history annotation DAGs are not
    needed to replay the declared printed scan from its full physical seed.
    """
    result={k:raw[k] for k in ('description_sha256','source_sha256','H','calls','assignments') if k in raw}
    if 'H' in result:
        result['H']={k:v for k,v in result['H'].items() if k!='escape_witnesses'}
    result['actual_order']=[{k:item[k] for k in ('original_H_id','word','visible_crossing','REP_pairs') if k in item}
                            for item in raw.get('actual_order',[])]
    result['raw_calls']=[]
    for call in raw.get('raw_calls',[]):
        entry={k:call[k] for k in ('item_pos','original_H_id','pair_index','pair','permitted','status') if k in call}
        entry['certificate']={k:v for k,v in call.get('certificate',{}).items()
                              if k in ('E','Q','i','j','k','leaf','status','reason','ok','success','contradiction')+ord2.GOOD_FIELDS}
        result['raw_calls'].append(entry)
    result['histories']=[{'assignment':run.get('assignment',[])} for run in raw.get('histories',[])]
    result['storage_scope']='native H and literal selected-call replay inputs; large observer analyses omitted'
    return result


def class_checks(description, diagnostic, admission):
    """Explicit conjunction; negative bounded search is never nonexistence."""
    S=harness.from_json(description);zone=FlippedLZone(description['m'],description['zone']['N'])
    raw=diagnostic.get('raw_population',{});H=raw.get('H',{})
    valid=None;pairs=[]
    if H.get('complete'):
        valid=True
        try:
            for member in H.get('members',[]):
                sp=tuple(member['seed_parent'])
                checked=validate_word(S.physical_system,(sp,S.seed[sp]),_word(member['path']))
                valid=valid and checked.get('status')=='MATCH'
            items=raw.get('actual_order',[])
            for call in raw.get('raw_calls',[]):
                item=items[call['item_pos']];member=H['members'][item['original_H_id']]
                sp=tuple(member['seed_parent']);pair=call['pair']
                check=check_lemma58_pair(S.physical_system,item['word'],pair['i'],pair['j'],zone,
                                         ell2=description['ell2'],relaxed_l=True,seed_parent=(sp,S.seed[sp]))
                pairs.append({'item_pos':call['item_pos'],'pair_index':call['pair_index'],**check})
        except (ValueError,KeyError,TypeError,IndexError) as exc:
            valid=False
            pairs.append({'status':'NO','error':str(exc)})
    candidates=diagnostic.get('summary',{}).get('candidates',[])
    witnesses=[c for c in candidates if c.get('inward') and c.get('fork_on_retained_pumped_branch')]
    selected={(c['item_pos'],c['pair_index']):c['status']=='YES' for c in pairs if 'item_pos' in c}
    histories=raw.get('histories',[])
    direct=None;activated=None
    if witnesses:
        activated=True
        direct=any(all(selected.get((pos,histories[w['run_index']]['assignment'][pos]),False)
                            for pos in (w['O_item_pos'],w['H_item_pos'])) for w in witnesses)
    elif raw.get('assignments',{}).get('complete'):activated=False
    checks={'global_zone':True if admission['status']=='YES' else False if admission['status']=='NO' else None,
            'physical_valid_complete_H':valid,'direct_selected_O_H_pairs':direct,
            'actual_installed_retained_pumped_inward_fork':activated,
            'temperature_one':S.physical_system.temperature==1,
            'h_equals_10m':description['h']==10*description['m'],'relaxed_ell2_equals_3':description['ell2']==3}
    status='NO' if any(v is False for v in checks.values()) else 'YES' if all(v is True for v in checks.values()) else 'UNKNOWN'
    return {'status':status,'checks':checks,'pair_checks':pairs,'witnesses':witnesses,
            'ell2':description['ell2'],'N':zone.N,'relaxed_l':True,
            'actual_selected_vectors':sorted({tuple(c['delta']) for c in pairs if 'delta' in c}),
            'complete_H_has_no_pair_member':(any(not item.get('REP_pairs') for item in raw.get('actual_order',[]))
                                              if H.get('complete') else None),
            'full_simulation':'UNVERIFIED','paper_N_equals_10K':zone.N==10*len(S.physical_system.types)}


def family_counts(rows):
    result=defaultdict(Counter)
    for row in rows:
        c=result[row['family']];c['systems']+=1;c[row['class']['status']]+=1
        c['zone_'+row['admission']['status']]+=1
        obs=row.get('diagnostic',{}).get('summary',{}).get('candidates',[])
        inward_obs=[o for o in obs if o.get('inward') and o.get('fork_on_retained_pumped_branch')]
        c['systems_with_inward_observation']+=bool(inward_obs)
        c['systems_with_live_inward_observation']+=any(o.get('H_live') for o in inward_obs)
        c['distinct_inward_O_H_instances']+=len({(o.get('O_item_pos'),o.get('H_item_pos')) for o in inward_obs})
        c['no_pair_control_systems']+=row['class'].get('complete_H_has_no_pair_member') is True
        for o in obs:
            inward=o.get('inward') and o.get('fork_on_retained_pumped_branch')
            c['inward_observations']+=bool(inward)
            c['live_inward_observations']+=bool(inward and o.get('H_live'))
            c['live_early_b_le_mu']+=bool(inward and o.get('H_live') and o.get('b_le_mu'))
            c['skipped_b_le_mu']+=bool(inward and not o.get('H_live') and o.get('b_le_mu'))
        scan=row.get('printed_schedule',{})
        c['complete_printed_schedules']+=scan.get('status')=='COMPLETE'
        c['survivors']+=len(scan.get('survivors',[]))
        c['admitted_class_survivors']+=len(scan.get('survivors',[])) if row['class']['status']=='YES' else 0
        c['outside_or_unverified_class_survivors']+=len(scan.get('survivors',[])) if row['class']['status']!='YES' else 0
    return {f:{**{k:0 for k in ('YES','NO','UNKNOWN')},**dict(c)} for f,c in result.items()}


def paired_comparison(row, rows):
    """Observed before/after geometry; no recipe-based causal conclusion."""
    if row['family']!='contact-mutations':return None
    base=next((r for r in rows if r['family']=='enlarged-folded' and
               r['description']['m']==row['description']['m']),None)
    if base is None:return {'status':'UNKNOWN','reason':'base not measured'}
    def measured(r):
        return {'description_sha256':r['description_sha256'],'zone_status':r['admission']['status'],
                'first_exit':r['admission'].get('first_exit'),
                'H':r['diagnostic'].get('raw_population',{}).get('H',{}).get('count'),
                'vectors':r['class']['actual_selected_vectors'],
                'inward_instances':sorted({(w['O_item_pos'],w['H_item_pos']) for w in r['class']['witnesses']})}
    return {'status':'MEASURED','before':measured(base),'after':measured(row),
            'physical_edit':row['description'].get('mutation'),
            'geometric_reason':'Compare direct displacement, physical escape witness and actual retained-branch fork; missing bounded observations do not prove elimination.'}


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('source',type=Path);ap.add_argument('--output',type=Path,required=True)
    ap.add_argument('--maximum',type=int,default=42);ap.add_argument('--total-seconds',type=int,default=250)
    ap.add_argument('--seconds',type=int,default=4);ap.add_argument('--admission-seconds',type=float,default=.3)
    ap.add_argument('--simple-path-seconds',type=float,default=2)
    ap.add_argument('--base-seconds',type=int,default=12)
    ap.add_argument('--base-simple-path-seconds',type=float,default=6)
    ap.add_argument('--states-cap',type=int,default=100);ap.add_argument('--path-states-cap',type=int,default=20000)
    ap.add_argument('--census-cap',type=int,default=30000);ap.add_argument('--pair-cap',type=int,default=1)
    ap.add_argument('--assignment-cap',type=int,default=1)
    args=ap.parse_args()
    from .zone_admission import check_relaxed_zone_admission, check_simple_path_zone_admission
    source=json.loads(args.source.read_text());rows=[];start=time.monotonic()
    args.output.parent.mkdir(parents=True,exist_ok=True)
    files=[Path(__file__),Path(__file__).with_name('zone_admission.py'),Path(__file__).with_name('zone_schedule.py'),
           Path(__file__).with_name('zone_constructions.py'),Path(__file__).with_name('n2_population.py'),
           Path(__file__).with_name('mutate.py'),Path(__file__).with_name('generators.py'),args.source]
    hashes={str(p):hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
    variants=population(source,args.maximum)
    for index,(family,d) in enumerate(variants):
        remaining=args.total_seconds-(time.monotonic()-start)
        diagnostic_seconds=args.base_seconds if index<2 else args.seconds
        path_seconds=args.base_simple_path_seconds if index<2 else args.simple_path_seconds
        if remaining<diagnostic_seconds+args.admission_seconds+path_seconds+1:break
        tick=time.monotonic();S=harness.from_json(d)
        relaxed=check_relaxed_zone_admission(S.physical_system,FlippedLZone(d['m'],d['zone']['N']),
                    states_cap=args.states_cap,seconds=args.admission_seconds,path_states_cap=args.path_states_cap)
        simple=None
        admission=dict(relaxed,method='relaxed_position_type_graph')
        if relaxed['status']=='UNKNOWN':
            simple=check_simple_path_zone_admission(S.physical_system,FlippedLZone(d['m'],d['zone']['N']),
                                                    path_states_cap=args.path_states_cap,seconds=path_seconds)
            if simple['status'] in ('YES','NO'):
                admission=dict(simple,method='exhaustive_positive_simple_paths_temperature_one')
        alarm_handler=signal.getsignal(signal.SIGALRM)
        try:
            diagnostic=run_diagnostic(d,seconds=diagnostic_seconds,census_cap=args.census_cap,
                                      pair_cap=args.pair_cap,assignment_cap=args.assignment_cap)
        except (TimeoutError,MemoryError,RecursionError,RuntimeError) as exc:
            diagnostic={'status':'UNKNOWN','error':type(exc).__name__+': '+str(exc),
                        'limits':{'seconds':diagnostic_seconds,'census_cap':args.census_cap},
                        'raw_population':{'H':{'complete':False,'status':'UNKNOWN'}}}
        finally:
            signal.alarm(0)
            signal.signal(signal.SIGALRM,alarm_handler)
        checks=class_checks(d,diagnostic,admission)
        scan=printed_scan(d,diagnostic.get('raw_population',{}))
        # Compact before freezing, JSON export, or retaining this variant.
        if 'raw_population' in diagnostic:
            diagnostic['raw_population']=compact_population(diagnostic['raw_population'])
        row={'index':index,'family':family,'description':d,'description_sha256':_hash(d),
             'admission':admission,'relaxed_admission':relaxed,'simple_path_admission':simple,
             'diagnostic':diagnostic,'class':checks,'printed_schedule':scan}
        target_survivor=bool(scan.get('survivors') and checks['status']=='YES')
        row['survivor_scope']='ADMITTED_TARGET' if target_survivor else 'OUTSIDE_OR_UNVERIFIED_CLASS_DIAGNOSTIC'
        if scan.get('survivors'):
            # Freeze full original row before independent literal replay, twice.
            args.output.with_name(args.output.stem+f'.survivor-{index:03d}.json').write_text(json.dumps(row,default=list)+'\n')
            repeats=[printed_scan(d,diagnostic['raw_population']) for _ in range(2)]
            row['survivor_replays']={'original_sha256':_hash(scan),'replay_sha256':[_hash(r) for r in repeats],
                                    'matched':all(_hash(r)==_hash(scan) for r in repeats),'replays':repeats}
            target_survivor=target_survivor and row['survivor_replays']['matched']
        row['paired_before_after']=paired_comparison(row,rows)
        row['elapsed_seconds']=time.monotonic()-tick
        rowpath=args.output.with_name(args.output.stem+f'.row-{index:03d}.json')
        rowpath.write_text(json.dumps(row,default=list,separators=(',',':'))+'\n')
        rows.append(row)
        compact=[{k:r[k] for k in ('index','family','description_sha256','class','elapsed_seconds')}
                 | {'admission_status':r['admission']['status'],'admission_method':r['admission']['method'],
                    'relaxed_graph_status':r['relaxed_admission']['status'],
                    'simple_path_status':None if r['simple_path_admission'] is None else r['simple_path_admission']['status'],
                    'row_file':args.output.stem+f".row-{r['index']:03d}.json",
                    'printed_schedule_status':r['printed_schedule']['status'],'survivors':r['printed_schedule'].get('survivors',[])} for r in rows]
        checkpoint={'schema':'zone-population/1','rows':compact,'families':family_counts(rows),'planned':len(variants),
                    'measured':len(rows),'source_sha256':hashes,'limits':vars(args)|{'source':str(args.source),'output':str(args.output)},
                    'elapsed_seconds':time.monotonic()-start,'stopped_on_survivor':target_survivor,
                    'scope':'bounded sampled populations; no universal exclusion claim'}
        args.output.write_text(json.dumps(checkpoint,default=list,indent=2)+'\n')
        print(json.dumps({'index':index,'family':family,'class':checks['status'],'zone':admission['status'],
                          'diagnostic':diagnostic['status'],'seconds':row['elapsed_seconds']}),flush=True)
        if target_survivor:break


if __name__=='__main__':main()
