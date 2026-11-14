"""Fixed experimental selectors on individual good enclosing choices.

These selectors discard legitimate escape alternatives and are OURS, not the
printed existential call rule. Primary-score ties and the common (j,i)
deterministic extension are reported separately. No role-adaptive tuning.
"""
import argparse
from collections import Counter
import csv
import gzip
import hashlib
import json
from pathlib import Path
import signal
import subprocess
import sys
import time

if __package__ in (None,''):
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]));__package__='sim.mw17'
from . import engine,hosts,harness,observe,ord2,rep_choice_zo3 as choices
from .stage_internal_zn import clauses
from ..results import digest,snapshot

RULES=('first_complete','last_complete','min_j','max_j','min_delta','max_delta',
       'min_area','latest_cutoff','earliest_source')
SOURCE_FIXTURE_PINS={'s62_t1_private_tail.json':'c3ae147d2406b9e34d36507e4b2cde967cc1ed04c731381b2495488905df9ce9',
    's62_t2_prefix_hit.json':'cf4a3b6bffa5ad3a1542abcc76acb58f65c85dd3cbfc8d935a0317247f02c7bc'}


def source_leaf_kind(label):
    """S62 check_r1_s54.py emits P4_GOOD_D2 only after its good check.

    The maintained ord2.good check is still required independently; this maps
    vocabulary, not validity. No prefix-based or unknown-label normalization.
    """
    if label!='P4_GOOD_D2':raise ValueError('unsupported source leaf label: '+str(label))
    return 'P4'


def enclosed_area(c):
    """Exact twice-area of an actual terminally closed, nondegenerate loop.

    All E positions must be distinct. The unique terminal contact closes its
    suffix. Unit grid edges and distinct nonterminal vertices exclude every
    nonadjacent crossing: an intersection of unit lattice edges is an endpoint.
    No artificial closing chord or seed-connection convention is introduced.
    """
    E=hosts._word(c.get('E',[]));z=c.get('z')
    if not E or z is None:return {'status':'UNDEFINED','reason':'missing E or excluded successor'}
    z=hosts._word([z])[0];positions=[p for p,t in E]
    if len(set(positions))!=len(positions):return {'status':'UNDEFINED','reason':'E positions repeat'}
    hits=[n for n,p in enumerate(positions) if p==z[0]]
    if len(hits)!=1:return {'status':'UNDEFINED','reason':'no unique geometric terminal E contact; seed-only/unclosed stops have no defined loop'}
    hit=hits[0];polygon=positions[hit:]+[z[0]]
    if len(polygon)-1<4:return {'status':'UNDEFINED','reason':'fewer than four lattice edges'}
    if any(abs(a[0]-b[0])+abs(a[1]-b[1])!=1 for a,b in zip(polygon,polygon[1:])):
        return {'status':'UNDEFINED','reason':'loop has a nonunit grid edge'}
    signed=sum(a[0]*b[1]-a[1]*b[0] for a,b in zip(polygon,polygon[1:]));area2=abs(signed)
    if not area2:return {'status':'UNDEFINED','reason':'zero-area curve encloses no region'}
    return {'status':'DEFINED','area2':area2,'signed_area2':signed,'terminal_hit_index':hit,
        'unit_edges':len(polygon)-1,'metric':'absolute doubled shoelace area of E[hit:]+z'}


def metric(row,rule):
    i,j=row['i'],row['j'];dx,dy=row['delta'];distance2=dx*dx+dy*dy
    return {'first_complete':(j,i),'last_complete':(-j,-i),'min_j':(j,),'max_j':(-j,),
        'min_delta':(distance2,),'max_delta':(-distance2,),
        'min_area':(row['area']['area2'],) if row['area']['status']=='DEFINED' else None,
        'latest_cutoff':(-row['k'],),'earliest_source':(i,)}[rule]


def rank_choices(rows):
    """Competition primary ranks plus unique deterministic ordinal ranks."""
    if len(rows)>10000:raise ValueError('choice row cap 10000')
    if len({(r['i'],r['j']) for r in rows})!=len(rows):raise ValueError('duplicate individual REP choice')
    table=[dict(row,ranks={}) for row in rows];policies={}
    for rule in RULES:
        valid=[r for r in table if metric(r,rule) is not None]
        ordered=sorted(valid,key=lambda r:(metric(r,rule),r['j'],r['i']))
        counts=Counter(metric(r,rule) for r in valid);primary={};better=0
        for value in sorted(counts):primary[value]=better+1;better+=counts[value]
        for n,row in enumerate(ordered):
            value=metric(row,rule)
            row['ranks'][rule]={'primary_score':value,'primary_competition_rank':primary[value],
                'deterministic_rank':n+1,'primary_tie_count':counts[value]}
        for row in table:
            if rule not in row['ranks']:row['ranks'][rule]={'primary_score':None,'primary_competition_rank':None,'deterministic_rank':None}
        complete=bool(rows) and len(valid)==len(rows)
        top=[] if not ordered else [r['id'] for r in ordered if metric(r,rule)==metric(ordered[0],rule)]
        policies[rule]={'status':'DEFINED' if complete else 'UNDEFINED_ON_SOME_CHOICES' if rows else 'NO_GOOD_CHOICES',
            'selected_id':ordered[0]['id'] if complete else None,'defined_subset_first':ordered[0]['id'] if ordered else None,
            'top_primary_tie_set':top,'tie_break':'ascending (j,i) after the declared primary metric',
            'rank_convention':'1 + number of strictly better primary scores; deterministic ordinal is separate'}
    return {'choices':table,'policies':policies,'distance_metric':'squared Euclidean dx^2+dy^2',
        'area_rule':'any UNDEFINED candidate makes the whole min_area policy undefined',
        'selector_scope':'fixed experimental rules on good enclosing records only; escape choices deliberately excluded'}


def row_from_cert(role,c,*,group=None,member=None):
    member=member or c;i,j=member['i'],member['j'];delta=tuple(member['delta'])
    return {'id':role+':'+str(i)+':'+str(j),'role':role,'i':i,'j':j,'delta':delta,
        'k':c['k'],'leaf':c['leaf'],'area':enclosed_area(c),'group_key':group,
        'certificate_sha256':member.get('certificate_sha256',digest(c)),'E_sha256':digest(c['E'])}


def pair_ledger(S,words,oc,pc,*,rule_selection_complete=True):
    """O/P finite pair ledger; never force current replay when P is blocked."""
    O,P=words['O'],words['P'];order=engine.order_H(S,[{'path':w} for w in words.values()]);names=list(words)
    actual=[names[n] for n,w,g in order];oi,pi=actual.index('O'),actual.index('P')
    alpha=dict(S.seed);owners={p:{'kind':'seed'} for p in alpha}
    oscan,alpha,owners,F=observe._scan(S,alpha,oc['E'],O,owners,'stage_F',owner_context={'records':[],'cert':oc})
    prefix_known=oi<pi and not actual[:oi] and oscan['legal_prefix'] and not oscan['strict'] and not oscan['current_compatible_after'] and all(not observe._compatible(S,alpha,words[r]) for r in actual[oi+1:pi])
    out={'printed_original_order':actual,'ordered_prefix_admitted':prefix_known,
        'ordered_prefix_scope':'no earlier unprocessed member; intervening members must already be blocked by old alpha',
        'old_replay':{k:oscan.get(k) for k in ('strict','new_placements','stop','legal_prefix','current_compatible_after')},
        'P_compatible_after_old':observe._compatible(S,alpha,P),'actual_H':'UNSUPPLIED_FINITE_H3_ONLY'}
    if not prefix_known:
        out.update(current_action='NOT_REPLAYED_UNADMITTED_PREFIX',stage_verdict='UNKNOWN_ORDERED_PREFIX',
            corridor_features=None,first_known_failed_clause='5' if oscan['strict'] else None,
            hypothetical_current_pair='NOT_MEASURED');return out
    if not out['P_compatible_after_old']:
        out.update(current_action='SKIP_BLOCKED',first_known_failed_clause='6',
            pair_ledger_corridor_features=False,corridor_features=False if prefix_known else None,
            stage_verdict='NO_CURRENT_STAGE_P_BLOCKED' if prefix_known else 'UNKNOWN_ORDERED_PREFIX',
            other_clauses='NOT_REEVALUATED_BY_CLAUSE6_EXCLUSION');return out
    records=[{'P':O,'E':oc['E'],'F':F,'cert':oc,'stage':0}];before=dict(alpha)
    pscan,alpha,owners,G=observe._scan(S,alpha,pc['E'],P,owners,'stage_F',owner_context={'records':records,'cert':pc})
    go,gp=engine.ell_glue(O,S.ell2),engine.ell_glue(P,S.ell2)
    stage={'O':O,'P':P,'old_E':oc['E'],'current_E':pc['E'],'old_F':F,'current_F':G,
        'old_cert':oc,'current_cert':pc,'alpha':before,'f':go['index'],'p':gp['index'],'cutoff':oc['k']}
    ledger=clauses(S,stage,[oscan,pscan],False);values=dict(ledger['values'])
    values['4']=all(ord2.good(c) and hosts.native_validation(S,c['E'])['status']=='MATCH' and all(S.inbox(p) for p,t in c['E']) for c in (oc,pc))
    values['8']=rule_selection_complete and all(choices.six_properties(S,A,c)['legal'] for A,c in ((O,oc),(P,pc)))
    holds=all(v is True for v in values.values());hides=exit_path=None;exit_data=None
    if holds:
        positions={p:(n,t) for n,(p,t) in enumerate(F)}
        contacts=[(a,positions[p][0]) for a,(p,t) in enumerate(P) if p in positions and observe._type_equal(S,t,positions[p][1])]
        if contacts:
            a,r=max(contacts);Q=F[:r+1]+P[a+1:];native=hosts.native_validation(S,Q);first=observe._first_h_membership(S,Q)
            col=O[oc['k']][0][0]+O[oc['k']+1][0][0];y=O[oc['k']][0][1];hits=engine.ray_hit(col,y,Q)
            hides=bool(hits);exit_path=native['status']=='MATCH' and first['status']=='MATCH'
            exit_data={'a_star':a,'r_star':r,'word_sha256':digest(Q),'tiles':len(Q),'native':native,'first_h':first,'hider_indices':hits}
    feature=choices.corridor_scope(holds,ledger['side_relation'],hides,dual_P4=oc['leaf']=='P4' and pc['leaf']=='P4',exit_path=exit_path)
    out.update(current_action='REPLAY_THEN_STOP_IF_UNRESOLVED',current_replay={k:pscan.get(k) for k in ('strict','new_placements','stop','legal_prefix','current_compatible_after')},
        finite_choice_clauses=values,first_known_failed_clause=next((k for k,v in values.items() if v is not True),None),
        side_relation=ledger['side_relation'],exit_splice=exit_data,corridor_scope=feature,
        corridor_features=feature['finite_corridor_features_survive'] if prefix_known else None,
        stage_verdict='MEASURED_FINITE_STAGE' if prefix_known else 'UNKNOWN_ORDERED_PREFIX',
        stage_scope='finite O/P choice ledger; not full-H or global C9; no later history forced after unresolved replay')
    return out


ZO3_PINS={'old':'5f8e2333ef46669257b9c88f626370b4994536e6bf843fd9b171c0fce5d8f853',
    'current':'da29fb5c8282f8b69629c3a14df1253363a3ffaf2fc127bc219e35d168247229',
    'tail-old':'9d21359c3c73f44d81cf4eb3cc2b197ed079acbe4d9eac1402c9d59d28fa4e6b',
    'tail-current':'731c754c3fc8016a05e9e1504c9a02c3a3c8edae7e69d72a174fa1f9aae45155',
    'cross':'1c10c869822852238359f7a6e3310dd1ec277d955ef1955fdc549c4217cc9c78',
    'complete6':'427730a56e9f13bc83274b89e589d1c1d4eebd15cd3e556c8a5289c2452f7e4d'}


def run_91b(root):
    root=Path(root);S,words,binding=choices.load(root);records={};sources={}
    for name,expected in ZO3_PINS.items():
        path=root/'sim/validation/check-zo3'/(name+'.json.gz');data=path.read_bytes()
        if hashlib.sha256(data).hexdigest()!=expected:raise ValueError('accepted zo3 artifact pin mismatch: '+name)
        row=json.loads(gzip.decompress(data))
        if row['binding']!=binding:raise ValueError('accepted zo3 system/domain mismatch')
        records[name]=row;sources[name]={'path':str(path.relative_to(root)),'sha256':expected}
    if not all(records['tail-'+r]['good_groups_exhaustive_in_fixed_H3'] for r in ('old','current')):
        raise ValueError('accepted exhaustive good-group scope missing')
    tables={};index={}
    for role in ('old','current'):
        rows=[]
        for key,group in records[role]['groups'].items():
            c=choices.normalize_cert(group['representative_certificate'])
            for member in group['members']:
                row=row_from_cert(role,c,group=key,member=member);rows.append(row);index[row['id']]=row
        tables[role]=rank_choices(rows)
    measured={(a['old_group'],a['current_group']):a for a in records['cross']['attempts']};policies={}
    for rule in RULES:
        ids=[tables[r]['policies'][rule]['selected_id'] for r in ('old','current')]
        if any(i is None for i in ids):policies[rule]={'status':'UNDEFINED_POLICY','corridor_features':None};continue
        old,current=[index[i] for i in ids];key=old['group_key'],current['group_key'];known=measured.get(key)
        if known:
            policies[rule]={'status':'REUSED_ACCEPTED_FULL_PAIR_MEASUREMENT','selected_ids':ids,
                'corridor_features':known['corridor_scope']['finite_corridor_features_survive'],
                'first_known_failed_clause':known['first_failed_printed_local_clause'],'source':'cross',
                'old_group':key[0],'current_group':key[1]}
        else:
            audit=records['complete6']['old_group_replay_audits'].get(key[0],{})
            blocked=audit.get('validated') is True and audit.get('current_P_compatible') is False
            policies[rule]={'status':'REUSED_ACCEPTED_UNIFORM_CLAUSE6' if blocked else 'UNKNOWN','selected_ids':ids,
                'corridor_features':False if blocked else None,'first_known_failed_clause':'6' if blocked else None,
                'source':'complete6','old_group':key[0],'current_group':key[1],
                'other_clauses':'not re-evaluated by uniform clause6 exclusion'}
        policies[rule]['old_is_389_519']=(old['i'],old['j'])==(389,519)
        policies[rule]['current_is_corridor_pair']=current['j']-current['i']==92 and 415<=current['i']<=427
    return {'status':'MEASURED','host':'91b','tables':tables,'rules':policies,'accepted_inputs':sources,
        'catalog_provenance':'MAINTAINED_EXHAUSTIVE_GOOD_CHOICES_IN_FIXED_H3; no new raw calls',
        'actual_H':'UNSUPPLIED','global_confinement':'REFUTED_IN_ACCEPTED_EVIDENCE',
        '103_row_candidate':{'status':'UNPUBLISHED_AT_CHECKED_DOT_TIP','tip':'6409be262240e959303e615b08bf5414a7d81fb5','published_91i_rows':73,'substitute_run':False}}


def source_list_checks(fixture):
    checks={}
    for role in ('O','P','V'):
        rows=fixture['source_good_calls'][role];coverage=fixture['source_catalog_coverage'][role]
        checks[role+'_count_matches_provenance']=coverage['source_good_count']==len(rows)
        checks[role+'_source_complete_claim']=coverage['source_status']=='COMPLETE' and not coverage['source_unresolved']
        checks[role+'_individual_pairs_unique']=len({(r['i'],r['j']) for r in rows})==len(rows)
        checks[role+'_choice_row_cap']=len(rows)<=10000
    checks['fresh_O_P_call_budget']=sum(len(fixture['source_good_calls'][r]) for r in ('O','P'))<=256
    return checks


def run_source_fixture(path,*,seconds=480,checkpoint=None):
    """Replay listed source-good O/P choices, not the unlisted call population."""
    started=time.process_time();path=Path(path);data=path.read_bytes();fixture=json.loads(data)
    if SOURCE_FIXTURE_PINS.get(path.name)!=hashlib.sha256(data).hexdigest():raise ValueError('unrecognized or changed pinned source fixture')
    description=hosts._description(fixture);S=harness.from_json(description);words={k:hosts._word(fixture['paths'][k]) for k in ('O','P','V')}
    H=list(words.values());out={'status':'UNKNOWN_IN_PROGRESS','host':fixture['id'],
        'fixture_sha256':hashlib.sha256(data).hexdigest(),'source_provenance':fixture['provenance'],
        'catalog_provenance':'SOURCE_COMPLETE; maintained checks cover listed good pairs only',
        'source_catalog_coverage':fixture['source_catalog_coverage'],
        'calls':{},'tables':{},'rules':{},'actual_H':'UNSUPPLIED_FINITE_H3',
        'bounds':{'CPU_seconds':seconds,'fresh_calls':256,'word_tiles':20000,'choice_rows':10000}}
    def save():
        out['cpu_seconds']=time.process_time()-started
        if checkpoint:checkpoint(out)
    save();cache={};rows={};attempted=0;complete=True;abort=False
    out['source_list_checks']=source_list_checks(fixture)
    if not all(out['source_list_checks'].values()):out['status']='UNKNOWN_SOURCE_LIST_METADATA';save();return out
    if any(len(w)>20000 for w in words.values()):out['status']='UNKNOWN_ORIGINAL_WORD_TILE_CAP';save();return out
    expected_rows={t:[None if g is None else json.dumps([type(g).__name__,g],sort_keys=True) for g in row] for t,row in fixture['table_NESW'].items()}
    conversion={'NESW_faces_and_null_blanks':description['types']==expected_rows,
        'rank_preserved':S.rank==fixture['rank'],
        'rank_is_permutation':set(fixture['rank'])==set(fixture['table_NESW']) and set(fixture['rank'].values())==set(range(len(fixture['table_NESW']))),
        'seed_coordinates_and_type_ids':S.seed=={(x,y):t for x,y,t in fixture['seed']},
        'seed_NESW_ports':all(tuple(S.types[t][d] for d in 'NESW')==tuple(expected_rows[t]) for t in S.seed.values()),
        'declared_actual_zone':description['zone']==fixture['zone']}
    out['data_to_core_conversion']=conversion
    if not all(conversion.values()):out['status']='UNKNOWN_DATA_CONVERSION';save();return out
    out['originals']={r:{'native':hosts.native_validation(S,A),'first_h':observe._first_h_membership(S,A),
        'in_zone':all(S.inbox(p) for p,t in A)} for r,A in words.items()}
    if not all(v['native']['status']=='MATCH' and v['first_h']['status']=='MATCH' and v['in_zone'] for v in out['originals'].values()):
        out['status']='UNKNOWN_ORIGINAL_PREMISE';save();return out
    for role,name in (('old','O'),('current','P')):
        A=words[name];listed=fixture['source_good_calls'][name];rows[role]=[];out['calls'][role]=[]
        for source in listed:
            if attempted>=256 or time.process_time()-started>=seconds:complete=False;break
            i,j=source['i'],source['j'];pair={'i':i,'j':j,'delta':tuple(source['delta']),'label':S.port(A[i][1],'E')}
            attempted+=1;item={'i':i,'j':j,'delta':pair['delta'],'status':'UNKNOWN'}
            try:
                source_kind=source_leaf_kind(source['leaf'])
                item.update(source_leaf_label=source['leaf'],normalized_source_leaf=source_kind)
                legal=choices.six_properties(S,A,pair)
                if not legal['legal']:raise ValueError('source pair fails six geometric predicates')
                c,bound=choices.call_with_bounds(S,H,A,pair)
                item.update(raw_class=hosts.classify_call(c),period_bound=bound,good=ord2.good(c))
                if not ord2.good(c):raise ValueError('source-listed good call is not a maintained good enclosing record')
                if len(c['E'])>20000:raise RuntimeError('UNKNOWN_GENERATED_WORD_TILE_CAP')
                E=hosts.native_validation(S,c['E']);triples=[[p[0],p[1],t] for p,t in c['E']]
                checks={'core_native':E['status']=='MATCH','source_Q_sha256':digest(triples)==source['Q_sha256'],
                    'source_cutoff':c['k']==source['k'],'source_leaf':c['leaf']==source_kind,
                    'source_excluded':c['z']==hosts._word([source['excluded']])[0]}
                if not all(checks.values()):raise ValueError('fresh/source record mismatch: '+str(checks))
                row=row_from_cert(role,c);rows[role].append(row);cache[row['id']]=c
                item.update(status='MATCH',checks=checks,certificate_sha256=digest(c),E_sha256=digest(c['E']),k=c['k'],leaf=c['leaf'])
            except (ValueError,KeyError,TypeError,RuntimeError,AssertionError,IndexError,MemoryError) as error:
                item['error']=type(error).__name__+': '+str(error);complete=False
                abort='UNKNOWN_WALL_DEADLINE' in str(error)
            out['fresh_calls_attempted']=attempted
            out['calls'][role].append(item);save()
            if abort:break
        out['tables'][role]=rank_choices(rows[role])
        if len(rows[role])!=len(listed):complete=False
        if abort:break
    out['listed_good_verification_complete']=complete
    for rule in RULES:
        if not complete or any(r not in out['tables'] for r in ('old','current')):
            out['rules'][rule]={'status':'UNKNOWN_INCOMPLETE_LISTED_GOOD_VERIFICATION','corridor_features':None};continue
        ids=[out['tables'][r]['policies'][rule]['selected_id'] for r in ('old','current')]
        if any(i is None for i in ids):out['rules'][rule]={'status':'UNDEFINED_POLICY','corridor_features':None};continue
        if time.process_time()-started>=seconds:out['rules'][rule]={'status':'UNKNOWN_CPU_CAP','corridor_features':None};continue
        try:
            ledger=pair_ledger(S,words,cache[ids[0]],cache[ids[1]])
            out['rules'][rule]=dict(ledger,status='MEASURED_FINITE_PAIR_LEDGER',selected_ids=ids)
        except (ValueError,KeyError,TypeError,RuntimeError,AssertionError,IndexError,MemoryError) as error:
            if 'UNKNOWN_WALL_DEADLINE' in str(error):raise
            out['rules'][rule]={'status':'UNKNOWN','error':type(error).__name__+': '+str(error),'corridor_features':None}
        save()
    out['status']='MEASURED_LISTED_GOOD_AND_RULES' if complete and all(not r['status'].startswith('UNKNOWN') and r.get('stage_verdict')!='UNKNOWN_ORDERED_PREFIX' for r in out['rules'].values()) else 'UNKNOWN_PARTIAL'
    save();return out


def export_tsv(receipt,path):
    """Deterministic display-only export; no calls, ranking or replay rerun."""
    data=Path(receipt).read_bytes();value=json.loads(data);target=Path(path)
    if target.exists():raise ValueError('refusing table overwrite')
    columns=['host','role','id','i','j','dx','dy','k','leaf','area2']
    columns += [r+'_'+f for r in RULES for f in ('primary_score','primary_competition_rank','deterministic_rank','primary_tie_count')]
    columns += ['receipt_sha256'];target.parent.mkdir(parents=True,exist_ok=True)
    with target.open('w',newline='') as handle:
        writer=csv.DictWriter(handle,columns,delimiter='\t');writer.writeheader()
        for role in ('old','current'):
            for choice in sorted(value['tables'][role]['choices'],key=lambda r:(r['j'],r['i'])):
                row={k:choice[k] for k in ('id','i','j','k','leaf')};row.update(host=value['host'],role=role,
                    dx=choice['delta'][0],dy=choice['delta'][1],area2=choice['area'].get('area2'),receipt_sha256=hashlib.sha256(data).hexdigest())
                for rule in RULES:
                    for key in ('primary_score','primary_competition_rank','deterministic_rank','primary_tie_count'):
                        item=choice['ranks'][rule].get(key)
                        row[rule+'_'+key]=json.dumps(item,separators=(',',':')) if key=='primary_score' else item
                writer.writerow(row)


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--mode',choices=('91b','source','export'),required=True)
    p.add_argument('--receipt')
    p.add_argument('--fixture');p.add_argument('--out',required=True);p.add_argument('--seconds',type=float,default=480);p.add_argument('--wall-seconds',type=float,default=540);a=p.parse_args()
    if a.mode=='export':export_tsv(a.receipt,a.out);return
    root=Path(__file__).resolve().parents[2];target=Path(a.out)
    if target.exists():raise ValueError('refusing receipt overwrite')
    target.parent.mkdir(parents=True,exist_ok=True)
    identity={'source_commit':subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip(),
        'driver_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'wall_seconds':a.wall_seconds}
    def save(value):target.write_text(json.dumps(snapshot(dict(value,**identity)),sort_keys=True,indent=2)+'\n')
    def stop(signum,frame):raise RuntimeError('UNKNOWN_WALL_DEADLINE')
    signal.signal(signal.SIGALRM,stop);signal.setitimer(signal.ITIMER_REAL,a.wall_seconds)
    try:value=run_91b(root) if a.mode=='91b' else run_source_fixture(a.fixture,seconds=a.seconds,checkpoint=save)
    except (ValueError,KeyError,TypeError,RuntimeError,AssertionError,IndexError,MemoryError) as error:
        value=json.loads(target.read_text()) if target.exists() else {};value.update(status='UNKNOWN',error=type(error).__name__+': '+str(error));save(value);raise
    finally:signal.setitimer(signal.ITIMER_REAL,0)
    save(value)


if __name__=='__main__':main()
