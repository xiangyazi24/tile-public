"""One bounded saved-host/kept-trial CUT population; no alternative physics.

The old pinned function is a data generator only. All reconstruction uses the
maintained census/call helpers; scheduling uses win_seed_zv.traverse unchanged.
Every requested descriptor gets a row, including exclusions, caps and aliases.
"""
import argparse
import ast
import base64
from collections import Counter, defaultdict
from contextlib import contextmanager
import copy
import functools
import gzip
import hashlib
import json
import lzma
import multiprocessing as mp
import os
from pathlib import Path
import platform
import random
import resource
import signal
import subprocess
import sys
import time

if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2])); __package__ = 'sim.mw17'
from . import win_seed_zv as W, isolated_late_host as I, actual_history as AH, history, legal_endpoint_rows
from ..core import canonicalized, replay_literal
from ..results import snapshot

GEN_SHA = '75909430646036b1c103f9c809051cc56f4874ebbee7c1a2a937f072ff50d5a3'
ROOT = None
OUT = None
PACK = None


def digest(value):
    return hashlib.sha256(json.dumps(snapshot(value), sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    data = json.dumps(snapshot(value), separators=(',', ':')).encode()
    if path.suffix == '.gz': data = gzip.compress(data, mtime=0)
    temporary = path.with_name(path.name + '.partial.' + str(os.getpid()))
    temporary.write_bytes(data); temporary.replace(path)


@contextmanager
def cpu_limit(seconds):
    """Nest CPU timers without granting a fresh outer budget on return."""
    def expired(*unused): raise TimeoutError('CPU_CAP')
    old_handler = signal.signal(signal.SIGPROF, expired)
    previous = signal.getitimer(signal.ITIMER_PROF)
    signal.setitimer(signal.ITIMER_PROF, min(seconds,previous[0]) if previous[0] else seconds)
    start = time.process_time()
    try: yield
    finally:
        signal.setitimer(signal.ITIMER_PROF, 0)
        signal.signal(signal.SIGPROF, old_handler)
        if previous[0]: signal.setitimer(signal.ITIMER_PROF, max(.001, previous[0]-(time.process_time()-start)), previous[1])


def local_path(original):
    if original in PACK:
        return ROOT / PACK[original]['archive_relative_path']
    p = Path(original)
    if not p.is_absolute(): return ROOT / p
    # Archived receipts may record an absolute checkout path. Resolve only
    # known repository-relative subtrees, independent of the original machine.
    for subtree in ('sim/', 'plans/'):
        marker = '/' + subtree
        if marker in original:
            return ROOT / (subtree + original.split(marker, 1)[1])
    raise ValueError('unmapped input path: ' + original)


@functools.lru_cache(maxsize=8)
def load(original):
    p = local_path(original); data = p.read_bytes()
    if original in PACK:
        pin = PACK[original]
        if len(data) != pin['bytes'] or hashlib.sha256(data).hexdigest() != pin['sha256']:
            raise ValueError('input byte mismatch: ' + original)
    if p.suffix == '.gz': data = gzip.decompress(data)
    elif p.name.endswith('.xz.b64'): data = lzma.decompress(base64.b64decode(data))
    return json.loads(data)


def pointer(raw, spec):
    value = raw
    for key, number in __import__('re').findall(r'([^.$\[\]]+)|\[(\d+)\]', spec):
        value = value[int(number)] if number else value[key]
    return value


def bundle(model,census,entries,constructor='STANDARD'):
    if constructor=='CROSS_LEAF_497':
        return {'model':model,'census':census,'calls':entries,'constructor_provenance':constructor}
    return {'result':{'model':model,'catalog':{'census':census,'fixed_calls':[
        {'catalog_index':c['index'],'certificate':c['certificate']} for c in entries]},
        'all_calls_frozen_before_replay':True},'constructor_provenance':constructor}


def raw_model(raw):
    return raw['model'] if 'model' in raw else raw['result']['model']


def raw_census(raw):
    return raw['census'] if 'census' in raw else raw['result']['catalog']['census']


def normalize(raw, model=None, census=None):
    """Normalize saved storage only; never invent missing GOOD predicates."""
    value = raw
    for unused in range(6):
        if all(k in value for k in ('model','census','calls')):
            return dict(value,constructor_provenance='CROSS_LEAF_497')
        current_model = value.get('model', model)
        if 'catalog' in value:
            cat = value['catalog']
            if current_model is not None and 'fixed_calls' in cat:
                return bundle(current_model,cat['census'],[{'index':c['catalog_index'],'certificate':c.get('certificate')} for c in cat['fixed_calls']])
        if 'fixed_calls' in value and current_model is not None:
            return bundle(current_model,census or value['census'],[{'index':c['catalog_index'],'certificate':c.get('certificate')} for c in value['fixed_calls']])
        model = current_model
        key = next((k for k in ('maintained_measurement','endpoint_audit','audit','result') if isinstance(value.get(k),dict)), None)
        if key is None: break
        value = value[key]
    raise ValueError('unsupported saved catalog schema')


def geometry(model):
    m,h = model['m'],model['h']; seed=model['seed']; K=len({tuple(r) for r in model['table_NESW'].values()})
    cross={(0,0),(1,0),(-1,0),(0,1),(0,-1)}; zone=model['zone']; expected_N=20*(K+1)
    return {'K_model':model.get('K'),'K_distinct_full_types':K,'m':m,'h':h,'ell2':model['ell2'],'zone':zone,
        'cross_support':all((x//m,y//m) in cross for x,y,t in seed),
        'origin_block_sites':sum(0<=x<m and 0<=y<m for x,y,t in seed),'h_equals_10m':h==10*m,
        'seed_max_y':max(y for x,y,t in seed),'seed_below_h':all(y<h for x,y,t in seed),
        'seed_sites_at_h':sum(y==h for x,y,t in seed),'seed_sites':seed,
        'PLAN_ell2_expected':2*K*(3*m+1)+4*m+3,'PLAN_ell2_matches':model['ell2']==2*K*(3*m+1)+4*m+3,
        'PLAN_N_expected':expected_N,'N_present':zone.get('N'),'PLAN_N_matches':zone.get('N')==expected_N,
        'zone_kind':zone.get('kind'),'true_zone_parameterization':zone.get('kind')=='flippedL',
        'all_production_frame_and_simulation':'UNSUPPLIED; parameter checks are not a frame proof'}


def system(model,constructor):
    return W.C.system(model) if constructor=='CROSS_LEAF_497' else W.shift4_zs.system(model)


def reconstruct(model, expected=None, require_boundary=False,constructor='STANDARD',info=None):
    S=system(model,constructor)
    census=AH.local_first_height(S,node_cap=20000,seconds=2,max_words=200)
    info={} if info is None else info
    info.update(census_status=census['status'],nodes=census['nodes'],H=census['word_count'],
          zone_cuts=census['zone_cut_prefixes'],new_frozen_vector=True,member_choices=[])
    if census['status']!='COMPLETE_LOCAL_H' or not census['words']: raise ValueError('UNKNOWN_OR_EMPTY_H: '+str(info))
    if expected:
        actual={'H':len(census['words']),'types':len(model['table_NESW']),
                'nonseed_types':sum(not t.startswith('F') and t!='S0' for t in model['table_NESW'])}
        info['old_summary_comparison']={'expected':{k:expected[k] for k in actual if k in expected},'actual':actual}
        if any(actual[k]!=expected[k] for k in actual if k in expected): raise ValueError('OLD_SUMMARY_MISMATCH: '+str(info))
        if 'stage' in expected and expected['stage']!='KEPT':raise ValueError('OLD_OWN_CONFLICT_MEMBERSHIP_NOT_KEPT')
    if require_boundary:
        boundary=legal_endpoint_rows.path_boundary(S,node_cap=20000,seconds=2)
        info['boundary_status']=boundary['status']
        if boundary['status']!='COMPLETE_PATH_BOUNDARY_NO_EXIT': raise ValueError('CONFINEMENT_MEMBERSHIP_MISMATCH')
    H=[W.hosts._word(r['path']) for r in census['words']]; D=tuple(H); calls=[]; ps=canonicalized(S.physical_system)
    for n,P in enumerate(H):
        pairs=sorted(I.engine.rep_pairs(S,P,S.m)[0],key=lambda p:(p['j'],p['i']))
        choices=[]; available=[]
        for pair in pairs[:8]:
            try:
                cert,bound=history.lemma_510_bounded(S,D,P,pair)
                good=bool(W.ord2.good(cert)); c=None; valid=False
                if good:
                    E=W.hosts._word(cert['E']); c=W.C.first_conflict(S,E,P)
                    r=replay_literal(ps,E); valid=c is not None and r['stop'] is None and all(p[1]!=S.h for p,t in E)
                choices.append({'pair':[pair['i'],pair['j']],'leaf':cert.get('leaf'),'GOOD_flags':good,'actual_own_conflict':c,'seed_producible_nowhere_h':valid,'period_bound':bound})
                if good and valid:available.append(cert)
            except (AssertionError,ValueError,KeyError,IndexError) as error:
                choices.append({'pair':[pair['i'],pair['j']],'error':type(error).__name__+': '+str(error)})
        info['member_choices'].append({'index':n,'all_REP_pairs':len(pairs),'tested_pairs':len(choices),'available_GOOD_own_conflicting_calls':len(available),'choices':choices})
        if not available:raise ValueError('NO_GOOD_OWN_CONFLICTING_CALL: '+str(info))
        calls.append({'index':n,'certificate':available[0]})
    return bundle(model,census,calls,constructor),info


def legacy_words(calls):
    return [{'pair':[calls[i]['i'],calls[i]['j']],'leaf':calls[i]['leaf'],
             'E':W.hosts._word(calls[i]['E']),'own_word':W.hosts._word(calls[i]['E']),
             'E_tiles':len(calls[i]['E'])} for i in range(len(calls))]


def static_cut_counts(S,H,calls,own,ks):
    """493 stop_graph's exact permission predicate, counts only; no SCC/search."""
    on=[{p:W.full(S,t) for p,t in P} for P in H]
    pre=[{p:(b,W.full(S,t)) for b,(p,t) in enumerate(W.hosts._word(calls[i]['E']))} for i in range(len(H))]
    edges={'kW_ge_kP':set(),'kW_lt_kP':set()}; witnesses=Counter(); first={}
    for w in range(len(H)):
        for a,(p,t) in enumerate(W.hosts._word(calls[w]['E'])):
            if a>own[w]:raise ValueError('CUT_OWNER_AFTER_ORIGINAL_CONFLICT')
            owner=W.full(S,t)
            for v in range(len(H)):
                if w==v or p not in pre[v]:continue
                b,request=pre[v][p]
                if owner!=request and (p not in on[v] or on[v][p]==owner):
                    key='kW_ge_kP' if ks[w]>=ks[v] else 'kW_lt_kP'
                    edges[key].add((w,v));witnesses[key]+=1
                    first.setdefault((w,v),{'W':w,'P':v,'a':a,'b':b,'cW':own[w],'cP':own[v],
                        'position':p,'owner_fulltype':owner,'requested_fulltype':request,
                        'owner_vs_native':'OFF_P' if p not in on[v] else 'NATIVE'})
    return {key:{'ordered_edges':len(edges[key]),'position_witnesses':witnesses[key],
        'edges':[list(e) for e in sorted(edges[key])],
        'first_witnesses':[first[e] for e in sorted(edges[key])]} for key in edges}


def cut_losses(S,H,own,result):
    records=[]
    for dead in result['dead_states']:
        row={'state':dead['state'],'canonical_route':dead['route'],'Phi':dead['Phi'],'remaining':[]}
        for a in dead['attempts']:
            birth=a['stop_owner_birth'];stop=a['stop']
            if not birth or birth['kind']!='REPLAY':raise ValueError('ADMITTED_CUT_STOP_BY_SEED_OR_MISSING_OWNER')
            w=birth['member'];index=birth['own_index'];p=tuple(stop['position']);native=dict(H[a['member']])
            if index>own[w]:raise ValueError('CUT_OWNER_AFTER_ORIGINAL_CONFLICT')
            relation='OFF_P' if p not in native else 'NATIVE' if W.full(S,native[p])==W.full(S,stop['owner_type']) else 'CONFLICT'
            if relation=='CONFLICT' or stop['index']>own[a['member']]:raise ValueError('ADMITTED_CUT_STOP_CONTRADICTION')
            row['remaining'].append({'member':a['member'],'b':stop['index'],'cP':own[a['member']],
                'owner_member':w,'a':index,'cW':own[w],'a_le_cW':True,'position':p,
                'owner_fulltype':W.full(S,stop['owner_type']),'requested_fulltype':W.full(S,stop['requested_type']),
                'owner_birth':birth,'owner_vs_native':relation,'READY':a['READY'],'fresh_births':a['fresh_births']})
        records.append(row)
    return records


def rank_census_view(census,H):
    """Restore tuple coordinates at the stored JSON boundary, in catalog order."""
    if len(census['words'])!=len(H):raise ValueError('rank census/domain size mismatch')
    return dict(census,words=[dict(row,path=H[i]) for i,row in enumerate(census['words'])])


def measure(raw,vector_path,common,details,details_path):
    S,H,full,own,binding=W.unpack(raw);ks=[full[i]['k'] for i in range(len(H))]
    model=raw_model(raw);census=raw_census(raw)
    cut={i:dict(c,E=c['E'][:own[i]+1]) for i,c in full.items()}
    write_json(vector_path,{'raw_FULL':raw,'original_own_conflicts':own,'cut_replay_words':{i:c['E'] for i,c in cut.items()},
                            'original_call_metadata_preserved':True,'CUT_is_new_GOOD_certificate':False})
    ranks,rank_status=I.printed_ranks(S,rank_census_view(census,H))
    identity_model={k:model.get(k) for k in ('table_NESW','rank','seed','K','m','h','ell2','zone','code_exception_words','code_policy')}
    common.update(status='ADMITTED',admission_status='ADMITTED_FULL_ORIGINAL_CALLS',geometry=geometry(model),H=len(H),k_original=ks,c_original=own,
        constructor_provenance=raw.get('constructor_provenance'),
        source_vector_digest=digest({'constructor':raw.get('constructor_provenance'),'physics_frame_policy':identity_model,
            'H':census['words'],'original_full_certificates':full,'original_c':own,'printed_ranks':ranks}),
        coverage={'local_census_status':census['status'],'zone_cuts':census['zone_cut_prefixes']},modes={},orders={})
    single={}
    for mode,calls in [('FULL',full),('CUT',cut)]:
        r=None
        try:
            with cpu_limit(9):r=W.traverse(S,H,calls,own,states_cap=512,edges_cap=2048,seconds=8)
        except (TimeoutError,MemoryError) as error:
            common['modes'][mode]={'status':'UNKNOWN_'+type(error).__name__,'WIN_seed':'UNKNOWN','every_maximal_branch_wins':'UNKNOWN'}
        if r is not None:
            common['modes'][mode]={k:r[k] for k in ['status','cap_reason','WIN_seed','every_maximal_branch_wins','state_count','edge_count','winning_route_from_seed','losing_routes_from_seed','CPU_seconds_used']}
            common['modes'][mode]['WIN_means']='blocks all recorded H; not whole-assembly nowhere-h when seed is high'
            common['modes'][mode]['WIN_geometric_nowhere_h']=r['WIN_seed'] if common['geometry']['seed_below_h'] else 'NOT_CLAIMED_HIGH_SEED'
            if mode=='CUT':common['CUT_dead_states']=cut_losses(S,H,own,r)
            details[mode]=r
            write_json(details_path,{'FULL_and_CUT':details,'summary':common})
        words=legacy_words(calls);matrix=I.conflict_matrix(S,H,words)
        single[mode]=[len(x['blocks'])==len(H) for x in matrix]
        common['nontrivial_'+mode]=not any(single[mode])
    if common.get('nontrivial_FULL') is True and common.get('nontrivial_CUT') is False:raise ValueError('SINGLE_WORD_PREFIX_MONOTONICITY_ERROR')
    common['printed_rank_status']=rank_status
    words=legacy_words(cut)
    for i,w in enumerate(words):
        if I.cutoff_k(w)!=ks[i]:raise ValueError('ORIGINAL_K_MISMATCH')
    if ranks is not None:
        orders,cs=I.scalar_orders(S,H,words,ranks)
        if cs!=[own[i] for i in range(len(H))]:raise ValueError('ORIGINAL_C_MISMATCH')
        for name in ['K-ORDER','C-ORDER/K']:
            with cpu_limit(5):ok,alpha,log=I.replay_order(S,H,words,orders[name])
            stops=[]
            for step in log:
                stop=step.get('stop')
                if not stop:continue
                sep=stop.get('separator')
                if not sep or sep['owner_member']=='seed':raise ValueError('ADMITTED_ORDER_STOP_BY_SEED')
                w=sep['owner_member'];p=step['member'];a=sep['a']
                if a>own[w]:raise ValueError('CUT_ORDER_OWNER_AFTER_cW')
                stops.append(dict(sep,cW=own[w],kW=ks[w],kP=ks[p],kW_gt_kP=ks[w]>ks[p]))
            common['orders'][name]={'status':'MEASURED','order':orders[name],'blocks_H_and_nonseed_nowhere_h':ok,
                                   'dynamic_stops':stops,'stop_count':len(stops),
                                   'all_stop_kW_gt_kP':all(x['kW_gt_kP'] for x in stops),'vacuous':not stops}
    with cpu_limit(8):common['static_cut_graph']=static_cut_counts(S,H,cut,own,ks)
    write_json(details_path,{'FULL_and_CUT':details,'summary':common})


def initialize(root,out,pack):
    global ROOT,OUT,PACK
    ROOT=Path(root);OUT=Path(out);PACK=pack
    # Per-worker address-space envelope; no shared-host memory assumption.
    resource.setrlimit(resource.RLIMIT_AS,(2*1024**3,2*1024**3))


def descriptor_row(task):
    row={'uid':task['uid'],'cohort':task['cohort'],'input':{k:v for k,v in task.items() if k!='model'},'status':'UNKNOWN'}
    if isinstance(task.get('model'),dict):row['geometry']=geometry(task['model'])
    elif task.get('source_metadata',{}).get('geometry'):row['geometry']=task['source_metadata']['geometry']
    return row


def worker(task):
    start=time.process_time();uid=hashlib.sha256(task['uid'].encode()).hexdigest()[:24]
    row=descriptor_row(task)
    try:
        with cpu_limit(40):
            if task.get('exclude'):
                return dict(row,status='EXCLUDED',reason=task['exclude'])
            info={}
            row['admission']=info
            if 'model' in task:
                write_json(OUT/'generated-models'/(uid+'.json.gz'),task['model'])
                raw,info=reconstruct(task['model'],task.get('expected'),task.get('require_boundary',False),task.get('constructor','STANDARD'),info=info)
            elif task.get('split'):
                split=task['split'];parent=str(Path(task['file']).parent)
                model=load(parent+'/'+split['model']);census=load(parent+'/'+split['H'])['census']
                raw=normalize(load(task['file']),model=model,census=census)
            else:raw=normalize(load(task['file']))
            row['admission']=info;row['geometry']=geometry(raw_model(raw))
            expected_H=task.get('source_metadata',{}).get('H')
            if expected_H is not None and raw_census(raw)['word_count']!=expected_H:raise ValueError('SAVED_CATALOG_H_SUMMARY_MISMATCH')
            vector=OUT/'vectors'/(uid+'.json.gz')
            row['frozen_vector']=str(vector.relative_to(OUT));details={}
            measure(raw,vector,row,details,OUT/'full-DAGs'/(uid+'.json.gz'))
    except TimeoutError:row.update(status='UNKNOWN_CAP',reason='host/phase CPU budget')
    except MemoryError:row.update(status='UNKNOWN_MEMORY_CAP',reason='2GiB per-worker address-space envelope')
    except (ValueError,AssertionError,KeyError,IndexError,TypeError) as error:
        invariant=any(s in str(error) for s in ('CUT_OWNER_AFTER','CUT_ORDER_OWNER_AFTER','SINGLE_WORD_PREFIX_MONOTONICITY','ORIGINAL_K_MISMATCH','ORIGINAL_C_MISMATCH','ADMITTED_ORDER_STOP_BY_SEED','ADMITTED_CUT_STOP'))
        row.update(status='ERROR_INVARIANT' if invariant else 'REJECTED_OR_SCHEMA_UNKNOWN',reason=type(error).__name__+': '+str(error)[:4000])
    row['CPU_seconds']=time.process_time()-start
    row['worker_cumulative_peak_RSS_KiB']=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    write_json(OUT/'records'/(uid+'.json'),row)
    return row


def make_tasks(inventory,pack_manifest):
    tasks=[]
    for n,x in enumerate(inventory['literal_catalog_artifacts']+[inventory['additional_large_complete_catalog']]):
        task={'uid':'literal:'+str(n)+':'+x['id'],'cohort':'saved_literal','file':x['file'],'source_metadata':x}
        if x.get('split_payloads'):task['split']=x['split_payloads']
        if x.get('all_GOOD') is False:task['exclude']='saved domain empty or not all GOOD'
        if x['file'].endswith('/union-h5.json.gz'):task['exclude']='historical nonterminal CPU-capped checkpoint; no lifecycle acceptance'
        tasks.append(task)
    for x in inventory['saved_493_model_only']:
        tasks.append({'uid':'model:'+x['file']+':'+x['pointer'],'cohort':'saved_model_new_vector',
                      'model':pointer(load(x['file']),x['pointer']),'source_metadata':x,
                      'expected':{'H':x['context']['H']} if x.get('context',{}).get('H') is not None else None,
                      'constructor':'CROSS_LEAF_497' if x['id'].startswith('497-') else 'STANDARD'})
    covered={x['id'] for x in inventory['literal_catalog_artifacts']}|{'461-C4b'}
    for x in inventory['named_493_all_GOOD_summaries']:
        if x['host'].split('/')[-1] not in covered:
            tasks.append({'uid':'named:'+x['host'],'cohort':'named_model_new_vector','model':load(x['fixture']),'source_metadata':x,'expected':{'H':x['H']}})
    for name in ['466-C4c','466-C4d']:
        original='sim/fixtures/hosts/legal-rows/'+name+'.json'
        if not any(t.get('model',{}).get('id')==name for t in tasks):tasks.append({'uid':'named:'+name,'cohort':'named_model_new_vector','model':load(original)})
    for x in pack_manifest['entries']:
        if '91f-order-call-support/' in x['archive_relative_path'] and x['archive_relative_path'].endswith('-calls.json'):
            tasks.append({'uid':'finite:'+x['archive_relative_path'],'cohort':'finite_not_admitted','file':x['original_absolute_path'],
                          'exclude':'supplied/discovered finite domain and non-EC call audits; complete original H/full GOOD contract unproved'})
    return tasks


def population_tasks(inventory,generator_text):
    if hashlib.sha256(generator_text.encode()).hexdigest()!=GEN_SHA:raise ValueError('old data-generator function hash mismatch')
    tree=ast.parse(generator_text)
    if len(tree.body)!=1 or not isinstance(tree.body[0],ast.FunctionDef) or tree.body[0].name!='random_confcall_system':raise ValueError('generator-only AST required')
    namespace={'engine':I.engine};exec(compile(tree,'pinned-data-generator-3845205a','exec'),namespace)
    gen=namespace['random_confcall_system']; saved=load(inventory['486_population']['file'])['result']['runs']
    tasks=[]
    for run in saved:
        kept={r['id']:r for r in run['kept']};rng=random.Random(run['seed']);found=set()
        for k in range(run['n']):
            width=rng.randint(6,11);ident='R%d-%d-%d'%(run['seed'],int(run['walled']),k)
            model=gen(rng,ident,width=width,walled=run['walled'],max_types=rng.randint(5,30))
            if ident in kept:
                found.add(ident);tasks.append({'uid':'486:'+ident,'cohort':'486_new_canonical_vector','model':model,
                    'expected':kept[ident],'require_boundary':True,'RNG':{'seed':run['seed'],'walled':run['walled'],'trial':k}})
        if found!=set(kept):raise ValueError('missing kept trial IDs')
    if len(tasks)!=inventory['486_population']['total']:raise ValueError('kept count mismatch')
    return tasks


def tri(value):
    return 'TRUE' if value is True else 'FALSE' if value is False else 'UNKNOWN'


def aggregate(rows):
    groups={}
    for row in rows:
        g=row.get('geometry',{});key='C_m' if g.get('cross_support') is True else 'NOT_C_m' if g.get('cross_support') is False else 'UNCLASSIFIED'
        cohort=row.get('cohort','UNKNOWN')
        for group in [key,'cohort='+cohort+';'+key,key+';nontrivial_FULL='+tri(row.get('nontrivial_FULL')),key+';nontrivial_CUT='+tri(row.get('nontrivial_CUT'))]:
            part=groups.setdefault(group,{'rows':0,'status':Counter(),'WIN_FULL_to_CUT':Counter(),'ALL_FULL_to_CUT':Counter(),'K_CUT':Counter(),'CK_CUT':Counter(),
                'static_cut':Counter(),'K_dynamic_stops':Counter(),'frame_flags':Counter()})
            part['rows']+=1;part['status'][row['status']]+=1
            for metric,label in [('WIN_seed','WIN_FULL_to_CUT'),('every_maximal_branch_wins','ALL_FULL_to_CUT')]:
                modes=row.get('modes',{});part[label][tri(modes.get('FULL',{}).get(metric))+'->'+tri(modes.get('CUT',{}).get(metric))]+=1
            for order,label in [('K-ORDER','K_CUT'),('C-ORDER/K','CK_CUT')]:part[label][tri(row.get('orders',{}).get(order,{}).get('blocks_H_and_nonseed_nowhere_h'))]+=1
            graph=row.get('static_cut_graph')
            if graph:
                part['static_cut']['measured_rows']+=1
                for comparison,counts in graph.items():
                    for kind in ('ordered_edges','position_witnesses'):part['static_cut'][comparison+';'+kind]+=counts[kind]
            else:part['static_cut']['unknown_or_unadmitted_rows']+=1
            krow=row.get('orders',{}).get('K-ORDER',{})
            if krow:
                part['K_dynamic_stops']['stops']+=krow['stop_count'];part['K_dynamic_stops']['vacuous_rows']+=bool(krow['vacuous'])
                part['K_dynamic_stops']['all_kW_gt_kP='+tri(krow['all_stop_kW_gt_kP'])]+=1
            for flag in ['h_equals_10m','seed_below_h','PLAN_ell2_matches','PLAN_N_matches','true_zone_parameterization']:
                part['frame_flags'][flag+'='+tri(g.get(flag))]+=1
            origin=g.get('origin_block_sites')
            part['frame_flags']['origin_nonempty='+tri(origin>0 if isinstance(origin,int) else None)]+=1
    return groups


def exact_aliases(rows):
    by_key=defaultdict(list);unadmitted=[]
    for row in rows:
        if row.get('source_vector_digest'):by_key[row['source_vector_digest']].append(row)
        else:unadmitted.append(row)
    unique=[];groups=[]
    for key,aliases in by_key.items():
        row=copy.deepcopy(max(aliases,key=lambda r:sum(x.get('status')=='COMPLETE_EXACT_OWN_WORD_DAG' for x in r.get('modes',{}).values())))
        for mode in ['FULL','CUT']:
            for metric in ['WIN_seed','every_maximal_branch_wins']:
                known={r.get('modes',{}).get(mode,{}).get(metric) for r in aliases if isinstance(r.get('modes',{}).get(mode,{}).get(metric),bool)}
                if len(known)>1:raise ValueError('CONTRADICTORY_RESULTS_FOR_EXACT_FROZEN_VECTOR')
                if known:row.setdefault('modes',{}).setdefault(mode,{})[metric]=next(iter(known))
        unique.append(row)
        if len(aliases)>1:groups.append({'identity':key,'members':[r['uid'] for r in aliases],
            'definition':'exact constructor, model physics/frame/rank/code policy, complete H, original full certificates/k/c and printed ranks'})
    return unique+unadmitted,groups


def trusted_integer_json():
    """Pinned code words are arbitrary precision; resource caps remain separate."""
    previous=sys.get_int_max_str_digits() if hasattr(sys,'get_int_max_str_digits') else None
    if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
    return previous


def select_recovery(tasks,uids,prior_rows):
    wanted=set(uids)
    if len(wanted)!=len(uids):raise ValueError('duplicate recovery UID')
    prior={r['uid']:r for r in prior_rows}
    if len(prior)!=len(prior_rows):raise ValueError('duplicate prior row UID')
    for uid in wanted:
        row=prior[uid]
        reason=row.get('reason','')
        serialization=('4300 digits' in reason) or ('unhashable' in reason and "'list'" in reason)
        if row['status']!='REJECTED_OR_SCHEMA_UNKNOWN' or not serialization or row.get('modes'):
            raise ValueError('recovery is restricted to unmeasured storage serialization failures')
    selected=[t for t in tasks if t['uid'] in wanted]
    if {t['uid'] for t in selected}!=wanted or len(selected)!=len(wanted):raise ValueError('recovery descriptor set mismatch')
    return selected,[r for r in prior_rows if r['uid'] not in wanted]


def load_recovery(directory):
    manifest=json.loads((directory/'manifest.json').read_text())
    for name,pin in manifest['files'].items():
        data=(directory/name).read_bytes()
        if len(data)!=pin['bytes'] or hashlib.sha256(data).hexdigest()!=pin['sha256']:raise ValueError('recovery input mismatch: '+name)
    uids=json.loads((directory/'uids.json').read_text())
    prior=[json.loads(line) for line in gzip.open(directory/'prior-rows.jsonl.gz','rt')]
    summary=json.loads((directory/'prior-summary.json').read_text())
    return uids,prior,summary,manifest


def reference_receipt(rows):
    suffixes=['500-support/realization/473-I3.json','473-support/step2/I1.json.gz','477-support/R1/final.json',
              '497-support/fixtures/final-deep-S.json.gz','497-support/fixtures/p9-seed-block.json.gz','497-support/fixtures/final-combined.json.gz']
    observed=[]
    for suffix in suffixes:
        row=next((r for r in rows if r.get('input',{}).get('file','').endswith(suffix)),None)
        modes=(row or {}).get('modes',{})
        complete=all(modes.get(m,{}).get('status')=='COMPLETE_EXACT_OWN_WORD_DAG' for m in ('FULL','CUT'))
        status='MISSING_OR_NONADMITTED' if not row or not modes else 'COMPLETE' if complete else 'CAPPED'
        observed.append({'input_suffix':suffix,'uid':row['uid'] if row else None,'status':status,
                         'row_status':(row or {}).get('status'),'modes':modes})
    i3=observed[0]['modes']
    i3_ok=all((i3.get(mode,{}).get('state_count'),i3.get(mode,{}).get('edge_count'),i3.get(mode,{}).get('every_maximal_branch_wins'))==(4,edges,every)
              for mode,edges,every in [('FULL',5,False),('CUT',6,True)])
    return {'I3_exact_pass':i3_ok,'references':observed,
            'missing_or_nonadmitted':[r['uid'] for r in observed if r['status']=='MISSING_OR_NONADMITTED'],
            'capped':[r['uid'] for r in observed if r['status']=='CAPPED']}


def write_rows(path,rows):
    temporary=path.with_name(path.name+'.combined')
    with temporary.open('wb') as raw:
        with gzip.GzipFile(fileobj=raw,mode='wb',mtime=0,filename='') as stream:
            for row in rows:stream.write((json.dumps(snapshot(row),separators=(',',':'))+'\n').encode())
    temporary.replace(path)


def main():
    p=argparse.ArgumentParser();p.add_argument('--root',type=Path,required=True);p.add_argument('--out',type=Path,required=True)
    p.add_argument('--source-commit',required=True);p.add_argument('--source-identity',type=Path,required=True)
    p.add_argument('--recovery-dir',type=Path)
    p.add_argument('--workers',type=int,default=8);p.add_argument('--wall-seconds',type=int,default=12600)
    args=p.parse_args()
    if not 1<=args.workers<=8:raise ValueError('pool must fit8 CPUs')
    if args.out.exists():raise FileExistsError(args.out)
    args.out.mkdir(parents=True);os.environ['SIM_SOURCE_IDENTITY']=str(args.source_identity.resolve())
    from .provenance import identity
    source=identity(source_identity=str(args.source_identity.resolve()))
    if source['package_commit']!=args.source_commit:raise ValueError('frozen source commit mismatch')
    pack_manifest=json.loads((args.root/'input-pack-manifest.json').read_text())
    pack={x['original_absolute_path']:x for x in pack_manifest['entries']}
    global ROOT,OUT,PACK
    ROOT=args.root;OUT=args.out;PACK=pack
    for x in pack_manifest['entries']:
        data=(ROOT/x['archive_relative_path']).read_bytes()
        if hashlib.sha256(data).hexdigest()!=x['sha256'] or len(data)!=x['bytes']:raise ValueError('packed data mismatch')
    previous_digit_limit=trusted_integer_json()
    invpath=ROOT/'plans/conj14/case3/505-support/input-inventory.json';inventory=json.loads(invpath.read_text())
    if hashlib.sha256(invpath.read_bytes()).hexdigest()!=pack_manifest['inventory_sha256']:raise ValueError('inventory identity mismatch')
    deadline=time.monotonic()+args.wall_seconds;rows=[];tasks=make_tasks(inventory,pack_manifest)
    recovery=None;prior_reused=[];prior_summary=None;prior_manifest=None
    if args.recovery_dir:
        uids,prior_rows,prior_summary,prior_manifest=load_recovery(args.recovery_dir)
        count=prior_manifest.get('recovery_count',48)
        if count not in (3,48) or len(uids)!=count:raise ValueError('recovery must match its exact bounded UID count')
        tasks,prior_reused=select_recovery(tasks,uids,prior_rows);recovery={'uids':uids}
        generation_cpu=0
    else:
        generator=(ROOT/'plans/conj14/case3/505-support/input-generator-3845205a.txt').read_text()
        generation_start=time.process_time();tasks+=population_tasks(inventory,generator)
        generation_cpu=time.process_time()-generation_start
    # Reference and sampling batches finish BEFORE the remaining pool is fed.
    preferred=['500-support/realization/473-I3.json','473-support/step2/I1.json.gz','477-support/R1/final.json',
               '497-support/fixtures/final-deep-S.json.gz','497-support/fixtures/p9-seed-block.json.gz','497-support/fixtures/final-combined.json.gz']
    gate=[]
    for suffix in preferred:
        candidate=next((t for t in tasks if t.get('file','').endswith(suffix) and not t.get('exclude')),None)
        if candidate and candidate not in gate:gate.append(candidate)
    sample=[t for t in tasks if t['cohort']=='486_new_canonical_vector'][:32]
    pending={t['uid']:t for t in tasks};started=time.monotonic();ctx=mp.get_context('fork');stop_reason=None
    with gzip.open(OUT/'rows.jsonl.gz','wt') as stream:
        with ctx.Pool(args.workers,initializer=initialize,initargs=(str(ROOT),str(OUT),PACK),maxtasksperchild=16) as pool:
            def consume(batch):
                active={t['uid'] for t in batch};iterator=pool.imap_unordered(worker,batch,chunksize=1);collected=[]
                while active:
                    if time.monotonic()>deadline or (OUT/'STOP').exists():return collected,'JOB_BUDGET'
                    try:row=iterator.next(timeout=1)
                    except mp.TimeoutError:continue
                    active.remove(row['uid']);pending.pop(row['uid']);rows.append(row);collected.append(row)
                    stream.write(json.dumps(snapshot(row),separators=(',',':'))+'\n');stream.flush()
                    if row['status']=='ERROR_INVARIANT':return collected,'ERROR_INVARIANT'
                return collected,None
            if recovery is None:
                reference,stop_reason=consume(gate)
                checks=[]
                for n,row in enumerate(reference):
                    source_file=row.get('input',{}).get('file','');expected_cut=not any(x in source_file for x in ('final-deep-S','final-combined'))
                    for mode,expected in [('FULL','p9-seed-block' in source_file),('CUT',expected_cut)]:
                        m=row.get('modes',{}).get(mode,{})
                        if m.get('status')=='COMPLETE_EXACT_OWN_WORD_DAG':checks.append(m['every_maximal_branch_wins']==expected)
                i3=next((r for r in reference if r.get('input',{}).get('file','').endswith('500-support/realization/473-I3.json')),None)
                i3_ok=bool(i3) and all((i3.get('modes',{}).get(mode,{}).get('state_count'),i3.get('modes',{}).get(mode,{}).get('edge_count'),i3.get('modes',{}).get(mode,{}).get('every_maximal_branch_wins'))==(4,edges,all_win)
                                       for mode,edges,all_win in [('FULL',5,False),('CUT',6,True)])
                write_json(OUT/'reference-gate.json',{'I3_exact_pass':i3_ok,'all_completed_reference_verdicts_match':all(checks),'rows':[r['uid'] for r in reference],
                    'other_reference_caps_preserved':[r['uid'] for r in reference if any(m.get('status')!='COMPLETE_EXACT_OWN_WORD_DAG' for m in r.get('modes',{}).values())]})
                observed_references=reference_receipt(reference)
                write_json(OUT/'reference-observed.json',observed_references)
                if not i3_ok or not all(checks) or observed_references['missing_or_nonadmitted']:stop_reason=stop_reason or 'REFERENCE_GATE'
                sample_rows=[]
                if stop_reason is None:sample_rows,stop_reason=consume(sample)
                if stop_reason is None:
                    cpu=sum(r.get('CPU_seconds',0) for r in sample_rows);peak=max(r.get('worker_cumulative_peak_RSS_KiB',0) for r in sample_rows)
                    remaining_486=sum(t['cohort']=='486_new_canonical_vector' for t in pending.values())
                    projected=cpu/max(1,len(sample_rows))*remaining_486+40*(len(pending)-remaining_486)
                    common_failure=not any(r.get('admission_status')=='ADMITTED_FULL_ORIGINAL_CALLS' for r in sample_rows)
                    fits=projected/args.workers < max(0,deadline-time.monotonic())*.85 and peak<1900*1024
                    write_json(OUT/'sample32.json',{'rows_reused':True,'CPU_seconds_sum':cpu,'wall_seconds':time.monotonic()-started,
                        'max_worker_cumulative_peak_RSS_KiB':peak,'remaining_descriptors':len(pending),'projected_remaining_worker_CPU':projected,
                        'within_existing_allocation_budget':fits,'common_admission_failure':common_failure,'statuses':dict(Counter(r['status'] for r in sample_rows))})
                    if not fits or common_failure:stop_reason='SAMPLE_BUDGET_OR_SCHEMA_GATE'
            if stop_reason is None:unused,stop_reason=consume(list(pending.values()))
            if stop_reason:pool.terminate()
            for uid,task in sorted(pending.items()):
                row=descriptor_row(task);row['status']='UNKNOWN_UNPROCESSED_'+str(stop_reason)
                rows.append(row);stream.write(json.dumps(row)+'\n')
    current_rows=rows
    if recovery is not None:
        rows=prior_reused+current_rows
        write_rows(OUT/'rows.jsonl.gz',rows)
        observed_references=reference_receipt(rows)
        observed_references.update(I3_inherited_without_rerun=True,prior_source_commit=prior_summary['source_commit'])
        write_json(OUT/'reference-observed.json',observed_references)
        write_json(OUT/'recovery-receipt.json',{'selected_uids':recovery['uids'],'this_run_rows':len(current_rows),
            'prior_rows_reused_unchanged':len(prior_reused),'prior_source_commit':prior_summary['source_commit'],
            'prior_artifacts':prior_manifest,'population_generator_called':False,'prior_caps_rerun':False})
    after=identity(source_identity=str(args.source_identity.resolve()))
    if after['source_sha256']!=source['source_sha256'] or after['runtime_file_sha256']!=source['runtime_file_sha256']:
        raise ValueError('SOURCE_CHANGED_DURING_RUN')
    losses=[{k:r.get(k) for k in ('uid','cohort','geometry','frozen_vector','source_vector_digest','CUT_dead_states')}
            for r in rows if r.get('geometry',{}).get('cross_support') is True and r.get('CUT_dead_states')]
    write_json(OUT/'CUT-loss-witnesses.json.gz',{'history_scope':'canonical first-discovery trace per physical state',
        'C_m_losses':losses,'full_original_vectors_retained_in_cluster_archive':True})
    existence=[]
    for row in rows:
        certificates={}
        for mode in ('FULL','CUT'):
            raw_win=row.get('modes',{}).get(mode,{}).get('WIN_seed')
            reasons=[]
            if row.get('nontrivial_'+mode) is False:reasons.append('saved singleton-blocking observer certifies existence')
            if mode=='CUT' and row.get('orders',{}).get('K-ORDER',{}).get('blocks_H_and_nonseed_nowhere_h') is True:
                reasons.append('saved K-ORDER replay certifies existence')
            if raw_win is False and reasons:raise ValueError('EXACT_DAG_CONTRADICTS_SAVED_WIN_CERTIFICATE')
            if raw_win is not True and reasons:
                certificates[mode]={'blocks_H_exists':True,'raw_DAG_WIN_seed':raw_win,'reasons':reasons,
                    'K_ORDER_witness':row.get('orders',{}).get('K-ORDER',{}).get('order') if mode=='CUT' else None,
                    'raw_ALL_unchanged':row.get('modes',{}).get(mode,{}).get('every_maximal_branch_wins')}
        if certificates:existence.append({'uid':row['uid'],'certificates':certificates})
    write_json(OUT/'existence-certificates.json',{'scope':'saved observer inference only; raw DAG and ALL unchanged','rows':existence})
    unique,aliases=exact_aliases(rows)
    write_json(OUT/'exact-vector-aliases.json',{'groups':aliases,'all_pointer_rows':len(rows),'unique_frozen_vectors_and_unadmitted_rows':len(unique)})
    write_json(OUT/'summary.json',{'source_commit':args.source_commit,'python':platform.python_version(),'RNG':'random.Random/MT19937; exact pinned384 data generator',
        'generator_function_sha256':GEN_SHA,'generation_CPU_seconds':generation_cpu,'requested_rows':len(tasks)+len(prior_reused),'completed_rows':len(tasks)-len(pending)+len(prior_reused),
        'this_run_requested_rows':len(tasks),'this_run_completed_rows':len(tasks)-len(pending),'prior_rows_reused':len(prior_reused),
        'trusted_integer_JSON_previous_digit_limit':previous_digit_limit,'trusted_integer_JSON_current_digit_limit':0,
        'prior_source_commit':prior_summary['source_commit'] if prior_summary else None,
        'unknown_unprocessed':len(pending),'stop_reason':stop_reason,'pointer_groups':aggregate(rows),'unique_vector_groups':aggregate(unique),
        'scope':'Blocking recorded H; high seed is not geometric WIN. All original vectors retained locally.',
        'all_rows_counted':len(rows)==len(tasks)+len(prior_reused),'source_identity':source,'source_after_matches':True})
    return 0


if __name__=='__main__':raise SystemExit(main())
