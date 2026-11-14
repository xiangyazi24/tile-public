"""Literal designed hosts; physical H and globally confined hosts are distinct.

The driver reuses the maintained path census, full-assembly closure and literal
replay. Its report is an observation container, not another RunOutcome schema:
the embedded closure_outcome is the public, source-bound physical claim.
"""
import argparse
import hashlib
import json
from pathlib import Path
import sys

if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from sim.core import replay_literal, validate_word, semantic_hash
from sim.core.adapters import full_table_to_mw17
from sim.mw17 import engine, harness, closure, observe, history, ord2, ssselect, fixtures, producer
from sim.mw17.provenance import publish_result
from sim.results import digest, run_context, snapshot, evidence_errors
import itertools
import time


def zone_first_h(S, *, node_cap=100000, word_cap=10000, seconds=10, resume=None, priority_word=None,zone_binding=None):
    """Disjoint pending DFS prefixes; completing these proves only H_Z coverage.

    Every prefix has its actual original seed parent. Successors use the shared
    physical rule, with original Z retained. No named word is inserted.
    """
    identity=semantic_hash(S.physical_system);priority_word=_word(priority_word or [])
    traversal_hash=digest(priority_word)
    domain_hash=digest({'h':S.h,'zone':zone_binding,'box':S.box})
    if resume is not None:
        if resume.get('system_hash')!=identity:raise ValueError('checkpoint system mismatch')
        if resume.get('domain_sha256')!=domain_hash:raise ValueError('checkpoint zone/h mismatch')
        if resume.get('priority_word_sha256')!=traversal_hash:raise ValueError('checkpoint traversal mismatch')
        pending=[(tuple(r['seed_parent']),_word(r['path'])) for r in resume['pending']]
        H=[dict(seed_parent=tuple(r['seed_parent']),path=_word(r['path'])) for r in resume['H']]
        visited=resume['prefix_count']
    else:
        pending=[(sp,[start]) for sp,start in S.seed_starts()
                 if S.inbox(start[0]) and start[0][1]<=S.h]
        pending.sort(key=lambda r:not(priority_word and r[1]==priority_word[:1]))
        pending.reverse();H=[];visited=0
    started=time.process_time();expanded=0;reason=None
    while pending:
        if expanded>=node_cap:reason='NODE_CAP';break
        if len(H)>=word_cap:reason='WORD_CAP';break
        if time.process_time()-started>=seconds:reason='CPU_CAP';break
        parent,path=pending.pop();expanded+=1;visited+=1
        if path[-1][0][1]==S.h:
            H.append({'seed_parent':parent,'path':path});continue
        used={p for p,t in path}
        children=[(q,t) for q,t in S.successors(path[-1])
                  if q not in used and q not in S.seed and q[1]<=S.h and S.inbox(q)]
        if path==priority_word[:len(path)] and len(path)<len(priority_word):
            children.sort(key=lambda node:node!=priority_word[len(path)])
        pending.extend((parent,path+[child]) for child in reversed(children))
    return {'status':'COMPLETE' if not pending else 'UNKNOWN','complete':not pending,
            'H_scope':'ZONE_RESTRICTED','scope_label':'R1-HZ','system_hash':identity,
            'priority_word_sha256':traversal_hash,'traversal':'native-prefix-first DFS; every other legal child retained',
            'domain_sha256':domain_hash,'zone_binding':zone_binding,
            'H':H,'completed_words':len(H),'prefix_count':visited,'expanded_this_pass':expanded,
            'pending_prefix_count':len(pending),'pending':[{'seed_parent':p,'path':w} for p,w in pending],
            'cap_reason':reason,'caps':{'nodes_this_pass':node_cap,'words_total':word_cap,'CPU_seconds_this_pass':seconds}}


def run_zone_history(case, *, checkpoint=None,node_cap=100000,word_cap=16,seconds=10,max_calls=50,checkpoint_out=None):
    """One frozen H_Z discovery domain; all calls retain original seed/H inputs.

    Discovery order is not a prefix certificate for full ORD2. If capped, the
    subsequent ORD2 is only the order restricted to the frozen discovered D.
    """
    d=_description(case);S=harness.from_json(d)
    census=zone_first_h(S,node_cap=node_cap,word_cap=word_cap,seconds=seconds,resume=checkpoint,
                        priority_word=case['native_word'],zone_binding=d['zone'])
    if checkpoint_out is not None:
        target=Path(checkpoint_out)
        if target.exists():raise ValueError('refusing checkpoint overwrite')
        target.write_text(json.dumps(snapshot(census),sort_keys=True)+'\n')
    raw={'scope_label':'R1-HZ','H_scope':'ZONE_RESTRICTED','complete_actual_H':False,
         'census':census,'frame':observe.frame_checks(d),'calls':[],'excluded':[],
         'history':None,'scope_evaluations':[],'Case3_stages':None,
         'history_order_scope':'ORD2 restricted to frozen discovered D; full-H_Z predecessor completeness only if census complete'}
    if not raw['frame']['holds']:
        raw['first_missing']='FRAME_VALIDATION_FAILURE';return raw
    H=[];budget=0;guard_excluded=[]
    for index,r in enumerate(census['H']):
        length=len(r['path'])
        if len(H)>=4:
            guard_excluded.append({'discovery_index':index,'reason':'DOMAIN_BUDGET','word_tiles':length})
        elif length*(length-1)//2>200000 or budget+length>100000:
            guard_excluded.append({'discovery_index':index,'reason':'EXISTING_OBSERVER_AUTHENTICATION_BUDGET','word_tiles':length})
        else:H.append(r);budget+=length
    paths=[r['path'] for r in H]
    raw['observer_guard_exclusions']=guard_excluded
    raw['domain_sha256']=digest(paths);raw['complete_H_Z']=census['complete']
    raw['call_domain_complete_H_Z']=census['complete'] and not guard_excluded
    if any(native_validation(S,P)['status']!='MATCH' or not P or P[-1][0][1]!=S.h or
           any(p[1]>=S.h for p,t in P[:-1]) or any(not S.inbox(p) for p,t in P) for P in paths):
        raise ValueError('H_Z emitted invalid original')
    items=engine.order_H(S,H);pairs=[engine.rep_pairs(S,P,S.m)[0] for _,P,g in items]
    ctx={'S':S,'m':S.m,'H':H,'Hpaths':paths,'items':items,'pairs':pairs,'cache':{}}
    admitted=[];selected=[None]*len(items);attempts=0;canonical_attempts=0;design_attempts=0;counts={};fallbacks=[]
    for pos,(_,P,g) in enumerate(items):
        chosen=None;unknown=False;leaves=[]
        if g is None:
            raw['excluded'].append({'item_pos':pos,'reason':'NO_VISIBLE_ELL'});continue
        for pi in sorted(range(len(pairs[pos])),key=lambda q:(pairs[pos][q]['j'],pairs[pos][q]['i'])):
            if canonical_attempts>=max_calls:unknown=True;break
            attempts+=1;canonical_attempts+=1
            try:
                c=history._cert(ctx,pos,pi);leaf=c.get('leaf','UNSUPPLIED');counts[leaf]=counts.get(leaf,0)+1;leaves.append(leaf)
                bounded=classify_call(c) in ('CAPPED_UNKNOWN','UNKNOWN_CONSTRUCTION')
                good=ord2.good(c) and not bounded
                raw['calls'].append({'item_pos':pos,'pair_index':pi,'pair':pairs[pos][pi],
                                     'leaf':leaf,'good':good,'certificate':c,'original_seed':observe._tiles(S.seed)})
                if bounded:unknown=True;break
                if good:chosen=pi;break
            except (ValueError,RuntimeError,KeyError,TypeError,AssertionError,IndexError) as err:
                raw['calls'].append({'item_pos':pos,'pair_index':pi,'error':repr(err)});unknown=True;break
        if chosen is None and unknown and design_attempts<1 and P==_word(case['native_word']) and case.get('designated_pair'):
            pair=case['designated_pair']
            pi=next((q for q,r in enumerate(pairs[pos]) if r['i']==pair['i'] and r['j']==pair['j']),None)
            if pi is not None:
                try:
                    attempts+=1;design_attempts+=1;c=history._cert(ctx,pos,pi);leaf=c.get('leaf','UNSUPPLIED')
                    counts[leaf]=counts.get(leaf,0)+1
                    raw['calls'].append({'item_pos':pos,'pair_index':pi,'pair':pairs[pos][pi],
                        'leaf':leaf,'good':ord2.good(c),'certificate':c,'policy':'HOST_DESIGN_PAIR_VALIDATED',
                        'original_seed':observe._tiles(S.seed)})
                    if ord2.good(c) and classify_call(c) not in ('CAPPED_UNKNOWN','UNKNOWN_CONSTRUCTION'):
                        chosen=pi;fallbacks.append({'item_pos':pos,'pair_index':pi,'policy':'HOST_DESIGN_PAIR_VALIDATED','canonical_selection':'UNKNOWN'})
                except (ValueError,RuntimeError,KeyError,TypeError,AssertionError,IndexError) as err:
                    raw['calls'].append({'item_pos':pos,'pair_index':pi,'policy':'HOST_DESIGN_PAIR_VALIDATED','error':repr(err)})
        if chosen is None:
            raw['excluded'].append({'item_pos':pos,'reason':'SELECTION_UNKNOWN' if unknown else
                'NO_REP' if not pairs[pos] else 'NO_GOOD_CALL','attempted_leaves':leaves,
                'escape_only':not unknown and bool(leaves) and all(str(leaf).startswith('ESCAPE') for leaf in leaves)})
        else:admitted.append(pos);selected[pos]=chosen
    raw.update(leaf_counts=counts,calls_attempted=attempts,admitted_item_positions=admitted,
               canonical_calls_attempted=canonical_attempts,design_calls_attempted=design_attempts,
               selection_rule='FIRST-COMPLETE least(j,i); stop at first good; earlier cap/error prevents selection',
               untested_later_pairs='not needed for least-good choice; no all-pair leaf count claimed',
               design_pair_fallbacks=fallbacks,selection_vector=selected)
    return _zone_stage_report(raw,S,d,ctx,items,paths,selected,admitted,census,'ZONE_RESTRICTED','H_Z-DFS')

def _zone_stage_report(raw,S,d,ctx,items,paths,selected,admitted,census,h_scope,generator,catalog_pair_cap=100000,pair_comparison_cap=200000,selected_call_bounds=None):
    """ORD2 over the admitted words plus Gates 0-8 on every stage (shared by H_Z and finite-D runs)."""
    if not items:
        raw.update(first_missing='NO_H_Z_WORDS' if census['complete'] else 'H_Z_ENUMERATION_CAPPED',Case3_stages=0 if census['complete'] else None)
        return raw
    coverage={'H':{'status':'MATCH','complete':False,'scope':h_scope,
                   'complete_H_Z':census['complete'],'source_identity':digest(paths)}}
    result=observe.observe_history(ctx,selected,coverage=coverage,schedule_positions=admitted,
        catalog_pair_cap=catalog_pair_cap,pair_comparison_cap=pair_comparison_cap,
        selected_call_bounds=selected_call_bounds,
        hybrid_scope={'H_scope':h_scope,'INV_scope':'H_dom_ONLY','EC_scope':'H_dom_ONLY'},internal_computation=True)
    deletion=_history_seed_hits(S,ctx,result)
    comparisons=_scope_history(S,d,ctx,selected,result,h_scope,coverage,[],deletion)
    allstages=[]
    for stage in result['stages']:
        P=items[stage['item_pos']][1]
        finite={'P':P,'H_domain':paths,'alpha':dict(_word(stage['alpha_before'])) if 'alpha_before' in stage else None,
                'alpha_after':dict(_word(stage['alpha_after'])) if 'alpha_after' in stage else None,
                'current_stage':stage['stage'],'history':result}
        if stage['action']=='REPLAY':
            cert=ctx['cache'][stage['item_pos'],selected[stage['item_pos']]]
            finite.update(current_E=cert['E'],current_F=_word(stage['retained_word']),
                selected_calls={'current':{'cert':cert,'call_binding':stage['call_binding'],'original':P}},
                source_words={'P':P,'current_E':cert['E']},
                previous_paths=[items[p][1] for p in stage['actual_predecessors']])
        scope={'mode':'RELAXED','generator':generator,'run_id':S.name,'stage_id':stage['stage'],
               'H_scope':h_scope,'INV_scope':'H_dom_ONLY','EC_scope':'H_dom_ONLY',
               'all_production_confinement':'UNKNOWN','coverage':coverage}
        allstages.append({'stage':stage['stage'],'action':stage['action'],
                         'gates':observe.evaluate_stage_scope(S,finite,description=d,scope=scope,internal_computation=True),
                         'literal_case3_observations':[r for r in result.get('case3_observations',[]) if r['stage']==stage['stage']]})
    raw.update(history=result,after_own_replay_deletions=deletion,scope_evaluations=allstages,
               Case3_comparisons=comparisons,Case3_stages=len(result.get('case3_observations',[])),
               stages_executed=len(result['stages']),stage_Z_checks=_inside_history(S,result),
               first_missing=None if census['complete'] else 'FULL_H_Z_PREDECESSORS_UNKNOWN')
    return raw

def classify_call(c):
    """Leaf class of one Lemma 5.10 certificate: escape leaves vs enclosing branches."""
    leaf=c.get('leaf','UNSUPPLIED');reason=c.get('reason','')
    if leaf=='UNKNOWN':
        return 'CAPPED_UNKNOWN' if c.get('cap')=='box_periods' else 'UNKNOWN_CONSTRUCTION'
    if leaf=='ESCAPE':
        if 'period bound' in reason:return 'CAPPED_UNKNOWN'
        for tag,name in (('P1:','ESCAPE_P1'),('P2:','ESCAPE_P2'),('P6:','ESCAPE_P7_COMPLETE'),('P9:','ESCAPE_P9_COMPLETE')):
            if reason.startswith(tag):return name
        return 'ESCAPE_OTHER'
    return 'ENCLOSING_'+leaf+('_GOOD' if ord2.good(c) else '_NOT_GOOD')


def select_first_complete(S,paths,P,g,pairs,*,bounds=(60,600,6000,60000),deadline=None):
    """FIRST-COMPLETE over ALL pairs in increasing (j,i), no attempt cap.

    A numeric period-bound stop is retried with larger bounds, only for that call.
    Returns (chosen index or None, chosen cert, summary).  status UNKNOWN when a
    bound stays capped, an engine error occurs or the CPU deadline passes.
    """
    order=sorted(range(len(pairs)),key=lambda q:(pairs[q]['j'],pairs[q]['i']))
    counts={};raised=[];chosen=None;cert=None;status='COMPLETE_PAIR_COVERAGE';examined=0;errors=[];used_at_choice=None
    for pi in order:
        if deadline is not None and time.process_time()>deadline:
            status='UNKNOWN_CPU_DEADLINE';break
        examined+=1
        try:
            used=bounds[0];c=engine.lemma_510(S,paths,P,pairs[pi],g,box_periods=used)
            for b in bounds[1:]:
                if classify_call(c)!='CAPPED_UNKNOWN':break
                used=b;c=engine.lemma_510(S,paths,P,pairs[pi],g,box_periods=b)
        except (ValueError,RuntimeError,KeyError,TypeError,AssertionError,IndexError) as err:
            errors.append({'pair_index':pi,'error':repr(err)});status='UNKNOWN_ENGINE_ERROR';break
        kind=classify_call(c);counts[kind]=counts.get(kind,0)+1
        if used!=bounds[0]:raised.append({'pair_index':pi,'pair':pairs[pi],'bound_used':used,'final_class':kind})
        if kind=='CAPPED_UNKNOWN':status='UNKNOWN_CAPPED_BOUND';break
        if kind=='UNKNOWN_CONSTRUCTION':status='UNKNOWN_CONSTRUCTION';break
        if ord2.good(c):
            chosen=pi;cert=c;used_at_choice=used;status='FIRST_GOOD_PREFIX_COMPLETE';break
    return chosen,cert,{'selected_bound':used_at_choice,'status':status,'pairs_total':len(pairs),'pairs_examined':examined,'class_counts':counts,
        'bound_raised_calls':raised,'bound_raised_count':len(raised),'errors':errors,'selected_pair_index':chosen,
        'selected_pair':pairs[chosen] if chosen is not None else None,
        'selected_class':classify_call(cert) if cert is not None else None}


def run_finite_d(case,*,node_cap=100000,word_cap=16,seconds=10,cpu_budget=540,bounds=(60,600,6000,60000),
                 word_range=None,prior=(),supplied_words=None,discover=True):
    """Finite-domain RELAXED history on D := the completed first-height words found by zone_first_h.

    H_scope=DISCOVERED_SUBSET.  D is regenerated deterministically; it is not a
    prefix certificate for full H_Z.  Every word gets the actual Lemma 5.10 call
    with the original seed under FIRST-COMPLETE with complete pair coverage;
    escape-only words are excluded and counted.  word_range=(lo,hi) classifies only
    those ORD2 item positions (partial pass, no stages); prior are earlier partial
    results (same D hash) whose word summaries are reused, so a long classification
    can be split over several runs within the CPU limit.
    """
    started=time.process_time();deadline=started+cpu_budget
    d=_description(case);S=harness.from_json(d)
    if discover:
        census=zone_first_h(S,node_cap=node_cap,word_cap=word_cap,seconds=seconds,
                            priority_word=case['native_word'],zone_binding=d['zone'])
    else:
        census={'H':[],'completed_words':0,'prefix_count':0,'pending_prefix_count':None,'complete':False,
                'cap_reason':'DISCOVERY_NOT_RUN_SUPPLIED_WORDS_ONLY','pending':[],
                'traversal':'NOT_RUN_SUPPLIED_WORDS_ONLY'}
    provenance=[]
    if supplied_words:
        have=[r['path'] for r in census['H']]
        for label,w in supplied_words.items():
            w=_word(w)
            if w in have:provenance.append({'label':label,'status':'DISCOVERED','discovery_index':have.index(w)});continue
            sp=next((sp for sp,start in S.seed_starts() if start==w[0]),None)
            if sp is None:raise ValueError('supplied word does not start at a seed successor')
            census['H'].append({'seed_parent':sp,'path':w});have.append(w)
            provenance.append({'label':label,'status':'SUPPLIED','discovery_index':len(have)-1})
    paths=[r['path'] for r in census['H']];D_hash=digest(paths)
    system_hash=semantic_hash(S.physical_system)
    call_context_hash=digest({'system':system_hash,'types':S.types,'rank':S.rank,'h':S.h,'ell2':S.ell2,
                              'm':S.m,'zone':d['zone'],'box':S.box})
    raw={'scope_label':'R1-FINITE-D','H_scope':'DISCOVERED_SUBSET','system_hash':system_hash,
         'call_context_sha256':call_context_hash,
         'complete_actual_H':False,'complete_H_Z':census['complete'],
         'D':{'size':len(paths),'sha256':D_hash,'prefix_count':census['prefix_count'],
              'pending_prefix_count':census['pending_prefix_count'],'cap_reason':census['cap_reason'],
              'settings':{'node_cap':node_cap,'word_cap':word_cap,'seconds':seconds,'traversal':census['traversal']}},
         'D_provenance':provenance,'frame':observe.frame_checks(d),'words':[],'excluded':[],'scope_evaluations':[],'Case3_stages':None,
         'history_order_scope':'ORD2 restricted to D; not a prefix certificate for full H_Z order'}
    if not raw['frame']['holds']:
        raw['first_missing']='FRAME_VALIDATION_FAILURE';return raw
    if any(native_validation(S,P)['status']!='MATCH' or not P or P[-1][0][1]!=S.h or
           any(p[1]>=S.h for p,t in P[:-1]) or any(not S.inbox(p) for p,t in P) for P in paths):
        raise ValueError('finite D contains invalid original')
    H=census['H'];items=engine.order_H(S,H);pairs=[engine.rep_pairs(S,P,S.m)[0] for _,P,g in items]
    ctx={'S':S,'m':S.m,'H':H,'Hpaths':paths,'items':items,'pairs':pairs,'cache':{}}
    admitted=[];selected=[None]*len(items);totals={};known={}
    for part in prior:
        if not part.get('system_hash'):raise ValueError('prior pass missing semantic system identity')
        if part['system_hash']!=system_hash:raise ValueError('prior pass is for a different semantic system')
        if not part.get('call_context_sha256'):raise ValueError('prior pass missing call-context identity')
        if part['call_context_sha256']!=call_context_hash:raise ValueError('prior pass is for a different call context')
        if part.get('D',{}).get('sha256')!=D_hash:raise ValueError('prior pass is for a different D')
        for w in part['words']:
            if w['disposition']!='NOT_RUN_THIS_PASS':known[w['item_pos']]=w
    for pos,(orig,P,g) in enumerate(items):
        if pos in known:
            summary=dict(known[pos]);chosen=summary['selected_pair_index'];cert=None
            if summary['word_tiles']!=len(P) or summary['discovery_index']!=orig:raise ValueError('prior word mismatch')
            if chosen is not None:
                cert=engine.lemma_510(S,paths,P,pairs[pos][chosen],g,box_periods=summary['selected_bound'])
                if classify_call(cert)!='ENCLOSING_'+summary['selected_class'].split('_')[1]+'_GOOD':raise ValueError('prior selection not reproduced')
        elif word_range is not None and not word_range[0]<=pos<word_range[1]:
            raw['words'].append({'item_pos':pos,'discovery_index':orig,'word_tiles':len(P),'disposition':'NOT_RUN_THIS_PASS',
                'class_counts':{},'bound_raised_calls':[],'pairs_examined':0,'selected_pair_index':None,'selected_class':None})
            continue
        else:
            chosen,cert,summary=select_first_complete(S,paths,P,g,pairs[pos],bounds=bounds,deadline=deadline)
        summary.update(item_pos=pos,discovery_index=orig,word_tiles=len(P))
        for k,v in summary['class_counts'].items():totals[k]=totals.get(k,0)+v
        if chosen is None:
            escape_only=summary['status']=='COMPLETE_PAIR_COVERAGE' and bool(pairs[pos]) and \
                all(k.startswith('ESCAPE') for k in summary['class_counts'])
            summary['disposition']='EXCLUDED_ESCAPE_ONLY' if escape_only else 'EXCLUDED_'+summary['status'] if \
                summary['status']!='COMPLETE_PAIR_COVERAGE' else 'EXCLUDED_NO_GOOD_CALL'
            raw['excluded'].append({'item_pos':pos,'discovery_index':orig,'reason':summary['disposition']})
        else:
            summary['disposition']='ADMITTED';admitted.append(pos);selected[pos]=chosen
            ctx['cache'][pos,chosen]=cert
        raw['words'].append(summary)
    raw.update(call_class_totals=totals,admitted_item_positions=admitted,selection_vector=selected,
        words_admitted=len(admitted),words_escape_only=sum(r['disposition']=='EXCLUDED_ESCAPE_ONLY' for r in raw['words']),
        words_unknown=sum(r['disposition'].startswith('EXCLUDED_UNKNOWN') for r in raw['words']),
        calls_total=sum(r['pairs_examined'] for r in raw['words']),
        bound_raised_total=sum(r.get('bound_raised_count',len(r['bound_raised_calls'])) for r in raw['words']),
        bounds_schedule=list(bounds),cpu_seconds=round(time.process_time()-started,3),
        selection_rule='FIRST-COMPLETE least (j,i) over all pairs; stop at first good; period-bound stops retried at larger bounds')
    if word_range is not None:
        raw.update(first_missing='PARTIAL_PASS_NO_STAGES',partial_word_range=list(word_range),Case3_stages=None);return raw
    if not admitted:
        raw.update(first_missing='NO_ADMITTED_WORDS',Case3_stages=0,stages_executed=0);return raw
    out=_zone_stage_report(raw,S,d,ctx,items,paths,selected,admitted,census,'DISCOVERED_SUBSET','finite-D-ORD2',
                            catalog_pair_cap=1000000,pair_comparison_cap=2000000,
                            selected_call_bounds=[next((w['selected_bound'] for w in raw['words'] if w['item_pos']==pos and w.get('selected_pair_index') is not None),60)
                                                  for pos in range(len(items))])
    out['first_missing']='D_IS_DISCOVERED_SUBSET_ONLY' if not census['complete'] else None
    out['Case3_stage_summary']=[_case3_summary(o,out,n) for n,o in enumerate(out['history'].get('case3_observations',[]))]
    out['cpu_seconds']=round(time.process_time()-started,3)
    return out


def compact_result(x,limit=40,text=2000):
    """Receipt compaction: lists longer than limit keep the first limit items plus a count marker; long text is cut.

    Lossy by design and recorded in the receipt (`compaction`); the run is re-executable from the fixture.
    """
    if isinstance(x,dict):return {k:compact_result(v,limit,text) for k,v in x.items()}
    if isinstance(x,(list,tuple)):
        items=[compact_result(v,limit,text) for v in x[:limit]]
        return items+([{'_truncated_items':len(x)-limit}] if len(x)>limit else [])
    if isinstance(x,str) and len(x)>text:return x[:text]+'...[cut]'
    return x


def _case3_summary(obs,out,index=0):
    """Compact per-stage Case 3 row: literal G-b, post-cutoff conflict, scope level, deletion field, hybrid record.

    The full Gates 0-8 evaluation of a Case 3 stage is Case3_comparisons[index] (same order as case3_observations).
    """
    comps=out.get('Case3_comparisons') or []
    ev=comps[index] if index<len(comps) else {}
    gb=obs.get('literal_G_b') or {}
    hyb=obs.get('hybrid_owner') or {}
    return {'stage':obs['stage'],'item_pos':obs.get('item_pos'),'activation':obs.get('activation'),
            'gate_status':[g['status'] for g in ev.get('gates',[])],
            'G_b':{'gb_postcut':gb.get('gb_postcut'),'gb_printed':gb.get('gb_printed'),'cutoff_c':gb.get('cutoff_c'),
                   'b_min':gb.get('b_min'),'reduction_matches':gb.get('reduction_matches'),
                   'first_conflict':gb.get('first_conflict') and {k:gb['first_conflict'].get(k) for k in
                       ('a','b','position','current_type','old_type','alpha_type','delta_cut')}},
            'scope_level':ev.get('scope_level'),'labels':ev.get('labels'),'primary_disposition':ev.get('primary_disposition'),
            'eastward_seed_hit_deletions':ev.get('eastward_seed_hit_deletions'),
            'eastward_seed_hit_coverage':ev.get('eastward_seed_hit_coverage'),
            'hybrid_owner_status':hyb.get('status'),'owner_class':(hyb.get('stop') or {}).get('owner_class'),
            'scfpe1_local':(hyb.get('candidate_branch') or {}).get('scfpe1_local'),
            'scfpe2_local':(hyb.get('kernel_branch') or {}).get('scfpe2_local')}


ROOT=Path(__file__).resolve().parents[2]
HOST_SOURCES=('sim/mw17/hosts.py','sim/mw17/engine.py','sim/tests/test_hosts.py',
              'sim/tests/test_mw17_parity.py','sim/mw17/closure.py',
              'sim/mw17/observe.py','sim/tests/test_observe_scope.py')


def vertical_column(m=2):
    """H0: unique positive vertical path; uniqueness does not imply Z confinement."""
    h=10*m
    types={f'T{i:02d}':[f'up-{i}' if i<h else None,None,
                        f'up-{i-1}' if i else None,None] for i in range(h+1)}
    K=len({tuple(row) for row in types.values()});frame=harness.plan_values(K,m)
    return {'id':'H0','table_NESW':types,'seed':[[0,0,'T00']], 'K':K,'m':m,
            'N':frame['N'],'h':frame['h'],'ell2':frame['ell2'],
            'native_seed_parent':[0,0,'T00'],
            'native_word':[[0,i,f'T{i:02d}'] for i in range(1,h+1)],
            'source_scope':'Explicit private column, a physical nonempty-H control; Z confinement is not assumed.'}


def _description(case):
    d=full_table_to_mw17(case)
    if 'ell_twice' in case:
        d['ell2']=case['ell_twice']
    if 'K' in case and case['K']!=harness.final_type_count(d):
        raise ValueError('declared K differs from distinct full-row inventory')
    return d


def _word(triples):
    """Explicit fixture triples or maintained engine coordinate/type pairs."""
    out=[]
    for row in triples:
        if len(row)==3:out.append((tuple(row[:2]),row[2]))
        elif len(row)==2 and isinstance(row[0],(list,tuple)) and len(row[0])==2:
            out.append((tuple(row[0]),row[1]))
        else:raise ValueError('word entry must be [x,y,type] or [[x,y],type]')
    return out


def path_census(S, cap, *, stop_on_zone_exit):
    scope='legacy zone-stopped first-h prefixes' if stop_on_zone_exit else 'whole physical first-h simple paths, original zone retained'
    try:
        H,escapes,dead,prefixes,positions=S.census(cap=cap,stop_on_zone_exit=stop_on_zone_exit)
    except RuntimeError as err:
        if str(err)!='census cap exceeded' and not isinstance(err,RecursionError):
            raise
        return {'status':'UNKNOWN','complete':False,'scope':scope,'cap':cap,
                'reason':str(err),'H_count':None,'H':None,
                'prefix_count':None,'escape_count':None,'dead_count':None}
    except MemoryError as err:
        return {'status':'UNKNOWN','complete':False,'scope':scope,'cap':cap,
                'reason':type(err).__name__,'H_count':None,'H':None,
                'prefix_count':None,'escape_count':None,'dead_count':None}
    return {'status':'COMPLETE','complete':True,'scope':scope,'cap':cap,
            'H_count':len(H),'H':H,'prefix_count':prefixes,'escape_count':len(escapes),
            'first_outside_prefixes':escapes,'dead_count':len(dead),
            'positions_count':len(positions)}


def native_validation(S, word):
    """A literal path check, including short words that do not reach h."""
    checks={'nonempty':bool(word),'simple':len({p for p,t in word})==len(word),
            'seed_clear':all(p not in S.seed for p,t in word)}
    if len(word)>20000:
        return {'status':'UNKNOWN','reason':'native word limit 20000','checks':checks}
    parents=[(p,t) for p,t in S.seed.items() if word and S.bonds((p,t),word[0])]
    checks['positive_seed_parent']=bool(parents)
    checks['positive_adjacent_chain']=all(S.bonds(a,b) for a,b in zip(word,word[1:]))
    if not all(checks.values()):
        return {'status':'UNSUPPLIED','reason':'not a positive simple seed-clear path','checks':checks}
    try:
        validate_word(S.physical_system,parents[0],word)
    except (ValueError,KeyError,TypeError) as err:
        return {'status':'UNSUPPLIED','reason':'core path validation: '+str(err),'checks':checks}
    return {'status':'MATCH','checks':checks,'seed_parent':parents[0]}


def _literal(S, triples, *, require_path=True):
    word=_word(triples)
    validation=native_validation(S,word) if require_path else {'status':'NOT_APPLICABLE','scope':'terminal copied contact deliberately may repeat a position'}
    if require_path and validation['status']!='MATCH':
        return {'literal_status':'INVALID_PATH','path_validation':validation,'word':word,
                'new_placements':None,'first_outside_on_word':None,
                'first_h_membership':{'status':'UNSUPPLIED'}}
    r=replay_literal(S.physical_system,word)
    outside=next(({'index':i,'position':list(p),'type':t} for i,(p,t) in enumerate(r['retained_word']) if not S.inbox(p)),None)
    path_check=observe._first_h_membership(S,word)
    return {'literal_status':'MATCH' if r['stop'] is None else 'STOPPED',
            'new_placements':sum(e['action']=='GROW' for e in r['events']),
            'retained_count':len(r['retained_word']),'stop':r['stop'],
            'first_outside_on_word':outside,'first_h_membership':path_check,
            'path_validation':validation,
            'word':word,'initial_validation':r['initial_validation'],
            'scope':'The stated full-seed word only; first outside is not asserted globally shortest.'}


def copied_period(S, triples, pair, actual_pairs, *, max_word_tiles=20000):
    """Bounded literal proposal, never a Lemma 5.10 call on H=[native]."""
    result={'status':'UNSUPPLIED','scope':'designated native-prefix/period diagnostic only; no raw-call or Case3 admission',
            'terminal_call_leaf':'UNSUPPLIED',
            'max_word_tiles':max_word_tiles,'actual_REP_member':False}
    if not isinstance(pair,dict):
        return dict(result,reason='no designated pair')
    P=_word(triples)
    if len(P)>max_word_tiles:
        return dict(result,status='UNKNOWN',reason='native word limit')
    native=native_validation(S,P)
    if native['status']!='MATCH':
        return dict(result,reason='native path validation failed',native_validation=native)
    i,j=pair.get('i'),pair.get('j')
    if not isinstance(i,int) or not isinstance(j,int) or not 0<=i<j<len(P):
        return dict(result,reason='designated pair indices malformed')
    delta=engine.sub(P[j][0],P[i][0])
    if tuple(pair.get('delta',delta))!=delta:
        return dict(result,reason='designated displacement differs from literal coordinates')
    result['actual_REP_member']=any(p['i']==i and p['j']==j and tuple(p['delta'])==delta for p in actual_pairs)
    prefix=P[:j+1]
    if len({p for p,t in prefix})!=len(prefix) or any(p in S.seed for p,t in prefix):
        return dict(result,reason='native prefix not simple and seed clear')
    parents=[(p,t) for p,t in S.seed.items() if S.bonds((p,t),prefix[0])]
    if not parents:
        return dict(result,reason='native prefix has no positive full-seed parent')
    try:
        validate_word(S.physical_system,parents[0],prefix)
    except (ValueError,KeyError,TypeError) as err:
        return dict(result,reason='native prefix core validation: '+str(err))
    result['native_prefix_validation']={'status':'MATCH','simple':True,'seed_clear':True,
                                        'positive':True,'seed_parent':parents[0]}
    occupied=dict(S.seed);occupied.update(prefix);word=list(prefix);period=P[i+1:j+1]
    contact=None;count=0
    while len(word)<max_word_tiles:
        phase=count%len(period);rnd=count//len(period)+1
        p,t=period[phase];node=((p[0]+rnd*delta[0],p[1]+rnd*delta[1]),t)
        if not S.bonds(word[-1],node):
            return dict(result,status='NO_POSITIVE_SEAM',reason='copied proposal lacks its consecutive positive bond',proposal=node)
        previous=word[-1];word.append(node);count+=1
        if node[0] in occupied:
            owner=occupied[node[0]];next_phase=count%len(period);next_round=count//len(period)+1
            q,u=period[next_phase];next_node=((q[0]+next_round*delta[0],q[1]+next_round*delta[1]),u)
            contact={'index':len(word)-1,'position':list(node[0]),'owner_type':owner,'requested_type':t,
                     'owner_full_row':[S.port(owner,d) for d in 'NESW'],
                     'requested_full_row':[S.port(t,d) for d in 'NESW'],
                     'incoming_request_bond':S.bonds(previous,node),
                     'incoming_owner_bond':S.bonds(previous,(node[0],owner)),
                     'owner_exit_bond':S.bonds((node[0],owner),next_node),
                     'requested_exit_bond':S.bonds(node,next_node),'next_proposal':next_node}
            break
        occupied[node[0]]=t
    replay=_literal(S,[[p[0],p[1],t] for p,t in word],require_path=False)
    Q=word[:-1] if contact else word
    successors=[]
    for q,t in S.successors(Q[-1]):
        roles=[]
        if q in S.seed:roles.append('seed')
        if q in dict(prefix):roles.append('required_source_prefix')
        if q in occupied and not roles:roles.append('earlier_copy')
        successors.append({'position':list(q),'requested_type':t,'roles':roles or ['free'],
                           'owner_type':occupied.get(q)})
    return dict(result,status='CONTACT_MEASURED' if contact else 'UNKNOWN',
                reason=None if contact else 'copied word limit, not an escape conclusion',
                formal_contact=contact,literal_replay=replay,
                retained_Q=Q,Q_last_below_h=Q[-1][0][1]!=S.h,
                positive_successors_of_Q_last=successors,
                all_receiver_positions_already_occupied=all(tuple(s['position']) in occupied for s in successors),
                successor_scope='finite simple-path extension observation only; no EC/candidate-family/call assertion',
                wrong_owner_verified=bool(contact and replay['stop'] and replay['stop']['action']=='WRONG_OWNER'
                    and tuple(replay['stop']['position'])==tuple(contact['position'])))


def escape_expression(S, word, expression, *, max_word_tiles=20000):
    """Test one source-bound expression only, extracting a simple path prefix."""
    if len(word)>max_word_tiles:
        return {'status':'UNKNOWN','expression':expression,'reason':'expression word limit'}
    used=set(S.seed);prefix=[];failure=None
    for index,node in enumerate(word):
        if node[0] in used:
            failure={'index':index,'position':list(node[0]),'reason':'seed or earlier path position'};break
        if prefix and not S.bonds(prefix[-1],node):
            failure={'index':index,'reason':'no positive consecutive seam'};break
        prefix.append(node);used.add(node[0])
        if not S.inbox(node[0]):
            checked=_literal(S,[[p[0],p[1],t] for p,t in prefix])
            if checked['literal_status']=='MATCH' and checked['path_validation']['status']=='MATCH':
                return {'status':'ESCAPE_WITNESS','expression':expression,'literal':checked,
                        'scope':'this simple positive full-seed source expression; not SCFPE admission'}
            return {'status':'UNSUPPLIED','expression':expression,'literal':checked}
    return {'status':'NONE_IN_TESTED_EXPRESSION','expression':expression,'checked_prefix_length':len(prefix),
            'first_nonpath_contact':failure,'scope':'No universal escape absence inferred.'}


def _stop_ledger(S,A,word,node,source_end,translation,phase,syntactic=None):
    if not word or node is None:
        return {'phase':phase,'status':'UNSUPPLIED'}
    word=[(tuple(p),t) for p,t in word];node=(tuple(node[0]),node[1])
    valid=native_validation(S,word)
    if valid['status']!='MATCH':
        return {'phase':phase,'status':'UNSUPPLIED','prefix_validation':valid}
    base=dict(S.seed);base.update(word);owner=base.get(node[0]);roles=[]
    source_indices=[n for n,(p,t) in enumerate(A[:source_end+1]) if p==node[0] and owner is not None and observe._type_equal(S,t,owner)]
    if node[0] in S.seed:roles.append('seed')
    if source_indices:roles.append('required_source_prefix')
    if owner is not None and not roles:roles.append('other_replay_copy')
    replay=replay_literal(S.physical_system,word+[node])
    return {'phase':phase,'status':'MEASURED','syntactic_stop':syntactic,
            'path_position_stop':owner is not None,'physical_wrong_owner':bool(replay['stop'] and replay['stop']['action']=='WRONG_OWNER'),
            'physical_action_at_request':replay['events'][-1]['action'] if replay['events'] else None,
            'owner_position':list(node[0]),'owner_type':owner,
            'owner_full_row':[S.port(owner,d) for d in 'NESW'] if owner is not None else None,
            'requested_type':node[1],'request_full_row':[S.types[node[1]][d] for d in 'NESW'],
            'owner_status':'KNOWN' if owner is not None else 'NOT_OCCUPIED',
            'owner_roles':roles,'required_source_indices':source_indices,'required_source_end':source_end,
            'request_owner_fulltype_agreement':observe._type_equal(S,owner,node[1]) if owner is not None else None,
            'incoming_request_bond':S.bonds(word[-1],node),
            'incoming_owner_bond':S.bonds(word[-1],(node[0],owner)) if owner is not None else None,
            'translation':translation,'translation_x_sign':(translation[0]>0)-(translation[0]<0),
            'prefix_validation':valid,'physical_stop':replay['stop']}


def call_ledger(S,A,cert,*,source_binding=None):
    """Actual original-call ledger; caller must supply its completed-domain binding."""
    binding=source_binding or {}
    result={'status':'UNSUPPLIED','source_binding':binding,'terminal_leaf':'UNSUPPLIED',
            'scope':'Original raw-call stops and a finite source-expression family; not a general escape theorem.'}
    if (binding.get('kind')!='ACTUAL_ORIGINAL_CALL' or binding.get('complete_H') is not True
            or binding.get('original_sha256')!=digest(A) or not binding.get('Hpaths_order_sha256')
            or binding.get('full_seed_sha256')!=digest(S.seed)):
        return result
    pair={'i':cert['i'],'j':cert['j'],'delta':tuple(cert['delta'])}
    actual,_=engine.rep_pairs(S,A,S.m)
    if not any(p['i']==pair['i'] and p['j']==pair['j'] and tuple(p['delta'])==pair['delta'] for p in actual):
        return dict(result,reason='not an actual REP pair')
    i,j=pair['i'],pair['j'];delta=pair['delta'];leaf=cert.get('leaf');guard='period bound' in cert.get('reason','')
    result.update(status='CAPPED' if guard else 'MEASURED',terminal_leaf=leaf,
                  return_class='CAPPED_NUMERIC_PERIOD_GUARD' if guard else leaf,
                  delta=delta,VP_sign='VP+' if delta[0]>0 else 'VP-' if delta[0]<0 else 'VP0',
                  P4_empty=cert.get('Rplus_size')==0 if 'Rplus_size' in cert else None,
                  P8a_empty=cert.get('Splus_size')==0 if 'Splus_size' in cert else None,
                  SEED_W_direction_covered=(leaf=='P4' and delta[0]<0 or leaf=='P8a' and delta[0]>0 or leaf=='P9' and delta[0]<0),
                  intermediate_stops=[])
    if 'Q' in cert:
        result['P3']={'Q':cert['Q'],'z_Q':cert.get('z_Q')}
        result['intermediate_stops'].append(_stop_ledger(S,A,cert['Q'],cert.get('z_Q'),j,delta,'P3'))
    if 'W_stop' in cert:
        result['P7']={'W':cert.get('W'),'w':cert.get('w'),'W_stop':cert.get('W_stop')}
    if 'W' in cert:
        result['intermediate_stops'].append(_stop_ledger(S,A,cert['W'],cert.get('w'),i,tuple(-x for x in delta),'P7',cert.get('W_stop')))
    if 'E_stop' in cert:
        result['P9']={'E':cert.get('E'),'z':cert.get('z'),'E_stop':cert['E_stop']}
    if 'E_stop' in cert and 'E' in cert:
        result['intermediate_stops'].append(_stop_ledger(S,A,cert['E'],cert.get('z'),j,delta,'P9',cert['E_stop']))
    expressions=[('original A',A)]
    pump_incomplete=False
    if 'at' in cert and not guard:
        pumped=[]
        for n in range(20000):
            node=engine.pump_word(A,i,j,n);pumped.append(node)
            if node==cert['at']:
                expressions.append(('initial pump through actual call at',pumped));break
        else:pump_incomplete=True
    for key in ('Q','W','E'):
        if key in cert:expressions.append((key+' from actual call',cert[key]))
    for key,stopkey in (('Q','z_Q'),('W','w'),('E','z')):
        if key in cert and stopkey in cert:
            expressions.append((key+' plus actual requested stop',cert[key]+[cert[stopkey]]))
    if 'A_R' in cert:
        expressions.append(('A[:i+1] + (A_R[j+1:] - delta)',A[:i+1]+[(engine.sub(p,delta),t) for p,t in cert['A_R'][j+1:]]))
    if 'A_S' in cert:
        expressions.append(('A[:j+1] + (A_S[i+1:] + delta)',A[:j+1]+[(engine.add(p,delta),t) for p,t in cert['A_S'][i+1:]]))
    expressions.append(('A[:i+1] + (A[j+1:] - delta), diagnostic deletion',A[:i+1]+[(engine.sub(p,delta),t) for p,t in A[j+1:]]))
    checks=[escape_expression(S,w,label) for label,w in expressions] if not guard else []
    if pump_incomplete:checks.append({'status':'UNKNOWN','expression':'initial pump through actual call at','reason':'word limit 20000'})
    result['same_call_expression_checks']=checks
    result['same_call_escape_status']=('CAPPED' if guard else 'ESCAPE_WITNESS' if any(c['status']=='ESCAPE_WITNESS' for c in checks)
            else 'UNKNOWN' if any(c['status'] in ('UNKNOWN','UNSUPPLIED') for c in checks) else 'NONE_IN_TESTED_EXPRESSIONS')
    result['universal_escape_absence']='UNSUPPLIED'
    if leaf=='P4' and delta[0]>0 and any('seed' in stop.get('owner_roles',[]) for stop in result['intermediate_stops']):
        result['backward_deletion']=observe.inspect_backward_deletion(S,A,cert,sign=1,
            internal_computation=True)
        result['backward_deletion']['trigger_scope']='INITIAL_PUMP_P3 diagnostic; ACT_COPY/ONE_SEAM applicability UNSUPPLIED'
    return result


def _calls_and_history(S,H,frame,production,physical,path_cap,max_calls):
    result={'status':'NOT_RUN','REP_pairs':None,'calls':None,'history':None,
            'Case3_stages':None,'reason':'complete physical H required'}
    if not physical['complete']:
        return result
    catalogs=[engine.rep_pairs(S,rec['path'],S.m)[0] for rec in H]
    result.update(status='MEASURED',REP_pairs=catalogs,H_count=len(H),raw_calls_status='NOT_RUN',
                  reason=None,scope='all REP pairs of the completed physical H, with bounded raw calls')
    if not frame['holds'] or production!='CONFINED':
        result.update(reason='raw calls/history not admitted: frame or all-production confinement fails')
        return result
    if not H:
        result.update(reason='complete physical H empty; no history execution',Case3_stages=0)
        return result
    if any(engine.ell_glue(rec['path'],S.ell2) is None for rec in H):
        result.update(reason='first-h original lacks required visible ell crossing')
        return result
    paths=[r['path'] for r in H];items=engine.order_H(S,H)
    pairs=[catalogs[n] for n,P,g in items]
    ctx={'S':S,'m':S.m,'H':H,'Hpaths':paths,'items':items,'pairs':pairs,'cache':{}}
    assignment=[];used=0;errors=[];result['calls']=[]
    for pos,domain in enumerate(pairs):
        good=[]
        for pi,pair in enumerate(domain):
            if used>=max_calls:
                errors.append({'item_pos':pos,'pair_index':pi,'reason':'max_calls cap'})
                continue
            used+=1
            try:
                c=history._cert(ctx,pos,pi)
                binding={'kind':'ACTUAL_ORIGINAL_CALL','complete_H':True,
                         'original_sha256':digest(items[pos][1]),'Hpaths_order_sha256':digest(paths),
                         'full_seed_sha256':digest(S.seed),'method':'history._cert on original context',
                         'item_pos':pos,'original_H_index':items[pos][0],'pair_index':pi,
                         'frame_holds':frame['holds'],'production_verdict':production}
                result['calls'].append({'item_pos':pos,'pair_index':pi,'pair':pair,
                                        'certificate':c,'legal_record':ord2.good(c),
                                        'stop_expression_ledger':call_ledger(S,items[pos][1],c,source_binding=binding)})
                if ord2.good(c):good.append(pi)
                else:errors.append({'item_pos':pos,'pair_index':pi,'reason':'not a legal nonescape record'})
            except (AssertionError,ValueError,KeyError,IndexError,TypeError,RuntimeError) as err:
                errors.append({'item_pos':pos,'pair_index':pi,'reason':repr(err)})
        assignment.append(min(good,key=lambda pi:(domain[pi]['j'],domain[pi]['i'])) if good else None)
    result['errors_or_omissions']=errors
    result['raw_calls_status']='UNKNOWN' if errors else 'COMPLETE_FOR_SUPPLIED_H'
    if errors or any(pi is None for pi in assignment):
        result.update(status='UNKNOWN',reason='raw call domain incomplete or illegal; no history execution')
        return result
    coverage={'H':{'status':'MATCH','complete':True,'source_identity':digest(paths),
                   'scope':physical['scope'],'path_cap':path_cap}}
    result['history']=observe.observe_history(ctx,assignment,coverage=coverage,internal_computation=True)
    result['history_policy']='FIRST-COMPLETE least (j,i) among good raw records; ORD2 with SKIP'
    result['Case3_stages']=sum(o['activation']=='ADMITTED' for o in result['history']['case3_observations'])
    return result


def _ladder(frame,public,physical,native,details):
    named=(native.get('literal_status')=='MATCH' and native.get('path_validation',{}).get('status')=='MATCH'
           and native.get('first_h_membership',{}).get('status')=='MATCH')
    exists=True if named or physical['complete'] and physical['H_count']>0 else False if physical['complete'] else None
    r={'physical_L1':exists,'physical_L1_evidence':'NAMED_VALID_FIRST_H_WORD' if named else 'COMPLETE_PHYSICAL_H' if physical['complete'] else 'UNKNOWN',
       'complete_H':physical['complete'],'qualifying_L1':None,'L2':None,'L3':None,'L4':None,
       'first_failed_premise':None}
    if not frame['holds']:
        r.update(qualifying_L1=False,first_failed_premise='FRAME',downstream_status='NOT_ADMITTED_FRAME')
    elif public['production_verdict']=='ESCAPE':
        r.update(qualifying_L1=False,first_failed_premise='ALL_PRODUCTION_CONFINEMENT',downstream_status='NOT_ADMITTED_CONFINEMENT')
    elif public['production_verdict']!='CONFINED':
        r.update(downstream_status='NOT_ADMITTED_UNRESOLVED_CONFINEMENT')
    elif physical['complete'] and physical['H_count']==0:
        r.update(qualifying_L1=False,first_failed_premise='NONEMPTY_H',L2=0,L3=0,L4=0,
                 downstream_status='NOT_ACTIVATED_DERIVED_FROM_COMPLETE_H_EMPTY')
    elif not physical['complete']:
        r.update(qualifying_L1=exists,downstream_status='UNSUPPLIED_COMPLETE_H')
    else:
        r['qualifying_L1']=exists
        if any(not domain for domain in details.get('REP_pairs',[])):
            r.update(L2=0,first_failed_premise='REP',downstream_status='NOT_ACTIVATED_MISSING_REP')
        elif details.get('history') is not None:
            r.update(L2=1,L3=int(bool(details['history']['retained_records'])),
                     L4=int(details['Case3_stages']>0),downstream_status='MEASURED_IMPLEMENTATION_HISTORY_ONLY')
        else:r['downstream_status']='UNSUPPLIED_LEGAL_RAW_CALL_DOMAIN'
    pairs=details.get('REP_pairs')
    r['physical_REP_pair_count']=sum(map(len,pairs)) if pairs is not None else None
    return r


def load_fixture_evidence(path):
    if path is None:return None
    evidence=json.loads(Path(path).read_text())
    if errors:=evidence_errors(evidence,'fixture_test'):
        raise ValueError('invalid fixture evidence: '+'; '.join(errors))
    for name in HOST_SOURCES:
        if evidence.get('source_files',{}).get(name)!=hashlib.sha256((ROOT/name).read_bytes()).hexdigest():
            raise ValueError('fixture evidence is not bound to current source: '+name)
    return evidence


def _escape_outcome(d,S,triples,fixture):
    measured=escape_expression(S,_word(triples),'supplied independent host escape_word')
    if measured['status']!='ESCAPE_WITNESS':return None
    literal=measured['literal']
    validation={'status':'MATCH','path':literal['path_validation'],
                'first_outside':literal['first_outside_on_word'],'word_sha256':digest(literal['word'])}
    raw={'literal':literal,'validation':validation,'source_expression':'supplied independent host escape_word',
         'not_from_original_raw_call':True}
    context=run_context({'description':d,'word':literal['word']},system=S,
        model_id='designed-MW17-host',policy_id='seed-rooted-simple-first-outside-word-v1',
        parameters={'word_limit':20000},domain='one checked simple positive full-seed literal path',caps={'word_tiles':20000})
    evidence={'claim':'ESCAPE','closure_status':'UNKNOWN','production_verdict':'ESCAPE',
        'scope':'checked simple positive full-seed first-outside path, not whole-closure completeness',
        'witness_validation':{'status':'MATCH','identity':'sim.core.validate_word+replay_literal',
            'scope':'this exact finite word','evidence_sha256':digest(validation),
            'artifact':{'container':'computation','path':['validation']},
            'validator_source_sha256':hashlib.sha256((ROOT/'sim/core/physical.py').read_bytes()).hexdigest()},
        'coverage':{'complete':False,'counts':{'placements':literal['new_placements']},
            'omitted_branches':['all other productions'],'stop_reasons':['literal first outside'],
            'required_components':[{'id':'literal_path_validation','required':True,'status':'MATCH'}]}}
    return publish_result(raw,context=context,fixture_test=fixture,evidence=evidence)


def run_host(case, *, path_cap=2000,max_calls=50,states_cap=5000,edges_cap=25000,
             tiles_cap=256,seconds=10,validation_seconds=15,fixture_test=None,
             closure_out=None):
    d=_description(case);S=harness.from_json(d);frame=observe.frame_checks(d)
    closed=closure.enumerate_productions(d,states_cap=states_cap,edges_cap=edges_cap,
        tiles_cap=tiles_cap,seconds=seconds,validation_seconds=validation_seconds,
        internal_computation=True)
    context=run_context(d,system=S,model_id='designed-MW17-host',policy_id='whole-assembly-host-closure-v1',
        parameters={'states_cap':states_cap,'edges_cap':edges_cap,'tiles_cap':tiles_cap,
                    'seconds':seconds,'validation_seconds':validation_seconds},
        domain='whole full-seed finite assembly closure, original true zone',
        caps={'states':states_cap,'edges':edges_cap,'tiles':tiles_cap,'seconds':seconds,'validation_seconds':validation_seconds})
    public=publish_result(closed,context=context,fixture_test=fixture_test,evidence=closure._publication(closed))
    if closure_out is not None:
        if Path(closure_out).exists():raise ValueError('refusing to overwrite closure checkpoint')
        Path(closure_out).write_text(json.dumps(snapshot(public),sort_keys=True,indent=2)+'\n')
    independent_escape=_escape_outcome(d,S,case['escape_word'],fixture_test) if 'escape_word' in case else None
    qualified=independent_escape if independent_escape is not None and independent_escape['production_verdict']=='ESCAPE' else public
    if closure_out is not None:
        if independent_escape is not None:
            target=Path(str(closure_out)+'.literal-escape.json')
            if target.exists():raise ValueError('refusing to overwrite literal escape checkpoint')
            target.write_text(json.dumps(snapshot(independent_escape),sort_keys=True,indent=2)+'\n')
    legacy=path_census(S,path_cap,stop_on_zone_exit=True)
    physical=path_census(S,path_cap,stop_on_zone_exit=False)
    designated=_literal(S,case['native_word']) if 'native_word' in case else {'literal_status':'UNSUPPLIED'}
    if 'native_word' in case and designated.get('path_validation',{}).get('status')=='MATCH':
        pairs,g=engine.rep_pairs(S,_word(case['native_word']),S.m)
        designated['actual_REP_pairs']=pairs
        designated['actual_lowest_ell_edge']=g
        designated['declared_pair']=case.get('designated_pair')
        designated['REP_scope']='this stated word only, never H=[word] as a surrogate raw-call domain'
        designated['copied_period']=copied_period(S,case['native_word'],case.get('designated_pair'),pairs)
        pair=case.get('designated_pair')
        if pair and 0<=pair.get('i',-1)<pair.get('j',-1)<len(case['native_word']):
            P=_word(case['native_word']);i,j=pair['i'],pair['j'];delta=engine.sub(P[j][0],P[i][0])
            deletion=P[:i+1]+[(engine.sub(p,delta),t) for p,t in P[j+1:]]
            designated['named_pair_deletion']=escape_expression(S,deletion,'native[:i+1] + (native[j+1:] - delta)')
            designated['named_pair_deletion']['source_scope']='Same designated native/pair data, not an executed complete-H call or SCFPE certificate.'
    details=_calls_and_history(S,physical.get('H') or [],frame,qualified['production_verdict'],physical,path_cap,max_calls)
    return {'schema':'mw17-designed-host-observation-v1','not_a_public_RunOutcome':True,
            'id':case.get('id'),'description':d,'frame':frame,'closure_outcome':public,
            'independent_escape_outcome':independent_escape,'qualified_production_verdict':qualified['production_verdict'],
            'qualified_production_evidence_source':'independent_host_escape_word' if qualified is independent_escape else 'whole_closure_outcome',
            'legacy_zone_stopped_H':legacy,'whole_physical_H':physical,'designated_word':designated,
            'supplied_escape_word':_literal(S,case['escape_word']) if 'escape_word' in case else {'literal_status':'UNSUPPLIED'},
            'REP_EC_history':details,
            'ladder':_ladder(frame,qualified,physical,designated,details),
            'measured_production_verdict':closed['production_verdict'],
            'measured_first_failed_premise':'FRAME' if not frame['holds'] else 'ALL_PRODUCTION_CONFINEMENT' if closed['production_verdict']=='ESCAPE' else 'NONEMPTY_H' if physical['complete'] and physical['H_count']==0 else None,
            'public_claim_scope':'closure_outcome and independent_escape_outcome are the public RunOutcome objects; raw measured fields do not override their evidence gates.',
            'scope':'Literal/finite host observations; no universal theorem or full Case3 admission inferred.'}


def _diagnostic_public(d,S,raw,fixture,policy,caps,inputs=None):
    context=run_context({'description':d,'source_inputs':inputs},system=S,model_id='MW17-RELAXED',policy_id=policy,
        parameters=caps,domain='bounded observations, not a frame-confined Case3 instance',caps=caps)
    return publish_result(raw,context=context,fixture_test=fixture,evidence={
        'claim':'UNKNOWN','scope':raw['scope'],'production_verdict':'UNKNOWN','closure_status':'UNKNOWN',
        'coverage':{'complete':False,'counts':{},'omitted_branches':['no universal family or theorem admission'],
                    'stop_reasons':[raw.get('first_missing','source-level admission remains unproved')],
                    'required_components':[{'id':'stage_or_full_family_admission','required':True,'status':'UNSUPPLIED'}]}})


def _reference(case,ref):
    value=case
    for key in ref.split('.'):value=value[key]
    return value


def local_interface(case,fixture=None):
    d=_description(case);S=harness.from_json(d);words={};probes={}
    for name,word in case.get('displayed_first_h_words',{}).items():
        measured=_literal(S,word);pairs,g=engine.rep_pairs(S,_word(word),S.m)
        measured.update(actual_REP_pairs=pairs,actual_lowest_ell_edge=g)
        words[name]=measured
    for name,probe in case.get('replay_probes',{}).items():
        alpha=dict(S.seed);owners={p:{'kind':'seed','position':list(p)} for p in alpha};records=[]
        recipe=probe['initial_assembly_recipe']
        if recipe['kind']=='FULL_ORIGINAL_SEED_PLUS_LITERAL_WORD':
            installed=_word(_reference(case,recipe['word_ref']))
            oldref=probe.get('older_path_ref');old=_word(_reference(case,oldref)) if oldref else installed
            install,alpha,owners,F=observe._scan(S,alpha,installed,old,owners,'stage_F')
            if install['stop'] is not None:raise ValueError('local initial assembly word did not fully replay')
            records=[{'F':F,'record_id':'LOCAL_INTERFACE:'+recipe['word_ref'],'stage':None,'item_pos':None}]
        elif recipe['kind']!='FULL_ORIGINAL_SEED':raise ValueError('unknown local assembly recipe')
        current_ref=probe.get('current_path_ref',probe.get('older_path_ref','native_word'))
        current=_word(_reference(case,current_ref));request=_word(probe['request'])
        measured,beta,_,_=observe._scan(S,alpha,request,current,owners,'stage_F',owner_context={'records':records})
        probes[name]={'classification':'LOCAL_INTERFACE_NOT_ACTUAL_STAGE','replay':measured,
            'initial_assembly':snapshot(alpha),'final_assembly':snapshot(beta),'initial_recipe':recipe,
            'retained_entries':len(measured['retained_word']),'GROW':measured['new_placements'],
            'AGREE':sum(e['action']=='AGREE' for e in measured['trace']),
            'final_assembly_tiles':len(beta),'max_y':max(y for x,y in beta),
            'actual_EC_record':'UNSUPPLIED','ORD2':'UNSUPPLIED','INV':'UNSUPPLIED','RELAXED_stage_admission':'UNSUPPLIED'}
    if 'current_from_older' in probes:
        old_probe=probes['older_installation'];current_probe=probes['current_from_older']
        P=_word(case['displayed_first_h_words']['current']);O=_word(case['displayed_first_h_words']['old'])
    else:
        old_probe=current_probe=probes['retained_from_seed'];P=O=_word(case['native_word'])
    oldF=_word(old_probe['replay']['retained_word'])
    # _tiles/snapshot retain explicit coordinates; reconstruct from the measured
    # installed prefix rather than trusting a source assertion about alpha.
    alpha=dict(S.seed);alpha.update(oldF)
    gp,go=engine.ell_glue(P,S.ell2),engine.ell_glue(O,S.ell2)
    finite={'P':P,'O':O,'old_E':_word(case['replay_probes']['older_installation' if 'older_installation' in probes else 'retained_from_seed']['request']),
            'old_F':oldF,'alpha':alpha,'p':gp['index'] if gp else None,'f':go['index'] if go else None,
            'cutoff':len(oldF)-1,'comparison_cutoff_origin':'retained_prefix_endpoint',
            'EC_cutoff':None,'current_E':_word(case['replay_probes']['current_from_older' if 'current_from_older' in probes else 'retained_from_seed']['request']),
            'case3':{'activation':'NOT_CASE3_STAGE','reason':'LOCAL_INTERFACE; no EC/history admission'},
            'current_F':_word(current_probe['replay']['retained_word']),
            'source_words':{'current_original':P,'older_original':O},
            'H_domain':[_word(w) for w in case.get('displayed_first_h_words',{}).values()],
            'escape_words':[{'id':name,'word':_word(w),'base':'seed'} for name,w in case.get('escape_words',{}).items()]}
    scope={'mode':'RELAXED','run_id':case['id'],'generator':'317-literal-interface','stage_id':'R0-retained-prefix-comparison',
           'system_hash':semantic_hash(S.physical_system),'H_scope':'ENUMERATED_ONLY','INV_scope':'UNKNOWN','EC_scope':'UNKNOWN',
           'all_production_confinement':'REFUTED'}
    evaluation=observe.evaluate_stage_scope(S,finite,description=d,scope=scope,internal_computation=True)
    raw={'classification':'LOCAL_INTERFACE','scope':'Literal displayed paths and replay interfaces only; displayed H is a lower bound, never a complete domain.',
         'frame':observe.frame_checks(d),'displayed_first_h_words':words,'replay_probes':probes,
         'escape_words':{k:_literal(S,w) for k,w in case.get('escape_words',{}).items()},
         'complete_H':'UNSUPPLIED','actual_call_leaves':'UNSUPPLIED','first_missing':'ACTUAL_EC_ORD2_HISTORY',
         'R0_retained_prefix_comparison':evaluation,'actual_EC_cutoff':'UNSUPPLIED',
         'source_assertions_used_as_measurements':False,'host_denominator_eligible':False}
    return _diagnostic_public(d,S,raw,fixture,'317-local-interface-v1',{'word_tiles':20000},case)


def copied_contact_seed_hits(S,P,alpha,records,*,actual_history=False,domain_hash=None,max_contacts=50):
    """Finite after-own-replay ACT-COPY scan, not an initial-P3 stop classifier.

    LOCAL_TUPLE inputs can establish the geometry without authenticating an EC
    call/history. Actual-history requests additionally require the maintained
    recomputed-call binding. Completeness here concerns only supplied records.
    """
    P=_word(P);out={'context':'residual_after_own_replay','scope':'ACTUAL_HISTORY_PREFIX' if actual_history else 'LOCAL_TUPLE',
        'last_contact':None,'contacts':[],'deletion_requests':[],
        'coverage':{'status':'UNKNOWN','records_supplied':None,'records_scanned':0,'unknown_records':0,
                    'H_complete':'NOT_ASSERTED','max_contacts':max_contacts}}
    cov=out['coverage']
    if records is None:return out
    cov['records_supplied']=len(records)
    if (any(t not in S.types for p,t in P) or any(t not in S.types for t in alpha.values())
            or not all(p in alpha and observe._type_equal(S,alpha[p],t) for p,t in S.seed.items())):
        out['reason']='inventory/full-seed assembly scope unsupported';return out
    if not observe._compatible(S,alpha,P):
        out['reason']='current P conflicts with after-own alpha';cov['status']='NOT_APPLICABLE';return out
    geometric=[e for e,(p,t) in enumerate(P) if p in alpha]
    e=max(geometric) if geometric else None
    out['last_contact']={'index':e,'tile':P[e]} if e is not None else None
    budget=0
    same=lambda a,b:a[0]==b[0] and observe._type_equal(S,a[1],b[1])
    for rec in records:
        cov['records_scanned']+=1
        try:
            cert=rec['cert'];E=_word(rec['E']);F=_word(rec['F']);A=_word(rec['original'])
            if any(t not in S.types for p,t in E+F+A):raise ValueError('record type outside inventory')
            budget+=len(E)+len(F)+len(A)
            if budget>100000:raise ValueError('record word budget 100000 exceeded')
            if len(F)>len(E) or not all(same(a,b) for a,b in zip(F,E)):
                raise ValueError('F is not the exact E prefix')
            if not all(p in alpha and observe._type_equal(S,alpha[p],t) for p,t in F):
                raise ValueError('retained F is not installed in after-own alpha')
            leaf=cert.get('leaf');delta=tuple(cert['delta'])
            if leaf=='P4':B,b,k,w=_word(cert['Q']),cert['i'],cert['j'],delta
            elif leaf=='P8a':B,b,k,w=_word(cert['A_R']),cert['j'],cert['i'],tuple(-v for v in delta)
            elif leaf=='P9':B,b,k,w=_word(cert['A_S']),cert['i'],cert['j'],delta
            else:raise ValueError('unsupported enclosing leaf')
            if cert['k']!=k or _word(cert['E'])!=E:raise ValueError('reference/cutoff source mismatch')
            binding=rec.get('call_binding') or {};origin=binding.get('certificate_source') or {};pair=binding.get('pair') or {}
            original_bound=(bool(cert.get('A')) and digest(_word(cert['A']))==digest(A))
            actual=(binding.get('selected_pair_bound') is True and binding.get('original_call_recomputed') is True
                and binding.get('certificate_good') is True and ord2.good(cert)
                and origin.get('status')=='MATCH' and origin.get('kind')=='RECOMPUTED_ORIGINAL_CALL'
                and binding.get('system_id')==origin.get('system_id')==S.name
                and origin.get('full_seed')==observe._tiles(S.seed)
                and origin.get('Hpaths_order_sha256')==domain_hash and domain_hash is not None
                and binding.get('certificate_sha256')==digest(cert)
                and binding.get('original_word_sha256')==digest(A)
                and binding.get('original_id')==origin.get('original_id')==rec.get('original_id')
                and binding.get('item_pos')==rec.get('item_pos') and binding.get('stage_id')==rec.get('stage')
                and binding.get('pair_index')==origin.get('pair_index')
                and all(pair.get(x)==cert.get(x) for x in ('i','j'))
                and tuple(pair.get('delta',()))==delta and original_bound)
            if actual_history and not actual:raise ValueError('actual original-call binding/fingerprint is unsupported')
            if e is None or e==len(P)-1:continue
            for c,node in enumerate(F):
                if c<=k or not same(node,P[e]):continue
                if len(out['contacts'])>=max_contacts:raise ValueError('copied contact cap exceeded')
                diagnostic=engine.one_seam_diagnostic(S,cert,c,P,e)
                u=b+c-k
                identity=(0<=u<len(B) and same(E[c],(engine.add(B[u][0],w),B[u][1])))
                if not diagnostic.get('applicable') or not identity:raise ValueError('copied identity is not verified')
                U=[(engine.sub(p,w),t) for p,t in P[e+1:]]
                hits=[r for r,(p,t) in enumerate(U) if p in S.seed]
                row={'record_id':rec.get('record_id'),'record_stage':rec.get('stage'),'e':e,'c':c,'b':b,'k':k,'u':u,'w':w,
                     'copied_fulltype_identity':True,'one_seam_diagnostic':diagnostic,
                     'actual_call_admission':'MATCH' if actual else 'UNSUPPLIED',
                     'original_word_sha256':digest(A),'certificate_sha256':digest(cert),
                     'reference_sha256':digest(E),'retained_sha256':digest(F),'last_seed_hit':None}
                if hits:
                    r=max(hits);pos,t=U[r];row['last_seed_hit']={'r':r,'position':pos,'request_type':t,'owner_type':S.seed[pos],
                        'fulltype_agreement':observe._type_equal(S,t,S.seed[pos])}
                    if w[0]>0:
                        source={'scope':out['scope'],'actual_call_admission':row['actual_call_admission'],
                            'context':'residual_after_own_replay','record_id':rec.get('record_id'),'record_stage':rec.get('stage'),
                            'contact_indices':{'e':e,'c':c,'u':u,'b':b,'k':k},'seed_hit':row['last_seed_hit'],
                            'original_word_sha256':row['original_word_sha256'],'certificate_sha256':row['certificate_sha256'],
                            'system_hash':semantic_hash(S.physical_system),'call_binding':binding}
                        out['deletion_requests'].append({'original':A,'certificate':cert,'sign':(delta[0]>0)-(delta[0]<0),
                            'seed_hit':{'replay_kind':'ONE_SEAM','source_binding':source,'owner_class':'seed','copy_displacement':w}})
                out['contacts'].append(row)
        except (ValueError,KeyError,IndexError,TypeError,AttributeError,AssertionError,RuntimeError) as err:
            cov['unknown_records']+=1
            out.setdefault('failures',[]).append({'record_id':rec.get('record_id') if isinstance(rec,dict) else None,'error':str(err)})
    cov['status']='COMPLETE_FINITE_SCAN' if not cov['unknown_records'] else 'UNKNOWN'
    cov['contacts']=len(out['contacts']);cov['requests']=len(out['deletion_requests'])
    cov['records_verified']=cov['records_scanned']-cov['unknown_records']
    cov['record_count_scope']='attempted supplied finite records; unresolved attempts remain unknown, never complete H'
    return out


def _history_seed_hits(S,ctx,result):
    rows=[];records=result.get('retained_records',[])
    hhash=hashlib.sha256(json.dumps(ctx.get('Hpaths',[]),separators=(',',':')).encode()).hexdigest()
    for stage in result.get('stages',[]):
        if stage.get('action')!='REPLAY' or stage.get('current_compatible_after') is not True:
            rows.append({'stage':stage['stage'],'context':'residual_after_own_replay',
                         'coverage':{'status':'UNKNOWN' if stage.get('action') not in ('SKIP','REPLAY') else 'NOT_APPLICABLE'},'deletion_requests':[],'backward_deletions':[]});continue
        active=[]
        for rec in records:
            try:
                if rec['stage']<=stage['stage']:
                    pos=rec['item_pos'];pi=(rec.get('call_binding') or {}).get('pair_index');cert=ctx.get('cache',{}).get((pos,pi))
                    active.append(dict(rec,cert=cert,E=cert.get('E') if cert else None,original=ctx['items'][pos][1],original_id=ctx['items'][pos][0]))
            except (ValueError,KeyError,IndexError,TypeError,AttributeError):
                active.append({'record_id':rec.get('record_id') if isinstance(rec,dict) else None,'cert':None,'E':None,'F':None,'original':None})
        row=copied_contact_seed_hits(S,ctx['items'][stage['item_pos']][1],dict(_word(stage['alpha_after'])),active,
                                     actual_history=True,domain_hash=hhash)
        row['backward_deletions']=[observe.inspect_backward_deletion(S,**request,internal_computation=True)
                                   for request in row['deletion_requests']]
        row['stage']=stage['stage'];rows.append(row)
    return {'context':'residual_after_own_replay','stages':rows,
            'history_suffix':'COMPLETE' if result.get('schedule_complete') else 'UNEXECUTED_OR_UNRESOLVED_UNKNOWN',
            'H_completeness':'NOT_ASSERTED'}


def _scope_history(S,d,ctx,vector,result,H_scope,coverage,escape_words,deletion_scan=None):
    rows=[];records=result.get('retained_records',[]);by_stage={s['stage']:s for s in result['stages']}
    for observation in result.get('case3_observations',[]):
        st=observation['stage'];scan=by_stage[st];pos=observation['item_pos'];oldpos=observation['older_item_pos']
        current=ctx['cache'][pos,vector[pos]];older=ctx['cache'][oldpos,vector[oldpos]]
        earlier=[r for r in records if r['stage']<st]
        old_record=next(r for r in earlier if r['item_pos']==oldpos)
        active=[dict(r,P=ctx['items'][r['item_pos']][1],E=ctx['cache'][r['item_pos'],vector[r['item_pos']]]['E']) for r in earlier]
        selected={'current':{'cert':current,'call_binding':observation['current_call']},
                  'older':{'cert':older,'call_binding':observation['older_call']}}
        for r in earlier:
            if r['item_pos']!=oldpos:
                selected['record:'+str(r['stage'])]={'cert':ctx['cache'][r['item_pos'],vector[r['item_pos']]],
                    'call_binding':r['call_binding'],'original':ctx['items'][r['item_pos']][1]}
        P=ctx['items'][pos][1];O=ctx['items'][oldpos][1]
        stage={'P':P,'O':O,'old_E':older['E'],'old_F':_word(old_record['F']),
               'alpha':dict(_word(scan['alpha_before'])),'alpha_after':dict(_word(scan['alpha_after'])),
               'p':observation['literal_G_b']['p'],'f':observation['literal_G_b']['f'],'cutoff':older['k'],
               'comparison_cutoff_origin':'actual_original_certificate_k','current_E':current['E'],
               'current_F':_word(scan['retained_word']),'current_stage':st,
               'selected_calls':selected,'history':result,'case3':observation,'active_records':active,
               'previous_paths':[ctx['items'][p][1] for p in scan['actual_predecessors']],
               'H_domain':ctx['Hpaths'],'source_words':{'P':P,'O':O,'current_E':current['E'],'old_E':older['E']},
               'escape_words':escape_words}
        after_scan=next((r for r in (deletion_scan or {}).get('stages',[]) if r['stage']==st),None)
        stage['backward_deletion_requests']=after_scan['deletion_requests'] if after_scan else []
        stage['eastward_seed_hit_coverage']=dict(after_scan['coverage'],context='residual_after_own_replay') if after_scan else 'UNSUPPLIED'
        domain_hash=observation['current_call']['certificate_source'].get('Hpaths_order_sha256')
        bound={'status':'MATCH','complete':True,'source_identity':digest([domain_hash,st]),
               'system_hash':semantic_hash(S.physical_system),'Hpaths_order_sha256':domain_hash}
        scope={'mode':'RELAXED','run_id':S.name,'generator':'bounded-RELAXED-pass','stage_id':st,
               'system_hash':semantic_hash(S.physical_system),'H_scope':H_scope,
               'INV_scope':'ACTUAL_H' if H_scope=='ACTUAL_COMPLETE' else 'H_dom_ONLY',
               'EC_scope':'ACTUAL_H' if H_scope=='ACTUAL_COMPLETE' else 'H_dom_ONLY',
               'all_production_confinement':'REFUTED' if escape_words else 'UNKNOWN',
               'coverage':{'H':dict(bound,complete=H_scope=='ACTUAL_COMPLETE'),
                           'INV':dict(bound),'EC':dict(bound)}}
        rows.append(observe.evaluate_stage_scope(S,stage,description=d,scope=scope,
                    producers=observation.get('producer_search'),internal_computation=True))
    return rows


def _inside_history(S,result):
    annotations=[];alpha=dict(S.seed);valid_prefix=True
    for stage in result.get('stages',[]):
        before={tuple(p):t for p,t in stage.get('alpha_before',list(alpha.items()))}
        after={tuple(p):t for p,t in stage.get('alpha_after',list(before.items()))}
        inside_before=all(S.inbox(p) for p in before);inside_after=all(S.inbox(p) for p in after)
        valid_prefix=valid_prefix and inside_before and inside_after
        if stage['action'] not in ('SKIP','REPLAY') or stage.get('legal_prefix') is False:valid_prefix=False
        annotations.append({'stage':stage['stage'],'item_pos':stage['item_pos'],
            'alpha_before_inside_Z':inside_before,'alpha_after_inside_Z':inside_after,
            'RELAXED_prefix_admission':'MATCH' if valid_prefix else 'NOT_ADMITTED',
            'stop_kind':stage.get('stop',{}).get('reason') if stage.get('stop') else None})
        alpha=after
    admissible={r['stage'] for r in annotations if r['RELAXED_prefix_admission']=='MATCH'}
    observed=[o for o in result.get('case3_observations',[]) if o['stage'] in admissible and o['activation']=='ADMITTED']
    return {'stage_alpha_checks':annotations,'observed_RELAXED_Case3_stages':observed,
            'observed_RELAXED_Case3_count':len(observed),
            'GB4_RELAXED':result.get('GB4') if valid_prefix and result.get('schedule_complete') else None,
            'history_complete_inside_Z':valid_prefix and result.get('schedule_complete',False)}


def run_relaxed(d,*,fixture=None,path_cap=2000,max_calls=50,max_vectors=4,named_words=None,known_escape=None,escape_words=None):
    d=harness.resolve(d);S=harness.from_json(d);frame=observe.frame_checks(d)
    raw={'classification':'RELAXED','scope':'Drop global all-production confinement only; no confined-instance or universal absence claim.',
         'frame':frame,'whole_physical_H':None,'vectors':[],'selector':'NOT_RUN',
         'global_confinement':'NOT_ASSUMED','first_missing':None,
         'observer_caps_scope':'max_calls limits initial catalog; observer selected-call regeneration and producer helpers have their own finite caps'}
    raw['named_first_h_diagnostics']={name:_literal(S,w) for name,w in (named_words or {}).items()}
    raw['named_H_scope']='individual witnesses only; never used as the complete raw-call H domain'
    traces=list(escape_words or [])
    if known_escape:
        namespace=known_escape.get('type_namespace_binding',{});mapped=[]
        for p,t in _word(known_escape['word']):
            original=namespace.get('canonical_to_original',{}).get(t,t)
            row=namespace.get('source_type_rows',{}).get(t)
            if original not in S.types or row is not None and list(row)!=[S.types[original][d] for d in 'NESW']:
                raise ValueError('known escape type namespace/full-row mismatch')
            mapped.append((p,original))
        traces.append({'id':known_escape.get('evidence_id'),'word':mapped,'base':'seed'})
        raw['accepted_escape_evidence']=known_escape
    checked_escapes=[]
    for trace in traces:
        checked=replay_literal(S.physical_system,_word(trace['word']))
        hit=next((e for e in checked['events'] if e['action'] in ('GROW','AGREE') and not S.inbox(tuple(e['position']))),None)
        if hit:checked_escapes.append(dict(trace,first_outside=hit))
    raw['known_escape_traces']=checked_escapes
    if checked_escapes:raw['global_confinement']='REFUTED'
    if not frame['holds']:raw['first_missing']='FRAME_VALIDATION_FAILURE'
    else:
        physical=path_census(S,path_cap,stop_on_zone_exit=False);raw['whole_physical_H']=physical
        finite=[{'path':_word(m['word']),'seed_parent':tuple(m['path_validation']['seed_parent'][0])}
                for m in raw['named_first_h_diagnostics'].values() if m.get('literal_status')=='MATCH' and m.get('first_h_membership',{}).get('status')=='MATCH']
        H=physical['H'] if physical['complete'] else finite
        H_scope='ACTUAL_COMPLETE' if physical['complete'] else 'ENUMERATED_ONLY'
        raw['H_scope']=H_scope if H else 'UNKNOWN'
        if not physical['complete']:raw['actual_H_first_missing']='COMPLETE_PHYSICAL_H_UNKNOWN'
        if not H:raw['first_missing']='NONEMPTY_H_FAIL' if physical['complete'] else 'COMPLETE_PHYSICAL_H_UNKNOWN'
        elif any(engine.ell_glue(r['path'],S.ell2) is None for r in H):raw['first_missing']='ORDER_H_MISSING_ELL_CROSSING'
        else:
            paths=[r['path'] for r in H];items=engine.order_H(S,H)
            raw['call_H_domain']={'scope':H_scope,'paths':paths,'complete_actual_H':physical['complete']}
            pairs=[engine.rep_pairs(S,P,S.m)[0] for n,P,g in items]
            ctx={'S':S,'m':S.m,'H':H,'Hpaths':paths,'items':items,'pairs':pairs,'cache':{},
                 'escapes':physical.get('first_outside_prefixes',[])}
            domains=[];calls=[];errors=[];attempts=0;total=sum(map(len,pairs))
            for pos,domain in enumerate(pairs):
                good=[]
                for pi in sorted(range(len(domain)),key=lambda pi:(domain[pi]['j'],domain[pi]['i'])):
                    if attempts>=max_calls:continue
                    attempts+=1
                    try:
                        cert=history._cert(ctx,pos,pi);ok=ord2.good(cert)
                        if 'period bound' in cert.get('reason',''):
                            errors.append({'item_pos':pos,'pair_index':pi,'error':'CAPPED numeric period guard'})
                        calls.append({'item_pos':pos,'pair_index':pi,'leaf':cert.get('leaf'),
                                      'reason':cert.get('reason'),'good':ok,'certificate':cert})
                        if ok:good.append(pi)
                    except (AssertionError,ValueError,KeyError,TypeError,IndexError,RuntimeError) as err:
                        errors.append({'item_pos':pos,'pair_index':pi,'error':repr(err)})
                domains.append(good)
            complete_catalog=attempts==total and not errors
            raw['initial_call_catalog']={'calls':calls,'errors':errors,'attempted':attempts,
                 'total_actual_REP_pairs':total,'omitted':total-attempts,'complete':complete_catalog,
                 'unselected_escape_leaves_are_allowed':True}
            if any(not domain for domain in domains):
                raw['first_missing']='NO_GOOD_SELECTED_VECTOR' if complete_catalog else 'SELECTED_CALL_DOMAIN_UNKNOWN'
            else:
                product=1
                for domain in domains:product*=len(domain)
                coverage={'H':{'status':'MATCH' if physical['complete'] else 'UNSUPPLIED','complete':physical['complete'],'source_identity':digest(paths),
                              'scope':H_scope,'cap':path_cap}}
                for index,vector in enumerate(itertools.islice(itertools.product(*domains),max_vectors)):
                    result=observe.observe_history(ctx,list(vector),coverage=coverage,internal_computation=True)
                    deletion_scan=_history_seed_hits(S,ctx,result)
                    raw['vectors'].append({'vector':list(vector),'policy':'FIRST-COMPLETE least(j,i)' if index==0 and complete_catalog else 'bounded tested good-call vector',
                                           'history':result,'RELAXED_checks':_inside_history(S,result),
                                           'after_own_replay_deletions':deletion_scan,
                                           'scope_evaluations':_scope_history(S,d,ctx,list(vector),result,H_scope,coverage,checked_escapes,deletion_scan)})
                raw['vector_coverage']={'tested':len(raw['vectors']),'tested_domain_product':product,
                    'complete_good_domain':complete_catalog,'exhaustive':complete_catalog and product<=max_vectors,'cap':max_vectors}
                raw['first_missing']='CASE3_ENTRANCE_NOT_OBSERVED_IN_TESTED_VECTORS'
                if any(v['RELAXED_checks']['observed_RELAXED_Case3_count'] for v in raw['vectors']):raw['first_missing']='GLOBAL_CONFINEMENT_NOT_ASSUMED'
                elif any(not all(s['alpha_before_inside_Z'] and s['alpha_after_inside_Z'] for s in v['RELAXED_checks']['stage_alpha_checks']) for v in raw['vectors']):raw['first_missing']='STAGE_ALPHA_OUTSIDE_Z'
                elif any(v['history'].get('stop_reason') in ('CALL_DOMAIN_INCOMPLETE','REPLAY_VALIDATION_ERROR') for v in raw['vectors']):raw['first_missing']='ACTUAL_HISTORY_REPLAY_UNKNOWN'
                if complete_catalog:
                    try:
                        selected=ssselect.run_select(S,ctx,max_pairs=max_calls,node_budget=2000,internal_computation=True)
                        both=observe.observe_both_orders(ctx,raw['vectors'][0]['vector'],selected,coverage=coverage,internal_computation=True)
                        ordcheck=_inside_history(S,both['ORD2'])
                        sscheck=_inside_history(S,both['SS_ORDER']) if 'stages' in both['SS_ORDER'] else {'GB4_RELAXED':None,'status':'UNKNOWN'}
                        a,b=ordcheck['GB4_RELAXED'],sscheck['GB4_RELAXED']
                        raw['selector']={'actual_selection':selected,'both_orders':both,
                            'ORD2_RELAXED':ordcheck,'SS_RELAXED':sscheck,
                            'ORD2_after_own_replay_deletions':_history_seed_hits(S,ctx,both['ORD2']),
                            'SS_after_own_replay_deletions':_history_seed_hits(S,ctx,both['SS_ORDER']) if 'stages' in both['SS_ORDER'] else {'coverage':'UNKNOWN'},
                            'both_orders_fail_RELAXED':None if a is None or b is None else a is False and b is False,
                            'scope':'one bounded actual selector pass; invalid selected records stay UNKNOWN'}
                    except (AssertionError,ValueError,KeyError,TypeError,IndexError,RuntimeError) as err:
                        raw['selector']={'status':'UNKNOWN','error':repr(err)}
    observed=[(i,j,row) for i,v in enumerate(raw['vectors']) for j,row in enumerate(v.get('scope_evaluations',[]))]
    if observed:
        order={'UNKNOWN':-1,'R0':0,'R1':1,'R2':2,'R3':3};i,j,best=max(observed,key=lambda x:order[x[2]['scope_level']])
        raw['scope_summary']={'scope_level':best['scope_level'],'labels':best['labels'],
                              'source_scope_evaluation':[i,j],'primary_disposition':best['primary_disposition']}
    else:
        Hdomain=raw.get('call_H_domain',{}).get('paths',[])
        if not Hdomain:
            Hdomain=[_word(w['word']) for w in raw['named_first_h_diagnostics'].values() if w.get('first_h_membership',{}).get('status')=='MATCH']
        empty_stage={'H_domain':Hdomain,'escape_words':checked_escapes}
        scope={'mode':'RELAXED','generator':'bounded-RELAXED-pass','run_id':S.name,'stage_id':'candidate-no-stage',
               'system_hash':semantic_hash(S.physical_system),'H_scope':raw.get('H_scope','UNKNOWN'),
               'INV_scope':'UNKNOWN','EC_scope':'UNKNOWN','all_production_confinement':raw['global_confinement']}
        raw['scope_summary']=observe.evaluate_stage_scope(S,empty_stage,description=d,scope=scope,internal_computation=True)
        raw['scope_summary']['labels'].append('NO_STAGE_OBSERVED')
    return _diagnostic_public(d,S,raw,fixture,'RELAXED-stage-pass-v1',{'path_prefixes':path_cap,'initial_catalog_calls':max_calls,'vectors':max_vectors,'selector_nodes':2000},
                              {'named_words':named_words,'known_escape':known_escape,'escape_words':escape_words})


def registered_diagnostics(fixture=None):
    d=fixtures.description('w2-201');S=harness.from_json(d)
    # Mandatory literal item-2/item-4 measurements precede, and do not wait for,
    # optional infinite-H enumeration or schedule selection on this source.
    raw={'classification':'RELAXED_BOUND_LITERAL_DIAGNOSTIC',
         'scope':'Registered 202/302 literal interfaces only, not a history execution or complete H family',
         'first_missing':'ACTUAL_COMPLETE_H_AND_HISTORY_UNSUPPLIED',
         'whole_physical_H':{'status':'NOT_COMPUTED','complete':False,'H_count':None},
         'actual_history':'UNSUPPLIED','global_confinement':'REFUTED'}
    model=fixtures.read('w2-201/model.json');P=fixtures.word(model['P']);Q=fixtures.word(model['Q'])
    raw['registered_202']=observe.inspect_producers(S,dict(S.seed),P,[producer.registered_202_candidate()],internal_computation=True)
    delta=(150,-1);U=[(engine.sub(p,delta),t) for p,t in P[304:]]
    request=[(engine.add(p,delta),t) for p,t in U[148::-1]+Q[148:304]+P[304:453]]
    alpha=dict(S.seed);alpha.update(Q);alpha.update(P[:453])
    owners={p:{'kind':'stage_F','reference_index':i,'source_mapping_status':'UNSUPPLIED'} for i,(p,t) in enumerate(Q)}
    raw['bridge_302']=observe.inspect_replay(S,alpha,request,P,kind='bridge_302',owners=owners,
        owner_context={'records':[{'F':Q,'record_id':'BOUND_LITERAL_Q','stage':None,'item_pos':None}]},internal_computation=True)
    raw['bound_literal_scope']='202/302 source-bound diagnostics, not actual history/INV/full Case3; no synthetic H substitution'
    raw['actual_stage_admission']='UNSUPPLIED'
    A=fixtures.word(model['A']);cert=dict(model['REP'],leaf='P4')
    raw['backward_deletion']=observe.inspect_backward_deletion(S,A,cert,sign=1,internal_computation=True)
    raw['backward_deletion']['actual_leaf_admission']='UNSUPPLIED; registered source geometry, not an executed complete-H raw call'
    empty_stage={'H_domain':[A,P],'escape_words':[{'id':'registered202-prefix',
                  'word':producer.registered_202_candidate()['word'],'base':'seed'}]}
    raw['scope_summary']=observe.evaluate_stage_scope(S,empty_stage,description=d,
        scope={'mode':'RELAXED','run_id':S.name,'generator':'registered202-302',
               'stage_id':'bound-literal-no-stage','H_scope':'ENUMERATED_ONLY','INV_scope':'UNKNOWN',
               'EC_scope':'UNKNOWN','all_production_confinement':'REFUTED'},internal_computation=True)
    raw['scope_summary']['labels'].append('NO_STAGE_OBSERVED')
    return _diagnostic_public(d,S,raw,fixture,'registered202-302-diagnostics-v1',{'word_tiles':20000},
                             {'model':model,'registered_candidate':producer.registered_202_candidate()})


def _local_description(case):
    """Explicit constructor placeholders, not a replacement frozen frame."""
    adapted=dict(case,m=1,N=0,ell2=0)
    d=full_table_to_mw17(adapted)
    d['zone']=dict(case['zone']);d['note']='LOCAL_TAS: m=1,N=0,ell2=0 adapter placeholders; ell2 is UNINTERPRETED, no REP/EC query.'
    if d['zone']['kind']!='box' or tuple(d['zone']['box'])!=tuple(case['local_box']):
        raise ValueError('local model must retain its exact supplied box')
    if harness.final_type_count(d)!=case['K']:raise ValueError('local inventory K mismatch')
    return d


def run_local_tas(case,*,fixture=None,states_cap=5000,edges_cap=25000,tiles_cap=256,
                  seconds=10,validation_seconds=15,closure_out=None):
    d=_local_description(case);S=harness.from_json(d)
    closed=closure.enumerate_productions(d,states_cap=states_cap,edges_cap=edges_cap,
        tiles_cap=tiles_cap,seconds=seconds,validation_seconds=validation_seconds,require_frame=False,internal_computation=True)
    context=run_context(d,system=S,model_id='318-local-TAS',policy_id='whole-assembly-local-box-v1',
        parameters={'states_cap':states_cap,'edges_cap':edges_cap,'tiles_cap':tiles_cap,'seconds':seconds,'validation_seconds':validation_seconds},
        domain='whole finite assemblies in the original local-box model, not frozen Z',
        caps={'states':states_cap,'edges':edges_cap,'tiles':tiles_cap,'seconds':seconds,'validation_seconds':validation_seconds})
    public=publish_result(closed,context=context,fixture_test=fixture,evidence=closure._publication(closed))
    if closure_out is not None:
        target=Path(closure_out)
        if target.exists():raise ValueError('refusing to overwrite local closure checkpoint')
        target.write_text(json.dumps(snapshot(public),sort_keys=True,indent=2)+'\n')
    support={p for state in closed.get('raw',{}).get('states',[]) for p,t in state}
    allowed={tuple(p) for p in case['allowed_support']}
    complete=closed['closure_status']=='COMPLETE' and closed.get('validation',{}).get('status')=='MATCH'
    native=_literal(S,case['native_word'])
    pump=copied_period(S,case['native_word'],case['designated_pair'],[])
    pump['actual_REP_member']=None;pump['REP_status']='UNSUPPLIED; no query against ell placeholder'
    return {'schema':'mw17-local-TAS-observation-v1','not_a_public_RunOutcome':True,
        'classification':'LOCAL_TAS','frame_legal':False,'host_denominator_eligible':False,
        'description':d,'closure_outcome':public,
        'semantics':{'zone':case['zone'],'ell2':'UNSUPPLIED','constructor_ell2_placeholder':'0 UNINTERPRETED',
                     'adapter_m_N_placeholders':[1,0],'REP_EC_history':'UNSUPPLIED'},
        'native':native,'formal_pump':pump,'whole_H':'NOT_COMPUTED',
        'support':{'allowed_input_count':len(case['allowed_support']),'allowed_distinct_count':len(allowed),
                   'observed_union_count':len(support),'union_exact':complete,
                   'observed_bounds':[min(x for x,y in support),max(x for x,y in support),min(y for x,y in support),max(y for x,y in support)] if support else None,
                   'whole_support_subset_allowed':support<=allowed if complete else None,
                   'unexpected_observed_sites':sorted(support-allowed)},
        'validator_scope':'separate graph replay using shared physical core, not independent physical semantics',
        'scope':'Local finite TAS only; no frozen REP/EC/Case3 or live-gate conclusion.'}


def main(argv=None):
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--host',choices=['H0'],action='append',default=[])
    p.add_argument('--fixture',action='append',default=[])
    p.add_argument('--local-interface',action='append',default=[])
    p.add_argument('--relaxed-description',action='append',default=[])
    p.add_argument('--relaxed-fixture',action='append',default=[])
    p.add_argument('--known-escape',action='append',default=[])
    p.add_argument('--registered-diagnostics',action='store_true')
    p.add_argument('--local-tas',action='append',default=[])
    p.add_argument('--zone-history-fixture',action='append',default=[])
    p.add_argument('--zone-resume')
    p.add_argument('--finite-d-fixture',action='append',default=[])
    p.add_argument('--realization-preflight',action='append',default=[],help='case3-ledger-host/1 fixture; writes preflight-NN.json')
    p.add_argument('--finite-d-cpu-budget',type=float,default=540)
    p.add_argument('--finite-d-words')
    p.add_argument('--finite-d-supply-displayed',action='store_true')
    p.add_argument('--finite-d-supplied-only',action='store_true')
    p.add_argument('--finite-d-supply-labels',help='comma-separated displayed_first_h_words labels to supply (default all)')
    p.add_argument('--finite-d-prior',action='append',default=[])
    p.add_argument('--zone-node-cap',type=int,default=100000)
    p.add_argument('--zone-word-cap',type=int,default=16)
    p.add_argument('--zone-seconds',type=float,default=10)
    p.add_argument('--max-vectors',type=int,default=4)
    p.add_argument('--fixture-evidence');p.add_argument('--out',required=True)
    for name,default in [('path-cap',2000),('max-calls',50),('states-cap',5000),('edges-cap',25000),('tiles-cap',256)]:
        p.add_argument('--'+name,type=int,default=default)
    p.add_argument('--seconds',type=float,default=10);p.add_argument('--validation-seconds',type=float,default=15)
    a=p.parse_args(argv);out=Path(a.out)
    evidence=load_fixture_evidence(a.fixture_evidence)
    cases=[vertical_column() for host in a.host]
    for file in a.fixture:
        case=json.loads(Path(file).read_text());cases.extend(case.get('cases',[case]))
    interfaces=[json.loads(Path(f).read_text()) for f in a.local_interface]
    if a.known_escape and len(a.known_escape)!=len(a.relaxed_description):raise ValueError('one known escape metadata file per RELAXED description required')
    relaxed=[]
    for index,file in enumerate(a.relaxed_description):
        d=json.loads(Path(file).read_text());known=json.loads(Path(a.known_escape[index]).read_text()) if a.known_escape else None
        if known and known.get('description_sha256')!=hashlib.sha256(Path(file).read_bytes()).hexdigest():
            raise ValueError('known escape metadata description SHA mismatch')
        relaxed.append((d,None,known,[]))
    for file in a.relaxed_fixture:
        case=json.loads(Path(file).read_text())
        relaxed.append((_description(case),case.get('displayed_first_h_words',{'native':case['native_word']}),None,
                        [{'id':k,'word':_word(w),'base':'seed'} for k,w in case.get('escape_words',{}).items()]))
    local_models=[json.loads(Path(f).read_text()) for f in a.local_tas]
    if not(cases or interfaces or relaxed or local_models or a.registered_diagnostics or a.zone_history_fixture or a.finite_d_fixture or a.realization_preflight):p.error('at least one host/interface/RELAXED/local-TAS input required')
    ids=[case.get('id') for case in cases+interfaces+local_models]+['RELAXED:'+digest(d[0]) for d in relaxed]
    if any(not isinstance(i,str) or not i for i in ids) or len(ids)!=len(set(ids)):
        raise ValueError('distinct nonempty host IDs required')
    if out.exists() and any(out.iterdir()):raise ValueError('refusing nonempty output directory')
    out.mkdir(parents=True,exist_ok=True)
    if a.zone_resume and len(a.zone_history_fixture)!=1:raise ValueError('one zone host per resume')
    for index,file in enumerate(a.zone_history_fixture):
        case=json.loads(Path(file).read_text())
        checkpoint=json.loads(Path(a.zone_resume).read_text()) if a.zone_resume else None
        result=run_zone_history(case,checkpoint=checkpoint,node_cap=a.zone_node_cap,
            word_cap=a.zone_word_cap,seconds=a.zone_seconds,max_calls=a.max_calls,
            checkpoint_out=out/f'zone-checkpoint-{index:02d}.json')
        (out/f'zone-history-{index:02d}.json').write_text(json.dumps(snapshot(result),sort_keys=True)+'\n')
    for index,file in enumerate(a.realization_preflight):
        fx=json.loads(Path(file).read_text());model=load_case3_host(file)
        result=dict(realization_preflight(model,intended_leaves=fx.get('intended_leaves')),fixture=str(file),
                    fixture_sha256=hashlib.sha256(Path(file).read_bytes()).hexdigest())
        (out/f'preflight-{index:02d}.json').write_text(json.dumps(snapshot(result),sort_keys=True,indent=1,default=str)+'\n')
    for index,file in enumerate(a.finite_d_fixture):
        case=json.loads(Path(file).read_text())
        result=run_finite_d(case,node_cap=a.zone_node_cap,word_cap=a.zone_word_cap,seconds=a.zone_seconds,
                            cpu_budget=a.finite_d_cpu_budget,
                            word_range=tuple(int(x) for x in a.finite_d_words.split(':')) if a.finite_d_words else None,
                            supplied_words=({k:v for k,v in case.get('displayed_first_h_words',{}).items() if not a.finite_d_supply_labels or k in a.finite_d_supply_labels.split(',')} if a.finite_d_supply_displayed or a.finite_d_supplied_only else None),
                            discover=not a.finite_d_supplied_only,
                            prior=[json.loads(Path(f).read_text()) for f in a.finite_d_prior])
        compact=dict(compact_result(snapshot(result)),compaction={'list_limit':40,'text_limit':2000,'note':'lossy receipt; rerun regenerates full data'})
        (out/f'finite-d-{index:02d}.json').write_text(json.dumps(compact,sort_keys=True)+'\n')
    for index,case in enumerate(cases):
        result=run_host(case,path_cap=a.path_cap,max_calls=a.max_calls,states_cap=a.states_cap,
                        edges_cap=a.edges_cap,tiles_cap=a.tiles_cap,seconds=a.seconds,
                        validation_seconds=a.validation_seconds,fixture_test=evidence,
                        closure_out=out/f'host-{index:02d}-closure.json')
        (out/f'host-{index:02d}.json').write_text(json.dumps(snapshot(result),sort_keys=True,indent=2)+'\n')
    for index,case in enumerate(interfaces):
        (out/f'interface-{index:02d}.json').write_text(json.dumps(snapshot(local_interface(case,evidence)),sort_keys=True,indent=2)+'\n')
    for index,(d,words,known,escaped) in enumerate(relaxed):
        result=run_relaxed(d,fixture=evidence,path_cap=a.path_cap,max_calls=a.max_calls,max_vectors=a.max_vectors,named_words=words,
                           known_escape=known,escape_words=escaped)
        (out/f'relaxed-{index:02d}.json').write_text(json.dumps(snapshot(result),sort_keys=True,indent=2)+'\n')
    if a.registered_diagnostics:
        (out/'registered-202302.json').write_text(json.dumps(snapshot(registered_diagnostics(evidence)),sort_keys=True,indent=2)+'\n')
    for index,case in enumerate(local_models):
        result=run_local_tas(case,fixture=evidence,states_cap=a.states_cap,edges_cap=a.edges_cap,
            tiles_cap=a.tiles_cap,seconds=a.seconds,validation_seconds=a.validation_seconds,
            closure_out=out/f'local-tas-{index:02d}-closure.json')
        (out/f'local-tas-{index:02d}.json').write_text(json.dumps(snapshot(result),sort_keys=True,indent=2)+'\n')
    return 0


CASE3_HOST_SCHEMA='case3-ledger-host/1'
CASE3_HOST_FIELDS=('table_NESW','rank','seed','paths','designated_pairs','m','h','ell2','zone','K')


def load_case3_host(path,root=None):
    """One Case-3 realization host fixture (sim/fixtures/hosts/case3-ledger/*.json) as a flat model.

    A fixture either carries the full-table model itself or a `model_ref` to an
    existing host fixture, whose bytes must match `model_ref_sha256`. The
    'frame-table' adapter reads m/h/ell2/N from the referenced fixture's frame,
    rebuilds the flipped-L zone from m and N, and takes the fixture's own
    designated_pairs, else the first recorded source good call of each word.
    The returned dict is accepted by shift4_zs.system.
    """
    path=Path(path);root=Path(root) if root is not None else Path(__file__).resolve().parents[2]
    fx=json.loads(path.read_text())
    if fx.get('schema_version')!=CASE3_HOST_SCHEMA:raise ValueError('unsupported case3 host schema: '+str(fx.get('schema_version')))
    if 'model_ref' not in fx:
        model={k:fx[k] for k in CASE3_HOST_FIELDS if k in fx}
    else:
        data=(root/fx['model_ref']).read_bytes()
        if hashlib.sha256(data).hexdigest()!=fx['model_ref_sha256']:raise ValueError('case3 host reference hash mismatch: '+fx['id'])
        ref=json.loads(data);frame=ref.get('frame',{})
        if fx.get('model_ref_adapter')!='frame-table':raise ValueError('unknown case3 host adapter')
        model={k:ref[k] for k in ('table_NESW','rank','seed','paths')}
        for k in ('m','h','ell2'):model[k]=ref.get(k,frame.get(k))
        model['zone']=ref.get('zone') or {'kind':'flippedL','m':model['m'],'N':ref.get('N',frame.get('N'))}
        model['designated_pairs']=fx.get('designated_pairs') or {role:{'i':calls[0]['i'],'j':calls[0]['j'],'delta':calls[0]['delta']}
            for role,calls in (('old',ref.get('source_good_calls',{}).get('O')),('current',ref.get('source_good_calls',{}).get('P'))) if calls}
    if isinstance(model.get('zone'),dict) and 'kind' not in model['zone'] and 'box' in model['zone']:
        model['zone']=dict(model['zone'],kind='box')   # Source S69 models record a bare box
    missing=[k for k in ('table_NESW','rank','seed','paths','m','h','ell2','zone') if model.get(k) is None]
    if missing:raise ValueError('case3 host %s lacks %s'%(fx['id'],missing))
    model.update(id=fx['id'],scope=fx.get('scope'),provenance=fx.get('provenance',{'model_ref':fx.get('model_ref')}))
    return model


def case3_host_paths(directory=None):
    """Sorted fixture paths of the Case-3 ledger host directory."""
    directory=Path(directory) if directory is not None else Path(__file__).resolve().parents[2]/'sim/fixtures/hosts/case3-ledger'
    return sorted(directory.glob('*.json'))


def realization_preflight(model,*,intended_leaves=None,node_cap=300000,seconds=30,stage=True):
    """First failed legal-call field of a designed two-word host (flat model as returned by load_case3_host).

    Fields, in order; evaluation stops at the first failure:
      O_PATH, P_PATH       native_validation (positive simple full-seed chain) and first-h membership;
      COMMON_ELL           O and P have the same lowest ell edge (index, position, sign);
      OLD_PAIR:<f>, CURRENT_PAIR:<f>
                           observe.pair_fields of the designated pairs (Lemma 5.8 fields);
      OLD_CALL, CURRENT_CALL
                           history.call_at_complete_local_H over the local first-h family (scope
                           COMPLETE_LOCAL_H required), the leaf against intended_leaves
                           ({'old': 'P4', 'current': 'P8a'} etc.) when given, and complete literal
                           replay of the stored word; the old stored word must stop natively (P3
                           owner in its own prefix) when intended old leaf is P4;
      then the cutoff geometry (observe.cutoff_column_audit, aligned fork, typed contacts,
      LATE pairs of the old ray) is recorded without a pass/fail verdict.
    Local-H observations only; never actual complete H, fixed Section-6 calls or confinement."""
    from sim.mw17 import shift4_zs
    S=shift4_zs.system(model);O=_word(model['paths']['O']);P=_word(model['paths']['P'])
    out={'id':model.get('id'),'scope':'designed host; local first-h family only; not actual complete H','fields':{},'first_failed':None}
    f=out['fields']
    def fail(name,detail):
        out['first_failed']=name;out['first_failed_detail']=detail;return out
    for role,W in (('O',O),('P',P)):
        v=native_validation(S,W);h=observe._first_h_membership(S,W)
        f[role+'_PATH']={'validation':v,'first_h':h}
        if v['status']!='MATCH':return fail(role+'_PATH',v.get('checks'))
        if h['status']!='MATCH':return fail(role+'_PATH',h.get('reason'))
    gO,gP=engine.ell_glue(O,S.ell2),engine.ell_glue(P,S.ell2)
    same=gO is not None and gP is not None and gO['index']==gP['index'] and gO['sign']==gP['sign'] and O[gO['index']][0]==P[gP['index']][0] and O[gO['index']+1][0]==P[gP['index']+1][0]
    f['COMMON_ELL']={'old':gO,'current':gP,'holds':same}
    if not same:return fail('COMMON_ELL',f['COMMON_ELL'])
    pairs=model.get('designated_pairs',{})
    for role,W,key in (('old',O,'OLD_PAIR'),('current',P,'CURRENT_PAIR')):
        pr=pairs.get(role)
        if pr is None:return fail(key,'no designated pair')
        r=observe.pair_fields(S,W,pr['i'],pr['j']);f[key]=r
        if r['first_failed']:return fail(key+':'+r['first_failed'],r['fields'])
    certs={}
    for role,W,key in (('old',O,'OLD_CALL'),('current',P,'CURRENT_CALL')):
        pr=dict(pairs[role]);pr['delta']=tuple(pr['delta'])
        c,log,added=history.call_at_complete_local_H(S,W,pr,[O,P],node_cap=node_cap,seconds=seconds)
        row={'leaf':c.get('leaf'),'reason':c.get('reason'),'k':c.get('k'),'call_scope':c.get('call_scope'),
             'Rplus_size':c.get('Rplus_size'),'Splus_size':c.get('Splus_size'),'family_log':log,'added_words':len(added),
             'P3_hits_seed_or_prefix':c.get('P3_hits_seed_or_prefix'),'z_Q':c.get('z_Q')}
        f[key]=row;certs[role]=c
        if c.get('call_scope')!='COMPLETE_LOCAL_H':return fail(key+':SCOPE',row['call_scope'])
        want=(intended_leaves or {}).get(role)
        if want and c.get('leaf')!=want:return fail(key+':LEAF',{'intended':want,'measured':c.get('leaf'),'reason':c.get('reason')})
        if 'E' in c:
            rp=replay_literal(S.physical_system,c['E']);row['replay_complete']=rp['stop'] is None;row['stored_tiles']=len(c['E'])
            if role=='old':
                loop=observe.native_loop(c['E'],c['z'],pairs['old']['j']);row['native_loop']=None if loop is None else {k:loop[k] for k in ('owner_index','native','closed','simple')}
                if want=='P4' and not (loop and loop['native'] and loop['simple']):return fail('OLD_CALL:NATIVE_P3_LOOP',row['native_loop'])
            if not row['replay_complete']:return fail(key+':REPLAY',rp['stop'])
    c=certs['old'];F=c['E']
    fork=observe.aligned_geometric_fork(S,P,F);out['fork']=fork
    cons=observe.typed_contacts(S,P,F,fork.get('delta') or 0);out['postfork_typed_contacts']=cons
    out['global_last_contact']=max(cons) if cons else None
    out['cutoff_columns']=observe.cutoff_column_audit(S,P,F,pairs['old']['j'],certs['current']['k'])
    oc=out['cutoff_columns'];out['old_ray']=observe.old_ray_crossings(P,oc['old_col2'],oc['old_y'],out['global_last_contact'][0] if cons else len(P),fork.get('eps',1))
    if stage:out['stage']=_preflight_stage(S,O,P,certs,cons,node_cap=node_cap,seconds=seconds)
    return out


def _preflight_stage(S,O,P,certs,contacts,*,node_cap,seconds):
    """Stage terminals after legal old/current calls (local scope): old replay alpha, P compatible
    with alpha (else T3), current replay from alpha and P after it, splice closure of {O,P} with the
    F_O and F_P prefixes and the old/current family members among its words (T2 witnesses),
    history.earlier_compatible_word over local H (T1), and the two-contact lenses B prec P."""
    from sim.mw17 import splice_closure
    co,cc=certs['old'],certs['current']
    rp=replay_literal(S.physical_system,co['E']);alpha=rp['assembly'];F_O=rp['retained_word']
    st={'P_compatible_with_alpha_O':observe._compatible(S,alpha,P)}
    rc=replay_literal(S.physical_system,cc['E'],initial=alpha);F_P=rc['retained_word']
    st.update(current_replay_stop=rc['stop'],current_retained=len(F_P),current_stored=len(cc['E']),
              P_compatible_after_current_replay=observe._compatible(S,rc['assembly'],P))
    closed=splice_closure.close(S,{'O':O,'P':P},prefixes={'F_O':F_O,'F_P':F_P},word_cap=400,round_cap=16,seconds=seconds)
    words={k:_word(w) for k,w in closed.get('words',{}).items()}
    gO,gP=engine.ell_glue(O,S.ell2),engine.ell_glue(P,S.ell2)
    famO=engine.candidate_family(S,list(words.values()),co['E'],co['z'],co['k'],gO,gO['sign'])[0]
    famP=engine.candidate_family(S,list(words.values()),cc['E'],cc['z'],cc['k'],gP,gP['sign'])[0]
    st['closure']={'status':closed['status'],'reason':closed.get('cap_reason',closed.get('reason')),'words':closed.get('word_count',len(words)),
                   'old_family_members':[k for k,w in words.items() if any(w==Y for Y,r in famO)],
                   'current_family_members':[k for k,w in words.items() if any(w==Y for Y,r in famP)]}
    status,w,stats=history.earlier_compatible_word(S,P,alpha,exclude=[O],node_cap=node_cap,seconds=seconds)
    st['T1']={'status':status,'stats':{k:v for k,v in stats.items() if k!='per_t'} if isinstance(stats,dict) else stats,
              'word_tiles':None if w is None else len(w),
              'first_difference':None if w is None else next((n for n in range(min(len(w),len(P))) if tuple(w[n][0])!=tuple(P[n][0]) or w[n][1]!=P[n][1]),None)}
    st['lenses']=[l for l in splice_closure.two_contact_lenses(S,P,F_O,contacts,alpha)]
    terminals=[]
    if not st['P_compatible_with_alpha_O']:terminals.append('T3_OLD_REPLAY_CONFLICT')
    if not st['P_compatible_after_current_replay']:terminals.append('CURRENT_REPLAY_BLOCKS_P')
    if st['closure']['old_family_members']:terminals.append('T2_OLD_FAMILY_MEMBER')
    if st['closure']['current_family_members']:terminals.append('T2_CURRENT_FAMILY_MEMBER')
    if status=='FOUND' and stats.get('order_H_W_first'):terminals.append('T1_EARLIER_COMPATIBLE')
    if any(l.get('precedes_P') and l.get('compatible') for l in st['lenses']):terminals.append('T1_LENS')
    st['terminals']=terminals
    st['stage_survives_local']=not terminals and status=='EXHAUSTED' and closed['status']=='COMPLETE'
    return st


if __name__=='__main__':
    raise SystemExit(main())
