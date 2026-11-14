"""Unfiltered post-cutoff index windows and six-condition failure witnesses.

No REP catalog, selection or raw enclosing call runs. Native-positive O makes
the existing six_properties positivity guard redundant to printed condition5.
Visibility is whole-O, cached once per edge; no fork-window clipping of rays.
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
from . import engine,hosts,harness,observe,choice_rank_zp as ranking,rep_choice_zo3 as choices
from ..results import digest,snapshot

ZQ_MANIFEST_SHA='2fe44a24d1b103dd1a0332d6c69675fb250d362282bceb8319a156a7792f0368'


def candidate_indices(c,upper):
    """All integer pairs before ANY of the six predicates; OR means j>c."""
    for j in range(upper+1):
        for i in range(j):
            if c<i or c<j:yield i,j


def edge(S,A,n,*,visibility=False):
    if n<0 or n+1>=len(A):return {'status':'NO_GROWN_EDGE','edge_index':n}
    a,b=A[n:n+2];direction=engine.heading(a[0],b[0]);horizontal=direction in ('E','W')
    label=S.port(a[1],direction);receiver=S.port(b[1],engine.OPP[direction])
    out={'status':'PRESENT','edge_index':n,'tile_indices':[n,n+1],'tiles':[a,b],
        'direction':direction,'sender_label':label,'receiver_label':receiver,
        'strength':S.physical_system.bond_strength(a[1],b[1],'NESW'.index(direction))}
    if visibility:
        out['whole_path_visible']=engine.visible(A,n) if horizontal else False
        out['whole_path_lower_hiders']=engine.ray_hit(a[0][0]+b[0][0],a[0][1],A) if horizontal else []
    return out


def first_failure(S,O,i,j,cache,g):
    """Printed order1..6, stopping at the first false condition."""
    pi,pj=O[i][0],O[j][0];dx,dy=engine.sub(pj,pi);eps=g['sign']
    if eps*(2*pi[0]-S.ell2)<=0:return 1,{'tile_indices':[i],'sender':pi,'ell2':S.ell2,'epsilon':eps}
    if abs(dx)<3*S.m:return 2,{'tile_indices':[i,j],'senders':[pi,pj],'dx':dx,'absolute_dx':abs(dx),'required':3*S.m}
    if eps*dx<=0:return 3,{'tile_indices':[i,j],'senders':[pi,pj],'dx':dx,'epsilon_dx':eps*dx}
    expected='E' if eps>0 else 'W';bad=[cache[n] for n in (i,j) if cache[n]['direction']!=expected or not cache[n]['whole_path_visible']]
    if bad:return 4,{'edge_indices':[e['edge_index'] for e in bad],'required_direction':expected,'offending_edges':bad}
    if cache[i]['sender_label']!=cache[j]['sender_label']:
        return 5,{'edge_indices':[i,j],'edges':[cache[i],cache[j]],'actual_interacting_labels':[cache[i]['sender_label'],cache[j]['sender_label']]}
    if abs(dy)>3*S.m:return 6,{'tile_indices':[i,j],'senders':[pi,pj],'dy':dy,'absolute_dy':abs(dy),'required':3*S.m}
    return 0,{'status':'LEGAL_SIX_PROPERTIES_AT_FROZEN_ELL','tile_indices':[i,j]}


def tile_comparison(S,a,b):
    return {'left':a,'right':b,'position_equal':a[0]==b[0],
        'fulltype_equal':observe._type_equal(S,a[1],b[1]),
        'positioned_fulltile_equal':a[0]==b[0] and observe._type_equal(S,a[1],b[1])}


def edge_comparison(S,left,right):
    out={'copied':left,'native':right}
    if left['status']!='PRESENT' or right['status']!='PRESENT':return dict(out,status='UNSUPPLIED_EDGE_NOT_PRESENT')
    return dict(out,status='MEASURED',directed_geometry_equal=[n[0] for n in left['tiles']]==[n[0] for n in right['tiles']],
        positioned_fulltype_edge_equal=all(a[0]==b[0] and observe._type_equal(S,a[1],b[1]) for a,b in zip(left['tiles'],right['tiles'])),
        direction_equal=left['direction']==right['direction'],sender_glue_equal=left['sender_label']==right['sender_label'],
        receiver_glue_equal=left['receiver_label']==right['receiver_label'],strength_equal=left['strength']==right['strength'])


def load_host(root,label):
    if label=='91b':
        S,words,binding=choices.load(root);path=root/'sim/validation/check-zo3/old.json.gz';data=path.read_bytes()
        if hashlib.sha256(data).hexdigest()!=ranking.ZO3_PINS['old']:raise ValueError('old reference artifact pin mismatch')
        old=json.loads(gzip.decompress(data))
        if old['binding']!=binding:raise ValueError('old reference context mismatch')
        sources={(m['i'],m['j']):choices.normalize_cert(g['representative_certificate']) for g in old['groups'].values() for m in g['members']}
    else:
        name='s62_t1_private_tail.json' if label=='T1' else 's62_t2_prefix_hit.json';path=root/'sim/fixtures/hosts'/name;data=path.read_bytes()
        if hashlib.sha256(data).hexdigest()!=ranking.SOURCE_FIXTURE_PINS[name]:raise ValueError('S62 literal fixture pin mismatch')
        fixture=json.loads(data);S=harness.from_json(hosts._description(fixture));words={k:hosts._word(fixture['paths'][k]) for k in ('O','P','V')}
        sources={(c['i'],c['j']):c for c in fixture['source_good_calls']['O']}
    return S,words,sources,{'path':str(path.relative_to(root)),'sha256':hashlib.sha256(data).hexdigest()}


def grown_tile_ledger(S,O,P,E,row):
    pair=row['chosen_old_pair'];j,c=pair['j'],pair['k'];dP=row['original_fork']['current_index'];source=row['first_P_conflict']
    if j+1>=len(E):return {'status':'UNSUPPLIED_NO_FIRST_GROWN_COPY_TILE'}
    tile=E[j+1];indices=[n for n,(p,t) in enumerate(P) if p==tile[0] and not observe._type_equal(S,t,tile[1])]
    birth=source.get('actual_birth') or {}
    matches=birth.get('E_request_index')==j+1 and tuple(source.get('position',()))==tile[0] and observe._type_equal(S,source.get('owner_type'),tile[1])
    return {'status':'MEASURED','E_copy_tile_index':j+1,'grown_tile':tile,
        'conflicting_P_indices':indices,'distance_to_original_P_fork':[dP-a for a in indices],
        'accepted_first_P_conflict_index':source.get('P_index'),'accepted_GROW_evidence':source.get('actual_birth'),
        'GROW_identity_matches_accepted_zq':matches,
        'tile_vs_first_native_postcut_tile':tile_comparison(S,tile,O[c+1]),
        'copied_incoming_vs_native_cutoff_edge':edge_comparison(S,edge(S,E,j),edge(S,O,c)),
        'copied_outgoing_vs_first_postcut_edge':edge_comparison(S,edge(S,E,j+1),edge(S,O,c+1)),
        'scope':'absolute positions/fulltypes; missing grown outgoing edge is not replaced by an excluded proposal'}


def run(root,target,*,seconds=60,checkpoint=None):
    root=Path(root);target=Path(target);started=time.process_time();mp=root/'sim/validation/check-zq/manifest.json';data=mp.read_bytes()
    if hashlib.sha256(data).hexdigest()!=ZQ_MANIFEST_SHA:raise ValueError('accepted zq manifest pin mismatch')
    manifest=json.loads(data);relative='sim/validation/check-zq/direct.json';raw=(root/relative).read_bytes();pin=manifest['files'][relative]
    if len(raw)!=pin['bytes'] or hashlib.sha256(raw).hexdigest()!=pin['sha256']:raise ValueError('accepted zq receipt pin mismatch')
    zq=json.loads(raw)
    if zq['status']!='MATCH':raise ValueError('zq receipt is not accepted MATCH')
    selected=[r for r in zq['rows'] if r['first_P_conflict']['status']=='CONFLICT' or r['rule']=='latest_cutoff']
    out={'status':'UNKNOWN_IN_PROGRESS','input':{'manifest_sha256':ZQ_MANIFEST_SHA,'receipt_sha256':pin['sha256']},
        'host_summaries':{},'datasets':{},'raw_calls_executed':0,'full_REP_catalogs_executed':0,
        'scope':'unfiltered requested integer windows; no returned-leaf inference from a legal pair'}
    def save():
        out['cpu_seconds']=time.process_time()-started
        if checkpoint:checkpoint(out)
    paths=[target.with_name(target.stem+'-'+host+'-'+kind+'.tsv') for host in ('91b','T1','T2') for kind in ('candidates','summary')]
    if any(p.exists() for p in paths):raise ValueError('refusing existing output table overwrite')
    save()
    for label in ('91b','T1','T2'):
        S,words,sources,host_pin=load_host(root,label);O,P=words['O'],words['P'];native=hosts.native_validation(S,O)
        if native['status']!='MATCH':raise ValueError('original O not positive/native')
        hrows=[r for r in selected if r['host']==label];dO=hrows[0]['original_fork']['older_index'];upper=min(dO,len(O)-2)
        g=engine.ell_glue(O,S.ell2);cache={n:edge(S,O,n,visibility=True) for n in range(upper+1)}
        cuts=sorted({r['chosen_old_pair']['k'] for r in hrows});path=target.with_name(target.stem+'-'+label+'-candidates.tsv')
        out['host_summaries'][label]={'source':host_pin,'original_native':native,'original_fork_index':dO,
            'candidate_upper_index':upper,'rows':[],'wholepath_visibility_scope':'complete original O, including hiders beyond fork'}
        with path.open('w',newline='') as handle:
            writer=csv.DictWriter(handle,['host','cutoff','rule_aliases','selected_old_pairs','i','j','i_after_cutoff','both_after',
                'straddling','first_failed_condition','failing_indices','witness'],delimiter='\t');writer.writeheader()
            for c in cuts:
                aliases=[r['rule'] for r in hrows if r['chosen_old_pair']['k']==c]
                old_pairs=[dict(rule=r['rule'],**r['chosen_old_pair']) for r in hrows if r['chosen_old_pair']['k']==c]
                counts=Counter();legal_classes=Counter();seen=0;complete=True;first={}
                for i,j in candidate_indices(c,upper):
                    if time.process_time()-started>=seconds:complete=False;break
                    failed,witness=first_failure(S,O,i,j,cache,g);seen+=1;counts[str(failed) if failed else 'LEGAL']+=1
                    if not failed:legal_classes['both_after' if i>c else 'straddling']+=1
                    if str(failed) not in first:first[str(failed)]={'i':i,'j':j,'witness':witness}
                    writer.writerow({'host':label,'cutoff':c,'rule_aliases':','.join(aliases),'selected_old_pairs':json.dumps(snapshot(old_pairs),separators=(',',':')),
                        'i':i,'j':j,'i_after_cutoff':i>c,'both_after':i>c,'straddling':i<=c<j,
                        'first_failed_condition':failed or 'LEGAL',
                        'failing_indices':json.dumps(witness.get('edge_indices',witness.get('tile_indices'))),
                        'witness':json.dumps(snapshot(witness),separators=(',',':'))})
                expected=sum(j for j in range(max(0,c+1),upper+1))
                out['datasets'][label+':'+str(c)]={'host':label,'cutoff':c,'upper':upper,'rule_aliases':aliases,
                    'status':'COMPLETE' if complete else 'UNKNOWN_CPU_CAP','candidate_count':seen,'expected_unfiltered_count':expected,
                    'first_failure_counts':dict(counts),'legal_by_index_class':dict(legal_classes),'first_witness_per_failure':first,
                    'failure_semantics':'FIRST_FALSE_IN_PRINTED_ORDER, not a claim that later conditions hold',
                    'scope':'0<=i<j<=upper AND (c<i OR c<j), no six-predicate or OURS index prefilter'};save()
                if not complete:break
        out['host_summaries'][label]['candidate_table']={'path':str(path),'bytes':path.stat().st_size,'sha256':hashlib.sha256(path.read_bytes()).hexdigest()}
        for row in hrows:
            pair=row['chosen_old_pair'];i,j=pair['i'],pair['j'];source=sources[i,j]
            if pair['leaf']!='P4' or pair['k']!=j:raise ValueError('this first-copy diagnostic requires the accepted P4 k=j scope')
            E=source['E'] if label=='91b' else [engine.pump_word(O,i,j,n) for n in range(source['Q_tiles'])]
            if digest(E)!=row['E_sha256'] or E!=[engine.pump_word(O,i,j,n) for n in range(len(E))]:raise ValueError('accepted old E/pump identity mismatch')
            if label!='91b' and digest([[p[0],p[1],t] for p,t in E])!=source['Q_sha256']:raise ValueError('source Q hash mismatch')
            out['host_summaries'][label]['rows'].append({'rule':row['rule'],'selected_old_pair':pair,
                'selection_tags':(['BLOCKED'] if row['first_P_conflict']['status']=='CONFLICT' else [])+(['LATEST_CUTOFF_SUBSET'] if row['rule']=='latest_cutoff' else []),
                'dataset':label+':'+str(pair['k']),'first_copy':grown_tile_ledger(S,O,P,E,row)})
        summary_path=target.with_name(target.stem+'-'+label+'-summary.tsv')
        with summary_path.open('w',newline='') as handle:
            writer=csv.DictWriter(handle,['host','rule','latest_subset','i_O','j_O','c_O','dataset','GROW_E_index','conflict_P_indices',
                'distance_fork_minus_P','tile_position_equal','tile_fulltype_equal','incoming_geometry_equal','incoming_fulltype_edge_equal',
                'incoming_sender_glue_equal','outgoing_comparison_status','outgoing_geometry_equal','outgoing_fulltype_edge_equal',
                'outgoing_sender_glue_equal'],delimiter='\t');writer.writeheader()
            for row in out['host_summaries'][label]['rows']:
                p=row['selected_old_pair'];f=row['first_copy'];tile=f.get('tile_vs_first_native_postcut_tile',{});a=f.get('copied_incoming_vs_native_cutoff_edge',{});b=f.get('copied_outgoing_vs_first_postcut_edge',{})
                writer.writerow({'host':label,'rule':row['rule'],'latest_subset':'LATEST_CUTOFF_SUBSET' in row['selection_tags'],
                    'i_O':p['i'],'j_O':p['j'],'c_O':p['k'],'dataset':row['dataset'],'GROW_E_index':f.get('E_copy_tile_index'),
                    'conflict_P_indices':json.dumps(f.get('conflicting_P_indices')),'distance_fork_minus_P':json.dumps(f.get('distance_to_original_P_fork')),
                    'tile_position_equal':tile.get('position_equal'),'tile_fulltype_equal':tile.get('fulltype_equal'),
                    'incoming_geometry_equal':a.get('directed_geometry_equal'),'incoming_fulltype_edge_equal':a.get('positioned_fulltype_edge_equal'),
                    'incoming_sender_glue_equal':a.get('sender_glue_equal'),
                    'outgoing_comparison_status':b.get('status'),'outgoing_geometry_equal':b.get('directed_geometry_equal'),'outgoing_fulltype_edge_equal':b.get('positioned_fulltype_edge_equal'),
                    'outgoing_sender_glue_equal':b.get('sender_glue_equal')})
        out['host_summaries'][label]['summary_table']={'path':str(summary_path),'bytes':summary_path.stat().st_size,'sha256':hashlib.sha256(summary_path.read_bytes()).hexdigest()};save()
        if any(v['status']!='COMPLETE' for v in out['datasets'].values()):break
    complete=len(out['host_summaries'])==3 and all(v['status']=='COMPLETE' and v['candidate_count']==v['expected_unfiltered_count'] for v in out['datasets'].values())
    out['counts']={'selected_rule_rows':sum(len(h['rows']) for h in out['host_summaries'].values()),
        'blocked_source_rows':sum('BLOCKED' in r['selection_tags'] for h in out['host_summaries'].values() for r in h['rows']),
        'latest_subset_rows':sum('LATEST_CUTOFF_SUBSET' in r['selection_tags'] for h in out['host_summaries'].values() for r in h['rows']),
        'distinct_host_cutoff_windows':len(out['datasets']),'candidate_rows':sum(v['candidate_count'] for v in out['datasets'].values())}
    out['requested_coverage']={'selected_rule_rows':15,'blocked_source_rows':15,'latest_subset_rows':3,'distinct_host_cutoff_windows':6}
    coverage=all(out['counts'][k]==v for k,v in out['requested_coverage'].items())
    grows=all(r['first_copy'].get('GROW_identity_matches_accepted_zq') is True for h in out['host_summaries'].values() for r in h['rows'])
    out['status']='MATCH' if complete and grows and coverage else 'UNKNOWN_INCOMPLETE' if not complete else 'MISMATCH_GROW_IDENTITY' if not grows else 'MISMATCH_REQUESTED_COVERAGE';save();return out


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--out',required=True);p.add_argument('--seconds',type=float,default=60);p.add_argument('--wall-seconds',type=float,default=120);a=p.parse_args()
    target=Path(a.out)
    if target.exists():raise ValueError('refusing receipt overwrite')
    target.parent.mkdir(parents=True,exist_ok=True);root=Path(__file__).resolve().parents[2]
    identity={'source_commit':subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip(),'driver_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    def save(v):target.write_text(json.dumps(snapshot(dict(v,**identity)),sort_keys=True,indent=2)+'\n')
    def stop(signum,frame):raise RuntimeError('UNKNOWN_WALL_DEADLINE')
    signal.signal(signal.SIGALRM,stop);signal.setitimer(signal.ITIMER_REAL,a.wall_seconds)
    try:value=run(root,target,seconds=a.seconds,checkpoint=save)
    except (ValueError,KeyError,TypeError,RuntimeError,AssertionError,IndexError,MemoryError) as error:
        value=json.loads(target.read_text()) if target.exists() else {};value.update(status='UNKNOWN',error=type(error).__name__+': '+str(error));save(value);raise
    finally:signal.setitimer(signal.ITIMER_REAL,0)
    save(value)


if __name__=='__main__':main()
