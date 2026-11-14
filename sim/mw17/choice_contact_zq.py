"""Index-framed fork/contact report for the accepted 27 zp selections.

No REP catalog or Lemma5.10 call runs. Old P4 references are rehydrated from
accepted certificates or exact pump formulas, hash-bound, then replayed once
per unique selected old pair using the shared physical core.
"""
import argparse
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
from ..core import replay_literal
from ..results import digest,snapshot

ZP_MANIFEST_SHA='32ed5a3c144132093052fe640129d2b564a92871e8677fba101a6340ef20ebf3'


def relation(index,reference):
    if index is None or reference is None:return None
    return 'BEFORE' if index<reference else 'AT' if index==reference else 'AFTER'


def original_fork(S,O,P):
    go,gp=engine.ell_glue(O,S.ell2),engine.ell_glue(P,S.ell2)
    if not go or not gp:return {'status':'UNSUPPLIED','reason':'no actual selected ell edge'}
    # Empty retained words are expressly UNSUPPLIED; only original fields are
    # consumed. No artificial old/current installed reference is constructed.
    side=observe.side_relation(S,{'O':O,'P':P,'old_F':[],'current_F':[],
        'f':go['index'],'p':gp['index']},internal_computation=True)
    original=side.get('original') or {};selected=side.get('selected_ell',{})
    checks=selected.get('original_checks',{})
    bound=selected.get('bound_to_supplied_anchors') is True and checks.get('same_positioned_fulltype_endpoints') is True
    valid=bound and original.get('physical_identity_unambiguous') is True and original.get('status')=='TYPE_PRIORITY'
    return {'status':'MATCH' if valid else 'UNSUPPLIED','older_index':original.get('older_divergence_index'),
        'current_index':original.get('current_divergence_index'),'kind':original.get('status'),
        'older_tile':original.get('older_tile'),'current_tile':original.get('current_tile'),
        'type_ranks':original.get('type_ranks'),'selected_ell':selected,
        'old_witness_window':side.get('original_witness',{}).get('three_tile_window_indices'),
        'scope':'first original positioned-fulltype difference after actual aligned selected ell; retained comparison unconsumed'}


def first_P_conflict(S,P,E,replay,j_old,fork_P):
    """P chronology, all E/F memberships, and first GROW ownership separately."""
    alpha=replay['assembly'];retained=replay['retained_word'];births={};ordinal=0
    for event in replay['events']:
        if event['action']=='GROW':
            pos=tuple(event['position'])
            if pos not in births:births[pos]={'E_request_index':event['index'],'growth_ordinal':ordinal,
                'requested_type':event['requested_type']}
            ordinal+=1
    for a,(pos,t) in enumerate(P):
        owner=alpha.get(pos)
        if owner is None or observe._type_equal(S,t,owner):continue
        memberships=[]
        for e,(q,u) in enumerate(E):
            if q==pos and observe._type_equal(S,u,owner):memberships.append({'E_index':e,
                'origin':'NATIVE_O_PREFIX' if e<=j_old else 'PUMPED_COPY',
                'original_O_index':e if e<=j_old else None})
        F_indices=[n for n,(q,u) in enumerate(retained) if q==pos and observe._type_equal(S,u,owner)]
        return {'status':'CONFLICT','P_index':a,'P_index_vs_original_P_fork':relation(a,fork_P),
            'position':pos,'P_type':t,'owner_type':owner,
            'P_full_NESW':[S.types[t][d] for d in 'NESW'],'owner_full_NESW':[S.types[owner][d] for d in 'NESW'],
            'owner_is_seed':pos in S.seed,'E_memberships':memberships,'retained_F_indices':F_indices,
            'actual_birth':None if pos in S.seed else births.get(pos),
            'owner_E_index_ambiguous':len(memberships)!=1,
            'index_scope':'E index after j is a copied-reference index, not an original-O chronology index'}
    return {'status':'NONE','P_index':None,'P_index_vs_original_P_fork':None,'scope':'no full-P mismatch with this exact older replay assembly'}


def cutoff_inventory(rows,fork_O):
    if fork_O is None:return {'status':'UNSUPPLIED','reason':'original fork undefined'}
    fields=lambda r:{k:r[k] for k in ('i','j','k','leaf')}
    return {'status':'SCANNED_ACCEPTED_GOOD_LIST','max_good_cutoff':max((r['k'] for r in rows),default=None),
        'exists_good_cutoff_strictly_after_original_fork':any(r['k']>fork_O for r in rows),
        'good_cutoffs_after_fork':[fields(r) for r in rows if r['k']>fork_O],
        'good_cutoffs_at_fork':[fields(r) for r in rows if r['k']==fork_O],
        'scope':'accepted good choices only, with their host-specific completeness provenance'}


def run(root,*,seconds=60,checkpoint=None):
    root=Path(root);started=time.process_time();manifest_path=root/'sim/validation/check-zp/manifest.json'
    manifest_data=manifest_path.read_bytes()
    if hashlib.sha256(manifest_data).hexdigest()!=ZP_MANIFEST_SHA:raise ValueError('accepted zp manifest SHA mismatch')
    manifest=json.loads(manifest_data);inputs={};rows=[]
    out={'status':'UNKNOWN_IN_PROGRESS','rows':rows,'input_manifest_sha256':hashlib.sha256(manifest_data).hexdigest(),
        'inputs':inputs,'unique_old_replays':0,'raw_calls_executed':0,'scope':'27 accepted finite-H3 selector outcomes; no new choice classification or conjecture assumed'}
    def save():
        out['cpu_seconds']=time.process_time()-started
        if checkpoint:checkpoint(out)
    def accepted(name):
        relative='sim/validation/check-zp/'+name;data=(root/relative).read_bytes();expected=manifest['files'][relative]
        if len(data)!=expected['bytes'] or hashlib.sha256(data).hexdigest()!=expected['sha256']:raise ValueError('accepted zp receipt pin mismatch: '+name)
        inputs[name]={'path':relative,'sha256':expected['sha256']};return json.loads(data)
    save()
    for label,name,fixture_name in (('91b','91b-r1.json',None),('T1','T1-r1.json','s62_t1_private_tail.json'),('T2','T2.json','s62_t2_prefix_hit.json')):
        zp=accepted(name)
        if zp['status'] not in ('MEASURED','MEASURED_LISTED_GOOD_AND_RULES'):raise ValueError('zp source receipt is not an accepted completed measurement')
        if label=='91b':
            S,words,binding=choices.load(root);old_path=root/'sim/validation/check-zo3/old.json.gz';data=old_path.read_bytes()
            if hashlib.sha256(data).hexdigest()!=ranking.ZO3_PINS['old']:raise ValueError('accepted old certificate pin mismatch')
            old=json.loads(gzip.decompress(data))
            if old['binding']!=binding:raise ValueError('old certificate context mismatch')
            inputs['91b_old_certificates']={'sha256':hashlib.sha256(data).hexdigest(),'path':str(old_path.relative_to(root))}
            by_pair={}
            for key,g in old['groups'].items():
                for member in g['members']:by_pair[member['i'],member['j']]=choices.normalize_cert(g['representative_certificate'])
        else:
            path=root/'sim/fixtures/hosts'/fixture_name;data=path.read_bytes()
            if hashlib.sha256(data).hexdigest()!=ranking.SOURCE_FIXTURE_PINS[fixture_name] or zp['fixture_sha256']!=hashlib.sha256(data).hexdigest():
                raise ValueError('S62 source/accepted fixture mismatch')
            fixture=json.loads(data);S=harness.from_json(hosts._description(fixture));words={k:hosts._word(fixture['paths'][k]) for k in ('O','P','V')}
            by_pair={(c['i'],c['j']):c for c in fixture['source_good_calls']['O']}
            inputs[fixture_name]={'sha256':hashlib.sha256(data).hexdigest(),'path':str(path.relative_to(root))}
        O,P=words['O'],words['P'];fork=original_fork(S,O,P)
        if fork['status']!='MATCH':raise ValueError('fixed host original TYPE_PRIORITY/ell binding not established: '+label)
        inventory=cutoff_inventory(zp['tables']['old']['choices'],fork['older_index']);cache={}
        choice_rows={r['id']:r for r in zp['tables']['old']['choices']}
        for rule in ranking.RULES:
            if time.process_time()-started>=seconds:out['cap_reason']='CPU_CAP';save();return out
            selected=zp['rules'][rule]['selected_ids'];selected_old=choice_rows[selected[0]];key=selected_old['i'],selected_old['j']
            if key not in cache:
                source=by_pair[key]
                if selected_old['leaf']!='P4':raise ValueError('native-prefix/copy attribution requires accepted P4 reference')
                if tuple(selected_old['delta'])!=engine.sub(O[key[1]][0],O[key[0]][0]):raise ValueError('selected old displacement mismatches original indices')
                if label=='91b':E=source['E']
                else:
                    if ranking.source_leaf_kind(source['leaf'])!='P4':raise ValueError('P4 pump rehydration requires source P4')
                    if not 0<source['Q_tiles']<=20000:raise ValueError('P4 rehydration word cap')
                    E=[engine.pump_word(O,key[0],key[1],n) for n in range(source['Q_tiles'])]
                    if digest([[p[0],p[1],t] for p,t in E])!=source['Q_sha256']:raise ValueError('rehydrated source Q hash mismatch')
                if digest(E)!=selected_old['E_sha256']:raise ValueError('accepted selected E hash mismatch')
                if len(E)<key[1]+1:raise ValueError('P4 reference does not contain its complete original cutoff prefix')
                if E!=[engine.pump_word(O,key[0],key[1],n) for n in range(len(E))]:
                    raise ValueError('P4 native-prefix/periodic-copy identity mismatch')
                native=hosts.native_validation(S,E)
                if native['status']!='MATCH':raise ValueError('old reference is not a native full-seed path')
                replay=replay_literal(S.physical_system,E)
                if replay['stop'] is not None or len(replay['retained_word'])!=len(E):raise ValueError('old reference not fully grown in fresh shared-core replay')
                cache[key]=(E,replay,native);out['unique_old_replays']+=1
            E,replay,native=cache[key];conflict=first_P_conflict(S,P,E,replay,key[1],fork['current_index'])
            expected=zp['rules'][rule];matches=(conflict['status']=='CONFLICT') if expected.get('first_known_failed_clause')=='6' else (conflict['status']=='NONE') if expected['corridor_features'] is True else None
            row={'host':label,'rule':rule,'chosen_old_pair':{'i':key[0],'j':key[1],'delta':selected_old['delta'],'k':selected_old['k'],'leaf':selected_old['leaf']},
                'original_fork':fork,'fork_O_vs_chosen_j':relation(fork['older_index'],key[1]),
                'native_prefix_reaches_original_fork':fork['older_index']<=key[1],
                'first_P_conflict':conflict,'any_good_old_cutoff_after_fork':inventory,
                'catalog_coverage':zp['catalog_provenance'],'accepted_corridor_features':expected['corridor_features'],
                'matches_accepted_clause6_outcome':matches,'E_sha256':digest(E),'old_reference_native':native,
                'owner_replay_scope':'fresh core only; original raw call/policy evidence reused from accepted zp'}
            rows.append(row);save()
    out['counts']={'rows':len(rows),'P_blocked':sum(r['first_P_conflict']['status']=='CONFLICT' for r in rows),
        'P_compatible':sum(r['first_P_conflict']['status']=='NONE' for r in rows)}
    out['status']='MATCH' if len(rows)==27 and all(r['matches_accepted_clause6_outcome'] is True for r in rows) else 'MISMATCH' if any(r['matches_accepted_clause6_outcome'] is False for r in rows) else 'UNKNOWN_OUTCOME_COMPARISON';save();return out


def export_tsv(receipt,path):
    value=json.loads(Path(receipt).read_text());target=Path(path)
    if target.exists():raise ValueError('refusing table overwrite')
    columns=['host','rule','i_O','j_O','k_O','fork_O','fork_P','fork_kind','fork_O_vs_j_O','first_P_conflict_index',
        'conflict_P_vs_fork_P','conflict_position','owner_type','owner_E_memberships','actual_GROW_birth',
        'exists_good_cutoff_after_fork','max_good_old_cutoff','accepted_corridor_features']
    target.parent.mkdir(parents=True,exist_ok=True)
    with target.open('w',newline='') as f:
        writer=csv.DictWriter(f,columns,delimiter='\t');writer.writeheader()
        for r in value['rows']:
            pair=r['chosen_old_pair'];fork=r['original_fork'];conflict=r['first_P_conflict'];inventory=r['any_good_old_cutoff_after_fork']
            writer.writerow({'host':r['host'],'rule':r['rule'],'i_O':pair['i'],'j_O':pair['j'],'k_O':pair['k'],
                'fork_O':fork['older_index'],'fork_P':fork['current_index'],'fork_kind':fork['kind'],
                'fork_O_vs_j_O':r['fork_O_vs_chosen_j'],'first_P_conflict_index':conflict.get('P_index'),
                'conflict_P_vs_fork_P':conflict.get('P_index_vs_original_P_fork'),
                'conflict_position':json.dumps(conflict.get('position')),'owner_type':conflict.get('owner_type'),
                'owner_E_memberships':json.dumps(conflict.get('E_memberships')),'actual_GROW_birth':json.dumps(conflict.get('actual_birth')),
                'exists_good_cutoff_after_fork':inventory['exists_good_cutoff_strictly_after_original_fork'],
                'max_good_old_cutoff':inventory['max_good_cutoff'],'accepted_corridor_features':r['accepted_corridor_features']})


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--out',required=True);p.add_argument('--seconds',type=float,default=60)
    p.add_argument('--wall-seconds',type=float,default=120);p.add_argument('--export-receipt');a=p.parse_args()
    if a.export_receipt:export_tsv(a.export_receipt,a.out);return
    root=Path(__file__).resolve().parents[2];target=Path(a.out)
    if target.exists():raise ValueError('refusing receipt overwrite')
    target.parent.mkdir(parents=True,exist_ok=True)
    identity={'source_commit':subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip(),
        'driver_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    def save(v):target.write_text(json.dumps(snapshot(dict(v,**identity)),sort_keys=True,indent=2)+'\n')
    def stop(signum,frame):raise RuntimeError('UNKNOWN_WALL_DEADLINE')
    signal.signal(signal.SIGALRM,stop);signal.setitimer(signal.ITIMER_REAL,a.wall_seconds)
    try:value=run(root,seconds=a.seconds,checkpoint=save)
    except (ValueError,KeyError,TypeError,RuntimeError,AssertionError,IndexError,MemoryError) as error:
        value=json.loads(target.read_text()) if target.exists() else {};value.update(status='UNKNOWN',error=type(error).__name__+': '+str(error));save(value);raise
    finally:signal.setitimer(signal.ITIMER_REAL,0)
    save(value)


if __name__=='__main__':main()
