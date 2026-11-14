"""Bounded global simulation-obligation observations (zN2; requeue route excluded).

Physical legality delegates to sim.core; whole-assembly graph policy delegates
to sim.reference. No zone cut or stored-word endpoint is a terminal assembly.
"""
import argparse
import hashlib
import json
from pathlib import Path
import resource
import signal
import subprocess
import sys
import time
if __package__ in (None,''):
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]));__package__='sim.mw17'


def source_fingerprint():
    root=Path(__file__).resolve().parents[1]
    return {str(p.relative_to(root.parent)):hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(root.rglob('*.py'))}


BOOT=source_fingerprint()
from ..core import PhysicalSystem,legal_attachments,validate_assembly,validate_transition,semantic_hash
from ..reference import enumerate_assemblies,validate_closure
from ..results import digest,snapshot
from . import engine,hosts,observe,shift4_zs


def checked_production(system,trace):
    """Validate each fresh placement from the original full seed, no reseed inference."""
    alpha=dict(system.seed);events=[]
    validate_assembly(system,alpha)
    for i,(position,name) in enumerate(trace):
        p=tuple(position)
        if p in alpha:raise ValueError('production trace requires fresh placements')
        after=dict(alpha);after[p]=name
        evidence=validate_transition(system,alpha,(p,name),after)
        events.append({'index':i,'placement':(p,name),'validation':evidence});alpha=after
    return {'status':'MATCH','assembly':alpha,'events':events,'original_seed_sha256':digest(dict(system.seed))}


def _extension_root(system,initial):
    """Enumeration-root adapter only; original TAS/seed/production remain in receipt."""
    rows={n:[None if g is None else g.label for g in t.faces] for n,t in system.source_types.items()}
    return PhysicalSystem(system.dimension,{n:g.strength for n,g in system.glues.items()},rows,initial,
        temperature=system.temperature,identity_mode=system.identity_mode,
        provenance={'scope':'reference enumeration starts at validated actual stage; not a new original TAS'})


def terminal_extensions(S,initial,*,production_trace,states_cap=200,edges_cap=1000,
                        tiles_cap=256,seconds=1,validation_seconds=1,frame_calibrated=False,current_P=None,
                        candidate_extension_trace=None,checkpoint=lambda r:None):
    """Complete-or-capped descendants with exact global terminal witnesses."""
    physical=S.physical_system;initial={tuple(p):t for p,t in initial.items()}
    identity={'original_physical_sha256':semantic_hash(physical),'original_model':dict(physical.model),
              'original_seed_sha256':digest(dict(physical.seed)),'root_assembly_sha256':digest(initial)}
    if production_trace is None:
        return {'status':'UNSUPPLIED_ORIGINAL_SEED_PRODUCTION_TRACE','identity':identity,
                'scope':'no terminal claim from an unvalidated stage; no reseeded production claim'}
    production=checked_production(physical,production_trace)
    if production['assembly']!=initial:raise ValueError('stage does not equal validated original-seed production')
    candidate={'status':'UNSUPPLIED_CANDIDATE_EXTENSION_TRACE'}
    candidate_terminal=None
    if candidate_extension_trace is not None:
        try:
            whole=checked_production(physical,list(production_trace)+list(candidate_extension_trace))
            frontier=list(legal_attachments(physical,whole['assembly']))
            candidate={'status':'FINITE_TERMINAL_WITNESS' if not frontier else 'NOT_TERMINAL',
                'assembly':whole['assembly'],'extension_trace':list(candidate_extension_trace),
                'original_seed_production_trace':list(production_trace)+list(candidate_extension_trace),
                'all_steps_validated':True,'complete_frontier':frontier,'terminal_frontier_empty':not frontier,
                'tiles':len(whole['assembly']),'raw_contains_height_h':any(p[1]>=S.h for p in whole['assembly'])}
            if not frontier:candidate_terminal=candidate
        except (ValueError,KeyError,TypeError) as e:
            candidate={'status':'INVALID_CANDIDATE_EXTENSION','error':type(e).__name__+': '+str(e)}
    checkpoint({'status':'CANDIDATE_CHECKPOINT_BEFORE_CLOSURE','identity':identity,
        'candidate_extension':candidate,'scope':'candidate evidence only; closure not yet executed',
        'simulation_obligations':{'infinite_thin_L_no_finite_terminal':{
            'status':'FAIL' if candidate_terminal else 'UNKNOWN','scope':'validated candidate finite terminal only'}}})
    root=_extension_root(physical,initial)
    raw=enumerate_assemblies(root,states_cap=states_cap,edges_cap=edges_cap,
                             tiles_cap=tiles_cap,seconds=seconds,zone=None)
    validation=validate_closure(root,raw,seconds=validation_seconds,zone=None)
    witnesses=[]
    for i in raw['terminal_state_ids']:
        index=i;trace=[]
        while raw['parents'][index] is not None:
            index,birth=raw['parents'][index];trace.append(birth)
        trace=list(reversed(trace));whole=checked_production(physical,list(production_trace)+trace)
        terminal=not any(legal_attachments(physical,whole['assembly']))
        if not terminal:raise ValueError('claimed terminal still has a legal attachment')
        witnesses.append({'state_id':i,'assembly':whole['assembly'],'extension_trace':trace,
            'original_seed_production_trace':list(production_trace)+trace,'all_steps_validated':True,
            'terminal_frontier_empty':True,'tiles':len(whole['assembly']),
            'raw_contains_height_h':any(p[1]>=S.h for p in whole['assembly'])})
    complete=raw['summary']['closure_status']=='COMPLETE' and validation['status']=='MATCH'
    invariant_failure=None
    if complete and not witnesses:
        invariant_failure='COMPLETE_FINITE_ACYCLIC_GROWTH_GRAPH_WITHOUT_TERMINAL';complete=False
    all_witnesses=([candidate_terminal] if candidate_terminal else [])+witnesses
    below=next((w for w in all_witnesses if not w['raw_contains_height_h']),None)
    all_height=False if below else all(w['raw_contains_height_h'] for w in witnesses) if complete else None
    ambient={'status':'UNSUPPLIED_CURRENT_P','route':'AMBIENT-BLOCK excluded as a separate repair; datum only'}
    if current_P is not None:
        witness=None
        for i,state in enumerate(raw['states']):
            assembly=dict(state)
            if any(p[1]>=S.h for p in assembly) or not all(S.inbox(p) for p in assembly):continue
            conflict=next(({'P_index':j,'position':p,'requested':t,'owner':assembly[p]} for j,(p,t) in enumerate(current_P)
                if p in assembly and not observe._type_equal(S,t,assembly[p])),None)
            if conflict:
                k=i;trace=[]
                while raw['parents'][k] is not None:k,birth=raw['parents'][k];trace.append(birth)
                trace=list(reversed(trace));checked_production(physical,list(production_trace)+trace)
                witness={'state_id':i,'assembly':assembly,'extension_trace':trace,'first_P_conflict':conflict};break
        ambient={'status':'MATCH_NOWHERE_H_BOX_CONFLICT_EXTENSION' if witness else 'ABSENT_COMPLETE_CLOSURE' if complete else 'UNKNOWN',
                 'witness':witness,'scope':'one datum from the SAME unfiltered assembly graph; not a requeue route'}
    return {'status':'MISMATCH_TERMINAL_GRAPH_INVARIANT' if invariant_failure else 'COMPLETE' if complete else 'UNKNOWN_CAP',
        'invariant_failure':invariant_failure,'identity':identity,
        'scope':'Reach(original_U, stage): whole finite-assembly descendants; no zone/height branch filter',
        'original_seed_production':production,'initial_assembly':initial,'raw':raw,'validation':validation,
        'closure_complete':complete,'closure_terminal_witnesses':witnesses,'candidate_extension':candidate,
        'ambient_conflict_datum':ambient,
        'simulation_obligations':{
            'finite_terminal_exists':{'status':'MATCH' if all_witnesses else 'UNKNOWN',
                'value':True if all_witnesses else None},
            'infinite_thin_L_no_finite_terminal':{'status':'FAIL' if all_witnesses else 'UNKNOWN',
                'scope':'necessary structural condition for this task infinite thin L target; no selected R needed; not a full simulation verdict',
                'global_premise':'terminal-shape correspondence to the infinite thin L',
                'paper_implication':'finite terminal represents finite support if R(empty) undefined, cofinite support otherwise; neither is infinite thin L',
                'case_ii_produces_finite_terminal':'UNSUPPLIED_NO_UNIVERSAL_PRODUCER_CLAIM'},
            'all_terminal_descendants_raw_y_ge_h':{'value':all_height,'status':'MEASURED' if all_height is not None else 'UNKNOWN'},
            'terminal_reaches_calibrated_h':{'status':('FAIL' if below else 'MATCH' if complete else 'UNKNOWN') if frame_calibrated else 'UNSUPPLIED_FRAME_CALIBRATION',
                'frame_calibrated':frame_calibrated},
            'represented_labels_and_required_block_coverage':{'status':'UNSUPPLIED_REPRESENTATION_AND_TARGET_BINDING'},
            'clean_fuzz_and_mapped_stage_progress':{'status':'UNSUPPLIED_REPRESENTATION_AND_TARGET_BINDING'}}}


def audit_stage_input(payload,out):
    """One bounded packet; stage provenance/trace is explicit, never inferred from stability."""
    target=Path(out)
    if target.exists():raise ValueError('refusing receipt overwrite')
    target.parent.mkdir(parents=True,exist_ok=True)
    rec={'status':'UNKNOWN_IN_PROGRESS','source_before_import':BOOT,'source_before':source_fingerprint(),
        'source_commit':subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip(),
        'input_sha256':digest(payload),'input_provenance':payload.get('input_provenance'),
        'route':'A_GLOBAL_SIMULATION_OBLIGATIONS_ONLY; requeue excluded by zN2'}
    def save():target.write_text(json.dumps(snapshot(rec),indent=2,sort_keys=True)+'\n')
    def expired(*args):raise TimeoutError('UNKNOWN_TOTAL_PROCESS_CAP')
    resource.setrlimit(resource.RLIMIT_CPU,(9,10));signal.signal(signal.SIGXCPU,expired)
    signal.signal(signal.SIGALRM,expired);signal.alarm(45);save()
    try:
        model=payload['model'];S=shift4_zs.system(model)
        if not payload.get('input_provenance',{}).get('receipt_sha256'):
            raise ValueError('accepted stage receipt pin required')
        initial=dict(hosts._word(payload['stage_assembly']))
        trace=None if payload.get('original_seed_production_trace') is None else hosts._word(payload['original_seed_production_trace'])
        current=None if payload.get('current_P') is None else hosts._word(payload['current_P'])
        candidate=None if payload.get('candidate_extension_trace') is None else hosts._word(payload['candidate_extension_trace'])
        def checkpoint(result):rec['result']=result;save()
        rec['result']=terminal_extensions(S,initial,production_trace=trace,current_P=current,
            candidate_extension_trace=candidate,checkpoint=checkpoint,
            frame_calibrated=observe.frame_checks({'name':model['id'],'types':model['table_NESW'],
                'rank':model['rank'],'seed':{str(x)+','+str(y):t for x,y,t in model['seed']},
                'm':model['m'],'h':model['h'],'ell2':model['ell2'],'zone':model['zone']})['holds'])
        rec['status']=rec['result']['status']
    except (TimeoutError,MemoryError,ValueError,KeyError,TypeError,AssertionError) as e:
        rec.update(status='UNKNOWN',error=type(e).__name__+': '+str(e))
    finally:
        signal.alarm(0);rec['source_after']=source_fingerprint()
        rec['source_stable']=BOOT==rec['source_before']==rec['source_after']
        if not rec['source_stable']:rec['status']='INVALIDATED_SOURCE_CHANGE'
        save()
    return rec


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--input',required=True);p.add_argument('--out',required=True)
    a=p.parse_args();audit_stage_input(json.loads(Path(a.input).read_text()),a.out)

