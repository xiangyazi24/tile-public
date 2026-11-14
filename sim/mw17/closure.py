"""MW17 frame adapter over the shared whole-assembly reference policy."""
from . import harness
from .provenance import recorded
from ..core import canonicalized
from ..reference import enumerate_assemblies, validate_closure
from ..results import digest
import hashlib
import inspect
from pathlib import Path


def _publication(raw):
    check = raw.get('validation', {})
    complete = raw.get('closure_status') == 'COMPLETE'
    escaped = check.get('outside_witness_checked') is True
    remainder_timed_out = (escaped and not complete and check.get('status') == 'UNKNOWN'
                           and check.get('reason') == 'validation_time_cap')
    status = 'ESCAPE' if escaped else ('CONFINED' if complete else 'UNKNOWN')
    scope = 'whole full-seed finite assembly closure' if complete else 'checked literal first-outside production' if escaped else 'bounded whole-assembly exploration'
    validated = escaped or check.get('status') == 'MATCH'
    validator = Path(inspect.getsourcefile(validate_closure))
    return {'scope':scope, 'claim':status,
            'closure_status':raw.get('closure_status','UNKNOWN'),
            'production_verdict':raw.get('production_verdict','UNKNOWN'),
            'search_status':'NOT_COMPUTED',
            'witness_validation':{'status':'MATCH' if validated else 'UNKNOWN',
                'identity':'sim.reference.validate_closure', 'scope':scope,
                'evidence_sha256':digest(check),
                'artifact':{'container':'computation','path':['validation']},
                'validator_source_sha256':hashlib.sha256(validator.read_bytes()).hexdigest()},
            'coverage':{'complete':complete,
                'counts':{k:raw.get('raw',{}).get('summary',{}).get(k) for k in ('states','edges','terminal_states')},
                'omitted_branches':[] if complete else ['unexpanded assembly frontier'],
                'stop_reasons':[raw.get('reason') or raw.get('raw',{}).get('summary',{}).get('cap_reason')] if not complete else [],
                'required_components':[{'id':'closure_graph_validation','required':not remainder_timed_out,
                                         'status':'MATCH' if check.get('status')=='MATCH' else 'UNKNOWN',
                                         'observation_path':'computation.validation',
                                         'optional_statuses':['UNKNOWN'] if remainder_timed_out else []},
                                       {'id':'outside_witness','required':escaped,
                                         'status':'MATCH' if escaped else 'UNSUPPLIED'}]}}


@recorded(evidence_builder=_publication)
def enumerate_productions(description, *, states_cap=5000, edges_cap=25000,
                          tiles_cap=256, seconds=10, validation_seconds=15,
                          require_frame=True, fixture_test=None):
    d = harness.resolve(description)
    system = harness.from_json(d)
    physical = canonicalized(system.physical_system)
    constants = harness.plan_constants(d)
    m = d.get('m', 1)
    cross = all((x // m, y // m) in {(0, 0), (-1, 0), (1, 0), (0, -1), (0, 1)} for x, y in system.seed)
    frame = dict(constants, seed_validation=physical.seed_validation,
                 seed_support_in_cross=cross, duplicate_profiles=harness.full_row_identity(d)['duplicate_profiles'])
    frame['holds'] = bool(constants['holds'] and physical.seed_validation['seed_stable'] and cross
                          and not frame['duplicate_profiles'] and all(system.inbox(p) for p in system.seed))
    if require_frame and not frame['holds']:
        return {'closure_status': 'UNKNOWN', 'production_verdict': 'UNKNOWN',
                'reason': 'FRAME_VALIDATION_FAILURE', 'frame': frame, 'H_status': 'NOT_COMPUTED'}
    raw = enumerate_assemblies(physical, states_cap=states_cap, edges_cap=edges_cap,
                              tiles_cap=tiles_cap, seconds=seconds, zone=system.inbox)
    check = validate_closure(physical, raw, seconds=validation_seconds, zone=system.inbox)
    complete = raw['summary']['closure_status'] == 'COMPLETE' and check['status'] == 'MATCH'
    escape = check.get('outside_witness_checked') is True
    result = {'raw': raw, 'validation': check, 'frame': frame,
              'closure_status': 'COMPLETE' if complete else 'UNKNOWN',
              'production_verdict': 'ESCAPE' if escape else ('CONFINED' if complete else 'UNKNOWN'),
              'H_status': 'NOT_COMPUTED', 'coverage_scope': 'whole finite assemblies, not path count'}
    if complete:
        support = {p for state in raw['states'] for p, t in state}
        result['support_bounds'] = [min(x for x, y in support), max(x for x, y in support),
                                    min(y for x, y in support), max(y for x, y in support)]
        if max(y for x, y in support) < system.h:
            result['H_status'] = 'EMPTY by complete whole-production support bound'
    return result
