"""One public result contract; computation payloads are never certificates.

Raw algorithms may return their historical dictionaries. A public adapter must
bind the actual input, system and policy before publishing a RunOutcome. This
module validates that boundary; it does not infer proof from a status string.
"""
import hashlib
import inspect
import json
import math
import platform
import re
import sys
from pathlib import Path

from .core import semantic_hash, policy_hash
from .core.versions import VERSIONS, validate_versions

SCHEMA = 'sim-run-outcome/1.0.0'
POSITIVE = {'FOUND', 'COMPLETE', 'CONFINED', 'ESCAPE', 'MATCH', 'HOLDS',
            'EXHAUSTED-NONE', 'ACCEPTED'}
COMPONENT_STATUSES = {'MATCH', 'UNKNOWN', 'UNSUPPLIED', 'ERROR'}


def snapshot(value):
    """Explicit JSON encoding for exact input/config hashes, including order.

    Lists retain order. Non-string map keys are encoded as ordered entries.
    String-key maps hash canonically; physical policy identity separately keeps
    type/seed enumeration order. Unsupported live values fail, never repr/hash
    their memory address. Context caches/timestamps must be removed by callers.
    """
    if value is None or isinstance(value, (str, bool, int)):
        return value
    if isinstance(value, float):
        if not math.isfinite(value):
            raise ValueError('nonfinite result/input number')
        return value
    if isinstance(value, (tuple, list)):
        return [snapshot(v) for v in value]
    if isinstance(value, dict):
        if all(isinstance(k, str) for k in value):
            return {k: snapshot(v) for k, v in value.items()}
        return {'__ordered_map__': [[snapshot(k), snapshot(v)] for k, v in value.items()]}
    if isinstance(value, (set, frozenset)):
        return {'__set__': sorted((snapshot(v) for v in value), key=lambda v: json.dumps(v, sort_keys=True))}
    if callable(value):
        file = inspect.getsourcefile(value)
        if not file or not Path(file).is_file():
            raise ValueError('callable input has no inspectable source identity')
        closure = inspect.getclosurevars(value).nonlocals
        return {'callable': value.__module__ + '.' + value.__qualname__,
                'source_sha256': hashlib.sha256(Path(file).read_bytes()).hexdigest(),
                'nonlocals': snapshot(closure)}
    raise TypeError('unsupported exact input value: ' + type(value).__name__)


def digest(value):
    return hashlib.sha256(json.dumps(snapshot(value), sort_keys=True, separators=(',', ':'),
                                     ensure_ascii=False).encode()).hexdigest()


def system_domain(system):
    """Physical identity and legacy rank/zone identity are separate fields."""
    physical = getattr(system, 'physical_system', system)
    types = {name: [None if g is None else [g.label, g.strength] for g in t.faces]
             for name, t in physical.source_types.items()}
    frame = {name: getattr(system, name) for name in ('h', 'ell2', 'm', 'box') if hasattr(system, name)}
    if hasattr(system, 'zone'):
        frame['true_zone'] = snapshot(system.zone) if system.zone is not None else None
    return {'dimension': physical.dimension, 'temperature': physical.temperature,
            'full_seed': snapshot(list(physical.seed.items())),
            'full_seed_sha256': digest(list(physical.seed.items())),
            'types': types, 'aliases': dict(physical.aliases),
            'type_order': list(physical.source_types), 'seed_order': snapshot(list(physical.seed)),
            'rank': snapshot(getattr(system, 'rank', {})),
            'frame_and_allocation': frame, 'identity_mode': physical.identity_mode}


def run_context(input_data, *, system=None, systems=None, model_id, policy_id,
                parameters, domain, caps):
    """Bind identities to real input objects, never to the output report.

    A comparison suite may supply a named system family. No fabricated single
    physical system is assigned to an aggregate fixture report.
    """
    family = dict(systems or {})
    if system is not None:
        family['system'] = system
    if not isinstance(caps, dict) or not model_id or not policy_id:
        raise ValueError('explicit model, policy and all active caps required')
    parameter_data = snapshot(parameters)
    domains = {name: system_domain(s) for name, s in family.items()}
    semantics = {name: semantic_hash(getattr(s, 'physical_system', s)) for name, s in family.items()}
    policies = {name: policy_hash(getattr(s, 'physical_system', s), parameter_data) for name, s in family.items()}
    return {'identity': {'input_sha256': digest(input_data),
                         'input_encoding': 'canonical-json-with-ordered-nonstring-maps/1',
                         'semantic_system_sha256': digest(semantics) if semantics else None,
                         'semantic_members': semantics,
                         'policy_sha256': digest([policies, parameter_data]),
                         'policy_members': policies, 'model_id': model_id, 'policy_id': policy_id},
            'reproduction': {'command': [sys.executable, *getattr(sys, 'orig_argv', sys.argv)[1:]],
                             'executable': sys.executable, 'interpreter_version': sys.version,
                             'platform': platform.platform(), 'compiler': platform.python_compiler(),
                             'configuration': parameter_data},
            'domain': {'quantified_object': domain, 'systems': domains}, 'caps': snapshot(caps)}


def _hash(value):
    return isinstance(value, str) and re.fullmatch('[0-9a-f]{64}', value) is not None


def _supplied(value):
    if value is None:
        return False
    if isinstance(value, str):
        return bool(value.strip()) and value.strip().upper() not in {
            'UNSUPPLIED','NOT_RUN','NOT RUN','UNKNOWN','NONE','N/A','PENDING'}
    if isinstance(value, (list, tuple)):
        return bool(value) and all(_supplied(v) for v in value)
    return True


def evidence_errors(evidence, label):
    if not isinstance(evidence, dict):
        return [label + ': absent evidence']
    errors = []
    if evidence.get('status') not in ('PASS', 'MATCH'):
        errors.append(label + ': ' + str(evidence.get('status', 'UNSUPPLIED')))
    if not _supplied(evidence.get('identity')) or not _hash(evidence.get('evidence_sha256')):
        errors.append(label + ': identity/evidence hash missing')
    if not _supplied(evidence.get('scope')):
        errors.append(label + ': scope missing')
    if label == 'witness_validation' and not _hash(evidence.get('validator_source_sha256')):
        errors.append(label + ': validator source missing')
    return errors


def qualification_errors(result):
    """Missing evidence is explicit even for a correctly shaped UNKNOWN run."""
    errors = []
    ident = result['identity']
    for key in ('code_sha256', 'input_sha256', 'semantic_system_sha256', 'policy_sha256'):
        if not _hash(ident.get(key)):
            errors.append('identity.' + key + ': UNSUPPLIED')
    if not result['domain'].get('systems'):
        errors.append('domain.systems: UNSUPPLIED')
    for key in ('model_id','policy_id','input_encoding'):
        if not _supplied(ident.get(key)):
            errors.append('identity.' + key + ': UNSUPPLIED')
    for label, value in [('scope',result['scope']),('domain.quantified_object',result['domain']['quantified_object'])]:
        if not _supplied(value):
            errors.append(label + ': UNSUPPLIED')
    for key in ('command', 'executable', 'interpreter_version', 'platform', 'compiler'):
        if not _supplied(result['reproduction'].get(key)):
            errors.append('reproduction.' + key + ': UNSUPPLIED')
    errors += evidence_errors(result['witness_validation'], 'witness_validation')
    errors += evidence_errors(result['fixture_test'], 'fixture_test')
    components = result['coverage']['required_components']
    if not components:
        errors.append('required component coverage: UNSUPPLIED')
    for row in components:
        if row['required'] and row['status'] != 'MATCH':
            errors.append('required component ' + row['id'] + ': ' + row['status'])
    return errors


def _domain_schema(result):
    systems = result['domain']['systems']
    if not isinstance(systems, dict):
        raise ValueError('domain.systems must be an object')
    required = {'dimension','temperature','full_seed','full_seed_sha256','types','aliases',
                'rank','frame_and_allocation','identity_mode','type_order','seed_order'}
    for name, d in systems.items():
        if not isinstance(d, dict) or required - d.keys():
            raise ValueError('incomplete per-system domain: ' + name)
        if type(d['dimension']) is not int or d['dimension'] not in (2,3) or type(d['temperature']) is not int or d['temperature'] < 1:
            raise ValueError('invalid dimension/temperature domain')
        if not isinstance(d['types'],dict) or not d['types'] or not isinstance(d['aliases'],dict):
            raise ValueError('complete types and aliases required')
        if set(d['aliases']) != set(d['types']) or set(d['type_order']) != set(d['types']) or len(d['type_order']) != len(d['types']):
            raise ValueError('type/alias/order identity mismatch')
        for row in d['types'].values():
            if not isinstance(row,list) or len(row) != 2*d['dimension']:
                raise ValueError('incomplete full face row')
            for face in row:
                if face is not None and (not isinstance(face,list) or len(face)!=2 or not isinstance(face[0],str) or not face[0] or type(face[1]) is not int or face[1]<0):
                    raise ValueError('invalid oriented glue/strength identity')
        if not isinstance(d['full_seed'],list) or not d['full_seed'] or digest(d['full_seed']) != d['full_seed_sha256']:
            raise ValueError('missing or inconsistent full seed/hash')
        occupied=[]
        for p,t in d['full_seed']:
            if len(p)!=d['dimension'] or any(type(x) is not int for x in p) or t not in d['types']:
                raise ValueError('invalid full seed entry')
            occupied.append(tuple(p))
        if len(set(occupied))!=len(occupied) or set(map(tuple,d['seed_order']))!=set(occupied) or len(d['seed_order'])!=len(occupied):
            raise ValueError('full seed positions/order mismatch')
        if not isinstance(d['rank'],dict) or not isinstance(d['frame_and_allocation'],dict) or d['identity_mode'] not in ('physical','legacy-symbolic'):
            raise ValueError('rank/frame/identity mode required')
    for field in ('semantic_members','policy_members'):
        members=result['identity'].get(field)
        if not isinstance(members,dict) or set(members)!=set(systems) or any(not _hash(v) for v in members.values()):
            raise ValueError('system member identity mismatch: ' + field)
    if systems and result['identity']['semantic_system_sha256'] != digest(result['identity']['semantic_members']):
        raise ValueError('semantic member digest mismatch')
    if result['identity']['policy_sha256'] != digest([result['identity']['policy_members'],result['reproduction']['configuration']]):
        raise ValueError('policy/configuration digest mismatch')


def _artifact(result):
    evidence=result['witness_validation']
    if evidence.get('status') not in ('MATCH','PASS'):
        return
    artifact=evidence.get('artifact')
    if not isinstance(artifact,dict) or artifact.get('container')!='computation' or not isinstance(artifact.get('path'),list):
        raise ValueError('validated witness must identify its exact computation artifact/field')
    value=result['computation']
    try:
        for key in artifact['path']:
            value=value[key]
    except (TypeError, KeyError, IndexError):
        raise ValueError('witness artifact field is absent')
    if digest(value)!=evidence['evidence_sha256']:
        raise ValueError('witness validation hash differs from its artifact')


def validate_outcome(result):
    """Reject incomplete public claims, including fields independent of claim."""
    if not isinstance(result, dict) or result.get('schema_version') != SCHEMA:
        raise ValueError('public result must be a complete sim RunOutcome envelope')
    required = {'versions', 'identity', 'reproduction', 'domain', 'caps', 'coverage',
                'witness_validation', 'fixture_test', 'scope', 'claim', 'closure_status',
                'production_verdict', 'search_status', 'computation', '_provenance'}
    if missing := required - result.keys():
        raise ValueError('RunOutcome missing fields: ' + ','.join(sorted(missing)))
    if set(result['versions']) != set(VERSIONS):
        raise ValueError('all contract versions required')
    validate_versions(result['versions'])
    if result['_provenance'].get('versions') != result['versions']:
        raise ValueError('provenance contract versions differ')
    if result['_provenance'].get('fixture_test') != result['fixture_test']:
        raise ValueError('fixture evidence differs from provenance')
    for field in ('identity', 'reproduction', 'domain', 'caps', 'coverage', 'claim'):
        if not isinstance(result[field], dict):
            raise ValueError('RunOutcome ' + field + ' must be an object')
    for field, keys in {
        'identity': ('code_sha256','input_sha256','semantic_system_sha256','policy_sha256','model_id','policy_id','input_encoding'),
        'reproduction': ('command','executable','interpreter_version','platform','compiler','configuration'),
        'domain': ('quantified_object','systems'),
        'coverage': ('complete','counts','omitted_branches','stop_reasons','required_components'),
        'claim': ('status','reason'),
    }.items():
        if any(k not in result[field] for k in keys):
            raise ValueError('RunOutcome ' + field + ' is incomplete')
    if not result['scope'] or not result['domain']['quantified_object']:
        raise ValueError('public scope and quantified object required')
    expected_code = digest([result['_provenance'].get('source_sha256'),
                            result['_provenance'].get('runtime_file_sha256')])
    if result['identity']['code_sha256'] != expected_code:
        raise ValueError('public code hash does not match the source manifest')
    if result['coverage']['complete'] not in (None, True, False):
        raise ValueError('coverage.complete must be boolean or null')
    for key in ('omitted_branches','stop_reasons','required_components'):
        if not isinstance(result['coverage'][key], list):
            raise ValueError('coverage.' + key + ' must be a list')
    _domain_schema(result)
    _artifact(result)
    if result['closure_status'] not in ('COMPLETE','UNKNOWN','NOT_COMPUTED'):
        raise ValueError('invalid physical closure status')
    if result['production_verdict'] not in ('CONFINED','ESCAPE','UNKNOWN','NOT_COMPUTED'):
        raise ValueError('invalid production verdict')
    if result['search_status'] not in ('FOUND','EXHAUSTED-NONE','UNKNOWN','NOT_COMPUTED'):
        raise ValueError('invalid search status')
    for row in result['coverage']['required_components']:
        if not isinstance(row.get('required'), bool) or not row.get('id') or row.get('status') not in COMPONENT_STATUSES:
            raise ValueError('invalid required component coverage row')
    if result['claim']['status'] not in POSITIVE | {'UNKNOWN','UNSUPPLIED','FAILS','MISMATCH','NOT_ADMITTED'}:
        raise ValueError('unsupported public claim status')
    claimed = {result['claim']['status'], result['closure_status'],
               result['production_verdict'], result['search_status']}
    errors = qualification_errors(result)
    if claimed & POSITIVE and errors:
        raise ValueError('unqualified public claim: ' + '; '.join(errors))
    if claimed & {'COMPLETE','CONFINED','EXHAUSTED-NONE'} and result['coverage']['complete'] is not True:
        raise ValueError('universal completion claim needs complete declared coverage')
    if 'CONFINED' in claimed and result['closure_status'] != 'COMPLETE':
        raise ValueError('finite-enumeration CONFINED requires COMPLETE physical closure')
    if result.get('accepted_migration') is True and (errors or result['claim']['status'] != 'MATCH'):
        raise ValueError('accepted migration requires qualified MATCH')
    # No second unqualified claim channel beside the defined envelope.
    if any(k in result for k in ('status', 'status3', 'gate_success', 'FOUND', 'CONFINED')):
        raise ValueError('legacy report belongs under computation, not public envelope')
    return result


def build_outcome(computation, *, context, provenance, evidence=None):
    evidence = dict(evidence or {})
    result = {'schema_version': SCHEMA, 'versions': dict(VERSIONS), **context,
              '_provenance': provenance,
              'scope': evidence.get('scope', context['domain']['quantified_object']),
              'closure_status': evidence.get('closure_status','NOT_COMPUTED'),
              'production_verdict': evidence.get('production_verdict','NOT_COMPUTED'),
              'search_status': evidence.get('search_status','UNKNOWN'),
              'claim': {'status': evidence.get('claim','UNKNOWN'), 'reason': 'explicit qualification boundary'},
              'coverage': evidence.get('coverage', {'complete': None, 'counts': {},
                  'omitted_branches': ['certified coverage not supplied'], 'stop_reasons': [],
                  'required_components': [{'id':'claim_validation','required':True,'status':'UNSUPPLIED'}]}),
              'witness_validation': evidence.get('witness_validation', {'status':'NOT_RUN','identity':None}),
              'fixture_test': provenance['fixture_test'],
              'computation': computation}
    result['identity'] = dict(context['identity'], code_sha256=digest([
        provenance['source_sha256'], provenance['runtime_file_sha256']]))
    reasons = qualification_errors(result)
    if reasons:
        result['claim'] = {'status':'UNKNOWN','reason':'; '.join(reasons)}
        for key in ('closure_status','production_verdict','search_status'):
            if result[key] in POSITIVE:
                result[key] = 'UNKNOWN'
    return validate_outcome(result)
