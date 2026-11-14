"""Versioned source identity, separate from physical and model decisions."""
import functools
import inspect
import hashlib
import json
import os
import re
import subprocess
from pathlib import Path
from ..core.versions import VERSIONS, validate_versions
from ..results import build_outcome, validate_outcome, run_context, system_domain, snapshot


def checkout_revision():
    """Return this package checkout's HEAD, or an explicit unavailable status.

    An exported source tree has no Git metadata. Never borrow a containing
    repository's revision or infer a source commit from a historical fixture.
    """
    root = Path(__file__).resolve().parents[2]
    if not (root / '.git').exists():
        return None, 'UNAVAILABLE_NO_GIT_METADATA'
    try:
        commit = subprocess.check_output(
            ['git', '-C', str(root), 'rev-parse', '--verify', 'HEAD'],
            text=True, stderr=subprocess.DEVNULL, timeout=5).strip()
    except (OSError, subprocess.SubprocessError):
        return None, 'UNAVAILABLE_GIT_REVISION'
    return commit, 'CHECKOUT_HEAD'


def identity(fixture_test=None, source_identity=None):
    package = Path(__file__).resolve().parent.parent
    root = package.parent
    sources = {str(p.relative_to(package)): hashlib.sha256(p.read_bytes()).hexdigest()
               for p in sorted(package.rglob('*.py'))}
    runtime_paths = ('tileviz/tileviz/atam.py', '.tilecc/rebuild/tables/c3_unified_core.py',
                     'tileviz/tileviz/manifest.py', 'sim/provenance.json', 'sim/migration-manifest.json')
    runtime = {name: hashlib.sha256((root / name).read_bytes()).hexdigest() for name in runtime_paths if (root / name).exists()}
    source_identity = source_identity or os.environ.get('SIM_SOURCE_IDENTITY')
    if source_identity:
        path = Path(source_identity)
        frozen = json.loads(path.read_text())
        dirty = frozen.get('package_dirty', False)
        source_commit = frozen.get('source_commit')
        base_commit = frozen.get('base_commit', source_commit)
        candidate = frozen.get('candidate_archive_sha256')
        code_identity = hashlib.sha256(json.dumps(sources, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
        if frozen.get('schema') != 'sim-source-identity-v1' or not isinstance(dirty, bool):
            raise ValueError('invalid frozen simulation source identity')
        if frozen.get('runtime_files') != runtime:
            raise ValueError('frozen runtime wrapper/manifest dependency hashes do not match')
        if frozen.get('python_files') != sources:
            raise ValueError('frozen simulation source hashes do not match the actual Python tree')
        if dirty:
            if not re.fullmatch('[0-9a-f]{40}', base_commit or ''):
                raise ValueError('dirty candidate requires its base commit')
            if frozen.get('candidate_code_sha256') != code_identity:
                raise ValueError('dirty candidate requires the exact canonical Python-tree digest')
            commit, origin = None, 'verified_candidate_manifest'
        else:
            if not re.fullmatch('[0-9a-f]{40}', source_commit or ''):
                raise ValueError('clean source identity requires its exact commit')
            commit, origin = source_commit, 'verified_frozen_manifest'
        source_manifest = {'path': str(path), 'sha256': hashlib.sha256(path.read_bytes()).hexdigest()}
    else:
        source_manifest = None
        try:
            commit = subprocess.check_output(['git', '-C', str(root), 'rev-parse', 'HEAD'], text=True, timeout=5).strip()
            dirty = bool(subprocess.check_output(['git', '-C', str(root), 'status', '--porcelain', '--', 'sim', 'tileviz/tileviz/atam.py', '.tilecc/rebuild/tables/c3_unified_core.py', 'tileviz/tileviz/manifest.py'], text=True, timeout=5).strip())
            base_commit = commit
            if dirty:
                commit = None
            candidate = None
            origin = 'git_checkout'
        except (OSError, subprocess.SubprocessError):
            commit, dirty, origin = None, None, 'UNSUPPLIED'
            base_commit, candidate = None, None
    provenance_path = package / 'provenance.json'
    lean_pin = json.loads(provenance_path.read_text()).get('semantic_sources') if provenance_path.exists() else None
    return {'versions': dict(VERSIONS), 'package_commit': commit, 'package_dirty': dirty,
            'base_commit': base_commit, 'candidate_archive_sha256': candidate,
            'candidate_code_sha256': hashlib.sha256(json.dumps(sources, sort_keys=True, separators=(',', ':')).encode()).hexdigest(),
            'source_identity_kind': origin, 'source_manifest': source_manifest,
            'source_sha256': sources, 'runtime_file_sha256': runtime, 'lean_semantics_pin': lean_pin,
            'fixture_test': fixture_test if fixture_test is not None else {'status': 'NOT_RUN', 'identity': None}}


def record_result(result, fixture_test=None, source_identity=None):
    """Validate a public envelope; a free-form status dictionary is rejected.

    This deliberately does not infer evidence from legacy result fields. Use
    publish_result at the actual adapter boundary, with bound inputs/config.
    """
    validate_outcome(result)
    if fixture_test is not None and fixture_test != result['fixture_test']:
        raise ValueError('fixture identity differs from the certified envelope')
    actual = identity(result['fixture_test'], source_identity)
    for key in ('versions','source_sha256','runtime_file_sha256'):
        if actual[key] != result['_provenance'].get(key):
            raise ValueError('public source identity differs from actual runtime: ' + key)
    return result


def _input(value):
    if hasattr(value, 'physical_system') or (hasattr(value, 'seed') and hasattr(value, 'source_types')):
        return system_domain(value)
    if isinstance(value, dict):
        return {k: _input(v) for k, v in value.items() if k != 't0'}
    if isinstance(value, (tuple, list)):
        return [_input(v) for v in value]
    return value


def computation_payload(value):
    """Remove live context handles, retaining the historical mathematical fields."""
    if isinstance(value, dict):
        return {k: computation_payload(v) for k, v in value.items() if k != '_ctx'}
    if isinstance(value, (list, tuple)):
        return [computation_payload(v) for v in value]
    return value


def publish_result(computation, *, context, fixture_test=None, evidence=None):
    result = build_outcome(snapshot(computation_payload(computation)), context=context,
                           provenance=identity(fixture_test), evidence=evidence)
    return record_result(result)


def call_context(function, args, kwargs):
    bound = inspect.signature(function).bind(*args, **kwargs)
    bound.apply_defaults()
    values = dict(bound.arguments)
    system = values.get('S') or values.get('sys_')
    ctx = values.get('ctx')
    if system is None and isinstance(ctx, dict):
        system = ctx.get('S')
    description = values.get('d') or values.get('description') or values.get('initial')
    if system is None and isinstance(description, dict) and 'types' in description:
        from .harness import from_json
        system = from_json(description)
    names = ('wall','census_cap','exchange_cap','max_pairs','max_assign','node_budget',
             'history_cap','seconds','validation_seconds','states_cap','edges_cap',
             'tiles_cap','depth_cap','iterations','offspring')
    caps = {name: values[name] for name in names if name in values}
    if isinstance(ctx, dict):
        caps.update(ctx.get('computation_caps', {}))
    # These are active legacy subroutine defaults, not claimed exhaustive bounds.
    if function.__module__.startswith('sim.mw17'):
        from . import engine
        caps.setdefault('lemma_510_box_periods', inspect.signature(engine.lemma_510).parameters['box_periods'].default)
        from . import history
        caps.setdefault('exchange_search', values.get('exchange_cap', inspect.signature(history.REAL_EXCHANGE).parameters['cap'].default))
        if values.get('with_sel'):
            caps.update(selector_max_pairs=50, selector_node_budget=20000)
        if values.get('with_conn'):
            caps['printed_connector_negative_examples'] = 200
    parameters = _input(values)
    domain = 'declared MW17 paths, calls or observer inputs; not whole-production closure'
    if function.__module__.endswith('.closure'):
        domain = 'all full-seed finite assemblies; no height/zone growth filter'
    elif function.__module__.endswith('.search'):
        domain = 'bounded mutation sample from the bound initial system, not exhaustive systems'
    return run_context(parameters, system=system, model_id='mw17',
        policy_id=function.__module__ + '.' + function.__name__, parameters=parameters,
        domain=domain, caps=caps)


def component_failures(value, path='computation'):
    """Propagate explicit nested failures, not ordinary negative predicate results.

    FAIL/DOMAIN_EMPTY are completed scoped selector decisions. A retained prefix
    with complete=False is also not a computation failure. Neither is promoted
    to universal exhaustion here.
    """
    rows = []
    if isinstance(value, dict):
        status = str(value.get('status', ''))
        issue = ('ERROR' if value.get('error') or value.get('call_error') or status == 'ERROR'
                 else 'UNKNOWN' if status.startswith('UNKNOWN') or value.get('truncated_calls')
                     or value.get('stop_reason') == 'CALL_DOMAIN_INCOMPLETE'
                 else 'UNSUPPLIED' if status == 'UNSUPPLIED' else None)
        if issue:
            rows.append({'id':path,'required':True,'status':issue})
        for key, child in value.items():
            if key not in ('_ctx','_provenance','required_components'):
                rows.extend(component_failures(child, path + '.' + str(key)))
    elif isinstance(value, (list, tuple)):
        for i, child in enumerate(value):
            rows.extend(component_failures(child, path + '[' + str(i) + ']'))
    return rows


def recorded(function=None, *, evidence_builder=None):
    """Export a safe envelope; explicit internal calls keep legacy reports.

    internal_computation is for algorithm composition/regression comparison,
    not an alternate certification API. Its result has no public claim status.
    """
    if function is None:
        return lambda f: recorded(f, evidence_builder=evidence_builder)
    @functools.wraps(function)
    def wrapper(*args, fixture_test=None, public_evidence=None,
                internal_computation=False, **kwargs):
        if internal_computation:
            return function(*args, **kwargs)
        try:
            context = call_context(function, args, kwargs)
        except (ValueError, TypeError, KeyError) as error:
            # Do not hash a partial input or repr of an unsupported callback.
            # Its input identity is explicitly absent, so no positive claim can pass.
            bound = inspect.signature(function).bind(*args, **kwargs)
            bound.apply_defaults()
            values = dict(bound.arguments)
            caps = {k:v for k,v in values.items() if ('cap' in k or k in ('wall','seconds','max_pairs','max_assign'))
                    and (v is None or type(v) in (int,float,str,bool))}
            parameters = {'input_status':'UNSUPPLIED','function':function.__module__ + '.' + function.__name__}
            context = run_context(parameters, model_id='mw17', policy_id=function.__name__,
                parameters=parameters, domain='invalid or unsupported bound input; no physical claim',
                caps=caps)
            context['identity']['input_sha256']=None
            raw = {'status':'ERROR','error':'input context: ' + repr(error)}
            return publish_result(raw, context=context, fixture_test=fixture_test)
        try:
            raw = function(*args, **kwargs)
        except Exception as error:
            raw = {'status':'ERROR','error':repr(error)}
            if hasattr(error, 'replay_result'):
                raw['replay_validation'] = error.replay_result
        adapter_evidence = dict(evidence_builder(raw) if evidence_builder is not None else {})
        evidence = dict(adapter_evidence)
        evidence.update(public_evidence or {})
        coverage = dict(evidence.get('coverage', {'complete':None,'counts':{},
            'omitted_branches':['external certification not supplied'],'stop_reasons':[]}))
        components = list(coverage.get('required_components', []))
        components.extend(raw.get('required_components', []))
        failures = component_failures(raw)
        # Only the adapter that performed validation can declare an exact
        # observation optional at its certified scope. Caller-supplied evidence
        # cannot suppress automatic failures, nor can this hide nested errors.
        for failure in failures:
            for declared in adapter_evidence.get('coverage', {}).get('required_components', []):
                if (declared.get('observation_path') == failure['id']
                        and declared.get('required') is False
                        and failure['status'] in declared.get('optional_statuses', [])):
                    failure['required'] = False
                    failure['scope_component'] = declared['id']
        components.extend(failures)
        if function.__name__ == 'enumerate_histories' and raw.get('complete') is False:
            components.append({'id':'history_cap','required':True,'status':'UNKNOWN'})
        failed = raw.get('status') in ('ERROR','CAP','WALL','UNKNOWN') or bool(raw.get('unknown_reasons'))
        components.append({'id':function.__name__,'required':True,
                           'status':'ERROR' if raw.get('status') == 'ERROR' else ('UNKNOWN' if failed else 'MATCH')})
        coverage['required_components'] = components
        evidence['coverage'] = coverage
        return publish_result(raw, context=context, fixture_test=fixture_test, evidence=evidence)
    return wrapper
