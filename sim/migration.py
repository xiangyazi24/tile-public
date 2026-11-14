"""Source-bound comparison-slice manifest gate; no migration or G1 authority."""
import argparse
import ast
import hashlib
import json
from pathlib import Path
import re
import tarfile

LIVE_GROUPS = ('P07', 'P08', 'M02', 'M03', 'M06', 'M14')
# Reviewed current replacement boundaries. Broader inventory members stay pending.
LIVE_SLICE_INVENTORY = {
 'P07': {('.tilecc/rebuild/tables/c3_unified_core.py',n) for n in ('Frontier.complete','Frontier.after_placement','positive_parents')},
 'P08': {('tileviz/tileviz/atam.py',n) for n in ('_match','Run.strength','Run.frontier')},
 'M02': {('sim/mw17/engine.py',n) for n in ('System.__init__','System.bonds','System.successors','System.seed_starts','replay')},
 'M03': {('sim/mw17/harness.py','evaluate'),('sim/mw17/history.py','prepare'),('sim/mw17/history.py','run_assignment'),('sim/mw17/history.py','run_policy'),('sim/mw17/ssselect.py','run_select'),('sim/mw17/connectors.py','run_all'),('sim/mw17/observe.py','_scan')},
 'M06': {('sim/reference/closure.py',n) for n in ('enumerate_assemblies','validate_closure')},
 'M14': {('sim/core/physical.py',n) for n in ('_match','PhysicalSystem.__init__','PhysicalSystem.bond_strength','PhysicalSystem.attachment_data','PhysicalSystem.strength','contributions','positive_successors','legal_attachments','validate_transition','replay_literal','validate_trace','validate_word')},
}
NEW_CONTRACT_INVENTORY = {
 'M03': {('sim/mw17/provenance.py','record_result'),('sim/results.py','build_outcome'),('sim/results.py','validate_outcome'),('sim/mw17/harness.py','valid_seed')} | {('sim/mw17/observe.py',n) for n in ('frame_checks','compare_originals','inspect_replay','inspect_producers','observe_history','observe_both_orders')} | {('sim/mw17/producer.py',n) for n in ('build_producer_family','assess_stage_admission','assess_scfpe_expression')} | {('sim/mw17/campaign.py',n) for n in ('main','run_campaign','run_isolated','worker_result')},
 'M14': {('sim/core/physical.py',n) for n in ('_positive_component','_stability','seed_audit','validate_assembly','_validate_fresh_attachment')}
}
# G3R additive contracts: default census parity vs opt-in physical-H scope;
# host CLI observations are explicitly distinct from public RunOutcome evidence.
NEW_CONTRACT_INVENTORY.setdefault('M02', set()).add(('sim/mw17/engine.py', 'System.census'))
NEW_CONTRACT_INVENTORY['M03'].update({('sim/mw17/hosts.py', n) for n in
    ('run_host', '_escape_outcome', 'main', 'local_interface', 'run_relaxed',
     'registered_diagnostics', 'run_local_tas')})
NEW_CONTRACT_INVENTORY['M03'].update({('sim/mw17/observe.py', n) for n in
    ('evaluate_stage_scope', 'inspect_backward_deletion')})
INDEPENDENT_KINDS = {'frozen_predecessor', 'frozen_independent_graph_validator', 'captured_predecessor'}


def _required(value, key, kind):
    item = value.get(key)
    if not isinstance(item, kind) or not item:
        raise ValueError('missing or invalid comparison field: ' + key)
    return item


def _hash(value, length, field):
    if not isinstance(value, str) or not re.fullmatch('[0-9a-f]{'+str(length)+'}', value):
        raise ValueError('invalid immutable identity: ' + field)


def function_slice(path, function):
    """Return exact decorated function source range/hash, preserving file bytes."""
    data = Path(path).read_bytes()
    nodes = ast.parse(data.decode()).body
    node = None
    for name in function.split('.'):
        node = next((n for n in nodes if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)) and n.name == name), None)
        if node is None:
            raise ValueError('source function absent: ' + function)
        nodes = getattr(node, 'body', [])
    start = min([node.lineno]+[d.lineno for d in getattr(node, 'decorator_list', [])])
    end = node.end_lineno
    raw = b''.join(data.splitlines(keepends=True)[start-1:end])
    return {'start_line': start, 'end_line': end,
            'file_sha256': hashlib.sha256(data).hexdigest(),
            'slice_sha256': hashlib.sha256(raw).hexdigest()}


def validate_manifest(manifest, root=None):
    """Reject incomplete live comparison records; this never accepts MERGE/G1."""
    rows = _required(manifest, 'disposition_coverage', dict)
    seen = set(); checked = []
    for group in LIVE_GROUPS:
        row = _required(rows, group, dict)
        _hash(row.get('comparison_commit'), 40, group+'.comparison_commit')
        _hash(row.get('accepted_result_hash'), 64, group+'.accepted_result_hash')
        parity = row.get('accepted_source_slices', [])
        contracts = row.get('new_contract_slices', [])
        if not isinstance(parity,list) or not isinstance(contracts,list) or not parity+contracts:
            raise ValueError('missing live source records: '+group)
        declared = _required(row,'fixture_ids',list)
        required = LIVE_SLICE_INVENTORY[group] | NEW_CONTRACT_INVENTORY.get(group,set())
        covered = {(e.get('source_path'),e.get('function')) for e in parity+contracts}
        if covered != required:
            raise ValueError('omitted/undeclared live replacement function: '+group)
        for entry in parity+contracts:
            contract = entry in contracts
            sid = _required(entry, 'slice_id', str)
            if sid in seen:
                raise ValueError('duplicate live slice: ' + sid)
            seen.add(sid)
            expected_status='CONTRACT_TEST_SCOPE_ACCEPTED' if contract else 'ACCEPTED_COMPARISON_SCOPE'
            if entry.get('status') != expected_status:
                raise ValueError('slice lacks comparison-scope acceptance: ' + sid)
            if entry.get('G1_accepted') is not False or entry.get('MERGE_accepted') is not False:
                raise ValueError('comparison must not grant G1/MERGE: ' + sid)
            source = _required(entry, 'source_path', str)
            function = _required(entry, 'function', str)
            for field in ('file_sha256', 'slice_sha256', 'result_hash'):
                _hash(entry.get(field), 64, sid+'.'+field)
            _hash(entry.get('comparison_commit'), 40, sid+'.comparison_commit')
            if entry['comparison_commit'] != row['comparison_commit']:
                raise ValueError('row/slice comparison commit mismatch: ' + sid)
            lo, hi = entry.get('start_line'), entry.get('end_line')
            if type(lo) is not int or type(hi) is not int or not 1 <= lo <= hi:
                raise ValueError('invalid function range: ' + sid)
            predecessor = entry.get('predecessor')
            if predecessor is not None:
                _required(predecessor, 'path', str); _hash(predecessor.get('sha256'), 64, sid+'.predecessor')
            elif not contract:
                raise ValueError('missing predecessor: '+sid)
            else:
                authority=_required(entry,'contract_authority',dict)
                _required(authority,'path',str);_hash(authority.get('sha256'),64,sid+'.contract_authority')
            fixtures = _required(entry, 'fixture_ids', list)
            if any(not isinstance(x, str) or not x for x in fixtures):
                raise ValueError('invalid fixture IDs: ' + sid)
            if not set(fixtures) <= set(declared):
                raise ValueError('fixture IDs not declared by group: '+sid)
            _required(entry, 'scope', str)
            for consumer in _required(entry, 'consumers', list):
                _required(consumer, 'path', str); _required(consumer, 'function', str)
            validator = _required(entry, 'contract_validator' if contract else 'independent_validator', dict)
            _required(validator, 'path', str); _required(validator, 'scope', str)
            _hash(validator.get('sha256'), 64, sid+'.validator')
            _hash(validator.get('result_hash'), 64, sid+'.validator_result')
            vpath=Path(validator['path'])
            if vpath.is_absolute() or '..' in vpath.parts:
                raise ValueError('validator outside package: '+sid)
            if contract:
                if validator.get('kind')!='explicit_contract_tests' or not str(vpath).startswith('sim/tests/test_') or vpath.suffix!='.py':
                    raise ValueError('new contract needs explicit test predicates: '+sid)
                _required(validator,'expected_predicates',list)
            elif validator.get('kind') not in INDEPENDENT_KINDS or not str(vpath).startswith('sim/fixtures/') or not str(vpath).endswith('.py.txt'):
                raise ValueError('validator is not captured test-only frozen source: '+sid)
            if root is not None:
                base = Path(root).resolve(); candidate = (base/source).resolve()
                if not candidate.is_relative_to(base):
                    raise ValueError('source outside repository: ' + source)
                expected = function_slice(candidate, function)
                if any(entry[k] != v for k, v in expected.items()):
                    raise ValueError('live source range/hash drift: ' + sid)
                if predecessor is not None:
                    previous=(base/predecessor['path']).resolve()
                    if previous.is_relative_to(base) and previous.is_file():
                        if hashlib.sha256(previous.read_bytes()).hexdigest()!=predecessor['sha256']:
                            raise ValueError('captured predecessor bytes drift: '+sid)
                    else:
                        archive=_required(predecessor,'archive_pin',dict)
                        _hash(archive.get('sha256'),64,sid+'.predecessor_archive')
                        _required(archive,'member',str)
                        if archive.get('member_sha256')!=predecessor['sha256']:
                            raise ValueError('predecessor archive member pin mismatch: '+sid)
                        archive_path=Path(archive.get('path',''))
                        if archive_path.is_file():
                            if hashlib.sha256(archive_path.read_bytes()).hexdigest()!=archive['sha256']:
                                raise ValueError('predecessor archive bytes drift: '+sid)
                            with tarfile.open(archive_path) as captured:
                                member=captured.extractfile(archive['member'])
                                if member is None or hashlib.sha256(member.read()).hexdigest()!=predecessor['sha256']:
                                    raise ValueError('predecessor captured member bytes drift: '+sid)
                for consumer in entry['consumers']:
                    function_slice(base/consumer['path'],consumer['function'])
                frozen = (base/validator['path']).resolve()
                if not frozen.is_relative_to(base) or hashlib.sha256(frozen.read_bytes()).hexdigest() != validator['sha256']:
                    raise ValueError('independent validator bytes drift: ' + sid)
            checked.append({'group': group, 'slice_id': sid, 'source_path': source, 'function': function, 'kind':'new_contract_test' if contract else 'predecessor_comparison'})
    return {'status': 'MATCH', 'groups': list(LIVE_GROUPS), 'slices_checked': checked,
            'acceptance': 'comparison_scope_only', 'G1_accepted': False, 'MERGE_accepted': False}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(); parser.add_argument('--manifest', type=Path, required=True)
    parser.add_argument('--root', type=Path, required=True); args = parser.parse_args()
    result = validate_manifest(json.loads(args.manifest.read_text()), args.root)
    result['manifest_sha256'] = hashlib.sha256(args.manifest.read_bytes()).hexdigest()
    print(json.dumps(result, sort_keys=True))
