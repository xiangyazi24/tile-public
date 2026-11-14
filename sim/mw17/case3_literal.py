"""One bounded, fail-closed entry point for the MW17 Case-3 implication test.

This is a verifier of supplied finite systems, not a generator or simulation
oracle. A missing premise is UNKNOWN; a finite no-escape certificate is not a
representation of the infinite target. Every derived history is local evidence
until all nine premise rows hold. Limits only produce UNKNOWN, never ESCAPE.
"""
from copy import deepcopy
import hashlib
import json

from . import engine, harness, premises, premise_construction, history
from .zone_admission import (FlippedLZone, check_relaxed_zone_admission,
                             check_simple_path_zone_admission)
from ..core import replay_literal

PREMISES = ('zone', 'complete-H', 'pair', 'ell', 'arm', 'E-construction',
            'seed', 'order', 'simulation')
DEFAULT_LIMITS = {'zone_states': 10000, 'zone_seconds': 2.0,
                  'path_states': 20000, 'census_nodes': 20000,
                  'pump_periods': 1000}


def row(status, reason, **evidence):
    if status not in ('HOLDS', 'RELAXED', 'FAILS', 'UNKNOWN'):
        raise ValueError('invalid premise status')
    if status == 'RELAXED' and 'weaker_class' not in evidence:
        raise ValueError('a relaxed premise must name its weaker class')
    return dict(status=status, reason=reason, **evidence)


def _unavailable(value):
    """Old direct-check APIs used FAILS also for unavailable evidence."""
    value = deepcopy(value)
    if value.get('evidence', {}).get('evidence_kind') == 'UNAVAILABLE':
        value['status'] = 'UNKNOWN'
    return value


def _input(value):
    if isinstance(value, engine.System):
        zone = value.zone
        if isinstance(zone, FlippedLZone):
            spec = {'kind': 'flippedL', 'm': zone.m, 'N': zone.N}
        elif hasattr(value, 'zone_description'):
            spec = deepcopy(value.zone_description)
        elif value.box is not None:
            spec = {'kind': 'box', 'box': list(value.box)}
        else:
            raise ValueError('callable zone requires a frozen JSON zone description')
        description = harness.to_json(value, spec)
    elif isinstance(value, dict):
        description = deepcopy(value)
    else:
        raise TypeError('run accepts a frozen MW17 description or engine.System')
    # No apply_plan: actual h/ell/N are checked, never silently rewritten.
    description = harness.resolve(description)
    zspec = description['zone']
    if zspec.get('kind') == 'flippedL':
        FlippedLZone(zspec['m'], zspec['N'])  # validate even if m differs from system m
    elif zspec.get('kind') == 'box':
        box = zspec.get('box', ())
        if len(box) != 4 or any(type(v) is not int for v in box) or box[0] > box[1] or box[2] > box[3]:
            raise ValueError('invalid inclusive integer box')
    else:
        raise ValueError('unsupported region description')
    if type(description.get('m', 1)) is not int or description.get('m', 1) <= 0:
        raise ValueError('system m must be a positive integer')
    return description, harness.from_json(description)


def run(system):
    """Return the premise table, full enumerated H, all pairs and frozen E calls.

    Optional ``literal_limits`` in a JSON input controls only finite budgets.
    A selected pair is fixed by increasing (j,i), before any replay. All pairs
    remain visible in the result. A nonempty missing call halts UNAVAILABLE.
    This function never starts a population search or edits its input.
    """
    out = {'schema': 'mw17-literal-case3/1', 'class_count': 0,
           'premises': {p: row('UNKNOWN', 'not checked yet') for p in PREMISES},
           'H': {'complete': False, 'members': []}, 'pairs_per_native': [],
           'E_per_native': [], 'history': {'policy': 'SOURCE_EVERY_E',
           'status': 'UNAVAILABLE', 'stages': []}, 'case3_events': [],
           'case3_candidates': [], 'admitted_case3_events': [],
           'uses': {'zone': 'USED: sound global no-escape prerequisite',
                    'ACCEPTED-N2': 'NOT USED: implementation repair only'},
           'scope': 'finite conditional diagnostics; no theorem instance is counted'}
    try:
        description, S = _input(system)
        frozen = json.dumps(description, sort_keys=True, separators=(',', ':'))
        out['input_sha256'] = hashlib.sha256(frozen.encode()).hexdigest()
        out['input'] = description
        limits = dict(DEFAULT_LIMITS)
        supplied = description.get('literal_limits', {})
        if set(supplied) - set(limits):
            raise ValueError('unrecognized literal limit')
        limits.update(supplied)
        for key, limit in limits.items():
            if isinstance(limit, bool) or not isinstance(limit, (int, float)) or limit <= 0:
                raise ValueError('limits must be positive finite numbers')
            import math
            if not math.isfinite(limit):
                raise ValueError('limits must be finite')
            if key != 'zone_seconds' and type(limit) is not int:
                raise ValueError('count limits must be integers')
        out['limits'] = limits
        physical = S.physical_system
        out['physical_identity'] = {'K': len({t.faces for t in physical.types.values()}),
                                    'aliases': dict(getattr(S, 'aliases', physical.aliases))}
        zspec = description['zone']
        exact_geometry = zspec.get('kind') == 'flippedL' and zspec.get('m') == S.m
        zone = FlippedLZone(S.m, zspec['N']) if exact_geometry else None
        region = zone if zone is not None else S.inbox
        admission = check_relaxed_zone_admission(physical, region,
            states_cap=limits['zone_states'], seconds=limits['zone_seconds'],
            path_states_cap=limits['path_states'])
        if admission['status'] == 'UNKNOWN':
            admission = check_simple_path_zone_admission(physical, region,
                path_states_cap=limits['path_states'], seconds=limits['zone_seconds'])
        out['zone_admission'] = admission
        if admission['status'] == 'NO':
            out['premises']['zone'] = row('FAILS', 'replayed producible tile leaves the declared region',
                                                   first_exit=admission['first_exit'])
        elif admission['status'] == 'UNKNOWN':
            out['premises']['zone'] = row('UNKNOWN', 'global containment search did not complete',
                                                     caps=admission.get('caps'))
        elif not exact_geometry:
            out['premises']['zone'] = row('RELAXED', 'containment only in supplied nonpaper region',
                                                       weaker_class='finite box/callable-region containment')
        elif S.h != zone.h:
            out['premises']['zone'] = row('RELAXED', 'literal zone containment but h differs from 10m',
                                                       weaker_class='global zone with changed success height',
                                                       actual_h=S.h, required_h=zone.h)
        else:
            out['premises']['zone'] = premises.check_zone(physical, zone, admission, h=S.h)
        try:
            H, exits, dead, count, positions = S.census(cap=limits['census_nodes'],
                                                       stop_on_zone_exit=False)
            out['H'] = {'complete': True, 'members': H,
                        'normalization': 'simple seed-disjoint words rooted adjacent to the full seed',
                        'normalization_gap': 'literal Definition 2.2/P[T] permits more syntax; no normalization theorem supplied',
                        'nodes': count, 'zone_exit_count': len(exits)}
            # This explicit weaker-class label prevents silently replacing the
            # literal printed path set by the seed-rooted implementation domain.
            out['premises']['complete-H'] = row('RELAXED',
                'exhaustive uncapped-result census in the stated seed-rooted convention',
                weaker_class='all simple seed-disjoint seed-rooted first-h paths',
                native_count=len(H), nodes=count, zone_pruning=False)
            if zone is not None and admission['status'] == 'YES':
                out['H']['independent_certificate_check'] = premises.check_complete_h(physical, zone, H, admission)
        except (RuntimeError, RecursionError) as exc:
            out['premises']['complete-H'] = row('UNKNOWN', 'first-h enumeration incomplete', error=str(exc))
            out['status'] = 'UNAVAILABLE_INCOMPLETE_H'
            return _finish(out)
        K = out['physical_identity']['K']
        expected_ell2 = 2*K*(3*S.m+1)+2*S.m+3
        out['premises']['ell'] = (row('HOLDS', 'literal line K(3m+1)+m+3/2', ell2=S.ell2)
            if S.ell2 == expected_ell2 else row('RELAXED', 'supplied line differs from paper',
            weaker_class='changed half-integer line, no Lemma 5.8 existence inference',
            actual_ell2=S.ell2, required_ell2=expected_ell2))
        if not isinstance(S.ell2, int) or S.ell2 % 2 != 1:
            out['premises']['ell'] = row('FAILS', 'ell is not half-integer')
        out['premises']['arm'] = (row('HOLDS', 'literal N=10K', N=zone.N)
            if zone is not None and zone.N == 10*K else row('RELAXED', 'arm/frame is not the paper N=10K',
            weaker_class='supplied geometric region, no target-width inference',
            actual_N=None if zone is None else zone.N, required_N=10*K))
        if zone is not None:
            out['premises']['seed'] = premises.check_seed(physical, zone)
        else:
            out['premises']['seed'] = row('RELAXED', 'stable seed in nonpaper frame',
                weaker_class='full supplied seed; origin supertile condition unestablished')
        if not physical.seed_validation['seed_stable']:
            out['premises']['seed'] = row('FAILS', 'full seed is unstable')
        # Absence of a representation certificate is not a disproved simulation.
        out['premises']['simulation'] = row('UNKNOWN', 'no full representation/clean terminal-shape/dynamics certificate supplied')
        if zone is not None and admission['status'] == 'YES':
            sim = premises.check_simulation(out['premises']['zone'], physical, zone, admission)
            if 'finite_support_size' in sim:
                out['premises']['simulation'] = sim
        paths = [r['path'] for r in H]
        missing_pair = []
        for hid, member in enumerate(H):
            pairs, crossing = engine.rep_pairs(S, member['path'], m=S.m)
            out['pairs_per_native'].append({'native_id': hid, 'pairs': pairs,
                                            'visible_crossing': crossing,
                                            'extra_restrictions': []})
            if not pairs: missing_pair.append(hid)
        out['premises']['pair'] = (row('FAILS', 'some natives have no six-condition literal pair',
            missing_native_ids=missing_pair) if missing_pair else
            row('HOLDS', 'all natives have a checked literal six-condition pair',
                native_count=len(H), extra_restrictions=[]))
        try:
            items = engine.order_H(S, H)
            if any(g is None for _, _, g in items):
                raise ValueError('native lacks selected visible ell crossing')
        except (ValueError, AssertionError, TypeError, IndexError) as exc:
            out['premises']['order'] = row('UNKNOWN', 'formal Section-6 order unavailable', error=str(exc))
            out['status'] = 'UNAVAILABLE_ORDER'
            return _finish(out)
        out['actual_order'] = [{'original_H_id': hid, 'word': word, 'visible_crossing': g}
                               for hid, word, g in items]
        calls = []
        out['E_per_native'] = calls
        for pos, (hid, word, g) in enumerate(items):
            pairs = out['pairs_per_native'][hid]['pairs']
            pair = min(pairs, key=lambda p: (p['j'], p['i'])) if pairs else None
            try:
                cert = engine.lemma_510(S, paths, word, pair, g,
                                       box_periods=limits['pump_periods']) if pair else None
            except (ValueError, KeyError, TypeError, IndexError, AssertionError, RuntimeError) as exc:
                cert = {'leaf': 'UNKNOWN', 'reason': 'maintained P1-P9 call unavailable',
                        'error': f'{type(exc).__name__}: {exc}'}
            call = {'item_pos': pos, 'native_id': hid, 'pair': pair, 'certificate': cert,
                    'selection': 'fixed first (j,i) before any history replay'}
            if cert and cert.get('leaf') in ('P4', 'P8a', 'P9'):
                try:
                    direct = premise_construction._direct_conclusion(S, H, hid, word, pair, g, cert)
                    call['direct_conclusion'] = row('FAILS' if direct.get('conclusion') else 'HOLDS',
                        'direct Definition5.9/Lemma5.10 conclusions', checks=direct)
                except (ValueError, KeyError, TypeError, IndexError, AssertionError) as exc:
                    call['direct_conclusion'] = row('UNKNOWN', 'direct check unavailable', error=str(exc))
            else:
                call['direct_conclusion'] = row('UNKNOWN', 'no enclosing conclusion2 record',
                                                leaf=None if cert is None else cert.get('leaf'))
            calls.append(call)
        out['E_per_native'] = calls
        direct_statuses = [c['direct_conclusion']['status'] for c in calls]
        out['premises']['E-construction'] = row(
            'FAILS' if 'FAILS' in direct_statuses else 'UNKNOWN' if 'UNKNOWN' in direct_statuses else 'HOLDS',
            'per-native maintained P1-P9 calls and direct conclusion checks',
            native_count=len(H), per_native=direct_statuses)
        alpha = dict(S.seed)
        records = []
        schedule = out['history']
        schedule.update(status='COMPLETE', initial_alpha=sorted(alpha.items()))
        from .case3_events import inspect_event
        for pos, ((hid, word, g), call) in enumerate(zip(items, calls)):
            cert = call['certificate']
            entry = {'item_pos': pos, 'native_id': hid, 'compatible_before':
                     not engine.conflicts(alpha, word, S), 'alpha_before': sorted(alpha.items())}
            schedule['stages'].append(entry)
            if cert is None or cert.get('leaf') not in ('P4', 'P8a', 'P9') or call['direct_conclusion']['status'] != 'HOLDS':
                entry.update(action='UNAVAILABLE', reason='missing or unchecked enclosing record')
                schedule.update(status='UNAVAILABLE', halted_at=pos)
                break
            E = cert['E']
            candidate = inspect_event(S, word, E, alpha, records, stage=pos)
            out['case3_candidates'].append(candidate)
            if candidate.get('status') == 'LITERAL_CASE3_ANTECEDENT':
                out['case3_events'].append(candidate)
            replay = replay_literal(physical, E, initial=alpha)
            if replay.get('stop') and replay['stop']['action'] == 'NO_LEGAL_ATTACHMENT':
                entry.update(action='UNAVAILABLE', reason='illegal E replay', stop=replay['stop'])
                schedule.update(status='UNAVAILABLE', halted_at=pos)
                break
            alpha = replay['assembly']
            entry.update(action='REPLAY', retained_word=replay['retained_word'], stop=replay['stop'],
                         alpha_after=sorted(alpha.items()))
            records.append({'stage': pos, 'F': replay['retained_word'], 'native': word,
                            'certificate': cert})
        schedule['final_alpha'] = sorted(alpha.items())
        order = premise_construction.check_order(S, out['H'], items, schedule)
        out['premises']['order'] = _unavailable(order)
        out['status'] = 'COMPLETE' if schedule['status'] == 'COMPLETE' else 'UNAVAILABLE_HISTORY'
        return _finish(out)
    except (ValueError, KeyError, TypeError, IndexError, AssertionError, RuntimeError) as exc:
        out['status'] = 'UNAVAILABLE'
        out['error'] = f'{type(exc).__name__}: {exc}'
        return _finish(out)


def _finish(out):
    out['all_literal_premises_hold'] = all(out['premises'][p]['status'] == 'HOLDS' for p in PREMISES)
    # A repair never counts an instance. Admission is visible independently.
    out['class_count'] = 0
    out['admitted_case3_events'] = (list(out['case3_events']) if out['all_literal_premises_hold'] else [])
    out['open'] = next((p + ': ' + out['premises'][p]['reason'] for p in PREMISES
                        if out['premises'][p]['status'] != 'HOLDS'), 'none')
    return out
