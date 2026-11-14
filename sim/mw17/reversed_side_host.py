"""One isolated exterior SIDE-true construction for reversed clause (B).

The old word is 473-I3's O.  The new P follows the old nominal pump through
W46, then takes the source P's lower tail.  Only these two words contribute
ports to the rebuilt full table.  No catalog, call, or history is designated.
"""
import hashlib
import json
from pathlib import Path

from . import copied_period, engine, hosts, isolated_late_host


SOURCE = Path(__file__).resolve().parents[1] / 'fixtures/hosts/legal-rows/473-I3.json'


def build():
    raw = SOURCE.read_bytes()
    source = json.loads(raw)
    O, source_P = (hosts._word(source['paths'][n]) for n in ('O', 'P'))
    index = lambda A, p: next(i for i, (q, _) in enumerate(A) if p == q)
    i, j = index(O, (5, -3)), index(O, (12, -4))
    seam_P = index(source_P, (14, -7))
    # A literal finite portion of the native pump, not a returned certificate.
    nominal = [engine.pump_word(O, i, j, n) for n in range(j + 6)]
    if nominal[-1] != source_P[seam_P]:
        raise ValueError('source splice is not a positioned full-tile agreement')
    P = nominal + source_P[seam_P + 1:]
    model = copied_period.compile_host(
        '477-R1', {'O': O, 'P': P}, {'O': 0, 'P': 0}, hosts._word(source['seed']), [],
        {k: source[k] for k in ('m', 'h', 'ell2', 'zone')},
        {'old': ('O', (5, -3), (12, -4)), 'current': ('P', (5, -3), (26, -8))},
        rank_lo=('W54',), designate=False,
        scope='LOCAL-ONLY reversed-clause-(B) candidate; no selected calls or actual admission presumed.',
        provenance={'source_fixture': str(SOURCE.relative_to(Path(__file__).resolve().parents[2])),
                    'source_fixture_sha256': hashlib.sha256(raw).hexdigest(),
                    'generator': 'sim/mw17/reversed_side_host.py:build'},
        design={'fixed_variant': 'R1', 'order_mode': 'clause_b_reversed',
                'nominal_old_pair': {'i': i, 'j': j, 'delta': [7, -1]},
                'nominal_current_pair': {'i': i, 'j': index(P, (26, -8)), 'delta': [21, -5]},
                'source_P_splice_index': seam_P, 'nominal_old_splice_index': len(nominal) - 1,
                'nominal_old_prefix': [[*p, t] for p, t in nominal],
                'fork_position': [14, -7], 'incoming': 'S', 'old_next': 'E', 'current_next': 'S',
                'expected_turn_ranks': {'old': 0, 'current': 1},
                'type_rank_choice': 'W54 has lower numeric rank than W42 in the one fixed full-system order.',
                'rank_scope': 'The same ranks apply to path order and every geometric/type priority call; no per-query rank change.',
                'SIDE_normalization': 'SIDE_FP=true means current P is priority relative to the retained old branch.',
                'geometry_scope': 'Nominal pump and fork are design targets; use actual fixed call and retained replay for admission.'})
    model['design']['isolation'] = isolated_late_host.isolation_audit(model)
    return model


def fixture_text(model):
    return copied_period.fixture_text(model)
