"""One fixed same-selected-key C2 construction for 461 (LOCAL-ONLY).

W's original-prefix pump stop is retained from 408-B.  O and P take different
long pairs after hiding W's raw cutoff ray.  The proposed P8a branches are
design data only: the common observer must enumerate all local first-h words
and freeze canonical calls before replay.  No remote seed stops are retained.
"""
import json
from pathlib import Path

from . import copied_period as C, engine, hosts


SOURCE = Path(__file__).resolve().parents[1] / 'fixtures/hosts/actual-history/408-B.json'


VARIANTS = ('low-approach', 'visible-pair-repair')


def build(variant='visible-pair-repair'):
    """Literal full-table candidate; singleton seed, no designated calls."""
    if variant not in VARIANTS:
        raise ValueError('unknown fixed same-key variant: ' + str(variant))
    repair = variant == 'visible-pair-repair'
    base = json.loads(SOURCE.read_text())
    original_W = hosts._word(base['paths']['W'])
    if repair:
        cap = C.expand([(14, 6), (30, 6), (30, -5), (27, -5),
                        (27, -4), (26, -4), (26, 4), (14, 4)])
        W = original_W[:18] + C.word(cap[1:-1], 'CAP') + original_W[19:69]
        W += C.word(C.expand([(11, -8), (34, -8), (34, 26)])[1:], 'WX')
    else:
        W = original_W + C.word(C.expand([(20, 20), (20, 26)])[1:], 'WX')
    # The old first-h level was20 before translation.  Extend the private
    # tower so the translated host has h=20=10m, with seed at(0,0).
    wi = next(n for n, (p, _) in enumerate(W) if p == (1, 3))
    wj = next(n for n, (p, _) in enumerate(W) if p == (8, 2))
    reference = [engine.pump_word(W, wi, wj, n) for n in range(wj + 8)]
    fulltype_at = dict(reference)
    O = reference[:wj + 3] + C.word([(11, 2), (11, 1)], 'OX')
    O += [(p, fulltype_at[p]) for p in [(10, 1), (10, 0), (10, -1)]]
    old_route = ([(10, -1), (10, -2), (6, -2), (6, -3),
                  (21, -3), (21, -2), (22, -2)] if repair else
                 [(10, -1), (10, -2), (6, -2), (6, -6),
                  (26, -6), (26, -4), (22, -4), (22, -2)])
    route_word = C.word(C.expand(old_route)[1:], 'OR')
    # The repaired route passes an already retained W tile; full identity is
    # required, not just the incoming glue.  This does not assert installation.
    O += [(p, fulltype_at[p] if p in fulltype_at else t) for p, t in route_word]
    O += [((23, -2), W[wi + 1][1])]
    old_tail = ([(23, -2), (23, -6), (31, -6), (31, 26)] if repair else
                [(23, -2), (23, -3), (27, -3), (27, 26)])
    O += C.word(C.expand(old_tail)[1:], 'OT')
    P = reference[:wj + 5]
    P += [(p, fulltype_at[p]) for p in [(11, 0), (11, -1), (10, -1)]]
    current_route = ([(10, -1), (10, -2), (6, -2), (6, -4),
                      (22, -4), (22, -3), (23, -3)] if repair else
                     [(10, -1), (10, -2), (6, -2), (6, -7),
                      (27, -7), (27, -5), (23, -5), (23, -3)])
    P += C.word(C.expand(current_route)[1:], 'PR')
    P += [((24, -3), W[wi + 1][1])]
    current_tail = ([(24, -3), (24, -7), (32, -7), (32, 26)] if repair else
                    [(24, -3), (24, -4), (28, -4), (28, 26)])
    P += C.word(C.expand(current_tail)[1:], 'PT')
    shift = lambda A: [((x + 4, y - 6), t) for (x, y), t in A]
    words = {name: shift(A) for name, A in [('W', W), ('O', O), ('P', P)]}
    model = C.compile_host(
        '461-C4b' if repair else '461-C4a', words, {name: 0 for name in words}, [((0, 0), 'Seed')], [],
        {'m': 2, 'h': 20, 'ell2': 3, 'zone': {'kind': 'box', 'box': [-2, 40, -15, 20]}},
        {'hist': ('W', (5, -3), (12, -4)),
         'old': ('O', (5, -3), (26, -8)),
         'current': ('P', (5, -3), (27, -9))},
        rank_hi=('W54',), designate=False,
        scope='LOCAL-ONLY same-key C2 candidate; singleton cross seed; full calibration/confinement unprovided.',
        provenance={'source_model': str(SOURCE.relative_to(Path(__file__).resolve().parents[2])),
                    'source_row': '408-B W original only; all other originals/seed routes discarded',
                    'target': '463.10 / 465.7 opposite cutoff order',
                    'generator': 'sim/mw17/legal_same_key_rows.py:build'},
        design={'translation': [4, -6], 'fixed_variants': 2, 'variant': variant,
                'repair': 'Place both long-pump stops in the shared prepair cap; the later routes never cross their j rays below j.' if repair else None,
                'nominal_W_pair': {'i': wi, 'j': wj, 'delta': [7, -1]},
                'nominal_O_delta': [21, -5], 'nominal_P_delta': [22, -6],
                'nominal_W_reference': [[p[0] + 4, p[1] - 6, t] for p, t in reference],
                'nominal_W_P_fork_sender_index': wj + 4,
                'nominal_W_P_fork_successor_index': wj + 5,
                'nominal_expected_cutoffs': {'W': wj, 'O': wi, 'P': wi},
                'nominal_O_wrong_owner': [14, -7] if repair else [7, -4],
                'nominal_P_wrong_owner': [6, -4],
                'scope': 'Expected fields are construction targets, not certificate overrides.',
                'frame_unpaid': ['ell_inventory_calibration', 'N_and_true_zone', 'all_production_confinement']})
    for name in ('O', 'P'):
        A = words[name]
        point = (26, -8) if name == 'O' else (27, -9)
        model['design']['nominal_' + name + '_pair'] = {
            'i': wi, 'j': next(n for n, (p, _) in enumerate(A) if p == point),
            'delta': model['design']['nominal_' + name + '_delta']}
    return model


def fixture_text(model):
    return C.fixture_text(model)
