"""Four fixed row-E construction controls for packet 460.

The references in ``design`` are literal nominal pump words, not accepted
Lemma-5.10 certificates.  Every fixture leaves designated_pairs empty: the
common runner must choose canonical calls and check the actual chronology.
No catalog, family search, or production engine is implemented here.
"""
from . import copied_period as C
from . import engine as X


VARIANTS = ('base', 'delayed-fork', 'receiver-agreement', 'old-ray-repair')
IDS = dict(zip(VARIANTS, ('460-E1', '460-E2', '460-E3', '460-E4')))
SCOPE = ('LOCAL construction control; canonical calls, complete local H and '
         'chronology must be measured separately; no frozen frame or confinement claim')


def early_stop_host(variant='base'):
    """Compile one finite full-table attempt; no expected call is installed."""
    if variant not in VARIANTS:
        raise ValueError('unknown early-stop variant: ' + str(variant))
    shared = C.word(C.expand([(-3, 0), (7, 0)]),
                    ['T0', 'T1', 'T2', 'T3', 'T4', 'T5', 'T6',
                     'Oi', 'C', 'E2', 'J'])
    repair = variant == 'old-ray-repair'
    old_waypoints = ([(8, 0), (8, -3), (2, -3), (2, -1),
                      (1, -1), (1, -4), (16, -4), (16, 5)] if repair
                     else [(8, 0), (8, 5)])
    O = shared + [((8, 0), 'D')] + C.word(C.expand(old_waypoints)[1:], 'OT')
    # This is a finite word identity, computed by the existing pump formula.
    old_reference = [X.pump_word(O, 7, 10, n) for n in range(15)]
    fork_x = 10 if variant == 'delayed-fork' else 8
    fork_source = next(n for n, (p, _) in enumerate(old_reference) if p == (fork_x, 0))
    tail = C.expand([(fork_x, 0), (fork_x, -1), (6, -1),
                     (6, -2), (14, -2), (14, 5)])[1:]
    P = old_reference[:fork_source + 1] + C.word(tail, 'PT')
    if variant == 'receiver-agreement':
        # Make the first copied receiver agree, while the second still differs.
        rename = lambda A: [(p, 'T2' if t == 'T6' else t) for p, t in A]
        O, P, old_reference = map(rename, (O, P, old_reference))
    seed, bonds = C.seed_from([
        ([(-4, 0)], None),
        (C.expand([(-4, 1), (-4, 7), (12, 7), (12, 0)]), (-4, 0)),
    ])
    current_reference = [X.pump_word(P, 1, 5, n) for n in range(15)]
    tri = lambda A: [[p[0], p[1], t] for p, t in A]
    design = {
        'target_row': 'E: complete minimum stop carrier, SIDE_FP true, k_P < u <= q',
        'variant': variant,
        'purpose': {
            'base': 'Immediate copied-type disagreement before a later geometric fork.',
            'delayed-fork': 'Move the A/P fork two stored old tiles later without changing the early pair.',
            'receiver-agreement': 'Agree at the first copied receiver; move the first wrong request one tile later.',
            'old-ray-repair': 'Route O below the early pair to hide it; audit the earlier crossing of the nominal old cutoff ray.',
        }[variant],
        'nominal_old_pair': {'i': 7, 'j': 10, 'delta': [3, 0]},
        'nominal_current_pair': {'i': 1, 'j': 5, 'delta': [4, 0]},
        'nominal_old_reference_E': tri(old_reference),
        'nominal_current_reference_E': tri(current_reference),
        'nominal_excluded_seed_position': [12, 0],
        'nominal_fork_current_index': fork_source + 1,
        'nominal_first_wrong_index': 7 if variant == 'receiver-agreement' else 6,
        'reference_scope': 'Literal positive pump prefixes only; no selected-call or family-admission claim.',
        'canonical_obstruction_to_check': (
            'O tail hides both the competing early j-ray and the nominal old j-ray.' if repair else
            'The early current pair also belongs to O, preceding the nominal old pair in (j,i) order.'),
        'seed_scope': 'Explicit stable connected seed reaches y=7 while h=5; LOCAL frame only.',
    }
    return C.compile_host(
        IDS[variant], {'O': O, 'P': P}, {'O': 0, 'P': 0}, seed, bonds,
        {'m': 1, 'h': 5, 'ell2': -5,
         'zone': {'kind': 'box', 'box': [-4, 17, -5, 7]}},
        {'old': ('O', (4, 0), (7, 0)), 'current': ('P', (-2, 0), (2, 0))},
        rank_hi=('D',), designate=False, design=design, scope=SCOPE,
        provenance={'plan': '[historical locator omitted] row E',
                    'source_rows': ['434 section 3.3', '452 sections 2.3-2.4'],
                    'nearest_builder': 'copied_period.compile_host (454)',
                    'generator': 'sim/mw17/early_stop_rows.py:early_stop_host'})


def fixture_text(model):
    return C.fixture_text(model)
