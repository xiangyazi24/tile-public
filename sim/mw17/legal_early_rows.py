"""Fixed row-E domain repairs for packet 461 (LOCAL-ONLY).

The 460 early-pair interface is preserved.  O exits below the native shared
row, allowing the connected seed to stay below h.  The maintained seed-shield
builder fills only the complement of the named paths and nominal references.
No certificate or designated-call override is installed: the common observer
must enumerate all roots and freeze the canonical calls before any replay.
"""
from . import actual_history, copied_period, early_stop_rows, hosts


VARIANTS = ('base', 'receiver-agreement')
IDS = dict(zip(VARIANTS, ('461-E1', '461-E2')))


def legal_early_host(variant='base'):
    """Compile a literal table and below-h connected shield, without calls."""
    if variant not in VARIANTS:
        raise ValueError('unknown legal-early variant: ' + str(variant))
    C = copied_period
    source = early_stop_rows.early_stop_host(variant)
    words = {name: hosts._word(w) for name, w in source['paths'].items()}
    words['O'] = (words['O'][:11] + [((8, 0), 'D')]
                  + C.word(C.expand([(8, 0), (8, -3), (16, -3), (16, 5)])[1:], 'OT'))
    seed, bonds = C.seed_from([
        ([(-4, 0)], None),
        (C.expand([(-4, 1), (-4, 4), (12, 4), (12, 0)]), (-4, 0)),
    ])
    design = dict(source['design'])
    design.update(
        repair='Below-h seed plus connected shield; O exits below shared row and climbs x=16.',
        seed_scope='Connected stable seed below h; extended shield violates frozen frame.',
        domain_requirement='Complete all-root catalog and REP for every word must be measured.',
        prior_scale_defect='460 shortcut translated tower produced an earlier word with no REP.',
        nominal_reference_scope='Unchanged literal design references; neither is an accepted canonical call.',
    )
    model = C.compile_host(
        IDS[variant], words, {'O': 0, 'P': 0}, seed, bonds,
        {'m': 1, 'h': 5, 'ell2': -5, 'zone': {'kind': 'box', 'box': [-4, 17, -4, 5]}},
        {'old': ('O', (4, 0), (7, 0)), 'current': ('P', (-2, 0), (2, 0))},
        rank_hi=('D',), designate=False, design=design,
        scope='LOCAL-ONLY repaired row-E domain; frozen frame and production confinement not supplied.',
        provenance={'plan': '[historical locator omitted] row E',
                    'prior_interface': 'sim/mw17/early_stop_rows.py:early_stop_host',
                    'shield_builder': 'sim/mw17/actual_history.py:connected_seed_shield',
                    'generator': 'sim/mw17/legal_early_rows.py:legal_early_host'},
    )
    protected = {p for word in words.values() for p, _ in word}
    for name in ('nominal_old_reference_E', 'nominal_current_reference_E'):
        protected.update((x, y) for x, y, _ in design[name])
    model = actual_history.connected_seed_shield(model, protected)
    model['id'] = IDS[variant]
    model['K'] = len({tuple(row) for row in model['table_NESW'].values()})
    return model


def fixture_text(model):
    return copied_period.fixture_text(model)
