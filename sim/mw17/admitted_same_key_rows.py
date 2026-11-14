"""Two fixed admission repairs of 461-C4b; no call or history overrides."""
import hashlib
import json
from pathlib import Path

from . import copied_period, engine, hosts


SOURCE = Path(__file__).resolve().parents[1] / 'fixtures/hosts/legal-rows/461-C4b.json'


VARIANTS = ('C4c', 'C4d')


def build(variant='C4c'):
    """C4d additionally blocks OX01 after relocating one native period bend."""
    if variant not in VARIANTS:
        raise ValueError('unknown fixed admission variant: ' + str(variant))
    second = variant == 'C4d'
    source_bytes = SOURCE.read_bytes()
    base = json.loads(source_bytes)
    original = {name: hosts._word(base['paths'][name]) for name in ('W', 'O', 'P')}
    if second:
        replacements = {((9, -4), 'W50'): ((10, -5), 'W50'),
                        ((10, -4), 'W51'): ((11, -5), 'W51')}
        original = {name: [replacements.get(tile, tile) for tile in A] for name, A in original.items()}

    def blocked_prefix(A):
        if second:
            n = next(i for i, (p, _) in enumerate(A) if p == (10, -2))
            if [p for p, _ in A[n + 1:n + 3]] != [(9, -2), (8, -2)]:
                raise ValueError('source common cap run changed')
            detour = [(10, -3), (10, -4), (9, -4), (8, -4), (8, -3)]
            return A[:n + 1] + copied_period.word(detour, 'BlockD') + A[n + 2:]
        n = next(i for i, (p, _) in enumerate(A) if p == (9, -2))
        if A[n + 1][0] != (8, -2):
            raise ValueError('source common cap edge changed')
        return A[:n + 1] + [((9, -3), 'BlockA'), ((8, -3), 'BlockB')] + A[n + 1:]

    paths = {name: blocked_prefix(A) for name, A in original.items()}
    W = paths['W']
    wi = next(i for i, (p, _) in enumerate(W) if p == (5, -3))
    wj = next(i for i, (p, _) in enumerate(W) if p == (12, -4))
    reference = [engine.pump_word(W, wi, wj, n) for n in range(wj + 8)]
    fulltype_at = dict(reference)
    common = reference[:wj + 3] + [((15, -4), 'OX00'), ((15, -5), 'OX01')]
    continuations = {
        'O': [(15, -6), (15, -7), (14, -7)],
        'P': [(14, -5), (14, -6), (14, -7)],
    }
    for name, positions in continuations.items():
        A = paths[name]
        cut = next(i for i, (p, _) in enumerate(A) if p == (14, -7))
        paths[name] = common + [(p, fulltype_at[p]) for p in positions] + A[cut + 1:]
    model = copied_period.compile_host(
        '466-' + variant, paths, {name: 0 for name in paths}, hosts._word(base['seed']), [],
        {key: base[key] for key in ('m', 'h', 'ell2', 'zone')},
        {'hist': ('W', (5, -3), (12, -4)),
         'old': ('O', (5, -3), (26, -8)),
         'current': ('P', (5, -3), (27, -9))},
        rank_hi=('W54',), designate=False,
        scope='LOCAL-ONLY fixed admission repair; complete local domain, calls and admission require measurement.',
        provenance={'source_fixture': str(SOURCE.relative_to(Path(__file__).resolve().parents[2])),
                    'source_fixture_sha256': hashlib.sha256(source_bytes).hexdigest(),
                    'generator': 'sim/mw17/admitted_same_key_rows.py:build'},
        design={'fixed_attempt': 2 if second else 1, 'maximum_attempts': 2,
                'source_id': base['id'],
                'prefix_detour': ([[10, -2], [10, -3], [10, -4], [9, -4], [8, -4], [8, -3], [8, -2]]
                                   if second else [[9, -2], [9, -3], [8, -3], [8, -2]]),
                'blocked_native_OX_receiver': [8, -3],
                'removed_port': ['W45', 'E'],
                'new_port': ['W48', 'N'],
                'nominal_W_pair': {'i': wi, 'j': wj, 'delta': [7, -1]},
                'nominal_W_reference': [[*p, t] for p, t in reference],
                'nominal_W_P_fork_successor_index': wj + 3,
                'nominal_expected_cutoffs': {'W': wj, 'O': wi, 'P': wi},
                'frame_unpaid': base['design']['frame_unpaid'],
                'scope': 'Nominal fields are construction targets, not selected-call or history evidence.'})
    for name, point, delta in [('O', (26, -8), [21, -5]), ('P', (27, -9), [22, -6])]:
        model['design']['nominal_' + name + '_pair'] = {
            'i': wi, 'j': next(n for n, (p, _) in enumerate(paths[name]) if p == point), 'delta': delta}
    if second:
        model['design']['native_period_relocation'] = [
            {'type': 'W50', 'from': [9, -4], 'to': [10, -5]},
            {'type': 'W51', 'from': [10, -4], 'to': [11, -5]}]
        model['design']['blocked_native_OX01_receiver'] = [8, -4]
    return model


def fixture_text(model):
    return copied_period.fixture_text(model)
