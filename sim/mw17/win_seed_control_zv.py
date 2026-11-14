"""Root-designed weak scheduler control: clean singleton seed but no REP pairs.

The proposed words are legal and own-conflicting, but are not Lemma 5.10
outputs. Direct use of traverse intentionally bypasses its GOOD-call unpacker;
all results are scoped to this weak fixed-word control, not WIN-SEED's premises.
"""
import argparse
import copy
import hashlib
import json
from pathlib import Path
import resource
import signal
import subprocess
import sys

if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
    __package__ = 'sim.mw17'


def source_pins():
    root = Path(__file__).resolve().parents[2]
    names = subprocess.check_output(['rg', '--files', 'sim', '-g', '*.py'], cwd=root, text=True).splitlines()
    return {n: hashlib.sha256((root/n).read_bytes()).hexdigest() for n in names}


BOOT = source_pins()
from . import actual_history as AH, copied_period, engine, hosts, shift4_zs
from ..core import legal_attachments, replay_literal, seed_audit
from ..results import snapshot


def build():
    """Compile exactly the five assigned paths; every bond class starts private."""
    a, b, c, d = ((1, 0), 'A'), ((2, 0), 'B'), ((3, 0), 'C'), ((4, 0), 'D')
    u, v = ((2, 1), 'U'), ((2, 2), 'V')
    words = {
        'P': [a, b, c, d] + [((5, y), 'P'+str(y)) for y in range(11)],
        'Q': [a, b, u, v] + [((2, y), 'Q'+str(y)) for y in range(3, 11)],
        'EP': [a, b, u, ((3, 1), 'X'), ((3, 0), 'Y')],
        'EQ': [a, b, c, d, ((4, 1), 'L'), ((3, 1), 'M'), ((3, 2), 'N'), ((2, 2), 'Z')],
        'F': [((1, 0), 'F')],
    }
    return copied_period.compile_host('502-weak-fixed-word-control', words,
        {n: 0 for n in words}, [((0, 0), 'S')], [],
        {'m': 1, 'h': 10, 'ell2': 3, 'zone': {'kind': 'box', 'box': [0, 5, 0, 10]}}, {},
        designate=False, scope='WEAK CONTROL ONLY: proposed own words; no REP and no GOOD legal calls',
        provenance={'generator': 'sim/mw17/win_seed_control_zv.py:build', 'design': 'root-assigned five-path table'})


def measure(*, census_cap=2000, seconds=2):
    """Tiny complete path queries and direct weak-input fixed-word traversal."""
    from . import win_seed_zv as W
    model = build(); S = shift4_zs.system(model); ps = S.physical_system
    paths = {n: hosts._word(w) for n, w in model['paths'].items()}
    c = AH.local_first_height(S, node_cap=census_cap, seconds=seconds, max_words=10)
    sentinel_model = copy.deepcopy(model); sentinel_model['h'] = 11
    boundary = AH.local_first_height(shift4_zs.system(sentinel_model), node_cap=census_cap, seconds=seconds, max_words=10)
    H = [paths['P'], paths['Q']]
    replay = {n: replay_literal(ps, p) for n, p in paths.items()}
    EP_EQ = replay_literal(ps, paths['EQ'], initial=replay['EP']['assembly'])
    EQ_EP = replay_literal(ps, paths['EP'], initial=replay['EQ']['assembly'])
    rep = [engine.rep_pairs(S, p, S.m)[0] for p in H]
    calls = {i: {'leaf': 'UNPROVEN_FIXED_WORD', 'E': paths[n]} for i, n in enumerate(['EP', 'EQ'])}
    own = {i: W.C.first_conflict(S, calls[i]['E'], H[i]) for i in range(2)}
    # Necessary EC-family fields only: no invented stop z, branch D or leaf.
    ec_witnesses = []
    for name in ['EP', 'EQ']:
        E, P = paths[name], paths['P']; k = 0
        r = next(i for i, (a, b) in enumerate(zip(E, P)) if a != b)-1
        incoming = engine.heading(E[r-1][0], E[r][0])
        dP = engine.heading(P[r][0], P[r+1][0])
        dE = engine.heading(E[r][0], E[r+1][0])
        g = engine.ell_glue(E, S.ell2); gP = engine.ell_glue(P, S.ell2)
        ranks = [engine.turn_rank(incoming, dP, g['sign']), engine.turn_rank(incoming, dE, g['sign'])]
        ray = engine.ray_hit(E[k][0][0]+E[k+1][0][0], E[k][0][1], P)
        ec_witnesses.append({'proposed_word': name, 'native_witness': 'P', 'proposed_k': k,
            'typed_agreement_through': r, 'departure_site': E[r][0], 'incoming': incoming,
            'native_departure': dP, 'proposed_departure': dE, 'turn_ranks_native_proposed': ranks,
            'cutoff_edge': [E[k], E[k+1]], 'cutoff_midpoint': [1.5, 0], 'lower_ray_hit_indices': ray,
            'selected_ell_proposed': g, 'selected_ell_native': gP,
            'necessary_EC_obstruction': r >= k+1 and ranks[0] > ranks[1] and not ray and g == gP,
            'scope': 'Necessary EC candidate fields only; no call certificate, stop z, branch D or leaf asserted'})
    expected = {AH.physical_key(S, p) for p in H}
    actual = {AH.physical_key(S, hosts._word(x['path'])) for x in c['words']}
    dag = W.traverse(S, H, calls, own, states_cap=32, edges_cap=64, seconds=seconds)
    Falpha = replay['F']['assembly']
    checks = {
        'complete_H_exactly_P_Q': c['status'] == 'COMPLETE_LOCAL_H' and actual == expected,
        'all_positive_paths_box_confined': boundary['status'] == 'COMPLETE_LOCAL_H' and not boundary['words'] and boundary['zone_cut_prefixes'] == 0,
        'all_five_words_seed_producible': all(x['stop'] is None for x in replay.values()),
        'seed_origin_singleton_h_10m': model['seed'] == [[0, 0, 'S']] and S.h == 10*S.m,
        'EP_blocks_P_compatible_Q': not W.compatible(S, replay['EP']['assembly'], H[0]) and W.compatible(S, replay['EP']['assembly'], H[1]),
        'EQ_blocks_Q_compatible_P': not W.compatible(S, replay['EQ']['assembly'], H[1]) and W.compatible(S, replay['EQ']['assembly'], H[0]),
        'EP_first_EQ_stop_C_Y': EP_EQ['stop'] and EP_EQ['stop']['index'] == 2 and EP_EQ['stop']['requested_type'] == 'C' and EP_EQ['stop']['owner_type'] == 'Y',
        'EQ_first_EP_grows_U_stops_X_M': EQ_EP['stop'] and EQ_EP['stop']['index'] == 3 and EQ_EP['stop']['requested_type'] == 'X' and EQ_EP['stop']['owner_type'] == 'M' and any(e['action'] == 'GROW' and e['requested_type'] == 'U' for e in EQ_EP['events']),
        'proposed_fixed_word_WIN_false': dag['status'] == 'COMPLETE_EXACT_OWN_WORD_DAG' and dag['WIN_seed'] is False,
        'foreign_F_terminal_blocks_both': not list(legal_attachments(ps, Falpha)) and all(not W.compatible(S, Falpha, p) for p in H),
        'both_missing_REP': rep == [[], []],
        'both_proposed_words_have_independent_EC_obstruction': all(x['necessary_EC_obstruction'] for x in ec_witnesses),
    }
    return {'model': model, 'H': H, 'seed_audit': seed_audit(ps), 'census': c, 'sentinel_h11_boundary': boundary,
        'individual_replays': replay, 'EP_first_EQ': EP_EQ, 'EQ_first_EP': EQ_EP, 'REP_pairs': rep,
        'selected_ell': [engine.ell_glue(p, S.ell2) for p in H], 'proposed_words': calls, 'own_conflict_indices': own,
        'necessary_EC_witnesses': ec_witnesses, 'weak_fixed_word_DAG': dag, 'checks': checks, 'checks_all': all(checks.values()),
        'first_missing_call_premise': 'Both complete-H natives have NO_REP; no legal Lemma 5.10 call or GOOD-call claim',
        'scope': 'Weak fixed-word control only; traverse called directly with UNPROVEN_FIXED_WORD, bypassing GOOD-call unpack explicitly. Not task(2) admissible counterexample.'}


def main():
    p = argparse.ArgumentParser(); p.add_argument('--out', type=Path, required=True); args = p.parse_args()
    if args.out.exists(): raise FileExistsError(args.out)
    resource.setrlimit(resource.RLIMIT_CPU, (8, 9)); signal.alarm(20)
    before = source_pins(); result = measure()
    root = Path(__file__).resolve().parents[2]; imported = set()
    for n, m in tuple(sys.modules.items()):
        f = getattr(m, '__file__', None)
        if f and (n == 'sim' or n.startswith('sim.')):
            f = Path(f).resolve()
            if f.suffix == '.py' and f.is_relative_to(root): imported.add(str(f.relative_to(root)))
    after = source_pins(); imported = sorted(imported)
    maps = [{n: src[n] for n in imported} for src in [BOOT, before, after]]
    result.update(source_commit=subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=root, text=True).strip(),
        source_before_import=maps[0], source_before=maps[1], source_after=maps[2], source_stable=maps[0] == maps[1] == maps[2])
    result['status'] = 'MEASURED_WEAK_CONTROL' if result['checks_all'] and result['source_stable'] else 'FAILED_OR_UNKNOWN'
    args.out.parent.mkdir(parents=True, exist_ok=True); args.out.write_text(json.dumps(snapshot(result), separators=(',', ':'))+'\n')
    return 0 if result['status'] == 'MEASURED_WEAK_CONTROL' else 1


if __name__ == '__main__':
    raise SystemExit(main())
