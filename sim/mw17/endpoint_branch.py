"""Endpoint-branch objects and the fork-relative terminal fields when there is no fork.

When the retained older word A=F_O and the current original P agree from their
common selected ell edge until A exhausts (observe.aligned_geometric_fork status
EXHAUSTION_OR_IDENTICAL, delta=None), the fork-relative fields of the Case-3
ledger have no fork index. CASE3-PAPER-PROOF.md section 7 supplies the printed
endpoint objects that take its place:

  (u, a)   orientation (7.1): P[p..u] = A[f..a] with a = last(A);
  Q_end    the endpoint splice (7.2): A[0..a] ++ P[u+1..];
  r_0,d_0  (7.4.1): r_0 = min(a, j_O), d_0 = p + (r_0 - f), so that
           O[0..r_0] ++ P[d_0+1..] = Q_end;
  R_PO     the reverse word (7.4.2): P[0..d_0] ++ O[r_0+1..];
  collar   the cutoff sender O[j_O], its first copied receiver E_O[j_O+1]
           against the native O[j_O+1], and the endpoint tile A[a] = P[u].

The endpoint departure index u+1 plays the role of delta. The closing outputs
(7.5) E1 (an earlier compatible word), E2/E3 (an explicit word in the fixed old
or current P4 family), E4 and E5 are evaluated by the caller's other fields;
this module supplies E1-E3 over the explicit endpoint words and every two-word
splice of P with O or E_O at a typed contact (which contains every splice
through the collar), plus the post-endpoint local-H search.

Every value is a finite measurement at the scope of the supplied words and
calls. Nothing here asserts complete H, the frozen frame or confinement.
"""
from . import engine as X
from . import history, observe, splice_closure

SPLICE_CAP = 400


def _same(S, a, b):
    return tuple(a[0]) == tuple(b[0]) and observe._type_equal(S, a[1], b[1])


def _key(S, word):
    return tuple((tuple(p), tuple(S.types[t][d] for d in 'NESW')) for p, t in word)


def _field(value, fires, status='MEASURED', **extra):
    return dict(extra, value=value, fires=fires, status=status)


def endpoint_objects(S, P, O, A, old_cert):
    """The section-7 endpoint objects of (P, O, A=F_O, old call), or a reason they do not exist."""
    P, O, A = observe._word(P), observe._word(O), observe._word(A)
    fork = observe.aligned_geometric_fork(S, P, A)
    out = {'fork_status': fork.get('status'), 'common_selected_edge': fork.get('common_selected_edge')}
    if fork.get('status') != 'EXHAUSTION_OR_IDENTICAL':
        return dict(out, status='NOT_ENDPOINT_BRANCH')
    if not fork.get('common_selected_edge'):
        return dict(out, status='NO_COMMON_SELECTED_EDGE')
    p, f = fork['p'], fork['f']
    a = len(A) - 1
    u = p + (a - f)
    if u >= len(P) - 1:
        return dict(out, status='P_EXHAUSTS_FIRST', p=p, f=f, a=a, u=u)
    if not all(_same(S, x, y) for x, y in zip(A[f:], P[p:u + 1])):
        return dict(out, status='TYPE_DIFFERENCE_BEFORE_EXHAUSTION', p=p, f=f)
    contacts = observe.typed_contacts(S, P, A, 0)
    last = max(contacts) if contacts else None
    j_O = old_cert.get('j', old_cert['k'])
    r0 = min(a, j_O)
    d0 = p + (r0 - f)
    E_O = observe._word(old_cert['E'])
    collar = {'sender': {'O_index': j_O, 'tile': O[j_O] if j_O < len(O) else None},
              'copied_receiver': E_O[j_O + 1] if j_O + 1 < len(E_O) else None,
              'native_receiver': O[j_O + 1] if j_O + 1 < len(O) else None,
              'endpoint_tile': A[a], 'endpoint_P_index': u}
    collar['receiver_differs'] = (collar['copied_receiver'] is not None and collar['native_receiver'] is not None
                                  and tuple(collar['copied_receiver'][0]) == tuple(collar['native_receiver'][0])
                                  and not observe._type_equal(S, collar['copied_receiver'][1], collar['native_receiver'][1]))
    return dict(out, status='ENDPOINT', p=p, f=f, a=a, u=u, departure_index=u + 1,
                global_last_agreement=None if last is None else {'P_index': last[0], 'A_index': last[1]},
                global_last_is_endpoint=last == (u, a), j_O=j_O, a_le_j_O=a <= j_O, r_0=r0, d_0=d0,
                Q_end=A + P[u + 1:], Q_end_equals_P=_key(S, A + P[u + 1:]) == _key(S, P),
                Q_end_equals_O_splice=_key(S, A + P[u + 1:]) == _key(S, O[:r0 + 1] + P[d0 + 1:]),
                R_PO=P[:d0 + 1] + O[r0 + 1:], collar=collar,
                O_P_contacts_after_sender=[(d, r) for d, r in observe.typed_contacts(S, P, O, 0) if r > j_O])


def endpoint_words(S, P, O, E_O, objects, *, cap=SPLICE_CAP):
    """Q_end, R_PO and every one-seam splice of P with O or E_O at a typed contact, deduplicated.

    Splices X[0..r] ++ P[d+1..] and P[0..d] ++ X[r+1..] for each typed contact
    P[d] = X[r], X in (O, E_O). Returns (words, capped); each word is
    (name, word) with P itself kept only as Q_end (the E2 test with W_old=Q_end=P).
    """
    P, O, E_O = observe._word(P), observe._word(O), observe._word(E_O)
    seen, words = set(), []

    def add(name, W, keep_P=False):
        k = _key(S, W)
        if k in seen or (k == _key(S, P) and not keep_P):
            return
        seen.add(k); words.append((name, W))
    add('Q_end', objects['Q_end'], keep_P=True)
    add('R_PO', objects['R_PO'])
    capped = False
    for label, Xw in (('O', O), ('E_O', E_O)):
        for d, r in observe.typed_contacts(S, P, Xw, 0):
            if len(words) >= cap:
                capped = True; break
            add('%s[0..%d]+P[%d..]' % (label, r, d + 1), Xw[:r + 1] + P[d + 1:])
            add('P[0..%d]+%s[%d..]' % (d, label, r + 1), P[:d + 1] + Xw[r + 1:])
    return words, capped


def _family(S, W, cert, original):
    if cert is None or cert.get('leaf') not in ('P4', 'P8a', 'P9'):
        return None
    try:
        return bool(X.candidate_family(S, [W], observe._word(cert['E']), cert['z'], cert['k'],
                                       X.ell_glue(original, S.ell2), cert['eps'])[0])
    except (AssertionError, ValueError, KeyError, IndexError):
        return None


def judge_words(S, P, O, alpha, words, old_cert, cur_cert):
    """For each endpoint word: admission, Compat(W, alpha), W prec P, and old/current family membership."""
    rows = []
    for name, W in words:
        adm = splice_closure.admit(S, W)
        row = {'name': name, 'tiles': len(W), 'admitted': adm['admitted'], 'first_failure': adm['first_failure'],
               'in_zone': adm.get('in_zone'), 'equals_P': _key(S, W) == _key(S, P),
               'first_difference': next((n for n in range(min(len(W), len(P))) if not _same(S, W[n], P[n])), None)}
        if adm['admitted']:
            row['compatible'] = observe._compatible(S, alpha, W)
            try:
                row['precedes_P'] = None if row['equals_P'] else [n for n, A, g in X.order_H(S, [{'path': W}, {'path': P}])][0] == 0
            except (AssertionError, ValueError):
                row['precedes_P'] = None
            row['old_family'] = _family(S, W, old_cert, O)
            row['current_family'] = _family(S, W, cur_cert, P)
        row['T1'] = bool(row['admitted'] and row['in_zone'] and row.get('compatible') and row.get('precedes_P'))
        row['T2_old'] = bool(row['admitted'] and row['in_zone'] and row.get('old_family'))
        row['T2_current'] = bool(row['admitted'] and row['in_zone'] and row.get('current_family'))
        rows.append(row)
    return rows


def endpoint_fields(S, P, O, A, old_cert, cur_cert, F_P, alpha, *, node_cap=200000, seconds=20):
    """Endpoint forms of R_prefork, T1_lens, T1_post_fork, T2_priority_departure and the E2/E3 word checks.

    Returns {'objects': ..., 'words': ..., 'fields': {name: field}} or None when
    (P, A) is not in the endpoint branch. Definitions (delta replaced by u+1):
      R_prefork             the 372 K1 cell k_P < u and its bridge
                            P[0..u] ++ A[a+1..] ++ P[u+1..]; A has no tile after a,
                            so the bridge is P and the K1 closing route has no input:
                            fires only if the bridge differs from P and lies in the
                            current P4 family.
      T1_lens               admitted two-contact lenses of P with A from index u and
                            of P with O from index d_0 that are compatible, in zone and
                            precede P.
      T1_post_fork          an endpoint word (Q_end, R_PO, any P/O or P/E_O one-seam
                            splice) that is admitted, in zone, compatible and precedes P;
                            or a local-H word first differing from P at index >= u+1
                            that precedes P and is compatible (history search).
      T2_priority_departure P leaves the installed current branch on the priority side
                            (observe.branch_departures; fork-free, as in the fork branch).
      T2_endpoint_family    an admitted in-zone endpoint word (Q_end allowed, even when
                            Q_end = P) in the fixed old or current P4 family.
    """
    P, O, A = observe._word(P), observe._word(O), observe._word(A)
    obj = endpoint_objects(S, P, O, A, old_cert)
    if obj['status'] != 'ENDPOINT':
        return None
    u, a, d0 = obj['u'], obj['a'], obj['d_0']
    E_O = observe._word(old_cert['E'])
    words, capped = endpoint_words(S, P, O, E_O, obj)
    rows = judge_words(S, P, O, alpha, words, old_cert, cur_cert)
    out = {'objects': obj, 'words': rows, 'words_capped': capped, 'fields': {}}
    F = out['fields']
    k = cur_cert.get('k') if cur_cert is not None and cur_cert.get('leaf') in ('P4', 'P8a', 'P9') else None
    bridge = P[:u + 1] + A[a + 1:] + P[u + 1:]
    bridge_is_P = _key(S, bridge) == _key(S, P)
    member = None if bridge_is_P else _family(S, bridge, cur_cert, P)
    F['R_prefork'] = _field({'k_P': k, 'u': u, 'cell_k_lt_u': None if k is None else k < u, 'K1_bridge_is_P': bridge_is_P,
                             'K1_bridge_current_family': member},
                            None if k is None else bool(k < u and not bridge_is_P and member),
                            'MEASURED' if k is not None else 'UNSUPPLIED', form='ENDPOINT')
    lens_rows, lens_terminal, lens_ok = [], [], True
    for label, Xw, start in (('A', A, u), ('O', O, d0)):
        contacts = observe.typed_contacts(S, P, Xw, start)
        if len(contacts) > 60:
            lens_ok = False; continue
        for row in splice_closure.two_contact_lenses(S, P, Xw, contacts, alpha):
            row['donor'] = label; lens_rows.append(row)
            if row.get('admitted') and row.get('compatible') and row.get('precedes_P') and row.get('in_zone'):
                lens_terminal.append(row)
    F['T1_lens'] = _field({'lenses': lens_rows, 'terminal': lens_terminal}, True if lens_terminal else (False if lens_ok else None),
                          'MEASURED' if lens_terminal or lens_ok else 'UNKNOWN', form='ENDPOINT')
    t1_words = [r for r in rows if r['T1']]
    st, W, stats = history.earlier_compatible_word(S, P, alpha, node_cap=node_cap, seconds=seconds, t_range=range(u + 1, len(P)))
    found = st == 'FOUND' and stats.get('order_H_W_first')
    resolved = bool(t1_words) or found or (st == 'EXHAUSTED' and not capped)
    F['T1_post_fork'] = _field({'endpoint_words': t1_words, 'post_endpoint_search': st, 'nodes': stats['nodes'],
                                'first_difference': stats.get('first_difference'), 'departure_index': u + 1,
                                'word': W if found else None},
                               True if (t1_words or found) else (False if resolved else None),
                               'MEASURED' if resolved else 'UNKNOWN', form='ENDPOINT')
    if k is not None and F_P is not None:
        dep = observe.branch_departures(S, P, observe._word(cur_cert['E']), k, len(F_P), cur_cert['z'], cur_cert['eps'])
        prio = [x for x in ('first', 'last') if dep[x].get('kind') == 'PRIORITY']
        F['T2_priority_departure'] = _field({'departures': dep, 'priority': prio}, bool(prio), form='ENDPOINT')
    else:
        F['T2_priority_departure'] = _field(None, None, 'UNSUPPLIED', form='ENDPOINT')
    fam = [r for r in rows if r['T2_old'] or r['T2_current']]
    F['T2_endpoint_family'] = _field({'members': fam, 'tested': len(rows)}, True if fam else (None if capped else False),
                                     'UNKNOWN' if capped and not fam else 'MEASURED', form='ENDPOINT')
    return out
