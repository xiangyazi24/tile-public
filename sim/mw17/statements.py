"""Case 3 statement registry: compare statements by hypotheses and conclusions, not by names.

The table (plan/conj14 `plans/conj14/case3/STATEMENTS.tsv`) has one row per Case 3
statement: id, hyp, concl, status, evidence, aliases, uses, test. `hyp` is a
comma-separated set of `key=value` literals over the fixed vocabulary declared in
the table's `#V` header lines; nothing outside that vocabulary is accepted. Premise
classes are `premise=<class>` literals (set-valued); host rows mark a class they do
not pay with `unpaid=<class>`, which overrides and violates a target literal `premise=<class>`.

Header line types besides `#V`:
  #I <lhs> <rhs> <status> <evidence>   every configuration with all lhs literals has all rhs literals
  #E <a> <b> <status> <evidence>       both directions of #I
  #O <host> <concl> FAILS|HOLDS|UNKNOWN|CLAIMED-FAILS|CLAIMED-HOLDS <evidence>   outcome on a host
  #U <row id> <concepts> <evidence>   the row omits hypotheses the vocabulary cannot express
`status` of an implication is N, R(1), R(2) or WITHDRAWN. DECISION closure uses the ordered
kinds (scope=frame gives scope=local) and R(2) implications only; RETRIEVAL closure also uses
N/R(1) implications and feeds only the RELATED/OVERLAP listing, labelled as such.
Host rows have status SURVIVOR (a local survivor of the printed stage) or HOST (any other
recorded fixture); their `concl` is `-`.

Role (10-26, after 488/489): the registry is a retrieval and host-check aid; it gates nothing and
packets need not paste its output. It must still never print a false decision, so:
- DIRECT-COUNTEREXAMPLE is printed only from a lint-clean table, for a host revalidated directly
  against the target under decision closure, with every target conclusion recorded FAILS (not
  CLAIMED-FAILS) and pinned evidence (@sha / commit:); otherwise UNVERIFIED-COUNTEREXAMPLE or
  COUNTEREXAMPLE-UNPINNED, information only.
- A host check needs a declared premise profile: a target or row without any `premise=` literal
  (`premise=none` declares the empty profile) is UNKNOWN on every host, never satisfied (488 D4).
- Rows marked incomplete by `#U <id> <concepts> <evidence>` (hypotheses the vocabulary cannot
  express, 488 D1) yield no exact-match, proof or refutation line, only RELATED/OVERLAP.
- Exact matches are typed SAME-AS-REFUTED / SAME-AS-FINAL-R2 / SAME-AS-R1 / SAME-AS-OPEN /
  SAME-AS-WITHDRAWN / SAME-AS-CONDITIONAL; PROVED-BY only from an unconditional R(2) row
  (PROVED-BY-R1, CONDITIONAL-BY otherwise); REFUTED-ROW only after the row's host is revalidated.
- #O outcomes: FAILS, HOLDS, UNKNOWN, CLAIMED-FAILS, CLAIMED-HOLDS (a CLAIMED grade never decides).
- check and survivors print REGISTRY ERROR and nothing else on any lint problem, and MALFORMED TARGET
  on a contradictory or `unpaid` target (exit 3 / 2).

  check <literals> [--concl C]    relations, information lines and host checks for a target
  survivors <literals> [--concl C]  every host row against the literals, with recorded outcomes
  lint                            consistency problems of the table

Effective status: a row whose `uses` (row ids its proof imports) reaches, transitively, a row
with status N, LOCAL-FALSE or WITHDRAWN, or an unknown id, is CONDITIONAL on those. `test`
points to a small-instance check (`survivor:<id>`, or a command with `ran:<evidence>`); a test
without a run record is flagged NEVER-RUN. Every evidence item must be a committed path
(`plan:` / `tile:` path[#section][@sha]) or `commit:<repo>@<sha>`; it is verified in git and
refused if it is a placeholder; section anchors are not checked. GLOBAL-BLOCK denotes a terminal
nowhere-h goal, not a local stage kill. Registry tool, not a proof.
"""
import argparse
import re
import subprocess
import sys
from pathlib import Path

TILE_REPO = Path(__file__).resolve().parents[2]
PLAN_REPO = Path.home() / 'repos/tile-plan-conj14'
TABLE = 'plans/conj14/case3/STATEMENTS.tsv'
COLUMNS = ('id', 'hyp', 'concl', 'status', 'evidence', 'aliases', 'uses', 'test')
CONCL = re.compile(r'^(T1|T2|T3|T4|conflict|GLOBAL-BLOCK|reduces:\S+)$')
STATUS = re.compile(r'^(N|R\(1\)|R\(2\)|WITHDRAWN|SURVIVOR|HOST|LOCAL-FALSE:\S+)$')
IMP_STATUS = ('N', 'R(1)', 'R(2)', 'WITHDRAWN')
OPEN = ('N', 'WITHDRAWN')
PROVED = ('R(1)', 'R(2)')
HOSTS = ('SURVIVOR', 'HOST')
OUTCOMES = ('FAILS', 'HOLDS', 'UNKNOWN', 'CLAIMED-FAILS', 'CLAIMED-HOLDS')
KILLS = ('T1', 'T2', 'T3', 'T4', 'conflict')
GOALS = ('GLOBAL-BLOCK',)
HOST_HEAD = 'HOST CHECK (recorded counterexamples to the target; the registry gates nothing):'
INFO_HEAD = 'INFORMATION (valid inferences from rows; no veto):'
OVERLAP_MIN = 3   # OVERLAP (retrieval only) is printed for compatible rows sharing this many literals
PLACEHOLDER = re.compile(r'^\s*(todo|tbd|placeholder|xxx|-)?\s*$', re.I)
PINNED = re.compile(r'^(commit:\S+@[0-9a-f]{7,40}|\S+?:[^@\s]+(#[^@]*)?@[0-9a-f]{7,40})$')
RULE = ('Rule: the registry gates nothing. A DIRECT-COUNTEREXAMPLE (lint-clean host, every target literal '
        'satisfied under decision closure with a declared premise profile, every target conclusion recorded FAILS, '
        'pinned evidence) is a recorded fact about the target; every other line is information.')
RULE_KILL = ('Stage kill: a DIRECT-COUNTEREXAMPLE refutes the statement as stated; a packet that keeps the '
             'claim names the literal the host violates.')
RULE_GOAL = ('Goal (GLOBAL-BLOCK): a host refutes it only when GLOBAL-BLOCK is recorded FAILS there; '
             'hosts where it HOLDS are instances, not counterexamples.')


class Vocab(dict):
    """{key: (kind, values)} plus closure rules (`#I`/`#E`) and host outcomes (`#O`)."""

    def __init__(self, *a, **k):
        super().__init__(*a, **k)
        self.implications = []   # (lhs, rhs, status, evidence, line)
        self.outcomes = {}       # (host, concl) -> (outcome, evidence, line)
        self.incomplete = {}     # row id -> (concepts, evidence, line)


def _items(cell, sep):
    return [] if cell.strip() in ('', '-') else [x.strip() for x in cell.split(sep) if x.strip()]


def concls(cell):
    return frozenset(_items(cell, '|'))


def parse(text):
    """Vocabulary (a Vocab) and rows [{column: value}] from the table text. Raises ValueError on a
    malformed line, an implication without status, or two different outcomes for one (host, concl)."""
    vocab, rows, header, later = Vocab(), [], None, []
    for n, line in enumerate(text.splitlines(), 1):
        if not line.strip():
            continue
        if line.startswith('#V\t'):
            _, key, kind, values, _meaning = line.split('\t', 4)
            if kind not in ('one', 'set', 'ordered'):
                raise ValueError('line %d: vocabulary kind %r' % (n, kind))
            vocab[key] = (kind, tuple(values.split('<' if kind == 'ordered' else '|')))
            continue
        if line[:3] in ('#I\t', '#E\t', '#O\t', '#U\t'):
            later.append((n, line))
            continue
        if line.startswith('#'):
            continue
        cells = line.split('\t')
        if header is None:
            if tuple(cells) != COLUMNS:
                raise ValueError('line %d: header must be %s' % (n, '\t'.join(COLUMNS)))
            header = cells
            continue
        if len(cells) != len(COLUMNS):
            raise ValueError('line %d: %d columns, need %d' % (n, len(cells), len(COLUMNS)))
        row = dict(zip(COLUMNS, cells))
        row['line'] = n
        row['hyp'] = literals(_items(row['hyp'], ','), vocab, where='line %d' % n)
        rows.append(row)
    for n, line in later:
        cells = line.split('\t')
        where = 'line %d' % n
        if cells[0] in ('#I', '#E'):
            if len(cells) != 5 or cells[3] not in IMP_STATUS:
                raise ValueError('%s: %s needs lhs, rhs, status (%s), evidence' % (where, cells[0], '|'.join(IMP_STATUS)))
            a, b = literals([cells[1]], vocab, where), literals([cells[2]], vocab, where)
            vocab.implications.append((a, b, cells[3], cells[4], n))
            if cells[0] == '#E':
                vocab.implications.append((b, a, cells[3], cells[4], n))
        elif cells[0] == '#U':
            if len(cells) != 4 or not cells[2].strip():
                raise ValueError('%s: #U needs row id, concepts, evidence' % where)
            vocab.incomplete[cells[1]] = (cells[2], cells[3], n)
        else:
            if len(cells) != 5 or cells[3] not in OUTCOMES or not CONCL.match(cells[2]):
                raise ValueError('%s: #O needs host, conclusion, %s, evidence' % (where, '|'.join(OUTCOMES)))
            key, val = (cells[1], cells[2]), (cells[3], cells[4], n)
            old = vocab.outcomes.get(key)
            if old and old[:2] != val[:2]:
                raise ValueError('%s: #O %s %s conflicts with line %d (%s)' % (where, key[0], key[1], old[2], old[0]))
            vocab.outcomes.setdefault(key, val)
    return vocab, rows


def literals(words, vocab, where='proposed'):
    """Normalized frozenset of (key, value); refuses keys or values outside the vocabulary."""
    out = set()
    for w in words:
        for lit in _items(w, ','):
            key, eq, value = lit.partition('=')
            if not eq or key not in vocab:
                raise ValueError('%s: %r is not a literal of the fixed vocabulary' % (where, lit))
            if value not in vocab[key][1]:
                raise ValueError('%s: %r: value not in %s' % (where, lit, '|'.join(vocab[key][1])))
            out.add((key, value))
    return frozenset(out)


def closure(hyp, vocab, decision=True):
    """hyp plus every literal it implies (ordered kinds, then #I/#E) to a fixed point.
    decision=True uses R(2) implications only; decision=False (retrieval) uses every non-withdrawn one."""
    ok = ('R(2)',) if decision else ('N', 'R(1)', 'R(2)')
    out = set(hyp)
    rules = [x for x in getattr(vocab, 'implications', ()) if x[2] in ok]
    while True:
        before = len(out)
        for k, v in list(out):
            kind, values = vocab[k]
            if kind == 'ordered':
                out.update((k, w) for w in values[:values.index(v)])
        for lhs, rhs, *_ in rules:
            if lhs <= out:
                out |= rhs
        if len(out) == before:
            return frozenset(out)


def clashes(hyp, vocab):
    """Keys of kind `one` carrying two values (an empty statement)."""
    seen = {}
    for k, v in hyp:
        if vocab[k][0] == 'one':
            seen.setdefault(k, set()).add(v)
    return sorted(k for k, vs in seen.items() if len(vs) > 1)


def show(hyp):
    return ','.join('%s=%s' % kv for kv in sorted(hyp)) or '-'


def relation(proposed, hyp, vocab=None):
    """Relation of two (closed) hypothesis sets: SAME, SPECIAL (proposed is stronger),
    GENERAL (proposed is weaker), OVERLAP (compatible, incomparable) or None (disjoint)."""
    if proposed == hyp:
        return 'SAME'
    if proposed > hyp:
        return 'SPECIAL'
    if proposed < hyp:
        return 'GENERAL'
    if vocab is not None and not clashes(proposed | hyp, vocab):
        return 'OVERLAP'
    return None


def effective(rows):
    """{id: (status, [open, false, withdrawn or unknown ids reached through uses])}."""
    by = {r['id']: r for r in rows}
    memo = {}

    def reach(i, seen):
        if i in memo:
            return memo[i]
        found = []
        for u in _items(by[i]['uses'], ','):
            if u not in by:
                found.append('unknown:' + u)
                continue
            if u in seen:
                continue
            s = by[u]['status']
            if s in OPEN or s.startswith('LOCAL-FALSE'):
                found.append(u)
            found += [x for x in reach(u, seen | {u}) if x not in found]
        memo[i] = found
        return found

    return {i: (r['status'], reach(i, {i})) for i, r in by.items()}


def satisfies(host, proposed, vocab, decision=True):
    """(violated [(literal, host value)], silent keys) of a host row against the literals.
    The host vector is closed first; `unpaid=x` overrides `premise=x` and applies to `premise` only."""
    have = {}
    for k, v in closure(frozenset(kv for kv in host['hyp'] if kv[0] != 'unpaid'), vocab, decision):
        have.setdefault(k, set()).add(v)
    unpaid = {v for k, v in host['hyp'] if k == 'unpaid'}
    violated, silent = [], []
    if 'premise' in vocab and not any(k == 'premise' for k, _ in proposed):
        silent.append('premise (profile undeclared)')
    for key, value in sorted(proposed):
        kind, values = vocab[key]
        if key == 'premise' and value == 'none':
            continue
        if key == 'premise' and value in unpaid:
            violated.append(((key, value), 'unpaid'))
        elif kind == 'set':
            if value not in have.get(key, ()):
                silent.append(key)
        elif key not in have:
            silent.append(key)
        elif value not in have[key]:
            violated.append(((key, value), ','.join(sorted(have[key]))))
    return violated, silent


def outcome(host_id, concl, vocab):
    return getattr(vocab, 'outcomes', {}).get((host_id, concl), ('UNRECORDED', None, None))[0]


def verdict(host_id, pc, vocab):
    """COUNTEREXAMPLE / UNVERIFIED-COUNTEREXAMPLE / INSTANCE / CLAIMED-INSTANCE / UNMEASURED of a
    satisfying host for the conclusion set pc. A CLAIMED grade never makes a COUNTEREXAMPLE."""
    got = {c: outcome(host_id, c, vocab) for c in sorted(pc)}
    text = ','.join('%s=%s' % kv for kv in got.items())
    vals = set(got.values())
    if pc and vals == {'FAILS'}:
        return 'COUNTEREXAMPLE', text
    if pc and vals <= {'FAILS', 'CLAIMED-FAILS'}:
        return 'UNVERIFIED-COUNTEREXAMPLE', text
    if 'HOLDS' in vals:
        return 'INSTANCE', text
    if 'CLAIMED-HOLDS' in vals:
        return 'CLAIMED-INSTANCE', text
    return 'UNMEASURED', text


def pinned(cell):
    """True if every evidence item names an immutable commit."""
    items = _items(cell, ' ; ')
    return bool(items) and all(PINNED.match(x) for x in items)


def direct(host, proposed, pc, vocab):
    """'DIRECT-COUNTEREXAMPLE', 'COUNTEREXAMPLE-UNPINNED', 'UNVERIFIED-COUNTEREXAMPLE' or None."""
    if satisfies(host, proposed, vocab) != ([], []):
        return None
    v = verdict(host['id'], pc, vocab)[0]
    if v == 'UNVERIFIED-COUNTEREXAMPLE':
        return v
    if v != 'COUNTEREXAMPLE':
        return None
    evs = [host['evidence']] + [vocab.outcomes[(host['id'], c)][1] for c in pc]
    return 'DIRECT-COUNTEREXAMPLE' if all(pinned(e) for e in evs) else 'COUNTEREXAMPLE-UNPINNED'


_REF_CACHE = {}


def verify_ref(ref, repos):
    """None if the evidence item is a committed, non-placeholder path or commit; else the reason."""
    key = (ref, tuple(sorted((k, str(v)) for k, v in repos.items())))
    if key not in _REF_CACHE:
        _REF_CACHE[key] = _verify_ref(ref, repos)
    return _REF_CACHE[key]


def _verify_ref(ref, repos):
    if PLACEHOLDER.match(ref):
        return 'placeholder'
    m = re.match(r'^commit:(plan|tile)@([0-9a-f]{7,40})$', ref)
    if m:
        ok = _git(repos[m.group(1)], 'cat-file', '-e', m.group(2) + '^{commit}')
        return None if ok is not None else 'no such commit'
    m = re.match(r'^(plan|tile):([^#@\s]+)(#[^@]*)?(@[0-9a-f]{7,40})?$', ref)
    if not m:
        return 'not plan:/tile: path[#section][@sha] or commit:<repo>@<sha>'
    rev = m.group(4)[1:] if m.group(4) else 'HEAD'
    blob = _git(repos[m.group(1)], 'cat-file', '-p', '%s:%s' % (rev, m.group(2)), raw=True)
    if blob is None:
        return 'not committed at %s' % rev
    if not blob.strip() or re.match(rb'^\s*(todo|tbd|placeholder)\b', blob[:200], re.I):
        return 'committed file is a placeholder'
    return None


def _git(repo, *args, raw=False):
    try:
        p = subprocess.run(['git', '-C', str(repo)] + list(args), capture_output=True, timeout=20)
    except (OSError, subprocess.TimeoutExpired):
        return None
    if p.returncode:
        return None
    return p.stdout if raw else p.stdout.decode()


def _ref_flags(cell, repos):
    return ['%s (%s)' % (ref, why) for ref in _items(cell, ' ; ')
            for why in [verify_ref(ref, repos)] if why]


def evidence_flags(row, repos):
    return _ref_flags(row['evidence'], repos)


def test_flag(row, rows, repos):
    t = row['test'].strip()
    if t in ('', '-'):
        return 'no test'
    m = re.match(r'^survivor:(\S+)$', t)
    if m:
        s = [r for r in rows if r['id'] == m.group(1) and r['status'] in HOSTS]
        if not s:
            return 'NEVER-RUN (%s is not a recorded host)' % m.group(1)
        bad = evidence_flags(s[0], repos)
        return 'test %s, run: %s' % (t, 'evidence UNVERIFIED ' + '; '.join(bad) if bad else 'receipt committed')
    pointer, _, ran = t.partition(' ran:')
    if not ran:
        return 'NEVER-RUN test %s' % pointer
    why = verify_ref(ran.strip(), repos)
    return 'test %s, run: %s' % (pointer, 'UNVERIFIED (%s)' % why if why else ran.strip())


def _host_of(status):
    return status.split(':', 1)[1] if status.startswith('LOCAL-FALSE:') else None


def decision_state(row, eff, hosts, vocab):
    """REFUTED / INVALID-LOCAL-FALSE / FINAL-R2 / R1 / CONDITIONAL / OPEN / WITHDRAWN of a statement row."""
    status, cond = eff[row['id']]
    if row['id'] in getattr(vocab, 'incomplete', {}):
        return 'INCOMPLETE'
    h = _host_of(status)
    if h:
        ok = (h in hosts and satisfies(hosts[h], row['hyp'], vocab) == ([], [])
              and verdict(h, concls(row['concl']), vocab)[0] == 'COUNTEREXAMPLE')
        return 'REFUTED' if ok else 'INVALID-LOCAL-FALSE'
    if status in PROVED:
        return 'CONDITIONAL' if cond else ('FINAL-R2' if status == 'R(2)' else 'R1')
    return 'OPEN' if status == 'N' else 'WITHDRAWN'


def inferences(pc, pcl, row, rcl, state, vocab=None):
    """Information lines about the target (decision-closed hyp pcl, concl pc) from one row in `state`."""
    rel = relation(pcl, rcl, vocab)
    rc = concls(row['concl'])
    out = []
    if pc is None or rel is None or state == 'INCOMPLETE':
        return rel, out
    if rel == 'SAME' and pc == rc:
        out.append('SAME-AS-' + state)
    if rel in ('SAME', 'SPECIAL') and rc and rc <= pc:
        out += {'FINAL-R2': ['PROVED-BY'], 'R1': ['PROVED-BY-R1'], 'CONDITIONAL': ['CONDITIONAL-BY']}.get(state, [])
    if rel in ('SAME', 'GENERAL') and pc and pc <= rc and state == 'REFUTED':
        out.append('REFUTED-ROW')
    return rel, out


def _head(target, concl):
    return 'proposed: %s; concl=%s' % (show(target), '|'.join(sorted(concl)) if concl else '(none given)')


def _precheck(proposed, vocab, rows, repos):
    """Lines that withhold every decision (REGISTRY ERROR / MALFORMED TARGET), or []."""
    problems = lint(vocab, rows, repos)
    if problems:
        return ['REGISTRY ERROR: %d lint problem(s); no decision is printed until lint is clean' % len(problems)] + \
               ['  ' + x for x in problems]
    if any(k == 'unpaid' for k, _ in proposed):
        return ['MALFORMED TARGET: `unpaid` is host metadata, not a hypothesis']
    bad = clashes(closure(proposed, vocab), vocab)
    if bad:
        return ['MALFORMED TARGET: hypotheses contradictory under decision closure on ' + ','.join(bad)]
    return []


def check(proposed, vocab, rows, repos, concl=None, exclude=None):
    """Full report. `exclude` leaves one row out of the comparison (replay of a recorded move)."""
    lines = [_head(proposed, concl)]
    stop = _precheck(proposed, vocab, rows, repos)
    if stop:
        return lines + stop
    eff = effective(rows)
    hosts = {r['id']: r for r in rows if r['status'] in HOSTS}
    pcl, prl = closure(proposed, vocab), closure(proposed, vocab, decision=False)
    if pcl != proposed:
        lines.append('decision closure adds: ' + show(pcl - proposed))
    if prl != pcl:
        lines.append('retrieval closure also adds (unproved #I/#E, retrieval only): ' + show(prl - pcl))
    if clashes(prl, vocab):
        lines.append('retrieval closure is contradictory on %s (unproved #I/#E; no effect on decisions)'
                     % ','.join(clashes(prl, vocab)))
    blocks, info, related, overlaps = [], [], [], []
    for r in rows:
        if r['status'] in HOSTS or r['id'] == exclude:
            continue
        state = decision_state(r, eff, hosts, vocab)
        inc = getattr(vocab, 'incomplete', {}).get(r['id'])
        head = '%s [%s]; concl=%s' % (_status_text(r, eff), state + (': omits ' + inc[0] if inc else ''), r['concl'])
        _, inf = inferences(concl, pcl, r, closure(r['hyp'], vocab), state, vocab)
        if inf:
            for i in inf:
                via = ' via %s (revalidated)' % _host_of(r['status']) if i == 'REFUTED-ROW' else ''
                info.append('%-20s %-14s %s%s' % (i, r['id'], head, via))
            info.append('         aliases: ' + (r['aliases'] or '-'))
            info.append('         ' + test_flag(r, rows, repos))
            continue
        rrcl = closure(r['hyp'], vocab, decision=False)
        rel = relation(prl, rrcl, vocab)
        if rel is None:
            continue
        if rel == 'OVERLAP':
            if len(prl & rrcl) >= OVERLAP_MIN:
                overlaps.append((len(prl & rrcl), r['id'], head, rrcl))
            continue
        if rel == 'SAME' and concl is not None:
            rel = 'SAME-HYP'
        note = ''
        if not r['hyp']:
            note = ' (row has no hypotheses: every statement is SPECIAL of it)'
        elif rel == 'SPECIAL' and _host_of(r['status']):
            note = ' (stronger hypotheses do not inherit falsity)'
        related.append('%-8s %-14s %s%s' % (rel, r['id'], head, note))
        diff = prl ^ rrcl
        if diff:
            related.append('         %s adds: %s' % ('proposed' if rel == 'SPECIAL' else 'row', show(diff)))
        related.append('         aliases: ' + (r['aliases'] or '-'))
    if concl:
        for h in hosts.values():
            d = direct(h, proposed, concl, vocab)
            line = '%-22s %-14s satisfies every literal; %s' % (d, h['id'], verdict(h['id'], concl, vocab)[1])
            if d == 'DIRECT-COUNTEREXAMPLE':
                blocks.append(line)
            elif d == 'COUNTEREXAMPLE-UNPINNED':
                info.insert(0, line + ' (evidence not pinned: information only)')
            elif d:
                info.insert(0, line + ' (a CLAIMED outcome: information only)')
    lines.append(HOST_HEAD)
    lines += blocks or ['  none']
    lines.append(INFO_HEAD)
    lines += info or ['  none']
    if concl is None:
        lines.append('  (no --concl given: no decision and no inference without the conclusion)')
    lines.append('RELATED (retrieval closure; no inference):')
    lines += related or ['  none']
    overlaps.sort(key=lambda x: (-x[0], x[1]))
    if overlaps:
        lines.append('OVERLAP = compatible, incomparable, sharing >= %d retrieval-closed literals: a retrieval hint, '
                     'not an identity and never a decision' % OVERLAP_MIN)
    for k, i, head, rcl in overlaps[:8]:
        lines.append('OVERLAP  %-14s %s; shares %d literals' % (i, head, k))
        lines.append('         proposed only: %s | row only: %s' % (show(prl - rcl), show(rcl - prl)))
    if overlaps[8:]:
        lines.append('OVERLAP  (+%d more: %s)' % (len(overlaps) - 8, ','.join(x[1] for x in overlaps[8:])))
    count = lambda xs: sum(1 for x in xs if not x.startswith(' '))
    lines.append('%d direct counterexample(s), %d information line(s), %d related, %d OVERLAP' % (
        len(blocks), count(info), count(related), len(overlaps)))
    return lines


def survivors(proposed, vocab, rows, concl=None, exclude=None, repos=None):
    lines = [_head(proposed, concl)]
    stop = _precheck(proposed, vocab, rows, repos)
    if stop:
        return lines + stop
    sat = cex = 0
    for s in (r for r in rows if r['status'] in HOSTS and r['id'] != exclude):
        violated, silent = satisfies(s, proposed, vocab)
        if not violated and not silent:
            sat += 1
            if concl:
                kind, text = verdict(s['id'], concl, vocab)
                d = direct(s, proposed, concl, vocab)
                kind = d or kind
                cex += d == 'DIRECT-COUNTEREXAMPLE'
                lines.append('SATISFIES %-8s all %d literals; %s %s; %s' % (s['id'], len(proposed), kind, text, s['aliases']))
            else:
                lines.append('SATISFIES %-8s all %d literals; %s' % (s['id'], len(proposed), s['aliases']))
        elif violated:
            lines.append('VIOLATES  %-8s %s%s' % (s['id'], '; '.join(
                '%s=%s (host: %s)' % (k, v, have) for (k, v), have in violated),
                '; receipt silent on: ' + ','.join(silent) if silent else ''))
        else:
            lines.append('UNDECIDED %-8s receipt silent on: %s' % (s['id'], ','.join(silent)))
    lines.append('%d host(s) satisfy every literal; %d DIRECT-COUNTEREXAMPLE(s)' % (sat, cex))
    if not concl:
        lines.append('(no --concl given: a host without a recorded failing conclusion refutes nothing)')
    lines.append(RULE)
    if concl and concl & set(KILLS):
        lines.append(RULE_KILL)
    if concl and concl & set(GOALS):
        lines.append(RULE_GOAL)
    return lines



def lint(vocab, rows, repos=None):
    """Consistency problems of the table (empty list when clean)."""
    out, ids, seen = [], {}, {}
    eff = effective(rows)
    for r in rows:
        if r['id'] in ids:
            out.append('duplicate id %s' % r['id'])
        ids[r['id']] = r
    hosts = {r['id']: r for r in rows if r['status'] in HOSTS}
    for (h, c), (o, ev, n) in sorted(getattr(vocab, 'outcomes', {}).items()):
        if h not in hosts:
            out.append('#O line %d: %s is not a host row' % (n, h))
    for rid, (_c, _ev, n) in sorted(getattr(vocab, 'incomplete', {}).items()):
        if rid not in ids:
            out.append('#U line %d: %s is not a row' % (n, rid))
    inc = getattr(vocab, 'incomplete', {})
    cl = {r['id']: closure(r['hyp'], vocab) for r in rows}
    states = {r['id']: decision_state(r, eff, hosts, vocab) for r in rows if r['status'] not in HOSTS}
    for r in rows:
        where = '%s (line %d)' % (r['id'], r['line'])
        if not STATUS.match(r['status']):
            out.append('%s: status %r' % (where, r['status']))
        if clashes(cl[r['id']], vocab):
            out.append('%s: hypotheses contradictory after closure on %s' % (where, ','.join(clashes(cl[r['id']], vocab))))
        paid = {v for k, v in r['hyp'] if k == 'premise'}
        unpaid = {v for k, v in r['hyp'] if k == 'unpaid'}
        if r['status'] in HOSTS:
            if paid & unpaid:
                out.append('%s: host both pays and leaves unpaid premise %s' % (where, ','.join(sorted(paid & unpaid))))
            continue
        if unpaid:
            out.append('%s: `unpaid` on a statement row (host metadata only)' % where)
        if 'none' in paid and len(paid) > 1:
            out.append('%s: premise=none together with other premise classes' % where)
        concl = r['concl'].split('|')
        for c in concl:
            if not CONCL.match(c):
                out.append('%s: conclusion %r' % (where, c))
            elif c.startswith('reduces:') and c[8:] not in ids:
                out.append('%s: reduces to unknown row %s' % (where, c[8:]))
        for u in _items(r['uses'], ','):
            if u not in ids:
                out.append('%s: uses unknown row %s' % (where, u))
        key = (cl[r['id']], concls(r['concl']))
        if key in seen:
            out.append('%s: same hypotheses and conclusion as %s (one statement, record the name as an alias)' % (where, seen[key]))
        seen.setdefault(key, r['id'])
        pc = concls(r['concl'])
        if r['status'] in PROVED and r['id'] not in inc:
            for h in hosts.values():
                if satisfies(h, r['hyp'], vocab) == ([], []) and verdict(h['id'], pc, vocab)[0] == 'COUNTEREXAMPLE':
                    out.append('%s: %s row refuted by recorded counterexample %s' % (where, r['status'], h['id']))
        host = _host_of(r['status'])
        if host:
            if host not in hosts:
                out.append('%s: LOCAL-FALSE host %s is not a host row' % (where, host))
            else:
                if satisfies(hosts[host], r['hyp'], vocab) != ([], []):
                    out.append('%s: host %s does not satisfy the row' % (where, host))
                kind, text = verdict(host, pc, vocab)
                if kind != 'COUNTEREXAMPLE':
                    out.append('%s: LOCAL-FALSE:%s but the recorded outcomes are %s' % (where, host, text))
        if r['status'] == 'N' and r['id'] not in inc:
            for s in rows:
                if s is not r and states.get(s['id']) == 'FINAL-R2':
                    _, inf = inferences(pc, cl[r['id']], s, cl[s['id']], 'FINAL-R2')
                    if 'PROVED-BY' in inf:
                        out.append('%s: status N but PROVED-BY %s (effective R(2))' % (where, s['id']))
    if repos:
        for r in rows:
            out += ['%s: evidence %s' % (r['id'], f) for f in evidence_flags(r, repos)]
            if not _items(r['evidence'], ' ; '):
                out.append('%s: no evidence' % r['id'])
        for lhs, rhs, st, ev, n in getattr(vocab, 'implications', ()):
            out += ['#I/#E line %d: evidence %s' % (n, f) for f in _ref_flags(ev, repos)]
        for (h, c), (o, ev, n) in sorted(getattr(vocab, 'outcomes', {}).items()):
            out += ['#O line %d: evidence %s' % (n, f) for f in _ref_flags(ev, repos)]
    return sorted(set(out), key=out.index)


def _status_text(row, eff):
    status, cond = eff[row['id']]
    return 'CONDITIONAL on %s (own %s)' % (','.join(cond), status) if cond else status


def load(path):
    return parse(Path(path).read_text())


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('command', choices=('check', 'survivors', 'lint'))
    p.add_argument('literal', nargs='*', help='key=value literals (commas allowed inside one argument)')
    p.add_argument('--concl', help='proposed conclusion, e.g. T1|T2|T3|T4 or GLOBAL-BLOCK')
    p.add_argument('--table', default=str(PLAN_REPO / TABLE))
    p.add_argument('--plan-repo', default=str(PLAN_REPO))
    p.add_argument('--tile-repo', default=str(TILE_REPO))
    a = p.parse_args(argv)
    repos = {'plan': Path(a.plan_repo), 'tile': Path(a.tile_repo)}
    try:
        vocab, rows = load(a.table)
    except ValueError as e:
        print('REGISTRY ERROR table: %s' % e)
        return 3
    if a.command == 'lint':
        problems = lint(vocab, rows, repos)
        print('\n'.join(problems) or 'lint clean')
        return 1 if problems else 0
    try:
        proposed = literals(a.literal, vocab)
        concl = concls(a.concl) if a.concl else None
        for c in concl or ():
            if not CONCL.match(c):
                raise ValueError('conclusion %r' % c)
    except ValueError as e:
        print('REGISTRY MALFORMED %s' % e)
        return 2
    out = (check(proposed, vocab, rows, repos, concl) if a.command == 'check'
           else survivors(proposed, vocab, rows, concl, repos=repos))
    print('\n'.join(out))
    if len(out) > 1 and out[1].startswith('REGISTRY ERROR'):
        return 3
    if len(out) > 1 and out[1].startswith('MALFORMED'):
        return 2
    return 0


if __name__ == '__main__':
    sys.exit(main())
