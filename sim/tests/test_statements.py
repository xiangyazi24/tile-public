"""Statement registry (BRIEF-STATEMENTS-1026; audits 484, 488, 489): a retrieval and host-check aid that
gates nothing and never prints a false decision."""
import contextlib
import io
import tempfile
import subprocess
import unittest
from pathlib import Path
from _support import ROOT
from sim.mw17 import statements as S

HEAD = 'id\thyp\tconcl\tstatus\tevidence\taliases\tuses\ttest'
VOCAB = '\n'.join([
    '#V\tSIDE\tone\ttrue|false\tside',
    '#V\tLATE\tone\ttrue|false\tlate',
    '#V\tC9\tone\ttrue|false\tc9',
    '#V\tfork\tone\tfollows|leaves\tfork',
    '#V\torder\tone\tk_P<t_X|t_X<k_P<=q\torder',
    '#V\tscope\tordered\tlocal<frame\tscope',
    '#V\tpremise\tset\tnone|provenance|sim_hypothesis\tpremises',
    '#V\tunpaid\tset\tprovenance|sim_hypothesis\tunpaid'])
EV = 'tile:sim/mw17/c3_ledger.py'
PIN = EV + '@aa76105ac'          # replaced by a real fixture commit in setUpModule
P = ',premise=provenance'        # the declared premise profile of the host fixtures
REPOS = {'tile': ROOT, 'plan': ROOT}


def table(*rows, header=()):
    return S.parse('\n'.join([VOCAB, *header, HEAD] + ['\t'.join(r) for r in rows]) + '\n')


def outs(host, concl_outcomes, ev=None):
    if ev is None:ev=PIN
    return tuple('#O\t%s\t%s\t%s\t%s' % (host, c, o, ev) for c, o in concl_outcomes)


ROWS = (
    ('A', 'SIDE=false,LATE=true', 'T1|T2', 'N', EV, 'name one ; name two', '-', '-'),
    ('B', 'SIDE=false', 'reduces:A', 'R(2)', EV, 'b', 'A', 'cmd x'),
    ('C', 'SIDE=false,LATE=true,order=k_P<t_X', 'T2', 'R(1)', EV, 'c', 'B', 'survivor:S1'),
    ('D', 'SIDE=true,scope=frame', 'T4', 'N', EV, 'd', '-', 'cmd y ran:' + EV),
    ('S1', 'SIDE=false,LATE=true,scope=local,premise=provenance,unpaid=sim_hypothesis', '-', 'SURVIVOR', PIN, 's1', '-', '-'),
)
KILLS_FAIL = outs('S1', [(t, 'FAILS') for t in ('T1', 'T2', 'T3', 'T4')]) + outs('S1', [('GLOBAL-BLOCK', 'HOLDS')])
HOST = ('S1', 'SIDE=false,LATE=true,scope=local,premise=provenance', '-', 'SURVIVOR', PIN, 's1', '-', '-')


def setUpModule():
    """Use actual committed evidence without depending on checkout history."""
    global PIN, ROWS, HOST, KILLS_FAIL
    directory = tempfile.TemporaryDirectory(prefix='statement-evidence-')
    unittest.addModuleCleanup(directory.cleanup)
    repo = Path(directory.name)
    evidence = repo / 'sim/mw17/c3_ledger.py'
    evidence.parent.mkdir(parents=True)
    evidence.write_text('# Committed evidence fixture for registry tests.\nCAPS = {}\n')
    def git(*args):
        return subprocess.check_output(['git', '-C', str(repo), *args], text=True).strip()
    git('init', '-q')
    git('config', '--local', 'user.name', 'registry fixture')
    git('config', '--local', 'user.email', 'fixture')
    git('config', '--local', 'commit.gpgsign', 'false')
    git('add', 'sim/mw17/c3_ledger.py')
    git('commit', '-q', '-o', 'sim/mw17/c3_ledger.py', '-m', 'Add registry evidence fixture')
    previous_pin = PIN
    PIN = EV + '@' + git('rev-parse', 'HEAD')
    ROWS = tuple(tuple(cell.replace(previous_pin, PIN) for cell in row) for row in ROWS)
    HOST = tuple(cell.replace(previous_pin, PIN) for cell in HOST)
    KILLS_FAIL = tuple(line.replace(previous_pin, PIN) for line in KILLS_FAIL)
    REPOS.update(tile=repo, plan=repo)


def run(rows, lits, concl, header=()):
    vocab, rs = table(*rows, header=header)
    return S.check(S.literals([lits], vocab), vocab, rs, REPOS, S.concls(concl) if concl else None)


def lead(out, word):
    return [x for x in out if x.split()[:1] == [word]]


class Statements(unittest.TestCase):
    def test_relations_by_hypotheses_not_names(self):
        vocab, rows = table(*ROWS)
        out = '\n'.join(S.check(S.literals(['LATE=true', 'SIDE=false'], vocab), vocab, rows, REPOS))
        self.assertIn('SAME     A', out)
        self.assertIn('SPECIAL  B', out)
        self.assertIn('GENERAL  C', out)
        self.assertNotIn(' D ', out)
        self.assertFalse([x for x in out.splitlines() if x[9:].startswith('S1 ')])

    def test_vocabulary_is_fixed(self):
        vocab, _ = table(*ROWS)
        for bad in ('SIDE=maybe', 'VIS_W=true', 'SIDE'):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                S.literals([bad], vocab)

    def test_closure_ordered_and_implications(self):
        vocab, _ = table(*ROWS, header=('#I\tC9=false\tfork=follows\tR(2)\t' + PIN, '#E\tfork=leaves\tC9=true\tR(2)\t' + PIN))
        lit = lambda w: S.closure(S.literals([w], vocab), vocab)
        self.assertEqual(lit('scope=frame'), S.literals(['scope=frame,scope=local'], vocab))
        self.assertIn(('fork', 'follows'), lit('C9=false'))
        self.assertIn(('C9', 'true'), lit('fork=leaves'))
        self.assertIn(('fork', 'leaves'), lit('C9=true'))
        self.assertEqual(S.relation(lit('scope=frame,SIDE=false'), lit('scope=local'), vocab), 'SPECIAL')
        self.assertEqual(S.relation(lit('C9=false'), lit('fork=leaves'), vocab), None)
        self.assertEqual(S.relation(lit('C9=true,SIDE=false'), lit('fork=leaves,LATE=true'), vocab), 'OVERLAP')
        self.assertEqual(S.clashes(lit('C9=false,fork=leaves'), vocab), ['C9', 'fork'])

    def test_implication_lines_need_a_status(self):
        with self.assertRaises(ValueError):
            table(*ROWS, header=('#I\tC9=false\tfork=follows\t' + PIN,))

    # --- S-P314 (489) section 6 regression tests ---------------------------------------------------------
    def test_s314_exact_match_states(self):
        rows = (('W', 'SIDE=true', 'T1', 'WITHDRAWN', EV, 'w', '-', '-'),
                ('O', 'LATE=false', 'T1', 'N', EV, 'o', '-', '-'),
                ('K', 'SIDE=false', 'T2', 'R(2)', EV, 'k', 'O', '-'),
                ('F', 'C9=true', 'T3', 'R(2)', EV, 'f', '-', '-'),
                ('G', 'C9=false', 'T3', 'R(1)', EV, 'g', '-', '-'))
        cases = (('SIDE=true', 'T1', 'SAME-AS-WITHDRAWN', 'W'), ('LATE=false', 'T1', 'SAME-AS-OPEN', 'O'),
                 ('SIDE=false', 'T2', 'SAME-AS-CONDITIONAL', 'K'), ('C9=true', 'T3', 'SAME-AS-FINAL-R2', 'F'),
                 ('C9=false', 'T3', 'SAME-AS-R1', 'G'))
        for lits, c, word, rid in cases:
            with self.subTest(word=word):
                out = run(rows, lits, c)
                self.assertTrue([x for x in lead(out, word) if x.split()[1] == rid], '\n'.join(out))
                self.assertFalse(lead(out, 'SAME-AS-DECIDED'))
                self.assertEqual(out[out.index(S.HOST_HEAD) + 1], '  none')
        out = run((HOST, ('F', 'SIDE=false' + P, 'T1', 'LOCAL-FALSE:S1', EV, 'f', '-', '-')), 'SIDE=false' + P, 'T1',
                  outs('S1', [('T1', 'FAILS')]))
        self.assertTrue(lead(out, 'SAME-AS-REFUTED'))

    def test_s314_conditional_proof_is_not_proved_by(self):
        rows = (('O', 'LATE=false', 'T1', 'N', EV, 'o', '-', '-'), ('K', 'SIDE=false', 'T2', 'R(2)', EV, 'k', 'O', '-'),
                ('U', 'C9=true', 'T2', 'R(2)', EV, 'u', 'O_typo', '-'))
        out = run(rows[:2], 'SIDE=false,LATE=true', 'T1|T2')
        self.assertFalse(lead(out, 'PROVED-BY'))
        self.assertTrue(lead(out, 'CONDITIONAL-BY'))
        self.assertLess(out.index(S.HOST_HEAD), out.index(S.INFO_HEAD))
        vocab, rs = table(*rows)
        self.assertEqual(S.effective(rs)['U'], ('R(2)', ['unknown:O_typo']))
        self.assertTrue(run(rows, 'C9=true', 'T2')[1].startswith('REGISTRY ERROR'))

    def test_s314_unconditional_r2_and_conclusion_directions(self):
        rows = (('Q', 'SIDE=false', 'T2', 'R(2)', EV, 'q', '-', '-'),)
        self.assertTrue(lead(run(rows, 'SIDE=false,LATE=true', 'T1|T2'), 'PROVED-BY'))     # T2 => T1|T2
        self.assertFalse(lead(run(rows, 'SIDE=false,LATE=true', 'T1'), 'PROVED-BY'))
        rows = (HOST, ('F', 'SIDE=false,LATE=true' + P, 'T1|T2', 'LOCAL-FALSE:S1', EV, 'f', '-', '-'))
        hdr = outs('S1', [('T1', 'FAILS'), ('T2', 'FAILS')])
        out = run(rows, 'SIDE=false' + P, 'T1', hdr)                                         # false T1|T2 => false T1
        self.assertTrue(lead(out, 'REFUTED-ROW'))
        self.assertTrue(lead(out, 'DIRECT-COUNTEREXAMPLE'))
        out = run(rows, 'SIDE=false' + P, 'T1|T2|T3', hdr)                                   # no inference
        self.assertFalse(lead(out, 'REFUTED-ROW') + lead(out, 'DIRECT-COUNTEREXAMPLE'))

    def test_s314_local_false_is_revalidated(self):
        one = outs('S1', [('T1', 'FAILS')])
        bad = (('missing host', ('F', 'SIDE=false' + P, 'T1', 'LOCAL-FALSE:S9'), one, 'SIDE=false' + P, 'T1'),
               ('host does not satisfy', ('F', 'SIDE=true' + P, 'T1', 'LOCAL-FALSE:S1'), one, 'SIDE=true' + P, 'T1'),
               ('missing #O', ('F', 'SIDE=false' + P, 'T1|T2', 'LOCAL-FALSE:S1'), one, 'SIDE=false' + P, 'T2'),
               ('premise undeclared', ('F', 'SIDE=false', 'T1', 'LOCAL-FALSE:S1'), one, 'SIDE=false', 'T1'),
               ('CLAIMED outcome', ('F', 'SIDE=false' + P, 'T1', 'LOCAL-FALSE:S1'), outs('S1', [('T1', 'CLAIMED-FAILS')]),
                'SIDE=false' + P, 'T1'))
        for label, row, hdr, lits, c in bad:
            with self.subTest(label=label):
                out = run((HOST, row + (EV, 'f', '-', '-')), lits, c, hdr)
                self.assertTrue(out[1].startswith('REGISTRY ERROR'), '\n'.join(out))
                self.assertFalse(lead(out, 'REFUTED-ROW') + lead(out, 'DIRECT-COUNTEREXAMPLE'))

    def test_s314_duplicate_outcomes(self):
        vocab, rows = table(HOST, header=outs('S1', [('T1', 'FAILS')]) * 2)
        self.assertEqual(vocab.outcomes[('S1', 'T1')][0], 'FAILS')
        self.assertEqual(S.lint(vocab, rows, REPOS), [])
        with self.assertRaises(ValueError):
            table(HOST, header=outs('S1', [('T1', 'HOLDS'), ('T1', 'FAILS')]))

    def test_s314_paid_and_unpaid(self):
        h = ('S2', 'SIDE=false,premise=provenance,unpaid=provenance', '-', 'SURVIVOR', PIN, 's2', '-', '-')
        vocab, rows = table(h)
        self.assertEqual(S.satisfies(rows[0], S.literals(['premise=provenance'], vocab), vocab)[0][0][1], 'unpaid')
        self.assertTrue(any('both pays and leaves unpaid' in x for x in S.lint(vocab, rows, REPOS)))
        vocab, rows = table(HOST)
        out = S.check(S.literals(['unpaid=provenance'], vocab), vocab, rows, REPOS, S.concls('T1'))
        self.assertTrue(out[1].startswith('MALFORMED TARGET'))
        vocab, rows = table(('X', 'unpaid=provenance', 'T1', 'N', EV, 'x', '-', '-'))
        self.assertTrue(any('`unpaid` on a statement row' in x for x in S.lint(vocab, rows, REPOS)))

    def test_s314_unproved_implications_stay_out_of_decisions(self):
        h3 = ('S3', 'SIDE=false,C9=true' + P, '-', 'SURVIVOR', PIN, 's3', '-', '-')
        for status in ('N', 'R(1)', 'WITHDRAWN'):
            with self.subTest(status=status):
                hdr = ('#I\tC9=true\tfork=leaves\t%s\t%s' % (status, PIN),) + outs('S3', [('T1', 'FAILS')])
                out = run((h3,), 'SIDE=false,fork=leaves' + P, 'T1', hdr)
                self.assertFalse(lead(out, 'DIRECT-COUNTEREXAMPLE'), '\n'.join(out))
        hdr = ('#I\tC9=true\tfork=leaves\tR(2)\t' + PIN,) + outs('S3', [('T1', 'FAILS')])
        self.assertTrue(lead(run((h3,), 'SIDE=false,fork=leaves' + P, 'T1', hdr), 'DIRECT-COUNTEREXAMPLE'))
        hdr = ('#I\tC9=true\tfork=leaves\tN\t' + PIN,)
        out = run((('R', 'fork=leaves,LATE=true', 'T1', 'N', EV, 'r', '-', '-'),), 'C9=true,LATE=true', 'T1', hdr)
        self.assertTrue([x for x in out if x.startswith('retrieval closure also adds')])
        self.assertTrue(lead(out, 'SPECIAL'))
        self.assertFalse(lead(out, 'SAME-AS-OPEN'))

    def test_s314_contradictory_target(self):
        rows = (('Q', 'SIDE=false', 'T1', 'R(2)', EV, 'q', '-', '-'),)
        hdr = ('#I\tC9=true\tfork=leaves\tR(2)\t' + PIN,)
        out = run(rows, 'SIDE=false,C9=true,fork=follows', 'T1', hdr)
        self.assertTrue(out[1].startswith('MALFORMED TARGET'))
        self.assertFalse(lead(out, 'PROVED-BY'))
        with tempfile.TemporaryDirectory() as d:
            f = Path(d) / 't.tsv'
            f.write_text('\n'.join([VOCAB, *hdr, HEAD, '\t'.join(rows[0])]) + '\n')
            with contextlib.redirect_stdout(io.StringIO()) as buf:
                rc = S.main(['check', 'SIDE=false,C9=true,fork=follows', '--concl', 'T1', '--table', str(f),
                             '--plan-repo', str(REPOS['plan']), '--tile-repo', str(REPOS['tile'])])
            self.assertEqual(rc, 2, buf.getvalue())

    def test_s314_unpinned_counterexample_is_information(self):
        unpinned = HOST[:4] + (EV,) + HOST[5:]
        out = run((unpinned,), 'SIDE=false' + P, 'T1', outs('S1', [('T1', 'FAILS')]))
        self.assertFalse(lead(out, 'DIRECT-COUNTEREXAMPLE'))
        self.assertTrue(lead(out, 'COUNTEREXAMPLE-UNPINNED'))
        self.assertTrue(lead(run((HOST,), 'SIDE=false' + P, 'T1', outs('S1', [('T1', 'FAILS')])), 'DIRECT-COUNTEREXAMPLE'))

    def test_s314_scope_local_host_vs_frame_target(self):
        out = run((HOST,), 'SIDE=false,scope=frame' + P, 'T1', outs('S1', [('T1', 'FAILS')]))
        self.assertFalse(lead(out, 'DIRECT-COUNTEREXAMPLE'))
        rows = (HOST, ('F', 'SIDE=false' + P, 'T1', 'LOCAL-FALSE:S1', EV, 'f', '-', '-'))
        out = run(rows, 'SIDE=false,scope=frame' + P, 'T1', outs('S1', [('T1', 'FAILS')]))
        self.assertFalse(lead(out, 'REFUTED-ROW'))
        self.assertTrue([x for x in out if x.startswith('SPECIAL  F') and 'do not inherit falsity' in x])

    def test_s314_lint_proved_by_only_from_final_r2(self):
        rows = (('O', 'LATE=true', 'T1', 'N', EV, 'o', '-', '-'), ('K', 'SIDE=false', 'T2', 'R(2)', EV, 'k', 'O', '-'),
                ('C', 'SIDE=false,LATE=false', 'T2', 'N', EV, 'c', '-', '-'))
        self.assertEqual(S.lint(*table(*rows), REPOS), [])
        rows = rows[:1] + (('K', 'SIDE=false', 'T2', 'R(2)', EV, 'k', '-', '-'),) + rows[2:]
        self.assertTrue(any('status N but PROVED-BY K' in x for x in S.lint(*table(*rows), REPOS)))

    # --- 488 D1, D3, D4 ----------------------------------------------------------------------------------
    def test_488_d1_incomplete_rows_never_decide(self):
        rows = (HOST, ('Q', 'SIDE=false' + P, 'T1', 'R(2)', EV, 'q', '-', '-'),
                ('F', 'SIDE=false' + P, 'T1|T2', 'LOCAL-FALSE:S1', EV, 'f', '-', '-'))
        hdr = outs('S1', [('T1', 'FAILS'), ('T2', 'FAILS')]) + ('#U\tQ\ta schedule\t' + PIN, '#U\tF\ta ledger\t' + PIN)
        out = run(rows, 'SIDE=false' + P, 'T1', hdr)
        for w in ('SAME-AS-FINAL-R2', 'SAME-AS-REFUTED', 'PROVED-BY', 'REFUTED-ROW'):
            self.assertFalse(lead(out, w), '\n'.join(out))
        self.assertTrue([x for x in out if 'INCOMPLETE: omits a schedule' in x])
        self.assertTrue(lead(out, 'DIRECT-COUNTEREXAMPLE'))          # the host fact about the target stays
        vocab, rs = table(*rows, header=outs('S1', [('T1', 'FAILS')]) + ('#U\tZ\tx\t' + PIN,))
        self.assertTrue(any(x.startswith('#U line') and 'Z is not a row' in x for x in S.lint(vocab, rs, REPOS)))

    def test_488_d3_claimed_outcomes_never_decide(self):
        out = run((HOST,), 'SIDE=false' + P, 'T1', outs('S1', [('T1', 'CLAIMED-FAILS')]))
        self.assertFalse(lead(out, 'DIRECT-COUNTEREXAMPLE'))
        self.assertTrue(lead(out, 'UNVERIFIED-COUNTEREXAMPLE'))
        vocab, rows = table(HOST, header=outs('S1', [('GLOBAL-BLOCK', 'CLAIMED-HOLDS')]))
        sv = '\n'.join(S.survivors(S.literals(['premise=provenance'], vocab), vocab, rows, S.concls('GLOBAL-BLOCK')))
        self.assertIn('CLAIMED-INSTANCE', sv)

    def test_488_d4_undeclared_premise_is_unknown(self):
        out = run((HOST,), 'SIDE=false', 'T1', outs('S1', [('T1', 'FAILS')]))
        self.assertFalse(lead(out, 'DIRECT-COUNTEREXAMPLE'))
        vocab, rows = table(HOST)
        self.assertIn('premise (profile undeclared)', S.satisfies(rows[0], S.literals(['SIDE=false'], vocab), vocab)[1])
        ab = ('AB', 'unpaid=provenance', '-', 'HOST', PIN, 'ab', '-', '-')
        u = ('U', 'premise=none', 'conflict', 'LOCAL-FALSE:AB', EV, 'u', '-', '-')
        out = run((ab, u), 'premise=none', 'conflict', outs('AB', [('conflict', 'FAILS')]))
        self.assertTrue(lead(out, 'DIRECT-COUNTEREXAMPLE'))
        self.assertTrue(lead(out, 'SAME-AS-REFUTED'))
        z = ('Z', 'premise=none,premise=provenance', 'T1', 'N', EV, 'z', '-', '-')
        self.assertTrue(any('premise=none together' in x for x in S.lint(*table(z), REPOS)))

    # --- earlier behaviour --------------------------------------------------------------------------------
    def test_hosts_counterexample_instance_unmeasured(self):
        vocab, rows = table(*ROWS, header=KILLS_FAIL)
        lit = S.literals(['SIDE=false,LATE=true' + P], vocab)
        out = '\n'.join(S.survivors(lit, vocab, rows, S.concls('T1|T2')))
        self.assertIn('SATISFIES S1', out)
        self.assertIn('DIRECT-COUNTEREXAMPLE T1=FAILS,T2=FAILS', out)
        self.assertIn(S.RULE_KILL, out)
        out = '\n'.join(S.survivors(lit, vocab, rows, S.concls('GLOBAL-BLOCK')))
        self.assertIn('INSTANCE GLOBAL-BLOCK=HOLDS', out)
        self.assertIn('0 DIRECT-COUNTEREXAMPLE(s)', out)
        self.assertIn(S.RULE_GOAL, out)
        out = '\n'.join(S.survivors(lit, vocab, rows, S.concls('conflict')))
        self.assertIn('UNMEASURED conflict=UNRECORDED', out)
        self.assertIn(S.RULE, out)

    def test_survivors_satisfy_violate_or_stay_silent(self):
        vocab, rows = table(*ROWS)
        out = '\n'.join(S.survivors(S.literals(['SIDE=false,LATE=true' + P], vocab), vocab, rows))
        self.assertIn('SATISFIES S1', out)
        self.assertIn('1 host(s)', out)
        out = S.survivors(S.literals(['SIDE=false', 'premise=sim_hypothesis', 'scope=frame', 'order=k_P<t_X'], vocab), vocab, rows)
        line = [x for x in out if x.startswith('VIOLATES  S1')][0]
        self.assertIn('premise=sim_hypothesis (host: unpaid)', line)
        self.assertIn('scope=frame (host: local)', line)
        self.assertIn('receipt silent on: order', line)

    def test_effective_status_follows_uses_transitively(self):
        vocab, rows = table(*ROWS)
        eff = S.effective(rows)
        self.assertEqual(eff['B'], ('R(2)', ['A']))
        self.assertEqual(eff['C'], ('R(1)', ['A']))
        self.assertEqual(eff['A'], ('N', []))
        out = '\n'.join(S.check(S.literals(['SIDE=false'], vocab), vocab, rows, REPOS))
        self.assertIn('CONDITIONAL on A (own R(2))', out)

    def test_test_column_flags_never_run(self):
        vocab, rows = table(*ROWS)
        by = {r['id']: r for r in rows}
        self.assertEqual(S.test_flag(by['A'], rows, REPOS), 'no test')
        self.assertTrue(S.test_flag(by['B'], rows, REPOS).startswith('NEVER-RUN'))
        self.assertIn('receipt committed', S.test_flag(by['C'], rows, REPOS))
        self.assertIn('run: ' + EV, S.test_flag(by['D'], rows, REPOS))

    def test_evidence_must_be_committed(self):
        self.assertIsNone(S.verify_ref(EV + '#CAPS', REPOS))
        self.assertIsNone(S.verify_ref(PIN, REPOS))
        self.assertEqual(S.verify_ref('TODO', REPOS), 'placeholder')
        self.assertIn('not committed', S.verify_ref('tile:sim/mw17/no_such_file.py', REPOS))
        self.assertIn('not plan:', S.verify_ref('/scratch/result.md', REPOS))
        self.assertEqual(S.verify_ref('commit:tile@0000000', REPOS), 'no such commit')
        self.assertTrue(S.pinned(PIN) and S.pinned('commit:tile@aa76105ac') and not S.pinned(EV))

    def test_lint(self):
        self.assertEqual(S.lint(*table(*ROWS), REPOS), [])
        extra = (('E', 'LATE=true,SIDE=false', 'T1|T2', 'R(2)', EV, 'renamed', '-', '-'),
                 ('E2', 'LATE=true,SIDE=false' + P, 'T1', 'R(2)', EV, 'e2', '-', '-'),
                 ('F', 'SIDE=false,LATE=true,C9=true' + P, 'T3', 'LOCAL-FALSE:S1', 'TBD', 'f', 'Z', '-'),
                 ('H', 'C9=false,fork=leaves', 'T1', 'N', EV, 'h', '-', '-'))
        hdr = KILLS_FAIL + outs('S9', [('T1', 'FAILS')]) + ('#I\tC9=false\tfork=follows\tR(2)\t' + PIN,)
        problems = S.lint(*table(*ROWS, *extra, header=hdr), REPOS)
        text = '\n'.join(problems)
        self.assertIn('same hypotheses and conclusion as A', text)
        self.assertTrue([x for x in problems if x.startswith('E2 ') and 'refuted by recorded counterexample S1' in x])
        self.assertFalse([x for x in problems if x.startswith('E ') and 'refuted' in x])   # premise undeclared
        self.assertIn('F: evidence TBD (placeholder)', text)
        self.assertIn('uses unknown row Z', text)
        self.assertIn('host S1 does not satisfy the row', text)
        self.assertIn('S9 is not a host row', text)
        self.assertIn('status N but PROVED-BY E', text)
        self.assertIn('contradictory after closure on fork', text)

    def test_global_block_goal_is_not_a_local_survivor_kill(self):
        row = ('GOAL', 'SIDE=false' + P, 'GLOBAL-BLOCK', 'R(1)', EV, 'goal', '-', '-')
        self.assertEqual(S.lint(*table(HOST, row, header=KILLS_FAIL), REPOS), [])
        kill = tuple('T1' if i == 2 else x for i, x in enumerate(row))
        self.assertTrue(any('refuted by recorded counterexample S1' in x
                            for x in S.lint(*table(HOST, kill, header=KILLS_FAIL), REPOS)))

    def test_recorded_registry(self):
        if not (ROOT / '.git').exists():
            self.skipTest('Historical registry integration requires source Git history and the private registry')
        historical = subprocess.run(['git', '-C', str(ROOT), 'cat-file', '-e',
            'aa76105ac:sim/mw17/c3_ledger.py'], capture_output=True)
        if historical.returncode:
            self.skipTest('Historical registry evidence revision is unavailable in this clone')
        path = S.PLAN_REPO / S.TABLE
        if not path.exists():
            self.skipTest('plan/conj14 registry not present')
        vocab, rows = S.load(path)
        repos = {'plan': S.PLAN_REPO, 'tile': S.TILE_REPO}
        self.assertEqual(S.lint(vocab, rows, repos), [])
        case2 = 'F_X=complete,key=same,SIDE=false,exit_X=installed,order=k_P<t_X,LATE=true,preell_contact=false,E_P_at_fork=leaves'
        target = S.literals([case2 + ',premise=sim_hypothesis'], vocab)
        self.assertIn('0 host(s) satisfy', '\n'.join(S.survivors(target, vocab, rows)))
        self.assertTrue(any(x.split()[:2] in (['SPECIAL', '470.ii'], ['OVERLAP', '470.ii'])
                            for x in S.check(target, vocab, rows, repos)))
        out = S.check(S.literals([case2 + P], vocab), vocab, rows, repos, S.concls('T1|T2|T3|T4'))
        self.assertTrue([x for x in lead(out, 'DIRECT-COUNTEREXAMPLE') if x.split()[1] == '473-I3'], '\n'.join(out))
        out = S.check(S.literals([case2], vocab), vocab, rows, repos, S.concls('T1|T2|T3|T4'))
        self.assertFalse(lead(out, 'DIRECT-COUNTEREXAMPLE'))          # no premise profile: UNKNOWN


if __name__ == '__main__':
    unittest.main()
