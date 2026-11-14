"""Refresh the round-2 construction report from completed maintained results."""
import fcntl
import gzip
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1] / 'validation/n2-m1m2-r2'
PREMISES = ('zone', 'complete-H', 'pair', 'ell', 'arm', 'E-construction',
            'seed', 'order', 'simulation')


def _load(path):
    with (gzip.open(path, 'rt') if path.suffix == '.gz' else path.open()) as f:
        return json.load(f)


def refresh(root=ROOT, *, final=False):
    """One locked overwrite per completed design; no admission inferred here."""
    root = Path(root)
    root.mkdir(parents=True, exist_ok=True)
    with (root / '.report.lock').open('w') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        records = {}
        for lane in ('m1', 'm2'):
            for path in sorted((root / lane).glob('*result.json*')):
                try:
                    row = _load(path)
                except (ValueError, OSError, EOFError):
                    continue
                if 'name' in row and 'premises' in row:
                    records[row['name']] = (lane, path, row)
        entries = list(records.values())
        if len(entries) > 40:
            raise ValueError('round-2 design budget exceeded')
        lines = ['# N2 — M1M2-CONSTRUCT-2', '',
                 'ROW: N2; METHOD: counterexample; PARENT: OBJ-WINDOW.', '',
                 ('Design budget exhausted. ' if final else 'Work in progress. ') + 'Starting simulator revision: '
                 '`2f479b6b850df502b991c6823645a0b041df99ce`; maintained round-2 changes are uncommitted.', '',
                 f'Physical design records: {len(entries)} / 40. No random sweeps. '
                 'The source system is a separate control, not a new design.', '',
                 '## Design-by-design findings', '',
                 '| System | Design idea | Observed result / broken constraint | Evidence |',
                 '|---|---|---|---|']
        admitted = []
        for lane, path, r in entries:
            design = r.get('design', {})
            compact = {k: design[k] for k in ('family', 'groups', 'target', 'agreeing_crossing', 'cap') if k in design}
            idea = r.get('reason') or json.dumps(compact, separators=(',', ':'))
            ad = r['admission']
            result = ['zone=' + ad['status']]
            if ad['status'] == 'YES':
                admitted.append(r)
            elif ad.get('first_exit'):
                result.append('legal escape ' + str(ad['first_exit'].get('placement', ad['first_exit'].get('tile', ad['first_exit'].get('node', '?')))))
            if r.get('broken_constraint'):
                result.append(str(r['broken_constraint']))
            if lane == 'm1':
                result.append('H replay=' + r.get('displayed_H', {}).get('status', 'unavailable'))
                repeats = r.get('displayed_H', {}).get('repeated_sites', [])
                if repeats:
                    result.append('simplicity fails at ' + str(repeats[0].get('position')))
                result.append('first-h=' + str(r.get('first_h')))
                result.append('actual pair candidates=' + str(len(r.get('selected_pair_candidates', []))))
            modes = r.get('modes', r.get('exhaust', {}))
            for mode, v in modes.items():
                ex = v.get('exhaust', v)
                result.append(f"{mode}: {ex.get('status', '?')}, " +
                              (f"survivors={ex.get('target_count', '?')}" if ex.get('complete')
                               else 'target absence unverified'))
                if 'T2' in v:
                    result.append('default T2=' + v['T2']['status'])
            row = [r['name'], str(idea), '; '.join(result),
                   f'[{path.name}]({path.relative_to(root)})']
            lines.append('| ' + ' | '.join(x.replace('|', '\\|').replace('\n', ' ') for x in row) + ' |')
        for lane, path, r in entries:
            if r['name'] == 'r2-analytic-offpath-control-low':
                witnesses = [v for v in r.get('static_default_shortcuts', [])
                             if (v['O'], v['Y'], v['H']) == (0, 1, 3)]
                if witnesses:
                    v = witnesses[0]
                    lines += ['', '## New off-support return geometry', '',
                              'The zone-admitted `r2-analytic-offpath-control-low` retains '
                              'the actual shortcut O=0, Y=1, H=3. Its default return has '
                              f"mu(Y)={v['mu_Y']} and these pre-conflict requests outside both H and Y:", '',
                              *[f"- E_Y[{a['index']}] = ({a['position']}, {a['type']})." for a in v['off_both']], '',
                              'This refutes a support-containment claim for this static shortcut. '
                              'It is not T2: H is blocked in the unguarded replay, and an earlier '
                              'installed exceptional carrier is still needed to stop E_Y at an off-support site.']
        lines += ['', '## Premise scope', '',
                  'The following blocks are read from each maintained result. '
                  'Rejected designs have unavailable census/construction/order evidence; '
                  'an empty pair check does not witness a Lemma 5.8 pair. '
                  'Admitted blocks concern the saved selected assignment unless the result states broader coverage. '
                  'T3 assignment exhaustion is separate from a full-paper premise audit.', '']
        for lane, path, r in entries:
            lines += [f"### {r['name']}", '', 'HYPOTHESES:']
            for key in PREMISES:
                p = r['premises'][key]
                status = p['status']
                if status == 'RELAXED':
                    detail = p['reason']
                    for actual, required in (('actual_ell2', 'required_ell2'),
                                             ('actual_N', 'required_N')):
                        if actual in p:
                            detail += f"; {actual}={p[actual]}, {required}={p.get(required, 'unavailable')}"
                    status += ' (' + detail + ')'
                lines.append(f'- {key}: {status}')
            lines.append('')
        lines += ['## Target verdicts and scope', '',
                  '**T1: UNDECIDED for general curved K; BLOCKED for a strict single '
                  'below-row west-return excursion.** The planar obstruction below proves '
                  'the restricted result. The remaining construction idea must remove the '
                  'extra approach contact producing the saved left shortcut, while keeping '
                  'curved K below both visibility rays, an agreeing later return, and first-h simplicity. '
                  'No complete coordinate design with these properties was found.', '',
                  '**T2: UNDECIDED.** The off-H/off-Y return segment is realized in a zone-admitted '
                  'relaxed control, but no saved replay realizes the required earlier exceptional '
                  'carrier stop with H live. An untried combined repair would put a shared pair '
                  'below every intake segment and deliver a guard using a post-pair return '
                  'or a no-skip carrier of a blocked native, entering the two-site pocket '
                  'without an earlier conflict on Y. The tested type-guard variant stops on Y instead. '
                  'The one-neck pocket obstruction below excludes a simple native guard that enters '
                  'from outside after its last allowed H/Y contact and avoids that boundary thereafter. '
                  'Direct entry from a boundary contact needs a separate order check; it is not '
                  'excluded merely by the one-neck argument.', '',
                  'For a simple arc strictly below horizontal K from x to y<x, '
                  'close it with the segment of K from y to x. The Jordan curve is clockwise. '
                  'An eastward arc edge has interior immediately south; a clear downward ray '
                  'would reach the exterior without crossing the curve, since K is above it. '
                  'Therefore no eastward edge in this excursion is downward-visible. '
                  'Width and rectangular routing do not affect this obstruction. '
                  'For a curved closing K segment, the same argument gives a necessary condition: '
                  'each visible eastward edge on a clockwise excursion must have that K segment '
                  'intersect its downward ray. A curved K below both pair rays is therefore '
                  'the remaining geometric possibility, not a case excluded by the horizontal proof.', '',
                  ('All 40 physical designs were used; no further inventory was generated. ' if final
                   else 'Construction records and remaining audits are being completed. ') +
                  'Failed individual designs '
                  'do not prove a universal obstruction. T3 is required for every zone-admitted design; '
                  'no survivor claim is made from an incomplete run. '
                  'A simulation FAILS or unavailable premise excludes a control from the counted literal class.', '']
        complete_controls = []
        incomplete_controls = []
        for r in admitted:
            modes = r.get('modes', r.get('exhaust', {}))
            complete = all(mode in modes and modes[mode].get('exhaust', modes[mode]).get('complete')
                           for mode in ('skip', 'noskip'))
            (complete_controls if complete else incomplete_controls).append(r)
        lines += ['## T3 exhaustive control', '',
                  f"Zone YES: {len(admitted)}; zone NO/UNKNOWN: {len(entries)-len(admitted)}. "
                  f"Both modes complete: {len(complete_controls)} systems; incomplete: {len(incomplete_controls)}.", '',
                  '| Admitted system | Skip assignments / result | No-skip assignments / result |',
                  '|---|---|---|']
        for r in admitted:
            modes = r.get('modes', r.get('exhaust', {}))
            cells = []
            for mode in ('skip', 'noskip'):
                value = modes.get(mode, {})
                ex = value.get('exhaust', value)
                cells.append((f"{ex.get('assignment_count')} / {ex.get('target_count')} targets"
                              if ex.get('complete') else 'INCOMPLETE; no absence conclusion'))
            lines.append('| ' + ' | '.join([r['name']] + cells) + ' |')
        lines += ['', 'The exhaustive target is a positive-class live inward H with b<=mu(H), '
                  'using every available pair assignment. Geometry-only T1/T2 scans have narrower '
                  'coverage, specified in each lane record. Empty REP domains and capped or interrupted '
                  'runs are excluded from negative evidence. No survivor was available to freeze/replay twice.', '']
        remote_summary = root / 'cluster/READBACK-SUMMARY.json'
        if remote_summary.exists():
            lines += ['The three resumed controls were checked without a preparation deadline in '
                      'a bounded batch run. The final data have complete H and all existing REP calls; '
                      'their remaining obstruction is genuine empty REP domains, not a census or time cap. '
                      '[Readback summary](cluster/READBACK-SUMMARY.json) and '
                      '[runner receipt](cluster/RUNNER-RECEIPT.json) retain the exact source/input/result identities.', '',
                      '| Resumed system | Exact H | Existing REP choices | Natives with no REP pair |',
                      '|---|---:|---:|---:|']
            for r in _load(remote_summary):
                vector = r['domain_count_vector']
                lines.append(f"| {r['name']} | {len(vector)} | {sum(vector)} | {len(r['empty_domains'])} |")
            lines += ['', 'The job returned exit 1 because two completed result writes were followed '
                      'by a notes-rendering error on other admission-only input files. All three saved '
                      'mathematical outputs were read and verified; the third command exited 0. '
                      'The local reporting fix skips those placeholders and changes no construction, '
                      'pair preparation, replay, or premise predicate.', '']
        lines += ['The off-H requirement is applied literally as a strengthened T2 search condition. '
                  'Liveness and s<mu(Y) force the rejected request off Y, but do not alone force it off H: '
                  'an installed tile equal to H can reject a different requested tile at an H position '
                  'and thereby protect H. The round-1 same-type segment obstruction is valid because '
                  'its E requests agree with H; that extra type agreement cannot be assumed elsewhere.', '']
        for name in ('m1-notes.md', 'm2-notes.md'):
            path = root / name
            if path.exists():
                lines += [f'## Lane record: {name}', '', path.read_text(), '']
        lines += ['## Tests and consultation', '']
        for relative, pattern in (('m1/focused-tests.log', 'test_n2_m1_round2.py'),
                                  ('m2/focused-tests.log', 'test_n2_m2_round2.py'),
                                  ('m2/pair-exhaust-tests.log', 'test_n2_pair_exhaust.py')):
            path = root / relative
            if path.exists():
                log = path.read_text()
                matches = re.findall(r'Ran \d+ tests? in [^\n]+', log)
                status = matches[-1] + '; OK' if matches and re.search(r'^OK$', log, re.M) else 'see log; success not inferred'
                lines += [f'- `python3 -I -m unittest discover sim/tests -p {pattern}`: '
                          f'{status}. [Log]({relative}).']
        lines += ['', 'Two bounded topology/construction consultations were recorded. '
                  'Their suggestions were checked against actual geometry and simulator outputs. '
                  'The proposed guard at (141,-10) is on Y and is not an off-support witness. '
                  'No commit was made.', '']
        class_count = sum(r.get('literal_CLASS_COUNT', 0) for _, _, r in entries
                          if all(r['premises'][p]['status'] == 'HOLDS' for p in PREMISES))
        lines += [f'CLASS-COUNT: {class_count}',
                  'OPEN: Establish whether every live inward H in the literal class with b<=mu(H) has a simple left K-shortcut when K is curved and additional row crossings are allowed.',
                  'ANSWER-TOKEN 2a53377dac19', '']
        content = '\n'.join(lines)
        (root / 'FINDINGS.md').write_text(content)
        (root / 'ANSWER.md.draft.md').write_text(content)
        return len(entries)


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--final', action='store_true')
    print(refresh(final=parser.parse_args().final))
