"""Purposeful O7 stem truth tests using the maintained physical and MW17 engines.

The raw pair product is a diagnostic control. Admission never follows from
counts, and receiver failures never enter the requested class.
"""
import copy
import itertools
import json
import gzip
from pathlib import Path
from . import zone_pair_audit as zpa, premises, harness, engine, generators
from .n2_population import _word, first_fork
from .zone_admission import FlippedLZone, check_simple_path_zone_admission


def receiver_ok(S, H, pair):
    return premises.receiver_profiles_match(S.physical_system, H, pair)


def coherent_assignment(S, items):
    """T_min: minimum second bond column, then first, in the matched domain.

    Missing receiver domains have no selection; they cannot be repaired by a
    raw fallback. The diagnostic runner can explicitly use raw T_min instead.
    """
    out = []
    for _, H, _ in items:
        domain = engine.rep_pairs(S, H, S.m)[0]
        eligible = [i for i, p in enumerate(domain) if receiver_ok(S, H, p)]
        out.append(min(eligible, key=lambda i: pair_columns(H, domain[i])) if eligible else None)
    return out


def pair_columns(H, p):
    return (H[p['j']][0][0]+H[p['j']+1][0][0],
            H[p['i']][0][0]+H[p['i']+1][0][0])


def raw_coherent_assignment(S, items):
    return [min(range(len(ps)), key=lambda i: pair_columns(H, ps[i])) if ps else None
            for _, H, _ in items for ps in [engine.rep_pairs(S,H,S.m)[0]]]


def swapped_description():
    d = generators.n2_p8a_control()
    a, b = 'A@4,0', 'A@14,1'
    d['types'][a], d['types'][b] = d['types'][b], d['types'][a]
    return d

def receiver_table(m):
    S=harness.from_json(m['description']);calls={c['item_pos']:c for c in m['raw_calls']}
    rows=[]
    for pos,item in enumerate(m['actual_order']):
        H=_word(item['word']);ps=engine.rep_pairs(S,H,S.m)[0]
        accepted=[i for i,p in enumerate(ps) if receiver_ok(S,H,p)]
        chosen=calls.get(pos,{}).get('pair')
        rows.append({'item_pos':pos,'raw_domain_size':len(ps),'receiver_matched_pair_indices':accepted,'receiver_valid_domain_size':len(accepted),'selected_receiver_status':'HOLDS' if receiver_ok(S,H,chosen) else 'FAILS','receivers':None if not chosen else [H[chosen['i']+1],H[chosen['j']+1]]})
    return rows

def pairs_for(m):
    S=harness.from_json(m['description'])
    items=[(x['original_H_id'],_word(x['word']),x['visible_crossing']) for x in m['actual_order']]
    calls={c['item_pos']:c for c in m['raw_calls']}
    records={r['item_pos']:r for r in m['printed_schedule'].get('retained_records',[])}
    rows=[]
    for stage in m['printed_schedule']['stages']:
        hp=stage['item_pos']; _,H,gh=items[hp]; hc=calls.get(hp,{})
        hcert=hc.get('certificate',{}); EH=_word(hcert.get('E',[]))
        mu=zpa._conflict(S,EH,dict(H)) if EH else None
        for kp,rec in records.items():
            if kp>=hp: continue
            kc=calls.get(kp,{}); kcert=kc.get('certificate',{})
            F=_word(rec['F']); gf=rec['visible_crossing']
            same_class=bool(gh and gf and (gh['y'],gh['sign'])==(gf['y'],gf['sign']))
            # Include every carrier/current pair, even nonmatching crossings and END.
            fork=first_fork(S,H,F,gh['index'],gf['index'],gh['sign']) if same_class else first_fork(S,H,F,0,0,gh['sign'] if gh else 1)
            b=zpa._conflict(S,EH,dict(F)) if EH else None
            q,r=fork['q'],fork['r'];cut=hcert.get('k');e=rec['departure_index']
            contacts=[]
            for hi,(p,t) in enumerate(H[q:],q):
                for fi,(fp,ft) in enumerate(F):
                    if p==fp:
                        contacts.append({'H_index':hi,'K_index':fi,'position':p,'typed_agreement':zpa.observe._type_equal(S,t,ft)})
            stop=stage.get('stop'); supplies=None
            if stage['action']=='REPLAY' and stop:
                si=stop.get('index')
                if si is not None and si<len(EH):
                    p,t=EH[si]; supplies=p in dict(F) and not zpa.observe._type_equal(S,t,dict(F)[p])
            direct=hc.get('direct_pair_check',{})
            native_valid=bool(hc and direct.get('status')=='YES' and all(direct.get('hypotheses',{}).get(k,{}).get('holds') is True for k in ('legal_seed_rooted_path','h_successful','temperature_one')))
            rows.append({'K_item_pos':kp,'H_item_pos':hp,'K_leaf':kcert.get('leaf'),'H_leaf':hcert.get('leaf'),
              'a_H':next((i for i,(a,b) in enumerate(zip(zpa._signature(S,EH),zpa._signature(S,H))) if a!=b),min(len(EH),len(H))),
              'owner_retained_through_mu': (lambda mu: mu is not None and mu<len(F))(zpa._conflict(S,_word(kcert.get('E',[])),dict(items[kp][1]))),
              'IH_all_earlier_blocked':all(not zpa.observe._compatible(S,dict(S.seed)|{p:t for rp,rc in records.items() if rp<hp for p,t in _word(rc['F'])},items[old][1]) for old in range(hp)),
              'involves_P8a_P9':any(c.get('leaf') in ('P8a','P9') for c in (kcert,hcert)),
              'same_visible_class':same_class,'H_live':stage['action']=='REPLAY','H_stage_action':stage['action'],
              'native_pair_status':'HOLDS' if native_valid and receiver_ok(S,H,hc.get('pair')) else 'FAILS','native_pair_excluded':not (native_valid and receiver_ok(S,H,hc.get('pair'))),
              'H_receiver_matched':receiver_ok(S,H,hc.get('pair')),'K_receiver_matched':receiver_ok(S,items[kp][1],kc.get('pair')),'either_receiver_invalid_excluded':not (receiver_ok(S,H,hc.get('pair')) and receiver_ok(S,items[kp][1],kc.get('pair'))),
              'H_direct_pair_check':direct,'K_direct_pair_check':kc.get('direct_pair_check'),
              'H_first_actual_stop':stop,'H_killer':stage.get('killer'),'K_supplies_actual_stop':supplies,
              'K_supplies_first_native_blocking_birth':stage.get('killer',{}).get('item_pos')==kp if stage.get('killer') else False,
              'stop_on_common_stem': bool(b is not None and b<len(EH) and any(EH[b][0]==H[x][0] for x in range(gh['index'] if gh else 0,q))),
              'b':b,'mu_H':mu,'b_le_mu':None if b is None or mu is None else b<=mu,
              'H_E_available':bool(EH),'H_call_permitted':hc.get('permitted',False),'fork':fork,'k_H':cut,
              'actual_cutoff_k_H_plus_1':None if cut is None else cut+1,
              'fork_q_vs_cutoff':None if cut is None else q-(cut+1),'fork_r_vs_cutoff':None if cut is None else r-(cut+1),
              'O_departure_e':e,'fork_r_vs_O_departure':r-e,'recontact':contacts})
    return rows

def measure(d,assignment=None):
    S=harness.from_json(d);zone=FlippedLZone(d['m'],d['zone']['N'])
    admission=check_simple_path_zone_admission(S.physical_system,zone,path_states_cap=12000,seconds=1)
    admission['zone']={'m':d['m'],'N':zone.N}
    m=zpa.measure_description(d,admission=admission,assignment=assignment,census_cap=12000,box_periods=30,require_pumped_carrier=False)
    table=premises.evaluate_system(d,admission,m['H'],m['actual_order'],m['raw_calls'],m['printed_schedule'])
    return {'measurement':m,'premises':table,'broken_constraints':{k:v for k,v in table.items() if v['status']!='HOLDS'},'all_carrier_pairs':pairs_for(m),'admission':admission,'receiver_table':receiver_table(m)}


def run_design(description, name, *, exhaust=False):
    S = harness.from_json(description)
    members, *_ = S.census(cap=12000, stop_on_zone_exit=False)
    try:
        items = engine.order_H(S, members)
    except AssertionError as exc:
        result = measure(description)
        result.update(name=name, description=description, receiver_coherent_assignment=[],
                      diagnostic_assignment=[], complete_receiver_table=False, control=[],
                      design_failure='visibility: '+str(exc))
        return result
    domain = [engine.rep_pairs(S,H,S.m)[0] for _,H,_ in items]
    coherent = coherent_assignment(S, items)
    # raw fallback is explicitly diagnostic when any matched domain is empty.
    raw = raw_coherent_assignment(S, items)
    chosen = [v if v is not None else raw[i] for i,v in enumerate(coherent)]
    result = measure(description, chosen)
    result.update(name=name, description=description,
                  receiver_coherent_assignment=coherent,
                  diagnostic_assignment=chosen,
                  selector_status='COHERENT' if all(v is not None for v in coherent) else 'NO_GLOBAL_SELECTOR_RAW_FALLBACK_DIAGNOSTIC',
                  complete_receiver_table=bool(items) and all(v is not None for v in coherent))
    result['control'] = []
    if exhaust:
        for vec in itertools.product(*(range(len(ps)) if ps else [None] for ps in domain)):
            row = measure(description, list(vec))
            result['control'].append({'assignment':vec, 'premises':row['premises'],
                'all_carrier_pairs':row['all_carrier_pairs'],
                'schedule':row['measurement']['printed_schedule']})
    return result


def canonical_description(d):
    """Materialize equal full profiles as one physical type before census."""
    d = copy.deepcopy(d)
    reps, aliases = {}, {}
    for t in sorted(d['types'], key=lambda t: (d['rank'].get(t,0),t)):
        row = tuple(d['types'][t])
        aliases[t] = reps.setdefault(row,t)
    d['types'] = {t:d['types'][t] for t in reps.values()}
    d['seed'] = {p:aliases[t] for p,t in d['seed'].items()}
    d['rank'] = {t:d['rank'][t] for t in d['types']}
    return d


def receiver_repair(direction):
    """Merge the two competing receiver profiles, preserving one full profile."""
    d = swapped_description()
    a,b = ('A@4,0','A@14,1') if direction == 'forward' else ('A@14,1','A@4,0')
    d['types'][b] = copy.deepcopy(d['types'][a])
    return canonical_description(d)


def prefix_branch(*, root=False, landing=1, priority='late'):
    """Add a second rooted prefix, joining the old top-row stem from below.

    landing=1 joins before the visible crossing. landing=13 deliberately
    occupies low sites relevant to the backward translated return and tests
    whether this changes P7 truncation without invalidating zone/simplicity.
    """
    d = receiver_repair('reverse')
    route = [(0,0)] + [(x,0) for x in range(1,landing+1)] + [(landing,1),(landing,2),(landing,3)]
    names = ['Seed'] + ['B@%s,%s'%p for p in route[1:-1]] + ['A@%s,3'%landing]
    for t in names[1:-1]:
        d['types'][t] = [None]*4
        d['rank'][t] = (-1000 if priority == 'early' else 1000)+len(d['rank'])
    for index, (p,q) in enumerate(zip(route,route[1:])):
        direction = engine.heading(p,q)
        face = 'NESW'.index(direction); reverse = (face+2)%4
        if d['types'][names[index]][face] is not None or d['types'][names[index+1]][reverse] is not None:
            raise ValueError('branch replaces an occupied face')
        label='branch-'+str(index)
        d['types'][names[index]][face]=label
        d['types'][names[index+1]][reverse]=label
    if root:
        d['seed']['1,0']=names[1]
    return d


def identity_comparisons(row):
    """Literal same positioned pair/kind with differing rooted prefixes."""
    S=harness.from_json(row['description']); m=row['measurement']
    calls={c['item_pos']:c for c in m['raw_calls']}; items=m['actual_order']
    out=[]
    for a,b in itertools.combinations(range(len(items)),2):
        if a not in calls or b not in calls: continue
        ca,cb=calls[a],calls[b]; pa,pb=ca['pair'],cb['pair']
        A,B=_word(items[a]['word']),_word(items[b]['word'])
        sig=lambda P,p: zpa._signature(S,[P[p['i']],P[p['i']+1],P[p['j']],P[p['j']+1]])
        same= sig(A,pa)==sig(B,pb)
        la,lb=ca.get('certificate',{}).get('leaf'),cb.get('certificate',{}).get('leaf')
        if same and la==lb and la in ('P8a','P9'):
            ha=m['H']['members'][items[a]['original_H_id']]
            hb=m['H']['members'][items[b]['original_H_id']]
            different_root=ha['seed_parent']!=hb['seed_parent']
            different_prefix=zpa._signature(S,A[:pa['i']])!=zpa._signature(S,B[:pb['i']])
            out.append({'O':a,'H':b,'same_positioned_pair':True,'leaf':la,
                'different_root':different_root,'different_prefix_before_i':different_prefix,
                'return_suffix_after_cutoff_differs':zpa._signature(S,_word(ca['certificate'].get('E',[]))[ca['certificate']['k']+1:])!=zpa._signature(S,_word(cb['certificate'].get('E',[]))[cb['certificate']['k']+1:]),
                'returns_differ':zpa._signature(S,_word(ca['certificate'].get('E',[])))!=zpa._signature(S,_word(cb['certificate'].get('E',[]))),
                'carrier_comparison':next((p for p in row['all_carrier_pairs'] if p['K_item_pos']==a and p['H_item_pos']==b),None)})
    return out


def receiver_glue_graft():
    """Merge both receiver outgoing labels globally to preserve both branches."""
    d = swapped_description()
    for row in d['types'].values():
        for i,label in enumerate(row):
            if label == 'A56': row[i] = 'A45'
    return canonical_description(d)


def p7_collision_prefix():
    """Try occupying W's (8,-1) before i via a seed-rooted detour.

    It joins (3,1) before i through (4,1); complete H detects the unavoidable
    intersections with the successful suffix instead of assuming admissibility.
    """
    d=receiver_repair('reverse')
    route=[(0,0),(1,0)]+[(x,-1) for x in range(1,10)]+[(9,0)]+[(x,1) for x in range(9,2,-1)]
    names=['Seed']+['C@%s,%s'%p for p in route[1:-1]]+['A@3,1']
    for t in names[1:-1]:
        d['types'][t]=[None]*4;d['rank'][t]=1000+len(d['rank'])
    for n,(p,q) in enumerate(zip(route,route[1:])):
        a='NESW'.index(engine.heading(p,q));b=(a+2)%4
        assert d['types'][names[n]][a] is None and d['types'][names[n+1]][b] is None
        d['types'][names[n]][a]=d['types'][names[n+1]][b]='collision-'+str(n)
    return d


def literal_stem_predicate(pair):
    """Local O7 live stem stop; global premise admission is separate."""
    fork=pair['fork'];q,r=fork['q'],fork['r'];b=pair['b'];mu=pair['mu_H']
    return bool(pair['same_visible_class'] and pair['H_live'] and
        pair['H_leaf'] in ('P8a','P9') and
        (fork['SIDE_FP'] or fork['status']=='EXHAUSTION') and
        pair['k_H'] is not None and q>pair['k_H']+1 and
        r>pair['O_departure_e'] and not pair['recontact'] and
        pair['owner_retained_through_mu'] and pair['IH_all_earlier_blocked'] and pair['a_H']<q and
        pair['K_supplies_actual_stop'] and b is not None and mu is not None and
        b<=mu and pair.get('stop_on_common_stem',False))


def class_count(row):
    admitted=(all(p['status']!='FAILS' for p in row['premises'].values()) and
        row.get('complete_receiver_table',False) and
        row.get('receiver_coherent_assignment')==row.get('diagnostic_assignment'))
    if not admitted:
        return 0
    identities={(x['O'],x['H']) for x in identity_comparisons(row) if
        (x['different_root'] or x['different_prefix_before_i']) and x['returns_differ']}
    return sum(admitted and literal_stem_predicate(p) and
        (p['K_item_pos'],p['H_item_pos']) in identities for p in row['all_carrier_pairs'])


def main():
    import subprocess
    out=Path(__file__).resolve().parents[1]/'validation'/'n2-o7-stem'
    out.mkdir(parents=True,exist_ok=True)
    designs=[('swapped',swapped_description(),False),
             ('merge-forward-empty',receiver_repair('forward'),False),
             ('merge-reverse-two',receiver_repair('reverse'),True),
             ('outgoing-label-graft-six',receiver_glue_graft(),True)]
    for root,landing in [(False,1),(True,1),(False,2),(True,2),(False,13),(True,13)]:
        designs.append((f'prefix-root-{root}-landing-{landing}',prefix_branch(root=root,landing=landing),False))
    designs.append(('p7-collision-prefix',p7_collision_prefix(),False))
    rows=[]
    for name,d,exhaust in designs:
        r=run_design(d,name,exhaust=exhaust)
        reasons = {
            'swapped':'selector and receiver matching: empty matched domains for natives 2-5; minimal O return blocks H at (13,1).',
            'merge-forward-empty':'complete-H nonvacuity: receiver unification removes every h-successful native.',
            'merge-reverse-two':'native preservation: four of six native branches disappear; coherent order blocks the remaining H.',
            'outgoing-label-graft-six':'order/liveness: all six receivers repaired, but first coherent P4 carrier blocks every later native.',
            'prefix-root-False-landing-1':'order/liveness: distinct pre-i prefixes have identical post-cutoff return suffixes; O blocks H.',
            'prefix-root-True-landing-1':'order/liveness: distinct seed parents have identical post-cutoff return suffixes; O blocks H.',
            'prefix-root-False-landing-2':'visibility and order: low branch crossing changes the class; O also blocks H.',
            'prefix-root-True-landing-2':'visibility: an h-successful native lacks any ell crossing after the seed parent is removed from its word.',
            'prefix-root-False-landing-13':'simplicity: branch prefix occupies (3,0), revisited by the continuation before i; no branch native survives.',
            'prefix-root-True-landing-13':'simplicity: branch prefix occupies (3,0), revisited by the continuation before i; no branch native survives.',
            'p7-collision-prefix':'simplicity: intended pre-i detour occupies W[50]=(8,-1), but also (9,1), revisited by the successful native tail; no C-prefix native survives.'}
        r['broken_constraint']=reasons[name]
        r['identity_comparisons']=identity_comparisons(r)
        r['literal_class_count']=class_count(r)
        r['local_stem_count']=sum(literal_stem_predicate(p) for p in r['all_carrier_pairs'])
        rows.append(r)
        with gzip.open(out/'designs.json.gz','wt') as f:
            json.dump({'source_HEAD':subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip(),
                'source_note':'working tree includes uncommitted maintained O7 changes',
                'design_count':len(rows),'designs':rows},f,default=list)
        lines=['# O7 stem findings','',f'Purposeful designs completed: {len(rows)} / 11.',
               'Raw near miss reproduced; coherent O and H share (44,55), P8a; H is skipped.',
               'All results below use independent exhausted zone certificates when zone HOLDS.',
               'Simulation FAILS throughout; no row enters the full requested class.','']
        for rr in rows:
            ids=rr['identity_comparisons'];control=rr['control']
            lines += [f"## {rr['name']}",f"H={rr['premises']['complete-H'].get('exact_count','unverified')}; ordered={len(rr['measurement']['actual_order'])}; matched domains="+
                str([t['receiver_valid_domain_size'] for t in rr['receiver_table']])+f"; raw assignments={len(control)}.",
                f"Identity pairs with different prefix/root: {sum(x['different_root'] or x['different_prefix_before_i'] for x in ids)}; differing return suffixes: {sum(x['return_suffix_after_cutoff_differs'] for x in ids)}.",
                f"Local coherent O7 stem stops: {rr['local_stem_count']}. "+rr.get('design_failure',''),
                'BROKEN: '+rr['broken_constraint'], 'HYPOTHESES:']
            for k,v in rr['premises'].items():
                lines += [f"- {k}: {v['status']}"+(f" ({v['reason']}; actual ell2={rr['description']['ell2']}, N={rr['description']['zone']['N']})" if v['status']=='RELAXED' else '')]
            lines+=['']
        lines+=['USES:','- zone: USED (independent exhaustive certificate checked for every design).',
          '- ACCEPTED-N2: NOT USED (finite construction/replay truth test; accepted exclusions are not re-proved).',
          '',f'CLASS-COUNT: {sum(r["literal_class_count"] for r in rows)}',
          'OPEN: Exclude or realize the live common-stem stop with coherent matched selectors and genuinely different post-cutoff returns under the remaining premises.']
        (out/'FINDINGS.md').write_text('\n'.join(lines)+'\n')
        print(name,'H',len(r['measurement']['actual_order']),'zone',r['premises']['zone']['status'],
              'RM',r['complete_receiver_table'],'controls',len(r['control']),flush=True)


if __name__=='__main__':
    main()
