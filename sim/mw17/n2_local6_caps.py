"""Bounded §6 cap experiments using the maintained physical and census APIs.

Finite chains change full inventory size; small geometries explicitly relax ell.
An unfinished admission certificate is never evidence of containment.
"""
import argparse
import copy
import gzip
import json
from pathlib import Path
from . import engine, harness, n2_local6, n2_pair_exhaust, observe
from .provenance import checkout_revision
from .zone_admission import FlippedLZone, check_simple_path_zone_admission
from .zone_pair_audit import _conflict
from ..core import validate_word

DESIGNS = (
    ('uncapped', ()),
    ('stem-chain', ('A0',)),
    ('stem-tail-chain', ('A0','F')),
    ('all-chains', ('A0','F','V')),
    ('all-chains-split-T', ('A0','F','V','split-T')),
    ('all-chains-carrier-pair', ('A0','F','V','carrier-pair')),
    ('all-chains-tail-pair', ('A0','F','V','tail-pair')),
    ('source-all-chains', ('A0','F','V')),
    ('medium12-all-chains', ('A0','F','V')),
    ('medium24-all-chains', ('A0','F','V')),
)


def construct(design='all-chains', *, D=2, X=36, N=9):
    """Cap each selected repeat by a private finite chain along displayed H.

    K shares the same installed stem names. The original motif, including its
    full repeated T, is retained except in the explicit split-T control.
    """
    modes=dict(DESIGNS)[design]
    if design=='source-all-chains': D,X,N=1225,3760,940
    if design=='medium12-all-chains': D,X,N=12,48,12
    if design=='medium24-all-chains': D,X,N=24,60,15
    d=n2_local6.construct(D=D,X=X,N=N)
    d=copy.deepcopy(d); d['name']='n2-local6-caps-'+design
    words={key:[(tuple(p),t) for p,t in d['generator'][key]]
           for key in ('reference_H','reference_K')}
    H=words['reference_H']; rows=d['types']
    replacements={}
    for index,(p,t) in enumerate(H):
        if t in modes:
            replacements[p]=f'cap_{t}_{index}'
            rows[replacements[p]]=[None]*4
    for key,word in words.items():
        words[key]=[(p,replacements.get(p,t)) for p,t in word]
    H=words['reference_H']
    # Every edge touching a chain gets a fresh label, including both seams.
    for index,((p,t),(q,u)) in enumerate(zip([((0,0),'seed')]+H,H)):
        if p not in replacements and q not in replacements: continue
        side='NESW'.index(engine.heading(p,q)); label=f'cap_edge_{index}'
        rows[t][side]=label; rows[u][(side+2)%4]=label
    for t in ('A0','F','V'):
        if t in modes: del rows[t]
    if 'split-T' in modes:
        # Remove the two unused outputs separately. This preserves displayed
        # paths but intentionally loses full receiver identity and pumping.
        rows['T_first']=list(rows['T']); rows['T_first'][1]=None
        rows['T_second']=list(rows['T']); rows['T_second'][2]=None
        for key,word in words.items():
            words[key]=[(p,('T_first' if p==(D+6,0) else 'T_second') if t=='T' else t) for p,t in word]
        del rows['T']
    pair_control = 'carrier-pair' if 'carrier-pair' in modes else 'tail-pair' if 'tail-pair' in modes else None
    if pair_control:
        targets = [(D+4,-3),(D+16,-3)] if pair_control=='carrier-pair' else [(D+20,-4),(D+32,-4)]
        # Equal complete receivers at distance 12 supply the missing pair,
        # but also identify the two ends of a translating positive cycle.
        selected=[]
        for target in targets:
            word=words['reference_K'] if pair_control=='carrier-pair' else words['reference_H']
            index=next(i for i,(p,t) in enumerate(word) if p==target)
            selected.append(word[index][1])
            for neighbor,side in [(index-1,1),(index+1,3)]:
                rows[word[neighbor][1]][side]='cap_pair_in' if neighbor<index else 'cap_pair_out'
        rows['cap_pair']=[None,'cap_pair_out',None,'cap_pair_in']
        for key,word in words.items():
            words[key]=[(p,'cap_pair' if t in selected else t) for p,t in word]
        for tile in selected: del rows[tile]
    for key,word in words.items():
        d['generator'][key]=[[list(p),t] for p,t in word]
    d['ell2']=2*D+5
    d['generator']['cap_design']=design
    d['generator']['changes']=dict(finite_chains=[x for x in modes if x in ('A0','F','V')],
        controls=[x for x in modes if x not in ('A0','F','V')],
        D=D,X=X,N=N,small_geometry=(D,X,N)!=(1225,3760,940),
        ell_relaxed=True,original_ell2=2*(94*13+4)+3,
        required_actual_ell2=2*(harness.final_type_count(d)*13+4)+3)
    return d


def local_diagnostic(d):
    S,H,K=n2_local6.build(d); parent=((0,0),S.seed[(0,0)])
    legality={}
    for name,word in [('H',H),('K',K)]:
        try: legality[name]=validate_word(S.physical_system,parent,word)['status']
        except ValueError as exc: legality[name]=str(exc)
    i,j=[next(k for k,(p,t) in enumerate(H) if list(p)==q)
         for q in d['generator']['selected_sender_positions']]
    pair=dict(i=i,j=j,delta=engine.sub(H[j][0],H[i][0]))
    c=engine.lemma_510(S,[H],H,pair,engine.ell_glue(H,S.ell2))
    E=c['E']
    try: legality['E_H']=validate_word(S.physical_system,parent,E)['status']
    except ValueError as exc: legality['E_H']=str(exc)
    fork=next(k for k in range(min(len(H),len(K))) if H[k]!=K[k])
    ki={p:k for k,(p,t) in enumerate(K)}
    contacts=[dict(H_index=k,K_index=ki[p],position=p,
                   equal_full_type=observe._type_equal(S,t,K[ki[p]][1]))
              for k,(p,t) in enumerate(H) if k>fork and p in ki]
    return dict(U=harness.final_type_count(d),named_types=len(S.types),ell2=S.ell2,
        required_actual_ell2=d['generator']['changes']['required_actual_ell2'],
        changes=d['generator']['changes'],path_legality=legality,pair=pair,
        pair_fields=observe.pair_fields(S,H,i,j),
        receiver_matched=observe._type_equal(S,H[i+1][1],H[j+1][1]),
        E_leaf=c['leaf'],E_H=E,b=_conflict(S,E,dict(K)),mu=_conflict(S,E,dict(H)),
        postfork_contacts=contacts,
        no_right_departures=n2_local6.no_right_departures(S,E,j,c['z']))


def infinite_vertical_arm(d):
    """Witness infinitely many simple in-zone prefixes, without admission.

    The displayed H reaches V at its maximum height. A positive V-to-V north
    bond then iterates at fresh sites inside the unbounded arm. This prevents
    exhaustion of a finite simple-path trie, but says nothing about other paths.
    """
    S,H,_=n2_local6.build(d)
    p,t=H[-1]; zone=FlippedLZone(S.m,d['zone']['N'])
    if t!='V' or p[1]<0 or not (zone.N*zone.m <= p[0] < (zone.N+3)*zone.m):
        return None
    if any(q[1]>p[1] for q,_ in H) or any(q[1]>p[1] for q in S.seed):
        return None
    strength=S.physical_system.bond_strength(t,t,0)
    if strength<S.physical_system.temperature:
        return None
    nxt=((p[0],p[1]+1),t)
    checked=validate_word(S.physical_system,((0,0),S.seed[(0,0)]),H+[nxt])
    return dict(prefix='generator.reference_H',prefix_length=len(H),endpoint=(p,t),
        step=(0,1),next=nxt,extended_prefix_validation=checked['status'],
        self_bond_strength=strength,all_future_sites_fresh=True,
        all_future_sites_in_zone=True,finite_simple_path_certificate_possible=False,
        scope='one infinite in-zone path; does not establish global no-escape')


def constraints(row):
    """Separate explicit construction changes from whole-system evidence."""
    local=row['local']; d=row['description']; changes=local['changes']
    notes={
        'uncapped':'No repeat capped; free A0/F/V growth remains.',
        'stem-chain':'Private A0 chain fixes stem length; F permits a turn outside the arm.',
        'stem-tail-chain':'Private A0/F chains fix stem and turn; V still grows without a height bound.',
        'all-chains':'Private A0/F/V chains confine this compressed geometry; carrier native has no REP pair.',
        'all-chains-split-T':'Separate T receivers remove full receiver identity and the displayed strict interception.',
        'all-chains-carrier-pair':'Equal carrier receivers create a translating positive cycle and an escape.',
        'all-chains-tail-pair':'Equal tail receivers create a translating positive cycle and an escape.',
        'source-all-chains':'Private A0/F/V chains preserve source coordinates; repeated T still permits reverse escape.',
        'medium12-all-chains':'Private A0/F/V chains confine this geometry; carrier native has no REP pair.',
        'medium24-all-chains':'Longer private chains permit a repeated-T reverse escape.',
    }
    return dict(change=notes[row['design']],finite_chains=changes['finite_chains'],
        controls=changes['controls'],literal_ell=dict(actual_ell2=local['ell2'],
            required_ell2=local['required_actual_ell2'],holds=local['ell2']==local['required_actual_ell2']),
        literal_N=dict(actual=d['zone']['N'],required=10*local['U'],
            holds=d['zone']['N']==10*local['U']),
        source_arm_coordinates_preserved=not changes['small_geometry'],
        displayed_receiver_identity=local['receiver_matched'],
        displayed_strict_interception=(local['b'] is not None and local['mu'] is not None
            and local['b']<local['mu']),
        zone_status=row['admission']['status'],
        global_premises='checked below' if 'premises' in row else 'not certified; no admitted complete census',
        accepted_results='cold-1026/ACCEPTED-N2.md cited only; ORDER-FORK remains UNAUDITED')


def measure(design, *, path_states_cap=12000,seconds=2, pair_seconds=3):
    d=construct(design); S=harness.from_json(d)
    admission=check_simple_path_zone_admission(S.physical_system,FlippedLZone(S.m,d['zone']['N']),
        path_states_cap=path_states_cap,seconds=seconds)
    sim_commit, sim_commit_status = checkout_revision()
    row=dict(design=design,sim_commit=sim_commit,sim_commit_status=sim_commit_status,description=d,local=local_diagnostic(d),admission=admission,
             budgets=dict(path_states_cap=path_states_cap,admission_seconds=seconds,pair_seconds=pair_seconds),
             scope='bounded cap-design experiment; no original-system theorem claim')
    row['infinite_arm_witness']=infinite_vertical_arm(d)
    if admission['status']=='YES':
        records=admission['certificate']['records']
        parents={r['parent'] for r in records}
        leaves=[]
        for index,record in enumerate(records):
            if index in parents: continue
            path=[]; ancestor=index
            while ancestor is not None:
                r=records[ancestor];path.append((tuple(r['position']),r['type']));ancestor=r['parent']
            path.reverse();occupied={p:i for i,(p,t) in enumerate(path)}
            blocked=[dict(position=p,type=t,old_index=occupied[p],is_seed=p in S.seed)
                for p,t in S.successors(path[-1]) if p in occupied]
            leaves.append(dict(length=len(path)-1,last=path[-1],
                T_visits=[i for i,(p,t) in enumerate(path) if t=='T'],blocked=blocked))
        row['terminal_route_diagnostics']=leaves
        ctx=n2_pair_exhaust.prepare(d,admission=admission,census_from_admission=True,pair_seconds=pair_seconds)
        row['certificate_validation']=ctx['zone_check']
        row['exhaust']={mode:n2_pair_exhaust.exhaust(ctx,skip=mode=='skip') for mode in ('skip','noskip')}
        row['premises']=n2_pair_exhaust.premise_table(ctx)
        row['native_diagnostics']=[dict(item_pos=k,word=P,class_edge=g,
            repeated_T_positions=[i for i,(p,t) in enumerate(P) if t=='T'],
            pair_count=len(ctx['domains'][k])) for k,(_,P,g) in enumerate(ctx['items'])]
        row['prepared']=dict(complete=ctx['complete'],reasons=ctx['reasons'],
            H_count=len(ctx['items']),domain_sizes=[len(x) for x in ctx['domains']])
    row['constraints']=constraints(row)
    return row


def save(path,value):
    payload=(json.dumps(value,indent=1,default=list)+'\n').encode()
    if len(payload)>500000:
        path=Path(str(path)+'.gz')
        with gzip.open(path,'wb') as out: out.write(payload)
    else: path.write_bytes(payload)
    return str(path)


def summarize(output):
    """Aggregate saved designs, including earlier partial CLI selections."""
    summary=[]
    for design,_ in DESIGNS:
        path=output/f'caps-{design}.json'
        compressed=Path(str(path)+'.gz')
        existing=[p for p in (path,compressed) if p.exists()]
        if not existing: continue
        path=max(existing,key=lambda p:p.stat().st_mtime_ns)
        with (gzip.open(path,'rt') if path.suffix=='.gz' else path.open()) as source:
            row=json.load(source)
        first=row['admission'].get('first_exit')
        summary.append(dict(design=design,artifact=str(path),admission=row['admission']['status'],
            closure=row['admission']['closure'],first_exit=None if first is None else
                {k:first[k] for k in ('placement','trace_validation') if k in first},
            U=row['local']['U'],b=row['local']['b'],mu=row['local']['mu'],
            receiver_matched=row['local']['receiver_matched'],prepared=row.get('prepared'),
            constraints=row.get('constraints'),infinite_arm_witness=row.get('infinite_arm_witness'),
            premises={k:v['status'] for k,v in row.get('premises',{}).items()},
            exhaust={k:dict(status=v['status'],target_exists=v['target_exists'])
                for k,v in row.get('exhaust',{}).items()}))
    save(output/'caps-summary.json',summary)
    return summary


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--output',type=Path,default=Path('validation/n2-local6'))
    ap.add_argument('--design',choices=[name for name,_ in DESIGNS],action='append')
    args=ap.parse_args();args.output.mkdir(parents=True,exist_ok=True)
    for design in args.design or [name for name,_ in DESIGNS]:
        row=measure(design); path=save(args.output/f'caps-{design}.json',row)
        print(json.dumps(dict(design=design,artifact=path,
            admission=row['admission']['status'],prepared=row.get('prepared'))),flush=True)
    summarize(args.output)


if __name__=='__main__': main()
