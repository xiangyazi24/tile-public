"""Bounded actual-owner grafts of the N2 local §6 motif.

These are local premise probes.  Each recipe builds an actual seed-rooted O,
selects a concrete receiver-matched pair, calls the maintained MW17 engine and
replays its actual return.  A displayed pair of words is never called the full
physical native family or a global confinement certificate.
"""
import argparse
import gzip
import json
from pathlib import Path
import subprocess

from ..core import replay_literal, validate_word
from . import engine, harness, n2_local6, observe, ord2
from .pumped_owner import compile_positive_paths
from .zone_pair_audit import _conflict


def _index(word, position):
    return next(n for n, (p, _) in enumerate(word) if p == tuple(position))


def _pumping_prefix(word, i, j, seed):
    """Geometric candidate prefix; the actual call separately checks bonds/P4."""
    out = list(word[:j + 1]); used = {p for p, _ in out}
    for n in range(j + 1, j + 2000):
        node = engine.pump_word(word, i, j, n)
        if node[0] in used or node[0] in seed:
            return out, node
        out.append(node); used.add(node[0])
    return None, None


DESIGNS = (
    dict(id='top-unaliased', source=(3,2), aliases='receiver', reason='upper visible sender gives a descending old period'),
    dict(id='top-compatible', source=(3,2), aliases='all-common', reason='repair full-type live compatibility on old return intersections'),
    dict(id='lower-unaliased', source=(4,0), aliases='receiver', reason='shorter descending period with lower visible sender'),
    dict(id='lower-compatible', source=(4,0), aliases='all-common', reason='repair lower-period live contacts and test carrier end'),
    dict(id='same-pair', source=(5,0), aliases='receiver', reason='actual earlier native with the existing finite P4 period'),
    dict(id='stem-up-period', source=(2,-3), aliases='all-common', reason='reserve pre-fork room and test an old upward period'),
    dict(id='top-late-owner-turn', source=(3,2), aliases='all-common', owner_turn=30, reason='move native order decision beyond the local motif'),
    dict(id='top-direct-owner-turn', source=(3,2), aliases='all-common', owner_turn=21, reason='place the native left turn immediately beyond the motif'),
    dict(id='top-first-contact-compatible', source=(3,2), aliases='all-common', alias_limit=1, owner_turn=31, reason='repair the first unequal pumped/native contact and delay the owner native turn'),
    dict(id='lower-first-contact-compatible', source=(4,0), aliases='all-common', alias_limit=1, reason='isolate the next obstruction after repairing one lower-period contact'),
    dict(id='top-source4-compatible', source=(4,2), aliases='all-common', reason='change descending period to (13,-3) with contact repair'),
    dict(id='top-source5-compatible', source=(5,2), aliases='all-common', reason='test descending period (12,-3) at the separation boundary'),
    dict(id='same-pair-compatible', source=(5,0), aliases='all-common', reason='repair live contacts with the unique original minimum period'),
    dict(id='same-pair-late-compatible', source=(5,0), aliases='all-common', owner_turn=30, reason='delay the native order decision after repairing contacts'),
)


def construct(recipe, *, D=None, X=None):
    chosen_D = 1300 if D is None else D
    chosen_X = 4000 if X is None else X
    D, X = chosen_D, chosen_X
    d = n2_local6.construct(D=D, X=X, N=1000)
    _, H, _ = n2_local6.build(d)
    j = _index(H, (D+17,-1)); i = _index(H, (D+recipe['source'][0],recipe['source'][1]))
    turn = D + recipe.get('owner_turn',22)
    at = _index(H,(turn,-4))
    # O's first divergence is N versus H's E, so O precedes H formally.
    suffix = n2_local6.polyline(((turn,-4),(turn,-3),(X,-3),(X,d['h'])))[1:]
    O = H[:at+1] + [(p, 'owner_'+str(n)) for n,p in enumerate(suffix)]
    # Reuse one profile on each long uniform segment, keeping inventory bounded.
    O = [(p, ('owner_horizontal' if p[1]==-3 and turn<p[0]<X else
                'owner_vertical' if p[0]==X and -3<p[1] else t)) for p,t in O]
    pair = dict(i=i,j=j,delta=engine.sub(O[j][0],O[i][0]))
    aliases = [(O[i+1][1],O[j+1][1])]
    geometric, closing = _pumping_prefix(O,i,j,{(0,0)})
    if recipe['aliases']=='all-common' and geometric is not None:
        Hpos=dict(H)
        contacts = [(t,Hpos[p]) for p,t in geometric[j+1:] if p in Hpos
                    and t!=Hpos[p] and (t,Hpos[p]) not in aliases]
        aliases += contacts[:recipe.get('alias_limit',len(contacts))]
    rows, words, seed, identity = compile_positive_paths(
        {'O':O,'H':H}, [((0,0),'seed')], {'O':pair}, aliases, inherited=d['types'])
    d['types']=rows; d['seed']={f'{x},{y}':t for (x,y),t in seed}
    d['name']='n2-local6-owner-'+recipe['id']
    d['generator']['reference_H']=[[list(p),t] for p,t in words['H']]
    # Keep calibration explicit; added rows are a changed local physical model.
    # ANSWER §6.1: ell=|U|(3m+1)+m+1.5. harness.plan_values
    # uses a different conservative convention and is not this source constant.
    d['ell2']=2*harness.final_type_count(d)*(3*d['m']+1)+2*d['m']+3
    d['zone']['N']=10*harness.final_type_count(d)
    target_D = 1300 if recipe['id']=='stem-up-period' else d['ell2']//2-2
    target_X = 4*d['zone']['N']
    if (chosen_D != target_D and recipe.get('_fixed_D') is not True) or chosen_X != target_X:
        fixed = dict(recipe, _fixed_D=True)
        return construct(fixed, D=target_D, X=target_X)
    return d, words, pair, dict(recipe=recipe, identity=identity,
        geometric_closing=closing, aliases=aliases,
        calibration_scope='N=10|U| and X=4N recalibrated for final full profiles; not global confinement')


def _compatible(S, word, assembly):
    return all(p not in assembly or observe._type_equal(S,t,assembly[p]) for p,t in word)


def _fork(S,H,K):
    gh=engine.ell_glue(H,S.ell2);gk=engine.ell_glue(K,S.ell2)
    if gh is None or gk is None or (gh['y'],gh['sign'])!=(gk['y'],gk['sign']):
        return dict(status='NO_SAME_CLASS_FORK')
    a,b=gh['index'],gk['index']
    n=0
    while a+n<len(H) and b+n<len(K):
        x,y=H[a+n],K[b+n]
        if x[0]!=y[0] or not observe._type_equal(S,x[1],y[1]):break
        n+=1
    qh,qk=a+n,b+n
    if qh>=len(H) or qk>=len(K):
        return dict(status='ONE_WORD_ENDS',q_H=qh,q_K=qk)
    if n<2 or H[qh][0]==K[qk][0]:
        return dict(status='NON_GEOMETRIC_FORK',q_H=qh,q_K=qk)
    incoming=engine.heading(H[qh-2][0],H[qh-1][0])
    hr=engine.turn_rank(incoming,engine.heading(H[qh-1][0],H[qh][0]),gh['sign'])
    kr=engine.turn_rank(incoming,engine.heading(K[qk-1][0],K[qk][0]),gh['sign'])
    return dict(status='GEOMETRIC_FORK',q_H=qh,q_K=qk,inward=hr<kr,
                H_turn_rank=hr,K_turn_rank=kr)


def _shortcuts(S,H,K,fork):
    """Exhaust the source's two post-fork seams in both K orientations."""
    if 'q_H' not in fork:return []
    hp={p:n for n,(p,t) in enumerate(H)}
    contacts=[(hp[p],u) for u,(p,t) in enumerate(K) if p in hp and
              observe._type_equal(S,t,H[hp[p]][1]) and hp[p]>fork['q_H']]
    found=[]
    for x,u in contacts:
        for y,v in contacts:
            if x>=y or u==v or x<1 or x+1>=len(H):continue
            step=1 if v>u else -1
            arc=K[u:v+step:step] if v+step>=0 else K[u::-1]
            forbidden={p for p,t in H[:x+1]+H[y:]}
            if any(p in forbidden for p,t in arc[1:-1]):continue
            hin=engine.heading(H[x-1][0],H[x][0])
            ref=engine.turn_rank(hin,engine.heading(H[x][0],H[x+1][0]),1)
            alt=engine.turn_rank(hin,engine.heading(arc[0][0],arc[1][0]),1)
            if alt is not None and ref is not None and alt<ref:
                found.append(dict(x=x,y=y,u=u,v=v))
    return found


def _simplicity(word, seed):
    seen={}
    for n,(p,t) in enumerate(word):
        if p in seen or p in seed:
            return dict(holds=False,index=n,position=p,previous_index=seen.get(p),seed=p in seed)
        seen[p]=n
    return dict(holds=True)


def measure(recipe):
    d,W,opair,details=construct(recipe);S=harness.from_json(d);O,H=W['O'],W['H']
    parent=((0,0),S.seed[(0,0)])
    hp=[_index(H,p) for p in d['generator']['selected_sender_positions']]
    hpair=dict(i=hp[0],j=hp[1],delta=engine.sub(H[hp[1]][0],H[hp[0]][0]))
    g={n:engine.ell_glue(A,S.ell2) for n,A in W.items()}
    row=dict(id=recipe['id'],design=details,source=n2_local6.SOURCE,
        model=d,words={n:[[list(p),t] for p,t in A] for n,A in W.items()},
        scope='two displayed natives only; no full-H census or global no-escape claim',
        calibration=dict(U=harness.final_type_count(d),ell=S.ell2/2,D=d['generator']['D']),
        native_validation={n:('INVALID_NONSIMPLE' if not _simplicity(A,S.seed)['holds'] else
            validate_word(S.physical_system,parent,A)['status']) for n,A in W.items()},
        first_h={n:observe._first_h_membership(S,A)['status'] for n,A in W.items()},
        containment={n:all(S.inbox(p) for p,t in A) for n,A in W.items()},class_edges=g,
        pair_fields={n:observe.pair_fields(S,W[n],p['i'],p['j']) for n,p in [('O',opair),('H',hpair)]},
        pairs=dict(O=opair,H=hpair))
    row['simplicity']={n:_simplicity(A,S.seed) for n,A in W.items()}
    row['receiver_matched']={n:observe._type_equal(S,W[n][p['i']+1][1],W[n][p['j']+1][1])
        for n,p in [('O',opair),('H',hpair)]}
    # Every graft retains this seed-rooted escape, including nonsimple natives.
    xmax=4*d['zone']['N']+2*d['m']
    escape=[((0,-1),'lead1'),((0,-2),'lead2'),((0,-3),'lead3')]
    escape += [((x,-3),'A0') for x in range(1,xmax+1)]
    row['no_escape']=dict(holds=False,exit=escape[-1],outside=not S.inbox(escape[-1][0]),
        witness_legality=validate_word(S.physical_system,parent,escape)['status'])
    if any(not v['holds'] for v in row['simplicity'].values()):
        row.update(status='REJECTED_DESIGN',failed_predicates=['native_simplicity'],first_failed_constraint='native_simplicity',calls={})
        return row
    row['minimum_pairs']={n:n2_local6.minimum_pairs(S,A) for n,A in W.items()}
    row['selected_is_minimum_pair']={n:any((p['i'],p['j'])==(pair['i'],pair['j'])
        for p in row['minimum_pairs'][n]['pairs']) for n,pair in [('O',opair),('H',hpair)]}
    row['selected_is_first_minimum_pair']={}
    for n,pair in [('O',opair),('H',hpair)]:
        candidates=row['minimum_pairs'][n]['pairs']
        first=min(candidates,key=lambda p:(p['j'],p['i'])) if candidates else None
        row['selected_is_first_minimum_pair'][n]=bool(first and (pair['i'],pair['j'])==(first['i'],first['j']))
    labels=list(W)
    row['formal_order']=[labels[n] for n,A,g in engine.order_H(S,[dict(path=A) for A in W.values()])]
    calls={}
    for n,pair in [('O',opair),('H',hpair)]:
        c=engine.lemma_510(S,list(W.values()),W[n],pair,g[n]);calls[n]=c
        row.setdefault('calls',{})[n]={k:c[k] for k in ('leaf','reason','Q_len','z_Q','Rplus_size','Rplus_records','k','E','z','EC','E_conflicts_A') + ord2.GOOD_FIELDS if k in c}
    row['inventory_P4_audit']={}
    for n,c in calls.items():
        if c.get('leaf')=='P4':
            audit=n2_local6.no_right_departures(S,c['E'],c['j'],c['z'])
            row['inventory_P4_audit'][n]=dict(holds=audit['holds'],
                status='CERTIFIED_EMPTY' if audit['holds'] else 'UNKNOWN_HAS_POSITIVE_RIGHT_DEPARTURE',
                scope='sufficient inventory no-departure test; positive departure need not extend to a successful native',
                checked_vertices=len(audit['rows']),
                departures=[r for r in audit['rows'] if r['strict_right_successors']])
    row['full_P4_status']={n:('NOT_P4_SELECTED_CALL' if c.get('leaf')!='P4' else
        'CERTIFIED_FULL_INVENTORY_NO_RIGHT' if row['inventory_P4_audit'][n]['holds'] else
        'UNKNOWN_SAMPLED_FAMILY_ONLY') for n,c in calls.items()}
    old=calls['O']; current=calls['H']
    if 'E' in old:
        rr=replay_literal(S.physical_system,old['E']);K=rr['retained_word']
        row['old_replay']=dict(stop=rr['stop'],retained_length=len(K),E_length=len(old['E']))
        row['K']=[[list(p),t] for p,t in K]
        fork=_fork(S,H,K);row['fork']=fork
        row['H_live']=_compatible(S,H,rr['assembly'])
        hc=_conflict(S,H,rr['assembly'])
        row['H_first_conflict']=None if hc is None else dict(index=hc,
            requested=H[hc],installed=(H[hc][0],rr['assembly'][H[hc][0]]))
        row['fork_after_O_receiver']=fork.get('q_K',-1)>=opair['j']+2
        row['simple_strict_left_shortcuts']=_shortcuts(S,H,K,fork)
        if 'E' in current:
            b=_conflict(S,current['E'],dict(K));mu=_conflict(S,current['E'],dict(H))
            row.update(b=b,mu=mu,b_le_mu=b is not None and mu is not None and b<=mu)
    checks=dict(native=all(v=='MATCH' for v in row['native_validation'].values()),
        first_h=all(v=='MATCH' for v in row['first_h'].values()),
        containment=all(row['containment'].values()),
        old_pair=row['pair_fields']['O']['first_failed'] is None,
        current_pair=row['pair_fields']['H']['first_failed'] is None,
        old_minimum_pair=row['selected_is_minimum_pair']['O'],current_minimum_pair=row['selected_is_minimum_pair']['H'],
        old_receiver_matched=row['receiver_matched']['O'],current_receiver_matched=row['receiver_matched']['H'],
        O_before_H=row['formal_order']==['O','H'],old_P4=(False if old.get('leaf')!='P4' else
            True if row['inventory_P4_audit']['O']['holds'] else None),
        old_inventory_P4=True if row['inventory_P4_audit'].get('O',{}).get('holds') else None,
        old_good_return=ord2.good(old),
        current_good_return=ord2.good(current),
        current_P4=(False if current.get('leaf')!='P4' else
            True if row['inventory_P4_audit']['H']['holds'] else None),
        current_inventory_P4=True if row['inventory_P4_audit'].get('H',{}).get('holds') else None,H_live=row.get('H_live'),
        inward=(row['fork'].get('inward',False) if 'fork' in row else None),
        fork_after_O_receiver=row.get('fork_after_O_receiver'),
        b_le_mu=row.get('b_le_mu'),
        no_simple_strict_left_shortcut=(not row['simple_strict_left_shortcuts'] if 'simple_strict_left_shortcuts' in row else None))
    row['checks']=checks;row['failed_predicates']=[k for k,v in checks.items() if v is False]
    row['unmeasured_predicates']=[k for k,v in checks.items() if v is None]
    row['first_failed_constraint']=next(iter(row['failed_predicates']),None)
    row['first_uncertified_constraint']=next(iter(row['unmeasured_predicates']),None)
    row['full_system_status']='NOT_REALIZED_EXPLICIT_A0_ESCAPE; complete native H and source history unsupplied'
    row['status']='LOCAL_OWNER_PREMISES_REALIZED' if all(checks.values()) else 'REJECTED_DESIGN'
    return row


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--output',type=Path,default=Path('validation/n2-local6/owner-designs.json.gz'));a=p.parse_args()
    rows=[]
    for recipe in DESIGNS:
        try:row=measure(recipe)
        except (ValueError,AssertionError,KeyError,IndexError,TypeError,RuntimeError) as e:
            row=dict(id=recipe['id'],status='ERROR',error=type(e).__name__+': '+str(e))
        rows.append(row)
        print(json.dumps({k:row[k] for k in ('id','status','failed_predicates','error','b','mu','fork') if k in row}),flush=True)
    result=dict(sim_commit=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip(),designs=rows,
        conclusion='Only listed designs were tested; no universal impossibility or source-scope counterexample is claimed.')
    seen={}
    for row in rows:
        if 'model' not in row:continue
        key=json.dumps(dict(types=row['model']['types'],seed=row['model']['seed'],
            ell2=row['model']['ell2'],zone=row['model']['zone'],words=row['words']),sort_keys=True)
        if key in seen:row['same_model_and_words_as']=seen[key]
        else:seen[key]=row['id']
    result['distinct_model_and_word_designs']=len(seen)
    a.output.parent.mkdir(parents=True,exist_ok=True)
    payload=json.dumps(result,sort_keys=True,indent=1)+'\n'
    if len(payload.encode())>500000 and a.output.suffix!='.gz':raise ValueError('large outputs require .gz')
    if a.output.suffix=='.gz':
        with gzip.open(a.output,'wt') as f:f.write(payload)
    else:a.output.write_text(payload)


if __name__=='__main__':main()
