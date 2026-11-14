"""Exact local construction of N2-ZONE-TO-M1-PRO-1 ANSWER §6.

This is a local witness, not a complete native census or an earlier-owner
schedule. Recipes remain JSON descriptions so cap/owner experiments can edit
ports and words while reusing the maintained physical model and engine.
"""
import argparse
from collections import defaultdict
import json
from pathlib import Path

from ..core import replay_literal, validate_word
from ..core.physical import semantic_hash
from . import engine, harness, observe, premises
from .provenance import checkout_revision
from .zone_pair_audit import _conflict

MOTIF_CORNERS = ((2,-3),(3,-3),(3,2),(21,2),(21,-3),(20,-3),
                 (20,1),(4,1),(4,0),(5,0),(6,0),(6,-2),(17,-2),
                 (17,-1),(18,-1),(19,-1),(19,-4))
SOURCE = 'N2-ZONE-TO-M1-PRO-1/ANSWER.md §6'


def polyline(corners):
    """Expand axial vertices, retaining each shared endpoint once."""
    points = [tuple(corners[0])]
    for a,b in corners[1:]:
        x,y = points[-1]
        if x != a and y != b:
            raise ValueError('nonaxial route')
        while (x,y) != (a,b):
            x += (a>x)-(a<x); y += (b>y)-(b<y)
            points.append((x,y))
    return points


def construct(*, D=1225, X=3760, h=40, m=4, N=940):
    """Return editable exact recipe; D/X vary geometry without adding types.

    ``generator`` stores named full words (excluding the seed), motif name
    lookup and selected sender positions. Change ``types`` and these words
    before passing the result to ``build`` for downstream design experiments.
    """
    motif = polyline(MOTIF_CORNERS)
    carrier = [(x,-3) for x in range(2,20)]
    vertices = list(dict.fromkeys(motif + carrier))
    names = {p: ('A0' if p==(2,-3) else 'T' if p in ((6,0),(18,-1))
                 else f'M{p[0]}_{p[1]}') for p in vertices}
    rows = {name:[None]*4 for name in names.values()}
    seen = set()
    for route in (motif,carrier):
        for p,q in zip(route,route[1:]):
            key = frozenset((p,q))
            if key in seen: continue
            seen.add(key)
            side = 'NESW'.index(engine.heading(p,q))
            label = 's' if p==(2,-3) else 'g' if q in ((6,0),(18,-1)) else f'b{len(seen)}'
            for name,s in ((names[p],side),(names[q],(side+2)%4)):
                if rows[name][s] not in (None,label):
                    raise ValueError(('port conflict',name,s))
                rows[name][s] = label
    rows['A0'] = [None,'s',None,'s']
    rows[names[(19,-4)]][1] = 't'
    rows.update(seed=[None,None,'lead0',None],
                lead1=['lead0',None,'lead1',None],
                lead2=['lead1',None,'lead2',None],
                lead3=['lead2','s',None,None],
                F=[None,'t',None,'t'], turn=['v',None,None,'t'],
                V=['v',None,'v',None])
    hp = polyline(((0,0),(0,-3),(D+3,-3),*[(D+x,y) for x,y in MOTIF_CORNERS[2:]],(X,-4),(X,h)))[1:]
    kp = polyline(((0,0),(0,-3),(D+19,-3)))[1:]
    translated = {(D+x,y):name for (x,y),name in names.items()}
    def tile(p):
        x,y=p
        if x==0 and y in (-1,-2,-3): return f'lead{-y}'
        if y==-3 and 0<x<D+3: return 'A0'
        if p in translated: return translated[p]
        if y==-4 and D+19<x<X: return 'F'
        if p==(X,-4): return 'turn'
        if x==X and -4<y<=h: return 'V'
        raise ValueError(('unassigned',p))
    word=lambda pp:[[list(p),tile(p)] for p in pp]
    return dict(name='n2-local6',types=rows,seed={'0,0':'seed'},m=m,h=h,
                ell2=2*(len(rows)*(3*m+1)+m)+3,
                zone=dict(kind='flippedL',m=m,N=N),
                generator=dict(source=SOURCE,D=D,X=X,motif_vertices=len(motif),
                    motif_names={f'{x},{y}':n for (x,y),n in names.items()},
                    reference_H=word(hp),reference_K=word(kp),
                    selected_sender_positions=[[D+5,0],[D+17,-1]]))


def build(description=None):
    """Return (System, H, K) from an editable construct() description."""
    d = construct() if description is None else description
    words = [[(tuple(p),t) for p,t in d['generator'][name]]
             for name in ('reference_H','reference_K')]
    return harness.from_json(d), *words


def no_right_departures(S, E, j, closing, eps=1):
    """Exhaust all inventory-matched positive successors after cutoff.

    A strict turn requires a different direction; alternative types on the
    reference edge do not qualify. Occupied sites are recorded separately:
    excluding them only strengthens the absence check.
    """
    rows=[]
    for r in range(j+1,len(E)):
        ref = E[r+1] if r+1<len(E) else closing
        incoming=engine.heading(E[r-1][0],E[r][0])
        reference=engine.heading(E[r][0],ref[0])
        successors=list(S.successors(E[r]))
        right=[node for node in successors if engine.later(
            incoming,engine.heading(E[r][0],node[0]),reference,eps)]
        rows.append(dict(index=r,tile=E[r],incoming=incoming,reference=reference,
                         positive_successors=successors,strict_right_successors=right))
    return dict(holds=all(not r['strict_right_successors'] for r in rows),rows=rows,
                scope='all inventory types and directions, not only displayed natives')


def minimum_pairs(S,H):
    """Unique min second-column check without expanding quadratic tail pairs.

    For each eligible second edge in increasing sign-adjusted column order,
    enumerate receiver-matched earlier senders and use maintained pair_fields.
    Stop at the first nonempty column: all omitted columns have larger key.
    Visibility and class predicates are evaluated on the full native H.
    """
    g=engine.ell_glue(H,S.ell2); eps=g['sign']
    by_receiver=defaultdict(list); seconds=[]
    for t,col,y,direction in engine.hedges(H):
        if direction != ('E' if eps>0 else 'W') or t<=g['index']: continue
        if eps*(2*H[t][0][0]-S.ell2)<=0: continue
        by_receiver[H[t+1][1]].append(t)
        seconds.append((eps*col,t))
    previous_col=None; found=[]
    for col,j in sorted(seconds):
        if found and col!=previous_col: break
        previous_col=col
        for i in by_receiver[H[j+1][1]]:
            if i>=j: continue
            if eps*(H[j][0][0]-H[i][0][0]) < 3*S.m: continue
            fields=observe.pair_fields(S,H,i,j)
            if fields['first_failed'] is None:
                found.append(dict(i=i,j=j,delta=engine.sub(H[j][0],H[i][0]),
                                  label=S.port(H[i][1],direction),key_col2=col))
    return dict(pairs=found,unique=len(found)==1,
                key='minimum sign-adjusted second sender column',
                complete_for_minimum=True)


def measure(description=None):
    d=construct() if description is None else description
    S,H,K=build(d); parent=((0,0),S.seed[(0,0)])
    legal={name:validate_word(S.physical_system,parent,W)['status'] for name,W in (('H',H),('K',K))}
    senders=[next(i for i,(p,t) in enumerate(H) if list(p)==q)
             for q in d['generator']['selected_sender_positions']]
    i,j=senders; pair=dict(i=i,j=j,delta=engine.sub(H[j][0],H[i][0]),label=S.port(H[i][1],'E'))
    g=engine.ell_glue(H,S.ell2)
    # H is only a displayed native, not a census. The complete inventory turn
    # audit below independently establishes the empty P4 family.
    c=engine.lemma_510(S,[H],H,pair,g)
    E=c['E']; legal['E_H']=validate_word(S.physical_system,parent,E)['status']
    right=no_right_departures(S,E,j,c['z'])
    k_replay=replay_literal(S.physical_system,K)
    replay=replay_literal(S.physical_system,E,initial=k_replay['assembly'])
    fork=next(n for n in range(min(len(H),len(K))) if H[n]!=K[n])
    ki={p:n for n,(p,t) in enumerate(K)}
    contacts=[dict(H_index=n,K_index=ki[p],tile=(p,t),equal_full_type=observe._type_equal(S,t,K[ki[p]][1]))
              for n,(p,t) in enumerate(H) if n>fork and p in ki]
    # A finite prefix of the source's explicit A0 escape; no census is needed.
    exit_x=(d['zone']['N']+2)*S.m
    escape=[((0,-1),'lead1'),((0,-2),'lead2'),((0,-3),'lead3')]+[((x,-3),'A0') for x in range(1,exit_x+1)]
    escape_legal=validate_word(S.physical_system,parent,escape)['status']
    displayed_H=dict(complete=False,members=[dict(seed_parent=(0,0),path=H)])
    items=engine.order_H(S,displayed_H['members'])
    selected_calls=[dict(item_pos=0,pair=pair,certificate=c)]
    system_premises=premises.evaluate_system(d,{},displayed_H,items,selected_calls,
        dict(status='UNAVAILABLE',stages=[]))
    sim_commit, sim_commit_status = checkout_revision()
    return dict(source=SOURCE,sim_commit=sim_commit,sim_commit_status=sim_commit_status,
        physical_system_hash=semantic_hash(S.physical_system),
        calibration=dict(U=harness.final_type_count(d),named_types=len(S.types),D=d['generator']['D'],
                         ell=S.ell2/2,N=d['zone']['N'],m=S.m,h=S.h),
        lengths=dict(H=len(H),K=len(K),E_H=len(E)),path_legality=legal,
        containment={name:all(S.inbox(p) for p,t in W) for name,W in (('H',H),('K',K),('E_H',E))},
        pair=pair,pair_fields=observe.pair_fields(S,H,i,j),
        receiver_matched=observe._type_equal(S,H[i+1][1],H[j+1][1]),minimum=minimum_pairs(S,H),
        class_edge=g,fork_index=fork,postfork_contacts=contacts,
        pumping=dict(leaf=c['leaf'],Q_len=c['Q_len'],closing=c['z'],
                     closing_hits_old_prefix=c['P3_hits_seed_or_prefix'],requests=[(n,E[n]) for n in range(j+1,len(E))]),
        no_right_departures=right,b=_conflict(S,E,dict(K)),mu=_conflict(S,E,dict(H)),
        system_premises=system_premises,
        replay_on_K=dict(stop=replay['stop'],retained_length=len(replay['retained_word']),
            accepted_conflicts_H=_conflict(S,replay['retained_word'],dict(H))),
        no_escape=dict(holds=False,witness_legality=escape_legal,exit=escape[-1],outside=not S.inbox(escape[-1][0])),
        scope='local fixture only; no complete-H census or genuine earlier P4 owner asserted')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,default=Path('validation/n2-local6/baseline.json'))
    args=parser.parse_args(); result=measure()
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:result[k] for k in ('calibration','pair','b','mu','path_legality')}))


if __name__=='__main__': main()
