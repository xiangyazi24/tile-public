"""Source-level E and path-order checks, independent of certificate flags.

An unavailable conclusion is FAILS with evidence_kind=UNAVAILABLE; a literal
counterexample has evidence_kind=VIOLATION. Neither is silently admitted.
"""
import functools

from ..core import validate_word
from . import engine


def _result(status, reason, **evidence):
    return {'status':status, 'reason':reason, 'evidence':evidence}


def _word(word):
    return [(tuple(p),t) for p,t in word]


def _items(items):
    return [(x['original_H_id'], _word(x['word']), x['visible_crossing'])
            if isinstance(x,dict) else (x[0],_word(x[1]),x[2]) for x in items]


def _members(H):
    return H.get('members',[]) if isinstance(H,dict) else H


def _key(S,node):
    return node[0], tuple(S.types[node[1]][d] for d in 'NESW')


def _same(S,A,B):
    return list(map(lambda x:_key(S,x),A)) == list(map(lambda x:_key(S,x),B))


def _priority(S,P,Q,eps):
    """Def.2.7 first divergence, using physical tile types."""
    t=next((i for i,(a,b) in enumerate(zip(P,Q)) if _key(S,a)!=_key(S,b)),None)
    if t is None:return 0
    if P[t][0]==Q[t][0]:
        a,b=S.rank[P[t][1]],S.rank[Q[t][1]]
        if a==b:raise ValueError('distinct physical types have equal canonical rank')
        return 1 if a<b else -1
    if t<2:raise ValueError('priority paths lack a common initial edge')
    incoming=engine.heading(P[t-2][0],P[t-1][0])
    a=engine.turn_rank(incoming,engine.heading(P[t-1][0],P[t][0]),eps)
    b=engine.turn_rank(incoming,engine.heading(Q[t-1][0],Q[t][0]),eps)
    if a is None or b is None or a==b:raise ValueError('unsupported priority divergence')
    return 1 if a>b else -1


def formal_compare(S,a,b):
    """Section 6 formal bullets (1811--1836), without CLAUSE_B knob."""
    _,P,_=a;_,Q,_=b
    gp,gq=engine.ell_glue(P,S.ell2),engine.ell_glue(Q,S.ell2)
    if gp is None or gq is None:raise ValueError('native lacks visible ell glue')
    if gp['y']!=gq['y']:return -1 if gp['y']>gq['y'] else 1
    if gp['sign']!=gq['sign']:return -1 if gp['sign']>gq['sign'] else 1
    A,B=P[gp['index']:],Q[gq['index']:]
    if _same(S,A,B):
        # This maintained helper implements the source's shared consecutive
        # pair fallback; its explicit unsupported cases raise rather than pass.
        vote=engine.equal_suffix_priority(S,P,Q)['priority']
        if vote is not None:return -vote
        ca,cb=S.code(P),S.code(Q)
        return (ca>cb)-(ca<cb)
    vote=_priority(S,A,B,gp['sign'])
    if vote==0:raise ValueError('unequal suffixes have no source priority decision')
    return vote  # Q is priority => P precedes Q, exactly the formal bullets.


def check_order(S,H,items,schedule):
    """Check the list actually supplied to replay and its executed stages."""
    try:
        actual=_items(items); members=_members(H)
        if isinstance(H,dict) and H.get('complete') is not True:
            return _result('FAILS','complete native H is unavailable',evidence_kind='UNAVAILABLE')
        if len(actual)!=len(members) or sorted(x[0] for x in actual)!=list(range(len(members))):
            return _result('FAILS','replay items do not enumerate native H exactly',evidence_kind='VIOLATION')
        for pos,(hid,P,g) in enumerate(actual):
            if not _same(S,P,_word(members[hid]['path'])) or g!=engine.ell_glue(P,S.ell2):
                return _result('FAILS','replay item differs from its native H member',item_pos=pos,evidence_kind='VIOLATION')
        expected=sorted(actual,key=functools.cmp_to_key(lambda a,b:formal_compare(S,a,b)))
        for pos,(a,b) in enumerate(zip(actual,expected)):
            if a[0]!=b[0]:
                return _result('FAILS','actual replay list violates formal Section 6 order',item_pos=pos,
                               actual_H_id=a[0],expected_H_id=b[0],evidence_kind='VIOLATION')
        # Pairwise checking also rejects a nontransitive comparator cycle.
        for p in range(len(actual)):
            for q in range(p+1,len(actual)):
                if formal_compare(S,actual[p],actual[q])>0:
                    return _result('FAILS','formal relation reverses an actual replay pair',
                                   earlier_item=p,later_item=q,evidence_kind='VIOLATION')
        stages=schedule.get('stages',[])
        seen=[s.get('item_pos') for s in stages]
        if seen!=list(range(len(seen))) or len(seen)>len(actual):
            return _result('FAILS','executed stages are not the formal ordered prefix',stages=seen,evidence_kind='VIOLATION')
        if schedule.get('status')!='COMPLETE' or len(stages)!=len(actual):
            return _result('FAILS','complete actual replay evidence is unavailable',
                           stages=seen,schedule_status=schedule.get('status'),evidence_kind='UNAVAILABLE')
        return _result('HOLDS','actual replay uses the formal Section 6 order',native_count=len(actual),stage_count=len(stages))
    except (ValueError,KeyError,TypeError,AssertionError,IndexError) as exc:
        return _result('FAILS','formal order could not be checked',error=str(exc),evidence_kind='UNAVAILABLE')


def _direct_conclusion(S,members,hid,A,pair,g,c):
    """Def.5.9, Lem.5.10(2i), and all native instances of (2ii)."""
    E,D,z=_word(c['E']),_word(c['D']), (tuple(c['z'][0]),c['z'][1])
    k=c['k']; parent=tuple(members[hid]['seed_parent'])
    checks={}
    checks['k_selected']=k in (pair['i'],pair['j'])
    checks['prefix']=_same(S,E[:k+1],A[:k+1])
    checks['D_decomposition']=bool(D) and _same(S,D,E[k+1:]+[z])
    q_collision=(tuple(c['z_Q'][0]),c['z_Q'][1])
    checks['P3_seed_or_original_prefix']=q_collision[0] in S.seed or q_collision[0] in {p for p,t in A[:pair['j']+1]}
    checks['visible_ell_in_prefix']=g['index']<k
    checks['E_assemblable']=validate_word(S.physical_system,(parent,S.seed[parent]),E).get('status')=='MATCH'
    checks['D_simple']=len({p for p,t in D})==len(D)
    checks['D_bonds']=all(S.bonds(a,b) for a,b in zip(D,D[1:]))
    checks['same_departure_position']=E[k+1][0]==A[k+1][0]
    side=engine.heading(A[k][0],A[k+1][0])
    checks['same_departure_glue']=S.port(A[k][1],side)==S.port(E[k][1],side) and S.bonds(E[k],E[k+1])
    col,y=E[k][0][0]+E[k+1][0][0],E[k][0][1]
    checks['cutoff_visible']=not engine.ray_hit(col,y,E)
    closing_collision=z[0] in S.seed or z[0] in {p for p,t in A[:k+1]}
    closing_lower=(E[-1][0][1]==z[0][1] and E[-1][0][0]+z[0][0]==S.ell2 and z[0][1]<g['y'])
    checks['enclosing_termination']=closing_collision or closing_lower
    checks['nowhere_h']=all(p[1]!=S.h for p,t in E)
    ge=engine.ell_glue(E,S.ell2)
    checks['same_visible_ell_glue']=ge is not None and (ge['y'],ge['sign'])==(g['y'],g['sign'])
    if ge is not None:
        checks['same_visible_ell_glue'] &= S.port(E[ge['index']][1],'E' if ge['sign']>0 else 'W') == S.port(A[g['index']][1],'E' if g['sign']>0 else 'W')
    failed=[name for name,holds in checks.items() if not holds]
    if failed:return {'conclusion':'2i','failed_checks':failed,'checks':checks,'E':E,'D':D,'k':k}
    tested=0
    for other,rec in enumerate(members):
        Y=_word(rec['path']); n=min(len(Y),len(E))
        divergence=next((u for u in range(n) if _key(S,Y[u])!=_key(S,E[u])),n)
        r=divergence-1
        # Conclusion 2(ii) ranges over a <= |D|-2 (MW17 L1324), i.e. departures
        # up to E's last tile, whose reference successor is z = D_{|D|-1}.
        if r<k+1 or r>len(E)-1 or len(Y)<=r+1:continue
        ref=E[r+1] if r+1<len(E) else z
        incoming=engine.heading(E[r-1][0],E[r][0])
        turn=engine.later(incoming,engine.heading(Y[r][0],Y[r+1][0]),engine.heading(E[r][0],ref[0]),g['sign'])
        if not turn:continue
        tested+=1
        hidden=bool(engine.ray_hit(col,y,Y))
        # R begins after the agreeing D_a. A lower crossing cannot occur in
        # E's agreeing prefix, since 2i already checked its visible ell glue.
        R=Y[r+1:]; rg=engine.ell_glue(R,S.ell2)
        lower=rg is not None and rg['y']<g['y']
        if not hidden and not lower:
            return {'conclusion':'2ii','native_H_id':other,'departure_index':r,
                    'cutoff_visible':True,'R_lowest_ell':rg,'native_word':Y,'R':R}
    return {'checks':checks,'conclusion_2ii_turning_natives_tested':tested}


def check_e_construction(S,H,items,calls):
    """Regenerate each selected native E through maintained P1--P9.

    Stored GOOD_FIELDS never substitute for the direct conclusion checks.
    H completeness is required even for natives skipped by replay.
    """
    try:
        members=_members(H); actual=_items(items)
        if isinstance(H,dict) and H.get('complete') is not True:
            return _result('FAILS','complete native H unavailable for universal conclusion 2ii',evidence_kind='UNAVAILABLE')
        if len(actual)!=len(members) or sorted(x[0] for x in actual)!=list(range(len(members))):
            return _result('FAILS','E construction items do not enumerate all native H exactly',evidence_kind='VIOLATION')
        if isinstance(calls,list) and len({c['item_pos'] for c in calls})!=len(calls):
            return _result('FAILS','duplicate selected native calls',evidence_kind='VIOLATION')
        indexed={c['item_pos']:c for c in calls} if isinstance(calls,list) else calls
        records=[]; paths=[_word(m['path']) for m in members]
        for pos,(hid,A,g) in enumerate(actual):
            call=indexed.get(pos)
            if not call or not call.get('pair'):
                return _result('FAILS','selected native Lemma 5.10 call unavailable',item_pos=pos,evidence_kind='UNAVAILABLE')
            pair=call['pair']; stored=call.get('certificate',{})
            if not _same(S,A,paths[hid]):
                return _result('FAILS','E construction item differs from native H',item_pos=pos,evidence_kind='VIOLATION')
            i,j=pair['i'],pair['j']
            if not (type(i) is int and type(j) is int and 0<=i<j<len(A)-1):
                return _result('FAILS','selected pair indices are invalid',item_pos=pos,evidence_kind='VIOLATION')
            actual_delta=engine.sub(A[j][0],A[i][0])
            if tuple(pair['delta'])!=actual_delta:
                return _result('FAILS','selected pair delta differs from native positions',item_pos=pos,
                               declared_delta=pair['delta'],actual_delta=actual_delta,evidence_kind='VIOLATION')
            c=engine.lemma_510(S,paths,A,pair,g,box_periods=float('inf'))
            if c.get('leaf') not in ('P4','P8a','P9'):
                return _result('FAILS','selected construction does not supply conclusion 2',item_pos=pos,
                               leaf=c.get('leaf'),construction_reason=c.get('reason'),evidence_kind='UNAVAILABLE')
            if (stored.get('leaf')!=c['leaf'] or stored.get('k')!=c['k'] or
                    not _same(S,_word(stored.get('E',[])),c['E']) or
                    not _same(S,_word([stored['z']]) if 'z' in stored else [],[c['z']])):
                return _result('FAILS','installed E differs from original P1--P9 construction',item_pos=pos,evidence_kind='VIOLATION')
            direct=_direct_conclusion(S,members,hid,A,pair,g,c)
            if direct.get('conclusion'):
                return _result('FAILS','direct Lemma 5.10 conclusion violated',item_pos=pos,
                               native_H_id=hid,witness=direct,evidence_kind='VIOLATION')
            records.append({'item_pos':pos,'native_H_id':hid,'leaf':c['leaf'],**direct})
        return _result('HOLDS','every selected native E follows P1--P9 and directly satisfies conclusions 2i/2ii',
                       native_count=len(actual),records=records)
    except (ValueError,KeyError,TypeError,AssertionError,IndexError,RuntimeError) as exc:
        return _result('FAILS','E construction or direct conclusion check unavailable',error=str(exc),evidence_kind='UNAVAILABLE')
