"""SIM-E finite observations (310/312); no search or implicit history admission.

Engine words use ((x,y), type_id). Physical operations go through engine.System,
whose bond/receiver semantics are delegated to the shared core. Legacy identity
is preserved; plan descriptions with duplicate profiles are not admitted.
"""
from . import engine as X
from . import harness, history, ord2
from .provenance import recorded
from ..core import seed_audit, replay_literal, ReplayValidationError, validate_word
from ..results import digest
import hashlib
import json

REPLAY_KINDS = ('stage_F', 'rollback_301', 'bridge_302', 'other_aux')


def _word(word):
    return [(tuple(p), t) for p, t in word]


def _tiles(assembly):
    return [[list(p), t] for p, t in sorted(assembly.items())]


def _type_equal(S, t, u):
    try:
        port = getattr(S, 'port', None)
        if port is None:
            port = lambda tile, side: S.types[tile][side]
        return tuple(port(t, d) for d in 'NESW') == tuple(port(u, d) for d in 'NESW')
    except (KeyError, TypeError, AttributeError):
        return False



def _status(checks):
    if any(v is False for v in checks.values()):
        return 'NOT_ADMITTED'
    if any(v is None for v in checks.values()):
        return 'UNSUPPLIED'
    return 'ADMITTED'


@recorded
def inspect_rep_visibility(S,O,P,pair,common_ell,*,fixture_test=None):
    """Literal-index REP transfer diagnostic; no index realignment or stage claim.

    common_ell is the engine selected-edge geometry {col2,y,sign}.  The pair's
    i/j are interpreted independently at those exact indices in both words.
    Actual REP membership is exclusively X.rep_pairs, not the detail checklist.
    """
    O,P=_word(O),_word(P)
    result={'index_policy':'same literal i/j on each path; no realignment',
            'scope':'finite positioned full-tile/path diagnostic; no Case3 admission',
            'pair':pair,'common_ell':common_ell,'paths':{},'agreement':None,
            'first_hiding_edge':None,'lowest_hiding_edge':None,'lowest_hiding_edges_by_ray':{}}
    def equal(a,b):return a[0]==b[0] and _type_equal(S,a[1],b[1])
    def difference(a,b,start=0):
        for n in range(start,max(len(a),len(b))):
            if n>=len(a) or n>=len(b) or not equal(a[n],b[n]):return n
        return None
    first=difference(O,P);result['first_full_disagreement_index']=first
    if not isinstance(pair,dict):return dict(result,status='UNSUPPLIED',error='pair mapping missing')
    i,j=pair.get('i'),pair.get('j')
    if any(type(n) is not int or n<0 for n in (i,j)):
        return dict(result,status='UNSUPPLIED',error='i/j must be nonnegative integer literal indices')
    if (not isinstance(common_ell,dict) or not all(k in common_ell for k in ('col2','y','sign'))
        or any(type(common_ell[k]) is not int for k in ('col2','y','sign')) or common_ell['sign'] not in (-1,1)):
        return dict(result,status='UNSUPPLIED',error='common selected-edge geometry missing')
    for name,path in (('O',O),('P',P)):
        malformed=any(t not in getattr(S, 'aliases', S.types) for p,t in path)
        if malformed:
            result['paths'][name]={'status':'UNSUPPLIED','reason':'tile outside inventory','actual_REP':None};continue
        catalog,g=X.rep_pairs(S,path,S.m)
        shared=[n for n,c,y,d in X.hedges(path) if c==common_ell['col2'] and y==common_ell['y'] and
                (1 if d=='E' else -1)==common_ell['sign']]
        bound=bool(g and all(g[k]==common_ell[k] for k in ('col2','y','sign')) and g['index'] in shared)
        row={'status':'MEASURED','first_h_provenance':_first_h_membership(S,path),
             'actual_g':g,'common_geometric_edge_indices':shared,
             'actual_g_binds_common':bound,'actual_REP':any(q['i']==i and q['j']==j for q in catalog),
             'actual_REP_catalog_size':len(catalog),'edges':{},'chronology_i_lt_j':i<j}
        row['constants']={'m':S.m,'ell2':S.ell2,'horizontal_minimum':3*S.m,'vertical_maximum':3*S.m}
        eps=g['sign'] if g else None
        for label,n in (('i',i),('j',j)):
            available=n+1<len(path);edge={'literal_index':n,'available':available}
            if available:
                a,b=path[n:n+2];dx=b[0][0]-a[0][0];dy=b[0][1]-a[0][1]
                horizontal=dy==0 and abs(dx)==1;unit=abs(dx)+abs(dy)==1
                direction=X.heading(a[0],b[0]) if unit else None
                edge.update(sender=a,receiver=b,unit_step=unit,horizontal=horizontal,
                    direction=direction,sign=1 if horizontal and dx>0 else -1 if horizontal else None,
                    whole_path_visible=None,whole_path_ray_blockers=[],
                    direction_matches_selected_sign=False if not horizontal else None,
                    beyond_ell=None if eps is None else eps*(2*a[0][0]-S.ell2)>0)
                if unit:
                    side='NESW'.index(direction)
                    send=S.physical_system.types[S.physical_system.aliases[a[1]]].faces[side]
                    recv=S.physical_system.types[S.physical_system.aliases[b[1]]].faces[S.physical_system.opposite[side]]
                    strength=S.physical_system.bond_strength(S.physical_system.aliases[a[1]],S.physical_system.aliases[b[1]],side)
                    edge.update(sender_glue=None if send is None else {'label':send.label,'strength':send.strength},
                        receiver_glue=None if recv is None else {'label':recv.label,'strength':recv.strength},
                        bond_strength=strength,positive_bond=strength>0)
                if horizontal:
                    edge.update(whole_path_visible=X.visible(path,n),
                        whole_path_ray_blockers=X.ray_hit(a[0][0]+b[0][0],a[0][1],path),
                        direction_matches_selected_sign=None if eps is None else (dx>0)==(eps>0))
                edge['after_selected_ell']=None if g is None else n>g['index']
            row['edges'][label]=edge
        if i<len(path) and j<len(path):
            delta=(path[j][0][0]-path[i][0][0],path[j][0][1]-path[i][0][1])
            row.update(delta=delta,horizontal_bound=None if eps is None else eps*delta[0]>=3*S.m,
                       vertical_bound=abs(delta[1])<=3*S.m,
                       declared_delta_matches=None if 'delta' not in pair else
                           isinstance(pair['delta'],(list,tuple)) and tuple(pair['delta'])==delta)
        a=row['edges']['i'].get('sender_glue');b=row['edges']['j'].get('sender_glue')
        row['same_sender_label_and_strength']=None if a is None or b is None else a==b
        result['paths'][name]=row
    old,new=result['paths']['O'],result['paths']['P']
    go,gp=old.get('actual_g'),new.get('actual_g')
    result['common_edge_fulltile_endpoints_equal']=bool(go and gp and
        old.get('actual_g_binds_common') and new.get('actual_g_binds_common') and
        all(equal(a,b) for a,b in zip(O[go['index']:go['index']+2],P[gp['index']:gp['index']+2])))
    def local_fields(row):
        checks=[row.get('actual_g_binds_common'),row.get('chronology_i_lt_j'),
                row.get('horizontal_bound'),row.get('vertical_bound'),row.get('same_sender_label_and_strength')]
        for e in row.get('edges',{}).values():
            checks.extend(e.get(k) for k in ('available','unit_step','horizontal','positive_bond',
                          'direction_matches_selected_sign','beyond_ell','after_selected_ell'))
        return all(v is True for v in checks)
    result['old_valid_current_invalid']=old.get('actual_REP') is True and new.get('actual_REP') is False
    result['visibility_only_failure']=bool(result['old_valid_current_invalid'] and local_fields(old) and local_fields(new)
        and old.get('first_h_provenance',{}).get('status')=='MATCH'
        and new.get('first_h_provenance',{}).get('status')=='MATCH'
        and result['common_edge_fulltile_endpoints_equal'])
    if go and gp and old.get('actual_g_binds_common') and new.get('actual_g_binds_common'):
        aligned=go['index']==gp['index']
        start=go['index']
        result['agreement']={'status':'MEASURED' if aligned and j+1<min(len(O),len(P)) else 'UNSUPPLIED',
             'selected_edge_indices':{'O':go['index'],'P':gp['index']},'indices_equal':aligned,
             'literal_interval_inclusive':[start,j+1],
             'first_disagreement_since_ell':difference(O,P,start) if aligned else None,
             'agrees_through_j_plus_one':all(equal(O[n],P[n]) for n in range(start,j+2))
                  if aligned and start<=j+1<min(len(O),len(P)) else None}
    if old.get('actual_REP') is True and new.get('actual_REP') is False:
        hits=[]
        for which in ('i','j'):
            edge=new.get('edges',{}).get(which,{})
            for n in edge.get('whole_path_ray_blockers',[]):
                hits.append((n,which,edge))
        if hits:
            n,which,origin=min(hits,key=lambda x:(x[0],x[1]))
            since=(result.get('agreement') or {}).get('first_disagreement_since_ell')
            def relation(k):return 'NO_DISAGREEMENT' if k is None else 'BEFORE' if n<k else 'AT' if n==k else 'AFTER'
            result['first_hiding_edge']={'edge_index':n,'endpoints':P[n:n+2],
                'which_rays':sorted({r for k,r,e in hits if k==n}),
                'ray_origin_endpoints':[origin['sender'],origin['receiver']],
                'relation_to_first_full_disagreement':relation(first),
                'relation_to_first_since_ell_disagreement':relation(since)}
            def lowest_witness(hit):
                k,ray,origin=hit;a,b=P[k:k+2];height=a[0][1]
                directed=[];undirected=[];typed_directed=[];typed_undirected=[]
                for u in range(len(O)-1):
                    c,d=O[u:u+2]
                    if a[0]==c[0] and b[0]==d[0]:
                        directed.append(u);undirected.append(u)
                        if equal(a,c) and equal(b,d):typed_directed.append(u);typed_undirected.append(u)
                    elif a[0]==d[0] and b[0]==c[0]:
                        undirected.append(u)
                        if equal(a,d) and equal(b,c):typed_undirected.append(u)
                def where(index):return 'UNSUPPLIED' if index is None else 'BEFORE' if k<index else 'AT' if k==index else 'AFTER'
                return {'edge_index':k,'endpoints':[a,b],'height':height,
                    'which_rays':sorted({r for t,r,e in hits if t==k}),
                    'canonical_order':'minimum (height, edge_index); global ties broken by ray name',
                    'ray_origin_endpoints':[origin['sender'],origin['receiver']],
                    'whole_current_path_visible':X.visible(P,k),
                    'relation_to_first_full_disagreement':where(first),
                    'relation_to_first_since_ell_disagreement':where(since),
                    'relation_to_selected_ell':where(gp['index']) if gp else 'UNSUPPLIED',
                    'in_low_band':-S.m<=height<=2*S.m-1,'low_band':[-S.m,2*S.m-1],
                    'pre_tower_x':None,'pre_tower_status':'UNSUPPLIED; no frozen frame N inferred from zone callable',
                    'geometric_directed_edge_indices_on_O':directed,
                    'geometric_undirected_edge_indices_on_O':undirected,
                    'positioned_fulltype_directed_edge_indices_on_O':typed_directed,
                    'positioned_fulltype_undirected_edge_indices_on_O':typed_undirected,
                    'shared_geometric_edge':bool(undirected),
                    'shared_positioned_fulltype_edge':bool(typed_undirected),
                    'endpoint_membership_on_O':[{'position':p,'geometric_indices':[u for u,node in enumerate(O) if node[0]==p],
                        'fulltype_indices':[u for u,node in enumerate(O) if node[0]==p and _type_equal(S,t,node[1])]}
                         for p,t in (a,b)]}
            for ray in ('i','j'):
                candidates=[hit for hit in hits if hit[1]==ray]
                if candidates:
                    result['lowest_hiding_edges_by_ray'][ray]=lowest_witness(min(candidates,key=lambda h:(P[h[0]][0][1],h[0])))
            result['lowest_hiding_edge']=lowest_witness(min(hits,key=lambda h:(P[h[0]][0][1],h[0],h[1])))
    result['status']='MEASURED'
    return result


def frame_checks(desc):
    """Final-row frame, stable full seed, and cross support; no X_m identity."""
    d = harness.resolve(desc)
    rows = harness.full_row_identity(d)
    K, m = rows['distinct_full_rows'], d.get('m', 1)
    pv = harness.plan_values(K, m)
    S = harness.from_json(d)
    seed = S.seed
    seed_result = seed_audit(S.physical_system)
    z = d.get('true_zone', d['zone'])
    cross = {(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)}
    fields = {
        'full_rows_injective': rows['injective'],
        'seed_well_formed': bool(seed) and all(t in S.types for t in seed.values()),
        'seed_stable_tau1': seed_result['stable_temperature_one'],
        'seed_cross_ok': all((x // m, y // m) in cross for x, y in seed),
        'h_ok': d['h'] == pv['h'], 'ell2_ok': d['ell2'] == pv['ell2'],
        'actual_zone_matches_true_zone': z == d['zone'],
        'zone_ok': z.get('kind') == 'flippedL' and z.get('m') == m
                   and isinstance(z.get('N'), int) and z['N'] >= pv['N'],
    }
    return {'K_final': K, 'named_types': rows['named_types'], 'm': m, 'N': z.get('N'),
            'h': S.h, 'ell2': S.ell2, 'checks': fields,
            'holds': all(fields.values()), 'duplicate_profiles': rows['duplicate_profiles'],
            'seed_contract': 'full stable seed with support in five-block cross'}


def common_positions(P, O, start_p=0, start_o=0, alpha=None, owners=None, *, system=None):
    """Every common position, in current-path order; no aligned-index shortcut."""
    P, O = _word(P), _word(O)
    old = {p: (b, t) for b, (p, t) in enumerate(O) if b >= start_o}
    if len({p for p, _ in P}) != len(P) or len({p for p, _ in O}) != len(O):
        raise ValueError('common_positions requires position-simple original words')
    alpha, owners = alpha or {}, owners or {}
    out = []
    for a in range(start_p, len(P)):
        pos, t = P[a]
        if pos in old:
            b, u = old[pos]
            same = _type_equal(system,t,u) if system is not None else t == u
            out.append({'a': a, 'b': b, 'position': list(pos), 'current_type': t,
                        'old_type': u, 'agreement': same, 'legacy_id_agreement':t == u,
                        'alpha_type': alpha.get(pos), 'owner_provenance': owners.get(pos),
                        'alpha_has_old_type': pos in alpha and (_type_equal(system,alpha[pos],u) if system is not None else alpha[pos] == u)})
    return out


def _counts(table):
    conflicts = [v for v in table if not v['agreement']]
    return {'common': len(table), 'agreement': len(table)-len(conflicts),
            'conflict': len(conflicts), 'compatible': not conflicts}


def _bounds(word):
    if not word:
        return None
    return [min(p[0] for p, _ in word), max(p[0] for p, _ in word),
            min(p[1] for p, _ in word), max(p[1] for p, _ in word)]


def _incoming(S, word, index):
    if index == 0:
        return {'status': 'UNSUPPLIED', 'reason': 'seed-parent identity required'}
    a, b = word[index-1], word[index]
    d = X.heading(a[0], b[0])
    label = S.port(a[1], d)
    return {'status': 'SUPPLIED', 'direction': d, 'label': label,
            'positive': S.bonds(a, b),
            'receiver_types': list(S.index.get((X.OPP[d], label), ())) if label is not None else []}


def compare_originals(S, P, O, E, F, p, f, cutoff, alpha, owners=None, *, provenance=None):
    """310 literal and reduced predicates, plus independently measured signatures."""
    P, O, E, F = map(_word, (P, O, E, F))
    if not (0 <= p < len(P) and 0 <= f < len(O) and 0 <= cutoff < len(O)):
        raise ValueError('original/cutoff indices out of range')
    printed = common_positions(P, O, p, f, alpha, owners, system=S)
    post = common_positions(P, O, p, cutoff+1, alpha, owners, system=S)
    full_post = common_positions(P, O, 0, cutoff+1, alpha, owners, system=S)
    prefix = [v for v in printed if v['b'] <= cutoff]
    pc, tc = _counts(printed), _counts(post)
    conflicts = [v for v in post if not v['agreement']]
    align = 0
    def same(a, b):
        return a[0] == b[0] and _type_equal(S, a[1], b[1])
    while p+align < len(P) and f+align < len(F) and same(P[p+align], F[f+align]):
        align += 1
    mismatch = p+align < len(P) and f+align < len(F)
    u = next((i for i in range(min(len(O), len(E))) if not same(O[i], E[i])), None)
    bp, bo = _bounds(P[p:]), _bounds(O[cutoff+1:])
    gaps = None if bp is None or bo is None else [bp[0]-bo[1], bo[0]-bp[1], bp[2]-bo[3], bo[2]-bp[3]]
    incoming = []
    for v in post:
        cur, old = _incoming(S, P, v['a']), _incoming(S, O, v['b'])
        same_entry = (cur['status'] == old['status'] == 'SUPPLIED' and cur['positive'] and old['positive']
                and cur['direction'] == old['direction'] and cur['label'] == old['label'])
        incoming.append({'a': v['a'], 'b': v['b'], 'current': cur, 'old': old,
                         'same_entry_unique': bool(same_entry and len(cur['receiver_types']) == 1)})
    shadow_ok = (cutoff < len(F) and all(same(a,b) for a,b in zip(F[:cutoff+1],O[:cutoff+1]))
                 and all(pos in alpha and _type_equal(S,alpha[pos],t) for pos,t in F))
    q, g = (p+align, f+align) if mismatch else (None, None)
    def cmp(a, b):
        return None if a is None or b is None else (a > b)-(a < b)
    return {
        'p': p, 'f': f, 'cutoff_c': cutoff, 'retained_last_rF': len(F)-1,
        'printed_common_positions': printed, 'postcut_common_positions': post,
        'whole_P_postcut_common_positions': full_post,
        'printed_counts': pc, 'postcut_counts': tc,
        'whole_P_postcut_counts': _counts(full_post),
        'provenance': dict(provenance or {'status': 'UNSUPPLIED'}),
        'full_rows_NESW': {t: [S.port(t,d) for d in 'NESW']
                           for t in sorted({t for word in (P, O, E, F) for _, t in word})},
        'gb_printed': pc['compatible'], 'gb_postcut': tc['compatible'],
        'prefix_shadow_conflict_count': _counts(prefix)['conflict'],
        'prefix_shadow_verified': shadow_ok,
        'reduction_matches': pc['compatible'] == tc['compatible'],
        'first_conflict': dict(conflicts[0], delta_cut=conflicts[0]['b']-cutoff) if conflicts else None,
        'b_min': min(v['b'] for v in conflicts) if conflicts else None,
        'source_comparison': {'aligned_common_prefix_length': align, 'q': q, 'g': g,
                              'aligned_end_reached': not mismatch, 'old_reference_divergence_u': u,
                              'current_exhausted': p+align == len(P),
                              'retained_exhausted': f+align == len(F),
                              'original_exhausted_at_reference_end': len(O) <= len(E) and u is None,
                              'reference_exhausted_at_original_end': len(E) <= len(O) and u is None,
                              'source_branch': ('ALIGNED_EXHAUSTION' if not mismatch else
                                                'BEFORE_RETAINED_STOP' if g < len(F) else
                                                'AT_RETAINED_STOP' if g == len(F) else 'AFTER_RETAINED_STOP'),
                              'retained_stop_s': len(F),
                              'compare_g_s': cmp(g, len(F)), 'compare_g_u': cmp(g, u),
                              'compare_u_s': cmp(u, len(F)),
                              'index_convention': 'g,u,s are older reference indices; q is current index',
                              'reintersection_count': sum(v['a'] >= p+align for v in printed)},
        'signatures': {
            'D0_prefix_shadow': shadow_ok and _counts(prefix)['conflict'] == 0,
            'D1_postcut_disjoint': not post,
            'D2_common_old_shadow': all(v['alpha_has_old_type'] for v in post),
            'D3_bounds': {'current': bp, 'old': bo, 'signed_gaps': gaps,
                          'separated': any(v >= 1 for v in gaps) if gaps is not None else None},
            'D4_barrier': {'status': 'UNSUPPLIED'},
            'D5_entries': incoming,
            'D5_same_entry_unique': all(v['same_entry_unique'] for v in incoming),
            'D6_exact_original_suffix': len(P)-p == len(O)-f and all(same(a,b) for a,b in zip(P[p:],O[f:])),
        },
    }


def _compatible(S, alpha, word):
    return all(p not in alpha or _type_equal(S, alpha[p], t) for p, t in word)


def _first_h_membership(S, word):
    """Check this one supplied MW17 path, not completeness of the H domain."""
    if not word or word[-1][0][1] != S.h or any(p[1] == S.h for p, _ in word[:-1]):
        return {'status':'UNSUPPLIED', 'reason':'not a supplied first-h word'}
    if len({p for p, _ in word}) != len(word) or any(p in S.seed for p, _ in word):
        return {'status':'UNSUPPLIED', 'reason':'not a simple seed-avoiding word'}
    try:
        parents = [[list(p), t] for p, t in S.seed.items() if S.bonds((p,t),word[0])]
        positive = bool(parents) and all(S.bonds(a,b) for a,b in zip(word,word[1:]))
    except (KeyError, ValueError):
        positive = False;parents=[]
    return {'status':'MATCH' if positive else 'UNSUPPLIED', 'seed_parents':parents,
            'scope':'this positive simple full-seed first-h word only'}


def _coverage_match(coverage, key):
    evidence = coverage.get(key)
    return (isinstance(evidence, dict) and evidence.get('status') == 'MATCH'
            and bool(evidence.get('artifact') or evidence.get('source_identity'))
            and evidence.get('complete') is True)


def _call_binding(ctx, pos, pi, cert, stage, origin=None):
    """Bind the certificate to this original and pair, without asserting completeness."""
    pairs = ctx.get('pairs', [])
    pair = pairs[pos][pi] if isinstance(pi, int) and 0 <= pos < len(pairs) and 0 <= pi < len(pairs[pos]) else None
    bound = bool(isinstance(pair, dict) and isinstance(cert, dict) and
                 all(cert.get(k) == pair.get(k) for k in ('i', 'j')) and
                 tuple(cert.get('delta', ())) == tuple(pair.get('delta', ())))
    return {'system_id': ctx['S'].name, 'original_id': ctx['items'][pos][0],
            'item_pos': pos, 'stage_id': stage, 'call_id': [pos, pi],
            'pair_index': pi, 'pair': pair, 'selected_pair_bound': bound,
            'certificate_good': bool(isinstance(cert, dict) and ord2.good(cert)),
            'certificate_sha256': digest(cert),
            'original_word_sha256': digest(ctx['items'][pos][1]),
            'certificate_source': origin or {'status':'UNSUPPLIED','kind':'unbound certificate'},
            'original_call_recomputed': bool(origin and origin.get('status')=='MATCH'
                                             and origin.get('kind')=='RECOMPUTED_ORIGINAL_CALL'),
            'coverage_status': 'SUPPLIED_SELECTED_CALL' if bound else 'UNSUPPLIED',
            'all_calls_complete': False}


def _selected_calls(ctx, assignment, coverage, *, catalog_pair_cap=10000, pair_comparison_cap=200000,
                    selected_call_bounds=None):
    """Recompute on a private original-context cache; never authenticate supplied cache.

    Fixed finite guards bound catalog construction. A missing context remains a
    supplied diagnostic; a malformed or over-budget real context fails closed.
    No call uses the live accumulated assembly as a replacement seed.
    """
    if type(catalog_pair_cap) is not int or not 1<=catalog_pair_cap<=1000000:
        raise ValueError('catalog_pair_cap must be in [1,1000000]')
    if type(pair_comparison_cap) is not int or not 1<=pair_comparison_cap<=2000000:
        raise ValueError('pair_comparison_cap must be in [1,2000000]')
    S, items = ctx['S'], ctx.get('items', [])
    if selected_call_bounds is not None:
        if (not isinstance(selected_call_bounds, (list, tuple)) or len(selected_call_bounds) != len(items)
                or any(type(bound) is not int or not 1 <= bound <= 60000 for bound in selected_call_bounds)):
            raise ValueError('selected_call_bounds must contain one integer in [1,60000] per original item')
    private = None
    reason = 'original Hpaths/pairs/items context missing'
    real = 'Hpaths' in ctx and 'pairs' in ctx
    if real:
        try:
            paths = [_word(w) for w in ctx['Hpaths']]
            if len(paths) != len(items) or len(ctx['pairs']) != len(items):
                raise ValueError('original H/pair domain sizes disagree')
            if sorted(item[0] for item in items) != list(range(len(paths))):
                raise ValueError('items must index every original H path exactly once')
            if ctx.get('m',S.m) != S.m:
                raise ValueError('context REP scale differs from original system')
            if sum(map(len,paths)) > 100000:
                raise ValueError('original H vertex budget 100000 exceeded')
            actual_order=X.order_H(S,[{'path':P} for P in paths])
            if [(hid,_word(P),g) for hid,P,g in items] != actual_order:
                raise ValueError('supplied items differ from actual original ORD2 order_H')
            catalogs=[]
            for pos,(hid,P,g) in enumerate(items):
                P=_word(P)
                if not isinstance(hid,int) or not 0 <= hid < len(paths) or paths[hid] != P:
                    raise ValueError('item is not its indexed original H path')
                if len(P)>20000 or len(P)*(len(P)-1)//2>pair_comparison_cap:
                    raise ValueError('REP catalog comparison budget exceeded')
                from .producer import _validate_original
                _validate_original(S,P)
                pairs,fresh_g=X.rep_pairs(S,P,ctx.get('m',S.m))
                if len(pairs)>catalog_pair_cap:
                    raise ValueError('REP catalog size budget exceeded: '+str(catalog_pair_cap))
                def normalized(pair):
                    return (pair['i'],pair['j'],tuple(pair['delta']),pair.get('label'))
                if (g != fresh_g or [normalized(p) for p in ctx['pairs'][pos]] !=
                        [normalized(p) for p in pairs]):
                    raise ValueError('supplied REP catalog or original visible edge differs from fresh catalog')
                catalogs.append(pairs)
            private=dict(ctx,cache={},pairs=catalogs,Hpaths=paths)
        except (AssertionError,IndexError,KeyError,TypeError,RuntimeError,ValueError) as err:
            reason=type(err).__name__+': '+str(err)
    calls=[]
    for pos,pi in enumerate(assignment):
        try:
            origin={'status':'UNSUPPLIED','kind':'SUPPLIED_CACHE','reason':reason}
            if real and private is None:
                calls.append((None,reason,dict(origin,status='UNKNOWN')))
                continue
            source=private if private is not None else ctx
            if private is not None and (not isinstance(pi,int) or not 0 <= pi < len(private['pairs'][pos])):
                raise ValueError('selected pair index outside fresh original catalog')
            # Cache-only synthetic fixtures are diagnostics, not original-call evidence.
            if private is not None and selected_call_bounds is not None:
                _, original, g = items[pos]
                bound = selected_call_bounds[pos]
                c = X.lemma_510(S, private['Hpaths'], _word(original), private['pairs'][pos][pi], g,
                               box_periods=bound)
                private['cache'][pos, pi] = c
            else:
                c=history._cert(source,pos,pi) if pi is not None else None
            if private is not None:
                origin={'status':'MATCH','kind':'RECOMPUTED_ORIGINAL_CALL',
                        'method':'history._cert with private empty cache and fresh X.rep_pairs',
                        'system_id':S.name,'original_id':items[pos][0], 'pair_index':pi,
                        'REP_scale_m':S.m,
                        'full_seed':_tiles(S.seed), 'catalog_pairs':len(private['pairs'][pos]),
                        'Hpaths_order_sha256':hashlib.sha256(json.dumps(paths,separators=(',',':')).encode()).hexdigest(),
                        'Hpaths_order_scope':'exact supplied ctx.Hpaths order; not relabeled as census order',
                        'original_H_index':items[pos][0],
                        'H_domain_coverage':coverage.get('H',{'status':'UNSUPPLIED'}),
                        'caps':{'H_vertices':100000,'pair_comparisons_per_path':pair_comparison_cap,'catalog_pairs':catalog_pair_cap}}
                if selected_call_bounds is not None:
                    origin['method'] = 'X.lemma_510 with private original domain, fresh REP catalog and explicit bound'
                    origin['selected_call_bound'] = origin['box_periods'] = bound
                    origin['caps']['box_periods'] = bound
            calls.append((c,None,origin))
        except (AssertionError,IndexError,KeyError,TypeError,RuntimeError,ValueError) as err:
            calls.append((None,type(err).__name__+': '+str(err),{'status':'ERROR'}))
    return calls


def _owner_roles(S, pos, owner, alpha, P, born, context, current):
    """Overlapping typed memberships; no birth history inferred from adjacency."""
    context = context or {}
    prefix = 0
    while prefix < len(P) and P[prefix][0] in current and _type_equal(S, current[P[prefix][0]], P[prefix][1]):
        prefix += 1
    roles = []
    if pos in S.seed and _type_equal(S, S.seed[pos], owner):
        roles.append('seed')
    if pos in alpha:
        roles.append('base')
    live = [i for i, (p, t) in enumerate(P) if p == pos and _type_equal(S, t, owner)]
    if any(i < prefix for i in live):
        roles.append('current_P_prefix')
    memberships = []
    for record in context.get('records', ()):
        for i, (p, t) in enumerate(record['F']):
            if p == pos and _type_equal(S, t, owner):
                roles.append('donor_F')
                memberships.append({'record_id': record.get('record_id'), 'stage': record.get('stage'),
                                    'reference_index': i, 'item_pos': record.get('item_pos')})
    birth = born.get(pos)
    if birth and birth.get('kind') != 'seed':
        roles.append('earlier_replay_copy' if birth.get('copy_round', 0) else 'earlier_replay')
    return {'roles': sorted(set(roles)), 'current_P_indices': live,
            'current_P_prefix_length': prefix, 'retained_memberships': memberships,
            'birth_provenance': birth,
            'birth_location': 'BASE_RETAINED' if pos in alpha else 'SCAN_BORN',
            'birth_provenance_status': 'KNOWN' if birth else 'UNSUPPLIED',
            'retained_membership_status': 'KNOWN' if 'records' in context else 'UNSUPPLIED'}


def _scan(S, alpha, word, P, owners, kind, *, owner_context=None, allow_invalid_stop=False):
    if kind not in REPLAY_KINDS:
        raise ValueError('explicit replay kind required')
    word, P = _word(word), _word(P)
    physical = replay_literal(S.physical_system, word, initial=alpha)
    if (not allow_invalid_stop and physical['stop'] is not None
            and physical['stop']['action'] == 'NO_LEGAL_ATTACHMENT'):
        raise ReplayValidationError(physical)
    beta, born = physical['assembly'], dict(owners or {})
    for pos, t in S.seed.items():
        if pos in alpha and _type_equal(S, alpha[pos], t):
            born.setdefault(pos, {'kind':'seed', 'position':list(pos)})
    pm, F, events = dict(P), physical['retained_word'], []
    first_conflict = first_h = first_outside = stop = None
    for raw in physical['events']:
        i, pos, t, action = raw['index'], raw['position'], raw['requested_type'], raw['action']
        if action == 'NO_LEGAL_ATTACHMENT':
            stop = dict(raw, reason='NO_LEGAL_ATTACHMENT')
            break
        if action == 'WRONG_OWNER':
            owner = raw['owner_type']
            stop = {'index': i, 'position': list(pos), 'requested_type': t, 'owner_type': owner,
                    'owner_provenance': born.get(pos), 'owner_in_initial_alpha': pos in alpha,
                    'owner_vs_request': not _type_equal(S, owner, t),
                    'owner_vs_live_P': pos in pm and not _type_equal(S, owner, pm[pos]),
                    'owner_agrees_live_P': pos in pm and _type_equal(S, owner, pm[pos]),
                    'owner_off_live_P': pos not in pm, 'reason': 'WRONG_OWNER'}
            stop['owner_full_row'] = [S.port(owner,d) for d in 'NESW']
            stop['requested_full_row'] = [S.port(t,d) for d in 'NESW']
            stop['live_P_full_row'] = [S.port(pm[pos],d) for d in 'NESW'] if pos in pm else None
            stop['owner_membership'] = _owner_roles(S, pos, owner, alpha, P, born, owner_context, beta)
            break
        if action == 'GROW':
            born[pos] = {'kind': kind, 'reference_index': i, 'birth_index': i,
                         'source_mapping_status':'UNSUPPLIED'}
            cert = (owner_context or {}).get('cert')
            if cert and i <= cert['j'] and i < len(P) and P[i][0] == pos and _type_equal(S,P[i][1],t):
                born[pos].update(source_index=i, copy_round=0, source_mapping_status='KNOWN')
            elif cert and cert['j'] > cert['i']:
                period = cert['j']-cert['i']
                src=cert['i']+1+(i-cert['j']-1)%period
                rnd=1+(i-cert['j']-1)//period
                delta=cert.get('delta')
                if (src < len(P) and delta and
                        pos == (P[src][0][0]+rnd*delta[0],P[src][0][1]+rnd*delta[1])
                        and _type_equal(S,P[src][1],t)):
                    born[pos].update(source_index=src, copy_round=rnd, source_mapping_status='KNOWN',
                                     source_mapping_method='literal_native_period_coordinate_check')
            if first_conflict is None and pos in pm and not _type_equal(S, pm[pos], t):
                first_conflict = {'index': i, 'position': list(pos), 'placed_type': t,
                                  'current_type': pm[pos]}
        event = {'index': i, 'position': list(pos), 'type': t, 'action': action}
        if action == 'GROW':
            event['positive_parents'] = [[list(support['neighbor']), support['type']]
                                         for support in raw['validation']['supports']]
            event['transition_validation'] = raw['validation']
        events.append(event)
        if first_h is None and pos[1] == S.h:
            first_h = dict(event)
        if first_outside is None and not S.inbox(pos):
            first_outside = dict(event)
    if stop is None and physical['stop'] is not None:
        stop=dict(physical['stop'],reason='NO_LEGAL_ATTACHMENT')
    result = {'replay_kind': kind, 'retained_by_default': kind == 'stage_F',
              'trace': events, 'retained_word': [[list(p), t] for p, t in F],
              'strict': len(F) < len(word), 'new_placements': sum(v['action'] == 'GROW' for v in events),
              'stop': stop, 'first_new_P_conflict': first_conflict,
              'first_h': first_h, 'first_outside': first_outside,
              'nowhere_h': all(p[1] != S.h for p in beta),
              'current_compatible_after': _compatible(S, beta, P),
              'legal_prefix': not (stop and stop['reason'] == 'NO_LEGAL_ATTACHMENT'),
              'initial_validation': physical['initial_validation'],
              'input_assembly_producibility': 'CALLER_SCOPE'}
    return result, beta, born, F


@recorded
def inspect_replay(S, alpha, word, P, *, kind, owners=None, owner_context=None, fixture_test=None):
    """Diagnostic replay only; never mutates or adopts alpha, including auxiliaries."""
    result, _, _, _ = _scan(S, alpha, word, P, owners, kind, owner_context=owner_context)
    return result


@recorded
def inspect_producers(S, alpha, P, candidates, *, admission_validator=None,
                      scfpe_validator=None, family_complete=False, family_coverage=None,
                      provenance=None, stage_context=None, fixture_test=None):
    """Replay a declared finite proposal family; verify admission via explicit adapter.

    Each candidate has id, word, replay_kind, and base='alpha' or 'seed'. Literal
    source expressions are passed to scfpe_validator; raw escape is never enough.
    No candidate is installed into the caller's alpha.
    """
    rows=[]
    admitted=0
    scfpe=[0,0,0]
    unresolved=False
    from . import producer
    for candidate in candidates:
        kind=candidate.get('replay_kind','other_aux')
        if kind == 'stage_F':
            raise ValueError('mandatory stage_F is not an auxiliary producer candidate')
        base_kind=candidate.get('base','alpha')
        if base_kind not in ('alpha','seed'):
            raise ValueError('producer base must be alpha or seed')
        base=alpha if base_kind=='alpha' else dict(S.seed)
        try:
            row,beta,_,_=_scan(S,base,candidate['word'],P,None,kind)
        except (ValueError, KeyError, TypeError) as err:
            rows.append({'candidate_id': candidate.get('id'), 'status': 'ERROR',
                         'error': type(err).__name__+': '+str(err), 'admission': {'status':'UNSUPPLIED'}})
            unresolved=True
            continue
        row.update(candidate_id=candidate['id'],production_base=base_kind)
        row['source_binding'] = candidate.get('source_binding', {'status':'UNSUPPLIED'})
        hit=row['first_new_P_conflict']
        below_prefix=hit is not None and (row['first_h'] is None or row['first_h']['index']>hit['index'])
        physical_block=base_kind=='alpha' and below_prefix and all(p[1]!=S.h for p in alpha)
        row['physical_P_blocking_prefix']=physical_block
        admission=producer.assess_stage_admission(S,alpha,P,candidate,row,**(stage_context or {}))
        # Caller callbacks remain diagnostics, never stage-admission certificates.
        if admission_validator is not None:
            row['caller_admission_diagnostic']=admission_validator(candidate,row)
        row['admission']=admission
        if physical_block:
            admitted+=admission['status']=='VERIFIED'
            unresolved |= admission['status'] in ('UNKNOWN','UNSUPPLIED')
        expr=producer.assess_scfpe_expression(S,candidate,row)
        if scfpe_validator is not None:
            row['caller_scfpe_diagnostic']=scfpe_validator(candidate,row)
        if expr['status']=='VERIFIED':
            number=expr.get('output')
            if number not in (1,2,3) or (number==3 and row['first_outside'] is None):
                raise ValueError('invalid registered SCFPE expression evidence')
            scfpe[number-1]+=1
        row['scfpe']=expr
        unresolved |= expr['status'] in ('UNKNOWN','UNSUPPLIED')
        rows.append(row)
    return {'candidates':rows,'family_complete':bool(family_complete),
                          'family_coverage':family_coverage or {'status':'UNSUPPLIED'},
                          'provenance':provenance or {'status':'UNSUPPLIED'},
                          'p_relevant_blocker_count':admitted,'scfpe_counts':scfpe,
                          'absence_status':'NONE_IN_TESTED_FAMILY' if family_complete and not unresolved and not admitted and not any(scfpe) else 'UNKNOWN',
                          'universal_producer_absence':'UNSUPPLIED',
                          'caller_alpha_unchanged':True}


def hybrid_owner_record(S, *, stage, item_pos, old_record_id, old_call_id, P, E, F, kappa, z, g, stop,
                        alpha, scope=None):
    """322 sec. 13 record for one Case 3 strict stop on an older retained tile.

    P current original, E/F older reference and retained prefix, kappa older cutoff,
    z older excluded successor, g common visible ell-glue, alpha the stage assembly.
    Fixed order: identity, stop, clearance, candidate branch, kernel branch, scope.
    All indices are zero-based nonseed word indices.  A field that cannot be
    computed is None, never guessed.
    """
    P, E, F = (S.canonical_word(_word(W)) for W in (P,E,F))
    alpha = {tuple(p):S.aliases.get(t,t) for p,t in dict(alpha).items()}
    eps = g['sign']
    out = {'identity': {'stage': stage, 'item_pos': item_pos, 'old_record_id': old_record_id,
                        'old_call_id': old_call_id}}
    pos = tuple(stop['position']) if stop and stop.get('position') is not None else None
    a = next((u for u, (q, t) in enumerate(P) if q == pos), None)
    r = next((u for u, (q, t) in enumerate(E) if q == pos and _type_equal(S, t, stop['owner_type'])), None)
    owner_class = ('OFF_P' if a is None else 'AGREES_WITH_P' if _type_equal(S, P[a][1], stop['owner_type'])
                   else 'DISAGREES_WITH_P_IMPOSSIBLE_AT_LIVE_STAGE')
    out['stop'] = {'request_index': stop.get('index') if stop else None,
                   'requested_tile': stop.get('requested_type') if stop else None,
                   'owner_position': list(pos) if pos else None,
                   'owner_type': stop.get('owner_type') if stop else None,
                   'a_P_index': a, 'r_old_reference_index': r,
                   'owner_equals_P_at_a': None if a is None else owner_class == 'AGREES_WITH_P',
                   'owner_class': owner_class, 'kappa': kappa,
                   'r_minus_kappa': None if r is None else r - kappa}
    if a is None or r is None or owner_class != 'AGREES_WITH_P':
        out['clearance'] = out['candidate_branch'] = out['kernel_branch'] = None
        out['status'] = 'NO_AGREEING_OWNER_CONTACT'
        out['scope'] = scope
        return out
    Epos = {q: u for u, (q, t) in enumerate(E[:r + 1])}
    later_hits = [{'P_index': u, 'E_index': Epos[q]} for u, (q, t) in enumerate(P) if u > a and q in Epos]
    Fpos = {q: u for u, (q, t) in enumerate(F)}
    contacts = [(u, Fpos[q]) for u, (q, t) in enumerate(P) if q in Fpos and Fpos[q] <= r]
    a_star, r_star = max(contacts) if contacts else (None, None)
    def hybrid(aa, rr):
        return E[:rr + 1] + P[aa + 1:]
    def simple(w):
        return len({q for q, t in w}) == len(w)
    W = hybrid(a, r)
    Wl = hybrid(a_star, r_star) if a_star is not None else None
    out['clearance'] = {'later_intersections_P_after_a_with_E_to_r': later_hits,
                        'global_last_contact': {'a_star': a_star, 'r_star': r_star},
                        'r_star_minus_kappa': None if r_star is None else r_star - kappa,
                        'literal_W_simple': simple(W),
                        'last_contact_W_simple': None if Wl is None else simple(Wl)}
    def branch(W, rr, aa):
        succ = E[rr + 1] if rr + 1 < len(E) else z
        hin = X.heading(E[rr - 1][0], E[rr][0])
        href = X.heading(E[rr][0], succ[0])
        hP = X.heading(P[aa][0], P[aa + 1][0])
        later = X.later(hin, hP, href, eps)
        ck = (E[kappa][0][0] + E[kappa + 1][0][0], E[kappa][0][1])
        crossings = X.ray_hit(ck[0], ck[1], W)
        agree = next((u for u in range(min(len(W), len(E))) if W[u] != E[u]), min(len(W), len(E))) - 1
        glue = X.ell_glue(W, S.ell2)
        seam = S.bonds(W[rr], W[rr + 1])
        sf = {q for q, t in W}
        ok = {'simple': simple(W), 'seam_positive': seam, 'first_height': (W[-1][0][1] == S.h and
              all(q[1] != S.h for q, t in W[:-1])),
              'in_Z': all(S.inbox(q) for q, t in W), 'agreement_through': agree,
              'agrees_through_kappa_plus_1': agree >= kappa + 1,
              'strict_epsilon_later': later,
              'cutoff_ray_crossing_count': len(crossings),
              'lowest_ell_match': glue is not None and (glue['y'], glue['sign'], glue['index']) == (g['y'], g['sign'], g['index'])}
        cand = bool(X.candidate_family(S, [W], E, z, kappa, g, eps)[0])
        return succ, hin, href, hP, ok, cand
    key_W, key_r, key_a = (Wl, r_star, a_star) if not simple(W) and Wl is not None else (W, r, a)
    succ, hin, href, hP, ok, cand = branch(key_W, key_r, key_a)
    out['candidate_branch'] = {'word': 'literal_W' if key_W is W else 'last_contact_W',
        'old_successor': {'tile': [list(succ[0]), succ[1]], 'is_excluded_proposal_z': key_r + 1 >= len(E)},
        'incoming': hin, 'reference_outgoing': href, 'P_outgoing': hP, **ok,
        'W_first_h': ok['first_height'], 'W_in_Z': ok['in_Z'], 'candidate_of_old_call_family': cand,
        'scfpe1_local': bool(cand and ok['simple'] and ok['seam_positive'] and ok['first_height'] and ok['in_Z']
                             and ok['agrees_through_kappa_plus_1'] and ok['strict_epsilon_later']
                             and ok['cutoff_ray_crossing_count'] == 0 and ok['lowest_ell_match'] and key_r >= kappa + 1)}
    # KERNEL branch: R = E[0..r*] ++ [P[a*+1]] with a* the global last contact.
    if a_star is None or a_star + 1 >= len(P):
        out['kernel_branch'] = None
    else:
        R = E[:r_star + 1] + [P[a_star + 1]]
        t = a_star + 1
        in_alpha = [u for u, (q, tt) in enumerate(P) if q in alpha]
        e = max(in_alpha) if in_alpha else None
        dom = set(alpha) | {q for q, tt in P[:t + 1]}
        d0 = next((u for u in range(min(len(R), len(P))) if R[u] != P[u]), None)
        if d0 is None:
            src, early = 'NO_DIFFERENCE_WITHIN_COMMON_LENGTH', None
        else:
            src = 'POSITION_TURN' if R[d0][0] != P[d0][0] else 'TYPE_RANK'
            early = d0 < min(len(R), len(P)) - 1 or src == 'POSITION_TURN'
        rp = None
        if d0 is not None and d0 >= 2:
            rp = X.right_priority(S, R, P, eps)
        glueR = X.ell_glue(R, S.ell2)
        seed_growth = False
        if R and simple(R) and all(q not in S.seed and q[1] != S.h for q, tt in R):
            try:
                parent = next((node for node in S.seed.items() if S.bonds(node, R[0])), None)
                if parent is not None:
                    seed_growth = validate_word(S.physical_system, parent, R)['status'] == 'MATCH'
            except (ValueError, KeyError, TypeError):
                seed_growth = False
        kc = {'seed_anchored_positive_simple_nowhere_h': seed_growth,
              'alpha_compatible': _compatible(S, alpha, R) if True else None,
              'support_subset': all(q in dom for q, tt in R),
              'endpoint_is_P_t': R[-1] == P[t], 'e_le_t_lt_last': e is not None and e <= t < len(P) - 1,
              'carries_lowest_ell_edge': glueR is not None and (glueR['y'], glueR['sign']) == (g['y'], g['sign']),
              'R_strictly_precedes_P': None if rp is None else rp < 0}
        out['kernel_branch'] = {'global_last_alpha_contact_e': e, 'endpoint_t': t,
            'endpoint_range_ok': kc['e_le_t_lt_last'], 'alpha_compatible': kc['alpha_compatible'],
            'support_subset': kc['support_subset'], 'first_ORD2_difference': d0, 'decision_source': src,
            'ORD2_R_precedes_P': kc['R_strictly_precedes_P'], 'JJ_witness_count': None,
            'JJ_witness_status': 'UNSUPPLIED', 'conditions_K1_K7': kc,
            'scfpe2_local': bool(all(v is True for v in kc.values()) and src == 'POSITION_TURN')}
    out['status'] = 'COMPUTED'
    out['scope'] = scope
    return out


@recorded
def observe_history(ctx, assignment, *, order=None, order_kind='ORD2', coverage=None,
                    fixture_test=None, schedule_positions=None,catalog_pair_cap=10000,pair_comparison_cap=200000,hybrid_scope=None,
                    selected_call_bounds=None):
    """Replay actual raw-call choices. ORD2 stops at its first unresolved stage.

    SS orders must come from the selector; this low-level function labels their
    supplied order, and does not certify its selection theorem. No auxiliary
    material is installed. Every scheduled stage_F is retained before stopping.
    """
    S, items = ctx['S'], ctx.get('items', [])
    if len(assignment) != len(items):
        raise ValueError('complete explicit choice vector required; no pair-zero padding')
    scheduled=list(range(len(items))) if schedule_positions is None else list(schedule_positions)
    if len(set(scheduled))!=len(scheduled) or any(type(p) is not int or not 0<=p<len(items) for p in scheduled):
        raise ValueError('invalid explicit schedule subset')
    order = sorted(scheduled) if order is None else list(order)
    if sorted(order) != sorted(scheduled):
        raise ValueError('order must contain every scheduled member exactly once')
    if order_kind == 'ORD2' and order != sorted(scheduled):
        raise ValueError('ORD2 order cannot be overwritten by a target recipe')
    if order_kind not in ('ORD2', 'SS_ORDER'):
        raise ValueError('unknown schedule kind')
    coverage = dict(coverage or {})
    physical_injective = len({tuple(S.types[t][d] for d in 'NESW') for t in S.types}) == len(S.types)
    alpha = dict(S.seed)
    owners = {p: {'kind': 'seed', 'position': list(p)} for p in alpha}
    recs, stages, observations = [], [], []
    calls = _selected_calls(ctx,assignment,coverage,catalog_pair_cap=catalog_pair_cap,pair_comparison_cap=pair_comparison_cap,
                            selected_call_bounds=selected_call_bounds)
    stop_reason = None
    processed = []
    for st, pos in enumerate(order):
        _, P, gP = items[pos]
        c, error, origin = calls[pos]
        if not _compatible(S, alpha, P):
            stages.append({'stage': st, 'item_pos': pos, 'action': 'SKIP', 'P_blocked_after': True,
                           'alpha_before':_tiles(alpha),'alpha_after':_tiles(alpha)})
            processed.append(pos)
            continue
        if not isinstance(c, dict) or not ord2.good(c):
            stages.append({'stage': st, 'item_pos': pos, 'action': 'NO_VALID_RECORD',
                           'call_error': error, 'call_origin':origin,
                           'leaf': c.get('leaf') if isinstance(c, dict) else None})
            stop_reason = 'CALL_DOMAIN_INCOMPLETE'
            break
        before = dict(alpha)
        before_owners = dict(owners)
        inv_original = all(not _compatible(S, before, items[k][1]) for k in range(pos))
        inv = all(not _compatible(S, before, items[k][1]) for k in processed)
        binding = _call_binding(ctx, pos, assignment[pos], c, st, origin)
        try:
            scan, alpha, owners, F = _scan(S, before, c['E'], P, owners, 'stage_F',
                                          owner_context={'records': recs, 'cert': c},
                                          allow_invalid_stop=True)
        except (ValueError, KeyError, TypeError) as err:
            stages.append({'stage': st, 'item_pos': pos, 'action': 'REPLAY_ERROR',
                           'call_binding': binding, 'error': type(err).__name__+': '+str(err),
                           'mandatory_F': [], 'retained_by_default': True})
            stop_reason = 'REPLAY_VALIDATION_ERROR'
            break
        for p, _ in F:
            if p not in before:
                owners[p].update(stage=st, item_pos=pos, call_pair_index=assignment[pos])
        scan.update(stage=st, item_pos=pos, action='REPLAY', INV_before=inv,
                    INV_original_ORD2_predecessors=inv_original,
                    actual_predecessors=list(processed), call_binding=binding,
                    alpha_before=_tiles(before), alpha_after=_tiles(alpha),
                    P_blocked_after=not scan['current_compatible_after'])
        stages.append(scan)
        record = {'record_id': [order_kind, st, pos], 'stage': st, 'item_pos': pos,
                  'P': P, 'E': c['E'], 'F': F, 'cert': c, 'call_binding': binding,
                  'resolved': not scan['current_compatible_after'] and scan['legal_prefix']}
        # Persist the mandatory record even at the first unresolved/invalid stop.
        recs.append(record)
        if not scan['legal_prefix']:
            stop_reason = 'REPLAY_VALIDATION_ERROR'
            break
        if scan['current_compatible_after']:
            stop = scan['stop']
            for old in recs[:-1]:
                k, O, E, RF, oc = old['item_pos'], old['P'], old['E'], old['F'], old['cert']
                gf, go = X.ell_glue(RF, S.ell2), X.ell_glue(O, S.ell2)
                if not gf or not go or not gP:
                    continue
                if (gf['y'], gf['sign']) != (gP['y'], gP['sign']):
                    continue
                p, f, cutoff = gP['index'], go['index'], oc['k']
                owner_exact = bool(stop and stop['reason'] == 'WRONG_OWNER'
                                   and any(list(q) == stop['position'] and _type_equal(S,t,stop['owner_type']) for q,t in RF))
                match = {'p': p, 'f': f, 'retained_crossing_index': gf['index'],
                         'midpoint_current': [S.ell2, gP['y']], 'midpoint_old': [S.ell2, go['y']],
                         'direction_current': gP['sign'], 'direction_old': go['sign'],
                         'endpoint_type_match_0': P[p][0] == O[f][0] and _type_equal(S,P[p][1],O[f][1]),
                         'endpoint_type_match_1': P[p+1][0] == O[f+1][0] and _type_equal(S,P[p+1][1],O[f+1][1])}
                comparison_provenance = {'current': binding, 'older': old['call_binding'],
                                         'coverage': coverage, 'older_record_id': old['record_id']}
                cmp = compare_originals(S, P, O, E, RF, p, f, cutoff, before, before_owners,
                                        provenance=comparison_provenance)
                checks = {'current_compatible_alpha': _compatible(S, before, P),
                          'current_compatible_own_F': scan['current_compatible_after'],
                          'own_F_strict': scan['strict'], 'older_owner_exact': owner_exact,
                          'older_F_subset_alpha': all(q in before and _type_equal(S,before[q],t) for q,t in RF),
                          'older_cutoff_retained': cmp['prefix_shadow_verified'],
                          'f_before_cutoff': f < cutoff,
                          'same_indexed_visible_edge': gf['index'] == f and len(RF[f:f+2]) == 2 and
                              all(a[0] == b[0] and _type_equal(S,a[1],b[1]) for a,b in zip(RF[f:f+2],O[f:f+2])),
                          'visible_midpoint_match': gf['y'] == go['y'] == gP['y'],
                          'visible_sign_match': gf['sign'] == go['sign'] == gP['sign'],
                          'endpoint_types_match': match['endpoint_type_match_0'] and match['endpoint_type_match_1'],
                          'older_original_precedes': k < pos,
                          'inv_predecessors_blocked': inv,
                          'complete_H': True if _coverage_match(coverage, 'H') else None,
                          'actual_raw_calls': True if (binding['selected_pair_bound']
                              and old['call_binding']['selected_pair_bound']
                              and binding['original_call_recomputed']
                              and old['call_binding']['original_call_recomputed']) else None,
                          'full_type_identity_unambiguous':physical_injective,
                          'prefix_reduction': cmp['reduction_matches'] and cmp['prefix_shadow_conflict_count'] == 0}
                from . import producer
                family = producer.build_producer_family(ctx, pos, k)
                hybrid = None
                if stop and stop.get('reason') == 'WRONG_OWNER':
                    try:
                        hybrid = hybrid_owner_record(S, stage=st, item_pos=pos, old_record_id=old['record_id'],
                            old_call_id=old['call_binding'], P=P, E=oc['E'], F=RF, kappa=cutoff, z=oc.get('z'), g=gP,
                            stop=stop, alpha=before, scope=hybrid_scope)
                    except (KeyError, IndexError, ValueError, TypeError, AssertionError) as err:
                        hybrid = {'status': 'ERROR', 'error': type(err).__name__ + ': ' + str(err)}
                observations.append({'hybrid_owner': hybrid,'stage': st, 'item_pos': pos, 'older_item_pos': k,
                                     'current_original_id': items[pos][0], 'older_original_id': items[k][0],
                                     'current_call': binding, 'older_call': old['call_binding'],
                                     'stage_record_id': record['record_id'],
                                     'activation': _status(checks), 'premises': checks,
                                     'visible_match': match, 'older_certificate': {
                                         'leaf': oc['leaf'], 'i': oc['i'], 'j': oc['j'],
                                         'delta': list(oc['delta']), 'k': cutoff,
                                         'pair_index': assignment[k]},
                                     'literal_G_b': cmp,
                                     'producer_search': inspect_producers(S,before,P,family['candidates'],
                                         family_complete=family['coverage'].get('complete', False),
                                         family_coverage=family['coverage'], provenance=family.get('provenance'),
                                         stage_context={'mandatory_F': F,
                                                        'previous_paths': [items[z][1] for z in processed],
                                                        'records': recs[:-1]}, internal_computation=True)})
            # The prefix is retained, including when the source induction has no next step.
            if order_kind == 'ORD2':
                stop_reason = 'UNRESOLVED_STAGE'
                break
        processed.append(pos)
    compatible = [{'item_pos': pos, 'original_id': item_id,
                   'H_membership': _first_h_membership(S,P),
                   'word': [[list(p), t] for p, t in P]}
                  for pos, (item_id, P, _) in enumerate(items) if _compatible(S, alpha, P)]
    h_sites = [[list(p), t] for p, t in alpha.items() if p[1] == S.h]
    observed_gb4 = (False if any(p['H_membership']['status']=='MATCH' for p in compatible) or h_sites
                    else True if not compatible and _coverage_match(coverage, 'H') else None)
    schedule_complete = stop_reason is None
    return {'order_kind': order_kind, 'order': order, 'assignment': list(assignment),
                          'schedule_positions':scheduled,
                          'schedule_scope':'all original items' if schedule_positions is None else 'explicit original-domain subset; INV only processed subset',
                          'stages': stages, 'case3_observations': observations,
                          'retained_records': [{'record_id': r['record_id'], 'stage': r['stage'],
                                                'item_pos': r['item_pos'], 'call_binding': r['call_binding'],
                                                'F': [[list(p), t] for p, t in r['F']],
                                                'resolved': r['resolved']} for r in recs],
                          'final_alpha': _tiles(alpha), 'schedule_complete': schedule_complete,
                          'stop_reason': stop_reason, 'coverage': coverage,
                          'GB4_at_observed_assembly': observed_gb4,
                          'GB4_observed_witness': {'compatible_paths': compatible, 'h_sites': h_sites},
                          'GB4': observed_gb4 if schedule_complete else None,
                          'global_target': 'UNSUPPLIED',
                          'note': 'No auxiliary retention; no all-REP or universal producer absence inferred.'}


@recorded
def observe_both_orders(ctx, assignment, ss_selection, *, coverage=None, fixture_test=None):
    """SS choice/order is consumed only from an actual successful selector result."""
    original = observe_history(ctx, assignment, coverage=coverage, internal_computation=True)
    if ss_selection.get('schema_version'):
        # The selected schedule is data; its envelope remains part of the input.
        ss_selection = ss_selection['computation']
    ss = {'status': 'UNKNOWN', 'reason': 'selector did not supply a successful schedule'}
    if (ss_selection.get('status') == 'SUCCESS' and 'order' in ss_selection
            and 'choice' in ss_selection and ss_selection.get('truncated_calls') is False):
        choice = ss_selection['choice']
        vec = [choice.get(p, choice.get(str(p))) for p in range(len(ctx.get('items', [])))]
        try:
            errors=[]
            for pos,(cert,error,origin) in enumerate(_selected_calls(ctx,vec,coverage or {})):
                if not isinstance(cert,dict) or not ord2.good(cert):
                    errors.append({'item_pos':pos,'pair_index':vec[pos],'reason':error or 'not ord2.good',
                                   'call_origin':origin})
            if errors:
                ss={'status':'UNKNOWN','reason':'invalid selected record','selected_record_errors':errors}
            else:
                ss = observe_history(ctx, vec, order=ss_selection['order'], order_kind='SS_ORDER',
                                     coverage=coverage, internal_computation=True)
        except (ValueError, KeyError, IndexError, TypeError) as err:
            ss = {'status':'UNKNOWN', 'reason':'invalid selector schedule', 'error':str(err)}
        ss['selector_scope'] = {'truncated_calls': ss_selection.get('truncated_calls'),
                                'source_status': ss_selection['status']}
    # A refused selected record supplies no complete schedule, not a missing
    # truth value that legacy consumers may mistake for an executed replay.
    ss.setdefault('schedule_complete', False)
    return {'ORD2': original, 'SS_ORDER': ss,
                          'both_orders_fail': (None if original.get('GB4') is None or ss.get('GB4') is None
                                               else original['GB4'] is False and ss['GB4'] is False),
                          'universal_choice_failure': 'UNSUPPLIED'}


def _scope_all(values):
    values = list(values)
    return False if False in values else None if not values or None in values else True


def _scope_assembly(value):
    return {tuple(p): t for p, t in (value.items() if isinstance(value, dict) else value)}


def _scope_gate(number, name, checks, **data):
    holds = _scope_all(checks.values())
    return {'gate': number, 'name': name, 'status': 'PASS' if holds is True else
            'FAIL' if holds is False else 'UNSUPPLIED', 'holds': holds,
            'checks': checks, **data}


@recorded
def stage_internal_candidates(S,stage,*,fixture_test=None):
    """360 canonical formal producers and 359 endpoint gates, never admission by tag.

    Inputs are the six literal stage words, the two original-seed certificates,
    alpha and selected-edge anchors. No path is imported from an extra H member.
    """
    out={'scope':'finite stage-internal formal candidates; actual-H/confinement UNSUPPLIED',
         'status':'UNSUPPLIED','candidates':{},'last_agreement':None}
    required=('O','P','old_F','current_F','old_E','current_E','old_cert','current_cert','alpha','p','f')
    if any(stage.get(k) is None for k in required):return dict(out,missing=[k for k in required if stage.get(k) is None])
    O,P,F,G,EO,EP=(_word(stage[k]) for k in ('O','P','old_F','current_F','old_E','current_E'))
    alpha=_scope_assembly(stage['alpha']);oc,pc=stage['old_cert'],stage['current_cert'];p,f=stage['p'],stage['f']
    def same(a,b):return a[0]==b[0] and _type_equal(S,a[1],b[1])
    if any(t not in getattr(S, 'aliases', S.types) for word in (O,P,F,G,EO,EP) for pos,t in word):return dict(out,error='tile outside inventory')
    if not all(type(v) is int for v in (p,f)) or min(p,f)<0:return dict(out,error='invalid selected-edge anchors')
    checks={'old_P4':oc.get('leaf')=='P4','current_P4':pc.get('leaf')=='P4',
        'old_reference_binds':_word(oc.get('E',[]))==EO,'current_reference_binds':_word(pc.get('E',[]))==EP,
        'old_F_reference_prefix':len(F)<=len(EO) and all(same(a,b) for a,b in zip(F,EO)),
        'current_F_reference_prefix':len(G)<=len(EP) and all(same(a,b) for a,b in zip(G,EP)),
        'old_F_installed':all(pos in alpha and _type_equal(S,t,alpha[pos]) for pos,t in F),
        'P_compatible_alpha':_compatible(S,alpha,P)}
    out['input_checks']=checks
    if not all(checks.values()):return dict(out,first_failed_input=next(k for k,v in checks.items() if not v))
    agreements=[(a,r) for a,node in enumerate(P) for r,old in enumerate(F) if same(node,old)]
    if not agreements:return dict(out,status='MEASURED',reason='no positioned full-tile P/F agreement')
    a,r=max(agreements);out['last_agreement']={'a_star':a,'r_star':r,'tile':P[a],
        'tie_policy':'maximum current index, then older retained index'}
    def physical(word):
        used={};repeat=None;seedhit=None
        for n,(pos,t) in enumerate(word):
            if pos in used and repeat is None:repeat={'index':n,'earlier_index':used[pos],'position':pos,'type':t}
            used.setdefault(pos,n)
            if pos in S.seed and seedhit is None:seedhit={'index':n,'position':pos,'type':t,'seed_owner':S.seed[pos]}
        seams=[{'edge_index':n,'from':x,'to':y,'positive':S.bonds(x,y)} for n,(x,y) in enumerate(zip(word,word[1:]))]
        parents=[node for node in S.seed.items() if word and S.bonds(node,word[0])]
        result={'word':word,'word_sha256':digest(word),'tiles':len(word),
            'all_positive_seams':all(e['positive'] for e in seams),'nonpositive_seams':[e for e in seams if not e['positive']],
            'position_simple':repeat is None,'first_repeat':repeat,'seed_clear':seedhit is None,'first_seed_hit':seedhit,
            'seed_anchored':bool(parents),'first_height':_first_h_membership(S,word),
            'literal_first_height_index':next((n for n,(pos,t) in enumerate(word) if pos[1]==S.h),None),
            'endpoint_y':word[-1][0][1] if word else None,
            'alpha_compatible':_compatible(S,alpha,word),'in_zone':all(S.inbox(pos) for pos,t in word)}
        outside=next((n for n,(pos,t) in enumerate(word) if not S.inbox(pos)),None)
        result['formal_first_outside']=None if outside is None else {'index':outside,'tile':word[outside]}
        replay=replay_literal(S.physical_system,word)
        result.update(seed_replay_stop=replay['stop'],retained_tiles=len(replay['retained_word']),
                      grows_whole_from_seed=len(replay['retained_word'])==len(word))
        result['outside_prefix_is_escape']=False if outside is None else None
        if outside is not None:
            prefix=word[:outside+1];simple=len({pos for pos,t in prefix})==len(prefix) and all(pos not in S.seed for pos,t in prefix)
            try:
                if not parents:raise ValueError('no original seed anchor')
                validate_word(S.physical_system,parents[0],prefix)
                checked=replay_literal(S.physical_system,prefix)
                valid=simple and len(checked['retained_word'])==len(prefix)
                result['outside_prefix_is_escape']=valid
                result['outside_prefix_validation']={'status':'MATCH' if valid else 'NOT_A_SIMPLE_SEED_GROWTH_PATH',
                    'tiles':len(prefix),'word_sha256':digest(prefix),'stop':checked['stop']}
            except (ValueError,KeyError,TypeError) as error:
                result['outside_prefix_is_escape']=False;result['outside_prefix_validation']={'status':'INVALID','error':str(error)}
        return result
    def p4(word,cert,reference,original,switch):
        k=cert['k'];g=X.ell_glue(original,S.ell2);gy=X.ell_glue(word,S.ell2)
        n=0
        while n<min(len(word),len(reference)) and same(word[n],reference[n]):n+=1
        departure=n-1;priority=None;turns=None;error=None
        if departure>=1 and departure+1<len(word) and departure<len(reference):
            try:
                successor=reference[departure+1] if departure+1<len(reference) else cert['z']
                hin=X.heading(reference[departure-1][0],reference[departure][0]);hout=X.heading(word[departure][0],word[departure+1][0])
                href=X.heading(reference[departure][0],successor[0])
                turns={'incoming':hin,'candidate':hout,'reference':href,'reference_successor':successor}
                priority=X.later(hin,hout,href,g['sign']) if g else None
            except (ValueError,KeyError,IndexError) as err:error=str(err)
        validcut=0<=k<len(reference)-1 and reference[k][0][1]==reference[k+1][0][1]
        hits=X.ray_hit(reference[k][0][0]+reference[k+1][0][0],reference[k][0][1],word) if validcut else None
        ellmatch=bool(g and gy and all(g[v]==gy[v] for v in ('col2','y','sign')) and
            all(same(x,y) for x,y in zip(original[g['index']:g['index']+2],word[gy['index']:gy['index']+2])))
        mechanical=None;family_error=None
        try:mechanical=bool(X.candidate_family(S,[word],reference,cert['z'],k,g,cert['eps'])[0])
        except (ValueError,KeyError,AssertionError,IndexError) as err:family_error=str(err)
        return {'proposed_switch_index':switch,'switch_vs_cutoff':'AFTER' if switch>k else 'AT' if switch==k else 'BEFORE',
            'actual_first_departure_index':departure,'P4_A_after_cutoff':departure>k,
            'P4_B_priority_departure':priority,'priority_turns':turns,'departure_error':error,
            'P4_C_cutoff_visible':None if hits is None else not hits,'cutoff_hiding_edge_indices':hits,
            'selected_ell':gy,'same_selected_positioned_fulltype_ell':ellmatch,
            'mechanical_family_member':mechanical,'family_error':family_error}
    def candidate(name,word,cert=None,reference=None,original=None,switch=None):
        data=physical(word)
        if cert is not None:
            data['P4']=p4(word,cert,reference,original,switch)
            ambient=data['all_positive_seams'] and data['position_simple'] and data['seed_clear'] and data['seed_anchored'] and data['first_height']['status']=='MATCH' and data['in_zone']
            data['admitted_finite_P4_candidate']=ambient and data['P4']['mechanical_family_member'] is True
        out['candidates'][name]=data
    i,j=oc['i'],oc['j'];delta=tuple(oc['delta'])
    if not 0<=i<j<len(O) or r>=len(EO):return dict(out,error='old pair/reference indices invalid')
    B=O[:i+1]+[(X.sub(pos,delta),t) for pos,t in EO[j+1:r+1]+P[a+1:]]
    candidate('B_minus',B)
    out['B_minus_expression']={'prefix_O_through':i,'old_reference_range_inclusive':[j+1,r],
                              'current_tail_start':a+1,'translation':[-delta[0],-delta[1]]}
    # The first geometric retained divergence supplies the prescribed pre-turn
    # common tile. A type-only mismatch/exhaustion cannot fabricate this switch.
    side=side_relation(S,stage,internal_computation=True);ret=side['retained']
    out['retained_relation']=ret
    if ret['status']=='GEOMETRIC_TURN':
        s=ret['current_divergence_index']-1;t=ret['older_divergence_index']-1
        if t<=r and same(EP[s],F[t]):
            Y=EP[:s+1]+F[t+1:r+1]+P[a+1:]
            candidate('Y_0',Y,pc,EP,P,s);out['Y_0_indices']={'s':s,'t':t,'r_star':r,'a_star':a}
    contacts=[(s,t) for s,node in enumerate(EP) for t,old in enumerate(F[:r+1]) if same(node,old)]
    if contacts:
        s,t=max(contacts);out['Y_last_contact_indices']={'s':s,'t':t,'r_star':r,'a_star':a,
            'tie_policy':'maximum E_P index, then F_O index, with F_O index <= r_star',
            'geometric_priority_not_assumed':True}
        candidate('Y_last_contact',EP[:s+1]+F[t+1:r+1]+P[a+1:],pc,EP,P,s)
    endpoint=len(F)-1;u=p+(endpoint-f)
    if endpoint>=f and 0<=u<len(P) and all(same(x,y) for x,y in zip(F[f:],P[p:u+1])):
        candidate('Q_end',F+P[u+1:],oc,EO,O,endpoint)
        out['Q_end_indices']={'a':endpoint,'u':u,'j_O':oc['k'],'global_last_agreement_is_endpoint':(a,r)==(u,endpoint)}
    out['status']='MEASURED';return out


@recorded
def side_relation(S,stage,*,fixture_test=None):
    """Local first-divergence sides only; not C9's global curve-side assertion."""
    out={'scope':'finite aligned first-divergence diagnostic',
         'global_side_relation':'UNSUPPLIED','original':None,'retained':None,
         'priority_relations_agree':None,'geometric_sides_agree':None,
         'actual_stage_admission':'UNSUPPLIED'}
    required=('P','O','old_F','current_F','p','f')
    if any(stage.get(k) is None for k in required):
        return dict(out,status='UNSUPPLIED',missing=[k for k in required if stage.get(k) is None])
    P,O,F,C=(_word(stage[k]) for k in ('P','O','old_F','current_F'))
    p,f=stage['p'],stage['f']
    if type(p) is not int or type(f) is not int or min(p,f)<0:
        return dict(out,status='UNSUPPLIED',error='nonnegative literal selected-edge indices required')
    if any(t not in getattr(S, 'aliases', S.types) for word in (P,O,F,C) for pos,t in word):
        return dict(out,status='UNSUPPLIED',error='tile outside inventory')
    def same(a,b):return a[0]==b[0] and _type_equal(S,a[1],b[1])
    go,gp=X.ell_glue(O,S.ell2),X.ell_glue(P,S.ell2)
    bound=bool(go and gp and go['index']==f and gp['index']==p and
               (go['col2'],go['y'],go['sign'])==(gp['col2'],gp['y'],gp['sign']))
    eps=gp['sign'] if bound else None
    out['selected_ell']={'older':go,'current':gp,'bound_to_supplied_anchors':bound,
                         'epsilon':eps,'older_anchor':f,'current_anchor':p}
    for name,old,current in (('original',O,P),('retained',F,C)):
        og,cg=X.ell_glue(old,S.ell2),X.ell_glue(current,S.ell2)
        out['selected_ell'][name+'_checks']={'older_actual_g':og,'current_actual_g':cg,
            'older_index_matches':bool(og and og['index']==f),'current_index_matches':bool(cg and cg['index']==p),
            'same_geometry_and_sign':bool(og and cg and all(og[k]==cg[k] for k in ('col2','y','sign'))),
            'same_positioned_fulltype_endpoints':f+1<len(old) and p+1<len(current) and
                all(same(x,y) for x,y in zip(old[f:f+2],current[p:p+2]))}
    injective=len({tuple(S.types[t][d] for d in 'NESW') for t in S.types})==len(S.types)
    def compare(old,current):
        row={'status':'UNSUPPLIED','older_divergence_index':None,'current_divergence_index':None,
             'geometric_side_of_old_relative_to_current':None,'epsilon_priority_side':None,
             'right_priority_old_vs_current':None,'physical_identity_unambiguous':injective}
        if f>=len(old) or p>=len(current):return dict(row,reason='selected anchor absent from retained word')
        n=0
        while f+n<len(old) and p+n<len(current) and same(old[f+n],current[p+n]):n+=1
        row.update(aligned_equal_tiles=n,older_exhausted=f+n>=len(old),current_exhausted=p+n>=len(current))
        if row['older_exhausted'] or row['current_exhausted']:
            return dict(row,status='EXHAUSTION',reason='no deciding difference inside both words')
        b,a=f+n,p+n;row.update(older_divergence_index=b,current_divergence_index=a,
                              older_tile=old[b],current_tile=current[a])
        if old[b][0]==current[a][0]:
            row['status']='TYPE_PRIORITY'
            if injective and old[b][1] in S.rank and current[a][1] in S.rank:
                row['right_priority_old_vs_current']=1 if S.rank[old[b][1]]<S.rank[current[a][1]] else -1
                row['type_ranks']={'older':S.rank[old[b][1]],'current':S.rank[current[a][1]]}
            else:row['reason']='symbolic alias ranks do not certify physical type order'
        elif n<2:
            return dict(row,status='INVALID',reason='two common predecessor tiles not available')
        else:
            try:
                incoming=X.heading(current[a-2][0],current[a-1][0])
                hout=X.heading(old[b-1][0],old[b][0]);hcur=X.heading(current[a-1][0],current[a][0])
                row.update(incoming=incoming,older_outgoing=hout,current_outgoing=hcur)
                dxo,dyo=X.DIRS[hout];dxc,dyc=X.DIRS[hcur];cross=dxc*dyo-dyc*dxo
                row['raw_outgoing_cross_current_old']=cross
                def turn(h):return {0:'STRAIGHT',1:'RIGHT',2:'REVERSE',3:'LEFT'}[(X.HEAD[h]-X.HEAD[incoming])%4]
                row['turns_relative_to_incoming']={'older':turn(hout),'current':turn(hcur)}
                left_rank,right_rank=X.turn_rank(incoming,hout,1),X.turn_rank(incoming,hcur,1)
                if left_rank is not None and right_rank is not None:
                    row['geometric_side_of_old_relative_to_current']='LEFT' if left_rank<right_rank else 'RIGHT' if left_rank>right_rank else 'EQUAL'
                if eps is None:return dict(row,status='UNSUPPLIED',reason='selected ell/sign binding missing')
                ro,rc=X.turn_rank(incoming,hout,eps),X.turn_rank(incoming,hcur,eps)
                row['epsilon_turn_ranks']={'older':ro,'current':rc}
                if ro is None or rc is None:return dict(row,status='INVALID',reason='reverse turn has no priority rank')
                row['right_priority_old_vs_current']=1 if ro>rc else -1 if ro<rc else 0
                row['priority_source']='engine.turn_rank difference at positioned-fulltype divergence'
                if injective:
                    row['engine_right_priority']=X.right_priority(S,old[f:],current[p:],eps)
                row['status']='GEOMETRIC_TURN'
            except (ValueError,KeyError,AssertionError,IndexError) as err:
                return dict(row,status='INVALID',reason=str(err))
        value=row['right_priority_old_vs_current']
        if value is not None:row['epsilon_priority_side']='PRIORITY' if value>0 else 'NON_PRIORITY' if value<0 else 'EQUAL'
        return row
    original,retained=compare(O,P),compare(F,C);out.update(original=original,retained=retained)
    a,b=original['right_priority_old_vs_current'],retained['right_priority_old_vs_current']
    if a is not None and b is not None:out['priority_relations_agree']=a==b
    if original['status']==retained['status']=='GEOMETRIC_TURN':
        out['geometric_sides_agree']=original['geometric_side_of_old_relative_to_current']==retained['geometric_side_of_old_relative_to_current']
    d=original['older_divergence_index'];cutoff=stage.get('cutoff')
    window=None if d is None or d<2 else [d-2,d-1,d]
    out['original_witness']={'older_successor_index':d,'current_successor_index':original['current_divergence_index'],
        'old_cutoff':cutoff,'relation_to_cutoff':None if d is None or type(cutoff) is not int else
            'BEFORE' if d<cutoff else 'AT' if d==cutoff else 'AFTER',
        'three_tile_window_indices':window,
        'old_F_carries_witness_window':None if window is None else all(k<len(F) and same(F[k],O[k]) for k in window),
        'old_F_carries_full_prefix_through_witness':None if d is None else d<len(F) and all(same(x,y) for x,y in zip(F[:d+1],O[:d+1]))}
    out['status']='MEASURED'
    return out


@recorded
def intersection_package(S,stage,*,fixture_test=None):
    """343 finite intersection target, with original/retained divergences distinct.

    p/f are literal current/older selected-edge anchors. q_original is primary;
    no source claim equating it to q_retained is inserted. Splice legality and
    order are measurements, never evidence of an actual induction stage alone.
    """
    out={'scope':'finite intersection/splice diagnostic','q':None,'q_original':None,'q_retained':None,
         'agreement_exists':None,'all_Q_fields':None,'actual_scope':'UNSUPPLIED',
         'actual_stage_admission':'UNSUPPLIED','admitted_INV_contradiction':None,'primary':None,'alternate_retained':None}
    required=('P','O','old_F','alpha','p','f')
    if any(stage.get(k) is None for k in required):
        return dict(out,status='UNSUPPLIED',missing=[k for k in required if stage.get(k) is None])
    P,O,F=(_word(stage[k]) for k in ('P','O','old_F'));alpha=_scope_assembly(stage['alpha'])
    p,f=stage['p'],stage['f']
    if (type(p) is not int or type(f) is not int or not 0<=p<len(P) or not 0<=f<len(O)
        or any(t not in getattr(S, 'aliases', S.types) for word in (P,O,F) for pos,t in word)):
        return dict(out,status='UNSUPPLIED',error='invalid anchors or inventory')
    def same(a,b):return a[0]==b[0] and _type_equal(S,a[1],b[1])
    def divergence(old):
        n=0
        while p+n<len(P) and f+n<len(old) and same(P[p+n],old[f+n]):n+=1
        differs=p+n<len(P) and f+n<len(old)
        return {'current_index':p+n if differs else None,'older_index':f+n if differs else None,
                'aligned_equal_tiles':n,'current_exhausted':p+n==len(P),
                'older_exhausted':f+n>=len(old),'status':'DIVERGENCE' if differs else 'NO_DECIDING_DIFFERENCE'}
    qo,qr=divergence(O),divergence(F)
    out.update(q=qo['current_index'],q_original=qo['current_index'],q_retained=qr['current_index'],
               divergence_original=qo,divergence_retained=qr,
               index_policy={'current_anchor':p,'older_anchor':f,'alignment':'literal offsets from supplied selected-edge anchors'},
               current_first_h=_first_h_membership(S,P),older_first_h=_first_h_membership(S,O),
               current_alpha_compatible=_compatible(S,alpha,P),
               older_F_installed=all(pos in alpha and _type_equal(S,t,alpha[pos]) for pos,t in F))
    def package(q):
        if q is None:return {'status':'UNSUPPLIED','reason':'no deciding divergence in both compared words','agreements':[],
                             'agreement_exists':None,'largest_agreement':None,'Q':None,'fields':None}
        agreements=[{'current_index':a,'older_index':b,'position':pos,'current_type':t,'older_type':u}
                    for a,(pos,t) in enumerate(P) if a>=q
                    for b,(other,u) in enumerate(F) if pos==other and _type_equal(S,t,u)]
        result={'status':'MEASURED','q':q,'agreements':agreements,'agreement_exists':bool(agreements),
                'largest_agreement':None,'Q':None,'fields':None}
        if not agreements:return result
        largest=max(agreements,key=lambda r:(r['current_index'],r['older_index']))
        a,b=largest['current_index'],largest['older_index'];Q=F[:b+1]+P[a+1:]
        simple=len({pos for pos,t in Q})==len(Q);seedclear=all(pos not in S.seed for pos,t in Q)
        parents=[node for node in S.seed.items() if Q and S.bonds(node,Q[0])]
        positive=all(S.bonds(x,y) for x,y in zip(Q,Q[1:]));growth=None;error=None
        if simple and seedclear and positive and parents:
            try:
                validate_word(S.physical_system,parents[0],Q)
                checked=replay_literal(S.physical_system,Q)
                growth=len(checked['retained_word'])==len(Q)
            except (ValueError,KeyError,TypeError) as err:growth=False;error=str(err)
        else:growth=False
        identical=len(Q)==len(P) and all(same(x,y) for x,y in zip(Q,P))
        earlier=None;ordering_error=None
        physical_injective=len({tuple(S.types[t][d] for d in 'NESW') for t in S.types})==len(S.types)
        if identical:earlier=False
        elif _first_h_membership(S,Q)['status']=='MATCH' and physical_injective:
            try:
                ordered=X.order_H(S,[{'path':Q},{'path':P}]);earlier=ordered[0][0]==0
            except (ValueError,KeyError,AssertionError,IndexError) as err:ordering_error=str(err)
        fields={'positive_adjacent_chain':positive,'position_simple':simple,'seed_clear':seedclear,
                'seed_anchored':bool(parents),'grows_from_original_seed':growth,
                'first_height':_first_h_membership(S,Q)['status']=='MATCH',
                'alpha_compatible':_compatible(S,alpha,Q),'in_Z':all(S.inbox(pos) for pos,t in Q),
                'ORD2_earlier':earlier,'identical_positioned_fullword_to_P':identical,
                'physical_identity_unambiguous':physical_injective,'ordering_error':ordering_error,
                'validation_error':error,'seed_parents':parents}
        result.update(largest_agreement=largest,Q=Q,fields=fields)
        return result
    primary=package(qo['current_index']);out.update(primary=primary,agreement_exists=primary['agreement_exists'])
    if qo['current_index']!=qr['current_index']:out['alternate_retained']=package(qr['current_index'])
    fields=primary.get('fields')
    if fields:
        out['required_Q_fields']=['positive_adjacent_chain','position_simple','seed_clear','seed_anchored',
                                  'grows_from_original_seed','first_height','alpha_compatible','ORD2_earlier']
        out['all_Q_fields']=_scope_all(fields[k] for k in out['required_Q_fields'])
    # The existing evaluator owns stage evidence; do not reconstruct missing
    # source bindings from a splice that happens to be physically legal.
    if stage.get('scope') and stage.get('selected_calls') and stage.get('history'):
        checked_scope=evaluate_stage_scope(S,stage,description=stage.get('description'),scope=stage['scope'],internal_computation=True)
        out['stage_scope_evaluation']=checked_scope
        out['actual_scope']=checked_scope.get('scope_level','UNSUPPLIED')
        rows=[r for r in stage['history'].get('stages',[]) if r.get('stage')==stage.get('current_stage')]
        admitted=bool(out['actual_scope']=='R3' and stage.get('case3',{}).get('activation')=='ADMITTED'
            and all(g.get('status')=='PASS' for g in checked_scope.get('gates',[])[:8])
            and len(rows)==1 and rows[0].get('action')=='REPLAY' and rows[0].get('strict') is True
            and rows[0].get('current_compatible_after') is True and rows[0].get('INV_before') is True
            and out['current_alpha_compatible'] and out['older_F_installed'])
        if admitted:out['actual_stage_admission']='ADMITTED'
        if admitted and out['all_Q_fields'] is True:
            out['admitted_INV_contradiction']=True
    out['status']='MEASURED'
    return out


@recorded
def evaluate_stage_scope(S, stage, *, description=None, scope=None, producers=None,
                         schedules=None, fixture_test=None):
    """319 Gates 0--8, without changing history selection or running a census.

    Finite comparison data are P/O/old_E/old_F/alpha/p/f/cutoff.  A comparison
    cutoff may be a retained-prefix endpoint; it is never inferred to be EC's k.
    Optional selected_calls maps roles to {cert, call_binding, original}; current
    and older originals default to P and O.  history is observe_history's raw
    result and case3 is its named observation.  Actual-scope coverage requires
    MATCH, complete, artifact/source_identity, system_hash and (for H/INV/EC)
    Hpaths_order_sha256 bound to the recomputed calls.  Unsupported evidence
    stays UNSUPPLIED.  These checks consume evidence, not a general proof oracle.
    """
    from ..core import semantic_hash, validate_trace
    scope = dict(scope or {})
    system_hash = semantic_hash(S.physical_system)
    failures, gates = [], []
    words = {}
    for name in ('P', 'O', 'old_E', 'old_F', 'current_E', 'current_F'):
        words[name] = _word(stage[name]) if stage.get(name) is not None else None
    alpha = _scope_assembly(stage['alpha']) if stage.get('alpha') is not None else None
    after = _scope_assembly(stage['alpha_after']) if stage.get('alpha_after') is not None else None
    P, O = words['P'], words['O']
    requested = {key: scope.get(key, 'UNKNOWN') for key in
                 ('H_scope', 'INV_scope', 'EC_scope', 'all_production_confinement')}
    coverage = scope.get('coverage') or {}
    gates.append(_scope_gate(0, 'identity_and_scope',
        {'system_bound': scope.get('system_hash', system_hash) == system_hash,
         'run_id': bool(scope.get('run_id')) or None,
         'stage_id': scope.get('stage_id') is not None or None,
         'generator': bool(scope.get('generator')) or None,
         'mode': scope.get('mode') in ('FULL', 'RELAXED') or None},
        system_hash=system_hash, package_commit=scope.get('package_commit'),
        run_id=scope.get('run_id'), generator=scope.get('generator'),
        stage_id=scope.get('stage_id'), mode=scope.get('mode'), requested_scope=requested,
        H_size_if_enumerated=scope.get('H_size_if_enumerated'),
        H_completeness_evidence_id=scope.get('H_completeness_evidence_id'),
        confinement_evidence_id=scope.get('confinement_evidence_id'),
        outside_production_count=scope.get('outside_production_count'),
        first_outside_witness=scope.get('first_outside_witness'), coverage=coverage))
    frame = None
    if description is not None:
        try:
            frame = frame_checks(description)
            bound = semantic_hash(harness.from_json(harness.resolve(description)).physical_system) == system_hash
            frame['checks']['system_bound'] = bound
            frame['checks']['exact_N'] = frame['N'] == harness.plan_values(frame['K_final'],frame['m'])['N']
            frame['holds'] = all(frame['checks'].values())
        except (KeyError, TypeError, ValueError) as error:
            frame = {'holds': False, 'checks': {'well_formed': False}, 'error': str(error)}
    gates.append(_scope_gate(1, 'physical_frame', frame['checks'] if frame else {'frame': None},
                             frame=frame, full_seed=_tiles(S.seed),
                             physical_manifest={'system_hash':system_hash,
                                 'full_rows_NESW':{t:[S.port(t,d) for d in 'NESW'] for t in S.types},
                                 'strengths':{key:g.strength for key,g in S.physical_system.glues.items()},
                                 'temperature':S.physical_system.temperature,
                                 'zone':(description or {}).get('true_zone',(description or {}).get('zone'))}))

    # Selected calls are bound to the original full seed/domain, never alpha.
    call_rows, domain_hashes = {}, set()
    selected = stage.get('selected_calls') or {}
    supports = {}
    def support(name, word):
        if word is None:
            supports[name] = {'in_Z': None, 'reason': 'UNSUPPLIED'}
        else:
            outside = next(({'index': i, 'position': list(p), 'type': t}
                            for i,(p,t) in enumerate(word) if not S.inbox(p)), None)
            supports[name] = {'in_Z': outside is None, 'tiles': len(word), 'first_outside': outside}
    for name, word in words.items():
        support(name, word)
    memberships = {key: _first_h_membership(S, words[key]) if words[key] is not None
                   else {'status': 'UNSUPPLIED'} for key in ('P', 'O')}
    for role, entry in selected.items():
        cert, binding = entry.get('cert') or {}, entry.get('call_binding') or {}
        origin = binding.get('certificate_source') or {}
        original = entry.get('original', P if role == 'current' else O if role == 'older' else None)
        original = _word(original) if original is not None else None
        pair = binding.get('pair') or {}
        good = bool(original is not None and binding.get('selected_pair_bound') is True
                    and binding.get('original_call_recomputed') is True
                    and origin.get('status') == 'MATCH' and origin.get('kind') == 'RECOMPUTED_ORIGINAL_CALL'
                    and origin.get('system_id') == S.name and origin.get('full_seed') == _tiles(S.seed)
                    and origin.get('Hpaths_order_sha256')
                    and all(cert.get(k) == pair.get(k) for k in ('i','j'))
                    and tuple(cert.get('delta',())) == tuple(pair.get('delta',()))
                    and ord2.good(cert))
        reference_key = 'current_E' if role == 'current' else 'old_E' if role == 'older' else None
        if reference_key:
            good = good and words[reference_key] is not None and _word(cert.get('E',[])) == words[reference_key]
        if good:
            domain_hashes.add(origin['Hpaths_order_sha256'])
        source_checks = []
        for source in ('A_R','A_S'):
            needed = source == 'A_R' and cert.get('leaf') in ('P8a','P9') or source == 'A_S' and cert.get('leaf') == 'P9'
            if needed or source in cert:
                sw = _word(cert[source]) if source in cert else None
                support(role + ':' + source, sw)
                source_checks.append(sw is not None)
        support(role + ':original', original)
        call_rows[role] = {'bound_original_call': True if good else None,
                          'binding': binding, 'leaf': cert.get('leaf'), 'cutoff': cert.get('k'),
                          'pair': pair, 'selected_call_escape_leaf': cert.get('leaf') == 'ESCAPE' if cert else None,
                          'excluded_successor': cert.get('z'),
                          'candidate_family_scope': origin.get('H_domain_coverage', {'status':'UNSUPPLIED'}),
                          'source_words_supplied': all(source_checks)}
    for name, word in (stage.get('source_words') or {}).items():
        support('source:' + name, _word(word))
    records = stage.get('active_records')
    if records is not None:
        for i, rec in enumerate(records):
            for key in ('P','E','F'):
                support('record:%d:%s' % (i,key), _word(rec[key]) if rec.get(key) is not None else None)
    calls_ok = _scope_all([call_rows.get(role,{}).get('bound_original_call') for role in ('current','older')]
                         + [v['bound_original_call'] for v in call_rows.values()])
    all_support = _scope_all(v['in_Z'] for v in supports.values())
    if not selected or not all(v['source_words_supplied'] for v in call_rows.values()):
        all_support = _scope_all([all_support,None])
    gates.append(_scope_gate(2, 'individual_paths_and_calls',
        {'current_first_h': True if memberships['P']['status']=='MATCH' else None,
         'older_first_h': True if memberships['O']['status']=='MATCH' else None,
         'selected_original_calls': calls_ok, 'all_individual_supports_in_Z': all_support,
         'selected_enclosing_leaves': _scope_all(v['leaf'] in ('P4','P8a','P9') for v in call_rows.values())},
        memberships=memberships, calls=call_rows, individual_supports=supports,
        other_known_escape_call_count=scope.get('other_known_escape_call_count')))

    # A supplied trace is checked from the immutable full seed.  Stable alpha
    # alone does not establish that it is a production.
    hist = stage.get('history') or {}
    trace = stage.get('alpha_trace')
    if trace is None and hist.get('stages') is not None and stage.get('current_stage') is not None:
        previous_stages = [r for r in hist['stages'] if r.get('stage',-1) < stage['current_stage']]
        if all(r.get('action') == 'SKIP' or 'trace' in r for r in previous_stages):
            trace = [(e['position'], e['type']) for r in previous_stages for e in r.get('trace',[])
                     if e['action'] == 'GROW']
    alpha_produced = None
    if trace is not None and alpha is not None:
        try:
            if len(trace) > 20000:
                raise ValueError('alpha trace exceeds 20000-tile validation guard')
            checked = validate_trace(S.physical_system,_word(trace),allow_agree=False)
            alpha_produced = checked['assembly'] == alpha
        except (ValueError, KeyError, TypeError) as error:
            alpha_produced = False
            failures.append({'field':'alpha_trace','reason':str(error)})
    scan, beta, F = None, None, None
    if alpha is not None and P is not None and words['current_E'] is not None:
        try:
            scan,beta,_,F = _scan(S,alpha,words['current_E'],P,None,'stage_F',
                                  owner_context={'records':records or []})
        except (ValueError, KeyError, TypeError) as error:
            failures.append({'field':'current_replay','reason':str(error)})
    union_ok = None
    if records is not None and alpha is not None:
        union = dict(S.seed)
        collision = False
        for rec in records:
            if rec.get('F') is None:
                collision = True; break
            for pos,t in _word(rec['F']):
                collision |= pos in union and not _type_equal(S,union[pos],t)
                union[pos] = t
        union_ok = not collision and union == alpha
    previous_paths = stage.get('previous_paths')
    inv_local = (all(not _compatible(S,alpha,_word(w)) for w in previous_paths)
                 if previous_paths is not None and alpha is not None else None)
    history_checks = {
        'alpha_produced_from_full_seed':alpha_produced,
        'alpha_nowhere_h':all(p[1]!=S.h for p in alpha) if alpha is not None else None,
        'alpha_in_Z':all(S.inbox(p) for p in alpha) if alpha is not None else None,
        'alpha_after_in_Z':all(S.inbox(p) for p in after) if after is not None else None,
        'exact_retained_record_union':union_ok,
        'mandatory_F_matches_replay':F == words['current_F'] if F is not None and words['current_F'] is not None else None,
        'alpha_after_matches_replay':beta == after if beta is not None and after is not None else None,
        'current_F_strict':scan['strict'] if scan else None,
        'current_P_compatible_alpha':_compatible(S,alpha,P) if alpha is not None and P is not None else None,
        'current_P_compatible_after':scan['current_compatible_after'] if scan else None,
        'INV_enumerated_predecessors':inv_local}
    gates.append(_scope_gate(3,'retained_history_and_INV',history_checks,
                              replay=scan, active_records=records, INV_scope_requested=requested['INV_scope']))

    comparison, comparison_error = None, None
    try:
        required = ('P','O','old_E','old_F','alpha','p','f','cutoff')
        if all(stage.get(k) is not None for k in required):
            comparison = compare_originals(S,P,O,words['old_E'],words['old_F'],stage['p'],stage['f'],
                                           stage['cutoff'],alpha,stage.get('owners'),
                                           provenance=stage.get('comparison_provenance'))
    except (ValueError, KeyError, TypeError, IndexError) as error:
        comparison_error = str(error)
    case3 = stage.get('case3') or {}
    required_local = ('current_compatible_alpha','current_compatible_own_F','own_F_strict',
                      'older_owner_exact','older_F_subset_alpha','older_cutoff_retained',
                      'f_before_cutoff','same_indexed_visible_edge','visible_midpoint_match',
                      'visible_sign_match','endpoint_types_match','older_original_precedes',
                      'inv_predecessors_blocked','actual_raw_calls','full_type_identity_unambiguous',
                      'prefix_reduction')
    local_premises = {k:(case3.get('premises') or {}).get(k) for k in required_local}
    # Do not reinterpret a retained-prefix comparison endpoint as an EC cutoff.
    ec_cutoff = call_rows.get('older',{}).get('cutoff')
    branch_check, priority_value = None, None
    if comparison is not None:
        if comparison['signatures']['D6_exact_original_suffix']:
            branch_check=True
        else:
            gp,go=X.ell_glue(P,S.ell2),X.ell_glue(O,S.ell2)
            if gp and go and gp['index']==stage['p'] and go['index']==stage['f'] and gp['sign']==go['sign']:
                try:
                    priority_value=X.right_priority(S,O[stage['f']:],P[stage['p']:],gp['sign'])
                    branch_check=priority_value<0  # engine.order_H puts this old suffix first
                except (AssertionError,KeyError,ValueError):
                    pass
    activation = {'source_priority_or_exact_suffix':branch_check,'checked_local_310_premises':_scope_all(local_premises.values()),
                  'original_calls_bound':calls_ok,
                  'EC_cutoff_bound':stage.get('cutoff') == ec_cutoff if ec_cutoff is not None else None,
                  'older_F_subset_alpha':all(p in alpha and _type_equal(S,alpha[p],t) for p,t in words['old_F'])
                       if alpha is not None and words['old_F'] is not None else None,
                  'cutoff_shadow':comparison['prefix_shadow_verified'] if comparison else None,
                  'no_prefix_shadow_conflicts':comparison['prefix_shadow_conflict_count']==0 if comparison else None,
                  'printed_postcut_reduction':comparison['reduction_matches'] if comparison else None}
    if case3.get('activation') in ('NOT_ADMITTED','NOT_CASE3_STAGE'):
        activation['declared_stage_rejected'] = False
    gates.append(_scope_gate(4,'case3_activation',activation, local_premises=local_premises,
                  comparison_cutoff=stage.get('cutoff'), EC_cutoff=ec_cutoff,
                  comparison_cutoff_origin=stage.get('comparison_cutoff_origin','UNSUPPLIED'),
                  source_branch={'aligned_branch':comparison['source_comparison']['source_branch'] if comparison else None,
                    'exact_original_suffix':comparison['signatures']['D6_exact_original_suffix'] if comparison else None,
                    'priority_branch':priority_value<0 if priority_value is not None else None,
                    'old_vs_current_right_priority':priority_value,
                    'priority_evidence':'engine.right_priority on original indexed suffixes' if priority_value is not None else 'UNSUPPLIED'}))
    conservation = None if comparison is None else all(comparison[k]['common']==comparison[k]['agreement']+comparison[k]['conflict']
                                                      for k in ('printed_counts','postcut_counts'))
    gates.append(_scope_gate(5,'literal_G_b',{'finite_comparison':True if comparison else None,
                              'count_conservation':conservation}, comparison=comparison,error=comparison_error))

    # Raw outside traces have a weaker contract than registered SCFPE grammar.
    outside = []
    for i, proposal in enumerate(stage.get('escape_words') or []):
        try:
            base = proposal.get('base','seed')
            if base not in ('seed','alpha') or base=='alpha' and alpha_produced is not True:
                raise ValueError('escape base lacks anchored production evidence')
            physical = replay_literal(S.physical_system,_word(proposal['word']),
                                      initial=alpha if base=='alpha' else None)
            hit = next(({'index':e['index'],'position':e['position'],'type':e['requested_type']}
                        for e in physical['events'] if e['action'] in ('GROW','AGREE') and not S.inbox(tuple(e['position']))),None)
            if hit is not None:
                outside.append({'id':proposal.get('id',i),'first_outside':hit,'base':base,
                                'anchored_trace':physical['events'][:hit['index']+1]})
        except (ValueError,KeyError,TypeError) as error:
            failures.append({'field':'escape_words[%d]'%i,'reason':str(error)})
    producer_rows = (producers or {}).get('candidates',[])
    # Only the maintained named assessor can admit a blocker or expression.
    # Recheck raw candidate inputs when supplied; never trust a positive count.
    admitted, scfpe1, scfpe2 = None, None, None
    if stage.get('producer_candidates') is not None and alpha is not None and P is not None:
        producers = inspect_producers(S,alpha,P,stage['producer_candidates'],
                       stage_context={'mandatory_F':words['current_F'], 'previous_paths':previous_paths,
                                      'records':records or []},internal_computation=True)
        producer_rows = producers['candidates']
        admitted = producers['p_relevant_blocker_count'] > 0
        scfpe1, scfpe2 = producers['scfpe_counts'][0]>0, producers['scfpe_counts'][1]>0
    gates.append(_scope_gate(6,'producers_and_SCFPE',{'candidate_family_evaluated':True if producers is not None else None},
           candidates=producer_rows, producer_coverage=(producers or {}).get('family_coverage',{'status':'UNSUPPLIED'}),
           BLOCK_ADMITTED=admitted, SCFPE1_LOCAL=scfpe1, SCFPE2_LOCAL=scfpe2,
           SCFPE3_raw=True if outside else None, outside_productions=outside,
           SCFPE1_fields={key:'UNSUPPLIED' for key in ('typed_contact','cutoff_regime','outgoing_directions',
               'strict_epsilon_later','cutoff_ray','lowest_ell_sign','endpoint_clause')},
           SCFPE2_fields={key:'UNSUPPLIED' for key in ('kernel_t','graph_size','accepted_route','exact_endpoint',
               'typed_lowest_edge','first_strict_order_difference','source_period_witnesses','INV_consumer_scope')},
           universal_producer_absence='UNSUPPLIED'))

    gates[0]['verified_outside_production_count']=len(outside)
    gates[0]['verified_first_outside_witness']=outside[0] if outside else None
    domain_hash = next(iter(domain_hashes)) if len(domain_hashes)==1 else None
    def bound_coverage(key, domain=True):
        ev = coverage.get(key) or {}
        return bool(_coverage_match(coverage,key) and ev.get('system_hash')==system_hash
                    and (not domain or domain_hash is not None and ev.get('Hpaths_order_sha256')==domain_hash))
    supplied_domain=stage.get('H_domain')
    enumerated_H_checked=(supplied_domain is not None and all(_first_h_membership(S,_word(w))['status']=='MATCH'
                                                             for w in supplied_domain))
    verified = {'H_scope':'ENUMERATED_ONLY' if domain_hash or enumerated_H_checked else 'UNKNOWN',
                'INV_scope':'H_dom_ONLY' if inv_local is True else 'UNKNOWN',
                'EC_scope':'H_dom_ONLY' if calls_ok is True else 'UNKNOWN',
                'all_production_confinement':'REFUTED' if outside else 'UNKNOWN'}
    if requested['H_scope'] in ('ACTUAL_COMPLETE','PREDECESSOR_COMPLETE') and bound_coverage('H'):
        verified['H_scope'] = requested['H_scope']
    if requested['INV_scope']=='ACTUAL_H' and inv_local is True and bound_coverage('INV'):
        verified['INV_scope']='ACTUAL_H'
    if requested['EC_scope']=='ACTUAL_H' and calls_ok is True and bound_coverage('EC'):
        verified['EC_scope']='ACTUAL_H'
    confinement_proved = requested['all_production_confinement']=='PROVED' and bound_coverage('confinement',False)
    if confinement_proved and not outside:
        verified['all_production_confinement']='PROVED'
    local_ready = all(gates[i]['holds'] is True for i in (1,2,3,4))
    level = 'R0' if comparison else 'UNKNOWN'
    if local_ready:
        level='R1'
        if verified['H_scope'] in ('PREDECESSOR_COMPLETE','ACTUAL_COMPLETE') and verified['INV_scope']==verified['EC_scope']=='ACTUAL_H':
            level='R2'
            if verified['H_scope']=='ACTUAL_COMPLETE' and confinement_proved and not outside:
                level='R3'
    gb = comparison['gb_postcut'] if comparison else None
    primary = ('MALFORMED_STAGE' if frame is not None and frame['holds'] is False or comparison_error else
               'NOT_CASE3_STAGE' if gates[4]['holds'] is False else
               'GB_STAGE_LOCAL_HOLDS' if local_ready and gb is True else
               'BLOCK_ADMITTED' if local_ready and admitted else
               'SCFPE1_LOCAL' if local_ready and scfpe1 else
               'SCFPE2_LOCAL' if local_ready and scfpe2 else
               'ESCAPE_RAW_RELAXED' if outside else 'UNRESOLVED_STAGE_LOCAL')
    labels = ['RELAXED_GB_HOLDS' if gb else 'RELAXED_GB_FAILS'] if gb is not None else []
    for value,label in ((admitted,'RELAXED_BLOCK_ADMITTED'),(scfpe1,'RELAXED_SCFPE1'),(scfpe2,'RELAXED_SCFPE2'),
                        (bool(outside),'RELAXED_ESCAPE_RAW')):
        if value: labels.append(label)
    if primary=='UNRESOLVED_STAGE_LOCAL': labels.append('RELAXED_UNRESOLVED_LOCAL')
    labels += {'ACTUAL_COMPLETE':['SCOPE_H_COMPLETE'],'PREDECESSOR_COMPLETE':['SCOPE_PREDECESSORS_COMPLETE'],
               'ENUMERATED_ONLY':['SCOPE_H_ENUMERATED_ONLY']}.get(verified['H_scope'],[])
    for key,prefix in (('INV_scope','SCOPE_INV_'),('EC_scope','SCOPE_EC_')):
        if verified[key]!='UNKNOWN': labels.append(prefix+('ACTUAL' if verified[key]=='ACTUAL_H' else 'ENUMERATED_ONLY'))
    labels += ['PATHS_ALL_IN_Z' if all_support is True else 'PATH_SUPPORT_SCOPE_MISSING',
               'GLOBAL_CONFINEMENT_'+verified['all_production_confinement'],
               'FULL_RELEVANCE_CANDIDATE' if level=='R3' and gb is False else 'NOT_FULL_RELEVANT']
    gates.append(_scope_gate(7,'disposition',{'local_stage_ready':local_ready},
          primary_disposition=primary, scope_level=level, verified_scope=verified, labels=labels,
          full_premise_excluded_by_escape=bool(outside and confinement_proved),
          stage_local_success=bool(local_ready and (gb is True or admitted or scfpe1 or scfpe2)),
          full_scope_ready=(verified['H_scope']=='ACTUAL_COMPLETE' and verified['INV_scope']=='ACTUAL_H'
                            and verified['EC_scope']=='ACTUAL_H' and all_support is True)))
    schedule_rows = {}
    H_dom = stage.get('H_domain')
    for order in ('ORD2','SS_ORDER'):
        data=(schedules or {}).get(order)
        row={'gb4':None, 'gb4_scope':'UNKNOWN','evidence':data,
             'GB4_D':None,'schedule_conclusion':None}
        schedule_rows[order]=row
        if data is None:
            continue
        row.update(GB4_at_observed_assembly=data.get('GB4_at_observed_assembly'),
                   schedule_complete=data.get('schedule_complete'))
        if H_dom is None or data.get('final_alpha') is None:
            row['reason']='explicit finite H_domain/final_alpha not supplied'
            continue
        try:
            domain=[_word(w) for w in H_dom]
            final=_scope_assembly(data['final_alpha'])
            membership=[_first_h_membership(S,w) for w in domain]
            valid_members=all(v['status']=='MATCH' for v in membership)
            has_h=any(p[1]==S.h for p in final)
            compatible=[i for i,w in enumerate(domain) if _compatible(S,final,w)]
            literal=not has_h and not compatible
            row.update(GB4_D=literal,domain_size=len(domain),domain_membership=membership,
                       compatible_domain_indices=compatible,has_h=has_h,
                       gb4_scope='ENUMERATED_ONLY')
            hhash=hashlib.sha256(json.dumps(domain,separators=(',',':')).encode()).hexdigest()
            if verified['H_scope']=='ACTUAL_COMPLETE' and domain_hash==hhash and valid_members:
                row['gb4_scope']='ACTUAL_H'
            traces=data.get('stages')
            produced=None
            if traces is not None and all(r.get('action')=='SKIP' or 'trace' in r for r in traces):
                births=[(e['position'],e['type']) for r in traces for e in r.get('trace',[]) if e['action']=='GROW']
                if len(births)<=20000:
                    produced=validate_trace(S.physical_system,_word(births),allow_agree=False)['assembly']==final
            actual_order=data.get('order')
            order_ok=(actual_order==list(range(len(domain))) if order=='ORD2' else
                      isinstance(actual_order,list) and sorted(actual_order)==list(range(len(domain)))
                      and data.get('selector_scope',{}).get('source_status')=='SUCCESS'
                      and data.get('selector_scope',{}).get('truncated_calls') is False)
            mandatory_only=(all(r.get('action')=='SKIP' or r.get('replay_kind')=='stage_F' for r in traces)
                            if traces is not None else None)
            def selected_bound(r):
                if r.get('action')=='SKIP':
                    return True
                binding=r.get('call_binding') or {}
                origin=binding.get('certificate_source') or {}
                return (binding.get('certificate_good') is True and binding.get('selected_pair_bound') is True
                        and binding.get('original_call_recomputed') is True
                        and origin.get('status')=='MATCH' and origin.get('kind')=='RECOMPUTED_ORIGINAL_CALL'
                        and origin.get('system_id')==S.name and origin.get('full_seed')==_tiles(S.seed)
                        and bool(origin.get('Hpaths_order_sha256')))
            calls_bound=all(selected_bound(r) for r in traces) if traces is not None else None
            complete=(data.get('schedule_complete') is True and produced is True and valid_members
                      and order_ok and mandatory_only is True and calls_bound is True)
            row.update(final_assembly_produced=produced,order_verified=order_ok,selected_calls_bound=calls_bound,
                       inserted_auxiliary_admission='NOT_APPLICABLE' if mandatory_only else 'UNSUPPLIED',
                       schedule_conclusion=literal if complete else None,
                       gb4=literal if complete else None,
                       reason='literal finite-domain predicate; unfinished/unvalidated schedule conclusion remains absent')
        except (ValueError,TypeError,KeyError) as error:
            row['error']=str(error)
    gates.append(_scope_gate(8,'schedules_and_GB4',{'schedule_evidence':True if schedules else None},
                              schedules=schedule_rows,
                              gb4_scope={name:row['gb4_scope'] for name,row in schedule_rows.items()}))
    for gate in gates:
        failures.extend({'gate':gate['gate'],'field':name,'value':value}
                        for name,value in gate['checks'].items() if value is not True)
    return {'observer':'ordered-stage-scope-319-v1','gates':gates,'scope_level':level,
            'requested_scope':requested,'verified_scope':verified,'labels':labels,
            'primary_disposition':primary,'comparison':comparison,'gb_postcut':gb,
            'individual_supports':supports,'scope_failures':failures,
            'eastward_seed_hit_deletions':[
                inspect_backward_deletion(S,entry['original'],entry['certificate'],
                    sign=entry.get('sign'),source_expression=entry.get('source_expression'),
                    seed_hit=entry.get('seed_hit'),internal_computation=True)
                for entry in stage.get('backward_deletion_requests',[])],
            'eastward_seed_hit_coverage':stage.get('eastward_seed_hit_coverage','UNSUPPLIED'),
            'global_target':'UNSUPPLIED', 'universal_producer_absence':'UNSUPPLIED'}


@recorded
def inspect_backward_deletion(S, original, certificate, *, sign=None,
                              source_expression=None, seed_hit=None, fixture_test=None):
    """320 literal deletion diagnostic, not EC/history/source-grammar admission.

    Only P4/VP+ has an automatic source formula. Other leaves need an explicit
    {word, source_binding, expression} and retain UNSUPPLIED grammar admission.
    The full word is checked before truncating a successful outside prefix.
    """
    A = _word(original)
    leaf = certificate.get('leaf')
    delta = certificate.get('delta')
    result = {'leaf':leaf,'sign':sign,'seed_hit':seed_hit,
              'actual_leaf_admission':'UNSUPPLIED','source_grammar_admission':'UNSUPPLIED',
              'candidate_source':'UNSUPPLIED','candidate_word':None,
              'whole_word_position_simple':None,'seed_disjoint':None,
              'first_collision':None,'grows_from_seed':None,'first_outside':None,
              'eastward_seed_hit_applicability':None,
              'applicability_reason':'explicit ONE_SEAM/ACT_COPY source binding not supplied'}
    if isinstance(seed_hit,dict) and seed_hit.get('replay_kind') in ('ONE_SEAM','ACT_COPY') and seed_hit.get('source_binding'):
        copy_delta=seed_hit.get('copy_displacement')
        if isinstance(copy_delta,(tuple,list)) and len(copy_delta)==2 and all(type(v) is int for v in copy_delta):
            result['eastward_seed_hit_applicability'] = seed_hit.get('owner_class')=='seed' and copy_delta[0]>0
        result['applicability_reason']='explicit supplied replay kind/source binding; actual-call admission remains separate'
    if leaf=='P4' and sign in (1,'VP+') and isinstance(delta,(tuple,list)) and len(delta)==2:
        i,j=certificate.get('i'),certificate.get('j')
        if not isinstance(i,int) or not isinstance(j,int) or not 0<=i<j<len(A)-1:
            return dict(result,error='invalid original REP indices')
        dx,dy=delta
        if dx<=0 or (A[j][0][0]-A[i][0][0],A[j][0][1]-A[i][0][1]) != tuple(delta):
            return dict(result,error='eastward displacement is not the original pair displacement')
        candidate=A[:i+1]+[((x-dx,y-dy),t) for (x,y),t in A[j+1:]]
        prefix_end=i
        result.update(candidate_source='P4_ORIGINAL_BACKWARD_DELETION',
                      source_expression={'prefix_inclusive':[0,i],'suffix_inclusive':[j+1,len(A)-1],
                                         'translation':[-dx,-dy]},
                      source_binding={'original_sha256':hashlib.sha256(json.dumps(A,separators=(',',':')).encode()).hexdigest(),
                                      'i':i,'j':j,'delta':list(delta)})
    elif isinstance(source_expression,dict) and all(k in source_expression for k in ('word','source_binding','expression')):
        candidate=_word(source_expression['word'])
        prefix_end=source_expression.get('retained_prefix_end',-1)
        result.update(candidate_source='EXPLICIT_LEAF_SPECIFIC_UNADMITTED',source_expression=source_expression['expression'],
                      source_binding=source_expression['source_binding'])
    else:
        return dict(result,reason='no automatic P8a/P9 deletion formula; leaf-specific source expression required')
    seen={}; first_collision=None
    simple=True; seed_clear=True
    for index,(pos,t) in enumerate(candidate):
        if pos in S.seed:
            seed_clear=False
            if first_collision is None:
                first_collision={'index':index,'position':list(pos),'type':t,'owner_class':'seed','owner_type':S.seed[pos]}
        if pos in seen:
            simple=False
            if first_collision is None:
                owner_index,owner=seen[pos]
                first_collision={'index':index,'position':list(pos),'type':t,'owner_index':owner_index,
                      'owner_type':owner,'owner_class':'retained_source_prefix' if owner_index<=prefix_end else 'translated_source_suffix'}
        else:
            seen[pos]=(index,t)
    result.update(candidate_word=[[list(p),t] for p,t in candidate],whole_word_tiles=len(candidate),
                  whole_word_position_simple=simple,seed_disjoint=seed_clear,first_collision=first_collision)
    try:
        physical=replay_literal(S.physical_system,candidate)
        result['seed_replay_stop']=physical['stop']
        result['grows_from_seed']=len(physical['retained_word'])==len(candidate)
        result['seed_replay_trace']=physical['events']
        hit=next((e for e in physical['events'] if e['action'] in ('GROW','AGREE') and not S.inbox(tuple(e['position']))),None)
        if hit:
            result['first_outside']={'index':hit['index'],'position':list(hit['position']),'type':hit['requested_type']}
            result['first_outside_prefix']=result['candidate_word'][:hit['index']+1]
            result['first_outside_new_placements']=sum(e['action']=='GROW' for e in physical['events'] if e['index']<=hit['index'])
    except (ValueError,KeyError,TypeError) as error:
        result.update(grows_from_seed=False,error=str(error))
    return result


# ---------- Case-3 stage geometry (lattice words, loops and visibility lines) ----------
def typed_contacts(S, P, F, start=0):
    """All (a, r) with P[a] and F[r] the same positioned full tile and a >= start."""
    where = {}
    for r, (q, u) in enumerate(F):
        where.setdefault(tuple(q), []).append((r, u))
    return sorted((a, r) for a, (p, t) in enumerate(P) if a >= start
                  for r, u in where.get(tuple(p), ()) if _type_equal(S, t, u))


def contact_bigons(S, P, F, start=0):
    """Maximal runs of consecutive typed contacts and the bigon between successive runs.

    A run is a maximal set of contacts with consecutive P indices. For runs A, B
    the bigon joins the last contact (a,r) of A to the first contact (b,s) of B;
    it is FORWARD when r<s (the old word is traversed in its own direction).
    """
    runs = []
    for a, r in typed_contacts(S, P, F, start):
        if runs and a == runs[-1][-1][0] + 1:
            runs[-1].append((a, r))
        else:
            runs.append([(a, r)])
    bigons = [{'a': A[-1][0], 'r': A[-1][1], 'b': B[0][0], 's': B[0][1],
               'order': 'FORWARD' if A[-1][1] < B[0][1] else 'REVERSE'} for A, B in zip(runs, runs[1:])]
    return runs, bigons


def aligned_geometric_fork(S, P, F):
    """First geometric divergence of P[p..] and F[f..] after their lowest ell edges.

    p, f are the indices of the lowest ell crossings. delta (current) and
    delta_old are the first indices where the positions differ; the retained fork
    tile is P[delta-1]=F[delta_old-1]. With eps the sign of P's lowest ell glue,
    SIDE_FP holds when F leaves the fork on the non-priority side of P (smaller
    eps turn rank relative to the common incoming direction).
    """
    gp, gf = X.ell_glue(P, S.ell2), X.ell_glue(F, S.ell2)
    if gp is None or gf is None:
        return {'status': 'UNSUPPLIED_NO_ELL'}
    p, f = gp['index'], gf['index']
    common = (gp['y'], gp['sign'], gp['col2']) == (gf['y'], gf['sign'], gf['col2']) and all(
        P[p + n][0] == F[f + n][0] and _type_equal(S, P[p + n][1], F[f + n][1]) for n in (0, 1))
    limit = min(len(P) - p, len(F) - f)
    n = next((n for n in range(limit) if P[p + n][0] != F[f + n][0]), None)
    out = {'p': p, 'f': f, 'eps': gp['sign'], 'common_selected_edge': common}
    if n is None:
        return dict(out, status='EXHAUSTION_OR_IDENTICAL', delta=None, delta_old=None)
    delta, dold = p + n, f + n
    out.update(status='GEOMETRIC_FORK', delta=delta, delta_old=dold, fork=P[delta - 1][0])
    if delta < 2:
        return dict(out, SIDE_FP=None, side='UNSUPPLIED_NO_INCOMING')
    hin = X.heading(P[delta - 2][0], P[delta - 1][0])
    rc = X.turn_rank(hin, X.heading(P[delta - 1][0], P[delta][0]), gp['sign'])
    ro = X.turn_rank(hin, X.heading(F[dold - 1][0], F[dold][0]), gp['sign'])
    out.update(incoming=hin, current_rank=rc, old_rank=ro,
               SIDE_FP=None if ro is None or rc is None else ro < rc)
    return out


def native_loop(E, z, j):
    """The closed lattice curve of a P3 stop on the stored word's own prefix.

    If the excluded request z lands on E[c] with c <= j, the loop is
    E[c..end] closed by the geometric edge E[end] -> E[c]. Returns None when z
    has no owner in E (seed or outside stop).
    """
    owners = [c for c, (p, t) in enumerate(E) if tuple(p) == tuple(z[0])]
    if not owners:
        return None
    c = owners[0]
    vertices = [tuple(p) for p, t in E[c:]]
    closed = abs(vertices[-1][0] - vertices[0][0]) + abs(vertices[-1][1] - vertices[0][1]) == 1
    return {'owner_index': c, 'native': c <= j, 'vertices': vertices, 'closed': closed,
            'simple': closed and len(set(vertices)) == len(vertices) and len(vertices) >= 4}


def point_in_closed_curve(vertices, point):
    """'BOUNDARY', 'INSIDE' or 'OUTSIDE' for a closed polyline (even-odd rule).

    Vertices may be lattice points or half-integer points; the curve is the
    polygon through them in order, closed back to the first vertex.
    """
    x, y = point
    inside = False
    for (x1, y1), (x2, y2) in zip(vertices, vertices[1:] + vertices[:1]):
        if min(x1, x2) <= x <= max(x1, x2) and min(y1, y2) <= y <= max(y1, y2) and (x2 - x1) * (y - y1) == (y2 - y1) * (x - x1):
            return 'BOUNDARY'
        if (y1 > y) != (y2 > y) and x < x1 + (y - y1) * (x2 - x1) / (y2 - y1):
            inside = not inside
    return 'INSIDE' if inside else 'OUTSIDE'


def loop_edges_on_south_ray(vertices, col2, y):
    """Horizontal unit edges of a closed lattice loop on the open south ray x=col2/2, below y."""
    out = []
    for n, (a, b) in enumerate(zip(vertices, vertices[1:] + vertices[:1])):
        if a[1] == b[1] and a[0] + b[0] == col2 and a[1] < y:
            out.append(n)
    return out


def old_ray_crossings(P, col2, y, after, eps):
    """P edges on the open south ray of an old cutoff edge, and the LATE pairs after index `after`.

    A LATE pair is an entry crossing (direction W for eps=+1, E for eps=-1)
    followed by an exit crossing, both strictly after `after`.
    """
    rows = [{'edge': t, 'direction': d, 'y': yy, 'relation': 'BEFORE' if t < after else 'JOIN' if t == after else 'AFTER'}
            for t, c, yy, d in X.hedges(P) if c == col2 and yy < y]
    entry, leave = ('W', 'E') if eps > 0 else ('E', 'W')
    late = [r for r in rows if r['relation'] == 'AFTER']
    pairs = [[r['edge'], s['edge']] for n, r in enumerate(late) for s in late[n + 1:]
             if r['direction'] == entry and s['direction'] == leave]
    return {'crossings': rows, 'late_pairs': pairs, 'LATE': bool(pairs)}


def branch_departures(S, P, E, k, u, z, eps):
    """First and last departures of P from the installed current branch E[k+1..u-1].

    u is the replay stop (|F_P|); E[u] is the excluded request when u<|E|.
    first: end of the common run from k+1 and P's next step there; last: P's last
    visit w* of an installed branch tile v* and its next step (396.1/396.2). Each
    is OWNER_STEP (onto the excluded position), STRICT_NONPRIORITY, PRIORITY,
    or a degenerate kind. Ranks use eps turn ranks relative to the branch heading.
    """
    def nxt(v):
        return tuple(E[v + 1][0]) if v + 1 < len(E) else tuple(z[0])

    def kind(v, w):
        if w + 1 >= len(P):
            return {'kind': 'P_ENDS_ON_BRANCH'}
        step = tuple(P[w + 1][0])
        if step == nxt(v):
            return {'kind': 'OWNER_STEP' if v + 1 == u else 'CONTINUES_ALONG_BRANCH'}
        hin = X.heading(E[v - 1][0], E[v][0])
        rp, rb = X.turn_rank(hin, X.heading(E[v][0], step), eps), X.turn_rank(hin, X.heading(E[v][0], nxt(v)), eps)
        if rp is None or rb is None:
            return {'kind': 'REVERSAL', 'rank_P': rp, 'rank_branch': rb}
        return {'kind': 'STRICT_NONPRIORITY' if rp < rb else 'PRIORITY', 'rank_P': rp, 'rank_branch': rb}
    out = {'installed_branch': [k + 1, u - 1]}
    if k + 1 < len(P) and k + 1 < u and P[k + 1][0] == E[k + 1][0] and _type_equal(S, P[k + 1][1], E[k + 1][1]):
        v = k + 1
        while v + 1 < len(P) and v + 1 < u and P[v + 1][0] == E[v + 1][0] and _type_equal(S, P[v + 1][1], E[v + 1][1]):
            v += 1
        out['first'] = dict(kind(v, v), end_of_common_run=v)
    else:
        out['first'] = {'kind': 'NOT_ON_BRANCH_AT_k+1'}
    installed = {tuple(E[v][0]): v for v in range(k + 1, min(u, len(E)))}
    visits = [w for w in range(k + 1, len(P)) if tuple(P[w][0]) in installed]
    if not visits:
        out['last'] = {'kind': 'NO_BRANCH_VISIT'}
    else:
        w = max(visits); v = installed[tuple(P[w][0])]
        out['last'] = dict(kind(v, w), w_star=w, v_star=v, typed=_type_equal(S, P[w][1], E[v][1]))
    return out


def visibility_line_sides(P, p, k, points):
    """Sides of the current visibility line Gamma (417/421p) for the given points.

    Gamma = rho_ell (up to the midpoint of the selected edge P[p]P[p+1]) ++
    P[p+1..k] ++ the midpoint of the cutoff edge P[k]P[k+1] ++ rho_k (down).
    The line is closed below every point by a horizontal segment; U is the
    side containing P[k+1]. Returns {'status', 'sides': [...]} where each side
    is 'U', 'V' or 'ON'. Status NOT_SIMPLE when P[p+1..k] meets either ray.
    """
    m_ell = ((P[p][0][0] + P[p + 1][0][0]) / 2, P[p][0][1])
    m_k = ((P[k][0][0] + P[k + 1][0][0]) / 2, P[k][0][1])
    for t, c, yy, d in X.hedges(P[p + 1:k + 1]):
        if (c / 2 == m_ell[0] and yy < m_ell[1]) or (c / 2 == m_k[0] and yy < m_k[1]):
            return {'status': 'NOT_SIMPLE', 'sides': [None] * len(points)}
    ys = [q[1] for q, t in P] + [q[1] for q in points]
    bottom = min(ys) - 2
    curve = [(m_ell[0], bottom), m_ell] + [tuple(q) for q, t in P[p + 1:k + 1]] + [m_k, (m_k[0], bottom)]
    ref = point_in_closed_curve(curve, tuple(P[k + 1][0]))
    sides = []
    for q in points:
        loc = point_in_closed_curve(curve, tuple(q))
        sides.append('ON' if loc == 'BOUNDARY' else 'U' if loc == ref else 'V')
    return {'status': 'MEASURED', 'sides': sides, 'U_reference': list(P[k + 1][0])}


def pair_fields(S, path, i, j, m=None):
    """Itemised Lemma 5.8 fields of the declared pair (i, j) of `path`.

    The predicates are exactly those combined by engine.rep_pairs (same sign
    convention, ell glue and visibility test); rep_pairs lists (i, j) iff every
    value in 'fields' is True. Field names, in the order checked:
      ell_glue        path crosses the ell column (S.ell2) at all;
      horizontal      both declared edges are horizontal;
      direction_i/j   edge direction is east for sign +1, west for sign -1 (4: V+/V-);
      visible_i/j     no other edge midpoint on the open south ray (4, Definition 5.1);
      beyond_ell_i/j  sender strictly on the sign side of ell (1);
      after_ell_i/j   edge index after the lowest ell edge;
      order           i < j;
      label           equal glue label on the output side (5);
      separation      eps * dx >= 3m (2, 3);
      vertical        |dy| <= 3m (6).
    Returns {'fields': {...}, 'first_failed': name or None, 'ell': glue}."""
    m = S.m if m is None else m
    g = X.ell_glue(path, S.ell2)
    f = {'ell_glue': g is not None}
    order = ['ell_glue']
    if g is not None:
        eps = g['sign']; side = 'E' if eps > 0 else 'W'
        horiz = all(0 <= t < len(path) - 1 and path[t][0][1] == path[t + 1][0][1] for t in (i, j))
        f['horizontal'] = horiz; order.append('horizontal')
        if horiz:
            for name, t in (('i', i), ('j', j)):
                f['direction_' + name] = X.heading(path[t][0], path[t + 1][0]) == side
                f['visible_' + name] = X.visible(path, t)
                f['beyond_ell_' + name] = eps * (2 * path[t][0][0] - S.ell2) > 0
                f['after_ell_' + name] = t > g['index']
            f['order'] = i < j
            f['label'] = S.port(path[i][1], side) == S.port(path[j][1], side)
            dx = path[j][0][0] - path[i][0][0]; dy = path[j][0][1] - path[i][0][1]
            f['separation'] = eps * dx >= 3 * m
            f['vertical'] = abs(dy) <= 3 * m
            order += ['direction_i', 'direction_j', 'visible_i', 'visible_j', 'beyond_ell_i', 'beyond_ell_j',
                      'after_ell_i', 'after_ell_j', 'order', 'label', 'separation', 'vertical']
    first = next((n for n in order if not f[n]), None)
    return {'fields': f, 'first_failed': first, 'ell': g}


def ray_side_cells(path, t, lo=0, hi=None):
    """Tiles of path[lo..hi] lying immediately beside the open south ray of the
    horizontal edge path[t]path[t+1]: 'west' lists indices u with x_u = column - 1/2,
    'east' those with x_u = column + 1/2, both strictly below the edge."""
    (x, y), (xx, yy) = path[t][0], path[t + 1][0]
    if y != yy:
        raise ValueError('edge must be horizontal')
    col2 = x + xx; hi = len(path) - 1 if hi is None else hi
    west = [u for u in range(lo, hi + 1) if 2 * path[u][0][0] == col2 - 1 and path[u][0][1] < y]
    east = [u for u in range(lo, hi + 1) if 2 * path[u][0][0] == col2 + 1 and path[u][0][1] < y]
    return {'col2': col2, 'y': y, 'west': west, 'east': east}


def cutoff_column_audit(S, P, E, j, k):
    """Old cutoff E[j]E[j+1] (of the stored old word E) against the current cutoff P[k]P[k+1].

    Both edges must be horizontal. With eps the sign of P's lowest ell glue, the
    sign-priority side of a south ray is its west side for eps=+1 (east for -1).
    Reports:
      columns / equal_column / old_above: the two ray columns and heights;
      old_visible_in_E, ell_visible_in_E, current_visible_in_P, ell_visible_in_P;
      E_continuation_priority_side: indices u>j of E whose tile lies immediately on the
        sign-priority side of the old ray (x = column - eps/2, below the edge). When the old
        cutoff and the ell glue are visible in E this list is empty: such a tile lies in the
        V side of E's own line through E[j]E[j+1] (417 Claim 3.1 applied to E), while E[j+1..]
        lies in U (417 Claim 2.4 applied to E);
      fork_tile_priority_side: whether P[k] is such a tile of E[j+1..] (the fork-bridge
        placement of an equal-column cutoff);
      when the columns are equal, the old edge is an edge of P[p+1..k] and lies above the
        current one: the P[p+1..k] and P[k+1..] crossings of the open segment between the
        two midpoints, the sides (observe.visibility_line_sides) just below the old midpoint
        and just above the current midpoint, and parity_consistent (the sides differ
        exactly when the P[p+1..k] crossing count is odd).
    """
    def mid(W, t):
        (x, y), (xx, yy) = W[t][0], W[t + 1][0]
        if y != yy:
            raise ValueError('cutoff edges must be horizontal')
        return x + xx, y
    gP, gE = X.ell_glue(P, S.ell2), X.ell_glue(E, S.ell2)
    if gP is None:
        return {'status': 'UNSUPPLIED_NO_ELL'}
    eps = gP['sign']
    (co, yo), (ck, yk) = mid(E, j), mid(P, k)
    out = {'status': 'MEASURED', 'eps': eps, 'old_col2': co, 'old_y': yo, 'current_col2': ck, 'current_y': yk,
           'equal_column': co == ck, 'old_above': yo > yk,
           'old_visible_in_E': X.visible(E, j), 'ell_visible_in_E': gE is not None and X.visible(E, gE['index']),
           'current_visible_in_P': X.visible(P, k), 'ell_visible_in_P': X.visible(P, gP['index'])}
    cells = ray_side_cells(E, j, lo=j + 1)
    side = 'west' if eps > 0 else 'east'
    out['E_continuation_priority_side'] = cells[side]
    out['fork_tile_priority_side'] = any(tuple(E[u][0]) == tuple(P[k][0]) for u in cells[side])
    t_old = next((t for t in range(len(P) - 1) if tuple(P[t][0]) == tuple(E[j][0]) and tuple(P[t + 1][0]) == tuple(E[j + 1][0])), None)
    out['old_edge_index_in_P'] = t_old
    p = gP['index']
    if co == ck and yo > yk and t_old is not None and p < t_old < k:
        pre = [t for t, c, yy, d in X.hedges(P) if c == co and yk < yy < yo and p + 1 <= t and t + 1 <= k]
        post = [t for t, c, yy, d in X.hedges(P) if c == co and yk < yy < yo and t > k]
        pts = [(co / 2, yo - 0.25), (co / 2, yk + 0.25)]
        s = visibility_line_sides(P, p, k, pts)
        out['segment'] = {'prefix_crossings': pre, 'suffix_crossings': post, 'sides_below_old_above_current': s['sides'],
                          'line_status': s['status'],
                          'parity_consistent': None if s['status'] != 'MEASURED' else (s['sides'][0] != s['sides'][1]) == (len(pre) % 2 == 1)}
    return out
