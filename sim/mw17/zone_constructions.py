"""Geometric enlargements of frozen folded targets; no admission by recipe.

Only horizontal bonds are subdivided. Intermediate types are keyed by the
original glue, so repeated ports retain their translation mechanism. The true
zone is never used as an attachment wall. These are rejection/search inputs,
not certified simulators or Case 3 examples.
"""
import copy
import json
from pathlib import Path

from . import engine, harness, observe
from .frozen_adapter import convert_frozen


def enlarge_frozen(source, m, *, stretch=None, ell2=3, arm_multiplier=10, N=None):
    """Return a native JSON candidate and its explicit transformation.

    N=arm_multiplier*K uses the FINAL full-row inventory; ell2 is deliberately
    relaxed. North-only terminal caps are extended to h=10m. No bound is moved
    to accommodate a path, and the original sparse inventory is not mutated.
    """
    if type(m) is not int or m < 8:
        raise ValueError('construction requires integer m >= 8')
    stretch = (3*m+9)//10 if stretch is None else stretch
    if type(stretch) is not int or stretch < 1:
        raise ValueError('stretch must be a positive integer')
    if type(arm_multiplier) is not int or arm_multiplier < 1:
        raise ValueError('arm multiplier must be positive')
    original = convert_frozen(source).legacy
    rows = copy.deepcopy(original['types'])
    # A label occurring on horizontal faces must not also bind vertical faces:
    # otherwise subdividing only its horizontal bonds changes the mechanism.
    horizontal = {r[d] for r in rows.values() for d in (1,3) if r[d] is not None}
    vertical = {r[d] for r in rows.values() for d in (0,2) if r[d] is not None}
    if horizontal & vertical:
        raise ValueError('mixed-axis label cannot be horizontally subdivided')
    if any(n.startswith('__zc_') for n in rows):
        raise ValueError('reserved intermediate type prefix')
    if any(str(v).startswith('__zc_') for r in rows.values() for v in r if v is not None):
        raise ValueError('reserved glue prefix')
    bonds = {}
    for number, label in enumerate(sorted(horizontal)):
        labels = [f'__zc_b{number}_{k}' for k in range(stretch)]
        bonds[label] = labels
        for k in range(stretch-1):
            rows[f'__zc_x{number}_{k}'] = [None, labels[k+1], None, labels[k]]
    for name in original['types']:
        row = rows[name]
        if row[1] is not None:
            row[1] = bonds[row[1]][0]
        if row[3] is not None:
            row[3] = bonds[row[3]][-1]
    shift = m-1
    extension = 10*m - (source['frame']['h'] + shift)
    if extension < 0:
        raise ValueError('source endpoint exceeds new first-h line')
    tips = [n for n,r in original['types'].items()
            if r[2] is not None and all(r[d] is None for d in (0,1,3))]
    tails = {}
    for number, tip in enumerate(tips):
        names = []
        for k in range(extension):
            name = f'__zc_tip{number}_{k}'
            incoming = f'__zc_t{number}_{k}'
            outgoing = f'__zc_t{number}_{k+1}' if k+1 < extension else None
            rows[name] = [outgoing, None, incoming, None]
            names.append(name)
        if names:
            rows[tip][0] = f'__zc_t{number}_0'
        tails[tip] = names
    seed = {f'{int(p.split(",")[0])*stretch},{int(p.split(",")[1])+shift}':t
            for p,t in original['seed'].items()}
    K = len({tuple(r) for r in rows.values()})
    arm_N = arm_multiplier*K if N is None else N
    if type(arm_N) is not int or arm_N < 1:
        raise ValueError('N must be a positive integer')
    d = {'name':f'zone-folded-m{m}-s{stretch}', 'types':rows, 'seed':seed,
         'rank':{n:k for k,n in enumerate(rows)}, 'h':10*m, 'm':m, 'ell2':ell2,
         'zone':{'kind':'flippedL','m':m,'N':arm_N},
         'generator':{'family':'zone-folded-horizontal-subdivision',
                      'source_case':source.get('case'), 'relaxed_ell':True,
                      'N_rule':f'{arm_multiplier}K' if N is None else 'explicit',
                      'paper_N_equals_10K':arm_N==10*K, 'simulator_relation':'UNVERIFIED'}}
    return d, {'stretch':stretch, 'y_shift':shift, 'bonds':bonds,
               'horizontal_labels':sorted(horizontal), 'tails':tails,
               'source_types':original['types']}


def transform_word(word, transformation):
    """Transform an actual positioned source word, preserving edge orientation."""
    s, shift = transformation['stretch'], transformation['y_shift']
    labels = transformation['horizontal_labels']
    indices = {v:k for k,v in enumerate(labels)}
    result = []
    for index, (p,t) in enumerate(word):
        result.append(((p[0]*s,p[1]+shift),t))
        if index+1 == len(word):
            continue
        q,u = word[index+1]
        dx,dy = q[0]-p[0],q[1]-p[1]
        if abs(dx)+abs(dy) != 1:
            raise ValueError('source word has nonunit edge')
        if dx:
            label = transformation['source_types'][t][1 if dx>0 else 3]
            number = indices[label]
            for step in range(1,s):
                k = step-1 if dx>0 else s-step-1
                result.append(((p[0]*s+dx*step,p[1]+shift), f'__zc_x{number}_{k}'))
    if word:
        p,t = word[-1]
        for k,name in enumerate(transformation['tails'].get(t, []),1):
            result.append(((p[0]*s,p[1]+shift+k),name))
    return result


def replay_exit(description, word, *, seed_parent):
    """Cheap exact positive-simple witness replay, including its first exit."""
    S = harness.from_json(description)
    parent = (tuple(seed_parent[0]),seed_parent[1])
    if S.seed.get(parent[0]) != parent[1]:
        return {'legal':False,'reason':'seed parent absent'}
    used = set(S.seed)
    first = None
    previous = parent
    for k,node in enumerate(word):
        p,t = tuple(node[0]),node[1]
        if p in used or (p,t) not in list(S.successors(previous)):
            return {'legal':False,'reason':'nonpositive or repeated placement','index':k}
        used.add(p)
        if first is None and not S.inbox(p):
            first = {'index':k,'node':(p,t)}
        previous = (p,t)
    return {'legal':True,'first_exit':first,'zone_confinement':False if first else None,
            'endpoint_h':bool(word and word[-1][0][1]==S.h)}


def construction_pilot(source, m, *, stretch=None, census_cap=10000, N=None):
    """Bounded SOURCE census and exact transformed witness/pair checks only.

    This deliberately does not enumerate the enlarged population or select
    Lemma 5.10 calls. Pair counts concern actual source-derived first-h words.
    """
    original = convert_frozen(source).engine_system()
    H,_,_,prefixes,_ = original.census(cap=census_cap,stop_on_zone_exit=False)
    d,tr = enlarge_frozen(source,m,stretch=stretch,N=N)
    S = harness.from_json(d)
    words = []
    for member in H:
        sp = member['seed_parent']
        P = transform_word([(sp,original.seed[sp])]+member['path'],tr)[1:]
        parent = ((sp[0]*tr['stretch'],sp[1]+tr['y_shift']),original.seed[sp])
        replay = replay_exit(d,P,seed_parent=parent)
        pairs,g = engine.rep_pairs(S,P,m)
        words.append({'source_length':len(member['path']),'length':len(P),
                      'word':P,'seed_parent':parent,
                      'replay':replay,'visible_crossing':g,'REP_count':len(pairs),
                      'pair_checks':[observe.pair_fields(S,P,p['i'],p['j']) for p in pairs]})
    return {'description':d,'m':m,'stretch':tr['stretch'],
            'source_census_prefixes':prefixes,'source_H_count':len(H),
            'source_derived_words':words,'enlarged_H_complete':False,
            'global_status':'REJECTED' if any(w['replay'].get('first_exit') for w in words) else 'UNKNOWN',
            'full_frame':observe.frame_checks(d),
            'target_activated':'UNMEASURED'}


def main():
    import argparse
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('source',type=Path)
    ap.add_argument('--m',type=int,nargs='+',default=[8,12,16])
    ap.add_argument('--stretch',type=int)
    ap.add_argument('--zone-mode',choices=['paper','endpoint'],default='paper')
    ap.add_argument('--output',type=Path,required=True)
    args = ap.parse_args()
    source = json.loads(args.source.read_text())
    result = []
    for m in args.m:
        stretch = args.stretch or (3*m+9)//10
        N = (32*stretch)//m if args.zone_mode=='endpoint' else None
        result.append(construction_pilot(source,m,stretch=stretch,N=N))
    args.output.write_text(json.dumps(result,indent=2)+'\n')


if __name__ == '__main__':
    main()
