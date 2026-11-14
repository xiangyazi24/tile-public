"""Exact finite H/H and declared frozen-prefix/H splice closure.

Matching-run reduction is exact: if X[i]=Y[j] and X[i+1]=Y[j+1] as
positioned full tiles, X[:i+1]+Y[j+1:] equals X[:i+2]+Y[j+2:].
Repeatedly advancing therefore produces the same word at the run end. We count
EVERY contact but materialize only those ends and deduplicate complete words.
No closure under other prefixes, actual H, or endogenous histories is asserted.
"""
from collections import Counter
import time
from ..core import validate_word
from ..results import digest
from . import engine,observe


def admit(S,word,*,prefix=False):
    word=list(word);positions=[p for p,t in word]
    checks={'nonempty':bool(word),'inventory':all(t in S.types for p,t in word),
            'simple':len(set(positions))==len(positions),'seed_clear':all(p not in S.seed for p in positions)}
    if not all(checks.values()):return {'admitted':False,'checks':checks,'first_failure':next(k for k,v in checks.items() if not v)}
    checks['positive']=all(S.bonds(a,b) for a,b in zip(word,word[1:]))
    parents=[node for node in S.seed.items() if S.bonds(node,word[0])]
    checks['seed_anchored']=bool(parents)
    checks['height']=all(p[1]!=S.h for p in positions) if prefix else positions[-1][1]==S.h and all(p[1]!=S.h for p in positions[:-1])
    if all(checks.values()):
        try:validate_word(S.physical_system,parents[0],word);checks['core_path']=True
        except (ValueError,KeyError,TypeError):checks['core_path']=False
    return {'admitted':all(checks.values()),'checks':checks,
            'first_failure':next((k for k,v in checks.items() if not v),None),
            'in_zone':all(S.inbox(p) for p in positions)}


def pass_outputs(S,domain,*,prefixes=(),validation_cache=None):
    """One snapshot pass. Inputs are (label, tuple(word)); return exact sets."""
    profiles={t:tuple(S.types[t][d] for d in 'NESW') for t in S.types}
    key=lambda node:(node[0],profiles[node[1]])
    validation_cache={} if validation_cache is None else validation_cache
    def operator(lefts,name):
        raw={};contacts=ends=0
        for lid,X in lefts:
            for rid,Y in domain:
                index={key(node):j for j,node in enumerate(Y)}
                for i,node in enumerate(X):
                    j=index.get(key(node))
                    if j is None:continue
                    contacts+=1
                    if i+1<len(X) and j+1<len(Y) and key(X[i+1])==key(Y[j+1]):continue
                    ends+=1;word=X[:i+1]+Y[j+1:]
                    if word in raw:raw[word]['derivation_count']+=1;continue
                    proof={'operator':name,'left':lid,'right':rid,'left_index':i,'right_index':j,
                           'contact':node,'word_sha256':digest(word)}
                    raw[word]={'first_derivation':proof,'derivation_count':1}
        admitted={};rejected=Counter()
        for word,derivation in raw.items():
            if word not in validation_cache:validation_cache[word]=admit(S,word)
            validation=validation_cache[word]
            if validation['admitted']:admitted[word]=derivation
            else:rejected[validation['first_failure']]+=1
        return {'ordered_pairs':len(lefts)*len(domain),'typed_contacts':contacts,'matching_run_ends':ends,
                'unique_raw_outputs':len(raw),'unique_admitted_outputs':len(admitted),
                'unique_invalid_outputs':len(raw)-len(admitted),'invalid_first_failures':dict(rejected)},admitted
    hstats,h=operator(domain,'H/H');istats,i=operator(prefixes,'FROZEN_PREFIX/H')
    return {'H/H':hstats,'FROZEN_PREFIX/H':istats,'operator_output_overlap':len(h.keys()&i.keys())},h,i


def close(S,initial,*,prefixes=None,word_cap=64,round_cap=64,seconds=60):
    """Least fixed point if COMPLETE; caps retain a partial domain as UNKNOWN."""
    started=time.process_time();domain={};proofs={};validation={}
    if len({tuple(S.types[t][d] for d in 'NESW') for t in S.types})!=len(S.types):
        return {'status':'UNSUPPLIED','reason':'noninjective symbolic identity requires explicit normalization'}
    for label,word in initial.items():
        word=tuple((tuple(p),t) for p,t in word);validation[word]=admit(S,word)
        if not validation[word]['admitted']:raise ValueError('invalid initial path '+label+': '+str(validation[word]))
        domain.setdefault(word,label)
    frozen=[]
    for label,word in (prefixes or {}).items():
        word=tuple((tuple(p),t) for p,t in word)
        if not admit(S,word,prefix=True)['admitted']:raise ValueError('invalid declared frozen prefix '+label)
        frozen.append((label,word))
    rounds=[];status='UNKNOWN';reason='ROUND_CAP'
    if len(domain)>word_cap:
        reason='INITIAL_WORD_CAP'
    for r in range(round_cap if len(domain)<=word_cap else 0):
        if time.process_time()-started>=seconds:reason='CPU_CAP';break
        snapshot=[(label,word) for word,label in domain.items()]
        stats,h,i=pass_outputs(S,snapshot,prefixes=frozen,validation_cache=validation)
        stats.update(round=r,input_words=len(snapshot));additions={}
        for name,outputs in (('H/H',h),('FROZEN_PREFIX/H',i)):
            added=0
            for word,proof in outputs.items():
                if word in domain:continue
                if len(domain)>=word_cap:reason='WORD_CAP';break
                serial=len(domain);label='C'+str(serial)
                while label in domain.values():serial+=1;label='C'+str(serial)
                domain[word]=label;proofs[label]=proof;added+=1
            stats[name]['new_additions']=added;additions[name]=added
        rounds.append(stats)
        if len(domain)>=word_cap and any(word not in domain for word in h.keys()|i.keys()):reason='WORD_CAP';break
        if not sum(additions.values()):status='COMPLETE';reason=None;break
    return {'status':status,'cap_reason':reason,'scope':'least finite closure of listed H and declared frozen prefix inventory only',
        'words':{label:list(word) for word,label in domain.items()},'word_sha256':{label:digest(word) for word,label in domain.items()},
        'derivations':proofs,'rounds':rounds,'word_count':len(domain),
        'caps':{'words':word_cap,'rounds':round_cap,'CPU_seconds':seconds,
                'CPU_check_scope':'between snapshot passes; caller supplies hard outer CPU/RSS cap'},'cpu_seconds':time.process_time()-started,
        'prefix_inventory':{label:{'word_sha256':digest(word),'tiles':len(word),'scope':'historical frozen generator, not newly installed'} for label,word in frozen}}


def contact_order(S,O,P,F,cutoff,*,anchor=None):
    """K3 against complete ORIGINAL O; inherited anchors are never recomputed silently."""
    if anchor is None:
        agreements=[(a,r) for a,node in enumerate(P) for r,other in enumerate(F)
                    if node[0]==other[0] and observe._type_equal(S,node[1],other[1])]
        if not agreements:return {'status':'UNSUPPLIED','reason':'no positioned full-tile P/F contact'}
        a,r=max(agreements)
    else:a,r=anchor
    typed=[];wrong=[];original_positions={}
    for m,node in enumerate(O):original_positions.setdefault(node[0],[]).append((m,node[1]))
    for n,(pos,t) in enumerate(P):
        if n<=a:continue
        for m,u in original_positions.get(pos,[]):
            row={'current_index':n,'original_index':m,'tail_offset':n-(a+1),
                 'corresponding_splice_index':r+(n-a),'position':pos,'current_type':t,'original_type':u}
            (typed if observe._type_equal(S,t,u) else wrong).append(row)
    col=O[cutoff][0][0]+O[cutoff+1][0][0];height=O[cutoff][0][1]
    hits=[n for n in engine.ray_hit(col,height,P) if n>=a]
    hider=None if not hits else {'current_edge_index':min(hits),'corresponding_splice_edge_index':r+(min(hits)-a),
                               'endpoints':P[min(hits):min(hits)+2],
                               'height':P[min(hits)][0][1],'direction':engine.heading(P[min(hits)][0],P[min(hits)+1][0])}
    first=typed[0] if typed else None
    return {'status':'MEASURED','a_star':a,'r_star':r,'old_cutoff':cutoff,
            'first_typed_original_contact_after_a':first,'wrong_type_original_meetings_after_a':wrong,
            'first_old_cutoff_hider':hider,'all_hider_indices':hits,
            'typed_contact_vs_first_hider':None if first is None or hider is None else
                'BEFORE' if first['current_index']<hider['current_edge_index'] else 'AT' if first['current_index']==hider['current_edge_index'] else 'AFTER',
            'scope':'literal contact order; original-stage inherited anchor if supplied, not a new qualifying stage'}


def word_pieces(S,W,named):
    """Decompose W into maximal runs of consecutive tiles of the named words.

    named is an ordered {label: word}; a positioned full tile of W is attributed
    to the first label containing it. A run continues while the source index
    moves by a constant +-1 step. Tiles in no named word form NEW runs.
    Returns [(label, first_index, last_index)], with None indices for NEW.
    """
    profile=lambda t:tuple(S.types[t][d] for d in 'NESW')
    keys={label:{(tuple(p),profile(t)):n for n,(p,t) in enumerate(A)} for label,A in named.items()}
    runs=[]
    for p,t in W:
        node=(tuple(p),profile(t))
        hit=next(((label,keys[label][node]) for label in named if node in keys[label]),('NEW',None))
        if runs and hit[0]!='NEW' and runs[-1][0]==hit[0]:
            step=hit[1]-runs[-1][2]
            if abs(step)==1 and (runs[-1][3]==0 or step==runs[-1][3]):
                runs[-1][2]=hit[1];runs[-1][3]=step;continue
        if runs and hit[0]=='NEW'==runs[-1][0]:
            runs[-1][4]+=1;continue
        runs.append([hit[0],hit[1],hit[1],0,1])
    return [(label,a,b) for label,a,b,step,count in runs]


def splice_form(pieces,fork):
    """Name the T1 form of a splice word from its piece list (labels from stage_named_words).

    fork is the current index delta-1 of the retained fork tile: a leading P
    piece ending at or before it is the common rooted prefix.
    """
    labels=[label for label,a,b in pieces]
    if any(label.startswith('shift:') for label in labels):return 'PERIOD_SHIFT'
    if any(label.startswith('history:') for label in labels):return 'OWNER_HISTORY_SPLICE'
    body=[(label,a,b) for label,a,b in pieces]
    if body and body[0][0]=='P' and body[0][2] is not None and body[0][2]<=fork:body[0]=('ROOT',)+body[0][1:]
    core=[label for label,a,b in body]
    if 'NEW' in core:return 'OTHER_WITH_NEW_TILES'
    old=[n for n,label in enumerate(core) if label in ('F_O','O')]
    if old and 'P' in core[:old[0]] and 'P' in core[old[-1]+1:]:return 'TWO_CONTACT_LENS'
    if old and 'P' in core[old[-1]+1:]:return 'ONE_CONTACT_SPLICE'
    if any(label.startswith('F_P') or label=='E_P' for label in core):return 'CURRENT_BRANCH_SPLICE'
    return 'OTHER'


def two_contact_lenses(S,P,F,contacts,alpha):
    """Every lens B=P[0..a] ++ F[r+1..s-1] (or its reverse) ++ P[b..] between typed contacts.

    contacts are (P index, F index) pairs, increasing in P. Each admitted lens
    records Compat(B, alpha), whether B precedes P in engine.order_H, and its
    Lemma 5.8 catalogue size.
    """
    rows=[]
    for n,(a,r) in enumerate(contacts):
        for b,s in contacts[n+1:]:
            if b<=a+1 and abs(s-r)==1:continue
            middle=F[r+1:s] if r<s else list(reversed(F[s+1:r]))
            B=P[:a+1]+middle+P[b:]
            if [(tuple(p),t) for p,t in B]==[(tuple(p),t) for p,t in P]:continue
            checked=admit(S,B);row={'a':a,'r':r,'b':b,'s':s,'old_order':'FORWARD' if r<s else 'REVERSE',
                                   'admitted':checked['admitted'],'first_failure':checked['first_failure']}
            if checked['admitted']:
                row.update(compatible=observe._compatible(S,alpha,B),
                           precedes_P=[m for m,A,g in engine.order_H(S,[{'path':B},{'path':P}])][0]==0,
                           in_zone=checked['in_zone'],catalog=len(engine.rep_pairs(S,B,S.m)[0]))
            rows.append(row)
    return rows


def period_shift_splices(S,P,shift,*,start=0,rejoin_cap=3,word_cap=200,seconds=None):
    """Two-seam shortcuts of P through its own translate T = P - shift (405 PERIOD-SHIFT form).

    A first seam is a typed agreement P[a] = T[b] with b > a >= start (P repeats the
    tile P[a] at P[b] = P[a] + shift); the word then follows T[b+1..] until T[c]
    agrees with a later tile P[d], d > a (second seam), and continues with P[d+1..].
    Up to rejoin_cap second seams are tried per first seam. Every returned word is
    admitted by `admit` (positive, simple, seed-anchored, first-h); the caller tests
    order and compatibility. Returns (words with seam data, number of first seams,
    capped), capped True when the optional CPU budget `seconds` stopped the scan.
    """
    started=time.process_time()
    profile=lambda t:tuple(S.types[t][d] for d in 'NESW')
    dx,dy=shift
    T=[((p[0]-dx,p[1]-dy),t) for p,t in P]
    Tindex={(tuple(p),profile(t)):b for b,(p,t) in enumerate(T)}
    Pindex={(tuple(p),profile(t)):d for d,(p,t) in enumerate(P)}
    out=[];seen=set();first=0
    for a in range(start,len(P)):
        if seconds is not None and time.process_time()-started>seconds:return out,first,True
        b=Tindex.get((tuple(P[a][0]),profile(P[a][1])))
        if b is None or b<=a:continue
        first+=1;rejoins=0
        for c in range(b+1,len(T)):
            d=Pindex.get((tuple(T[c][0]),profile(T[c][1])))
            if d is None or d<=a:continue
            W=P[:a+1]+T[b+1:c+1]+P[d+1:]
            key=tuple((tuple(p),profile(t)) for p,t in W)
            rejoins+=1
            if key==tuple((tuple(p),profile(t)) for p,t in P):continue
            if key not in seen:
                seen.add(key);checked=admit(S,W)
                if checked['admitted']:
                    out.append({'word':W,'first_seam':[a,b],'second_seam':[c,d],'in_zone':checked['in_zone']})
                    if len(out)>=word_cap:return out,first,False
            if rejoins>=rejoin_cap:break
    return out,first,False
