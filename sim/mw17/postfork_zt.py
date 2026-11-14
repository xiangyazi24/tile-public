"""Fixed post-fork completions; native/REP failures stop actual admission.

Face unification compiles declared positive path edges, not attachment legality.
All scientific decisions use the existing core and MW17 routines. A formal
pump diagnostic on a failed REP is never a raw Lemma-5.10 call.
"""
import argparse
import hashlib
import json
from pathlib import Path
import signal
import subprocess
import sys
import time
if __package__ in (None,''):
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]));__package__='sim.mw17'
from . import engine,hosts,observe,ord2,shift4_zs,shift4_audit_zs as audit,splice_closure
from .east_preflight_zs2 import expand
from . import rep_choice_zo3 as choices
from ..core import replay_literal
from ..results import digest,snapshot


def build(base,recipe):
    """Compile only declared T/portal identifications and repeated b labels."""
    if recipe['waypoints'] is None:return dict(base)
    O=hosts._word(base['paths']['O']);baseP=hosts._word(base['paths']['P'])
    end=next(n for n,node in enumerate(baseP) if node[0]==(8,0))
    P=baseP[:end+1]+[(p,'Portal' if p==(11,-1) else 'ZT'+str(n)) for n,p in enumerate(expand(recipe['waypoints'])[1:])]
    identities={tuple(r['current']):next(t for p,t in O if p==tuple(r['old_native'])) for r in recipe.get('typed_identifications',[])}
    P=[(p,identities.get(p,t)) for p,t in P]
    seed=hosts._word(base['seed']);names=list(dict.fromkeys(t for p,t in seed+O+P))
    parent={(t,s):(t,s) for t in names for s in range(4)};used=set()
    def find(x):
        while parent[x]!=x:parent[x]=parent[parent[x]];x=parent[x]
        return x
    def union(a,b):
        a,b=find(a),find(b)
        if a!=b:parent[b]=a
    for word in (seed+O,seed+P):
        for a,b in zip(word,word[1:]):
            d='NESW'.index(engine.heading(a[0],b[0]));faces=((a[1],d),(b[1],(d+2)%4))
            union(*faces);used.update(faces)
    named=[(('T',3),'a'),(('T',2),'s'),(('T',1),'e'),(('Portal',0),'portal-entry'),(('Portal',2),'portal-exit')]
    senders=[tuple(p) for p in recipe.get('senders',((10,-3),(16,-3)))]
    for pos in senders:
        named.append(((next(t for p,t in P if p==pos),1),'b'))
    for pos in recipe.get('extra_named_old_edges',[]):
        named.append(((next(t for p,t in O if p==tuple(pos)),1),'b'))
    labels={}
    for face,label in named:
        root=find(face)
        if root in labels and labels[root]!=label:raise ValueError('inconsistent declared face names')
        labels[root]=label;used.add(face)
    rows={t:[None]*4 for t in names}
    for t in names:
        for s in range(4):
            if (t,s) in used:
                root=find((t,s));labels.setdefault(root,'zt-private-'+str(len(labels)));rows[t][s]=labels[root]
    triple=lambda word:[[p[0],p[1],t] for p,t in word]
    case=dict(base);case.update(id='POSTFORK-'+recipe['id'],table_NESW=rows,rank={t:n for n,t in enumerate(names)},
        K=len({tuple(row) for row in rows.values()}),paths={'O':triple(O),'P':triple(P)},
        displayed_first_h_words={'old':triple(O),'current':triple(P)},recipe=recipe)
    i,j=[next(n for n,node in enumerate(P) if node[0]==p) for p in senders]
    case['designated_pairs']={'old':base['designated_pairs']['old'],'current':{'i':i,'j':j,'delta':list(engine.sub(senders[1],senders[0]))}}
    return case


def aligned(S,P,F):
    """Independent geometric and positioned-fulltype differences after ell."""
    gp,gf=engine.ell_glue(P,S.ell2),engine.ell_glue(F,S.ell2)
    if gp is None or gf is None:return {'status':'UNSUPPLIED_NO_ELL','delta':None}
    p,f=gp['index'],gf['index'];limit=min(len(P)-p,len(F)-f)
    geom=next((n for n in range(limit) if P[p+n][0]!=F[f+n][0]),None)
    full=next((n for n in range(limit) if P[p+n][0]!=F[f+n][0] or not observe._type_equal(S,P[p+n][1],F[f+n][1])),None)
    return {'p':p,'f':f,'delta':None if geom is None else p+geom,'older_geometric_index':None if geom is None else f+geom,
        'first_fulltype_difference':None if full is None else [p+full,f+full],
        'status':'GEOMETRIC_DIFFERENCE' if geom is not None else 'EXHAUSTION_OR_IDENTICAL'}


def pump_stop(S,P,pair,F,*,limit=20000):
    """P3 POSITION stop, separate from historical fulltype wrong ownership."""
    i,j=pair['i'],pair['j'];word=list(P[:j+1]);used={p:n for n,(p,t) in enumerate(word)}
    for n in range(j+1,limit):
        node=engine.pump_word(P,i,j,n);pos,t=node
        own=used.get(pos);old=[r for r,(q,u) in enumerate(F) if q==pos]
        kind='SEED' if pos in S.seed else 'OWN_NATIVE_PREFIX' if own is not None and own<=j else 'EARLIER_PUMP_COPY' if own is not None else 'ESCAPE' if not S.inbox(pos) else 'REACHES_H' if pos[1]==S.h else None
        if kind:
            return {'status':'MEASURED','kind':kind,'proposal':node,'pump_index':n,'own_index':own,
                'old_F_indices':old,'old_F_fulltype_agreements':[r for r in old if observe._type_equal(S,t,F[r][1])],
                'P_native_indices':[a for a,(q,u) in enumerate(P) if q==pos],'word':word}
        word.append(node);used[pos]=n
    return {'status':'UNKNOWN_WORD_CAP','word':word}


def interval_membership(P,pos,delta,cutoff):
    indices=[a for a,(p,t) in enumerate(P) if p==pos]
    return {'interval':None if delta is None or cutoff is None else [delta-1,cutoff],
        'P_indices':indices,'relations':None if delta is None or cutoff is None else
            [{'index':a,'relation':'BEFORE' if a<delta-1 else 'AFTER' if a>cutoff else 'INSIDE'} for a in indices],
        'scope':'native P indices; absent position means no native-segment membership'}


def aggregate_status(rows,expected):
    return 'MEASURED_FINITE_ATTEMPTS' if len(rows)==expected and not any(r['status'].startswith('UNKNOWN') for r in rows) else 'UNKNOWN_INCOMPLETE_ATTEMPTS'


def attempt(case,*,deadline):
    S=shift4_zs.system(case);O,P=(hosts._word(case['paths'][k]) for k in ('O','P'));pairs=case['designated_pairs']
    out={'id':case['id'],'model':case,'domain_scope':'LOCAL_LISTED_H2; not actual H',
        'fields':{k:None for k in ('old_P4_good','old_full_replay','old_blocks_O','P_compatible',
            'postfork_actual_cutoff','stored_current_conflicts_old_F','current_good_enclosing')},
        'calls':{},'actual_cutoff':None,'alignment':{'status':'UNSUPPLIED','delta':None},
        'all_target_fields':None,'closure_stage_status':'NOT_ACTIVATED'}
    native={k:{'native':hosts.native_validation(S,A),'first_h':observe._first_h_membership(S,A),'in_zone':all(S.inbox(p) for p,t in A)} for k,A in (('O',O),('P',P))}
    out['native']=native
    out['position_repeats']={k:[{'first':a,'later':b,'position':pos} for b,(pos,t) in enumerate(A) for a,(q,u) in enumerate(A[:b]) if pos==q] for k,A in (('O',O),('P',P))}
    if not all(v['native']['status']=='MATCH' and v['first_h']['status']=='MATCH' and v['in_zone'] for v in native.values()):
        out['unadmitted_formal_current_six_properties']=choices.six_properties(S,P,pairs['current'])
        out['unadmitted_formal_scope']='geometry on literal invalid word only; not an actual REP or call'
        out.update(status='REJECTED_NATIVE_WORD',first_failure='NATIVE');return out
    oldlegal=choices.six_properties(S,O,pairs['old']);out['old_REP']=oldlegal
    if not oldlegal['legal']:out.update(status='REJECTED_OLD_REP',first_failure='OLD_REP');return out
    old,bound=choices.call_with_bounds(S,[O,P],O,pairs['old']);out['calls']['old']={'certificate':old,'bound':bound}
    if hosts.classify_call(old)=='CAPPED_UNKNOWN':out.update(status='UNKNOWN_OLD_CALL_CAP');return out
    out['fields']['old_P4_good']=old.get('leaf')=='P4' and ord2.good(old)
    if not out['fields']['old_P4_good']:out.update(status='OLD_CALL_NOT_REQUIRED_P4',first_failure='OLD_CALL');return out
    if hosts.native_validation(S,old['E'])['status']!='MATCH':out.update(status='UNKNOWN_INVALID_OLD_REFERENCE');return out
    replay=replay_literal(S.physical_system,old['E']);F=replay['retained_word'];alpha=replay['assembly']
    out['old_replay']=replay;out['fields'].update(old_full_replay=replay['stop'] is None,old_blocks_O=not observe._compatible(S,alpha,O),P_compatible=observe._compatible(S,alpha,P))
    position=aligned(S,P,F);out['alignment']=position
    out['alignment']['K_O']=None if 'p' not in position else position['p']+old['k']-position['f']
    diagnostic=pump_stop(S,P,pairs['current'],F);out['formal_P3_diagnostic']=diagnostic
    out['formal_P3_diagnostic']['scope']='literal period only until current REP validated; seed/native/copy stop excludes old_F as P3 blocker'
    diagnostic['historical_replay']=replay_literal(S.physical_system,diagnostic['word'],initial=alpha)
    diagnostic['tested_j_membership']=None if diagnostic.get('proposal') is None else interval_membership(P,diagnostic['proposal'][0],position.get('delta'),pairs['current']['j'])
    diagnostic['tested_j_scope']='tested REP j only, not the returned actual k_P'
    historical_stop=diagnostic['historical_replay']['stop']
    if historical_stop:
        pos=historical_stop['position'];old_indices=[r for r,(p,t) in enumerate(F) if p==pos]
        diagnostic['historical_stop']={'action':historical_stop['action'],'position':pos,
            'request_index':historical_stop['index'],'old_F_indices':old_indices,
            'P_native_indices':[n for n,(p,t) in enumerate(P) if p==pos],
            'tested_j_membership':interval_membership(P,pos,position.get('delta'),pairs['current']['j']),
            'owner_scope':'SEED' if pos in S.seed else 'OLD_F' if old_indices else 'CURRENT_REPLAY_BIRTH',
            'actual_k_P':'UNSUPPLIED_UNTIL_ACTUAL_CURRENT_CALL'}
    else:diagnostic['historical_stop']=None
    if diagnostic['status'].startswith('UNKNOWN'):out.update(status='UNKNOWN_FORMAL_PUMP_CAP');return out
    legal=choices.six_properties(S,P,pairs['current']);out['current_REP']=legal
    diagnostic['admission_scope']='VALID_REP_LITERAL_P3_REPLAY' if legal['legal'] else 'UNADMITTED_FORMAL_REPLAY_CURRENT_REP_FAILED'
    if not legal['legal']:out.update(status='REJECTED_CURRENT_REP',first_failure='CURRENT_REP');return out
    if time.process_time()>=deadline:out.update(status='UNKNOWN_CPU_CAP');return out
    current,bound=choices.call_with_bounds(S,[O,P],P,pairs['current']);out['calls']['current']={'certificate':current,'bound':bound,'raw_class':hosts.classify_call(current)}
    if hosts.classify_call(current)=='CAPPED_UNKNOWN':out.update(status='UNKNOWN_CURRENT_CALL_CAP');return out
    k=current.get('k');delta=position.get('delta');out['actual_cutoff']=k
    diagnostic['actual_cutoff_membership']=None if diagnostic.get('proposal') is None else interval_membership(P,diagnostic['proposal'][0],delta,k)
    out['fields']['postfork_actual_cutoff']=None if k is None or delta is None else k>=delta-1
    if current.get('leaf')=='ESCAPE':out['literal_escape']=choices.paid_escape(S,P,current)
    if isinstance(current.get('E'),list):
        valid=hosts.native_validation(S,current['E']);out['current_reference_validation']=valid
        if valid['status']!='MATCH':out.update(status='UNKNOWN_INVALID_CURRENT_REFERENCE');return out
        history=replay_literal(S.physical_system,current['E'],initial=alpha);out['current_historical_replay']=history
        stop=history['stop'];out['fields']['stored_current_conflicts_old_F']=bool(stop and stop['action']=='WRONG_OWNER' and any(p==stop['position'] for p,t in F))
        if stop:
            pos=stop['position'];out['historical_stop']={'position':pos,'action':stop['action'],
                'old_F_indices':[r for r,(p,t) in enumerate(F) if p==pos],
                'P_indices':[a for a,(p,t) in enumerate(P) if p==pos],
                'native_interval_membership':interval_membership(P,pos,delta,k),
                'receiver_k_plus_one':None if k is None or k+1>=len(P) else P[k+1]}
    else:out['fields']['stored_current_conflicts_old_F']=None
    out['fields']['current_good_enclosing']=ord2.good(current)
    out['all_target_fields']=all(v is True for v in out['fields'].values())
    if out['all_target_fields']:
        out['closure_stage_status']='UNKNOWN_NOT_COMPLETED'
        hh=splice_closure.close(S,{'O':O,'P':P},seconds=max(.001,deadline-time.process_time()));out['HH']=hh
        if hh['status']=='COMPLETE':
            closed=splice_closure.close(S,{k:hosts._word(w) for k,w in hh['words'].items()},prefixes={'F_O':F},seconds=max(.001,deadline-time.process_time()));out['installed_H']=closed
            if closed['status']=='COMPLETE':
                D={k:hosts._word(w) for k,w in closed['words'].items()};classified=audit.classify(S,D,deadline=deadline)
                out['closed_calls']=classified;out['policies']={p:audit.schedule(S,D,classified,p) for p in ('first_complete','latest_cutoff')}
                out['closure_stage_status']='MEASURED_FINITE_CLOSURE_POLICIES' if all(v['complete'] for v in classified.values()) and not any(v['status'].startswith('UNKNOWN') for v in out['policies'].values()) else 'UNKNOWN_FINITE_POLICY_CAP_OR_STAGE'
    out['status']=('UNKNOWN_CLOSURE_OR_POLICY' if out['closure_stage_status'].startswith('UNKNOWN') else 'TARGET_FIELDS_HOLD') if out['all_target_fields'] else 'TARGET_FIELDS_NOT_ALL_HOLD';return out


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--out',required=True);p.add_argument('--seconds',type=float,default=480);p.add_argument('--wall-seconds',type=float,default=540);a=p.parse_args()
    root=Path(__file__).resolve().parents[2];target=Path(a.out)
    if target.exists():raise ValueError('refusing receipt overwrite')
    target.parent.mkdir(parents=True,exist_ok=True);specpath=root/'sim/fixtures/hosts/postfork_attempts_zt.json';spec=json.loads(specpath.read_text())
    basebytes=(specpath.parent/spec['base_fixture']).read_bytes()
    if hashlib.sha256(basebytes).hexdigest()!=spec['base_sha256']:raise ValueError('SHIFT base pin mismatch')
    base=json.loads(basebytes);started=time.process_time();out={'status':'UNKNOWN_IN_PROGRESS','source_commit':subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip(),'recipe_sha256':hashlib.sha256(specpath.read_bytes()).hexdigest(),'driver_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'attempts':[]}
    def save():target.write_text(json.dumps(snapshot(out),sort_keys=True,indent=2)+'\n')
    def stop(signum,frame):raise RuntimeError('UNKNOWN_WALL_DEADLINE')
    signal.signal(signal.SIGALRM,stop);signal.setitimer(signal.ITIMER_REAL,a.wall_seconds);save()
    try:
        for recipe in spec['attempts']:
            if time.process_time()-started>=a.seconds:break
            out['active_attempt']=recipe['id'];save()
            try:row=attempt(build(base,recipe),deadline=started+a.seconds)
            except (ValueError,TypeError,KeyError,AssertionError,IndexError,RuntimeError,MemoryError) as error:
                row={'id':recipe['id'],'status':'UNKNOWN','error':type(error).__name__+': '+str(error)}
                out['attempts'].append(row);save()
                if 'UNKNOWN_WALL_DEADLINE' in str(error):break
                continue
            out['attempts'].append(row);save()
        out.update(status=aggregate_status(out['attempts'],len(spec['attempts'])),cpu_seconds=time.process_time()-started);save()
    finally:signal.setitimer(signal.ITIMER_REAL,0)


if __name__=='__main__':main()
