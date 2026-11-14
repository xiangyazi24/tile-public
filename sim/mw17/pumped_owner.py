"""Fixed same-key pumped predecessors and actual truncation-owner audits.

Construction unifies declared positive faces only; all births, calls, families
and ordered replays delegate to the maintained core/MW17 APIs. No isolated
owner tile is ever supplied as an initial assembly.
"""
import argparse,hashlib,json,subprocess,sys,time
from pathlib import Path
if __package__ in (None,''):
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]));__package__='sim.mw17'
def source_manifest():
    sim=Path(__file__).resolve().parents[1]
    paths=[Path(p) for p in subprocess.check_output(['rg','--files',str(sim),'-g','*.py'],text=True).splitlines()]
    return {str(p):hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(paths)}


IMPORT_SOURCE_MANIFEST=source_manifest()
from . import engine as X,hosts,observe,ord2,shift4_zs,rep_choice_zo3 as choices,splice_closure
from .east_preflight_zs2 import expand
from ..core import replay_literal,seed_audit
from ..results import snapshot,digest


def compile_positive_paths(words,seed,pairs,aliases,*,inherited=None):
    """Declarative full-row compiler; aliases are positioned type constraints."""
    names=list(dict.fromkeys([t for A in [seed]+list(words.values()) for p,t in A]+list(inherited or {})));tp={t:t for t in names}
    def root(t):
        while tp[t]!=t:tp[t]=tp[tp[t]];t=tp[t]
        return t
    for a,b in aliases:tp[root(b)]=root(a)
    words={n:[(p,root(t)) for p,t in A] for n,A in words.items()};seed=[(p,root(t)) for p,t in seed];names=list(dict.fromkeys([t for A in [seed]+list(words.values()) for p,t in A]+[root(t) for t in (inherited or {})]));parent={(t,d):(t,d) for t in names for d in range(4)};used=set()
    def find(a):
        while parent[a]!=a:parent[a]=parent[parent[a]];a=parent[a]
        return a
    def link(a,b):parent[find(b)]=find(a);used.update((a,b))
    oldlabels={}
    for t,row in (inherited or {}).items():
        for d,label in enumerate(row):
            if label is None:continue
            face=(root(t),d);used.add(face)
            if label in oldlabels:link(face,oldlabels[label])
            else:oldlabels[label]=face
    for A in words.values():
        for a,b in zip([seed[0]]+A,A):
            d='NESW'.index(X.heading(a[0],b[0]));link((a[1],d),(b[1],(d+2)%4))
    for name,pair in pairs.items():
        A=words[name];link((A[pair['i']][1],1),(A[pair['j']][1],1))
    labels={};table={t:[None]*4 for t in names}
    for t,d in sorted(used):
        f=find((t,d));labels.setdefault(f,'positive-'+str(len(labels)));table[t][d]=labels[f]
    profiles={};canonical={}
    for t,row in table.items():profiles.setdefault(tuple(row),t);canonical[t]=profiles[tuple(row)]
    normalized={n:[(p,canonical[t]) for p,t in A] for n,A in words.items()}
    identity={'declared_aliases':aliases,'full_profile_aliases':{t:u for t,u in canonical.items() if t!=u}}
    if inherited is not None:
        images={label:table[root(t)][d] for t,row in inherited.items() for d,label in enumerate(row) if label is not None};merged={}
        for old,new in images.items():merged.setdefault(new,[]).append(old)
        identity.update(inherited_scope='old positive faces/equalities retained; added path constraints can merge old unequal labels; inventory extended/recompiled, not identical faces',inherited_label_images=images,merged_inherited_label_classes=[sorted(v) for v in merged.values() if len(v)>1])
    return {t:row for t,row in table.items() if canonical[t]==t},normalized,[(p,canonical[t]) for p,t in seed],identity


def build_owner(data,recipe):
    base=data['bases'][recipe['base']]['model'];O=hosts._word(base['paths']['O']);oldP=hosts._word(base['paths']['P']);j=base['designated_pairs']['old']['j'];seed=hosts._word(base['seed'])
    P=list(oldP)
    constructor=data['owner_constructor'];W=O[:j+1]+[(tuple(constructor['receiver_position']),constructor['receiver_type'])]+[(p,'W_tail_'+str(n)) for n,p in enumerate(expand(constructor['suffix_waypoints'])[1:])]
    wi=next(n for n,(p,t) in enumerate(W) if p==tuple(recipe['W_source']));delta=X.sub(W[j][0],W[wi][0]);aliases=[]
    # Full-type equality for every initial copied site shared with native P.
    Ppos={p:t for p,t in P};used={p for p,t in W[:j+1]};n=j+1
    while n<j+200:
        q,t=X.pump_word(W,wi,j,n)
        if q in used or q in dict(seed):break
        if q in Ppos:aliases.append((Ppos[q],t))
        used.add(q);n+=1
    index=lambda A,p:next(n for n,(q,t) in enumerate(A) if q==p)
    pairs={'O':base['designated_pairs']['old'],'P':base['designated_pairs']['current'],'W':{'i':wi,'j':j,'delta':list(delta)}}
    table,words,seed,identity=compile_positive_paths({'O':O,'P':P,'W':W},seed,pairs,aliases);triple=lambda A:[[p[0],p[1],t] for p,t in A]
    return {'id':recipe['id'],'table_NESW':table,'rank':{t:n for n,t in enumerate(table)},'K':len(table),'seed':triple(seed),'paths':{n:triple(A) for n,A in words.items()},
            'm':base['m'],'h':base['h'],'ell2':base['ell2'],'zone':constructor['zone'],'designated_pairs':pairs,'identity_constraints':identity,
            'source_provenance':data['bases'][recipe['base']],'scope':'LOCAL_ONLY; same-key pumped predecessor; frozen frame/physical H/confinement UNSUPPLIED'}




def supplied_family_members(S,words,certificates):
    """One existing typed-splice pass supplies witnesses, never emptiness.

    Q prefixes are validated seed-grown formal words, not claimed historical
    installations. The existing splice operator retains full occupancy history.
    """
    prefixes=[]
    for label,c in certificates.items():
        if 'Q' not in c:continue
        Q=tuple((tuple(p),t) for p,t in c['Q']);check=splice_closure.admit(S,Q,prefix=True)
        if check['admitted'] and check['in_zone']:prefixes.append(('Q_'+label,Q))
    stats,h,installed=splice_closure.pass_outputs(S,[(n,tuple(A)) for n,A in words.items()],prefixes=prefixes)
    bank=dict(h);bank.update(installed);members={label:[] for label in certificates}
    for word,proof in bank.items():
        for label,c in certificates.items():
            if 'Q' not in c or 'z_Q' not in c:continue
            fam,records=X.candidate_family(S,[word],c['Q'],c['z_Q'],c['j'],X.ell_glue(words[label],S.ell2),c['eps'])
            if not fam:continue
            native=hosts.native_validation(S,word);height=observe._first_h_membership(S,word);inside=all(S.inbox(p) for p,t in word)
            if native['status']=='MATCH' and height['status']=='MATCH' and inside:
                members[label].append({'word':word,'derivation':proof,'native':native,'first_h':height,'in_zone':inside,'family_record':records[0],'word_sha256':digest(word)})
    return {'scope':'finite one-pass H/H and formal-Q-prefix/H witnesses; not complete family/physical H',
            'stats':stats,'members':members,'whole_family_status':{label:'REFUTED_EMPTY_BY_CHECKED_MEMBER' if rows else 'UNKNOWN_NO_SUPPLIED_MEMBER' for label,rows in members.items()}}


def attempt(case,*,deadline):
    S=shift4_zs.system(case);words={n:hosts._word(A) for n,A in case['paths'].items()};O,P,W=(words[n] for n in ('O','P','W'));out={'id':case['id'],'model':case,'scope':case['scope'],'calls':{}}
    out['seed']=seed_audit(S.physical_system);out['native']={n:{'validation':hosts.native_validation(S,A),'first_h':observe._first_h_membership(S,A),'in_zone':all(S.inbox(p) for p,t in A)} for n,A in words.items()}
    if not out['seed']['seed_stable'] or any(x['validation']['status']!='MATCH' or x['first_h']['status']!='MATCH' or not x['in_zone'] for x in out['native'].values()):return dict(out,status='REJECTED_NATIVE',first_failed_field='native_seed')
    order=[list(words)[n] for n,A,g in X.order_H(S,[{'path':A} for A in words.values()])];out['order']=order;out['ell']={n:X.ell_glue(A,S.ell2) for n,A in words.items()}
    if order!=['W','O','P']:return dict(out,status='REJECTED_ORDER',first_failed_field='W_before_O_before_P')
    for label in ('W','O','P'):
        A=words[label];pair=case['designated_pairs'][label];six=choices.six_properties(S,A,pair);out.setdefault('six',{})[label]=six
        if not six['legal']:return dict(out,status='REJECTED_REP',first_failed_field=label+'_REP')
        if time.process_time()>=deadline:return dict(out,status='UNKNOWN_CPU_CAP')
        c,bound=choices.call_with_bounds(S,list(words.values()),A,pair);out['calls'][label]={'certificate':c,'raw_class':hosts.classify_call(c),'bound':bound,'good':ord2.good(c)}
        if hosts.classify_call(c)=='CAPPED_UNKNOWN':return dict(out,status='UNKNOWN_PERIOD_CAP')
        if hosts.classify_call(c).startswith('ESCAPE'):
            paid=choices.paid_escape(S,A,c);out['calls'][label]['literal_escape']=paid
            return dict(out,status='CONCLUSION1_'+label if paid['status']=='MATCH' else 'UNKNOWN_ESCAPE_VALIDATION',first_failed_field=label+'_enclosing_record')
    certificates={n:out['calls'][n]['certificate'] for n in ('W','O')}
    out['supplied_splice_family_checks']=supplied_family_members(S,words,certificates)
    wc,oc,pc=(out['calls'][n]['certificate'] for n in ('W','O','P'))
    out['W_call_leaf_scope']={'task_allowed':['P4','P8a','P9'],'fixed_recipe_expected':'P4','actual':wc.get('leaf'),'all_leaf_exclusion':False}
    if not ord2.good(wc) or wc.get('leaf') not in ('P4','P8a','P9'):return dict(out,status='UNKNOWN_PREDECESSOR_RECORD',first_failed_field='W_good_enclosing_record')
    if wc.get('leaf')=='P4' and out['supplied_splice_family_checks']['members']['W']:return dict(out,status='FIXED_PREDECESSOR_P4_REFUTED_ONLY',first_failed_field='presumed_W_P4_family_nonempty')
    if out['supplied_splice_family_checks']['members']['O']:return dict(out,status='OLD_FIXED_P4_REFUTED',first_failed_field='O_complete_local_P4_family_nonempty')
    out['replay_admission']='DIAGNOSTIC_LISTED_H3_CALLS_ONLY; complete-local family emptiness UNSUPPLIED'
    wr=replay_literal(S.physical_system,wc['E']);out['W_replay']=wr;alpha=wr['assembly'];out['W_pumped_installed']=any(a[0]!=b[0] or not observe._type_equal(S,a[1],b[1]) for a,b in zip(wr['retained_word'],W))
    out['O_compatible_before']=observe._compatible(S,alpha,O);out['P_compatible_before']=observe._compatible(S,alpha,P)
    out['O_compatibility_scope']='diagnostic only; source replays every E in path order even if its original is already blocked'
    if oc.get('leaf')!='P4' or not ord2.good(oc):return dict(out,status='REJECTED_OLD_CALL',first_failed_field='old_good_P4')
    if bool(out['supplied_splice_family_checks']['members']['O']):return dict(out,status='OLD_FIXED_P4_REFUTED',first_failed_field='O_complete_local_P4_family_nonempty')

    old=replay_literal(S.physical_system,oc['E'],initial=alpha);out['old_replay']=old;out['actual_old_truncation_B']=old['stop'];out['F_O_proper']=len(old['retained_word'])<len(oc['E']);out['old_owner_history']=None if old['stop'] is None else 'seed' if old['stop']['position'] in S.seed else 'W'
    if not out['P_compatible_before'] or not observe._compatible(S,old['assembly'],P):return dict(out,status='CURRENT_ALREADY_BLOCKED',first_failed_field='P_compatible_after_predecessors')
    if not ord2.good(pc) or not isinstance(pc.get('E'),list):return dict(out,status='REJECTED_CURRENT_CALL',first_failed_field='current_good_finite_call')
    current=replay_literal(S.physical_system,pc['E'],initial=old['assembly']);out['current_replay']=current;stop=current['stop'];out['actual_current_truncation_C']=stop
    if stop:
        pos=stop['position'];out['current_owner_retained_membership']=[n for n,r in (('W',wr),('O',old)) if any(q==pos for q,t in r['retained_word'])]
        out['current_owner_history']='seed' if pos in S.seed else next((n for n,r in (('W',wr),('O',old)) if any(e['action']=='GROW' and e['position']==pos for e in r['events'])),'UNSUPPLIED')
    return dict(out,status='UNKNOWN_COMPLETE_FAMILIES_WITH_DIAGNOSTIC_REPLAY',actual_stage_admission='UNSUPPLIED complete physical H/full family current/least-compatible history/frame/confinement')


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--fixture',type=Path,default=Path(__file__).resolve().parents[1]/'fixtures/hosts/pumped_owner.json');p.add_argument('--out',type=Path,required=True);p.add_argument('--seconds',type=float,default=90);a=p.parse_args()
    if a.out.exists():raise ValueError('refusing overwrite')
    a.out.parent.mkdir(parents=True,exist_ok=True);data=json.loads(a.fixture.read_text());started=time.process_time();out={'status':'UNKNOWN_IN_PROGRESS','HEAD':subprocess.check_output(['git','rev-parse','HEAD'],text=True,cwd=Path(__file__).resolve().parents[2]).strip(),'fixture_sha256':hashlib.sha256(a.fixture.read_bytes()).hexdigest(),'source_before_maintained_imports':IMPORT_SOURCE_MANIFEST,'attempts':[]}
    def save():a.out.write_text(json.dumps(snapshot(out),sort_keys=True,indent=1)+'\n')
    save()
    for recipe in data['variants']:
        before=source_manifest();case=build_owner(data,recipe)
        try:row=attempt(case,deadline=started+a.seconds)
        except (ValueError,AssertionError,KeyError,IndexError,TypeError,RuntimeError,RecursionError,AttributeError) as error:row={'id':recipe['id'],'status':'UNKNOWN_EXCEPTION','error':str(error),'model':case}
        after=source_manifest();row.update(source_before=before,source_after=after)
        if before!=after or before!=IMPORT_SOURCE_MANIFEST:row.update(status='INVALIDATED_SOURCE_CHANGE')
        out['attempts'].append(row);save()
    out.update(status='MEASURED_FIXED_ATTEMPTS' if not any(r['status'].startswith(('UNKNOWN','INVALIDATED')) for r in out['attempts']) else 'UNKNOWN_PARTIAL',cpu_seconds=time.process_time()-started);save()


if __name__=='__main__':main()
