"""Finite endpoint exclusion and strict-replay owner dispatch on pinned words.

No family search or raw Lemma calls. Stored requests, omitted replay requests and
excluded certificate proposals have separate index scopes. All source claims
remain conditional on the independently reported full-call/history premises.
"""
import argparse,gzip,hashlib,json,signal,subprocess,sys,time
from pathlib import Path
if __package__ in (None,''):
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]));__package__='sim.mw17'
def source_manifest():
    root=Path(__file__).resolve().parents[1]
    return {p:hashlib.sha256(Path(p).read_bytes()).hexdigest() for p in sorted(subprocess.check_output(['rg','--files',str(root),'-g','*.py'],text=True).splitlines())}
BOOT=source_manifest()
from . import engine,hosts,observe,ord2,shift4_zs,actual_history
from ..core import replay_literal
from ..results import snapshot,digest


def endpoint_alignment(S,P,A,k):
    fork=observe.aligned_geometric_fork(S,P,A);out={'fork':fork,'status':'NOT_ENDPOINT'}
    if fork.get('status')!='EXHAUSTION_OR_IDENTICAL' or not fork.get('common_selected_edge'):return out
    p,f=fork['p'],fork['f'];a=len(A)-1;e=p+a-f
    typed=e<len(P) and all(P[p+n][0]==A[f+n][0] and observe._type_equal(S,P[p+n][1],A[f+n][1]) for n in range(a-f+1))
    return dict(out,status='ENDPOINT' if typed and e<len(P)-1 else 'UNSUPPLIED_FULLTYPED_ENDPOINT',p=p,f=f,a=a,e=e,fulltype_alignment=typed,e_lt_k=None if k is None else e<k)


def stored_branch_contacts(S,E,k,A,u):
    """Include b=u only when u is a STORED request (strict replay)."""
    return [{'b':b,'s':s,'position':E[b][0],'typed':observe._type_equal(S,E[b][1],t)}
            for b in range(k+1,min(u,len(E)-1)+1) for s,(p,t) in enumerate(A) if p==E[b][0]]


def endpoint_exclusion_geometry(S,P,A,E,k,u):
    ep=endpoint_alignment(S,P,A,k);out={'alignment':ep,'stored_E_simple':len(E)==len({p for p,t in E}),
        'current_native_prefix_positions_equal':len(E)>k and len(P)>k and [p for p,t in E[:k+1]]==[p for p,t in P[:k+1]],
        'branch_old_contacts':stored_branch_contacts(S,E,k,A,u)}
    if ep['status']!='ENDPOINT' or ep['e_lt_k'] is not True:return dict(out,status='NOT_APPLICABLE')
    contacts=[r for r in out['branch_old_contacts'] if r['s']>=ep['f']]
    out['postselected_old_contacts']=contacts
    out['native_prefix_repetitions']=[dict(r,native_P_index=ep['p']+r['s']-ep['f'],E_prefix_indices=[n for n in range(min(k+1,len(E))) if E[n][0]==r['position']]) for r in contacts]
    if not out['stored_E_simple'] or not out['current_native_prefix_positions_equal']:return dict(out,status='NOT_ADMITTED_STORED_WORD_PREMISE')
    return dict(out,status='HOLDS_FOR_SUPPLIED_GEOMETRY' if not contacts else 'MISMATCH')


def owner_membership(S,position,alpha,A,records):
    installed=alpha.get(position);old_indices=[n for n,(p,t) in enumerate(A) if p==position and installed is not None and observe._type_equal(S,t,installed)];members=[];birth={'history':'seed','index':None} if position in S.seed else None
    for r in records:
        F=r['replay']['retained_word'];indices=[n for n,(p,t) in enumerate(F) if p==position and installed is not None and observe._type_equal(S,t,installed)]
        if indices:members.append({'history':r['id'],'indices':indices})
        if birth is None:
            event=next((e for e in r['replay']['events'] if e['action']=='GROW' and e['position']==position),None)
            if event is not None:birth={'history':r['id'],'index':event.get('index')}
    return {'class':'OLD_A' if old_indices else 'SEED' if position in S.seed else 'FOREIGN_HISTORY' if installed is not None else 'UNSUPPLIED',
            'old_A_indices':old_indices,'all_retained_memberships':members,'birth':birth,'seed_membership':position in S.seed,'installed_type':installed}



def p7_local_guard(out,fork,guards,good):
    """Necessary observed terminal-free fields; not a full source-frame check."""
    return bool(good and out['E_wrong_P_indices'] and out['old_A_installed_fulltype']
        and all(out[name]['status']=='MATCH' for name in ['P_native','P_first_h','old_A_native','stored_E_native'])
        and out['E_native_prefix_fulltype_equal'] and out['first_receiver_position_equals_P']
        and out['P_compatible_before'] and out['P_compatible_after']
        and fork.get('common_selected_edge') is True and fork.get('SIDE_FP') is True
        and guards['q_minus_one_le_k'] is True and guards['no_P_position_contact_at_or_after_q'] is True)


def finite_C9_observation(S,G,A,eligible):
    side=observe.aligned_geometric_fork(S,G,A)
    local=eligible and side.get('status')=='GEOMETRIC_FORK' and side.get('common_selected_edge') is True
    return {'A_G_fork':side,'eligible_local_observation':bool(local),'A_nonpriority_of_G':side.get('SIDE_FP') if local else None,
            'scope':'Finite first-turn observation only; current C2 barrier, terminal-free history and frozen frame remain UNSUPPLIED'}

def analyze_stage(S,P,A,cert,alpha,*,old_k,records=(),chronology='UNSUPPLIED'):
    k=None if cert is None else cert.get('k');fork=observe.aligned_geometric_fork(S,P,A);q,g=fork.get('delta'),fork.get('delta_old');contacts=[{'P_index':a,'A_index':r,'typed':observe._type_equal(S,t,u)} for a,(p,t) in enumerate(P) for r,(z,u) in enumerate(A) if p==z]
    guards={'fork':fork,'q':q,'g':g,'q_minus_one_le_k':None if q is None or k is None else q-1<=k,
        'old_depth_g_minus_one_ge_old_k_plus_one':None if g is None else g-1>=old_k+1,
        'no_P_position_contact_at_or_after_q':None if q is None else not any(c['P_index']>=q for c in contacts),
        'no_P_position_contact_strictly_after_q':None if q is None else not any(c['P_index']>q for c in contacts),
        'postfork_contact_convention':'primary P index>=q (after fork sender q-1); strict >q separately reported'}
    out={'chronology_scope':chronology,'guards':guards,'P_A_contacts':contacts,'endpoint_alignment':endpoint_alignment(S,P,A,k),'current_k':k,'P_compatible_before':observe._compatible(S,alpha,P)}
    if cert is None:return dict(out,status='UNSUPPLIED_NO_CURRENT_RECORD')
    E=hosts._word(cert['E']);good=ord2.good(cert);out.update(record_good_as_pinned=good,record_leaf=cert.get('leaf'),P_native=hosts.native_validation(S,P),P_first_h=observe._first_h_membership(S,P),old_A_native=hosts.native_validation(S,A),stored_E_native=hosts.native_validation(S,E),E=E)
    if out['stored_E_native']['status']!='MATCH':return dict(out,status='UNSUPPLIED_INVALID_STORED_WORD')
    replay=replay_literal(S.physical_system,E,initial=alpha);u=len(replay['retained_word']);stop=replay['stop'];strict=u<len(E);branch=stored_branch_contacts(S,E,k,A,u);b=branch[0]['b'] if branch else None
    out.update(replay={a:replay[a] for a in ('retained_word','stop','events')},u=u,strict=strict,P_compatible_after=observe._compatible(S,replay['assembly'],P),first_branch_old_meeting=branch[0] if branch else None,branch_old_meetings=branch,endpoint_exclusion=endpoint_exclusion_geometry(S,P,A,E,k,u))
    oldwrong=stop is not None and stop['action']=='WRONG_OWNER';owner=None if not oldwrong else owner_membership(S,stop['position'],alpha,A,records);out['wrong_owner_dispatch']=owner
    out['stop_phase']=None if not strict else 'NATIVE_PREFIX' if u<=k else 'FIRST_RECEIVER' if u==k+1 else 'POST_RECEIVER'
    out['E_native_prefix_fulltype_equal']=len(E)>k and len(P)>k and all(E[n][0]==P[n][0] and observe._type_equal(S,E[n][1],P[n][1]) for n in range(k+1))
    out['E_wrong_P_indices']=[n for n,(p,t) in enumerate(E) if any(z==p and not observe._type_equal(S,t,w) for z,w in P)]
    out['old_A_installed_fulltype']=all(p in alpha and observe._type_equal(S,t,alpha[p]) for p,t in A)
    out['first_receiver_position_equals_P']=len(E)>k+1 and len(P)>k+1 and E[k+1][0]==P[k+1][0]
    out['pre_fork_434_k_lt_u_lt_q']=None if q is None else k<u<q
    out['native_prefix_stop_T3']=None if not strict or u>k or not out['E_native_prefix_fulltype_equal'] else not out['P_compatible_before'] and not out['P_compatible_after']
    target=p7_local_guard(out,fork,guards,good)
    out['P7_target_guards_hold']=target;out['P7_numeric_q_lt_b_le_u']=None if q is None or b is None else q<b<=u
    out['P7_owner_A_conditional']=None if not (target and strict and owner and owner['class']=='OLD_A') else out['P7_numeric_q_lt_b_le_u']
    out['C9_finite_observation']=finite_C9_observation(S,replay['retained_word'],A,out['P7_owner_A_conditional'] is True)
    out['first_old_meeting_at_u_positional_only']=b==u and branch[0]['typed'] is False if branch else None
    out['complete_good_record_T3']=None if strict or not good or not out['E_wrong_P_indices'] else not out['P_compatible_after']
    out['seed_wrong_owner_excluded']=None if not strict else not (owner and owner['seed_membership'])
    z=cert.get('z');out['closing_suffix']={'stored_suffix_indices':list(range(u,len(E))),'stored_suffix':E[u:],'excluded_proposal':z,'proposal_is_not_stored_replay_request':True,'scope':'shape only; no P9 closing-suffix theorem asserted'}
    if stop and stop['action']=='NO_LEGAL_ATTACHMENT':return dict(out,status='UNKNOWN_INVALID_REPLAY')
    if owner and owner['seed_membership']:return dict(out,status='MISMATCH_STORED_WORD_SEED_CLEAR')
    if good and not out['E_wrong_P_indices']:return dict(out,status='UNSUPPLIED_PHYSICAL_RECORD_CONFLICT')
    return dict(out,status='MEASURED_FINITE_DIAGNOSTIC' if good else 'DIAGNOSTIC_NON_GOOD_RECORD')


def reconstruct_p4(original,summary,length):
    if not summary or summary.get('leaf')!='P4' or length is None:return None,'UNSUPPLIED_RAW_P4_WORD'
    E=[engine.pump_word(original,summary['i'],summary['j'],n) for n in range(length)]
    if digest(E)!=summary.get('E_sha256'):return None,'UNSUPPLIED_E_HASH_MISMATCH'
    return dict(summary,E=E,z=engine.pump_word(original,summary['i'],summary['j'],length),proposal_scope='DERIVED_P4_NEXT_FROM_HASH_BOUND_E_LENGTH'),'MATCH_PINNED_E'


def read_pinned(path,pin):
    b=path.read_bytes();b=gzip.decompress(b) if path.suffix=='.gz' else b
    if hashlib.sha256(b).hexdigest()!=pin:raise ValueError('input pin mismatch: '+str(path))
    return json.loads(b)


def audit_recipe(root,paper,data,deadline):
    out={'canonical':[],'frozen':[],'depth_control':None,'status':'MEASURED_LOCAL_ANALOGS','scope':'No full frame/confinement/actual-Case3 claim; no raw call or DFS executed'}
    for r in data['canonical']:
        if time.process_time()>deadline:return dict(out,status='UNKNOWN_CPU_CAP')
        read_pinned(root/r['model_ref'],r['model_sha256']);model=hosts.load_case3_host(root/r['model_ref']);S=shift4_zs.system(model);P,O=hosts._word(model['paths']['P']),hosts._word(model['paths']['O']);rec=read_pinned(paper/r['record_ref'],r['record_sha256'])
        for policy in ['ledger_SKIP','source_every_E']:
            src=rec['schedules'][policy];oldrow=next((h for h in src['history'] if h['word']=='O' and h['action']=='REPLAY'),None);old,oldstatus=reconstruct_p4(O,src['calls'].get('O'),None if oldrow is None else oldrow['stored']);entry={'id':model['id'],'policy':policy,'record':r,'old_E_binding':oldstatus,'chronology_status_as_recorded':src['chronology_status']}
            if old is None:out['canonical'].append(dict(entry,status='UNSUPPLIED_OLD_E'));continue
            oldreplay=replay_literal(S.physical_system,old['E']);value=src['fields'].get('R_current_complete_replay',{}).get('value') or {};cur,status=reconstruct_p4(P,src['calls'].get('P'),value.get('stored'));entry['current_E_binding']=status
            if len(oldreplay['retained_word'])!=oldrow['retained']:raise ValueError('canonical old retained length mismatch')
            entry['analysis']=analyze_stage(S,P,oldreplay['retained_word'],cur,oldreplay['assembly'],old_k=old['k'],records=[{'id':'O','replay':oldreplay}],chronology='canonical recorded '+policy+'; not full frozen frame');out['canonical'].append(entry)
    for r in data['frozen']:
        model=read_pinned(root/r['model_ref'],r['model_sha256']);rec=read_pinned(paper/r['record_ref'],r['record_sha256'])['result']
        if rec['census']['status']!='COMPLETE_LOCAL_H' or rec['model_sha256']!=digest(model):raise ValueError('complete matching frozen catalog required')
        S=shift4_zs.system(model);words=[hosts._word(x['path']) for x in rec['census']['words']];rank={n:k for k,n in enumerate(rec['order']['indices'])};calls={c['catalog_index']:c for c in rec['fixed_calls']};index=lambda name:next(n for n,w in enumerate(words) if actual_history.physical_key(S,w)==actual_history.physical_key(S,hosts._word(model['paths'][name])))
        wc=actual_history.replay_certificate(calls[index('W')]['certificate']);oc=actual_history.replay_certificate(calls[index('O')]['certificate'])
        if not ord2.good(wc) or not ord2.good(oc):raise ValueError('frozen named predecessor record not good')
        wr=replay_literal(S.physical_system,wc['E']);old=replay_literal(S.physical_system,oc['E'],initial=wr['assembly']);entry={'id':model['id'],'recipe':r,'literal_predecessors':['W','O'],'old_k':oc['k'],'old_retained':old['retained_word'],'old_stop':old['stop'],'entries':[],'classification_counts':{}}
        for n,P in enumerate(words):
            if time.process_time()>deadline:out['frozen'].append(entry);return dict(out,status='UNKNOWN_CPU_CAP')
            c=calls[n];cert=actual_history.replay_certificate(c['certificate']);klass='NO_REP' if cert is None else hosts.classify_call(cert);entry['classification_counts'][klass]=entry['classification_counts'].get(klass,0)+1;row={'catalog_index':n,'global_rank':rank[n],'pair':c['pair'],'class':klass,'word_sha256':digest(P)}
            if cert is not None and ord2.good(cert):row['analysis']=analyze_stage(S,P,old['retained_word'],cert,old['assembly'],old_k=oc['k'],records=[{'id':'W','replay':wr},{'id':'O','replay':old}],chronology=r['chronology_scope'])
            else:row['status']='UNSUPPLIED_NO_GOOD_FIXED_RECORD'
            entry['entries'].append(row)
        out['frozen'].append(entry)
    r=data['depth_control'];fx=read_pinned(root/r['model_ref'],r['model_sha256']);saved=read_pinned(root/r['record_ref'],r['record_sha256'])['D2'];oldcall=saved['calls'][0];O=hosts._word(fx['displayed_first_h_words']['old']);P=hosts._word(fx['displayed_first_h_words']['current']);binding=oldcall['binding']
    if digest(O)!=binding['original_word_sha256'] or digest(P)!=saved['calls'][1]['binding']['original_word_sha256']:raise ValueError('DOUBLE-HOOK native binding mismatch')
    k=oldcall['cutoff'];retained=saved['replay_checks'][0]['retained_tiles'];model={'id':fx['id'],'table_NESW':fx['table_NESW'],'rank':{t:n for n,t in enumerate(fx['table_NESW'])},'seed':fx['seed'],'h':fx['h'],'m':fx['m'],'ell2':fx['ell2'],'zone':{'kind':'flippedL','m':fx['m'],'N':fx['N']}};S=shift4_zs.system(model);fork=observe.aligned_geometric_fork(S,P,O[:k+1]);g=fork.get('delta_old');out['depth_control']={'recipe':r,'scope':'FINITE D2; authenticated native prefix only, NOT full E reconstruction/call rerun. Rank adapter unused by geometric fork.','old_leaf_as_recorded':oldcall['leaf'],'old_k':k,'old_retained_tiles_as_recorded':retained,'native_prefix_retained':retained>k,'fork_on_authenticated_prefix':fork,'old_depth':None if g is None else {'r0':g-1,'required_k_plus_one':k+1,'holds':g-1>=k+1}}
    return out


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--fixture',type=Path,default=Path(__file__).resolve().parents[1]/'fixtures/hosts/sidefp-chain/audit.json');p.add_argument('--paper-root',type=Path,required=True);p.add_argument('--out',type=Path,required=True);a=p.parse_args()
    if a.out.exists():raise ValueError('refusing overwrite')
    root=Path(__file__).resolve().parents[2];before=source_manifest();out={'HEAD':subprocess.check_output(['git','rev-parse','HEAD'],text=True,cwd=root).strip(),'source_before_import':BOOT,'source_before':before,'recipe_sha256':hashlib.sha256(a.fixture.read_bytes()).hexdigest(),'status':'UNKNOWN_IN_PROGRESS'};start=time.process_time();signal.signal(signal.SIGALRM,lambda s,f:(_ for _ in ()).throw(TimeoutError('UNKNOWN_WALL_CAP')));signal.alarm(50)
    try:out['result']=audit_recipe(root,a.paper_root,json.loads(a.fixture.read_bytes()),start+7);out['status']=out['result']['status']
    except (ValueError,KeyError,TypeError,AssertionError,TimeoutError) as e:out.update(status='UNKNOWN_EXCEPTION',error=str(e))
    finally:
        signal.alarm(0);out['cpu_seconds']=time.process_time()-start;out['source_after']=source_manifest()
        if not BOOT==before==out['source_after']:out['status']='INVALIDATED_SOURCE_CHANGE'
        a.out.parent.mkdir(parents=True,exist_ok=True);a.out.write_text(json.dumps(snapshot(out),sort_keys=True,indent=1)+'\n')
if __name__=='__main__':main()
