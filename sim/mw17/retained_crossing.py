"""Installed old-arc ray crossings gated by 423's SKIP-policy history order.

Complete-local searches use maintained history APIs. Caps never clear a gate.
425's source-every-E replay is explicitly distinct from this requested policy.
"""
import argparse,copy,hashlib,json,signal,subprocess,sys,time
from pathlib import Path
if __package__ in (None,''):
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]));__package__='sim.mw17'
def source_manifest():
    root=Path(__file__).resolve().parents[1]
    return {p:hashlib.sha256(Path(p).read_bytes()).hexdigest() for p in sorted(subprocess.check_output(['rg','--files',str(root),'-g','*.py'],text=True).splitlines())}
BOOT=source_manifest()
from . import engine as X,history,hosts,observe,ord2,shift4_zs,c3_ledger,pumped_owner,rep_choice_zo3 as choices
from .east_preflight_zs2 import expand
from ..core import replay_literal,seed_audit
from ..results import snapshot,digest


def build_case(data,recipe):
    base=copy.deepcopy(data['bases'][recipe['base']]['model'])
    if not recipe['modify']:return base
    r=data['target'];O=hosts._word(base['paths']['O']);original=hosts._word(base['paths']['P']);W=hosts._word(base['paths']['W']);seed=hosts._word(base['seed'])
    index=lambda A,p:next(n for n,(q,t) in enumerate(A) if q==tuple(p));end=index(original,r['P_prefix_end']);fixed={tuple(e['at']):O[index(O,e['source'])][1] for e in r['P_type_from_O']}
    P=original[:end+1]+[(p,fixed.get(p,'CROSS_'+str(n))) for n,p in enumerate(expand(r['P_waypoints'])[1:])]
    match=r['P_copy_alias'];typ=P[index(P,match['source'])][1];P=[(p,typ if p==tuple(match['at']) else t) for p,t in P]
    changes={tuple(e['at']):O[index(O,e['source'])][1] for e in r['W_type_from_O']};changes[tuple(r['W_fresh_type']['at'])]=r['W_fresh_type']['type'];W=[(p,changes.get(p,t)) for p,t in W]
    i,j=[index(P,p) for p in r['P_senders']];pairs={'O':base['designated_pairs']['old'],'W':base['designated_pairs']['hist'],'P':{'i':i,'j':j,'delta':list(X.sub(P[j][0],P[i][0]))}}
    table,words,seed,identity=pumped_owner.compile_positive_paths({'O':O,'P':P,'W':W},seed,pairs,[],inherited=base['table_NESW']);triple=lambda A:[[p[0],p[1],t] for p,t in A]
    return dict(base,id=recipe['id'],table_NESW=table,rank={t:n for n,t in enumerate(table)},K=len(table),seed=triple(seed),paths={n:triple(A) for n,A in words.items()},
        designated_pairs={'old':pairs['O'],'current':pairs['P'],'hist':pairs['W']},construction_constraints=identity,scope='LOCAL_ONLY; one inherited-inventory proper-replay crossing attempt')


def history_order_gate(S,O,alpha,*,node_cap,seconds):
    status,W,stats=history.earlier_compatible_word(S,O,alpha,node_cap=node_cap,seconds=seconds)
    out={'status':status,'fires':False if status=='EXHAUSTED' else None,'stats':stats,'scope':'423 prefix-fork search: fixed P[0], shared-native-prefix first earlier turn/type fork; not all earlier local-H words','completeness_unsupplied':'full earlier local-H leastness (other roots/higher selected edges not covered generically)'}
    if W is not None:
        native=hosts.native_validation(S,W);height=observe._first_h_membership(S,W);order=[n for n,A,g in X.order_H(S,[{'path':W},{'path':O}])]
        valid=native['status']=='MATCH' and height['status']=='MATCH' and order[0]==0 and observe._compatible(S,alpha,W) and all(S.inbox(p) for p,t in W)
        out.update(word=W,word_sha256=digest(W),native=native,first_h=height,printed_earlier=order[0]==0,compatible=observe._compatible(S,alpha,W),fires=True if valid else None)
        if not valid:out['status']='UNKNOWN_INVALID_WITNESS'
    return out


def branch_meetings(S,E,k,replay,alpha,records):
    """First reached installed-branch meeting q is not the first WRONG owner C."""
    birth={p:'seed' for p in S.seed}
    for label,record in records:
        for event in record['events']:
            if event['action']=='GROW':birth.setdefault(event['position'],label)
    limit=min(len(E),len(replay['retained_word'])+(replay['stop'] is not None));meet=[]
    for n in range(k+1,limit):
        p,t=E[n]
        if p not in alpha:continue
        equal=observe._type_equal(S,t,alpha[p]);meet.append({'index':n,'tile':E[n],'owner_type':alpha[p],'carrier_history':birth.get(p,'UNSUPPLIED'),'action':'AGREE' if equal else 'WRONG_OWNER',
            'retained_memberships':[label for label,r in records if any(q==p for q,u in r['retained_word'])]})
    stop=replay['stop'];wrong=None if not stop or stop['action']!='WRONG_OWNER' else dict(stop,carrier_history=birth.get(stop['position'],'UNSUPPLIED'))
    return {'q_first_historical_meeting':meet[0] if meet else None,'reached_meetings':meet,'C_first_wrong_owner':wrong,
        'seed_wrong_owner_invariant_violation':bool(wrong and wrong['carrier_history']=='seed'),'scope':'actual reached requests of this literal replay, branch indices > actual k'}


def may_audit_actual_history(gate,diagnostic):
    """A separate diagnostic may cross a FOUND binding gate, never a cap."""
    return gate['status']=='EXHAUSTED' or (diagnostic and gate['fires'] is True)

def audit(model,*,node_cap=200000,search_seconds=20,checkpoint=lambda r:None,diagnose_actual_history=False):
    S=shift4_zs.system(model);D={n:hosts._word(A) for n,A in model['paths'].items()};O,P,W=(D[n] for n in ('O','P','W'));out={'id':model['id'],'model':model,'status':'UNKNOWN_IN_PROGRESS','history_policy':'423 SKIP; not source-every-E','calls':{},'qualified_host':False,'qualification_scope':'LOCAL_FIELD_QUALIFICATION_ONLY; never complete Case3/physical H/frame/confinement'}
    def save():checkpoint(out)
    out['native']={n:{'native':hosts.native_validation(S,A),'first_h':observe._first_h_membership(S,A),'in_zone':all(S.inbox(p) for p,t in A)} for n,A in D.items()};out['seed']=seed_audit(S.physical_system);save()
    if not out['seed']['seed_stable'] or any(x['native']['status']!='MATCH' or x['first_h']['status']!='MATCH' or not x['in_zone'] for x in out['native'].values()):return dict(out,status='REJECTED_NATIVE',first_failed_field='native_seed')
    order=[list(D)[n] for n,A,g in X.order_H(S,[{'path':A} for A in D.values()])];out['order']=order
    if order!=['W','O','P']:return dict(out,status='REJECTED_ORDER',first_failed_field='original_order')
    for label,role in (('W','hist'),):
        pair=model['designated_pairs'][role];out['W_REP']=choices.six_properties(S,W,pair)
        if not out['W_REP']['legal']:return dict(out,status='REJECTED_W_REP',first_failed_field='W_REP')
        listed,bound=history.lemma_510_bounded(S,list(D.values()),W,pair);actual,log,added=history.call_at_complete_local_H(S,W,pair,list(D.values()),node_cap=node_cap,seconds=search_seconds)
        out['calls']['W']={'listed':listed,'actual':actual,'log':log,'added':added,'listed_bound':bound};save()
        if actual.get('call_scope')!='COMPLETE_LOCAL_H':return dict(out,status='UNKNOWN_W_CALL_SCOPE',first_failed_field='W_complete_local_call')
        if hosts.classify_call(actual)=='CAPPED_UNKNOWN':return dict(out,status='UNKNOWN_PERIOD_CAP')
        if hosts.classify_call(actual).startswith('ESCAPE'):
            paid=choices.paid_escape(S,W,actual);out['W_literal_escape']=paid
            return dict(out,status='CONCLUSION1_W' if paid['status']=='MATCH' else 'UNKNOWN_ESCAPE_VALIDATION',first_failed_field='W_enclosing_record')
        if not ord2.good(listed) or not ord2.good(actual):return dict(out,status='NO_LEGAL_W_RECORD',first_failed_field='W_good_enclosing_record')
    listed=out['calls']['W']['listed'];actual=out['calls']['W']['actual']
    alphaI,installedI,rowsI=c3_ledger.build_stage(S,order,D,{'W':listed},P_label='O');out['listed_W_history']=rowsI
    gateI=history_order_gate(S,O,alphaI,node_cap=node_cap,seconds=search_seconds);out['R_history_order']=gateI;save()
    out['binding_history_gate_failed']=gateI['fires'] is True
    out['diagnostic_scope']='ACTUAL_W_HISTORY_ONLY; binding listed423 gate remains failed' if out['binding_history_gate_failed'] and diagnose_actual_history else None
    if not may_audit_actual_history(gateI,diagnose_actual_history):
        return dict(out,status='KILLED_R_HISTORY_ORDER' if gateI['fires'] is True else 'UNKNOWN_HISTORY_ORDER',first_failed_field='R_history_order',qualified_host=False)
    alpha,installed,rows=c3_ledger.build_stage(S,order,D,{'W':actual},P_label='O');out['actual_W_history']=rows
    wr=replay_literal(S.physical_system,actual['E']);out['actual_W_replay']=wr
    out['R_history_order_actual']=gateI if digest(actual['E'])==digest(listed['E']) else history_order_gate(S,O,alpha,node_cap=node_cap,seconds=search_seconds);save()
    if out['R_history_order_actual']['status']!='EXHAUSTED':return dict(out,status='KILLED_ACTUAL_HISTORY_ORDER' if out['R_history_order_actual']['fires'] is True else 'UNKNOWN_ACTUAL_HISTORY_ORDER',qualified_host=False)
    for label,role in (('O','old'),('P','current')):
        A=D[label];pair=model['designated_pairs'][role];six=choices.six_properties(S,A,pair);out[label+'_REP']=six
        if not six['legal']:return dict(out,status='REJECTED_'+label+'_REP',first_failed_field=label+'_REP')
        c,log,added=history.call_at_complete_local_H(S,A,pair,list(D.values()),node_cap=node_cap,seconds=search_seconds);out['calls'][label]={'actual':c,'log':log,'added':added};save()
        if c.get('call_scope')!='COMPLETE_LOCAL_H':return dict(out,status='UNKNOWN_'+label+'_CALL_SCOPE')
        if hosts.classify_call(c)=='CAPPED_UNKNOWN':return dict(out,status='UNKNOWN_PERIOD_CAP')
        if hosts.classify_call(c).startswith('ESCAPE'):
            paid=choices.paid_escape(S,A,c);out[label+'_literal_escape']=paid
            return dict(out,status='CONCLUSION1_'+label if paid['status']=='MATCH' else 'UNKNOWN_ESCAPE_VALIDATION',first_failed_field=label+'_enclosing_record')
        if not ord2.good(c):return dict(out,status='NO_GOOD_'+label+'_RECORD',first_failed_field=label+'_good_enclosing_record')
    oc,pc=(out['calls'][n]['actual'] for n in ('O','P'))
    if oc['leaf']!='P4':return dict(out,status='OLD_CALL_NOT_P4',first_failed_field='old_P4',qualified_host=False)
    if not observe._compatible(S,alpha,O):
        out['source_every_E_diagnostic']=replay_literal(S.physical_system,oc['E'],initial=alpha)
        return dict(out,status='SKIP_POLICY_NO_OLD_REPLAY',first_failed_field='423_SKIP_O_blocked',source_every_E_policy_differs=True,qualified_host=False)
    old=replay_literal(S.physical_system,oc['E'],initial=alpha);out['old_replay']=old;out['actual_old_B']=old['stop'];F=old['retained_word'];out['proper_old_replay']=len(F)<len(oc['E']);out['B_carrier_history']=None if old['stop'] is None else 'seed' if old['stop']['position'] in S.seed else 'W';save()
    if old['stop'] and old['stop']['action']=='NO_LEGAL_ATTACHMENT':return dict(out,status='UNKNOWN_INVALID_OLD_REPLAY')
    if old['stop'] and old['stop']['action']=='WRONG_OWNER' and old['stop']['position'] in S.seed:return dict(out,status='UNKNOWN_STORED_WORD_SEED_CONTRADICTION')
    if not observe._compatible(S,old['assembly'],P):return dict(out,status='P_BLOCKED_BEFORE_CURRENT',first_failed_field='P_compatible',source_every_E_policy_differs=True)
    current=replay_literal(S.physical_system,pc['E'],initial=old['assembly']);out['current_replay']=current;out['meeting_vs_wrong_owner']=branch_meetings(S,pc['E'],pc['k'],current,old['assembly'],[('W',wr),('O',old)])
    if out['meeting_vs_wrong_owner']['seed_wrong_owner_invariant_violation']:return dict(out,status='UNKNOWN_STORED_WORD_SEED_CONTRADICTION')
    if current['stop'] and current['stop']['action']=='NO_LEGAL_ATTACHMENT':return dict(out,status='UNKNOWN_INVALID_CURRENT_REPLAY')
    out['actual_current_C']=out['meeting_vs_wrong_owner']['C_first_wrong_owner'];out['after_P_compatible']=observe._compatible(S,current['assembly'],P)
    fork=observe.aligned_geometric_fork(S,P,F);k=pc['k'];hits=X.ray_hit(P[k][0][0]+P[k+1][0][0],P[k][0][1],F);dold=fork.get('delta_old')
    out['crossing']={'actual_current_k':k,'current_cutoff':P[k:k+2],'fork':fork,'all_F_O_ray_hits':hits,'postfork_F_O_ray_hits':None if dold is None else [n for n in hits if n>=dold-1]}
    target=out['proper_old_replay'] and bool(out['crossing']['postfork_F_O_ray_hits']);out['installed_crossing_configuration']=bool(target)
    out['qualified_host']=bool(not out['binding_history_gate_failed'] and target and len(current['retained_word'])<len(pc['E']) and out['after_P_compatible'] and out['actual_current_C'] and out['actual_current_C']['carrier_history']=='O')
    return dict(out,status='INSTALLED_CROSSING_LOCAL_FIELDS' if target else 'CONTROL_NO_PROPER_INSTALLED_CROSSING',actual_scope='UNSUPPLIED complete physical H/frame/confinement/complete schedule')


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--fixture',type=Path,default=Path(__file__).resolve().parents[1]/'fixtures/hosts/retained_crossing.json');p.add_argument('--out',type=Path,required=True);p.add_argument('--case');p.add_argument('--diagnose-actual-history',action='store_true');p.add_argument('--search-nodes',type=int,default=200000);p.add_argument('--search-seconds',type=float,default=20);p.add_argument('--wall-seconds',type=float,default=240);a=p.parse_args()
    if a.out.exists():raise ValueError('refusing receipt overwrite')
    a.out.parent.mkdir(parents=True,exist_ok=True);data=json.loads(a.fixture.read_text());out={'HEAD':subprocess.check_output(['git','rev-parse','HEAD'],text=True,cwd=Path(__file__).resolve().parents[2]).strip(),'fixture_sha256':hashlib.sha256(a.fixture.read_bytes()).hexdigest(),'source_before_import':BOOT,'status':'UNKNOWN_IN_PROGRESS','attempts':[]}
    def save():a.out.write_text(json.dumps(snapshot(out),sort_keys=True,indent=1)+'\n')
    def timeout(s,f):raise TimeoutError('UNKNOWN_WALL_CAP')
    signal.signal(signal.SIGALRM,timeout);signal.setitimer(signal.ITIMER_REAL,a.wall_seconds);save();start=time.process_time();wall_capped=False
    try:
        for r in data['cases']:
            if a.case and r['id']!=a.case:continue
            before=source_manifest();model=build_case(data,r)
            def partial(row):out['active_attempt']=row;save()
            try:row=audit(model,node_cap=a.search_nodes,search_seconds=a.search_seconds,checkpoint=partial,diagnose_actual_history=a.diagnose_actual_history)
            except (ValueError,KeyError,TypeError,AssertionError,RecursionError,TimeoutError,IndexError) as e:
                row={'id':r['id'],'model':model,'status':'UNKNOWN_EXCEPTION','error':str(e)};wall_capped=isinstance(e,TimeoutError)
            after=source_manifest();row.update(case_id=r['id'],source_before=before,source_after=after)
            if before!=after or before!=BOOT:row['status']='INVALIDATED_SOURCE_CHANGE'
            out['attempts'].append(row);out.pop('active_attempt',None);save()
            if wall_capped:break
        out['not_started']=[r['id'] for r in data['cases'] if (not a.case or r['id']==a.case) and r['id'] not in {x['case_id'] for x in out['attempts']}]
        out['status']='MEASURED_FIXED_CASES' if not out['not_started'] and not any(x['status'].startswith(('UNKNOWN','INVALIDATED')) for x in out['attempts']) else 'UNKNOWN_PARTIAL'
    finally:signal.setitimer(signal.ITIMER_REAL,0);out['cpu_seconds']=time.process_time()-start;save()

if __name__=='__main__':main()
