"""Literal enclosing-branch departure/recontact audits over finite supplied words.

No family census is performed. An explicit checked member refutes emptiness;
absence of such a member says nothing about the complete family or physical H.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time
if __package__ in (None,''):
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]));__package__='sim.mw17'
from . import engine,hosts,observe,ord2,shift4_zs,rep_choice_zo3 as choices
from ..core import replay_literal,seed_audit
from ..results import digest,snapshot


def p4_candidate_fields(S,original,certificate,word):
    """Independently expose literal path, ray, ell and priority-family fields."""
    word=hosts._word(word);E=hosts._word(certificate['Q']);k=certificate['j'];g=engine.ell_glue(original,S.ell2);gw=engine.ell_glue(word,S.ell2)
    native=hosts.native_validation(S,word);height=observe._first_h_membership(S,word)
    same=lambda a,b:a[0]==b[0] and observe._type_equal(S,a[1],b[1])
    ell=bool(g and gw and all(g[v]==gw[v] for v in ('col2','y','sign')) and all(same(a,b) for a,b in zip(original[g['index']:g['index']+2],word[gw['index']:gw['index']+2])))
    members,records=engine.candidate_family(S,[word],E,hosts._word([certificate['z_Q']])[0],k,g,certificate['eps'])
    hits=engine.ray_hit(E[k][0][0]+E[k+1][0][0],E[k][0][1],word)
    return {'native':native,'first_h':height,'in_zone':all(S.inbox(p) for p,t in word),'same_positioned_fulltype_ell':ell,
        'cutoff_visible':not hits,'cutoff_hiding_edges':hits,'family_record':records[0],'mechanical_member':bool(members),
        'admitted_supplied_member':bool(members) and native['status']=='MATCH' and height['status']=='MATCH' and ell and all(S.inbox(p) for p,t in word),
        'complete_family_scope':'UNSUPPLIED; explicit supplied candidate only'}


def last_branch_departure(S,P,E,k,u,excluded,*,eps=1):
    """Whole-P last positional installed-branch contact, including E's endpoint.

    The omitted next request is the endpoint comparator; never access E[len(E)].
    Wrong-type contacts retain geometry but cannot certify a compatible departure.
    """
    contacts=[(a,v) for a,(p,t) in enumerate(P) if a>k for v in range(k+1,u) if p==E[v][0]]
    if not contacts:return {'status':'NO_INSTALLED_BRANCH_CONTACT','contacts':[]}
    a,v=max(contacts);typed=observe._type_equal(S,P[a][1],E[v][1]);result={'contacts':contacts,'P_index':a,'E_index':v,'typed':typed}
    if a+1>=len(P):return dict(result,status='P_EXHAUSTED')
    successor=E[v+1] if v+1<len(E) else excluded
    incoming=engine.heading(E[v-1][0],E[v][0]);rp=engine.turn_rank(incoming,engine.heading(P[a][0],P[a+1][0]),eps);rr=engine.turn_rank(incoming,engine.heading(E[v][0],successor[0]),eps)
    return dict(result,status='MEASURED_LITERAL_DEPARTURE',reference_successor=successor,reference_uses_excluded=v+1==len(E),
        current_turn_rank=rp,reference_turn_rank=rr,strict_nonpriority=None if not typed or rp is None or rr is None else rp<rr,
        scope='literal local contact; actual strict-stage admission separate')


def audit_model(entry,*,deadline):
    model=entry['model'];S=shift4_zs.system(model);O,P=(hosts._word(model['paths'][n]) for n in ('O','P'))
    out={'id':entry['id'],'provenance':entry['provenance'],'scope':'LOCAL_ONLY fixed H2; not complete physical H/frame/confinement/history',
         'historical_family_checks':{'authority':'HISTORICAL_RECEIPT_ONLY_NOT_REEXECUTED','records':entry['historical_family_checks']},'calls':{},'supplied_candidate_checks':{}}
    out['native']={n:{'validation':hosts.native_validation(S,A),'first_h':observe._first_h_membership(S,A),'in_zone':all(S.inbox(pos) for pos,t in A)} for n,A in (('O',O),('P',P))}
    out['seed_audit']=seed_audit(S.physical_system)
    if not out['seed_audit']['seed_stable'] or any(x['validation']['status']!='MATCH' or x['first_h']['status']!='MATCH' or not x['in_zone'] for x in out['native'].values()):
        return dict(out,status='REJECTED_NATIVE',first_failed_field='native_position_simple_positive_seedclear_firsth')
    for role,A in (('old',O),('current',P)):
        if time.process_time()>=deadline:return dict(out,status='UNKNOWN_CPU_CAP')
        pair=model['designated_pairs'][role];six=choices.six_properties(S,A,pair);out[role+'_six']=six
        if not six['legal']:return dict(out,status='REJECTED_REP',first_failed_field=role+'_REP')
        c,bound=choices.call_with_bounds(S,[O,P],A,pair);out['calls'][role]={'certificate':c,'bound':bound,'raw_class':hosts.classify_call(c),'good':ord2.good(c)}
        if hosts.classify_call(c)=='CAPPED_UNKNOWN':return dict(out,status='UNKNOWN_PERIOD_CAP')
    oc,pc=(out['calls'][r]['certificate'] for r in ('old','current'))
    for label,W in entry['supplied_candidates'].items():out['supplied_candidate_checks'][label]=p4_candidate_fields(S,P,pc,W)
    if oc.get('leaf')!='P4' or not ord2.good(oc):return dict(out,status='REJECTED_OLD_CALL',first_failed_field='old_good_P4')
    old=replay_literal(S.physical_system,oc['E']);F=old['retained_word'];out['old_replay']=old
    contacts=[(a,r) for a,(p,t) in enumerate(P) for r,(q,v) in enumerate(F) if p==q and observe._type_equal(S,t,v)];out['global_last_old_contact']=max(contacts,default=None)
    if pc.get('leaf')=='ESCAPE':
        paid=choices.paid_escape(S,P,pc)
        return dict(out,status='CONCLUSION1' if paid['status']=='MATCH' else 'UNKNOWN_ESCAPE_VALIDATION',first_failed_field='current_enclosing_call',literal_escape=paid)
    if isinstance(pc.get('E'),list):
        out['replay_admission']='FINITE_H2_GOOD_CALL' if ord2.good(pc) else 'DIAGNOSTIC_NON_GOOD_CALL'
        replay=replay_literal(S.physical_system,pc['E'],initial=old['assembly']);out['current_replay']=replay;u=len(replay['retained_word']);out['strict']=u<len(pc['E']);out['after_P_compatible']=observe._compatible(S,replay['assembly'],P)
        out['last_departure']=last_branch_departure(S,P,pc['E'],pc['k'],u,pc['z'],eps=pc['eps']);out['postcutoff_old_contacts']=[x for x in contacts if x[0]>pc['k']]
        if replay['stop'] and replay['stop']['action']=='NO_LEGAL_ATTACHMENT':return dict(out,status='UNKNOWN_INVALID_REPLAY')
    if any(x['admitted_supplied_member'] for x in out['supplied_candidate_checks'].values()):return dict(out,status='FIXED_CURRENT_P4_FAMILY_NONEMPTY',first_failed_field='current_call_and_explicit_family')
    if not ord2.good(pc):return dict(out,status='REJECTED_CURRENT_CALL',first_failed_field='current_good_flags')
    return dict(out,status='NO_STRICT_OLD_OWNER_STAGE' if not out.get('strict') else 'UNRESOLVED_LOCAL_STAGE',first_failed_field='strict_old_owner_replay' if not out.get('strict') else 'actual_scope_unsupplied')


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--fixture',type=Path,default=Path(__file__).resolve().parents[1]/'fixtures/hosts/branch_departure.json');p.add_argument('--out',type=Path,required=True);p.add_argument('--seconds',type=float,default=60);a=p.parse_args()
    if a.out.exists():raise ValueError('refusing receipt overwrite')
    a.out.parent.mkdir(parents=True,exist_ok=True);raw=a.fixture.read_bytes();data=json.loads(raw);start=time.process_time()
    out={'fixture_sha256':hashlib.sha256(raw).hexdigest(),'sim_commit':subprocess.check_output(['git','rev-parse','HEAD'],cwd=Path(__file__).resolve().parents[2],text=True).strip(),'status':'UNKNOWN_IN_PROGRESS','models':[]}
    def save():a.out.write_text(json.dumps(snapshot(out),sort_keys=True,indent=1)+'\n')
    save()
    try:
        for entry in data['models']:out['models'].append(audit_model(entry,deadline=start+a.seconds));save()
        out['status']='MEASURED_FIXED_MODELS' if not any(r['status'].startswith('UNKNOWN') for r in out['models']) else 'UNKNOWN_PARTIAL';save()
    finally:out['cpu_seconds']=time.process_time()-start;save()


if __name__=='__main__':main()
