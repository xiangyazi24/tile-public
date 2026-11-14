"""Read-only geometry/provenance audit of pinned old-P4 receipt records.

A seed-only collision does not supply a loop in E. For a positional E owner,
unit cardinal edges plus distinct lattice vertices exclude nonadjacent edge
crossings; at least four vertices and nonzero shoelace area are also required.
The closing edge is geometric: a bond to requested z does not establish a bond
to the existing owner's different full tile. No new calls or replay execute.
"""
import argparse
import csv
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys
if __package__ in (None,''):
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]));__package__='sim.mw17'
from . import engine,ord2,hosts,observe,shift4_zs
from ..results import digest


def word(raw):return [((n[0],n[1]),n[2]) if len(n)==3 else (tuple(n[0]),n[1]) for n in raw]
def profile(model,t):
    row=model['table_NESW'][t]
    return tuple(row[d] for d in 'NESW') if isinstance(row,dict) else tuple(row)
def key(model,node):return node[0],profile(model,node[1])
def same_word(model,A,B):return [key(model,n) for n in A]==[key(model,n) for n in B]


def load_pin(root,pin):
    p=Path(root)/pin['path'];data=p.read_bytes() if p.exists() else gzip.decompress(Path(str(p)+'.gz').read_bytes())
    if hashlib.sha256(data).hexdigest()!=pin['sha256']:raise ValueError('accepted receipt hash mismatch: '+pin['id'])
    raw=json.loads(data)
    if raw.get('source_commit')!=pin['source_commit']:raise ValueError('accepted receipt source mismatch: '+pin['id'])
    return raw


def polygon(vertices):
    n=len(vertices);edges=list(zip(vertices,vertices[1:]+vertices[:1])) if n else []
    unit=all(abs(a[0]-b[0])+abs(a[1]-b[1])==1 for a,b in edges)
    area=sum(a[0]*b[1]-b[0]*a[1] for a,b in edges)
    valid=n>=4 and len(set(vertices))==n and unit and area!=0
    return {'simple_closed_lattice_curve':valid,'vertices':vertices,'distinct_vertices':len(set(vertices)),
        'unit_cardinal_edges':unit,'signed_area2':area,'edge_simplicity_basis':'unit cardinal grid edges and unique vertices',
        'max_y':max((p[1] for p in vertices),default=None)}


def point_location(point,poly):
    if not poly['simple_closed_lattice_curve']:return 'UNSUPPLIED_NOT_SIMPLE_LOOP'
    x,y=point;vertices=poly['vertices'];inside=False
    for a,b in zip(vertices,vertices[1:]+vertices[:1]):
        if a[0]==b[0] and x==a[0] and min(a[1],b[1])<=y<=max(a[1],b[1]):return 'BOUNDARY'
        if a[1]==b[1] and y==a[1] and min(a[0],b[0])<=x<=max(a[0],b[0]):return 'BOUNDARY'
        if a[0]==b[0] and a[0]>x and min(a[1],b[1])<=y<max(a[1],b[1]):inside=not inside
    return 'INSIDE' if inside else 'OUTSIDE'


def closing_loop(E,z,seed,j):
    position=z[0];owners=[n for n,(p,t) in enumerate(E) if p==position];inseed=position in seed
    out={'proposal':z,'seed_owner':inseed,'E_owner_indices':owners,
        'closing_edge_geometric_only':True,'bond_to_owner_not_inferred_from_bond_to_requested_type':True}
    if inseed and not owners:return dict(out,status='NO_E_ONLY_LOOP',owner_class='SEED',polygon=None)
    if inseed or len(owners)!=1:return dict(out,status='UNSUPPLIED_CLOSING_OWNER',owner_class='AMBIGUOUS_OR_ABSENT',polygon=None)
    c=owners[0];poly=polygon([p for p,t in E[c:]])
    adjacent=bool(E) and abs(E[-1][0][0]-position[0])+abs(E[-1][0][1]-position[1])==1
    poly['simple_closed_lattice_curve']=poly['simple_closed_lattice_curve'] and adjacent
    return dict(out,status='SIMPLE_E_LOOP' if poly['simple_closed_lattice_curve'] else 'DEGENERATE_OR_INVALID_E_LOOP',
        owner_class='NATIVE_PREFIX' if c<=j else 'COPIED_SUFFIX_DIAGNOSTIC',c=c,owner_tile=E[c],closing_step_unit=adjacent,polygon=poly)


def alignment(model,P,F):
    gp,gf=engine.ell_glue(P,model['ell2']),engine.ell_glue(F,model['ell2'])
    if gp is None or gf is None:return {'status':'UNSUPPLIED_SELECTED_ELL','delta_P':None,'delta_F':None}
    p,f=gp['index'],gf['index'];limit=min(len(P)-p,len(F)-f)
    geometric=next((n for n in range(limit) if P[p+n][0]!=F[f+n][0]),None)
    typed=next((n for n in range(limit) if key(model,P[p+n])!=key(model,F[f+n])),None)
    common=gp['sign']==gf['sign'] and same_word(model,P[p:p+2],F[f:f+2])
    result={'p':p,'f':f,'delta_P':None if geometric is None else p+geometric,'delta_F':None if geometric is None else f+geometric,
        'first_fulltype_difference':None if typed is None else [p+typed,f+typed],'common_selected_fulltile_edge':common,
        'status':'GEOMETRIC_FORK' if geometric is not None else 'UNSUPPLIED_EXHAUSTED_OR_IDENTICAL'}
    if geometric is not None and geometric>=2 and common:
        a,b=p+geometric,f+geometric;incoming=engine.heading(P[a-2][0],P[a-1][0]);old=engine.heading(F[b-1][0],F[b][0]);current=engine.heading(P[a-1][0],P[a][0]);eps=gp['sign']
        ro,rc=engine.turn_rank(incoming,old,eps),engine.turn_rank(incoming,current,eps)
        result['SIDE_FP']={'scope':'old F versus complete P at aligned geometric fork, not current retained F or four-piece curve',
            'incoming':incoming,'old_direction':old,'current_direction':current,'epsilon':eps,'old_turn_rank':ro,'current_turn_rank':rc,
            'older_priority':None if ro is None or rc is None else ro>rc,
            'SIDE_FP_old_nonpriority':None if ro is None or rc is None else ro<rc}
    return result


def seam_evidence(model,row,F,P,contact):
    closed=row.get('installed_H',row.get('installed_closure'))
    if not closed:return {'status':'UNSUPPLIED_NO_ACTUAL_CLOSURE_RECEIPT'}
    words={name:word(A) for name,A in closed.get('words',{}).items()};proofs=closed.get('derivations',{})
    recorded=[]
    for name,entry in proofs.items():
        proof=entry.get('first_derivation',{})
        if proof.get('operator')=='FROZEN_PREFIX/H' and proof.get('right')=='P':recorded.append({'word':name,'proof':proof})
    if contact is None:return {'status':'NO_LOOP_CONTACT','recorded_prefix_P_seams':recorded}
    if not contact['F_indices']:return {'status':'UNSUPPLIED_LOOP_VERTEX_NOT_RETAINED','recorded_prefix_P_seams':recorded}
    a,r=contact['P_index'],contact['F_indices'][0];candidate=F[:r+1]+P[a+1:]
    ids=[name for name,A in words.items() if contact['fulltype_agreement'] and same_word(model,candidate,A)]
    witnesses=[];catalog=row.get('closed_calls',row.get('closed_domain_calls',{})).get('O',{})
    for n,call in enumerate(catalog.get('calls',[])):
        c=call.get('certificate',{})
        for field in ('A_R','A_S'):
            if c.get(field):
                chosen=[name for name,A in words.items() if same_word(model,word(c[field]),A)]
                if chosen:witnesses.append({'call_index':n,'leaf':c.get('leaf'),'pair':[c.get('i'),c.get('j')],'source_field':field,'admitted_word_ids':chosen,
                    'first_contact_word_match':any(name in ids for name in chosen),
                    'recorded_prefix_P_derivations':[r for r in recorded if r['word'] in chosen]})
    policies=row.get('closed_policies',row.get('policies',{}));bindings=[];settled=bool(policies)
    for policy,result in policies.items():
        stages=[s for s in result.get('stages',[]) if s.get('word')=='O' and s.get('action')=='REPLAY']
        if len(stages)!=1:settled=False;continue
        stage=stages[0];pair=stage.get('pair',{});matches=[(n,crow['certificate']) for n,crow in enumerate(catalog.get('calls',[]))
            if all(crow.get('certificate',{}).get(k)==pair.get(k) for k in ('i','j')) and crow.get('certificate',{}).get('leaf')==stage.get('leaf')]
        if len(matches)!=1:settled=False;continue
        index,c=matches[0];chosen=[w for w in witnesses if w['call_index']==index]
        bindings.append({'policy':policy,'executed_O_pair':pair,'leaf':c.get('leaf'),'unique_catalog_call_index':index,
            'first_contact_word_is_chosen_source':any(w['first_contact_word_match'] for w in chosen),'chosen_sources':chosen,
            'binding_basis':'pinned executed O REPLAY pair+leaf identifies one accepted closed-catalog certificate'})
    return {'status':'PINNED_CLOSURE_WORD_COMPARISON','first_contact_splice_admitted_word_ids':ids,
        'first_contact_is_catalog_old_call_witness_seam':any(w['first_contact_word_match'] for w in witnesses),'catalog_old_sources':witnesses,
        'policy_binding_status':'MATCH' if settled else 'UNSUPPLIED_POLICY_BINDING',
        'first_contact_is_executed_policy_old_source_seam':any(b['first_contact_word_is_chosen_source'] for b in bindings) if settled else None,
        'executed_policy_bindings':bindings,
        'recorded_prefix_P_seams':recorded,'scope':'exact admitted-word/source binding only; no inferred policy causation'}


def contact_inventory(model,P,F,c,delta):
    contacts=[{'P_index':a,'F_indices':[r],'position':p,'P_type':t,'F_types':[u],
        'fulltype_agreement':key(model,(p,t))==key(model,(q,u))} for a,(p,t) in enumerate(P) for r,(q,u) in enumerate(F) if p==q]
    def last(rows):return max(rows,key=lambda x:(x['P_index'],x['F_indices'][0])) if rows else None
    loop=[r for r in contacts if r['F_indices'][0]>=c];typed=[r for r in contacts if r['fulltype_agreement']]
    looptyped=[r for r in loop if r['fulltype_agreement']]
    after=lambda rows:None if delta is None else last([r for r in rows if r['P_index']>=delta])
    whole=last(typed);post=after(typed)
    return {'tie_rule':'maximum (P index,F index), no hidden index realignment',
        'last_loop_positional':last(loop),'last_loop_fulltyped':last(looptyped),
        'postfork_last_loop_positional':after(loop),'postfork_last_loop_fulltyped':after(looptyped),
        'global_last_F_fulltyped':whole,'postfork_global_last_F_fulltyped':post,
        'whole_and_postfork_F_last_agree':None if delta is None else whole==post,
        'all_loop_contacts':loop}


def splice_ray_audit(model,F,P,contact,k):
    a,r=contact['P_index'],contact['F_indices'][0];S=F[:r+1]+P[a+1:];col=F[k][0][0]+F[k+1][0][0];height=F[k][0][1]
    Phits=engine.ray_hit(col,height,P);hits=engine.ray_hit(col,height,S)
    crossings=[{'P_edge_index':t,'endpoints':P[t:t+2],'direction':engine.heading(P[t][0],P[t+1][0]),
        'relative_to_contact':'BEFORE' if t<a else 'JOIN_EDGE' if t==a else 'AFTER',
        'retained_in_splice':t>=a,'splice_edge_index':None if t<a else r+(t-a)} for t in Phits]
    preserved=len(S)>k+1 and same_word(model,F[k:k+2],S[k:k+2])
    return S,{'a_star':a,'r_star':r,'old_cutoff_k':k,'old_cutoff_ray':{'col2':col,'y':height},
        'whole_P_crossings':crossings,'crossings_after_a':[v for v in crossings if v['relative_to_contact']=='AFTER'],
        'join_edge_crossings':[v for v in crossings if v['relative_to_contact']=='JOIN_EDGE'],
        'old_cutoff_fulltype_edge_preserved':preserved,'splice_ray_hit_indices':hits,
        'splice_cutoff_visible':not hits if preserved else None,
        'splice_ray_hit_sources':[{'splice_edge_index':t,'source':'OLD_F' if t<r else 'P_JOIN_OR_TAIL',
            'P_edge_index':None if t<r else a+(t-r)} for t in hits],
        'join_fulltype_agreement':contact['fulltype_agreement'],'splice_word_sha256':digest(S),'splice_tiles':len(S)}


def splice_report(model,row,F,P,contact,c):
    if contact is None:return {'status':'UNSUPPLIED_NO_CONTACT'}
    S,result=splice_ray_audit(model,F,P,contact,c['k'])
    if contact['fulltype_agreement']:
        result['shared_core_native_validation_invoked']=True
        try:
            system=shift4_zs.system(model);native=hosts.native_validation(system,S)
            result['native_validation']=native;result['first_h']=observe._first_h_membership(system,S)
            result['in_original_zone']=all(system.inbox(p) for p,t in S)
            result['status']='LITERAL_TYPED_SPLICE_CHECKED'
        except (ValueError,KeyError,TypeError) as error:result.update(status='UNKNOWN_SPLICE_VALIDATION',error=str(error))
    else:result.update(status='NOT_ADMITTED_WRONGTYPE_JOIN',native_validation={'status':'UNSUPPLIED_WRONGTYPE_JOIN'})
    E=word(c['E']);d=next((n for n,(a,b) in enumerate(zip(E,S)) if key(model,a)!=key(model,b)),None)
    if d is None and len(S)>len(E):d=len(E)
    result['actual_fulltype_departure']={'first_different_index':d,'last_shared_index':None if d is None else d-1,
        'is_seam_r_the_departure':None if d is None else d-1==contact['F_indices'][0],
        'reference_successor':None if d is None else E[d] if d<len(E) else word([c['z']])[0],
        'splice_successor':None if d is None or d>=len(S) else S[d]}
    result['actual_closure_comparison']=seam_evidence(model,row,F,P,contact)
    return result


def protected_exit(model,row,F,P,c,loop,align):
    if loop['status']!='SIMPLE_E_LOOP':return {'status':'UNSUPPLIED_NO_SIMPLE_E_LOOP'}
    contacts=contact_inventory(model,P,F,loop['c'],align['delta_P']);out={'status':'LITERAL_LAST_CONTACT_AUDIT','contacts':contacts,
        'loop_full_retention':same_word(model,F,word(c['E'])),'scope':'finite saved paths; actual-H/induction exclusions not assumed'}
    anchors={'last_loop_positional':contacts['last_loop_positional'],'last_loop_fulltyped':contacts['last_loop_fulltyped'],
        'global_last_F_fulltyped':contacts['global_last_F_fulltyped']}
    out['splices']={name:splice_report(model,row,F,P,anchor,c) for name,anchor in anchors.items()}
    for name,report in out['splices'].items():
        if anchors[name] is not None:
            report['anchor_at_or_after_current_fork']=None if align['delta_P'] is None else anchors[name]['P_index']>=align['delta_P']
            report['anchor_at_or_after_old_aligned_fork']=None if align['delta_F'] is None else anchors[name]['F_indices'][0]>=align['delta_F']
    looplast=anchors['last_loop_fulltyped'];F_last=anchors['global_last_F_fulltyped']
    out['loop_and_whole_F_same_anchor']=looplast==F_last
    out['loop_and_whole_F_splice_same_word']=None
    if looplast is not None and F_last is not None:
        a,r=looplast['P_index'],looplast['F_indices'][0];b,s=F_last['P_index'],F_last['F_indices'][0]
        out['loop_and_whole_F_splice_same_word']=same_word(model,F[:r+1]+P[a+1:],F[:s+1]+P[b+1:])
    alternatives=[]
    primary=out['splices']['global_last_F_fulltyped'];binding=primary.get('actual_closure_comparison',{})
    triggers=[name for name,report in out['splices'].items() if report.get('crossings_after_a') or report.get('join_edge_crossings')]
    out['alternative_policy_trigger_anchors']=triggers
    if triggers:
        closed=row.get('installed_H',row.get('installed_closure',{}));inventory=closed.get('prefix_inventory',{});words={n:word(A) for n,A in closed.get('words',{}).items()}
        if binding.get('policy_binding_status')=='MATCH':
            for policy in binding['executed_policy_bindings']:
                for source in policy['chosen_sources']:
                    for recorded in source['recorded_prefix_P_derivations']:
                        proof=recorded['proof'];a,r=proof['right_index'],proof['left_index'];prefix=inventory.get(proof['left'],{})
                        valid=0<=a<len(P) and 0<=r<len(F) and key(model,P[a])==key(model,F[r])
                        authenticated=prefix.get('word_sha256')==digest(F) and prefix.get('tiles')==len(F)
                        same=valid and same_word(model,F[:r+1]+P[a+1:],words[recorded['word']])
                        alternatives.append({'policy':policy['policy'],'word':recorded['word'],'P_index':a,'F_index':r,
                            'typed_contact_verified':valid,'old_prefix_inventory_authenticated':authenticated,
                            'splice_matches_actual_chosen_word':same,'same_anchor_as_global_last':F_last is not None and [a,r]==[F_last['P_index'],F_last['F_indices'][0]],
                            'scope':'actual policy-selected witness source/recorded seam only, no invented alternative'})
        verified=[a for a in alternatives if a['typed_contact_verified'] and a['old_prefix_inventory_authenticated'] and a['splice_matches_actual_chosen_word']]
        out['alternative_policy_contact_status']='BOUND_RECORDED_CONTACTS' if verified else 'UNSUPPLIED_NO_VERIFIED_ALTERNATIVE_POLICY_CONTACT'
        out['verified_alternative_policy_contacts']=verified
    else:out['alternative_policy_contact_status']='NOT_REQUESTED_NO_JOIN_OR_LATER_CROSSING'
    out['alternative_policy_contacts']=alternatives
    return out


def audit_row(model,row):
    out={'id':row.get('id','SHIFT'),'input_attempt_status':row.get('status'),'first_input_failure':row.get('first_failed_field',row.get('first_failure'))}
    c=row.get('calls',row.get('raw_calls',{})).get('old',{}).get('certificate')
    if not c:return dict(out,status='UNSUPPLIED_NO_OLD_CALL')
    out.update(old_leaf=c.get('leaf'),old_pair=[c.get('i'),c.get('j')],old_actual_k=c.get('k'),certificate_sha256=digest(c))
    if c.get('leaf')!='P4':return dict(out,status='NOT_APPLICABLE_OLD_NON_P4')
    out['old_good']=ord2.good(c);E=word(c['E']);Q=None if c.get('Q') is None else word(c['Q']);zraw=c.get('z_Q',c.get('z'))
    if zraw is None:return dict(out,status='UNSUPPLIED_CLOSING_PROPOSAL')
    z=word([zraw])[0];seed={p:t for p,t in word(model['seed'])};loop=closing_loop(E,z,seed,c['j']);out['P3_closing']=loop
    out['E_equals_Q_positioned_fulltype']=None if Q is None else same_word(model,E,Q)
    Fraw=row.get('old_replay',{}).get('retained_word');basis='supplied measured retained word'
    if Fraw is None:
        auth=row.get('old_F_authentication',{})
        if auth.get('retained_tiles')==len(E) and auth.get('retained_sha256')==digest(c['E']):Fraw=c['E'];basis='inferred-from-matching-recorded-digest-and-length; no physical replay rerun'
    F=None if Fraw is None else word(Fraw);out['F_equals_E']=None if F is None else same_word(model,F,E);out['F_evidence_basis']=basis if F is not None else 'UNSUPPLIED'
    out['status']='AUDITED_OLD_P4_GEOMETRY';out['old_record_scope']='good P4' if out['old_good'] else 'unadmitted/non-good P4'
    if F is None:return out
    P=word(model['paths']['P']);align=alignment(model,P,F);out['alignment']=align;delta=align['delta_P'];poly=loop['polygon']
    out['all_height_h_points_outside']=None;out['first_loop_contact']=None
    if poly is not None:
        out['loop_max_y_below_h']=poly['max_y']<model['h'];out['h']=model['h']
        if poly['simple_closed_lattice_curve'] and out['loop_max_y_below_h']:out['all_height_h_points_outside']=True
        out['height_outside_basis']='strict max boundary y<h suffices; otherwise UNSUPPLIED'
        out['P_delta_position']=None if delta is None else P[delta][0]
        out['P_delta_location']=None if delta is None else point_location(P[delta][0],poly)
        if delta is not None:
            vertices=set(poly['vertices'])
            for a in range(delta,len(P)):
                if P[a][0] in vertices:
                    indices=[r for r,(p,t) in enumerate(F) if p==P[a][0] and r>=loop['c']]
                    out['first_loop_contact']={'P_index':a,'F_indices':indices,'position':P[a][0],
                        'P_type':P[a][1],'F_types':[F[r][1] for r in indices],
                        'fulltype_agreement':bool(indices) and all(key(model,P[a])==key(model,F[r]) for r in indices)}
                    break
    out['closure_seam_evidence']=seam_evidence(model,row,F,P,out['first_loop_contact'])
    out['loop_installed_in_full']=out['F_equals_E'] is True and loop['status']=='SIMPLE_E_LOOP'
    out['protected_exit']=protected_exit(model,row,F,P,c,loop,align)
    return out


def run(root,spec):
    rows=[]
    for pin in spec['inputs']:
        raw=load_pin(root,pin)
        if pin['id']=='SHIFT':
            data=(Path(root)/pin['fixture']).read_bytes()
            if hashlib.sha256(data).hexdigest()!=pin['fixture_sha256']:raise ValueError('SHIFT fixture pin mismatch')
            entries=[(json.loads(data),raw)]
        else:entries=[(r.get('model'),r) for r in raw['attempts']]
        for model,row in entries:
            result=audit_row(model,row) if model is not None else {'id':row.get('id'),'status':'UNSUPPLIED_MODEL','input_attempt_status':row.get('status')}
            result.update(input_id=pin['id'],input_sha256=pin['sha256'],input_source_commit=pin['source_commit']);rows.append(result)
    nativechecks=sum(bool(report.get('shared_core_native_validation_invoked')) for row in rows for report in row.get('protected_exit',{}).get('splices',{}).values())
    return {'status':'MATCH_INPUT_COVERAGE' if len(rows)==spec['expected_rows'] else 'UNKNOWN_MISSING_ROWS','rows':rows,'row_count':len(rows),
        'scope':spec['scope'],'new_raw_calls':0,'new_record_history_replays':0,'new_physical_replays':None,
        'shared_core_splice_validation_invocations':nativechecks,
        'physical_validation_scope':'native_validation/validate_word may internally validate a trace; internal replay calls are not separately instrumented, so no zero-replay claim',
        'addendum_scope':'zy2 whole/postfork last contacts, complete-P ray crossings, concrete shared-core splice validation; no growth enumeration'}


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--out',required=True);a=p.parse_args();root=Path(__file__).resolve().parents[2]
    source=root/'sim/fixtures/hosts/p3_loop_zy.json';data=source.read_bytes();spec=json.loads(data);target=Path(a.out);table=target.with_suffix('.tsv')
    if target.exists() or table.exists():raise ValueError('refusing audit/table overwrite')
    out=run(root,spec);out.update(source_commit=subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip(),spec_sha256=hashlib.sha256(data).hexdigest(),driver_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    target.parent.mkdir(parents=True,exist_ok=True);target.write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')
    fields=['input','id','status','old_leaf','closing_owner','seed_stop','c','loop_simple','F_equals_E','delta_P','delta_F','delta_location','loop_max_y','all_h_outside','older_priority','SIDE_FP_old_nonpriority','first_contact_P','first_contact_F','catalog_witness_seam','executed_policy_witness_seam','last_loop_P','last_loop_F','postfork_last_loop_P','global_last_F_P','global_last_F_index','P_cutoff_ray_edges','ray_after_last','ray_join_last','last_splice_visible','last_splice_native_status','last_splice_policy_witness']
    with table.open('w',newline='') as handle:
        writer=csv.DictWriter(handle,fieldnames=fields,delimiter='\t');writer.writeheader()
        for r in out['rows']:
            closing=r.get('P3_closing',{});poly=closing.get('polygon') or {};contact=r.get('first_loop_contact') or {};align=r.get('alignment',{});side=align.get('SIDE_FP',{});seam=r.get('closure_seam_evidence',{})
            values=[r['input_id'],r['id'],r['status'],r.get('old_leaf'),closing.get('owner_class'),closing.get('seed_owner'),closing.get('c'),poly.get('simple_closed_lattice_curve'),r.get('F_equals_E'),align.get('delta_P'),align.get('delta_F'),r.get('P_delta_location'),poly.get('max_y'),r.get('all_height_h_points_outside'),side.get('older_priority'),side.get('SIDE_FP_old_nonpriority'),contact.get('P_index'),contact.get('F_indices'),seam.get('first_contact_is_catalog_old_call_witness_seam'),seam.get('first_contact_is_executed_policy_old_source_seam')]
            exit=r.get('protected_exit',{});contacts=exit.get('contacts',{});last=contacts.get('last_loop_fulltyped') or {};post=contacts.get('postfork_last_loop_fulltyped') or {};globalF=contacts.get('global_last_F_fulltyped') or {};report=exit.get('splices',{}).get('global_last_F_fulltyped',{})
            values.extend([last.get('P_index'),last.get('F_indices'),post.get('P_index'),globalF.get('P_index'),globalF.get('F_indices'),
                [v['P_edge_index'] for v in report['whole_P_crossings']] if 'whole_P_crossings' in report else None,
                [v['P_edge_index'] for v in report['crossings_after_a']] if 'crossings_after_a' in report else None,
                [v['P_edge_index'] for v in report['join_edge_crossings']] if 'join_edge_crossings' in report else None,
                report.get('splice_cutoff_visible'),report.get('native_validation',{}).get('status'),
                report.get('actual_closure_comparison',{}).get('first_contact_is_executed_policy_old_source_seam')])
            writer.writerow({name:'UNKNOWN' if value is None else value for name,value in zip(fields,values)})


if __name__=='__main__':main()
