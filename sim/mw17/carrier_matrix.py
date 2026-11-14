"""Least literal stop carriers and printed pair-case diagnostics on cached words.

The supplied record ordinal is not a complete Section-6 history index. Membership
of the INSTALLED full tile, chronological birth, and whole-word conflict minima
are separate observations. Proper carriers receive no further geometric audit.
"""
import argparse,gzip,hashlib,json,signal,subprocess,sys,time
from pathlib import Path
if __package__ in (None,''):
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]));__package__='sim.mw17'
def source_manifest():
    root=Path(__file__).resolve().parents[1]
    return {p:hashlib.sha256(Path(p).read_bytes()).hexdigest() for p in sorted(subprocess.check_output(['rg','--files',str(root),'-g','*.py'],text=True).splitlines())}
BOOT=source_manifest()
from . import engine,hosts,observe,shift4_zs,actual_history,sidefp_chain,endpoint_branch
from ..core import replay_literal
from ..results import snapshot,digest


def geometric_case(S,P,F):
    gp,gf=engine.ell_glue(P,S.ell2),engine.ell_glue(F,S.ell2)
    out={'P_key':gp,'retained_key':gf,'scope':'printed geometric pair relation only; source-stage activation separate'}
    if gp is None:return dict(out,case='UNSUPPLIED_CURRENT_KEY')
    if gf is None:return dict(out,case='CASE2',reason='retained word does not reach ell')
    if (gp['col2'],gp['y'])!=(gf['col2'],gf['y']):return dict(out,case='CASE2',reason='different selected visible-glue positions')
    if gp['sign']==-gf['sign']:return dict(out,case='CASE1',reason='same position, opposite sign')
    if gp['sign']==gf['sign']:return dict(out,case='CASE3',reason='same position and sign')
    return dict(out,case='UNSUPPLIED_SIGN')


def first_conflict(S,E,F):
    return next(({'E_index':n,'F_indices':[r for r,(q,u) in enumerate(F) if q==p and not observe._type_equal(S,t,u)],'position':p} for n,(p,t) in enumerate(E) if any(q==p and not observe._type_equal(S,t,u) for q,u in F)),None)


def carrier_query(S,P,E,u,alpha,records,*,current_rank,named_old='O'):
    """Observe C_u and K_P over exactly the supplied retained histories."""
    out={'u':u,'E_tiles':len(E),'literal_history_count':len(records),'current_original_printed_rank':current_rank,'scope':'minima ONLY over supplied literal histories; no actual full-history minimality claim','carriers':[],'whole_E_conflicts':[]}
    for index,r in enumerate(records):
        if r['literal_index']!=index:raise ValueError('literal history indices must be consecutive chronological ordinals')
        F=r['replay']['retained_word'];conflict=first_conflict(S,E,F)
        if conflict is not None:out['whole_E_conflicts'].append({'literal_index':index,'history_id':r['id'],**conflict})
    out['least_literal_whole_conflict']=out['whole_E_conflicts'][0]['literal_index'] if out['whole_E_conflicts'] else None
    if u==len(E):return dict(out,status='COMPLETE_NO_STOP_CARRIER',least_literal_carrier=None)
    if not 0<=u<len(E):raise ValueError('invalid current stop index')
    p,t=E[u];installed=alpha.get(p);out['wrong_request']={'position':p,'type':t,'installed_type':installed,'requested_NESW':[S.types[t][d] for d in 'NESW'],'installed_NESW':None if installed is None else [S.types[installed][d] for d in 'NESW']}
    if installed is None or observe._type_equal(S,t,installed):return dict(out,status='UNSUPPLIED_NOT_A_WRONG_OWNER',least_literal_carrier=None)
    for r in records:
        F=r['replay']['retained_word'];indices=[n for n,(q,v) in enumerate(F) if q==p and observe._type_equal(S,v,installed)]
        if not indices:continue
        consistent=all(q in alpha and observe._type_equal(S,v,alpha[q]) for q,v in F);full=actual_history.physical_key(S,F)==actual_history.physical_key(S,r['E'])
        out['carriers'].append({'literal_index':r['literal_index'],'history_id':r['id'],'original_printed_rank':r['original_rank'],'F_indices':indices,'installed_type':installed,'request_differs_fulltype':not observe._type_equal(S,t,installed),'first_E_conflict':first_conflict(S,E,F),'all_F_installed_consistent':consistent,'selected_replay_complete':full,'retained_tiles':len(F),'stored_tiles':len(r['E']),'fixed_leaf':r.get('leaf')})
    birth={'history_id':'seed','index':None} if p in S.seed else None
    for r in records:
        if birth is not None:break
        e=next((e for e in r['replay']['events'] if e['action']=='GROW' and e['position']==p),None)
        if e is not None:birth={'history_id':r['id'],'literal_index':r['literal_index'],'index':e.get('index')}
    out['birth']=birth;out['seed_membership']=p in S.seed;out['literal_current_position']=len(records)
    if not out['carriers']:return dict(out,status='UNSUPPLIED_SEED_OR_MISSING_CARRIER',least_literal_carrier=None)
    selected=out['carriers'][0];m=selected['literal_index'];r=records[m];out.update(least_literal_carrier=m,selected_history_id=r['id'],selected=selected,selected_pair_case=geometric_case(S,P,r['replay']['retained_word']),selected_differs_named_old=r['id']!=named_old,named_old_is_carrier=any(c['history_id']==named_old for c in out['carriers']))
    named=next((r for r in records if r['id']==named_old),None);out['named_old_pair_case']=None if named is None else geometric_case(S,P,named['replay']['retained_word'])
    out['earlier_whole_E_conflicts_after_u']=[c for c in out['whole_E_conflicts'] if c['literal_index']<m and c['E_index']>u]
    out['minimum_whole_conflict_equals_stop_carrier']=out['least_literal_whole_conflict']==m
    out['literal_E_compatible_before_selected']=not any(c['literal_index']<m for c in out['whole_E_conflicts']) and all(p not in S.seed or observe._type_equal(S,t,S.seed[p]) for p,t in E)
    out['selected_literal_index_is_prior']=m<len(records)
    out['least_carrier_equals_known_birth']=None if birth is None or birth.get('history_id')=='seed' else birth.get('literal_index')==m
    out['selected_original_precedes_current']=r['original_rank'] is not None and current_rank is not None and r['original_rank']<current_rank
    out['actual_case_activation']='UNSUPPLIED: complete fixed-call history/frame/confinement not supplied; literal ordinal is not a Section-6 index'
    out['proper_carrier_policy']='STOP after membership/case/completeness classification; no proper-row argument attempted' if not selected['selected_replay_complete'] else 'complete literal replay recorded; no automatic complete-old consumer claim'
    return dict(out,status='MEASURED_LITERAL_CARRIER')


def read_pinned(path,pin):return sidefp_chain.read_pinned(path,pin)


def endpoint_no_hider(S,P,O,old,current,alpha,A):
    obj=endpoint_branch.endpoint_objects(S,P,O,A,old);out={'endpoint':obj,'scope':'finite field check only, NOT Theorem5.11 enclosure/terminal-turn proof'}
    if obj.get('status')!='ENDPOINT':return dict(out,status='UNSUPPLIED_ENDPOINT')
    Q=obj['Q_end'];k=old['k'];gp,go=engine.ell_glue(P,S.ell2),engine.ell_glue(O,S.ell2);gq=engine.ell_glue(Q,S.ell2);hits=engine.ray_hit(old['E'][k][0][0]+old['E'][k+1][0][0],old['E'][k][0][1],Q);complete=actual_history.physical_key(S,A)==actual_history.physical_key(S,old['E']);distinct=actual_history.physical_key(S,P[:gp['index']])!=actual_history.physical_key(S,O[:go['index']]);a=obj['a'];e=obj['u'];incoming=engine.heading(A[a-1][0],A[a][0]);depart=engine.heading(P[e][0],P[e+1][0]);z=old['z'];excluded=engine.heading(A[a][0],z[0]);eps=go['sign']
    out.update(old_complete=complete,pre_ell_prefixes_distinct=distinct,current_E_equals_old_E=None if current is None else actual_history.physical_key(S,current['E'])==actual_history.physical_key(S,old['E']),current_good_as_recorded=False if current is None else sidefp_chain.ord2.good(current),Q_native=hosts.native_validation(S,Q),Q_first_h=observe._first_h_membership(S,Q),Q_alpha_compatible=observe._compatible(S,alpha,Q),old_cutoff_ray_hits_including_join=hits,no_hider=not hits,selected_key_same=(gp['y'],gp['sign'],gp['col2'])==(gq['y'],gq['sign'],gq['col2']),terminal_turn={'incoming':incoming,'departure':depart,'old_excluded_direction':excluded,'departure_rank':engine.turn_rank(incoming,depart,eps),'excluded_rank':engine.turn_rank(incoming,excluded,eps),'old_priority':engine.later(incoming,depart,excluded,eps),'excluded_proposal':z,'proposal_provenance':old.get('proposal_scope')},seed_overlaps=[{'index':n,'position':p,'agrees_fulltype':observe._type_equal(S,t,S.seed[p])} for n,(p,t) in enumerate(Q) if p in S.seed],all_seed_strictly_left_ell=all(2*p[0]<S.ell2 for p in S.seed),frozen_frame_status='UNSUPPLIED; local host only')
    out['local_B_i_prerequisites_hold']=complete and distinct and out['current_E_equals_old_E'] is False and out['current_good_as_recorded'] and not hits
    out['exact_B_i_activation']=None if out['local_B_i_prerequisites_hold'] else False;out['first_missing_B_i_fields']=[name for name,ok in [('complete old replay',complete),('distinct pre-ell prefixes',distinct),('different current E',out['current_E_equals_old_E'] is False),('good current record',out['current_good_as_recorded']),('source seed/frame',out['all_seed_strictly_left_ell'])] if not ok]
    return dict(out,status='MEASURED_LOCAL_ENDPOINT_FIELDS')


def audit_recipe(root,paper,data,deadline):
    prior=read_pinned(paper/data['sidefp_record']['path'],data['sidefp_record']['decoded_sha256'])['result'];out={'status':'MEASURED_LITERAL_CARRIER_MATRIX','catalogs':[],'endpoint_control':None,'scope':'Cached literal two-history diagnostics only; no raw calls/DFS/closure/construction. Proper carriers stop at case/completeness flags.'}
    for recipe,source in zip(data['catalogs'],prior['frozen']):
        model=read_pinned(root/recipe['model_ref'],recipe['model_sha256']);S=shift4_zs.system(model);frozen=read_pinned(paper/recipe['catalog_ref'],recipe['catalog_decoded_sha256'])['result']
        if frozen['model_sha256']!=digest(model) or source['id']!=model['id']:raise ValueError('model/catalog/444 identity mismatch')
        words=[hosts._word(r['path']) for r in frozen['census']['words']];calls={r['catalog_index']:r for r in frozen['fixed_calls']};ranks={n:r for r,n in enumerate(frozen['order']['indices'])};find=lambda label:next(n for n,w in enumerate(words) if actual_history.physical_key(S,w)==actual_history.physical_key(S,hosts._word(model['paths'][label])))
        records=[];alpha=dict(S.seed)
        for label in ['W','O']:
            n=find(label);cert=actual_history.replay_certificate(calls[n]['certificate']);replay=replay_literal(S.physical_system,cert['E'],initial=alpha);alpha=replay['assembly'];records.append({'literal_index':len(records),'id':label,'original_rank':ranks[n],'E':cert['E'],'leaf':cert['leaf'],'replay':replay})
        if actual_history.physical_key(S,records[1]['replay']['retained_word'])!=actual_history.physical_key(S,hosts._word(source['old_retained'])):raise ValueError('444 named-old retained word mismatch')
        entry={'id':model['id'],'input_recipe':recipe,'literal_records':[{'id':r['id'],'literal_index':r['literal_index'],'original_global_rank':r['original_rank'],'stored_word_sha256':digest(r['E']),'retained_word_sha256':digest(r['replay']['retained_word'])} for r in records],'rows':[],'history_scope':'HYPOTHETICAL literal W then O, not complete fixed-call Section6 schedule; source original ranks separate from ordinals'}
        for cached in source['entries']:
            if time.process_time()>deadline:out['catalogs'].append(entry);return dict(out,status='UNKNOWN_CPU_CAP')
            row={'catalog_index':cached['catalog_index'],'global_rank':cached['global_rank'],'raw_class':cached['class']};entry['rows'].append(row)
            if 'analysis' not in cached:row['status']='UNSUPPLIED_NO_GOOD_CURRENT_RECORD';continue
            a=cached['analysis'];n=cached['catalog_index'];P=words[n];E=hosts._word(a['E']);cert=actual_history.replay_certificate(calls[n]['certificate'])
            if actual_history.physical_key(S,E)!=actual_history.physical_key(S,cert['E']) or digest(P)!=cached['word_sha256']:raise ValueError('444 frozen current binding mismatch')
            u=a['u'];first=next((i for i,(p,t) in enumerate(E) if p in alpha and not observe._type_equal(S,t,alpha[p])),len(E))
            if first!=u or actual_history.physical_key(S,hosts._word(a['replay']['retained_word']))!=actual_history.physical_key(S,E[:u]):raise ValueError('444 current stop/prefix mismatch')
            row['query']=carrier_query(S,P,E,u,alpha,records,current_rank=ranks[n]);row['current_compatible_before']=a['P_compatible_before'];row['current_compatible_after']=a['P_compatible_after']
        out['catalogs'].append(entry)
    recipe=data['endpoint'];model_raw=read_pinned(root/recipe['model_ref'],recipe['model_sha256']);model=hosts.load_case3_host(root/recipe['model_ref']);S=shift4_zs.system(model);source=read_pinned(paper/recipe['record_ref'],recipe['record_sha256'])['schedules']['ledger_SKIP'];P,O=hosts._word(model['paths']['P']),hosts._word(model['paths']['O']);oldrow=next(h for h in source['history'] if h['word']=='O' and h['action']=='REPLAY');old,status=sidefp_chain.reconstruct_p4(O,source['calls']['O'],oldrow['stored']);curvalue=source['fields']['R_current_complete_replay']['value'];cur,curstatus=sidefp_chain.reconstruct_p4(P,source['calls']['P'],curvalue['stored'])
    if old is None:return dict(out,endpoint_control={'status':'UNSUPPLIED_OLD_E_HASH'})
    replay=replay_literal(S.physical_system,old['E']);out['endpoint_control']={'recipe':recipe,'old_E_binding':status,'current_E_binding':curstatus,'fields':endpoint_no_hider(S,P,O,old,cur,replay['assembly'],replay['retained_word'])}
    return out


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--fixture',type=Path,default=Path(__file__).resolve().parents[1]/'fixtures/hosts/carrier-matrix/audit.json');p.add_argument('--paper-root',type=Path,required=True);p.add_argument('--out',type=Path,required=True);a=p.parse_args()
    if a.out.exists():raise ValueError('refusing overwrite')
    root=Path(__file__).resolve().parents[2];before=source_manifest();out={'HEAD':subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip(),'recipe_sha256':hashlib.sha256(a.fixture.read_bytes()).hexdigest(),'source_before_import':BOOT,'source_before':before,'status':'UNKNOWN_IN_PROGRESS'};start=time.process_time();signal.signal(signal.SIGALRM,lambda s,f:(_ for _ in ()).throw(TimeoutError('UNKNOWN_WALL_CAP')));signal.alarm(50)
    try:out['result']=audit_recipe(root,a.paper_root,json.loads(a.fixture.read_bytes()),start+7);out['status']=out['result']['status']
    except (ValueError,KeyError,TypeError,AssertionError,TimeoutError) as e:out.update(status='UNKNOWN_EXCEPTION',error=str(e))
    finally:
        signal.alarm(0);out['cpu_seconds']=time.process_time()-start;out['source_after']=source_manifest()
        if not BOOT==before==out['source_after']:out['status']='INVALIDATED_SOURCE_CHANGE'
        a.out.parent.mkdir(parents=True,exist_ok=True);a.out.write_text(json.dumps(snapshot(out),sort_keys=True,indent=1)+'\n')
if __name__=='__main__':main()
