"""Revised PREELL's fixed routes, not a completed TAS or P4 certificate.

Only six current copied requests are determined. Unknown period/tail material
can alter first stops, visibility, simplicity, typed compatibility and calls.
The displayed old route is audited independently of any unknown seed corridor.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
if __package__ in (None,''):
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]));__package__='sim.mw17'
from . import engine
from .east_preflight_zs2 import expand


def preflight(case):
    old=expand(case['old_preell_waypoints']);stem=[tuple(p) for p in case['current_fixed_stem']];target=tuple(case['target'])
    word=[(p,'unspecified-'+str(n)) for n,p in enumerate(old)];g=engine.ell_glue(word,case['ell2'])
    delta=engine.sub(tuple(case['current_cutoff_edge'][0]),stem[0]);copies=[engine.add(p,delta) for p in stem[1:]]
    crossings=[{'index':i,'height':y,'direction':d,'endpoints':old[i:i+2]} for i,col,y,d in engine.hedges(word) if col==case['ell2']]
    contacts=[{'copy_offset':n,'old_listed_route_index':r,'position':p} for n,p in enumerate(copies,1) for r,q in enumerate(old) if p==q]
    native_contacts=[{'current_stem_offset':n,'old_listed_route_index':r,'position':p} for n,p in enumerate(stem) for r,q in enumerate(old) if p==q]
    old_target=[n for n,p in enumerate(old) if p==target];old_delta=engine.sub(tuple(case['old_edges'][1][0]),tuple(case['old_edges'][0][0]));m=case['m']
    def numeric(sender,d):return {'condition_1_given_ell':2*sender[0]>case['ell2'],
        'condition_2':abs(d[0])>=3*m,'horizontal_distance':abs(d[0]),'required_3m':3*m,
        'condition_3':d[0]>0,'condition_6':abs(d[1])<=3*m,'vertical_distance':abs(d[1])}
    local_rays={}
    for name,edge in (('old_source',case['old_edges'][0]),('old_cutoff',case['old_edges'][1])):
        local_rays[name]=engine.ray_hit(edge[0][0]+edge[1][0],edge[0][1],word)
    def six(sender,d,role):
        n=numeric(sender,d)
        return {'1_sender_side':{'value':n['condition_1_given_ell'],'scope':'given ell only; actual whole-original ell binding UNSUPPLIED'},
            '2_horizontal_distance':{'value':n['condition_2'],'distance':n['horizontal_distance'],'required':3*m},
            '3_positive_signed_displacement':{'value':n['condition_3']},
            '4_whole_path_visible_E_edges':{'status':'UNSUPPLIED_COMPLETE_'+role.upper()+'_ORIGINAL','fixed_directions':['E','E']},
            '5_equal_positive_interacting_glues':{'status':'SOURCE_ASSERTION_NOT_INSTANTIATED','full_port_table':'UNSUPPLIED'},
            '6_vertical_distance':{'value':n['condition_6'],'distance':n['vertical_distance'],'bound':3*m}}
    return {'status':'UNSUPPLIED_COMPLETE_CALL_INTERFACE','id':case['id'],'source':case['source'],
        'scope':'fixed partial geometry only; no complete originals, tile table, calls, actual H or global confinement',
        'old_listed_route':old,'old_route_simple':len(set(old))==len(old),
        'old_route_height_bounds':[min(p[1] for p in old),max(p[1] for p in old)],
        'old_given_route_ell_crossings':crossings,'old_given_route_selected_ell':g,
        'selected_edge_matches_given_route':g is not None and old[g['index']:g['index']+2]==[tuple(p) for p in case['selected_edge']],
        'old_target_listed_indices':old_target,'old_target_before_given_selected_edge':g is not None and all(n<g['index'] for n in old_target),
        'local_old_prefix_ray_hits':local_rays,'actual_whole_old_visibility':'UNSUPPLIED',
        'old_numerical':numeric(tuple(case['old_edges'][0][0]),old_delta),
        'current_numerical':numeric(stem[0],delta),'equal_displacement':old_delta==delta,
        'six_fields':{'old':six(tuple(case['old_edges'][0][0]),old_delta,'old'),'current':six(stem[0],delta,'current')},
        'directed_source_cutoff_edges':'E/E from fixed coordinates; equal positive labels asserted, not instantiated',
        'current_fixed_stem':stem,'determined_first_copy':[{'offset':n,'position':p} for n,p in enumerate(copies,1)],
        'determined_copy_target_offsets':[n for n,p in enumerate(copies,1) if p==target],
        'copy_contacts_with_given_old_route':contacts,'first_given_old_route_contact':contacts[0] if contacts else None,
        'native_stem_contacts_with_given_old_route':native_contacts,
        'first_P3_stop':'UNSUPPLIED_UNKNOWN_PERIOD_REMAINDER_AND_NATIVE_PREFIX',
        'not_inherited_from_383':{'period_length':None,'offset13_stop':None},
        'current_whole_visibility':'UNSUPPLIED_UNKNOWN_PERIOD_AND_TAIL',
        'full_first_height':{'old':'UNSUPPLIED','current':'UNSUPPLIED'},
        'old_preell_vs_all_current_late_contacts':'UNSUPPLIED_FULL_CURRENT_ORIGINAL',
        'old_target_owner_provenance':'native pre-ell required; no old P4 copied-ancestor identity applies',
        'first_historical_wrong_owner':'UNSUPPLIED_FULLTYPES_INSTALLED_RECORD_AND_EARLIER_REQUESTS',
        'postfork_indices':{'K_O':None,'delta':None,'k_P':None,'scope':'UNSUPPLIED_ACTUAL_CALLS_AND_ALIGNMENT'},
        'actual_call_family_closure_policies':'NOT_RUN_NO_COMPLETE_TAS',
        'combined_required_provenance':{name:'UNSUPPLIED' for name in ('old_good_P4','old_retained_record_and_O_blockage',
            'full_P_positive_simple_seed_clear_first_h','P_compatible_with_all_old_records','current_good_enclosing_call',
            'original_seed_P3_first_stop_after_target','first_historical_wrong_owner_is_preell_T','actual_postfork_cutoff',
            'complete_finite_candidate_domain_and_call_families','global_confinement')},
        'fixed_geometry_exclusion':'NONE_FOUND_IN_GIVEN_SEGMENTS; not a full realization or a general no-obstruction theorem',
        'first_missing_realization_data':'complete native current period/tail and positive fulltyped old/current call scaffold'}


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--out',required=True);a=p.parse_args();root=Path(__file__).resolve().parents[2]
    fixture=root/'sim/fixtures/hosts/preell_constraints_zu3.json';data=fixture.read_bytes();out=preflight(json.loads(data))
    out.update(source_commit=subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip(),
        fixture_sha256=hashlib.sha256(data).hexdigest(),driver_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    target=Path(a.out)
    if target.exists():raise ValueError('refusing receipt overwrite')
    target.parent.mkdir(parents=True,exist_ok=True);target.write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')


if __name__=='__main__':main()
