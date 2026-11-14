"""Literal EXTERIOR-COPY-12 preflight, including its P4 ancestry obstruction.

If r>j and L=j-i>0, then r-L>=i+1 and r-L<r. The old P4
pump recurrence therefore puts the same full type at target-Delta in its
retained prefix. Here that position is the current native source at offset6.
Compatibility contradicts the required unequal full types. This conditional
algebraic obstruction does not assert that either incomplete original exists.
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


def ancestry_obstruction(case,native):
    old_edges=case['old_edges'];old_delta=engine.sub(tuple(old_edges[1][0]),tuple(old_edges[0][0]))
    current_delta=engine.sub(native[-1],native[0]);target=tuple(case['target']);preimage=engine.sub(target,old_delta)
    offsets=[n for n,pos in enumerate(native) if pos==preimage]
    checks={'old_P4_required':case['required_old_P4'] is True,
        'target_postcutoff_required':case['required_target_after_old_cutoff'] is True,
        'compatibility_required':case['required_current_compatible_with_old_F'] is True,
        'equal_displacement':old_delta==current_delta,
        'native_source_at_old_preimage':bool(offsets),
        'wrong_fulltype_required':case['required_fulltype_inequality']==[case['target_type'],case['current_source_type']] and case['target_type']!=case['current_source_type']}
    return {'status':'UNREALIZABLE_REQUIRED_PREMISES' if all(checks.values()) else 'NOT_EXCLUDED_BY_THIS_LEMMA',
        'checks':checks,'old_delta':old_delta,'current_delta':current_delta,'forced_old_F_preimage':preimage,
        'current_native_offsets_at_preimage':offsets,'forced_fulltype_equality':[case['target_type'],case['current_source_type']],
        'index_proof':{'L_old':'j_O-i_O>0','target':'r>j_O','earlier_index':'r-L_old>=i_O+1 and r-L_old<r',
            'retained_prefix':'retaining r retains r-L_old','P4_recurrence':'F[r-L_old]=F[r]-Delta_old with identical full type'},
        'scope':'Only the simultaneous old-P4/postcutoff/compatibility/wrong-type requirements; not all exterior geometries'}


def preflight(case):
    positions=expand(case['current_period_waypoints']);word=[(p,'period-'+str(n)) for n,p in enumerate(positions)]
    i,j=0,len(word)-1;delta=engine.sub(positions[-1],positions[0]);used={p:n for n,p in enumerate(positions)};copy=[];stop=None
    for offset in range(1,len(word)+1):
        node=engine.pump_word(word,i,j,j+offset);pos,t=node
        if pos in used:
            stop={'copy_offset':offset,'position':pos,'first_index':used[pos],
                'owner_class':'DISPLAYED_NATIVE_PERIOD' if used[pos]<=j else 'EARLIER_COPY','included':False};break
        copy.append({'copy_offset':offset,'position':pos,'source_offset':offset,'source_fulltype_symbol':case['current_source_type'] if pos==tuple(case['target']) else None})
        used[pos]=j+offset
    old_delta=engine.sub(tuple(case['old_edges'][1][0]),tuple(case['old_edges'][0][0]));m=case['m']
    def numerical(d):return {'horizontal_distance':abs(d[0]),'required_3m':3*m,'condition_2':abs(d[0])>=3*m,
        'condition_3':case['sign']*d[0]>0,'vertical_distance':abs(d[1]),'condition_6':abs(d[1])<=3*m}
    lower,upper=-m,2*m-1;local_hits=[n for n,p in enumerate(positions) if p[1]==case['h']]
    hits={ray:engine.ray_hit(sum(edge[0] for edge in edge_points),edge_points[0][1],word) for ray,edge_points in (
        ('source',[positions[0],positions[1]]),('cutoff',[positions[-1],tuple(case['current_cutoff_receiver'])]))}
    ancestry=ancestry_obstruction(case,positions)
    return {'status':ancestry['status'],'scope':'SOURCE_CONSTRAINT_PREFLIGHT; no full TAS, actual H or calls',
        'first_failed_required_instance_premise':'OLD_P4_ANCESTRY_PLUS_P_COMPATIBILITY_AND_WRONG_TARGET' if ancestry['status']=='UNREALIZABLE_REQUIRED_PREMISES' else 'UNSUPPLIED_FULL_INSTANCE',
        'm':m,'h':case['h'],'old_numerical':numerical(old_delta),'current_numerical':numerical(delta),
        'current_displayed_period':positions,'current_period_length':j,'period_simple':len(set(positions))==len(positions),
        'local_source_and_cutoff_ray_hits':hits,'whole_original_visibility':'UNSUPPLIED',
        'condition_1_sender_side':'UNSUPPLIED_ELL','condition_5_equal_positive_glue':'SOURCE_ASSERTION_G_NOT_INSTANTIATED',
        'local_period_height_bounds':[min(p[1] for p in positions),max(p[1] for p in positions)],
        'local_first_height_indices':local_hits,'whole_original_first_height':{'old':'UNSUPPLIED','current':'UNSUPPLIED'},
        'first_copy':copy,'target_copy_offsets':[r['copy_offset'] for r in copy if r['position']==tuple(case['target'])],
        'first_displayed_P3_stop':stop,'P3_scope':'relative to displayed native period; unlisted connectors/seed may stop earlier',
        'copy_inside_source_low_band':all(lower<=r['position'][1]<=upper for r in copy),
        'zone_escape_status':'UNSUPPLIED_ZONE','low_band':[lower,upper],
        'ancestry':ancestry,'port_constraints':{
            'native_tau_C_at_preimage':{'position':ancestry['forced_old_F_preimage'],'positive_incoming_face':'W','positive_outgoing_face':'E'},
            'old_target_tau_A':{'position':case['target'],'positive_incoming_face':'S'},
            'compatibility_forces':'all four NESW faces equal, stronger than glue-label agreement',
            'contradiction':'required tau_A != tau_C versus forced fulltype equality',
            'actual_glue_labels_strengths':'UNSUPPLIED; no invented tile table'},
        'aligned_indices':{'K_O':None,'delta':None,'k_P':None,'status':'UNSUPPLIED_FULL_ORIGINALS_AND_CALLS'},
        'scientific_audits':{k:'NOT_RUN_REQUIRED_PREMISES_UNREALIZABLE' for k in ('TAS_construction','actual_H','splice_closure','FIRST_COMPLETE','latest_cutoff','Case3')}}


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--out',required=True);a=p.parse_args()
    root=Path(__file__).resolve().parents[2];fixture=root/'sim/fixtures/hosts/exterior_copy_12_zt2.json';data=fixture.read_bytes();case=json.loads(data)
    result=preflight(case);result.update(source=case['source'],fixture_sha256=hashlib.sha256(data).hexdigest(),
        source_commit=subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip(),driver_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    target=Path(a.out)
    if target.exists():raise ValueError('refusing receipt overwrite')
    target.parent.mkdir(parents=True,exist_ok=True);target.write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')


if __name__=='__main__':main()
