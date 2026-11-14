"""OFFSET's fixed segments versus required post-fork native alignment.

The contradiction uses a fixed old edge strictly BEFORE jO, not an assumption
that the copied cutoff receiver has the old native type. Conditional f<=iO
and shared P/F through jO put that edge in P. A position-simple P cannot also
have the distinct prescribed current successor at its same sender.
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


def alignment_obstruction(old,current,*,old_p4,old_after_ell,shared_through_old_cutoff,simple):
    conflicts=[]
    for r,(a,b) in enumerate(zip(old,old[1:])):
        for s,(c,d) in enumerate(zip(current,current[1:])):
            if a==c and b!=d:conflicts.append({'sender':a,'old_period_offset':r,'current_period_offset':s,
                'old_successor':b,'current_successor':d,'strictly_before_old_cutoff':r+1<len(old)-1})
    decisive=[r for r in conflicts if r['strictly_before_old_cutoff']]
    checks={'old_P4_required':old_p4 is True,'old_period_after_selected_ell_required':old_after_ell is True,
        'aligned_P_F_through_jO_required':shared_through_old_cutoff is True,
        'simple_P_required':simple is True,'different_successors_inside_old_native_period':bool(decisive)}
    return {'status':'UNREALIZABLE_REQUIRED_ALIGNED_ORIGINALS' if all(checks.values()) else 'NOT_EXCLUDED_BY_THIS_ALIGNMENT_LEMMA',
        'checks':checks,'conflicting_edges':conflicts,'decisive_edges':decisive,
        'proof':{'old_P4_prefix':'F[0..jO]=O[0..jO]',
            'source_order':'f<=iO required; actual first-h/whole-visible E sources right of ell give this via cited Lemma5.3',
            'postfork':'delta-1>=p+(jO-f)+1 forces alignment through old jO',
            'simple_path':'same occurrence cannot have two different successors; two occurrences violate position simplicity'},
        'scope':'conditional combined alignment requirements, not all unequal displacements or port assignments'}


def period_fields(positions,receiver,m):
    word=[(p,'local-'+str(n)) for n,p in enumerate(positions)];j=len(word)-1;d=engine.sub(positions[-1],positions[0]);used={p:n for n,p in enumerate(positions)};copy=[];stop=None
    for r in range(1,j+1):
        node=engine.pump_word(word,0,j,j+r);pos,t=node
        if pos in used:stop={'offset':r,'position':pos,'earlier_index':used[pos],'included':False};break
        copy.append({'offset':r,'position':pos});used[pos]=j+r
    hits={name:engine.ray_hit(a[0]+b[0],a[1],word) for name,a,b in (
        ('source',positions[0],positions[1]),('cutoff',positions[-1],receiver))}
    return {'positions':positions,'period_length':j,'delta':d,'simple_fixed_segment':len(set(positions))==len(positions),
        'numerical':{'condition_2':abs(d[0])>=3*m,'distance_x':abs(d[0]),'required_3m':3*m,
            'condition_3':d[0]>0,'condition_6':abs(d[1])<=3*m,'distance_y':abs(d[1])},
        'local_ray_hits':hits,'whole_word_visibility':'UNSUPPLIED','same_positive_glue':'SOURCE_ASSERTION_NOT_INSTANTIATED',
        'first_copy':copy,'first_fixed_segment_contact':stop,
        'copy_scope':'only fixed segment; unknown prefix/seed may stop earlier',
        'height_bounds':[min(p[1] for p in positions),max(p[1] for p in positions)]}


def preflight(case):
    raw=case['offset'];old=expand(raw['old_period_waypoints']);current=expand(raw['current_period_waypoints']);target=tuple(raw['target'])
    oldfields=period_fields(old,tuple(raw['old_receiver']),case['m']);currentfields=period_fields(current,tuple(raw['current_receiver']),case['m'])
    obstruction=alignment_obstruction(old,current,old_p4=raw['required_old_P4'],old_after_ell=raw['required_old_period_after_selected_ell'],
        shared_through_old_cutoff=raw['required_aligned_P_F_through_old_cutoff'],simple=raw['required_simple_current_original'])
    pre=case['preell'];shift=tuple(pre['current_shift']);precurrent=[engine.add(p,shift) for p in current]
    prefields=period_fields(precurrent,engine.add(tuple(raw['current_receiver']),shift),case['m'])
    ell2=sum(p[0] for p in pre['selected_edge']);old_delta=engine.sub(tuple(pre['old_edges'][1][0]),tuple(pre['old_edges'][0][0]))
    return {'status':obstruction['status'],'scope':'literal source constraints only; no TAS/calls constructed',
        'source':case['source'],'m':case['m'],'h':case['h'],
        'OFFSET':{'old':oldfields,'current':currentfields,'alignment_obstruction':obstruction,
            'fixed_segments_below_h':{'old':oldfields['height_bounds'][1]<case['h'],'current':currentfields['height_bounds'][1]<case['h']},
            'sender_side_of_actual_ell':'UNSUPPLIED_ELL; required by full-source premises',
            'target':target,'target_copy_offsets':[r['offset'] for r in currentfields['first_copy'] if r['position']==target],
            'one_step_ancestors':{'current':engine.sub(target,currentfields['delta']),'old':engine.sub(target,oldfields['delta'])},
            'installed_ancestor_occupants':'UNSUPPLIED_FULL_F_AND_CALLS; unequal positions alone impose no equality',
            'full_original_first_height':{'old':'UNSUPPLIED','current':'UNSUPPLIED'},
            'actual_ell_and_indices':{'p':None,'f':None,'K_O':None,'delta':None,'k_P':None},
            'postfork_gate':'required symbolically, incompatible with these two fixed native edges',
            'calls_families_H_confinement':'UNSUPPLIED; no construction after simultaneous-premise contradiction'},
        'PREELL':{'status':'UNSUPPLIED_FULL_PROVENANCE','selected_ell2':ell2,'current':prefields,
            'old_delta':old_delta,'old_numeric_2_3_6':[abs(old_delta[0])>=3*case['m'],old_delta[0]>0,abs(old_delta[1])<=3*case['m']],
            'condition_1_old_current':[2*pre['old_edges'][0][0][0]>ell2,2*precurrent[0][0]>ell2],
            'target':pre['target'],'target_copy_offsets':[r['offset'] for r in prefields['first_copy'] if r['position']==tuple(pre['target'])],
            'old_owner':'source requires r<f native old owner; no copied-ancestor assumption',
            'full_original_first_height':'UNSUPPLIED','actual_calls_and_P_compatibility':'UNSUPPLIED',
            'verdict':'fixed fields only; no full-instance impossibility or existence inferred'}}


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--out',required=True);a=p.parse_args();root=Path(__file__).resolve().parents[2]
    fixture=root/'sim/fixtures/hosts/offset_constraints_zu2.json';data=fixture.read_bytes();result=preflight(json.loads(data))
    result.update(fixture_sha256=hashlib.sha256(data).hexdigest(),driver_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        source_commit=subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip())
    target=Path(a.out)
    if target.exists():raise ValueError('refusing receipt overwrite')
    target.parent.mkdir(parents=True,exist_ok=True);target.write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')


if __name__=='__main__':main()
