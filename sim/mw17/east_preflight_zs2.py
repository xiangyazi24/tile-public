"""Literal EAST constraints preflight; explicitly not a completed TAS audit.

The immutable source coordinates are retained. No port table, seed, actual-H
census, closure or call assignment is fabricated from the missing connectors.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

if __package__ in (None,''):
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]));__package__='sim.mw17'
from ..results import snapshot


def expand(waypoints):
    word=[tuple(waypoints[0])]
    for raw in waypoints[1:]:
        end=tuple(raw);start=word[-1]
        if start[0]!=end[0] and start[1]!=end[1]:raise ValueError('non-axis-aligned literal segment')
        dx=(end[0]>start[0])-(end[0]<start[0]);dy=(end[1]>start[1])-(end[1]<start[1])
        while word[-1]!=end:
            x,y=word[-1];word.append((x+dx,y+dy))
    return word


def preflight(case):
    m,h=case['m'],case['h'];old=case['old_pair_edges'];dx=old[1][0][0]-old[0][0][0]
    source_side=2*old[0][0][0]>case['selected_ell2'];distance=abs(dx)>=3*m
    path=expand(case['current_fixed_waypoints']);cut=tuple(case['current_cutoff_edge'][0]);j=path.index(cut)
    first_h=next((n for n,p in enumerate(path) if p[1]==h),None)
    delta=tuple(case['current_delta']);copied=[(p[0]+delta[0],p[1]+delta[1]) for p in path[1:j+1]]
    known_prefix=set(path[:j+1]);contact=next(((n,p) for n,p in enumerate(copied) if p in known_prefix),None)
    X=tuple(case['copied_target_X']);x_index=copied.index(X)
    branch=expand(case['X_south_alternative_waypoints']);closing=branch[-1]
    return {'status':'MEASURED_LITERAL_CONSTRAINTS_ONLY','model_status':'UNSUPPLIED_COMPLETE_TILE_TABLE',
        'old_intended_REP':{'first_provable_failed_condition':2 if source_side and not distance else None,
            'condition1_sender_side':source_side,'condition2_horizontal_distance':distance,'dx':dx,'required_3m':3*m,
            'scope':'conditions4/5 require whole-word visibility/full ports; no legal old call asserted'},
        'current_height_preflight':{'h':h,'first_height_in_fixed_segment_index':first_h,
            'first_height_in_fixed_segment_position':None if first_h is None else path[first_h],
            'cutoff_index_in_fixed_segment':j,'height_occurs_before_cutoff':first_h is not None and first_h<j,
            'global_first_height':'UNSUPPLIED_OMITTED_PREFIX','proposed_full_current_word_is_H':False if first_h is not None and first_h<j else None},
        'formal_copy_preflight':{'first_forced_contact_with_fixed_native_prefix':None if contact is None else {'copy_offset':contact[0],'position':contact[1]},
            'X_copy_offset':x_index,'forced_contact_before_X':contact is not None and contact[0]<x_index,
            'scope':'a complete prefix/seed may create an earlier contact; this is not a raw Lemma5.10 call or global-first-stop claim'},
        'X_alternative_closing_edge':{'edge':case['X_alternative_closing_edge'],'positive_displayed_exception_to_null':True,
            'closing_position':closing,'already_in_fixed_source_prefix':closing in known_prefix},
        'port_table_consistency':'NOT_DECIDED_BY_THIS_PARTIAL_SPECIFICATION',
        'actual_scope_audits':{k:'NOT_RUN_UNSUPPLIED_COMPLETE_TAS' for k in ('complete_H','all_fixed_calls','global_confinement','all_alternative_pairs_and_families')},
        'unmet_zs2_deliverable':'the full actual-table audits remain unperformed; this receipt supplies only exact source constraints and immutable intended-record failures'}


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--out',required=True);a=p.parse_args()
    root=Path(__file__).resolve().parents[2];source=root/'sim/fixtures/hosts/east_owner_return_constraints.json';data=source.read_bytes()
    target=Path(a.out)
    if target.exists():raise ValueError('refusing receipt overwrite')
    result=preflight(json.loads(data));result['fixture_sha256']=hashlib.sha256(data).hexdigest()
    result['source_commit']=subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip()
    result['driver_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    target.parent.mkdir(parents=True,exist_ok=True);target.write_text(json.dumps(snapshot(result),sort_keys=True,indent=2)+'\n')


if __name__=='__main__':main()
