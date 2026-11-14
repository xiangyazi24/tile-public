"""Read-only printed-order recompare of accepted finite fixture words.

No census, REP catalog, raw call, history or splice-closure computation runs.
S59 factor words are declared literal splices, not independently closed here.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

if __package__ in (None,''):
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]));__package__='sim.mw17'
from . import engine,hosts,harness,exterior_hider_52
from ..results import digest,snapshot


def compare(S,Q,P):
    same=lambda a,b:a[0]==b[0] and all(S.types[a[1]][d]==S.types[b[1]][d] for d in 'NESW')
    identical=len(Q)==len(P) and all(same(a,b) for a,b in zip(Q,P))
    gq,gp=engine.ell_glue(Q,S.ell2),engine.ell_glue(P,S.ell2)
    suffix_equal=bool(gq and gp and len(Q)-gq['index']==len(P)-gp['index'] and
        all(same(a,b) for a,b in zip(Q[gq['index']:],P[gp['index']:])))
    old=False if identical else engine.legacy_order_H(S,[{'path':Q},{'path':P}])[0][0]==0
    new=False if identical else engine.order_H(S,[{'path':Q},{'path':P}])[0][0]==0
    return {'word_tiles':len(Q),'word_sha256':digest(Q),'P_tiles':len(P),'P_sha256':digest(P),
        'selected_ell_Q':gq,'selected_ell_P':gp,'identical_complete_fulltyped_word':identical,
        'equal_aligned_fulltyped_suffix':suffix_equal,'legacy_ORD2_earlier':old,'printed_ORD2_earlier':new,
        'verdict_changed':old!=new,'fallback':engine.equal_suffix_priority(S,Q,P) if suffix_equal else None,
        'scope':'ordering predicate on supplied words only; no new call/history/admission'}


def declared_91b(O,P,V,I12):
    """S59 explicit prefix x middle-type x tail recipes, not a closure run."""
    def at(W,pos):
        indices=[n for n,(p,t) in enumerate(W) if p==pos]
        if len(indices)!=1:raise ValueError('factor contact must be unique')
        return indices[0]
    source={(0,'Actual',0):'O',(1,'U',1):'P',(0,'Wrong',0):'V',
        (0,'U',1):'S3',(0,'Actual',1):'S4',(1,'Actual',0):'S5',(1,'U',0):'S6',
        (1,'Wrong',0):'S7',(0,'Wrong',1):'S8',(0,'U',0):'S9',(1,'Actual',1):'S10',(1,'Wrong',1):'S11'}
    out={}
    for detour in (0,1):
        prefix=P if detour else O
        for typ,middle in (('Actual',O),('U',P),('Wrong',V)):
            for hider in (0,1):
                tail=P if hider else O
                a,b=at(prefix,(3,0)),at(middle,(3,0));c,d=at(middle,(468,1)),at(tail,(468,1))
                if prefix[a]!=middle[b] or middle[c]!=tail[d]:raise ValueError('literal factor endpoints not identical full tiles')
                W=prefix[:a+1]+middle[b+1:c+1]+tail[d+1:]
                out[source[detour,typ,hider]]={'word':W,'recipe':{'prefix':'P' if detour else 'O','middle_type':typ,'tail':'P' if hider else 'O',
                    'prefix_contact':[a,b],'tail_contact':[c,d]}}
        for hider in (0,1):
            tail=P if hider else O;a,b=at(prefix,(3,0)),at(I12,(3,0));c,d=at(I12,(468,1)),at(tail,(468,1))
            W=prefix[:a+1]+I12[b+1:c+1]+tail[d+1:]
            label=('I14' if hider else 'I15') if detour else ('I12' if hider else 'I13')
            out[label]={'word':W,'recipe':{'prefix':'P' if detour else 'O','middle':'accepted original-stage primary.Q = I12',
                'tail':'P' if hider else 'O','prefix_contact':[a,b],'tail_contact':[c,d]}}
    return out


def run(root):
    root=Path(root);bindings={}
    def read(path):
        data=(root/path).read_bytes();bindings[path]=hashlib.sha256(data).hexdigest();return json.loads(data)
    f90=read('sim/fixtures/hosts/two_copy_31_90x.json');r90=read('sim/validation/check-90x/selected.json')
    S90=harness.from_json(hosts._description(f90));P90=hosts._word(f90['displayed_first_h_words']['current']);Q90=hosts._word(r90['intersection_package']['primary']['Q'])
    f91=read('sim/fixtures/hosts/exterior_hider_52_91b.json');r91=read('sim/validation/check-91b/direct.json')
    S91=harness.from_json(hosts._description(exterior_hider_52.literal_case(f91)))
    O,P,V=(hosts._word(f91['paths'][k]) for k in ('O','P','V'));I12=hosts._word(r91['intersection_package']['primary']['Q'])
    fdh=read('sim/fixtures/hosts/double_hook_25_321.json');rdh=read('sim/validation/intersection-package.json')
    Sdh=harness.from_json(hosts._description(fdh));Pdh=hosts._word(fdh['displayed_first_h_words']['current']);Qdh=hosts._word(rdh['D2']['intersection_package']['primary']['Q'])
    rows={'90x_Q_end_vs_P':compare(S90,Q90,P90),'91b_H_exit_vs_P':compare(S91,I12,P),
          'DOUBLEHOOK_Q_vs_P':compare(Sdh,Qdh,Pdh)}
    declared=declared_91b(O,P,V,I12)
    factor_rows={label:dict(compare(S91,row['word'],P),recipe=row['recipe'],
        domain='declared S59 HH12' if label[0]!='I' else 'declared S59 frozen-prefix extension') for label,row in declared.items()}
    untouched={}
    for name,path,reason in (
        ('338','sim/validation/check-338.json','no unequal-Q ORD2 verdict archived; literal-prefix identity cannot become strict'),
        ('340','sim/validation/check-340.json','no unequal-Q ORD2 verdict archived; last prewitness splice is identical P'),
        ('346','sim/validation/check-346.json','both formal/physical packages have no Q; invalid original premises remain failed')):
        old=read(path)
        untouched[name]={'status':'NO_STORED_UNEQUAL_Q_ORDER_VERDICT','reason':reason,'source_artifact':path,
            'new_call_or_stage_execution':False}
    checks={'90x_printed_earlier':rows['90x_Q_end_vs_P']['printed_ORD2_earlier'] is True,
        '90x_legacy_not_earlier':rows['90x_Q_end_vs_P']['legacy_ORD2_earlier'] is False,
        '91b_strict_suffix_unchanged':not rows['91b_H_exit_vs_P']['equal_aligned_fulltyped_suffix'] and not rows['91b_H_exit_vs_P']['verdict_changed'],
        'DOUBLEHOOK_strict_suffix_unchanged':not rows['DOUBLEHOOK_Q_vs_P']['equal_aligned_fulltyped_suffix'] and not rows['DOUBLEHOOK_Q_vs_P']['verdict_changed']}
    return {'status':'MATCH' if all(checks.values()) else 'MISMATCH','checks':checks,'accepted_word_recomparisons':rows,
        'S59_declared_words_vs_P':factor_rows,'other_prior_verdicts':untouched,'input_sha256':bindings,
        'S59_scope':'imported declared 12/16 factor list; no independent splice closure or canonical calls measured',
        'ordering_policy':'printed formal bullets with ordinary RIGHT-priority equal-suffix fallback; explicit legacy_order_H retained',
        'adapter_scope':'coordinatewise-minimal common runs; conflicting incomparable decisions raise unsupported; no blanket alias-order claim',
        'theorem_scope':'finite ordering corrections only; no theorem counterexample or admitted Case3 history inferred'}


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--out',required=True);a=p.parse_args()
    root=Path(__file__).resolve().parents[2];target=Path(a.out)
    if target.exists():raise ValueError('refusing receipt overwrite')
    value=run(root);value['source_commit']=subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip()
    value['source_sha256']={str(path.relative_to(root)):hashlib.sha256(path.read_bytes()).hexdigest() for path in (Path(__file__),Path(engine.__file__))}
    target.parent.mkdir(parents=True,exist_ok=True);target.write_text(json.dumps(snapshot(value),sort_keys=True,indent=2)+'\n')


if __name__=='__main__':main()
