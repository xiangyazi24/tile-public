"""Two fixed singleton-seed repairs of 459 G4/G5; LOCAL-ONLY, not calibrated."""
import argparse
import copy
import hashlib
import json
from pathlib import Path
import subprocess
import sys
if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
    __package__ = 'sim.mw17'
from . import gap_exit, complete_old_rows, hosts, shift4_zs, rep_choice_zo3
from .copied_period import compile_host, fixture_text
from ..results import snapshot

PRELUDE = [(-4,1),(-5,1),(-6,1),(-7,1),(-7,2),(-7,3),(-7,4),(-7,5),(-6,5),(-5,5)]
SCOPE = 'LOCAL-ONLY singleton seed repair; sigma-left/seed-cross only; ell calibration and K-gap unpaid'


def build(variant):
    """Preserve G4/G5 native O/AR/P; root W at the singleton through a typed hook contact."""
    if variant == 'C3':
        return calibrated_control()
    if variant not in ('C1', 'C2'):
        raise ValueError('only the fixed C1/C2 constructions are authorized')
    words = (gap_exit.p8a_words_g4 if variant == 'C1' else gap_exit.p8a_words_g5)()
    hook_type = dict(words['O'])[(-6,5)]
    words['W'] = [(p, hook_type if p == (-6,5) else 'CW%02d' % i)
                  for i,p in enumerate(PRELUDE)] + words['W']
    words = {n:[((x+4,y),t) for (x,y),t in w] for n,w in words.items()}
    frame = copy.deepcopy(gap_exit.FRAME3)
    frame['ell2'] = 3
    frame['zone']['box'][0] += 4
    frame['zone']['box'][1] += 4
    senders = {'old':('O',(6,1),(9,1)), 'hist':('W',(24,-3),(27,-3)),
               'current':('P',(8,0),(11,0))}
    model = compile_host('461-'+variant, words, {n:0 for n in words}, [((0,0),'SingletonSeed')], [],
        frame, senders, rank_hi=['D'], rank_lo=['WJ1'], designate=False, scope=SCOPE,
        provenance={'source':'sim/mw17/gap_exit.py', 'predecessor':'459-G'+('4' if variant=='C1' else '5')},
        design={'translation':[4,0], 'removed':'all old seed and all far stops',
                'forced_typed_contact':[-2,5], 'contact_type':hook_type,
                'ell_calibration':'UNPAID', 'K_gap':'UNPAID'})
    model['design']['seed_cross_ok'] = all((x//model['m'],y//model['m']) in
        {(0,0),(1,0),(-1,0),(0,1),(0,-1)} for x,y,t in model['seed'])
    model['design']['seed_to_ell_gap'] = 1.5
    model['design']['required_seed_to_ell_gap'] = model['K']*(3*model['m']+1)+1
    return model


def calibrated_control():
    """Pay the literal seed-to-ell gap with one repeated-type approach, not the whole frame."""
    base=build('C1')
    def compile_at(L):
        approach=[((x,0),'Approach') for x in range(1,L+1)]
        words={n:approach+[((x+L,y),t) for x,y,t in w] for n,w in base['paths'].items()}
        frame={'m':1,'h':14,'ell2':2*L+3,'zone':{'kind':'box','box':[min(0,L-5),L+34,-12,14]}}
        senders={'old':('O',(L+6,1),(L+9,1)), 'hist':('W',(L+24,-3),(L+27,-3)),
                 'current':('P',(L+8,0),(L+11,0))}
        return compile_host('461-C3',words,{n:0 for n in words},[((0,0),'SingletonSeed')],[],
            frame,senders,rank_hi=['D'],rank_lo=['WJ1'],designate=False,scope=SCOPE,
            provenance={'predecessor':'461-C1','construction':'fixed repeated Approach control'},
            design={'approach_length':L,'seed_cross_ok':True,'seed_to_ell_gap':L+1.5,
                    'ell_calibration':'UNPAID','K_gap':'literal distance only; remaining frame unpaid'})
    provisional=compile_at(2);K=provisional['K'];model=compile_at(4*K+1)
    assert model['K']==K, 'full-row count changed with approach length'
    model['design']['required_seed_to_ell_gap']=4*K+1
    assert model['design']['seed_to_ell_gap']>=4*K+1
    return model


def short_approach_word(model, label='O', length=4):
    """An explicit earlier first-h word in the SAME C3 table, not a new design/search."""
    L=model['design']['approach_length']
    return [((x,0),'Approach') for x in range(1,length+1)]+[
        ((x-L+length,y),t) for x,y,t in model['paths'][label][L:]]


def audit(variant, out):
    """Reuse 460 catalog/canonical chronology/extended ledger, retaining each checkpoint."""
    model=build(variant);target=Path(out)
    if target.exists():
        raise ValueError('refusing receipt overwrite')
    target.parent.mkdir(parents=True,exist_ok=True)
    def save(result):
        target.write_text(json.dumps(snapshot(result),indent=2,sort_keys=True)+'\n')
    result=complete_old_rows.audit_model(model, caps={'nodes':20000,'census_seconds':1,'words':2000,
        'call_seconds':2,'phase_seconds':2,'ledger_search_seconds':.5,'ledger_search_nodes':5000},checkpoint=save)
    S=shift4_zs.system(model);result['explicit_call_escapes']=[]
    if variant=='C3':
        from . import observe, engine
        from ..core import replay_literal
        W=short_approach_word(model)
        result['explicit_NO_ELL_member']={'word':W,'native':hosts.native_validation(S,W),
            'first_h':observe._first_h_membership(S,W),'selected_ell':engine.ell_glue(W,S.ell2),
            'all_in_box':all(S.inbox(p) for p,t in W),
            'core_replay':replay_literal(S.physical_system,W,initial=dict(S.seed)),
            'scope':'positive individual membership and missing selected edge; no catalog-completeness inference'}
    for row in result.get('catalog',{}).get('fixed_calls',[]):
        cert=row.get('certificate')
        if cert and hosts.classify_call(cert).startswith('ESCAPE'):
            P=hosts._word(result['catalog']['census']['words'][row['catalog_index']]['path'])
            result['explicit_call_escapes'].append({'catalog_index':row['catalog_index'],
                'validation':rep_choice_zo3.paid_escape(S,P,cert)})
    result['source_commit']=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
    result['runtime_python_files']={str(p):hashlib.sha256(p.read_bytes()).hexdigest()
        for p in sorted(Path('sim').rglob('*.py'))}
    result['unpaid_fields']=['ell_calibration','K_gap','all_production_confinement']
    save(result)
    return result


if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--variant',choices=('C1','C2','C3'),required=True)
    p.add_argument('--out',required=True)
    a=p.parse_args();audit(a.variant,a.out)
