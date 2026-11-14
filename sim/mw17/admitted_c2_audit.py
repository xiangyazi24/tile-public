"""Saved-witness classification at the hypothetical C4b W/O alpha; no search/calls."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import resource
import signal
import subprocess
import sys
if __package__ in (None,''):
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]));__package__='sim.mw17'
from . import actual_history as ah,engine,hosts,observe,shift4_zs,splice_closure
from ..results import digest,snapshot

INPUT_SHA='9dcff692915b2744f794133f3c3202cea2954cf50c94fd337a4a9a86b182c501'
LOCAL_SHA='2a0f71ded82a8c1d0d5a3161f638e8c336186c03befe981a0e6e54df9844e442'


def assemble(pieces,named):
    out=[]
    for name,a,b in pieces:
        if name not in named or type(a) is not int or type(b) is not int:
            raise ValueError('literal saved source run required')
        step=1 if b>=a else -1
        out.extend(named[name][i] for i in range(a,b+step,step))
    return out


def classify(S,W,P,alpha,installed,selected_originals):
    admission=splice_closure.admit(S,W)
    before=None;order_error=None
    try:
        before=False if ah.physical_key(S,W)==ah.physical_key(S,P) else engine.order_H(S,[{'path':W},{'path':P}])[0][0]==0
    except (ValueError,KeyError,AssertionError,IndexError) as e:order_error=str(e)
    checks=admission['checks']
    predicates={'seed_rooted':checks.get('seed_anchored',False),'positive':checks.get('positive',False),
        'simple':checks['simple'],'first_height':observe._first_h_membership(S,W)['status']=='MATCH',
        'core_positive_path':checks.get('core_path'), 'compatible_hypothetical_alpha':observe._compatible(S,alpha,W),
        'precedes_P_ORD2':before,
        'not_selected_original_W_or_O':all(ah.physical_key(S,W)!=ah.physical_key(S,F) for F in selected_originals.values()),
        'not_retained_output_FW_or_FO':all(ah.physical_key(S,W)!=ah.physical_key(S,F) for F in installed.values())}
    conflicts=[{'word_index':i,'position':p,'requested_type':t,'owner_type':alpha[p]}
        for i,(p,t) in enumerate(W) if p in alpha and not observe._type_equal(S,t,alpha[p])]
    return {'word':W,'word_sha256':digest(W),'tiles':len(W),'predicates':predicates,
        'all_requested_predicates':all(v is True for v in predicates.values()),'in_explicit_box':admission['in_zone'],
        'admission':admission,'order_error':order_error,'first_alpha_conflict':conflicts[0] if conflicts else None,
        'new_position_count':sum(p not in alpha for p,t in W),
        'full_typed_containment_in_alpha':all(p in alpha and observe._type_equal(S,t,alpha[p]) for p,t in W),
        'scope':'hypothetical exact retained W/O alpha only; not actual7334 chronology'}


def proposed_stored_tail(S,P,EO,C8):
    contacts=observe.typed_contacts(S,P,EO,0)
    if not contacts:return {'status':'UNSUPPLIED_NO_TYPED_CONTACT'}
    a,r=max(contacts);W=P[:a+1]+EO[r+1:]
    return {'status':'MEASURED','scope':'controller-proposed P prefix + stored E_O tail; NOT the printed retained-prefix orientation',
        'last_fulltype_contact':{'P_index':a,'E_O_index':r,'tile':P[a]},
        'pieces':[['P',0,a],['E_O',r+1,len(EO)-1]],'word':W,'word_sha256':digest(W),
        'C8_equals_proposed_P_prefix_plus_stored_EO_tail':ah.physical_key(S,C8)==ah.physical_key(S,W)}


def printed_retained_prefix(S,P,FO,C8):
    """Printed L2269–2290: retained old prefix through last contact, then native P tail."""
    contacts=observe.typed_contacts(S,P,FO,0)
    if not contacts:return {'status':'UNSUPPLIED_NO_TYPED_CONTACT'}
    qprime,gprime=max(contacts);W=FO[:gprime+1]+P[qprime+1:]
    fork=observe.aligned_geometric_fork(S,P,FO);delta=fork.get('delta')
    after=[(a,b) for a,b in contacts if delta is not None and a>=delta]
    return {'status':'MEASURED','scope':'printed retained F_O prefix + native P tail, not P prefix + E_O tail',
        'first_geometric_fork':fork,'first_fulltype_contact_after_fork':None if not after else
            {'P_index':after[0][0],'F_O_index':after[0][1]},
        'last_fulltype_contact':{'qprime_P_index':qprime,'gprime_F_O_index':gprime,'tile':P[qprime]},
        'last_contact_at_or_after_first_fork':None if delta is None else qprime>=delta,
        'pieces':[['F_O',0,gprime],['P',qprime+1,len(P)-1]],'word':W,'word_sha256':digest(W),
        'C8_equals_actual_printed_orientation':ah.physical_key(S,C8)==ah.physical_key(S,W)}


def extra_branch(S,W,P,named):
    i=next((i for i in range(min(len(W),len(P))) if ah.physical_key(S,[W[i]])!=ah.physical_key(S,[P[i]])),None)
    if i is None or i==0:return {'status':'UNSUPPLIED_NO_INTERIOR_FIRST_DIFFERENCE'}
    parent=W[i-1];chosen=W[i];native=P[i]
    occurrences=[{'name':n,'index':j,'tile':node} for n,A in named.items() for j,node in enumerate(A)
        if observe._type_equal(S,node[1],chosen[1])]
    return {'status':'MEASURED_EXISTING_PORT_BRANCH','first_difference':i,'parent':parent,
        'chosen_receiver':chosen,'native_P_receiver':native,'chosen_direction':engine.heading(parent[0],chosen[0]),
        'native_direction':engine.heading(parent[0],native[0]),'parent_full_NESW':S.types[parent[1]],
        'chosen_full_NESW':S.types[chosen[1]],'chosen_type_occurrences':occurrences,
        'positive_chosen_bond':S.bonds(parent,chosen),
        'forced_by_this_full_table':True,'forced_by_abstract_C2_geometry':'UNSUPPLIED',
        'scope':'literal inherited positive port; no universal geometry necessity inferred'}


def compare_stages(S,W,named,alphas,retained):
    """Word predicates at each saved alpha do not establish a valid induction history."""
    stages={}
    for label,alpha in alphas.items():
        conflicts=[{'word_index':i,'position':p,'requested_type':t,'owner_type':alpha[p],
                    'requested_NESW':S.types[t],'owner_NESW':S.types[alpha[p]]}
            for i,(p,t) in enumerate(W) if p in alpha and not observe._type_equal(S,t,alpha[p])]
        stages[label]={'compatible':not conflicts,'conflict_count':len(conflicts),'conflicts':conflicts,
            'fully_typed_contained':all(p in alpha and observe._type_equal(S,t,alpha[p]) for p,t in W)}
    orders={}
    for name in ('O','P'):
        same=ah.physical_key(S,W)==ah.physical_key(S,named[name]);before=None;error=None
        try:before=False if same else engine.order_H(S,[{'path':W},{'path':named[name]}])[0][0]==0
        except (ValueError,KeyError,AssertionError,IndexError) as e:error=str(e)
        orders[name]={'equals_original':same,'strictly_precedes':before,'error':error}
    return {'scope':'saved hypothetical stages only; no admitted P-level conclusion',
        'stages':stages,'ORD2_against_originals':orders,
        'equals_selected_originals':{n:ah.physical_key(S,W)==ah.physical_key(S,named[n]) for n in ('W','O')},
        'equals_retained_outputs':{n:ah.physical_key(S,W)==ah.physical_key(S,F) for n,F in retained.items()}}


def audit(input_path,out):
    target=Path(out)
    if target.exists():raise ValueError('refusing receipt overwrite')
    packed=Path(input_path).read_bytes();raw=gzip.decompress(packed) if str(input_path).endswith('.gz') else packed
    if hashlib.sha256(raw).hexdigest()!=INPUT_SHA:raise ValueError('decoded C4b input pin mismatch')
    source=ah.source_manifest();d=json.loads(raw);model=d['result']['model'];S=shift4_zs.system(model)
    rec={'status':'UNKNOWN_IN_PROGRESS','source_commit':subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip(),
        'accepted_input_source':d['source_commit'],'input_decoded_sha256':INPUT_SHA,'input_archive_sha256':hashlib.sha256(packed).hexdigest(),
        'source_before':source,'scope':'Step1 only: saved words at HYPOTHETICAL W/O alpha; no construction/catalog/raw-call search'}
    target.parent.mkdir(parents=True,exist_ok=True)
    def save():target.write_text(json.dumps(snapshot(rec),indent=2,sort_keys=True)+'\n')
    save()
    named={n:hosts._word(w) for n,w in model['paths'].items()};P=named['P']
    steps={s['name']:s for s in d['same_key']['hypothetical_named_order']['steps']}
    # Exact saved ordered assembly, not a fresh replay or an actual-history alpha.
    alpha={tuple(p):t for p,t in steps['O']['replay']['assembly']['__ordered_map__']}
    alphas={'after_W':{tuple(p):t for p,t in steps['W']['replay']['assembly']['__ordered_map__']},'after_O':alpha}
    installed={n:hosts._word(steps[n]['replay']['retained_word']) for n in ('W','O')}
    originals={n:named[n] for n in ('W','O')}
    rec['alpha']={'assembly':alpha,'sha256':digest(alpha),'installed_history_word_sha256':{n:digest(F) for n,F in installed.items()}}
    closure={r['word']:r for r in d['result']['ledger']['fields']['T1_closure']['value']}
    cat=d['result']['catalog']['census']['words'];rec['witnesses']={}
    for label in ('C8','C3','C4'):
        pieces=closure[label]['pieces'];W=assemble(pieces,named)
        ids=[i for i,v in enumerate(cat) if ah.physical_key(S,hosts._word(v['path']))==ah.physical_key(S,W)]
        if not ids:raise ValueError('saved closure reconstruction missing from saved complete catalog: '+label)
        rec['witnesses'][label]=dict(classify(S,W,P,alpha,installed,originals),saved_piece_provenance=pieces,saved_catalog_indices=ids)
        save()
    local=[(i,hosts._word(w['path'])) for i,w in enumerate(cat) if digest(w['path'])==LOCAL_SHA]
    if len(local)!=1:raise ValueError('exact saved local-H digest must bind one catalog word')
    i,W=local[0];rec['witnesses']['local_H']=dict(classify(S,W,P,alpha,installed,originals),saved_catalog_index=i,
        saved_piece_provenance=d['result']['ledger']['fields']['T1_local_H']['value']['pieces'],branch=extra_branch(S,W,P,named))
    rec['selected_original_stage_checks']={n:compare_stages(S,named[n],named,alphas,installed) for n in ('W','O')}
    rec['O_original']=classify(S,named['O'],P,alpha,installed,originals)
    rec['O_original']['stage_comparison']=rec['selected_original_stage_checks']['O']
    for row in rec['witnesses'].values():
        row['stage_comparison']=compare_stages(S,hosts._word(row['word']),named,alphas,installed)
    own_O_compatible=rec['selected_original_stage_checks']['O']['stages']['after_O']['compatible']
    rec['hypothetical_history_premise']={'O_original_incompatible_after_own_stage':not own_O_compatible,
        'status':'HYPOTHETICAL_INDUCTION_FAILURE_AT_O' if own_O_compatible else 'O_OWN_WORD_BLOCKING_PAID',
        'scope':'word-level T1 properties above are not promoted to an admitted P-level kill'}
    EO=hosts._word(d['same_key']['named_fixed_calls']['O']['certificate']['E'])
    C8=hosts._word(rec['witnesses']['C8']['word'])
    comparison=proposed_stored_tail(S,P,EO,C8)
    comparison['classification']=classify(S,hosts._word(comparison['word']),P,alpha,installed,originals)
    rec['controller_proposed_stored_tail_comparison']=comparison
    printed=printed_retained_prefix(S,P,installed['O'],C8)
    printed['classification']=classify(S,hosts._word(printed['word']),P,alpha,installed,originals)
    rec['actual_printed_retained_prefix_splice']=printed
    rec['source_after']=ah.source_manifest();rec['source_stable']=source==rec['source_after']
    rec['status']='MEASURED_SAVED_WITNESSES' if rec['source_stable'] else 'INVALIDATED_SOURCE_CHANGE';save()
    return rec


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--input',required=True);p.add_argument('--out',required=True);a=p.parse_args()
    def stop(*args):raise TimeoutError('bounded Step1 cap')
    resource.setrlimit(resource.RLIMIT_CPU,(9,10));signal.signal(signal.SIGXCPU,stop)
    signal.signal(signal.SIGALRM,stop);signal.alarm(45)
    try:audit(a.input,a.out)
    except (TimeoutError,MemoryError) as e:
        dest=Path(a.out);partial=json.loads(dest.read_text()) if dest.exists() else {}
        partial.update(status='UNKNOWN_RESOURCE_CAP',error=type(e).__name__+': '+str(e))
        dest.parent.mkdir(parents=True,exist_ok=True);dest.write_text(json.dumps(partial,indent=2,sort_keys=True)+'\n')
    finally:signal.alarm(0)
