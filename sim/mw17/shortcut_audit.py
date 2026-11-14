"""Five pinned GLOBAL-BLOCK terminal witnesses, literal core replay only.

No census, sampling, canonical call, closure search, or proof verdict is run.
Complete H is inherited from separately pinned accepted receipts. A shortcut
relation is checked, not assumed sufficient for terminality in another table.
"""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import resource
import signal
import subprocess
import sys
if __package__ in (None, ''):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2])); __package__='sim.mw17'


def fingerprint():
    root=Path(__file__).resolve().parents[1]
    return {str(p.relative_to(root.parent)):hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(root.rglob('*.py'))}


BOOT=fingerprint()
from . import engine
from ..core import validate_transition, legal_attachments

# host -> (481 decoded pin, complete-H path, decoded pin, nested audit key).
PINS={
 '473-I3':('3b1ea85b88ad8af64a9513aeab9f7b63094acdad89452a3d57ca7c5a56fe1433','473-support/step3/I3.json.gz','e2a64fa752127be33e0a085f7a13f9d0cc72ab8f299332ba4d73ee1a60f43bfe','audit'),
 '473-I1':('fcb3424cfb3d777d75773d908ec0ea004c544c06ec4de4f08aa7b4445f704b76','473-support/step2/I1.json.gz','46398e04bad124b0814320c7390511e68e65f07a8078f1b7356dac6677d3ccf7','audit'),
 '477-R1':('cfa2dc48fee13cd009970730dc16f6702f47366bb3e7398a20d68098b730cc5a','477-support/R1/final.json','addecf9b0b3fcd1444c322c11b257d6bf09400a72652ccad1321f87d3f1ea29b',None),
 '461-P1':('6f4a87fb5f9ff304ec672f6d5e75fd76dbf38fc92f75569a56762191ce134a8a','461-support/P/final-P1.json','2cc4d740457d192c0053f39c7cfe4691b998691cce6f4dcfbeec8b811e0b84e1','endpoint_audit'),
 '461-P2':('d37862d145834367ce976a99fbb8ff2b4067e677e4d5826a822d6c948f8942d7','461-support/P/final-P2.json','6f7cbfce1723ccc3380a571da7a18edd98863a715c3bdd353d89108474933499','endpoint_audit')}


def word(raw):
    return [(tuple(a[:2]),a[2]) if len(a)==3 else (tuple(a[0]),a[1]) for a in raw]


def full(S,t):
    return tuple(S.types[t][d] for d in 'NESW')


def same_word(S,A,B):
    return [(p,full(S,t)) for p,t in A]==[(p,full(S,t)) for p,t in B]


def checked_trace(S,requests):
    """Each fresh birth delegates to core; repeated agreeing requests are counted separately."""
    ps=S.physical_system;alpha=dict(ps.seed);events=[];fresh=[]
    for index,(p,t) in enumerate(requests):
        if p in alpha:
            if full(S,t)!=full(S,alpha[p]):
                return {'status':'MISMATCH_WRONG_OCCUPIED_TYPE','request_index':index,'position':p,
                        'requested':t,'installed':alpha[p]},alpha
            events.append({'request_index':index,'action':'AGREE','position':p,'type':t});continue
        after=dict(alpha);after[p]=t
        evidence=validate_transition(ps,alpha,(p,t),after)
        events.append({'request_index':index,'action':'GROW','position':p,'type':t,
                       'strength':evidence['strength'],'supports':evidence['supports']})
        alpha=after;fresh.append((p,t))
    frontier=list(legal_attachments(ps,alpha))
    seed_h=[p for p in ps.seed if p[1]==S.h]
    nonseed_h=[p for p in alpha if p not in ps.seed and p[1]==S.h]
    return {'status':'MATCH','request_entries':len(requests),'fresh_births':len(fresh),
            'agree_entries':len(requests)-len(fresh),'seed_tiles':len(ps.seed),'assembly_tiles':len(alpha),
            'fresh_order':fresh,'events':events,'global_frontier':frontier,'terminal':not frontier,
            'seed_at_h':seed_h,'nonseed_at_h':nonseed_h,'no_nonseed_h':not nonseed_h,
            'all_assembly_no_h':not (seed_h or nonseed_h)},alpha


def shortcut_relation(S,O,H,pair,alpha):
    i,j=pair['i'],pair['j'];delta=(O[j][0][0]-O[i][0][0],O[j][0][1]-O[i][0][1])
    di=engine.heading(O[i][0],O[i+1][0]);dj=engine.heading(O[j][0],O[j+1][0])
    site=O[i+1][0];alt=O[j+1][1];placed=(site,alt)
    common=[same_word(S,A[:i+2],O[:i+2]) for A in H]
    conflicts=[]
    for A in H:
        hits=[{'index':n,'position':p,'required':t,'installed':alpha[p]}
              for n,(p,t) in enumerate(A) if p in alpha and full(S,t)!=full(S,alpha[p])]
        conflicts.append(hits)
    copied=(O[j+1][0][0]-delta[0],O[j+1][0][1]-delta[1])
    return {'pair':pair,'i_parent':O[i],'j_parent':O[j],'i_receiver':O[i+1],'j_receiver':O[j+1],
            'delta':delta,'directions':[di,dj],'codirected':di==dj,
            'equal_exported_glue':S.port(O[i][1],di)==S.port(O[j][1],dj),
            'exported_glue':S.port(O[i][1],di),'positive_at_original_pair_receivers':S.bonds(O[i],O[i+1]) and S.bonds(O[j],O[j+1]),
            'backward_copy_site':copied,'equals_i_receiver_site':copied==site,
            'shortcut_full_NESW':S.types[alt],'required_full_NESW':S.types[O[i+1][1]],
            'receiver_fulltype_differs':full(S,alt)!=full(S,O[i+1][1]),
            'positive_shortcut_bond':S.bonds(O[i],placed),
            'common_full_prefix_through_i_plus_1_all_H':all(common),'per_H_common_prefix':common,
            'shortcut_present_in_terminal':site in alpha and full(S,alpha[site])==full(S,alt),
            'terminal_equals_seed_plus_prefix_and_shortcut':
                set(alpha)==set(S.seed)|{p for p,t in O[:i+1]}|{site}
                and all(p in alpha and full(S,t)==full(S,alpha[p]) for p,t in O[:i+1])
                and site in alpha and full(S,alpha[site])==full(S,alt),
            'all_listed_complete_local_H_conflicted':all(bool(x) for x in conflicts),'per_H_conflicts':conflicts}


def load_pin(path,pin):
    packed=Path(path).read_bytes();raw=gzip.decompress(packed) if str(path).endswith('.gz') else packed
    if hashlib.sha256(raw).hexdigest()!=pin:raise ValueError('input pin mismatch: '+str(path))
    return json.loads(raw),{'path':str(path),'decoded_sha256':pin,'archive_sha256':hashlib.sha256(packed).hexdigest()}


def models_equal(A,B):
    """Only descriptive schema/design annotations may differ; all other data exact."""
    excluded={'design','schema_version'}
    return {k:v for k,v in A.items() if k not in excluded}=={k:v for k,v in B.items() if k not in excluded}


def inspect_host(repo,plan,name):
    bpin,cpath,cpin,nest=PINS[name]
    saved,binding=load_pin(plan/'481-support'/f'{name}.json.gz',bpin);r=saved['result']
    catalog,cbinding=load_pin(plan/cpath,cpin);a=catalog['result'] if nest is None else catalog['result'][nest]
    f=repo/'sim/fixtures/hosts/legal-rows'/f'{name}.json';raw=f.read_bytes();m=json.loads(raw)
    if hashlib.sha256(raw).hexdigest()!=r['fixture_sha256'] or not models_equal(m,a['model']):
        raise ValueError('fixture/model mismatch: '+name)
    S=engine.System(m['id'],m['table_NESW'],word(m['seed']),m['h'],m['ell2'],box=tuple(m['zone']['box']),rank=m['rank'],m=m['m'])
    census=a['catalog']['census'];H=[word(w['path']) for w in census['words']]
    if census['status']!='COMPLETE_LOCAL_H' or len(H)!=r['H']['members']:
        raise ValueError('complete catalog binding failed')
    O=word(m['paths']['O']);oi=next(i for i,A in enumerate(H) if same_word(S,A,O))
    call=next(c for c in a['catalog']['fixed_calls'] if c['catalog_index']==oi)
    terminal,alpha=checked_trace(S,word(r['blocker']['order']))
    if terminal['status']!='MATCH':raise ValueError('invalid smallest-witness trace')
    relation=shortcut_relation(S,O,H,call['pair'],alpha)
    relation['literal_trace_equals_O_prefix_plus_shortcut']=same_word(S,word(r['blocker']['order']),
        O[:call['pair']['i']+1]+[(O[call['pair']['i']+1][0],O[call['pair']['j']+1][1])])
    out={'id':name,'fixture_sha256':r['fixture_sha256'],'witness_input':binding,'catalog_input':cbinding,
         'model_binding':{'excluded_fields':['design','schema_version'],'all_other_fields_exact':True,
                          'excluded_values':{'fixture':{k:m.get(k) for k in ('design','schema_version')},
                                             'catalog':{k:a['model'].get(k) for k in ('design','schema_version')}}},
         'catalog_source':catalog.get('source_commit'),'H_completeness':'INHERITED_PINNED_COMPLETE_LOCAL_H',
         'H_count':len(H),'catalog_zone_cuts':census.get('zone_cut_prefixes'),
         'all_physical_H_coverage':'UNSUPPLIED_ZONE_CUT_BRANCHES' if census.get('zone_cut_prefixes') else 'LOCAL_COMPLETENESS_ONLY; whole coverage requires separate boundary evidence',
         'catalog_root_metadata':census.get('roots'),
         'catalog_height_rule':'stops at first nonseed y==h; previous vertices y!=h, not intrinsically y<h',
         'seed_y_range':[min(p[1] for p in S.seed),max(p[1] for p in S.seed)],
         'terminal':terminal,'shortcut':relation,
         'scope':'literal local witness; no generic shortcut terminality inferred'}
    if name=='473-I3':
        stages=[st for st in a['chronologies']['ledger_SKIP']['steps'] if st['action']=='REPLAY']
        prefix=[node for st in stages for node in word(st['retained_word'])]
        extension=word(r['printed_vs_blocker']['exact_from_final_alpha']['order'])
        stage,stagealpha=checked_trace(S,prefix);final,finalalpha=checked_trace(S,prefix+extension)
        P=word(m['paths']['P']);pi=next(i for i,A in enumerate(H) if same_word(S,A,P))
        pair=next(c['pair'] for c in a['catalog']['fixed_calls'] if c['catalog_index']==pi)
        i,j=pair['i'],pair['j'];site=P[j+1][0];source=O[call['pair']['j']+1]
        at=[{'extension_index':n,'tile':node} for n,node in enumerate(extension) if node[0]==site]
        out['I3_from_printed_alpha']={'stage':stage,'final':final,'extension_request_entries':len(extension),
            'extension_fresh_births':final['fresh_births']-stage['fresh_births'],
            'P_pair':pair,'P_i_receiver':P[i+1],'P_j_receiver':P[j+1],
            'P_i_receiver_full_NESW':S.types[P[i+1][1]],'P_j_receiver_full_NESW':S.types[P[j+1][1]],
            'native_P_receivers_fulltype_equal':full(S,P[i+1][1])==full(S,P[j+1][1]),
            'P_own_backward_copy_at_i_receiver_is_AGREE':P[i+1][0] in stagealpha and full(S,stagealpha[P[i+1][0]])==full(S,P[j+1][1]),
            'old_O_shortcut_site':O[call['pair']['i']+1][0],
            'old_shortcut_site_to_P_j_translation':(site[0]-O[call['pair']['i']+1][0][0],site[1]-O[call['pair']['i']+1][0][1]),
            'old_shortcut_forward_DeltaP_equals_target':(O[call['pair']['i']+1][0][0]+pair['delta'][0],O[call['pair']['i']+1][0][1]+pair['delta'][1])==site,
            'O_i_P_j_exported_glue_equal':S.port(O[call['pair']['i']][1],engine.heading(O[call['pair']['i']][0],O[call['pair']['i']+1][0]))==S.port(P[j][1],engine.heading(P[j][0],P[j+1][0])),
            'O_i_P_j_receiver_directions_equal':engine.heading(O[call['pair']['i']][0],O[call['pair']['i']+1][0])==engine.heading(P[j][0],P[j+1][0]),
            'O_donor_positive_at_P_j_receiver':S.bonds(P[j],(site,source[1])),
            'extension_at_P_j_receiver':at,'native_O_source_receiver':source,
            'source_to_P_j_translation':(site[0]-source[0][0],site[1]-source[0][1]),
            'P_pair_backward_receiver_site':(P[j+1][0][0]-pair['delta'][0],P[j+1][0][1]-pair['delta'][1]),
            'extension_at_P_i_receiver':[node for node in extension if node[0]==P[i+1][0]],
            'same_backward_copy_at_P_pair':any(node[0]==P[i+1][0] and full(S,node[1])==full(S,P[j+1][1]) for node in extension),
            'native_O_receiver_fulltype_placed_at_P_j_receiver':any(node[0]==site and full(S,node[1])==full(S,source[1]) for node in extension),
            'interpretation':'W54 comes from native O j-receiver at P j-receiver; not P own j-receiver copied backward to P i-receiver'}
    return out


def audit(repo,plan,out):
    target=Path(out)
    if target.exists():raise ValueError('refusing overwrite')
    rec={'status':'UNKNOWN_IN_PROGRESS','source_commit':subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip(),
         'source_before_import':BOOT,'source_before':fingerprint(),'results':[]}
    target.parent.mkdir(parents=True,exist_ok=True)
    def save():target.write_text(json.dumps(rec,indent=2,sort_keys=True)+'\n')
    def expire(*args):raise TimeoutError('literal audit mini cap')
    resource.setrlimit(resource.RLIMIT_CPU,(9,10));signal.signal(signal.SIGXCPU,expire)
    signal.signal(signal.SIGALRM,expire);signal.alarm(45);save()
    try:
        for name in PINS:
            rec['results'].append(inspect_host(Path(repo),Path(plan),name));save()
        rec['status']='MEASURED_LITERAL_WITNESSES'
    except (ValueError,KeyError,StopIteration,TimeoutError,MemoryError,AssertionError) as e:
        rec.update(status='UNKNOWN',error=type(e).__name__+': '+str(e))
    finally:
        signal.alarm(0);rec['source_after']=fingerprint();rec['source_stable']=BOOT==rec['source_before']==rec['source_after']
        if not rec['source_stable']:rec['status']='INVALIDATED_SOURCE_CHANGE'
        save()
    return rec


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--repo',default=str(Path(__file__).resolve().parents[2]))
    p.add_argument('--plan-case3',required=True);p.add_argument('--out',required=True);a=p.parse_args()
    r=audit(a.repo,a.plan_case3,a.out)
    sys.exit(0 if r['status']=='MEASURED_LITERAL_WITNESSES' and r['source_stable'] else 1)
