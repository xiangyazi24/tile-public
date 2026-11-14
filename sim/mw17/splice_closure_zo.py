"""Bounded zo finite splice closures, fixed-call chains and policy rechecks.

Run closure first and retain that receipt before any expensive canonical mode.
All H domains are explicitly listed finite sets; no actual-H completeness or
global confinement is inferred. The caller supplies the hard CPU/RSS limit.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time
from unittest.mock import patch

if __package__ in (None,''):
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]));__package__='sim.mw17'
from . import engine,hosts,harness,observe,ord2,exterior_hider_52,two_copy_31,splice_closure
from .stage_internal_zn import replay_stage
from ..results import digest,snapshot

ACCEPTED={'90x':('sim/validation/check-90x/selected.json','8f77df1e302f6c1165e7e38e20f7c28ecf9603a7b450313b1fbb5d52df3a4d68'),
          '91b':('sim/validation/check-91b/direct.json','6165e88deec852ec52a7b2fd9f3fa6211863880306f4d2cef9d0547d00752253')}


def load_host(root,host):
    name='two_copy_31_90x.json' if host=='90x' else 'exterior_hider_52_91b.json'
    path=Path(root)/'sim/fixtures/hosts'/name;raw=json.loads(path.read_text())
    case=raw if host=='90x' else exterior_hider_52.literal_case(raw)
    words={k:hosts._word(v) for k,v in (raw['displayed_first_h_words'].items() if host=='90x' else raw['paths'].items())}
    if host=='90x':words={'O':words['old'],'P':words['current']}
    return harness.from_json(hosts._description(case)),words,{'path':str(path.relative_to(root)),
        'sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'domain_sha256':digest(list(words.values()))}


def selected_originals(S,words,host):
    pairs={'O':(242,558),'P':(348,560)} if host=='90x' else {'O':(389,519),'P':(415,507)}
    certs={}
    for role,(i,j) in pairs.items():
        A=words[role];pair={'i':i,'j':j,'delta':engine.sub(A[j][0],A[i][0]),'label':S.port(A[i][1],'E')}
        certs[role]=engine.lemma_510(S,list(words.values()),A,pair,engine.ell_glue(A,S.ell2),box_periods=600)
        if not ord2.good(certs[role]) or certs[role].get('leaf')!='P4':
            raise ValueError('original declared selected call no longer good P4: '+role)
    stage,scans,_=replay_stage(S,words['O'],words['P'],certs['O'],certs['P'])
    return certs,stage,{'certificates':{k:{'i':c['i'],'j':c['j'],'leaf':c['leaf'],
        'certificate_sha256':digest(c),'E_sha256':digest(c['E'])} for k,c in certs.items()},
        'replay_retained':{k:{'tiles':len(stage[k]),'sha256':digest(stage[k])} for k in ('old_F','current_F')},
        'replays':[{k:s.get(k) for k in ('strict','new_placements','stop','legal_prefix','current_compatible_after')} for s in scans],
        'scope':'fresh declared original-domain calls and maximal core replay; historical canonical coverage is a separate accepted artifact'}


def authenticate_prefixes(root,host,binding,certs,stage,original):
    path,expected=ACCEPTED[host];data=(Path(root)/path).read_bytes();old=json.loads(data)
    roles={'O':'old','P':'current'} if host=='90x' else {'O':'O','P':'P'}
    checks={'receipt_sha256':hashlib.sha256(data).hexdigest()==expected,
        'fixture_sha256':old['fixture_sha256']==binding['sha256'],'original_domain_sha256':old['domain_sha256']==binding['domain_sha256']}
    for n,role in enumerate(('O','P')):
        checks[role+'_exact_certificate']=digest(certs[role])==old['calls'][roles[role]]['certificate_sha256']
        historical=old['replays'][n];stop=historical.get('stop')
        checks[role+'_retained_length']=len(stage['old_F' if role=='O' else 'current_F'])==(stop['index'] if stop else old['calls'][roles[role]]['E_tiles'])
        checks[role+'_legal_maximal_replay']=original['replays'][n]['legal_prefix'] is True
        checks[role+'_replay_strict']=original['replays'][n]['strict']==historical['strict']
    result={'status':'MATCH' if all(checks.values()) else 'MISMATCH','checks':checks,'accepted_receipt':path,
        'accepted_receipt_sha256':expected,'accepted_source_commit':old.get('source_commit'),
        'scope':'exact original certificates plus fresh full-seed maximal replay; inventory frozen before enlargement'}
    if result['status']!='MATCH':raise ValueError('historical installed-prefix binding mismatch: '+str(result))
    return result


def identify(result,word):
    return next((label for label,W in result['words'].items() if hosts._word(W)==word),None)


def fixed_chain(S,domain,A,i,j,*,named=None):
    H=[hosts._word(w) for w in domain['words'].values()];g=engine.ell_glue(A,S.ell2)
    c=engine.lemma_510(S,H,A,{'i':i,'j':j,'delta':engine.sub(A[j][0],A[i][0]),'label':S.port(A[i][1],'E')},g,box_periods=600)
    family=[];row={'pair':[i,j],'leaf':c.get('leaf'),'class':hosts.classify_call(c),'good':ord2.good(c),
         'certificate_sha256':digest(c),'scope':'one original fixed pair over the complete listed closure domain; not FIRST-COMPLETE'}
    if 'Q' in c:
        family,recs=engine.candidate_family(S,H,c['Q'],c['z_Q'],j,g,g['sign'])
        row['family']=[{'label':identify(domain,w),'word_sha256':digest(w),'contact_index':r} for w,r in family]
        row['family_records']={label:rec for label,rec in zip(domain['words'],recs)}
        if family:
            best,r=engine.maximum(S,family,g['sign']);row['P5_maximum']=identify(domain,best)
            row['maximum_against_every_member']=[{'other':identify(domain,w),'same':w==best,
                'priority_comparison':0 if w==best else engine.right_priority(S,best,w,g['sign']),
                'first_difference':next((n for n,(a,b) in enumerate(zip(best,w)) if a!=b),None)} for w,_ in family]
    if c.get('A_R') is not None:
        B=two_copy_31.backward_word(A,c);checked=hosts.escape_expression(S,B,'P6 from this fixed call A_R/i/j/delta')
        literal=checked.get('literal')
        if literal is not None:checked['literal']={k:v for k,v in literal.items() if k!='word'}
        row['backward_word']={'tiles':len(B),'word_sha256':digest(B),'word':B,
            'native':hosts.native_validation(S,B),'first_h':observe._first_h_membership(S,B),'escape':checked}
    if named:
        row['named_family_membership']={name:any(w==word for w,_ in family) for name,word in named.items()}
    return row


def dot_factors(S,result,host):
    mapping={};details={}
    factors={(0,'Actual',0):'O',(1,'U',1):'P',(0,'Wrong',0):'V',
        (0,'U',1):'S3',(0,'Actual',1):'S4',(1,'Actual',0):'S5',(1,'U',0):'S6',
        (1,'Wrong',0):'S7',(0,'Wrong',1):'S8',(0,'U',0):'S9',
        (1,'Actual',1):'S10',(1,'Wrong',1):'S11'}
    for label,W in result['words'].items():
        W=hosts._word(W)
        if host=='90x':
            details[label]={'scope':'exact words/derivations, no assumed source ID'};continue
        prefix=int(any(pos==(2,1) and t=='PreRise' for pos,t in W))
        hider=int(any(pos==(469,1) and t=='PDown' for pos,t in W))
        low=any(pos==(456,0) and t=='LowH' for pos,t in W)
        at=[t for pos,t in W if pos==(464,1)];typ=at[0] if len(at)==1 else None
        source_id=('I14' if prefix else 'I12') if low and hider else ('I15' if prefix else 'I13') if low else factors.get((prefix,typ,hider))
        if source_id in mapping:raise ValueError('nonunique literal factor-to-source-ID map')
        if source_id:mapping[source_id]=label
        details[label]={'source_ID_by_literal_factors':source_id,'detour_prefix':prefix,'type_464_1':typ,'hider_tail':hider,'installed_low_corridor':low}
    return {'mapping':mapping,'factor_checks':details,'scope':'IDs inferred only from listed complete word factors, not enumeration order'}


def run_closures(root,*,seconds=540,checkpoint=None):
    started=time.process_time();out={'status':'UNKNOWN_IN_PROGRESS','mode':'closure',
        'scope':'finite H/H plus declared historical frozen-prefix/H; not actual-H/endogenous-prefix closure',
        'checks':{},'hosts':{}}
    def save():
        out['cpu_seconds']=time.process_time()-started
        if checkpoint:checkpoint(out)
    def check(name,got,want):out['checks'][name]={'measured':got,'expected':want,'verdict':'MATCH' if got==want else 'MISMATCH'}
    for host in ('90x','91b'):
        S,words,binding=load_host(root,host);certs,stage,original=selected_originals(S,words,host)
        original['accepted_binding']=authenticate_prefixes(root,host,binding,certs,stage,original)
        row={'fixture_binding':binding,'original_frozen_prefix_authentication':original};out['hosts'][host]=row;save()
        hh=splice_closure.close(S,words,seconds=max(.001,seconds-(time.process_time()-started)));row['H/H']=hh;save()
        if hh['status']!='COMPLETE':out['status']='UNKNOWN';save();return out
        installed=splice_closure.close(S,{k:hosts._word(w) for k,w in hh['words'].items()},
            prefixes={'F_O':stage['old_F'],'F_P':stage['current_F']},seconds=max(.001,seconds-(time.process_time()-started)))
        row['FROZEN_PREFIX/H']=installed;save()
        if installed['status']!='COMPLETE':out['status']='UNKNOWN';save();return out
        check(host+'_HH_word_count',hh['word_count'],4 if host=='90x' else 12)
        check(host+'_HH_sizes',[r['input_words'] for r in hh['rounds']],[2,4] if host=='90x' else [3,9,12])
        check(host+'_HH_final_contacts',hh['rounds'][-1]['H/H']['typed_contacts'],15168 if host=='90x' else 200064)
        check(host+'_installed_word_count',installed['word_count'],4 if host=='90x' else 16)
        check(host+'_installed_sizes',[r['input_words'] for r in installed['rounds']],[4] if host=='90x' else [12,14,16])
        check(host+'_installed_HH_contacts',[r['H/H']['typed_contacts'] for r in installed['rounds']],[15168] if host=='90x' else [200064,271854,354816])
        check(host+'_installed_contacts',[r['FROZEN_PREFIX/H']['typed_contacts'] for r in installed['rounds']],[4482] if host=='90x' else [12628,14732,16840])
        row['source_factor_ID_map']=dot_factors(S,installed,host)
        O,P=words['O'],words['P'];F=stage['old_F']
        if host=='90x':
            W=F[:561]+P[563:];other=O[:560]+P[562:]
            row['W_two_certificates']={'installed':{'left_index':560,'right_index':562},'HH':{'left_index':559,'right_index':561},
                'exact_word_equality':W==other,'word_sha256':digest(W),'HH_label':identify(hh,W),'installed_label':identify(installed,W)}
            check('90x_W_two_certificates_equal',W==other,True)
            row['fixed_old_chain']=fixed_chain(S,hh,O,242,558,named={'W':W})
            check('90x_W_in_both_closures',all(identify(c,W) is not None for c in (hh,installed)),True)
            check('90x_fixed_old_family_W',row['fixed_old_chain'].get('named_family_membership'),{'W':True})
            check('90x_fixed_old_family_size',len(row['fixed_old_chain'].get('family',[])),1)
        else:
            V=words['V'];S7=P[:5]+V[3:];later=P[:532]+V[530:]
            I12=F[:531]+P[533:];I13=I12[:535]+O[535:]
            row['killing_formulas']={'S7':{'two_words_equal':S7==later,'sha256':digest(S7),'HH_label':identify(hh,S7)},
                'I12':{'sha256':digest(I12),'HH_label':identify(hh,I12),'installed_label':identify(installed,I12)},
                'I13':{'sha256':digest(I13),'installed_label':identify(installed,I13)}}
            check('91b_S7_two_contacts_equal',S7==later,True)
            row['fixed_current_chain']=fixed_chain(S,hh,P,415,507,named={'S7':S7})
            row['fixed_old_chain']=fixed_chain(S,installed,O,389,519,named={'I12':I12,'I13':I13})
            reverse={label:source for source,label in row['source_factor_ID_map']['mapping'].items()}
            for key in ('fixed_current_chain','fixed_old_chain'):
                row[key]['family_source_IDs']=[reverse.get(f['label']) for f in row[key].get('family',[])]
            check('91b_current_family',sorted(row['fixed_current_chain']['family_source_IDs']),['S11','S7'])
            check('91b_current_maximum',reverse.get(row['fixed_current_chain'].get('P5_maximum')),'S7')
            check('91b_old_family',row['fixed_old_chain']['family_source_IDs'],['I13'])
            check('91b_I12_excluded_I13_member',row['fixed_old_chain'].get('named_family_membership'),{'I12':False,'I13':True})
            row['original_stage_K3']=splice_closure.contact_order(S,O,P,F,519,anchor=(532,530))
            row['closure_inherited_K3']={}
            anchor=F[530]
            for label,W in installed['words'].items():
                W=hosts._word(W);indices=[n for n,(p,t) in enumerate(W) if p==anchor[0] and observe._type_equal(S,t,anchor[1])]
                row['closure_inherited_K3'][label]=splice_closure.contact_order(S,O,W,F,519,anchor=(indices[0],530)) if len(indices)==1 else {
                    'status':'NOT_APPLICABLE_ORIGINAL_ANCHOR_ABSENT','scope':'no new stage or a_star invented'}
        for key in ('fixed_old_chain','fixed_current_chain'):
            if key not in row:continue
            expected=(1000,983,[980,4]) if host=='90x' else (2076,2059,[2056,4]) if key=='fixed_old_chain' else (2116,2099,[2090,4])
            B=row[key].get('backward_word',{});exit_=B.get('escape',{}).get('literal',{}).get('first_outside_on_word')
            check(host+'_'+key+'_backward_tiles',B.get('tiles'),expected[0])
            check(host+'_'+key+'_first_outside',None if exit_ is None else [exit_['index'],exit_['position']],[expected[1],expected[2]])
            check(host+'_'+key+'_validated_escape',B.get('escape',{}).get('status'),'ESCAPE_WITNESS')
        save()
    out['status']='MATCH' if all(c['verdict']=='MATCH' for c in out['checks'].values()) else 'MISMATCH';save();return out


def run_canonical(root,closure_receipt,mode,*,seconds=540,checkpoint=None):
    """Maintained FIRST-COMPLETE, one frozen tie order; incomplete is UNKNOWN."""
    started=time.process_time();host='90x' if mode=='canonical90x' else '91b'
    prior_bytes=Path(closure_receipt).read_bytes();prior=json.loads(prior_bytes);S,originals,binding=load_host(root,host)
    source=prior['hosts'][host]
    if source['fixture_binding']!=binding:raise ValueError('closure fixture binding mismatch')
    domain=source['H/H' if mode=='canonical12' else 'FROZEN_PREFIX/H']
    if domain['status']!='COMPLETE':raise ValueError('canonical mode needs completed exact closure')
    words={k:hosts._word(w) for k,w in domain['words'].items()};labels=list(words);paths=list(words.values())
    if any(digest(w)!=domain['word_sha256'][label] or not splice_closure.admit(S,w)['admitted'] for label,w in words.items()):
        raise ValueError('closure word hash/admission binding mismatch')
    ordered=engine.order_H(S,[{'path':w} for w in paths]);priority=[]
    priority.append(next(k for k,w in words.items() if w==originals['O']))
    priority += [labels[n] for n,w,g in ordered if labels[n] not in priority]
    out={'status':'UNKNOWN_IN_PROGRESS','mode':mode,'fixture_binding':binding,'closure_receipt_sha256':hashlib.sha256(prior_bytes).hexdigest(),
        'domain_sha256':digest(paths),'domain_size':len(paths),'calls':{},'priority':priority,
        'actual_order':[labels[n] for n,w,g in ordered],'tie_orders_tested':1,
        'scope':'one fixed maintained ORD2 over finite closed domain; no actual H or all equal-suffix permutations',
        'remaining_words':priority[:],'recomputed_stage_K3':'UNSUPPLIED_UNTIL_QUALIFYING_STAGE_EXISTS'}
    def save():
        out['cpu_seconds']=time.process_time()-started
        if checkpoint:checkpoint(out)
    save();certs={}
    for label in priority:
        if time.process_time()-started>=seconds:break
        A=words[label];catalog,g=engine.rep_pairs(S,A,S.m);progress={'label':label,'logical_pairs_started':0};original=engine.lemma_510;last=[0.]
        def tracked(system,H,path,pair,glue,**kwargs):
            key=[pair['i'],pair['j']]
            if progress.get('last_pair')!=key:progress['logical_pairs_started']+=1
            progress.update(last_pair=key,period_bound=kwargs.get('box_periods',60));out['active_progress']=progress
            if time.process_time()-last[0]>=1:save();last[0]=time.process_time()
            return original(system,H,path,pair,glue,**kwargs)
        with patch.object(engine,'lemma_510',tracked):
            pi,c,summary=hosts.select_first_complete(S,paths,A,g,catalog,deadline=started+seconds)
        out['calls'][label]={'selection':summary,'certificate_sha256':digest(c) if c else None,'good':bool(c and ord2.good(c))}
        if c:out['calls'][label]['selected_record']={k:c.get(k) for k in ('i','j','k','leaf','delta','Rplus_size','W_stop')}
        out['remaining_words'].remove(label);save()
        if c and ord2.good(c):certs[label]=c
        del catalog
        if summary['status'].startswith('UNKNOWN'):break
    out['classification_complete']=not out['remaining_words'] and all(not r['selection']['status'].startswith('UNKNOWN') for r in out['calls'].values())
    alpha=dict(S.seed);replays=[];barrier=None
    for n,A,g in ordered:
        label=labels[n]
        if not observe._compatible(S,alpha,A):replays.append({'label':label,'action':'SKIP_BLOCKED'});continue
        if label not in certs:
            classification=out['calls'].get(label);known=classification and classification['selection']['status']=='COMPLETE_PAIR_COVERAGE'
            barrier={'label':label,'status':'COMPLETE_NO_GOOD_CALL' if known else 'UNKNOWN_UNCLASSIFIED_OR_CAPPED'};break
        retained,alpha=engine.replay(S,alpha,certs[label]['E'])
        replays.append({'label':label,'action':'REPLAY','retained_sha256':digest(retained),'retained_tiles':len(retained),
            'strict':len(retained)<len(certs[label]['E']),'current_compatible_after':observe._compatible(S,alpha,A),
            'all_remaining_originals_blocked':all(not observe._compatible(S,alpha,B) for _,B,_ in ordered if B!=A),
            'scope':'canonical selected original-seed call literal replay'})
    out['canonical_replay_prefix']={'records':replays,'first_barrier':barrier,
        'scope':'stop before first unblocked path lacking a completed good call; later words are not admitted stages'}
    possible=[r for r in replays if r['action']=='REPLAY' and r['strict'] and r['current_compatible_after']]
    out['history']={'schedule_complete':barrier is None,'Case3_stage_count':0 if barrier is None and not possible else None,
        'reason':'no strict current-compatible replay in completed selected-call schedule' if barrier is None and not possible else 'UNSUPPLIED_UNFINISHED_OR_REQUIRES_STAGE_EVALUATION',
        'scope':'literal selected-call core replay; no repeated catalog/producer census and no all-tie-order assertion'}
    if out['history']['Case3_stage_count']==0:out['recomputed_stage_K3']='NOT_APPLICABLE_NO_QUALIFYING_STAGE'
    out['status']='MEASURED' if out['classification_complete'] else 'UNKNOWN';save();return out


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--mode',choices=('closure','canonical90x','canonical12','canonical16'),required=True)
    p.add_argument('--closure-receipt');p.add_argument('--out',required=True);p.add_argument('--seconds',type=float,default=540);a=p.parse_args()
    root=Path(__file__).resolve().parents[2];target=Path(a.out)
    if target.exists():raise ValueError('refusing receipt overwrite')
    target.parent.mkdir(parents=True,exist_ok=True)
    identity={'source_commit':subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip(),
        'source_hashes':{str(path.relative_to(root)):hashlib.sha256(path.read_bytes()).hexdigest() for path in (Path(__file__),Path(splice_closure.__file__),Path(engine.__file__))}}
    def save(value):target.write_text(json.dumps(snapshot(dict(value,**identity)),sort_keys=True,indent=2)+'\n')
    try:
        value=run_closures(root,seconds=a.seconds,checkpoint=save) if a.mode=='closure' else run_canonical(root,a.closure_receipt,a.mode,seconds=a.seconds,checkpoint=save)
    except (ValueError,KeyError,TypeError,IndexError,AssertionError,RuntimeError,MemoryError) as error:
        value=json.loads(target.read_text()) if target.exists() else {};value.update(status='UNKNOWN',error=type(error).__name__+': '+str(error));save(value);raise
    save(value)


if __name__=='__main__':main()
