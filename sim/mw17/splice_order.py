"""Measure splice order on pinned catalogs and full-port ORDER-ONLY controls.

Root-indexed and selected-edge-aligned differences are separate. A retained-word
index is never substituted for a native-original index. No DFS or raw call here.
"""
import argparse,gzip,hashlib,json,signal,subprocess,sys,time
from pathlib import Path
if __package__ in (None,''):
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]));__package__='sim.mw17'
def source_manifest():
    root=Path(__file__).resolve().parents[1]
    return {p:hashlib.sha256(Path(p).read_bytes()).hexdigest() for p in sorted(subprocess.check_output(['rg','--files',str(root),'-g','*.py'],text=True).splitlines())}
BOOT=source_manifest()
from . import engine,hosts,observe,shift4_zs,actual_history
from ..core import replay_literal,seed_audit
from ..results import snapshot,digest


def difference(S,A,B,a=0,b=0):
    n=0
    while a+n<len(A) and b+n<len(B) and A[a+n][0]==B[b+n][0] and observe._type_equal(S,A[a+n][1],B[b+n][1]):n+=1
    if a+n==len(A) or b+n==len(B):return {'kind':'IDENTICAL_SUFFIX' if a+n==len(A) and b+n==len(B) else 'EXHAUSTION','A_index':None,'B_index':None,'equal_tiles':n}
    return {'kind':'POSITIONED_FULLTYPE_DIFFERENCE','A_index':a+n,'B_index':b+n,'equal_tiles':n}


def selected_key(S,A):
    g=engine.ell_glue(A,S.ell2)
    return None if g is None else {'y':g['y'],'sign':g['sign'],'index':g['index'],'edge':A[g['index']:g['index']+2]}


def same_key(a,b):
    return a is not None and b is not None and (a['y'],a['sign'])==(b['y'],b['sign'])


def relation(S,A,B):
    if actual_history.physical_key(S,A)==actual_history.physical_key(S,B):return 'EQUAL'
    try:
        ordered=engine.order_H(S,[{'path':A},{'path':B}])
        return 'EARLIER' if ordered[0][0]==0 else 'LATER'
    except (ValueError,AssertionError):return 'UNKNOWN_ORDER_ADAPTER'


def order_mode(S,A,B):
    a,b=selected_key(S,A),selected_key(S,B)
    if not same_key(a,b):return 'PRIMARY_KEY_OR_UNSUPPLIED'
    return 'EQUAL_POSTELL_SUFFIX_FALLBACK' if difference(S,A,B,a['index'],b['index'])['kind']=='IDENTICAL_SUFFIX' else 'POSTSELECTED_SUFFIX'


def contact_splice(S,F,P,*,contact_rule='geometric'):
    bypos={}
    for r,(p,t) in enumerate(F):bypos.setdefault(p,[]).append(r)
    contacts=[(a,r) for a,(p,t) in enumerate(P) for r in bypos.get(p,[])]
    typed=[(a,r) for a,r in contacts if observe._type_equal(S,P[a][1],F[r][1])]
    if contact_rule not in ('geometric','typed'):raise ValueError('unsupported contact rule')
    chosen=contacts if contact_rule=='geometric' else typed
    out={'contact_rule':contact_rule,'selected_contact':max(chosen,default=None),'last_geometric_contact':max(contacts,default=None),'last_typed_contact':max(typed,default=None),'contact_tie_rule':'max donor P index, then retained F index','geometric_contact_count':len(contacts)}
    if not chosen:return dict(out,fulltype_seam=False),None
    y,x=out['selected_contact'];word=F[:x+1]+P[y+1:];out.update(fulltype_seam=observe._type_equal(S,F[x][1],P[y][1]),retained_index=x,donor_contact_index=y,splice_sha256=digest(word),splice_tiles=len(word))
    return out,word


def comparison_fields(S,W,O,F,P,splice_info,splice,*,cache=None):
    cache={} if cache is None else cache
    def compare(A,B):
        key=(tuple(A),tuple(B))
        if key not in cache:cache[key]=relation(S,A,B)
        return cache[key]
    kw,ko=selected_key(S,W),selected_key(S,O);root=difference(S,W,O);aligned=None if not same_key(kw,ko) else difference(S,W,O,kw['index'],ko['index']);out={'W_O_relation':compare(W,O),'W_O_order_clause':order_mode(S,W,O),'W_O_root_difference':root,'W_O_selected_difference':aligned,'same_selected_y_sign':same_key(kw,ko),'selected_positioned_fulltile_edges_equal':same_key(kw,ko) and actual_history.physical_key(S,kw['edge'])==actual_history.physical_key(S,ko['edge'])}
    if splice is None:return dict(out,bare_root_antecedent=False,bare_selected_antecedent=False),None
    x=splice_info['retained_index'];ks=selected_key(S,splice);inv=('S_INVARIANTS',tuple(splice))
    if inv not in cache:
        native=hosts.native_validation(S,splice);height=observe._first_h_membership(S,splice);cache[inv]=(native,height,native['status']=='MATCH' and height['status']=='MATCH' and all(S.inbox(p) for p,t in splice),observe._compatible(S,{**S.seed,**dict(F)},splice))
    native,height,root_ok,compatible=cache[inv]
    out.update(ROOT_positive_simple_first_h_in_zone=root_ok,native=native,first_h=height,splice_same_key=same_key(kw,ks),splice_same_positioned_fulltile_selected_edge=same_key(kw,ks) and actual_history.physical_key(S,kw['edge'])==actual_history.physical_key(S,ks['edge']),S_O_relation=compare(splice,O),S_O_order_clause=order_mode(S,splice,O),compatible_with_seed_and_F=compatible,F_W_first_difference=difference(S,F,W))
    def indexed(d):
        available=d is not None and d['kind']=='POSITIONED_FULLTYPE_DIFFERENCE';n=d['A_index'] if available else None
        return {'d_le_x':available and n<=x,'F_preserves_native_W_through_d':None if not available else len(F)>n and actual_history.physical_key(S,F[:n+1])==actual_history.physical_key(S,W[:n+1])}
    out['root_index_condition']=indexed(root);out['selected_index_condition']=indexed(aligned)
    common=out['W_O_relation']=='EARLIER' and out['same_selected_y_sign'] and splice_info['fulltype_seam'] and root_ok and out['splice_same_key']
    out['bare_root_antecedent']=common and out['root_index_condition']['d_le_x'];out['bare_selected_antecedent']=common and out['selected_index_condition']['d_le_x'];out['protected_selected_antecedent']=out['bare_selected_antecedent'] and out['selected_index_condition']['F_preserves_native_W_through_d']
    return out,splice


def audit_words(model,F,words,*,broader=True,deadline=float('inf'),contact_rule='geometric'):
    S=shift4_zs.system(model);W,O=hosts._word(model['paths']['W']),hosts._word(model['paths']['O']);cache={};out={'id':model['id'],'F':F,'W':W,'native_O':O,'native_O_rows':[],'broader_O_rows':[],'status':'MEASURED','contact_rule':contact_rule,'scope':'chosen global-last contact rule explicit; require fulltype seam and ROOT/simple/firsth; no complete history claim'};splices=[];catalog_keys={actual_history.physical_key(S,w) for w in words}
    for a,P in enumerate(words):
        if time.process_time()>deadline:return summarize_rows(dict(out,status='UNKNOWN_CPU_CAP'))
        info,splice=contact_splice(S,F,P,contact_rule=contact_rule);fields,_=comparison_fields(S,W,O,F,P,info,splice,cache=cache)
        if fields.get('ROOT_positive_simple_first_h_in_zone'):
            fields['splice_in_complete_catalog']=actual_history.physical_key(S,splice) in catalog_keys
            if not fields['splice_in_complete_catalog']:raise AssertionError('admitted splice absent from complete catalog')
        out['native_O_rows'].append({'catalog_donor_index':a,**info,**fields});splices.append((P,info,splice))
    if broader:
        for a,(P,info,splice) in enumerate(splices):
            for b,other in enumerate(words):
                if time.process_time()>deadline:return summarize_rows(dict(out,status='UNKNOWN_CPU_CAP'))
                fields,_=comparison_fields(S,W,other,F,P,info,splice,cache=cache);fields['splice_in_complete_catalog']=out['native_O_rows'][a].get('splice_in_complete_catalog');fields.pop('native',None);fields.pop('first_h',None);out['broader_O_rows'].append({'catalog_donor_index':a,'comparison_O_index':b,**info,**fields})
    return summarize_rows(out)


def summarize_rows(out):
    for label in ['native_O_rows','broader_O_rows']:
        rows=out[label];counts={};exceptions=[]
        for row in rows:
            for gate in ['bare_root_antecedent','bare_selected_antecedent','protected_selected_antecedent']:
                if row.get(gate):
                    key=gate+':'+row['S_O_relation'];counts[key]=counts.get(key,0)+1
                    if row['S_O_relation'] in ['EQUAL','LATER']:exceptions.append({'gate':gate,'catalog_donor_index':row['catalog_donor_index'],'comparison_O_index':row.get('comparison_O_index'),'relation':row['S_O_relation']})
        out[label+'_counts']=counts;out[label+'_exceptions']=exceptions;out[label+'_unknown']=[{'catalog_donor_index':r['catalog_donor_index'],'comparison_O_index':r.get('comparison_O_index')} for r in rows if r.get('W_O_relation')=='UNKNOWN_ORDER_ADAPTER' or r.get('S_O_relation')=='UNKNOWN_ORDER_ADAPTER']
    return out


def load_catalog(root,directory,recipe):
    raw=(root/recipe['model_ref']).read_bytes()
    if hashlib.sha256(raw).hexdigest()!=recipe['model_sha256']:raise ValueError('model pin mismatch')
    model=json.loads(raw);b=(directory/recipe['catalog_name']).read_bytes();b=gzip.decompress(b) if recipe['catalog_name'].endswith('.gz') else b
    if hashlib.sha256(b).hexdigest()!=recipe['catalog_decoded_sha256']:raise ValueError('catalog pin mismatch')
    rec=json.loads(b)['result']
    if rec['census']['status']!='COMPLETE_LOCAL_H' or rec['model_sha256']!=digest(model):raise ValueError('complete matching catalog required')
    S=shift4_zs.system(model);words=[hosts._word(w['path']) for w in rec['census']['words']];W=hosts._word(model['paths']['W']);index=next(n for n,A in enumerate(words) if actual_history.physical_key(S,A)==actual_history.physical_key(S,W));cert=actual_history.replay_certificate(next(c for c in rec['fixed_calls'] if c['catalog_index']==index)['certificate']);replay=replay_literal(S.physical_system,cert['E'])
    return model,words,replay,cert


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--fixture',type=Path,default=Path(__file__).resolve().parents[1]/'fixtures/hosts/splice-order/audit.json');p.add_argument('--catalog-dir',type=Path,required=True);p.add_argument('--out',type=Path,required=True);p.add_argument('--native-only',action='store_true');p.add_argument('--contact-rule',choices=['geometric','typed'],default='geometric');a=p.parse_args()
    if a.out.exists():raise ValueError('refusing overwrite')
    root=Path(__file__).resolve().parents[2];before=source_manifest();data=json.loads(a.fixture.read_bytes());out={'HEAD':subprocess.check_output(['git','rev-parse','HEAD'],text=True,cwd=root).strip(),'fixture_sha256':hashlib.sha256(a.fixture.read_bytes()).hexdigest(),'source_before_import':BOOT,'source_before':before,'catalogs':[],'order_only':[],'status':'UNKNOWN_IN_PROGRESS','contact_rule':a.contact_rule,'scope':'measurements, not printed-order proof; no new DFS/raw calls'};start=time.process_time()
    signal.signal(signal.SIGALRM,lambda s,f:(_ for _ in ()).throw(TimeoutError('UNKNOWN_WALL_CAP')));signal.alarm(55)
    try:
        for model in data['order_only']:
            S=shift4_zs.system(model);F=hosts._word(model['paths']['F']);P=hosts._word(model['paths']['P']);info,splice=contact_splice(S,F,P,contact_rule=a.contact_rule);fields,_=comparison_fields(S,hosts._word(model['paths']['W']),hosts._word(model['paths']['O']),F,P,info,splice);out['order_only'].append({'model':model,'seed_stable':seed_audit(S.physical_system)['seed_stable'],'F_native':hosts.native_validation(S,F),'splice':splice,**info,**fields})
        loaded=[]
        for recipe in data['catalogs']:
            model,words,replay,cert=load_catalog(root,a.catalog_dir,recipe);r=audit_words(model,replay['retained_word'],words,broader=False,deadline=start+7,contact_rule=a.contact_rule);r['input_recipe']=recipe;r['W_certificate_sha256']=digest(cert);r['W_replay']=replay;r['native_O_stage_relevance']=recipe['native_O_stage_relevance'];r['native_O_comparisons_complete']=len(r['native_O_rows'])==len(words);out['catalogs'].append(r);loaded.append((model,words,replay))
        if not a.native_only:
            for r,(model,words,replay) in zip(out['catalogs'],loaded):
                broad=audit_words(model,replay['retained_word'],words,broader=True,deadline=start+7,contact_rule=a.contact_rule);r['broader_O_rows']=broad['broader_O_rows'];r['broader_scan_status']=broad['status'];summarize_rows(r);r['broader_O_comparisons_processed']=len(r['broader_O_rows']);r['broader_O_comparisons_requested']=len(words)**2
                r['broader_O_counterexample_details']=[{k:v for k,v in row.items() if k not in ['native','first_h','F_W_first_difference']} for row in r['broader_O_rows'] if any(row.get(gate) for gate in ['bare_root_antecedent','bare_selected_antecedent','protected_selected_antecedent']) and row.get('S_O_relation') in ['EQUAL','LATER']]
                r.pop('broader_O_rows');r['broader_quantifier']='native W fixed; donor P and comparison O range independently over complete catalog; not full histories/residuals'
                if broad['status']!='MEASURED':r['status']='UNKNOWN_PARTIAL_BROADER'
        out['status']='MEASURED' if all(r['status']=='MEASURED' for r in out['catalogs']) else 'UNKNOWN_PARTIAL'
    except (ValueError,AssertionError,TypeError,KeyError,TimeoutError) as e:out.update(status='UNKNOWN_EXCEPTION',error=str(e))
    finally:
        signal.alarm(0);out['cpu_seconds']=time.process_time()-start;out['source_after']=source_manifest()
        if not BOOT==before==out['source_after']:out['status']='INVALIDATED_SOURCE_CHANGE'
        a.out.parent.mkdir(parents=True,exist_ok=True);a.out.write_text(json.dumps(snapshot(out),sort_keys=True,indent=1)+'\n')
if __name__=='__main__':main()
