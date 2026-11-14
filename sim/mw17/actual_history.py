"""All-seed-root local first-height catalog and fixed-call history diagnostics.

Completion concerns only first-h words inside the supplied zone. Zone-cut branches
are counted, never confinement evidence. No shared-prefix restriction is imposed.
"""
import argparse,hashlib,json,signal,subprocess,sys,time,gzip
from pathlib import Path
if __package__ in (None,''):
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]));__package__='sim.mw17'
def source_manifest():
    root=Path(__file__).resolve().parents[1]
    return {p:hashlib.sha256(Path(p).read_bytes()).hexdigest() for p in sorted(subprocess.check_output(['rg','--files',str(root),'-g','*.py'],text=True).splitlines())}
BOOT=source_manifest()
from . import engine,hosts,observe,history,ord2,shift4_zs,rep_choice_zo3 as choices,retained_crossing
from ..core import replay_literal,seed_audit
from ..results import snapshot,digest


def physical_key(S,word):
    return tuple((p,tuple(S.port(t,d) for d in 'NESW')) for p,t in word)


def local_first_height(S,*,node_cap=200000,seconds=10,max_words=2000):
    """Iterative exact DFS from every positive seed-neighbor type.

    Physically identical type aliases use the minimum-rank named representative;
    words are deduplicated by positions and FULL NESW rows, not type IDs. Multiple
    seed parents of one root are retained. Each DFS branch retains its occupied
    history, so a repeated typed-position state is never used as a quotient.
    Caps leave status UNKNOWN and never certify leastness of a partial catalog.
    """
    start=time.process_time();representatives={}
    for t in sorted(S.types,key=lambda t:(S.rank[t],t)):
        representatives.setdefault(tuple(S.types[t][d] for d in 'NESW'),t)
    canonical=lambda t:representatives[tuple(S.types[t][d] for d in 'NESW')]
    roots={};root_edges=0
    for parent,(p,t) in S.seed_starts():
        root_edges+=1;node=(p,canonical(t));roots.setdefault(node,[])
        if parent not in roots[node]:roots[node].append(parent)
    root_list=sorted(roots,key=lambda n:(n[0],S.rank[n[1]]));pending=list(reversed(root_list));path=[];used=set();stack=[];words=[];seen=set();nodes=0;zone_cuts=0;dead=0;status='COMPLETE_LOCAL_H';reason=None;first_zone_exit=None
    while pending or stack:
        if nodes>=node_cap or time.process_time()-start>=seconds or len(words)>=max_words:
            status='UNKNOWN_CAP';reason='nodes' if nodes>=node_cap else 'cpu_seconds' if time.process_time()-start>=seconds else 'words';break
        if not stack:
            n=pending.pop();path=[n];used={n[0]};stack=[None]
        if stack[-1] is None:
            nodes+=1;p,t=path[-1]
            if not S.inbox(p):
                if first_zone_exit is None:first_zone_exit={'path':list(path),'seed_parents':roots[path[0]]}
                zone_cuts+=1;stack[-1]=iter(())
            elif p[1]==S.h:
                key=physical_key(S,path)
                if key not in seen:seen.add(key);words.append({'path':list(path),'seed_parents':roots[path[0]]})
                stack[-1]=iter(())
            else:
                successors={(q,canonical(u)) for q,u in S.successors(path[-1]) if q not in S.seed and q not in used}
                if not successors:dead+=1
                stack[-1]=iter(sorted(successors,key=lambda n:(n[0],S.rank[n[1]])))
        n=next(stack[-1],None)
        if n is None:stack.pop();used.remove(path.pop()[0]);continue
        path.append(n);used.add(n[0]);stack.append(None)
    return {'status':status,'cap_reason':reason,'nodes':nodes,'word_count':len(words),'words':words,'root_edges':root_edges,'unique_roots':len(roots),'roots':[{'tile':n,'seed_parents':roots[n]} for n in root_list],'zone_cut_prefixes':zone_cuts,'first_zone_exit':first_zone_exit,'dead_ends':dead,'cpu_seconds':time.process_time()-start,'caps':{'nodes':node_cap,'cpu_seconds':seconds,'words':max_words},'scope':'ALL_ROOTS_COMPLETE_LOCAL_H only if status COMPLETE_LOCAL_H; no physical-H/confinement/frozen-frame claim','alias_policy':'full-row identity, minimum-rank representative','alias_classes_merged':len(getattr(S, 'aliases', S.types))-len(representatives)}


def ordered_catalog(S,census):
    if census['status']!='COMPLETE_LOCAL_H':return {'status':'UNKNOWN_INCOMPLETE_CATALOG'},[]
    missing=[n for n,r in enumerate(census['words']) if engine.ell_glue(r['path'],S.ell2) is None]
    if missing:return {'status':'UNKNOWN_PRINTED_ORDER_NO_ELL','missing_ell_indices':missing},[]
    try:items=engine.order_H(S,census['words'])
    except (ValueError,AssertionError) as e:return {'status':'UNKNOWN_PRINTED_ORDER','error':str(e)},[]
    return {'status':'COMPLETE_LOCAL_ORDER','indices':[n for n,A,g in items]},items



def one_fixed_call(S,D,index,word):
    pairs=engine.rep_pairs(S,word,S.m)[0];entry={'catalog_index':index,'REP_count':len(pairs),'pair':None,'certificate':None}
    if pairs:
        pair=min(pairs,key=lambda p:(p['j'],p['i']));cert,bound=history.lemma_510_bounded(S,D,word,pair);entry.update(pair=pair,certificate=cert,period_bound=bound)
    return entry

def census_control(model,*,call_seconds=30,checkpoint=lambda r:None,**caps):
    S=shift4_zs.system(model);seed=seed_audit(S.physical_system);native={n:{'native':hosts.native_validation(S,hosts._word(w)),'first_h':observe._first_h_membership(S,hosts._word(w))} for n,w in model['paths'].items()}
    initial={'id':model['id'],'model_sha256':digest(model),'seed_audit':seed,'seed_max_y':max(p[1] for p in S.seed),'seed_all_in_zone':all(S.inbox(p) for p in S.seed),'native':native}
    if not seed['seed_stable']:return dict(initial,status='REJECTED_UNSTABLE_SEED')
    if any(r['native']['status']!='MATCH' or r['first_h']['status']!='MATCH' for r in native.values()):return dict(initial,status='REJECTED_NATIVE_DECLARED_WORD')
    c=local_first_height(S,**caps);order,items=ordered_catalog(S,c);out=dict(initial,census=c,order=order,status='UNKNOWN_INCOMPLETE_CATALOG',scope='LOCAL_ONLY; first raw legal pair in (j,i) order is an operational fixed-call rule, never skip escapes/no-records')
    if order['status']!='COMPLETE_LOCAL_ORDER':return out
    D=[r['path'] for r in c['words']];named={n:hosts._word(A) for n,A in model['paths'].items()}
    out['named_ranks']={n:next((rank for rank,(_,A,g) in enumerate(items) if physical_key(S,A)==physical_key(S,W)),None) for n,W in named.items()}
    if not items:return dict(out,status='EMPTY_LOCAL_H')
    out['fixed_calls']=[];out['fixed_call_caps']={'cpu_seconds':call_seconds};start=time.process_time();D=tuple(D)
    for index,word,g in items:
        if time.process_time()-start>=call_seconds:return dict(out,status='UNKNOWN_FIXED_CALL_CPU_CAP')
        entry=one_fixed_call(S,D,index,word)
        out['fixed_calls'].append(entry);checkpoint(out)
        if entry['certificate'] and hosts.classify_call(entry['certificate'])=='CAPPED_UNKNOWN':return dict(out,status='UNKNOWN_FIXED_CALL_PERIOD_CAP')
    out['fixed_call_rule']='EVERY catalog word, first raw REP in (j,i) order; all calls computed before replay over the same immutable full catalog; no escape/noREP skipped'
    idx,W,g=items[0];first=out['fixed_calls'][0];out['actual_first']={'catalog_index':idx,'word':W,'native':hosts.native_validation(S,W),'ell':g,**first}
    if first['certificate'] is None:return dict(out,status='FIRST_WORD_NO_REP')
    cert=first['certificate'];klass=hosts.classify_call(cert)
    out['actual_first']['call_domain']='EXACT_ENUMERATED_COMPLETE_LOCAL_H'
    if klass.startswith('ESCAPE'):
        paid=choices.paid_escape(S,W,cert)
        return dict(out,status='FIRST_WORD_CONCLUSION1' if paid['status']=='MATCH' else 'UNKNOWN_ESCAPE_VALIDATION',paid_escape=paid)
    if not ord2.good(cert):return dict(out,status='FIRST_WORD_NOT_GOOD')
    replay=replay_literal(S.physical_system,cert['E']);out['first_replay']=replay
    if replay['stop'] and replay['stop']['action']=='NO_LEGAL_ATTACHMENT':return dict(out,status='UNKNOWN_INVALID_REPLAY')
    out['first_word_compatible_after_own_replay']=observe._compatible(S,replay['assembly'],W)
    if out['first_word_compatible_after_own_replay']:return dict(out,status='UNKNOWN_ENCLOSING_RECORD_DID_NOT_BLOCK_OWN_WORD')
    compatibles=[(n,A,g) for n,A,g in items if observe._compatible(S,replay['assembly'],A)]
    out['remaining_compatible_count']=len(compatibles);out['actual_next']=None if not compatibles else {'catalog_index':compatibles[0][0],'word':compatibles[0][1],'ell':compatibles[0][2],'fixed_call':next(c for c in out['fixed_calls'] if c['catalog_index']==compatibles[0][0])}
    out['named_compatibility_after_first']={n:{'compatible':observe._compatible(S,replay['assembly'],A),'first_wrong_tile':next(({'index':i,'requested':[p,t],'owner_type':replay['assembly'][p]} for i,(p,t) in enumerate(A) if p in replay['assembly'] and not observe._type_equal(S,t,replay['assembly'][p])),None)} for n,A in named.items()}
    if out['actual_next']:
        nc=out['actual_next']['fixed_call']['certificate']
        if nc is None:return dict(out,status='NEXT_COMPATIBLE_WORD_NO_REP')
        if hosts.classify_call(nc).startswith('ESCAPE'):
            paid=choices.paid_escape(S,out['actual_next']['word'],nc);out['actual_next']['paid_escape']=paid
            return dict(out,status='NEXT_COMPATIBLE_WORD_CONCLUSION1' if paid['status']=='MATCH' else 'UNKNOWN_ESCAPE_VALIDATION')
        if not ord2.good(nc):return dict(out,status='NEXT_COMPATIBLE_WORD_NOT_GOOD')
    return dict(out,status='MEASURED_COMPLETE_LOCAL_CONTROL',history_policy='SKIP actual least compatible; source-every-E is a separate policy')



def connected_seed_shield(model,protected_positions,*,max_seed_y=None):
    """Fill only the box-complement component touching original seed sites.

    A BFS spanning tree gives every fresh site one positive seed bond. Faces
    toward protected/unfilled sites remain null on fresh types. Original positive
    faces are never overwritten; original blank seed faces gain private bonds.
    This changes the local inventory/seed, never a frozen-frame completion.
    """
    import copy
    from collections import deque
    out=copy.deepcopy(model);S=shift4_zs.system(model)
    if S.box is None:raise ValueError('shield requires explicit finite box')
    protected={tuple(p) for p in protected_positions};seed=dict(S.seed)
    if protected.intersection(seed):raise ValueError('protected position is original seed')
    x0,x1,y0,y1=S.box;ceiling=S.h-1 if max_seed_y is None else max_seed_y
    if ceiling>=S.h:raise ValueError('shield seed must stay below first height')
    allowed={(x,y) for x in range(x0,x1+1) for y in range(y0,min(y1,ceiling)+1)}-protected
    if not set(seed)<=allowed:raise ValueError('original seed outside box/complement')
    table=out['table_NESW'];queue=deque(sorted(seed));visited=set(seed);parents={};assigned_original_blank={}
    for p in list(queue):
        if seed[p] not in table:raise ValueError('missing seed type')
    while queue:
        p=queue.popleft()
        for direction,(dx,dy) in engine.DIRS.items():
            q=(p[0]+dx,p[1]+dy)
            if q not in allowed or q in visited:continue
            visited.add(q);parents[q]=p;queue.append(q)
    for n,q in enumerate(parents):
        typ='SHIELD_'+str(n)
        if typ in table:raise ValueError('shield type name already exists')
        table[typ]=[None]*4;seed[q]=typ
    for n,(q,p) in enumerate(parents.items()):
        d='NESW'.index(engine.heading(p,q));opp=(d+2)%4;pt,qt=seed[p],seed[q]
        if (pt,d) in assigned_original_blank:raise ValueError('reused blank seed face needs conflicting private bond')
        glue=table[pt][d]
        if glue is None:
            key=(pt,d)
            if key in assigned_original_blank:raise ValueError('reused blank seed face needs conflicting private bond')
            glue='SHIELD_BOND_'+str(n)
            if any(glue in row for row in table.values()):raise ValueError('shield glue name collision')
            table[pt][d]=glue;assigned_original_blank[key]=(p,q)
        table[qt][opp]=glue
    for t,row in model['table_NESW'].items():
        for d,g in enumerate(row):
            if g is not None and table[t][d]!=g:raise AssertionError('original positive face changed')
    out.update(id=model['id']+'-seed-shield',seed=[[p[0],p[1],t] for p,t in sorted(seed.items())],K=len(table),rank={**model['rank'],**{t:len(model['rank'])+n for n,t in enumerate(t for t in table if t not in model['rank'])}},scope='LOCAL_ONLY seed-shield inventory; not frozen five-block-cross/frame/confinement')
    out['shield']={'max_seed_y':ceiling,'protected_positions':[list(p) for p in sorted(protected)],'added_seed_sites':len(parents),'flood_component_sites':len(visited),'tree_edges':[[list(p),list(q)] for q,p in parents.items()],'original_positive_faces_preserved':True,'scope':'BFS tree bonds; preserved original positive faces may create additional roots, audited by all-root census'}
    return out


def replay_certificate(cert):
    """Restore frozen JSON word positions without mutating the pinned input.

    An ESCAPE (Conclusion 1) certificate has no stored word E; it is returned
    unchanged so that fixed_record_action can dispatch it as CONCLUSION1.
    """
    if cert is None or 'E' not in cert:return cert
    return dict(cert,E=hosts._word(cert['E']))


def fixed_record_action(S,word,alpha,cert,*,skip=False):
    if skip and not observe._compatible(S,alpha,word):return 'SKIPPED_CONFLICT'
    if cert is None:return 'UNAVAILABLE_NO_REP'
    raw=hosts.classify_call(cert)
    if cert.get('leaf') == 'UNKNOWN' or raw=='CAPPED_UNKNOWN':return 'UNAVAILABLE_FIXED_CALL_CAP'
    if raw.startswith('ESCAPE'):return 'CONCLUSION1'
    if not ord2.good(cert):return 'UNAVAILABLE_GOOD_FIXED_RECORD'
    return 'REPLAY'


def replay_fixed_catalog(model,catalog,*,skip=False):
    """Chronology over a fully frozen catalog; no call or family search occurs.

    SKIP visits the first compatible original in fixed printed order. The other
    policy replays EVERY globally fixed good enclosing record, even if that
    original is blocked. Both stop on the first encountered absent/bad call;
    neither promotes a later record past that failed premise.
    """
    S=shift4_zs.system(model);words=[hosts._word(r['path']) for r in catalog['census']['words']];indices=catalog['order']['indices'];calls={c['catalog_index']:c for c in catalog['fixed_calls']};alpha=dict(S.seed);records=[];rows=[];named={n:physical_key(S,hosts._word(w)) for n,w in model['paths'].items()}
    out={'policy':'LEDGER_SKIP' if skip else 'SOURCE_EVERY_E','steps':rows,'status':'UNKNOWN_IN_PROGRESS','scope':'exact supplied full local catalog and frozen operational first(j,i) calls; no frozen frame/all-production confinement'}
    for rank,index in enumerate(indices):
        word=words[index];call=calls.get(index)
        if call is None:
            rows.append({'rank':rank,'catalog_index':index,'action':'UNAVAILABLE','reason':'missing fixed call record'})
            return dict(out,status='UNAVAILABLE',first_failed_rank=rank)
        cert=replay_certificate(call['certificate']);label='H'+str(rank);entry={'rank':rank,'catalog_index':index,'history_id':label,'named_words':[n for n,k in named.items() if k==physical_key(S,word)],'word':word,'pair':call['pair'],'REP_count':call['REP_count'],'leaf':None if cert is None else cert.get('leaf'),'compatible_before':observe._compatible(S,alpha,word)};rows.append(entry)
        action=fixed_record_action(S,word,alpha,cert,skip=skip);entry['action']=action
        if action=='SKIPPED_CONFLICT':continue
        if action!='REPLAY':
            entry.update(native=hosts.native_validation(S,word),first_h=observe._first_h_membership(S,word),selected_ell=engine.ell_glue(word,S.ell2))
            if action=='CONCLUSION1':
                entry['paid_escape']=choices.paid_escape(S,word,cert)
                if entry['paid_escape']['status']!='MATCH':action='UNKNOWN_ESCAPE_VALIDATION'
            return dict(out,status=action,first_failed_rank=rank,first_failed_word=word)
        before=alpha;replay=replay_literal(S.physical_system,cert['E'],initial=alpha);alpha=replay['assembly'];F=replay['retained_word'];entry.update(stored_tiles=len(cert['E']),retained_tiles=len(F),proper_replay=len(F)<len(cert['E']),stop=replay['stop'],word_compatible_after=observe._compatible(S,alpha,word),retained_word=F)
        meetings=retained_crossing.branch_meetings(S,cert['E'],cert['k'],replay,before,[(r['label'],r['replay']) for r in records]);entry['branch_meetings']=meetings
        for m in meetings['reached_meetings']:
            m['owner_membership_indices']=[{'history_id':r['label'],'indices':[n for n,(p,t) in enumerate(r['replay']['retained_word']) if p==m['tile'][0]]} for r in records if any(p==m['tile'][0] for p,t in r['replay']['retained_word'])]
        entry['old_P4_comparisons']=[]
        gp=engine.ell_glue(word,S.ell2)
        for old in records:
            if old['certificate']['leaf']!='P4':continue
            go=engine.ell_glue(old['word'],S.ell2);key_equal=gp is not None and go is not None and gp['y']==go['y'] and gp['sign']==go['sign'] and physical_key(S,word[gp['index']:gp['index']+2])==physical_key(S,old['word'][go['index']:go['index']+2])
            entry['old_P4_comparisons'].append({'old_history_id':old['label'],'old_named_words':old['named_words'],'old_proper_replay':old['proper'],'old_k':old['certificate']['k'],'same_selected_positioned_fulltile_key':key_equal,'fork':observe.aligned_geometric_fork(S,word,old['replay']['retained_word']) if key_equal else None})
        if replay['stop'] and replay['stop']['action']=='NO_LEGAL_ATTACHMENT':return dict(out,status='UNKNOWN_INVALID_REPLAY',first_failed_rank=rank)
        if meetings['seed_wrong_owner_invariant_violation']:return dict(out,status='UNKNOWN_STORED_WORD_SEED_CONTRADICTION',first_failed_rank=rank)
        if skip and entry['word_compatible_after']:return dict(out,status='UNKNOWN_OWN_WORD_REMAINS_COMPATIBLE',first_failed_rank=rank)
        records.append({'label':label,'word':word,'named_words':entry['named_words'],'certificate':cert,'replay':replay,'proper':entry['proper_replay']})
    return dict(out,status='COMPLETE_FROZEN_LOCAL_SCHEDULE')


def frozen_history_diagnostic(model,receipt):
    catalog=receipt['result']
    if catalog['census']['status']!='COMPLETE_LOCAL_H' or catalog['order']['status']!='COMPLETE_LOCAL_ORDER':raise ValueError('complete all-root catalog/order required')
    if catalog['model_sha256']!=digest(model):raise ValueError('catalog physical model identity mismatch')
    expected=set(catalog['order']['indices']);calls=catalog['fixed_calls']
    if len(calls)!=len(expected) or {c['catalog_index'] for c in calls}!=expected:raise ValueError('all frozen call entries required exactly once')
    counts={};leaves={};good=0
    for c in calls:
        cert=c['certificate'];kind='NO_REP' if cert is None else hosts.classify_call(cert);counts[kind]=counts.get(kind,0)+1
        if cert is not None:leaves[cert['leaf']]=leaves.get(cert['leaf'],0)+1;good+=int(ord2.good(cert))
    return {'id':model['id'],'frozen_call_count':len(calls),'classifications':counts,'leaves':leaves,'good_enclosing_calls':good,'policies':{name:replay_fixed_catalog(model,catalog,skip=skip) for name,skip in [('ledger_SKIP',True),('source_every_E',False)]},'status':'MEASURED_FROZEN_LOCAL_CHRONOLOGIES','scope':'same physical system; all raw calls reused unchanged, no fresh call/DFS; no complete Case3/frozen frame claim'}


def complete_pending_calls(model,receipt,*,seconds=10,checkpoint=lambda r:None):
    """Pay only missing frozen-call entries, preserving every settled record."""
    import copy
    out=copy.deepcopy(receipt['result']);S=shift4_zs.system(model)
    if out['model_sha256']!=digest(model) or out['census']['status']!='COMPLETE_LOCAL_H' or out['order']['status']!='COMPLETE_LOCAL_ORDER':raise ValueError('matching complete catalog/model required')
    order=out['order']['indices'];words=[hosts._word(r['path']) for r in out['census']['words']];D=tuple(words);settled=out['fixed_calls'];ids=[r['catalog_index'] for r in settled]
    if len(set(ids))!=len(ids) or not set(ids)<=set(order):raise ValueError('settled call IDs invalid/duplicate')
    for r in settled:
        index=r['catalog_index'];pair=r['pair'];cert=r['certificate']
        if pair is None:
            if r['REP_count']!=0 or cert is not None:raise ValueError('invalid settled noREP entry')
        elif cert is None or not 0<=pair['i']<pair['j']<len(words[index])-1 or (cert['i'],cert['j'])!=(pair['i'],pair['j']) or tuple(pair['delta'])!=engine.sub(words[index][pair['j']][0],words[index][pair['i']][0]):raise ValueError('settled pair/certificate/source identity mismatch')
    pins={r['catalog_index']:digest(r) for r in settled};pending=[n for n in order if n not in ids];out['resume']={'settled_count':len(settled),'pending_indices':pending,'settled_record_sha256':pins,'CPU_cap_seconds':seconds,'catalog_sha256':digest(D)};out['status']='UNKNOWN_RESUME_IN_PROGRESS';checkpoint(out)
    previous=signal.signal(signal.SIGPROF,lambda s,f:(_ for _ in ()).throw(TimeoutError('UNKNOWN_RESUME_CPU_CAP')));signal.setitimer(signal.ITIMER_PROF,seconds)
    try:
        for index in pending:
            settled.append(one_fixed_call(S,D,index,words[index]));checkpoint(out)
    finally:signal.setitimer(signal.ITIMER_PROF,0);signal.signal(signal.SIGPROF,previous)
    if any(digest(next(r for r in settled if r['catalog_index']==n))!=pin for n,pin in pins.items()):raise AssertionError('settled frozen record changed')
    byid={r['catalog_index']:r for r in settled};out['fixed_calls']=[byid[n] for n in order];out['status']='UNKNOWN_RESUMED_CALL_CAP' if any(r['certificate'] is not None and hosts.classify_call(r['certificate'])=='CAPPED_UNKNOWN' for r in settled) else 'COMPLETE_RESUMED_FIXED_CALLS';out['resume']['new_call_count']=len(pending)
    return out

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--host',type=Path,required=True);ap.add_argument('--out',type=Path,required=True);ap.add_argument('--catalog-receipt',type=Path);ap.add_argument('--catalog-sha256');ap.add_argument('--node-cap',type=int,default=200000);ap.add_argument('--resume-calls',action='store_true');ap.add_argument('--wall-seconds',type=int,default=90);a=ap.parse_args()
    if a.out.exists():raise ValueError('refusing overwrite')
    a.out.parent.mkdir(parents=True,exist_ok=True);before=source_manifest();model=json.loads(a.host.read_text());out={'HEAD':subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip(),'source_before_import':BOOT,'source_before':before,'host_sha256':hashlib.sha256(a.host.read_bytes()).hexdigest(),'status':'UNKNOWN_IN_PROGRESS'}
    signal.signal(signal.SIGALRM,lambda s,f:(_ for _ in ()).throw(TimeoutError('UNKNOWN_WALL_CAP')));signal.alarm(a.wall_seconds)
    def partial(r):
        out['result']=r;a.out.write_text(json.dumps(snapshot(out),sort_keys=True,indent=1)+'\n')
    try:
        if a.catalog_receipt:
            raw=a.catalog_receipt.read_bytes();raw=gzip.decompress(raw) if a.catalog_receipt.suffix=='.gz' else raw
            if hashlib.sha256(raw).hexdigest()!=a.catalog_sha256:raise ValueError('frozen catalog receipt pin mismatch')
            out['catalog_decoded_sha256']=a.catalog_sha256
            out['result']=complete_pending_calls(model,json.loads(raw),checkpoint=partial) if a.resume_calls else frozen_history_diagnostic(model,json.loads(raw))
        else:out['result']=census_control(model,node_cap=a.node_cap,checkpoint=partial)
        out['status']=out['result']['status']
    except (ValueError,AssertionError,KeyError,TypeError,TimeoutError) as e:out.update(status='UNKNOWN_EXCEPTION',error=str(e))
    finally:
        signal.alarm(0);out['source_after']=source_manifest()
        if not BOOT==before==out['source_after']:out['status']='INVALIDATED_SOURCE_CHANGE'
        a.out.write_text(json.dumps(snapshot(out),sort_keys=True,indent=1)+'\n')
if __name__=='__main__':main()
