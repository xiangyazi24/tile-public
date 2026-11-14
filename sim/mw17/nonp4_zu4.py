"""Exact source-template gaps plus reused maintained non-P4 collar evidence.

The zu fifth-control's fully searched finite-domain calls are PINNED INPUTS,
not new call executions. Only literal source maps and shared-core schedule
replays are checked here. Its displacement6 is not the source templates'4.
"""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys
if __package__ in (None,''):
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]));__package__='sim.mw17'
from . import engine,hosts,observe,ord2,shift4_zs,shift4_audit_zs as audit
from ..core import replay_literal
from ..results import digest,snapshot


def word(raw):return [(tuple(p),t) for p,t in raw]


def decoded_input(raw,compressed,sha256):
    data=raw if raw is not None else gzip.decompress(compressed)
    if hashlib.sha256(data).hexdigest()!=sha256:raise ValueError('accepted fifth receipt pin mismatch')
    return data


def load_pinned(root,pin):
    path=Path(root)/pin['path']
    return decoded_input(path.read_bytes(),None,pin['sha256']) if path.exists() else decoded_input(None,Path(str(path)+'.gz').read_bytes(),pin['sha256'])


def native_owner_obstruction(record):
    checks={k:record.get(k) is True for k in ('old_native_owner_at_i_plus_one','required_f_le_i',
        'required_aligned_through_fork','required_delta_minus_one_ge_KO_plus_one','required_postfork_current_cutoff','required_P_avoids_owner')}
    checks['old_P8a']=record.get('old_leaf')=='P8a'
    return {'status':'UNREALIZABLE_REQUIRED_ALIGNED_NATIVE_OWNER' if all(checks.values()) else 'NOT_EXCLUDED_BY_THIS_LEMMA',
        'checks':checks,'proof':['kO=i; KO=p+(i-f)',
            'old F[i+1]=X[i+1]=A@z and alignment gives P[KO+1]=A@z',
            'KO+1<=delta-1<=kP, so z belongs to native current enclosing prefix',
            'P avoiding z contradicts this; a later unequal request also violates positive simple enclosing-word prefix'],
        'scope':'conditional combined alignment/cutoff premises only; no exclusion of generic old-P8a native collars'}


def collar(S,c,domain):
    if c.get('leaf') not in ('P8a','P9'):return {'status':'NOT_APPLICABLE','rows':[]}
    backwards=c['leaf']=='P8a';B=word(c['A_R'] if backwards else c['A_S']);E=word(c['E']);Q=word(c['Q'])
    b,k=(c['j'],c['i']) if backwards else (c['i'],c['j']);delta=tuple(c['delta']);shift=tuple(-x for x in delta) if backwards else delta
    ids=[name for name,A in domain.items() if A==B];rows=[]
    for m in range(k+1,len(E)):
        u=b+m-k
        valid=u<len(B) and E[m][0]==engine.add(B[u][0],shift) and observe._type_equal(S,E[m][1],B[u][1])
        inQ=u<len(Q) and B[u][0]==Q[u][0] and observe._type_equal(S,B[u][1],Q[u][1])
        rows.append({'E_index':m,'stored':E[m],'source_index':u,'source':B[u] if u<len(B) else None,
            'mapping_matches':valid,'source_part':'Q_COLLAR' if inQ and (not backwards or u<=c['r']) else 'EXTERNAL_SELECTED_WITNESS',
            'native_current_position':any(p==E[m][0] and observe._type_equal(S,t,E[m][1]) for p,t in word(c['A']))})
    return {'status':'MATCH' if ids and all(r['mapping_matches'] for r in rows) else 'MISMATCH',
        'leaf':c['leaf'],'actual_cutoff':c['k'],'delta':delta,'selected_witness_ids':ids,
        'source_kind':'SELECTED_P5_MAXIMUM' if backwards else 'SELECTED_P8B_WITNESS',
        'P5_departure_r':c.get('r'),'P8b_departure_b':c.get('b'),'W_stop':c.get('W_stop'),'E_stop':c.get('E_stop'),
        'selection_authority':'accepted full finite-domain maintained call, not re-searched here','rows':rows}


def installed_sources(S,source_rows,alpha,records):
    rows=[]
    for r in source_rows:
        node=r['source']
        if node is None:rows.append({'source_index':r['source_index'],'status':'UNSUPPLIED'});continue
        p,t=node;present=p in alpha;matching=present and observe._type_equal(S,alpha[p],t)
        owners=[{'word':name,'F_index':n} for name,F in records for n,(q,u) in enumerate(F) if q==p and observe._type_equal(S,u,t)]
        rows.append({'source_index':r['source_index'],'source':node,'source_part':r['source_part'],
            'status':'INSTALLED_MATCH' if matching else 'INSTALLED_WRONG_TYPE' if present else 'ABSENT',
            'owner_type':alpha.get(p),'seed_member':p in S.seed,'record_installers':owners})
    return rows


def control(receipt):
    raw=receipt['attempts'][4];S=shift4_zs.system(raw['model']);domain={k:word(v) for k,v in raw['installed_H']['words'].items()}
    # close() initializes O/P, then appends monotonically numbered C labels.
    input_order=['O','P']+sorted((k for k in domain if k not in ('O','P')),key=lambda k:int(k[1:]))
    domain={k:domain[k] for k in input_order};ordered=[input_order[n] for n,P,g in engine.order_H(S,[{'path':P} for P in domain.values()])]
    catalogs=raw['closed_calls'];calls={};counts={};matches=[]
    for label,entry in catalogs.items():
        if not entry['complete'] or entry['catalog_size']!=len(entry['calls']):raise ValueError('unsettled accepted catalog')
        if entry.get('six_catalog_comparison',{}).get('status')!='MATCH':raise ValueError('accepted six/REP catalog mismatch')
        for index,row in enumerate(entry['calls']):
            c=row['certificate'];kind=c['leaf'];counts[kind]=counts.get(kind,0)+1
            if row['status']!='MEASURED':raise ValueError('accepted call not measured')
            key=label+':'+str(index)
            if kind in ('P8a','P9'):
                result=collar(S,c,domain);calls[key]=result;matches.append(result['status']=='MATCH')
    if counts!={'P4':4,'P8a':11}:raise ValueError('accepted call leaf census changed')
    policies={}
    for policy,saved in raw['policies'].items():
        alpha=dict(S.seed);records=[];stages=[];source_checks=[]
        for label in ordered:
            P=domain[label];blocked=not observe._compatible(S,alpha,P)
            for index,crow in enumerate(catalogs[label]['calls']):
                key=label+':'+str(index)
                if key in calls:
                    source_checks.append({'at_word':label,'call_id':key,'stage_action':'SKIP_BLOCKED' if blocked else 'COMPATIBLE_BEFORE_REPLAY',
                        'alpha_sha256':digest(alpha),'source_rows':installed_sources(S,calls[key]['rows'],alpha,records),
                        'witness_order_positions':{name:ordered.index(name) for name in calls[key]['selected_witness_ids']},
                        'current_order_position':ordered.index(label)})
            if blocked:stages.append({'word':label,'action':'SKIP_BLOCKED'});continue
            chosen=audit.choose_good(catalogs[label]['calls'],policy)
            if chosen is None:raise ValueError('saved control schedule cannot advance')
            c=chosen['certificate'];replay=replay_literal(S.physical_system,word(c['E']),initial=alpha)
            if replay['stop'] is not None and replay['stop']['action']=='NO_LEGAL_ATTACHMENT':raise ValueError('invalid control replay')
            F=replay['retained_word'];alpha=replay['assembly'];records.append((label,F))
            stages.append({'word':label,'action':'REPLAY','pair':chosen['pair'],'leaf':c['leaf'],'strict':len(F)<len(c['E']),
                'current_compatible_after':observe._compatible(S,alpha,P),'retained_tiles':len(F),'retained_sha256':digest(F),'stop':replay['stop']})
            if stages[-1]['strict'] and stages[-1]['current_compatible_after']:raise ValueError('saved blocking schedule unexpectedly unresolved')
        same=stages==saved['stages'];matches.append(same)
        policies[policy]={'saved_stages_match':same,'stages':stages,'source_installation_before_each_word':source_checks,
            'scope':'one frozen finite-domain schedule, not complete actual H'}
    return {'status':'MATCH' if all(matches) else 'MISMATCH','control_name':'zu fifth-control; NOT exact Delta4 source templates',
        'input_call_domain_order':input_order,'actual_ORD2_order':ordered,'listed_domain_size':len(domain),
        'accepted_full_catalog_counts':counts,'raw_call_searches_executed_here':0,'proper_P9_calls_in_this_control':0,
        'source_collar_calls':calls,'policy_replays':policies,'complete_actual_H':False}


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--out',required=True);a=p.parse_args();root=Path(__file__).resolve().parents[2]
    specpath=root/'sim/fixtures/hosts/nonp4_constraints_zu4.json';spec=json.loads(specpath.read_text());pin=spec['fifth_control_receipt'];data=load_pinned(root,pin)
    receipt=json.loads(data)
    if receipt['source_commit']!=pin['source_commit']:raise ValueError('accepted source pin mismatch')
    rows=[]
    for record in spec['records']:
        row={'id':record['id'],'status':'UNREALIZED_INPUT_SCAFFOLD','actual_leaf':'UNSUPPLIED','complete_raw_words':'UNSUPPLIED',
            'full_table_seed_pair_H':'UNSUPPLIED','selected_witness_membership_order_installation':'UNSUPPLIED'}
        if record['id']=='P8A-NATIVE-OWNER-4':row.update(status=native_owner_obstruction(record)['status'],conditional_obstruction=native_owner_obstruction(record))
        rows.append(row)
    result={'status':'UNKNOWN_EXACT_TEMPLATES_UNREALIZED','source':spec['source'],'source_rows':rows,
        'actual_control':control(receipt),'accepted_input':pin,'D8_constructor_audit':spec['D8_constructor_audit'],
        'source_commit':subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip(),
        'driver_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'spec_sha256':hashlib.sha256(specpath.read_bytes()).hexdigest()}
    target=Path(a.out)
    if target.exists():raise ValueError('refusing receipt overwrite')
    target.parent.mkdir(parents=True,exist_ok=True);target.write_text(json.dumps(snapshot(result),sort_keys=True,indent=2)+'\n')


if __name__=='__main__':main()
