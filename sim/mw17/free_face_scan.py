"""Bounded tau-one escape descendants of free faces of fixed displayed assemblies.

An escaping descendant has a positive ancestry path from its first face: other
branches cannot enable a temperature-one attachment. We enumerate simple paths
with their entire new occupied history retained. BLOCKED means this finite
path search exhausted, not that the full system's assembly closure was computed.
"""
import argparse
from collections import deque
import hashlib
import json
from pathlib import Path
import sys
import time

if __package__ in (None,''):
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from sim.core import replay_literal
from sim.mw17 import hosts,harness
from sim.results import digest


def scan_free_faces(S,displayed_words,*,node_cap=50000,total_node_cap=500000,
                    depth_cap=6000,seconds=500,max_witnesses=10,checkpoint=None,history_entry_cap=8000000):
    """Return exact face dispositions or explicit finite-cap UNKNOWNs.

    Face identity is (deduplicated displayed host, source position, direction).
    Seed tiles are included. Equal positioned E/F bases share one host with all
    input labels retained. Top in-zone frontier is UNKNOWN, never BLOCKED.
    checkpoint, if supplied, receives this same partial receipt after each face.
    """
    if S.physical_system.temperature!=1:raise ValueError('scan requires temperature one')
    if any(type(n) is not int or n<=0 for n in (node_cap,total_node_cap,depth_cap)):
        raise ValueError('positive integer search caps required')
    bases=[];lookup={}
    for label,word in displayed_words.items():
        word=hosts._word(word);check=replay_literal(S.physical_system,word)
        if len(check['retained_word'])!=len(word):raise ValueError('displayed base not seed-producible: '+label)
        base=dict(S.seed);base.update(word);key=tuple(sorted(base.items()))
        if key in lookup:bases[lookup[key]]['labels'].append(label);continue
        lookup[key]=len(bases);bases.append({'labels':[label],'word':word,'assembly':base,'sha256':digest(word)})
    max_height=max((p[1] for b in bases for p in b['assembly']),default=max(p[1] for p in S.seed))
    y_bound=max_height+1;started=time.process_time();total=0;witnesses=0
    result={'scope':'tau1 positive ancestry-path descendants of each fixed fullseed+displayed assembly',
        'physical_system_sha256':hosts.semantic_hash(S.physical_system),
        'top_bound':y_bound,'top_rule':'fresh in-zone frontier above top_bound => UNKNOWN',
        'caps':{'per_face_states':node_cap,'total_states':total_node_cap,'path_tiles':depth_cap,'CPU_seconds':seconds,
                'per_face_occupied_history_entries':history_entry_cap},
        'bases':[{'labels':b['labels'],'word_sha256':b['sha256'],'word_tiles':len(b['word']),
                  'assembly_sites':len(b['assembly'])} for b in bases],
        'faces':[],'counts':{},'complete_face_scan':False}
    result['faces_total']=sum(1 for b in bases for pos,t in b['assembly'].items()
        for d,step in enumerate(S.physical_system.axes)
        if S.physical_system.types[t].faces[d] is not None and S.physical_system.types[t].faces[d].strength>0
        and tuple(x+v for x,v in zip(pos,step)) not in b['assembly'])
    def finish_counts():
        counts={k:sum(r['status']==k for r in result['faces']) for k in ('ESCAPE','BLOCKED','UNKNOWN')}
        result.update(counts=counts,faces_measured=len(result['faces']),expanded_states=total,
                      faces_pending=result['faces_total']-len(result['faces']),
                      escaping_face_count_scope='EXACT' if not counts['UNKNOWN'] and len(result['faces'])==result['faces_total'] else 'LOWER_BOUND',
                      cpu_seconds=time.process_time()-started)
    for host,b in enumerate(bases):
        base=b['assembly'];baseword=b['word']
        for pos,t in sorted(base.items()):
            for direction,step in enumerate(S.physical_system.axes):
                port=S.physical_system.types[t].faces[direction]
                target=tuple(x+d for x,d in zip(pos,step))
                if target in base or port is None or port.strength<=0:continue
                row={'host':host,'labels':b['labels'],'source_position':pos,'source_type':t,
                     'direction':'NESW'[direction],'target_position':target,
                     'port':{'label':port.label,'strength':port.strength},'status':'UNKNOWN',
                     'expanded_states':0,'pending_states':0,'truncations':[]}
                queue=deque();seen=set();truncated=set();answer=None;history_entries=0
                starts=[node for node in S.successors((pos,t)) if node[0]==target]
                for node in starts:
                    path=(node,);key=(frozenset(path),node)
                    if key not in seen:seen.add(key);queue.append(path);history_entries+=1
                while queue:
                    if total>=total_node_cap or time.process_time()-started>=seconds:
                        truncated.add('GLOBAL_RESOURCE_CAP');break
                    if row['expanded_states']>=node_cap:
                        truncated.add('FACE_STATE_CAP');break
                    path=queue.popleft();row['expanded_states']+=1;total+=1
                    here=path[-1][0]
                    if not S.inbox(here):answer=path;break
                    if here[1]>y_bound:truncated.add('IN_ZONE_TOP_FRONTIER');continue
                    used={p for p,u in path}
                    for node in S.successors(path[-1]):
                        q,u=node
                        if q in base or q in used:continue
                        if len(path)>=depth_cap:truncated.add('PATH_DEPTH_CAP');continue
                        if history_entries+len(path)+1>history_entry_cap:
                            truncated.add('OCCUPIED_HISTORY_MEMORY_BUDGET');continue
                        nextpath=path+(node,);key=(frozenset(nextpath),node)
                        if key not in seen:seen.add(key);queue.append(nextpath);history_entries+=len(nextpath)
                row['pending_states']=len(queue);row['truncations']=sorted(truncated)
                if answer is not None:
                    # Full original-seed production validation; base is not an
                    # invented replacement seed. This also checks every birth.
                    checked=replay_literal(S.physical_system,baseword+list(answer))
                    if len(checked['retained_word'])!=len(baseword)+len(answer):
                        raise ValueError('escape ancestry failed fullseed replay')
                    row.update(status='ESCAPE',first_outside=answer[-1],new_tiles=len(answer),
                        witness_sha256=digest(answer),witness_validation='MATCH',
                        witness_order='BFS shortest continuation in explored bounded search; not unique or min-lex',
                        unrestricted_shortest_certified=not truncated,
                        witness_base={'host':host,'word_sha256':b['sha256'],'labels':b['labels']})
                    if witnesses<max_witnesses:row['new_tile_path']=answer;witnesses+=1
                elif not truncated:row['status']='BLOCKED'
                result['faces'].append(row);finish_counts()
                if checkpoint is not None:checkpoint(result)
    result['complete_face_scan']=all(r['status']!='UNKNOWN' for r in result['faces'])
    finish_counts()
    if checkpoint is not None:checkpoint(result)
    return result


def scan_fixture(case,**kwargs):
    """Literal table adapter; words stay separate fixed bases except exact E/F dedup."""
    S=harness.from_json(hosts._description(case));words=dict(case['displayed_first_h_words'])
    for key in ('retained_reference_E','retained_word_F','retained_reference_F'):
        if key in case:words[key]=case[key]
    return scan_free_faces(S,words,**kwargs)


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--fixture',required=True);p.add_argument('--out',required=True)
    p.add_argument('--seconds',type=float,default=500);p.add_argument('--node-cap',type=int,default=50000)
    p.add_argument('--total-node-cap',type=int,default=500000);p.add_argument('--depth-cap',type=int,default=6000)
    a=p.parse_args();target=Path(a.out)
    if target.exists():raise ValueError('refusing existing scan output')
    data=Path(a.fixture).read_bytes();case=json.loads(data)
    def save(result):
        target.write_text(json.dumps(dict(result,fixture_sha256=hashlib.sha256(data).hexdigest(),
            scanner_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()),sort_keys=True)+'\n')
    scan_fixture(case,node_cap=a.node_cap,total_node_cap=a.total_node_cap,
                 depth_cap=a.depth_cap,seconds=a.seconds,checkpoint=save)


if __name__=='__main__':main()
