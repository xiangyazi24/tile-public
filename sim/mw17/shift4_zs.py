"""Explicit local SHIFT-4 completion with a declared typed portal.

Only T and the portal full type are identified outside the common prefix.
Private positive faces are compiled from the listed words; unused faces are
null by this completion's choice, not as an imposed source restriction.
The portal's additional N/S ports deliberately permit crossing the copied
boundary. No frozen-frame, complete-H or call-survival claim is implicit.
"""
import argparse
import json
from pathlib import Path
import sys
if __package__ in (None,''):
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]));__package__='sim.mw17'
from .east_preflight_zs2 import expand


def make_fixture():
    seed=((-4,6),'Seed')
    common=expand([[-3,6],[14,6],[14,0],[12,0],[12,4],[0,4],[0,0],
                   [1,0],[1,-1],[6,-1],[6,0],[7,0],[8,0]])
    old_tail=expand([[8,0],[8,1],[9,1],[9,-2],[15,-2],[15,20]])[1:]
    current_tail=expand([[8,0],[10,0],[10,2],[11,2],[11,-2],[5,-2],[5,-3],[18,-3],[18,20]])[1:]
    shared=[]
    for n,pos in enumerate(common):
        t='T' if pos in ((1,0),(7,0)) else 'Portal' if pos==(5,-1) else 'C'+str(n).zfill(3)
        shared.append((pos,t))
    O=shared+[(pos,'O'+str(n).zfill(3)) for n,pos in enumerate(old_tail)]
    P=shared+[(pos,'Portal' if pos==(11,-1) else 'P'+str(n).zfill(3)) for n,pos in enumerate(current_tail)]
    for name,A in (('O',O),('P',P)):
        if len({pos for pos,t in A})!=len(A):raise ValueError('selected '+name+' route repeats a position')
    names=list(dict.fromkeys([seed[1]]+[t for pos,t in O+P]));parent={(t,s):(t,s) for t in names for s in range(4)};used=set()
    def find(x):
        while parent[x]!=x:parent[x]=parent[parent[x]];x=parent[x]
        return x
    def union(a,b):
        a,b=find(a),find(b)
        if a!=b:parent[b]=a
    directions={(0,1):0,(1,0):1,(0,-1):2,(-1,0):3}
    for word in ([seed]+O,[seed]+P):
        for (p,t),(q,u) in zip(word,word[1:]):
            d=directions[q[0]-p[0],q[1]-p[1]];a,b=(t,d),(u,(d+2)%4)
            union(a,b);used.update((a,b))
    def node(A,pos):return next(n for n in A if n[0]==pos)
    named=[(('T',3),'a'),(('T',2),'s'),(('T',1),'e'),
           (('Portal',0),'portal-entry'),(('Portal',2),'portal-exit')]
    named += [((node(P,p)[1],1),'b') for p in ((10,-3),(16,-3))]
    labels={}
    for face,label in named:
        root=find(face)
        if root in labels and labels[root]!=label:raise ValueError('inconsistent required positive port identities')
        labels[root]=label;used.add(face)
    rows={t:[None]*4 for t in names};private=0
    for t in names:
        for s in range(4):
            if (t,s) not in used:continue
            root=find((t,s))
            if root not in labels:labels[root]='private-'+str(private).zfill(4);private+=1
            rows[t][s]=labels[root]
    K=len({tuple(r) for r in rows.values()})
    if K!=len(rows):raise ValueError('unexpected duplicate full rows in private completion')
    def index(A,pos):return next(n for n,node_ in enumerate(A) if node_[0]==pos)
    old_i,old_j=index(O,(0,0)),index(O,(6,0));pi,pj=index(P,(10,-3)),index(P,(16,-3))
    triples=lambda A:[[p[0],p[1],t] for p,t in A]
    return {'schema_version':'zs-local-full-table-v1','id':'SHIFT-4-TYPED-PORTAL','scope':'LOCAL_TAS_WITH_EXPLICIT_TYPED_PORTAL',
        'table_NESW':rows,'rank':{t:n for n,t in enumerate(names)},'seed':triples([seed]),'K':K,'m':2,'h':20,'ell2':-5,
        'zone':{'kind':'box','box':[-5,25,-5,20]},'frozen_MW17_frame':'NOT_SATISFIED_NOT_CLAIMED',
        'native_seed_parent':triples([seed])[0],'native_word':triples(O),'paths':{'O':triples(O),'P':triples(P)},
        'displayed_first_h_words':{'old':triples(O),'current':triples(P)},
        'designated_pairs':{'old':{'i':old_i,'j':old_j,'delta':[6,0]},'current':{'i':pi,'j':pj,'delta':[6,0]}},
        'selected_edge':[[[-3,6],shared[0][1]],[[-2,6],shared[1][1]]],
        'portal':{'native':[5,-1,'Portal'],'copy':[11,-1,'Portal'],'additional_positive_faces':['N','S'],
            'scope':'intentional same-fulltype copied-boundary contact, not a fresh/disjoint connector there'},
        'source':{'paper':'377-pro-S244.md section 7','paper_sha256':'6fffeba2c6f285a70c7163fc923746184c093933e3b3693c97b80ee5b31aaf1e',
            'source_constraints':'prescribed local coordinates/T/fulltype pair retained',
            'added_choices':'singleton seed, connector routes, finite box, and private unused portal N/S faces are this explicit completion'},
        'connector_waypoints':{'common':[[-3,6],[14,6],[14,0],[12,0],[12,4],[0,4],[0,0]],
            'old_tail':[[8,0],[8,1],[9,1],[9,-2],[15,-2],[15,20]],
            'current_tail':[[8,0],[10,0],[10,2],[11,2],[11,-2],[5,-2],[5,-3],[18,-3],[18,20]]},
        'claim_scope':'neither closed displayed-domain lists nor this full inventory alone imply actual-H completeness or confinement'}


def system(case):
    from . import harness
    return harness.from_json({'name':case['id'],'types':case['table_NESW'],'rank':case['rank'],
        'seed':{str(x)+','+str(y):t for x,y,t in case['seed']},'m':case['m'],'h':case['h'],
        'ell2':case['ell2'],'zone':case['zone']})


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--emit-fixture',required=True);a=p.parse_args();target=Path(a.emit_fixture)
    if target.exists():raise ValueError('refusing fixture overwrite')
    target.parent.mkdir(parents=True,exist_ok=True);target.write_text(json.dumps(make_fixture(),sort_keys=True,indent=2)+'\n')


if __name__=='__main__':main()
