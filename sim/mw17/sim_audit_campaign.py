"""Read-only independent campaign audit using maintained calls and core replay."""
import json,pathlib,copy,collections,time,signal
from .zone_pair_audit import measure_description,_signature
from .zone_admission import FlippedLZone,check_simple_path_zone_admission
from .zone_generators import physical_fingerprint
from . import harness,observe

def literal_first_contact_after_q(E, F, q):
 """Paper contact is positional, strictly after q; tile agreement is irrelevant."""
 positions={tuple(p) for p,t in F}
 return next((i for i,(p,t) in enumerate(E) if i>q and tuple(p) in positions),None)

def typed_suffix_length(S,A,B):
 a,b=_signature(S,A),_signature(S,B);n=0
 while n<min(len(a),len(b)) and a[-1-n]==b[-1-n]:n+=1
 return n

def analyze(row):
 S=harness.from_json(row['description']); words=[[(tuple(p),t) for p,t in a['word']] for a in row['actual_order']]
 records={a['item_pos']:[(tuple(p),t) for p,t in a['F']] for a in row['printed_schedule'].get('retained_records',[])}
 def suffix(A,B):
  a,b=_signature(S,A),_signature(S,B); n=0
  while n<min(len(a),len(b)) and a[-1-n]==b[-1-n]:n+=1
  return n
 out=[]
 for p in row['pairs']:
  if p['b_le_mu'] is not True:continue
  o,h=p['O_item_pos'],p['H_item_pos'];b=p['killer']['item_pos'];k=p['killer'];node=(tuple(k['position']),k['owner_type'])
  EH=next(c['certificate']['E'] for c in row['raw_calls'] if c['item_pos']==h); fpos=dict(records[o]); q=p['H_first_typed_fork']['q']
  literal_b=literal_first_contact_after_q(EH,records[o],q)
  alpha={tuple(at):t for at,t in row['printed_schedule']['final_alpha']}; final_hi=next((i for i,(at,t) in enumerate(words[h]) if at in alpha and not observe._type_equal(S,t,alpha[at])),None)
  kH=next(c['certificate']['k'] for c in row['raw_calls'] if c['item_pos']==h)
  out.append(dict(k_H=kH,first_final_conflict_H_index=final_hi,literal_first_contact_b_after_q=literal_b,O=o,H=h,B=b,b=p['b'],mu=p['mu_H'],H_live=p['H_live'],hi=k['native_index'],fork=p['H_first_typed_fork'],killer=k,
   suffix_B_native_H=suffix(words[b],words[h]),suffix_F_B_H=suffix(records[b],words[h]),suffix_F_O_H=suffix(records[o],words[h]),
   blocker_in_FB=node in records[b],blocker_in_FO=node in records[o],blocker_in_O_native=node in words[o],
   blocker_is_last_FB=node==records[b][-1],B_class=row['actual_order'][b]['visible_crossing'],H_class=row['actual_order'][h]['visible_crossing']))
 return out

def main():
 root=pathlib.Path(__file__).resolve().parents[2];out=root.parent/'campaign-audit';out.mkdir(exist_ok=True)
 sources=root/'sim/validation/n2-sim-zone-2/cluster/cluster-readback/out'
 jobs=[]
 for fn in sorted(sources.glob('zone-population.row*.json')):
  r=json.loads(fn.read_text())
  if r.get('admission',{}).get('status')=='YES': jobs.append((fn.stem,r['description']))
 for index,t,side,g in [(27,'__zc_x142_4',3,'__zc_b142_4'),(39,'__zc_x71_2',1,'__zc_b71_3')]:
  d=copy.deepcopy(json.loads((sources/f'zone-population.row-{index:03}.json').read_text())['description']);d['types'][t][side]=g;d.pop('mutation',None)
  jobs.insert(0,(f'reconstructed-base-m{d["m"]}',d))
 results=[]
 def expire(*_):raise TimeoutError('audit 45s case cap')
 signal.signal(signal.SIGALRM,expire)
 for name,d in jobs:
  tick=time.monotonic();signal.setitimer(signal.ITIMER_REAL,45)
  try:
   S=harness.from_json(d);a=check_simple_path_zone_admission(S.physical_system,FlippedLZone(d['m'],16),seconds=8,path_states_cap=200000);a['zone']={'m':d['m'],'N':16}
   r=measure_description(d,admission=a);(out/(name+'.json')).write_text(json.dumps(r,sort_keys=True));v=dict(name=name,physical_sha256=physical_fingerprint(d),admission=a['status'],counts=r['counts'],early=analyze(r),seconds=time.monotonic()-tick)
  except Exception as e:v=dict(name=name,error=str(e))
  finally:signal.setitimer(signal.ITIMER_REAL,0)
  results.append(v);(out/'audit-results.json').write_text(json.dumps(results,indent=2));print(json.dumps(v),flush=True)

def campaign(limit=290, restore_order=False, *, source_summary=None, corpus_directory=None, output_directory=None, cache_directory=None):
 from .zone_generators import candidate_stream
 from .zone_campaign import aggregate
 import itertools
 root=pathlib.Path(__file__).resolve().parents[2];out=pathlib.Path(output_directory) if output_directory else root.parent/'campaign-audit'/('campaign-order-restored' if restore_order else 'campaign-remeasure');out.mkdir(parents=True,exist_ok=True)
 cache={}
 from .n2_population import _hash
 if cache_directory:
  for f in pathlib.Path(cache_directory).glob('row*.json'):
   r=json.loads(f.read_text());cache[_hash(r['description'])]=f
 cold=root.parent/'campaign-audit'/'campaign-inputs';source_path=pathlib.Path(source_summary) if source_summary else cold/'zone-population-source.json';corpus=pathlib.Path(corpus_directory) if corpus_directory else cold/'corpus';source=json.loads(source_path.read_text());bases=[]
 for r in source['rows']:
  if r['admission_status']=='YES':bases.append(dict(description=json.loads((corpus/f'zone2-{r["index"]:03}.json').read_text()),provenance={'source_index':r['index']},_reachable_positions={}))
 if restore_order:
  for base in bases:
   d=base['description'];d['types']={t:d['types'][t] for t in sorted(d['types'],key=lambda t:d['rank'][t])}
 def expire(*_):raise TimeoutError('45s case cap')
 signal.signal(signal.SIGALRM,expire);rows=[]
 for i,c in enumerate(itertools.islice(candidate_stream(bases,seed=1729,mutation_rounds=1000000,random_count=1000000),limit)):
  tick=time.monotonic();d=c['description'];signal.setitimer(signal.ITIMER_REAL,45)
  try:
   cached=cache.get(_hash(d)) if restore_order else None
   if cached:
    r=json.loads(cached.read_text());a=r['admission'];r['description']=d;r['reused_exact_description_from']=str(cached)
   else:
    S=harness.from_json(d);a=check_simple_path_zone_admission(S.physical_system,FlippedLZone(d['m'],16),seconds=8,path_states_cap=200000);a['zone']={'m':d['m'],'N':16}
    r=measure_description(d,admission=a) if a['status']=='YES' else dict(description=d,admission=a,counts={})
   r.update(index=i,family=c['family'],physical_sha256=c['physical_sha256'],provenance=c['provenance'])
   (out/f'row-{i:06}.json').write_text(json.dumps(r,sort_keys=True))
   v=dict(index=i,family=c['family'],physical_sha256=c['physical_sha256'],admission={'status':a['status']},counts=r['counts'],early=analyze(r) if r.get('actual_order') else [],seconds=time.monotonic()-tick)
  except Exception as e:v=dict(index=i,family=c['family'],physical_sha256=c['physical_sha256'],admission={'status':'UNKNOWN'},counts={},error=str(e))
  finally:signal.setitimer(signal.ITIMER_REAL,0)
  rows.append(v);(out/'summary.json').write_text(json.dumps(dict(rows=rows,families=aggregate(rows)),indent=2));print(i,c['family'],v['counts'],flush=True)

def verify_saved(restore_order=False):
 import re
 root=pathlib.Path(__file__).resolve().parents[2];out=root.parent/'campaign-audit';folder=out/('campaign-order-restored' if restore_order else 'campaign-remeasure')
 expected=[]
 for line in (root.parent/'supplement/EARLYSTOP-BLOCKERS-1030.md').read_text().splitlines():
  a=[x.strip() for x in line.split('|')]
  if len(a)>15 and a[1].isdigit():expected.append(dict(index=int(a[1]),m=int(a[3]),O=int(a[4]),H=int(a[5]),B=int(a[6]),hi=int(a[8]),q=int(a[9]),k=int(a[10]),mu=int(a[11]),b=int(a[12])))
 measured=[];hashes=[];n=0;escape=[]
 for f in sorted(folder.glob('row-*.json')):
  r=json.loads(f.read_text());n+=1;hashes.append(r['physical_sha256'])
  if r['admission']['status']=='NO':escape.append(r['index'])
  if not r.get('actual_order'):continue
  for a in analyze(r):a.update(index=r['index'],m=r['description']['m']);measured.append(a)
 lookup={(r['index'],r['H']):r for r in expected};mismatch=[]
 for r in measured:
  e=lookup.get((r['index'],r['H']))
  if e is None or any(r[k]!=e[k] for k in ('m','O','H','B','hi','mu','b')) or r['fork']['q']!=e['q']:mismatch.append(dict(actual=r,expected=e))
 missing=[e for e in expected if e['index']<n and not any(r['index']==e['index'] and r['H']==e['H'] for r in measured)]
 summary=dict(rows=n,distinct_physical_hashes=len(set(hashes)),early_pairs=len(measured),early_systems=len(set(r['index'] for r in measured)),expected_table_pairs=len(expected),table_mismatches=mismatch,missing_expected=missing,
  early_by_m=dict(collections.Counter(r['m'] for r in measured)),early_classes=dict(collections.Counter(r['killer']['classification'] for r in measured)),
  all_hi_after_mu_k_q=all(r['hi']>max(r['mu'],r['k_H'],r['fork']['q']) for r in measured),all_first_final_hi=all(r['first_final_conflict_H_index']==r['hi'] for r in measured),all_third_B=all(r['O']<r['B']<r['H'] for r in measured),all_skipped=all(not r['H_live'] for r in measured),
  conflict_b_lt_mu=sum(r['b']<r['mu'] for r in measured),conflict_b_eq_mu=sum(r['b']==r['mu'] for r in measured),literal_b_lt_mu=sum(r['literal_first_contact_b_after_q']<r['mu'] for r in measured),
  all_native_suffix=all(r['suffix_B_native_H']>=2 for r in measured),all_carrier_suffix_zero=all(r['suffix_F_B_H']==r['suffix_F_O_H']==0 for r in measured),
  all_blocker_only_FB=all(r['blocker_in_FB'] and not r['blocker_in_FO'] and not r['blocker_in_O_native'] and r['blocker_is_last_FB'] for r in measured),admission_NO_indices=escape)
 (out/('restored-verified-counts.json' if restore_order else 'verified-counts.json')).write_text(json.dumps(summary,indent=2));(out/('restored-verified-early-pairs.json' if restore_order else 'verified-early-pairs.json')).write_text(json.dumps(measured,indent=2));return summary

def verify_escapes(restore_order=True):
 from ..core import validate_trace,replay_literal,validate_word
 root=pathlib.Path(__file__).resolve().parents[2];out=root.parent/'campaign-audit';folder=out/('campaign-order-restored' if restore_order else 'campaign-remeasure');checks=[]
 for f in sorted(folder.glob('row*.json')):
  row=json.loads(f.read_text())
  if row['admission']['status']!='NO':continue
  S=harness.from_json(row['description']).physical_system;exit=row['admission']['first_exit'];word=[(tuple(p),t) for p,t in exit['legal_trace']];zone=FlippedLZone(row['description']['m'],16)
  v=validate_trace(S,word);r=replay_literal(S,word)
  parents=[]
  if word:
   for at,t in S.seed.items():
    if sum(abs(a-b) for a,b in zip(at,word[0][0]))==1:
     try:
      w=validate_word(S,(at,t),word)
      if w['status']=='MATCH':parents.append(at)
     except ValueError:pass
  placement=exit['placement'];checks.append(dict(index=row['index'],family=row['family'],trace_status=v['status'],replay_stop=r['stop'],all_events_GROW=all(e['action']=='GROW' for e in r['events']),seed_stable=S.seed_validation['seed_stable'],seed_rooted_path_valid=bool(parents),parent_positions=parents,trace_length=len(word),last_equals_claim=word[-1]==(tuple(placement[0]),placement[1]),last_outside_zone=not zone(word[-1][0]),first_exit_is_last=all(zone(p) for p,t in word[:-1]),last_position=word[-1][0]))
 assert all(x['trace_status']=='MATCH' and x['replay_stop'] is None and x['all_events_GROW'] and x['seed_stable'] and x['seed_rooted_path_valid'] and x['last_equals_claim'] and x['last_outside_zone'] and x['first_exit_is_last'] for x in checks)
 (out/('restored-escape-verification.json' if restore_order else 'escape-verification.json')).write_text(json.dumps(checks,indent=2));return len(checks)


def cli():
 import argparse
 ap=argparse.ArgumentParser(description=__doc__)
 ap.add_argument('--source-summary',type=pathlib.Path,required=True)
 ap.add_argument('--corpus',type=pathlib.Path,required=True)
 ap.add_argument('--output',type=pathlib.Path,required=True)
 ap.add_argument('--cache',type=pathlib.Path)
 ap.add_argument('--restore-source-order',action='store_true')
 ap.add_argument('--limit',type=int,default=290)
 args=ap.parse_args()
 campaign(args.limit,args.restore_source_order,source_summary=args.source_summary,
          corpus_directory=args.corpus,output_directory=args.output,cache_directory=args.cache)
if __name__=='__main__':cli()
