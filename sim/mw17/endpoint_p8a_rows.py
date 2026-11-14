"""Finite endpoint/current-P8a construction attempts; all calls remain canonical.

The declared sender equalities compile ports, never select a Lemma call.
The 433 collar is retained as a source comparator; complete local catalogs and
all actual calls belong to complete_old_rows, not this constructor.
"""
import json
from pathlib import Path
from . import copied_period as cp, hosts, observe, shift4_zs

BASE = Path(__file__).resolve().parents[1] / 'fixtures/hosts/endpoint-collar/433-C1c.json'


def endpoint_host(tower=12):
    """Three fixed backward-collision variants, tower x=12,13,14.

    Old collar: (4,0)->(7,0), endpoint (9,0). New current pair is
    (4,0)->(10,-2), displacement (6,-2). P turns south from the first
    copied receiver (11,-2), a priority candidate against the east pump.
    Translating the tail back visits the original P beyond i; these contacts
    do NOT stop GROW. At tower=12/13 the later translated request (6/7,1)
    hits an inherited seed tile. Tower=14 retains a possible escape control.
    This is a construction intention, not a claimed actual/canonical leaf.
    """
    if tower not in (12,13,14):
        raise ValueError('only the three frozen recipes are supported')
    base=json.loads(BASE.read_text())
    O=hosts._word(base['paths']['O'])
    prefix=hosts._word(base['paths']['P'])[:13]
    cells=cp.expand([(9,-1),(7,-1),(7,-2),(10,-2),(11,-2),(11,-3),(tower,-3),(tower,5)])
    tail=cp.word(cells,'P%d_' % tower)
    tail=[(p,'C' if p==(11,-2) else t) for p,t in tail]
    P=prefix+tail
    # The source comparator's two terminal blockers are not part of this model.
    seed=[n for n in hosts._word(base['seed']) if n[0] not in ((11,5),(12,5))]
    extra=cp.expand([(-4,-1),(-4,-4),(15,-4),(15,-3)])
    seed+=cp.word(extra,'ExtraSeed')
    indices={p:n for n,(p,t) in enumerate(seed)}
    bonds=[(n,indices[q]) for n,(p,t) in enumerate(seed) for q in ((p[0]+1,p[1]),(p[0],p[1]+1)) if q in indices]
    frame={k:base[k] for k in ('m','h','ell2')}
    frame['zone']={'kind':'box','box':[-4,16,-4,6]}
    return cp.compile_host('460-P%d' % tower,{'O':O,'P':P},{'O':0,'P':0},seed,bonds,frame,
        {'old':('O',(4,0),(7,0)),'current':('P',(4,0),(10,-2))},designate=False,
        design={'source_comparator':'433-C1c','fixed_tower_x':tower,
          'intended_endpoint':[9,0],'intended_current_senders':[[4,0],[10,-2]],
          'backward_full_P_contact_not_GROW_stop':[tower-6,0],
          'intended_backward_seed_stop':([tower-6,1] if tower in (12,13) else None),
          'seed_scope':'Connected explicit local seed; inherited cap y=6 exceeds h=5; frozen frame NOT supplied',
          'construction_intentions_are_not_call_results':True},
        provenance={'source':'sim/fixtures/hosts/endpoint-collar/433-C1c.json',
          'task':'460 row P; canonical first(j,i), no designated-call substitution'},
        scope='LOCAL_ONLY explicit endpoint/P8a attempt; no physical H, frozen frame or confinement claim')


def native_fields(model):
    S=shift4_zs.system(model)
    return {name:{'native':hosts.native_validation(S,hosts._word(A)),
                  'first_h':observe._first_h_membership(S,hosts._word(A))}
            for name,A in model['paths'].items()}
