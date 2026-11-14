"""All REP assignments, sharing equivalent literal replay states.

The target is strictly positive, same visible class, live H, inward first typed
fork on an installed retained carrier, and b <= mu_H. No pumped-branch filter.
Assignment coverage and geometric/frame admission are separate claims.
"""
import json
import math
import time

from ..core import replay_literal, validate_word
from . import engine, harness, observe, ord2, premises
from .n2_population import _word, first_fork
from .zone_admission import FlippedLZone, check_lemma58_pair
from .zone_pair_audit import _conflict, _printed_scan

_FIELDS = ('i','j','k','delta','eps','L','leaf','status','reason','E','Q','z') + ord2.GOOD_FIELDS


def _json(x):
    return json.loads(json.dumps(x, default=list))


def ok_call(call):
    c = call.get('certificate', {})
    return (call.get('status') == 'COMPLETE' and call.get('permitted') is True
            and ord2.good(c) and bool(c.get('E'))
            and call.get('direct_pair_check', {}).get('status') == 'YES')


def prepare(description, admission=None, *, census_cap=30000, box_periods=60,
            census_from_admission=False, pair_seconds=None):
    """Prepare every REP call; reject unverified zone admission before census.

    None census_cap means uncapped; callers must first supply a valid admitted
    zone certificate. The returned context holds Python objects; public results
    from exhaust/evaluate_system/premise_table are JSON serializable.
    census_from_admission reuses maintained independently checked certificate
    enumeration of the same physical H. pair_seconds bounds REP-domain and
    call preparation; unfinished domains are unavailable, never proved empty.
    """
    if census_cap is not None and census_cap <= 0:
        raise ValueError('census_cap must be positive or None')
    if pair_seconds is not None and pair_seconds<=0:
        raise ValueError('pair_seconds must be positive or None')
    d = harness.resolve(description)
    S = harness.from_json(d)
    ctx = dict(description=d, admission=admission, S=S, H={'complete':False,'members':[]},
               members=[], items=[], domains=[], calls={}, complete=False, reasons=[])
    ctx['doms'], ctx['table'] = ctx['domains'], ctx['calls']
    if not isinstance(admission,dict) or admission.get('status') != 'YES':
        ctx['reasons'].append('zone admission not verified')
        return ctx
    try:
        zone = FlippedLZone(d['m'], d['zone']['N'])
        ctx['zone'] = zone
        checked = premises.check_zone(S.physical_system, zone, admission or {}, h=S.h)
        ctx['zone_check'] = checked
        if checked['status'] != 'HOLDS':
            ctx['reasons'].append('zone admission not verified')
            return ctx
        if census_from_admission:
            certificate=premises._certificate(S.physical_system,zone,admission)
            exact=premises._exact_h(S.physical_system,zone,certificate)
            members=[dict(seed_parent=parent,path=list(word)) for word,parent in exact.items()]
            escapes=[]; dead=0; prefixes=len(certificate.get('nodes',[]))
            positions={p for member in members for p,t in member['path']}
            ctx['census_source']='maintained independently checked admission certificate: '+certificate['kind']
        else:
            members, escapes, dead, prefixes, positions = S.census(
                cap=float('inf') if census_cap is None else census_cap, stop_on_zone_exit=False)
            ctx['census_source']='engine.System.census'
        ctx['members'] = members
        ctx['H'] = dict(complete=True, status='COMPLETE', members=members,
                        count=len(members), prefixes=prefixes, positions=len(positions),
                        stop_on_zone_exit=False)
        for member in members:
            parent = member['seed_parent']
            if validate_word(S.physical_system, (parent,S.seed[parent]),member['path']).get('status') != 'MATCH':
                raise ValueError('native physical replay mismatch')
        ctx['items'] = engine.order_H(S,members)
        pair_deadline=None if pair_seconds is None else time.monotonic()+pair_seconds
        ctx['domains']=[]
        for pos,(_,P,_) in enumerate(ctx['items']):
            if pair_deadline is not None and time.monotonic()>=pair_deadline:
                ctx['domain_unavailable']=list(range(pos,len(ctx['items'])))
                ctx['domains'].extend([[] for _ in ctx['domain_unavailable']])
                ctx['reasons'].append('REP-domain time budget reached; remaining domains unavailable')
                break
            ctx['domains'].append(engine.rep_pairs(S,P,S.m)[0])
        ctx['doms'] = ctx['domains']
        paths = [m['path'] for m in members]
        for pos, ((hid,P,g),domain) in enumerate(zip(ctx['items'],ctx['domains'])):
            if not domain and pos not in ctx.get('domain_unavailable',[]):
                ctx['reasons'].append('empty REP domain at item '+str(pos))
            for pi,pair in enumerate(domain):
                if pair_deadline is not None and time.monotonic()>=pair_deadline:
                    raise TimeoutError('pair-call time budget reached; prepared calls retained')
                entry = dict(item_pos=pos, original_H_id=hid, pair_index=pi, pair=pair,
                             status='UNKNOWN', permitted=False)
                ctx['calls'][pos,pi] = entry
                try:
                    parent = members[hid]['seed_parent']
                    entry['direct_pair_check'] = check_lemma58_pair(
                        S.physical_system,P,pair['i'],pair['j'],zone,ell2=S.ell2,
                        relaxed_l=True,seed_parent=(parent,S.seed[parent]))
                    c = engine.lemma_510(S,paths,P,pair,g,box_periods=box_periods)
                    entry.update(certificate={k:c[k] for k in _FIELDS if k in c},
                                 status='UNKNOWN' if 'period bound' in c.get('reason','') else 'COMPLETE',
                                 permitted=ord2.good(c))
                except (ValueError,KeyError,TypeError,AssertionError,IndexError,RuntimeError) as exc:
                    entry['error'] = str(exc)
                if not ok_call(entry):
                    ctx['reasons'].append('unavailable pair call '+str((pos,pi)))
        ctx['complete'] = not ctx['reasons']
    except (ValueError,KeyError,TypeError,AssertionError,IndexError,RuntimeError,TimeoutError) as exc:
        ctx['reasons'].append(type(exc).__name__+': '+str(exc))
    return ctx


def _ctx(value, admission=None, **kw):
    return value if isinstance(value,dict) and 'S' in value else prepare(value,admission,**kw)


def raw_calls(ctx):
    return _json([ctx['calls'][k] for k in sorted(ctx['calls'])])


def premise_table(ctx, schedule=None):
    """Check all pair calls using covering full assignments (no duplicate H).

    Round r selects min(r, domain_size-1) at each native. Thus max(domain_size)
    ordinary premise tables cover every call without changing checker semantics.
    Order is checked against each actual selected replay schedule. The optional
    schedule argument is retained for API compatibility; schedules are regenerated.
    """
    domains=ctx['domains']
    count=max((len(d) for d in domains),default=1)
    if any(not d for d in domains) or not ctx.get('complete',False):
        count=max(count,1)
    from .premise_construction import check_e_construction, check_order
    tables=[]; vectors=[]
    for r in range(count):
        vec=[min(r,len(d)-1) if d else None for d in domains]
        selected=[ctx['calls'].get((p,pi),dict(item_pos=p)) for p,pi in enumerate(vec)]
        if all(pi is not None for pi in vec):
            actual_schedule=evaluate_system(ctx,vec)['schedule']
        else:
            actual_schedule={'status':'UNKNOWN','stages':[]}
        if not tables:
            current=premises.evaluate_system(ctx['description'],ctx.get('admission') or {},
                      ctx['H'],ctx['items'],selected,actual_schedule)
        else:
            current=dict(tables[0])
            S=ctx['S']; zone=ctx['zone']; physical=S.physical_system
            pair_check=premises.check_pairs(physical,zone,ctx['H'],ctx['items'],selected,ell2=S.ell2)
            verified_H=dict(ctx['H'],complete=current['complete-H']['status']=='HOLDS')
            current.update(pair=pair_check,
                ell=premises.check_ell(physical,zone,S.ell2,pair_check),
                arm=premises.check_arm(physical,zone,current['zone'],current['complete-H'],pair_check),
                **{'E-construction':check_e_construction(S,verified_H,ctx['items'],selected),
                   'order':check_order(S,verified_H,ctx['items'],actual_schedule)})
        tables.append(current)
        vectors.append(vec)
    out={}
    for name in tables[0]:
        values=[table[name] for table in tables]
        chosen=next((v for v in values if v['status']=='FAILS'),
                    next((v for v in values if v['status']=='RELAXED'),values[0]))
        out[name]=dict(chosen,all_pair_call_coverage=dict(
            complete=ctx.get('complete',False),assignment_vectors=vectors,
            selected_call_count=sum(len(d) for d in domains),
            checked_assignments=len(tables),all_assignment_combinations=False,
            scope='each pair call covered; schedule checks only at listed vectors',
            statuses=[v['status'] for v in values]))
    return _json(out)


def _observations(ctx, pos, alpha, carriers, pi, choices):
    S,items = ctx['S'],ctx['items']
    _,H,g = items[pos]
    if g['sign'] <= 0 or not observe._compatible(S,alpha,H):
        return []
    call = ctx['calls'].get((pos,pi),{})
    if not ok_call(call):
        return []
    EH = _word(call['certificate']['E'])
    mu = _conflict(S,EH,dict(H))
    rows = []
    for op,F in carriers.items():
        go = items[op][2]
        gf = engine.ell_glue(F,S.ell2)
        if not gf or (gf['y'],gf['sign']) != (go['y'],go['sign']) or (gf['y'],gf['sign']) != (g['y'],g['sign']):
            continue
        fork = first_fork(S,H,F,g['index'],gf['index'],g['sign'])
        if not fork['inward']:
            continue
        b = _conflict(S,EH,dict(F))
        rows.append(dict(O_item_pos=op,H_item_pos=pos,O=op,H=pos,hpi=pi,
                         choices=list(choices)+( [pi] ),H_live=True,positive=True,
                         inward=True,H_first_typed_fork=fork,carrier_visible_edge=gf,
                         b=b,mu_H=mu,mu=mu,b_le_mu=b is not None and mu is not None and b<=mu,
                         F=F,H_word=H,E_H=EH,alpha_before=sorted(alpha.items())))
    return rows


def _key(alpha, carriers):
    return (tuple(sorted(alpha.items())),tuple((p,tuple(F)) for p,F in sorted(carriers.items())))


def evaluate_system(value, assignment, *, skip=True, admission=None, **prepare_kw):
    """Replay one full assignment and expose stage geometry and selected calls."""
    ctx = _ctx(value,admission,**prepare_kw)
    if len(assignment) != len(ctx['items']):
        raise ValueError('assignment must have one pair index per native')
    for pi,domain in zip(assignment,ctx['domains']):
        if type(pi) is not int or not 0 <= pi < len(domain):
            raise ValueError('invalid pair index')
    S = ctx['S']; alpha = dict(S.seed); carriers={}; observations=[]; stages=[]
    reasons=list(ctx.get('reasons',[]))
    selected={p:ctx['calls'].get((p,pi),{}) for p,pi in enumerate(assignment)}
    for pos,(_,P,_) in enumerate(ctx['items']):
        observations.extend(_observations(ctx,pos,alpha,carriers,assignment[pos],assignment[:pos]))
        if skip and not observe._compatible(S,alpha,P):
            stages.append(dict(item_pos=pos,action='SKIP')); continue
        call=selected[pos]
        if not ok_call(call):
            reasons.append('unavailable live call at item '+str(pos)); break
        scan=replay_literal(S.physical_system,_word(call['certificate']['E']),initial=alpha)
        stages.append(dict(item_pos=pos,action='REPLAY',stop=scan['stop'],retained_word=scan['retained_word']))
        alpha=scan['assembly']; carriers[pos]=scan['retained_word']
        if scan['stop'] and scan['stop']['action']=='NO_LEGAL_ATTACHMENT':
            reasons.append('illegal replay at item '+str(pos)); break
    complete=not reasons and len(stages)==len(ctx['items'])
    blocked=[not observe._compatible(S,alpha,P) for _,P,_ in ctx['items']]
    schedule=dict(status='COMPLETE' if complete else 'UNKNOWN', stages=stages,
                  final_alpha=sorted(alpha.items()),blocked=blocked if complete else None,
                  survivors=[p for p,b in enumerate(blocked) if not b] if complete else [])
    # Preserve the maintained scan's richer conflict/killer records for skip mode.
    if skip and complete:
        schedule,_,_ = _printed_scan(S,ctx['items'],selected)
    return _json(dict(complete=complete,reasons=reasons,schedule=schedule,
                      observations=observations,survivors=[r for r in observations if r['b_le_mu']],
                      calls=list(selected.values())))


def exhaust(value, *, skip=True, admission=None, state_cap=20000, **prepare_kw):
    """Exhaust every pair assignment by exact state merging, with multiplicities.

    Each frontier state keeps an example prefix and the number of represented
    prefixes. Carrier words are included in its key: assembly alone is unsafe.
    Witness choices are prefixes through H, with arbitrary later pair choices.
    No failure or cap is interpreted as absence of a target.
    """
    if state_cap is not None and state_cap <= 0:
        raise ValueError('state_cap must be positive or None')
    ctx=_ctx(value,admission,**prepare_kw); S=ctx['S']
    reasons=list(ctx.get('reasons',[])); stats=[]; found=[]
    for pos,domain in enumerate(ctx['domains']):
        if not domain:
            reasons.append(('unavailable REP domain at item ' if pos in ctx.get('domain_unavailable',[])
                            else 'empty REP domain at item ')+str(pos))
    states={_key(S.seed,{}):(dict(S.seed),{},(),1)}
    transitions=0; reached=0
    for pos,(_,P,_) in enumerate(ctx['items']):
        new={}; capped=False
        for alpha,carriers,choices,multiplicity in states.values():
            for pi in range(len(ctx['domains'][pos])):
                rows=_observations(ctx,pos,alpha,carriers,pi,choices)
                found.extend(dict(r,prefix_multiplicity=multiplicity) for r in rows if r['b_le_mu'])
                if skip and not observe._compatible(S,alpha,P):
                    a2,c2=alpha,carriers
                else:
                    call=ctx['calls'].get((pos,pi),{})
                    if not ok_call(call):
                        reasons.append('unavailable pair call '+str((pos,pi))); continue
                    scan=replay_literal(S.physical_system,_word(call['certificate']['E']),initial=alpha)
                    if scan['stop'] and scan['stop']['action']=='NO_LEGAL_ATTACHMENT':
                        reasons.append('illegal replay '+str((pos,pi))); continue
                    a2=scan['assembly']; c2=dict(carriers); c2[pos]=scan['retained_word']
                transitions+=1
                key=_key(a2,c2)
                if key in new:
                    old=new[key]; new[key]=(*old[:3],old[3]+multiplicity)
                else:
                    new[key]=(a2,c2,choices+(pi,),multiplicity)
                if state_cap is not None and len(new)>state_cap:
                    reasons.append('state cap at item '+str(pos)); capped=True; break
            if capped: break
        states=new; reached=pos+1
        stats.append(dict(item_pos=pos,states=len(states),assignment_prefixes=sum(s[3] for s in states.values())))
        if capped: break
    total=(None if ctx.get('domain_unavailable') else math.prod(len(d) for d in ctx['domains']))
    complete=ctx.get('complete',False) and not reasons and reached==len(ctx['items'])
    if not ctx['items'] and not ctx.get('complete',False):
        total=None
    return _json(dict(schema='n2-pair-exhaust/1',complete=complete,
                      status='COMPLETE' if complete else 'INCOMPLETE',reasons=sorted(set(reasons)),
                      skip=skip,positive_only=True,require_pumped_carrier=False,
                      H_count=len(ctx['items']),activated=bool(ctx['items']),
                      assignment_count=total,completed_assignments=sum(s[3] for s in states.values()) if complete else 0,
                      frontier_states=len(states),transitions=transitions,stats=stats,
                      survivors=found,target_count=len(found),
                      target_exists=True if found else False if complete else None))
