"""Maintained literal SIM-E generators; no closure or history claims.

Sources: 203 N2 fixed-base family and 309 §§1–6 at plan commit
0b14af0fe3c73eba2c8afe67d7af4ef94da8c94f. Blank is null. All generated
glues have strength one. Recipes describe target geometry, never forced ORD2.
"""
import copy
import itertools

from . import harness

SOURCE_PIN = '0b14af0fe3c73eba2c8afe67d7af4ef94da8c94f'


def _row(*faces):
    # This module's literal source tables explicitly use numeric zero as blank.
    return [None if f == 0 else str(f) for f in faces]


def _finish(d, *, recipe, geometry=None):
    d = copy.deepcopy(d)
    identity = harness.full_row_identity(d)
    if not identity['injective']:
        raise ValueError('generator must resolve duplicate rows explicitly: ' + repr(identity))
    K, m = identity['distinct_full_rows'], d.get('m', 2)
    values = harness.plan_values(K, m)
    d.update(plan=True, K_final=K, h=values['h'], ell2=values['ell2'])
    d['zone'] = {'kind': 'flippedL', 'm': m, 'N': values['N']}
    d['true_zone'] = dict(d['zone'])
    d.setdefault('rank', {t: i for i, t in enumerate(d['types'])})
    d['generator'] = {'recipe': recipe, 'source_pin': SOURCE_PIN,
                      'K_preview': None, 'K_final': K,
                      'history_status': 'UNSUPPLIED', 'closure_status': 'NOT_RUN',
                      'seed_contract': 'full stable seed within five-block cross',
                      'geometry': geometry or {},
                      'scope': 'literal table/seed candidate; no forced history or confinement claim'}
    return d


def host_185(m=2):
    rows = {
        'H0': (0,1,6,0), 'H1': (0,2,0,1), 'H2': (0,3,0,2), 'H3': (0,0,4,3),
        'Q0': (6,7,0,0), 'Q1': (0,8,0,7), 'Q2': (0,0,5,8), 'P_end': (5,0,0,10),
        'S0': (14,9,15,0), 'S1': (0,10,0,9), 'V_end': (0,0,0,10),
        'W0': (11,16,0,0), 'W1': (12,0,11,0), 'W2': (13,0,12,0),
        'W3': (0,0,13,0), 'q': (4,0,14,0), 'seed': (15,0,0,16),
    }
    d = {'name': 'X185', 'm': m, 'types': {t: _row(*r) for t, r in rows.items()},
         'seed': {'0,-1': 'W0', '0,0': 'W1', '0,1': 'W2', '0,2': 'W3', '1,-1': 'seed'}}
    return _finish(d, recipe='185-fixed-host')


def host_201(m=2):
    rows = {
        'Seed':(0,'r',0,0), 'Run':(0,'r',0,'r'), 'Corner':('a',0,0,'r'),
        'LowerRight':(0,'g','a',0), 'B':('t',0,'b','g'), 'C':(0,'top','t',0),
        'TopH':(0,'top',0,'top'), 'TopDown':(0,0,'down','top'),
        'DownLeft':('down',0,0,'low'), 'LowDown':(0,'low','drop',0),
        'DropRight':('drop','g',0,0), 'H':(0,'g',0,'g'),
        'UpCorner':('u',0,0,'g'), 'UpV':('u',0,'u',0), 'D':('b',0,0,'w'),
        'W':(0,'w',0,'w'), 'Turn':(0,'w','z',0), 'DownRight':('z','q',0,0),
        'East':(0,'q',0,'q'), 'BranchUp':('u',0,0,'q'),
    }
    return _finish({'name': '201', 'm': m, 'types': {t:_row(*r) for t,r in rows.items()},
                    'seed': {'0,0':'Seed'}}, recipe='201-fixed-host')


def geometry_201(d):
    """Regenerate literal A,Q,P at emitted K; these are witnesses, not complete H."""
    if d['m'] != 2:
        return {'status': 'UNSUPPLIED', 'reason': '309 coordinate template is m=2 only'}
    K = harness.full_row_identity(d)['distinct_full_rows']
    ell2 = harness.plan_values(K, 2)['ell2']
    I, R = (ell2+3)//2, 2*harness.plan_values(K, 2)['N']
    D, J = I+3, 2*I+3
    A = [[x,0,'Run'] for x in range(1,I)]
    A += [[I,0,'Corner'],[I,1,'LowerRight'],[I+1,1,'B'],[I+1,2,'C']]
    i = I
    A += [[x,2,'TopH'] for x in range(I+2,J+1)]
    A += [[J+1,2,'TopDown'],[J+1,1,'DownLeft'],[J,1,'LowDown'],[J,0,'DropRight']]
    j = len(A)-1
    A += [[x,0,'H'] for x in range(J+1,R)] + [[R,0,'UpCorner']]
    A += [[R,y,'UpV'] for y in range(1,21)]
    Q = A[:j+1]+[[J+1,0,'B']]
    P = Q+[[J+1,-1,'D']]+[[x,-1,'W'] for x in range(J,D,-1)]
    P += [[D,-1,'Turn'],[D,-2,'DownRight']]
    P += [[x,-2,'East'] for x in range(D+1,R)]+[[R,-2,'BranchUp']]
    P += [[R,y,'UpV'] for y in range(-1,21)]
    return {'status':'LITERAL_ONLY', 'I':I, 'D':D, 'J':J, 'R':R,
            'A':A, 'Q':Q, 'P':P, 'pair':{'i':i, 'j':j, 'delta':[D,-1]},
            'raw_call_status':'NOT_RUN', 'complete_H':'UNSUPPLIED'}


def host_term2(m=2):
    # 278 build(2,False), with printed S_0/S_1/S_2 names kept by the adapter.
    rows = {'seed':(0,0,0,'s0'), 'W0':('s1','s0',0,0),
            'W1':('s2',0,'s1',0), 'W2':('s3',0,'s2',0), 'W3':('a0',0,'s3',0)}
    for k in range(3):
        rows['S_'+str(k)] = (0, 'g%d_0'%k if k<2 else 0, 'a%d'%k, 0)
    for k in range(2):
        g = ['g%d_%d'%(k,j) for j in range(8)]
        rows.update({
            'T1_'+str(k):(0,g[1],0,g[0]), 'T2_'+str(k):(0,0,g[2],g[1]),
            'D_'+str(k):(g[2],0,0,g[3]), 'L_'+str(k):(0,g[3],g[4],0),
            'V_'+str(k):(g[4],g[5],0,0), 'E1_'+str(k):(0,g[6],0,g[5]),
            'E2_'+str(k):(g[7],0,0,g[6]), 'U_'+str(k):('a%d'%(k+1),0,g[7],0)})
    return _finish({'name':'TERM_2', 'm':m, 'types':{t:_row(*r) for t,r in rows.items()},
                    'seed':{'1,-1':'seed','0,-1':'W0','0,0':'W1','0,1':'W2','0,2':'W3'}},
                   recipe='278-TERM_2')


def inverse_recipe(name, *, m=2, fork_order=0):
    """The five 309 full-table recipes. m=1 is labeled a frame control only."""
    if name not in ('A','B','C','D','E') or fork_order not in (0,1):
        raise ValueError('recipe A..E and fork_order 0/1 required')
    d = host_201(m) if name in ('A','C') else host_185(m) if name=='B' else host_term2(m)
    namespace = 'sim_e_309_'+name+':'
    def g(s): return namespace+s
    additions = {}
    if name=='A':
        additions = {'TS_A':(0,g('g'),0,'top'), 'TS_B':(0,g('b'),0,g('g')),
                     'TS_C':(0,0,0,g('g')), 'TS_D':(0,'top',0,g('b'))}
    elif name=='B':
        d['types']['H3'][1] = g('anchor')
        additions = {'CT_A':(0,g('g'),0,g('anchor')), 'CT_B':(0,g('b'),0,g('g')),
                     'CT_C':(0,0,0,g('g')), 'CT_D':(0,0,0,g('b'))}
    elif name=='C':
        d['types']['B'][1] = g('g')
        additions = {'OX_R0':(0,0,g('a'),'top'), 'OX_X':(g('a'),0,g('b'),0),
                     'OX_R1':(g('b'),0,0,0), 'OX_Y':(0,g('h'),0,g('g')),
                     'OX_T':(0,0,0,g('h'))}
    elif name=='D':
        d['types']['S_2'][1], d['types']['E2_1'][1] = g('root'), g('g')
        additions = {'CS_U':(0,0,g('down'),g('root')), 'CS_H':(g('down'),0,g('v'),0),
                     'CS_X':(g('v'),0,0,0), 'CS_Y':(0,g('h'),0,g('g')), 'CS_T':(0,0,0,g('h'))}
    else:
        d['types']['S_2'][1] = g('gate')
        additions = {'BS_C3':(0,0,g('d2'),g('gate')), 'BS_C2':(g('d2'),0,g('d1'),0),
                     'BS_C1':(g('d1'),0,g('d0'),0), 'BS_C0':(g('d0'),g('in'),0,0),
                     'BS_T':(g('a'),0,0,g('in')), 'BS_R':(g('b'),0,g('a'),0),
                     'BS_X':(0,g('c0'),g('b'),0), 'BS_Y':(0,0,g('b'),g('c5'))}
        for j in range(1,6):
            additions['BS_H'+str(j)] = (0,g('c'+str(j)),0,g('c'+str(j-1)))
    old_names = list(d['types'])
    if set(old_names) & set(additions):
        raise ValueError('private type namespace collision')
    existing = {x for r in d['types'].values() for x in r if x is not None}
    private = {x for r in additions.values() for x in r if isinstance(x,str) and x.startswith(namespace)}
    # Deliberate edited anchor labels already occur in the host; all other private labels are new.
    allowed_edits = {'B':{g('anchor')},'C':{g('g')},'D':{g('root'),g('g')},'E':{g('gate')}}.get(name,set())
    if (existing & private)-allowed_edits:
        raise ValueError('private glue namespace collision')
    d['types'].update({t:_row(*r) for t,r in additions.items()})
    rank_names = old_names+list(additions)
    fork = ('TS_B','TS_C') if name=='A' else ('CT_B','CT_C') if name=='B' else None
    if fork and fork_order:
        a,b = map(rank_names.index,fork)
        rank_names[a],rank_names[b] = rank_names[b],rank_names[a]
    d['rank'] = {t:i for i,t in enumerate(rank_names)}
    d['name'] = 'SIM_E_309_%s_m%d_rank%d'%(name,m,fork_order)
    d = _finish(d,recipe='309-'+name)
    geo = geometry_201(d) if name in ('A','C') else {}
    if name=='A':
        I=geo.get('I')
        if I is not None:
            geo['cap_word']=[[I+1,2,'C'],[I+2,2,'TS_A'],[I+3,2,'TS_B'],[I+4,2,'TS_D'],[I+5,2,'TopH']]
            geo['alternative_request']=[I+3,2,'TS_C']
    elif name=='B':
        geo={'cap_word':[[4,2,'H3'],[5,2,'CT_A'],[6,2,'CT_B'],[7,2,'CT_D']],
             'alternative_request':[6,2,'CT_C']}
    elif name=='C':
        I=geo.get('I')
        if I is not None:
            geo['older_cap']=[[I+1,2,'C'],[I+2,2,'OX_R0'],[I+2,1,'OX_X'],[I+2,0,'OX_R1']]
            geo['later_cap']=[[I,1,'LowerRight'],[I+1,1,'B'],[I+2,1,'OX_Y'],[I+3,1,'OX_T']]
    elif name=='D':
        geo={'older_cap':[[6,3,'S_2'],[7,3,'CS_U'],[7,2,'CS_H'],[7,1,'CS_X']],
             'later_cap':[[6,1,'E2_1'],[7,1,'CS_Y'],[8,1,'CS_T']]}
    else:
        geo={'connector':[[6,3,'S_2'],[7,3,'BS_C3'],[7,2,'BS_C2'],[7,1,'BS_C1'],[7,0,'BS_C0']],
             'cap_word':[[8,0,'BS_T'],[8,1,'BS_R'],[8,2,'BS_X']]
                        +[[8+j,2,'BS_H'+str(j)] for j in range(1,6)]
                        +[[14,2,'BS_Y'],[14,1,'BS_R'],[14,0,'BS_T']],
             'delta':[6,0], 'source_cap':'BRIDGE-SELF-11 (m2 adapter)'}
    d['generator'].update(geometry=geo, fork_order=fork_order,
                          source_stage_pattern='309 section '+str(ord(name)-ord('A')+2)+'.3; diagnostic only',
                          model_scope='309 m2 recipe' if m==2 else 'm1 frame control; no m2 geometry activation claimed')
    return d


def inverse_design(*, m=2):
    """Seven literal recipe/rank descriptions, then the 370 exact N2 extensions."""
    for name in 'ABCDE':
        for rank in (0,1) if name in 'AB' else (0,):
            yield inverse_recipe(name,m=m,fork_order=rank)
    yield from two_face_extensions(m=m)


def two_face_extensions(*, m=2):
    """All genuinely new two-positive-face rows over 185's receiver labels."""
    base = host_185(m)
    existing = {tuple(r) for r in base['types'].values()}
    labels = [sorted({r[(d+2)%4] for r in base['types'].values() if r[(d+2)%4] is not None},key=int)
              for d in range(4)]
    serial = 0
    for a,b in itertools.combinations(range(4),2):
        for ga,gb in itertools.product(labels[a],labels[b]):
            row = [None]*4
            row[a],row[b] = ga,gb
            if tuple(row) in existing:
                continue
            child = copy.deepcopy(base)
            child['types']['N2_CAP']=row
            child['rank']['N2_CAP']=len(child['rank'])
            child['name']='TWO_FACE_%04d'%serial
            child=_finish(child,recipe='203-N2-two-face')
            child['generator'].update(direction_pair=[a,b], emitted_row=row,
                                      source_family_size=370, preserves_full_base=True)
            yield child
            serial+=1


N2_FAMILIES = ('folded-west', 'diagonal-rep', 'vertical-control',
               'different-roots', 'h-recontact', 'p8a-target', 'inward-private')


def n2_path_family(family, *, m=2, frame=True, private_d=True,
                   reentry=False, seed_roots=1):
    """Full physical prototypes for the N2 generator-repair campaign.

    This is a maintained model constructor, not a path simulator. All words
    below use the emitted inventory. ``frame`` recomputes the actual frame
    after construction; its repeatable stem is deliberately an escaping
    control, not a claim of complete H or Case-3 admission. Local controls
    preserve the same motif and have a finite bounding zone, explicitly
    outside the required frame. Desired leaves are never supplied to calls.
    """
    if family not in N2_FAMILIES:
        raise ValueError('unknown N2 family: '+str(family))
    if not isinstance(m, int) or m < 1 or seed_roots not in (1, 2):
        raise ValueError('positive m and one or two roots required')
    # Reuse the maintained full-table 201 construction. Its named finite
    # motifs and compressed run make frame/cross/physical obstructions
    # observable in the real engine, rather than hidden in a geometry oracle.
    d = host_201(m)
    ns = 'n2:'+family+':'
    if private_d:
        # Give this model's existing D/W/Turn channel a private namespace.
        # Within 201 this is only an isomorphic rename; it cannot remove a
        # saving hybrid. Actual one-sided contact edits are a separate family.
        d['types']['D'][3] = ns+'private_D'
        d['types']['W'][1] = d['types']['W'][3] = ns+'private_D'
        d['types']['Turn'][1] = ns+'private_D'
    if family == 'folded-west':
        # A's upper horizontal segment has a real west-going fold, retaining
        # its two original east-going g ports as potential REP witnesses.
        d['types']['TopH'][0] = ns+'fold'
        d['types'].update({
            'FoldUp': [None, None, ns+'fold', ns+'foldW'],
            'FoldWest': [ns+'foldUp', ns+'foldW', None, None],
            'FoldDown': [None, 'top', ns+'foldUp', None]})
    elif family == 'diagonal-rep':
        # The native 201 pair has delta=(I+3,-1): genuinely diagonal.
        pass
    elif family == 'vertical-control':
        # Candidate repeated vertical ports exist, but are not REP: the
        # horizontal signed-displacement predicate is retained by the engine.
        d['types']['UpV'][1] = ns+'vertical'
    elif family == 'h-recontact':
        d['types']['UpV'][1] = ns+'contact'
        d['types']['ContactOut'] = [None, ns+'contact2', None, ns+'contact']
        d['types']['ContactBack'] = [None, None, ns+'contact3', ns+'contact2']
        d['types']['ContactDown'] = [ns+'contact3', None, None, None]
    elif family in ('p8a-target', 'inward-private'):
        # Native later branch B/D already leaves Q east then south and
        # returns to the arm. The extra inward fork is a full tile row.
        d['types']['B'][1] = ns+'fork'
        d['types']['Inward'] = [None, ns+'inward', None, ns+'fork']
        d['types']['InwardStop'] = [None, None, None, ns+'inward']
        if reentry:
            d['types']['InwardStop'][0] = 'u'
    if family == 'different-roots':
        seed_roots = 2
    if seed_roots == 2:
        # Two exposed E ports at stable adjacent full seed tiles. Each root
        # is inside the cross; the seed bond is independent of Run's glue.
        d['types']['Seed'][0] = ns+'seedbond'
        d['types']['SecondSeed'] = [None, 'r', ns+'seedbond', None]
        d['seed']['0,1'] = 'SecondSeed'
    d['rank'] = {t: i for i, t in enumerate(d['types'])}
    d = _finish(d, recipe='N2-'+family)
    geo = geometry_201(d)
    if m != 2:
        # No invented m2-to-m1 geometry equivalence.
        d['generator'].update(family=family, frame_requested=frame,
                              geometry=geo, private_d=private_d, reentry=reentry)
        return d
    if not frame:
        # Preserve the original emitted rows, full seed and ranks. Small
        # literal parameter controls remain explicitly off-frame.
        d.update(plan=False, h=20, ell2=3)
        d['zone'] = {'kind':'box', 'box':[-2, 48, -2, 20]}
        d['true_zone'] = dict(d['zone'])
        # geometry_201 uses final K, so explicitly construct local witnesses
        # with the same named motif at a smaller, declared position.
        geo = _n2_201_words(I=4, R=44)
    if family == 'folded-west':
        # Install the new folded route in the emitted A, not only a label.
        # The added cap rises two rows and the rest of the top cap follows.
        a = geo['A']
        at = next(i for i, (_, _, t) in enumerate(a) if t == 'TopH')
        x, y, _ = a[at]
        fold = [[x,y+1,'FoldUp'],[x-1,y+1,'FoldWest'],
                [x-1,y+2,'FoldDown'],[x,y+2,'TopH']]
        suffix = [[xx,yy+2,t] for xx,yy,t in a[at+1:] if yy+2 <= d['h']]
        geo['A'] = a[:at+1]+fold+suffix
        geo['pair']['j'] += len(fold)
        geo['pair']['delta'][1] += 2
        geo.pop('P',None)
        geo.pop('Q',None)
    d['generator'].update(
        family=family, geometry=geo, private_d=private_d, reentry=reentry,
        private_d_effect='ISOMORPHIC_NAMESPACE_ONLY; NO_HYBRID_REMOVAL_CLAIM',
        seed_roots=seed_roots, frame_requested=frame,
        required_leaf='P8a' if family=='p8a-target' else None,
        leaf_status='NOT_RUN',
        required_geometry_status={
            'folded-west':'LITERAL_WEST_PERIOD_SUPPLIED',
            'diagonal-rep':'LITERAL_NONZERO_DY_PERIOD_SUPPLIED',
            'vertical-control':'PURE_VERTICAL_REP_IMPOSSIBLE_DX_PREDICATE',
            'different-roots':'TWO_SEED_STARTS_SUPPLIED_COMPLETE_H_NOT_RUN',
            'h-recontact':'MULTIPLE_INSTALLED_CARRIER_RECONTACTS_NOT_REALIZED',
            'p8a-target':'P8A_NOT_REALIZED_LOCAL_CALL_P4',
            'inward-private':'INWARD_ACTIVATION_NOT_ESTABLISHED'}[family],
        known_obstruction=('repeatable east stem has an unbounded physical '
                           'first-h family and a literal east escape'),
        admission_status='NOT_ESTABLISHED')
    return d


def _n2_201_words(*, I, R):
    """Literal 201 words at declared coordinates; no physical decisions."""
    D, J = I+3, 2*I+3
    A = [[x,0,'Run'] for x in range(1,I)]
    A += [[I,0,'Corner'], [I,1,'LowerRight'], [I+1,1,'B'], [I+1,2,'C']]
    i = I
    A += [[x,2,'TopH'] for x in range(I+2,J+1)]
    A += [[J+1,2,'TopDown'],[J+1,1,'DownLeft'],[J,1,'LowDown'],[J,0,'DropRight']]
    j = len(A)-1
    A += [[x,0,'H'] for x in range(J+1,R)] + [[R,0,'UpCorner']]
    A += [[R,y,'UpV'] for y in range(1,21)]
    Q = A[:j+1]+[[J+1,0,'B']]
    P = Q+[[J+1,-1,'D']]+[[x,-1,'W'] for x in range(J,D,-1)]
    P += [[D,-1,'Turn'],[D,-2,'DownRight']]
    P += [[x,-2,'East'] for x in range(D+1,R)]+[[R,-2,'BranchUp']]
    P += [[R,y,'UpV'] for y in range(-1,21)]
    return {'status':'LITERAL_ONLY','I':I,'D':D,'J':J,'R':R,
            'A':A,'Q':Q,'P':P,'pair':{'i':i,'j':j,'delta':[D,-1]},
            'raw_call_status':'NOT_RUN','complete_H':'UNSUPPLIED'}


def n2_generator_population(*, m=2, local_controls=True):
    """Small declared population, before any census or activation claim."""
    for family in N2_FAMILIES:
        yield n2_path_family(family, m=m)
        if local_controls:
            yield n2_path_family(family, m=m, frame=False)


def n2_near_miss_variants(desc):
    """Contact-removal experiments on an explicitly supplied frozen adapter.

    Never reads/imports a historical production generator. ``desc`` is the
    complete adapter's legacy inventory. These changes are physical: each
    one-sided private port loses the old receiver. Both the saving hybrid
    and the designated O/H native must consequently be recomputed by callers.
    An unbounded-box adapter retains its exact source zone.
    """
    required = {'S3','Ub','S2','S4'}
    if not required <= set(desc['types']):
        raise ValueError('near-miss S3/Ub contact fixture required')
    cases = [('baseline', []),
             ('private-D-north', [('S3',0,'n2:private:D:north')]),
             ('remove-reentry', [('Ub',2,None)]),
             ('private-D-input', [('S3',3,'n2:private:D:input')]),
             ('private-D-output', [('S3',1,'n2:private:D:output')]),
             ('remove-D-down-contact', [('S3',2,None)]),
             ('remove-H-S4-recontact', [('S4',0,None)])]
    for name, ports in cases:
        child = copy.deepcopy(desc)
        edits = []
        for tile, side, label in ports:
            old = child['types'][tile][side]
            child['types'][tile][side] = label
            edits.append({'tile':tile,'side':'NESW'[side],'before':old,'after':label})
        child['name'] = 'N2-near-miss-'+name
        child['generator'] = {'recipe':'N2-near-miss-contact','family':name,
                              'edits':edits,'history_status':'NOT_RUN',
                              'scope':'source-zone diagnostic; frame not repaired',
                              'designated_natives_preserved':'NOT_CHECKED'}
        yield child


def n2_p8a_control():
    """Full frozen D8 system as an actual k=i diagnostic control.

    Load maintained fixture data, never an old executable generator. Preserve
    its full seed/frame literally: this control is off-frame, not a newly
    generated admitted system. Complete-H and raw-call observations must be
    recomputed by the maintained engine.
    """
    from .fixtures import description
    d = description('d8')
    d['generator'] = {
        'recipe':'N2-frozen-D8-P8a-control', 'family':'d8-p8a-control',
        'source':'fixtures/mw17/d8/instance-input.json',
        'new_system':False, 'frame_requested':False,
        'history_status':'NOT_RUN', 'closure_status':'NOT_RUN',
        'scope':'frozen full-system local control; required frame fails',
        'expected_diagnostic':{'H':6, 'calls':13, 'P8a_calls':6,
                               'selected_path':2, 'selected_pair':0,
                               'i':44, 'j':55, 'k':44, 'delta':[10,1]}}
    return d
