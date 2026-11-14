"""102D engine regressions: literal predicates and honest bounded outcomes."""
import unittest
from sim.mw17 import engine, harness, premises
from sim.mw17.zone_admission import FlippedLZone, check_lemma58_pair
from sim.mw17.sim_audit_known_answers import small_system


class EngineRepair(unittest.TestCase):
    def line(self, *, box=(-100,100,-100,100)):
        return engine.System('line', {'T':(None,'g',None,'g')},
                             {(-1,0):'T'},99,1,box=box)

    def test_full_profiles_are_identity_and_census_deduplicates(self):
        s=engine.System('aliases',{'S':(None,'g',None,None),
                        'A':('n',None,None,'g'),'B':('n',None,None,'g'),
                        'End':(None,None,'n',None)}, {(0,0):'S'},1,1,box=(-1,2,-1,2))
        self.assertEqual(len(s.types),3)
        self.assertEqual(s.aliases['B'],'A')
        self.assertFalse(engine.conflicts({(1,0):'A'},[((1,0),'B')],s))
        self.assertEqual(len(s.census()[0]),1)
        self.assertEqual(engine.replay(s,{**s.seed,(1,0):'A'},[((1,0),'B')])[0],[((1,0),'A')])

    def test_equal_suffix_public_aliases_are_physical_identity(self):
        S=engine.System('alias-suffix',{'T':('g','g','g','g'),'Alias':('g','g','g','g')},
                        {(-1,0):'T'},10,1,box=(-2,3,-2,12))
        P=[((0,0),'T'),((1,0),'T'),((1,1),'T')]
        Q=[(p,'Alias') for p,t in P]
        self.assertEqual(engine.equal_suffix_priority(S,P,Q)['priority'],0)

    def test_enclosing_call_is_invariant_under_declared_aliases(self):
        from sim.mw17.sim_audit_known_answers import wall_system
        original=wall_system()
        rows={t:tuple(row[d] for d in 'NESW') for t,row in original.types.items()}
        rows['AliasR']=rows['R']
        S=engine.System('aliased-wall',rows,original.seed,original.h,original.ell2,
                        box=original.box,m=original.m)
        H=[r['path'] for r in S.census()[0]]
        A=max(H,key=len);pairs,g=engine.rep_pairs(S,A,S.m)
        aliased=lambda W:[(p,'AliasR' if t=='R' else t) for p,t in W]
        direct=engine.lemma_510(S,H,A,pairs[0],g)
        alternate=engine.lemma_510(S,list(map(aliased,H)),aliased(A),pairs[0],g)
        self.assertEqual(direct,alternate)
        E=direct['E'];alias_A=aliased(E)
        result=engine.finish(S,[],alias_A,dict(E=E,k=direct['k'],z=direct['z'],D=direct['D']),
                             engine.ell_glue(E,S.ell2),1)
        self.assertFalse(result['E_conflicts_A'])

    def test_literal_pair_both_signs_and_single_wrapper(self):
        s=engine.System('both',{'T':(None,'g',None,'g')},{(0,0):'T'},99,1,box=(-100,100,-100,100))
        for sign in (1,-1):
            path=[((sign*x,0),'T') for x in range(8)]
            ell2=sign
            r=engine.literal_pair_checks(s,path,2,5,m=1,ell2=ell2)
            self.assertTrue(r['holds'])
            self.assertEqual(r['sign'],sign)
            direct=check_lemma58_pair(s.physical_system,path,2,5,FlippedLZone(1,2),ell2=ell2)
            self.assertEqual(direct['literal_checks'],r['checks'])

    def test_explicit_pair_sign_cannot_override_actual_crossing(self):
        s=self.line(); path=[((x,0),'T') for x in range(8)]
        with self.assertRaisesRegex(ValueError,'contradicts'):
            engine.literal_pair_checks(s,path,2,5,m=1,ell2=1,sign=-1)

    def test_missing_crossing_is_geometry_only_not_literal_pair(self):
        s=engine.System('no-crossing',{'T':(None,'g',None,'g')},{(0,0):'T'},99,1,box=(-100,100,-100,100))
        path=[((x,0),'T') for x in range(1,9)]
        r=engine.literal_pair_checks(s,path,1,4,m=1,ell2=1,sign=1)
        self.assertTrue(r['geometry_holds'])
        self.assertFalse(r['holds'])
        self.assertEqual(r['literal_pair_status'],'UNAVAILABLE')
        direct=check_lemma58_pair(s.physical_system,path,1,4,FlippedLZone(1,2),ell2=1,seed_parent=((0,0),'T'))
        self.assertEqual(direct['literal_pair_status'],'UNAVAILABLE')
        self.assertEqual(direct['status'],'UNKNOWN')
        self.assertEqual(direct['geometry_status'],'YES')
        self.assertIn('GEOMETRY ONLY',direct['scope'])
        self.assertTrue(direct['weaker_class'])

    def test_bulk_pair_context_matches_public_predicate_and_geometry(self):
        s=engine.System('context',{'T':('g','g','g','g')},{(-1,0):'T'},99,1,box=(-20,20,-20,20))
        for sign in (1,-1):
            p=[((sign*x,0),'T') for x in range(9)]
            p += [((sign*8,1),'T'),((sign*7,1),'T'),((sign*6,1),'T')]
            s.ell2=sign
            context=engine._literal_pair_context(s,p,s.ell2)
            self.assertEqual(context['crossing'],engine.ell_glue(p,s.ell2))
            self.assertEqual(context['visible'],{i for i,_,_,_ in engine.hedges(p) if engine.visible(p,i)})
            expected=[]
            for i in range(len(p)-1):
                for j in range(i+1,len(p)-1):
                    direct=engine.literal_pair_checks(s,p,i,j,m=1,ell2=s.ell2)
                    self.assertEqual(direct,engine._literal_pair_checks_context(context,i,j,m=1))
                    if direct['holds']: expected.append((i,j))
            self.assertEqual([(r['i'],r['j']) for r in engine.rep_pairs(s,p)[0]],expected)

    def test_receiver_equality_is_named_extra_not_literal(self):
        s=engine.System('receivers',{'T':(None,'g',None,'g'),
                   'R1':('a','g',None,'g'),'R2':('b','g',None,'g')},
                   {(-1,0):'T'},20,1,box=(-10,20,-10,20))
        p=[((x,0),'R1' if x==2 else 'R2' if x==5 else 'T') for x in range(8)]
        plain,_=engine.rep_pairs(s,p)
        guarded,_=engine.rep_pairs(s,p,require_receiver_equality=True)
        self.assertIn((1,4),[(x['i'],x['j']) for x in plain])
        self.assertNotIn((1,4),[(x['i'],x['j']) for x in guarded])
        self.assertTrue(all(x['extra_restrictions']==['receiver_full_profile_equality'] for x in guarded))

    def test_after_ell_is_named_extra_not_literal(self):
        s=engine.System('earlier',{'T':('g','g','g','g')},{(-1,0):'T'},20,1,box=(-10,10,-10,20))
        points=[(-x,0) for x in range(2,8)] + [(-7,y) for y in range(1,4)]
        points += [(x,3) for x in range(-6,4)] + [(3,2)] + [(x,2) for x in range(2,-2,-1)]
        p=[(q,'T') for q in points]
        plain,g=engine.rep_pairs(s,p)
        self.assertEqual(g['sign'],-1)
        self.assertIn((0,3),[(x['i'],x['j']) for x in plain])
        guarded,_=engine.rep_pairs(s,p,require_after_ell=True)
        self.assertNotIn((0,3),[(x['i'],x['j']) for x in guarded])

    def test_host_selector_retries_newstyle_cap_and_never_promotes_unknown(self):
        from unittest.mock import patch
        from sim.mw17 import hosts
        pairs=[{'i':0,'j':1,'delta':(1,0)},{'i':0,'j':2,'delta':(2,0)}]
        seen=[]
        def capped_then_escape(*args,box_periods=60,**kwargs):
            seen.append(box_periods)
            return ({'leaf':'UNKNOWN','cap':'box_periods'} if box_periods==60 else
                    {'leaf':'ESCAPE','reason':'P1: pump leaves the zone'})
        with patch.object(engine,'lemma_510',capped_then_escape):
            chosen,cert,summary=hosts.select_first_complete(None,[],[],None,pairs[:1],bounds=(60,600))
        self.assertEqual(seen,[60,600])
        self.assertEqual(summary['status'],'COMPLETE_PAIR_COVERAGE')
        self.assertEqual(summary['bound_raised_count'],1)
        self.assertIsNone(chosen)
        for value,expected in (({'leaf':'UNKNOWN','cap':'box_periods'},'UNKNOWN_CAPPED_BOUND'),
                               ({'leaf':'UNKNOWN','reason':'reaches h without outside tile'},'UNKNOWN_CONSTRUCTION')):
            with patch.object(engine,'lemma_510',return_value=value) as fake:
                chosen,cert,summary=hosts.select_first_complete(None,[],[],None,pairs,bounds=(60,600))
            self.assertEqual(summary['status'],expected)
            self.assertEqual(summary['pairs_examined'],1)
            self.assertIsNone(chosen)
            self.assertIsNone(cert)
            self.assertEqual(fake.call_count,2 if value.get('cap') else 1)

    def test_priority_stub_uses_complete_profiles_not_alias_names(self):
        from types import SimpleNamespace
        rows={'A':dict.fromkeys('NESW','a'),'AliasA':dict.fromkeys('NESW','a'),
              'B':dict.fromkeys('NESW','b')}
        stub=SimpleNamespace(types=rows,rank={'A':0,'AliasA':2,'B':1})
        P=[((0,0),'A'),((1,0),'A'),((2,0),'A')]
        aliases=[(p,'AliasA') for p,t in P]
        self.assertEqual(engine.right_priority(stub,P,aliases,1),0)
        other=P[:-1]+[((2,0),'B')]
        self.assertEqual(engine.right_priority(stub,aliases,other,1),1)

    def test_zone_host_unknown_is_selection_unknown_not_no_good(self):
        from unittest.mock import patch
        from sim.mw17 import hosts
        S=small_system();H=S.census()[0];P=H[0]['path']
        d=harness.to_json(S,None)
        pair={'i':0,'j':1,'delta':(1,0)}
        for cert in ({'leaf':'UNKNOWN','cap':'box_periods'},
                     {'leaf':'UNKNOWN','reason':'no replayed outside tile'}):
            with patch.object(hosts,'_description',return_value=d), \
                 patch.object(hosts,'zone_first_h',return_value={'H':H,'complete':True}), \
                 patch.object(hosts.observe,'frame_checks',return_value={'holds':True}), \
                 patch.object(engine,'rep_pairs',return_value=([pair],None)), \
                 patch.object(hosts.history,'_cert',return_value=cert), \
                 patch.object(hosts,'_zone_stage_report',side_effect=lambda raw,*a,**k:raw):
                r=hosts.run_zone_history({'native_word':P})
            self.assertTrue(r['excluded'])
            self.assertTrue(all(x['reason']=='SELECTION_UNKNOWN' for x in r['excluded']))
            self.assertEqual(r['admitted_item_positions'],[])
            self.assertFalse(any(x['escape_only'] for x in r['excluded']))

    def test_fork_interval_missing_stage_returns_unknown_not_exception(self):
        from sim.mw17 import n2_root_meet
        row={'admitted':True,'measurement':{
            'actual_order':[{},{}], 'printed_schedule':{'status':'UNKNOWN',
                'stages':[{'item_pos':0,'action':'UNAVAILABLE_LIVE_CALL'}],
                'failure':'unavailable live call at item 0'}}}
        r=n2_root_meet.fork_interval_probe(row)
        self.assertEqual(r['status'],'UNKNOWN')
        self.assertEqual(r['missing_stage_positions'],[1])
        self.assertEqual(r['pairs'],[])
        self.assertEqual(r['literal_class_count'],0)
        self.assertIn('not an empty-case proof',r['count_scope'])

    def test_refused_ss_records_have_explicit_incomplete_schedule(self):
        from unittest.mock import patch
        from sim.mw17 import observe
        with patch.object(observe,'observe_history',return_value={'GB4':None}), \
             patch.object(observe,'_selected_calls',return_value=[(None,'unavailable',{})]):
            r=observe.observe_both_orders({'items':[None]},[0],
                {'status':'SUCCESS','order':[0],'choice':{0:0},'truncated_calls':False},
                internal_computation=True)
        self.assertEqual(r['SS_ORDER']['status'],'UNKNOWN')
        self.assertFalse(r['SS_ORDER']['schedule_complete'])
        self.assertEqual(r['SS_ORDER']['reason'],'invalid selected record')
        self.assertIsNone(r['both_orders_fail'])

    def test_numeric_pump_budget_is_unknown(self):
        s=self.line();A=[((x,0),'T') for x in range(8)]
        pair=next(p for p in engine.rep_pairs(s,A)[0] if (p['i'],p['j'])==(1,4))
        c=engine.lemma_510(s,[],A,pair,engine.ell_glue(A,s.ell2),box_periods=0)
        self.assertEqual(c['leaf'],'UNKNOWN')
        self.assertEqual(c['cap'],'box_periods')
        self.assertNotIn('outside_word',c)

    def test_escape_requires_replayed_outside_tile(self):
        s=self.line(box=(-1,8,-1,100));A=[((x,0),'T') for x in range(8)]
        pair=next(p for p in engine.rep_pairs(s,A)[0] if (p['i'],p['j'])==(1,4))
        c=engine.lemma_510(s,[],A,pair,engine.ell_glue(A,s.ell2))
        self.assertEqual(c['leaf'],'ESCAPE')
        self.assertEqual(c['outside_word'][-1][0],(9,0))
        self.assertEqual(c['outside_trace_validation']['status'],'MATCH')

    def test_reaching_h_alone_is_not_outside(self):
        s=self.line()
        c=engine._outside_result(s,{},[((x,0),'T') for x in range(4)],'P2 control')
        self.assertEqual(c['leaf'],'UNKNOWN')

    def test_global_check_continues_beyond_h(self):
        s=small_system(True)
        report=engine.run_instance(s)
        self.assertFalse(report['census']['globally_confined'])
        self.assertEqual(report['zone_admission']['status'],'NO')
        self.assertEqual(report['census']['escape_paths'],0)

    def test_missing_record_halts_default_every_e(self):
        report=engine.run_instance(small_system())
        self.assertEqual(report['schedule'],'SOURCE_EVERY_E')
        self.assertEqual(report['history_status'],'UNAVAILABLE')
        self.assertEqual(len(report['history']),1)
        self.assertIn('UNAVAILABLE',report['outcome'])
        self.assertNotIn('all paths',report['outcome'])

    def test_ell_uses_physical_k_and_paper_formula(self):
        d={'types':{'A':[None,'g',None,None],'B':[None,'g',None,None]},'m':2}
        self.assertEqual(harness.final_type_count(d),1)
        self.assertEqual(harness.plan_values(1,2)['ell2'],21)
        self.assertEqual(harness.apply_plan(d)['ell2'],21)

    def test_nonpaper_ell_stays_labelled_even_when_pair_fails(self):
        s=self.line()
        r=premises.check_ell(s.physical_system,FlippedLZone(1,2),1,{'status':'FAILS'})
        self.assertEqual(r['status'],'RELAXED')
        self.assertEqual(r['pair_consequences_status'],'FAILS')
        self.assertIn('weaker_class',r)

    def test_terminal_e_departure_is_measured_against_z(self):
        # MW17 L1502-1503: P4 ranges over j < r <= |Q|-1; at r=|Q|-1 the reference successor is z.
        s=self.line()
        E=[((0,0),'T'),((1,0),'T')]
        H=[E+[((2,0),'T')]]
        members,records=engine.candidate_family(s,H,E,((2,0),'T'),0,{'y':0},1)
        self.assertEqual(members,[])
        self.assertEqual(records[0]['departure_index'],1)
        self.assertEqual(records[0]['reference_successor'],((2,0),'T'))
        self.assertEqual(records[0]['verdict'],'departure not strictly eps-later')

    def test_missing_simulation_is_unknown_not_proved_false(self):
        self.assertEqual(premises.check_simulation({'status':'UNKNOWN'})['status'],'UNKNOWN')

if __name__=='__main__':unittest.main()
