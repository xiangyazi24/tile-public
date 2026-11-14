"""Mechanical input/source-map checks, no new certificate calls."""
import hashlib
import gzip
import json
import unittest
from _support import ROOT
from sim.mw17 import nonp4_zu4 as adapter,engine


class NonP4Adapter(unittest.TestCase):
    def spec(self):return json.loads((ROOT/'sim/fixtures/hosts/nonp4_constraints_zu4.json').read_text())

    def test_accepted_input_pin_and_leaf_census_before_control_execution(self):
        pin=self.spec()['fifth_control_receipt']
        path=ROOT/pin['path']
        if not path.is_file() and not path.with_name(path.name+'.gz').is_file():
            self.skipTest('Historical non-P4 catalog receipt is not distributed; decoder and geometry controls run separately')
        data=adapter.load_pinned(ROOT,pin)
        self.assertEqual(hashlib.sha256(data).hexdigest(),pin['sha256']);raw=json.loads(data)
        self.assertEqual(raw['source_commit'],pin['source_commit'])
        self.assertEqual(sum(len(v['calls']) for v in raw['attempts'][4]['closed_calls'].values()),15)

    def test_decoder_checks_raw_and_compressed_input_hashes(self):
        sample=b'{"scope":"test gzip fallback"}'
        self.assertEqual(adapter.decoded_input(sample,None,hashlib.sha256(sample).hexdigest()),sample)
        self.assertEqual(adapter.decoded_input(None,gzip.compress(sample),hashlib.sha256(sample).hexdigest()),sample)
        with self.assertRaises(ValueError):adapter.decoded_input(None,gzip.compress(sample),'0'*64)

    def test_native_owner_conditional_guard_requires_every_alignment_premise(self):
        row=self.spec()['records'][2];self.assertEqual(adapter.native_owner_obstruction(row)['status'],'UNREALIZABLE_REQUIRED_ALIGNED_NATIVE_OWNER')
        for key in ('required_f_le_i','required_aligned_through_fork','required_delta_minus_one_ge_KO_plus_one','required_postfork_current_cutoff'):
            changed=dict(row);changed[key]=False
            self.assertEqual(adapter.native_owner_obstruction(changed)['status'],'NOT_EXCLUDED_BY_THIS_LEMMA')

    def test_source_installation_requires_fulltype_and_actual_retained_membership(self):
        S=engine.System('source',{'A':[None,'g',None,'g'],'B':['v','g',None,'g']},{(0,0):'A'},20,3,box=(0,10,-1,20))
        source=[{'source_index':3,'source':((2,0),'A'),'source_part':'EXTERNAL_SELECTED_WITNESS'}]
        absent=adapter.installed_sources(S,source,dict(S.seed),[])[0];self.assertEqual(absent['status'],'ABSENT')
        wrong=adapter.installed_sources(S,source,{(2,0):'B'},[])[0];self.assertEqual(wrong['status'],'INSTALLED_WRONG_TYPE')
        match=adapter.installed_sources(S,source,{(2,0):'A'},[('W',[((2,0),'A')])])[0]
        self.assertEqual(match['record_installers'],[{'word':'W','F_index':0}])


if __name__=='__main__':unittest.main()
