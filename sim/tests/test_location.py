"""Pure report-classifier fixtures; no repository mutation or hook installation."""
import importlib.util
import unittest
from _support import ROOT

location = None
script = ROOT / 'scripts/sim-location-check.py'
if script.is_file():
    spec=importlib.util.spec_from_file_location('sim_location_report',script)
    location=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(location)


@unittest.skipIf(location is None, 'Private repository layout classifier is not distributed with the simulator')
class LocationReport(unittest.TestCase):
    def test_new_engine_reported_but_baseline_excluded(self):
        source='def census(S):\n    while queue:\n        assembly[p] = t\n'
        self.assertEqual(location.classify_change('plans/new.py',source)['disposition'],'REVIEW')
        self.assertEqual(location.classify_change('plans/old.py',source,source)['disposition'],'BASELINE_EXCLUDED')
        self.assertEqual(location.classify_change('sim/reference/new.py',source)['disposition'],'EXCLUDED')

    def test_old_directory_is_not_blanket_allowlist(self):
        source='def legal_attachments(S,A):\n    return []\n'
        result=location.classify_change('.tilecc/rebuild/old/new.py',source)
        self.assertEqual(result['disposition'],'REVIEW')
        self.assertIn('human classification',result['reason'])

    def test_data_and_new_signals(self):
        self.assertEqual(location.classify_change('plans/data.json','{"census":0}')['disposition'],'EXCLUDED')
        result=location.classify_change('scripts/old.py','def census(S):\n    return []\n','x=1\n')
        self.assertEqual(result['disposition'],'REVIEW')

    def test_direct_matching_and_legacy_production_import(self):
        for source in ('def _match(a,b):\n    return a == b\n', 'import engine2\n'):
            self.assertEqual(location.classify_change('scripts/new.py',source)['disposition'],'REVIEW')
        self.assertEqual(location.classify_change('sim/fixtures/oracle.py','import engine2\n')['disposition'],'EXCLUDED')


if __name__=='__main__':unittest.main()
