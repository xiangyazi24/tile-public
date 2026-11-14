"""R7 negative import gates; no external tree or simulator is executed."""
import importlib
import importlib.machinery
import unittest
from unittest.mock import patch
from _support import ROOT
from import_smoke import guarded_imports, forbidden_origin, verify_members


class ImportIsolation(unittest.TestCase):
    def test_explicit_legacy_production_import_rejected(self):
        with guarded_imports(ROOT):
            for name in ['plans.forbidden_runtime','engine2','g3_run']:
                with self.subTest(name=name), self.assertRaises(ModuleNotFoundError):
                    importlib.import_module(name)

    def test_actual_resolved_plan_support_origin_is_rejected(self):
        for origin in ['/virtual/plans/engine.py','/virtual/case3/193-support/engine.py','/virtual/support/engine.py']:
            spec=importlib.machinery.ModuleSpec('forbidden_r7_test',loader=None,origin=origin)
            with self.subTest(origin=origin), guarded_imports(ROOT), patch.object(importlib.machinery.PathFinder,'find_spec',return_value=spec):
                with self.assertRaises(ModuleNotFoundError):importlib.import_module('forbidden_r7_test')

    def test_vendored_fixture_exception_is_explicit(self):
        self.assertFalse(forbidden_origin(ROOT/'sim/fixtures/legacy-support/oracle.py.txt',ROOT))
        self.assertTrue(forbidden_origin(ROOT/'plans/conj14/engine.py',ROOT))

    def test_stripped_manifest_rejects_extra_source_namespace(self):
        for name in ['plans/conj14/engine.py','case3/193-support/check.py','../outside.py','/absolute.py']:
            with self.subTest(name=name), self.assertRaises(ValueError):
                verify_members(ROOT,{'schema':'sim-r7-members-v1','source_files':{name:{'bytes':0,'sha256':'0'*64}}})
