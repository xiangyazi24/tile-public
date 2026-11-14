"""Tiny source-codec canary; three substantive graphs are checked remotely."""
import unittest
from _support import ROOT
from sim.mw17 import fixtures, harness
from sim.core import canonicalized
from sim.reference import enumerate_assemblies
from independent_closure_193 import validate_graph


class Independent193Codec(unittest.TestCase):
    def test_tiny_source_format_graph(self):
        description=fixtures.description('type-split')
        system=harness.from_json(description)
        raw=enumerate_assemblies(canonicalized(system.physical_system),states_cap=20,edges_cap=30,tiles_cap=10,seconds=1)
        self.assertEqual(raw['summary']['closure_status'],'COMPLETE')
        checked=validate_graph(description,raw,seconds=1)
        self.assertEqual(checked['status'],'MATCH')
        self.assertEqual((checked['result']['states'],checked['result']['edges']),(5,4))
