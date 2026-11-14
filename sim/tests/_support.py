"""Test-only import bootstrap for the required isolated unittest command."""
from pathlib import Path
import hashlib
import importlib.machinery
import importlib.util
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))


def oracle():
    path = ROOT / 'sim/fixtures/mw17/oracle/engine2.py.txt'
    assert hashlib.sha256(path.read_bytes()).hexdigest() == '9d13830311e81d544cafaa32e7f27dc5dd71da65bb078178fd13ec3ea89b7516'
    loader = importlib.machinery.SourceFileLoader('_test_only_frozen_engine2', str(path))
    spec = importlib.util.spec_from_loader(loader.name, loader)
    module = importlib.util.module_from_spec(spec); loader.exec_module(module)
    return module


def require_integration_inputs(*relative_paths, reason):
    """Skip optional archived integrations, never ordinary exported fixtures."""
    missing = [name for name in relative_paths if not (ROOT / name).is_file()]
    if missing:
        raise unittest.SkipTest(reason + '; unavailable inputs: ' + ', '.join(missing))
