"""Maintained stdlib MW17 simulator; raw legacy semantics live in engine."""
from . import engine
from .provenance import identity, record_result, recorded

System = engine.System


def run_instance(*args, **kwargs):
    """Frozen engine run with explicit package and fixture-test provenance."""
    return recorded(engine.run_instance)(*args, **kwargs)
