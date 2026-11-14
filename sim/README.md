# Finite tile-assembly simulator

This package provides finite simulations and reproducible checks for the seeded
abstract Tile Assembly Model (aTAM). It includes a shared physical core, bounded
assembly enumeration, trace replay, and model-specific experiments for the
Meunier–Woods 2017 temperature-one construction (`sim.mw17`).

Simulation results are computational evidence within their recorded scope. They
do not replace a mathematical proof or a Lean kernel check.

## Install

Python 3.9 or later is required. Run these commands from the root of the public
source tree, which contains `sim/` and `tileviz/`:

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install './sim[test]'
```

The distribution is named `tile-atam-sim`; its Python imports use `sim`, for
example `from sim.core import PhysicalSystem`. The core has no third-party
runtime dependencies. Fixtures, expected results, and the provenance manifest
are included in the installed package. Historical scripts and rendering examples
are run from the source tree; some require optional tools or explicit input
files beyond the installed core.

## Run the tests

From the public source-tree root after installation:

```sh
python -m pytest sim/tests
```

A short check of the physical rules and trace replay is:

```sh
python -m pytest sim/tests/test_core.py sim/tests/test_core_replay.py
```

Tests that require an unavailable external research input should report a skip
with its reason. A passing test applies to its fixture and stated assumptions;
it does not establish the full class of systems in a paper. Rendering tests and
examples have separate dependencies; see [tileviz](../tileviz/README.md).

## Physical model

Tiles have fixed orientation on the two- or three-dimensional integer lattice.
A tile has one glue on each oriented face. Glue identities have globally defined
nonnegative integer strengths. Abutting faces contribute their common strength
when their labels and strengths agree; a blank or a mismatch contributes zero.
Mismatches do not otherwise forbid a placement. A tile from the inventory may be
placed at a fresh site when the sum over occupied neighbors reaches the positive
integer temperature. Steps add one tile and preserve the seed.

Two-dimensional face arrays use `(N, E, S, W)` order. Three-dimensional arrays use
`(+x, -x, +y, -y, +z, -z)` order. Adapters must reorder other conventions explicitly.
The core supports these standard-glue instances, without rotation, detachment,
kinetic rates, negative strengths, or two-handed assembly.

For example, this seed exposes one east glue and admits one attachment:

```python
from sim.core import PhysicalSystem, legal_attachments, validate_trace

system = PhysicalSystem(
    dimension=2,
    glues={"a": 1},
    types={"seed": [None, "a", None, None],
           "cap": [None, None, None, "a"]},
    seed={(0, 0): "seed"},
    temperature=1,
)
print(list(legal_attachments(system, system.seed)))
print(validate_trace(system, [((1, 0), "cap")]))
```

`legal_attachments`, `validate_transition`, `validate_trace`, `validate_word`,
`positive_successors`, and `seed_audit` are the main core entry points. Tile
profiles with identical complete face arrays are merged in physical identity
mode. Legacy symbolic identity preserves names for historical comparisons;
callers must explicitly canonicalize aliases for checks requiring physical
identity. Seed support, stability, and well-formedness are separate conditions.

## Scope of results

Finite enumeration uses explicit zones and resource caps. A complete bounded
search establishes only its declared finite domain. Reaching a time, state, or
edge cap cannot establish global confinement, termination, or an infinite
assembly property. A single simulated execution does not settle nondeterministic
behavior. Model-specific rank, path, and selection policies add assumptions that
must be read alongside the physical rules.

Public model adapters return `schema_version="sim-run-outcome/1.0.0"`. Read
`claim.status` together with the domain, caps, assumptions, evidence, and separate
closure, production, and search statuses. Missing required evidence is reported
as `UNKNOWN`; legacy values under `computation`, including those requested by
`internal_computation=True`, are exploratory data. A witness still requires
replay against the claimed input system.

Bundled fixtures preserve finite regression examples and historical expected
observations. Raw `.py.txt` builder sources are data, and the frozen legacy
parity oracle is test-only. These are not production physical oracles. Historical
validation records describe their original source versions; they are not fresh
verification of this release. Source and input identities are part of each
record's scope.

## License

The simulator is distributed under the [MIT License](LICENSE). Referenced papers
and interchange formats retain their authorship; their names identify the
models and formats studied here.
