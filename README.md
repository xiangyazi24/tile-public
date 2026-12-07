# Temperature-1 Tile Self-Assembly in Lean 4

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24917184.svg)](https://doi.org/10.5281/zenodo.24917184)

This repository is a machine-checked formalization, in Lean 4 with Mathlib, of the main results of
three papers on the abstract Tile Assembly Model (aTAM) and the two-handed model (2HAM) at
temperature 1. It has about 1,000,000 lines of Lean in about 3,080 modules. The papers are:

- **[MPSTWW14]** P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods,
  *Intrinsic universality in tile self-assembly requires cooperation*, SODA 2014
  (arXiv:1304.1679).
- **[MW17]** P.-E. Meunier, D. Woods, *The non-cooperative tile assembly model is not intrinsically
  universal or capable of bounded Turing machine simulation*, STOC 2017 (arXiv:1702.00353).
- **[MRW20]** P.-E. Meunier, D. Regnault, D. Woods, *The program-size complexity of self-assembled
  paths*, STOC 2020 (arXiv:2002.04012).

The three developments share one model layer: tile types with fixed-orientation glue ports, systems
with a finite stable seed, single-tile growth, production as finite growth or the union of an
infinite sequence of single-tile additions, terminal assemblies (finite or infinite), m-block
representations with a partial decoder, clean mapping, and the simulation relation (equivalent
productions, follows, models) of the papers' definitions.

Where a printed statement turned out to be false or ill-formed, the repository proves a corrected
statement and, where possible, a Lean counterexample to the printed one. The corrections are listed
item by item in [`ERRATA.md`](ERRATA.md); the notes column of the tables below points to them.

Page and item numbers refer to the arXiv editions: the 44-page long edition of MPSTWW14
(arXiv:1304.1679; where the SODA numbering differs it is given as well), arXiv:1702.00353v2 for MW17,
arXiv:2002.04012v1 for MRW20.

## Building

Requirements: [elan](https://github.com/leanprover/elan) (it installs the toolchain named in
`lean-toolchain`, currently `leanprover/lean4:v4.33.0`) and `git`. Mathlib is pinned in
`lake-manifest.json`.

```sh
lake exe cache get   # download the prebuilt Mathlib for the pinned revision
lake build           # build the default target `Tile`
```

The default target `Tile` (`Tile.lean`) imports every headline module, directly or through the
further root `TileFindings.lean`. A full build is large (a few thousand
modules); give it a machine with ample memory. To check a single file after the build, use
`lake env lean <file>`.

## Headline theorems

"Pointwise universal" (`Tile.Simulation.PointwiseUniversalAt`) means: every target system of the
class has *some* finite simulator seed, positive scale and valid block representation giving a full
simulation. No computable choice of these data is required, so its negation is stronger than the
negation of intrinsic universality. Computability is a separate structure,
`Tile.Simulation.ExecutableCompiler`: a computable map from finite target descriptions to scale,
seed and decoder table, together with a proof that the emitted system simulates the target.

### MPSTWW14: Intrinsic universality in tile self-assembly requires cooperation

- **Theorem 1.1.** No finite planar tile set at temperature 1 is pointwise universal for the class of all planar aTAM systems.  
  Lean: `Tile.Negative.not_pointwiseUniversalAt_temperatureOne_dim2`. Stronger than printed: no computability is assumed in the negated notion.
- **Theorem 1.2.** No finite 3D tile set at temperature 1 is pointwise universal for planar aTAM targets embedded as the plane z = 0.  
  Lean: `Tile.Negative.not_pointwiseUniversalAt_temperatureOne_dim3`. Stronger than printed; uses the cross-dimensional clean-mapping convention (the printed formula is ill-typed; ERRATA, Section 2).
- **Theorem 1.3 (corrected).** One fixed finite 3D tile set at temperature 1 has a computable compiler from finite descriptions of planar temperature-1 targets to scale, finite seed and decoder table whose output simulates the target; and it is pointwise universal for every planar temperature-1 system with a finite seed.  
  Lean: `Tile.Construction.Native.ExecutableCompiler.thm_1_3_computable`. Target class restricted to temperature 1: the printed class "all 2D aTAM systems" contradicts Theorem 1.6. Finite seeds are covered (Section 4 of the paper treats single-tile seeds). The scale bound of §4.2.7 is not part of the statement.
- **Theorem 1.3, semantic part.** The same fixed 3D tile set is pointwise universal for planar temperature-1 systems with finite seeds.  
  Lean: `Tile.Construction.Platform.PointwiseUniversal.i2`. Omits computability; never to be cited alone as Theorem 1.3.
- **Theorem 1.3 as printed.** For every 3D tile set at temperature 1, pointwise universality for the class of all planar aTAM systems fails.  
  Lean: `Tile.Negative.PrintedErrata.printed_theorem_1_3_false`. The printed statement is false.
- **Conjecture 1.4.** No finite planar tile set at temperature 1 is pointwise universal for planar temperature-1 systems with finite seeds.  
  Lean: `Tile.Negative.conjecture_1_4`. Settled through MW17 Theorem 1.1 (`MW17.thm_1_1`); stronger form (no computability).
- **Conjecture 1.4.** The same for the class of all planar temperature-1 systems.  
  Lean: `Tile.Negative.conjecture_1_4_temperatureOne`. Equivalent class: every system has a finite seed.
- **Theorem 1.5 (SODA Theorem 1.4).** No finite planar tile set at temperature 1 is pointwise universal for planar locally consistent systems.  
  Lean: `Tile.Negative.not_pointwiseUniversalAt_temperatureOne_locallyConsistent_dim2`. Stronger pointwise form. Also `Tile.Negative.not_pointwiseUniversalAt_temperatureOne_locallyConsistent_dim3` (3D tile sets, under the clean-mapping convention) and `Tile.Negative.not_pointwiseUniversalAt_temperatureOne_locallyConsistent_temperatureTwo_dim2`, `Tile.Negative.not_pointwiseUniversalAt_temperatureOne_locallyConsistent_temperatureTwo_dim3` (target temperature fixed to 2).
- **Theorem 1.6 (SODA Theorem 1.5).** The paper's 18-tile planar temperature-2 system is simulated by no planar and no 3D temperature-1 system, for any finite seed, scale and valid representation.  
  Lean: `Tile.Negative.exists_temperatureTwo_target_not_simulated_dim2_dim3`. The paper's witness `Tile.Witness.T18.system`; 3D part under the clean-mapping convention.


### MW17: The non-cooperative tile assembly model is not intrinsically universal or capable of bounded Turing machine simulation

Write T_N for the flipped-L system of the paper's Section 3 (`MW17.FlippedL.system N`).

- **Theorem 1.1.** No finite planar tile set at temperature 1 is pointwise universal for planar temperature-1 systems with finite seeds.  
  Lean: `MW17.thm_1_1`. Stronger than printed: no computability is assumed in the negated notion. Derived from Theorem 6.1 as in the paper's Section 6.
- **Theorem 6.1 (corrected).** For every planar temperature-1 system S, every N ≥ 10\|S\| (number of tile types), every scale m and every m-block representation R onto T_N: if the represented seed has the shape of the seed of T_N, and the seed and every producible terminal assembly of S map cleanly, then the represented terminal shapes of S differ from the terminal shapes of T_N.  
  Lean: `MW17.thm_6_1`. Quantifier order of the proof (tile set, then N, then seed, scale, representation); cleanliness clauses added (needed, see the next rows); the constant 10\|U\| is the printed one.
- **Theorem 6.1, production form.** For every planar temperature-1 system S, N ≥ 10\|S\|, scale m and representation R, S does not have equivalent productions with T_N.  
  Lean: `MW17.not_equivalentProductions_flippedL`. Corollary of `MW17.thm_6_1`; the form consumed by Theorem 1.1. All-clean form: `MW17.not_printedShapeData_of_globalClean`.
- **Theorem 6.1, shape-only form.** One fixed six-type tile set gives, for every N, a temperature-1 system at scale 2 with exactly the seed shape and terminal shapes of T_N.  
  Lean: `Tile.MW17.Errata.LatentRail.printed_thm_6_1_shape_only_false`. The printed shape-only statement (in the proof's quantifier order) is false.
- **Theorem 6.1, seed clause.** For every N ≥ 60 = 10·6, a six-type system satisfies all hypotheses of the corrected theorem except seed cleanliness, and has the terminal shapes of T_N.  
  Lean: `Tile.MW17.Errata.SeedCleanNecessary.seed_clean_necessary`. The seed-cleanliness hypothesis cannot be dropped.
- **Theorem 6.1, hypotheses.** All hypotheses of the corrected Theorem 6.1 hold together for one explicit system at N = 10.  
  Lean: `Tile.MW17.Errata.ShapePremiseWitness.shape_ten_premises_satisfiable`. Non-vacuity of the corrected statement.
- **Theorem 1.2 (corrected).** Let M halt on every input within time t and space s, and suppose accepted inputs have unbounded prescribed time t(\|x\|). Then no fixed finite temperature-1 tile family V, tile H and function B ≥ s satisfy conditions 1 and 2 of the theorem for all inputs.  
  Lean: `MW17.thm_1_2`. Hypothesis "accepted inputs have unbounded prescribed time" added; it is necessary (next row). The geometric conditions are the printed ones.
- **Theorem 1.2, Section 7 machine.** The right-scanning machine of Section 7 satisfies the hypotheses of `MW17.thm_1_2`, and no bounded simulation of it exists.  
  Lean: `MW17.scanRight_satisfies_thm_1_2_hypotheses`. Non-vacuity of the corrected statement.
- **Theorem 1.2 as printed.** A machine accepting every input in time 1 has a fixed two-tile temperature-1 system satisfying both conditions for every input.  
  Lean: `Tile.MW17.ErrataProofSteps.printed_thm_1_2_false`. The printed statement is false.


### MRW20: The program-size complexity of self-assembled paths

Write B = (8\|T\|)^(4\|T\|+1)(5\|σ\|+6) and C = (88\|T\|)^(4\|T\|+1), for \|T\| tile types and \|σ\| seed
tiles (`Tile.MRW20.theorem11Bound`, `Tile.MRW20.corollary12Bound`). "Extent" is a coordinate
difference: two tiles of the path whose x-coordinates (or y-coordinates) differ by at least the
given amount (`Tile.MRW20.ExtentAtLeast`).

- **Theorem 1.1 (finite paths).** In a planar temperature-1 aTAM system, a producible finite path of horizontal or vertical extent at least B − 1 is pumpable or fragile.  
  Lean: `Tile.MRW20.theorem_1_1_finite`. The paper does not define width/height. The hypothesis "extent ≥ B − 1" (bound minus one) makes the theorem hold whether width counts the coordinate difference or the number of occupied columns. "Producible path" follows the paper's prose: the first tile bonds to the seed and the path avoids the seed.
- **Theorem 1.1 (one-way-infinite paths).** The same for a seed-anchored one-way-infinite path: if two of its tiles differ by at least B − 1 in one coordinate, it is pumpable or fragile, witnessed through a finite prefix.  
  Lean: `Tile.MRW20.theorem_1_1_omega`. Definition 1 of the paper allows one-way-infinite paths.
- **Corollary 1.2 (2HAM, finite paths).** In a planar temperature-1 2HAM system, a producible finite path of extent at least C − 1 is pumpable (every finite prefix of the pumped path is producible) or fragile (a produced supertile agrees with the path at its first tile and conflicts with it elsewhere, in the same frame).  
  Lean: `Tile.MRW20.corollary_1_2`. Same bound-minus-one convention. The paper's Appendix A is a sketch; the 2HAM conventions are made explicit, and the first step of the sketch is repaired (ERRATA).
- **Corollary 1.2 (single infinite assembly).** As above, with the pumped path the exact union of a nested sequence of produced finite assemblies in one frame.  
  Lean: `Tile.MRW20.corollary_1_2_omega`. Also `Tile.MRW20.corollary_1_2_ray` and `Tile.MRW20.corollary_1_2_ray_omega` for one-way-infinite source paths (every finite prefix producible).
- **Lemma 3.1 (corrected).** For a producible path at temperature 1 and a shield (i, j, k), the path pumps with the shield vector, or a producible path conflicts with it inside the shield workspace.  
  Lean: `Tile.MRW20.lemma_3_1_full`. The printed "Moreover" clause is false; the workspace conflict is an alternative to pumping, not a consequence of fragility. `Tile.MRW20.lemma_3_1` is the pumpable-or-fragile interface.
- **Theorem 4.6.** In a planar temperature-1 system, a producible path none of whose tiles lies east of its last tile, with the last tile at least (4\|T\|)^(4\|T\|+1)(4\|σ\|+6) east of every seed tile, is pumpable or fragile.  
  Lean: `Tile.MRW20.theorem_4_6_public`. Same hypothesis and constant as printed; ties in the last column allowed, as printed. `Tile.MRW20.theorem_4_6` is the form with a strictly easternmost last tile.
- **Theorem 2.2 (Jordan curve theorem).** The complement of a simple closed curve in the plane has exactly two connected components, each with the curve as frontier.  
  Lean: `Tile.MRW20.RealPlane.theorem_2_2`. Corrected wording ("cuts the plane" and "simple closed"). Adapter to the vendored development of Álvaro Begué in `Tile/External/Schoenflies/`.


## Axioms

Every headline theorem above depends only on Lean's three standard axioms `propext`,
`Classical.choice` and `Quot.sound`. No declaration on their dependency path uses `sorry`, a project
axiom, or `native_decide`. To check after `lake build`, put the following in a file (for example
`Axioms.lean` at the repository root) and run `lake env lean Axioms.lean`:

```lean
import Tile

#print axioms Tile.Construction.Native.ExecutableCompiler.thm_1_3_computable
#print axioms Tile.Negative.conjecture_1_4
#print axioms MW17.thm_1_1
#print axioms MW17.thm_6_1
#print axioms MW17.thm_1_2
#print axioms Tile.MRW20.theorem_1_1_finite
#print axioms Tile.MRW20.corollary_1_2_omega
```

Each line should print `'<name>' depends on axioms: [propext, Classical.choice, Quot.sound]`. Any
other name from the tables can be checked the same way.

## Simulator

`sim/` is a Python simulator of the abstract Tile Assembly Model (dimensions 2 and 3, any positive
temperature, fixed-orientation tiles, one strength per glue label): `sim.core` holds systems, legal
attachments and validation, `sim.reference` explores whole assemblies, `sim.mw17` holds path-level
tools for the arguments of MW17 Sections 5–6, and `sim/tests` the test suite. `tileviz/` renders
assemblies and runs a small aTAM simulator. The simulator was used to find and check small examples;
it is a discovery aid, not evidence. The Lean development is the authority for every claim in this
repository.

## Contents

- `Tile/`, `Tile.lean`, `TileFindings.lean`: Lean sources.
  `Tile/Negative/`, `Tile/Simulation/`: MPSTWW14 statements and negative results;
  `Tile/Construction/`: the MPSTWW14 Section 4 construction (Theorem 1.3), arranged by topic;
  `Tile/MW17/`: MW17, including the compatibility layer `Tile/MW17/Compatibility/` and the literal
  definition ports `Tile/MW17/Definitions/`; `Tile/MRW20/`, `Tile/TwoHAM/`, `Tile/Geometry/RealPlane/`:
  MRW20; `Tile/ATAM/`, `Tile/Blocks/`, `Tile/Movies/`: the shared model and the window movie lemma;
  `Tile/Gadgets/`, `Tile/Checker/`, `Tile/Geometry/`: generic library layers.
  Every Lean file in the repository is built by the default target.
- `Tile/External/Schoenflies/`: vendored Jordan curve theorem (see Licences).
- `sim/`, `tileviz/`: simulator and visualisation (Python).
- `ERRATA.md`: errors found in the three papers and the corrections proved here.

## Licences

- Lean sources: Apache License 2.0 (`LICENSE`); each file carries the header
  "Copyright (c) 2026 Xiang Huang. All rights reserved. Released under Apache 2.0 license as
  described in the file LICENSE. Authors: Xiang Huang".
- `Tile/External/Schoenflies/`: the Jordan curve and Schoenflies theorems by Álvaro Begué
  (schoenflies-lean), Apache License 2.0, ported to this toolchain; see the `NOTICE` and `LICENSE`
  files in that directory and the file headers.
- Simulator `sim/`: MIT License (`sim/LICENSE`).

## Citation

To cite this formalization, use the BibTeX entry below or the "Cite this repository" button on the GitHub page (from [`CITATION.cff`](CITATION.cff)). The DOI is the concept DOI of the Zenodo archive: it always resolves to the latest release. Each release also has its own version DOI, listed on the [Zenodo page](https://doi.org/10.5281/zenodo.24917184); cite that one when a result must be tied to an exact version.

```bibtex
@software{huang2026tile,
  author    = {Huang, Xiang},
  title     = {Temperature-1 Tile Self-Assembly in {Lean}~4},
  year      = {2026},
  version   = {0.4.1},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.24917184},
  url       = {https://github.com/xiangyazi24/tile-public}
}
```

## References

The three formalized papers:

```bibtex
@inproceedings{MPSTWW14,
  author    = {Pierre-{\'E}tienne Meunier and Matthew J. Patitz and Scott M. Summers and
               Guillaume Theyssier and Andrew Winslow and Damien Woods},
  title     = {Intrinsic universality in tile self-assembly requires cooperation},
  booktitle = {Proceedings of the Twenty-Fifth Annual {ACM-SIAM} Symposium on Discrete
               Algorithms ({SODA} 2014)},
  pages     = {752--771},
  year      = {2014},
  doi       = {10.1137/1.9781611973402.56},
  eprint    = {1304.1679},
  archivePrefix = {arXiv}
}

@inproceedings{MW17,
  author    = {Pierre-{\'E}tienne Meunier and Damien Woods},
  title     = {The non-cooperative tile assembly model is not intrinsically universal or
               capable of bounded {Turing} machine simulation},
  booktitle = {Proceedings of the 49th Annual {ACM} {SIGACT} Symposium on Theory of
               Computing ({STOC} 2017)},
  pages     = {328--341},
  year      = {2017},
  doi       = {10.1145/3055399.3055446},
  eprint    = {1702.00353},
  archivePrefix = {arXiv}
}

@inproceedings{MRW20,
  author    = {Pierre-{\'E}tienne Meunier and Damien Regnault and Damien Woods},
  title     = {The program-size complexity of self-assembled paths},
  booktitle = {Proceedings of the 52nd Annual {ACM} {SIGACT} Symposium on Theory of
               Computing ({STOC} 2020)},
  pages     = {727--737},
  year      = {2020},
  doi       = {10.1145/3357713.3384263},
  eprint    = {2002.04012},
  archivePrefix = {arXiv}
}
```
