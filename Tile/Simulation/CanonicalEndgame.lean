/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Simulation.CanonicalRelabelTarget
public import Tile.Simulation.CanonicalCoverage

@[expose] public section


/-!
# The semantic positive theorem reduced to canonical codes

Three generic facts compose:

* `coversUpTo_singletonSeed`: every singleton-seed temperature-one target is
  a relabeling of the decoded system of a valid canonical code with
  temperature `1` and exactly one seed entry;
* `CanonicalPointwiseUniversalAt.of_coversUpTo`: canonical pointwise
  simulations transport along those relabelings;
* `CanonicalPointwiseUniversalAt.finiteSeed_of_singleton`: canonical
  singleton-seed universality lifts to every finite stable temperature-one
  seed.

Hence the whole semantic obligation of the positive half of the theorem is
`CanonicalCodeCertified`: for each valid canonical code with temperature `1`
and one seed entry, one fixed-platform canonical pointwise simulation of its
decoded target whose representation ranges in the decoded inventory.  That is
exactly the output shape of a fixed-platform physical construction on
canonical codes; no relabeling, coverage, or reseeding argument remains
outside it.
-/

namespace Tile
namespace Simulation

open ATAM

universe u v

variable {simulatorDim targetDim : ℕ} {SimulatorLabel : Type v}
  [DecidableEq SimulatorLabel]
  (platform : TilePlatform simulatorDim SimulatorLabel)
  (slice : Blocks.SliceEmbedding targetDim simulatorDim)

/-- The admissible canonical codes of the endgame: temperature one and one
seed entry. -/
def EndgameAdmissible (code : CanonicalTargetCode targetDim) : Prop :=
  code.temperature = 1 ∧ code.seed.length = 1

/-- **The remaining semantic obligation.**  Every admissible valid canonical
code has a canonical pointwise simulation of its decoded target on the fixed
platform at temperature one, with an inventory-legal representation. -/
def CanonicalCodeCertified : Prop :=
  ∀ (code : CanonicalTargetCode targetDim) (hcode : code.Valid),
    EndgameAdmissible code →
      ∃ cp : CanonicalPointwiseSimulation platform 1 slice (code.packed hcode),
        cp.pointwise.representation.RangeIn (code.system hcode).tileSet

/-- Canonical-code certificates give canonical singleton-seed universality. -/
theorem canonicalPointwiseUniversalAt_singletonSeed_of_certified
    (hcert : CanonicalCodeCertified platform slice) :
    CanonicalPointwiseUniversalAt.{u, v} platform 1 slice
      SingletonSeedTemperatureOneATAM.{u} :=
  CanonicalPointwiseUniversalAt.of_coversUpTo coversUpTo_singletonSeed
    fun code hcode hadmissible => hcert code hcode hadmissible

/-- **The semantic positive theorem, reduced.**  Canonical-code certificates
on a fixed platform give pointwise universality for every finite stable
temperature-one target seed. -/
theorem pointwiseUniversalAt_finiteSeed_of_certified
    (hcert : CanonicalCodeCertified platform slice) :
    PointwiseUniversalAt platform 1 slice FiniteSeedTemperatureOneATAM.{u} :=
  CanonicalPointwiseUniversalAt.finiteSeed_of_singleton
    (canonicalPointwiseUniversalAt_singletonSeed_of_certified platform slice hcert)

#print axioms EndgameAdmissible
#print axioms CanonicalCodeCertified
#print axioms canonicalPointwiseUniversalAt_singletonSeed_of_certified
#print axioms pointwiseUniversalAt_finiteSeed_of_certified

end Simulation
end Tile
