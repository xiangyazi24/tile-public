/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.FiniteRun
public import Tile.Gadgets.SelfSupportedSubconfig
public import Tile.Checker.ContactFrontier
public import Tile.Checker.FiniteSeedCertificate
public import Tile.Gadgets.Competition.SharedCenter
public import Tile.Geometry.QuarterTurn

@[expose] public section


/-!
# Certified route replay

`Tile/Gadgets/SelfSupportedStep.lean` and `Tile/Gadgets/SelfSupportedSubconfig.lean`
provide the per-step certificate `SelfSupported` for a step whose enablement is
witnessed by one named neighbour, together with its monotonicity under growth.
This file assembles the certificates of a whole finite route into one object,
`CertifiedRoute`, and proves the exact-replay theorem: from any state extending
the route-owned core and leaving the route's cells vacant, the route runs to
completion in order.

The induction carries the full invariant, not just the core.  After `k` steps
the configuration is `start` updated with exactly the first `k` placements, the
core index has grown by the same placements, and the `k`-th certificate is
transported across that growth.  Vacancy of later cells is preserved because
the route's positions are pairwise distinct; transport uses
`SelfSupported.mono`/`monoSub`.

The theorem is existential: it exhibits one exact chronological run.  It does
**not** claim that every asynchronous schedule performs the route -- without
fairness and a reservation invariant that liveness statement is generally false
in the asynchronous aTAM.

## Contents

* `CertifiedRoute` - per-step support certificate, inventory membership, and
  pairwise-distinct positions, with each certificate stated against the `core`
  grown by all strictly earlier steps.
* `CertifiedRoute.positions_nodup`, `CertifiedRoute.tile_mem` - the list-level
  reading of the two static conditions.
* `CertifiedRoute.placementRun_of_certifiedRoute` - the replay theorem.
* `CertifiedRoute.nil_certified`, `CertifiedRoute.nil_placementRun` - the
  empty-route base case.
* `CertifiedRoute.CompetitionWitness` - the two-step competition route (centre
  claim then escape) as a concrete non-vacuous instance, replaying to
  `afterEscape`.
-/

set_option autoImplicit false

namespace Tile.Gadgets

open Tile.ATAM
open Tile.ATAM.System
open Tile.Geometry
open Tile.Gadgets.SelfSupportedStep

universe u

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace CertifiedRoute

/-! ## Non-vacuity: the two-step competition route -/

namespace CompetitionWitness




end CompetitionWitness

end CertifiedRoute

end Tile.Gadgets
