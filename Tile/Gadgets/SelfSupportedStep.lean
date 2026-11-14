/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.PhysicalBonds

@[expose] public section


/-!
# Steps whose enablement names its own support

A construction that grows inside an asynchronous environment has to show that
its next intended step is still available however far the environment happened
to get.  Quantifying over environment prefixes directly is expensive and, worse,
redundant: a reachable state already encodes them.

The cheap factorization separates the obligation into a monotone half and an
anti-monotone half.

* **Monotone.**  If the intended tile takes a positive bond from one *named*
  neighbour, its enablement does not depend on anything else in the assembly.
  At temperature one attachment strength is a sum over faces, so extra occupied
  neighbours can only add strength; the named bond cannot be taken away.  So
  enablement by a named support survives arbitrary further growth.
* **Anti-monotone.**  Vacancy of the target cell is destroyed by growth, not
  preserved by it.

Neither half suffices alone.  Vacancy gives no binding witness; a named support
does not stop the environment occupying the target first.  Together they give
exactly the step.

This file states both halves once.  `SelfSupported` is the monotone half made
explicit -- it carries the support direction and the neighbour's tile as data,
so that the transport lemma below has something to preserve rather than having
to re-derive a witness.
-/

set_option autoImplicit false

namespace Tile
namespace Gadgets
namespace SelfSupportedStep

open Tile.ATAM
open Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A step at `p` placing `tile`, whose enablement is witnessed by one named
neighbour rather than by the assembly at large. -/
structure SelfSupported (S : System d Label) (raw : RawAssembly d (GluePort Label))
    (p : Geometry.Position d) (tile : TileType d (GluePort Label)) where
  /-- The face of `p` the support arrives on. -/
  direction : Geometry.Direction d
  /-- The neighbouring tile that supplies the bond. -/
  supportTile : TileType d (GluePort Label)
  /-- It really is there. -/
  support_present :
    raw (Geometry.Position.translate direction.step p) = some supportTile
  /-- It is a tile of the system. -/
  support_mem : supportTile ∈ S.tileSet
  /-- And it bonds positively. -/
  bond_pos : 0 < bondStrength S.glue.interactionLaw tile supportTile direction

namespace SelfSupported

variable {S : System d Label} {raw : RawAssembly d (GluePort Label)}
    {p : Geometry.Position d} {tile : TileType d (GluePort Label)}

/-- **The monotone half.**  A named support survives arbitrary further growth:
any assembly that preserves the occupied cells of `raw` still witnesses the same
step.

Nothing is assumed about what else the larger assembly contains.  This is what
makes an enablement argument independent of how far an asynchronous environment
happened to get. -/
def mono (h : SelfSupported S raw p tile)
    {larger : RawAssembly d (GluePort Label)}
    (hpreserve : ∀ q, raw q ≠ none → larger q = raw q) :
    SelfSupported S larger p tile where
  direction := h.direction
  supportTile := h.supportTile
  support_present := by
    rw [hpreserve _ (by rw [h.support_present]; exact Option.some_ne_none _)]
    exact h.support_present
  support_mem := h.support_mem
  bond_pos := h.bond_pos

/-- **The two halves together give the step.**  A named support plus vacancy of
the target is exactly an attachment, at temperature one. -/
theorem canAttach (h : SelfSupported S raw p tile)
    (htemp : S.temperature = 1) {state : S.State} (hstate : state.1 = raw)
    (hmem : tile ∈ S.tileSet)
    (hvac : Configuration.Vacant state.1 p) :
    S.CanAttach state p tile := by
  refine (Tile.Checker.canAttach_one_neighbor_iff S htemp state p tile).2
    ⟨hmem, hvac, h.direction, h.supportTile, ?_, h.support_mem, h.bond_pos⟩
  rw [hstate]
  exact h.support_present

/-- The step is available in any larger assembly that preserves the support and
leaves the target vacant.  This is the form an environment-parameterised
obligation consumes: the environment is arbitrary, and only the target cell's
vacancy is asked of it. -/
theorem canAttach_of_larger (h : SelfSupported S raw p tile)
    (htemp : S.temperature = 1) (hmem : tile ∈ S.tileSet)
    {state : S.State}
    (hpreserve : ∀ q, raw q ≠ none → state.1 q = raw q)
    (hvac : Configuration.Vacant state.1 p) :
    S.CanAttach state p tile :=
  (h.mono hpreserve).canAttach htemp rfl hmem hvac

end SelfSupported

/-- The anti-monotone half, isolated: an environment that never occupies the
route's cells leaves every one of them vacant. -/
def AvoidsRoute (raw : RawAssembly d (GluePort Label))
    (route : Set (Geometry.Position d)) : Prop :=
  ∀ q ∈ route, raw q = none

omit [DecidableEq Label] in
theorem vacant_of_avoidsRoute {raw : RawAssembly d (GluePort Label)}
    {route : Set (Geometry.Position d)} (h : AvoidsRoute raw route)
    {p : Geometry.Position d} (hp : p ∈ route) :
    Configuration.Vacant raw p :=
  h p hp

/-- **The obligation, factored.**  A route step is enabled in an arbitrary
environment exactly when the environment preserves the named support and avoids
the route.  Nothing else about the environment appears. -/
theorem step_enabled_in_environment {S : System d Label}
    {raw : RawAssembly d (GluePort Label)} {p : Geometry.Position d}
    {tile : TileType d (GluePort Label)} {route : Set (Geometry.Position d)}
    (h : SelfSupported S raw p tile) (htemp : S.temperature = 1)
    (hmem : tile ∈ S.tileSet) (hp : p ∈ route)
    {state : S.State}
    (hpreserve : ∀ q, raw q ≠ none → state.1 q = raw q)
    (havoid : AvoidsRoute state.1 route) :
    S.CanAttach state p tile :=
  h.canAttach_of_larger htemp hmem hpreserve (vacant_of_avoidsRoute havoid hp)

end SelfSupportedStep
end Gadgets
end Tile
