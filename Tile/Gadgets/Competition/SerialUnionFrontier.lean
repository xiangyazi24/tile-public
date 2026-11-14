/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.PhysicalBonds

@[expose] public section


/-!
# The temperature-one frontier of a union of serial threads

A racing gadget at temperature one cannot seal a losing branch by cooperation:
one positive bond from any occupied neighbour suffices for attachment.  The
only tool is geometry.  This file isolates the purely local fact that makes the
geometric argument work for any number of independently scheduled threads.

Each thread owns a sub-configuration `own i` of the current state.  Its
*exposure* is the set of placements `(p, tile)` for which some tile of `own i`
offers a positive bond toward a cell `p` vacant in `own i`.  At temperature one
the whole-state frontier is contained in the union of the thread exposures,
because the supporting neighbour of any attachment belongs to some thread and
a cell vacant in the whole state is vacant in that thread.  Conversely every
exposed placement whose cell is vacant in the whole state is attachable.

So a four-probe race is clean in every interleaving as soon as each thread's
exposure, computed in isolation against the complete stock, is exactly its own
next move (the solo forced-prefix census), and the threads' footprints meet
only at the contested centre: then the union of exposures is the union of the
next moves.  Nothing here mentions sides, rotations, or a particular stock.
-/

set_option autoImplicit false

namespace Tile
namespace Gadgets
namespace Competition
namespace SerialUnionFrontier

open Tile.ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Placements exposed by a partial configuration `own` against the stock of
`S`: an inventory tile at a cell vacant in `own` that forms a positive bond with
a tile of `own`. -/
def Exposed (S : System d Label) (own : RawAssembly d (GluePort Label))
    (p : Geometry.Position d) (tile : TileType d (GluePort Label)) : Prop :=
  tile ∈ S.tileSet ∧ Configuration.Vacant own p ∧
    ∃ direction neighbor,
      own (Geometry.Position.translate direction.step p) = some neighbor ∧
        0 < bondStrength S.glue.interactionLaw tile neighbor direction

/-- A family of owned sub-configurations covering a state. -/
structure ThreadCover (S : System d Label) (st : S.State) (ι : Type*) where
  own : ι → RawAssembly d (GluePort Label)
  sub : ∀ i q u, own i q = some u → st.1 q = some u
  cover : ∀ q u, st.1 q = some u → ∃ i, own i q = some u

/-- **Forward half.**  At temperature one every attachment of the whole state
is exposed by some thread. -/
theorem exists_exposed_of_canAttach (S : System d Label)
    (htemp : S.temperature = 1) {st : S.State} {ι : Type*}
    (T : ThreadCover S st ι) {p : Geometry.Position d}
    {tile : TileType d (GluePort Label)} (h : S.CanAttach st p tile) :
    ∃ i, Exposed S (T.own i) p tile := by
  obtain ⟨htile, hvac, direction, neighbor, hneighbor, -, hbond⟩ :=
    (Tile.Checker.canAttach_one_neighbor_iff S htemp st p tile).1 h
  obtain ⟨i, hi⟩ := T.cover _ _ hneighbor
  have hv : Configuration.Vacant (T.own i) p := by
    unfold Configuration.Vacant
    cases hown : T.own i p with
    | none => rfl
    | some u =>
        have hsome := T.sub i p u hown
        unfold Configuration.Vacant at hvac
        rw [hsome] at hvac
        exact absurd hvac (Option.some_ne_none u)
  exact ⟨i, htile, hv, direction, neighbor, hi, hbond⟩

/-- **Reverse half.**  An exposed placement whose cell is vacant in the whole
state is attachable there. -/
theorem canAttach_of_exposed (S : System d Label)
    (htemp : S.temperature = 1) {st : S.State} {ι : Type*}
    (T : ThreadCover S st ι) {i : ι} {p : Geometry.Position d}
    {tile : TileType d (GluePort Label)}
    (hexp : Exposed S (T.own i) p tile) (hvac : Configuration.Vacant st.1 p) :
    S.CanAttach st p tile := by
  obtain ⟨htile, -, direction, neighbor, hneighbor, hbond⟩ := hexp
  refine (Tile.Checker.canAttach_one_neighbor_iff S htemp st p tile).2
    ⟨htile, hvac, direction, neighbor, T.sub i _ _ hneighbor, ?_, hbond⟩
  exact st.2.1 _ _ (T.sub i _ _ hneighbor)

/-- **Union frontier.**  The whole-state frontier is exactly the union of the
thread exposures restricted to cells vacant in the whole state. -/
theorem canAttach_iff_exists_exposed (S : System d Label)
    (htemp : S.temperature = 1) {st : S.State} {ι : Type*}
    (T : ThreadCover S st ι) (p : Geometry.Position d)
    (tile : TileType d (GluePort Label)) :
    S.CanAttach st p tile ↔
      Configuration.Vacant st.1 p ∧ ∃ i, Exposed S (T.own i) p tile := by
  constructor
  · intro h
    exact ⟨((Tile.Checker.canAttach_one_neighbor_iff S htemp st p tile).1 h).2.1,
      exists_exposed_of_canAttach S htemp T h⟩
  · rintro ⟨hvac, i, hexp⟩
    exact canAttach_of_exposed S htemp T hexp hvac

/-- **Race frontier from local next moves.**  If each thread's exposure is
contained in a declared set of next moves `next i`, the whole-state frontier is
contained in the union of those next moves.  This is the step that turns the
solo forced-prefix census of each probe into a statement about every
interleaving of all probes: no cross-thread term can appear. -/
theorem canAttach_mem_next (S : System d Label)
    (htemp : S.temperature = 1) {st : S.State} {ι : Type*}
    (T : ThreadCover S st ι)
    (next : ι → Geometry.Position d → TileType d (GluePort Label) → Prop)
    (hnext : ∀ i p tile, Exposed S (T.own i) p tile → next i p tile)
    {p : Geometry.Position d} {tile : TileType d (GluePort Label)}
    (h : S.CanAttach st p tile) : ∃ i, next i p tile := by
  obtain ⟨i, hi⟩ := exists_exposed_of_canAttach S htemp T h
  exact ⟨i, hnext i p tile hi⟩

/-- **Permanent loser inertness, local form.**  A thread whose exposure lies
entirely on cells that are occupied in the whole state contributes nothing to
the frontier.  For a losing probe this is the situation after the centre is
taken: its only exposed placement is the claim at the centre. -/
theorem not_exposed_contribution_of_occupied (S : System d Label)
    (htemp : S.temperature = 1) {st : S.State} {ι : Type*}
    (T : ThreadCover S st ι) {i : ι}
    (hdead : ∀ p tile, Exposed S (T.own i) p tile → ¬ Configuration.Vacant st.1 p)
    {p : Geometry.Position d} {tile : TileType d (GluePort Label)}
    (h : S.CanAttach st p tile) :
    ∃ j, j ≠ i ∧ Exposed S (T.own j) p tile := by
  obtain ⟨j, hj⟩ := exists_exposed_of_canAttach S htemp T h
  refine ⟨j, ?_, hj⟩
  rintro rfl
  exact hdead p tile hj
    ((Tile.Checker.canAttach_one_neighbor_iff S htemp st p tile).1 h).2.1

end SerialUnionFrontier
end Competition
end Gadgets
end Tile

#print axioms Tile.Gadgets.Competition.SerialUnionFrontier.exists_exposed_of_canAttach
#print axioms Tile.Gadgets.Competition.SerialUnionFrontier.canAttach_of_exposed
#print axioms Tile.Gadgets.Competition.SerialUnionFrontier.canAttach_iff_exists_exposed
#print axioms Tile.Gadgets.Competition.SerialUnionFrontier.canAttach_mem_next
#print axioms Tile.Gadgets.Competition.SerialUnionFrontier.not_exposed_contribution_of_occupied
