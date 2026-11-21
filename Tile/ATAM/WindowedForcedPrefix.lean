/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Advance
import Tile.ATAM.ForcedPrefixSnoc


/-!
# Window-local certificates for forced prefixes


This module isolates the finite radius-one facts needed to turn a local
attachment certificate into the exact whole-lattice frontier consumed by
`ForcedPrefix.snoc`.


Nothing here is specific to Uniform87.  There is no enumeration of a whole row
or whole assembly: the only finite geometry is one cell and its face-neighbours.
-/


set_option autoImplicit false


namespace Tile
namespace ATAM
namespace WindowedForcedPrefix


variable {d : ℕ} {Label : Type*} [DecidableEq Label]


/-- A cell together with all of its face-neighbours. -/
def closedNeighbourhood (p : Geometry.Position d) :
    Finset (Geometry.Position d) := by
  classical
  exact insert p (Finset.univ.image (nbr p))


@[simp]
theorem self_mem_closedNeighbourhood (p : Geometry.Position d) :
    p ∈ closedNeighbourhood p := by
  classical
  unfold closedNeighbourhood
  exact Finset.mem_insert_self p _


/-- Every face-neighbour lies in the closed neighbourhood. -/
theorem nbr_mem_closedNeighbourhood (p : Geometry.Position d)
    (e : Geometry.Direction d) :
    nbr p e ∈ closedNeighbourhood p := by
  classical
  unfold closedNeighbourhood
  apply Finset.mem_insert_of_mem
  exact Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩


/-- Membership in the radius-one window is exactly self-or-one-face-step. -/
theorem mem_closedNeighbourhood_iff (p q : Geometry.Position d) :
    q ∈ closedNeighbourhood p ↔
      q = p ∨ ∃ e : Geometry.Direction d, q = nbr p e := by
  classical
  constructor
  · intro h
    have h' : q = p ∨ q ∈ Finset.univ.image (nbr p) := by
      simpa [closedNeighbourhood] using h
    rcases h' with hqp | himage
    · exact Or.inl hqp
    · rcases Finset.mem_image.mp himage with ⟨e, _he, heq⟩
      exact Or.inr ⟨e, heq.symm⟩
  · rintro (rfl | ⟨e, rfl⟩)
    · exact self_mem_closedNeighbourhood _
    · exact nbr_mem_closedNeighbourhood _ _


/-- Radius-one neighbourhood membership is symmetric. -/
theorem mem_closedNeighbourhood_comm (p q : Geometry.Position d) :
    q ∈ closedNeighbourhood p ↔ p ∈ closedNeighbourhood q := by
  constructor
  · intro h
    rcases (mem_closedNeighbourhood_iff p q).1 h with hqp | ⟨e, hq⟩
    · subst q
      exact self_mem_closedNeighbourhood p
    · apply (mem_closedNeighbourhood_iff q p).2
      refine Or.inr ⟨e.opposite, ?_⟩
      calc
        p = nbr (nbr p e) e.opposite := (nbr_nbr_opposite p e).symm
        _ = nbr q e.opposite := by rw [hq]
  · intro h
    rcases (mem_closedNeighbourhood_iff q p).1 h with hpq | ⟨e, hp⟩
    · subst p
      exact self_mem_closedNeighbourhood q
    · apply (mem_closedNeighbourhood_iff p q).2
      refine Or.inr ⟨e.opposite, ?_⟩
      calc
        q = nbr (nbr q e) e.opposite := (nbr_nbr_opposite q e).symm
        _ = nbr p e.opposite := by rw [hp]


/-- The exact attachment frontier, retaining both position and tile identity. -/
def gridFrontier (S : System d Label) (st : S.State) :
    Set (Geometry.Position d × TileType d (GluePort Label)) :=
  {move | S.CanAttach st move.1 move.2}


/-- Inside `window`, the frontier consists of exactly the advertised move.
The explicit `pos ∈ window` field makes the local certificate self-contained. -/
def ExactMove (S : System d Label) (st : S.State)
    (window : Finset (Geometry.Position d))
    (pos : Geometry.Position d) (tile : TileType d (GluePort Label)) : Prop :=
  pos ∈ window ∧
    ∀ p t, p ∈ window →
      ((p, t) ∈ gridFrontier S st ↔ (p = pos ∧ t = tile))


/-- No attachment of any inventory tile is enabled outside `window`. -/
def OutsideInert (S : System d Label) (st : S.State)
    (window : Finset (Geometry.Position d)) : Prop :=
  ∀ p t, p ∉ window → (p, t) ∉ gridFrontier S st


/-- `CanAttach` at `p` reads only `p` and its face-neighbours.


This is derived directly from the actual definition of `EnabledAt`: vacancy
reads `p`, while every summand of `attachmentStrength` reads exactly `nbr p e`.
The inventory conjunct is independent of the assembly. -/
theorem canAttach_congr_on_closedNeighbourhood (S : System d Label)
    (a b : S.State) (p : Geometry.Position d)
    (tile : TileType d (GluePort Label))
    (hagree : ∀ q, q ∈ closedNeighbourhood p → a.1 q = b.1 q) :
    S.CanAttach a p tile ↔ S.CanAttach b p tile := by
  have hp : a.1 p = b.1 p :=
    hagree p (self_mem_closedNeighbourhood p)
  have hstrength :
      attachmentStrength S.glue.interactionLaw a.1 p tile =
        attachmentStrength S.glue.interactionLaw b.1 p tile := by
    unfold attachmentStrength
    apply Finset.sum_congr rfl
    intro e _
    unfold contribution
    rw [hagree (Geometry.Position.translate e.step p) (by
      simpa [nbr] using (nbr_mem_closedNeighbourhood p e))]
  unfold System.CanAttach EnabledAt Configuration.Vacant
  rw [hp, hstrength]


/-- Inserting one enabled tile can change the exact attachment frontier only at
that cell or one of its face-neighbours.  Away from that closed neighbourhood,
not merely frontier membership but the full `(position,tile)` fact is unchanged. -/
theorem frontier_after_insert_changes_only_near (S : System d Label)
    (st : S.State) (pos : Geometry.Position d)
    (tile : TileType d (GluePort Label))
    (hattach : S.CanAttach st pos tile)
    {q : Geometry.Position d} {candidate : TileType d (GluePort Label)}
    (hfar : q ∉ closedNeighbourhood pos) :
    (q, candidate) ∈
        gridFrontier S (S.attachState st pos tile hattach) ↔
      (q, candidate) ∈ gridFrontier S st := by
  have hposFar : pos ∉ closedNeighbourhood q := by
    intro hposNear
    exact hfar ((mem_closedNeighbourhood_comm pos q).2 hposNear)
  have hagree :
      ∀ r, r ∈ closedNeighbourhood q →
        (S.attachState st pos tile hattach).1 r = st.1 r := by
    intro r hr
    rw [S.attachState_val st pos tile hattach]
    have hrne : r ≠ pos := by
      intro hre
      subst r
      exact hposFar hr
    simp [Configuration.place, hrne]
  change
    S.CanAttach (S.attachState st pos tile hattach) q candidate ↔
      S.CanAttach st q candidate
  exact canAttach_congr_on_closedNeighbourhood S
    (S.attachState st pos tile hattach) st q candidate hagree


/-- Lift an exact finite-window move plus exterior inertness to precisely the
whole-lattice singleton frontier required by `ForcedPrefix.snoc`. -/
theorem one_forced_of_exactMove (S : System d Label)
    {st : S.State} {window : Finset (Geometry.Position d)}
    (pos : Geometry.Position d) (tile : TileType d (GluePort Label))
    (hexact : ExactMove S st window pos tile)
    (houtside : OutsideInert S st window) :
    ∀ p t, S.CanAttach st p t ↔ (p = pos ∧ t = tile) := by
  unfold ExactMove at hexact
  unfold OutsideInert at houtside
  rcases hexact with ⟨hpos, hwindow⟩
  intro p t
  constructor
  · intro hattach
    have hfront : (p, t) ∈ gridFrontier S st := by
      simpa [gridFrontier] using hattach
    by_cases hp : p ∈ window
    · exact (hwindow p t hp).1 hfront
    · exact (houtside p t hp hfront).elim
  · rintro ⟨hp, ht⟩
    rw [hp, ht]
    have hfront : (pos, tile) ∈ gridFrontier S st :=
      (hwindow pos tile hpos).2 ⟨rfl, rfl⟩
    simpa [gridFrontier] using hfront


/-- Exterior inertness survives a placement when the placement's entire
radius-one blast neighbourhood is contained in the protected window. -/
theorem outsideInert_persists_after_local_step (S : System d Label)
    (st : S.State) (window : Finset (Geometry.Position d))
    (pos : Geometry.Position d) (tile : TileType d (GluePort Label))
    (hattach : S.CanAttach st pos tile)
    (hlocal : closedNeighbourhood pos ⊆ window)
    (houtside : OutsideInert S st window) :
    OutsideInert S (S.attachState st pos tile hattach) window := by
  unfold OutsideInert at houtside ⊢
  intro q t hqOutside hnew
  have hfar : q ∉ closedNeighbourhood pos := by
    intro hqNear
    exact hqOutside (hlocal hqNear)
  have hold : (q, t) ∈ gridFrontier S st :=
    (frontier_after_insert_changes_only_near S st pos tile hattach
      (q := q) (candidate := t) hfar).1 hnew
  exact houtside q t hqOutside hold


end WindowedForcedPrefix
end ATAM
end Tile

#print axioms Tile.ATAM.WindowedForcedPrefix.self_mem_closedNeighbourhood
#print axioms Tile.ATAM.WindowedForcedPrefix.nbr_mem_closedNeighbourhood
#print axioms Tile.ATAM.WindowedForcedPrefix.mem_closedNeighbourhood_iff
#print axioms Tile.ATAM.WindowedForcedPrefix.mem_closedNeighbourhood_comm
#print axioms Tile.ATAM.WindowedForcedPrefix.canAttach_congr_on_closedNeighbourhood
#print axioms Tile.ATAM.WindowedForcedPrefix.frontier_after_insert_changes_only_near
#print axioms Tile.ATAM.WindowedForcedPrefix.one_forced_of_exactMove
#print axioms Tile.ATAM.WindowedForcedPrefix.outsideInert_persists_after_local_step
