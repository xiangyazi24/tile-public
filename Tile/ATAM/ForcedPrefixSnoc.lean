/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.ForcedPrefix

@[expose] public section


/-!
# Appending one forced step to a forced prefix

`ForcedPrefix.prepend` adds a stage at the front, which is what a construction
does when it discovers an earlier cause.  A protocol that keeps running does the
opposite: it has a forced prefix, proves the exact whole-lattice frontier at its
final state, and wants the prefix one step longer.

`ForcedPrefix.ofFrontiers` cannot serve here.  It asks for a frontier at *every*
state including the last, and the last state's frontier is precisely the next
open question — a construction that is still growing does not have it.  What is
available is the frontier at the *previous* last state, which is exactly one
singleton, and that is what `snoc` consumes.

The new final state is not postulated: it is `attachState` of the recorded one,
so `next` is proof irrelevance and no assembly is re-derived.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM
namespace ForcedPrefix

variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable {S : System d Label} {N : ℕ}

/-- The one attachment the frontier permits at the recorded final state. -/
theorem snocLegal (P : ForcedPrefix S N)
    (pos : Geometry.Position d) (tile : TileType d (GluePort Label))
    (frontier : ∀ p t,
      S.CanAttach (P.state (Fin.last N)) p t ↔ (p = pos ∧ t = tile)) :
    S.CanAttach (P.state (Fin.last N)) pos tile :=
  (frontier pos tile).2 ⟨rfl, rfl⟩

/-- **One more forced step.**  The trace gains a state and a placement; the
`unique` field of the new stage is the supplied frontier and every earlier
stage keeps its own. -/
def snoc (P : ForcedPrefix S N)
    (pos : Geometry.Position d) (tile : TileType d (GluePort Label))
    (frontier : ∀ p t,
      S.CanAttach (P.state (Fin.last N)) p t ↔ (p = pos ∧ t = tile)) :
    ForcedPrefix S (N + 1) where
  state := Fin.snoc P.state
    (S.attachState (P.state (Fin.last N)) pos tile (snocLegal P pos tile frontier))
  pos := Fin.snoc P.pos pos
  tile := Fin.snoc P.tile tile
  legal i := by
    induction i using Fin.lastCases with
    | last =>
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact snocLegal P pos tile frontier
    | cast j =>
        simp only [Fin.snoc_castSucc]
        exact P.legal j
  next i := by
    apply Subtype.ext
    rw [S.attachState_val]
    induction i using Fin.lastCases with
    | last =>
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.succ_last]
        rw [S.attachState_val]
    | cast j =>
        simp only [Fin.succ_castSucc, Fin.snoc_castSucc]
        exact (P.state_succ_raw j).symm
  unique i p t := by
    induction i using Fin.lastCases with
    | last =>
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact frontier p t
    | cast j =>
        simp only [Fin.snoc_castSucc]
        exact P.unique j p t

/-- The state the appended step produces. -/
def snocFinish (P : ForcedPrefix S N)
    (pos : Geometry.Position d) (tile : TileType d (GluePort Label))
    (frontier : ∀ p t,
      S.CanAttach (P.state (Fin.last N)) p t ↔ (p = pos ∧ t = tile)) :
    S.State :=
  S.attachState (P.state (Fin.last N)) pos tile (snocLegal P pos tile frontier)

@[simp] theorem snoc_state_castSucc (P : ForcedPrefix S N)
    (pos : Geometry.Position d) (tile : TileType d (GluePort Label))
    (frontier : ∀ p t,
      S.CanAttach (P.state (Fin.last N)) p t ↔ (p = pos ∧ t = tile))
    (i : Fin (N + 1)) :
    (snoc P pos tile frontier).state i.castSucc = P.state i := by
  simp [snoc]

@[simp] theorem snoc_state_last (P : ForcedPrefix S N)
    (pos : Geometry.Position d) (tile : TileType d (GluePort Label))
    (frontier : ∀ p t,
      S.CanAttach (P.state (Fin.last N)) p t ↔ (p = pos ∧ t = tile)) :
    (snoc P pos tile frontier).state (Fin.last (N + 1)) =
      snocFinish P pos tile frontier := by
  simp [snoc, snocFinish]

/-- The appended state as a raw placement on the previous one.  Stated at the
raw level so a caller can chain state identities without transporting
attachment proofs. -/
theorem snoc_state_last_val (P : ForcedPrefix S N)
    (pos : Geometry.Position d) (tile : TileType d (GluePort Label))
    (frontier : ∀ p t,
      S.CanAttach (P.state (Fin.last N)) p t ↔ (p = pos ∧ t = tile)) :
    ((snoc P pos tile frontier).state (Fin.last (N + 1))).1 =
      (P.state (Fin.last N)).1.place pos tile := by
  rw [snoc_state_last]
  exact S.attachState_val _ _ _ _

@[simp] theorem snoc_state_zero (P : ForcedPrefix S N)
    (pos : Geometry.Position d) (tile : TileType d (GluePort Label))
    (frontier : ∀ p t,
      S.CanAttach (P.state (Fin.last N)) p t ↔ (p = pos ∧ t = tile)) :
    (snoc P pos tile frontier).state 0 = P.state 0 := by
  rw [show (0 : Fin (N + 2)) = (0 : Fin (N + 1)).castSucc from
    (Fin.castSucc_zero).symm, snoc_state_castSucc]

#print axioms snocLegal
#print axioms snoc
#print axioms snoc_state_castSucc
#print axioms snoc_state_last
#print axioms snoc_state_zero
#print axioms snocFinish
#print axioms snoc_state_last_val

end ForcedPrefix
end ATAM
end Tile
