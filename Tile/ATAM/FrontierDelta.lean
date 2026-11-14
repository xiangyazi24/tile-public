/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.Frontier

@[expose] public section


/-!
# Named finite delta for an exact carried frontier

The executable definitions below contain no occurrence of `CanAttach`.
-/

namespace Tile
namespace ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable [DecidableEq (Geometry.Position d)]
variable [DecidableEq (TileType d (GluePort Label))]

def eraseMovesAt
    (n : Geometry.Position d)
    (moves : Finset
      (Geometry.Position d × TileType d (GluePort Label))) :
    Finset (Geometry.Position d × TileType d (GluePort Label)) :=
  moves.filter fun move => move.1 ≠ n

omit [DecidableEq Label]
  [DecidableEq (TileType d (GluePort Label))] in
@[simp]
theorem mem_eraseMovesAt
    {n : Geometry.Position d}
    {moves : Finset
      (Geometry.Position d × TileType d (GluePort Label))}
    {move : Geometry.Position d × TileType d (GluePort Label)} :
    move ∈ eraseMovesAt n moves ↔ move ∈ moves ∧ move.1 ≠ n := by
  simp [eraseMovesAt]

/-- Exact existing finite gain, under the D1 name. -/
def newSupportMoves
    (S : System d Label)
    (A : RawAssembly d (GluePort Label))
    (n : Geometry.Position d)
    (u : TileType d (GluePort Label)) :
    Finset (Geometry.Position d × TileType d (GluePort Label)) :=
  newMoves S A n u

@[simp]
theorem mem_newSupportMoves
    {S : System d Label}
    {A : RawAssembly d (GluePort Label)}
    {n p : Geometry.Position d}
    {u t : TileType d (GluePort Label)} :
    (p, t) ∈ newSupportMoves S A n u ↔
      t ∈ S.tileSet ∧ Configuration.Vacant A p ∧
        NewSupport S.glue.interactionLaw n u p t := by
  simpa [newSupportMoves] using
    (mem_newMoves (S := S) (A := A) (n := n) (p := p) (u := u) (t := t))

@[simp]
theorem mem_newSupportMoves_iff_outward
    {S : System d Label}
    {A : RawAssembly d (GluePort Label)}
    {n p : Geometry.Position d}
    {u t : TileType d (GluePort Label)} :
    (p, t) ∈ newSupportMoves S A n u ↔
      t ∈ S.tileSet ∧ Configuration.Vacant A p ∧
        ∃ e : Geometry.Direction d,
          nbr n e = p ∧
            0 < S.glue.interactionLaw.strength (t e.opposite) (u e) := by
  rw [mem_newSupportMoves, newSupport_iff_outward]

theorem target_ne_of_mem_newSupportMoves
    {S : System d Label}
    {A : RawAssembly d (GluePort Label)}
    {n p : Geometry.Position d}
    {u t : TileType d (GluePort Label)}
    (h : (p, t) ∈ newSupportMoves S A n u) : p ≠ n := by
  rcases (mem_newSupportMoves_iff_outward
    (S := S) (A := A) (n := n) (p := p) (u := u) (t := t)).mp h with
    ⟨_, _, e, he, _⟩
  intro hpn
  exact (nbr_ne_self n e) (he.trans hpn)

def frontierDelta
    (S : System d Label)
    (A : RawAssembly d (GluePort Label))
    (n : Geometry.Position d)
    (u : TileType d (GluePort Label))
    (oldMoves : Finset
      (Geometry.Position d × TileType d (GluePort Label))) :
    Finset (Geometry.Position d × TileType d (GluePort Label)) :=
  eraseMovesAt n oldMoves ∪ newSupportMoves S A n u

@[simp]
theorem mem_frontierDelta_raw
    {S : System d Label}
    {A : RawAssembly d (GluePort Label)}
    {n : Geometry.Position d}
    {u : TileType d (GluePort Label)}
    {oldMoves : Finset
      (Geometry.Position d × TileType d (GluePort Label))}
    {move : Geometry.Position d × TileType d (GluePort Label)} :
    move ∈ frontierDelta S A n u oldMoves ↔
      (move ∈ oldMoves ∧ move.1 ≠ n) ∨
        move ∈ newSupportMoves S A n u := by
  rw [frontierDelta, Finset.mem_union, mem_eraseMovesAt]

@[simp]
theorem mem_frontierDelta
    {S : System d Label}
    {A : RawAssembly d (GluePort Label)}
    {n p : Geometry.Position d}
    {u t : TileType d (GluePort Label)}
    {oldMoves : Finset
      (Geometry.Position d × TileType d (GluePort Label))} :
    (p, t) ∈ frontierDelta S A n u oldMoves ↔
      ((p, t) ∈ oldMoves ∧ p ≠ n) ∨
        (t ∈ S.tileSet ∧ Configuration.Vacant A p ∧
          NewSupport S.glue.interactionLaw n u p t) := by
  rw [mem_frontierDelta_raw, mem_newSupportMoves]

omit [DecidableEq (Geometry.Position d)]
  [DecidableEq (TileType d (GluePort Label))] in
/-- Signature pin for the existing semantic theorem. -/
theorem canAttach_attachState_iff_delta
    (S : System d Label)
    (hτ : S.temperature = 1)
    (st : S.State)
    {n : Geometry.Position d}
    {u : TileType d (GluePort Label)}
    (hu : S.CanAttach st n u)
    (p : Geometry.Position d)
    (t : TileType d (GluePort Label)) :
    S.CanAttach (S.attachState st n u hu) p t ↔
      p ≠ n ∧
        (S.CanAttach st p t ∨
          (t ∈ S.tileSet ∧ Configuration.Vacant st.1 p ∧
            NewSupport S.glue.interactionLaw n u p t)) :=
  canAttach_attachState_iff S hτ st hu p t

/-- Exact finite-delta/whole-lattice bridge. -/
theorem mem_frontierDelta_iff_canAttach
    {S : System d Label}
    {st : S.State}
    (F : EnabledFrontier S st)
    (hτ : S.temperature = 1)
    {n : Geometry.Position d}
    {u : TileType d (GluePort Label)}
    (hu : S.CanAttach st n u)
    (p : Geometry.Position d)
    (t : TileType d (GluePort Label)) :
    (p, t) ∈ frontierDelta S st.1 n u F.moves ↔
      S.CanAttach (S.attachState st n u hu) p t := by
  rw [frontierDelta, Finset.mem_union, mem_eraseMovesAt,
    canAttach_attachState_iff_delta S hτ st hu p t, F.exact]
  constructor
  · rintro (⟨hold, hpn⟩ | hnew)
    · exact ⟨hpn, Or.inl hold⟩
    · refine ⟨target_ne_of_mem_newSupportMoves hnew, Or.inr ?_⟩
      exact (mem_newSupportMoves
        (S := S) (A := st.1) (n := n) (p := p) (u := u) (t := t)).mp hnew
  · rintro ⟨hpn, hold | hnew⟩
    · exact Or.inl ⟨hold, hpn⟩
    · exact Or.inr ((mem_newSupportMoves
        (S := S) (A := st.1) (n := n) (p := p) (u := u) (t := t)).mpr hnew)

/-- The existing constructor's data field is definitionally this delta. -/
@[simp]
theorem EnabledFrontier.advance_moves_eq_frontierDelta
    {S : System d Label}
    {st : S.State}
    (F : EnabledFrontier S st)
    (hτ : S.temperature = 1)
    {n : Geometry.Position d}
    {u : TileType d (GluePort Label)}
    (hu : S.CanAttach st n u) :
    (F.advance hτ hu).moves = frontierDelta S st.1 n u F.moves := by
  rfl

omit [DecidableEq (Geometry.Position d)]
  [DecidableEq (TileType d (GluePort Label))] in
/-- Physical post-state independence from the proof term licensing the move. -/
theorem System.attachState_proof_irrel
    (S : System d Label)
    (st : S.State)
    (n : Geometry.Position d)
    (u : TileType d (GluePort Label))
    (h₁ h₂ : S.CanAttach st n u) :
    S.attachState st n u h₁ = S.attachState st n u h₂ := by
  apply Subtype.ext
  rfl

end ATAM
end Tile
