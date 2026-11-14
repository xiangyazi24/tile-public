/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.DeclaredPass

@[expose] public section


/-!
# Local singleton frontier update

At temperature one, a checked singleton set of newly supported moves advances
a singleton frontier inside a window. The frontier outside the window is
unrestricted. The next move may lie outside the window; it is still enabled.
-/

set_option autoImplicit false

namespace Tile.ATAM.LocalFrontier

variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable [DecidableEq (Geometry.Position d)]
variable [DecidableEq (TileType d (GluePort Label))]

/-- A singleton newly supported move is enabled after the supporting placement. -/
theorem enabled_of_newMoves_singleton (S : System d Label)
    (hτ : S.temperature = 1) {st : S.State}
    (current next : Geometry.Position d × TileType d (GluePort Label))
    (hen : S.CanAttach st current.1 current.2)
    (hdelta : newMoves S st.1 current.1 current.2 = {next}) :
    S.CanAttach (S.attachState st current.1 current.2 hen) next.1 next.2 := by
  rcases next with ⟨q, v⟩
  have hnew : (q, v) ∈ newMoves S st.1 current.1 current.2 := by
    rw [hdelta]
    simp
  have hqne : q ≠ current.1 := by
    obtain ⟨e, he, _⟩ :=
      (newSupport_iff_outward S.glue.interactionLaw current.1 current.2 q v).mp
        ((mem_newMoves.mp hnew).2.2)
    intro h
    exact nbr_ne_self current.1 e (he.trans h)
  exact (canAttach_attachState_iff S hτ st hen q v).mpr
    ⟨hqne, Or.inr (mem_newMoves.mp hnew)⟩

/-- A local singleton frontier advances without requiring global uniqueness. -/
theorem advance_inside_singleton (S : System d Label)
    (hτ : S.temperature = 1) {st : S.State}
    (W : Set (Geometry.Position d))
    (current next : Geometry.Position d × TileType d (GluePort Label))
    (hfront : ∀ p ∈ W, ∀ t, S.CanAttach st p t ↔
      p = current.1 ∧ t = current.2)
    (hen : S.CanAttach st current.1 current.2)
    (hdelta : newMoves S st.1 current.1 current.2 = {next}) :
    ∀ p ∈ W, ∀ t, S.CanAttach (S.attachState st current.1 current.2 hen) p t ↔
      p = next.1 ∧ t = next.2 := by
  rcases next with ⟨q, v⟩
  intro p hp t
  constructor
  · intro ha
    rcases (canAttach_attachState_iff S hτ st hen p t).mp ha with
      ⟨hpne, hold | hgain⟩
    · exact False.elim (hpne ((hfront p hp t).mp hold).1)
    · have hm : (p, t) ∈ newMoves S st.1 current.1 current.2 :=
        mem_newMoves.mpr hgain
      rw [hdelta] at hm
      simpa only [Finset.mem_singleton, Prod.mk.injEq] using hm
  · rintro ⟨rfl, rfl⟩
    exact enabled_of_newMoves_singleton S hτ current _ hen hdelta

#print axioms enabled_of_newMoves_singleton
#print axioms advance_inside_singleton

end Tile.ATAM.LocalFrontier
