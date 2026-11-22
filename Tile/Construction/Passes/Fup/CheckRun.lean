/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.Check
import all Tile.Construction.Passes.Fup.PieceGenerated

@[expose] public section


/-!
# FUP: the contact checker holds

`fupCheck_true`: `Tile.Construction.Passes.Fup.Check.fupCheck` is
`Tile.Construction.Passes.Fup.G4Contact.fupCheckG` (the same checker; the rows, masks and input
faces are the generator's by definition), which holds by
`Tile.Construction.Passes.Fup.G4Contact.fupCheckG_true` (every row from its template's face law,
every mask a single bit). Its soundness is `Tile.Construction.Passes.Fup.Check.child_input`.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.CheckRun

open Tile.Construction.Passes.Fup.Check

/-- The row pass of the checker is the generator's (`faceOK` reads `maskOf = maskOfG`). -/
theorem rowsOK_eq : ∀ (m : Nat) (rs : List Tile.Construction.Passes.Fup.PieceGenerated.TileRow)
    (n : Nat),
    rowsOK m rs n = Tile.Construction.Passes.Fup.G4Contact.rowsOKG m rs n
  | 0, _, _ => rfl
  | m + 1, r :: rs, n => by
      simp only [rowsOK, Tile.Construction.Passes.Fup.G4Contact.rowsOKG, rowsOK_eq m rs (n / 8)]
      all_goals rfl
  | _ + 1, [], _ => rfl

theorem fupCheck_eq : fupCheck = Tile.Construction.Passes.Fup.G4Contact.fupCheckG := by
  unfold fupCheck Tile.Construction.Passes.Fup.G4Contact.fupCheckG
  rw [rowsOK_eq]
  all_goals rfl

/-- **The checker holds.** -/
theorem fupCheck_true : fupCheck = true :=
  fupCheck_eq.trans Tile.Construction.Passes.Fup.G4Contact.fupCheckG_true

end Tile.Construction.Passes.Fup.CheckRun

#print axioms Tile.Construction.Passes.Fup.CheckRun.fupCheck_true
