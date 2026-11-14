/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.Q6eTypedFamily
import Tile.Section4.Round3.OwnedG2Present

/-!
# The owned law of the catalogue family `.q6e` once it is the typed family

* `oddHeads_eq`: the character head list of `Q6eTypedOff` is the earlier draft's `oddHeads`.
* `q6eTyped_free`: `Free (HeadIn oddHeads) (q6eTyped j)`, every frame.  The head list is the
  43-head `OwnedZ10B.oddHeads`.  Against the 29-head `OwnedFamHeads.HOdd` the
  statement is FALSE: `HOdd` has the coarse head `z9-down[z9-down[`, and the even tail
  stations spell their wrapped north ports under it (kernel witness:
  `Q6eTypedHOddWitness`).  Every finer list (`OwnedG2Split.Hrest` with `loH`,
  `ln0H`) is covered by `oddHeads` (`OwnedG2Present.headIn_odd_of_rest`).
* `Repoint j`: the catalogue equation `Inv.family (.q6e j) = q6eTyped j`; `repoint_holds`
  proves it by `rfl` since `R5PartialCatalog` installs the structural `sourceFamily` at `.q6e`.
* `q6e_installed_free`, `famOwned_q6e`, `g2Fam_q6e`: under `Repoint`, the installed (P5
  seam-repaired) family `.q6e j` is free of the fine odd namespace, hence owns nothing of any
  source presenting only that namespace; in particular `G2Fam D (.q6e j)`.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.Q6eTypedOwned

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.ATAM.R5Service (Macro Side)
open Tile.Section4.U4
open Tile.Section4.Round3.OwnedCore
open Tile.Section4.Round3.OwnedAssembly
open Tile.Section4.Round3.OwnedG2
open Tile.Section4.Round3.OwnedZ10B
open Tile.Section4.Round3.OwnedFamHeads
open Tile.Section4.Round3.Q6eTypedOff
open Tile.Section4.Round3.Q6eTypedFamily
open Tile.Section4.Round3.Q6StructuralState (State)

/-! ## 1. One head list -/

/-- **The character head list is the earlier draft's `oddHeads`** (literal against `String.ofList`,
checked by the kernel). -/
theorem oddHeads_eq : oddHeads = oddHeadsC.map String.ofList := by
  kernel_rfl

/-- A label with no head of `oddHeadsC` is outside `HeadIn oddHeads`. -/
theorem not_headIn_of_clear {ℓ : String} (h : ∀ c ∈ oddHeadsC, ¬ c <+: ℓ.toList) :
    ¬ HeadIn oddHeads ℓ := by
  rintro ⟨p, hp, hpre⟩
  rw [oddHeads_eq] at hp
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
  rw [String.toList_ofList] at hpre
  exact h c hc hpre

/-! ## 2. The typed family is free of the fine odd namespace -/

/-- **No label of the typed Q6E family lies under a fine odd Q6SER head.** -/
theorem q6eTyped_free (j : Fin 4) : Free (HeadIn oddHeads) (q6eTyped j) :=
  fun x hx d ℓ h => not_headIn_of_clear (q6eTyped_clear j x hx d ℓ h)

/-- The seam stems separate from the fine odd heads. -/
theorem seam_sep_oddHeads : ∀ p ∈ seamStems, Sep p oddHeads := by decide

/-- The P5 seam label is outside the fine odd namespace. -/
theorem seam_off_odd (s : Fin 4) (p : Bool) :
    ¬ HeadIn oddHeads (P5ForkReplacementDesign.seamLabel s p) :=
  not_headIn_of_stemIn seam_sep_oddHeads (seam_grammar s p)

/-! ## 3. Under the catalogue repoint -/

/-- **The catalogue repoint of frame `j`**: the v7g family `.q6e j` is the typed family. -/
def Repoint (j : Fin 4) : Prop := Inv.family (.q6e j) = q6eTyped j

/-- **The repoint holds**: `R5PartialCatalog` installs `R5Q6Lo3Q6EStructural.sourceFamily j`
at `.q6e j`, which is `q6eTyped j` by definition (`q6eTyped_eq_source`).  The structural
family spells the same 101,568 frame-zero tiles as the former literal family
`Q6EvenString.family` (external Python census, an earlier draft 2026-10-14, script SHA-256 f4309a30…);
the Lean development does not use that equality. -/
theorem repoint_holds (j : Fin 4) : Repoint j := rfl

/-- **The installed family `.q6e j` is free of the fine odd namespace** once the catalogue
entry is the typed family. -/
theorem q6e_installed_free (j : Fin 4) (hrep : Repoint j) :
    Free (HeadIn oddHeads) (InstInv.family (.q6e j)) := by
  have hrep' : Inv.family (.q6e j) = q6eTyped j := hrep
  exact free_installed_of_old (HeadIn oddHeads) (.q6e j)
    (Eq.mpr (congrArg (Free (HeadIn oddHeads)) hrep') (q6eTyped_free j))
    (fun j' p _ => seam_off_odd (j' + 2) p)

variable {La : Type} [DecidableEq La]

/-- **The per-family receiver law of `.q6e j`** for any source presenting only labels of the
fine odd namespace on the non-exempt faces of its domain. -/
theorem famOwned_q6e {S : System 3 La} {f : PhysicalTile 3 La → PhysicalTile 3 String}
    {σ : Direction 3 → Direction 3} {Dom : PhysicalTile 3 La → Prop}
    {X : PhysicalTile 3 La → Direction 3 → Prop}
    (hP : Presents (HeadIn oddHeads) f σ Dom X) (j : Fin 4) (hrep : Repoint j) :
    FamOwned S f σ Dom X (.q6e j) :=
  famOwned_of_free hP (q6e_installed_free j hrep)

/-! ## 4. The G2 instance -/

section G2

attribute [local irreducible] Tile.Section4.U4.Inventory.stock Tile.Section4.U4.Family.stock

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5Witness.R5CodeData R5Platform.platform R5Platform.tileIndex code hcode)

/-- **`G2Fam D (.q6e j)` under the catalogue repoint**: the last family of the G2 owned law
with no structural handle is free. -/
theorem g2Fam_q6e (j : Fin 4) (hrep : Repoint j) : G2Fam D (.q6e j) :=
  fun b s t final =>
    famOwned_q6e (OwnedG2Present.g2_presents_odd D b s t final _) j hrep

end G2

end Tile.Section4.Round3.Q6eTypedOwned

#print axioms Tile.Section4.Round3.Q6eTypedOwned.oddHeads_eq
#print axioms Tile.Section4.Round3.Q6eTypedOwned.q6eTyped_free
#print axioms Tile.Section4.Round3.Q6eTypedOwned.q6e_installed_free
#print axioms Tile.Section4.Round3.Q6eTypedOwned.famOwned_q6e
#print axioms Tile.Section4.Round3.Q6eTypedOwned.g2Fam_q6e
#print axioms Tile.Section4.Round3.Q6eTypedOwned.repoint_holds
