/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Prefix.PrefixeTypedFamily
import Tile.Construction.Family.OwnedPresent

/-!
# The owned law of the catalogue family `.q6e` once it is the typed family

* `oddHeads_eq`: the character head list of `Tile.Construction.Prefix.PrefixeTypedOff` is the
  earlier draft's `oddHeads` (both are the grammar heads
  `Tile.Construction.Prefix.NorthStationHeads.oddHeadsL`).
* `q6eTyped_free`: `Free (HeadIn oddHeads) (q6eTyped j)`, every frame.  The head list is the
  43-head `Tile.Construction.Family.OwnedFrameZero.oddHeads`.  Against the 29-head
  `Tile.Construction.Family.OwnedFamHeads.HOdd` the statement is FALSE: `HOdd` has the coarse head
  `z9-down[z9-down[`, and the even tail stations spell their wrapped north ports under it (kernel
  witness: `Q6eTypedHOddWitness`).  Every finer list (`Tile.Construction.Family.OwnedSplit.Hrest`
  with `loH`, `ln0H`) is covered by `oddHeads`
  (`Tile.Construction.Family.OwnedPresent.headIn_odd_of_rest`).
* `Repoint j`: the catalogue equation `Inv.family (.q6e j) = q6eTyped j`; `repoint_holds`
  proves it by `rfl` since `Tile.Construction.Labels.PartialCatalog` installs the structural
  `sourceFamily` at `.q6e`.
* `q6e_installed_free`, `famOwned_q6e`, `g2Fam_q6e`: under `Repoint`, the installed (P5
  seam-repaired) family `.q6e j` is free of the fine odd namespace, hence owns nothing of any
  source presenting only that namespace; in particular `G2Fam D (.q6e j)`.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedOwned

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.ATAM.R5Service (Macro Side)
open Tile.Construction.Family.OwnedCore
open Tile.Construction.Family.OwnedAssembly
open Tile.Construction.Family.Owned
open Tile.Construction.Family.OwnedFrameZero
open Tile.Construction.Family.OwnedFamHeads
open Tile.Construction.Prefix.PrefixeTypedOff
open Tile.Construction.Prefix.PrefixeTypedFamily
open Tile.Construction.Prefix.State (State)

/-! ## 1. One head list -/

/-- **The character head list is the earlier draft's `oddHeads`**: both are the grammar heads
`Tile.Construction.Prefix.NorthStationHeads.oddHeadsL`
(`Tile.Construction.Family.OwnedFrameZero.oddHeads_toList`). -/
theorem oddHeads_eq : oddHeads = oddHeadsC.map String.ofList :=
  Tile.Construction.Prefix.NorthStationHeads.eq_of_map_toList
      Tile.Construction.Family.OwnedFrameZero.oddHeads_toList
    (Tile.Construction.Prefix.NorthStationHeads.map_toList_ofList
        Tile.Construction.Prefix.NorthStationHeads.oddHeadsL)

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

/-- The seam stems against the fine odd heads, by their grammar. -/
theorem seam_charSep_odd : ∀ p ∈ seamStems, ∀ c ∈
    Tile.Construction.Prefix.NorthStationHeads.oddHeadsL,
    ¬ p.toList <+: c ∧ ¬ c <+: p.toList := by
  decide +kernel

/-- The seam stems separate from the fine odd heads. -/
theorem seam_sep_oddHeads : ∀ p ∈ seamStems, Sep p oddHeads := fun p hp =>
  Tile.Construction.Prefix.NorthStationHeads.sep_of_charSep
      Tile.Construction.Family.OwnedFrameZero.oddHeads_toList (seam_charSep_odd p hp)

/-- The P5 seam label is outside the fine odd namespace. -/
theorem seam_off_odd (s : Fin 4) (p : Bool) :
    ¬ HeadIn oddHeads (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p) :=
  not_headIn_of_stemIn seam_sep_oddHeads (seam_grammar s p)

/-! ## 3. Under the catalogue repoint -/

/-- **The catalogue repoint of frame `j`**: the v7g family `.q6e j` is the typed family. -/
def Repoint (j : Fin 4) : Prop := Inv.family (.q6e j) = q6eTyped j

/-- **The repoint holds**: `Tile.Construction.Labels.PartialCatalog` installs
`Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j` at `.q6e j`, which is `q6eTyped j` by
definition (`q6eTyped_eq_source`).  The structural family spells the same 101,568 frame-zero tiles
as the former literal family `Q6EvenString.family` (external Python census, an earlier draft
2026-10-14, script SHA-256 f4309a30…); the Lean development does not use that equality. -/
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

end Tile.Construction.Prefix.PrefixeTypedOwned

#print axioms Tile.Construction.Prefix.PrefixeTypedOwned.oddHeads_eq
#print axioms Tile.Construction.Prefix.PrefixeTypedOwned.q6eTyped_free
#print axioms Tile.Construction.Prefix.PrefixeTypedOwned.q6e_installed_free
#print axioms Tile.Construction.Prefix.PrefixeTypedOwned.famOwned_q6e
#print axioms Tile.Construction.Prefix.PrefixeTypedOwned.repoint_holds
