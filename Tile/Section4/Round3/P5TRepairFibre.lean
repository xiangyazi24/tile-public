/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.Z10BStructuralProbe
public import Tile.Section4.Round3.G1SpellChars
public import Tile.Section4.U4.Q6ESourceLabels
public import Tile.Section4.Round3.P5TOwnStrings
public import Init.Data.String.Lemmas.Pattern.TakeDrop.String

@[expose] public section


/-!
# Exact source station fibres after terminal-fork repair

North and guide labels have a different fixed prefix from reset-start labels.
Thus a tile carrying either on `yp` cannot trigger the terminal-fork repair;
conversely, a retagged face ends in `0`, whereas every typed spelling ends in
`]`. These grammar facts give exact fibre transport in all six directions.
Adapted from the the source analysis source candidate against pin 602169ee54d048f09a847608ecbe0583af7a88be.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.P5TRepairFibre

open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (yp)
open Tile.Section4.U4
open Tile.Section4.Round3.Q6StructuralProbeState (State)
open Tile.Section4.Round3.Q6StructuralProbeReader

private abbrev rawF : Family String := Q6StructuralProbeFamily.stringFamily
private abbrev repairedF : Family String := Z10BStructuralProbe.stationFamily

/-- The repaired tile has exactly the same face away from yp. -/
private theorem repair_off_yp (t : PhysicalTile 3 String)
    (e : Direction 3) (he : e ≠ yp) :
    Z10BStructuralProbe.repair t e = t e := by
  unfold Z10BStructuralProbe.repair
  split_ifs
  · simp only [Q6InventoryRepair.sideZeroFork, if_neg he]
  · rfl

private theorem fibre_off_yp (e : Direction 3) (s : String)
    (he : e ≠ yp) :
    repairedF.fibre e (some s) =
      (rawF.fibre e (some s)).image Z10BStructuralProbe.repair := by
  ext x
  constructor
  · intro hx
    obtain ⟨hstock, hface⟩ := Family.mem_fibre.mp hx
    obtain ⟨i, rfl⟩ := Family.mem_stock.mp hstock
    refine Finset.mem_image.mpr ⟨rawF.gen i, ?_, rfl⟩
    apply Family.mem_fibre.mpr
    constructor
    · exact Family.gen_mem_stock rawF i
    · change Z10BStructuralProbe.repair (rawF.gen i) e = some s at hface
      rwa [repair_off_yp _ e he] at hface
  · intro hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hstock, hface⟩ := Family.mem_fibre.mp ht
    apply Family.mem_fibre.mpr
    constructor
    · obtain ⟨i, hi⟩ := Family.mem_stock.mp hstock
      exact Family.mem_stock.mpr
        ⟨i, congrArg Z10BStructuralProbe.repair hi⟩
    · rw [repair_off_yp _ e he]
      exact hface

/-! The typed character grammar decides the *eighth character*, not the
     state index or the numeric port argument. -/

private theorem north_char7 (g : NorthPort) :
    (G1SpellChars.labelChars (.north g))[7]? = some 'n' := by
  cases g <;> rfl

private theorem guide_char7 (p : Parity) (s : State) (g : GuidePort) :
    (G1SpellChars.labelChars (.guide p s g))[7]? = some 'g' ∨
    (G1SpellChars.labelChars (.guide p s g))[7]? = some 'e' := by
  cases g with
  | entrance => exact Or.inl (by rfl)
  | edge i => exact Or.inr (by rfl)
  | fork => exact Or.inl (by rfl)

/-- A string with the reset-start prefix has r at zero-based index 7. -/
private theorem reset_start_char7 {s : String}
    (h : ("c43-r1-reset-start[" : String).toList <+: s.toList) :
    s.toList[7]? = some 'r' := by
  have hs : ("c43-r1-reset-start[" : String).toList =
      chars% "c43-r1-reset-start[" := by
    kernel_rfl
  have hp : (chars% "c43-r1-reset-start[") <+: s.toList := by
    rewrite [hs] at h
    exact h
  have hi : 7 < (chars% "c43-r1-reset-start[").length := by decide
  have hj : 7 < s.toList.length :=
    Nat.lt_of_lt_of_le hi hp.length_le
  have hget := hp.getElem hi
  calc
    s.toList[7]? = some (s.toList[7]'hj) := List.getElem?_eq_getElem hj
    _ = some ((chars% "c43-r1-reset-start[")[7]'hi) :=
      congrArg some hget.symm
    _ = some 'r' := by rfl

/-- A north label cannot pass the terminal-reset prefix test. -/
private theorem north_not_terminal_prefix (g : NorthPort) :
    (labelSpell (.north g)).startsWith "c43-r1-reset-start[" = false := by
  apply String.startsWith_string_eq_false_iff.mpr
  intro hp
  have h7 := reset_start_char7 hp
  rewrite [G1SpellChars.labelSpell_eq (.north g),
    String.toList_ofList] at h7
  have hn := north_char7 g
  rw [hn] at h7
  cases h7

/-- A guide label cannot pass the terminal-reset prefix test. -/
private theorem guide_not_terminal_prefix (p : Parity) (s : State)
    (g : GuidePort) :
    (labelSpell (.guide p s g)).startsWith "c43-r1-reset-start[" = false := by
  apply String.startsWith_string_eq_false_iff.mpr
  intro hp
  have h7 := reset_start_char7 hp
  rewrite [G1SpellChars.labelSpell_eq (.guide p s g),
    String.toList_ofList] at h7
  rcases guide_char7 p s g with hg | he
  · rw [hg] at h7
    cases h7
  · rw [he] at h7
    cases h7

/-- No tile showing a non-reset-prefixed label on yp is a terminal fork. -/
private theorem not_terminalFork_of_yp (t : PhysicalTile 3 String)
    (s : String) (hp : s.startsWith "c43-r1-reset-start[" = false)
    (ht : t yp = some s) :
    Q6InventoryRepair.terminalFork t = false := by
  -- Reduce the two private Boolean helpers *definitionally*.
  change
    ((match t Tile.Checker.TreeStock.xm with
     | none => false
     | some a => a.startsWith "c43-r1-guide-fork[") &&
    (match t yp with
     | none => false
     | some a => a.startsWith "c43-r1-reset-start[" &&
       a.endsWith ",terminal]")) = false
  simp only [ht, hp, Bool.false_and, Bool.and_false]

/-- Retagging never produces a closed typed PROBE spelling. -/
private theorem sideZero_yp_ne_closed (t : PhysicalTile 3 String)
    (s : String) (hc : Q6ESourceLabels.Closed s) :
    Q6InventoryRepair.sideZeroFork t yp ≠ some s := by
  intro h
  change (t yp).map (· ++ "#side0") = some s at h
  cases ht : t yp with
  | none =>
    simp only [ht, Option.map_none] at h
    cases h
  | some a =>
    rw [ht] at h
    have heq : a ++ "#side0" = s :=
      Option.some.inj (by simpa only [Option.map_some] using h)
    have hzero :
        P5TOwnStrings.lastChar (a ++ "#side0") = some '0' := by
      rw [P5TOwnStrings.lastChar_append _ (by decide)]
      rfl
    have hbracket :
        P5TOwnStrings.lastChar (a ++ "#side0") = some ']' := by
      rw [heq]
      exact hc
    rw [hzero] at hbracket
    cases hbracket

/-- Generic yp transport for a closed *non-reset-prefixed* scalar label. -/
private theorem fibre_yp_of_closed_nonreset (s : String)
    (hc : Q6ESourceLabels.Closed s)
    (hp : s.startsWith "c43-r1-reset-start[" = false) :
    repairedF.fibre yp (some s) =
      (rawF.fibre yp (some s)).image Z10BStructuralProbe.repair := by
  ext x
  constructor
  · intro hx
    obtain ⟨hstock, hface⟩ := Family.mem_fibre.mp hx
    obtain ⟨i, rfl⟩ := Family.mem_stock.mp hstock
    refine Finset.mem_image.mpr ⟨rawF.gen i, ?_, rfl⟩
    apply Family.mem_fibre.mpr
    constructor
    · exact Family.gen_mem_stock rawF i
    · change Z10BStructuralProbe.repair (rawF.gen i) yp = some s at hface
      cases hf : Q6InventoryRepair.terminalFork (rawF.gen i) with
      | true =>
        have htag : Q6InventoryRepair.sideZeroFork (rawF.gen i) yp = some s := by
          simpa only [Z10BStructuralProbe.repair, hf, Bool.false_eq_true, ↓reduceIte] using hface
        exact False.elim (sideZero_yp_ne_closed _ s hc htag)
      | false =>
        simpa only [Z10BStructuralProbe.repair, hf, Bool.false_eq_true, ↓reduceIte] using hface
  · intro hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hstock, hface⟩ := Family.mem_fibre.mp ht
    have hf := not_terminalFork_of_yp t s hp hface
    apply Family.mem_fibre.mpr
    constructor
    · obtain ⟨i, hi⟩ := Family.mem_stock.mp hstock
      exact Family.mem_stock.mpr
        ⟨i, congrArg Z10BStructuralProbe.repair hi⟩
    · simpa only [Z10BStructuralProbe.repair, hf, Bool.false_eq_true, ↓reduceIte] using hface

/-- Unconditional exact repaired PROBE receiver fibre for every north port. -/
theorem north_fibre (e : Direction 3) (g : NorthPort) :
    Z10BStructuralProbe.stationFamily.fibre e (some (labelSpell (.north g))) =
      (Q6StructuralProbeFamily.stringFamily.fibre e
        (some (labelSpell (.north g)))).image Z10BStructuralProbe.repair := by
  by_cases he : e = yp
  · subst e
    exact fibre_yp_of_closed_nonreset _
      (Q6ESourceLabels.probeSpell_shaped (.north g)).2
      (north_not_terminal_prefix g)
  · exact fibre_off_yp e _ he

/-- Unconditional exact repaired PROBE receiver fibre for every guide port. -/
theorem guide_fibre (e : Direction 3) (p : Parity) (s : State)
    (g : GuidePort) :
    Z10BStructuralProbe.stationFamily.fibre e (some (labelSpell (.guide p s g))) =
      (Q6StructuralProbeFamily.stringFamily.fibre e
        (some (labelSpell (.guide p s g)))).image Z10BStructuralProbe.repair := by
  by_cases he : e = yp
  · subst e
    exact fibre_yp_of_closed_nonreset _
      (Q6ESourceLabels.probeSpell_shaped (.guide p s g)).2
      (guide_not_terminal_prefix p s g)
  · exact fibre_off_yp e _ he

/-- A non-reset label already present on a face survives source repair. -/
private theorem repair_face_nonreset (t : PhysicalTile 3 String)
    (e : Direction 3) (s : String)
    (hp : s.startsWith "c43-r1-reset-start[" = false) (ht : t e = some s) :
    Z10BStructuralProbe.repair t e = some s := by
  by_cases he : e = yp
  · subst e
    have hf := not_terminalFork_of_yp t s hp ht
    simpa only [Z10BStructuralProbe.repair, hf, Bool.false_eq_true, ↓reduceIte] using ht
  · rw [repair_off_yp t e he]
    exact ht

/-- Every north-labelled face survives repair, independently of stock membership. -/
theorem north_face (t : PhysicalTile 3 String) (e : Direction 3) (g : NorthPort)
    (ht : t e = some (labelSpell (.north g))) :
    Z10BStructuralProbe.repair t e = some (labelSpell (.north g)) :=
  repair_face_nonreset t e _ (north_not_terminal_prefix g) ht

/-- Every guide-labelled face survives repair, independently of stock membership. -/
theorem guide_face (t : PhysicalTile 3 String) (e : Direction 3)
    (p : Parity) (s : State) (g : GuidePort)
    (ht : t e = some (labelSpell (.guide p s g))) :
    Z10BStructuralProbe.repair t e = some (labelSpell (.guide p s g)) :=
  repair_face_nonreset t e _ (guide_not_terminal_prefix p s g) ht

#print axioms north_face
#print axioms guide_face
#print axioms north_fibre
#print axioms guide_fibre

end Tile.Section4.Round3.P5TRepairFibre
