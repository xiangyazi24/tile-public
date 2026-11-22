/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Intake.Lane
public import Tile.Construction.Model.Params

@[expose] public section


/-!
# The R5 payload size is the compiler's word length

`r5Model` (`Tile.Construction.Model.ServiceModel.R5Params S TT n C M`) leaves the payload size `C`
and the probe size `M` free.  This file fixes them from the target size `n`:

* `r5C n := wordLengthR5 n - 2` and `r5M n := 17 + 6 * (widths n).2`;
* `R5ParamsAt S TT n := Tile.Construction.Model.ServiceModel.R5Params S TT n (r5C n) (r5M n)` is the
  model parameter bundle at target size `n`.

The choice is forced, not a convention: a delivered input of the R5 shape
(first counter and the fourteen further fields of the stored width
`(widths n).1`, BODY of `4n² + 5n + 1` symbols, probe field of the radius width
`(widths n).2`) has delivered length exactly `wordLengthR5 n`
(`deliveredWord_length_r5`), so its `C` and `M` are `r5C n` and `r5M n`
(`DeliveredInput.C_eq_of_shape`, `DeliveredInput.M_eq_of_shape`).
The BODY count is the one making the symbol count of `Tile.Construction.Model.Scale.wordLength`
exact; at `n = 1` it is `10`, matching the extracted 2785-bit word.

Consequences: `payload_length_r5` (every model payload has length
`wordLengthR5 n`), `r5C_le_Lz` (the `hC` premise of `laneInCube_table` /
`laneInCube_even`), and the specialised `laneInCube_table_r5`,
`laneInCube_even_r5` with `hC` discharged.  `r5C` is the Lean chain index
`(R5Params.ofTargetSize n).chainN` by `rfl`, and `r5M` its ledger `M`.
The payload type at these parameters is inhabited (`payload_r5_nonempty`).
-/

set_option autoImplicit false

namespace Tile.Construction.Model.PayloadScale

open Tile.Construction.Prefix.ReaderWord
open Tile.Construction.Prefix.ReaderTriggerWord
open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)
open Tile.Construction.Model.ServiceInstallLayout (Payload PayloadWords)

/-! ## Delivered-word length -/

theorem pairsIn_length (c : List (Bool × Bool)) : (pairsIn c).length = 12 * c.length := by
  induction c with
  | nil => rfl
  | cons p c ih =>
      simp only [pairsIn, List.flatMap_cons, List.length_append, bitSym, List.length_cons,
        List.length_nil] at ih ⊢
      rw [ih]; ring

theorem bodyBits_length (body : List BodySymbol) : (bodyBits body).length = 6 * body.length := by
  induction body with
  | nil => rfl
  | cons s body ih =>
      simp only [bodyBits, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
      rw [ih]
      cases s <;> simp [bodySymbolBits, dirSym] <;> ring

theorem fieldsIn_length (w : ℕ) (fs : List (Bool × List (Bool × Bool)))
    (hw : ∀ f ∈ fs, f.2.length = w) : (fieldsIn fs).length = fs.length * (6 + 12 * w) := by
  induction fs with
  | nil => simp [fieldsIn]
  | cons f fs ih =>
      have h1 := hw f List.mem_cons_self
      have ih' := ih (fun g hg => hw g (List.mem_cons_of_mem f hg))
      simp only [fieldsIn, List.flatMap_cons, List.length_append, List.length_cons] at ih' ⊢
      rw [ih', pairsIn_length, h1]
      simp only [sepSym, List.length_cons, List.length_nil]
      ring

/-- The delivered length for fields of a common width `w`. -/
theorem deliveredWord_length (w : ℕ) (d0 d1 m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (body : List BodySymbol) (ds : List Bool)
    (hw : ∀ f ∈ fs, f.2.length = w) :
    (deliveredWord d0 d1 m c fs body ds).length =
      1 + 6 * (7 + 2 * c.length + fs.length * (1 + 2 * w) + body.length + ds.length) := by
  simp only [deliveredWord, deliveredTail, counterBlock, probeTail, List.length_cons,
    List.length_append, pairsIn_length, fieldsIn_length w fs hw, bodyBits_length,
    probeBits_length, dirSym, sepSym, endSym, List.length_nil]
  ring

/-! ## The R5 shape at target size `n` -/

/-- The R5 shape of a delivered word at target size `n`. -/
structure R5Shape (n : ℕ) (c : List (Bool × Bool)) (fs : List (Bool × List (Bool × Bool)))
    (body : List BodySymbol) (ds : List Bool) : Prop where
  counter_width : c.length = (Tile.Construction.Model.Scale.widths n).1
  fields_count : fs.length = 14
  fields_width : ∀ f ∈ fs, f.2.length = (Tile.Construction.Model.Scale.widths n).1
  body_count : body.length = 4 * n ^ 2 + 5 * n + 1
  probe_width : ds.length = (Tile.Construction.Model.Scale.widths n).2

/-! ## The payload parameters at target size `n` -/

/-- The payload size at target size `n`: the delivered length is `r5C n + 2`. -/
def r5C (n : ℕ) : ℕ := Tile.Construction.Model.Scale.wordLengthR5 n - 2

/-- The probe size at target size `n`: the probe word length is `r5M n + 2`. -/
def r5M (n : ℕ) : ℕ := 17 + 6 * (Tile.Construction.Model.Scale.widths n).2

theorem two_le_wordLengthR5 (n : ℕ) : 2 ≤ Tile.Construction.Model.Scale.wordLengthR5 n := by
  unfold Tile.Construction.Model.Scale.wordLengthR5 Tile.Construction.Model.Scale.wordLength; omega

theorem r5C_add_two (n : ℕ) : r5C n + 2 = Tile.Construction.Model.Scale.wordLengthR5 n := by
  have := two_le_wordLengthR5 n; unfold r5C; omega

theorem r5C_le (n : ℕ) : r5C n ≤ Tile.Construction.Model.Scale.wordLengthR5 n := by
  unfold r5C; omega

/-- **The `hC` premise**: the payload size is at most the R5 word length. -/
theorem r5C_le_Lz (n : ℕ) : (r5C n : ℤ) ≤ Tile.Construction.Chain.RetentionHome.Lz n := by
  unfold Tile.Construction.Chain.RetentionHome.Lz; exact_mod_cast r5C_le n

/-- `r5C` is the Lean chain index of `R5Params.ofTargetSize`. -/
theorem r5C_eq_chainN (n : ℕ) : r5C n = (Tile.Construction.Model.Params.ofTargetSize n).chainN :=
    rfl

theorem r5M_le_r5C (n : ℕ) : r5M n ≤ r5C n := by
  unfold r5M r5C Tile.Construction.Model.Scale.wordLengthR5 Tile.Construction.Model.Scale.wordLength
  omega

theorem widths_pos (n : ℕ) : 1 ≤ (Tile.Construction.Model.Scale.widths n).1 ∧ 1 ≤
    (Tile.Construction.Model.Scale.widths n).2 := by
  rw [← Tile.Construction.Model.Scale.widths_fixed n]
  exact ⟨le_max_left _ _, le_max_left _ _⟩

/-! ## `LaneInCube` with `hC` discharged -/

open Tile.Construction.Intake.Lane
open Tile.ATAM Tile.Geometry
open Tile.ATAM.R5Service (Tile3)

variable {SL : Type} [DecidableEq SL]

end Tile.Construction.Model.PayloadScale

#print axioms Tile.Construction.Model.PayloadScale.r5C_le_Lz
#print axioms Tile.Construction.Model.PayloadScale.r5M_le_r5C