/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.OutTable
public import Tile.Construction.Select.Transfer

@[expose] public section


/-!
# The OUT checks of winner side `d` from the OUT checks of side `0`

The finite OUT scan of winner side `d` (`outStepN d`) reads the side only through `turnSeg d dig`,
the segment index the digit value `dig` selects (`Tile.Construction.Passes.Out.CarriedWord.outStep`, `SEG` case). Once both
digits are read (digit count `2`), a side-`d` state with digit value `dig < 4` behaves as the
side-`0` state with digit value `turnSeg d dig` (`outRelabel`): the same written symbol, the
relabelled successor (`gstep_outRelabel`), the same key; no third digit is admissible (`outAdm`).

The side-`d` machine table agrees with the side-`0` table outside the few states from which a row
that tests the side digit is reachable (`Data.TablesAgree`,
`PassDriverBF<d>eInstance.tables_agree`). So the OUT symbol and end checks of a side-`d` code
table `L` follow from those of the side-`0` code table `M` (`outSide_scanCheckB`,
`outSide_endScanCheckB`), given one comparison of the two code tables, `outSideB`:

* every code of `L` past the digits has digit value below `4`, lies outside the test states, and
  its relabelling is a code of `M` at the same table state;
* every code of `M` past the digits has digit value below `4`, and the side-`d` key it relabels is
  a code of `L` at the same table state;
* the codes of `L` before the second digit pass the symbol and end checks themselves.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

/-! ## Relabelling the digit value -/

/-- A side-`d` OUT state read as a side-`0` state: the digit value replaced by the segment index it
selects. -/
def outRelQ (d : Fin 4) (q : OState) : OState := ⟨turnSeg d q.dig, q.insel, q.seg, q.tgt, q.ok⟩

/-- The side-`d` digit value of a side-`0` digit value below `4`. -/
def outUnrelQ (d : Fin 4) (q : OState) : OState :=
  ⟨(q.dig + d.val) % 4, q.insel, q.seg, q.tgt, q.ok⟩

/-- A side-`d` key of the wrapped OUT scan read as a side-`0` key. -/
def outRelabel (d : Fin 4) (g : Ph × (ℕ × OState)) : Ph × (ℕ × OState) :=
  (g.1, (g.2.1, outRelQ d g.2.2))

/-- The side-`d` key of a side-`0` key. -/
def outUnlabel (d : Fin 4) (g : Ph × (ℕ × OState)) : Ph × (ℕ × OState) :=
  (g.1, (g.2.1, outUnrelQ d g.2.2))

theorem outUnlabel_outRelabel (d : Fin 4) (g : Ph × (ℕ × OState)) (h : g.2.2.dig < 4) :
    outUnlabel d (outRelabel d g) = g := by
  obtain ⟨p, n, ⟨dig, insel, seg, tgt, ok⟩⟩ := g
  have hd := d.isLt
  simp only at h
  simp only [outUnlabel, outRelabel, outUnrelQ, outRelQ, turnSeg, Prod.mk.injEq, OState.mk.injEq,
    true_and, and_true]
  omega

/-- The side-`0` segment index of a segment index below `4` is itself. -/
theorem turnSeg_zero_turnSeg (d : Fin 4) (k : ℕ) : turnSeg 0 (turnSeg d k) = turnSeg d k := by
  change ((k + (4 - d.val)) % 4 + (4 - 0)) % 4 = (k + (4 - d.val)) % 4
  omega

/-- **One OUT step commutes with the relabelling** (any symbol but a digit). -/
theorem outStep_relQ (d : Fin 4) (q : OState) (s : Sym) (hs : isD s = false) :
    outStep 0 (outRelQ d q) s = ((outStep d q s).1, outRelQ d (outStep d q s).2) := by
  cases s with
  | D x => simp [isD] at hs
  | SEG l => simp only [outStep, outRelQ, turnSeg_zero_turnSeg]
  | cnt b a => rfl
  | S st => rfl
  | B st dg => rfl
  | flag m em t => rfl
  | P x => rfl
  | E => rfl

theorem outStepN_ne_E (d : Fin 4) (g : ℕ × OState) (s : Sym) (hE : s ≠ Sym.E) :
    outStepN d g s =
      ((outStep d g.2 s).1, (g.1 + (if isD s then 1 else 0), normO (outStep d g.2 s).2)) := by
  cases s with
  | E => exact absurd rfl hE
  | _ => rfl

/-- **One finite OUT step commutes with the relabelling** (any symbol but a digit). -/
theorem outStepN_relQ (d : Fin 4) (g : ℕ × OState) (s : Sym) (hs : isD s = false) :
    outStepN 0 (g.1, outRelQ d g.2) s =
      ((outStepN d g s).1, ((outStepN d g s).2.1, outRelQ d (outStepN d g s).2.2)) := by
  by_cases hE : s = Sym.E
  · subst hE
    rfl
  · rw [outStepN_ne_E 0 _ s hE, outStepN_ne_E d g s hE, outStep_relQ d g.2 s hs]
    rfl

/-- A finite OUT step on any symbol but a digit keeps the digit count. -/
theorem outStepN_count (d : Fin 4) (g : ℕ × OState) (s : Sym) (hs : isD s = false) :
    (outStepN d g s).2.1 = g.1 := by
  by_cases hE : s = Sym.E
  · subst hE
    rfl
  · rw [outStepN_ne_E d g s hE]
    simp [hs]

/-- A finite OUT step on any symbol but a digit keeps the digit value. -/
theorem outStepN_dig (d : Fin 4) (g : ℕ × OState) (s : Sym) (hs : isD s = false) :
    (outStepN d g s).2.2.dig = g.2.dig := by
  cases s with
  | D x => simp [isD] at hs
  | E => rfl
  | _ => rfl

/-- Admissibility of a wrapped OUT step does not read the digit value. -/
theorem admG_outRelabel (d : Fin 4) (g : Ph × (ℕ × OState)) (s : Sym) :
    admG outAdm (outRelabel d g) s = admG outAdm g s := by
  cases s <;> rfl

/-- The key of a wrapped OUT state does not read the digit value. -/
theorem keyG_outRelabel (d : Fin 4) (g : Ph × (ℕ × OState)) :
    keyG outKeyN (outRelabel d g) = keyG outKeyN g := rfl

/-- After both digits no digit is admissible. -/
theorem isD_of_admG (g : Ph × (ℕ × OState)) (s : Sym) (hn : g.2.1 = 2)
    (ha : admG outAdm g s = true) : isD s = false := by
  cases s with
  | D x => simp [admG, outAdm, hn] at ha
  | _ => rfl

/-- **A wrapped OUT step past the digits commutes with the relabelling.** -/
theorem gstep_outRelabel (d : Fin 4) (g : Ph × (ℕ × OState)) (s : Sym) (hn : g.2.1 = 2)
    (ha : admG outAdm g s = true) :
    gstep (outStepN 0) (outRelabel d g) s =
      ((gstep (outStepN d) g s).1, outRelabel d (gstep (outStepN d) g s).2) := by
  have hs := isD_of_admG g s hn ha
  have h := outStepN_relQ d g.2 s hs
  change (((outStepN 0 (g.2.1, outRelQ d g.2.2) s).1,
      (phStep g.1 s, (outStepN 0 (g.2.1, outRelQ d g.2.2) s).2)) :
        Sym × (Ph × (ℕ × OState))) = _
  rw [h]
  rfl

/-- A wrapped OUT step past the digits stays past the digits. -/
theorem gstep_count (d : Fin 4) (g : Ph × (ℕ × OState)) (s : Sym) (hn : g.2.1 = 2)
    (ha : admG outAdm g s = true) : (gstep (outStepN d) g s).2.2.1 = 2 := by
  change (outStepN d g.2 s).2.1 = 2
  rw [outStepN_count d g.2 s (isD_of_admG g s hn ha)]
  exact hn

/-- A wrapped OUT step past the digits keeps the digit value. -/
theorem gstep_dig (d : Fin 4) (g : Ph × (ℕ × OState)) (s : Sym) (hn : g.2.1 = 2)
    (ha : admG outAdm g s = true) : (gstep (outStepN d) g s).2.2.2.dig = g.2.2.dig := by
  change (outStepN d g.2 s).2.2.dig = g.2.2.dig
  exact outStepN_dig d g.2 s (isD_of_admG g s hn ha)

/-! ## Comparing two OUT code tables -/

namespace Data

/-- **The comparison of a side-`d` OUT code table `L` on the data `D` with a side-`0` OUT code table
`M`**, outside the states `R`, for the `bterm` reset-key id `kb`: every code of `L` past the
digits has digit value below `4`, lies outside `R`, and its relabelling has the same table state
in `M`; every code of `M` past the digits has digit value below `4` and its side-`d` key has the
same table state in `L`; every other code of `L` passes the symbol and end checks on `D`. -/
def outSideB (d : Fin 4) (R : List ℕ) (D : Data) (kb : ℕ)
    (L M : List ((Ph × (ℕ × OState)) × ℕ)) : Bool :=
  L.all (fun x => if x.1.2.1 = 2 then
      decide (x.1.2.2.dig < 4) && decide (lookupCode M (outRelabel d x.1) = some x.2) &&
        !R.contains x.2
    else D.rowCheckB (gstep (outStepN d)) (admG outAdm) outAlphabet L x &&
      D.endScanCheckB (keyG outKeyN) (kidOut kb) [x]) &&
  M.all (fun y => !decide (y.1.2.1 = 2) ||
      (decide (y.1.2.2.dig < 4) && decide (lookupCode L (outUnlabel d y.1) = some y.2)))

variable {d : Fin 4} {R : List ℕ} {D E : Data} {kb : ℕ}
  {L M : List ((Ph × (ℕ × OState)) × ℕ)}

theorem outSideB_left (h : outSideB d R D kb L M = true) {x : (Ph × (ℕ × OState)) × ℕ}
    (hx : x ∈ L) :
    (if x.1.2.1 = 2 then
      decide (x.1.2.2.dig < 4) && decide (lookupCode M (outRelabel d x.1) = some x.2) &&
        !R.contains x.2
    else D.rowCheckB (gstep (outStepN d)) (admG outAdm) outAlphabet L x &&
      D.endScanCheckB (keyG outKeyN) (kidOut kb) [x]) = true := by
  unfold outSideB at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  exact h.1 x hx

theorem outSideB_post (h : outSideB d R D kb L M = true) {x : (Ph × (ℕ × OState)) × ℕ}
    (hx : x ∈ L)
    (hn : x.1.2.1 = 2) :
    x.1.2.2.dig < 4 ∧ lookupCode M (outRelabel d x.1) = some x.2 ∧ R.contains x.2 = false := by
  have h1 := outSideB_left h hx
  rw [if_pos hn] at h1
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
  exact ⟨h1.1.1, h1.1.2, h1.2⟩

theorem outSideB_pre (h : outSideB d R D kb L M = true) {x : (Ph × (ℕ × OState)) × ℕ}
    (hx : x ∈ L)
    (hn : ¬x.1.2.1 = 2) :
    D.rowCheckB (gstep (outStepN d)) (admG outAdm) outAlphabet L x = true ∧
      D.endScanCheckB (keyG outKeyN) (kidOut kb) [x] = true := by
  have h1 := outSideB_left h hx
  rw [if_neg hn, Bool.and_eq_true] at h1
  exact h1

theorem outSideB_right (h : outSideB d R D kb L M = true) {y : (Ph × (ℕ × OState)) × ℕ}
    (hy : y ∈ M)
    (hn : y.1.2.1 = 2) :
    y.1.2.2.dig < 4 ∧ lookupCode L (outUnlabel d y.1) = some y.2 := by
  unfold outSideB at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  have h1 := h.2 y hy
  simp only [Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · simp [hn] at h1
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1

/-- **The side-`d` OUT symbol check from the side-`0` one.** -/
theorem outSide_scanCheckB (hrel : outSideB d R D kb L M = true) (h : TablesAgree R E D)
    (hE : E.scanCheckB (gstep (outStepN 0)) (admG outAdm) outAlphabet M = true) :
    D.scanCheckB (gstep (outStepN d)) (admG outAdm) outAlphabet L = true := by
  unfold Data.scanCheckB
  rw [List.all_eq_true]
  intro x hx
  by_cases hn : x.1.2.1 = 2
  · obtain ⟨hdig, hlook, hR⟩ := outSideB_post hrel hx hn
    have hrow := List.all_eq_true.mp hE _ (mem_of_lookupCode hlook)
    unfold Data.rowCheckB at hrow ⊢
    rw [List.all_eq_true] at hrow ⊢
    intro s hs
    have hrs := hrow s hs
    dsimp only at hrs
    cases ha : admG outAdm x.1 s with
    | false => rfl
    | true =>
      have ha0 : admG outAdm (outRelabel d x.1) s = true := (admG_outRelabel d x.1 s).trans ha
      simp only [ha0, Bool.not_true, Bool.false_or] at hrs
      simp only [Bool.not_true, Bool.false_or]
      rw [gstep_outRelabel d x.1 s hn ha] at hrs
      dsimp only at hrs
      cases hc : lookupCode M (outRelabel d (gstep (outStepN d) x.1 s).2) with
      | none =>
        rw [hc] at hrs
        simp at hrs
      | some c' =>
        rw [hc] at hrs
        have hback := (outSideB_right hrel (mem_of_lookupCode hc)
          (gstep_count d x.1 s hn ha)).2
        dsimp only at hback
        rw [outUnlabel_outRelabel d (gstep (outStepN d) x.1 s).2
          (by rw [gstep_dig d x.1 s hn ha]; exact hdig)] at hback
        rw [hback]
        rw [h.tableScan _ _ hR] at hrs
        exact hrs
  · exact (outSideB_pre hrel hx hn).1

/-- **The side-`d` OUT end check from the side-`0` one.** -/
theorem outSide_endScanCheckB (hrel : outSideB d R D kb L M = true) (h : TablesAgree R E D)
    (hE : E.endScanCheckB (keyG outKeyN) (kidOut kb) M = true) :
    D.endScanCheckB (keyG outKeyN) (kidOut kb) L = true := by
  unfold Data.endScanCheckB at hE ⊢
  rw [List.all_eq_true] at hE ⊢
  intro x hx
  by_cases hn : x.1.2.1 = 2
  · obtain ⟨-, hlook, hR⟩ := outSideB_post hrel hx hn
    have hx0 := hE _ (mem_of_lookupCode hlook)
    dsimp only at hx0
    rw [h.tableScan _ _ hR, h.keyOf_eq, h.keyOK_eq, keyG_outRelabel] at hx0
    exact hx0
  · have h1 := (outSideB_pre hrel hx hn).2
    unfold Data.endScanCheckB at h1
    simpa only [List.all_cons, List.all_nil, Bool.and_true] using h1

end Data

end Tile.Construction.Select.Select

#print axioms Tile.Construction.Select.Select.Data.outSide_scanCheckB
#print axioms Tile.Construction.Select.Select.Data.outSide_endScanCheckB
