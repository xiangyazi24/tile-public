/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Origin.Ns
import Tile.Construction.Origin.OrientLit
import Tile.Construction.Orientation.Projection

/-!
# ORIGIN: a linear contact checker over the coded rows, and its soundness

The ORIGIN cone tiles are the probe/race rows (17,842 numeric rows of
`Tile.Construction.Family.OriginEProbeData.nativeRowsTree`), the 195 RET/CD′ rows
(`Tile.Construction.Origin.Codebook.rcRows`) and the seal, in every frame `j`; all their tagged
faces carry extended codes (`Tile.Construction.Origin.Codebook.E`).  The gate receives from them;
its odd SELECT output is not part of this family.

## The check

`outAt` gives every extended code `c` a **sender face** `outAt c ∈ 0 … 5` (the face indices
`xm xp ym yp zm zp`), read from the explicit candidate mask
`Tile.Construction.Origin.OrientLit.outMaskLit`. The independent kernel run in
`Tile.Construction.Origin.ContactRun` validates this candidate on the installed rows. `rowOK r`:
every nonblank face `k` of the row with code
`c + 1` has `outAt c = k` (the row sends on `k`) or `outAt c = opp k` (the row receives on
`k`), and exactly one face receives: the row's **input** `inp r`.  The soundness below holds for
any function `outAt`; the one kernel evaluation of `originCheck` is in
`Tile.Construction.Origin.ContactRun`.

## Soundness (`core`)

If row `A` sends code `c` on a non-input face `d` (so `outAt c = d`) and row `B` carries `c` on
`d.opposite`, then `B` receives there: `d.opposite = inp B`.  No receiver index is needed:
every ORIGIN tile presenting the label is itself a checked row.  The whole-U* receivers of an
ORIGIN label are ORIGIN tiles of the same frame and the same extended code
(`Tile.Construction.Origin.Ns.origin_owner`, `Tile.Construction.Origin.LabelChars.frame_sep`,
`Tile.Construction.Origin.Codebook.E_injective`).

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Origin.Contact

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.IndexTree
open Tile.Checker.TreeStock (TileRow blankRow xm xp ym yp zm zp)
open Tile.Checker.TreeStock.Stock (dir_cases)
open Tile.Construction.Family.OriginEProbeData (nativeRowsTree)
open Tile.Construction.Origin.LabelChars (tall tall_get? get?_isSome frame_sep)
open Tile.Construction.Origin.Codebook

/-! ## 1. The checker -/

/-- The sender face of code `c`, read from the fixed candidate mask
(`Tile.Construction.Origin.OrientLit`). The check below validates it; its soundness holds for any
`outAt`. -/
def outAt (c : Nat) : Nat := Tile.Construction.Origin.OrientLit.outAtL c

/-- The opposite face index. -/
def oppI (k : Nat) : Nat := if k % 2 = 0 then k + 1 else k - 1

/-- Face `k` with face code `c` receives. -/
def faceIn (k c : Nat) : Bool := c != 0 && outAt (c - 1) == oppI k

/-- Face `k` with face code `c` is blank, or a code below `18125` that sends or receives. -/
def faceOK (k c : Nat) : Bool :=
  c == 0 || (decide (c ≤ 18125) && (outAt (c - 1) == k || outAt (c - 1) == oppI k))

/-- The local check of one row. -/
def rowOK (r : TileRow) : Bool :=
  faceOK 0 r.xmCode && faceOK 1 r.xpCode && faceOK 2 r.ymCode && faceOK 3 r.ypCode &&
    faceOK 4 r.zmCode && faceOK 5 r.zpCode &&
    ((faceIn 0 r.xmCode).toNat + (faceIn 1 r.xpCode).toNat + (faceIn 2 r.ymCode).toNat +
      (faceIn 3 r.ypCode).toNat + (faceIn 4 r.zmCode).toNat + (faceIn 5 r.zpCode).toNat == 1)

/-- Every face code of the row is at most `n`. -/
def codesLe (n : Nat) (r : TileRow) : Bool :=
  decide (r.xmCode ≤ n) && decide (r.xpCode ≤ n) && decide (r.ymCode ≤ n) &&
    decide (r.ypCode ≤ n) && decide (r.zmCode ≤ n) && decide (r.zpCode ≤ n)

/-- **The ORIGIN contact checker**: one pass over the probe/race rows, one over the RET/CD′
rows, and the sender faces of the seal port (`zp`) and of the gate input (`ym`). -/
def originCheck : Bool :=
  nativeRowsTree.wfB && decide (nativeRowsTree.size = 17842) &&
    tall (fun r => rowOK r && codesLe 17931 r) nativeRowsTree &&
    rcRows.all rowOK && decide (outAt cS = 5) && decide (outAt cG = 2)

/-! ## 2. Faces and indices -/

/-- The face index of a direction. -/
def idx (q : Direction 3) : Nat :=
  if q = xm then 0 else if q = xp then 1 else if q = ym then 2 else if q = yp then 3 else
  if q = zm then 4 else 5

theorem idx_opposite : ∀ q : Direction 3, oppI (idx q.opposite) = idx q := by
  apply dir_cases <;> decide

theorem i_xm : idx xm = 0 := by decide
theorem i_xp : idx xp = 1 := by decide
theorem i_ym : idx ym = 2 := by decide
theorem i_yp : idx yp = 3 := by decide
theorem i_zm : idx zm = 4 := by decide
theorem i_zp : idx zp = 5 := by decide

theorem c_xm (r : TileRow) : r.code xm = r.xmCode := by simp [TileRow.code]
theorem c_xp (r : TileRow) : r.code xp = r.xpCode := by simp [TileRow.code, xm, xp]
theorem c_ym (r : TileRow) : r.code ym = r.ymCode := by simp [TileRow.code, xm, xp, ym]
theorem c_yp (r : TileRow) : r.code yp = r.ypCode := by simp [TileRow.code, xm, xp, ym, yp]
theorem c_zm (r : TileRow) : r.code zm = r.zmCode := by simp [TileRow.code, xm, xp, ym, yp, zm]
theorem c_zp (r : TileRow) : r.code zp = r.zpCode := by
  simp [TileRow.code, xm, xp, ym, yp, zm, zp]

/-- `rowOK` read at a direction. -/
theorem rowOK_face {r : TileRow} (h : rowOK r = true) (q : Direction 3) :
    faceOK (idx q) (r.code q) = true := by
  simp only [rowOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, -⟩ := h
  revert q
  apply dir_cases <;>
    simp only [i_xm, i_xp, i_ym, i_yp, i_zm, i_zp, c_xm, c_xp, c_ym, c_yp, c_zm, c_zp] <;>
    assumption

/-- At most one receiving face. -/
theorem rowOK_unique {r : TileRow} (h : rowOK r = true) (q q' : Direction 3)
    (hq : faceIn (idx q) (r.code q) = true) (hq' : faceIn (idx q') (r.code q') = true) :
    q = q' := by
  simp only [rowOK, Bool.and_eq_true, beq_iff_eq] at h
  have hs := h.2
  revert q q'
  apply dir_cases <;> apply dir_cases <;> intro h1 h2 <;>
    first
    | rfl
    | (simp only [i_xm, i_xp, i_ym, i_yp, i_zm, i_zp, c_xm, c_xp, c_ym, c_yp, c_zm, c_zp]
          at h1 h2
       have e1 := congrArg Bool.toNat h1
       have e2 := congrArg Bool.toNat h2
       simp only [Bool.toNat_true] at e1 e2
       omega)

/-- The six directions in index order. -/
def dirs : List (Direction 3) := [xm, xp, ym, yp, zm, zp]

/-- **The input face** of a row. -/
def inp (r : TileRow) : Direction 3 :=
  (dirs.find? fun q => faceIn (idx q) (r.code q)).getD xm

/-- The input face receives. -/
theorem inp_in {r : TileRow} (h : rowOK r = true) : faceIn (idx (inp r)) (r.code (inp r)) =
    true := by
  have hs := h
  simp only [rowOK, Bool.and_eq_true, beq_iff_eq] at hs
  have : ∃ q ∈ dirs, faceIn (idx q) (r.code q) = true := by
    by_contra hn
    push_neg at hn
    have := hs.2
    simp only [dirs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Bool.not_eq_true] at hn
    simp only [i_xm, i_xp, i_ym, i_yp, i_zm, i_zp, c_xm, c_xp, c_ym, c_yp, c_zm, c_zp] at hn
    simp [hn] at this
  obtain ⟨q, hq, hq'⟩ := this
  unfold inp
  cases hf : dirs.find? (fun q => faceIn (idx q) (r.code q)) with
  | none => exact absurd hq' (by simpa using List.find?_eq_none.mp hf q hq)
  | some q0 => simpa using List.find?_some hf

/-- A receiving face is the input. -/
theorem eq_inp {r : TileRow} (h : rowOK r = true) {q : Direction 3}
    (hq : faceIn (idx q) (r.code q) = true) : q = inp r :=
  rowOK_unique h q (inp r) hq (inp_in h)

/-! ## 3. The numeric core -/

theorem faceIn_succ (k c : Nat) : faceIn k (c + 1) = (outAt c == oppI k) := by
  unfold faceIn
  rw [Nat.add_sub_cancel]
  cases outAt c == oppI k <;> simp

theorem faceOK_succ (k c : Nat) :
    faceOK k (c + 1) = (decide (c + 1 ≤ 18125) && (outAt c == k || outAt c == oppI k)) := by
  unfold faceOK
  rw [Nat.add_sub_cancel]
  simp

/-- A nonblank face of a checked row sends or receives. -/
theorem face_cases {r : TileRow} (h : rowOK r = true) (d : Direction 3) (c : Nat)
    (hc : r.code d = c + 1) : c < 18125 ∧ (outAt c = idx d ∨ outAt c = oppI (idx d)) := by
  have hf := rowOK_face h d
  rw [hc, faceOK_succ] at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hf
  exact ⟨by omega, hf.2⟩

/-- A face whose code is sent towards it is the input. -/
theorem in_of_out {r : TileRow} (h : rowOK r = true) (d : Direction 3) (c : Nat)
    (hc : r.code d = c + 1) (hout : outAt c = oppI (idx d)) : d = inp r := by
  apply eq_inp h
  rw [hc, faceIn_succ, hout]
  exact beq_self_eq_true _

/-- The face of `A` with code `c` sends unless it is `A`'s input. -/
theorem sends {rA : TileRow} (hA : rowOK rA = true) (d : Direction 3) (c : Nat)
    (hcA : rA.code d = c + 1) (hd : d ≠ inp rA) : outAt c = idx d := by
  rcases (face_cases hA d c hcA).2 with hout | hout
  · exact hout
  · exact absurd (in_of_out hA d c hcA hout) hd

/-- **Core.** `A` sends code `c` on its non-input face `d`; `B` carries `c` on `d.opposite`;
then `d.opposite` is `B`'s input. -/
theorem core {rA rB : TileRow} (hA : rowOK rA = true) (hB : rowOK rB = true) (d : Direction 3)
    (c : Nat) (hcA : rA.code d = c + 1) (hcB : rB.code d.opposite = c + 1) (hd : d ≠ inp rA) :
    d.opposite = inp rB := by
  apply in_of_out hB d.opposite c hcB
  rw [sends hA d c hcA hd, idx_opposite]

/-- A face of a checked row carries a code below `18125`. -/
theorem code_lt {r : TileRow} (h : rowOK r = true) (q : Direction 3) (c : Nat)
    (hc : r.code q = c + 1) : c < 18125 :=
  (face_cases h q c hc).1

/-! ## 4. The checked rows -/

open Tile.Construction.Origin.Orient (rowAt)

/-- The number of ORIGIN rows: 17,842 probe/race rows and 195 RET/CD′ rows. -/
abbrev rowCount : Nat := 18037

/-- One cons cell adds one to the length; used to count a list literal cell by cell. -/
private theorem length_cons_of_length {α : Type} {a : α} {l : List α} {n : Nat}
    (h : l.length = n) : (a :: l).length = n + 1 := by
  rw [List.length_cons, h]

/-- The RET/CD′ list has 195 rows: peel the literal one cell at a time, the remaining count
read off the numeral at each step. -/
theorem rcRows_length : rcRows.length = 195 := by
  unfold rcRows
  repeat' apply length_cons_of_length
  exact List.length_nil

/-- A probe/race row is a row of the tree. -/
theorem rowAt_native (hc : originCheck = true) (n : Nat) (hn : n < 17842) :
    nativeRowsTree.get? n = some (rowAt n) := by
  simp only [originCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hwf, hsz⟩, -⟩, -⟩, -⟩, -⟩ := hc
  obtain ⟨r, hr⟩ := get?_isSome hwf (by rw [hsz]; exact hn)
  simp only [rowAt, hn, ↓reduceIte, hr, Option.getD_some]

/-- **Every ORIGIN row passes the local check.** -/
theorem row_ok (hc : originCheck = true) (n : Nat) (hn : n < rowCount) :
    rowOK (rowAt n) = true := by
  have hc' := hc
  simp only [originCheck, Bool.and_eq_true, decide_eq_true_eq] at hc'
  obtain ⟨⟨⟨⟨⟨-, -⟩, hall⟩, hrc⟩, -⟩, -⟩ := hc'
  by_cases hn' : n < 17842
  · have h := tall_get? _ nativeRowsTree hall n (rowAt n) (rowAt_native hc n hn')
    simp only [Bool.and_eq_true] at h
    exact h.1
  · have hn18 : n < 18037 := hn
    have hk : n - 17842 < rcRows.length := by rw [rcRows_length]; omega
    have hrow : rowAt n = rcRows[n - 17842] := by
      simp only [rowAt, hn', ↓reduceIte]
      exact List.getD_eq_getElem _ _ hk
    rw [hrow]
    exact List.all_eq_true.mp hrc _ (List.getElem_mem hk)

/-- Every face code of a probe/race row is in the probe/race codebook. -/
theorem row_le (hc : originCheck = true) (n : Nat) (hn : n < 17842) :
    codesLe 17931 (rowAt n) = true := by
  have hc' := hc
  simp only [originCheck, Bool.and_eq_true, decide_eq_true_eq] at hc'
  obtain ⟨⟨⟨⟨⟨-, -⟩, hall⟩, -⟩, -⟩, -⟩ := hc'
  have h := tall_get? _ nativeRowsTree hall n (rowAt n) (rowAt_native hc n hn)
  simp only [Bool.and_eq_true] at h
  exact h.2

/-- The seal's port code is sent on `zp`. -/
theorem out_cS (hc : originCheck = true) : outAt cS = 5 := by
  simp only [originCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact hc.1.2

/-- A checked row carrying the seal's port code `cS` on `zm` receives it there. -/
theorem cS_input (hc : originCheck = true) {r : TileRow} (h : rowOK r = true)
    (hd : r.code zm = cS + 1) : zm = inp r :=
  in_of_out h zm cS hd (by rw [out_cS hc]; rfl)

end

end Tile.Construction.Origin.Contact

#print axioms Tile.Construction.Origin.Contact.core
#print axioms Tile.Construction.Origin.Contact.row_ok
#print axioms Tile.Construction.Origin.Contact.row_le
#print axioms Tile.Construction.Origin.Contact.cS_input
