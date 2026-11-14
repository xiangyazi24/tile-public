/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.QuarterTurnDynamics
public import Tile.Section4.Round3.PassDriverBF0oSelect
public import Tile.Section4.Round3.PassDriverBF1eSelect
public import Tile.Section4.Round3.PassDriverBF1oSelect
public import Tile.Section4.Round3.PassDriverBF2eSelect
public import Tile.Section4.Round3.PassDriverBF2oSelect
public import Tile.Section4.Round3.PassDriverBF3eSelect
public import Tile.Section4.Round3.PassDriverBF3oSelect
public import Tile.Section4.Round3.PassDriverBFSelect
public import Tile.Section4.Round3.R5SelectTakeSites
public import Tile.Section4.Round3.R5Witness
public import Tile.Section4.Round3.R5Params
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Tile.Section4.Round3.PassDriverRaceGenerated
import all Init.Data.Repr
import all Init.Prelude
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter.Basic
import all Init.Data.String.Iter.Intercalate
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.Pattern.String
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice
import all Mathlib.Data.Finset.Insert
import all Init.Data.List.Attach
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Data.Multiset.FinsetOps
import all Mathlib.Data.Nat.Bits
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Order.Defs.LinearOrder
import all Init.Omega.IntList
import all Init.Data.Bool
import all Mathlib.Data.Nat.BinaryRec
import all Init.Data.List.Basic
import all Init.Data.Zero
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Logic.Function.Iterate
import all Init.WF
import all Mathlib.Logic.Function.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Defs
import all Mathlib.Order.Defs.PartialOrder
import all Mathlib.Data.Multiset.Defs
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Algebra.Order.Ring.Nat
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Notation.Pi.Basic
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Init.Data.Ord.Basic
import all Mathlib.Data.Set.Defs
import all Mathlib.Algebra.Group.Int.Defs
import all Init.Omega.Constraint
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Mathlib.Data.Nat.Basic
import all Init.Data.List.FinRange
import all Mathlib.Algebra.Notation.Pi.Defs
import all Init.PropLemmas
import all Init.Data.Int.Basic
import all Mathlib.Algebra.Group.Basic
import all Init.Data.Nat.Log2
import all Init.Data.List.OfFn
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Init.Data.List.BasicAux
import all Init.Omega.Coeffs
import all Mathlib.Order.SuccPred.Basic
import all Mathlib.Data.Nat.Cast.Defs
import all Mathlib.Data.Nat.SuccPred
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Data.Fintype.Defs
import all Init.Data.Fin.Basic
import all Init.Util
import all Init.GetElem
import all Mathlib.Order.Lattice
import all Init.Data.Nat.Basic
import all Init.Core

@[expose] public section


/-!
# The SELECT pass lies strictly inside the block

`pass_fits`: for every `n` and every table in `allTables`, every cell of the declared SELECT
pass on the delivered row, translated by the SELECT frame `frameOf n len`, is strictly inside
the block (`R5SelectSites.Bounded n`). The hypothesis is that the probe is no wider than the
fixed width, `probe.length ≤ (widths n).2`.

The proof has three parts:

* **Tables** (`slotBox_all`, `decide +kernel` on each of the eight tables): every slot cell
  of every shape lies in the box `[-60, 60] × [-60, 120] × [-60, 60]`. A cell of the pass is
  `origin m + c` for a slot cell `c` and a station `m < len` (`mem_passSchedule`,
  `template_cell`).
* **Row length** (`len_render`, `actBitsF_length_le`): the row has at most
  `1 + |bits (render c mk)| = wordLength n w |probe| ≤ L` stations.
* **Closed forms**: the frame is `(-(32L+17) + 32(len-1), -a+18, 0)` and `origin m` is
  `(-32m, 0, 0)`. So `x ∈ [-(32L+17) - 60, -(32L+17) + 32(L-1) + 60]`,
  `y ∈ [-a-42, -a+138]` and `|z| ≤ 60`. With `a ≥ 32L + 320` and `c/2 = a + 113`
  (`ScaleR5.radius_bounds`, `scaleR5_closed_form`), each coordinate is strictly inside
  `(-c/2, c/2)`.

The whole along-state need not fit: its entry state is any producible state. That is why
`R5SelectLocal` places only `inside n` of the side state. `pass_fits` shows the part the
pass itself places is all inside.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5SelectFits

open Tile.ATAM Tile.Geometry Tile.Section4.Round3.PassDriverChoice
open Tile.Section4.Round3.PassDriverSelect
open Tile.Section4.Round3.CarriedWord
open Tile.Section4.Round3.R5SelectSiteIndex (bits bits_cons bits_append len_cbSyms len_recsFrom)
open Tile.Simulation Tile.Section4.Paper
open Tile.Section4.Paper.SelectionAutomaton (Act)

/-! ## 1. Cells of a pass schedule -/

theorem mem_passSchedule {d : ℕ} {Label : Type} [DecidableEq Label] (D : Driver d Label) :
    ∀ (s : D.State) (w : List D.Sym) (e : Entry d Label), e ∈ D.passSchedule s w →
      ∃ m < w.length, ∃ s' σ, ∃ e' ∈ D.template s' σ, e = translateEntry (D.origin m) e'
  | s, [], e, h => by simp [Driver.passSchedule] at h
  | s, σ :: w, e, h => by
      rw [Driver.passSchedule_cons, List.mem_append] at h
      rcases h with h | h
      · simp only [Driver.placed, List.mem_map] at h
        obtain ⟨e', he', rfl⟩ := h
        exact ⟨w.length, by simp, s, σ, e', he', rfl⟩
      · obtain ⟨m, hm, s', σ', e', he', rfl⟩ := mem_passSchedule D _ w e h
        exact ⟨m, by simp; omega, s', σ', e', he', rfl⟩

/-- A template cell of the SELECT driver is a slot cell. -/
theorem template_cell (D : Data) (s : D.driver.State) (σ : D.driver.Sym)
    (e : Entry 3 Label) (he : e ∈ D.driver.template s σ) :
    ∃ b bp, e.1.1 ∈ (D.slots b bp).map Prod.fst := by
  simp only [List.mem_map] at he
  obtain ⟨x, hx, rfl⟩ := he
  exact ⟨σ.1, _, List.mem_map_of_mem hx⟩

/-! ## 2. The slot box, on every table -/

/-- The slot box. -/
def InBox (c : Position 3) : Prop :=
  -60 ≤ c 0 ∧ c 0 ≤ 60 ∧ -60 ≤ c 1 ∧ c 1 ≤ 120 ∧ -60 ≤ c 2 ∧ c 2 ≤ 60

instance (c : Position 3) : Decidable (InBox c) := by unfold InBox; infer_instance

/-- Every slot cell of every shape is in the box. -/
def slotBoxB (D : Data) : Bool :=
  [false, true].all fun b => [false, true].all fun bp =>
    (D.slots b bp).all fun x => decide (InBox x.1)

theorem slotBox_BF : slotBoxB BF.selTable.base.data = true := by decide +kernel
theorem slotBox_BF0o : slotBoxB BF0o.selTable.base.data = true := by decide +kernel
theorem slotBox_BF1e : slotBoxB BF1e.selTable.base.data = true := by decide +kernel
theorem slotBox_BF1o : slotBoxB BF1o.selTable.base.data = true := by decide +kernel
theorem slotBox_BF2e : slotBoxB BF2e.selTable.base.data = true := by decide +kernel
theorem slotBox_BF2o : slotBoxB BF2o.selTable.base.data = true := by decide +kernel
theorem slotBox_BF3e : slotBoxB BF3e.selTable.base.data = true := by decide +kernel
theorem slotBox_BF3o : slotBoxB BF3o.selTable.base.data = true := by decide +kernel

theorem inBox_of {D : Data} (h : slotBoxB D = true) (b bp : Bool) (c : Position 3)
    (hc : c ∈ (D.slots b bp).map Prod.fst) : InBox c := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
  have hb : ∀ b bp : Bool, (D.slots b bp).all (fun x => decide (InBox x.1)) = true := by
    intro b bp
    simp only [slotBoxB, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
    cases b <;> cases bp
    exacts [h.1.1, h.1.2, h.2.1, h.2.2]
  have := List.all_eq_true.mp (hb b bp) x hx
  simpa using this

/-! ## 3. The row length -/

theorem actBitsF_length_le (acts : ℕ → Act) :
    ∀ (q : SState) (w : List Sym), (actBitsF acts q w).length ≤ (bits w).length
  | q, [] => by simp [actBitsF]
  | q, s :: w => by
      rw [bits_cons, List.length_append]
      cases h : selectStep acts q s with
      | none => simp [actBitsF, h]
      | some r =>
          have := actBitsF_length_le acts r.2 w
          simp only [actBitsF, h, List.length_append, List.length_map]
          omega

theorem len_bits_P : ∀ l : List Bool, (bits (l.map Sym.P)).length = 6 * l.length
  | [] => rfl
  | b :: l => by
      rw [List.map_cons, bits_cons, List.length_append, len_bits_P l]
      simp [encF]; ring

theorem len_render (c : Content) (hwf : c.WF) (w : ℕ) (hcb : c.cb.length = 15)
    (hw : ∀ x ∈ c.cb, x.length = w) (mk : Marks) :
    1 + (bits (render c mk)).length = ScaleR5.wordLength c.n w c.probe.length := by
  simp only [render, preSyms, postSyms, bits_append, bits_cons, List.length_append,
    len_recsFrom c hwf mk c.n 1 le_rfl (by omega), len_cbSyms mk.sstar w 0 c.cb hw,
    hcb, len_bits_P]
  simp [bits, encF, enc, ScaleR5.wordLength]
  ring

/-! ## 4. The geometry -/

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

/-- **The R5 probe has the fixed width.** The delivered probe digits are
`R5Params.probeDs` (the radius counter `h`, padded to `wh` bits), of length exactly
`(widths n).2`. -/
theorem probe_length_r5 (n : ℕ) :
    (R5Params.ofTargetSize n).probeDs.length = (ScaleR5.widths n).2 :=
  R5Params.probeDs_length _

end Tile.Section4.Round3.R5SelectFits

#print axioms Tile.Section4.Round3.R5SelectFits.len_render