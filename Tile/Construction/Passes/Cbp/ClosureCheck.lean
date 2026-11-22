/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Cbp.InstalledClosure
public import Tile.Construction.Passes.Cbp.Keys
public import Tile.Construction.Select.BF1eInstance
public import Tile.Construction.Select.BF2eInstance
public import Tile.Construction.Select.BF3eInstance
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Race.Generated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Passes.Tdn.KCells
import Tile.Checker.FiniteSeedCertificate
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Tile.Construction.Seed.ColumnsTdnGenerated
import all Tile.Construction.Family.OriginEProbeData
import all Tile.Construction.Prefix.EvenLabelData

@[expose] public section


/-! The two whole-graph C5/C6 closure statements on the installed CBP arrays.

A candidate state set is a bit mask produced by a worklist search over the
balanced view of the option arrays. The search is only a generator: soundness
never inspects it. Each mask is accepted by one linear pass over the
literal option array, which checks that it is closed under every option of
every marked state (`closedFrom`, C5), of every marked state/residue pair
(`closed6From`, C6), or of every marked state at each of the six E layers
(`closedEFrom`, C6). Induction over installed paths then puts every path
endpoint in the mask. No state list, raw machine or quotient is used.

The residue check runs once, on the side-`0` table (`absorbed_0e`). The side
tables agree with it outside the states that can reach a side row
(`Data.TablesAgree`, the `tables_agree` of each instance module), the search
from `H.sel` never leaves the agreeing states (`search_mem`), and the linear
passes read the differing rows only at unmarked states, so the check of a side
table is the check of `BF` (`absorbedCheck_transfer`); the odd tables run the
machine of the even table of their side (`absorbedCheck_tables`). -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Cbp.ClosureCheck
open Tile.Construction.Select.Select
open Tile.Construction.Passes.Out.OutgoingSource (cbpData)
open Tile.Construction.Platform.StaticContracts
open Tile.Construction.Passes.Cbp.InstalledClosure

/-! ## Closure of a state mask -/

/-- Every option of every row of a marked state targets a marked state. Row
`i` belongs to state `i / 2`. -/
def closedFrom (mask : Nat) : Nat → List (List (Bool × Nat)) → Bool
  | _, [] => true
  | i, row :: rows =>
      (!mask.testBit (i / 2) || row.all fun option => mask.testBit option.2) &&
        closedFrom mask (i + 1) rows

theorem closedFrom_sound (mask : Nat) :
    ∀ (rows : List (List (Bool × Nat))) (i : Nat), closedFrom mask i rows = true →
      ∀ (j : Nat) (row : List (Bool × Nat)), rows[j]? = some row →
        mask.testBit ((i + j) / 2) = true → ∀ option ∈ row, mask.testBit option.2 = true
  | [], _, _, j, row, h, _, _, _ => by simp at h
  | first :: rows, i, check, j, row, h, marked, option, member => by
    simp only [closedFrom,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at check
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      subst row
      rcases check.1 with unmarked | all
      · rw [Nat.add_zero] at marked
        rw [marked] at unmarked
        cases unmarked
      · exact List.all_eq_true.mp all option member
    | succ j =>
      simp only [List.getElem?_cons_succ] at h
      exact closedFrom_sound mask rows (i + 1) check.2 j row h
        (by rw [show i + 1 + j = i + (j + 1) by omega]; exact marked) option member

/-- Every installed edge from a marked state ends at a marked state. -/
theorem edge_marked (D : Data) (mask : Nat) (check : closedFrom mask 0 D.optTable = true)
    {state next : Nat} {read written : Bool} (edge : (written,next) ∈ D.opts state read)
    (marked : mask.testBit state = true) : mask.testBit next = true := by
  unfold Data.opts at edge
  rw [List.getD_eq_getElem?_getD] at edge
  cases h : D.optTable[2 * state + read.toNat]? with
  | none => simp only [h,Option.getD_none,List.not_mem_nil] at edge
  | some row =>
    simp only [h,Option.getD_some] at edge
    have hidx : (0 + (2 * state + read.toNat)) / 2 = state := by
      cases read <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
    exact closedFrom_sound mask D.optTable 0 check _ row h (by rw [hidx]; exact marked)
      (written,next) edge

theorem path_marked {side : Fin 4} {odd : Bool} (mask : Nat)
    (check : closedFrom mask 0 (cbpData side odd).optTable = true)
    {start finish : Nat} {input output : List Bool}
    (path : InstalledCbp.Path side odd start input output finish) :
    mask.testBit start = true → mask.testBit finish = true := by
  induction path with
  | nil => exact id
  | cons edge tail ih => exact fun marked => ih (edge_marked (cbpData side odd) mask check edge
      marked)

/-! ## Closure of a state/residue mask (bit `6 * state + residue`) -/

def closed6From (mask : Nat) : Nat → List (List (Bool × Nat)) → Bool
  | _, [] => true
  | i, row :: rows =>
      (List.range 6).all (fun k => !mask.testBit (6 * (i / 2) + k) ||
        row.all fun option => mask.testBit (6 * option.2 + (k + 1) % 6)) &&
        closed6From mask (i + 1) rows

theorem closed6From_sound (mask : Nat) :
    ∀ (rows : List (List (Bool × Nat))) (i : Nat), closed6From mask i rows = true →
      ∀ (j : Nat) (row : List (Bool × Nat)), rows[j]? = some row → ∀ k, k < 6 →
        mask.testBit (6 * ((i + j) / 2) + k) = true → ∀ option ∈ row,
          mask.testBit (6 * option.2 + (k + 1) % 6) = true
  | [], _, _, j, row, h, _, _, _, _, _ => by simp at h
  | first :: rows, i, check, j, row, h, k, hk, marked, option, member => by
    simp only [closed6From,Bool.and_eq_true] at check
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      subst row
      have hkk := List.all_eq_true.mp check.1 k (List.mem_range.mpr hk)
      simp only [Bool.or_eq_true,Bool.not_eq_true'] at hkk
      rcases hkk with unmarked | all
      · rw [Nat.add_zero] at marked
        rw [marked] at unmarked
        cases unmarked
      · exact List.all_eq_true.mp all option member
    | succ j =>
      simp only [List.getElem?_cons_succ] at h
      exact closed6From_sound mask rows (i + 1) check.2 j row h k hk
        (by rw [show i + 1 + j = i + (j + 1) by omega]; exact marked) option member

theorem edge_marked6 (D : Data) (mask : Nat) (check : closed6From mask 0 D.optTable = true)
    {state next : Nat} {read written : Bool} (edge : (written,next) ∈ D.opts state read)
    (k : Nat) (hk : k < 6) (marked : mask.testBit (6 * state + k) = true) :
    mask.testBit (6 * next + (k + 1) % 6) = true := by
  unfold Data.opts at edge
  rw [List.getD_eq_getElem?_getD] at edge
  cases h : D.optTable[2 * state + read.toNat]? with
  | none => simp only [h,Option.getD_none,List.not_mem_nil] at edge
  | some row =>
    simp only [h,Option.getD_some] at edge
    have hidx : (0 + (2 * state + read.toNat)) / 2 = state := by
      cases read <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
    exact closed6From_sound mask D.optTable 0 check _ row h k hk (by rw [hidx]; exact marked)
      (written,next) edge

theorem path_marked6 {side : Fin 4} {odd : Bool} (mask : Nat)
    (check : closed6From mask 0 (cbpData side odd).optTable = true)
    {start finish : Nat} {input output : List Bool}
    (path : InstalledCbp.Path side odd start input output finish) :
    ∀ k, k < 6 → mask.testBit (6 * start + k) = true →
      mask.testBit (6 * finish + (k + input.length) % 6) = true := by
  induction path with
  | nil => intro k hk marked; simpa only [List.length_nil,Nat.add_zero,Nat.mod_eq_of_lt hk] using
              marked
  | @cons state next finish read written input output edge tail ih =>
    intro k hk marked
    have step := edge_marked6 (cbpData side odd) mask check edge k hk marked
    have result := ih ((k + 1) % 6) (Nat.mod_lt _ (by decide)) step
    have hmod : ((k + 1) % 6 + input.length) % 6 = (k + (read :: input).length) % 6 := by
      simp only [List.length_cons]
      omega
    rwa [hmod] at result

/-! ## Worklist generators (never used by soundness) -/

/-- Targets of a state on both read bits, through the balanced view. -/
def targets (D : Data) (state : Nat) : List Nat :=
  let record := Tile.Construction.Select.TraceTable.recAt
      (Tile.Construction.Select.TraceTable.recTree D) state
  record.2.1.map Prod.snd ++ record.2.2.map Prod.snd

/-- Worklist search from marked seeds; `next` lists the successors of a bit. -/
def search (next : Nat → List Nat) : Nat → List Nat → Nat → Nat
  | 0, _, mask => mask
  | _, [], mask => mask
  | fuel + 1, bit :: todo, mask =>
      let fresh := (next bit).filter fun b => !mask.testBit b
      search next fuel (fresh ++ todo) (fresh.foldl (fun m b => m ||| 2 ^ b) mask)

def stateMask (D : Data) (start : Nat) : Nat :=
  search (targets D) 20000 [start] (2 ^ start)

/-- Successor bits of a state/residue bit: the targets' bits at the next residue. -/
def residueNext (D : Data) (bit : Nat) : List Nat :=
  (targets D (bit / 6)).map fun t => 6 * t + (bit % 6 + 1) % 6

def residueMask (D : Data) : Nat :=
  search (residueNext D) 40000 [6 * 3] (2 ^ (6 * 3))

/-! ## F1: H.al, H.out and H.pa closures avoid the four TAKE sources -/

def takeFreeCheck (D : Data) (start : Nat) : Bool :=
  let mask := stateMask D start
  closedFrom mask 0 D.optTable && mask.testBit start &&
    !mask.testBit 4 && !mask.testBit 5 && !mask.testBit 745 && !mask.testBit 1513

theorem takeFree_al_0e : takeFreeCheck (cbpData 0 false) 0 = true := by decide +kernel
theorem takeFree_al_0o : takeFreeCheck (cbpData 0 true) 0 = true := by decide +kernel
theorem takeFree_al_1e : takeFreeCheck (cbpData 1 false) 0 = true := by decide +kernel
theorem takeFree_al_1o : takeFreeCheck (cbpData 1 true) 0 = true := by decide +kernel
theorem takeFree_al_2e : takeFreeCheck (cbpData 2 false) 0 = true := by decide +kernel
theorem takeFree_al_2o : takeFreeCheck (cbpData 2 true) 0 = true := by decide +kernel
theorem takeFree_al_3e : takeFreeCheck (cbpData 3 false) 0 = true := by decide +kernel
theorem takeFree_al_3o : takeFreeCheck (cbpData 3 true) 0 = true := by decide +kernel

theorem takeFree_al (side : Fin 4) (odd : Bool) : takeFreeCheck (cbpData side odd) 0 = true :=
  by fin_cases side <;> cases odd
     exacts [takeFree_al_0e, takeFree_al_0o, takeFree_al_1e, takeFree_al_1o, takeFree_al_2e,
         takeFree_al_2o, takeFree_al_3e, takeFree_al_3o]

theorem takeFree_out_0e : takeFreeCheck (cbpData 0 false) 1 = true := by decide +kernel
theorem takeFree_out_0o : takeFreeCheck (cbpData 0 true) 1 = true := by decide +kernel
theorem takeFree_out_1e : takeFreeCheck (cbpData 1 false) 1 = true := by decide +kernel
theorem takeFree_out_1o : takeFreeCheck (cbpData 1 true) 1 = true := by decide +kernel
theorem takeFree_out_2e : takeFreeCheck (cbpData 2 false) 1 = true := by decide +kernel
theorem takeFree_out_2o : takeFreeCheck (cbpData 2 true) 1 = true := by decide +kernel
theorem takeFree_out_3e : takeFreeCheck (cbpData 3 false) 1 = true := by decide +kernel
theorem takeFree_out_3o : takeFreeCheck (cbpData 3 true) 1 = true := by decide +kernel

theorem takeFree_out (side : Fin 4) (odd : Bool) : takeFreeCheck (cbpData side odd) 1 = true :=
  by fin_cases side <;> cases odd
     exacts [takeFree_out_0e, takeFree_out_0o, takeFree_out_1e, takeFree_out_1o, takeFree_out_2e,
         takeFree_out_2o, takeFree_out_3e, takeFree_out_3o]

theorem takeFree_pa_0e : takeFreeCheck (cbpData 0 false) 2 = true := by decide +kernel
theorem takeFree_pa_0o : takeFreeCheck (cbpData 0 true) 2 = true := by decide +kernel
theorem takeFree_pa_1e : takeFreeCheck (cbpData 1 false) 2 = true := by decide +kernel
theorem takeFree_pa_1o : takeFreeCheck (cbpData 1 true) 2 = true := by decide +kernel
theorem takeFree_pa_2e : takeFreeCheck (cbpData 2 false) 2 = true := by decide +kernel
theorem takeFree_pa_2o : takeFreeCheck (cbpData 2 true) 2 = true := by decide +kernel
theorem takeFree_pa_3e : takeFreeCheck (cbpData 3 false) 2 = true := by decide +kernel
theorem takeFree_pa_3o : takeFreeCheck (cbpData 3 true) 2 = true := by decide +kernel

theorem takeFree_pa (side : Fin 4) (odd : Bool) : takeFreeCheck (cbpData side odd) 2 = true :=
  by fin_cases side <;> cases odd
     exacts [takeFree_pa_0e, takeFree_pa_0o, takeFree_pa_1e, takeFree_pa_1o, takeFree_pa_2e,
         takeFree_pa_2o, takeFree_pa_3e, takeFree_pa_3o]

/-- A named TAKE edge starts at one of the four fixed source indices. -/
theorem named_source {state next : Nat} {read written : Bool}
    (named : Tile.Construction.Select.PrefixEffect.namedTakeB state read written next = true) :
    state = 4 ∨ state = 5 ∨ state = 745 ∨ state = 1513 := by
  unfold Tile.Construction.Select.PrefixEffect.namedTakeB at named
  cases hs : Tile.Construction.Family.SelectSpelling.stationStateNames[state]? with
  | none => simp [hs] at named
  | some a =>
    cases ht : Tile.Construction.Family.SelectSpelling.stationStateNames[next]? with
    | none => simp [hs,ht] at named
    | some z =>
      simp only [hs,ht,Bool.and_eq_true] at named
      have hsem := (Tile.Construction.Select.PrefixEffect.semTakeB_spec a z).mp named.2
      have hname : InstalledCbp.name state = some a := hs
      rcases hsem with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
      · exact Or.inl (Tile.Construction.Passes.Cbp.Residue.name_index_injective hname
          Tile.Construction.Passes.Cbp.Headers.name_q0)
      · exact Or.inr (Or.inl (Tile.Construction.Passes.Cbp.Residue.name_index_injective hname
          Tile.Construction.Passes.Cbp.Headers.name_q1))
      · exact Or.inr (Or.inr (Or.inl
          (Tile.Construction.Passes.Cbp.Residue.name_index_injective hname
              Tile.Construction.Passes.Cbp.Headers.name_q1666)))
      · exact Or.inr (Or.inr (Or.inr
          (Tile.Construction.Passes.Cbp.Residue.name_index_injective hname
              Tile.Construction.Passes.Cbp.Headers.name_q2357)))

theorem takeFree_sound {side : Fin 4} {odd : Bool} {start : Nat}
    (check : takeFreeCheck (cbpData side odd) start = true) {state : Nat}
    (reach : ∃ input output, InstalledCbp.Path side odd start input output state) :
    state ≠ 4 ∧ state ≠ 5 ∧ state ≠ 745 ∧ state ≠ 1513 := by
  obtain ⟨input,output,path⟩ := reach
  unfold takeFreeCheck at check
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at check
  obtain ⟨⟨⟨⟨⟨closed,seed⟩,h4⟩,h5⟩,h745⟩,h1513⟩ := check
  have marked := path_marked _ closed path seed
  refine ⟨?_,?_,?_,?_⟩ <;> rintro rfl <;> simp_all

/-- **F1**: no named TAKE edge is reachable from H.al, H.out or H.pa. -/
theorem nonSelectTakeFree : NonSelectTakeFree := by
  intro side odd header state next read written reach _ named
  cases header
  · exact absurd (named_source named) (by
      have := takeFree_sound (takeFree_al side odd) reach; omega)
  · exact absurd (named_source named) (by
      have := takeFree_sound (takeFree_out side odd) reach; omega)
  · exact absurd (named_source named) (by
      have := takeFree_sound (takeFree_pa side odd) reach; omega)
  · rfl

/-! ## F2: the residue-one set of H.sel is absorbed by E -/

/-- E-layer closure: bit `7 * state + j` marks a state after the first `j`
bits of E. Every option of a marked row whose read bit is E's bit `j` must
reach a marked state at layer `j + 1`. Row `i` reads `i % 2 = 1`. -/
def closedEFrom (mask : Nat) : Nat → List (List (Bool × Nat)) → Bool
  | _, [] => true
  | i, row :: rows =>
      (List.range 6).all (fun j =>
        !(InstalledCbp.endBits.getD j false == decide (i % 2 = 1)) ||
          !mask.testBit (7 * (i / 2) + j) ||
          row.all fun option => mask.testBit (7 * option.2 + (j + 1))) &&
        closedEFrom mask (i + 1) rows

theorem closedEFrom_sound (mask : Nat) :
    ∀ (rows : List (List (Bool × Nat))) (i : Nat), closedEFrom mask i rows = true →
      ∀ (k : Nat) (row : List (Bool × Nat)), rows[k]? = some row → ∀ j, j < 6 →
        InstalledCbp.endBits.getD j false = decide ((i + k) % 2 = 1) →
        mask.testBit (7 * ((i + k) / 2) + j) = true → ∀ option ∈ row,
          mask.testBit (7 * option.2 + (j + 1)) = true
  | [], _, _, k, row, h, _, _, _, _, _, _ => by simp at h
  | first :: rows, i, check, k, row, h, j, hj, bit, marked, option, member => by
    simp only [closedEFrom,Bool.and_eq_true] at check
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      subst row
      have hjj := List.all_eq_true.mp check.1 j (List.mem_range.mpr hj)
      rw [Nat.add_zero] at bit marked
      simp only [bit,marked,beq_self_eq_true,Bool.not_true,Bool.false_or] at hjj
      exact List.all_eq_true.mp hjj option member
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      exact closedEFrom_sound mask rows (i + 1) check.2 k row h j hj
        (by rw [show i + 1 + k = i + (k + 1) by omega]; exact bit)
        (by rw [show i + 1 + k = i + (k + 1) by omega]; exact marked) option member

theorem drop_cons_info {l rest : List Bool} {j : Nat} {a : Bool} (h : l.drop j = a :: rest) :
    l.getD j false = a ∧ l.drop (j + 1) = rest := by
  constructor
  · have hh := congrArg List.head? h
    rw [List.head?_drop] at hh
    simp only [List.head?_cons] at hh
    simp only [List.getD_eq_getElem?_getD,hh,Option.getD_some]
  · have ht := congrArg List.tail h
    rw [List.tail_drop] at ht
    simpa using ht

theorem path_layer {side : Fin 4} {odd : Bool} (mask : Nat)
    (check : closedEFrom mask 0 (cbpData side odd).optTable = true)
    {start finish : Nat} {input output : List Bool}
    (path : InstalledCbp.Path side odd start input output finish) :
    ∀ j, input = InstalledCbp.endBits.drop j → mask.testBit (7 * start + j) = true →
      mask.testBit (7 * finish + (j + input.length)) = true := by
  induction path with
  | nil => intro j _ marked; simpa using marked
  | @cons state next finish read written input output edge tail ih =>
    intro j hin marked
    obtain ⟨hread,hrest⟩ := drop_cons_info hin.symm
    have hj : j < 6 := by
      by_contra hge
      have : InstalledCbp.endBits.drop j = [] :=
        List.drop_eq_nil_of_le (by simp [InstalledCbp.endBits]; omega)
      rw [← hin] at this
      cases this
    have step : mask.testBit (7 * next + (j + 1)) = true := by
      unfold InstalledCbp.Edge Data.opts at edge
      rw [List.getD_eq_getElem?_getD] at edge
      cases h : (cbpData side odd).optTable[2 * state + read.toNat]? with
      | none => simp only [h,Option.getD_none,List.not_mem_nil] at edge
      | some row =>
        simp only [h,Option.getD_some] at edge
        have hidx : (0 + (2 * state + read.toNat)) / 2 = state := by
          cases read <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
        have hpar : InstalledCbp.endBits.getD j false =
            decide ((0 + (2 * state + read.toNat)) % 2 = 1) := by
          rw [hread]; cases read <;> simp <;> omega
        exact closedEFrom_sound mask _ 0 check _ row h j hj hpar
          (by rw [hidx]; exact marked) (written,next) edge
    have result := ih (j + 1) hrest.symm step
    simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1] using result

/-- Successor bits of an E-layer bit: the options on E's bit `j` lead to layer `j + 1`. -/
def layerNext (D : Data) (bit : Nat) : List Nat :=
  if bit % 7 < 6 then
    let record := Tile.Construction.Select.TraceTable.recAt
        (Tile.Construction.Select.TraceTable.recTree D) (bit / 7)
    ((if InstalledCbp.endBits.getD (bit % 7) false then record.2.2 else record.2.1).map
      fun option => 7 * option.2 + (bit % 7 + 1))
  else []

/-- The layer-`0` bits of the residue-one states. -/
def layerSeeds (residue : Nat) : List Nat :=
  ((List.range 2904).filter fun s => residue.testBit (6 * s + 1)).map (7 * ·)

/-- The E-layer search seeded by the residue-one states. -/
def layerMask (D : Data) (residue : Nat) : Nat :=
  search (layerNext D) 40000 (layerSeeds residue)
    ((layerSeeds residue).foldl (fun m b => m ||| 2 ^ b) 0)

def absorbedCheck (D : Data) : Bool :=
  let residue := residueMask D
  let layer := layerMask D residue
  closed6From residue 0 D.optTable && residue.testBit (6 * 3) &&
    decide (residue < 2 ^ (6 * 2904)) && closedEFrom layer 0 D.optTable &&
    decide (layer < 2 ^ (7 * 2904)) &&
    (List.range 2904).all fun state =>
      (!residue.testBit (6 * state + 1) || layer.testBit (7 * state)) &&
        (!layer.testBit (7 * state + 6) || (state == 2370 || state == 2563 || state == 2852))

/-- The residue and E-layer closure check reads only the machine tables. -/
theorem absorbedCheck_tables {D E : Data} (hk : D.keyTable = E.keyTable)
    (ho : D.optTable = E.optTable) : absorbedCheck D = absorbedCheck E := by
  have ht : Tile.Construction.Select.TraceTable.recTree D =
      Tile.Construction.Select.TraceTable.recTree E := by
    unfold Tile.Construction.Select.TraceTable.recTree
    rw [hk, ho]
  unfold absorbedCheck residueMask layerMask residueNext layerNext targets
  rw [ht, ho]

/-- The odd (elbowed) data of a side has the option table of the even data of that side. -/
theorem odd_optTable : ∀ side : Fin 4,
    (cbpData side true).optTable = (cbpData side false).optTable
  | 0 => by
      change BF0o.optTable = BF.optTable
      simp only [BF0o.optTable]
  | 1 => by
      change BF1o.optTable = BF1e.optTable
      simp only [BF1o.optTable, BF1e.optTable]
  | 2 => by
      change BF2o.optTable = BF2e.optTable
      simp only [BF2o.optTable, BF2e.optTable]
  | 3 => by
      change BF3o.optTable = BF3e.optTable
      simp only [BF3o.optTable, BF3e.optTable]

/-- The odd data of a side has the key table of the even data of that side. -/
theorem odd_keyTable (side : Fin 4) :
    (cbpData side true).keyTable = (cbpData side false).keyTable :=
  (Tile.Construction.Passes.Cbp.Keys.installed_keyTable side true).trans
    (Tile.Construction.Passes.Cbp.Keys.installed_keyTable side false).symm

theorem absorbed_0e : absorbedCheck (cbpData 0 false) = true := by decide +kernel
/-- The odd tables run the machine of the even table of their side. -/
theorem absorbed_0o : absorbedCheck (cbpData 0 true) = true :=
  (absorbedCheck_tables (odd_keyTable 0) (odd_optTable 0)).trans absorbed_0e
/-! ### The check of a side table is the check of `BF`

A side table agrees with `BF` outside the states that can reach one of its side rows
(`Data.TablesAgree R`). The residue search starts at `H.sel`, outside `R`, and only ever
follows options of marked states, so it never marks a state of `R` and reads the same rows on
both tables; the E-layer search is seeded by marked states and follows options the same way.
The two linear passes compare rows of unmarked states trivially, so the differing rows do not
change their answer. -/

/-- A bit set by `foldl (· ||| 2 ^ ·)` was set before or is in the list. -/
theorem testBit_foldl_or (k : Nat) : ∀ (l : List Nat) (m : Nat),
    (l.foldl (fun m b => m ||| 2 ^ b) m).testBit k = true → m.testBit k = true ∨ k ∈ l
  | [], _, h => Or.inl h
  | b :: l, m, h => by
    rcases testBit_foldl_or k l _ h with h' | h'
    · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at h'
      rcases h' with h' | h'
      · exact Or.inl h'
      · have hk : b = k := by simpa using h'
        exact Or.inr (List.mem_cons.mpr (Or.inl hk.symm))
    · exact Or.inr (List.mem_cons_of_mem _ h')

/-- The worklist search reads the successors of visited bits only: two successor functions
that agree on a set `P` closed under them give the same search from a todo list in `P`. -/
theorem search_congr (next next' : Nat → List Nat) (P : Nat → Prop)
    (hagree : ∀ b, P b → next b = next' b) (hclosed : ∀ b, P b → ∀ c ∈ next b, P c) :
    ∀ (fuel : Nat) (todo : List Nat) (mask : Nat), (∀ b ∈ todo, P b) →
      search next fuel todo mask = search next' fuel todo mask
  | 0, _, _, _ => by simp only [search]
  | _ + 1, [], _, _ => by simp only [search]
  | fuel + 1, bit :: todo, mask, ht => by
    have hb : P bit := ht bit List.mem_cons_self
    simp only [search, hagree bit hb]
    exact search_congr next next' P hagree hclosed fuel _ _ fun b hb' =>
      (List.mem_append.mp hb').elim
        (fun h1 => hclosed bit hb b (by rw [hagree bit hb]; exact List.mem_of_mem_filter h1))
        (fun h2 => ht b (List.mem_cons_of_mem _ h2))

/-- Every bit the search sets lies in a set `P` closed under the successors, when the todo list
and the initial mask do. -/
theorem search_mem (next : Nat → List Nat) (P : Nat → Prop)
    (hclosed : ∀ b, P b → ∀ c ∈ next b, P c) :
    ∀ (fuel : Nat) (todo : List Nat) (mask : Nat), (∀ b ∈ todo, P b) →
      (∀ k, mask.testBit k = true → P k) →
      ∀ k, (search next fuel todo mask).testBit k = true → P k
  | 0, _, _, _, hm, k, h => hm k (by simpa only [search] using h)
  | _ + 1, [], _, _, hm, k, h => hm k (by simpa only [search] using h)
  | fuel + 1, bit :: todo, mask, ht, hm, k, h => by
    have hb : P bit := ht bit List.mem_cons_self
    simp only [search] at h
    refine search_mem next P hclosed fuel _ _ ?_ ?_ k h
    · intro b hb'
      exact (List.mem_append.mp hb').elim
        (fun h1 => hclosed bit hb b (List.mem_of_mem_filter h1))
        (fun h2 => ht b (List.mem_cons_of_mem _ h2))
    · intro j hj
      rcases testBit_foldl_or j _ _ hj with hj | hj
      · exact hm j hj
      · exact hclosed bit hb j (List.mem_of_mem_filter hj)

theorem targets_agree {R : List Nat} {D E : Data} (h : Data.TablesAgree R D E)
    (hD : Tile.Construction.Select.TraceTable.TreeOK D)
        (hE : Tile.Construction.Select.TraceTable.TreeOK E) (s : Nat)
    (hs : R.contains s = false) : targets D s = targets E s := by
  simp only [targets, Tile.Construction.Select.TraceTable.recAt_eq D hD,
      Tile.Construction.Select.TraceTable.recAt_eq E hE,
    h.opts s hs]

theorem targets_out {R : List Nat} {D E : Data} (h : Data.TablesAgree R D E)
    (hD : Tile.Construction.Select.TraceTable.TreeOK D) (s : Nat) (hs : R.contains s = false) :
    ∀ t ∈ targets D s, R.contains t = false := by
  intro t ht
  simp only [targets, Tile.Construction.Select.TraceTable.recAt_eq D hD, List.mem_append,
      List.mem_map] at ht
  rcases ht with ⟨o, ho, rfl⟩ | ⟨o, ho, rfl⟩
  · exact h.targets s hs false o ho
  · exact h.targets s hs true o ho

theorem residueNext_agree {R : List Nat} {D E : Data} (h : Data.TablesAgree R D E)
    (hD : Tile.Construction.Select.TraceTable.TreeOK D)
        (hE : Tile.Construction.Select.TraceTable.TreeOK E) (bit : Nat)
    (hb : R.contains (bit / 6) = false) : residueNext D bit = residueNext E bit := by
  unfold residueNext
  rw [targets_agree h hD hE _ hb]

theorem residueNext_out {R : List Nat} {D E : Data} (h : Data.TablesAgree R D E)
    (hD : Tile.Construction.Select.TraceTable.TreeOK D) (bit : Nat)
        (hb : R.contains (bit / 6) = false) :
    ∀ c ∈ residueNext D bit, R.contains (c / 6) = false := by
  intro c hc
  unfold residueNext at hc
  simp only [List.mem_map] at hc
  obtain ⟨t, ht, rfl⟩ := hc
  rw [show (6 * t + (bit % 6 + 1) % 6) / 6 = t by omega]
  exact targets_out h hD _ hb t ht

theorem layerNext_agree {R : List Nat} {D E : Data} (h : Data.TablesAgree R D E)
    (hD : Tile.Construction.Select.TraceTable.TreeOK D)
        (hE : Tile.Construction.Select.TraceTable.TreeOK E) (bit : Nat)
    (hb : R.contains (bit / 7) = false) : layerNext D bit = layerNext E bit := by
  unfold layerNext
  simp only [Tile.Construction.Select.TraceTable.recAt_eq D hD,
      Tile.Construction.Select.TraceTable.recAt_eq E hE,
    h.opts (bit / 7) hb]

theorem layerNext_out {R : List Nat} {D E : Data} (h : Data.TablesAgree R D E)
    (hD : Tile.Construction.Select.TraceTable.TreeOK D) (bit : Nat)
        (hb : R.contains (bit / 7) = false) :
    ∀ c ∈ layerNext D bit, R.contains (c / 7) = false := by
  intro c hc
  unfold layerNext at hc
  split at hc
  · simp only [Tile.Construction.Select.TraceTable.recAt_eq D hD, List.mem_map] at hc
    obtain ⟨o, ho, rfl⟩ := hc
    rw [show (7 * o.2 + (bit % 7 + 1)) / 7 = o.2 by omega]
    split at ho
    · exact h.targets _ hb true o ho
    · exact h.targets _ hb false o ho
  · simp at hc

theorem layerSeeds_out {R : List Nat} {residue : Nat}
    (hres : ∀ k, residue.testBit k = true → R.contains (k / 6) = false) :
    ∀ b ∈ layerSeeds residue, R.contains (b / 7) = false := by
  intro b hb
  unfold layerSeeds at hb
  simp only [List.mem_map, List.mem_filter, List.mem_range] at hb
  obtain ⟨s, ⟨-, hs⟩, rfl⟩ := hb
  rw [show 7 * s / 7 = s by omega]
  have := hres _ hs
  rwa [show (6 * s + 1) / 6 = s by omega] at this

theorem seed_three {R : List Nat} (h3 : R.contains 3 = false) :
    ∀ b ∈ [6 * 3], R.contains (b / 6) = false := by
  intro b hb
  rw [List.mem_singleton] at hb
  subst hb
  rw [show 6 * 3 / 6 = 3 by omega]
  exact h3

theorem residueMask_agree {R : List Nat} {D E : Data} (h : Data.TablesAgree R D E)
    (hD : Tile.Construction.Select.TraceTable.TreeOK D)
        (hE : Tile.Construction.Select.TraceTable.TreeOK E)
    (h3 : R.contains 3 = false) : residueMask D = residueMask E :=
  search_congr (residueNext D) (residueNext E) (fun bit => R.contains (bit / 6) = false)
    (fun bit hb => residueNext_agree h hD hE bit hb) (fun bit hb => residueNext_out h hD bit hb)
    40000 [6 * 3] (2 ^ (6 * 3)) (seed_three h3)

theorem residueMask_out {R : List Nat} {D E : Data} (h : Data.TablesAgree R D E)
    (hD : Tile.Construction.Select.TraceTable.TreeOK D) (h3 : R.contains 3 = false) :
    ∀ k, (residueMask D).testBit k = true → R.contains (k / 6) = false :=
  search_mem (residueNext D) (fun bit => R.contains (bit / 6) = false)
    (fun bit hb => residueNext_out h hD bit hb) 40000 [6 * 3] (2 ^ (6 * 3)) (seed_three h3)
    (fun k hk => by
      rw [Nat.testBit_two_pow] at hk
      have hk' : 6 * 3 = k := by simpa using hk
      subst hk'
      rw [show 6 * 3 / 6 = 3 by omega]
      exact h3)

theorem layerMask_agree {R : List Nat} {D E : Data} (h : Data.TablesAgree R D E)
    (hD : Tile.Construction.Select.TraceTable.TreeOK D)
        (hE : Tile.Construction.Select.TraceTable.TreeOK E) (residue : Nat)
    (hres : ∀ k, residue.testBit k = true → R.contains (k / 6) = false) :
    layerMask D residue = layerMask E residue :=
  search_congr (layerNext D) (layerNext E) (fun bit => R.contains (bit / 7) = false)
    (fun bit hb => layerNext_agree h hD hE bit hb) (fun bit hb => layerNext_out h hD bit hb)
    40000 (layerSeeds residue) _ (layerSeeds_out hres)

theorem layerMask_out {R : List Nat} {D E : Data} (h : Data.TablesAgree R D E)
    (hD : Tile.Construction.Select.TraceTable.TreeOK D) (residue : Nat)
    (hres : ∀ k, residue.testBit k = true → R.contains (k / 6) = false) :
    ∀ k, (layerMask D residue).testBit k = true → R.contains (k / 7) = false :=
  search_mem (layerNext D) (fun bit => R.contains (bit / 7) = false)
    (fun bit hb => layerNext_out h hD bit hb) 40000 (layerSeeds residue) _
    (layerSeeds_out hres)
    (fun k hk => by
      rcases testBit_foldl_or k _ _ hk with hk | hk
      · rw [Nat.zero_testBit] at hk
        cases hk
      · exact layerSeeds_out hres k hk)

/-- Two row lists that agree at every row of a state outside `R`, when every state of `R` is
unmarked at all six residues, pass `closed6From` together. -/
theorem closed6From_congr (mask : Nat) (R : List Nat) :
    ∀ (i : Nat) (rows rows' : List (List (Bool × Nat))), rows.length = rows'.length →
      (∀ j, R.contains ((i + j) / 2) = false → rows[j]? = rows'[j]?) →
      (∀ j, R.contains ((i + j) / 2) = true → ∀ k, k < 6 →
        mask.testBit (6 * ((i + j) / 2) + k) = false) →
      closed6From mask i rows = closed6From mask i rows'
  | _, [], [], _, _, _ => rfl
  | _, [], _ :: _, hl, _, _ => by simp at hl
  | _, _ :: _, [], hl, _, _ => by simp at hl
  | i, row :: rows, row' :: rows', hl, hrow, hun => by
    have ih := closed6From_congr mask R (i + 1) rows rows' (by simpa using hl)
      (fun j hj => by
        rw [show i + 1 + j = i + (j + 1) by omega] at hj
        simpa using hrow (j + 1) hj)
      (fun j hj k hk => by
        rw [show i + 1 + j = i + (j + 1) by omega] at hj ⊢
        exact hun (j + 1) hj k hk)
    simp only [closed6From, ih]
    cases hR : R.contains (i / 2)
    · have hr := hrow 0 (by simpa using hR)
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
      rw [hr]
    · have hu := hun 0 (by simpa using hR)
      simp only [Nat.add_zero] at hu
      have hall : ∀ r : List (Bool × Nat), (List.range 6).all (fun k =>
          !mask.testBit (6 * (i / 2) + k) ||
            r.all fun option => mask.testBit (6 * option.2 + (k + 1) % 6)) = true := by
        intro r
        rw [List.all_eq_true]
        intro k hk
        simp only [hu k (List.mem_range.mp hk), Bool.not_false, Bool.true_or]
      rw [hall row, hall row']

/-- The same for `closedEFrom`, with the seven layer bits of a state. -/
theorem closedEFrom_congr (mask : Nat) (R : List Nat) :
    ∀ (i : Nat) (rows rows' : List (List (Bool × Nat))), rows.length = rows'.length →
      (∀ j, R.contains ((i + j) / 2) = false → rows[j]? = rows'[j]?) →
      (∀ j, R.contains ((i + j) / 2) = true → ∀ k, k < 6 →
        mask.testBit (7 * ((i + j) / 2) + k) = false) →
      closedEFrom mask i rows = closedEFrom mask i rows'
  | _, [], [], _, _, _ => rfl
  | _, [], _ :: _, hl, _, _ => by simp at hl
  | _, _ :: _, [], hl, _, _ => by simp at hl
  | i, row :: rows, row' :: rows', hl, hrow, hun => by
    have ih := closedEFrom_congr mask R (i + 1) rows rows' (by simpa using hl)
      (fun j hj => by
        rw [show i + 1 + j = i + (j + 1) by omega] at hj
        simpa using hrow (j + 1) hj)
      (fun j hj k hk => by
        rw [show i + 1 + j = i + (j + 1) by omega] at hj ⊢
        exact hun (j + 1) hj k hk)
    simp only [closedEFrom, ih]
    cases hR : R.contains (i / 2)
    · have hr := hrow 0 (by simpa using hR)
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
      rw [hr]
    · have hu := hun 0 (by simpa using hR)
      simp only [Nat.add_zero] at hu
      have hall : ∀ r : List (Bool × Nat), (List.range 6).all (fun j =>
          !(InstalledCbp.endBits.getD j false == decide (i % 2 = 1)) ||
            !mask.testBit (7 * (i / 2) + j) ||
            r.all fun option => mask.testBit (7 * option.2 + (j + 1))) = true := by
        intro r
        rw [List.all_eq_true]
        intro j hj
        simp only [hu j (List.mem_range.mp hj), Bool.not_false, Bool.or_true, Bool.true_or]
      rw [hall row, hall row']

/-- A mask whose set bits all belong to states outside `R` is clear at every bit of a state of
`R` (bits `m * s + k`, `k < m`). -/
theorem unmarked_of_out {R : List Nat} {mask m : Nat}
    (hm : ∀ b, mask.testBit b = true → R.contains (b / m) = false) (hm0 : 0 < m) (s k : Nat)
    (hk : k < m) (hs : R.contains s = true) : mask.testBit (m * s + k) = false := by
  cases hb : mask.testBit (m * s + k)
  · rfl
  · have := hm _ hb
    rw [Nat.mul_add_div hm0, Nat.div_eq_of_lt hk, Nat.add_zero, hs] at this
    cases this

/-- **The residue check transfers along a table agreement**: for tables with the same number
of rows that agree outside `R`, both fitting their record trees, with `H.sel` outside `R`. -/
theorem absorbedCheck_transfer {R : List Nat} {D E : Data} (h : Data.TablesAgree R D E)
    (hD : Tile.Construction.Select.TraceTable.TreeOK D)
        (hE : Tile.Construction.Select.TraceTable.TreeOK E)
    (h3 : R.contains 3 = false) (hl : D.optTable.length = E.optTable.length) :
    absorbedCheck D = absorbedCheck E := by
  have hres := residueMask_out h hD h3
  have hlay := layerMask_out h hD (residueMask D) hres
  have hrows : ∀ j, R.contains ((0 + j) / 2) = false → D.optTable[j]? = E.optTable[j]? := by
    intro j hj
    rw [Nat.zero_add] at hj
    have ho := h.opts (j / 2) hj (decide (j % 2 = 1))
    unfold Data.opts at ho
    have hidx : 2 * (j / 2) + (decide (j % 2 = 1)).toNat = j := by
      by_cases hp : j % 2 = 1
      · simp only [decide_eq_true hp, Bool.toNat_true]
        omega
      · simp only [decide_eq_false hp, Bool.toNat_false]
        omega
    rw [hidx, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at ho
    by_cases hjl : j < D.optTable.length
    · have hjl' : j < E.optTable.length := hl ▸ hjl
      rw [List.getElem?_eq_getElem hjl, List.getElem?_eq_getElem hjl'] at ho ⊢
      simp only [Option.getD_some] at ho
      rw [ho]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have hres6 : ∀ j, R.contains ((0 + j) / 2) = true → ∀ k, k < 6 →
      (residueMask D).testBit (6 * ((0 + j) / 2) + k) = false :=
    fun j hj k hk => unmarked_of_out (m := 6) hres (by omega) ((0 + j) / 2) k hk hj
  have hlay7 : ∀ j, R.contains ((0 + j) / 2) = true → ∀ k, k < 6 →
      (layerMask D (residueMask D)).testBit (7 * ((0 + j) / 2) + k) = false :=
    fun j hj k hk => unmarked_of_out (m := 7) hlay (by omega) ((0 + j) / 2) k (by omega) hj
  simp only [absorbedCheck]
  rw [← residueMask_agree h hD hE h3, ← layerMask_agree h hD hE (residueMask D) hres,
    closed6From_congr (residueMask D) R 0 D.optTable E.optTable hl hrows hres6,
    closedEFrom_congr (layerMask D (residueMask D)) R 0 D.optTable E.optTable hl hrows hlay7]

/-- The side tables reset six rows of `BF.optTable` (`BFSide.optTable`): same number of rows. -/
theorem side_optTable_length (side : Fin 4) :
    (cbpData 0 false).optTable.length = (cbpData side false).optTable.length := by
  fin_cases side
  · rfl
  · exact (BFSide.optTable_length BF.optTable 1).symm
  · exact (BFSide.optTable_length BF.optTable 2).symm
  · exact (BFSide.optTable_length BF.optTable 3).symm

/-- The side tables agree with `BF` outside their difference sets, which `H.sel` (state `3`)
avoids: their residue checks are the `BF` check. -/
theorem absorbed_1e : absorbedCheck (cbpData 1 false) = true :=
  (absorbedCheck_transfer
    (show Data.TablesAgree BF1e.diffStates (cbpData 0 false) (cbpData 1 false) from
      BF1e.tables_agree)
    (Tile.Construction.Passes.Cbp.Residue.even_treeOK 0)
        (Tile.Construction.Passes.Cbp.Residue.even_treeOK 1) (by decide)
    (side_optTable_length 1)).symm.trans absorbed_0e
theorem absorbed_1o : absorbedCheck (cbpData 1 true) = true :=
  (absorbedCheck_tables (odd_keyTable 1) (odd_optTable 1)).trans absorbed_1e
theorem absorbed_2e : absorbedCheck (cbpData 2 false) = true :=
  (absorbedCheck_transfer
    (show Data.TablesAgree BF2e.diffStates (cbpData 0 false) (cbpData 2 false) from
      BF2e.tables_agree)
    (Tile.Construction.Passes.Cbp.Residue.even_treeOK 0)
        (Tile.Construction.Passes.Cbp.Residue.even_treeOK 2) (by decide)
    (side_optTable_length 2)).symm.trans absorbed_0e
theorem absorbed_2o : absorbedCheck (cbpData 2 true) = true :=
  (absorbedCheck_tables (odd_keyTable 2) (odd_optTable 2)).trans absorbed_2e
theorem absorbed_3e : absorbedCheck (cbpData 3 false) = true :=
  (absorbedCheck_transfer
    (show Data.TablesAgree BF3e.diffStates (cbpData 0 false) (cbpData 3 false) from
      BF3e.tables_agree)
    (Tile.Construction.Passes.Cbp.Residue.even_treeOK 0)
        (Tile.Construction.Passes.Cbp.Residue.even_treeOK 3) (by decide)
    (side_optTable_length 3)).symm.trans absorbed_0e
theorem absorbed_3o : absorbedCheck (cbpData 3 true) = true :=
  (absorbedCheck_tables (odd_keyTable 3) (odd_optTable 3)).trans absorbed_3e

theorem absorbed (side : Fin 4) (odd : Bool) : absorbedCheck (cbpData side odd) = true :=
  by fin_cases side <;> cases odd
     exacts [absorbed_0e, absorbed_0o, absorbed_1e, absorbed_1o, absorbed_2e, absorbed_2o,
         absorbed_3e, absorbed_3o]

/-- **F2**: every E post of the residue-one set of H.sel is a named E state. -/
theorem residuePostAbsorbed : ResiduePostAbsorbed := by
  intro side odd finish ⟨state,outputE,⟨input,output,before,residue⟩,ending⟩
  have check := absorbed side odd
  unfold absorbedCheck at check
  simp only [Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨⟨⟨⟨⟨closed,seed⟩,bound⟩,closedE⟩,boundE⟩,post⟩ := check
  have marked := path_marked6 _ closed before 0 (by decide)
    (by simpa [InstalledCbp.Header.index] using seed)
  rw [Nat.zero_add,residue] at marked
  have hstate : state < 2904 := by
    by_contra hge
    have hlt : residueMask (cbpData side odd) < 2 ^ (6 * state + 1) :=
      Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow hlt] at marked
    cases marked
  have hrow := List.all_eq_true.mp post state (List.mem_range.mpr hstate)
  simp only [Bool.and_eq_true,marked,Bool.not_true,Bool.false_or] at hrow
  have hlayer := path_layer _ closedE ending 0 (by simp) (by simpa using hrow.1)
  have hsix : (0 + InstalledCbp.endBits.length) = 6 := rfl
  rw [hsix] at hlayer
  have hfinish : finish < 2904 := by
    by_contra hge
    have hlt : layerMask (cbpData side odd) (residueMask (cbpData side odd)) <
        2 ^ (7 * finish + 6) :=
      Nat.lt_of_lt_of_le boundE (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow hlt] at hlayer
    cases hlayer
  have hend := List.all_eq_true.mp post finish (List.mem_range.mpr hfinish)
  simp only [Bool.and_eq_true,hlayer,Bool.not_true,Bool.false_or,Bool.or_eq_true,
    beq_iff_eq] at hend
  apply (Tile.Construction.Passes.Cbp.Residue.eState_iff
      Tile.Construction.Passes.Cbp.Keys.liveKeyTables finish).mpr
  rcases hend.2 with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
end Tile.Construction.Passes.Cbp.ClosureCheck

#print axioms Tile.Construction.Passes.Cbp.ClosureCheck.closedFrom_sound
#print axioms Tile.Construction.Passes.Cbp.ClosureCheck.closed6From_sound
#print axioms Tile.Construction.Passes.Cbp.ClosureCheck.takeFree_al
#print axioms Tile.Construction.Passes.Cbp.ClosureCheck.takeFree_out
#print axioms Tile.Construction.Passes.Cbp.ClosureCheck.takeFree_pa
#print axioms Tile.Construction.Passes.Cbp.ClosureCheck.absorbedCheck_transfer
#print axioms Tile.Construction.Passes.Cbp.ClosureCheck.absorbed_1e
#print axioms Tile.Construction.Passes.Cbp.ClosureCheck.absorbed
#print axioms Tile.Construction.Passes.Cbp.ClosureCheck.nonSelectTakeFree
#print axioms Tile.Construction.Passes.Cbp.ClosureCheck.residuePostAbsorbed
#check @Tile.Construction.Passes.Cbp.ClosureCheck.nonSelectTakeFree
#check @Tile.Construction.Passes.Cbp.ClosureCheck.residuePostAbsorbed
