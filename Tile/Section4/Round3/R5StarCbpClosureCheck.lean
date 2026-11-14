/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5StarCbpInstalledClosure
public import Tile.Section4.Round3.R5StarCbpKeys
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Tile.Section4.Round3.PassDriverRaceGenerated
import all Tile.Section4.Round3.PassDriverReturnGenerated
import all Tile.Section4.Round3.PassDriverTDNKGenerated
import all Tile.Section4.Round3.PassDriverTDNPieceGenerated
import all Tile.Section4.Round3.Q6serGenEven.Templates
import all Tile.Section4.Round3.SeedColumnsTdnGenerated
import all Tile.Section4.U4.FamilyOriginEProbeData
import all Tile.Section4.U4.FupSpellingData
import all Tile.Section4.U4.Q6EvenLabelData

@[expose] public section


/-! The two whole-graph C5/C6 closure statements on the installed CBP arrays.

A candidate state set is a bit mask produced by a worklist search over the
balanced view of the option arrays. The search is only a generator: soundness
never inspects it. Each mask is accepted by one linear pass over the
literal option array, which checks that it is closed under every option of
every marked state (`closedFrom`, C5), of every marked state/residue pair
(`closed6From`, C6), or of every marked state at each of the six E layers
(`closedEFrom`, C6). Induction over installed paths then puts every path
endpoint in the mask. No state list, raw machine or quotient is used. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarCbpClosureCheck
open Tile.Section4.U4
open Tile.Section4.Round3.PassDriverSelect
open R5StarOutgoingSource (cbpData)
open R5StarStaticContracts
open R5StarCbpInstalledClosure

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
  | cons edge tail ih => exact fun marked => ih (edge_marked (cbpData side odd) mask check edge marked)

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
  | nil => intro k hk marked; simpa only [List.length_nil,Nat.add_zero,Nat.mod_eq_of_lt hk] using marked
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
  let record := SelectTraceTable.recAt (SelectTraceTable.recTree D) state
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

def residueMask (D : Data) : Nat :=
  search (fun bit => (targets D (bit / 6)).map fun t => 6 * t + (bit % 6 + 1) % 6)
    40000 [6 * 3] (2 ^ (6 * 3))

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
     exacts [takeFree_al_0e, takeFree_al_0o, takeFree_al_1e, takeFree_al_1o, takeFree_al_2e, takeFree_al_2o, takeFree_al_3e, takeFree_al_3o]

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
     exacts [takeFree_out_0e, takeFree_out_0o, takeFree_out_1e, takeFree_out_1o, takeFree_out_2e, takeFree_out_2o, takeFree_out_3e, takeFree_out_3o]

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
     exacts [takeFree_pa_0e, takeFree_pa_0o, takeFree_pa_1e, takeFree_pa_1o, takeFree_pa_2e, takeFree_pa_2o, takeFree_pa_3e, takeFree_pa_3o]

/-- A named TAKE edge starts at one of the four fixed source indices. -/
theorem named_source {state next : Nat} {read written : Bool}
    (named : SelectPrefixEffect.namedTakeB state read written next = true) :
    state = 4 ∨ state = 5 ∨ state = 745 ∨ state = 1513 := by
  unfold SelectPrefixEffect.namedTakeB at named
  cases hs : FamilySelectSpelling.stationStateNames[state]? with
  | none => simp [hs] at named
  | some a =>
    cases ht : FamilySelectSpelling.stationStateNames[next]? with
    | none => simp [hs,ht] at named
    | some z =>
      simp only [hs,ht,Bool.and_eq_true] at named
      have hsem := (SelectPrefixEffect.semTakeB_spec a z).mp named.2
      have hname : InstalledCbp.name state = some a := hs
      rcases hsem with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
      · exact Or.inl (R5StarCbpResidue.name_index_injective hname R5StarCbpHeaders.name_q0)
      · exact Or.inr (Or.inl (R5StarCbpResidue.name_index_injective hname R5StarCbpHeaders.name_q1))
      · exact Or.inr (Or.inr (Or.inl
          (R5StarCbpResidue.name_index_injective hname R5StarCbpHeaders.name_q1666)))
      · exact Or.inr (Or.inr (Or.inr
          (R5StarCbpResidue.name_index_injective hname R5StarCbpHeaders.name_q2357)))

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

/-- The E-layer search seeded by the residue-one states. -/
def layerMask (D : Data) (residue : Nat) : Nat :=
  let seeds := ((List.range 2904).filter fun s => residue.testBit (6 * s + 1)).map (7 * ·)
  search (fun bit => if bit % 7 < 6 then
      let record := SelectTraceTable.recAt (SelectTraceTable.recTree D) (bit / 7)
      ((if InstalledCbp.endBits.getD (bit % 7) false then record.2.2 else record.2.1).map
        fun option => 7 * option.2 + (bit % 7 + 1))
    else []) 40000 seeds (seeds.foldl (fun m b => m ||| 2 ^ b) 0)

def absorbedCheck (D : Data) : Bool :=
  let residue := residueMask D
  let layer := layerMask D residue
  closed6From residue 0 D.optTable && residue.testBit (6 * 3) &&
    decide (residue < 2 ^ (6 * 2904)) && closedEFrom layer 0 D.optTable &&
    decide (layer < 2 ^ (7 * 2904)) &&
    (List.range 2904).all fun state =>
      (!residue.testBit (6 * state + 1) || layer.testBit (7 * state)) &&
        (!layer.testBit (7 * state + 6) || (state == 2370 || state == 2563 || state == 2852))

theorem absorbed_0e : absorbedCheck (cbpData 0 false) = true := by decide +kernel
theorem absorbed_0o : absorbedCheck (cbpData 0 true) = true := by decide +kernel
theorem absorbed_1e : absorbedCheck (cbpData 1 false) = true := by decide +kernel
theorem absorbed_1o : absorbedCheck (cbpData 1 true) = true := by decide +kernel
theorem absorbed_2e : absorbedCheck (cbpData 2 false) = true := by decide +kernel
theorem absorbed_2o : absorbedCheck (cbpData 2 true) = true := by decide +kernel
theorem absorbed_3e : absorbedCheck (cbpData 3 false) = true := by decide +kernel
theorem absorbed_3o : absorbedCheck (cbpData 3 true) = true := by decide +kernel

theorem absorbed (side : Fin 4) (odd : Bool) : absorbedCheck (cbpData side odd) = true :=
  by fin_cases side <;> cases odd
     exacts [absorbed_0e, absorbed_0o, absorbed_1e, absorbed_1o, absorbed_2e, absorbed_2o, absorbed_3e, absorbed_3o]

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
  apply (R5StarCbpResidue.eState_iff R5StarCbpKeys.liveKeyTables finish).mpr
  rcases hend.2 with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
end Tile.Section4.Round3.R5StarCbpClosureCheck

#print axioms Tile.Section4.Round3.R5StarCbpClosureCheck.closedFrom_sound
#print axioms Tile.Section4.Round3.R5StarCbpClosureCheck.closed6From_sound
#print axioms Tile.Section4.Round3.R5StarCbpClosureCheck.takeFree_al
#print axioms Tile.Section4.Round3.R5StarCbpClosureCheck.takeFree_out
#print axioms Tile.Section4.Round3.R5StarCbpClosureCheck.takeFree_pa
#print axioms Tile.Section4.Round3.R5StarCbpClosureCheck.absorbed
#print axioms Tile.Section4.Round3.R5StarCbpClosureCheck.nonSelectTakeFree
#print axioms Tile.Section4.Round3.R5StarCbpClosureCheck.residuePostAbsorbed
#check @Tile.Section4.Round3.R5StarCbpClosureCheck.nonSelectTakeFree
#check @Tile.Section4.Round3.R5StarCbpClosureCheck.residuePostAbsorbed
