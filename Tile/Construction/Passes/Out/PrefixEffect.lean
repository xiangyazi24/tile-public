/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.OutTable
public import Tile.Construction.Select.PrefixEffect

@[expose] public section


/-! # Installed OUT option paths are the deterministic OUT scan (transport W2, checker half)

`docs/r5-transport-proof.md` §1.2 (W2, OutPathSemantic) asks for a linear installed
prefix-effect checker for the OUT tables, in the style of `Tile.Construction.Select.PrefixEffect`,
connecting an arbitrary installed option path `Tile.Construction.Select.PrefixEffect.OutputPath D 1
…` (the field of `Tile.Construction.Passes.Out.OutgoingSource.CbpColumn`) to the deterministic table
scan `Data.tableScan` read by `Tile.Construction.Select.OutTable.BFOutTable.out_table`.

**Statement change against the paper (reported).** The paper proposed the six-field shape of
`Tile.Construction.Select.PrefixEffect.PrefixEffectFact` (frontier explanation of every option per
symbol prefix). For OUT that shape is not needed: on every installed table the *active closure* of
the OUT header (states reachable from `H.out` through states with key `≥ 4`, 1483 states per table)
is deterministic, every active state in it having exactly one option on each read bit. So the
fact proved here is stronger and simpler:
* `OutPrefixEffectFact.path_scan` — every installed option path from `H.out` is the
  deterministic scan (`tableScan` with all acts `false`), state and written bits;
* `OutPrefixEffectFact.row_det` — at an active endpoint every installed row is the deterministic
  row;
* `OutPrefixEffectFact.word_active` — along every framed carried word without `S*` the
  deterministic scan stays active before each bit (read off the certified OUT code table by a
  per-code, per-symbol check);
* `OutPrefixEffectFact.path_of_active` — conversely the deterministic scan is an installed path
  wherever it stays active.

The checker `outCheck` is one linear pass over the literal option and key arrays (the
determinism of the marked active states, `detCheck`) plus a per-code activity scan through the
balanced record tree (`activeScanB`, `activeEndB`). The marked set is produced by a worklist
search that soundness never inspects. No whole-table decision over states, stocks or words. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Out.PrefixEffect

open Tile.Construction.Select.Select
open Tile.Construction.Passes.Out.CarriedWord
open Tile.Construction.Select.PrefixEffect (OutputPath)
open Tile.Construction.Select.TraceTable (Rec recTree recAt keyT optsT TreeOK keyT_eq optsT_eq)

/-! ## 1. Two data with the same machine -/

/-- The machine of a data: states, keys and options (not the station shapes). -/
structure SameMachine (D D' : Data) : Prop where
  n_eq : D.n = D'.n
  key_eq : D.keyTable = D'.keyTable
  opt_eq : D.optTable = D'.optTable

end Tile.Construction.Passes.Out.PrefixEffect
namespace Tile.Construction.Passes.Out.PrefixEffect.SameMachine
open Tile.Construction.Select.Select
open Tile.Construction.Passes.Out.CarriedWord
open Tile.Construction.Select.PrefixEffect (OutputPath)
open Tile.Construction.Select.TraceTable (Rec recTree recAt keyT optsT TreeOK keyT_eq optsT_eq)

variable {D D' : Data}

theorem opts_eq (h : SameMachine D D') (s : Nat) (b : Bool) : D.opts s b = D'.opts s b := by
  unfold Data.opts; rw [h.opt_eq]

theorem keyOf_eq (h : SameMachine D D') (s : Nat) : D.keyOf s = D'.keyOf s := by
  unfold Data.keyOf; rw [h.key_eq]

theorem rows_eq (h : SameMachine D D') : D.rows = D'.rows := by
  unfold Data.rows Data.opts; rw [h.n_eq, h.opt_eq]

theorem pick_eq (h : SameMachine D D') (s : Nat) (b a : Bool) : D.pick s b a = D'.pick s b a := by
  unfold Data.pick; rw [h.opts_eq]

theorem symm (h : SameMachine D D') : SameMachine D' D :=
    ⟨h.n_eq.symm, h.key_eq.symm, h.opt_eq.symm⟩

/-- Installed option paths depend only on the machine. -/
theorem outputPath (h : SameMachine D D') {s t : Nat} {input out : List Bool}
    (p : OutputPath D s input out t) : OutputPath D' s input out t := by
  induction p with
  | nil s => exact .nil s
  | cons s b bs out t r hr hs hb hk _ ih =>
    exact .cons s b bs out t r (h.rows_eq ▸ hr) hs hb (h.keyOf_eq s ▸ hk) ih

end Tile.Construction.Passes.Out.PrefixEffect.SameMachine
namespace Tile.Construction.Passes.Out.PrefixEffect
open Tile.Construction.Select.Select
open Tile.Construction.Passes.Out.CarriedWord
open Tile.Construction.Select.PrefixEffect (OutputPath)
open Tile.Construction.Select.TraceTable (Rec recTree recAt keyT optsT TreeOK keyT_eq optsT_eq)

/-! ## 2. Determinism of the marked active states -/

/-- A row with exactly one option, targeting a marked state. -/
def detRow (mask : Nat) : List (Bool × Nat) → Bool
  | [o] => mask.testBit o.2
  | _ => false

theorem detRow_spec {mask : Nat} {row : List (Bool × Nat)} (h : detRow mask row = true) :
    ∃ o, row = [o] ∧ mask.testBit o.2 = true := by
  rcases row with _ | ⟨o, _ | ⟨o', rest⟩⟩
  · simp [detRow] at h
  · exact ⟨o, rfl, h⟩
  · simp [detRow] at h

/-- One linear pass over the key array and the option array (two rows per state): every
marked state of key `≥ 4` is a state of the machine with one option per read bit, each
targeting a marked state. -/
def detFrom (mask n : Nat) : Nat → List Nat → List (List (Bool × Nat)) → Bool
  | _, [], _ => true
  | s, k :: ks, rows =>
      (!mask.testBit s || decide (k < 4) ||
        (decide (s < n) && detRow mask (rows.getD 0 []) && detRow mask (rows.getD 1 []))) &&
      detFrom mask n (s + 1) ks (rows.drop 2)

theorem detFrom_sound (mask n : Nat) :
    ∀ (ks : List Nat) (rows : List (List (Bool × Nat))) (i : Nat),
      detFrom mask n i ks rows = true → ∀ j, mask.testBit (i + j) = true → 4 ≤ ks.getD j 0 →
        i + j < n ∧ ∀ b : Bool, ∃ o, rows.getD (2 * j + b.toNat) [] = [o] ∧
          mask.testBit o.2 = true
  | [], _, _, _, j, _, hk => by simp at hk
  | k :: ks, rows, i, h, j, hm, hk => by
    simp only [detFrom, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at h
    obtain ⟨h0, hrest⟩ := h
    cases j with
    | zero =>
      simp only [Nat.add_zero] at hm
      simp only [List.getD_cons_zero] at hk
      rcases h0 with (hn | hn) | ⟨⟨hi, hr0⟩, hr1⟩
      · rw [hm] at hn; cases hn
      · omega
      · refine ⟨by omega, fun b => ?_⟩
        cases b
        · simpa using detRow_spec hr0
        · simpa using detRow_spec hr1
    | succ j =>
      simp only [List.getD_cons_succ] at hk
      obtain ⟨hlt, hb⟩ := detFrom_sound mask n ks (rows.drop 2) (i + 1) hrest j
        (by rw [show i + 1 + j = i + (j + 1) by omega]; exact hm) hk
      refine ⟨by omega, fun b => ?_⟩
      obtain ⟨o, ho, hmo⟩ := hb b
      refine ⟨o, ?_, hmo⟩
      rw [Tile.Construction.Select.ReachTable.getD_drop_two] at ho
      rw [show 2 * (j + 1) + b.toNat = 2 * j + b.toNat + 2 by omega]
      exact ho

/-- The determinism check of a data on a marked set. -/
def detCheck (D : Data) (mask : Nat) : Bool := detFrom mask D.n 0 D.keyTable D.optTable

theorem det_sound {D : Data} {mask : Nat} (h : detCheck D mask = true) {s : Nat}
    (hm : mask.testBit s = true) (hk : 4 ≤ D.keyOf s) :
    s < D.n ∧ ∀ b : Bool, ∃ o, D.opts s b = [o] ∧ mask.testBit o.2 = true := by
  have hk' : 4 ≤ D.keyTable.getD s 0 := hk
  obtain ⟨hn, hb⟩ := detFrom_sound mask D.n D.keyTable D.optTable 0 h s
    (by simpa using hm) hk'
  exact ⟨by simpa using hn, fun b => by simpa [Data.opts] using hb b⟩

theorem pick_false (D : Data) (s : Nat) (b : Bool) :
    D.pick s b false = (D.opts s b).getD 0 (false, 0) := by
  simp [Data.pick]

theorem pick_of_single {D : Data} {s : Nat} {b : Bool} {o : Bool × Nat}
    (h : D.opts s b = [o]) : D.pick s b false = o := by
  rw [pick_false, h]; rfl

/-! ## 3. Installed paths from a marked state are the deterministic scan -/

/-- The driver word of a bit list: every act `false`. -/
def lift (l : List Bool) : List (Bool × Bool) := l.map fun b => (b, false)

@[simp] theorem lift_nil : lift [] = [] := rfl
@[simp] theorem lift_cons (b : Bool) (l : List Bool) : lift (b :: l) = (b, false) :: lift l := rfl
theorem lift_append (l₁ l₂ : List Bool) : lift (l₁ ++ l₂) = lift l₁ ++ lift l₂ := by
  simp [lift]

theorem bitsF_eq_lift : ∀ w : List Sym, bitsF w = lift (w.flatMap encF)
  | [] => rfl
  | s :: w => by
    rw [bitsF_cons, List.flatMap_cons, lift_append, bitsF_eq_lift w]
    rfl

theorem path_scan {D : Data} {mask : Nat} (h : detCheck D mask = true) {s t : Nat}
    {input out : List Bool} (p : OutputPath D s input out t) :
    mask.testBit s = true → D.tableScan s (lift input) = (t, out) ∧ mask.testBit t = true := by
  induction p with
  | nil s => exact fun hm => ⟨rfl, hm⟩
  | cons s b bs out t r hr hs hb hk _ ih =>
    intro hm
    obtain ⟨-, hdet⟩ := det_sound h hm hk
    obtain ⟨o, ho, hmo⟩ := hdet b
    have hro : (r.bp, r.t) = o := by
      have hmem := ((D.mem_rows r).mp hr).2
      rw [hs, hb, ho] at hmem
      simpa using hmem
    have hmt : mask.testBit r.t = true := by rw [← hro] at hmo; exact hmo
    obtain ⟨hscan, hmT⟩ := ih hmt
    refine ⟨?_, hmT⟩
    simp only [lift_cons, Data.tableScan, pick_of_single ho, ← hro, hscan]

theorem row_det {D : Data} {mask : Nat} (h : detCheck D mask = true) {s : Nat}
    (hm : mask.testBit s = true) (hk : 4 ≤ D.keyOf s) {r : Row} (hr : r ∈ D.rows)
    (hs : r.s = s) : (r.bp, r.t) = D.pick s r.b false := by
  obtain ⟨-, hdet⟩ := det_sound h hm hk
  obtain ⟨o, ho, -⟩ := hdet r.b
  have hmem := ((D.mem_rows r).mp hr).2
  rw [hs, ho] at hmem
  rw [pick_of_single ho]
  simpa using hmem

/-- The deterministic scan is active (key `≥ 4`) before each bit. -/
def ActiveRun (D : Data) : Nat → List Bool → Prop
  | _, [] => True
  | s, b :: bs => 4 ≤ D.keyOf s ∧ ActiveRun D (D.pick s b false).2 bs

theorem activeRun_append (D : Data) :
    ∀ (l₁ l₂ : List Bool) (s : Nat), ActiveRun D s (l₁ ++ l₂) ↔
      ActiveRun D s l₁ ∧ ActiveRun D (D.tableScan s (lift l₁)).1 l₂
  | [], l₂, s => by simp [ActiveRun, Data.tableScan]
  | b :: l₁, l₂, s => by
    simp only [List.cons_append, ActiveRun, lift_cons, Data.tableScan,
      activeRun_append D l₁ l₂, and_assoc]

theorem path_of_active {D : Data} {mask : Nat} (h : detCheck D mask = true) :
    ∀ (input : List Bool) (s : Nat), mask.testBit s = true → ActiveRun D s input →
      OutputPath D s input (D.tableScan s (lift input)).2 (D.tableScan s (lift input)).1
  | [], s, _, _ => .nil s
  | b :: bs, s, hm, ⟨hk, hrest⟩ => by
    obtain ⟨hn, hdet⟩ := det_sound h hm hk
    obtain ⟨o, ho, hmo⟩ := hdet b
    have hp := pick_of_single ho
    rw [hp] at hrest
    have hr : (⟨s, b, o.1, o.2⟩ : Row) ∈ D.rows :=
      (D.mem_rows _).mpr ⟨hn, by rw [ho]; exact List.mem_singleton_self _⟩
    have tail := path_of_active h bs o.2 hmo hrest
    simp only [lift_cons, Data.tableScan, hp]
    exact .cons s b bs _ _ ⟨s, b, o.1, o.2⟩ hr rfl rfl hk tail

/-! ## 4. Activity through the record tree -/

/-- The deterministic scan through the balanced record view, checking key `≥ 4` before
each bit. -/
def actRunT (t : Tile.Checker.IndexTree.T Rec) : Nat → List Bool → Bool
  | _, [] => true
  | s, b :: bs => decide (4 ≤ keyT t s) && actRunT t ((optsT t s b).getD 0 (false, 0)).2 bs

theorem actRunT_sound (D : Data) (hT : TreeOK D) :
    ∀ (l : List Bool) (s : Nat), actRunT (recTree D) s l = true → ActiveRun D s l
  | [], _, _ => trivial
  | b :: bs, s, h => by
    simp only [actRunT, Bool.and_eq_true, decide_eq_true_eq, keyT_eq D hT, optsT_eq D hT] at h
    refine ⟨h.1, ?_⟩
    rw [pick_false]
    exact actRunT_sound D hT bs _ h.2

/-! ## 5. Activity along a scanned word -/

section Generic

variable {σ : Type} [DecidableEq σ] (step : σ → Sym → Sym × σ) (adm : σ → Sym → Bool)
  (alpha : List Sym)

/-- From every code, every admissible symbol of the alphabet keeps the scan active. -/
def activeScanB (t : Tile.Checker.IndexTree.T Rec) (ct : List (σ × ℕ)) : Bool :=
  ct.all fun x => alpha.all fun s => !adm x.1 s || actRunT t x.2 (encF s)

/-- From every final code, the end symbol `E` keeps the scan active before each of its bits. -/
def activeEndB (fin : σ → Bool) (t : Tile.Checker.IndexTree.T Rec) (ct : List (σ × ℕ)) : Bool :=
  ct.all fun x => !fin x.1 || actRunT t x.2 (encF Sym.E)

theorem active_scan (D : Data) (hT : TreeOK D) {ct : List (σ × ℕ)}
    (h1 : D.scanCheckB step adm alpha ct = true)
    (h2 : activeScanB adm alpha (recTree D) ct = true) :
    ∀ (w : List Sym) (q : σ) (c : ℕ), (∀ s ∈ w, s ∈ alpha) → AdmRun step adm q w →
      lookupCode ct q = some c → ActiveRun D c (w.flatMap encF) := by
  intro w
  induction w with
  | nil => intro _ _ _ _ _; trivial
  | cons s w ih =>
    intro q c hw hadm hc
    have hs : s ∈ alpha := hw s (List.mem_cons_self ..)
    obtain ⟨c1, hc1, hsc⟩ := D.scanCheck_sound step adm alpha h1 hc hs hadm.1
    have hx := List.all_eq_true.mp (List.all_eq_true.mp h2 _ (mem_of_lookupCode hc)) s hs
    simp only [hadm.1, Bool.not_true, Bool.false_or] at hx
    have hhead := actRunT_sound D hT _ _ hx
    have hlast : (D.tableScan c (lift (encF s))).1 = c1 := by
      have : lift (encF s) = symBitsF s := rfl
      rw [this, hsc]
    rw [List.flatMap_cons, activeRun_append, hlast]
    exact ⟨hhead, ih (step q s).2 c1 (fun x hx => hw x (List.mem_cons_of_mem _ hx)) hadm.2 hc1⟩

end Generic

/-! ## 6. The OUT check and its fact -/

/-- Successors of an active state through the balanced view (generator only). -/
def activeTargets (t : Tile.Checker.IndexTree.T Rec) (s : Nat) : List Nat :=
  if 4 ≤ keyT t s then (recAt t s).2.1.map Prod.snd ++ (recAt t s).2.2.map Prod.snd else []

/-- Worklist search from a seed (generator only; soundness never inspects it). -/
def search (next : Nat → List Nat) : Nat → List Nat → Nat → Nat
  | 0, _, mask => mask
  | _, [], mask => mask
  | fuel + 1, bit :: todo, mask =>
      let fresh := (next bit).filter fun b => !mask.testBit b
      search next fuel (fresh ++ todo) (fresh.foldl (fun m b => m ||| 2 ^ b) mask)

/-- The active closure of a start state, as a bit mask (generator only). -/
def activeMask (t : Tile.Checker.IndexTree.T Rec) (start : Nat) : Nat :=
  search (activeTargets t) 20000 [start] (2 ^ start)

/-- The final phase test of an OUT product state. -/
def finPh (g : Ph × (ℕ × OState)) : Bool := decide (g.1 = phFin)

/-- **The OUT check of a certified table** (`t` is the record tree of its data): the active
closure of the start is deterministic, the start is active, and every OUT code keeps the scan
active on each admissible symbol and, at the final phase, on `E`. -/
def outCheck (t : Tile.Checker.IndexTree.T Rec) (B : BFOutTable) : Bool :=
  let mask := activeMask t B.outStart
  detCheck B.base.data mask && mask.testBit B.outStart && decide (4 ≤ keyT t B.outStart) &&
    activeScanB (admG outAdm) outAlphabet t (outCodeOf B.outCode) &&
    activeEndB finPh t (outCodeOf B.outCode)

/-- **OutPathSemantic, table half.** Installed OUT option paths from `H.out` are the
deterministic scan; their active endpoints have only the deterministic row; the deterministic
scan is active along every framed carried word without `S*`; and it is installed wherever it
is active. -/
structure OutPrefixEffectFact (B : BFOutTable) : Prop where
  path_scan : ∀ (input out : List Bool) (t : Nat), OutputPath B.base.data B.outStart input out t →
    B.base.data.tableScan B.outStart (lift input) = (t, out)
  row_det : ∀ (input out : List Bool) (t : Nat), OutputPath B.base.data B.outStart input out t →
    4 ≤ B.base.data.keyOf t → ∀ r ∈ B.base.data.rows, r.s = t →
      (r.bp, r.t) = B.base.data.pick t r.b false
  word_active : ∀ (c : Content), Framed c → ∀ (mk : Marks), mk.sstar = none →
    ActiveRun B.base.data B.outStart (true :: (render c mk).flatMap encF)
  path_of_active : ∀ input : List Bool, ActiveRun B.base.data B.outStart input →
    OutputPath B.base.data B.outStart input
      (B.base.data.tableScan B.outStart (lift input)).2
      (B.base.data.tableScan B.outStart (lift input)).1

theorem outPrefixEffect_sound (B : BFOutTable) (hT : TreeOK B.base.data)
    (h : outCheck (recTree B.base.data) B = true) : OutPrefixEffectFact B := by
  unfold outCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hdet, hseed⟩, hkey⟩, hact⟩, hend⟩ := h
  rw [keyT_eq _ hT] at hkey
  set D := B.base.data with hD
  refine ⟨fun input out t p => (path_scan hdet p hseed).1, ?_, ?_, ?_⟩
  · intro input out t p hk r hr hs
    exact row_det hdet (path_scan hdet p hseed).2 hk hr hs
  · intro c hc mk hs
    have hh := B.out_header
    unfold Data.headerScanCheckB at hh
    simp only [Bool.and_eq_true, beq_iff_eq] at hh
    obtain ⟨-, hc0⟩ := hh
    obtain ⟨hph, hfin⟩ := render_phRun c hc mk hs
    have halpha := rowF_out c mk hs
    have hadm := admRun_gstep (outStepN B.side) outAdm (rowF c mk) ph0 oq0N hph
      (admRun_rowF_out B.side c mk)
    have hbody := active_scan (gstep (outStepN B.side)) (admG outAdm) outAlphabet D hT
      B.out_scan hact (rowF c mk) (ph0, oq0N) _ halpha hadm hc0
    obtain ⟨cf, hcf, hscan⟩ := D.table_scan (gstep (outStepN B.side)) (admG outAdm) outAlphabet
      B.out_scan (rowF c mk) (ph0, oq0N) _ halpha hadm hc0
    rw [scan_gstep, hfin] at hcf
    have hx := List.all_eq_true.mp hend _ (mem_of_lookupCode hcf)
    simp only [finPh, decide_true, Bool.not_true, Bool.false_or] at hx
    have hE := actRunT_sound D hT _ _ hx
    refine ⟨hkey, ?_⟩
    rw [render_eq_rowF, List.flatMap_append, activeRun_append]
    refine ⟨hbody, ?_⟩
    have hlast : (D.tableScan (D.pick B.outStart true false).2
        (lift ((rowF c mk).flatMap encF))).1 = cf := by
      rw [← bitsF_eq_lift, hscan]
    rw [hlast]
    simpa using hE
  · intro input hact'
    exact path_of_active hdet input B.outStart hseed hact'

end Tile.Construction.Passes.Out.PrefixEffect

#print axioms Tile.Construction.Passes.Out.PrefixEffect.SameMachine.outputPath
#print axioms Tile.Construction.Passes.Out.PrefixEffect.detFrom_sound
#print axioms Tile.Construction.Passes.Out.PrefixEffect.det_sound
#print axioms Tile.Construction.Passes.Out.PrefixEffect.path_scan
#print axioms Tile.Construction.Passes.Out.PrefixEffect.row_det
#print axioms Tile.Construction.Passes.Out.PrefixEffect.activeRun_append
#print axioms Tile.Construction.Passes.Out.PrefixEffect.path_of_active
#print axioms Tile.Construction.Passes.Out.PrefixEffect.actRunT_sound
#print axioms Tile.Construction.Passes.Out.PrefixEffect.active_scan
#print axioms Tile.Construction.Passes.Out.PrefixEffect.outPrefixEffect_sound
