/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5AlignChain
public import Tile.Section4.Round3.R5StarOutWord
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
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


/-!
# The ALIGN/PACE column traces and exits of a dispatch root (transport proof §2.4, item 2)

The dispatch trunk of the delivery list (`docs/r5-transport-proof.md` §2.4, `deliveryMoves`
item 2) runs, for every phase `0 … n` of a root `ρ`, one CBP station per column of the phase
word `ρ.phaseWord phase`, then the exit row and its keyed return.  The station pieces
`Dispatch.SourcePiece.cbpStation` carry an installed option path (`CbpColumn`) and the exit
pieces a `CbpExit` with the phase key.  This module constructs both for every root, as the
deterministic table scan, and proves the `PieceJoin` side conditions:

* `ScanRun` / `path_of_scanRun`: a table scan that sees an active state with an installed
  option before each bit is an installed option path (no determinism needed);
* `phaseCheck`: one linear check per certified BF table over its ALIGN and PACE code lists
  (header, every admissible symbol from every code, `E` from every final code), through the
  balanced record tree; `phase_scanRun` (soundness): the scan of every stage word from its
  phase start is such a run;
* `phaseTrace ρ phase c`, `phaseExit ρ phase` (key `ρ.phaseKey phase`);
  `phaseTrace_succ` (the `cbpNext` join data), `phaseExit_output_next` /
  `phaseExit_output_fup` (the `cbpPhase` / `cbpFup` output equations, from
  `R5AlignPaceJ.BFTableJ.phase_table`), and the `PieceJoin` constructors themselves.

The eight checks are single kernel evaluations of the linear `phaseCheck`
(`check_0e … check_3o`); no table, stock or word is decided.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarTrunkTraces

open Tile.Section4.Round3.PassDriverSelect
open Tile.Section4.Round3.CarriedWord
open Tile.Section4.Round3.SelectPrefixEffect (OutputPath)
open Tile.Section4.Round3.OutPrefixEffect (SameMachine lift lift_cons lift_nil lift_append
  bitsF_eq_lift pick_false)
open Tile.Section4.U4.SelectTraceTable (Rec recTree keyT optsT TreeOK keyT_eq optsT_eq)
open Tile.Section4.Round3.R5StarOutgoingSource (cbpData CbpColumn)
open Tile.Section4.Round3.R5StarOutgoingSource.Dispatch (CbpExit Root keyId SourcePiece PieceJoin)

/-! ## 1. Scans with installed options -/

/-- The deterministic scan sees, before each bit, a machine state of key `≥ 4` with an
installed option on that bit. -/
def ScanRun (D : Data) : Nat → List Bool → Prop
  | _, [] => True
  | s, b :: bs => s < D.n ∧ 4 ≤ D.keyOf s ∧ D.opts s b ≠ [] ∧ ScanRun D (D.pick s b false).2 bs

theorem scanRun_append (D : Data) :
    ∀ (l₁ l₂ : List Bool) (s : Nat), ScanRun D s (l₁ ++ l₂) ↔
      ScanRun D s l₁ ∧ ScanRun D (D.tableScan s (lift l₁)).1 l₂
  | [], l₂, s => by simp [ScanRun, Data.tableScan]
  | b :: l₁, l₂, s => by
    simp only [List.cons_append, ScanRun, lift_cons, Data.tableScan, scanRun_append D l₁ l₂,
      and_assoc]

theorem pick_mem (D : Data) {s : Nat} {b : Bool} (h : D.opts s b ≠ []) :
    D.pick s b false ∈ D.opts s b := by
  rw [pick_false]
  cases ho : D.opts s b with
  | nil => exact absurd ho h
  | cons o l => simp

theorem row_mem_of (D : Data) {s : Nat} {b : Bool} (hn : s < D.n) (h : D.opts s b ≠ []) :
    (⟨s, b, (D.pick s b false).1, (D.pick s b false).2⟩ : Row) ∈ D.rows :=
  (D.mem_rows _).mpr ⟨hn, pick_mem D h⟩

/-- **A scan run is an installed option path**, writing the scan's bits. -/
theorem path_of_scanRun (D : Data) :
    ∀ (input : List Bool) (s : Nat), ScanRun D s input →
      OutputPath D s input (D.tableScan s (lift input)).2 (D.tableScan s (lift input)).1
  | [], s, _ => .nil s
  | b :: bs, s, ⟨hn, hk, hne, hrest⟩ => by
    have tail := path_of_scanRun D bs _ hrest
    simp only [lift_cons, Data.tableScan]
    exact .cons s b bs _ _ ⟨s, b, (D.pick s b false).1, (D.pick s b false).2⟩
      (row_mem_of D hn hne) rfl rfl hk tail

/-! ## 2. The record-tree check -/

/-- `ScanRun` through the balanced record view. -/
def scanRunT (t : Tile.Checker.IndexTree.T Rec) (n : Nat) : Nat → List Bool → Bool
  | _, [] => true
  | s, b :: bs => decide (s < n) && decide (4 ≤ keyT t s) && !(optsT t s b).isEmpty &&
      scanRunT t n ((optsT t s b).getD 0 (false, 0)).2 bs

theorem scanRunT_sound (D : Data) (hT : TreeOK D) :
    ∀ (l : List Bool) (s : Nat), scanRunT (recTree D) D.n s l = true → ScanRun D s l
  | [], _, _ => trivial
  | b :: bs, s, h => by
    simp only [scanRunT, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hn, hk⟩, he⟩, hr⟩ := h
    rw [keyT_eq D hT] at hk
    rw [optsT_eq D hT] at he hr
    rw [← pick_false] at hr
    refine ⟨hn, hk, ?_, scanRunT_sound D hT bs _ hr⟩
    intro h0
    rw [h0] at he
    simp at he

section Generic

variable {σ : Type} [DecidableEq σ]

/-- From every code, every admissible symbol of the alphabet is a scan run. -/
def codeScanB (adm : σ → Sym → Bool) (alpha : List Sym) (t : Tile.Checker.IndexTree.T Rec)
    (n : Nat) (ct : List (σ × ℕ)) : Bool :=
  ct.all fun x => alpha.all fun s => !adm x.1 s || scanRunT t n x.2 (encF s)

/-- From every final code, the end symbol `E` is a scan run. -/
def codeEndB (fin : σ → Bool) (t : Tile.Checker.IndexTree.T Rec) (n : Nat)
    (ct : List (σ × ℕ)) : Bool :=
  ct.all fun x => !fin x.1 || scanRunT t n x.2 (encF Sym.E)

theorem code_scan (D : Data) (hT : TreeOK D) (step : σ → Sym → Sym × σ) (adm : σ → Sym → Bool)
    (alpha : List Sym) {ct : List (σ × ℕ)}
    (h1 : D.scanCheckB step adm alpha ct = true)
    (h2 : codeScanB adm alpha (recTree D) D.n ct = true) :
    ∀ (w : List Sym) (q : σ) (c : ℕ), (∀ s ∈ w, s ∈ alpha) → AdmRun step adm q w →
      lookupCode ct q = some c → ScanRun D c (w.flatMap encF) := by
  intro w
  induction w with
  | nil => intro _ _ _ _ _; trivial
  | cons s w ih =>
    intro q c hw hadm hc
    have hs : s ∈ alpha := hw s (List.mem_cons_self ..)
    obtain ⟨c1, hc1, hsc⟩ := D.scanCheck_sound step adm alpha h1 hc hs hadm.1
    have hx := List.all_eq_true.mp (List.all_eq_true.mp h2 _ (mem_of_lookupCode hc)) s hs
    simp only [hadm.1, Bool.not_true, Bool.false_or] at hx
    have hhead := scanRunT_sound D hT _ _ hx
    have hlast : (D.tableScan c (lift (encF s))).1 = c1 := by
      have : lift (encF s) = symBitsF s := rfl
      rw [this, hsc]
    rw [List.flatMap_cons, scanRun_append, hlast]
    exact ⟨hhead, ih (step q s).2 c1 (fun x hx => hw x (List.mem_cons_of_mem _ hx)) hadm.2 hc1⟩

/-- The final-phase test of a product state. -/
def finG (g : Ph × σ) : Bool := decide (g.1 = phFin)

/-- **A wrapped pass is a scan run**: the header bit, an admissible word the grammar accepts
into its final phase, and `E`. -/
theorem wrapped_scanRun (D : Data) (hT : TreeOK D) (step : σ → Sym → Sym × σ)
    (adm : σ → Sym → Bool) (alpha : List Sym) {ct : List ((Ph × σ) × ℕ)} {start : ℕ} {q0 : σ}
    (h1 : D.scanCheckB (gstep step) (admG adm) alpha ct = true)
    (h3 : D.headerScanCheckB ct start (ph0, q0) = true)
    (hs : codeScanB (admG adm) alpha (recTree D) D.n ct = true)
    (he : codeEndB finG (recTree D) D.n ct = true)
    (hh : scanRunT (recTree D) D.n start [true] = true)
    (body : List Sym) (hb : ∀ s ∈ body, s ∈ alpha) (hph : PhRun ph0 body)
    (hfin : body.foldl phStep ph0 = phFin) (hadm : AdmRun step adm q0 body) :
    ScanRun D start (true :: (body.flatMap encF ++ encF Sym.E)) := by
  unfold Data.headerScanCheckB at h3
  simp only [Bool.and_eq_true, beq_iff_eq] at h3
  obtain ⟨-, hc0⟩ := h3
  have hadmG := admRun_gstep step adm body ph0 q0 hph hadm
  have hbody := code_scan D hT (gstep step) (admG adm) alpha h1 hs body (ph0, q0) _ hb hadmG hc0
  obtain ⟨cf, hcf, hscan⟩ := D.table_scan (gstep step) (admG adm) alpha h1 body (ph0, q0) _ hb
    hadmG hc0
  rw [scan_gstep, hfin] at hcf
  have hx := List.all_eq_true.mp he _ (mem_of_lookupCode hcf)
  simp only [finG, decide_true, Bool.not_true, Bool.false_or] at hx
  have hE := scanRunT_sound D hT _ _ hx
  obtain ⟨hn, hk, hne, -⟩ := scanRunT_sound D hT [true] start hh
  refine ⟨hn, hk, hne, ?_⟩
  rw [scanRun_append]
  refine ⟨hbody, ?_⟩
  have hlast : (D.tableScan (D.pick start true false).2 (lift (body.flatMap encF))).1 = cf := by
    rw [← bitsF_eq_lift, hscan]
  rw [hlast]
  exact hE

end Generic

/-! ## 3. The ALIGN/PACE check of a certified table -/

/-- **The ALIGN/PACE scan check** of a certified BF table (`t` its record tree): both phase
headers, every admissible symbol from every code, `E` from every final code. -/
def phaseCheck (t : Tile.Checker.IndexTree.T Rec) (T : BFTable) : Bool :=
  scanRunT t T.data.n T.alignStart [true] && scanRunT t T.data.n T.paceStart [true] &&
    codeScanB (admG alignAdm) alignAlphabet t T.data.n (alignCodeOf T.alignCode) &&
    codeEndB finG t T.data.n (alignCodeOf T.alignCode) &&
    codeScanB (admG paceAdm) paceAlphabet t T.data.n (paceCodeOf T.paceCode) &&
    codeEndB finG t T.data.n (paceCodeOf T.paceCode)

theorem bits_render (c : Content) (mk : Marks) :
    R5SelectSiteIndex.bits (render c mk) = (rowF c mk).flatMap encF ++ encF Sym.E := by
  rw [render_eq_rowF]
  simp [R5SelectSiteIndex.bits]

/-- **Soundness**: on every stage word of every framed content, the scan from the phase
start is a scan run. -/
theorem phase_scanRun (T : BFTable) (hT : TreeOK T.data) (h : phaseCheck (recTree T.data) T = true)
    (c : Content) (hc : Framed c) (lv : ℕ × Fin 4) (j i : ℕ) :
    ScanRun T.data (T.phaseStart j i).val
      (true :: R5SelectSiteIndex.bits (render c (stage lv j c.n i))) := by
  unfold phaseCheck at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨ha, hp⟩, has⟩, hae⟩, hps⟩, hpe⟩ := h
  obtain ⟨hph, hfin⟩ := render_phRun c hc (stage lv j c.n i) (BF.stage_sstar _ j c.n i)
  rw [bits_render]
  by_cases hij : i ≤ j
  · simp only [BFTable.phaseStart, hij, if_true]
    exact wrapped_scanRun T.data hT alignStep alignAdm alignAlphabet T.align_scan T.align_header
      has hae ha _ (rowF_align c _ (BF.stage_sstar _ j c.n i) (BF.stage_bdag_align _ j c.n i hij))
      hph hfin (admRun_rowF_align c _)
  · simp only [BFTable.phaseStart, hij, if_false]
    exact wrapped_scanRun T.data hT paceStep paceAdm paceAlphabet T.pace_scan T.pace_header
      hps hpe hp _ (rowF_pace c _ (BF.stage_sstar _ j c.n i)) hph hfin (admRun_rowF_pace c _)

/-! ## 4. The eight installed tables -/

open Tile.Section4.Round3.R5AlignChain (sideTable phaseT)

theorem check_0e : phaseCheck (recTree BF.data) (sideTable 0 false) = true := by decide +kernel
theorem check_0o : phaseCheck (recTree BF0o.data) (sideTable 0 true) = true := by decide +kernel
theorem check_1e : phaseCheck (recTree BF1e.data) (sideTable 1 false) = true := by decide +kernel
theorem check_1o : phaseCheck (recTree BF1o.data) (sideTable 1 true) = true := by decide +kernel
theorem check_2e : phaseCheck (recTree BF2e.data) (sideTable 2 false) = true := by decide +kernel
theorem check_2o : phaseCheck (recTree BF2o.data) (sideTable 2 true) = true := by decide +kernel
theorem check_3e : phaseCheck (recTree BF3e.data) (sideTable 3 false) = true := by decide +kernel
theorem check_3o : phaseCheck (recTree BF3o.data) (sideTable 3 true) = true := by decide +kernel

theorem sideTable_treeOK (side : Fin 4) (odd : Bool) : TreeOK (sideTable side odd).data := by
  fin_cases side <;> cases odd
  exacts [Tile.Section4.U4.SelectTraceTable.treeOK_BF, OutPrefixEffectBF.treeOK_BF0o,
    Tile.Section4.U4.SelectTraceTable.treeOK_BF1e, OutPrefixEffectBF.treeOK_BF1o,
    Tile.Section4.U4.SelectTraceTable.treeOK_BF2e, OutPrefixEffectBF.treeOK_BF2o,
    Tile.Section4.U4.SelectTraceTable.treeOK_BF3e, OutPrefixEffectBF.treeOK_BF3o]

theorem sideTable_check (side : Fin 4) (odd : Bool) :
    phaseCheck (recTree (sideTable side odd).data) (sideTable side odd) = true := by
  fin_cases side <;> cases odd
  exacts [check_0e, check_0o, check_1e, check_1o, check_2e, check_2o, check_3e, check_3o]

theorem sideTable_machine (side : Fin 4) (odd : Bool) :
    SameMachine (cbpData side odd) (sideTable side odd).data := by
  fin_cases side <;> cases odd <;> exact ⟨rfl, rfl, rfl⟩

theorem sideTable_keys (side : Fin 4) (odd : Bool) :
    (sideTable side odd).keyALIGN = 0 ∧ (sideTable side odd).keyPACE = 2 ∧
      (sideTable side odd).keyFUP = 1 := by
  fin_cases side <;> cases odd <;> exact ⟨rfl, rfl, rfl⟩

/-! ## 5. Column traces and exits of a scan run -/

section Columns

variable {side : Fin 4} {odd : Bool} {D : Data}

theorem scanRun_take {start : Nat} {word : List Bool} (h : ScanRun D start word) (c : Nat) :
    ScanRun D start (word.take c) := by
  rw [← List.take_append_drop c word, scanRun_append] at h
  exact h.1

theorem scanRun_drop {start : Nat} {word : List Bool} (h : ScanRun D start word) (c : Nat) :
    ScanRun D (D.tableScan start (lift (word.take c))).1 (word.drop c) := by
  rw [← List.take_append_drop c word, scanRun_append] at h
  exact h.2

theorem scanRun_at {start : Nat} {word : List Bool} (h : ScanRun D start word) (c : Fin word.length) :
    (D.tableScan start (lift (word.take c.val))).1 < D.n ∧
      D.opts (D.tableScan start (lift (word.take c.val))).1 (word[c.val]'c.isLt) ≠ [] := by
  have h2 := scanRun_drop h c.val
  rw [List.drop_eq_getElem_cons c.isLt] at h2
  exact ⟨h2.1, h2.2.2.1⟩

/-- The column trace of a scan run at column `c`: the scan's state and written prefix before
`c`, and the scan's row reading `word[c]`. -/
def scanColumn (hM : SameMachine (cbpData side odd) D) (start : Nat) (word : List Bool)
    (h : ScanRun D start word) (c : Fin word.length) : CbpColumn side odd start word c where
  writtenPrefix := (D.tableScan start (lift (word.take c.val))).2
  state := (D.tableScan start (lift (word.take c.val))).1
  path := hM.symm.outputPath (path_of_scanRun D _ start (scanRun_take h c.val))
  row := ⟨(D.tableScan start (lift (word.take c.val))).1, word[c.val]'c.isLt,
    (D.pick (D.tableScan start (lift (word.take c.val))).1 (word[c.val]'c.isLt) false).1,
    (D.pick (D.tableScan start (lift (word.take c.val))).1 (word[c.val]'c.isLt) false).2⟩
  row_mem := hM.rows_eq ▸ row_mem_of D (scanRun_at h c).1 (scanRun_at h c).2
  source_eq := rfl
  read_eq := rfl

theorem scan_take_succ (start : Nat) (word : List Bool) (c : Fin word.length) :
    D.tableScan start (lift (word.take (c.val + 1))) =
      ((D.pick (D.tableScan start (lift (word.take c.val))).1 (word[c.val]'c.isLt) false).2,
        (D.tableScan start (lift (word.take c.val))).2 ++
          [(D.pick (D.tableScan start (lift (word.take c.val))).1 (word[c.val]'c.isLt) false).1]) := by
  rw [List.take_succ_eq_append_getElem c.isLt, lift_append, D.tableScan_append]
  simp [lift, Data.tableScan]

/-- The `cbpNext` join data: consecutive column traces continue each other. -/
theorem scanColumn_succ (hM : SameMachine (cbpData side odd) D) (start : Nat) (word : List Bool)
    (h : ScanRun D start word) (c d : Fin word.length) (hcd : d.val = c.val + 1) :
    (scanColumn hM start word h d).state = (scanColumn hM start word h c).row.t ∧
      (scanColumn hM start word h d).writtenPrefix =
        (scanColumn hM start word h c).writtenPrefix ++ [(scanColumn hM start word h c).row.bp] := by
  have hs := scan_take_succ (D := D) start word c
  simp only [scanColumn]
  rw [hcd, hs]
  exact ⟨rfl, rfl⟩

theorem scanColumn_last (hM : SameMachine (cbpData side odd) D) (start : Nat) (word : List Bool)
    (h : ScanRun D start word) (c : Fin word.length) (hc : c.val + 1 = word.length) :
    (scanColumn hM start word h c).row.t = (D.tableScan start (lift word)).1 ∧
      (scanColumn hM start word h c).writtenPrefix ++ [(scanColumn hM start word h c).row.bp] =
        (D.tableScan start (lift word)).2 := by
  have hs := scan_take_succ (D := D) start word c
  rw [hc, List.take_length] at hs
  simp only [scanColumn]
  rw [hs]
  exact ⟨rfl, rfl⟩

/-- The exit of a scan run with a live final key. -/
def scanExit (hM : SameMachine (cbpData side odd) D) (start : Nat)
    (word : R5StarOutgoingSource.WordVersion) (h : ScanRun D start word.bits)
    (hlen : 0 < word.bits.length) (key : Tile.Section4.U4.FamilySelectKeyedRouteStructural.Key)
    (hkey : D.keyOf (D.tableScan start (lift word.bits)).1 = keyId key) :
    CbpExit word side odd start where
  column := ⟨word.bits.length - 1, by omega⟩
  final := by simp only; omega
  trace := scanColumn hM start word.bits h ⟨word.bits.length - 1, by omega⟩
  key := key
  live := by
    rw [hM.keyOf_eq, (scanColumn_last hM start word.bits h ⟨word.bits.length - 1, by omega⟩
      (by simp only; omega)).1]
    exact hkey

theorem scanExit_output (hM : SameMachine (cbpData side odd) D) (start : Nat)
    (word : R5StarOutgoingSource.WordVersion) (h : ScanRun D start word.bits)
    (hlen : 0 < word.bits.length) (key : Tile.Section4.U4.FamilySelectKeyedRouteStructural.Key)
    (hkey : D.keyOf (D.tableScan start (lift word.bits)).1 = keyId key) :
    (scanExit hM start word h hlen key hkey).output = (D.tableScan start (lift word.bits)).2 :=
  (scanColumn_last hM start word.bits h ⟨word.bits.length - 1, by omega⟩ (by simp only; omega)).2

end Columns

/-! ## 6. The traces and exits of a root -/

section Root

variable (root : Root)

theorem phaseParity_eq (phase : Nat) :
    phaseT root.side root.parity phase = sideTable root.side (root.phaseParity phase) := rfl

/-- The scan of every phase word of a root is a scan run of its table. -/
theorem phase_run (phase : Fin (root.content.n + 1)) :
    ScanRun (sideTable root.side (root.phaseParity phase.val)).data (root.phaseStart phase.val)
      (root.phaseWord phase.val).bits :=
  phase_scanRun (sideTable root.side (root.phaseParity phase.val))
    (sideTable_treeOK _ _) (sideTable_check _ _) root.content root.framed root.live
    root.chosen.val phase.val

theorem phaseWord_pos (phase : Nat) : 0 < (root.phaseWord phase).bits.length := by
  show 0 < (true :: _).length
  simp

theorem lift_phaseWord (phase : Nat) :
    lift (root.phaseWord phase).bits =
      (true, false) :: R5AlignPaceJ.BFTableJ.phaseWord root.content root.live root.chosen.val phase := by
  show lift (true :: R5SelectSiteIndex.bits _) = _
  rw [lift_cons, R5AlignPaceJ.BFTableJ.phaseWord, bitsF_eq_lift]
  rfl

/-- The table facts of phase `phase` (`R5AlignPaceJ.BFTableJ.phase_table`). -/
theorem phase_facts (phase : Fin (root.content.n + 1)) :
    ((sideTable root.side (root.phaseParity phase.val)).data.tableScan (root.phaseStart phase.val)
        (lift (root.phaseWord phase.val).bits)).2 = root.rawPhaseWord (phase.val + 1) ∧
      (sideTable root.side (root.phaseParity phase.val)).data.keyOf
        ((sideTable root.side (root.phaseParity phase.val)).data.tableScan (root.phaseStart phase.val)
          (lift (root.phaseWord phase.val).bits)).1 = keyId (root.phaseKey phase.val) := by
  set T := sideTable root.side (root.phaseParity phase.val)
  have hf := R5AlignPaceJ.BFTableJ.phase_table T root.content root.framed root.wellFormed
    root.live.1 root.firstLive root.lastLive root.live.2 root.chosen.val root.chosen.isLt phase.val
    (by omega)
  rw [lift_phaseWord, Data.tableScan_fst]
  refine ⟨hf.1, ?_⟩
  have h2 : T.data.keyOf (Data.tableRun T.data (root.phaseStart phase.val) ((true, false) ::
      R5AlignPaceJ.BFTableJ.phaseWord root.content root.live root.chosen.val phase.val)) =
      R5AlignPaceJ.BFTableJ.phaseKid T root.chosen.val root.content.n phase.val := hf.2
  rw [h2]
  obtain ⟨ha, hp, hu⟩ : T.keyALIGN = 0 ∧ T.keyPACE = 2 ∧ T.keyFUP = 1 :=
    sideTable_keys root.side (root.phaseParity phase.val)
  unfold R5AlignPaceJ.BFTableJ.phaseKid Root.phaseKey
  split_ifs <;> simp only [keyId, ha, hp, hu]

/-- **The column trace** of column `c` of phase `phase` of a root. -/
def phaseTrace (phase : Fin (root.content.n + 1)) (c : Fin (root.phaseWord phase.val).bits.length) :
    CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
      (root.phaseWord phase.val).bits c :=
  scanColumn (sideTable_machine _ _) _ _ (phase_run root phase) c

/-- **The exit** of phase `phase` of a root, with the phase key. -/
def phaseExit (phase : Fin (root.content.n + 1)) :
    CbpExit (root.phaseWord phase.val) root.side (root.phaseParity phase.val)
      (root.phaseStart phase.val) :=
  scanExit (sideTable_machine _ _) _ _ (phase_run root phase) (phaseWord_pos root phase.val)
    (root.phaseKey phase.val) (phase_facts root phase).2

theorem phaseExit_key (phase : Fin (root.content.n + 1)) :
    (phaseExit root phase).key = root.phaseKey phase.val := rfl

theorem phaseExit_trace (phase : Fin (root.content.n + 1)) :
    (phaseExit root phase).trace = phaseTrace root phase (phaseExit root phase).column := rfl

theorem phaseExit_column (phase : Fin (root.content.n + 1)) :
    (phaseExit root phase).column.val + 1 = (root.phaseWord phase.val).bits.length :=
  (phaseExit root phase).final

theorem phaseTrace_succ (phase : Fin (root.content.n + 1))
    (c d : Fin (root.phaseWord phase.val).bits.length) (hcd : d.val = c.val + 1) :
    (phaseTrace root phase d).state = (phaseTrace root phase c).row.t ∧
      (phaseTrace root phase d).writtenPrefix =
        (phaseTrace root phase c).writtenPrefix ++ [(phaseTrace root phase c).row.bp] :=
  scanColumn_succ _ _ _ _ c d hcd

/-- The exit writes the next phase word. -/
theorem phaseExit_output (phase : Fin (root.content.n + 1)) :
    (phaseExit root phase).output = root.rawPhaseWord (phase.val + 1) := by
  rw [phaseExit, scanExit_output]
  exact (phase_facts root phase).1

theorem phaseExit_output_next (phase next : Fin (root.content.n + 1))
    (hstep : next.val = phase.val + 1) :
    (phaseExit root phase).output = (root.phaseWord next.val).bits := by
  rw [phaseExit_output, hstep]
  rfl

theorem phaseExit_output_fup (phase : Fin (root.content.n + 1)) (hlast : phase.val = root.content.n) :
    (phaseExit root phase).output = (root.fupWord 0).bits := by
  rw [phaseExit_output, hlast]
  rfl

/-! ### The trunk joins -/

theorem join_next (phase : Fin (root.content.n + 1))
    (c d : Fin (root.phaseWord phase.val).bits.length) (hcd : d.val = c.val + 1) :
    PieceJoin (.cbpStation root phase c (phaseTrace root phase c))
      (.cbpStation root phase d (phaseTrace root phase d)) :=
  .cbpNext root phase c d _ _ hcd (phaseTrace_succ root phase c d hcd).1
    (phaseTrace_succ root phase c d hcd).2

theorem join_reset (phase : Fin (root.content.n + 1)) :
    PieceJoin (.cbpStation root phase (phaseExit root phase).column
        (phaseTrace root phase (phaseExit root phase).column))
      (.cbpExtra root phase (phaseExit root phase) rfl) :=
  .cbpReset root phase (phaseExit root phase) rfl

theorem join_body (phase : Fin (root.content.n + 1)) :
    PieceJoin (.cbpExtra root phase (phaseExit root phase) rfl)
      (.cbpReturn root phase (phaseExit root phase) rfl) :=
  .cbpBody root phase (phaseExit root phase) rfl

theorem join_phase (phase next : Fin (root.content.n + 1)) (hstep : next.val = phase.val + 1)
    (c : Fin (root.phaseWord next.val).bits.length) (hc : c.val = 0) :
    PieceJoin (.cbpReturn root phase (phaseExit root phase) rfl)
      (.cbpStation root next c (phaseTrace root next c)) :=
  .cbpPhase root phase next (phaseExit root phase) rfl hstep
    (phaseExit_output_next root phase next hstep) c hc _

theorem join_fup (phase : Fin (root.content.n + 1)) (hlast : phase.val = root.content.n)
    (c : Fin (root.fupWord 0).bits.length) (hc : c.val = 0) :
    PieceJoin (.cbpReturn root phase (phaseExit root phase) rfl) (.fupStation root 0 c) :=
  .cbpFup root phase hlast (phaseExit root phase) rfl (phaseExit_output_fup root phase hlast) c hc

end Root

end Tile.Section4.Round3.R5StarTrunkTraces

#print axioms Tile.Section4.Round3.R5StarTrunkTraces.path_of_scanRun
#print axioms Tile.Section4.Round3.R5StarTrunkTraces.scanRunT_sound
#print axioms Tile.Section4.Round3.R5StarTrunkTraces.wrapped_scanRun
#print axioms Tile.Section4.Round3.R5StarTrunkTraces.phase_scanRun
#print axioms Tile.Section4.Round3.R5StarTrunkTraces.sideTable_check
#print axioms Tile.Section4.Round3.R5StarTrunkTraces.sideTable_machine
#print axioms Tile.Section4.Round3.R5StarTrunkTraces.phase_facts
#print axioms Tile.Section4.Round3.R5StarTrunkTraces.phaseTrace
#print axioms Tile.Section4.Round3.R5StarTrunkTraces.phaseExit
#print axioms Tile.Section4.Round3.R5StarTrunkTraces.phaseTrace_succ
#print axioms Tile.Section4.Round3.R5StarTrunkTraces.phaseExit_output_next
#print axioms Tile.Section4.Round3.R5StarTrunkTraces.phaseExit_output_fup
#print axioms Tile.Section4.Round3.R5StarTrunkTraces.join_next
#print axioms Tile.Section4.Round3.R5StarTrunkTraces.join_reset
#print axioms Tile.Section4.Round3.R5StarTrunkTraces.join_phase
#print axioms Tile.Section4.Round3.R5StarTrunkTraces.join_fup
