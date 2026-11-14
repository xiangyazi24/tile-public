/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverBFScan
public import Tile.Section4.Round3.PassDriverBFCertificate
import all Tile.Section4.Round3.PassDriverBFGenerated

@[expose] public section


/-!
# The physical ALIGN pass computes `CarriedWord.alignPass` on the whole carried word (P10)

ALIGN runs on the **BF stock**: the CB/P-wrapped bit machine
`design-round5/cbp/cbp_driver_table.json` (side `d = 0`, 2904 states) has one
table for SELECT, ALIGN, PACE and OUT together with the counter/probe grammar,
and its station stock `BF.data.stock` (`PassDriverBFGenerated`, symbolic
labels; well formed by `BF.data_wf`) realises every row of it.  An ALIGN pass
is the BF driver `BF.data.driver` started at the ALIGN header state
`BF.alignStart`, reading the header bit `1` and then the **physical encoding
`encF` of the whole carried word** — digits, `CB`, records, `P`, `E` — one
station per bit.  `Data.select_pass` gives the physical pass for any word;
this module adds the word level: which bits the stations write and which
handoff the pass exposes.

## The simulation

The generated code table `BF.alignCode` assigns to each reachable pair
(grammar phase, `alignStep` state) the table state at a symbol boundary.
`Data.wrapped_pass` (`PassDriverBFScan`) turns kernel checks on it into the
written bits and the reset key for every word the grammar accepts and on which
the ALIGN scan is admissible.  **Admissible** is the complement of the error
sinks of `b2.py` `al`: a second `B*`, and an EM flag in the LIVE segment after
the EM cursor was met.  `admRun_align` with `render_countP_Bstar` /
`render_countP_EM` shows **every rendered carried word** is admissible;
`render_phRun` shows every carried word of the R5 layout (`Framed`: fifteen
nonempty counter fields, a nonempty probe block; marks without `S*`) is
accepted by the grammar.  The ALIGN alphabet excludes daggered headers
(`b2.py` sinks them); ALIGN words have `bdag = none`.

## Main results

* `BF.align_word_physical` — on any word of the ALIGN alphabet accepted by the
  grammar and admissible for ALIGN, the physical pass from `alignStart` writes
  the header bit and the encoding of `alignPass`'s output and hands off
  exactly the head of its key;
* `BF.align_render_physical` — the same for any framed carried word without
  `B†` (arbitrary `n`, arbitrary marks without `S*`);
* `BF.align_stage_physical` — along `CarriedWord.cursor_invariant`: the `i`-th
  post-SELECT pass (`i ≤ j`) on `render c (stage (p, s) j c.n i)` writes
  `render c (stage … (i+1))` and exposes the head of `stageKey j c.n (i+1)`.

## Scope

Inventory: the parity-`e`, side-`d = 0` BF stock in the symbolic labels of
`PassDriverBFGenerated` (the generator checked the relabelling is injective
over the 525,460 real labels), plus any foreign tiles (`Data.Foreign`).
Premises: a pass cut at the start state (the business of the block layout);
the content is `Framed`.  Consecutive passes are separate pass theorems.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverSelect

open Tile.ATAM Tile.Geometry Tile.Section4.Round3.PassDriverChoice
open Tile.Section4.Round3.CarriedWord
open Tile.Section4.Paper.SideEncoder (Mark)

deriving instance DecidableEq for Tile.Section4.Round3.CarriedWord.AState
deriving instance DecidableEq for Tile.Section4.Round3.CarriedWord.PState

/-! ## Counting cursors in a rendered word -/

/-- A starred record header `B*`. -/
def isBstar : Sym → Bool
  | Sym.B true _ => true
  | _ => false

/-- A flag carrying EM. -/
def isEM : Sym → Bool
  | Sym.flag _ true _ => true
  | _ => false

theorem countP_plain (p : Sym → Bool) (hp : ∀ s, Plain s → p s = false) (l : List Sym)
    (hl : ∀ x ∈ l, Plain x) : l.countP p = 0 :=
  List.countP_eq_zero.mpr fun x hx => by simp [hp x (hl x hx)]

theorem countP_inSeg (p : Sym → Bool) (hp : ∀ s, InSeg s → p s = false) (l : List Sym)
    (hl : ∀ x ∈ l, InSeg x) : l.countP p = 0 :=
  List.countP_eq_zero.mpr fun x hx => by simp [hp x (hl x hx)]

theorem isBstar_plain (s : Sym) (h : Plain s) : isBstar s = false := by
  cases s <;> simp_all [Plain, isBstar]

theorem isEM_plain (s : Sym) (h : Plain s) : isEM s = false := by
  cases s <;> simp_all [Plain, isEM]

theorem isBstar_inSeg (s : Sym) (h : InSeg s) : isBstar s = false := by
  cases s <;> simp_all [InSeg, isBstar]

theorem countP_Bstar_recSyms (c : Content) (mk : Marks) (r : ℕ) :
    (recSyms c mk r).countP isBstar = if mk.bstar = some r then 1 else 0 := by
  simp only [recSyms, List.countP_cons]
  rw [countP_inSeg isBstar isBstar_inSeg _ (inSeg_segsOf c _ _ _ r)]
  by_cases h : mk.bstar = some r <;> simp [h, isBstar]

/-- At most one `B*` among records `r, …, r+k-1`, and none if `B*` is before `r`. -/
theorem countP_Bstar_recsFrom (c : Content) (mk : Marks) : ∀ (k r : ℕ),
    (recsFrom c mk r k).countP isBstar ≤ 1 ∧
      ((∀ x, mk.bstar = some x → x < r) → (recsFrom c mk r k).countP isBstar = 0)
  | 0, r => by simp [recsFrom]
  | k + 1, r => by
      obtain ⟨ih1, ih2⟩ := countP_Bstar_recsFrom c mk k (r + 1)
      simp only [recsFrom, List.countP_append, countP_Bstar_recSyms]
      refine ⟨?_, fun hall => ?_⟩
      · by_cases h : mk.bstar = some r
        · have := ih2 (fun x hx => by rw [h] at hx; cases hx; omega)
          simp [h, this]
        · simp only [h, if_false]; omega
      · have h : mk.bstar ≠ some r := fun h => absurd (hall r h) (lt_irrefl r)
        have := ih2 (fun x hx => Nat.lt_succ_of_lt (hall x hx))
        simp [h, this]

/-- **A rendered word has at most one `B*`.** -/
theorem render_countP_Bstar (c : Content) (mk : Marks) : (render c mk).countP isBstar ≤ 1 := by
  obtain ⟨h1, h2⟩ := countP_Bstar_recsFrom c mk c.n 1
  simp only [render, List.countP_append, List.countP_cons,
    countP_plain isBstar isBstar_plain _ (plain_preSyms c mk),
    countP_plain isBstar isBstar_plain _ (plain_postSyms c)]
  by_cases h : mk.bstar = some 0
  · have := h2 (fun x hx => by rw [h] at hx; cases hx; omega)
    simp [h, this, isBstar]
  · have hb : isBstar (Sym.B (decide (mk.bstar = some 0)) (decide (mk.bdag = some 0))) = false := by
      simp [h, isBstar]
    rw [hb]; simp only [Bool.false_eq_true, if_false]; omega

/-- At most one EM flag in a flag list, and none if the list is not LIVE or EM
is before its first ordinal. -/
theorem countP_EM_flagSyms (L : Bool) (em t : Option ℕ) : ∀ (i : ℕ) (ms : List Mark),
    (flagSyms L em t i ms).countP isEM ≤ 1 ∧
      ((L = false ∨ ∀ x, em = some x → x < i) → (flagSyms L em t i ms).countP isEM = 0)
  | _, [] => by simp [flagSyms]
  | i, m :: ms => by
      obtain ⟨ih1, ih2⟩ := countP_EM_flagSyms L em t (i + 1) ms
      simp only [flagSyms, List.countP_cons]
      refine ⟨?_, fun hc => ?_⟩
      · by_cases h : (L && decide (em = some i)) = true
        · have hL : L = true ∧ em = some i := by simpa using h
          have := ih2 (Or.inr fun x hx => by rw [hL.2] at hx; cases hx; omega)
          rw [h, this]
          simp [isEM]
        · have : isEM (Sym.flag m (L && decide (em = some i)) (L && decide (t = some i))) = false := by
            simp only [Bool.not_eq_true] at h; simp [isEM, h]
          rw [this]; simp only [Bool.false_eq_true, if_false]; omega
      · have hh : (L && decide (em = some i)) = false := by
          rcases hc with hL | hall
          · simp [hL]
          · have : em ≠ some i := fun h => absurd (hall i h) (lt_irrefl i)
            simp [this]
        have := ih2 (hc.imp id fun hall x hx => Nat.lt_succ_of_lt (hall x hx))
        simp [isEM, hh, this]

theorem countP_EM_segSyms (c : Content) (live : Option (ℕ × Fin 4)) (em t : Option ℕ) (r : ℕ)
    (s : Fin 4) :
    (segSyms c live em t r s).countP isEM ≤ if live = some (r, s) then 1 else 0 := by
  obtain ⟨h1, h2⟩ := countP_EM_flagSyms (decide (live = some (r, s))) em t 0 (c.tab r s)
  rw [segSyms, List.countP_cons]
  have hseg : isEM (Sym.SEG (decide (live = some (r, s)))) = false := rfl
  rw [hseg]
  simp only [Bool.false_eq_true, if_false, Nat.add_zero]
  by_cases h : live = some (r, s)
  · rw [if_pos h]; exact h1
  · rw [if_neg h]
    exact (h2 (Or.inl (decide_eq_false h))).le

/-- At most one of the four segments of a record is LIVE. -/
theorem live_ind_sum (live : Option (ℕ × Fin 4)) (r : ℕ) :
    (if live = some (r, 0) then 1 else 0) + (if live = some (r, 1) then 1 else 0) +
      (if live = some (r, 2) then 1 else 0) + (if live = some (r, 3) then 1 else 0) ≤ 1 := by
  rcases live with _ | ⟨r', s'⟩
  · simp
  · by_cases hr : r' = r
    · subst hr
      fin_cases s' <;> simp
    · simp [hr]

theorem countP_EM_segsOf (c : Content) (live : Option (ℕ × Fin 4)) (em t : Option ℕ) (r : ℕ) :
    (segsOf c live em t r).countP isEM ≤ 1 ∧
      ((∀ s, live ≠ some (r, s)) → (segsOf c live em t r).countP isEM = 0) := by
  have h0 := countP_EM_segSyms c live em t r 0
  have h1 := countP_EM_segSyms c live em t r 1
  have h2 := countP_EM_segSyms c live em t r 2
  have h3 := countP_EM_segSyms c live em t r 3
  simp only [segsOf, List.countP_append]
  refine ⟨?_, fun hall => ?_⟩
  · have hs := live_ind_sum live r
    generalize (if live = some (r, 0) then 1 else 0) = a0 at h0 hs
    generalize (if live = some (r, 1) then 1 else 0) = a1 at h1 hs
    generalize (if live = some (r, 2) then 1 else 0) = a2 at h2 hs
    generalize (if live = some (r, 3) then 1 else 0) = a3 at h3 hs
    omega
  · rw [if_neg (hall 0)] at h0
    rw [if_neg (hall 1)] at h1
    rw [if_neg (hall 2)] at h2
    rw [if_neg (hall 3)] at h3
    omega

/-- At most one EM flag among records `r, …, r+k-1`, and none if LIVE is
before `r`. -/
theorem countP_EM_recsFrom (c : Content) (mk : Marks) : ∀ (k r : ℕ),
    (recsFrom c mk r k).countP isEM ≤ 1 ∧
      ((∀ x s, mk.live = some (x, s) → x < r) → (recsFrom c mk r k).countP isEM = 0)
  | 0, r => by simp [recsFrom]
  | k + 1, r => by
      obtain ⟨ih1, ih2⟩ := countP_EM_recsFrom c mk k (r + 1)
      obtain ⟨g1, g2⟩ := countP_EM_segsOf c mk.live mk.em mk.t r
      simp only [recsFrom, recSyms, List.countP_append, List.countP_cons, isEM,
        Bool.false_eq_true, if_false, Nat.add_zero]
      refine ⟨?_, fun hall => ?_⟩
      · by_cases h : ∃ s, mk.live = some (r, s)
        · obtain ⟨s, hs⟩ := h
          have := ih2 (fun x s' hx => by rw [hs] at hx; cases hx; omega)
          omega
        · have := g2 (fun s hs => h ⟨s, hs⟩)
          omega
      · have := g2 (fun s hs => absurd (hall r s hs) (lt_irrefl r))
        have := ih2 (fun x s hx => Nat.lt_succ_of_lt (hall x s hx))
        omega

/-- **A rendered word has at most one EM flag.** -/
theorem render_countP_EM (c : Content) (mk : Marks) : (render c mk).countP isEM ≤ 1 := by
  obtain ⟨h1, -⟩ := countP_EM_recsFrom c mk c.n 1
  simp only [render, List.countP_append, List.countP_cons, isEM, Bool.false_eq_true, if_false,
    Nat.add_zero, countP_plain isEM isEM_plain _ (plain_preSyms c mk),
    countP_plain isEM isEM_plain _ (plain_postSyms c)]
  omega

/-! ## The ALIGN alphabet and admissibility -/

/-- The symbols an ALIGN pass reads: digits, undaggered headers, segment
headers, flags, and the auxiliary symbols of the wrapper. -/
def alignAlphabet : List Sym :=
  [Sym.D false, Sym.D true, Sym.B false false, Sym.B true false, Sym.SEG false, Sym.SEG true] ++
    flagAlphabet ++ auxAlphabet

/-- Every symbol of a carried word without `S*` and `B†` is in the ALIGN
alphabet. -/
theorem rowF_align (c : Content) (mk : Marks) (hs : mk.sstar = none) (hdag : mk.bdag = none) :
    ∀ x ∈ rowF c mk, x ∈ alignAlphabet := by
  apply rowF_mem alignAlphabet c mk hs
  · intro x; cases x <;> simp [alignAlphabet]
  · intro x hx; simp [alignAlphabet, hx]
  · intro st r; rw [hdag]; cases st <;> simp [alignAlphabet]
  · intro x hx
    cases x with
    | SEG l => cases l <;> simp [alignAlphabet]
    | flag m e t => simp [alignAlphabet, flag_mem m e t]
    | _ => simp [InSeg] at hx

/-- The steps `b2.py` `al` accepts: no second `B*`, no EM flag in the LIVE
segment after the EM cursor was met. -/
def alignAdm (q : AState) : Sym → Bool
  | Sym.B true _ => decide (q.bst = 0)
  | Sym.flag _ true _ => !q.live || decide (q.em = 0)
  | _ => true

theorem alignStep_bst (q : AState) (s : Sym) (h : (alignStep q s).2.bst ≠ 0) :
    q.bst ≠ 0 ∨ isBstar s = true := by
  cases s with
  | B st dg =>
      cases st
      · simp only [alignStep, Bool.false_eq_true, if_false] at h
        split_ifs at h with h1
        · left; omega
        · exact Or.inl h
      · exact Or.inr rfl
  | flag m e t =>
      simp only [alignStep] at h
      split_ifs at h <;> exact Or.inl h
  | SEG l => exact Or.inl h
  | _ => exact Or.inl h

theorem alignStep_em (q : AState) (s : Sym) (h : (alignStep q s).2.em ≠ 0) :
    q.em ≠ 0 ∨ isEM s = true := by
  cases s with
  | B st dg =>
      simp only [alignStep] at h
      split_ifs at h <;> exact Or.inl h
  | flag m e t =>
      cases e
      · simp only [alignStep, Bool.false_eq_true, if_false] at h
        split_ifs at h with h1 h2
        · left; omega
        · exact Or.inl h
        · exact Or.inl h
      · exact Or.inr rfl
  | SEG l => exact Or.inl h
  | _ => exact Or.inl h

/-- **Few cursors make an admissible ALIGN run.** -/
theorem admRun_align : ∀ (w : List Sym) (q : AState),
    (q.bst ≠ 0 → w.countP isBstar = 0) → (q.em ≠ 0 → w.countP isEM = 0) →
      w.countP isBstar ≤ 1 → w.countP isEM ≤ 1 → AdmRun alignStep alignAdm q w
  | [], _ => fun _ _ _ _ => trivial
  | s :: w, q => by
      intro hb he cb ce
      simp only [List.countP_cons] at hb he cb ce
      refine ⟨?_, admRun_align w _ ?_ ?_ (by split at cb <;> omega) (by split at ce <;> omega)⟩
      · cases s with
        | B st dg =>
            cases st
            · rfl
            · by_contra hq
              have : q.bst ≠ 0 := by simpa [alignAdm] using hq
              have := hb this
              simp [isBstar] at this
        | flag m e t =>
            cases e
            · rfl
            · by_contra hq
              have hq' : q.live = true ∧ q.em ≠ 0 := by simpa [alignAdm] using hq
              have := he hq'.2
              simp [isEM] at this
        | _ => rfl
      · intro h
        rcases alignStep_bst q s h with h1 | h1
        · have := hb h1; split at this <;> omega
        · rw [h1, if_pos rfl] at cb; omega
      · intro h
        rcases alignStep_em q s h with h1 | h1
        · have := he h1; split at this <;> omega
        · rw [h1, if_pos rfl] at ce; omega

/-- The initial ALIGN state. -/
def aq0 : AState := ⟨0, 0, false⟩

theorem countP_rowF (p : Sym → Bool) (hE : p Sym.E = false) (c : Content) (mk : Marks) :
    (rowF c mk).countP p = (render c mk).countP p := by
  rw [render_eq_rowF, List.countP_append]; simp [hE]

/-- **Every carried word is an admissible ALIGN run.** -/
theorem admRun_rowF_align (c : Content) (mk : Marks) :
    AdmRun alignStep alignAdm aq0 (rowF c mk) := by
  apply admRun_align _ aq0 (fun h => absurd rfl h) (fun h => absurd rfl h)
  · rw [countP_rowF isBstar rfl]; exact render_countP_Bstar c mk
  · rw [countP_rowF isEM rfl]; exact render_countP_EM c mk

/-! ## The BF machine -/

namespace BF

/-- The ALIGN code table with (phase, `AState`) keys. -/
def alignCodeS : List ((Ph × AState) × ℕ) :=
  alignCode.map fun x => ((x.1, ⟨x.2.1.1, x.2.1.2.1, x.2.1.2.2⟩), x.2.2)

/-- The reset-key id of a word-level key with a receiver (R5: PACE's `OUT` is
the physical key `FUP`). -/
def kid : Key → Option ℕ
  | Key.ALIGN => some keyALIGN
  | Key.PACE => some keyPACE
  | Key.OUT => some keyFUP
  | _ => none

/-- The handoff head of a word-level key (the guard tile if it has none). -/
def keyHead (k : Key) : PTile := match kid k with
  | some j => data.head j
  | none => guardTile

theorem align_codes : codesOK alignKeyCode (alignCodeS) = true := by decide +kernel

theorem align_scan0 : (((alignCodeS).drop (0 * 64)).take 64).all
    (rowCheckF (gstep alignStep) (admG alignAdm) alignAlphabet (Tile.Section4.U4.SelectTraceTable.recTree data)
      alignKeyCode (codeTree (alignCodeS))) = true := by
  decide +kernel
theorem align_scan1 : (((alignCodeS).drop (1 * 64)).take 64).all
    (rowCheckF (gstep alignStep) (admG alignAdm) alignAlphabet (Tile.Section4.U4.SelectTraceTable.recTree data)
      alignKeyCode (codeTree (alignCodeS))) = true := by
  decide +kernel
theorem align_scan2 : (((alignCodeS).drop (2 * 64)).take 64).all
    (rowCheckF (gstep alignStep) (admG alignAdm) alignAlphabet (Tile.Section4.U4.SelectTraceTable.recTree data)
      alignKeyCode (codeTree (alignCodeS))) = true := by
  decide +kernel
theorem align_codeLen : (alignCodeS).length ≤ 3 * 64 := by decide +kernel

/-- **The ALIGN symbol check** (3 fast kernel chunks of 64 codes). -/
theorem align_scanCheck :
    data.scanCheckB (gstep alignStep) (admG alignAdm) alignAlphabet (alignCodeS) = true :=
  Data.scanCheckB_of_fast (gstep alignStep) (admG alignAdm) alignAlphabet data treeOK alignKeyCode align_codes
    (all_of_chunks _ 64 3 _ align_codeLen fun i hi => by
      match i, hi with
      | 0, _ => exact align_scan0
      | 1, _ => exact align_scan1
      | 2, _ => exact align_scan2
      | _ + 3, h => exact absurd h (by omega))

theorem align_endCheck : data.endScanCheckB (keyG alignKey) kid alignCodeS = true := by
  rw [← Data.endScanCheckB_eq_tree data treeOK]
  decide +kernel
theorem align_headerCheck : data.headerScanCheckB alignCodeS alignStart (ph0, aq0) = true := by
  decide +kernel

theorem align_start : alignStart < data.n := by decide +kernel

/-- The ALIGN start state of the BF table. -/
def alignS : Fin data.n := ⟨alignStart, align_start⟩

theorem kid_live (k : Key) (j : ℕ) (hj : kid k = some j) : j ∈ data.liveKeys := by
  cases k <;> simp only [kid, Option.some.injEq, reduceCtorEq] at hj <;> subst hj <;> decide +kernel

/-- **A pass whose table run ends on a key with a receiver hands off exactly
that key's head.**  For any start state and any driver word: if the reset key
of the table's run is the id of a word-level key `k` (`keyOK`), the physical
pass from a pass cut places exactly its schedule and its endpoint frontier is
exactly `keyHead k` at `(31, 2, 0)`. -/
theorem pass_of_keyOK (S : System 3 Label) (hS : S.glue = physics) (hτ : S.temperature = 1)
    (hstock : data.stock ⊆ S.tileSet) (hfor : data.Foreign S) (s0 : Fin data.n)
    {σ : Bool × Bool} (bits : List (Bool × Bool)) (k : Key) (j : ℕ) (hj : kid k = some j)
    (hk : data.keyOK kid k (data.keyOf (Data.tableRun data s0 (σ :: bits))) = true)
    (st : S.State) (hcut : data.driver.PassCut S st s0 σ bits) :
    ∃ fin, DeclRun S st (data.driver.passSchedule s0 (σ :: bits)) fin ∧
      ∃ fr : EnabledFrontier S fin, fr.moves = {(pos 31 2 0, keyHead k)} := by
  have hkey : data.keyOf (Data.tableRun data s0 (σ :: bits)) = j := by
    unfold Data.keyOK at hk; rw [hj] at hk; simpa using hk
  have hlive : data.driver.live (data.driver.lastStation s0 σ bits).1
      (data.driver.lastStation s0 σ bits).2 = true := by
    rw [Data.live_last_iff data_wf, hkey]; exact kid_live k j hj
  obtain ⟨fin, hrun, fr, hfr⟩ := Data.select_pass data_wf S hS hτ hstock hfor _ s0 _ st hlive hcut
  refine ⟨fin, hrun, fr, ?_⟩
  rw [hfr, Data.finalExit_eq data_wf, hkey]
  simp [keyHead, hj]

/-- **A pass whose table run ends on a key without a receiver is not live at
its last station**, so no pass theorem hands off. -/
theorem dormant_of_keyOK (s0 : Fin data.n) (bits : List (Bool × Bool)) (k : Key)
    (hj : kid k = none)
    (hk : data.keyOK kid k (data.keyOf (Data.tableRun data s0 ((true, false) :: bits))) = true) :
    data.driver.live (data.driver.lastStation s0 (true, false) bits).1
      (data.driver.lastStation s0 (true, false) bits).2 = false := by
  unfold Data.keyOK at hk
  rw [hj] at hk
  simp at hk
  cases hl : data.driver.live (data.driver.lastStation s0 (true, false) bits).1
      (data.driver.lastStation s0 (true, false) bits).2
  · rfl
  · rw [Data.live_last_iff data_wf] at hl
    exact absurd hl hk

/-- **The physical ALIGN pass computes `alignPass`** (ROUND3 6.9; P10; R5 CB/P
wrapper).  In every temperature-one system containing the BF stock whose other
tiles are foreign, from a pass cut at the ALIGN start state on the header bit
and the encoding `encF` of a word `body · E` — `body` in the ALIGN alphabet,
accepted by the wrapper grammar into its final phase, admissible for ALIGN —
the bits the stations write are the header bit and the encoding of
`alignPass`'s output, and, when `alignPass` exposes `ALIGN` or `PACE`, the
declared run places exactly the pass schedule and its endpoint frontier is
exactly that key's head. -/
theorem align_word_physical (S : System 3 Label) (hS : S.glue = physics)
    (hτ : S.temperature = 1) (hstock : data.stock ⊆ S.tileSet) (hfor : data.Foreign S)
    (body : List Sym) (hb : ∀ s ∈ body, s ∈ alignAlphabet) (hph : PhRun ph0 body)
    (hfin : body.foldl phStep ph0 = phFin) (hadm : AdmRun alignStep alignAdm aq0 body)
    (out : List Sym) (k : Key)
    (hpass : alignPass (body ++ [Sym.E]) = (out, k)) (j : ℕ) (hj : kid k = some j)
    (st : S.State) (hcut : data.driver.PassCut S st alignS (true, false) (bitsF (body ++ [Sym.E]))) :
    (data.tableScan alignStart ((true, false) :: bitsF (body ++ [Sym.E]))).2 =
        true :: out.flatMap encF ∧
      ∃ fin, DeclRun S st (data.driver.passSchedule alignS ((true, false) :: bitsF (body ++ [Sym.E])))
          fin ∧ ∃ fr : EnabledFrontier S fin, fr.moves = {(pos 31 2 0, keyHead k)} := by
  obtain ⟨hw, hk⟩ := Data.wrapped_pass data alignStep alignAdm alignAlphabet align_scanCheck
    align_endCheck align_headerCheck (fun _ => rfl) body hb hph hfin hadm
  have hpass' : ((scan alignStep aq0 (body ++ [Sym.E])).1,
      alignKey (scan alignStep aq0 (body ++ [Sym.E])).2) = (out, k) := hpass
  simp only [Prod.mk.injEq] at hpass'
  obtain ⟨hout, hkey⟩ := hpass'
  rw [hout] at hw
  rw [hkey] at hk
  exact ⟨hw, pass_of_keyOK S hS hτ hstock hfor alignS _ k j hj hk st hcut⟩

/-- **The physical ALIGN pass from any code** (the general form of
`align_word_physical`, which is the case of the initial code after the header
bit).  From the table state `s0` coding the product state `(p, q)` (grammar
phase, ALIGN state), on the driver word `bitsF (body · E)` — `body` in the
ALIGN alphabet, accepted by the grammar from `p` into its final phase,
admissible for ALIGN from `q` — in every temperature-one system containing the
BF stock with foreign other tiles, from a pass cut: the stations write the
encoding of the scan's output, and when the key `alignKey` names has a
receiver the pass places exactly its schedule and hands off exactly its head. -/
theorem align_code_physical (S : System 3 Label) (hS : S.glue = physics)
    (hτ : S.temperature = 1) (hstock : data.stock ⊆ S.tileSet) (hfor : data.Foreign S)
    (p : Ph) (q : AState) (s0 : Fin data.n) (hc : lookupCode alignCodeS (p, q) = some s0.val)
    (body : List Sym) (hb : ∀ s ∈ body, s ∈ alignAlphabet) (hph : PhRun p body)
    (hfin : body.foldl phStep p = phFin) (hadm : AdmRun alignStep alignAdm q body)
    (σ : Bool × Bool) (w : List (Bool × Bool)) (hw : bitsF (body ++ [Sym.E]) = σ :: w)
    (k : Key) (hk : alignKey (scan alignStep q (body ++ [Sym.E])).2 = k) (j : ℕ)
    (hj : kid k = some j) (st : S.State) (hcut : data.driver.PassCut S st s0 σ w) :
    (data.tableScan s0 (σ :: w)).2 = (scan alignStep q (body ++ [Sym.E])).1.flatMap encF ∧
      ∃ fin, DeclRun S st (data.driver.passSchedule s0 (σ :: w)) fin ∧
        ∃ fr : EnabledFrontier S fin, fr.moves = {(pos 31 2 0, keyHead k)} := by
  obtain ⟨hwr, hkk⟩ := Data.wrapped_from data alignStep alignAdm alignAlphabet align_scanCheck
    align_endCheck (fun _ => rfl) p q s0.val hc body hb hph hfin hadm
  rw [hw] at hwr hkk
  rw [hk] at hkk
  exact ⟨hwr, pass_of_keyOK S hS hτ hstock hfor s0 w k j hj hkk st hcut⟩

/-- **The physical ALIGN pass on any framed carried word without `B†`**
(arbitrary `n`, arbitrary marks without `S*`): on the whole word, the stations
write the header bit and the encoding of `alignPass`'s output, and when the
key has a receiver the pass hands off exactly its head. -/
theorem align_render_physical (S : System 3 Label) (hS : S.glue = physics)
    (hτ : S.temperature = 1) (hstock : data.stock ⊆ S.tileSet) (hfor : data.Foreign S)
    (c : Content) (hc : Framed c) (mk : Marks) (hs : mk.sstar = none) (hdag : mk.bdag = none)
    (out : List Sym) (k : Key)
    (hpass : alignPass (render c mk) = (out, k)) (j : ℕ) (hj : kid k = some j) (st : S.State)
    (hcut : data.driver.PassCut S st alignS (true, false) (bitsF (render c mk))) :
    (data.tableScan alignStart ((true, false) :: bitsF (render c mk))).2 =
        true :: out.flatMap encF ∧
      ∃ fin, DeclRun S st (data.driver.passSchedule alignS
          ((true, false) :: bitsF (render c mk))) fin ∧
        ∃ fr : EnabledFrontier S fin, fr.moves = {(pos 31 2 0, keyHead k)} := by
  rw [render_eq_rowF] at hpass hcut ⊢
  obtain ⟨hph, hfin⟩ := render_phRun c hc mk hs
  exact align_word_physical S hS hτ hstock hfor _ (rowF_align c mk hs hdag) hph hfin
    (admRun_rowF_align c mk) _ k hpass j hj st hcut

/-- The stage words of the ALIGN/PACE phase carry no `S*`. -/
theorem stage_sstar (lv : ℕ × Fin 4) (j n i : ℕ) : (stage lv j n i).sstar = none := by
  unfold stage; split_ifs <;> rfl

/-- The stage words of the ALIGN part carry no `B†`. -/
theorem stage_bdag_align (lv : ℕ × Fin 4) (j n i : ℕ) (hi : i ≤ j) :
    (stage lv j n i).bdag = none := by
  simp [stage, hi, cursorMarks]

/-- One step of the cursor invariant: the post-SELECT pass `i` maps stage `i`
to stage `i + 1`. -/
theorem stage_step (c : Content) (hwf : c.WF) (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ c.n)
    (s : Fin 4) (j : ℕ) (hj : j < c.n) (i : ℕ) (hi : i ≤ c.n) :
    postSelectStep (render c (stage (p, s) j c.n i), stageKey j c.n i) =
      (render c (stage (p, s) j c.n (i + 1)), stageKey j c.n (i + 1)) := by
  have h1 := cursor_invariant c hwf p hp1 hpn s j hj i (by omega)
  have h2 := cursor_invariant c hwf p hp1 hpn s j hj (i + 1) (by omega)
  rw [Function.iterate_succ_apply', h1] at h2
  exact h2

/-- The keys along the ALIGN/PACE phase have receivers. -/
theorem kid_stageKey (j n i : ℕ) (hi : i ≤ n + 1) :
    kid (stageKey j n i) = some (if i ≤ j then keyALIGN else if i ≤ n then keyPACE else keyFUP) := by
  unfold stageKey
  split_ifs <;> rfl

/-- **The ALIGN passes of the ALIGN/PACE phase, physically, on the whole
carried word** (ROUND3 6.9; P10; R5 CB/P).  For every framed content with
`n ≥ 1`, every LIVE segment `(p, s)` of a real record, every selected ordinal
`j < n` and every `i ≤ j`: from a pass cut at the ALIGN start state on the
encoding of `render c (stage (p, s) j n i)`, the stations write the header bit
and the encoding of `render c (stage (i + 1))`, and the pass places exactly
its schedule and hands off exactly the head of `stageKey (i + 1)`: the ALIGN
head for `i < j`, the PACE head at FOUND (`i = j`). -/
theorem align_stage_physical (S : System 3 Label) (hS : S.glue = physics)
    (hτ : S.temperature = 1) (hstock : data.stock ⊆ S.tileSet) (hfor : data.Foreign S)
    (c : Content) (hc : Framed c) (hwf : c.WF) (p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ c.n)
    (s : Fin 4) (j : ℕ) (hj : j < c.n) (i : ℕ) (hi : i ≤ j) (st : S.State)
    (hcut : data.driver.PassCut S st alignS (true, false)
      (bitsF (render c (stage (p, s) j c.n i)))) :
    (data.tableScan alignStart
        ((true, false) :: bitsF (render c (stage (p, s) j c.n i)))).2 =
        true :: (render c (stage (p, s) j c.n (i + 1))).flatMap encF ∧
      ∃ fin, DeclRun S st (data.driver.passSchedule alignS
          ((true, false) :: bitsF (render c (stage (p, s) j c.n i)))) fin ∧
        ∃ fr : EnabledFrontier S fin,
          fr.moves = {(pos 31 2 0, keyHead (stageKey j c.n (i + 1)))} := by
  have hstep := stage_step c hwf p hp1 hpn s j hj i (by omega)
  have hkey : stageKey j c.n i = Key.ALIGN := by simp [stageKey, hi]
  rw [hkey] at hstep
  exact align_render_physical S hS hτ hstock hfor c hc _ (stage_sstar _ j c.n i)
    (stage_bdag_align _ j c.n i hi) _ _ hstep _ (kid_stageKey j c.n (i + 1) (by omega)) st hcut

end BF

#print axioms Data.wrapped_pass
#print axioms BF.align_word_physical
#print axioms BF.align_code_physical
#print axioms BF.align_render_physical
#print axioms BF.align_stage_physical

end Tile.Section4.Round3.PassDriverSelect
