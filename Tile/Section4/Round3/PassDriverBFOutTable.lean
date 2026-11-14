/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverBFTable

@[expose] public section


/-!
# The physical OUT pass on any certified BF table (P11/I2)

OUT is the pass in which the winner sides of the BF driver differ: the side-`d`
table writes `LIVE` on segment `turnSeg d k = (k - d) mod 4` of the `B†`
record (`CarriedWord.outStep d`, `b2.py` `out`), which is why the four sides
are four tables (`design-round5/cbp/bf_side_conjugacy.json`).  This module
proves, for every table that passes the OUT code checks, that the physical
OUT pass computes `CarriedWord.outPass d` on the whole carried word, and at
the end of the ALIGN/PACE phase computes `out_pass`: `LIVE` on
`outSide d k` of record `j + 1`, handing off the `bterm` (LIFT_1) head when
that segment has a takeable flag and exposing no live key otherwise (HALT).

## The finite OUT scan

`outStep d` is not finite-state as a word scan: its segment counter `seg`
grows along every run of `SEG`, and its digit value along every run of `D`.
The code table is therefore keyed by `outStepN d`, which is `outStep d` with

* `seg` clamped at `4` (`normO`): `outStep` compares `seg` only with
  `turnSeg d k < 4`, so the clamp is a bisimulation (`outStep_normO`);
* a count of the digits read, admissible only below `2` (`outAdm`): a carried
  word has exactly two digits (`countP_isD_render`), so every carried word is
  an admissible run (`admRun_rowF_out`).

`scan_outStepN` recovers `scan (outStep d)` from `scan (outStepN d)`.

## Main results

* `BFOutTable.out_render_physical` — on every framed carried word without
  `S*`: the stations write the header bit and the encoding of
  `(outPass d w).1`; if the key is `LIFT` the pass hands off exactly the
  `bterm` head; if it is `HALT` the last station is not live;
* `BFOutTable.out_stage_physical` — the same on the final word of the
  ALIGN/PACE phase, `render c (stage (p, s) j n (n + 1))`, with the output and
  the key given by `CarriedWord.out_pass`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverSelect

open Tile.ATAM Tile.Geometry Tile.Section4.Round3.PassDriverChoice
open Tile.Section4.Round3.CarriedWord
open Tile.Section4.Paper.SideEncoder (Mark)

deriving instance DecidableEq for Tile.Section4.Round3.CarriedWord.OState

/-! ## The finite OUT scan -/

/-- `seg` clamped at `4`. -/
def normO (q : OState) : OState := ⟨q.dig, q.insel, min q.seg 4, q.tgt, q.ok⟩

/-- Digit symbols. -/
def isD : Sym → Bool
  | Sym.D _ => true
  | _ => false

/-- **The finite OUT scan**: `outStep d` with a digit count and `seg` clamped
at `4`; `E` changes nothing. -/
def outStepN (d : Fin 4) (g : ℕ × OState) : Sym → Sym × (ℕ × OState)
  | Sym.E => (Sym.E, g)
  | s => ((outStep d g.2 s).1, (g.1 + (if isD s then 1 else 0), normO (outStep d g.2 s).2))

/-- A third digit is not admissible (`b2.py` `out`: `len(dbits) >= 2` is bad). -/
def outAdm (g : ℕ × OState) : Sym → Bool
  | Sym.D _ => decide (g.1 < 2)
  | _ => true

/-- The OUT key of the finite scan. -/
def outKeyN (g : ℕ × OState) : Key := outKey g.2

/-- The initial OUT state. -/
def oq0 : OState := ⟨0, false, 0, false, false⟩

/-- The initial state of the finite scan. -/
def oq0N : ℕ × OState := (0, oq0)

/-- The symbols an OUT pass reads: digits, all four headers, segment headers,
flags, and the auxiliary symbols. -/
def outAlphabet : List Sym :=
  [Sym.D false, Sym.D true, Sym.B false false, Sym.B false true, Sym.B true false,
    Sym.B true true, Sym.SEG false, Sym.SEG true] ++ flagAlphabet ++ auxAlphabet

theorem turnSeg_lt (d : Fin 4) (k : ℕ) : turnSeg d k < 4 := Nat.mod_lt _ (by norm_num)

/-- The clamp is a bisimulation of `outStep`: same output symbol. -/
theorem outStep_normO_fst (d : Fin 4) (q : OState) (s : Sym) :
    (outStep d (normO q) s).1 = (outStep d q s).1 := by
  obtain ⟨dig, insel, seg, tgt, ok⟩ := q
  have ht := turnSeg_lt d dig
  cases s with
  | SEG l =>
      rcases Nat.lt_or_ge seg 4 with h | h
      · have hm : min seg 4 = seg := Nat.min_eq_left h.le
        simp only [normO, hm]
      · have hm : min seg 4 = 4 := Nat.min_eq_right h
        have h4 : (4 : ℕ) ≠ turnSeg d dig := by omega
        have hs : seg ≠ turnSeg d dig := by omega
        simp [outStep, normO, hm, h4, hs]
  | _ => simp [outStep, normO]

/-- The clamp is a bisimulation of `outStep`: same clamped state. -/
theorem outStep_normO_snd (d : Fin 4) (q : OState) (s : Sym) :
    normO (outStep d (normO q) s).2 = normO (outStep d q s).2 := by
  obtain ⟨dig, insel, seg, tgt, ok⟩ := q
  have ht := turnSeg_lt d dig
  cases s with
  | SEG l =>
      rcases Nat.lt_or_ge seg 4 with h | h
      · have hm : min seg 4 = seg := Nat.min_eq_left h.le
        simp only [normO, hm]
      · have hm : min seg 4 = 4 := Nat.min_eq_right h
        have h4 : (4 : ℕ) ≠ turnSeg d dig := by omega
        have hs : seg ≠ turnSeg d dig := by omega
        simp only [outStep, normO, hm, h4, hs, OState.mk.injEq, decide_false, Bool.and_false,
          true_and, and_true]
        omega
  | B st dg => simp [outStep, normO]
  | _ => simp only [outStep, normO, OState.mk.injEq, true_and, and_true]; omega

theorem outStepN_eq (d : Fin 4) (n : ℕ) (q : OState) (s : Sym) :
    outStepN d (n, normO q) s =
      ((outStep d q s).1, (n + (if isD s then 1 else 0), normO (outStep d q s).2)) := by
  cases s with
  | E => simp [outStepN, outStep, isD]
  | _ => simp only [outStepN]; rw [outStep_normO_fst, outStep_normO_snd]

/-- **The finite scan computes `outStep`**: output, digit count, and the
clamped state. -/
theorem scan_outStepN (d : Fin 4) : ∀ (w : List Sym) (n : ℕ) (q : OState),
    scan (outStepN d) (n, normO q) w =
      ((scan (outStep d) q w).1, (n + w.countP isD, normO (scan (outStep d) q w).2))
  | [], n, q => by simp [scan]
  | s :: w, n, q => by
      have ih := scan_outStepN d w (n + (if isD s then 1 else 0)) (outStep d q s).2
      rw [scan_cons_eq (outStepN d) (outStepN_eq d n q s) ih]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      show n + (if isD s then 1 else 0) + w.countP isD = n + (s :: w).countP isD
      rw [List.countP_cons]
      generalize (if isD s = true then 1 else 0) = k
      omega

theorem normO_oq0 : normO oq0 = oq0 := rfl

/-- **At most two digits make an admissible OUT run.** -/
theorem admRun_out (d : Fin 4) : ∀ (w : List Sym) (g : ℕ × OState),
    g.1 + w.countP isD ≤ 2 → AdmRun (outStepN d) outAdm g w
  | [], _, _ => trivial
  | s :: w, g, h => by
      simp only [List.countP_cons] at h
      cases s with
      | D x =>
          simp only [isD, if_true] at h
          exact ⟨by simp [outAdm]; omega, admRun_out d w _ (by simp [outStepN, isD]; omega)⟩
      | E => exact ⟨rfl, admRun_out d w _ (by simpa [outStepN, isD] using h)⟩
      | _ => exact ⟨rfl, admRun_out d w _ (by simpa [outStepN, isD] using h)⟩

theorem isD_cbSyms (ss : Option ℕ) : ∀ (i : ℕ) (cb : List (List (Bool × Bool))),
    (cbSyms ss i cb).countP isD = 0
  | _, [] => by simp [cbSyms]
  | i, c :: cs => by
      simp only [cbSyms, List.countP_cons, List.countP_append, isD_cbSyms ss (i + 1) cs]
      simp [isD, List.countP_map, Function.comp_def]

theorem isD_recsFrom (c : Content) (mk : Marks) : ∀ (k r : ℕ), (recsFrom c mk r k).countP isD = 0
  | 0, r => by simp [recsFrom]
  | k + 1, r => by
      simp only [recsFrom, recSyms, List.countP_append, List.countP_cons, isD_recsFrom c mk k (r + 1)]
      have : (segsOf c mk.live mk.em mk.t r).countP isD = 0 :=
        List.countP_eq_zero.mpr fun x hx => by
          have := inSeg_segsOf c _ _ _ r x hx
          cases x <;> simp_all [InSeg, isD]
      simp [this, isD]

/-- **A carried word has exactly two digits.** -/
theorem countP_isD_render (c : Content) (mk : Marks) : (rowF c mk).countP isD = 2 := by
  simp only [rowF, preSyms, List.countP_append, List.countP_cons, isD_cbSyms, isD_recsFrom,
    List.countP_nil]
  simp [isD, List.countP_map, Function.comp_def]

/-- **Every carried word is an admissible OUT run.** -/
theorem admRun_rowF_out (d : Fin 4) (c : Content) (mk : Marks) :
    AdmRun (outStepN d) outAdm oq0N (rowF c mk) :=
  admRun_out d _ _ (by rw [countP_isD_render]; rfl)

/-- Every symbol of a carried word without `S*` is in the OUT alphabet. -/
theorem rowF_out (c : Content) (mk : Marks) (hs : mk.sstar = none) :
    ∀ x ∈ rowF c mk, x ∈ outAlphabet := by
  apply rowF_mem outAlphabet c mk hs
  · intro x; cases x <;> simp [outAlphabet]
  · intro x hx; simp [outAlphabet, hx]
  · intro st r; cases st <;> cases decide (mk.bdag = some r) <;> simp [outAlphabet]
  · intro x hx
    cases x with
    | SEG l => cases l <;> simp [outAlphabet]
    | flag m e t => simp [outAlphabet, flag_mem m e t]
    | _ => simp [InSeg] at hx

/-- The receiver of an OUT key: `LIFT` is the physical `bterm` (LIFT_1) key;
`HALT` has none. -/
def kidOut (b : ℕ) : Key → Option ℕ
  | Key.LIFT => some b
  | _ => none

/-- The generated OUT code list with `ℕ × OState` keys. -/
def outCodeOf (l : List ((ℕ × ℕ × Bool) × (ℕ × ℕ × Bool × ℕ × Bool × Bool) × ℕ)) :
    List ((Ph × (ℕ × OState)) × ℕ) :=
  l.map fun x => ((x.1, (x.2.1.1, ⟨x.2.1.2.1, x.2.1.2.2.1, x.2.1.2.2.2.1, x.2.1.2.2.2.2.1,
    x.2.1.2.2.2.2.2⟩)), x.2.2)

/-- **A certified OUT table**: a certified BF table with a winner side, an OUT
start state and a live `bterm` key, whose OUT code table passes the symbol,
end and header checks for the finite OUT scan of that side. -/
structure BFOutTable where
  /-- the certified BF table (its data carries the OUT rows) -/
  base : BFTable
  /-- the winner side of the table -/
  side : Fin 4
  outStart : ℕ
  keyBterm : ℕ
  outCode : List ((ℕ × ℕ × Bool) × (ℕ × ℕ × Bool × ℕ × Bool × Bool) × ℕ)
  out_scan : base.data.scanCheckB (gstep (outStepN side)) (admG outAdm) outAlphabet
    (outCodeOf outCode) = true
  out_end : base.data.endScanCheckB (keyG outKeyN) (kidOut keyBterm) (outCodeOf outCode) = true
  out_header : base.data.headerScanCheckB (outCodeOf outCode) outStart (ph0, oq0N) = true
  out_start : outStart < base.data.n
  live : keyBterm ∈ base.data.liveKeys

namespace BFOutTable

variable (T : BFOutTable)

/-- The OUT start state. -/
def outS : Fin T.base.data.n := ⟨T.outStart, T.out_start⟩

/-- **The table computes `outPass`** on the whole carried word: the written
bits, and the reset key matched against `kidOut`. -/
theorem out_table (c : Content) (hc : Framed c) (mk : Marks) (hs : mk.sstar = none) :
    (T.base.data.tableScan T.outStart ((true, false) :: bitsF (render c mk))).2 =
        true :: (outPass T.side (render c mk)).1.flatMap encF ∧
      T.base.data.keyOK (kidOut T.keyBterm) (outPass T.side (render c mk)).2
        (T.base.data.keyOf (Data.tableRun T.base.data T.outStart
          ((true, false) :: bitsF (render c mk)))) = true := by
  rw [render_eq_rowF]
  obtain ⟨hph, hfin⟩ := render_phRun c hc mk hs
  obtain ⟨hw, hk⟩ := Data.wrapped_pass T.base.data (outStepN T.side) outAdm outAlphabet
    T.out_scan T.out_end T.out_header (fun _ => rfl) (rowF c mk) (rowF_out c mk hs) hph hfin
    (admRun_rowF_out T.side c mk)
  have hsc := scan_outStepN T.side (rowF c mk ++ [Sym.E]) 0 oq0
  rw [normO_oq0] at hsc
  have hsc' : scan (outStepN T.side) oq0N (rowF c mk ++ [Sym.E]) = _ := hsc
  rw [hsc'] at hw hk
  exact ⟨hw, hk⟩

/-- **The physical OUT pass from any code** (the general form, used by the
seeded fixtures): from the table state `s0` coding the product state
`(p, g)`, on the driver word `bitsF (body · E)` — `body` in the OUT alphabet,
accepted by the grammar from `p` into its final phase, admissible from `g` —
if the scan's key is `LIFT`, then from a pass cut the stations write the
encoding of the scan's output and the pass hands off exactly the `bterm`
(LIFT_1) head. -/
theorem out_code_physical (S : System 3 Label) (hS : S.glue = physics)
    (hτ : S.temperature = 1) (hstock : T.base.data.stock ⊆ S.tileSet)
    (hfor : T.base.data.Foreign S) (p : Ph) (g : ℕ × OState) (s0 : Fin T.base.data.n)
    (hc : lookupCode (outCodeOf T.outCode) (p, g) = some s0.val)
    (body : List Sym) (hb : ∀ s ∈ body, s ∈ outAlphabet) (hph : PhRun p body)
    (hfin : body.foldl phStep p = phFin) (hadm : AdmRun (outStepN T.side) outAdm g body)
    (σ : Bool × Bool) (w : List (Bool × Bool)) (hw : bitsF (body ++ [Sym.E]) = σ :: w)
    (hk : outKeyN (scan (outStepN T.side) g (body ++ [Sym.E])).2 = Key.LIFT)
    (st : S.State) (hcut : T.base.data.driver.PassCut S st s0 σ w) :
    (T.base.data.tableScan s0 (σ :: w)).2 =
        (scan (outStepN T.side) g (body ++ [Sym.E])).1.flatMap encF ∧
      ∃ fin, DeclRun S st (T.base.data.driver.passSchedule s0 (σ :: w)) fin ∧
        ∃ fr : EnabledFrontier S fin,
          fr.moves = {(pos 31 2 0, T.base.data.head T.keyBterm)} := by
  obtain ⟨hwr, hkk⟩ := Data.wrapped_from T.base.data (outStepN T.side) outAdm outAlphabet
    T.out_scan T.out_end (fun _ => rfl) p g s0.val hc body hb hph hfin hadm
  rw [hw] at hwr hkk
  rw [hk] at hkk
  have hkey : T.base.data.keyOf (Data.tableRun T.base.data s0 (σ :: w)) = T.keyBterm := by
    simpa [Data.keyOK, kidOut] using hkk
  have hlive : T.base.data.driver.live (T.base.data.driver.lastStation s0 σ w).1
      (T.base.data.driver.lastStation s0 σ w).2 = true := by
    rw [Data.live_last_iff T.base.wf, hkey]; exact T.live
  obtain ⟨fin, hrun, fr, hfr⟩ :=
    Data.select_pass T.base.wf S hS hτ hstock hfor _ s0 _ st hlive hcut
  refine ⟨hwr, fin, hrun, fr, ?_⟩
  rw [hfr, Data.finalExit_eq T.base.wf, hkey]

/-- **The physical OUT pass on any framed carried word without `S*`** (ROUND3
6.10 as amended by R4 X-5; R5 CB/P).  From a pass cut at the OUT start state on
the header bit and the encoding of the word, the stations write the header bit
and the encoding of `outPass d`'s output; when `outPass` exposes `LIFT` the
pass places exactly its schedule and hands off exactly the `bterm` (LIFT_1)
head; when it exposes `HALT` the last station is not live. -/
theorem out_render_physical (S : System 3 Label) (hS : S.glue = physics)
    (hτ : S.temperature = 1) (hstock : T.base.data.stock ⊆ S.tileSet)
    (hfor : T.base.data.Foreign S) (c : Content) (hc : Framed c) (mk : Marks)
    (hs : mk.sstar = none) (st : S.State)
    (hcut : T.base.data.driver.PassCut S st T.outS (true, false) (bitsF (render c mk))) :
    (T.base.data.tableScan T.outStart ((true, false) :: bitsF (render c mk))).2 =
        true :: (outPass T.side (render c mk)).1.flatMap encF ∧
      ((outPass T.side (render c mk)).2 = Key.LIFT →
        ∃ fin, DeclRun S st (T.base.data.driver.passSchedule T.outS
            ((true, false) :: bitsF (render c mk))) fin ∧
          ∃ fr : EnabledFrontier S fin,
            fr.moves = {(pos 31 2 0, T.base.data.head T.keyBterm)}) ∧
      ((outPass T.side (render c mk)).2 = Key.HALT →
        T.base.data.driver.live (T.base.data.driver.lastStation T.outS (true, false)
          (bitsF (render c mk))).1
          (T.base.data.driver.lastStation T.outS (true, false) (bitsF (render c mk))).2 = false) := by
  obtain ⟨hw, hk⟩ := T.out_table c hc mk hs
  refine ⟨hw, fun hL => ?_, fun hH => ?_⟩
  · rw [hL] at hk
    have hk' : T.base.data.keyOf (Data.tableRun T.base.data T.outStart
        ((true, false) :: bitsF (render c mk))) = T.keyBterm := by
      simpa [Data.keyOK, kidOut] using hk
    have hkey : T.base.data.keyOf (Data.tableRun T.base.data T.outS
        ((true, false) :: bitsF (render c mk))) = T.keyBterm := hk'
    have hlive : T.base.data.driver.live (T.base.data.driver.lastStation T.outS (true, false)
        (bitsF (render c mk))).1 (T.base.data.driver.lastStation T.outS (true, false)
        (bitsF (render c mk))).2 = true := by
      rw [Data.live_last_iff T.base.wf, hkey]; exact T.live
    obtain ⟨fin, hrun, fr, hfr⟩ :=
      Data.select_pass T.base.wf S hS hτ hstock hfor _ T.outS _ st hlive hcut
    refine ⟨fin, hrun, fr, ?_⟩
    rw [hfr, Data.finalExit_eq T.base.wf, hkey]
  · rw [hH] at hk
    have hk' : T.base.data.keyOf (Data.tableRun T.base.data T.outStart
        ((true, false) :: bitsF (render c mk))) ∉ T.base.data.liveKeys := by
      simpa [Data.keyOK, kidOut] using hk
    have hnl : T.base.data.keyOf (Data.tableRun T.base.data T.outS
        ((true, false) :: bitsF (render c mk))) ∉ T.base.data.liveKeys := hk'
    cases hl : T.base.data.driver.live (T.base.data.driver.lastStation T.outS (true, false)
        (bitsF (render c mk))).1 (T.base.data.driver.lastStation T.outS (true, false)
        (bitsF (render c mk))).2
    · rfl
    · rw [Data.live_last_iff T.base.wf] at hl
      exact absurd hl hnl

/-- **The OUT pass after the ALIGN/PACE phase, physically** (ROUND3 6.10, R4
X-5; P10/P11; R5 CB/P).  For every framed content, LIVE segment `lv`, selected
ordinal `j < n`: from a pass cut at the OUT start state on the final word of
the phase `render c (stage lv j n (n + 1))` (whose `B†` is on record `j + 1`),
the stations write the header bit and `render c (outMarks d c (j + 1))` —
`LIVE` on segment `turnSeg d k` of record `j + 1`, no other mark — and if that
segment has a takeable flag the pass hands off exactly the `bterm` (LIFT_1)
head, otherwise its last station is not live (HALT). -/
theorem out_stage_physical (S : System 3 Label) (hS : S.glue = physics)
    (hτ : S.temperature = 1) (hstock : T.base.data.stock ⊆ S.tileSet)
    (hfor : T.base.data.Foreign S) (c : Content) (hc : Framed c) (lv : ℕ × Fin 4) (j : ℕ)
    (hj : j < c.n) (st : S.State)
    (hcut : T.base.data.driver.PassCut S st T.outS (true, false)
      (bitsF (render c (stage lv j c.n (c.n + 1))))) :
    (T.base.data.tableScan T.outStart
        ((true, false) :: bitsF (render c (stage lv j c.n (c.n + 1))))).2 =
        true :: (render c (outMarks T.side c (j + 1))).flatMap encF ∧
      ((c.tab (j + 1) (outSide T.side (digVal c.dig))).any (fun x => decide (x ≠ Mark.n)) = true →
        ∃ fin, DeclRun S st (T.base.data.driver.passSchedule T.outS
            ((true, false) :: bitsF (render c (stage lv j c.n (c.n + 1))))) fin ∧
          ∃ fr : EnabledFrontier S fin,
            fr.moves = {(pos 31 2 0, T.base.data.head T.keyBterm)}) ∧
      ((c.tab (j + 1) (outSide T.side (digVal c.dig))).any (fun x => decide (x ≠ Mark.n)) = false →
        T.base.data.driver.live (T.base.data.driver.lastStation T.outS (true, false)
          (bitsF (render c (stage lv j c.n (c.n + 1))))).1
          (T.base.data.driver.lastStation T.outS (true, false)
            (bitsF (render c (stage lv j c.n (c.n + 1))))).2 = false) := by
  have hdag : (stage lv j c.n (c.n + 1)).bdag = some (j + 1) := by
    simp [stage, cursorMarks, show ¬ c.n + 1 ≤ j by omega, show ¬ c.n = j by omega]
  have hop := out_pass c T.side (stage lv j c.n (c.n + 1)) (j + 1) (by omega) (by omega) hdag
  obtain ⟨hw, hL, hH⟩ := T.out_render_physical S hS hτ hstock hfor c hc _
    (BF.stage_sstar lv j c.n (c.n + 1)) st hcut
  rw [hop] at hw hL hH
  refine ⟨hw, fun h => hL (by rw [h]; rfl), fun h => hH (by rw [h]; rfl)⟩

end BFOutTable

end Tile.Section4.Round3.PassDriverSelect

#print axioms Tile.Section4.Round3.PassDriverSelect.scan_outStepN
#print axioms Tile.Section4.Round3.PassDriverSelect.admRun_rowF_out
#print axioms Tile.Section4.Round3.PassDriverSelect.BFOutTable.out_code_physical
#print axioms Tile.Section4.Round3.PassDriverSelect.BFOutTable.out_render_physical
#print axioms Tile.Section4.Round3.PassDriverSelect.BFOutTable.out_stage_physical
