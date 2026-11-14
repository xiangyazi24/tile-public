/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5TakePrimeRecognition
public import Tile.Section4.Round3.R5SelectPayload
public import Tile.Section4.Round3.R5SelectSiteIndex
public import Tile.Section4.Round3.CarriedWordSelection

@[expose] public section


/-!
# A semantic SELECT TAKE selects a binding-set candidate at its own site

`docs/r5-m1m2-proof.md` §3.2 (O3): on the canonical SELECT row of a code content with LIVE
mark `(p, s)`, every legal semantic SELECT prefix whose current event is a TAKE takes a
flag of the LIVE segment `(p, s)`.  If that flag has ordinal `j`, its mark is `y` or `f`,
so `tileAt j` lies in the binding set of `recTile p` across `segDir s`; and the TAKE bit
is the station bit `siteBit n W k` of site `k = 4n(p-1) + ns + j`, whose positional
candidate `cand d k` is exactly `tileAt j`.

* `stp_append`: a semantic TAKE prefix of `l₁ ++ l₂` lies in `l₁` or after a legal run
  of `l₁`;
* `no_take_dead`, `no_take_guarded`: no TAKE before the LIVE segment (SELECT is not live)
  and none after it (the next segment/record header ends LIVE, the tail has no flag);
* `stp_flags`: a TAKE inside a flag list is at a `y`/`f` flag, at bit `6j + 5`;
* `render_take`, `take_candidate`: the statements above on the rendered word and on the
  canonical row; `encodes_take_candidate`: the same for every `CanonicalTakePrefix` of a
  word that `Encodes` the row.

No schedule, completion or global action sequence is assumed: each symbol keeps its own
legal action (`SemanticTakePrefix`).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarSelectTake

open Tile.Geometry Tile.Simulation
open Tile.Section4.Paper
open Tile.Section4.Paper.SideEncoder (Mark TargetTile tileAt bindingSet)
open Tile.Section4.Paper.SelectionAutomaton (Act)
open Tile.Section4.Round3.CarriedWord
open Tile.Section4.Round3.PassDriverSelect (encF enc sig rowF render_eq_rowF Framed)
open Tile.Section4.Round3.SelectPrefixEffect (semanticTake)
open Tile.Section4.Round3.R5TakePrimeRecognition (SemanticTakePrefix HselTakePrefix
  CanonicalTakePrefix)
open Tile.Section4.Round3.R5SelectSiteIndex (bits bits_cons bits_append bits_nil len_cbSyms
  len_recsFrom recsFrom_split len_segSyms)

/-! ## 1. Legal runs and the append split -/

/-- A legal SELECT run over a symbol list, each symbol with its own action. -/
inductive Run : SState → List Sym → SState → Prop
  | nil (q : SState) : Run q [] q
  | cons (q : SState) (s : Sym) (rest : List Sym) (a : Act) (s' : Sym) (q₁ q₂ : SState)
      (step : selectStep (fun _ => a) q s = some (s', q₁)) (tail : Run q₁ rest q₂) :
      Run q (s :: rest) q₂

/-- A semantic TAKE prefix of `l₁ ++ l₂` is one of `l₁`, or follows a legal run of all
of `l₁`, consuming its bits first. -/
theorem stp_append : ∀ (l₁ l₂ : List Sym) (q : SState) (i o e : List Bool),
    SemanticTakePrefix q (l₁ ++ l₂) i o e →
    SemanticTakePrefix q l₁ i o e ∨
      ∃ (q' : SState) (i' o' e' : List Bool), Run q l₁ q' ∧
        SemanticTakePrefix q' l₂ i' o' e' ∧ i = bits l₁ ++ i'
  | [], _, q, i, o, e, h => Or.inr ⟨q, i, o, e, .nil q, h, rfl⟩
  | x :: l₁, l₂, q, i, o, e, h => by
      rw [List.cons_append] at h
      cases h with
      | here _ _ _ a s' q' hk step take =>
          exact Or.inl (.here q x l₁ a s' q' hk step take)
      | next _ _ _ a s' q' input out events step tail =>
          rcases stp_append l₁ l₂ q' input out events tail with h1 |
              ⟨q'', i', o', e', hrun, h2, hi⟩
          · exact Or.inl (.next q x l₁ a s' q' input out events step h1)
          · refine Or.inr ⟨q'', i', o', e', .cons q x l₁ a s' q' q'' step hrun, h2, ?_⟩
            rw [hi, bits_cons, List.append_assoc]

/-! ## 2. No TAKE outside the LIVE segment -/

theorem semanticTake_dead {q : SState} (hq : q.live = false) (x : Sym) (a : Act) :
    semanticTake (sig q) x a = false := by
  simp [semanticTake, sig, hq]

theorem semanticTake_nonflag (g : Bool × Bool × Bool × Bool) (x : Sym)
    (hx : ∀ m e t, x ≠ Sym.flag m e t) (a : Act) : semanticTake g x a = false := by
  cases x with
  | flag m e t => exact absurd rfl (hx m e t)
  | _ => simp [semanticTake]

/-- A dead SELECT stays dead on every symbol other than `SEG true`. -/
theorem step_dead {q : SState} {x : Sym} {a : Act} {x' : Sym} {q' : SState}
    (hq : q.live = false) (hx : x ≠ Sym.SEG true)
    (h : selectStep (fun _ => a) q x = some (x', q')) : q'.live = false := by
  cases x with
  | B st dg =>
      simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
  | SEG l =>
      cases l with
      | false =>
          simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.2]
      | true => exact absurd rfl hx
  | flag m e t =>
      simp only [selectStep, hq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq] at h
      rw [← h.2]; exact hq
  | _ =>
      simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact hq

/-- **No TAKE while SELECT is dead**, on a list without `SEG true`. -/
theorem no_take_dead : ∀ (l : List Sym) (q : SState) (i o e : List Bool),
    (∀ x ∈ l, x ≠ Sym.SEG true) → q.live = false → ¬ SemanticTakePrefix q l i o e
  | [], _, _, _, _, _, _, h => by cases h
  | x :: l, q, i, o, e, hl, hq, h => by
      cases h with
      | here _ _ _ a s' q' hk step take =>
          rw [semanticTake_dead hq] at take
          exact absurd take (by simp)
      | next _ _ _ a s' q' input out events step tail =>
          exact no_take_dead l q' input out events (fun y hy => hl y (List.mem_cons_of_mem x hy))
            (step_dead hq (hl x List.mem_cons_self) step) tail

theorem run_dead : ∀ (l : List Sym) (q q' : SState),
    (∀ x ∈ l, x ≠ Sym.SEG true) → q.live = false → Run q l q' → q'.live = false
  | [], _, _, _, hq, h => by cases h; exact hq
  | x :: l, _, _, hl, hq, h => by
      cases h with
      | cons _ _ _ a s' q₁ _ step tail =>
          exact run_dead l q₁ _ (fun y hy => hl y (List.mem_cons_of_mem x hy))
            (step_dead hq (hl x List.mem_cons_self) step) tail

/-- Symbols ending a LIVE segment: a record header or a segment header. -/
def Killer : Sym → Prop
  | .B _ _ => True
  | .SEG _ => True
  | _ => False

/-- Symbols SELECT copies with its state unchanged. -/
def Inert : Sym → Prop
  | .S _ => True
  | .P _ => True
  | .E => True
  | .D _ => True
  | .cnt _ _ => True
  | _ => False

/-- Every flag of the list is preceded by a segment or record header. -/
inductive Guarded : List Sym → Prop
  | nil : Guarded []
  | kill (x : Sym) (l : List Sym) (hx : Killer x) : Guarded (x :: l)
  | skip (x : Sym) (l : List Sym) (hx : Inert x) (tail : Guarded l) : Guarded (x :: l)

theorem killer_nonflag {x : Sym} (hx : Killer x) : ∀ m e t, x ≠ Sym.flag m e t := by
  intro m e t h; subst h; exact hx

theorem inert_nonflag {x : Sym} (hx : Inert x) : ∀ m e t, x ≠ Sym.flag m e t := by
  intro m e t h; subst h; exact hx

theorem step_killer {q : SState} {x : Sym} {a : Act} {x' : Sym} {q' : SState}
    (hk : Killer x) (hx : x ≠ Sym.SEG true)
    (h : selectStep (fun _ => a) q x = some (x', q')) : q'.live = false := by
  cases x with
  | B st dg =>
      simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
  | SEG l =>
      cases l with
      | false =>
          simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.2]
      | true => exact absurd rfl hx
  | _ => exact hk.elim

theorem step_inert {q : SState} {x : Sym} {a : Act} {x' : Sym} {q' : SState}
    (hi : Inert x) (h : selectStep (fun _ => a) q x = some (x', q')) : q' = q := by
  cases x with
  | S _ | P _ | E | D _ | cnt _ _ =>
      simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
      exact h.2.symm
  | _ => exact hi.elim

/-- **No TAKE on a guarded list without `SEG true`**, from any SELECT state. -/
theorem no_take_guarded : ∀ (l : List Sym), Guarded l → ∀ (q : SState) (i o e : List Bool),
    (∀ x ∈ l, x ≠ Sym.SEG true) → ¬ SemanticTakePrefix q l i o e := by
  intro l hg
  induction hg with
  | nil => intro q i o e _ h; cases h
  | kill x l hx =>
      intro q i o e hl h
      cases h with
      | here _ _ _ a s' q' hk step take =>
          rw [semanticTake_nonflag _ x (killer_nonflag hx)] at take
          exact absurd take (by simp)
      | next _ _ _ a s' q' input out events step tail =>
          exact no_take_dead l q' input out events (fun y hy => hl y (List.mem_cons_of_mem x hy))
            (step_killer hx (hl x List.mem_cons_self) step) tail
  | skip x l hx _ ih =>
      intro q i o e hl h
      cases h with
      | here _ _ _ a s' q' hk step take =>
          rw [semanticTake_nonflag _ x (inert_nonflag hx)] at take
          exact absurd take (by simp)
      | next _ _ _ a s' q' input out events step tail =>
          exact ih q' input out events (fun y hy => hl y (List.mem_cons_of_mem x hy)) tail

/-! ## 3. A TAKE inside the LIVE flags -/

/-- **A TAKE inside a flag list** is at a `y` or `f` flag of list index `j`, after
`6j + 5` bits. -/
theorem stp_flags : ∀ (ms : List Mark) (i : ℕ) (q : SState) (inp o e : List Bool),
    SemanticTakePrefix q (flagSyms true none none i ms) inp o e →
    ∃ j, j < ms.length ∧ inp.length = 6 * j + 5 ∧
      (ms[j]? = some Mark.y ∨ ms[j]? = some Mark.f)
  | [], _, _, _, _, _, h => by simp only [flagSyms] at h; cases h
  | m :: ms, i, q, inp, o, e, h => by
      simp only [flagSyms] at h
      cases h with
      | here _ _ _ a s' q' hk step take =>
          obtain ⟨-, -, -, m', em, t, hflag, hm⟩ :=
            (R5TakePrimeRecognition.semanticTake_spec _ _ _).mp take
          simp only [Sym.flag.injEq] at hflag
          refine ⟨0, by simp, ?_, ?_⟩
          · simp [encF, enc]
          · rw [hflag.1]; simpa using hm
      | next _ _ _ a s' q' input out events step tail =>
          obtain ⟨j, hj, hlen, hm⟩ := stp_flags ms (i + 1) q' input out events tail
          refine ⟨j + 1, by simp; omega, ?_, by simpa using hm⟩
          rw [List.length_append, hlen]
          simp [encF, enc]
          omega

/-! ## 4. The rendered word around its LIVE segment -/

theorem guarded_postSyms (c : Content) : Guarded (postSyms c) := by
  unfold postSyms
  refine .skip _ _ trivial ?_
  induction c.probe with
  | nil => exact .skip _ _ trivial (.skip _ _ trivial .nil)
  | cons b l ih => exact .skip _ _ trivial ih

/-- The LIVE segment of a rendered word, with the bit length of everything before its
`SEG` and a guarded remainder. -/
theorem render_live_split (c : Content) (hwf : c.WF) (w : ℕ) (hcb : c.cb.length = 15)
    (hw : ∀ x ∈ c.cb, x.length = w) (mk : Marks) (p : ℕ) (hp : 1 ≤ p ∧ p ≤ c.n) (s : Fin 4)
    (hlive : mk.live = some (p, s)) :
    ∃ A R, render c mk = A ++ Sym.SEG true :: (flagSyms true mk.em mk.t 0 (c.tab p s) ++ R) ∧
      (bits A).length + 6 =
        126 + 180 * w + (p - 1) * (30 + 24 * c.n) + s.val * (6 + 6 * c.n) ∧
      Guarded R := by
  have hl : ∀ s', (bits (segSyms c mk.live mk.em mk.t p s')).length = 6 + 6 * c.n := fun s' => by
    rw [len_segSyms, hwf p s' hp.1 hp.2]
  have hsplit : recsFrom c mk 1 c.n =
      recsFrom c mk 1 (p - 1) ++ (recSyms c mk p ++ recsFrom c mk (p + 1) (c.n - p)) := by
    have h1 := recsFrom_split c mk (p - 1) 1 (c.n - p + 1)
    rw [show p - 1 + (c.n - p + 1) = c.n by omega, show 1 + (p - 1) = p by omega] at h1
    rw [h1, recsFrom]
  have hseg : segSyms c mk.live mk.em mk.t p s =
      Sym.SEG true :: flagSyms true mk.em mk.t 0 (c.tab p s) := by
    simp [segSyms, hlive]
  have hrest : Guarded (recsFrom c mk (p + 1) (c.n - p) ++ postSyms c) := by
    cases hk : c.n - p with
    | zero => simpa [recsFrom] using guarded_postSyms c
    | succ k => simp only [recsFrom, recSyms, List.cons_append, List.append_assoc]; exact .kill _ _ trivial
  have key : ∀ X Y : List Sym,
      segsOf c mk.live mk.em mk.t p = X ++ segSyms c mk.live mk.em mk.t p s ++ Y →
      (bits X).length = s.val * (6 + 6 * c.n) →
      Guarded (Y ++ recsFrom c mk (p + 1) (c.n - p) ++ postSyms c) →
      ∃ A R, render c mk = A ++ Sym.SEG true :: (flagSyms true mk.em mk.t 0 (c.tab p s) ++ R) ∧
        (bits A).length + 6 =
          126 + 180 * w + (p - 1) * (30 + 24 * c.n) + s.val * (6 + 6 * c.n) ∧
        Guarded R := by
    intro X Y hXY hX hY
    refine ⟨preSyms c mk ++ [Sym.B (decide (mk.bstar = some 0)) (decide (mk.bdag = some 0))] ++
        recsFrom c mk 1 (p - 1) ++ [Sym.B (decide (mk.bstar = some p)) (decide (mk.bdag = some p))] ++
        X, Y ++ recsFrom c mk (p + 1) (c.n - p) ++ postSyms c, ?_, ?_, hY⟩
    · rw [render, hsplit, recSyms, hXY, hseg]
      simp [List.append_assoc]
    · simp only [bits_append, List.length_append, hX,
        len_recsFrom c hwf mk (p - 1) 1 le_rfl (by omega), preSyms,
        len_cbSyms mk.sstar w 0 c.cb hw, hcb]
      simp [bits, encF, enc]
      ring
  fin_cases s
  · refine key [] (segSyms c mk.live mk.em mk.t p 1 ++ segSyms c mk.live mk.em mk.t p 2 ++
      segSyms c mk.live mk.em mk.t p 3) (by simp [segsOf, List.append_assoc]) (by simp) ?_
    simp only [segSyms, List.cons_append]; exact .kill _ _ trivial
  · refine key (segSyms c mk.live mk.em mk.t p 0) (segSyms c mk.live mk.em mk.t p 2 ++
      segSyms c mk.live mk.em mk.t p 3) (by simp [segsOf, List.append_assoc]) (by simp [hl]) ?_
    simp only [segSyms, List.cons_append]; exact .kill _ _ trivial
  · refine key (segSyms c mk.live mk.em mk.t p 0 ++ segSyms c mk.live mk.em mk.t p 1)
      (segSyms c mk.live mk.em mk.t p 3) (by simp [segsOf, List.append_assoc])
      (by simp [bits_append, hl]; ring) ?_
    simp only [segSyms, List.cons_append]; exact .kill _ _ trivial
  · refine key (segSyms c mk.live mk.em mk.t p 0 ++ segSyms c mk.live mk.em mk.t p 1 ++
      segSyms c mk.live mk.em mk.t p 2) [] (by simp [segsOf, List.append_assoc])
      (by simp [bits_append, hl]; ring) ?_
    simpa using hrest

/-! ## 5. The TAKE on the rendered word and on the canonical row -/

/-- **A semantic TAKE on a rendered word with LIVE `(p, s)`** is at a `y`/`f` flag of
ordinal `j` of segment `(p, s)`, after exactly the bits before that flag plus five. -/
theorem render_take (c : Content) (hwf : c.WF) (w : ℕ) (hcb : c.cb.length = 15)
    (hw : ∀ x ∈ c.cb, x.length = w) (mk : Marks) (p : ℕ) (hp : 1 ≤ p ∧ p ≤ c.n) (s : Fin 4)
    (hlive : mk.live = some (p, s)) (hem : mk.em = none) (ht : mk.t = none)
    (inp o e : List Bool)
    (h : SemanticTakePrefix PassDriverSelect.Data.q0 (render c mk) inp o e) :
    ∃ j, j < c.n ∧
      inp.length = 126 + 180 * w + (p - 1) * (30 + 24 * c.n) + s.val * (6 + 6 * c.n) +
        6 * j + 5 ∧
      ((c.tab p s)[j]? = some Mark.y ∨ (c.tab p s)[j]? = some Mark.f) := by
  obtain ⟨A, R, hAR, hA, hR⟩ := render_live_split c hwf w hcb hw mk p hp s hlive
  have hcount := render_count_live c mk p s hlive hp.1 hp.2
  rw [hAR] at h hcount
  rw [hem, ht] at h
  simp only [List.count_append, List.count_cons, count_live_flagSyms, beq_self_eq_true,
    if_true] at hcount
  have hA0 : ∀ x ∈ A, x ≠ Sym.SEG true := fun x hx hxe =>
    by subst hxe; have := List.count_pos_iff.mpr hx; omega
  have hR0 : ∀ x ∈ R, x ≠ Sym.SEG true := fun x hx hxe =>
    by subst hxe; have := List.count_pos_iff.mpr hx; omega
  rcases stp_append A _ _ inp o e h with h1 | ⟨q', i', o', e', hrun, h2, hi⟩
  · exact absurd h1 (no_take_dead A _ inp o e hA0 rfl)
  · cases h2 with
    | here _ _ _ a s' q'' hk step take =>
        rw [semanticTake_nonflag _ _ (fun m e t h => by cases h)] at take
        exact absurd take (by simp)
    | next _ _ _ a s' q'' input out events step tail =>
        rcases stp_append _ R q'' input out events tail with h3 | ⟨q₃, i₃, o₃, e₃, -, h4, -⟩
        · obtain ⟨j, hj, hlen, hm⟩ := stp_flags (c.tab p s) 0 q'' input out events h3
          refine ⟨j, by rw [hwf p s hp.1 hp.2] at hj; exact hj, ?_, hm⟩
          rw [hi, List.length_append, List.length_append, hlen]
          have h6 : (encF (Sym.SEG true)).length = 6 := rfl
          rw [h6]
          omega
        · exact absurd h4 (no_take_guarded R hR q₃ i₃ o₃ e₃ hR0)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

/-- **The canonical-row TAKE site and candidate.**  A semantic TAKE prefix of the SELECT
row of a framed code content with LIVE `(p, s)` ends at the station bit `siteBit n W k`
of an in-range site `k`, whose positional candidate is a tile of the binding set of the
record's tile across `segDir s`. -/
theorem take_candidate (W : ℕ) (dig : Bool × Bool) (cb : List (List (Bool × Bool)))
    (probe : List Bool) (hfr : Framed (CarriedWordSelection.codeContent code hcode dig cb probe))
    (hw : ∀ x ∈ cb, x.length = W) (p : ℕ) (hp : 1 ≤ p ∧ p ≤ code.tiles.length) (s : Fin 4)
    (d : Fin 4) (input out events : List Bool)
    (h : HselTakePrefix (rowF (CarriedWordSelection.codeContent code hcode dig cb probe)
      (selInMarks (p, s))) input out events) :
    ∃ k, k < R5SelectSites.siteCount code.tiles.length ∧
      input.length = R5SelectSites.siteBit code.tiles.length W k + 1 ∧
      ∃ t, R5SelectSites.cand code code.tiles.length d k = some t ∧
        t ∈ bindingSet code hcode (CarriedWordSelection.recTile code p hp)
          (CarriedWordSelection.segDir s) := by
  set c := CarriedWordSelection.codeContent code hcode dig cb probe with hc
  have hwf := CarriedWordSelection.codeContent_wf code hcode dig cb probe
  have hn : c.n = code.tiles.length := rfl
  cases h with
  | header input' out' events' tail =>
      rw [← render_eq_rowF] at tail
      obtain ⟨j, hj, hlen, hm⟩ := render_take c hwf W hfr.1 hw (selInMarks (p, s)) p
        (by rw [hn]; exact hp) s rfl rfl rfl input' out' events' tail
      rw [hn] at hj hlen
      have hpos : 0 < code.tiles.length := by omega
      set k := 4 * code.tiles.length * (p - 1) + code.tiles.length * s.val + j with hk
      have hk1 : k / code.tiles.length = 4 * (p - 1) + s.val := by
        rw [hk, show 4 * code.tiles.length * (p - 1) + code.tiles.length * s.val + j =
            j + code.tiles.length * (4 * (p - 1) + s.val) by ring,
          Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hj, zero_add]
      have hk2 : k / (4 * code.tiles.length) = p - 1 := by
        have hs := s.isLt
        rw [hk, show 4 * code.tiles.length * (p - 1) + code.tiles.length * s.val + j =
            (code.tiles.length * s.val + j) + 4 * code.tiles.length * (p - 1) by ring,
          Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by nlinarith), zero_add]
      have hk3 : k % code.tiles.length = j := by
        rw [hk, show 4 * code.tiles.length * (p - 1) + code.tiles.length * s.val + j =
            j + code.tiles.length * (4 * (p - 1) + s.val) by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
      have hkc : k < R5SelectSites.siteCount code.tiles.length := by
        unfold R5SelectSites.siteCount
        have hs := s.isLt
        have hp1 : p - 1 + 1 ≤ code.tiles.length := by omega
        rw [hk]
        nlinarith
      refine ⟨k, hkc, ?_, tileAt code ⟨j, hj⟩, ?_, ?_⟩
      · rw [List.length_cons, hlen]
        unfold R5SelectSites.siteBit
        rw [hk1, hk2]
        ring
      · unfold R5SelectSites.cand
        rw [if_pos hkc, hk3, List.getElem?_eq_getElem hj]
        rfl
      · rw [← CarriedWordSelection.takeable_iff_mem_bindingSet code hcode p hp s ⟨j, hj⟩]
        have hm' : (CarriedWordSelection.codeTab code hcode p s)[j]? = some Mark.y ∨
            (CarriedWordSelection.codeTab code hcode p s)[j]? = some Mark.f := hm
        have hlt : j < (CarriedWordSelection.codeTab code hcode p s).length := by
          rw [CarriedWordSelection.codeTab_eq code hcode p hp s, List.length_ofFn]; exact hj
        rw [List.getElem?_eq_getElem hlt] at hm'
        rcases hm' with hy | hf
        · rw [Option.some.inj hy]; exact fun h => by cases h
        · rw [Option.some.inj hf]; exact fun h => by cases h

/-- **The same for every canonical current TAKE of a word encoding the row.** -/
theorem encodes_take_candidate (W : ℕ) (v : List Bool) (p : ℕ) (s : Fin 4) (d : Fin 4)
    (hEnc : R5SelectPayload.Encodes code hcode W v p s) (input out events : List Bool)
    (htake : CanonicalTakePrefix code hcode W v p s input out events) :
    ∃ k, k < R5SelectSites.siteCount code.tiles.length ∧
      input.length = R5SelectSites.siteBit code.tiles.length W k + 1 ∧
      ∃ t, R5SelectSites.cand code code.tiles.length d k = some t ∧
        t ∈ bindingSet code hcode (CarriedWordSelection.recTile code p hEnc.1)
          (CarriedWordSelection.segDir s) := by
  obtain ⟨dig, cb, probe, hfr, hw, -, ht⟩ := htake
  exact take_candidate code hcode W dig cb probe hfr hw p hEnc.1 s d input out events ht

#print axioms stp_append
#print axioms no_take_dead
#print axioms no_take_guarded
#print axioms stp_flags
#print axioms render_live_split
#print axioms render_take
#print axioms take_candidate
#print axioms encodes_take_candidate

end Tile.Section4.Round3.R5StarSelectTake
