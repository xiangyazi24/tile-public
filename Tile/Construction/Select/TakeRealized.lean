/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Select.PrefixStations

/-! # The installed SELECT realizes a TAKE at every binding candidate

`docs/r5-colored-one-step-proof.md` §6.1 (`S c`: "the native-even SELECT station list of
`c.selectWord` through the TAKE at `K = 4n(p−1)+nℓ+j`; the candidate j is that of t in the
LIVE record") and §6.5. The reverse direction (an actual TAKE station takes a binding
candidate) is `Tile.Construction.Invariant.StationTake.station_take_candidate`. This module proves
the forward direction for a **prospective** SELECT, with no history:

* `FRun`, `effect_of_frun`: a legal semantic SELECT run over a symbol list (each symbol with
  its own action) is realized by an installed option path with the same output and event
  vectors, chained through the installed state code (`PrefixEffectFact.forward`);
* `frun_dead`, `frun_skip_flags`, `take_step`: the semantic run of the LIVE row up to the
  flag of ordinal `j`: everything before the LIVE segment is inert, the earlier flags of the
  segment are skipped (none is the forced flag `f`,
  `Tile.Construction.Encoding.SideEncoder.f_is_last`), flag `j` is taken;
* `takeRole_exists`: for a receiver context whose input encodes the SELECT row with LIVE
  `(p, s)` and every tile index `j` whose tile binds the LIVE record across `segDir s`,
  there is an even semantic TAKE station of the context's native SELECT (`ScriptRole`)
  at column `siteBit n W (bindingSite n p s j)`.

With `Tile.Construction.Select.PrefixStations.take_decodes_exact` this gives the static exact decode
`= some t` for every binding tile `t`. -/
set_option autoImplicit false
namespace Tile.Construction.Select.TakeRealized
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Encoding.SideEncoder (Mark bindingSet tileAt)
open Tile.Construction.Encoding.SelectionAutomaton (Act)
open Tile.Construction.Passes.Out.CarriedWord
open Tile.Construction.Select.Select
open Tile.Construction.Select.PrefixEffect
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
noncomputable section

/-! ## 1. Phases of a prefix -/

theorem phRun_prefix : ∀ (p : Ph) (u v : List Sym), PhRun p (u ++ v) → PhRun p u
  | _, [], _, _ => trivial
  | p, s :: u, v, h => ⟨h.1, phRun_prefix _ u v h.2⟩

/-! ## 2. Semantic runs with retained output and events -/

/-- A legal semantic SELECT run, each symbol with its own action, retaining the encoded
output and the expected event vector. -/
inductive FRun : SState → List Sym → List Bool → List Bool → SState → Prop
  | nil (q : SState) : FRun q [] [] [] q
  | cons (q : SState) (s : Sym) (rest : List Sym) (a : Act) (s' : Sym) (q₁ : SState)
      (out events : List Bool) (q₂ : SState)
      (step : selectStep (fun _ => a) q s = some (s', q₁))
      (tail : FRun q₁ rest out events q₂) :
      FRun q (s :: rest) (encF s' ++ out) (expectedEvents (sig q) s a (encF s).length ++ events) q₂

theorem FRun.append {q₁ q₂ q₃ : SState} {l₁ l₂ : List Sym} {o₁ o₂ e₁ e₂ : List Bool}
    (h₁ : FRun q₁ l₁ o₁ e₁ q₂) (h₂ : FRun q₂ l₂ o₂ e₂ q₃) :
    FRun q₁ (l₁ ++ l₂) (o₁ ++ o₂) (e₁ ++ e₂) q₃ := by
  induction h₁ with
  | nil => exact h₂
  | cons q s rest a s' q₁ out events q₂ step tail ih =>
    simp only [List.cons_append, List.append_assoc]
    exact .cons q s (rest ++ l₂) a s' q₁ (out ++ o₂) (events ++ e₂) q₃ step (ih h₂)

/-- One actual step is also a step of the signature representative. -/
theorem canon_step_of {q : SState} {s : Sym} {a : Act} {s' : Sym} {q₁ : SState}
    (h : selectStep (fun _ => a) q s = some (s', q₁)) :
    ∃ r, selectStep (fun _ => a) (canon (sig q)) s = some (s', r) ∧ sig r = sig q₁ := by
  have hh := sig_step (fun _ => a) q s
  rw [h] at hh
  simp only [Option.map_some] at hh
  obtain ⟨⟨z, r⟩, hr, he⟩ := Option.map_eq_some_iff.mp hh.symm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, hsig⟩ := he
  exact ⟨r, hr, hsig⟩

/-- **Forward realization of a semantic run** by the installed option table. -/
theorem effect_of_frun (D : Data) (ct : SelCode) (start : Nat)
    (hFact : PrefixEffectFact D ct start) :
    ∀ {q : SState} {l : List Sym} {out events : List Bool} {q' : SState},
      FRun q l out events q' →
      ∀ (p : Ph) (c : Nat), (∀ x ∈ l, x ∈ selAlphabetF) → PhRun p l →
        lookupCode ct (p, sig q) = some c →
        ∃ t, EffectPath D namedTakeB c (l.flatMap encF) out events t ∧
          lookupCode ct (l.foldl phStep p, sig q') = some t := by
  intro q l out events q' h
  induction h with
  | nil q =>
    intro p c _ _ hc
    exact ⟨c, .nil c, hc⟩
  | cons q s rest a s' q₁ out events q₂ step tail ih =>
    intro p c halpha hph hc
    have hs : s ∈ selAlphabetF := halpha s List.mem_cons_self
    obtain ⟨r, hr, hsig⟩ := canon_step_of step
    obtain ⟨u, hpath, hcode⟩ := hFact.forward ((p, sig q), c) (mem_of_lookupCode hc) s hs hph.1
      (encF s).length le_rfl a s' r hr
    have hlen := Tile.Construction.Take.PrimeRecognition.step_encoding_length q s s' a q₁ step
    have hout : (encF s').take (encF s).length = encF s' := by rw [← hlen, List.take_length]
    rw [List.take_length, hout] at hpath
    have hnext : lookupCode ct (phStep p s, sig q₁) = some u := by
      rw [← hsig]; exact hcode rfl
    obtain ⟨t, hpath₂, hcode₂⟩ := ih (phStep p s) u
      (fun z hz => halpha z (List.mem_cons_of_mem s hz)) hph.2 hnext
    refine ⟨t, ?_, ?_⟩
    · rw [List.flatMap_cons]
      exact hpath.append hpath₂
    · simpa only [List.foldl_cons] using hcode₂

/-- **Forward realization of a TAKE cut** at the fifth bit of a symbol. -/
theorem effect_of_cut (D : Data) (ct : SelCode) (start : Nat)
    (hFact : PrefixEffectFact D ct start) {q : SState} {s : Sym} {a : Act} {s' : Sym}
    {q₁ : SState} (step : selectStep (fun _ => a) q s = some (s', q₁)) (p : Ph) (c : Nat)
    (hs : s ∈ selAlphabetF) (hph : phStep p s ≠ phBad) (h5 : 5 ≤ (encF s).length)
    (hc : lookupCode ct (p, sig q) = some c) :
    ∃ t, EffectPath D namedTakeB c ((encF s).take 5) ((encF s').take 5)
      (expectedEvents (sig q) s a 5) t := by
  obtain ⟨r, hr, -⟩ := canon_step_of step
  obtain ⟨u, hpath, -⟩ := hFact.forward ((p, sig q), c) (mem_of_lookupCode hc) s hs hph
    5 h5 a s' r hr
  exact ⟨u, hpath⟩

/-! ## 3. The semantic run of the LIVE row up to a taken flag -/

/-- Before the LIVE segment SELECT is not live: every symbol passes unchanged under SKIP,
and the taken register is kept. -/
theorem frun_dead : ∀ (A : List Sym), (∀ x ∈ A, x ≠ Sym.SEG true) →
    ∀ q : SState, q.live = false →
      ∃ out events q', FRun q A out events q' ∧ q'.live = false ∧ q'.taken = q.taken
  | [], _, q, hq => ⟨[], [], q, .nil q, hq, rfl⟩
  | x :: A, hA, q, hq => by
    have hx : x ≠ Sym.SEG true := hA x List.mem_cons_self
    have hA' : ∀ y ∈ A, y ≠ Sym.SEG true := fun y hy => hA y (List.mem_cons_of_mem x hy)
    have key : ∃ x' q₁, selectStep (fun _ => Act.skip) q x = some (x', q₁) ∧
        q₁.live = false ∧ q₁.taken = q.taken := by
      cases x with
      | B star dag => exact ⟨_, _, rfl, rfl, rfl⟩
      | SEG l =>
        cases l with
        | false => exact ⟨_, _, rfl, rfl, rfl⟩
        | true => exact absurd rfl hx
      | flag m e t => exact ⟨Sym.flag m e t, q, by simp [selectStep, hq], hq, rfl⟩
      | D b => exact ⟨_, _, rfl, hq, rfl⟩
      | cnt b a => exact ⟨_, _, rfl, hq, rfl⟩
      | S b => exact ⟨_, _, rfl, hq, rfl⟩
      | P b => exact ⟨_, _, rfl, hq, rfl⟩
      | E => exact ⟨_, _, rfl, hq, rfl⟩
    obtain ⟨x', q₁, hstep, hl, ht⟩ := key
    obtain ⟨out, events, q', hrun, hl', ht'⟩ := frun_dead A hA' q₁ hl
    exact ⟨_, _, q', .cons q x A Act.skip x' q₁ out events q' hstep hrun, hl', ht'.trans ht⟩

/-- Inside the LIVE segment, before any TAKE, the flags of the non-forced marks are
skipped. -/
theorem frun_skip_flags : ∀ (ms : List Mark) (i : Nat), (∀ m ∈ ms, m ≠ Mark.f) →
    ∀ q : SState, q.live = true → q.taken = none → q.ord = i →
      ∃ out events q', FRun q (flagSyms true none none i ms) out events q' ∧
        q'.live = true ∧ q'.taken = none ∧ q'.ord = i + ms.length
  | [], i, _, q, hl, ht, ho => ⟨[], [], q, .nil q, hl, ht, by simpa using ho⟩
  | m :: ms, i, hms, q, hl, ht, ho => by
    have hm : m ≠ Mark.f := hms m List.mem_cons_self
    have hms' : ∀ m' ∈ ms, m' ≠ Mark.f := fun m' h => hms m' (List.mem_cons_of_mem m h)
    have hstep : selectStep (fun _ => Act.skip) q (Sym.flag m (true && decide (none = some i))
        (true && decide (none = some i))) =
        some (Sym.flag m q.first false, ⟨q.b0, q.live, false, q.ord + 1, none⟩) := by
      cases m with
      | y => simp [selectStep, hl, ht, selMark]
      | f => exact absurd rfl hm
      | n => simp [selectStep, hl, ht, selMark]
    obtain ⟨out, events, q', hrun, hl', ht', ho'⟩ := frun_skip_flags ms (i + 1) hms'
      ⟨q.b0, q.live, false, q.ord + 1, none⟩ hl rfl (by simp [ho])
    refine ⟨_, _, q', .cons q _ _ Act.skip _ _ out events q' hstep hrun, hl', ht', ?_⟩
    rw [ho']; simp only [List.length_cons]; omega

/-- A live untaken binder flag is taken. -/
theorem take_step (q : SState) (m : Mark) (hm : m = Mark.y ∨ m = Mark.f) (hl : q.live = true)
    (ht : q.taken = none) :
    selectStep (fun _ => Act.take) q (Sym.flag m false false) =
        some (Sym.flag m q.first true, ⟨q.b0, q.live, false, q.ord + 1, some q.ord⟩) ∧
      semanticTake (sig q) (Sym.flag m false false) Act.take = true := by
  rcases hm with rfl | rfl <;>
    simp [selectStep, hl, ht, selMark, semanticTake, sig, isTake]

/-! ## 4. Lists: a proper prefix of a word followed by `E` -/

theorem phRun_last : ∀ (p : Ph) (u : List Sym) (x : Sym), PhRun p (u ++ [x]) →
    phStep (u.foldl phStep p) x ≠ phBad
  | p, [], x, h => h.1
  | p, y :: u, x, h => phRun_last (phStep p y) u x h.2

/-- A list ending in a symbol other than `E`, inside a word followed by `E`, is a prefix of
the word itself. -/
theorem prefix_of_ne_E {l rowW rest : List Sym} {x : Sym} (hx : x ≠ Sym.E)
    (h : rowW ++ [Sym.E] = (l ++ [x]) ++ rest) : l ++ [x] <+: rowW := by
  rcases List.eq_nil_or_concat rest with hr | ⟨r₀, z, hr⟩
  · subst hr
    rw [List.append_nil] at h
    have := (List.append_inj' h rfl).2
    simp only [List.cons.injEq, and_true] at this
    exact absurd this.symm hx
  · subst hr
    rw [List.concat_eq_append, ← List.append_assoc] at h
    have := (List.append_inj' h rfl).1
    exact ⟨r₀, this.symm⟩

/-! ## 5. The TAKE station of a binding candidate -/

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem cbpFrame_sideIdx (d : Fin 4) :
    Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex (Tile.Construction.Seed.MacroSeedLane.sideIdx
        d) = d := by
  fin_cases d <;> rfl

/-- **The installed SELECT takes every binding candidate.** For a receiver context whose
input encodes the SELECT row with LIVE `(p, s)`, and every tile index `j` whose tile binds
the LIVE record across `segDir s`, the native SELECT of the context has an even semantic
TAKE station at the column of site `bindingSite n p s j`. -/
theorem takeRole_exists (context : ReceiverContext code) {p : Nat} {s : Fin 4}
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
      context.original.bits p s)
    (j : Fin code.tiles.length)
    (hbind : tileAt code j ∈
        bindingSet code hcode (Tile.Construction.Select.CarriedWordSelection.recTile code p hEnc.1)
      (Tile.Construction.Select.CarriedWordSelection.segDir s)) :
    ∃ take : SelectStationRole, Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed context
        take ∧
      take.IsTake ∧ take.column.val = Tile.Construction.Select.Sites.siteBit code.tiles.length
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
        (Tile.Construction.Select.PrefixStations.bindingSite code.tiles.length p s j.val) := by
  classical
  have hEnc' : Tile.Construction.Select.Payload.Encodes code hcode
      (Tile.Construction.Model.Scale.widths code.tiles.length).1
      context.selectWord.bits p s :=
    Tile.Construction.Prefix.q6Run_head_encodes code hcode _ context.original.bits p s hEnc
  obtain ⟨hp, dig, cb, probe, hfr, hw, hv⟩ := hEnc'
  set cc := Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe with
      hcc
  set mk := Tile.Construction.Passes.Out.CarriedWord.selInMarks (p, s) with hmk
  have hwf := Tile.Construction.Select.CarriedWordSelection.codeContent_wf code hcode dig cb probe
  have hccn : cc.n = code.tiles.length := rfl
  obtain ⟨A, R, hAR, hA, -⟩ :=
    Tile.Construction.Select.Take.render_live_split cc hwf _ hfr.1 hw mk p (by rw [hccn]; exact hp)
        s rfl
  -- the marks of the LIVE segment
  set ms := cc.tab p s with hms
  have hmsEq : ms = List.ofFn (Tile.Construction.Encoding.SideEncoder.markAt code hcode
      (Tile.Construction.Select.CarriedWordSelection.recTile code p hp)
          (Tile.Construction.Select.CarriedWordSelection.segDir s)) :=
    Tile.Construction.Select.CarriedWordSelection.codeTab_eq code hcode p hp s
  have hmslen : ms.length = code.tiles.length := by rw [hmsEq, List.length_ofFn]
  have hjlt : j.val < ms.length := by rw [hmslen]; exact j.isLt
  have hbinds := ((Tile.Construction.Encoding.SideEncoder.mem_bindingSet code hcode _ _ _).mp
      hbind).2
  have hget : ∀ (i : Nat) (hi : i < ms.length), ms[i] =
      Tile.Construction.Encoding.SideEncoder.markAt
      code hcode (Tile.Construction.Select.CarriedWordSelection.recTile code p hp)
          (Tile.Construction.Select.CarriedWordSelection.segDir s)
      ⟨i, by rw [← hmslen]; exact hi⟩ := by
    intro i hi
    simp only [hmsEq, List.getElem_ofFn]
  have hmj : ms[j.val] = Mark.y ∨ ms[j.val] = Mark.f := by
    rw [hget]
    have hne : Tile.Construction.Encoding.SideEncoder.markAt code hcode
        (Tile.Construction.Select.CarriedWordSelection.recTile code p hp)
            (Tile.Construction.Select.CarriedWordSelection.segDir s) j ≠ Mark.n :=
      fun h => ((Tile.Construction.Encoding.SideEncoder.markAt_eq_n_iff code hcode _ _ j).mp h)
          hbinds
    revert hne
    cases Tile.Construction.Encoding.SideEncoder.markAt code hcode
      (Tile.Construction.Select.CarriedWordSelection.recTile code p hp)
          (Tile.Construction.Select.CarriedWordSelection.segDir s) j <;> simp
  have hnotf : ∀ m ∈ ms.take j.val, m ≠ Mark.f := by
    intro m hm hmf
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    rw [List.length_take] at hi
    have hi' : i < j.val := lt_of_lt_of_le hi (min_le_left _ _)
    rw [List.getElem_take, hget i (by omega)] at hmf
    have := Tile.Construction.Encoding.SideEncoder.f_is_last code hcode _ _ _ hmf j hbinds
    exact absurd (show j.val ≤ i from this) (by omega)
  have hsplit : ms = ms.take j.val ++ (ms[j.val] :: ms.drop (j.val + 1)) := by
    rw [← List.drop_eq_getElem_cons hjlt, List.take_append_drop]
  have hflags : Tile.Construction.Passes.Out.CarriedWord.flagSyms true none none 0 ms =
      Tile.Construction.Passes.Out.CarriedWord.flagSyms true none none 0 (ms.take j.val) ++
        (Sym.flag ms[j.val] false false ::
          Tile.Construction.Passes.Out.CarriedWord.flagSyms true none none (j.val + 1)
              (ms.drop (j.val + 1))) := by
    conv_lhs => rw [hsplit]
    rw [Tile.Construction.Take.Sites.flagSyms_append, List.length_take,
        Nat.min_eq_left (le_of_lt hjlt),
      zero_add]
    simp [Tile.Construction.Passes.Out.CarriedWord.flagSyms]
  set fj := Sym.flag ms[j.val] false false with hfj
  set pre := A ++ Sym.SEG true :: Tile.Construction.Passes.Out.CarriedWord.flagSyms true none none 0
      (ms.take j.val)
    with hpre
  set rest' := Tile.Construction.Passes.Out.CarriedWord.flagSyms true none none (j.val + 1)
      (ms.drop (j.val + 1)) ++ R
    with hrest'
  have hrender : Tile.Construction.Passes.Out.CarriedWord.render cc mk = (pre ++ [fj]) ++
      rest' := by
    rw [hAR]
    have hem : mk.em = none := rfl
    have ht : mk.t = none := rfl
    rw [hem, ht, hflags]
    simp [hpre, hrest', List.append_assoc]
  -- phases and alphabet of the prefix through flag `j`
  obtain ⟨hph, -⟩ := render_phRun cc hfr mk rfl
  have hfjE : fj ≠ Sym.E := by simp [hfj]
  have hpfx : pre ++ [fj] <+: rowF cc mk :=
    prefix_of_ne_E hfjE (by rw [← render_eq_rowF]; exact hrender)
  obtain ⟨tl, htl⟩ := hpfx
  have hph' : PhRun ph0 (pre ++ [fj]) := phRun_prefix _ _ tl (by rw [htl]; exact hph)
  have hphPre : PhRun ph0 pre := phRun_prefix _ _ _ hph'
  have hphJ := phRun_last ph0 pre fj hph'
  have halpha : ∀ x ∈ pre ++ [fj], x ∈ selAlphabetF := fun x hx =>
    rowF_sel cc (p, s) x (by rw [← htl]; exact List.mem_append_left _ hx)
  -- the semantic run
  have hcount := Tile.Construction.Passes.Out.CarriedWord.render_count_live cc mk p s rfl hp.1 hp.2
  rw [hAR] at hcount
  simp only
      [List.count_append, List.count_cons,
      Tile.Construction.Passes.Out.CarriedWord.count_live_flagSyms,
    beq_self_eq_true, if_true] at hcount
  have hA0 : ∀ x ∈ A, x ≠ Sym.SEG true := fun x hx hxe =>
    by subst hxe; have := List.count_pos_iff.mpr hx; omega
  obtain ⟨oA, eA, qA, runA, -, htA⟩ := frun_dead A hA0 Data.q0 rfl
  have htA' : qA.taken = none := htA
  have hseg : selectStep (fun _ => Act.skip) qA (Sym.SEG true) =
      some (Sym.SEG true, ⟨qA.b0, true, true, 0, qA.taken⟩) := rfl
  obtain ⟨oF, eF, qF, runF, hlF, htF, -⟩ := frun_skip_flags (ms.take j.val) 0 hnotf
    ⟨qA.b0, true, true, 0, qA.taken⟩ rfl htA' rfl
  have runPre := runA.append (.cons qA _ _ Act.skip _ _ oF eF qF hseg runF)
  obtain ⟨hstepT, hsem⟩ := take_step qF ms[j.val] hmj hlF htF
  -- the installed option path
  have hFact := Tile.Construction.Take.PrimeRecognition.prefixEffectFact_even
    (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side))
  obtain ⟨t0, hH, hc0⟩ := hFact.header_forward
  obtain ⟨t1, hP, hc1⟩ := effect_of_frun _ _ _ hFact runPre ph0 t0
    (fun x hx => halpha x (List.mem_append_left _ hx)) hphPre hc0
  obtain ⟨t2, hT⟩ := effect_of_cut _ _ _ hFact hstepT _ t1
    (halpha fj (List.mem_append_right _ (List.mem_singleton_self _))) hphJ
    (by simp [hfj, encF, enc]) hc1
  have hAll := hH.append (hP.append hT)
  set I₀ : List Bool := [true] ++ (pre.flatMap encF ++ (encF fj).take 4) with hI₀
  have hI : [true] ++ (pre.flatMap encF ++ (encF fj).take 5) = I₀ ++ [false] := by
    simp [hI₀, hfj, encF, enc]
  rw [hI] at hAll
  obtain ⟨u, o₁, o₂, e₁, e₂, -, he, P₁, P₂⟩ :=
    Tile.Construction.Take.PrimeRecognition.effectPath_split I₀ [false] 3 t2 _ _ hAll
  cases P₂ with
  | cons _ _ _ out' ev' _ r hr hs hb hk hnil =>
  cases hnil
  have hev : namedTakeB u false r.bp r.t = true := by
    have hl := (Tile.Construction.Take.PrimeRecognition.expectedEvents_last_true (sig qF) fj
        Act.take 5).mpr
      ⟨rfl, hsem⟩
    have h2 : ([false] ++ (eA ++ (expectedEvents (sig qA) (Sym.SEG true) Act.skip
        (encF (Sym.SEG true)).length ++ eF) ++ expectedEvents (sig qF) fj Act.take 5)).getLast? =
        some true := by
      rw [List.getLast?_append, List.getLast?_append, hl]; rfl
    rw [he] at h2
    simpa using h2
  -- the word read by the receiver's SELECT
  have hword : context.selectWord.bits =
      I₀ ++ (false :: (false :: rest'.flatMap encF)) := by
    rw [hv]
    unfold Tile.Construction.Select.Payload.rowWord
    rw [hrender]
    simp [hI₀, hfj, encF, enc, Tile.Construction.Select.SiteIndex.bits, List.flatMap_append]
  have hcollt : I₀.length < context.selectWord.bits.length := by
    have hl := congrArg List.length hword
    simp only [List.length_append, List.length_cons] at hl
    omega
  have htake : context.selectWord.bits.take I₀.length = I₀ := by
    rw [hword, List.take_left' rfl]
  have hgetcol : context.selectWord.bits[I₀.length]'hcollt = false := by
    simp only [hword, List.getElem_append_right (le_refl _), Nat.sub_self,
      List.getElem_cons_zero]
  let colF : Fin context.selectWord.bits.length := ⟨I₀.length, hcollt⟩
  have hpath : Tile.Construction.Select.PrefixEffect.OutputPath
      (Tile.Construction.Passes.Out.OutgoingSource.cbpData
          (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side)) false) 3
      (context.selectWord.bits.take colF.val) o₁ u := by
    change Tile.Construction.Select.PrefixEffect.OutputPath _ 3
        (context.selectWord.bits.take I₀.length) o₁ u
    rw [htake]; exact P₁.output
  have hread : r.b = context.selectWord.bits[colF.val]'colF.isLt := hb.trans hgetcol.symm
  let tr : SelectColumn (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side)) false
      context.selectWord.bits colF := ⟨o₁, u, hpath, r, hr, hs, hread⟩
  have h8 := Tile.Construction.Select.PrefixStations.slot_eight_lt
      (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side))
    false r.b r.bp rfl hb
  let take : SelectStationRole :=
    ⟨context.selectWord, Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side), false,
        colF, tr, ⟨8, h8⟩,
      context.selectFrame hcode hseed, (cbpFrame_sideIdx (2 + context.side)).symm⟩
  refine ⟨take, ⟨rfl, rfl, rfl, rfl⟩, ⟨?_, ?_⟩, ?_⟩
  · have key : ∀ b : Bool, b = false →
        ∀ h8 : 8 < ((Tile.Construction.Passes.Out.OutgoingSource.cbpData
            (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side))
          false).slots b r.bp).length,
        (((Tile.Construction.Passes.Out.OutgoingSource.cbpData
            (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side))
          false).slots b r.bp).get ⟨8, h8⟩).2.2 = Tile.Construction.Select.Select.Mode.choice := by
      intro b hb' h8'
      subst hb'
      have hc := Tile.Construction.Native.SelectClassifier.even_commit_getElem
        (Tile.Construction.Seed.MacroSeedLane.sideIdx (2 + context.side)) r.bp
      rw [List.get_eq_getElem, (List.getElem_eq_iff h8').mpr hc]
    exact key r.b hb h8
  · change namedTakeB r.s r.b r.bp r.t = true
    rw [hs, hb]; exact hev
  · change I₀.length = _
    have hlenF := Tile.Construction.Select.SiteIndex.len_flagSyms true none none 0 (ms.take j.val)
    rw [List.length_take, Nat.min_eq_left (le_of_lt hjlt)] at hlenF
    have hpreLen : (pre.flatMap encF).length = (Tile.Construction.Select.SiteIndex.bits A).length +
        6 + 6 * j.val := by
      rw [hpre, List.flatMap_append, List.length_append, List.flatMap_cons, List.length_append]
      change (Tile.Construction.Select.SiteIndex.bits A).length + ((encF (Sym.SEG true)).length +
        (Tile.Construction.Select.SiteIndex.bits (Tile.Construction.Passes.Out.CarriedWord.flagSyms
            true none none 0 (ms.take j.val))).length) = _
      rw [hlenF]; simp [encF, enc]; ring
    have h4 : ((encF fj).take 4).length = 4 := by simp [hfj, encF, enc]
    rw [hI₀, List.length_append, List.length_append, hpreLen, h4, List.length_singleton]
    rw [hccn] at hA
    have hpos : 0 < code.tiles.length := lt_of_le_of_lt (Nat.zero_le _) j.isLt
    have hjn := j.isLt
    have hs4 := s.isLt
    unfold Tile.Construction.Select.Sites.siteBit
        Tile.Construction.Select.PrefixStations.bindingSite
    have hk1 : (4 * code.tiles.length * (p - 1) + code.tiles.length * s.val + j.val) /
        code.tiles.length = 4 * (p - 1) + s.val := by
      rw [show 4 * code.tiles.length * (p - 1) + code.tiles.length * s.val + j.val =
          j.val + code.tiles.length * (4 * (p - 1) + s.val) by ring,
        Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hjn, zero_add]
    have hk2 : (4 * code.tiles.length * (p - 1) + code.tiles.length * s.val + j.val) /
        (4 * code.tiles.length) = p - 1 := by
      rw [show 4 * code.tiles.length * (p - 1) + code.tiles.length * s.val + j.val =
          (code.tiles.length * s.val + j.val) + 4 * code.tiles.length * (p - 1) by ring,
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by nlinarith), zero_add]
    rw [hk1, hk2]
    have hp1 : 1 ≤ p := hp.1
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hA ⊢
    nlinarith

#print axioms phRun_last
#print axioms prefix_of_ne_E
#print axioms takeRole_exists

#print axioms phRun_prefix
#print axioms FRun.append
#print axioms canon_step_of
#print axioms effect_of_frun
#print axioms effect_of_cut
#print axioms frun_dead
#print axioms frun_skip_flags
#print axioms take_step

end
end Tile.Construction.Select.TakeRealized
