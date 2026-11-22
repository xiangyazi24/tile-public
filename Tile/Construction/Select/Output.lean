/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Select.ExitTake
import Tile.Construction.Dispatch.Anchor
import Tile.Construction.Seed.Input

/-! # The actual SELECT exit writes the stage-0 word (`docs/r5-transport-proof.md` §1.7, W5,
RootCanon)

**W5 (SelectPathSemantic).** Let `exit` be the live exit of the even installed SELECT table on a
word `rowWord dig cb probe p s` of a framed content `cc` with `p` a real record. Then
`exit.output = true :: bits (render cc (stage (p,s) j n 0))` for some `j < (cc.tab p s).length`
(`select_exit_output`).

*Proof.* `select_body_split` is the output-tracking form of
`Tile.Construction.Select.ExitTake.body_split`: it chains `PrefixEffectFact.reverse` along the body
and keeps, for every symbol, the legal semantic step `selectStep (fun _ => a) q s = some (s', q')`
together with its written bits `encF s'` (`step_encoding_length`). The steps form an `ARun`, which
records the act used at every LIVE flag with its ordinal. On a word with at most one `SEG true` (the
SELECT input has exactly one, `count_render_seg`) these ordinals are strictly increasing
(`arun_pairwise`), so a single schedule `acts` reproduces every step (`scanO_of_arun`). Then
`Tile.Construction.Passes.Out.CarriedWord.select_pass` identifies the output with `render cc
(selOutMarks (p,s) x)`, and the live key of the exit (the end check `selEndCheckB`, as in
`exit_took`) gives `x = some j`; `selOutMarks_some` turns it into `stage`.

**RootCanon.** A dispatch root whose word is this exit output, on the seed counters and probe,
renders like `codeContent dig (seedCB n) (seedProbe n)`, has `live = (p,s)` and `chosen = j`
(`rootContent_of_output`, by `Tile.Construction.Transport.RenderFields.render_fields_injective` and
`render_stage_marks`); in particular it is a `CanonicalRoot` (`canonicalRoot_of_output`).

Changes against the paper's statements (§1.7, §5.1): W5 is stated on the `CbpExit` (whose
`output` is all a return role contributes; `extra` and `index` are not read) with the hypothesis
`1 ≤ p ≤ n` (`select_pass` needs a real LIVE record; `Encodes` carries it), and it also returns
`j < (cc.tab p s).length`, which RenderMarks needs. No table is decided here: the finite facts are
the accepted `prefixEffectFact_even`, `prefixLocalCheck_even`, `treeOK_even`, `evenData_selEnd`. -/

set_option autoImplicit false

namespace Tile.Construction.Select.Output

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Select.Select
open Tile.Construction.Select.PrefixEffect
open Tile.Construction.Select.ExitTake
open Tile.Construction.Take.PrimeRecognition (step_of_canon effectPath_split
  step_encoding_length prefixEffectFact_even)
open Tile.Construction.Encoding.SelectionAutomaton (Act)
open Tile.Construction.Passes.Out.CarriedWord (Sym SState selectStep scanO)

/-! ## 1. Runs with a per-symbol act -/

/-- A flag symbol. -/
def isFlag : Sym → Bool
  | .flag _ _ _ => true
  | _ => false

/-- The ordinal and act of a step at a LIVE flag (the only steps that read the schedule). -/
def liveEntry (q : SState) (s : Sym) (a : Act) : List (ℕ × Act) :=
  if q.live && isFlag s then [(q.ord, a)] else []

/-- A SELECT run in which every symbol may use its own act, recording the act of each LIVE
flag with its ordinal. -/
inductive ARun : SState → List Sym → List Sym → SState → List (ℕ × Act) → Prop
  | nil (q : SState) : ARun q [] [] q []
  | cons (q : SState) (s s' : Sym) (q1 : SState) (l l' : List Sym) (q2 : SState)
      (used : List (ℕ × Act)) (a : Act) (h : selectStep (fun _ => a) q s = some (s', q1))
      (t : ARun q1 l l' q2 used) :
      ARun q (s :: l) (s' :: l') q2 (liveEntry q s a ++ used)

theorem ARun.append {q q1 q2 : SState} {l1 l1' l2 l2' : List Sym} {u1 u2 : List (ℕ × Act)}
    (h1 : ARun q l1 l1' q1 u1) (h2 : ARun q1 l2 l2' q2 u2) :
    ARun q (l1 ++ l2) (l1' ++ l2') q2 (u1 ++ u2) := by
  induction h1 with
  | nil => simpa using h2
  | cons q s s' q1 l l' q3 used a h t ih =>
      rw [List.append_assoc]
      exact .cons q s s' q1 (l ++ l2) (l' ++ l2') q2 (used ++ u2) a h (ih h2)

/-- A step that the schedule agrees with at its LIVE flag is a step of the schedule. -/
theorem step_acts {acts : ℕ → Act} {q : SState} {s : Sym} {a : Act} {r : Sym × SState}
    (h : selectStep (fun _ => a) q s = some r) (hu : ∀ e ∈ liveEntry q s a, acts e.1 = e.2) :
    selectStep acts q s = some r := by
  cases s with
  | flag m e t =>
    by_cases hl : q.live = true
    · have ha : acts q.ord = a := hu (q.ord, a) (by simp [liveEntry, hl, isFlag])
      simpa [selectStep, hl, ha] using h
    · simpa [selectStep, hl] using h
  | _ => simpa [selectStep] using h

theorem scanO_of_arun {acts : ℕ → Act} {q q' : SState} {w w' : List Sym} {used : List (ℕ × Act)}
    (h : ARun q w w' q' used) (hu : ∀ e ∈ used, acts e.1 = e.2) :
    scanO (selectStep acts) q w = some (w', q') := by
  induction h with
  | nil => rfl
  | cons q s s' q1 l l' q2 used a hs t ih =>
      exact Tile.Construction.Passes.Out.CarriedWord.scanO_cons_some _
        (step_acts hs fun e he => hu e (List.mem_append_left _ he))
        (ih fun e he => hu e (List.mem_append_right _ he))

/-- A step on a symbol other than `SEG true` from a non-LIVE state stays non-LIVE. -/
theorem step_live_false {a : Act} {q q1 : SState} {s s' : Sym}
    (h : selectStep (fun _ => a) q s = some (s', q1)) (hs : s ≠ Sym.SEG true)
    (hl : q.live = false) : q1.live = false := by
  cases s with
  | B st dg =>
    simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
  | SEG v =>
    simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    cases v
    · rfl
    · exact absurd rfl hs
  | flag m e t =>
    simp only [selectStep, hl, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq] at h
    rw [← h.2]
    exact hl
  | D x =>
    simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact hl
  | cnt b x =>
    simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact hl
  | S st =>
    simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact hl
  | P x =>
    simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact hl
  | E =>
    simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact hl

theorem liveEntry_of_live_false {q : SState} (s : Sym) (a : Act) (hl : q.live = false) :
    liveEntry q s a = [] := by
  simp [liveEntry, hl]

/-- A run from a non-LIVE state over a word without `SEG true` reads no act. -/
theorem arun_dead {q q' : SState} {w w' : List Sym} {used : List (ℕ × Act)}
    (h : ARun q w w' q' used) (hseg : Sym.SEG true ∉ w) (hl : q.live = false) : used = [] := by
  induction h with
  | nil => rfl
  | cons q s s' q1 l l' q2 used a hs t ih =>
      have hne : s ≠ Sym.SEG true := fun he => hseg (by rw [he]; exact List.mem_cons_self)
      rw [liveEntry_of_live_false s a hl, ih (fun hm => hseg (List.mem_cons_of_mem _ hm))
        (step_live_false hs hne hl)]
      rfl

/-- Without `SEG true` the LIVE ordinals of a run increase strictly from the start ordinal. -/
theorem arun_inc {q q' : SState} {w w' : List Sym} {used : List (ℕ × Act)}
    (h : ARun q w w' q' used) (hseg : Sym.SEG true ∉ w) :
    used.Pairwise (fun x y => x.1 < y.1) ∧ ∀ e ∈ used, q.ord ≤ e.1 := by
  induction h with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by simp at h⟩
  | cons q s s' q1 l l' q2 used a hs t ih =>
      have hne : s ≠ Sym.SEG true := fun he => hseg (by rw [he]; exact List.mem_cons_self)
      obtain ⟨ihp, ihl⟩ := ih (fun hm => hseg (List.mem_cons_of_mem _ hm))
      by_cases hl : q.live = true
      · cases s with
        | flag m e tb =>
          simp only [selectStep, hl, ↓reduceIte] at hs
          obtain ⟨r, -, he⟩ := Option.map_eq_some_iff.mp hs
          have hord : q1.ord = q.ord + 1 := by rw [← (Prod.mk.inj he).2]
          have hent : liveEntry q (Sym.flag m e tb) a = [(q.ord, a)] := by
            simp [liveEntry, hl, isFlag]
          rw [hent]
          refine ⟨List.pairwise_cons.mpr ⟨fun y hy => by have := ihl y hy; omega, ihp⟩, ?_⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact le_rfl
          · have := ihl x hx; omega
        | B st dg =>
          simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at hs
          have hd := arun_dead t (fun hm => hseg (List.mem_cons_of_mem _ hm)) (by rw [← hs.2])
          subst hd
          simp [liveEntry, isFlag]
        | SEG v =>
          simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at hs
          have hv : v = false := by cases v; rfl; exact absurd rfl hne
          subst hv
          have hd := arun_dead t (fun hm => hseg (List.mem_cons_of_mem _ hm)) (by rw [← hs.2])
          subst hd
          simp [liveEntry, isFlag]
        | _ =>
          simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨-, rfl⟩ := hs
          simpa [liveEntry, isFlag] using And.intro ihp ihl
      · have hl' : q.live = false := by simpa using hl
        rw [liveEntry_of_live_false s a hl', List.nil_append]
        have hq1 := step_live_false hs hne hl'
        have hd := arun_dead t (fun hm => hseg (List.mem_cons_of_mem _ hm)) hq1
        subst hd
        exact ⟨List.Pairwise.nil, fun _ h => by simp at h⟩

/-- On a word with at most one `SEG true`, from a non-LIVE state, LIVE ordinals increase. -/
theorem arun_pairwise {q q' : SState} {w w' : List Sym} {used : List (ℕ × Act)}
    (h : ARun q w w' q' used) (hc : w.count (Sym.SEG true) ≤ 1) (hl : q.live = false) :
    used.Pairwise (fun x y => x.1 < y.1) := by
  induction h with
  | nil => exact List.Pairwise.nil
  | cons q s s' q1 l l' q2 used a hs t ih =>
      rw [liveEntry_of_live_false s a hl, List.nil_append]
      by_cases he : s = Sym.SEG true
      · subst he
        rw [List.count_cons_self] at hc
        have h0 : Sym.SEG true ∉ l := fun hm => by
          have := List.count_pos_iff.mpr hm
          omega
        exact (arun_inc t h0).1
      · rw [List.count_cons_of_ne he] at hc
        exact ih hc (step_live_false hs he hl)

theorem pairwise_fst_inj : ∀ {l : List (ℕ × Act)}, l.Pairwise (fun x y => x.1 < y.1) →
    ∀ {x y : ℕ × Act}, x ∈ l → y ∈ l → x.1 = y.1 → x = y
  | [], _, _, _, hx, _, _ => by simp at hx
  | z :: l, hp, x, y, hx, hy, he => by
      obtain ⟨hz, hl⟩ := List.pairwise_cons.mp hp
      rcases List.mem_cons.mp hx with hx1 | hx1
      · rcases List.mem_cons.mp hy with hy1 | hy1
        · rw [hx1, hy1]
        · have := hz y hy1; rw [hx1] at he; omega
      · rcases List.mem_cons.mp hy with hy1 | hy1
        · have := hz x hx1; rw [hy1] at he; omega
        · exact pairwise_fst_inj hl hx1 hy1 he

/-- **One schedule for the whole run.** -/
theorem scanO_of_arun_pairwise {q q' : SState} {w w' : List Sym} {used : List (ℕ × Act)}
    (h : ARun q w w' q' used) (hp : used.Pairwise (fun x y => x.1 < y.1)) :
    ∃ acts : ℕ → Act, scanO (selectStep acts) q w = some (w', q') := by
  classical
  refine ⟨fun i => if (i, Act.take) ∈ used then Act.take else Act.skip, scanO_of_arun h ?_⟩
  intro e he
  rcases e with ⟨i, a⟩
  cases a with
  | take => simp [he]
  | skip =>
      have hn : (i, Act.take) ∉ used := fun ht => by
        have := pairwise_fst_inj hp he ht rfl
        simp at this
      simp [hn]

/-! ## 2. The SELECT input has exactly one `SEG true` -/

open Tile.Construction.Passes.Out.CarriedWord (flagSyms segSyms recSyms recsFrom render preSyms
    postSyms
  segsOf selInMarks)

theorem count_flagSyms (L : Bool) (em t : Option ℕ) : ∀ (i : ℕ) (ms : List _),
    (flagSyms L em t i ms).count (Sym.SEG true) = 0
  | _, [] => rfl
  | i, m :: ms => by
      rw [flagSyms, List.count_cons_of_ne (by simp), count_flagSyms L em t (i + 1) ms]

theorem count_segSyms (c : Tile.Construction.Passes.Out.CarriedWord.Content)
    (live : Option (ℕ × Fin 4)) (em t : Option ℕ)
    (r : ℕ) (s : Fin 4) :
    (segSyms c live em t r s).count (Sym.SEG true) = if live = some (r, s) then 1 else 0 := by
  by_cases h : live = some (r, s)
  · subst h
    simp [segSyms, List.count_cons, count_flagSyms]
  · simp [segSyms, List.count_cons, count_flagSyms, h]

theorem count_recSyms (c : Tile.Construction.Passes.Out.CarriedWord.Content) (p : ℕ) (s : Fin 4)
    (r : ℕ) :
    (recSyms c (selInMarks (p, s)) r).count (Sym.SEG true) = if p = r then 1 else 0 := by
  rw [recSyms, List.count_cons_of_ne (by simp), segsOf, List.count_append, List.count_append,
    List.count_append, count_segSyms, count_segSyms, count_segSyms, count_segSyms]
  simp only [selInMarks, Option.some.injEq, Prod.mk.injEq]
  by_cases hp : p = r
  · subst hp
    fin_cases s <;> simp
  · simp [hp]

theorem count_recsFrom (c : Tile.Construction.Passes.Out.CarriedWord.Content) (p : ℕ)
    (s : Fin 4) : ∀ r k : ℕ,
    (recsFrom c (selInMarks (p, s)) r k).count (Sym.SEG true) =
      if r ≤ p ∧ p < r + k then 1 else 0
  | r, 0 => by simp [recsFrom]
  | r, k + 1 => by
      rw [show recsFrom c (selInMarks (p, s)) r (k + 1) =
          recSyms c (selInMarks (p, s)) r ++ recsFrom c (selInMarks (p, s)) (r + 1) k from rfl,
        List.count_append, count_recSyms, count_recsFrom c p s (r + 1) k]
      by_cases h1 : p = r
      · subst h1; simp
      · by_cases h2 : r + 1 ≤ p ∧ p < r + 1 + k
        · rw [if_neg h1, if_pos h2, if_pos (by omega)]
        · rw [if_neg h1, if_neg h2, if_neg (by omega)]

theorem count_render_seg (c : Tile.Construction.Passes.Out.CarriedWord.Content) (p : ℕ)
    (s : Fin 4) :
    (render c (selInMarks (p, s))).count (Sym.SEG true) ≤ 1 := by
  have hpre : (preSyms c (selInMarks (p, s))).count (Sym.SEG true) = 0 :=
    List.count_eq_zero.mpr fun h => Tile.Construction.Passes.Out.CarriedWord.plain_preSyms c _ _ h
  have hpost : (postSyms c).count (Sym.SEG true) = 0 :=
    List.count_eq_zero.mpr fun h => Tile.Construction.Passes.Out.CarriedWord.plain_postSyms c _ h
  rw [render, List.count_append, List.count_append, hpre, hpost, List.count_cons_of_ne (by simp),
    count_recsFrom]
  split <;> omega

/-! ## 3. The output-tracking body split -/

/-- **SelectPathSemantic, body part.** An option path along whole body symbols is explained by
a legal semantic run (`ARun`) whose output symbols are exactly the bits written. -/
theorem select_body_split (D : Data) (ct : SelCode) (start : Nat)
    (hFact : PrefixEffectFact D ct start) :
    ∀ (body : List Sym) (p : Ph) (q : SState) (c : Nat),
      (∀ s ∈ body, s ∈ selAlphabetF) → PhRun p body → lookupCode ct (p,sig q) = some c →
      ∀ (rest out events : List Bool) (t : Nat),
        EffectPath D namedTakeB c (body.flatMap encF ++ rest) out events t →
        ∃ (body' : List Sym) (used : List (ℕ × Act)) (q' : SState) (u : Nat)
          (o₂ e₁ e₂ : List Bool),
          ARun q body body' q' used ∧ out = body'.flatMap encF ++ o₂ ∧ events = e₁ ++ e₂ ∧
          lookupCode ct (body.foldl phStep p,sig q') = some u ∧
          EffectPath D namedTakeB u rest o₂ e₂ t := by
  intro body
  induction body with
  | nil =>
    intro p q c _ _ hc rest out events t hpath
    exact ⟨[],[],q,c,out,[],events,.nil q,rfl,rfl,hc,by simpa using hpath⟩
  | cons s body ih =>
    intro p q c halpha hph hc rest out events t hpath
    have hs : s ∈ selAlphabetF := halpha s List.mem_cons_self
    rw [List.flatMap_cons,List.append_assoc] at hpath
    obtain ⟨u1,oa,ob,ea,eb,ho,he,h₁,h₂⟩ :=
      effectPath_split (encF s) (body.flatMap encF ++ rest) c t out events hpath
    have h₁' : EffectPath D namedTakeB c ((encF s).take (encF s).length) oa ea u1 := by
      simpa only [List.take_length] using h₁
    obtain ⟨a,s',q'',hstep,hoa,-,hcode⟩ := hFact.reverse ((p,sig q),c)
      (mem_of_lookupCode hc) s hs hph.1 (encF s).length le_rfl u1 oa ea h₁'
    obtain ⟨qnext,hactual,hsig⟩ := step_of_canon q s a s' q'' hstep
    have hnext : lookupCode ct (phStep p s,sig qnext) = some u1 := by
      rw [hsig]
      exact hcode rfl
    have hout : oa = encF s' := by
      simpa only [← step_encoding_length q s s' a qnext hactual,List.take_length] using hoa
    obtain ⟨body',used,q',u,o₂,e₁,e₂,hrun,ho',he',hcode',hpath'⟩ :=
      ih (phStep p s) qnext u1 (fun z hz => halpha z (List.mem_cons_of_mem s hz)) hph.2 hnext
        rest ob eb t h₂
    refine ⟨s' :: body',liveEntry q s a ++ used,q',u,o₂,ea ++ e₁,e₂,
      .cons q s s' qnext body body' q' used a hactual hrun,?_,
      by rw [he,he',List.append_assoc],by simpa only [List.foldl_cons] using hcode',hpath'⟩
    rw [ho,hout,ho',List.flatMap_cons,List.append_assoc]

/-! ## 4. W5: the exit output -/

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

/-- **W5 on an actual option path.** The path reads all but the last bit of the SELECT input
`rowWord dig cb probe p s`; the exit row reads the last bit into a live key. The written bits,
with the exit row's bit, are the stage-0 word of the same content. -/
theorem path_output (i : Fin 4) (dig : Bool × Bool) (cb : List (List (Bool × Bool)))
    (probe : List Bool) (p : ℕ) (s : Fin 4) (hp : 1 ≤ p ∧ p ≤ code.tiles.length)
    (hfr : Framed (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb
        probe))
    (v : List Bool) (hv : v = Tile.Construction.Select.Payload.rowWord code hcode dig cb probe p s)
    (L : Nat) (hL : L + 1 = v.length) (out events : List Bool) (u : Nat)
    (hpath : EffectPath (Tile.Construction.Family.Select.evenData i) namedTakeB 3 (v.take L) out
        events u)
    (r : Row) (hr : r ∈ (Tile.Construction.Family.Select.evenData i).rows) (hs : r.s = u)
        (hb : v[L]? = some r.b)
    (hlive : (Tile.Construction.Family.Select.evenData i).keyOf r.t < 4) :
    ∃ j, j < ((Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb
        probe).tab p s).length ∧
      out ++ [r.bp] = true :: Tile.Construction.Select.SiteIndex.bits (render
        (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe)
        (Tile.Construction.Passes.Out.CarriedWord.stage (p, s) j code.tiles.length 0)) := by
  set cc := Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe with
      hcc
  set body := rowF cc (selInMarks (p,s))
  have hv' : v = true :: (body ++ [Sym.E]).flatMap encF := by
    rw [hv,Tile.Construction.Select.Payload.rowWord,render_eq_rowF]
    rfl
  obtain ⟨hph,hfin⟩ := render_phRun cc hfr (selInMarks (p,s)) rfl
  have halpha := rowF_sel cc (p,s)
  have hFact := prefixEffectFact_even i
  have hE : (encF Sym.E).length = 6 := rfl
  have hflat : (body ++ [Sym.E]).flatMap encF = body.flatMap encF ++ encF Sym.E := by
    simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  have hlen : v.length = 1 + ((body.flatMap encF).length + 6) := by
    rw [hv',hflat,List.length_cons,List.length_append,hE]; omega
  have hLv : L = 1 + ((body.flatMap encF).length + 5) := by omega
  have htake : v.take L = true :: (body.flatMap encF ++ (encF Sym.E).take 5) := by
    rw [hv',hflat,hLv,Nat.add_comm 1,List.take_succ_cons]
    congr 1
    rw [List.take_append,List.take_of_length_le (by omega),Nat.add_sub_cancel_left]
  have hlast : (encF Sym.E)[5]? = some r.b := by
    rw [hv',hflat,hLv,Nat.add_comm 1,List.getElem?_cons_succ,
      List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at hb
    exact hb
  rw [htake] at hpath
  cases hpath with
  | cons _ _ _ out' events' _ r0 hr0 hs0 hb0 hk0 hrest =>
    have hhead : EffectPath (Tile.Construction.Family.Select.evenData i) namedTakeB 3 [true] [r0.bp]
        [namedTakeB 3 true r0.bp r0.t] r0.t :=
      .cons 3 true [] [] [] r0.t r0 hr0 hs0 hb0 hk0 (.nil r0.t)
    obtain ⟨hout0,-,hcode0⟩ := hFact.header_reverse r0.t [r0.bp] [namedTakeB 3 true r0.bp r0.t]
        hhead
    obtain ⟨body',used,q',u',o₂,e₁,e₂,hrun,ho,-,hcode',hE5⟩ :=
      select_body_split _ _ _ hFact body ph0 Tile.Construction.Select.Select.Data.q0 r0.t halpha hph
          hcode0
        ((encF Sym.E).take 5) out' events' u hrest
    rw [hfin] at hcode'
    have hx := mem_of_lookupCode hcode'
    have hku : 4 ≤ (Tile.Construction.Family.Select.evenData i).keyOf u :=
      terminal_active _ _ _ (treeOK_even i) (prefixLocalCheck_even i) _ hx rfl 5
        (by rw [hE]; omega) o₂ e₂ u hE5
    have hfull : EffectPath (Tile.Construction.Family.Select.evenData i) namedTakeB u'
        ((encF Sym.E).take 6) (o₂ ++ [r.bp]) (e₂ ++ [namedTakeB u r.b r.bp r.t]) r.t := by
      have h6 : (encF Sym.E).take 6 = (encF Sym.E).take 5 ++ [r.b] := by
        rw [List.take_add_one,hlast,Option.toList_some]
      rw [h6]
      exact hE5.append (.cons u r.b [] [] [] r.t r hr hs rfl hku (.nil r.t))
    have h6E : (encF Sym.E).take 6 = encF Sym.E := by rw [← hE, List.take_length]
    obtain ⟨hout,-⟩ := hFact.terminal_reverse _ hx rfl 6 (by rw [hE]) r.t _ _ hfull
    rw [h6E] at hout hfull
    -- the end check at this final-phase code: something was taken
    have hend := List.all_eq_true.mp (evenData_selEnd i) _ hx
    have hend' := List.all_eq_true.mp hend false (by simp)
    simp only [Bool.and_eq_true,beq_iff_eq] at hend'
    obtain ⟨hscan,hkey⟩ := hend'
    have hst := scan_eq (evenData_wf i) false hfull (by rw [hscan,hout])
    rw [hst] at hkey
    have htk : (sig q').2.2.2 = true := by
      by_contra hne
      have hne' : (sig q').2.2.2 = false := by simpa using hne
      simp only [hne',Bool.false_eq_true,
        evenData_liveKeys] at hkey
      have : (Tile.Construction.Family.Select.evenData i).keyOf r.t = 0 ∨
          (Tile.Construction.Family.Select.evenData i).keyOf r.t = 1 ∨
          (Tile.Construction.Family.Select.evenData i).keyOf r.t = 2 ∨
              (Tile.Construction.Family.Select.evenData i).keyOf r.t = 3 := by
        omega
      rcases this with h | h | h | h <;> rw [h] at hkey <;> simp at hkey
    have htaken : q'.taken.isSome = true := htk
    -- the semantic run over the whole input, under one schedule
    have hrunE : ARun Tile.Construction.Select.Select.Data.q0 (body ++ [Sym.E]) (body' ++ [Sym.E])
        q'
        (used ++ (liveEntry q' Sym.E Act.skip ++ [])) :=
      hrun.append (.cons q' Sym.E Sym.E q' [] [] q' [] Act.skip rfl (.nil q'))
    have hrender : body ++ [Sym.E] = render cc (selInMarks (p, s)) := (render_eq_rowF _ _).symm
    rw [hrender] at hrunE
    obtain ⟨acts,hscanO⟩ := scanO_of_arun_pairwise hrunE
      (arun_pairwise hrunE (count_render_seg cc p s) rfl)
    have hpass : Tile.Construction.Passes.Out.CarriedWord.selectPass acts
        (render cc (selInMarks (p, s))) =
        some (body' ++ [Sym.E], Tile.Construction.Passes.Out.CarriedWord.selectKey q') := by
      rw [Tile.Construction.Passes.Out.CarriedWord.selectPass,
          show (⟨false, false, false, 0, none⟩ : SState) =
        Tile.Construction.Select.Select.Data.q0 from rfl, hscanO]
      rfl
    rw [Tile.Construction.Passes.Out.CarriedWord.select_pass acts cc p hp.1 hp.2 s] at hpass
    cases hsr : Tile.Construction.Passes.Out.CarriedWord.selRun acts 0 none (cc.tab p s) with
    | none => rw [hsr] at hpass; simp at hpass
    | some x =>
      rw [hsr] at hpass
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpass
      obtain ⟨hw', hk'⟩ := hpass
      have hxs : x.isSome = true := by
        by_contra hn
        simp only [Tile.Construction.Passes.Out.CarriedWord.selectKey, htaken, ↓reduceIte, hn,
            Bool.false_eq_true] at hk'
        exact absurd hk' (by decide)
      obtain ⟨j, rfl⟩ := Option.isSome_iff_exists.mp hxs
      have hj : j < (cc.tab p s).length := by
        rcases Tile.Construction.Passes.Out.CarriedWord.selRun_lt acts 0 none (cc.tab p s) j hsr
            with h | h
        · simp at h
        · omega
      refine ⟨j, hj, ?_⟩
      have hb0 : r0.bp = true := by simpa using hout0
      rw [hb0, ho, ← Tile.Construction.Passes.Out.CarriedWord.selOutMarks_some (p, s) j
          code.tiles.length, hw',
        Tile.Construction.Select.SiteIndex.bits_append]
      simp only [List.cons_append, List.append_assoc, hout]
      rfl

/-- **W5 (SelectPathSemantic).** The live exit of the even SELECT table on the SELECT input
`rowWord dig cb probe p s` of a framed content writes the stage-0 word of that content, with T
on some ordinal `j` of the LIVE segment. -/
theorem select_exit_output {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion}
    {side : Fin 4} {odd : Bool}
    (exit : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit word side odd 3)
        (hodd : odd = false)
    (dig : Bool × Bool) (cb : List (List (Bool × Bool))) (probe : List Bool) (p : ℕ) (s : Fin 4)
    (hp : 1 ≤ p ∧ p ≤ code.tiles.length)
    (hfr : Framed (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb
        probe))
    (hw : word.bits = Tile.Construction.Select.Payload.rowWord code hcode dig cb probe p s) :
    ∃ j, j < ((Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb
        probe).tab p s).length ∧
      exit.output = true :: Tile.Construction.Select.SiteIndex.bits (render
        (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe)
        (Tile.Construction.Passes.Out.CarriedWord.stage (p, s) j code.tiles.length 0)) := by
  subst hodd
  obtain ⟨events, hev⟩ := effectPath_of_outputPath namedTakeB exit.trace.path
  have hlive : (Tile.Construction.Family.Select.evenData side).keyOf exit.trace.row.t < 4 := by
    have h := exit.live
    change (Tile.Construction.Family.Select.evenData side).keyOf exit.trace.row.t = _ at h
    rw [h]
    cases exit.key <;> decide
  have hbL : word.bits[exit.column.val]? = some exit.trace.row.b := by
    rw [exit.trace.read_eq]
    exact List.getElem?_eq_getElem exit.column.isLt
  exact path_output code hcode side dig cb probe p s hp hfr word.bits hw exit.column.val
    exit.final _ events _ hev exit.trace.row exit.trace.row_mem exit.trace.source_eq hbL hlive

/-! ## 5. RootCanon -/

/-- **RootCanon.** A dispatch root whose word is the live exit output of SELECT on the seed-counter
input `rowWord dig (seedCB n) (seedProbe n) p s` renders like `codeContent dig (seedCB n)
(seedProbe n)`, has LIVE `(p, s)`, and its chosen record is the exit's T ordinal. -/
theorem rootContent_of_output (ρ : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root)
    {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion} {side : Fin 4} {odd : Bool}
    (exit : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit word side odd 3)
        (hodd : odd = false)
    (dig : Bool × Bool) (p : ℕ) (s : Fin 4) (hp : 1 ≤ p ∧ p ≤ code.tiles.length)
    (hw : word.bits = Tile.Construction.Select.Payload.rowWord code hcode dig
      (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length) p s)
    (hρ : ρ.word.bits = exit.output) :
    Tile.Construction.Transport.RenderFields.RenderedEq ρ.content
        (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
        (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
            (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)) ∧
      ρ.live = (p, s) ∧
      exit.output = true :: Tile.Construction.Select.SiteIndex.bits (render
        (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
          (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
              (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length))
        (Tile.Construction.Passes.Out.CarriedWord.stage (p, s) ρ.chosen.val code.tiles.length
            0)) := by
  have hfr : Framed (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
      (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)) :=
    Tile.Construction.Seed.Input.seed_framed code hcode code.tiles.length
  obtain ⟨j, hj, hout⟩ := select_exit_output code hcode exit hodd dig _ _ p s hp hfr hw
  have h := ρ.word_eq
  rw [hρ, hout] at h
  have h' := List.cons.inj h |>.2
  have hc := Tile.Construction.Transport.RenderFields.render_fields_injective _ _ _ _ h'
  obtain ⟨hlv, hjc⟩ := Tile.Construction.Transport.RenderFields.render_stage_marks h' hp.1 hp.2 hj
  refine ⟨hc.symm, hlv.symm, ?_⟩
  rw [hout, hjc]

/-- **RootCanon, consumer form**: such a root is a `CanonicalRoot`. -/
theorem canonicalRoot_of_output (ρ : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root)
    {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion} {side : Fin 4} {odd : Bool}
    (exit : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit word side odd 3)
        (hodd : odd = false)
    (dig : Bool × Bool) (p : ℕ) (s : Fin 4) (hp : 1 ≤ p ∧ p ≤ code.tiles.length)
    (hw : word.bits = Tile.Construction.Select.Payload.rowWord code hcode dig
      (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length) p s)
    (hρ : ρ.word.bits = exit.output) :
    Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ ∧ ρ.live = (p, s) :=
  ⟨⟨dig, (rootContent_of_output code hcode ρ exit hodd dig p s hp hw hρ).1⟩,
    (rootContent_of_output code hcode ρ exit hodd dig p s hp hw hρ).2.1⟩

end Tile.Construction.Select.Output

#print axioms Tile.Construction.Select.Output.scanO_of_arun_pairwise
#print axioms Tile.Construction.Select.Output.count_render_seg
#print axioms Tile.Construction.Select.Output.select_body_split
#print axioms Tile.Construction.Select.Output.path_output
#print axioms Tile.Construction.Select.Output.select_exit_output
#print axioms Tile.Construction.Select.Output.rootContent_of_output
#print axioms Tile.Construction.Select.Output.canonicalRoot_of_output
