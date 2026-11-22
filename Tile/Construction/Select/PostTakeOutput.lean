/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Select.NoTakeOutput
import Tile.Construction.Select.Output

/-! # After the actual TAKE, SELECT has no fresh choice (M3 §7.3)

M3 §7.3: "the recorded positional TAKE fixes the chosen record, and subsequent semantic
stages have no fresh SELECT choice". In option-path form, for the even SELECT table on an
encoded SELECT word:

* `after_true_false`, `even_after_true`: once a semantic TAKE event has occurred, every
  later event is plain (`selMark` forbids a second TAKE and `taken` persists);
* `semanticPrefix_events_output_unique_length`, `even_events_output_unique`: two option
  paths on one input with the same event list have the same output and final control
  (the only action-dependent write is the T bit, observed by the event at index four);
* `post_take_unique`: two option paths on a prefix of the word that both pass the same
  TAKE prefix have the same output and final control (partial outputs included);
* `last_keyed`: the control before the last input bit is keyed (`terminal_active`).
-/
set_option autoImplicit false
namespace Tile.Construction.Select.PostTakeOutput
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Passes.Out.CarriedWord Tile.Construction.Select.Select
open Tile.Construction.Select.PrefixEffect Tile.Construction.Take.PrimeRecognition
open Tile.Construction.Select.ExitTake Tile.Construction.Select.Output
open Tile.Construction.Select.NoTakeOutput
open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-! ## 1. Semantic steps -/

/-- `taken` persists along SELECT steps. -/
theorem step_taken_mono (q : SState) (s : Sym) (a : Act) (u : Sym) (r : SState)
    (h : selectStep (fun _ => a) q s = some (u,r)) (hq : q.taken.isSome = true) :
    r.taken.isSome = true := by
  rcases q with ⟨b0,live,first,ord,taken⟩
  obtain ⟨k, rfl⟩ := Option.isSome_iff_exists.mp hq
  cases s
  case flag m em tb =>
    cases live <;> cases m <;> cases a <;>
      simp_all [selectStep, selMark] <;>
      rcases h with ⟨rfl,rfl⟩ <;> simp_all
  all_goals (simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ :=
              h; rfl)

/-- A taken state emits no semantic TAKE. -/
theorem semanticTake_of_taken (q : SState) (s : Sym) (a : Act) (hq : q.taken.isSome = true) :
    semanticTake (sig q) s a = false := by
  simp [semanticTake, sig, hq]

/-- A semantic TAKE makes the successor taken. -/
theorem take_next_taken (q : SState) (s : Sym) (a : Act) (u : Sym) (r : SState)
    (h : selectStep (fun _ => a) q s = some (u,r))
    (ht : semanticTake (sig q) s a = true) : r.taken.isSome = true := by
  by_contra hn
  have hf := step_plain_of_next_untaken q s a u r h (Bool.eq_false_iff.mpr hn)
  rw [hf] at ht
  exact Bool.false_ne_true ht

/-- A semantic TAKE uses the TAKE action. -/
theorem act_of_semanticTake (g : Bool × Bool × Bool × Bool) (s : Sym) (a : Act)
    (h : semanticTake g s a = true) : a = Act.take := by
  cases a with
  | take => rfl
  | skip =>
    exfalso
    cases s with
    | flag m e t => cases m <;> simp [semanticTake, isTake] at h
    | _ => simp [semanticTake] at h

/-- Legal steps with the same semantic TAKE flag have the same output and successor. -/
theorem step_same_take_unique (q : SState) (s : Sym) (a a' : Act) (u u' : Sym) (r r' : SState)
    (h : selectStep (fun _ => a) q s = some (u,r))
    (h' : selectStep (fun _ => a') q s = some (u',r'))
    (ht : semanticTake (sig q) s a = semanticTake (sig q) s a') : u = u' ∧ r = r' := by
  cases hst : semanticTake (sig q) s a with
  | false =>
    exact step_plain_unique q s a a' u u' r r' h h' hst (ht ▸ hst)
  | true =>
    have hst' : semanticTake (sig q) s a' = true := ht ▸ hst
    have ha := act_of_semanticTake _ s a hst
    have ha' := act_of_semanticTake _ s a' hst'
    subst ha; subst ha'
    rw [h] at h'
    have := Option.some.inj h'
    simp only [Prod.mk.injEq] at this
    exact this

/-! ## 2. Expected events -/

theorem expected_get {g : Bool × Bool × Bool × Bool} {s : Sym} {a : Act} {k j : Nat} {x : Bool}
    (h : (expectedEvents g s a k)[j]? = some x) :
    x = (decide (j = 4) && semanticTake g s a) := by
  unfold expectedEvents at h
  obtain ⟨hlt, hx⟩ := List.getElem?_eq_some_iff.mp h
  simp only [List.getElem_map, List.getElem_range] at hx
  exact hx.symm

theorem expected_four {g : Bool × Bool × Bool × Bool} {s : Sym} {a : Act} {k : Nat}
    (hk : 4 < k) : (expectedEvents g s a k)[4]? = some (semanticTake g s a) := by
  have hlen : 4 < (expectedEvents g s a k).length := by
    simp only [expectedEvents, List.length_map, List.length_range]; exact hk
  rw [List.getElem?_eq_getElem hlen]
  congr 1
  have h := expected_get (List.getElem?_eq_getElem hlen)
  simpa using h

/-- A true expected event is the TAKE event at index four; later events are plain. -/
theorem expected_after_true {g : Bool × Bool × Bool × Bool} {s : Sym} {a : Act} {k : Nat}
    {e₁ e₂ : List Bool} (h : expectedEvents g s a k = e₁ ++ true :: e₂) :
    semanticTake g s a = true ∧ ∀ e ∈ e₂, e = false := by
  have h1 : (expectedEvents g s a k)[e₁.length]? = some true := by
    rw [h, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
  have hx := expected_get h1
  have h4 : e₁.length = 4 ∧ semanticTake g s a = true := by
    have hx' := hx.symm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx'
    exact hx'
  refine ⟨h4.2, ?_⟩
  intro e he
  obtain ⟨i, hi, hm⟩ := List.getElem_of_mem he
  have h2 : (expectedEvents g s a k)[e₁.length + (i+1)]? = some e := by
    rw [h, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_cons_succ, List.getElem?_eq_getElem hi, hm]
  have hy := expected_get h2
  rw [h4.1, show decide (4 + (i+1) = 4) = false from decide_eq_false (by omega)] at hy
  simpa using hy

/-! ## 3. Semantic prefixes -/

/-- After a taken state every event is plain. -/
theorem taken_events_false {q : SState} {word : List Sym} {input out events : List Bool}
    (h : SemanticPrefix q word input out events) :
    q.taken.isSome = true → ∀ e ∈ events, e = false := by
  induction h with
  | cut q s rest a u r k hk step =>
    intro hq e he
    obtain ⟨n, -, rfl⟩ := List.mem_map.mp he
    simp [semanticTake_of_taken q s a hq]
  | next q s rest a u r input out events step tail ih =>
    intro hq e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨n, -, rfl⟩ := List.mem_map.mp he
      simp [semanticTake_of_taken q s a hq]
    · exact ih (step_taken_mono q s a u r step hq) e he
  | terminal q k hk =>
    intro _ e he
    exact List.eq_of_mem_replicate he

/-- **At most one semantic TAKE.** Every event after a true event is plain. -/
theorem after_true_false {q : SState} {word : List Sym} {input out events : List Bool}
    (h : SemanticPrefix q word input out events) :
    ∀ {e₁ e₂ : List Bool}, events = e₁ ++ true :: e₂ → ∀ e ∈ e₂, e = false := by
  induction h with
  | cut q s rest a u r k hk step =>
    intro e₁ e₂ he
    exact (expected_after_true he).2
  | next q s rest a u r input out events step tail ih =>
    intro e₁ e₂ he
    rcases List.append_eq_append_iff.mp he with ⟨a', -, h2⟩ | ⟨c', h1, h2⟩
    · exact ih h2
    · cases c' with
      | nil =>
        exact ih (e₁ := []) (by simpa using h2.symm)
      | cons y c'' =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        obtain ⟨ht, hc⟩ := expected_after_true h1
        have hz := taken_events_false tail (take_next_taken q s a u r step ht)
        intro e he
        rcases List.mem_append.mp he with he | he
        · exact hc e he
        · exact hz e he
  | terminal q k hk =>
    intro e₁ e₂ he
    have hm : true ∈ List.replicate k false := by rw [he]; simp
    exact absurd (List.eq_of_mem_replicate hm) (by decide)

/-- Two cuts of one symbol with the same events emit identical output. -/
theorem events_step_output (q : SState) (s : Sym) (a a' : Act) (u u' : Sym) (r r' : SState)
    (k : Nat)
    (h : selectStep (fun _ => a) q s = some (u,r))
    (h' : selectStep (fun _ => a') q s = some (u',r'))
    (hev : expectedEvents (sig q) s a k = expectedEvents (sig q) s a' k) :
    (encF u).take k = (encF u').take k := by
  by_cases hk : k ≤ 4
  · have h4 := step_four_unique q s a a' u u' r r' h h'
    calc
      (encF u).take k = ((encF u).take 4).take k := by
        simp only [List.take_take, Nat.min_eq_left hk]
      _ = ((encF u').take 4).take k := congrArg (fun x : List Bool => x.take k) h4
      _ = (encF u').take k := by simp only [List.take_take, Nat.min_eq_left hk]
  · have h4 := congrArg (fun l : List Bool => l[4]?) hev
    rw [expected_four (by omega), expected_four (by omega)] at h4
    obtain ⟨heq, -⟩ := step_same_take_unique q s a a' u u' r r' h h' (Option.some.inj h4)
    rw [heq]

/-- **Equal events, equal output.** Semantic prefixes of one word with equal observed
lengths and equal event lists have equal output. -/
theorem semanticPrefix_events_output_unique_length
    {q : SState} {word : List Sym} {input₁ input₂ out₁ out₂ ev₁ ev₂ : List Bool}
    (h₁ : SemanticPrefix q word input₁ out₁ ev₁)
    (h₂ : SemanticPrefix q word input₂ out₂ ev₂)
    (hlen : input₁.length = input₂.length) (hev : ev₁ = ev₂) :
    out₁ = out₂ := by
  induction h₁ generalizing input₂ out₂ ev₂ with
  | cut q s rest a u r k hk step =>
    cases h₂ with
    | cut _ _ _ a' u' r' k' hk' step' =>
      have he : k = k' := by
        simpa only [List.length_take, Nat.min_eq_left hk, Nat.min_eq_left hk'] using hlen
      subst k'
      exact events_step_output q s a a' u u' r r' k step step' hev
    | next _ _ _ a' u' r' input out events step' tail =>
      have hkfull : k = (encF s).length := by
        simp only [List.length_take, Nat.min_eq_left hk, List.length_append] at hlen
        omega
      have hi0 : input.length = 0 := by
        simp only [List.length_take, Nat.min_eq_left hk, List.length_append] at hlen
        omega
      have ho0 : out = [] := List.length_eq_zero_iff.mp
        ((semanticPrefix_lengths tail).1.trans hi0)
      have he0 : events = [] := List.length_eq_zero_iff.mp
        ((semanticPrefix_lengths tail).2.trans hi0)
      rw [he0, List.append_nil, ← hkfull] at hev
      have he := events_step_output q s a a' u u' r r' k step step' hev
      have hu' := step_encoding_length q s u' a' r' step'
      have hright : (encF u').take k = encF u' := by
        rw [hkfull, ← hu', List.take_length]
      rw [hright] at he
      simpa only [ho0, List.append_nil] using he
    | terminal _ k' hk' =>
      have he : k = k' := by
        simpa only [List.length_take, Nat.min_eq_left hk, Nat.min_eq_left hk'] using hlen
      have hu : u = Sym.E := by
        have hh := step
        simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at hh
        exact hh.1.symm
      subst u
      rw [he]
  | next q s rest a u r input out events step tail ih =>
    cases h₂ with
    | cut _ _ _ a' u' r' k hk step' =>
      have hkfull : k = (encF s).length := by
        simp only [List.length_take, Nat.min_eq_left hk, List.length_append] at hlen
        omega
      have hi0 : input.length = 0 := by
        simp only [List.length_take, Nat.min_eq_left hk, List.length_append] at hlen
        omega
      have ho0 : out = [] := List.length_eq_zero_iff.mp
        ((semanticPrefix_lengths tail).1.trans hi0)
      have he0 : events = [] := List.length_eq_zero_iff.mp
        ((semanticPrefix_lengths tail).2.trans hi0)
      rw [he0, List.append_nil, hkfull] at hev
      have he := events_step_output q s a a' u u' r r' (encF s).length step step' hev
      have hu := step_encoding_length q s u a r step
      have hleft : (encF u).take (encF s).length = encF u := by
        rw [← hu, List.take_length]
      rw [hleft] at he
      rw [ho0, List.append_nil, he, hkfull]
    | next _ _ _ a' u' r' input' out' events' step' tail' =>
      have hsplit := List.append_inj hev (by simp only [expectedEvents, List.length_map,
        List.length_range])
      obtain ⟨hE, hev'⟩ := hsplit
      have h4 := congrArg (fun l : List Bool => l[4]?) hE
      have h5 := encF_five s
      rw [expected_four (by omega), expected_four (by omega)] at h4
      obtain ⟨hu, hr⟩ := step_same_take_unique q s a a' u u' r r' step step' (Option.some.inj h4)
      subst u'
      subst r'
      have htlen : input.length = input'.length := by
        simpa only [List.length_append, Nat.add_left_cancel_iff] using hlen
      rw [ih tail' htlen hev']
    | terminal _ k hk =>
      cases tail
  | terminal q k hk =>
    cases h₂ with
    | cut _ _ _ a' u' r' k' hk' step' =>
      have he : k = k' := by
        simpa only [List.length_take, Nat.min_eq_left hk, Nat.min_eq_left hk'] using hlen
      have hu : u' = Sym.E := by
        have hh := step'
        simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at hh
        exact hh.1.symm
      subst u'
      rw [he]
    | next _ _ _ _ _ _ _ _ _ _ tail' => cases tail'
    | terminal _ k' hk' =>
      have he : k = k' := by
        simpa only [List.length_take, Nat.min_eq_left hk, Nat.min_eq_left hk'] using hlen
      rw [he]

/-! ## 4. The SELECT header and the even table -/

theorem hsel_events_output_unique
    {body : List Sym} {input out₁ out₂ ev₁ ev₂ : List Bool}
    (h₁ : HselSemanticPrefix body input out₁ ev₁)
    (h₂ : HselSemanticPrefix body input out₂ ev₂) (hev : ev₁ = ev₂) : out₁ = out₂ := by
  cases h₁ with
  | empty => cases h₂; rfl
  | header input₁ out₁' ev₁' tail₁ =>
    cases h₂ with
    | header input₂ out₂' ev₂' tail₂ =>
      congr 1
      exact semanticPrefix_events_output_unique_length tail₁ tail₂ rfl (List.cons.inj hev).2

theorem hsel_after_true {body : List Sym} {input out events : List Bool}
    (h : HselSemanticPrefix body input out events) {e₁ e₂ : List Bool}
    (he : events = e₁ ++ true :: e₂) : ∀ e ∈ e₂, e = false := by
  cases h with
  | empty => cases e₁ <;> simp at he
  | header input out' ev tail =>
    cases e₁ with
    | nil => simp at he
    | cons y e₁' =>
      simp only [List.cons_append, List.cons.injEq] at he
      exact after_true_false tail he.2

variable {code : CanonicalTargetCode 2} (hcode : code.Valid)

/-- Two option paths of the even SELECT table on one prefix of an encoded word with the
same event list have the same output and final control. -/
theorem even_events_output_unique
    (side : Fin 4) (W : Nat) (v : List Bool) (p : Nat) (s : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W v p s)
    {input out₁ out₂ ev₁ ev₂ : List Bool} {t₁ t₂ : Nat}
    (hpre : input <+: v)
    (h₁ : EffectPath (Tile.Construction.Family.Select.evenData side) namedTakeB 3 input out₁ ev₁ t₁)
    (h₂ : EffectPath (Tile.Construction.Family.Select.evenData side) namedTakeB 3 input out₂ ev₂ t₂)
    (hev : ev₁ = ev₂) :
    out₁ = out₂ ∧ t₁ = t₂ := by
  obtain ⟨_, dig, cb, probe, hfr, hw, hv⟩ := hEnc
  let cc := Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe
  let body := rowF cc (selInMarks (p,s))
  have hv' : v = true :: (body ++ [Sym.E]).flatMap encF := by
    rw [hv, Tile.Construction.Select.Payload.rowWord, render_eq_rowF]
    rfl
  have hword : input <+: true :: (body ++ [Sym.E]).flatMap encF := by
    rw [← hv']; exact hpre
  obtain ⟨hph,hfin⟩ := render_phRun cc hfr (selInMarks (p,s)) rfl
  have halpha := rowF_sel cc (p,s)
  have hfact := prefixEffectFact_even side
  have hs₁ := hsel_prefix_effect (Tile.Construction.Family.Select.evenData side) (evenCode side) 3
      hfact
    body halpha hph hfin input out₁ ev₁ t₁ hword h₁
  have hs₂ := hsel_prefix_effect (Tile.Construction.Family.Select.evenData side) (evenCode side) 3
      hfact
    body halpha hph hfin input out₂ ev₂ t₂ hword h₂
  have hout := hsel_events_output_unique hs₁ hs₂ hev
  exact ⟨hout, Tile.Construction.Return.Take.outputPath_unique
    (Tile.Construction.Select.ExitTake.evenData_wf side) h₁.output h₂.output hout⟩

/-- On an option path of the even SELECT table, every event after a true event is plain. -/
theorem even_after_true
    (side : Fin 4) (W : Nat) (v : List Bool) (p : Nat) (s : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W v p s)
    {input out ev : List Bool} {t : Nat} (hpre : input <+: v)
    (h : EffectPath (Tile.Construction.Family.Select.evenData side) namedTakeB 3 input out ev t)
    {e₁ e₂ : List Bool} (he : ev = e₁ ++ true :: e₂) : ∀ e ∈ e₂, e = false := by
  obtain ⟨_, dig, cb, probe, hfr, hw, hv⟩ := hEnc
  let cc := Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe
  let body := rowF cc (selInMarks (p,s))
  have hv' : v = true :: (body ++ [Sym.E]).flatMap encF := by
    rw [hv, Tile.Construction.Select.Payload.rowWord, render_eq_rowF]
    rfl
  have hword : input <+: true :: (body ++ [Sym.E]).flatMap encF := by
    rw [← hv']; exact hpre
  obtain ⟨hph,hfin⟩ := render_phRun cc hfr (selInMarks (p,s)) rfl
  have halpha := rowF_sel cc (p,s)
  have hfact := prefixEffectFact_even side
  have hs := hsel_prefix_effect (Tile.Construction.Family.Select.evenData side) (evenCode side) 3
      hfact
    body halpha hph hfin input out ev t hword h
  exact hsel_after_true hs he

/-- **No fresh choice after the TAKE.** Two option paths of the even SELECT table on the
same prefix of an encoded word, both extending the same TAKE prefix `T` (whose events end
with the TAKE event), have the same output and final control. -/
theorem post_take_unique
    (side : Fin 4) (W : Nat) (v : List Bool) (p : Nat) (s : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W v p s)
    {k : Nat} {T E : List Bool} {tT : Nat}
    (hT : EffectPath (Tile.Construction.Family.Select.evenData side) namedTakeB 3 (v.take (k+1)) T
        (E ++ [true]) tT)
    {n : Nat} (hkn : k + 1 ≤ n) (hn : n ≤ v.length)
    {o₁ o₂ ev₁ ev₂ : List Bool} {t₁ t₂ : Nat}
    (h₁ : EffectPath (Tile.Construction.Family.Select.evenData side) namedTakeB 3 (v.take n) o₁ ev₁
        t₁)
    (h₂ : EffectPath (Tile.Construction.Family.Select.evenData side) namedTakeB 3 (v.take n) o₂ ev₂
        t₂)
    (hp₁ : T <+: o₁) (hp₂ : T <+: o₂) : o₁ = o₂ ∧ t₁ = t₂ := by
  have hW := Tile.Construction.Select.ExitTake.evenData_wf side
  have hsplit : v.take n = v.take (k+1) ++ (v.drop (k+1)).take (n - (k+1)) := by
    conv_lhs => rw [show n = (k+1) + (n - (k+1)) by omega, List.take_add]
  have hTlen : T.length = k + 1 := by
    rw [hT.lengths.1, List.length_take]; omega
  have key : ∀ {o ev : List Bool} {t : Nat},
      EffectPath (Tile.Construction.Family.Select.evenData side) namedTakeB 3 (v.take n) o ev t →
          T <+: o →
      ∃ g, ev = E ++ true :: g ∧ ∀ e ∈ g, e = false := by
    intro o ev t h hp
    have h' := h
    rw [hsplit] at h'
    obtain ⟨u, a₁, a₂, f₁, f₂, ho, he, P₁, P₂⟩ := effectPath_split _ _ _ _ _ _ h'
    have hlen₁ : a₁.length = k + 1 := by
      rw [P₁.lengths.1, List.length_take]; omega
    obtain ⟨tl, htl⟩ := hp
    rw [ho] at htl
    have ha : T = a₁ := (List.append_inj htl (hTlen.trans hlen₁.symm)).1
    have hf : f₁ = E ++ [true] :=
      (effectPath_unique hW namedTakeB P₁ hT ha.symm).1
    have hev : ev = E ++ true :: f₂ := by rw [he, hf]; simp
    exact ⟨f₂, hev, even_after_true hcode side W v p s hEnc (List.take_prefix n v) h hev⟩
  obtain ⟨g₁, he₁, hz₁⟩ := key h₁ hp₁
  obtain ⟨g₂, he₂, hz₂⟩ := key h₂ hp₂
  have hl₁ := h₁.lengths.2
  have hl₂ := h₂.lengths.2
  have hglen : g₁.length = g₂.length := by
    rw [he₁] at hl₁; rw [he₂] at hl₂
    simp only [List.length_append, List.length_cons] at hl₁ hl₂
    omega
  have hg : g₁ = g₂ := by
    rw [List.eq_replicate_iff.mpr ⟨rfl, hz₁⟩, List.eq_replicate_iff.mpr ⟨rfl, hz₂⟩, hglen]
  exact even_events_output_unique hcode side W v p s hEnc (List.take_prefix n v) h₁ h₂
    (by rw [he₁, he₂, hg])

/-- **The control before the last input bit is keyed.** -/
theorem last_keyed (i : Fin 4) (dig : Bool × Bool) (cb : List (List (Bool × Bool)))
    (probe : List Bool) (p : ℕ) (s : Fin 4)
    (hfr : Framed (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb
        probe))
    (v : List Bool) (hv : v = Tile.Construction.Select.Payload.rowWord code hcode dig cb probe p s)
    (L : Nat) (hL : L + 1 = v.length) (out events : List Bool) (u : Nat)
    (hpath : EffectPath (Tile.Construction.Family.Select.evenData i) namedTakeB 3 (v.take L) out
        events u) :
    4 ≤ (Tile.Construction.Family.Select.evenData i).keyOf u := by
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
  rw [htake] at hpath
  cases hpath with
  | cons _ _ _ out' events' _ r0 hr0 hs0 hb0 hk0 hrest =>
    have hhead : EffectPath (Tile.Construction.Family.Select.evenData i) namedTakeB 3 [true] [r0.bp]
        [namedTakeB 3 true r0.bp r0.t] r0.t :=
      .cons 3 true [] [] [] r0.t r0 hr0 hs0 hb0 hk0 (.nil r0.t)
    obtain ⟨-,-,hcode0⟩ := hFact.header_reverse r0.t [r0.bp] [namedTakeB 3 true r0.bp r0.t] hhead
    obtain ⟨body',used,q',u',o₂,e₁,e₂,hrun,ho,-,hcode',hE5⟩ :=
      select_body_split _ _ _ hFact body ph0 Tile.Construction.Select.Select.Data.q0 r0.t halpha hph
          hcode0
        ((encF Sym.E).take 5) out' events' u hrest
    rw [hfin] at hcode'
    have hx := mem_of_lookupCode hcode'
    exact terminal_active _ _ _ (treeOK_even i) (prefixLocalCheck_even i) _ hx rfl 5
      (by rw [hE]; omega) o₂ e₂ u hE5

end Tile.Construction.Select.PostTakeOutput

#print axioms Tile.Construction.Select.PostTakeOutput.after_true_false
#print axioms Tile.Construction.Select.PostTakeOutput.semanticPrefix_events_output_unique_length
#print axioms Tile.Construction.Select.PostTakeOutput.even_events_output_unique
#print axioms Tile.Construction.Select.PostTakeOutput.even_after_true
#print axioms Tile.Construction.Select.PostTakeOutput.post_take_unique
#print axioms Tile.Construction.Select.PostTakeOutput.last_keyed
