/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Take.PrimeRecognition
import Tile.Construction.Return.Take

/-! # Event-free SELECT prefixes have unique emitted output

The only action-dependent write is the flag T bit, encoded at index four.
Before that bit both actions emit the same prefix; once it has been observed,
an event-free prefix rules out TAKE. Completed symbols consequently have unique
successor states, allowing structural induction through the encoded word.
-/
set_option autoImplicit false
namespace Tile.Construction.Select.NoTakeOutput
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Passes.Out.CarriedWord Tile.Construction.Select.Select
open Tile.Construction.Select.PrefixEffect Tile.Construction.Take.PrimeRecognition
open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- With functional options, fixed input and output determine the annotated events
and the final control as well as the entire row sequence. -/
theorem effectPath_unique {D : Data} (hW : D.WF) (event : Nat → Bool → Bool → Nat → Bool) :
    ∀ {s : Nat} {input out events : List Bool} {t : Nat},
      EffectPath D event s input out events t →
      ∀ {out' events' : List Bool} {t' : Nat},
        EffectPath D event s input out' events' t' → out = out' → events = events' ∧ t = t' := by
  intro s input out events t h
  induction h with
  | nil s => intro out' events' t' h' hout; cases h'; exact ⟨rfl,rfl⟩
  | cons s b bs out events t r hr hs hb hk h ih =>
    intro out' events' t' h' hout
    cases h' with
    | cons _ _ _ out₂ events₂ _ r' hr' hs' hb' hk' h₂ =>
      have hbp : r'.bp = r.bp := ((List.cons.inj hout).1).symm
      have heq := Data.row_eq_of_opts _ hW.optsFun_prop r r' hr hr'
        (hs'.trans hs.symm) (hb'.trans hb.symm) hbp
      subst r'
      obtain ⟨hev,ht⟩ := ih h₂ (List.cons.inj hout).2
      exact ⟨congrArg (List.cons (event s b r.bp r.t)) hev,ht⟩

/-- Legal steps without a semantic TAKE have the same output and successor state. -/
theorem step_plain_unique
    (q : SState) (s : Sym) (a a' : Act) (u u' : Sym) (r r' : SState)
    (h : selectStep (fun _ => a) q s = some (u,r))
    (h' : selectStep (fun _ => a') q s = some (u',r'))
    (ha : semanticTake (sig q) s a = false)
    (ha' : semanticTake (sig q) s a' = false) : u = u' ∧ r = r' := by
  cases s
  case flag m em tb =>
    rcases q with ⟨b0,live,first,ord,taken⟩
    cases live <;> cases taken <;> cases m <;> cases a <;> cases a' <;>
      simp_all [selectStep, selMark, semanticTake, sig, isTake]
  all_goals simp_all [selectStep]

/-- The first four encoded output bits are independent of the chosen legal action. -/
theorem step_four_unique
    (q : SState) (s : Sym) (a a' : Act) (u u' : Sym) (r r' : SState)
    (h : selectStep (fun _ => a) q s = some (u,r))
    (h' : selectStep (fun _ => a') q s = some (u',r')) :
    (encF u).take 4 = (encF u').take 4 := by
  cases s
  case flag m em tb =>
    rcases q with ⟨b0,live,first,ord,taken⟩
    cases live <;> cases taken <;> cases m <;> cases a <;> cases a' <;>
      simp_all [selectStep, selMark, encF, enc] <;>
      rcases h with ⟨rfl,rfl⟩ <;> rcases h' with ⟨rfl,rfl⟩ <;> simp [encF,enc]
  all_goals simp_all [selectStep]

/-- Observing the fifth event as false excludes the semantic TAKE. -/
theorem zero_event_means_plain
    (q : SState) (s : Sym) (a : Act) (k : Nat) (hk : 5 ≤ k)
    (hz : ∀ e ∈ expectedEvents (sig q) s a k, e = false) :
    semanticTake (sig q) s a = false := by
  apply hz
  unfold expectedEvents
  apply List.mem_map.mpr
  refine ⟨4, List.mem_range.mpr (by omega), ?_⟩
  simp

/-- Any two equally long event-free cuts of one symbol emit identical output. -/
theorem step_zero_output_unique
    (q : SState) (s : Sym) (a a' : Act) (u u' : Sym) (r r' : SState) (k : Nat)
    (h : selectStep (fun _ => a) q s = some (u,r))
    (h' : selectStep (fun _ => a') q s = some (u',r'))
    (hz : ∀ e ∈ expectedEvents (sig q) s a k, e = false)
    (hz' : ∀ e ∈ expectedEvents (sig q) s a' k, e = false) :
    (encF u).take k = (encF u').take k := by
  by_cases hk : k ≤ 4
  · have h4 := step_four_unique q s a a' u u' r r' h h'
    calc
      (encF u).take k = ((encF u).take 4).take k := by
        simp only [List.take_take, Nat.min_eq_left hk]
      _ = ((encF u').take 4).take k := congrArg (fun x : List Bool => x.take k) h4
      _ = (encF u').take k := by simp only [List.take_take, Nat.min_eq_left hk]
  · obtain ⟨heq,-⟩ := step_plain_unique q s a a' u u' r r' h h'
      (zero_event_means_plain q s a k (by omega) hz)
      (zero_event_means_plain q s a' k (by omega) hz')
    rw [heq]

/-- Every symbol has at least five encoded bits. -/
theorem encF_five (s : Sym) : 5 ≤ (encF s).length := by
  cases s <;> simp [encF, enc]

/-- Semantic prefixes preserve the observed input length in both retained histories. -/
theorem semanticPrefix_lengths {q : SState} {word : List Sym}
    {input out events : List Bool} (h : SemanticPrefix q word input out events) :
    out.length = input.length ∧ events.length = input.length := by
  induction h with
  | cut q s rest a s' q' k hk step =>
    have he := step_encoding_length q s s' a q' step
    simp only [List.length_take, List.length_map, List.length_range,
      expectedEvents, he, Nat.min_eq_left hk, and_self]
  | next q s rest a s' q' input out events step tail ih =>
    have he := step_encoding_length q s s' a q' step
    simp only [List.length_append, expectedEvents, List.length_map, List.length_range,
      he, ih.1, ih.2, and_self]
  | terminal q k hk =>
    simp only [List.length_take, List.length_replicate, Nat.min_eq_left hk, and_self]

/-- Event-free semantic prefixes of one word with equal observed lengths have equal output.
Using lengths avoids imposing any uniqueness requirement on partial-step semantic states. -/
theorem semanticPrefix_zero_output_unique_length
    {q : SState} {word : List Sym} {input₁ input₂ out₁ out₂ ev₁ ev₂ : List Bool}
    (h₁ : SemanticPrefix q word input₁ out₁ ev₁)
    (h₂ : SemanticPrefix q word input₂ out₂ ev₂)
    (hlen : input₁.length = input₂.length)
    (z₁ : ∀ e ∈ ev₁, e = false) (z₂ : ∀ e ∈ ev₂, e = false) :
    out₁ = out₂ := by
  induction h₁ generalizing input₂ out₂ ev₂ with
  | cut q s rest a u r k hk step =>
    cases h₂ with
    | cut _ _ _ a' u' r' k' hk' step' =>
      have he : k = k' := by
        simpa only [List.length_take, Nat.min_eq_left hk, Nat.min_eq_left hk'] using hlen
      subst k'
      exact step_zero_output_unique q s a a' u u' r r' k step step' z₁ z₂
    | next _ _ _ a' u' r' input out events step' tail =>
      have hkfull : k = (encF s).length := by
        simp only [List.length_take, Nat.min_eq_left hk, List.length_append] at hlen
        omega
      have hi0 : input.length = 0 := by
        simp only [List.length_take, Nat.min_eq_left hk, List.length_append] at hlen
        omega
      have ho0 : out = [] := List.length_eq_zero_iff.mp
        ((semanticPrefix_lengths tail).1.trans hi0)
      have zhead : ∀ e ∈ expectedEvents (sig q) s a' k, e = false := by
        intro e he
        rw [hkfull] at he
        exact z₂ e (List.mem_append_left _ he)
      have he := step_zero_output_unique q s a a' u u' r r' k step step' z₁ zhead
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
    have zhead : ∀ e ∈ expectedEvents (sig q) s a (encF s).length, e = false :=
      fun e he => z₁ e (List.mem_append_left _ he)
    have ztail : ∀ e ∈ events, e = false := fun e he => z₁ e (List.mem_append_right _ he)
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
      have he := step_zero_output_unique q s a a' u u' r r' k step step'
        (by simpa only [hkfull] using zhead) z₂
      have hu := step_encoding_length q s u a r step
      have hleft : (encF u).take k = encF u := by
        rw [hkfull, ← hu, List.take_length]
      rw [hleft] at he
      simpa only [ho0, List.append_nil] using he
    | next _ _ _ a' u' r' input' out' events' step' tail' =>
      have zhead' : ∀ e ∈ expectedEvents (sig q) s a' (encF s).length, e = false :=
        fun e he => z₂ e (List.mem_append_left _ he)
      obtain ⟨hu,hr⟩ := step_plain_unique q s a a' u u' r r' step step'
        (zero_event_means_plain q s a _ (encF_five s) zhead)
        (zero_event_means_plain q s a' _ (encF_five s) zhead')
      subst u'
      subst r'
      have htlen : input.length = input'.length := by
        simpa only [List.length_append, Nat.add_left_cancel_iff] using hlen
      rw [ih tail' htlen ztail (fun e he => z₂ e (List.mem_append_right _ he))]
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

/-- Same-input event-free semantic prefixes have identical complete output. -/
theorem semanticPrefix_zero_output_unique
    {q : SState} {word : List Sym} {input out₁ out₂ ev₁ ev₂ : List Bool}
    (h₁ : SemanticPrefix q word input out₁ ev₁)
    (h₂ : SemanticPrefix q word input out₂ ev₂)
    (z₁ : ∀ e ∈ ev₁, e = false) (z₂ : ∀ e ∈ ev₂, e = false) : out₁ = out₂ :=
  semanticPrefix_zero_output_unique_length h₁ h₂ rfl z₁ z₂

/-- A step whose successor is still untaken cannot have emitted a semantic TAKE. -/
theorem step_plain_of_next_untaken
    (q : SState) (s : Sym) (a : Act) (u : Sym) (r : SState)
    (h : selectStep (fun _ => a) q s = some (u,r))
    (hr : r.taken.isSome = false) : semanticTake (sig q) s a = false := by
  cases s
  case flag m em tb =>
    rcases q with ⟨b0,live,first,ord,taken⟩
    cases live <;> cases taken <;> cases m <;> cases a <;>
      simp_all [selectStep, selMark, semanticTake, sig, isTake] <;>
      rcases h with ⟨rfl,rfl⟩ <;> simp_all
  all_goals simp only [semanticTake, Bool.and_false]

/-- The event list of a semantic TAKE consists of a plain prefix and its one final event. -/
theorem semanticTakePrefix_plain {q : SState} {word : List Sym}
    {input out events : List Bool} (h : SemanticTakePrefix q word input out events) :
    ∃ plain, events = plain ++ [true] ∧ ∀ e ∈ plain, e = false := by
  induction h with
  | here q s rest a u r hk step ht =>
    refine ⟨[false,false,false,false], ?_, ?_⟩
    · simp only [expectedEvents, ht]
      rfl
    · intro e he
      simpa only [List.mem_cons, List.not_mem_nil, or_false, or_self] using he
  | next q s rest a u r input out events step tail ih =>
    obtain ⟨plain,he,hplain⟩ := ih
    have hfalse := step_plain_of_next_untaken q s a u r step
        (Tile.Construction.Take.Sites.stp_untaken tail)
    refine ⟨expectedEvents (sig q) s a (encF s).length ++ plain, ?_, ?_⟩
    · rw [he, List.append_assoc]
    · intro e he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨i,hi,hie⟩ := List.mem_map.mp he
        simpa only [hfalse, Bool.and_false] using hie.symm
      · exact hplain e he

/-- Canonical installed TAKE recognition retains the unique final event and every plain
prefix event, including when several semantic presentations of the same word exist. -/
theorem canonicalTakePrefix_plain
    {code : CanonicalTargetCode 2} {hcode : code.Valid} {W : Nat} {v : List Bool}
    {p : Nat} {s : Fin 4} {input out events : List Bool}
    (h : CanonicalTakePrefix code hcode W v p s input out events) :
    ∃ plain, events = plain ++ [true] ∧ ∀ e ∈ plain, e = false := by
  obtain ⟨dig,cb,probe,hfr,hw,hv,ht⟩ := h
  cases ht with
  | header input out events tail =>
    obtain ⟨plain,he,hplain⟩ := semanticTakePrefix_plain tail
    refine ⟨false :: plain, ?_, ?_⟩
    · rw [he]; rfl
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · rfl
      · exact hplain e he

/-- The complete option path before an encoded semantic TAKE has only plain events. -/
theorem take_trace_events_false
    {code : CanonicalTargetCode 2} {hcode : code.Valid}
    (take : Tile.Construction.Prefix.Source.SelectStationRole) (hodd : take.odd = false)
    (htake : take.IsTake) (d : Fin 4) (hside : take.side =
        Tile.Construction.Seed.MacroSeedLane.sideIdx d)
    (W p : Nat) (s : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W take.word.bits p s) :
    ∃ events, EffectPath (Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd)
        namedTakeB
      3 (take.word.bits.take take.column.val) take.trace.writtenPrefix events take.trace.state ∧
      ∀ e ∈ events, e = false := by
  obtain ⟨events,hev⟩ := effectPath_of_outputPath namedTakeB take.trace.path
  have hD : Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd =
      Tile.Construction.Family.Select.evenData (Tile.Construction.Seed.MacroSeedLane.sideIdx
          d) := by rw [hodd,hside]; rfl
  have hrow : take.trace.row ∈ (Tile.Construction.Family.Select.evenData
      (Tile.Construction.Seed.MacroSeedLane.sideIdx d)).rows := by
    rw [← hD]; exact take.trace.row_mem
  have hbit : take.word.bits[take.column.val]? = some take.trace.row.b := by
    rw [List.getElem?_eq_getElem take.column.isLt, take.trace.read_eq]
  have hk := Tile.Construction.Invariant.StationTake.take_source_keyed take.side take.odd
      take.trace.row.s
    take.trace.row.b take.trace.row.bp take.trace.row.t htake.2
  rw [hD] at hk
  have hp : EffectPath (Tile.Construction.Family.Select.evenData
      (Tile.Construction.Seed.MacroSeedLane.sideIdx d)) namedTakeB
      3 (take.word.bits.take take.column.val) take.trace.writtenPrefix events take.trace.row.s := by
    rw [take.trace.source_eq, ← hD]; exact hev
  have ht := (canonical_current_iff_named code hcode d W take.word.bits p s hEnc
    take.column.val take.trace.row hrow hbit hk take.trace.writtenPrefix events hp).mpr htake.2
  obtain ⟨plain,hplain,hzero⟩ := canonicalTakePrefix_plain ht
  have he : events = plain := (List.append_inj' hplain rfl).1
  refine ⟨events,hev,?_⟩
  simpa only [he] using hzero

/-- The SELECT header preserves uniqueness of event-free body output. -/
theorem hsel_zero_output_unique
    {body : List Sym} {input out₁ out₂ ev₁ ev₂ : List Bool}
    (h₁ : HselSemanticPrefix body input out₁ ev₁)
    (h₂ : HselSemanticPrefix body input out₂ ev₂)
    (z₁ : ∀ e ∈ ev₁, e = false) (z₂ : ∀ e ∈ ev₂, e = false) : out₁ = out₂ := by
  cases h₁ with
  | empty => cases h₂; rfl
  | header input₁ out₁' ev₁' tail₁ =>
    cases h₂ with
    | header input₂ out₂' ev₂' tail₂ =>
      congr 1
      exact semanticPrefix_zero_output_unique tail₁ tail₂
        (fun e he => z₁ e (List.mem_cons_of_mem false he))
        (fun e he => z₂ e (List.mem_cons_of_mem false he))

/-- Every pair of installed event-free prefixes of the same encoded SELECT word
has identical emitted output and final numeric control. -/
theorem even_eventfree_output_unique
    {code : CanonicalTargetCode 2} (hcode : code.Valid)
    (side : Fin 4) (W : Nat) (v : List Bool) (p : Nat) (s : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W v p s)
    {input out₁ out₂ ev₁ ev₂ : List Bool} {t₁ t₂ : Nat}
    (hpre : input <+: v)
    (h₁ : EffectPath (Tile.Construction.Family.Select.evenData side) namedTakeB 3 input out₁ ev₁ t₁)
    (h₂ : EffectPath (Tile.Construction.Family.Select.evenData side) namedTakeB 3 input out₂ ev₂ t₂)
    (z₁ : ∀ e ∈ ev₁, e = false) (z₂ : ∀ e ∈ ev₂, e = false) :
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
  have hout := hsel_zero_output_unique hs₁ hs₂ z₁ z₂
  exact ⟨hout, Tile.Construction.Return.Take.outputPath_unique
    (Tile.Construction.Select.ExitTake.evenData_wf side) h₁.output h₂.output hout⟩

#print axioms take_trace_events_false
#print axioms semanticPrefix_zero_output_unique
#print axioms even_eventfree_output_unique
end Tile.Construction.Select.NoTakeOutput
