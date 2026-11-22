/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.PrefixEffect
public import Tile.Construction.Select.PrefixEffectBF
public import Tile.Construction.Select.PrefixEffectBF1e
public import Tile.Construction.Select.PrefixEffectBF2e
public import Tile.Construction.Select.PrefixEffectBF3e
public import Tile.Construction.Select.RowNamesTransfer
public import Tile.Construction.Select.SpellInj
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.Generated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Race.Generated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Passes.Tdn.KCells
import Tile.Checker.FiniteSeedCertificate
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Tile.Construction.Seed.ColumnsTdnGenerated
import all Tile.Construction.Family.OriginEProbeData
import all Tile.Construction.Prefix.EvenLabelData

@[expose] public section


/-! Semantic TAKE on actual even source rows retains its two source names and
the installed frame. Canonical-prefix authentication is supplied by the
bidirectional prefix-effect checker, rather than a chosen physical schedule. -/
set_option autoImplicit false
namespace Tile.Construction.Take.PrimeRecognition

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Select.Select
open Tile.Construction.Native.CommonSelectSourceDecoder
open Tile.Construction.Native.SelectClassifier
open Tile.Construction.Select.PrefixEffect

/-- A true edge annotation exposes the actual two entries of the shared
source-name array together with both bit fields. -/
theorem namedTake_names (s t : Nat) (b bp : Bool) (h : namedTakeB s b bp t = true) :
    ∃ a z : StateName, Tile.Construction.Family.SelectSpelling.stationStateNames[s]? = some a ∧
      Tile.Construction.Family.SelectSpelling.stationStateNames[t]? = some z ∧
      b = false ∧ bp = true ∧ Tile.Construction.Take.Prime.SemTake a z := by
  cases hs : Tile.Construction.Family.SelectSpelling.stationStateNames[s]? with
  | none => simp [namedTakeB,hs] at h
  | some a =>
    cases ht : Tile.Construction.Family.SelectSpelling.stationStateNames[t]? with
    | none => simp [namedTakeB,hs,ht] at h
    | some z => exact ⟨a,z,rfl,rfl,(namedTakeB_spec s t b bp a z hs ht).mp h⟩

/-- The existing String ABI is the pointwise text image of the semantic map. -/
theorem stationNames_of_semantic {n : Nat} {s : StateName}
    (h : Tile.Construction.Family.SelectSpelling.stationStateNames[n]? = some s) :
    Tile.Construction.Family.SelectSpelling.stationNames[n]? = some s.text := by
  simp only [Tile.Construction.Family.SelectSpelling.stationNames,Array.getElem?_map,h,
      Option.map_some]

/-- Text equality reflects equality of the existing semantic name entry. -/
theorem stationSemantic_of_text {n : Nat} {s : StateName}
    (h : Tile.Construction.Family.SelectSpelling.stationNames[n]? = some s.text) :
    Tile.Construction.Family.SelectSpelling.stationStateNames[n]? = some s := by
  simp only [Tile.Construction.Family.SelectSpelling.stationNames,Array.getElem?_map] at h
  obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp h
  have heq := Tile.Construction.Select.SpellInj.text_inj a s he
  subst a
  exact ha

/-- The exact named annotation gives a prime TAKE on the actual installed
upward even store face, with the same two names and cbpFrameIndex. -/
theorem takePrime_of_named_row (i : Fin 4) (k : Nat) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.evenData i).rows)
    (hn : namedTakeB r.s r.b r.bp r.t = true) :
    renderedCommit i false true r ∈ (Tile.Construction.Family.Select.physicalFamily i).stock ∧
      Tile.Construction.Take.Prime.TakePrime i k (renderedCommit i false true r) := by
  obtain ⟨a,z,hs,ht,hb,hbp,hsem⟩ := namedTake_names r.s r.t r.b r.bp hn
  refine ⟨renderedCommit_mem_physical i false true r hr hb hbp,a,z,hsem,?_⟩
  rw [renderedCommit_up,
    Tile.Construction.Select.SkipRows.renderedCommit_store_spelling_of_rowNames i false true r
      (stationNames_of_semantic hs) (stationNames_of_semantic ht)]
  simp only [Bool.false_eq_true,if_false]

/-- The fixed even state field contains no comma. -/
theorem even_state_comma_free (s : StateName) :
    ',' ∉ (stateSpell .e s).toList := by
  simp [stateSpell,Tile.Construction.Labels.SourceSpell.Parity.text,String.toList_append,
      s.comma_free]

/-- The fixed-even true store spelling retains both semantic state names. -/
theorem storeLabel_even_true_pair_inj (i : Fin 4) (s t s' t' : StateName)
    (h : storeLabel i .e true s t = storeLabel i .e true s' t') :
    s = s' ∧ t = t' := by
  simp only [storeLabel,wrap_eq,Tile.Construction.Labels.SourceSpell.lab] at h
  simp only [String.intercalate_cons_cons,String.intercalate_singleton,
    String.append_assoc,String.append_right_inj] at h
  obtain ⟨hs,hrest⟩ := Tile.Construction.Passes.Delay.SpellingFields.string_separator_inj ',' _ _ _
      _
    (even_state_comma_free s) (even_state_comma_free s')
    (by simpa only [show String.singleton ',' = "," from rfl,String.append_assoc] using h)
  simp only [String.append_assoc,String.append_right_inj] at hrest
  obtain ⟨ht,_⟩ := Tile.Construction.Passes.Delay.SpellingFields.string_separator_inj ',' _ _ _ _
    (even_state_comma_free t) (even_state_comma_free t')
    (by simpa only [show String.singleton ',' = "," from rfl,String.append_assoc] using hrest)
  have hsText : s.text = s'.text := by
    simpa only [stateSpell,String.append_assoc,String.append_right_inj] using hs
  have htText : t.text = t'.text := by
    simpa only [stateSpell,String.append_assoc,String.append_right_inj] using ht
  exact ⟨Tile.Construction.Select.SpellInj.text_inj s s' hsText,
      Tile.Construction.Select.SpellInj.text_inj t t' htText⟩

/-- The semantic TAKE guard is a live, still untaken y/f flag and the
TAKE action. The installed written bit does not define this guard. -/
theorem semanticTake_spec (g : Bool × Bool × Bool × Bool)
    (s : Tile.Construction.Passes.Out.CarriedWord.Sym)
    (a : Tile.Construction.Encoding.SelectionAutomaton.Act) :
    semanticTake g s a = true ↔ g.2.1 = true ∧ g.2.2.2 = false ∧ a = .take ∧
      ∃ m em t, s = .flag m em t ∧ (m = .y ∨ m = .f) := by
  cases s with
  | flag m em t => cases m <;> cases a <;> simp [semanticTake,isTake,and_assoc]
  | _ => cases a <;> simp [semanticTake,isTake]

/-- The fifth observed event is precisely the independent semantic guard. -/
theorem expectedEvents_fifth (g : Bool × Bool × Bool × Bool)
    (s : Tile.Construction.Passes.Out.CarriedWord.Sym)
    (a : Tile.Construction.Encoding.SelectionAutomaton.Act) :
    (expectedEvents g s a 5)[4]? = some (semanticTake g s a) := by
  rfl

/-- Split an actual history by input while preserving both output vectors
and the same actual intermediate table state. -/
theorem effectPath_split {D : Data} {edge : Nat → Bool → Bool → Nat → Bool} :
    ∀ (i₁ i₂ : List Bool) (s t : Nat) (out events : List Bool),
      EffectPath D edge s (i₁ ++ i₂) out events t →
      ∃ u o₁ o₂ e₁ e₂, out = o₁ ++ o₂ ∧ events = e₁ ++ e₂ ∧
        EffectPath D edge s i₁ o₁ e₁ u ∧ EffectPath D edge u i₂ o₂ e₂ t := by
  intro i₁
  induction i₁ with
  | nil =>
    intro i₂ s t out events h
    exact ⟨s,[],out,[],events,rfl,rfl,.nil s,h⟩
  | cons b bs ih =>
    intro i₂ s t out events h
    cases h with
    | cons _ _ _ out events _ r hr hs hb hk hrest =>
      obtain ⟨u,o₁,o₂,e₁,e₂,ho,he,h₁,h₂⟩ := ih i₂ r.t t out events hrest
      exact ⟨u,r.bp :: o₁,o₂,edge s b r.bp r.t :: e₁,e₂,
        congrArg (List.cons r.bp) ho,congrArg (List.cons (edge s b r.bp r.t)) he,
        .cons s b bs o₁ e₁ u r hr hs hb hk h₁,h₂⟩

/-- The representative-state check lifts back to the actual semantic state,
retaining its ordinal and its successor signature. -/
theorem step_of_canon (q : Tile.Construction.Passes.Out.CarriedWord.SState)
    (s : Tile.Construction.Passes.Out.CarriedWord.Sym)
    (a : Tile.Construction.Encoding.SelectionAutomaton.Act)
        (s' : Tile.Construction.Passes.Out.CarriedWord.Sym)
    (q' : Tile.Construction.Passes.Out.CarriedWord.SState)
    (h : Tile.Construction.Passes.Out.CarriedWord.selectStep (fun _ => a) (canon (sig q)) s =
        some (s',q')) :
    ∃ r, Tile.Construction.Passes.Out.CarriedWord.selectStep (fun _ => a) q s = some (s',r) ∧
        sig r = sig q' := by
  have hh := sig_step (fun _ => a) q s
  rw [h] at hh
  simp only [Option.map_some] at hh
  obtain ⟨⟨z,r⟩,hr,he⟩ := Option.map_eq_some_iff.mp hh
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,hsig⟩ := he
  exact ⟨r,hr,hsig⟩

/-- SELECT changes marks inside a symbol and preserves its physical width.
The counter-pair constructor keeps its actual twelve-bit encoding. -/
theorem step_encoding_length (q : Tile.Construction.Passes.Out.CarriedWord.SState)
    (s s' : Tile.Construction.Passes.Out.CarriedWord.Sym)
    (a : Tile.Construction.Encoding.SelectionAutomaton.Act)
        (q' : Tile.Construction.Passes.Out.CarriedWord.SState)
    (h : Tile.Construction.Passes.Out.CarriedWord.selectStep (fun _ => a) q s = some (s',q')) :
    (encF s').length = (encF s).length := by
  cases s with
  | flag m em tb =>
    by_cases hl : q.live = true
    · simp only [Tile.Construction.Passes.Out.CarriedWord.selectStep,hl,↓reduceIte] at h
      obtain ⟨r,_,he⟩ := Option.map_eq_some_iff.mp h
      have hs := congrArg Prod.fst he
      dsimp only at hs
      rw [← hs]
      rfl
    · have hf : q.live = false := Bool.eq_false_iff.mpr hl
      simp only [Tile.Construction.Passes.Out.CarriedWord.selectStep,hf,Bool.false_eq_true,
          ↓reduceIte,
        Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,_⟩ := h
      rfl
  | _ =>
    simp only [Tile.Construction.Passes.Out.CarriedWord.selectStep,Option.some.injEq,Prod.mk.injEq]
        at h
    obtain ⟨rfl,_⟩ := h
    rfl

/-- A semantic prefix is a sequence of actual SELECT symbol steps with an
inferred action at each symbol. A last cut retains the complete observed
output and event histories. No global action schedule is postulated. -/
inductive SemanticPrefix : Tile.Construction.Passes.Out.CarriedWord.SState →
    List Tile.Construction.Passes.Out.CarriedWord.Sym →
    List Bool → List Bool → List Bool → Prop
  | cut (q : Tile.Construction.Passes.Out.CarriedWord.SState)
      (s : Tile.Construction.Passes.Out.CarriedWord.Sym)
      (rest : List Tile.Construction.Passes.Out.CarriedWord.Sym)
      (a : Tile.Construction.Encoding.SelectionAutomaton.Act)
          (s' : Tile.Construction.Passes.Out.CarriedWord.Sym)
      (q' : Tile.Construction.Passes.Out.CarriedWord.SState) (k : Nat) (hk : k ≤ (encF s).length)
      (step : Tile.Construction.Passes.Out.CarriedWord.selectStep (fun _ => a) q s = some (s',q')) :
      SemanticPrefix q (s :: rest) ((encF s).take k) ((encF s').take k)
        (expectedEvents (sig q) s a k)
  | next (q : Tile.Construction.Passes.Out.CarriedWord.SState)
          (s : Tile.Construction.Passes.Out.CarriedWord.Sym)
          (rest : List Tile.Construction.Passes.Out.CarriedWord.Sym)
      (a : Tile.Construction.Encoding.SelectionAutomaton.Act)
          (s' : Tile.Construction.Passes.Out.CarriedWord.Sym)
      (q' : Tile.Construction.Passes.Out.CarriedWord.SState) (input out events : List Bool)
      (step : Tile.Construction.Passes.Out.CarriedWord.selectStep (fun _ => a) q s = some (s',q'))
      (tail : SemanticPrefix q' rest input out events) :
      SemanticPrefix q (s :: rest) (encF s ++ input) (encF s' ++ out)
        (expectedEvents (sig q) s a (encF s).length ++ events)
  | terminal (q : Tile.Construction.Passes.Out.CarriedWord.SState) (k : Nat)
      (hk : k ≤ (encF Tile.Construction.Passes.Out.CarriedWord.Sym.E).length) :
      SemanticPrefix q [Tile.Construction.Passes.Out.CarriedWord.Sym.E]
          ((encF Tile.Construction.Passes.Out.CarriedWord.Sym.E).take k)
        ((encF Tile.Construction.Passes.Out.CarriedWord.Sym.E).take k) (List.replicate k false)

/-- An arbitrary actual body/E prefix determines a legal sequence of
semantic symbol steps and a final cut, retaining both complete histories. -/
theorem body_prefix_effect (D : Data) (ct : SelCode) (start : Nat)
    (hFact : PrefixEffectFact D ct start) :
    ∀ (body : List Tile.Construction.Passes.Out.CarriedWord.Sym) (p : Ph)
        (q : Tile.Construction.Passes.Out.CarriedWord.SState) (c : Nat),
      (∀ s ∈ body, s ∈ selAlphabetF) → PhRun p body →
      body.foldl phStep p = phFin → lookupCode ct (p,sig q) = some c →
      ∀ (input out events : List Bool) (t : Nat),
        input <+: (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]).flatMap encF →
        EffectPath D namedTakeB c input out events t →
        SemanticPrefix q (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]) input out
            events := by
  intro body
  induction body with
  | nil =>
    intro p q c _ _ hfin hc input out events t hpre hpath
    have hp : p = phFin := hfin
    subst p
    have hpre' : input <+: encF Tile.Construction.Passes.Out.CarriedWord.Sym.E := by simpa only [List.nil_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil] using hpre
    have hi := List.prefix_iff_eq_take.mp hpre'
    have hk := hpre'.length_le
    have hpath' :
        EffectPath D namedTakeB c ((encF Tile.Construction.Passes.Out.CarriedWord.Sym.E).take
        input.length)
        out events t := by rw [← hi]; exact hpath
    obtain ⟨ho,he⟩ := hFact.terminal_reverse ((phFin,sig q),c)
      (mem_of_lookupCode hc) rfl input.length hk t out events hpath'
    rw [hi,ho,he]
    exact .terminal q input.length hk
  | cons s body ih =>
    intro p q c halpha hph hfin hc input out events t hpre hpath
    have hs : s ∈ selAlphabetF := halpha s List.mem_cons_self
    have hpre' : input <+: encF s ++
        (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]).flatMap encF := by
      simpa only [List.cons_append,List.flatMap_cons] using hpre
    rcases Tile.Construction.Select.WordTrace.prefix_append_cases hpre' with
        ⟨k,hk,hi⟩ | ⟨rest,hi,hrest⟩
    · subst input
      obtain ⟨a,s',q',hstep,ho,he,_⟩ := hFact.reverse ((p,sig q),c)
        (mem_of_lookupCode hc) s hs hph.1 k hk t out events hpath
      obtain ⟨qnext,hactual,_⟩ := step_of_canon q s a s' q' hstep
      rw [ho,he]
      exact .cut q s (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]) a s' qnext k hk
          hactual
    · subst input
      obtain ⟨u,o₁,o₂,e₁,e₂,ho,he,h₁,h₂⟩ :=
        effectPath_split (encF s) rest c t out events hpath
      have h₁' : EffectPath D namedTakeB c ((encF s).take (encF s).length) o₁ e₁ u := by
        simpa only [List.take_length] using h₁
      obtain ⟨a,s',q',hstep,ho₁,he₁,hcode⟩ := hFact.reverse ((p,sig q),c)
        (mem_of_lookupCode hc) s hs hph.1 (encF s).length le_rfl u o₁ e₁ h₁'
      obtain ⟨qnext,hactual,hsig⟩ := step_of_canon q s a s' q' hstep
      have hnext : lookupCode ct (phStep p s,sig qnext) = some u := by
        rw [hsig]
        exact hcode rfl
      have hout : o₁ = encF s' := by
        simpa only [← step_encoding_length q s s' a qnext hactual,List.take_length] using ho₁
      have htail := ih (phStep p s) qnext u
        (fun z hz => halpha z (List.mem_cons_of_mem s hz)) hph.2 hfin hnext
        rest o₂ e₂ t hrest h₂
      rw [ho,he,hout,he₁]
      exact .next q s (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]) a s' qnext rest o₂
          e₂ hactual htail

/-- An H.sel prefix either has not consumed its header, or has consumed the
actual unchanged header and a legal semantic body prefix. -/
inductive HselSemanticPrefix (body : List Tile.Construction.Passes.Out.CarriedWord.Sym) :
    List Bool → List Bool → List Bool → Prop
  | empty : HselSemanticPrefix body [] [] []
  | header (input out events : List Bool)
      (tail : SemanticPrefix Data.q0 (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E])
          input out events) :
      HselSemanticPrefix body (true :: input) (true :: out) (false :: events)

/-- Header authenticity and the local body correspondence apply to every
actual H.sel history; no chosen pass schedule or completion is required. -/
theorem hsel_prefix_effect (D : Data) (ct : SelCode) (start : Nat)
    (hFact : PrefixEffectFact D ct start) (body : List Tile.Construction.Passes.Out.CarriedWord.Sym)
    (halpha : ∀ s ∈ body, s ∈ selAlphabetF) (hph : PhRun ph0 body)
    (hfin : body.foldl phStep ph0 = phFin) (input out events : List Bool) (t : Nat)
    (hpre : input <+: true :: (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]).flatMap
        encF)
    (hpath : EffectPath D namedTakeB start input out events t) :
    HselSemanticPrefix body input out events := by
  cases input with
  | nil => cases hpath; exact .empty
  | cons b input =>
    obtain ⟨suffix,hfull⟩ := hpre
    have hb : b = true := (List.cons.inj hfull).1
    have hinput : input <+: (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]).flatMap
        encF :=
      ⟨suffix,(List.cons.inj hfull).2⟩
    subst b
    cases hpath with
    | cons _ _ _ out events _ r hr hs hb hk hrest =>
      have hhead : EffectPath D namedTakeB start [true] [r.bp]
          [namedTakeB start true r.bp r.t] r.t :=
        .cons start true [] [] [] r.t r hr hs hb hk (.nil r.t)
      obtain ⟨ho,he,hcode⟩ := hFact.header_reverse r.t [r.bp]
        [namedTakeB start true r.bp r.t] hhead
      have hw : r.bp = true := (List.cons.inj ho).1
      have hev : namedTakeB start true r.bp r.t = false := (List.cons.inj he).1
      have hbody := body_prefix_effect D ct start hFact body ph0 Data.q0 r.t
        halpha hph hfin hcode input out events t hinput hrest
      rw [hev,hw]
      exact .header input out events hbody

/-- A semantic current TAKE is a legal step at its fifth bit. Earlier
symbols retain their own legal action and full output/event vector. -/
inductive SemanticTakePrefix : Tile.Construction.Passes.Out.CarriedWord.SState →
    List Tile.Construction.Passes.Out.CarriedWord.Sym →
    List Bool → List Bool → List Bool → Prop
  | here (q : Tile.Construction.Passes.Out.CarriedWord.SState)
      (s : Tile.Construction.Passes.Out.CarriedWord.Sym)
      (rest : List Tile.Construction.Passes.Out.CarriedWord.Sym)
      (a : Tile.Construction.Encoding.SelectionAutomaton.Act)
          (s' : Tile.Construction.Passes.Out.CarriedWord.Sym)
      (q' : Tile.Construction.Passes.Out.CarriedWord.SState) (hk : 5 ≤ (encF s).length)
      (step : Tile.Construction.Passes.Out.CarriedWord.selectStep (fun _ => a) q s = some (s',q'))
      (take : semanticTake (sig q) s a = true) :
      SemanticTakePrefix q (s :: rest) ((encF s).take 5) ((encF s').take 5)
        (expectedEvents (sig q) s a 5)
  | next (q : Tile.Construction.Passes.Out.CarriedWord.SState)
          (s : Tile.Construction.Passes.Out.CarriedWord.Sym)
          (rest : List Tile.Construction.Passes.Out.CarriedWord.Sym)
      (a : Tile.Construction.Encoding.SelectionAutomaton.Act)
          (s' : Tile.Construction.Passes.Out.CarriedWord.Sym)
      (q' : Tile.Construction.Passes.Out.CarriedWord.SState) (input out events : List Bool)
      (step : Tile.Construction.Passes.Out.CarriedWord.selectStep (fun _ => a) q s = some (s',q'))
      (tail : SemanticTakePrefix q' rest input out events) :
      SemanticTakePrefix q (s :: rest) (encF s ++ input) (encF s' ++ out)
        (expectedEvents (sig q) s a (encF s).length ++ events)

theorem encF_length_ne_five (s : Tile.Construction.Passes.Out.CarriedWord.Sym) : (encF s).length ≠
    5 := by
  cases s <;> simp [encF,enc]

/-- This uses the semantic guard, independently of installed source names. -/
theorem expectedEvents_last_true (g : Bool × Bool × Bool × Bool)
    (s : Tile.Construction.Passes.Out.CarriedWord.Sym)
    (a : Tile.Construction.Encoding.SelectionAutomaton.Act) (k : Nat) :
    (expectedEvents g s a k).getLast? = some true ↔ k = 5 ∧ semanticTake g s a = true := by
  by_cases hk : k = 0
  · subst k
    simp [expectedEvents]
  · simp only [expectedEvents,List.getLast?_map,List.getLast?_range,hk,if_false,
      Option.map_some,Option.some.injEq,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨h,ht⟩
      exact ⟨by omega,ht⟩
    · rintro ⟨h,ht⟩
      exact ⟨by omega,ht⟩

theorem SemanticTakePrefix.last {q : Tile.Construction.Passes.Out.CarriedWord.SState}
    {word : List Tile.Construction.Passes.Out.CarriedWord.Sym}
    {input out events : List Bool} (h : SemanticTakePrefix q word input out events) :
    events.getLast? = some true := by
  induction h with
  | here q s rest a s' q' hk step ht =>
    exact (expectedEvents_last_true _ _ _ 5).mpr ⟨rfl,ht⟩
  | next q s rest a s' q' input out events step tail ih =>
    simp only [List.getLast?_append,ih,Option.some_or]

/-- A true last event localizes the legal semantic derivation to one fifth
flag-bit cut. A full six/twelve-bit symbol or E cannot be that last cut. -/
theorem semantic_take_of_last {q : Tile.Construction.Passes.Out.CarriedWord.SState}
    {word : List Tile.Construction.Passes.Out.CarriedWord.Sym}
    {input out events : List Bool} (h : SemanticPrefix q word input out events) :
    events.getLast? = some true → SemanticTakePrefix q word input out events := by
  induction h with
  | cut q s rest a s' q' k hk step =>
    intro hl
    obtain ⟨rfl,ht⟩ := (expectedEvents_last_true _ _ _ k).mp hl
    exact .here q s rest a s' q' hk step ht
  | next q s rest a s' q' input out events step tail ih =>
    intro hl
    cases he : events.getLast? with
    | none =>
      have hnil : events = [] := List.getLast?_eq_none_iff.mp he
      subst events
      simp only [List.append_nil] at hl
      exact False.elim (encF_length_ne_five s ((expectedEvents_last_true _ _ _ _).mp hl).1)
    | some b =>
      have hb : b = true := by
          simpa only [List.getLast?_append,he,Option.some_or,Option.some.injEq] using hl
      subst b
      exact .next q s rest a s' q' input out events step (ih he)
  | terminal q k hk =>
    intro hl
    by_cases hz : k = 0 <;> simp only [List.getLast?_replicate,hz,if_true,if_false]
                                at hl <;> cases hl

/-- The header carries no TAKE effect; the current semantic TAKE lies in
its actual body prefix. -/
inductive HselTakePrefix (body : List Tile.Construction.Passes.Out.CarriedWord.Sym) :
    List Bool → List Bool → List Bool → Prop
  | header (input out events : List Bool)
      (tail : SemanticTakePrefix Data.q0 (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E])
          input out events) :
      HselTakePrefix body (true :: input) (true :: out) (false :: events)

theorem last_false_cons_iff (events : List Bool) :
    (false :: events).getLast? = some true ↔ events.getLast? = some true := by
  cases he : events.getLast? with
  | none =>
    simp only [List.getLast?_cons,he,Option.getD_none,Option.some.injEq,Bool.false_eq_true,
        iff_false]
    constructor <;> intro h <;> cases h
  | some b => cases b <;> simp only [List.getLast?_cons,he,Option.getD_some,Option.some.injEq]

theorem HselTakePrefix.last {body : List Tile.Construction.Passes.Out.CarriedWord.Sym}
    {input out events : List Bool}
    (h : HselTakePrefix body input out events) : events.getLast? = some true := by
  cases h with
  | header input out events tail => exact (last_false_cons_iff events).mpr tail.last

theorem hsel_take_of_last {body : List Tile.Construction.Passes.Out.CarriedWord.Sym}
    {input out events : List Bool}
    (h : HselSemanticPrefix body input out events) (hl : events.getLast? = some true) :
    HselTakePrefix body input out events := by
  cases h with
  | empty => cases hl
  | header input out events tail =>
    exact .header input out events (semantic_take_of_last tail ((last_false_cons_iff events).mp hl))

/-- The actual even table code is kept, including its complete signature. -/
abbrev evenCode (i : Fin 4) : SelCode := (Tile.Construction.Labels.SelExhaustion.tab i).selCode

/-- The four installed facts discharge the source interface with no premise. -/
theorem prefixEffectFact_even (i : Fin 4) :
    PrefixEffectFact (Tile.Construction.Family.Select.evenData i) (evenCode i) 3 := by
  fin_cases i
  · exact Tile.Construction.Select.PrefixEffectBF.fact
  · exact Tile.Construction.Select.PrefixEffectBF1e.fact
  · exact Tile.Construction.Select.PrefixEffectBF2e.fact
  · exact Tile.Construction.Select.PrefixEffectBF3e.fact

/-- Canonical source semantics for any actual prefix, at the source index
of the physical side. The installed tables supply the entire Fact premise. -/
theorem encodes_prefix_effect (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (d : Fin 4) (W : Nat) (v : List Bool) (p : Nat) (s : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W v p s)
    (input out events : List Bool) (t : Nat) (hpre : input <+: v)
    (hpath : EffectPath (Tile.Construction.Family.Select.evenData
        (Tile.Construction.Seed.MacroSeedLane.sideIdx d)) namedTakeB
      3 input out events t) :
    ∃ dig cb probe,
      Framed (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe) ∧
      (∀ x ∈ cb, x.length = W) ∧ v = Tile.Construction.Select.Payload.rowWord code hcode dig cb
          probe p s ∧
      HselSemanticPrefix
        (rowF (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe)
            (Tile.Construction.Passes.Out.CarriedWord.selInMarks (p,s)))
        input out events := by
  obtain ⟨_,dig,cb,probe,hfr,hw,hv⟩ := hEnc
  let c := Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe
  have hv' : v = true :: (rowF c (Tile.Construction.Passes.Out.CarriedWord.selInMarks (p,s)) ++
      [Tile.Construction.Passes.Out.CarriedWord.Sym.E]).flatMap encF := by
    rw [hv,Tile.Construction.Select.Payload.rowWord,render_eq_rowF]
    rfl
  obtain ⟨hph,hfin⟩ := render_phRun c hfr (Tile.Construction.Passes.Out.CarriedWord.selInMarks
      (p,s)) rfl
  refine ⟨dig,cb,probe,hfr,hw,hv,?_⟩
  apply hsel_prefix_effect (Tile.Construction.Family.Select.evenData
      (Tile.Construction.Seed.MacroSeedLane.sideIdx d))
    (evenCode (Tile.Construction.Seed.MacroSeedLane.sideIdx d)) 3 (prefixEffectFact_even _)
    (rowF c (Tile.Construction.Passes.Out.CarriedWord.selInMarks (p,s))) (rowF_sel c (p,s)) hph hfin
        input out events t
  · rw [← hv']
    exact hpre
  · exact hpath

/-- Independent semantic current TAKE on the actual canonical source word.
Its constructors above use legal SELECT actions and the live/untaken guard. -/
def CanonicalTakePrefix (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (W : Nat) (v : List Bool) (p : Nat) (s : Fin 4)
    (input out events : List Bool) : Prop :=
  ∃ dig cb probe,
    Framed (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe) ∧
    (∀ x ∈ cb, x.length = W) ∧ v = Tile.Construction.Select.Payload.rowWord code hcode dig cb probe
        p s ∧
    HselTakePrefix
      (rowF (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe)
          (Tile.Construction.Passes.Out.CarriedWord.selInMarks (p,s)))
      input out events

theorem CanonicalTakePrefix.last {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {W : Nat} {v : List Bool} {p : Nat} {s : Fin 4} {input out events : List Bool}
    (h : CanonicalTakePrefix code hcode W v p s input out events) : events.getLast? =
        some true := by
  obtain ⟨dig,cb,probe,_,_,_,ht⟩ := h
  exact ht.last

/-- The current actual row is appended to its actual prefix before semantic
extraction. Both bit fields, endpoint and complete histories are preserved. -/
theorem canonical_current_iff_named (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (d : Fin 4) (W : Nat) (v : List Bool) (p : Nat) (s : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W v p s) (st : Nat) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.evenData
        (Tile.Construction.Seed.MacroSeedLane.sideIdx d)).rows)
    (hbit : v[st]? = some r.b)
    (hk : 4 ≤ (Tile.Construction.Family.Select.evenData
        (Tile.Construction.Seed.MacroSeedLane.sideIdx d)).keyOf r.s)
    (out events : List Bool)
    (hpath : EffectPath (Tile.Construction.Family.Select.evenData
        (Tile.Construction.Seed.MacroSeedLane.sideIdx d)) namedTakeB
      3 (v.take st) out events r.s) :
    CanonicalTakePrefix code hcode W v p s (v.take st ++ [r.b]) (out ++ [r.bp])
      (events ++ [namedTakeB r.s r.b r.bp r.t]) ↔ namedTakeB r.s r.b r.bp r.t = true := by
  constructor
  · intro ht
    have hl := ht.last
    simpa only [List.getLast?_append,List.getLast?_singleton,Option.some_or,Option.some.injEq] using
        hl
  · intro hn
    have hrow : EffectPath (Tile.Construction.Family.Select.evenData
        (Tile.Construction.Seed.MacroSeedLane.sideIdx d)) namedTakeB
        r.s [r.b] [r.bp] [namedTakeB r.s r.b r.bp r.t] r.t :=
      .cons r.s r.b [] [] [] r.t r hr rfl rfl hk (.nil r.t)
    have hfull := hpath.append hrow
    have ht : v.take st ++ [r.b] = v.take (st+1) := by
      rw [List.take_add_one,hbit,Option.toList_some]
    have hpre : v.take st ++ [r.b] <+: v := by
      rw [ht]
      exact ⟨v.drop (st+1),List.take_append_drop _ _⟩
    obtain ⟨dig,cb,probe,hfr,hw,hv,hsem⟩ := encodes_prefix_effect code hcode d W v p s hEnc
      _ _ _ r.t hpre hfull
    refine ⟨dig,cb,probe,hfr,hw,hv,hsel_take_of_last hsem ?_⟩
    simp only [List.getLast?_append,List.getLast?_singleton,Option.some_or,hn]

#print axioms namedTake_names
#print axioms stationNames_of_semantic
#print axioms stationSemantic_of_text
#print axioms takePrime_of_named_row
#print axioms even_state_comma_free
#print axioms storeLabel_even_true_pair_inj
#print axioms semanticTake_spec
#print axioms expectedEvents_fifth
#print axioms effectPath_split
#print axioms step_of_canon
#print axioms step_encoding_length
#print axioms SemanticPrefix
#print axioms body_prefix_effect
#print axioms HselSemanticPrefix
#print axioms hsel_prefix_effect

#print axioms SemanticTakePrefix
#print axioms encF_length_ne_five
#print axioms expectedEvents_last_true
#print axioms SemanticTakePrefix.last
#print axioms semantic_take_of_last
#print axioms HselTakePrefix
#print axioms last_false_cons_iff
#print axioms HselTakePrefix.last
#print axioms hsel_take_of_last
#print axioms evenCode
#print axioms prefixEffectFact_even
#print axioms encodes_prefix_effect
#print axioms CanonicalTakePrefix
#print axioms CanonicalTakePrefix.last
#print axioms canonical_current_iff_named

#check @prefixEffectFact_even
#check @encodes_prefix_effect

end Tile.Construction.Take.PrimeRecognition
