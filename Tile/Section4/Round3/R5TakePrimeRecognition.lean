/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.SelectPrefixEffect
public import Tile.Section4.Round3.SelectPrefixEffectBF
public import Tile.Section4.Round3.SelectPrefixEffectBF1e
public import Tile.Section4.Round3.SelectPrefixEffectBF2e
public import Tile.Section4.Round3.SelectPrefixEffectBF3e
public import Tile.Section4.Round3.R5SelectRowNamesBridge
public import Tile.Section4.U4.SelectSpellInj
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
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


/-! Semantic TAKE on actual even source rows retains its two source names and
the installed frame. Canonical-prefix authentication is supplied by the
bidirectional prefix-effect checker, rather than a chosen physical schedule. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5TakePrimeRecognition

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Section4.U4
open Tile.Section4.Round3.PassDriverSelect
open Tile.Section4.Round3.R5CommonSelectSourceDecoder
open Tile.Section4.Round3.R5NativeSelectClassifier
open Tile.Section4.Round3.SelectPrefixEffect

/-- A true edge annotation exposes the actual two entries of the shared
source-name array together with both bit fields. -/
theorem namedTake_names (s t : Nat) (b bp : Bool) (h : namedTakeB s b bp t = true) :
    ∃ a z : StateName, FamilySelectSpelling.stationStateNames[s]? = some a ∧
      FamilySelectSpelling.stationStateNames[t]? = some z ∧
      b = false ∧ bp = true ∧ R5TakePrime.SemTake a z := by
  cases hs : FamilySelectSpelling.stationStateNames[s]? with
  | none => simp [namedTakeB,hs] at h
  | some a =>
    cases ht : FamilySelectSpelling.stationStateNames[t]? with
    | none => simp [namedTakeB,hs,ht] at h
    | some z => exact ⟨a,z,rfl,rfl,(namedTakeB_spec s t b bp a z hs ht).mp h⟩

/-- The existing String ABI is the pointwise text image of the semantic map. -/
theorem stationNames_of_semantic {n : Nat} {s : StateName}
    (h : FamilySelectSpelling.stationStateNames[n]? = some s) :
    FamilySelectSpelling.stationNames[n]? = some s.text := by
  simp only [FamilySelectSpelling.stationNames,Array.getElem?_map,h,Option.map_some]

/-- Text equality reflects equality of the existing semantic name entry. -/
theorem stationSemantic_of_text {n : Nat} {s : StateName}
    (h : FamilySelectSpelling.stationNames[n]? = some s.text) :
    FamilySelectSpelling.stationStateNames[n]? = some s := by
  simp only [FamilySelectSpelling.stationNames,Array.getElem?_map] at h
  obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp h
  have heq := SelectSpellInj.text_inj a s he
  subst a
  exact ha

/-- Every actual even row has its two semantic source names, obtained from
accepted data bounds and the existing array identity. -/
theorem even_row_semantic_names (i : Fin 4) (r : Row)
    (hr : r ∈ (FamilySelect.evenData i).rows) :
    ∃ a z : StateName, FamilySelectSpelling.stationStateNames[r.s]? = some a ∧
      FamilySelectSpelling.stationStateNames[r.t]? = some z := by
  obtain ⟨a,z,hs,ht⟩ := selectData_rowNames i false r hr
  exact ⟨a,z,stationSemantic_of_text hs,stationSemantic_of_text ht⟩

/-- The exact named annotation gives a prime TAKE on the actual installed
upward even store face, with the same two names and cbpFrameIndex. -/
theorem takePrime_of_named_row (i : Fin 4) (k : Nat) (r : Row)
    (hr : r ∈ (FamilySelect.evenData i).rows)
    (hn : namedTakeB r.s r.b r.bp r.t = true) :
    renderedCommit i false true r ∈ (FamilySelect.physicalFamily i).stock ∧
      R5TakePrime.TakePrime i k (renderedCommit i false true r) := by
  obtain ⟨a,z,hs,ht,hb,hbp,hsem⟩ := namedTake_names r.s r.t r.b r.bp hn
  refine ⟨renderedCommit_mem_physical i false true r hr hb hbp,a,z,hsem,?_⟩
  rw [renderedCommit_up,
    R5SelectSkipRows.renderedCommit_store_spelling_of_rowNames i false true r
      (stationNames_of_semantic hs) (stationNames_of_semantic ht)]
  simp only [Bool.false_eq_true,if_false]

/-- The fixed even state field contains no comma. -/
theorem even_state_comma_free (s : StateName) :
    ',' ∉ (stateSpell .e s).toList := by
  simp [stateSpell,SourceSpell.Parity.text,String.toList_append,s.comma_free]

/-- The fixed-even true store spelling retains both semantic state names. -/
theorem storeLabel_even_true_pair_inj (i : Fin 4) (s t s' t' : StateName)
    (h : storeLabel i .e true s t = storeLabel i .e true s' t') :
    s = s' ∧ t = t' := by
  simp only [storeLabel,wrap_eq,SourceSpell.lab] at h
  simp only [String.intercalate_cons_cons,String.intercalate_singleton,
    String.append_assoc,String.append_right_inj] at h
  obtain ⟨hs,hrest⟩ := DelayStructuralSpellingFields.string_separator_inj ',' _ _ _ _
    (even_state_comma_free s) (even_state_comma_free s')
    (by simpa only [show String.singleton ',' = "," from rfl,String.append_assoc] using h)
  simp only [String.append_assoc,String.append_right_inj] at hrest
  obtain ⟨ht,_⟩ := DelayStructuralSpellingFields.string_separator_inj ',' _ _ _ _
    (even_state_comma_free t) (even_state_comma_free t')
    (by simpa only [show String.singleton ',' = "," from rfl,String.append_assoc] using hrest)
  have hsText : s.text = s'.text := by
    simpa only [stateSpell,String.append_assoc,String.append_right_inj] using hs
  have htText : t.text = t'.text := by
    simpa only [stateSpell,String.append_assoc,String.append_right_inj] using ht
  exact ⟨SelectSpellInj.text_inj s s' hsText,SelectSpellInj.text_inj t t' htText⟩

/-- Conversely the prime upward face of an actual even read-zero/write-one
row has exactly that row's shared source and target semantic names. -/
theorem named_row_of_takePrime (i : Fin 4) (k : Nat) (r : Row)
    (hr : r ∈ (FamilySelect.evenData i).rows) (hb : r.b = false) (hp : r.bp = true)
    (hprime : R5TakePrime.TakePrime i k (renderedCommit i false true r)) :
    namedTakeB r.s r.b r.bp r.t = true := by
  obtain ⟨a,z,hs,ht⟩ := even_row_semantic_names i r hr
  obtain ⟨a',z',hsem,hface⟩ := hprime
  have hactual := renderedCommit_up i false true r
  rw [R5SelectSkipRows.renderedCommit_store_spelling_of_rowNames i false true r
    (stationNames_of_semantic hs) (stationNames_of_semantic ht)] at hactual
  have hpairs := storeLabel_even_true_pair_inj i a z a' z'
    (FrozenFrames.label_injective (CBPElbow.cbpFrameIndex i)
      (Option.some.inj (hactual.symm.trans hface)))
  have hsem' : R5TakePrime.SemTake a z := by
    rw [hpairs.1,hpairs.2]
    exact hsem
  exact (namedTakeB_spec r.s r.t r.b r.bp a z hs ht).mpr ⟨hb,hp,hsem'⟩

/-- Prime recognition and the named actual edge coincide, with no geometric
station index entering either source-state name. -/
theorem takePrime_iff_named_row (i : Fin 4) (k : Nat) (r : Row)
    (hr : r ∈ (FamilySelect.evenData i).rows) (hb : r.b = false) (hp : r.bp = true) :
    R5TakePrime.TakePrime i k (renderedCommit i false true r) ↔
      namedTakeB r.s r.b r.bp r.t = true :=
  ⟨named_row_of_takePrime i k r hr hb hp,fun h => (takePrime_of_named_row i k r hr h).2⟩

/-- Every actual even read-zero row is classified by the same named edge,
including its written-zero alternative. -/
theorem actual_read_zero_prime_iff_named (i : Fin 4) (k : Nat) (r : Row)
    (hr : r ∈ (FamilySelect.evenData i).rows) (hb : r.b = false) :
    R5TakePrime.TakePrime i k (renderedCommit i false r.bp r) ↔
      namedTakeB r.s r.b r.bp r.t = true := by
  cases hp : r.bp with
  | false =>
    have hpass := R5SelectSkipRows.renderedCommit_sourceWrite_of_rowNames i false false r
      (R5SelectRowNamesBridge.selectData_skipRowNames i false r hr)
    have hno := R5TakePrime.takePrime_not_sourceWrite_false i k
      (renderedCommit i false false r)
    constructor
    · intro hprime
      have hprime' : R5TakePrime.TakePrime i k (renderedCommit i false false r) := by
        simpa only [hp] using hprime
      exact False.elim (hno hprime' hpass)
    · intro hn
      simp [namedTakeB,hp] at hn
  | true =>
    simpa only [hp] using takePrime_iff_named_row i k r hr hb hp

/-- The semantic TAKE guard is a live, still untaken y/f flag and the
TAKE action. The installed written bit does not define this guard. -/
theorem semanticTake_spec (g : Bool × Bool × Bool × Bool) (s : CarriedWord.Sym)
    (a : Tile.Section4.Paper.SelectionAutomaton.Act) :
    semanticTake g s a = true ↔ g.2.1 = true ∧ g.2.2.2 = false ∧ a = .take ∧
      ∃ m em t, s = .flag m em t ∧ (m = .y ∨ m = .f) := by
  cases s with
  | flag m em t => cases m <;> cases a <;> simp [semanticTake,isTake,and_assoc]
  | _ => cases a <;> simp [semanticTake,isTake]

/-- The fifth observed event is precisely the independent semantic guard. -/
theorem expectedEvents_fifth (g : Bool × Bool × Bool × Bool) (s : CarriedWord.Sym)
    (a : Tile.Section4.Paper.SelectionAutomaton.Act) :
    (expectedEvents g s a 5)[4]? = some (semanticTake g s a) := by
  rfl

/-- A source flag writes its T bit exactly for the semantic TAKE guard,
including the forced final flag. This follows the constructor grammar. -/
theorem flag_step_written (q : CarriedWord.SState) (m : Tile.Section4.Paper.SideEncoder.Mark)
    (a : Tile.Section4.Paper.SelectionAutomaton.Act) (s' : CarriedWord.Sym)
    (q' : CarriedWord.SState)
    (h : CarriedWord.selectStep (fun _ => a) q (.flag m false false) = some (s',q')) :
    (encF s').getD 4 false = semanticTake (sig q) (.flag m false false) a := by
  rcases q with ⟨b0,live,first,ord,taken⟩
  cases live <;> cases taken <;> cases m <;> cases a <;>
    simp_all [CarriedWord.selectStep,CarriedWord.selMark,semanticTake,sig,encF,enc,isTake]
  all_goals obtain ⟨rfl,_⟩ := h; rfl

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
theorem step_of_canon (q : CarriedWord.SState) (s : CarriedWord.Sym)
    (a : Tile.Section4.Paper.SelectionAutomaton.Act) (s' : CarriedWord.Sym)
    (q' : CarriedWord.SState)
    (h : CarriedWord.selectStep (fun _ => a) (canon (sig q)) s = some (s',q')) :
    ∃ r, CarriedWord.selectStep (fun _ => a) q s = some (s',r) ∧ sig r = sig q' := by
  have hh := sig_step (fun _ => a) q s
  rw [h] at hh
  simp only [Option.map_some] at hh
  obtain ⟨⟨z,r⟩,hr,he⟩ := Option.map_eq_some_iff.mp hh
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,hsig⟩ := he
  exact ⟨r,hr,hsig⟩

/-- SELECT changes marks inside a symbol and preserves its physical width.
The counter-pair constructor keeps its actual twelve-bit encoding. -/
theorem step_encoding_length (q : CarriedWord.SState) (s s' : CarriedWord.Sym)
    (a : Tile.Section4.Paper.SelectionAutomaton.Act) (q' : CarriedWord.SState)
    (h : CarriedWord.selectStep (fun _ => a) q s = some (s',q')) :
    (encF s').length = (encF s).length := by
  cases s with
  | flag m em tb =>
    by_cases hl : q.live = true
    · simp only [CarriedWord.selectStep,hl,↓reduceIte] at h
      obtain ⟨r,_,he⟩ := Option.map_eq_some_iff.mp h
      have hs := congrArg Prod.fst he
      dsimp only at hs
      rw [← hs]
      rfl
    · have hf : q.live = false := Bool.eq_false_iff.mpr hl
      simp only [CarriedWord.selectStep,hf,Bool.false_eq_true,↓reduceIte,
        Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,_⟩ := h
      rfl
  | _ =>
    simp only [CarriedWord.selectStep,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,_⟩ := h
    rfl

/-- A semantic prefix is a sequence of actual SELECT symbol steps with an
inferred action at each symbol. A last cut retains the complete observed
output and event histories. No global action schedule is postulated. -/
inductive SemanticPrefix : CarriedWord.SState → List CarriedWord.Sym →
    List Bool → List Bool → List Bool → Prop
  | cut (q : CarriedWord.SState) (s : CarriedWord.Sym) (rest : List CarriedWord.Sym)
      (a : Tile.Section4.Paper.SelectionAutomaton.Act) (s' : CarriedWord.Sym)
      (q' : CarriedWord.SState) (k : Nat) (hk : k ≤ (encF s).length)
      (step : CarriedWord.selectStep (fun _ => a) q s = some (s',q')) :
      SemanticPrefix q (s :: rest) ((encF s).take k) ((encF s').take k)
        (expectedEvents (sig q) s a k)
  | next (q : CarriedWord.SState) (s : CarriedWord.Sym) (rest : List CarriedWord.Sym)
      (a : Tile.Section4.Paper.SelectionAutomaton.Act) (s' : CarriedWord.Sym)
      (q' : CarriedWord.SState) (input out events : List Bool)
      (step : CarriedWord.selectStep (fun _ => a) q s = some (s',q'))
      (tail : SemanticPrefix q' rest input out events) :
      SemanticPrefix q (s :: rest) (encF s ++ input) (encF s' ++ out)
        (expectedEvents (sig q) s a (encF s).length ++ events)
  | terminal (q : CarriedWord.SState) (k : Nat) (hk : k ≤ (encF CarriedWord.Sym.E).length) :
      SemanticPrefix q [CarriedWord.Sym.E] ((encF CarriedWord.Sym.E).take k)
        ((encF CarriedWord.Sym.E).take k) (List.replicate k false)

/-- An arbitrary actual body/E prefix determines a legal sequence of
semantic symbol steps and a final cut, retaining both complete histories. -/
theorem body_prefix_effect (D : Data) (ct : SelCode) (start : Nat)
    (hFact : PrefixEffectFact D ct start) :
    ∀ (body : List CarriedWord.Sym) (p : Ph) (q : CarriedWord.SState) (c : Nat),
      (∀ s ∈ body, s ∈ selAlphabetF) → PhRun p body →
      body.foldl phStep p = phFin → lookupCode ct (p,sig q) = some c →
      ∀ (input out events : List Bool) (t : Nat),
        input <+: (body ++ [CarriedWord.Sym.E]).flatMap encF →
        EffectPath D namedTakeB c input out events t →
        SemanticPrefix q (body ++ [CarriedWord.Sym.E]) input out events := by
  intro body
  induction body with
  | nil =>
    intro p q c _ _ hfin hc input out events t hpre hpath
    have hp : p = phFin := hfin
    subst p
    have hpre' : input <+: encF CarriedWord.Sym.E := by simpa only [List.nil_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil] using hpre
    have hi := List.prefix_iff_eq_take.mp hpre'
    have hk := hpre'.length_le
    have hpath' : EffectPath D namedTakeB c ((encF CarriedWord.Sym.E).take input.length)
        out events t := by rw [← hi]; exact hpath
    obtain ⟨ho,he⟩ := hFact.terminal_reverse ((phFin,sig q),c)
      (mem_of_lookupCode hc) rfl input.length hk t out events hpath'
    rw [hi,ho,he]
    exact .terminal q input.length hk
  | cons s body ih =>
    intro p q c halpha hph hfin hc input out events t hpre hpath
    have hs : s ∈ selAlphabetF := halpha s List.mem_cons_self
    have hpre' : input <+: encF s ++ (body ++ [CarriedWord.Sym.E]).flatMap encF := by
      simpa only [List.cons_append,List.flatMap_cons] using hpre
    rcases R5SelectWordTrace.prefix_append_cases hpre' with ⟨k,hk,hi⟩ | ⟨rest,hi,hrest⟩
    · subst input
      obtain ⟨a,s',q',hstep,ho,he,_⟩ := hFact.reverse ((p,sig q),c)
        (mem_of_lookupCode hc) s hs hph.1 k hk t out events hpath
      obtain ⟨qnext,hactual,_⟩ := step_of_canon q s a s' q' hstep
      rw [ho,he]
      exact .cut q s (body ++ [CarriedWord.Sym.E]) a s' qnext k hk hactual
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
      exact .next q s (body ++ [CarriedWord.Sym.E]) a s' qnext rest o₂ e₂ hactual htail

/-- An H.sel prefix either has not consumed its header, or has consumed the
actual unchanged header and a legal semantic body prefix. -/
inductive HselSemanticPrefix (body : List CarriedWord.Sym) :
    List Bool → List Bool → List Bool → Prop
  | empty : HselSemanticPrefix body [] [] []
  | header (input out events : List Bool)
      (tail : SemanticPrefix Data.q0 (body ++ [CarriedWord.Sym.E]) input out events) :
      HselSemanticPrefix body (true :: input) (true :: out) (false :: events)

/-- Header authenticity and the local body correspondence apply to every
actual H.sel history; no chosen pass schedule or completion is required. -/
theorem hsel_prefix_effect (D : Data) (ct : SelCode) (start : Nat)
    (hFact : PrefixEffectFact D ct start) (body : List CarriedWord.Sym)
    (halpha : ∀ s ∈ body, s ∈ selAlphabetF) (hph : PhRun ph0 body)
    (hfin : body.foldl phStep ph0 = phFin) (input out events : List Bool) (t : Nat)
    (hpre : input <+: true :: (body ++ [CarriedWord.Sym.E]).flatMap encF)
    (hpath : EffectPath D namedTakeB start input out events t) :
    HselSemanticPrefix body input out events := by
  cases input with
  | nil => cases hpath; exact .empty
  | cons b input =>
    obtain ⟨suffix,hfull⟩ := hpre
    have hb : b = true := (List.cons.inj hfull).1
    have hinput : input <+: (body ++ [CarriedWord.Sym.E]).flatMap encF :=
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
inductive SemanticTakePrefix : CarriedWord.SState → List CarriedWord.Sym →
    List Bool → List Bool → List Bool → Prop
  | here (q : CarriedWord.SState) (s : CarriedWord.Sym) (rest : List CarriedWord.Sym)
      (a : Tile.Section4.Paper.SelectionAutomaton.Act) (s' : CarriedWord.Sym)
      (q' : CarriedWord.SState) (hk : 5 ≤ (encF s).length)
      (step : CarriedWord.selectStep (fun _ => a) q s = some (s',q'))
      (take : semanticTake (sig q) s a = true) :
      SemanticTakePrefix q (s :: rest) ((encF s).take 5) ((encF s').take 5)
        (expectedEvents (sig q) s a 5)
  | next (q : CarriedWord.SState) (s : CarriedWord.Sym) (rest : List CarriedWord.Sym)
      (a : Tile.Section4.Paper.SelectionAutomaton.Act) (s' : CarriedWord.Sym)
      (q' : CarriedWord.SState) (input out events : List Bool)
      (step : CarriedWord.selectStep (fun _ => a) q s = some (s',q'))
      (tail : SemanticTakePrefix q' rest input out events) :
      SemanticTakePrefix q (s :: rest) (encF s ++ input) (encF s' ++ out)
        (expectedEvents (sig q) s a (encF s).length ++ events)

theorem encF_length_ne_five (s : CarriedWord.Sym) : (encF s).length ≠ 5 := by
  cases s <;> simp [encF,enc]

/-- This uses the semantic guard, independently of installed source names. -/
theorem expectedEvents_last_true (g : Bool × Bool × Bool × Bool) (s : CarriedWord.Sym)
    (a : Tile.Section4.Paper.SelectionAutomaton.Act) (k : Nat) :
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

theorem SemanticTakePrefix.last {q : CarriedWord.SState} {word : List CarriedWord.Sym}
    {input out events : List Bool} (h : SemanticTakePrefix q word input out events) :
    events.getLast? = some true := by
  induction h with
  | here q s rest a s' q' hk step ht =>
    exact (expectedEvents_last_true _ _ _ 5).mpr ⟨rfl,ht⟩
  | next q s rest a s' q' input out events step tail ih =>
    simp only [List.getLast?_append,ih,Option.some_or]

/-- A true last event localizes the legal semantic derivation to one fifth
flag-bit cut. A full six/twelve-bit symbol or E cannot be that last cut. -/
theorem semantic_take_of_last {q : CarriedWord.SState} {word : List CarriedWord.Sym}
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
      have hb : b = true := by simpa only [List.getLast?_append,he,Option.some_or,Option.some.injEq] using hl
      subst b
      exact .next q s rest a s' q' input out events step (ih he)
  | terminal q k hk =>
    intro hl
    by_cases hz : k = 0 <;> simp only [List.getLast?_replicate,hz,if_true,if_false] at hl <;> cases hl

/-- The header carries no TAKE effect; the current semantic TAKE lies in
its actual body prefix. -/
inductive HselTakePrefix (body : List CarriedWord.Sym) :
    List Bool → List Bool → List Bool → Prop
  | header (input out events : List Bool)
      (tail : SemanticTakePrefix Data.q0 (body ++ [CarriedWord.Sym.E]) input out events) :
      HselTakePrefix body (true :: input) (true :: out) (false :: events)

theorem last_false_cons_iff (events : List Bool) :
    (false :: events).getLast? = some true ↔ events.getLast? = some true := by
  cases he : events.getLast? with
  | none =>
    simp only [List.getLast?_cons,he,Option.getD_none,Option.some.injEq,Bool.false_eq_true,iff_false]
    constructor <;> intro h <;> cases h
  | some b => cases b <;> simp only [List.getLast?_cons,he,Option.getD_some,Option.some.injEq]

theorem HselTakePrefix.last {body : List CarriedWord.Sym} {input out events : List Bool}
    (h : HselTakePrefix body input out events) : events.getLast? = some true := by
  cases h with
  | header input out events tail => exact (last_false_cons_iff events).mpr tail.last

theorem hsel_take_of_last {body : List CarriedWord.Sym} {input out events : List Bool}
    (h : HselSemanticPrefix body input out events) (hl : events.getLast? = some true) :
    HselTakePrefix body input out events := by
  cases h with
  | empty => cases hl
  | header input out events tail =>
    exact .header input out events (semantic_take_of_last tail ((last_false_cons_iff events).mp hl))

/-- The actual even table code is kept, including its complete signature. -/
abbrev evenCode (i : Fin 4) : SelCode := (R5SelExhaustion.tab i).selCode

/-- The four installed facts discharge the source interface with no premise. -/
theorem prefixEffectFact_even (i : Fin 4) :
    PrefixEffectFact (FamilySelect.evenData i) (evenCode i) 3 := by
  fin_cases i
  · exact SelectPrefixEffectBF.fact
  · exact SelectPrefixEffectBF1e.fact
  · exact SelectPrefixEffectBF2e.fact
  · exact SelectPrefixEffectBF3e.fact

/-- Canonical source semantics for any actual prefix, at the source index
of the physical side. The installed tables supply the entire Fact premise. -/
theorem encodes_prefix_effect (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (d : Fin 4) (W : Nat) (v : List Bool) (p : Nat) (s : Fin 4)
    (hEnc : R5SelectPayload.Encodes code hcode W v p s)
    (input out events : List Bool) (t : Nat) (hpre : input <+: v)
    (hpath : EffectPath (FamilySelect.evenData (MacroSeedR5Lane.sideIdx d)) namedTakeB
      3 input out events t) :
    ∃ dig cb probe,
      Framed (CarriedWordSelection.codeContent code hcode dig cb probe) ∧
      (∀ x ∈ cb, x.length = W) ∧ v = R5SelectPayload.rowWord code hcode dig cb probe p s ∧
      HselSemanticPrefix
        (rowF (CarriedWordSelection.codeContent code hcode dig cb probe) (CarriedWord.selInMarks (p,s)))
        input out events := by
  obtain ⟨_,dig,cb,probe,hfr,hw,hv⟩ := hEnc
  let c := CarriedWordSelection.codeContent code hcode dig cb probe
  have hv' : v = true :: (rowF c (CarriedWord.selInMarks (p,s)) ++ [CarriedWord.Sym.E]).flatMap encF := by
    rw [hv,R5SelectPayload.rowWord,render_eq_rowF]
    rfl
  obtain ⟨hph,hfin⟩ := render_phRun c hfr (CarriedWord.selInMarks (p,s)) rfl
  refine ⟨dig,cb,probe,hfr,hw,hv,?_⟩
  apply hsel_prefix_effect (FamilySelect.evenData (MacroSeedR5Lane.sideIdx d))
    (evenCode (MacroSeedR5Lane.sideIdx d)) 3 (prefixEffectFact_even _)
    (rowF c (CarriedWord.selInMarks (p,s))) (rowF_sel c (p,s)) hph hfin input out events t
  · rw [← hv']
    exact hpre
  · exact hpath

/-- Independent semantic current TAKE on the actual canonical source word.
Its constructors above use legal SELECT actions and the live/untaken guard. -/
def CanonicalTakePrefix (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (W : Nat) (v : List Bool) (p : Nat) (s : Fin 4)
    (input out events : List Bool) : Prop :=
  ∃ dig cb probe,
    Framed (CarriedWordSelection.codeContent code hcode dig cb probe) ∧
    (∀ x ∈ cb, x.length = W) ∧ v = R5SelectPayload.rowWord code hcode dig cb probe p s ∧
    HselTakePrefix
      (rowF (CarriedWordSelection.codeContent code hcode dig cb probe) (CarriedWord.selInMarks (p,s)))
      input out events

theorem CanonicalTakePrefix.last {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {W : Nat} {v : List Bool} {p : Nat} {s : Fin 4} {input out events : List Bool}
    (h : CanonicalTakePrefix code hcode W v p s input out events) : events.getLast? = some true := by
  obtain ⟨dig,cb,probe,_,_,_,ht⟩ := h
  exact ht.last

/-- The current actual row is appended to its actual prefix before semantic
extraction. Both bit fields, endpoint and complete histories are preserved. -/
theorem canonical_current_iff_named (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (d : Fin 4) (W : Nat) (v : List Bool) (p : Nat) (s : Fin 4)
    (hEnc : R5SelectPayload.Encodes code hcode W v p s) (st : Nat) (r : Row)
    (hr : r ∈ (FamilySelect.evenData (MacroSeedR5Lane.sideIdx d)).rows)
    (hbit : v[st]? = some r.b)
    (hk : 4 ≤ (FamilySelect.evenData (MacroSeedR5Lane.sideIdx d)).keyOf r.s)
    (out events : List Bool)
    (hpath : EffectPath (FamilySelect.evenData (MacroSeedR5Lane.sideIdx d)) namedTakeB
      3 (v.take st) out events r.s) :
    CanonicalTakePrefix code hcode W v p s (v.take st ++ [r.b]) (out ++ [r.bp])
      (events ++ [namedTakeB r.s r.b r.bp r.t]) ↔ namedTakeB r.s r.b r.bp r.t = true := by
  constructor
  · intro ht
    have hl := ht.last
    simpa only [List.getLast?_append,List.getLast?_singleton,Option.some_or,Option.some.injEq] using hl
  · intro hn
    have hrow : EffectPath (FamilySelect.evenData (MacroSeedR5Lane.sideIdx d)) namedTakeB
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

/-- Exact recognition and converse on an installed even current option.
The geometric side uses sideIdx; no arbitrary table Fact is a premise. -/
theorem canonical_current_iff_prime (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (d : Fin 4) (W : Nat) (v : List Bool) (p : Nat) (s : Fin 4)
    (hEnc : R5SelectPayload.Encodes code hcode W v p s) (st k : Nat) (r : Row)
    (hr : r ∈ (FamilySelect.evenData (MacroSeedR5Lane.sideIdx d)).rows)
    (hb : r.b = false) (hbit : v[st]? = some r.b)
    (hk : 4 ≤ (FamilySelect.evenData (MacroSeedR5Lane.sideIdx d)).keyOf r.s)
    (out events : List Bool)
    (hpath : EffectPath (FamilySelect.evenData (MacroSeedR5Lane.sideIdx d)) namedTakeB
      3 (v.take st) out events r.s) :
    CanonicalTakePrefix code hcode W v p s (v.take st ++ [r.b]) (out ++ [r.bp])
      (events ++ [namedTakeB r.s r.b r.bp r.t]) ↔
    R5TakePrime.TakePrime (MacroSeedR5Lane.sideIdx d) k
      (renderedCommit (MacroSeedR5Lane.sideIdx d) false r.bp r) :=
  (canonical_current_iff_named code hcode d W v p s hEnc st r hr hbit hk out events hpath).trans
    (actual_read_zero_prime_iff_named (MacroSeedR5Lane.sideIdx d) k r hr hb).symm

/-- A semantic current TAKE exposes the same two original source-name
entries and their exact rendered upward tuple, as well as physical membership. -/
theorem canonical_current_names (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (d : Fin 4) (W : Nat) (v : List Bool) (p : Nat) (s : Fin 4)
    (hEnc : R5SelectPayload.Encodes code hcode W v p s) (st : Nat) (r : Row)
    (hr : r ∈ (FamilySelect.evenData (MacroSeedR5Lane.sideIdx d)).rows)
    (hbit : v[st]? = some r.b)
    (hk : 4 ≤ (FamilySelect.evenData (MacroSeedR5Lane.sideIdx d)).keyOf r.s)
    (out events : List Bool)
    (hpath : EffectPath (FamilySelect.evenData (MacroSeedR5Lane.sideIdx d)) namedTakeB
      3 (v.take st) out events r.s)
    (htake : CanonicalTakePrefix code hcode W v p s (v.take st ++ [r.b]) (out ++ [r.bp])
      (events ++ [namedTakeB r.s r.b r.bp r.t])) :
    ∃ a z : StateName, FamilySelectSpelling.stationStateNames[r.s]? = some a ∧
      FamilySelectSpelling.stationStateNames[r.t]? = some z ∧
      r.b = false ∧ r.bp = true ∧ R5TakePrime.SemTake a z ∧
      renderedCommit (MacroSeedR5Lane.sideIdx d) false r.bp r ∈
        (FamilySelect.physicalFamily (MacroSeedR5Lane.sideIdx d)).stock ∧
      renderedCommit (MacroSeedR5Lane.sideIdx d) false r.bp r zp =
        some (FrozenFrames.label (CBPElbow.cbpFrameIndex (MacroSeedR5Lane.sideIdx d))
          (storeLabel (MacroSeedR5Lane.sideIdx d) .e true a z)) := by
  have hn := (canonical_current_iff_named code hcode d W v p s hEnc st r hr hbit hk out events hpath).mp htake
  obtain ⟨a,z,hs,hz,hb,hbp,hsem⟩ := namedTake_names r.s r.t r.b r.bp hn
  refine ⟨a,z,hs,hz,hb,hbp,hsem,?_,?_⟩
  · rw [hbp]
    exact (takePrime_of_named_row (MacroSeedR5Lane.sideIdx d) 0 r hr hn).1
  · rw [hbp,renderedCommit_up,
      R5SelectSkipRows.renderedCommit_store_spelling_of_rowNames _ false true r
        (stationNames_of_semantic hs) (stationNames_of_semantic hz)]
    simp only [Bool.false_eq_true,if_false]

#print axioms namedTake_names
#print axioms stationNames_of_semantic
#print axioms stationSemantic_of_text
#print axioms even_row_semantic_names
#print axioms takePrime_of_named_row
#print axioms even_state_comma_free
#print axioms storeLabel_even_true_pair_inj
#print axioms named_row_of_takePrime
#print axioms takePrime_iff_named_row
#print axioms actual_read_zero_prime_iff_named
#print axioms semanticTake_spec
#print axioms expectedEvents_fifth
#print axioms flag_step_written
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
#print axioms canonical_current_iff_prime
#print axioms canonical_current_names

#check @prefixEffectFact_even
#check @encodes_prefix_effect
#check @canonical_current_iff_prime
#check @canonical_current_names

end Tile.Section4.Round3.R5TakePrimeRecognition
