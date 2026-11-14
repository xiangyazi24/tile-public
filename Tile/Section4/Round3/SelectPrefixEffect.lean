/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5SelectWordTrace
public import Tile.Section4.Round3.R5TakePrime
public import Tile.Section4.Round3.R5NativeSelectClassifierRowNames
public import Tile.Section4.U4.SelectTraceTable

@[expose] public section


/-! Output-preserving prefixes of the actual SELECT option table.
The finite checker explores each symbol's option tree and records both the
intermediate numeric state and every emitted bit. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.SelectPrefixEffect

open Tile.Section4.Round3.PassDriverSelect
open Tile.Section4.Round3.CarriedWord
open Tile.Section4.Paper.SelectionAutomaton (Act)

/-- An actual option path with its emitted output retained as an index. -/
inductive OutputPath (D : Data) : Nat → List Bool → List Bool → Nat → Prop
  | nil (s : Nat) : OutputPath D s [] [] s
  | cons (s : Nat) (b : Bool) (bs out : List Bool) (t : Nat) (r : Row)
      (hr : r ∈ D.rows) (hs : r.s = s) (hb : r.b = b)
      (hk : 4 ≤ D.keyOf s) (h : OutputPath D r.t bs out t) :
      OutputPath D s (b :: bs) (r.bp :: out) t

/-- Erasure retains the existing all-options input path. -/
theorem OutputPath.erase {D : Data} {s t : Nat} {input out : List Bool}
    (h : OutputPath D s input out t) : R5SelectWordTrace.OptPath D s input t := by
  induction h with
  | nil s => exact .nil s
  | cons s b bs out t r hr hs hb hk h ih => exact .cons s b bs t r hr hs hb hk ih

/-- Every existing input path has an actual output witness. -/
theorem outputPath_of_optPath {D : Data} {s t : Nat} {input : List Bool}
    (h : R5SelectWordTrace.OptPath D s input t) : ∃ out, OutputPath D s input out t := by
  induction h with
  | nil s => exact ⟨[],.nil s⟩
  | cons s b bs t r hr hs hb hk h ih =>
    obtain ⟨out,hout⟩ := ih
    exact ⟨r.bp :: out,.cons s b bs out t r hr hs hb hk hout⟩

theorem OutputPath.length {D : Data} {s t : Nat} {input out : List Bool}
    (h : OutputPath D s input out t) : out.length = input.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ _ _ _ _ _ _ ih => simpa only [List.length_cons] using congrArg Nat.succ ih

theorem OutputPath.append {D : Data} {s u t : Nat} {i₁ i₂ o₁ o₂ : List Bool}
    (h₁ : OutputPath D s i₁ o₁ u) (h₂ : OutputPath D u i₂ o₂ t) :
    OutputPath D s (i₁ ++ i₂) (o₁ ++ o₂) t := by
  induction h₁ with
  | nil => exact h₂
  | cons s b bs out u r hr hs hb hk h ih =>
    exact .cons s b (bs ++ i₂) (out ++ o₂) t r hr hs hb hk (ih h₂)

/-- Explore a fixed input prefix through every option. An installed balanced
lookup may be supplied without changing the actual option relation. -/
def explore (opts : Nat → Bool → List (Bool × Nat)) :
    Nat → List Bool → List (Nat × List Bool)
  | s, [] => [(s,[])]
  | s, b :: bs => (opts s b).flatMap fun o =>
      (explore opts o.2 bs).map fun q => (q.1,o.1 :: q.2)

/-- Every actual row path appears with its exact state and emitted output. -/
theorem OutputPath.mem_explore {D : Data} {opts : Nat → Bool → List (Bool × Nat)}
    (hOpts : ∀ s b, D.opts s b = opts s b) {s t : Nat} {input out : List Bool}
    (h : OutputPath D s input out t) : (t,out) ∈ explore opts s input := by
  induction h with
  | nil s => simp only [explore,List.mem_singleton]
  | cons s b bs out t r hr hs hb hk h ih =>
    simp only [explore]
    refine List.mem_flatMap.mpr ⟨(r.bp,r.t),?_,?_⟩
    · rw [← hOpts]
      simpa only [hs,hb] using ((D.mem_rows r).mp hr).2
    · exact List.mem_map.mpr ⟨(t,out),ih,rfl⟩

/-- The four semantic pairs are compared by constructor and Nat fields.
No equality instance or replacement table of source names is introduced. -/
def semTakeB : R5CommonSelectSourceDecoder.StateName →
    R5CommonSelectSourceDecoder.StateName → Bool
  | .q s, .q t => decide ((s = 0 ∧ t = 2282) ∨ (s = 1 ∧ t = 1046) ∨
      (s = 1666 ∧ t = 2282) ∨ (s = 2357 ∧ t = 1046))
  | _, _ => false

theorem semTakeB_spec (s t : R5CommonSelectSourceDecoder.StateName) :
    semTakeB s t = true ↔ R5TakePrime.SemTake s t := by
  cases s <;> cases t <;> simp [semTakeB,R5TakePrime.SemTake]

/-- Annotate the installed numeric edge through the existing semantic array.
Read and written bits remain part of the edge; no output-only test is used. -/
def namedTakeB (s : Nat) (b bp : Bool) (t : Nat) : Bool :=
  !b && bp && match Tile.Section4.U4.FamilySelectSpelling.stationStateNames[s]?,
      Tile.Section4.U4.FamilySelectSpelling.stationStateNames[t]? with
    | some a, some z => semTakeB a z
    | _, _ => false

theorem namedTakeB_spec (s t : Nat) (b bp : Bool)
    (a z : R5CommonSelectSourceDecoder.StateName)
    (hs : Tile.Section4.U4.FamilySelectSpelling.stationStateNames[s]? = some a)
    (ht : Tile.Section4.U4.FamilySelectSpelling.stationStateNames[t]? = some z) :
    namedTakeB s b bp t = true ↔ b = false ∧ bp = true ∧ R5TakePrime.SemTake a z := by
  simp only [namedTakeB,hs,ht,Bool.and_eq_true,Bool.not_eq_true',semTakeB_spec]
  tauto

/-- The expected event is computed from the semantic source, mark and action,
independently of both the written bit and the installed state names. -/
def semanticTake (g : Bool × Bool × Bool × Bool) (s : Sym) (a : Act) : Bool :=
  g.2.1 && !g.2.2.2 && match s with
    | .flag .y _ _ | .flag .f _ _ => isTake a
    | _ => false

/-- The fifth bit carries TAKE; all other bits carry a plain event. -/
def expectedEvents (g : Bool × Bool × Bool × Bool) (s : Sym) (a : Act)
    (k : Nat) : List Bool :=
  (List.range k).map fun n => decide (n = 4) && semanticTake g s a

/-- A live untaken final flag requires the TAKE action, even when its
installed bit edge has only one option. -/
theorem final_flag_requires_take (q : SState) (a : Act) (s' : Sym) (q' : SState)
    (hl : q.live = true) (ht : q.taken = none)
    (h : selectStep (fun _ => a) q (.flag .f false false) = some (s',q')) :
    a = .take ∧ s' = .flag .f q.first true ∧ q'.taken = some q.ord := by
  cases a with
  | skip => simp [selectStep,hl,ht,selMark] at h
  | take =>
    simp only [selectStep,hl,ht,selMark,↓reduceIte,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨hs,hq⟩ := h
    exact ⟨rfl,hs.symm,congrArg SState.taken hq.symm⟩

/-- Actual installed histories retain each edge's named annotation. -/
inductive EffectPath (D : Data) (edge : Nat → Bool → Bool → Nat → Bool) :
    Nat → List Bool → List Bool → List Bool → Nat → Prop
  | nil (s : Nat) : EffectPath D edge s [] [] [] s
  | cons (s : Nat) (b : Bool) (bs out events : List Bool) (t : Nat) (r : Row)
      (hr : r ∈ D.rows) (hs : r.s = s) (hb : r.b = b)
      (hk : 4 ≤ D.keyOf s) (h : EffectPath D edge r.t bs out events t) :
      EffectPath D edge s (b :: bs) (r.bp :: out) (edge s b r.bp r.t :: events) t

theorem EffectPath.output {D : Data} {edge : Nat → Bool → Bool → Nat → Bool}
    {s t : Nat} {input out events : List Bool} (h : EffectPath D edge s input out events t) :
    OutputPath D s input out t := by
  induction h with
  | nil s => exact .nil s
  | cons s b bs out events t r hr hs hb hk h ih => exact .cons s b bs out t r hr hs hb hk ih

theorem effectPath_of_outputPath {D : Data} (edge : Nat → Bool → Bool → Nat → Bool)
    {s t : Nat} {input out : List Bool} (h : OutputPath D s input out t) :
    ∃ events, EffectPath D edge s input out events t := by
  induction h with
  | nil s => exact ⟨[],.nil s⟩
  | cons s b bs out t r hr hs hb hk h ih =>
    obtain ⟨events,he⟩ := ih
    exact ⟨edge s b r.bp r.t :: events,.cons s b bs out events t r hr hs hb hk he⟩

theorem EffectPath.append {D : Data} {edge : Nat → Bool → Bool → Nat → Bool}
    {s u t : Nat} {i₁ i₂ o₁ o₂ e₁ e₂ : List Bool}
    (h₁ : EffectPath D edge s i₁ o₁ e₁ u) (h₂ : EffectPath D edge u i₂ o₂ e₂ t) :
    EffectPath D edge s (i₁ ++ i₂) (o₁ ++ o₂) (e₁ ++ e₂) t := by
  induction h₁ with
  | nil => exact h₂
  | cons s b bs out events u r hr hs hb hk h ih =>
    exact .cons s b (bs ++ i₂) (out ++ o₂) (events ++ e₂) t r hr hs hb hk (ih h₂)

theorem EffectPath.lengths {D : Data} {edge : Nat → Bool → Bool → Nat → Bool}
    {s t : Nat} {input out events : List Bool} (h : EffectPath D edge s input out events t) :
    out.length = input.length ∧ events.length = input.length := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    exact ⟨congrArg Nat.succ ih.1,congrArg Nat.succ ih.2⟩

/-- One product-frontier entry preserves the state and both entire histories. -/
structure Cut where
  state : Nat
  output : List Bool
  events : List Bool
  deriving DecidableEq

/-- Only source indices with an actual non-live state may be left. -/
def activeT (D : Data) (tree : Tile.Checker.IndexTree.T Tile.Section4.U4.SelectTraceTable.Rec)
    (s : Nat) : Bool :=
  decide (s < D.n) && decide (4 ≤ Tile.Section4.U4.SelectTraceTable.keyT tree s)

theorem activeT_spec (D : Data) (hTree : Tile.Section4.U4.SelectTraceTable.TreeOK D) (s : Nat) :
    activeT D (Tile.Section4.U4.SelectTraceTable.recTree D) s = true ↔
      s < D.n ∧ 4 ≤ D.keyOf s := by
  simp only [activeT,Bool.and_eq_true,decide_eq_true_eq,
    Tile.Section4.U4.SelectTraceTable.keyT_eq D hTree]

/-- All installed prefix histories, retaining source/target information in
actual option edges and both output and event vectors in every cut. -/
def frontier (opts : Nat → Bool → List (Bool × Nat)) (active : Nat → Bool)
    (edge : Nat → Bool → Bool → Nat → Bool) : Nat → List Bool → List Cut
  | s, [] => [⟨s,[],[]⟩]
  | s, b :: bs => if active s then (opts s b).flatMap fun o =>
      (frontier opts active edge o.2 bs).map fun c =>
        ⟨c.state,o.1 :: c.output,edge s b o.1 o.2 :: c.events⟩
    else []

theorem EffectPath.mem_frontier {D : Data}
    {opts : Nat → Bool → List (Bool × Nat)} {active : Nat → Bool}
    {edge : Nat → Bool → Bool → Nat → Bool}
    (hOpts : ∀ s b, D.opts s b = opts s b)
    (hActive : ∀ s, active s = true ↔ s < D.n ∧ 4 ≤ D.keyOf s)
    {s t : Nat} {input out events : List Bool} (h : EffectPath D edge s input out events t) :
    Cut.mk t out events ∈ frontier opts active edge s input := by
  induction h with
  | nil s => simp only [frontier,List.mem_singleton]
  | cons s b bs out events t r hr hs hb hk h ih =>
    have hr' := ((D.mem_rows r).mp hr)
    have has : active s = true := (hActive s).mpr ⟨hs ▸ hr'.1,hk⟩
    rw [frontier,has]
    refine List.mem_flatMap.mpr ⟨(r.bp,r.t),?_,?_⟩
    · rw [← hOpts]
      simpa only [hs,hb] using hr'.2
    · exact List.mem_map.mpr ⟨Cut.mk t out events,ih,rfl⟩

/-- Product-frontier membership reconstructs actual rows rather than a
chosen uniform-action scan. -/
theorem effectPath_of_frontier {D : Data}
    {opts : Nat → Bool → List (Bool × Nat)} {active : Nat → Bool}
    {edge : Nat → Bool → Bool → Nat → Bool}
    (hOpts : ∀ s b, D.opts s b = opts s b)
    (hActive : ∀ s, active s = true ↔ s < D.n ∧ 4 ≤ D.keyOf s) :
    ∀ (input : List Bool) (s : Nat) (c : Cut), c ∈ frontier opts active edge s input →
      EffectPath D edge s input c.output c.events c.state := by
  intro input
  induction input with
  | nil =>
    intro s c hc
    simp only [frontier,List.mem_singleton] at hc
    subst c
    exact .nil s
  | cons b bs ih =>
    intro s c hc
    simp only [frontier] at hc
    split at hc
    · rename_i has
      obtain ⟨o,ho,hmap⟩ := List.mem_flatMap.mp hc
      obtain ⟨d,hd,he⟩ := List.mem_map.mp hmap
      subst c
      have hs := (hActive s).mp has
      have hopt : o ∈ D.opts s b := by rw [hOpts]; exact ho
      have hr : (⟨s,b,o.1,o.2⟩ : Row) ∈ D.rows := (D.mem_rows _).mpr ⟨hs.1,hopt⟩
      exact .cons s b bs d.output d.events d.state ⟨s,b,o.1,o.2⟩ hr rfl rfl hs.2
        (ih o.2 d hd)
    · simp only [List.not_mem_nil] at hc

/-- One semantic candidate explains both complete observed prefix vectors.
At a full symbol it also supplies the entire successor signature code. -/
def matchesB (ct : SelCode) (x : (Ph × (Bool × Bool × Bool × Bool)) × Nat)
    (s : Sym) (k : Nat) (a : Act) (r : Sym × SState) (c : Cut) : Bool :=
  decide (c.output = (encF r.1).take k) &&
  decide (c.events = expectedEvents x.1.2 s a k) &&
  (decide (k ≠ (encF s).length) ||
    decide (lookupCode ct (phStep x.1.1 s,sig r.2) = some c.state))

theorem matchesB_spec (ct : SelCode) (x : (Ph × (Bool × Bool × Bool × Bool)) × Nat)
    (s : Sym) (k : Nat) (a : Act) (r : Sym × SState) (c : Cut) :
    matchesB ct x s k a r c = true ↔
      c.output = (encF r.1).take k ∧ c.events = expectedEvents x.1.2 s a k ∧
      (k = (encF s).length → lookupCode ct (phStep x.1.1 s,sig r.2) = some c.state) := by
  by_cases hk : k = (encF s).length <;>
    simp only [matchesB,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,hk]
  all_goals tauto

/-- A cut is explained by a legal action inferred from its whole history. -/
def explainsB (ct : SelCode) (x : (Ph × (Bool × Bool × Bool × Bool)) × Nat)
    (s : Sym) (k : Nat) (c : Cut) : Bool :=
  [Act.skip,Act.take].any fun a =>
    match selectStep (fun _ => a) (canon x.1.2) s with
    | none => false
    | some r => matchesB ct x s k a r c

theorem explainsB_spec {ct : SelCode} {x : (Ph × (Bool × Bool × Bool × Bool)) × Nat}
    {s : Sym} {k : Nat} {c : Cut} (h : explainsB ct x s k c = true) :
    ∃ a s' q', selectStep (fun _ => a) (canon x.1.2) s = some (s',q') ∧
      c.output = (encF s').take k ∧ c.events = expectedEvents x.1.2 s a k ∧
      (k = (encF s).length → lookupCode ct (phStep x.1.1 s,sig q') = some c.state) := by
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp h
  cases hstep : selectStep (fun _ => a) (canon x.1.2) s with
  | none =>
    rw [hstep] at ha
    cases ha
  | some r => exact ⟨a,r.1,r.2,hstep,(matchesB_spec _ _ _ _ _ _ _).mp (by simpa only [hstep] using ha)⟩

/-- For each bit prefix the same triple (state, output, events) is checked in
both directions. The reverse clause ranges over every installed option. -/
def prefixRowB (opts : Nat → Bool → List (Bool × Nat)) (active : Nat → Bool)
    (ct : SelCode) (x : (Ph × (Bool × Bool × Bool × Bool)) × Nat) (s : Sym) : Bool :=
  decide (phStep x.1.1 s = phBad) ||
    (List.range ((encF s).length + 1)).all fun k =>
      let cuts := frontier opts active namedTakeB x.2 ((encF s).take k)
      cuts.all (explainsB ct x s k) &&
      [Act.skip,Act.take].all fun a =>
        match selectStep (fun _ => a) (canon x.1.2) s with
        | none => true
        | some r => cuts.any (matchesB ct x s k a r)

/-- The arbitrary actual header edge preserves the header and reaches the
exact initial phase and signature, with a plain event. -/
def headerMatchesB (ct : SelCode) (c : Cut) : Bool :=
  decide (c.output = [true]) && decide (c.events = [false]) &&
    decide (lookupCode ct (ph0,sig Data.q0) = some c.state)

theorem headerMatchesB_spec (ct : SelCode) (c : Cut) :
    headerMatchesB ct c = true ↔ c.output = [true] ∧ c.events = [false] ∧
      lookupCode ct (ph0,sig Data.q0) = some c.state := by
  simp only [headerMatchesB,Bool.and_eq_true,decide_eq_true_eq]
  tauto

/-- The final E prefix copies its input and carries only plain events.
The terminal target may be a reset/live state rather than a SELECT code. -/
def terminalMatchesB (k : Nat) (c : Cut) : Bool :=
  decide (c.output = (encF Sym.E).take k) && decide (c.events = List.replicate k false)

theorem terminalMatchesB_spec (k : Nat) (c : Cut) :
    terminalMatchesB k c = true ↔ c.output = (encF Sym.E).take k ∧
      c.events = List.replicate k false := by
  simp only [terminalMatchesB,Bool.and_eq_true,decide_eq_true_eq]

/-- Only a final-phase code enters the terminal E clause. -/
def terminalRowB (opts : Nat → Bool → List (Bool × Nat)) (active : Nat → Bool)
    (x : (Ph × (Bool × Bool × Bool × Bool)) × Nat) : Bool :=
  decide (x.1.1 ≠ phFin) ||
    (List.range ((encF Sym.E).length + 1)).all fun k =>
      let cuts := frontier opts active namedTakeB x.2 ((encF Sym.E).take k)
      cuts.all (terminalMatchesB k) && cuts.any (terminalMatchesB k)

/-- One check definition is shared by all even table kinds. Every state
name is looked up in the existing 2904-name array by namedTakeB. The header
clause covers every actual option and certifies an actual header path. -/
def prefixEffectCheck (D : Data) (ct : SelCode) (start : Nat) : Bool :=
  let tree := Tile.Section4.U4.SelectTraceTable.recTree D
  let opts := Tile.Section4.U4.SelectTraceTable.optsT tree
  let active := activeT D tree
  let headers := frontier opts active namedTakeB start [true]
  ((headers.all (headerMatchesB ct) && headers.any (headerMatchesB ct)) &&
    (ct.all fun x => selAlphabetF.all (prefixRowB opts active ct x))) &&
    ct.all (terminalRowB opts active)

/-- Exact local source contract: arbitrary actual histories are explained,
and every legal action is realized, preserving output and all event bits. -/
structure PrefixEffectFact (D : Data) (ct : SelCode) (start : Nat) : Prop where
  header_reverse : ∀ t out events, EffectPath D namedTakeB start [true] out events t →
    out = [true] ∧ events = [false] ∧ lookupCode ct (ph0,sig Data.q0) = some t
  header_forward : ∃ t, EffectPath D namedTakeB start [true] [true] [false] t ∧
    lookupCode ct (ph0,sig Data.q0) = some t
  terminal_reverse : ∀ x ∈ ct, x.1.1 = phFin → ∀ k, k ≤ (encF Sym.E).length →
    ∀ t out events, EffectPath D namedTakeB x.2 ((encF Sym.E).take k) out events t →
      out = (encF Sym.E).take k ∧ events = List.replicate k false
  terminal_forward : ∀ x ∈ ct, x.1.1 = phFin → ∀ k, k ≤ (encF Sym.E).length →
    ∃ t, EffectPath D namedTakeB x.2 ((encF Sym.E).take k) ((encF Sym.E).take k)
      (List.replicate k false) t
  reverse : ∀ x ∈ ct, ∀ s ∈ selAlphabetF, phStep x.1.1 s ≠ phBad →
    ∀ k, k ≤ (encF s).length → ∀ t out events,
      EffectPath D namedTakeB x.2 ((encF s).take k) out events t →
      ∃ a s' q', selectStep (fun _ => a) (canon x.1.2) s = some (s',q') ∧
        out = (encF s').take k ∧ events = expectedEvents x.1.2 s a k ∧
        (k = (encF s).length → lookupCode ct (phStep x.1.1 s,sig q') = some t)
  forward : ∀ x ∈ ct, ∀ s ∈ selAlphabetF, phStep x.1.1 s ≠ phBad →
    ∀ k, k ≤ (encF s).length → ∀ a s' q',
      selectStep (fun _ => a) (canon x.1.2) s = some (s',q') →
      ∃ t, EffectPath D namedTakeB x.2 ((encF s).take k) ((encF s').take k)
        (expectedEvents x.1.2 s a k) t ∧
        (k = (encF s).length → lookupCode ct (phStep x.1.1 s,sig q') = some t)

theorem prefixEffect_sound (D : Data) (ct : SelCode) (start : Nat)
    (hTree : Tile.Section4.U4.SelectTraceTable.TreeOK D)
    (hCheck : prefixEffectCheck D ct start = true) : PrefixEffectFact D ct start := by
  let opts := Tile.Section4.U4.SelectTraceTable.optsT (Tile.Section4.U4.SelectTraceTable.recTree D)
  let active := activeT D (Tile.Section4.U4.SelectTraceTable.recTree D)
  have hOpts : ∀ s b, D.opts s b = opts s b :=
    fun s b => (Tile.Section4.U4.SelectTraceTable.optsT_eq D hTree s b).symm
  have hActive : ∀ s, active s = true ↔ s < D.n ∧ 4 ≤ D.keyOf s := activeT_spec D hTree
  change ((((frontier opts active namedTakeB start [true]).all (headerMatchesB ct) &&
    (frontier opts active namedTakeB start [true]).any (headerMatchesB ct)) &&
    ct.all (fun x => selAlphabetF.all (prefixRowB opts active ct x))) &&
    ct.all (terminalRowB opts active)) = true at hCheck
  obtain ⟨⟨⟨hHeader,hExists⟩,hCheck⟩,hTerminal⟩ := by
    simpa only [Bool.and_eq_true] using hCheck
  have hterminal : ∀ x ∈ ct, x.1.1 = phFin → ∀ k, k ≤ (encF Sym.E).length →
      (frontier opts active namedTakeB x.2 ((encF Sym.E).take k)).all
        (terminalMatchesB k) = true ∧
      (frontier opts active namedTakeB x.2 ((encF Sym.E).take k)).any
        (terminalMatchesB k) = true := by
    intro x hx hp k hk
    have h := List.all_eq_true.mp hTerminal x hx
    unfold terminalRowB at h
    have hn : ¬ x.1.1 ≠ phFin := fun hne => hne hp
    simp only [hn,decide_false,Bool.false_or] at h
    simpa only [Bool.and_eq_true] using
      (List.all_eq_true.mp h k (List.mem_range.mpr (by omega)))
  have hrow : ∀ x ∈ ct, ∀ s ∈ selAlphabetF, phStep x.1.1 s ≠ phBad →
      ∀ k, k ≤ (encF s).length →
        (frontier opts active namedTakeB x.2 ((encF s).take k)).all (explainsB ct x s k) = true ∧
        [Act.skip,Act.take].all (fun a =>
          match selectStep (fun _ => a) (canon x.1.2) s with
          | none => true
          | some r => (frontier opts active namedTakeB x.2 ((encF s).take k)).any
              (matchesB ct x s k a r)) = true := by
    intro x hx s hs hp k hk
    have h := List.all_eq_true.mp (List.all_eq_true.mp hCheck x hx) s hs
    unfold prefixRowB at h
    simp only [hp,decide_false,Bool.false_or] at h
    simpa only [Bool.and_eq_true] using
      (List.all_eq_true.mp h k (List.mem_range.mpr (by omega)))
  constructor
  · intro t out events hpath
    have hm := hpath.mem_frontier hOpts hActive
    exact (headerMatchesB_spec _ _).mp (List.all_eq_true.mp hHeader _ hm)
  · obtain ⟨c,hc,hm⟩ := List.any_eq_true.mp hExists
    obtain ⟨ho,he,hcode⟩ := (headerMatchesB_spec _ _).mp hm
    have hpath := effectPath_of_frontier hOpts hActive _ start c hc
    rw [ho,he] at hpath
    exact ⟨c.state,hpath,hcode⟩
  · intro x hx hp k hk t out events hpath
    have hm := hpath.mem_frontier hOpts hActive
    exact (terminalMatchesB_spec _ _).mp
      (List.all_eq_true.mp (hterminal x hx hp k hk).1 _ hm)
  · intro x hx hp k hk
    obtain ⟨c,hc,hm⟩ := List.any_eq_true.mp (hterminal x hx hp k hk).2
    obtain ⟨ho,he⟩ := (terminalMatchesB_spec _ _).mp hm
    have hpath := effectPath_of_frontier hOpts hActive _ x.2 c hc
    rw [ho,he] at hpath
    exact ⟨c.state,hpath⟩
  · intro x hx s hs hp k hk t out events hpath
    have hm := hpath.mem_frontier hOpts hActive
    exact explainsB_spec (List.all_eq_true.mp (hrow x hx s hs hp k hk).1 _ hm)
  · intro x hx s hs hp k hk a s' q' hstep
    have h := List.all_eq_true.mp (hrow x hx s hs hp k hk).2 a (by cases a <;> simp)
    rw [hstep] at h
    obtain ⟨c,hc,hm⟩ := List.any_eq_true.mp h
    obtain ⟨ho,he,hend⟩ := (matchesB_spec _ _ _ _ _ _ _).mp hm
    have hpath := effectPath_of_frontier hOpts hActive _ x.2 c hc
    rw [ho,he] at hpath
    exact ⟨c.state,hpath,hend⟩

#print axioms OutputPath
#print axioms OutputPath.erase
#print axioms outputPath_of_optPath
#print axioms OutputPath.length
#print axioms OutputPath.append
#print axioms explore
#print axioms OutputPath.mem_explore
#print axioms semTakeB
#print axioms semTakeB_spec
#print axioms namedTakeB
#print axioms namedTakeB_spec
#print axioms semanticTake
#print axioms expectedEvents
#print axioms final_flag_requires_take
#print axioms EffectPath
#print axioms EffectPath.output
#print axioms effectPath_of_outputPath
#print axioms EffectPath.append
#print axioms EffectPath.lengths
#print axioms Cut
#print axioms activeT
#print axioms activeT_spec
#print axioms frontier
#print axioms EffectPath.mem_frontier
#print axioms effectPath_of_frontier
#print axioms matchesB
#print axioms matchesB_spec
#print axioms explainsB
#print axioms explainsB_spec
#print axioms prefixRowB
#print axioms headerMatchesB
#print axioms headerMatchesB_spec
#print axioms terminalMatchesB
#print axioms terminalMatchesB_spec
#print axioms terminalRowB
#print axioms prefixEffectCheck
#print axioms PrefixEffectFact
#print axioms prefixEffect_sound
#print axioms instDecidableEqCut

#check @prefixEffect_sound
#check @PrefixEffectFact.header_reverse
#check @PrefixEffectFact.terminal_reverse
#check @PrefixEffectFact.reverse
#check @PrefixEffectFact.forward

end Tile.Section4.Round3.SelectPrefixEffect
