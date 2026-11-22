/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.WordTrace
public import Tile.Construction.Take.Prime
public import Tile.Construction.Passes.Cbp.RawBase
public import Tile.Construction.Native.SelectClassifierRowNames
public import Tile.Construction.Select.TraceTable
public import Tile.Construction.Select.OutputPath

@[expose] public section


/-! Output-preserving prefixes of the actual SELECT option table.
The finite checker explores each symbol's option tree and records both the
intermediate numeric state and every emitted bit. -/
set_option autoImplicit false
namespace Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.Select
open Tile.Construction.Passes.Out.CarriedWord
open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- Erasure retains the existing all-options input path. -/
theorem OutputPath.erase {D : Data} {s t : Nat} {input out : List Bool}
    (h : OutputPath D s input out t) : Tile.Construction.Select.WordTrace.OptPath D s input t := by
  induction h with
  | nil s => exact .nil s
  | cons s b bs out t r hr hs hb hk h ih => exact .cons s b bs t r hr hs hb hk ih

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

-- `semTakeB`, `semTakeB_spec`, `namedTakeB`, `namedTakeB_spec` are in
-- `Tile.Construction.Passes.Cbp.RawBase`.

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
    simp only [selectStep,hl,ht,selMark,↓reduceIte,Option.map_some,Option.some.injEq,Prod.mk.injEq]
        at h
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
def activeT (D : Data) (tree : Tile.Checker.IndexTree.T Tile.Construction.Select.TraceTable.Rec)
    (s : Nat) : Bool :=
  decide (s < D.n) && decide (4 ≤ Tile.Construction.Select.TraceTable.keyT tree s)

theorem activeT_spec (D : Data) (hTree : Tile.Construction.Select.TraceTable.TreeOK D) (s : Nat) :
    activeT D (Tile.Construction.Select.TraceTable.recTree D) s = true ↔
      s < D.n ∧ 4 ≤ D.keyOf s := by
  simp only [activeT,Bool.and_eq_true,decide_eq_true_eq,
    Tile.Construction.Select.TraceTable.keyT_eq D hTree]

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

#print axioms OutputPath
#print axioms OutputPath.erase
#print axioms OutputPath.length
#print axioms OutputPath.append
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
#print axioms PrefixEffectFact
#print axioms instDecidableEqCut

#check @PrefixEffectFact.header_reverse
#check @PrefixEffectFact.terminal_reverse
#check @PrefixEffectFact.reverse
#check @PrefixEffectFact.forward

end Tile.Construction.Select.PrefixEffect
