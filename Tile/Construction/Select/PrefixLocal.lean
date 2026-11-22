/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.PrefixEffect

@[expose] public section


/-! A local transition check for the installed SELECT tables. Checked nodes
retain only a numeric state and two surviving semantic action classes.
Observed output and event histories occur only in the soundness invariant. -/
set_option autoImplicit false
namespace Tile.Construction.Select.PrefixLocal
open Tile.Construction.Select.Select
open Tile.Construction.Passes.Out.CarriedWord
open Tile.Construction.Encoding.SelectionAutomaton (Act)
open Tile.Construction.Select.PrefixEffect

/-- A fixed semantic specification, shared by every node at one bit depth. -/
structure Plan where
  output : List Bool
  events : List Bool
  finish : Nat → Bool

abbrev Plans := Bool → Option Plan
abbrev Node := Nat × Bool × Bool

def enabled (n : Node) (a : Bool) : Bool := if a then n.2.2 else n.2.1

def nonempty (n : Node) : Bool := n.2.1 || n.2.2

def tailPlan (p : Plan) : Plan := ⟨p.output.tail,p.events.tail,p.finish⟩
def tails (ps : Plans) : Plans := fun a => (ps a).map tailPlan

def guardB (ps : Plans) (n : Node) : Bool := nonempty n &&
  [false,true].all (fun a => !enabled n a || (ps a).isSome)

def endB (ps : Plans) (n : Node) : Bool :=
  [false,true].all fun a => !enabled n a ||
    match ps a with | none => false | some p => p.finish n.1

/-- Compare one actual edge with one fixed semantic action. The finish
condition is applied on the last bit, allowing the other class to disappear. -/
def bitMatches (ps : Plans) (edge : Nat → Bool → Bool → Nat → Bool)
    (last : Bool) (s : Nat) (b : Bool) (o : Bool × Nat) (a : Bool) : Bool :=
  match ps a with
  | none => false
  | some p => decide (p.output.head? = some o.1) &&
      decide (p.events.head? = some (edge s b o.1 o.2)) && (!last || p.finish o.2)

def next (ps : Plans) (edge : Nat → Bool → Bool → Nat → Bool)
    (last : Bool) (n : Node) (b : Bool) (o : Bool × Nat) : Node :=
  ⟨o.2,n.2.1 && bitMatches ps edge last n.1 b o false,
    n.2.2 && bitMatches ps edge last n.1 b o true⟩

/-- Reverse coverage checks every option; forward coverage checks each
surviving action separately, using the same local comparison. -/
def localB (opts : Nat → Bool → List (Bool × Nat)) (active : Nat → Bool)
    (ps : Plans) (edge : Nat → Bool → Bool → Nat → Bool)
    (last : Bool) (b : Bool) (n : Node) : Bool :=
  active n.1 && (opts n.1 b).all (fun o => nonempty (next ps edge last n b o)) &&
    [false,true].all (fun a => !enabled n a ||
      (opts n.1 b).any (fun o => bitMatches ps edge last n.1 b o a))

/-- Equal numeric states are merged only when both action-class bits agree. -/
def nextLevel (opts : Nat → Bool → List (Bool × Nat)) (ps : Plans)
    (edge : Nat → Bool → Bool → Nat → Bool) (last : Bool) (b : Bool)
    (nodes : List Node) : List Node :=
  (nodes.flatMap fun n => (opts n.1 b).map (next ps edge last n b)).eraseDups

/-- One structural pass over the actual encoded input. -/
def runCheck (opts : Nat → Bool → List (Bool × Nat)) (active : Nat → Bool)
    (edge : Nat → Bool → Bool → Nat → Bool) : Plans → List Bool → List Node → Bool
  | ps, [], nodes => nodes.all (guardB ps) && nodes.all (endB ps)
  | ps, b :: bs, nodes => nodes.all (guardB ps) &&
      (nodes.all (localB opts active ps edge bs.isEmpty b) &&
       runCheck opts active edge (tails ps) bs (nextLevel opts ps edge bs.isEmpty b nodes))

def initial (ps : Plans) (s : Nat) : Node := ⟨s,(ps false).isSome,(ps true).isSome⟩
def checkPlans (opts : Nat → Bool → List (Bool × Nat)) (active : Nat → Bool)
    (edge : Nat → Bool → Bool → Nat → Bool) (ps : Plans) (s : Nat) (input : List Bool) : Bool :=
  runCheck opts active edge ps input [initial ps s]

theorem enabled_next (ps : Plans) (edge : Nat → Bool → Bool → Nat → Bool)
    (last : Bool) (n : Node) (b : Bool) (o : Bool × Nat) (a : Bool) :
    enabled (next ps edge last n b o) a = true ↔
      enabled n a = true ∧ bitMatches ps edge last n.1 b o a = true := by
  cases a <;> simp only [enabled,next,Bool.and_eq_true,Bool.false_eq_true,if_false,if_true]

theorem guard_sound {ps : Plans} {n : Node} (h : guardB ps n = true) :
    (∃ a, enabled n a = true) ∧ (∀ a, enabled n a = true → ∃ p, ps a = some p) := by
  have hh : nonempty n = true ∧
      [false,true].all (fun a => !enabled n a || (ps a).isSome) = true := by
    simpa only [guardB,Bool.and_eq_true] using h
  constructor
  · have hor : n.2.1 = true ∨ n.2.2 = true := by
      simpa only [nonempty,Bool.or_eq_true] using hh.1
    rcases hor with hs | ht
    · exact ⟨false,hs⟩
    · exact ⟨true,ht⟩
  · intro a ha
    have hp := List.all_eq_true.mp hh.2 a (by cases a <;> simp)
    simp only [ha,Bool.not_true,Bool.false_or] at hp
    cases he : ps a with
    | none => simp only [he,Option.isSome_none,Bool.false_eq_true] at hp
    | some p => exact ⟨p,rfl⟩

theorem end_sound {ps : Plans} {n : Node} (h : endB ps n = true)
    (a : Bool) (p : Plan) (ha : enabled n a = true) (hp : ps a = some p) :
    p.finish n.1 = true := by
  have hh := List.all_eq_true.mp h a (by cases a <;> simp)
  simpa only [ha,hp,Bool.not_true,Bool.false_or] using hh

theorem bitMatches_sound {ps : Plans} {edge : Nat → Bool → Bool → Nat → Bool}
    {last : Bool} {s : Nat} {b : Bool} {o : Bool × Nat} {a : Bool}
    (h : bitMatches ps edge last s b o a = true) :
    ∃ p, ps a = some p ∧ p.output.head? = some o.1 ∧
      p.events.head? = some (edge s b o.1 o.2) ∧ (last = true → p.finish o.2 = true) := by
  cases hp : ps a with
  | none => simp only [bitMatches,hp,Bool.false_eq_true] at h
  | some p =>
    refine ⟨p,rfl,?_⟩
    have hh : (p.output.head? = some o.1 ∧ p.events.head? = some (edge s b o.1 o.2)) ∧
        (!last || p.finish o.2) = true := by
      simpa only [bitMatches,hp,Bool.and_eq_true,decide_eq_true_eq] using h
    exact ⟨hh.1.1,hh.1.2,fun hl => by simpa only [hl,Bool.not_true,Bool.false_or] using hh.2⟩

theorem local_sound {opts : Nat → Bool → List (Bool × Nat)} {active : Nat → Bool}
    {ps : Plans} {edge : Nat → Bool → Bool → Nat → Bool} {last b : Bool} {n : Node}
    (h : localB opts active ps edge last b n = true) :
    active n.1 = true ∧
      (∀ o ∈ opts n.1 b, nonempty (next ps edge last n b o) = true) ∧
      (∀ a, enabled n a = true → ∃ o ∈ opts n.1 b, bitMatches ps edge last n.1 b o a = true) := by
  have hh : (active n.1 = true ∧
      (opts n.1 b).all (fun o => nonempty (next ps edge last n b o)) = true) ∧
      [false,true].all (fun a => !enabled n a ||
        (opts n.1 b).any (fun o => bitMatches ps edge last n.1 b o a)) = true := by
    simpa only [localB,Bool.and_eq_true] using h
  refine ⟨hh.1.1,fun o ho => List.all_eq_true.mp hh.1.2 o ho,?_⟩
  intro a ha
  have h := List.all_eq_true.mp hh.2 a (by cases a <;> simp)
  simp only [ha,Bool.not_true,Bool.false_or] at h
  exact List.any_eq_true.mp h

theorem next_mem {opts : Nat → Bool → List (Bool × Nat)} {ps : Plans}
    {edge : Nat → Bool → Bool → Nat → Bool} {last b : Bool} {nodes : List Node}
    {n : Node} (hn : n ∈ nodes) {o : Bool × Nat} (ho : o ∈ opts n.1 b) :
    next ps edge last n b o ∈ nextLevel opts ps edge last b nodes := by
  rw [nextLevel,List.mem_eraseDups]
  exact List.mem_flatMap.mpr ⟨n,hn,List.mem_map.mpr ⟨o,ho,rfl⟩⟩

theorem take_succ_head (xs : List Bool) (b : Bool) (h : xs.head? = some b) (k : Nat) :
    xs.take (k+1) = b :: xs.tail.take k := by
  cases xs with
  | nil => cases h
  | cons c cs =>
    have hc : c = b := Option.some.inj h
    subst c
    rfl

/-- A single node's proof invariant remembers complete histories while its
checked representation retains only the numeric state and action mask. -/
structure NodeFact (D : Data) (edge : Nat → Bool → Bool → Nat → Bool)
    (ps : Plans) (n : Node) (input : List Bool) : Prop where
  reverse : ∀ k, k ≤ input.length → ∀ t out events,
    EffectPath D edge n.1 (input.take k) out events t →
    ∃ a p, enabled n a = true ∧ ps a = some p ∧ out = p.output.take k ∧
      events = p.events.take k ∧ (k = input.length → p.finish t = true)
  forward : ∀ a p, enabled n a = true → ps a = some p →
    ∀ k, k ≤ input.length → ∃ t,
      EffectPath D edge n.1 (input.take k) (p.output.take k) (p.events.take k) t ∧
      (k = input.length → p.finish t = true)

/-- Monotone action-class filtering supplies a coherent action for the
entire prefix; merging identical nodes preserves this invariant. -/
theorem run_sound (D : Data) (opts : Nat → Bool → List (Bool × Nat)) (active : Nat → Bool)
    (edge : Nat → Bool → Bool → Nat → Bool)
    (hOpts : ∀ s b, D.opts s b = opts s b)
    (hActive : ∀ s, active s = true ↔ s < D.n ∧ 4 ≤ D.keyOf s) :
    ∀ input ps nodes, runCheck opts active edge ps input nodes = true →
      ∀ n ∈ nodes, NodeFact D edge ps n input := by
  intro input
  induction input with
  | nil =>
    intro ps nodes h n hn
    have hh : nodes.all (guardB ps) = true ∧ nodes.all (endB ps) = true := by
      simpa only [runCheck,Bool.and_eq_true] using h
    have hg := guard_sound (List.all_eq_true.mp hh.1 n hn)
    have he := List.all_eq_true.mp hh.2 n hn
    constructor
    · intro k hk t out events hp
      have hk0 : k = 0 := by simpa only [List.length_nil,Nat.le_zero] using hk
      subst k
      cases hp
      obtain ⟨a,ha⟩ := hg.1
      obtain ⟨p,hp⟩ := hg.2 a ha
      exact ⟨a,p,ha,hp,rfl,rfl,fun _ => end_sound he a p ha hp⟩
    · intro a p ha hp k hk
      have hk0 : k = 0 := by simpa only [List.length_nil,Nat.le_zero] using hk
      subst k
      exact ⟨n.1,.nil n.1,fun _ => end_sound he a p ha hp⟩
  | cons b bs ih =>
    intro ps nodes h n hn
    have hh : nodes.all (guardB ps) = true ∧
        (nodes.all (localB opts active ps edge bs.isEmpty b) = true ∧
        runCheck opts active edge (tails ps) bs (nextLevel opts ps edge bs.isEmpty b nodes) =
            true) := by
      simpa only [runCheck,Bool.and_eq_true] using h
    have hg := guard_sound (List.all_eq_true.mp hh.1 n hn)
    have hl := local_sound (List.all_eq_true.mp hh.2.1 n hn)
    have hchild := ih (tails ps) (nextLevel opts ps edge bs.isEmpty b nodes) hh.2.2
    constructor
    · intro k hk t out events hp
      cases k with
      | zero =>
        cases hp
        obtain ⟨a,ha⟩ := hg.1
        obtain ⟨p,hp⟩ := hg.2 a ha
        exact ⟨a,p,ha,hp,rfl,rfl,fun hf => by simp at hf⟩
      | succ k =>
        simp only [List.take_succ_cons] at hp
        cases hp with
        | cons s rb rest out events t r hr hs hb hkey hp =>
          have ho : (r.bp,r.t) ∈ opts n.1 b := by
            rw [← hOpts]
            simpa only [hs,hb] using ((D.mem_rows r).mp hr).2
          have hc := hchild _ (next_mem hn ho)
          obtain ⟨a,p',ha,hp',hout,hev,hfinish⟩ := hc.reverse k
              (by simp only [List.length_cons] at hk; omega) _ _ _ hp
          obtain ⟨ha0,hm⟩ := (enabled_next _ _ _ _ _ _ a).mp ha
          obtain ⟨p,hp0,hout0,hev0,_⟩ := bitMatches_sound hm
          have hpt : p' = tailPlan p := by
            have ht : some (tailPlan p) = some p' := by
                simpa only [tails,hp0,Option.map_some] using hp'
            exact (Option.some.inj ht).symm
          subst p'
          refine ⟨a,p,ha0,hp0,?_,?_,?_⟩
          · rw [take_succ_head p.output r.bp hout0 k]
            exact congrArg (List.cons r.bp) hout
          · rw [take_succ_head p.events (edge n.1 b r.bp r.t) hev0 k]
            exact congrArg (List.cons (edge n.1 b r.bp r.t)) hev
          · intro hf
            exact hfinish (by simp only [List.length_cons] at hf; omega)
    · intro a p ha hp k hk
      cases k with
      | zero => exact ⟨n.1,.nil n.1,fun hf => by simp at hf⟩
      | succ k =>
        obtain ⟨o,ho,hm⟩ := hl.2.2 a ha
        have hn' := (enabled_next _ _ _ _ _ _ a).mpr ⟨ha,hm⟩
        obtain ⟨q,hq,hout0,hev0,_⟩ := bitMatches_sound hm
        have hqp : q = p := Option.some.inj (hq.symm.trans hp)
        subst q
        have htp : tails ps a = some (tailPlan p) := by simp only [tails,hp,Option.map_some]
        obtain ⟨t,hpath,hfinish⟩ := (hchild _ (next_mem hn ho)).forward a (tailPlan p) hn' htp k
          (by simp only [List.length_cons] at hk; omega)
        have hactive := (hActive n.1).mp hl.1
        have hr : (⟨n.1,b,o.1,o.2⟩ : Row) ∈ D.rows := by
          apply (D.mem_rows _).mpr
          exact ⟨hactive.1,by rw [hOpts]; exact ho⟩
        refine ⟨t,?_,fun hf => hfinish (by simp only [List.length_cons] at hf; omega)⟩
        rw [List.take_succ_cons,take_succ_head p.output o.1 hout0 k,
          take_succ_head p.events (edge n.1 b o.1 o.2) hev0 k]
        exact .cons n.1 b (bs.take k) ((tailPlan p).output.take k)
          ((tailPlan p).events.take k) t ⟨n.1,b,o.1,o.2⟩ hr rfl rfl hactive.2 hpath

/-- The local checker supplies the existing history-indexed contract,
without recording those histories during the closed computation. -/
theorem checkPlans_sound (D : Data) (opts : Nat → Bool → List (Bool × Nat)) (active : Nat → Bool)
    (edge : Nat → Bool → Bool → Nat → Bool)
    (hOpts : ∀ s b, D.opts s b = opts s b)
    (hActive : ∀ s, active s = true ↔ s < D.n ∧ 4 ≤ D.keyOf s)
    (ps : Plans) (s : Nat) (input : List Bool)
    (h : checkPlans opts active edge ps s input = true) :
    NodeFact D edge ps (initial ps s) input :=
  run_sound D opts active edge hOpts hActive input ps [initial ps s] h _ (by simp)

/-- Boolean action classes are exactly the existing two semantic actions. -/
def action (a : Bool) : Act := if a then .take else .skip

theorem action_isTake (a : Act) : action (isTake a) = a := by cases a <;> rfl

def singletonPlans (p : Plan) : Plans := fun a => if a then none else some p

theorem singleton_plan {p q : Plan} {a : Bool} (h : singletonPlans p a = some q) : q = p := by
  cases a with
  | false => exact (Option.some.inj h).symm
  | true => cases h

theorem initial_enabled (ps : Plans) (s : Nat) (a : Bool) (p : Plan) (h : ps a = some p) :
    enabled (initial ps s) a = true := by
  cases a <;> simp only [initial,enabled,Bool.false_eq_true,if_false,if_true,h,Option.isSome_some]

def headerPlan (ct : SelCode) : Plan :=
  ⟨[true],[false],fun t => decide (lookupCode ct (ph0,sig Data.q0) = some t)⟩
def terminalPlan : Plan :=
  ⟨encF Sym.E,List.replicate (encF Sym.E).length false,fun _ => true⟩

def bodyPlans (ct : SelCode) (x : (Ph × (Bool × Bool × Bool × Bool)) × Nat) (s : Sym) : Plans :=
  fun a => (selectStep (fun _ => action a) (canon x.1.2) s).map fun r =>
    ⟨encF r.1,expectedEvents x.1.2 s (action a) (encF s).length,
      fun t => decide (lookupCode ct (phStep x.1.1 s,sig r.2) = some t)⟩

theorem expectedEvents_take (g : Bool × Bool × Bool × Bool) (s : Sym) (a : Act)
    (k n : Nat) (hk : k ≤ n) :
    (expectedEvents g s a n).take k = expectedEvents g s a k := by
  unfold expectedEvents
  rw [← List.map_take,List.take_range,Nat.min_eq_left hk]

/-- One whole local check, shared without table-specific algorithm changes. -/
def prefixLocalCheck (D : Data) (ct : SelCode) (start : Nat) : Bool :=
  let tree := Tile.Construction.Select.TraceTable.recTree D
  let opts := Tile.Construction.Select.TraceTable.optsT tree
  let active := activeT D tree
  (checkPlans opts active namedTakeB (singletonPlans (headerPlan ct)) start [true] &&
    ct.all (fun x => selAlphabetF.all fun s => decide (phStep x.1.1 s = phBad) ||
      checkPlans opts active namedTakeB (bodyPlans ct x s) x.2 (encF s))) &&
    ct.all (fun x => decide (x.1.1 ≠ phFin) ||
      checkPlans opts active namedTakeB (singletonPlans terminalPlan) x.2 (encF Sym.E))

/-- The result has exactly the accepted six-field prefix/effect type. -/
theorem prefixLocal_sound (D : Data) (ct : SelCode) (start : Nat)
    (hTree : Tile.Construction.Select.TraceTable.TreeOK D)
    (hCheck : prefixLocalCheck D ct start = true) : PrefixEffectFact D ct start := by
  let opts := Tile.Construction.Select.TraceTable.optsT
      (Tile.Construction.Select.TraceTable.recTree D)
  let active := activeT D (Tile.Construction.Select.TraceTable.recTree D)
  have hOpts : ∀ s b, D.opts s b = opts s b :=
    fun s b => (Tile.Construction.Select.TraceTable.optsT_eq D hTree s b).symm
  have hActive : ∀ s, active s = true ↔ s < D.n ∧ 4 ≤ D.keyOf s := activeT_spec D hTree
  change ((checkPlans opts active namedTakeB (singletonPlans (headerPlan ct)) start [true] &&
    ct.all (fun x => selAlphabetF.all fun s => decide (phStep x.1.1 s = phBad) ||
      checkPlans opts active namedTakeB (bodyPlans ct x s) x.2 (encF s))) &&
    ct.all (fun x => decide (x.1.1 ≠ phFin) ||
      checkPlans opts active namedTakeB (singletonPlans terminalPlan) x.2 (encF Sym.E))) =
          true at hCheck
  have hh : (checkPlans opts active namedTakeB (singletonPlans (headerPlan ct)) start [true] =
      true ∧
    ct.all (fun x => selAlphabetF.all fun s => decide (phStep x.1.1 s = phBad) ||
      checkPlans opts active namedTakeB (bodyPlans ct x s) x.2 (encF s)) = true) ∧
    ct.all (fun x => decide (x.1.1 ≠ phFin) ||
      checkPlans opts active namedTakeB (singletonPlans terminalPlan) x.2 (encF Sym.E)) = true := by
    simpa only [Bool.and_eq_true] using hCheck
  have hheader := checkPlans_sound D opts active namedTakeB hOpts hActive _ start [true] hh.1.1
  have hbody : ∀ x ∈ ct, ∀ s ∈ selAlphabetF, phStep x.1.1 s ≠ phBad →
      NodeFact D namedTakeB (bodyPlans ct x s) (initial (bodyPlans ct x s) x.2) (encF s) := by
    intro x hx s hs hp
    have h := List.all_eq_true.mp (List.all_eq_true.mp hh.1.2 x hx) s hs
    simp only [hp,decide_false,Bool.false_or] at h
    exact checkPlans_sound D opts active namedTakeB hOpts hActive _ _ _ h
  have hterminal : ∀ x ∈ ct, x.1.1 = phFin →
      NodeFact D namedTakeB (singletonPlans terminalPlan)
        (initial (singletonPlans terminalPlan) x.2) (encF Sym.E) := by
    intro x hx hp
    have h := List.all_eq_true.mp hh.2 x hx
    have hn : ¬ x.1.1 ≠ phFin := fun hne => hne hp
    simp only [hn,decide_false,Bool.false_or] at h
    exact checkPlans_sound D opts active namedTakeB hOpts hActive _ _ _ h
  constructor
  · intro t out events hpath
    obtain ⟨a,p,_,hp,ho,he,hf⟩ := hheader.reverse 1 (by simp) t out events
        (by simpa only [initial,List.take_succ_cons,List.take_zero] using hpath)
    have hpp := singleton_plan hp
    subst p
    exact ⟨ho,he,of_decide_eq_true (hf rfl)⟩
  · have hp : singletonPlans (headerPlan ct) false = some (headerPlan ct) := rfl
    obtain ⟨t,hpath,hf⟩ := hheader.forward false (headerPlan ct)
      (initial_enabled _ _ _ _ hp) hp 1 (by simp)
    exact ⟨t,by simpa only [initial,headerPlan,List.take_succ_cons,List.take_zero] using hpath,
      of_decide_eq_true (hf rfl)⟩
  · intro x hx hp k hk t out events hpath
    obtain ⟨a,p,_,hpp,ho,he,_⟩ := (hterminal x hx hp).reverse k hk t out events hpath
    have hpp' := singleton_plan hpp
    subst p
    refine ⟨ho,?_⟩
    simpa only [terminalPlan,List.take_replicate,Nat.min_eq_left hk] using he
  · intro x hx hp k hk
    have hpp : singletonPlans terminalPlan false = some terminalPlan := rfl
    obtain ⟨t,hpath,_⟩ := (hterminal x hx hp).forward false terminalPlan
      (initial_enabled _ _ _ _ hpp) hpp k hk
    exact ⟨t,by simpa only [initial,terminalPlan,List.take_replicate,Nat.min_eq_left hk] using
                    hpath⟩
  · intro x hx s hs hp k hk t out events hpath
    obtain ⟨a,p,_,hpp,ho,he,hf⟩ := (hbody x hx s hs hp).reverse k hk t out events hpath
    cases hstep : selectStep (fun _ => action a) (canon x.1.2) s with
    | none => simp only [bodyPlans,hstep,Option.map_none] at hpp; cases hpp
    | some r =>
      have hpp' : (⟨encF r.1,expectedEvents x.1.2 s (action a) (encF s).length,
          fun t => decide (lookupCode ct (phStep x.1.1 s,sig r.2) = some t)⟩ : Plan) = p := by
        simpa only [bodyPlans,hstep,Option.map_some,Option.some.injEq] using hpp
      subst p
      exact ⟨action a,r.1,r.2,hstep,ho,he.trans (expectedEvents_take _ _ _ k _ hk),
        fun hk' => of_decide_eq_true (hf hk')⟩
  · intro x hx s hs hp k hk a s' q' hstep
    let p : Plan := ⟨encF s',expectedEvents x.1.2 s a (encF s).length,
      fun t => decide (lookupCode ct (phStep x.1.1 s,sig q') = some t)⟩
    have hpp : bodyPlans ct x s (isTake a) = some p := by
      simp only [bodyPlans,action_isTake,hstep,Option.map_some,p]
    obtain ⟨t,hpath,hf⟩ := (hbody x hx s hs hp).forward (isTake a) p
      (initial_enabled _ _ _ _ hpp) hpp k hk
    refine ⟨t,?_,fun hk' => of_decide_eq_true (hf hk')⟩
    simpa only [initial,p,expectedEvents_take _ _ _ k _ hk] using hpath

#print axioms Plan
#print axioms Plans
#print axioms Node
#print axioms enabled
#print axioms nonempty
#print axioms tailPlan
#print axioms tails
#print axioms guardB
#print axioms endB
#print axioms bitMatches
#print axioms next
#print axioms localB
#print axioms nextLevel
#print axioms runCheck
#print axioms initial
#print axioms checkPlans
#print axioms enabled_next
#print axioms guard_sound
#print axioms end_sound
#print axioms bitMatches_sound
#print axioms local_sound
#print axioms next_mem
#print axioms take_succ_head
#print axioms NodeFact
#print axioms run_sound
#print axioms checkPlans_sound
#print axioms action
#print axioms action_isTake
#print axioms singletonPlans
#print axioms singleton_plan
#print axioms initial_enabled
#print axioms headerPlan
#print axioms terminalPlan
#print axioms bodyPlans
#print axioms expectedEvents_take
#print axioms prefixLocalCheck
#print axioms prefixLocal_sound

#check @prefixLocal_sound
#check @PrefixEffectFact.header_reverse
#check @PrefixEffectFact.header_forward
#check @PrefixEffectFact.terminal_reverse
#check @PrefixEffectFact.terminal_forward
#check @PrefixEffectFact.reverse
#check @PrefixEffectFact.forward
end Tile.Construction.Select.PrefixLocal
