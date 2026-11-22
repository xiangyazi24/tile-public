/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Arm.Consistent

/-! Coherent pass provenance of the original armFrom.
The derived pass list is proved to flatten to that exact iterator, retaining
full SourcePiece/frame pairs; it supplies actual zero/one/two-hop provenance. -/
set_option autoImplicit false
namespace Tile.Construction.Arm.Trajectory
open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Passes.Out.OutgoingSource Tile.Construction.Passes.Out.OutgoingEnvelope
open Tile.Construction.Arm.Passes
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)
noncomputable section
abbrev Pass := RunContext × NativeFrame

/-- Only the original outgoing passNext branch continues the original arm. -/
def next (v : Pass) : Option Pass :=
  match passNext v.1 v.2 with
  | some (.outgoing ctx f) => some (ctx,f)
  | _ => none

def atPass : Nat → Pass → Option Pass
  | 0, v => some v
  | t+1, v => (next v).bind (atPass t)

def passes : Nat → Pass → List Pass
  | 0, _ => []
  | k+1, v => v :: ((next v).toList.flatMap (passes k))

/-- Literal full-piece/frame flattening equals the original armFrom. -/
theorem passes_flatten : ∀ k v,
    (passes k v).flatMap (fun w => (passPieces w.1).map (fun P => (P,w.2))) =
      armFrom k v.1 v.2
  | 0, v => rfl
  | k+1, v => by
    simp only [passes,List.flatMap_cons,armFrom]
    cases h : passNext v.1 v.2 with
    | none => simp [next,h]
    | some htarget =>
      cases htarget <;> simp [next,h,passes_flatten]

private theorem atPass_add : ∀ a b v,
    atPass (a+b) v = (atPass a v).bind (atPass b)
  | 0, b, v => by simp [atPass]
  | a+1, b, v => by
    rw [show a+1+b=(a+b)+1 by omega,atPass]
    cases h : next v <;> simp [atPass,h,atPass_add a b]

private theorem mem_passes : ∀ k v w,
    w ∈ passes k v ↔ ∃ t < k, atPass t v = some w
  | 0, v, w => by simp [passes]
  | k+1, v, w => by
    simp only [passes,List.mem_cons,List.mem_flatMap,Option.mem_toList]
    constructor
    · rintro (rfl | ⟨z,hz,hw⟩)
      · exact ⟨0,by omega,rfl⟩
      · obtain ⟨t,ht,he⟩ := (mem_passes k z w).mp hw
        exact ⟨t+1,by omega,by simp [atPass,hz,he]⟩
    · rintro ⟨t,ht,he⟩
      cases t with
      | zero => exact Or.inl (Option.some.inj he).symm
      | succ t =>
        right
        simp only [atPass,Option.bind_eq_some_iff] at he
        obtain ⟨z,hz,he⟩ := he
        exact ⟨z,hz,(mem_passes k z w).mpr ⟨t,by omega,he⟩⟩

/-- Actual pass-index advancement along a fixed number of original handoffs. -/
inductive Advances : Nat → Nat → Nat → Nat → Nat → Prop
  | zero (idx i) : Advances 0 idx i idx i
  | step {t idx i mid j last l} : Adv idx i mid j →
      Advances t mid j last l → Advances (t+1) idx i last l

private theorem Advances.monotone {t idx i idx' j : Nat}
    (h : Advances t idx i idx' j) : idx ≤ idx' := by
  induction h with
  | zero => omega
  | step hs ht ih => rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

private theorem Advances.same_leg {t idx i idx' j : Nat}
    (h : Advances t idx i idx' j) (he : idx' = idx) : j=i+t := by
  induction h with
  | zero => omega
  | @step t idx i mid q last l hs ht ih =>
    have hm := ht.monotone
    rcases hs with ⟨hmidx,hq⟩ | ⟨hmidx,hq⟩
    · have hx : last=mid := he.trans hmidx.symm
      have := ih hx
      omega
    · omega

private theorem next_at {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    (hcb : root.content.cb=Tile.Construction.Seed.MacroSeedWord.seedCB n) {v w : Pass}
    (hA : At n root bay s idx i v.1 v.2) (hn : next v=some w) :
    ∃ idx' j, Adv idx i idx' j ∧ At n root bay s idx' j w.1 w.2 := by
  unfold next at hn
  split at hn
  next ctx f hnxt =>
    have hw : w=(ctx,f) := (Option.some.inj hn).symm
    subst w
    unfold passNext at hnxt
    obtain ⟨P,hP,hh⟩ := Option.bind_eq_some_iff.mp hnxt
    have hctx := pass_context v.1 (fun run hk => at_delay hA run hk) P (List.mem_of_getLast? hP)
    exact adv_at hcb (by rw [hctx]; exact hA) hh
  next => simp at hn

private theorem atPass_at {n : Nat} {root : Root} {bay : Fin 3} {s : Nat}
    (hcb : root.content.cb=Tile.Construction.Seed.MacroSeedWord.seedCB n) :
    ∀ t {v w : Pass} {idx i : Nat}, At n root bay s idx i v.1 v.2 →
      atPass t v=some w →
      ∃ idx' j, Advances t idx i idx' j ∧ At n root bay s idx' j w.1 w.2
  | 0, v, w, idx, i, hA, ht => by
    have he : v=w := Option.some.inj ht
    subst w
    exact ⟨idx,i,.zero _ _,hA⟩
  | t+1, v, w, idx, i, hA, ht => by
    simp only [atPass,Option.bind_eq_some_iff] at ht
    obtain ⟨mid,hm,ht⟩ := ht
    obtain ⟨idx1,j1,hs,hA1⟩ := next_at hcb hA hm
    obtain ⟨idx',j,hpath,hA'⟩ := atPass_at hcb t hA1 ht
    exact ⟨idx',j,.step hs hpath,hA'⟩

/-- Explicit actual-context provenance needed by the zero/one/two-gap geometry. -/
def ShortPair (idx i idx' j : Nat) (v w : Pass) : Prop :=
  (idx' = idx → j=i → v=w) ∧
  (idx' = idx → j=i+1 → next v=some w) ∧
  (idx' = idx → j=i+2 → ∃ mid, next v=some mid ∧ next mid=some w)

private theorem shortPair_of_path {t idx i idx' j : Nat} {v w : Pass}
    (hp : Advances t idx i idx' j) (ht : atPass t v=some w) : ShortPair idx i idx' j v w := by
  have hs := hp.same_leg
  refine ⟨?_,?_,?_⟩
  · intro he hj
    have h0 : t=0 := by have := hs he; omega
    subst t
    exact Option.some.inj ht
  · intro he hj
    have h1 : t=1 := by have := hs he; omega
    subst t
    cases hn : next v with
    | none => simp [atPass,hn] at ht
    | some z =>
      have he : z=w := by simpa [atPass,hn] using ht
      simpa only [he] using hn
  · intro he hj
    have h2 : t=2 := by have := hs he; omega
    subst t
    simp only [atPass,Option.bind_eq_some_iff] at ht
    obtain ⟨mid,hm,z,hz,he⟩ := ht
    have he' : z=w := Option.some.inj he
    exact ⟨mid,hm,he' ▸ hz⟩

/-- One coherent ordering of the actual piece pair along the original recursion. -/
def OrderedPair (n : Nat) (root : Root) (bay : Fin 3) (s : Nat)
    (P : SourcePiece) (f : NativeFrame) (Q : SourcePiece) (g : NativeFrame) : Prop :=
  ∃ idx i idx' j ctx ctx',
    P ∈ passPieces ctx ∧ Q ∈ passPieces ctx' ∧
    At n root bay s idx i ctx f ∧ At n root bay s idx' j ctx' g ∧
    P.context=ctx ∧ Q.context=ctx' ∧ idx ≤ idx' ∧ (idx' = idx → i ≤ j) ∧
    ShortPair idx i idx' j (ctx,f) (ctx',g)

/-- Coherent pair producer: same-pass identity and actual one/two-hop contexts,
not two independently chosen At witnesses. -/
theorem armFrom_pair_ordered {n : Nat} {root : Root} {bay : Fin 3} {s : Nat}
    (hcb : root.content.cb=Tile.Construction.Seed.MacroSeedWord.seedCB n) (k : Nat)
        {ctx : RunContext} {f : NativeFrame}
    {idx i : Nat} (hA : At n root bay s idx i ctx f)
    {P Q : SourcePiece} {g h : NativeFrame}
    (hP : (P,g) ∈ armFrom k ctx f) (hQ : (Q,h) ∈ armFrom k ctx f) :
    OrderedPair n root bay s P g Q h ∨ OrderedPair n root bay s Q h P g := by
  rw [← passes_flatten k (ctx,f)] at hP hQ
  obtain ⟨v,hv,hP⟩ := List.mem_flatMap.mp hP
  obtain ⟨w,hw,hQ⟩ := List.mem_flatMap.mp hQ
  obtain ⟨P',hP',hPe⟩ := List.mem_map.mp hP
  obtain ⟨Q',hQ',hQe⟩ := List.mem_map.mp hQ
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hPe
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hQe
  obtain ⟨a,ha,hav⟩ := (mem_passes k (ctx,f) v).mp hv
  obtain ⟨b,hb,hbw⟩ := (mem_passes k (ctx,f) w).mp hw
  have ordered (a b : Nat) (v w : Pass) (ha : atPass a (ctx,f)=some v)
      (hb : atPass b (ctx,f)=some w) (hle : a≤b)
      (P Q : SourcePiece) (hP : P∈passPieces v.1) (hQ : Q∈passPieces w.1) :
      OrderedPair n root bay s P v.2 Q w.2 := by
    obtain ⟨idx1,i1,hpath1,hA1⟩ := atPass_at hcb a hA ha
    have hp : atPass (b-a) v=some w := by
      have he := atPass_add a (b-a) (ctx,f)
      rw [Nat.add_sub_of_le hle,ha,Option.bind_some] at he
      exact he.symm.trans hb
    obtain ⟨idx2,i2,hpath2,hA2⟩ := atPass_at hcb (b-a) hA1 hp
    exact ⟨idx1,i1,idx2,i2,v.1,w.1,hP,hQ,hA1,hA2,
      pass_context v.1 (fun run hk => at_delay hA1 run hk) P hP,
      pass_context w.1 (fun run hk => at_delay hA2 run hk) Q hQ,
      hpath2.monotone,(by intro he; have := hpath2.same_leg he; omega),
      shortPair_of_path hpath2 hp⟩
  rcases Nat.le_total a b with hab | hba
  · exact Or.inl (ordered a b v w hav hbw hab P' Q' hP' hQ')
  · exact Or.inr (ordered b a w v hbw hav hba Q' P' hQ' hP')

/-- Actual arm moves inherit that single coherent pass trajectory. -/
theorem arm_moves_pair_ordered
    {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
    {root : Root} (hanchor : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode hseed root)
    (hcanon : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode root)
    (bay : Fin 3) (fork : EntryRef) {m m' : Tile.Construction.Intake.DeliveryLinks.Move}
    (hm : m ∈ armMoves root bay fork) (hm' : m' ∈ armMoves root bay fork) :
    ∃ (s : Nat) (P Q : SourcePiece) (f g : NativeFrame) (a b : StringMove),
      root.frame.turn.val=s%4 ∧ a ∈ P.moves f.turn ∧ b ∈ Q.moves g.turn ∧
      m=(f.place a.1,a.2) ∧ m'=(g.place b.1,b.2) ∧
      (OrderedPair code.tiles.length root bay s P f Q g ∨
        OrderedPair code.tiles.length root bay s Q g P f) := by
  obtain ⟨s,hs,hA⟩ := out_at hanchor hcanon bay fork
  unfold armMoves at hm hm'
  obtain ⟨pf,hpf,hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨qg,hqg,hm'⟩ := List.mem_flatMap.mp hm'
  obtain ⟨a,ha,hea⟩ := List.mem_map.mp hm
  obtain ⟨b,hb,heb⟩ := List.mem_map.mp hm'
  have hc := armFrom_pair_ordered (canonical_cb hcanon) (armFuel root.content.n bay)
    hA hpf hqg
  exact ⟨s,pf.1,qg.1,pf.2,qg.2,a,b,hs,ha,hb,hea.symm,heb.symm,hc⟩

end
#check @passes_flatten
#print axioms passes_flatten
#check @armFrom_pair_ordered
#print axioms armFrom_pair_ordered
#check @arm_moves_pair_ordered
#print axioms arm_moves_pair_ordered
end Tile.Construction.Arm.Trajectory
