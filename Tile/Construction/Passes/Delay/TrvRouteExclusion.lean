/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.TrvStationExclusion

@[expose] public section


/-! Private TRV route ports cannot match DELAY's mode-suffixed queries.
The terminal receiver override is classified separately and retained. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.TrvRouteExclusion
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.Spelling
open Tile.Construction.Passes.Delay.FrameExclusion Tile.Construction.Passes.Delay.OriginBoundary
open Tile.Construction.Passes.Delay.OriginBoundary

/-- The mode separator is part of every internal DELAY query. -/
theorem query_mode_tail {e : Direction 3} {g : Label} (hq : InternalReceiverQuery e g) :
    (spell g).toList.reverse.take 2 = ['D','~'] ∨
      (spell g).toList.reverse.take 2 = ['T','~'] := by
  cases hq with
  | north μ a =>
    cases μ <;> (dsimp only [spell,Tile.Construction.Passes.Delay.NorthSpelling.spell,
      Tile.Construction.Passes.Delay.WestSpelling.modeSpell]) <;> simp [String.toList_append,
          List.reverse_append]
  | guide μ p s a =>
    cases a <;> cases μ <;> (dsimp only
                                [spell,Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell,
      Tile.Construction.Passes.Delay.WestSpelling.modeSpell]) <;> simp [String.toList_append,
          List.reverse_append]
  | resetStart μ p k =>
    cases μ <;> (dsimp only [spell,Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell,
      Tile.Construction.Passes.Delay.WestSpelling.modeSpell]) <;> simp [String.toList_append,
          List.reverse_append]
  | west w =>
    rcases w with ⟨μ,p,k,a⟩
    cases μ <;> simp [spell,Tile.Construction.Passes.Delay.WestSpelling.spell,
      Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.toList_append,
          List.reverse_append]
  | route μ p k a =>
    cases μ <;> simp [spell,routeSpell,
      Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.toList_append,
          List.reverse_append]

/-- Semantic route keys, rather than route offsets or state rows, distinguish
all private TRV wires from the DELAY mode suffix. -/
theorem query_ne_keyed {e : Direction 3} {g : Label} (hq : InternalReceiverQuery e g)
    (k : Tile.Construction.Travel.TrvKey.Key) (base : String) :
    spell g ≠ Tile.Construction.Travel.TrvRoute.keyed k base := by
  intro h
  have ht := query_mode_tail hq
  rw [h] at ht
  cases k <;> simp [Tile.Construction.Travel.TrvRoute.keyed,Tile.Construction.Travel.TrvKey.keyName,
    String.toList_append,List.reverse_append] at ht

/-- A serial source role can expose a foreign query only through its explicit
terminal override. The hypothesis concerns its private input/edge alphabet,
not source ownership, reachability, or the desired receiver conclusion. -/
theorem serial_final_of_face (xs : List Tile.Construction.Travel.TrvRoute.Pt)
    (producer : Tile.Construction.Travel.TrvRoute.Pt) (incoming : String) (edge : Nat → String)
    (finalPort : Option (Direction 3 × String)) (i : Fin xs.length)
    (e : Direction 3) (s : String)
    (hin : s ≠ incoming) (hedge : ∀ n, s ≠ edge n)
    (hf : Tile.Construction.Travel.TrvRoute.serialTile xs producer incoming edge finalPort i e =
        some s) :
    i.val + 1 = xs.length ∧ finalPort = some (e,s) := by
  by_cases hi : e = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Travel.TrvRoute.point xs i) (Tile.Construction.Travel.TrvRoute.prior xs
          producer i)
  · have h : (if i.val = 0 then incoming else edge (i.val - 1)) = s := by
      exact Option.some.inj (by simpa only [Tile.Construction.Travel.TrvRoute.serialTile,hi,
                                  ite_true] using hf)
    by_cases hz : i.val = 0
    · exact False.elim (hin (by simpa only [hz,ite_true] using h.symm))
    · exact False.elim (hedge _ (by simpa only [hz,ite_false] using h.symm))
  · by_cases hn : i.val + 1 < xs.length
    · simp only [Tile.Construction.Travel.TrvRoute.serialTile, hi, ite_false] at hf
      rw [dif_pos hn] at hf
      by_cases ho : e = Tile.Construction.Passes.Fan.StructuralGuide.toward
          (Tile.Construction.Travel.TrvRoute.point xs i)
          (Tile.Construction.Travel.TrvRoute.point xs ⟨i.val + 1, hn⟩)
      · have h : edge i.val = s := by
          simp only at hf
          rw [if_pos ho] at hf
          exact Option.some.inj hf
        exact False.elim (hedge _ h.symm)
      · simp only at hf
        rw [if_neg ho] at hf
        cases hf
    · have hlast : i.val + 1 = xs.length := by omega
      simp only [Tile.Construction.Travel.TrvRoute.serialTile, hi, ite_false] at hf
      rw [dif_neg hn] at hf
      cases finalPort with
      | none =>
        simp only at hf
        cases hf
      | some port =>
        rcases port with ⟨d,l⟩
        by_cases hd : e = d
        · have hl : l = s := by
            simp only at hf
            rw [if_pos hd] at hf
            exact Option.some.inj hf
          subst d
          subst l
          exact ⟨hlast, rfl⟩
        · simp only at hf
          rw [if_neg hd] at hf
          cases hf

open Tile.Construction.Travel.TrvRoute

private def ClassifiedTile (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key)
    (t : PhysicalTile 3 String) : Prop :=
  ∀ e g, InternalReceiverQuery e g → t e = some (spell g) →
    e = zp ∧ spell g = nextLaunch p k

private def ClassifiedPiece (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key)
    (xs : List (Position 3 × PhysicalTile 3 String)) : Prop :=
  ∀ m ∈ xs, ClassifiedTile p k m.2

@[simp] private theorem classified_append (p k xs ys) :
    ClassifiedPiece p k (xs ++ ys) ↔
      ClassifiedPiece p k xs ∧ ClassifiedPiece p k ys := by
  simp [ClassifiedPiece, or_imp, forall_and]

private theorem serial_classified (p k xs producer incoming edge finalPort)
    (hin : ∀ e g, InternalReceiverQuery e g → spell g ≠ incoming)
    (hedge : ∀ e g, InternalReceiverQuery e g → ∀ n, spell g ≠ edge n)
    (hfinal : ∀ e g, InternalReceiverQuery e g →
      finalPort = some (e, spell g) → e = zp ∧ spell g = nextLaunch p k) :
    ClassifiedPiece p k (serialPiece xs producer incoming edge finalPort) := by
  intro m hm
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
  intro e g hq hf
  exact hfinal e g hq (serial_final_of_face xs producer incoming edge finalPort i e
    (spell g) (hin e g hq) (hedge e g hq) hf).2

private theorem tail_classified (p k x) : ClassifiedPiece p k (tailPiece p k x) := by
  apply serial_classified
  · intro e g hq
    exact query_ne_closed_port hq _
  · intro e g hq n
    exact query_ne_keyed hq k _
  · intro e g hq hf
    have h := (Prod.mk.inj (Option.some.inj hf)).2
    exact False.elim (query_ne_keyed hq k _ h.symm)

private theorem lower_classified (p k first x) :
    ClassifiedPiece p k (lowerPiece p k first x) := by
  apply serial_classified
  · intro e g hq
    exact query_ne_keyed hq k _
  · intro e g hq n
    exact query_ne_keyed hq k _
  · intro e g hq hf
    have h := (Prod.mk.inj (Option.some.inj hf)).2
    exact False.elim (query_ne_keyed hq k _ h.symm)

private theorem forks_classified (p k) :
    ClassifiedTile p k (tailForkTile p k) ∧
      ClassifiedTile p k (middleForkTile p k) := by
  constructor <;> intro e g hq hf
  · simp only [tailForkTile] at hf
    split_ifs at hf <;> first
      | cases hf
      | exact False.elim (query_ne_keyed hq k _ (Option.some.inj hf).symm)
  · simp only [middleForkTile] at hf
    split_ifs at hf <;> first
      | cases hf
      | exact False.elim (query_ne_keyed hq k _ (Option.some.inj hf).symm)

private theorem west_classified (p k x) : ClassifiedPiece p k (westPiece p k x) := by
  intro m hm
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
  intro e g hq hf
  simp only [westTile] at hf
  split_ifs at hf <;> first
    | cases hf
    | exact False.elim (query_ne_keyed hq k _ (Option.some.inj hf).symm)

private theorem head_classified (p k) : ClassifiedPiece p k (headPiece p k) := by
  apply serial_classified
  · intro e g hq
    exact query_ne_keyed hq k _
  · intro e g hq n
    exact query_ne_keyed hq k _
  · intro e g _ hf
    have h := Prod.mk.inj (Option.some.inj hf)
    exact ⟨h.1.symm, h.2.symm⟩

/-- Every DELAY query matched by an actual keyed TRV route is its upward
terminal receiver launch. Private wires and forks are excluded directly from
source spelling; no stock equality or reachability premise is carried.
`nextLaunch` retains all eleven source keys, including both DELAY handoffs and
TRV/TDM/TDN continuations. This is a necessary-case classifier, not a claim that
all terminal launches are DELAY queries. -/
theorem routePiece_query_handoff (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (n : Fin 5)
    (m : Position 3 × PhysicalTile 3 String) (hm : m ∈ routePiece p k n)
    {e : Direction 3} {g : Label} (hq : InternalReceiverQuery e g)
    (hf : m.2 e = some (spell g)) : e = zp ∧ spell g = nextLaunch p k := by
  have hall : ClassifiedPiece p k (routePiece p k n) := by
    unfold routePiece
    simp only [classified_append]
    refine ⟨⟨⟨tail_classified p k _, ?_⟩, ?_⟩, head_classified p k⟩
    · intro m hm
      simp only [List.mem_singleton] at hm
      subst m
      exact (forks_classified p k).1
    · intro m hm
      obtain ⟨i, _, hm⟩ := List.mem_flatMap.mp hm
      have hs : ∀ (last : Bool) (j : ℕ), ClassifiedPiece p k (segmentPiece p k last j) := by
        intro last j
        unfold segmentPiece
        simp only [classified_append]
        refine ⟨⟨lower_classified p k _ _, west_classified p k _⟩, ?_⟩
        intro m hm
        simp only [List.mem_singleton] at hm
        subst m
        exact (forks_classified p k).2
      exact hs _ _ m hm
  exact hall m hm e g hq hf

/-- The actual family-indexed route tile satisfies the same terminal classifier. -/
theorem routeTile_query_handoff (i : RouteIndex)
    {e : Direction 3} {g : Label} (hq : InternalReceiverQuery e g)
    (hf : routeTile i e = some (spell g)) :
    e = zp ∧ spell g = nextLaunch i.1.1 i.1.2.1 := by
  exact routePiece_query_handoff i.1.1 i.1.2.1 i.1.2.2 _
    (List.getElem_mem i.2.isLt) hq hf

#print axioms query_mode_tail
#print axioms query_ne_keyed
#print axioms serial_final_of_face
#print axioms routePiece_query_handoff
#print axioms routeTile_query_handoff
end Tile.Construction.Passes.Delay.TrvRouteExclusion
