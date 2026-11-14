/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralResetSpelling
public import Tile.Section4.U4.DelayStructuralExitReceivers

@[expose] public section


/-! Upper reset support from physical source constructors. Only station forks
and the incoming port of a keyed prefix carry reset-start labels; both use the
same valid-state token image. -/
set_option autoImplicit false
namespace Tile.Section4.U4.DelayStructuralResetLabels
open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open DelayStructuralControl DelayStructuralCore DelayStructuralNorthSpelling
open DelayStructuralResetSpelling DelayStructuralStation DelayStructuralReader
open DelayStructuralReturn DelayStructuralGuide DelayStructuralRouteRoles
open DelayStructuralRoutePrefix DelayStructuralRouteContinuation DelayStructuralRouteGeometry
open DelayStructuralExitReceivers DelayStructuralSerialReceivers

private theorem lo_tail_no_reset (μ ν : Mode) (p q : Parity) (s : DState) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ (if p == .odd then oddLoTail μ p s b else evenLoTail μ p s b))
    (d : Direction 3) (token : ResetToken) : x.2 d ≠ some (.resetStart ν q token) := by
  split_ifs at hx
  · simp only [oddLoTail,List.mem_singleton] at hx
    subst x
    simp only [DelayStructuralStore.tile2]
    split_ifs <;> simp
  · simp only [evenLoTail,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp only [DelayStructuralStore.tile2] <;> split_ifs <;> simp

/-- Every station reset-start face comes from its fork's successor state. -/
theorem station_reset_support (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock)
    (d : Direction 3) (ν : Mode) (q : Parity) (token : ResetToken)
    (hf : t d = some (.resetStart ν q token)) : ∃ s : DState, token = resetToken s := by
  obtain ⟨μ,p,s,b,z,hz⟩ := (mem_stationFamily_stock_iff t).mp ht
  simp only [stationPiece,nativeStationPiece,List.mem_append,List.mem_singleton] at hz
  rcases hz with (((hr | hs) | ht) | hg) | hfork
  · obtain ⟨r,_,heq⟩ := List.mem_map.mp hr
    have he := (congrFun (congrArg Prod.snd heq) d).trans hf
    cases r <;> simp only [readerTile] at he <;> split_ifs at he <;> simp_all
  · exact False.elim (noExitWire_nativeStorePiece μ p s b (z,t) hs d
      (.resetStart ν q token) rfl hf)
  · simp only [nativeReturnPiece,List.mem_append] at ht
    rcases ht with hpath | htail
    · exact False.elim (noExitWire_nativeReturnPath μ p s b (z,t) hpath d
        (.resetStart ν q token) rfl hf)
    · obtain ⟨⟨z',u⟩,hu,heq⟩ := List.mem_map.mp htail
      have he := (congrFun (congrArg Prod.snd heq) d).trans hf
      simp only [changedLoTile] at he
      split_ifs at he <;> try simp at he
      exact False.elim (lo_tail_no_reset μ ν p q s b (z',u) hu d token he)
  · obtain ⟨i,_,heq⟩ := List.mem_map.mp hg
    have he := (congrFun (congrArg Prod.snd heq) d).trans hf
    simp only [guideTile] at he
    split_ifs at he <;> simp_all
  · have he := (congrFun (congrArg Prod.snd hfork) d).symm.trans hf
    simp only [forkTile] at he
    split_ifs at he <;> simp_all
    exact ⟨(delta s b).2.val,(delta s b).2.property,he.2.2.symm⟩

private theorem serial_property (P : Label → Prop)
    (xs : List DelayStructuralRoutePrefix.Pt) (producer : DelayStructuralRoutePrefix.Pt)
    (incoming : Label) (edge : Nat → Label) (finalPort : Option (Direction 3 × Label))
    (hi : P incoming) (he : ∀ n, P (edge n))
    (hf : ∀ d g, finalPort = some (d,g) → P g)
    (i : Fin xs.length) (e : Direction 3) (g : Label)
    (hg : serialTile xs producer incoming edge finalPort i e = some g) : P g := by
  by_contra hn
  exact serialTile_ne_label xs producer incoming edge finalPort i g
    (fun h => hn (h ▸ hi)) (fun n h => hn (h ▸ he n))
    (fun d l h hl => hn (hl ▸ hf d l h)) e hg

private def ResetAllowed (k : DKey) : Label → Prop
  | .resetStart _ _ token => token = .live k
  | _ => True

/-- A reset-start face in any route role uses its incoming live key token. -/
theorem role_reset_support (μ : Mode) (p : Parity) (k : DKey) (r : Role k)
    (d : Direction 3) (ν : Mode) (q : Parity) (token : ResetToken)
    (hf : roleTile μ p k r d = some (.resetStart ν q token)) : token = .live k := by
  change ResetAllowed k (.resetStart ν q token)
  cases r with
  | «prefix» i =>
      simp only [roleTile,prefixTile] at hf
      apply serial_property (ResetAllowed k) _ _ _ _ _ ?_ ?_ ?_ i d _ hf
      · rfl
      · intro n; cases k <;> trivial
      · intro d g h
        cases k with
        | idle phase => simp [prefixFinal] at h; rcases h with ⟨rfl,rfl⟩; trivial
        | deposit phase bit first final =>
            cases final <;> simp [prefixFinal] at h <;> rcases h with ⟨rfl,rfl⟩ <;> trivial
        | dormant => simp [prefixFinal] at h
  | tailFork hc =>
      simp only [roleTile,tailForkTile] at hf
      split_ifs at hf <;> simp_all
  | lowerFirst hc i =>
      simp only [roleTile,lowerTile] at hf
      apply serial_property (ResetAllowed k) _ _ _ _ _ ?_ ?_ ?_ i d _ hf
      · trivial
      · intro n; trivial
      · intro e g h; cases h; trivial
  | lowerMiddle hc i =>
      simp only [roleTile,lowerTile] at hf
      apply serial_property (ResetAllowed k) _ _ _ _ _ ?_ ?_ ?_ i d _ hf
      · trivial
      · intro n; trivial
      · intro e g h; cases h; trivial
  | west hc i =>
      simp only [roleTile,DelayStructuralRouteContinuation.westTile] at hf
      cases h : DelayStructuralWest.westTile μ p k i d <;> simp [h] at hf
  | middleFork hc =>
      simp only [roleTile,middleForkTile] at hf
      split_ifs at hf <;> simp_all
  | head hc i =>
      simp only [roleTile,headTile] at hf
      apply serial_property (ResetAllowed k) _ _ _ _ _ ?_ ?_ ?_ i d _ hf
      · trivial
      · intro n; trivial
      · intro e g h; cases h
        cases k <;> simp [nextLaunch,ResetAllowed]

/-- The complete operational typed stock has only actual valid-state reset tokens. -/
theorem source_reset_support (t : PhysicalTile 3 Label)
    (ht : t ∈ DelayStructuralInventory.delayFamily.stock) (d : Direction 3)
    (μ : Mode) (p : Parity) (token : ResetToken) (hf : t d = some (.resetStart μ p token)) :
    ∃ s : DState, token = resetToken s := by
  rcases (DelayStructuralInventory.mem_delayFamily_stock_iff t).mp ht with hs | hr
  · exact station_reset_support t hs d μ p token hf
  · obtain ⟨⟨⟨ν,q,s⟩,r⟩,heq⟩ := Family.mem_stock.mp hr
    change roleTile ν q (keyOf s.val) r = t at heq
    rw [← heq] at hf
    have hk := role_reset_support ν q (keyOf s.val) r d μ p token hf
    refine ⟨s.val,?_⟩
    rw [hk]
    have hl := s.property
    cases he : keyOf s.val <;> simp_all [resetToken,DKey.live]

end Tile.Section4.U4.DelayStructuralResetLabels

#print axioms Tile.Section4.U4.DelayStructuralResetLabels.source_reset_support
