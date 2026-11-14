/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5StarOrientationHeads
public import Tile.Section4.U4.DelayDepositQ6Foreign
public import Tile.Section4.U4.DelayDepositRepairFibres

@[expose] public section


/-!
# New DELAY deposit tiles cannot receive either ordinary HEAD output

The complete new-source face classification is
used: entry reset, fresh interior and the real final tail/gate handoff.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarHeadNewExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock
open Tile.Section4.U4
open R5StarOutgoingSource.PaperStatic R5StarOrientationHeads
open DelayStructuralControl DelayDepositRepairStock
open DelayDepositRepairInternal DelayDepositQ6Foreign

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E
  DelayDepositRepairStock.N DelayDepositRepairLabels.oldStock
  DelayDepositRepairLabels.oldStrings DelayDepositRepairLabels.oldLengths
  DelayDepositRepairLabels.M

theorem head_ne_query (parity : Bool) (turn : Fin 4)
    (μ : Mode) (p : Parity) (g : String) (hg : ForeignQuery μ p g) (j : Fin 4) :
    FrozenFrames.label turn (outputLabel parity) ≠
      FamilyF0DelayTagged.render (g,j) :=
  ((q6_label_head (.north (.ln parity .head 0))).frame turn).ne_query
    (foreign_query_rendered μ p g hg j)

theorem head_ne_final (parity : Bool) (turn : Fin 4) (a : Params) (j : Fin 4)
    (d : Direction 3) (l : DelayStructuralCore.Label)
    (hf : DelayStructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) = some (d,l)) :
    FrozenFrames.label turn (outputLabel parity) ≠
      DelayDepositRepairLabels.boundaryRendered l j := by
  obtain ⟨ph,bit,first,final,hk⟩ := key_deposit a
  rw [hk] at hf
  cases final with
  | false =>
    simp only [DelayStructuralRoutePrefix.prefixFinal] at hf
    have hl := congrArg Prod.snd (Option.some.inj hf)
    dsimp only [Prod.snd] at hl
    rw [← hl, DelayDepositBoundaryEncoding.boundary_tail]
    apply head_ne_query parity turn a.1 a.2.1
    exact Or.inr (Or.inr (Or.inl
      ⟨.deposit ph bit first false, by rfl, rfl⟩))
  | true =>
    simp only [DelayStructuralRoutePrefix.prefixFinal] at hf
    have hl := congrArg Prod.snd (Option.some.inj hf)
    dsimp only [Prod.snd] at hl
    rw [← hl, DelayDepositRepairLabels.boundary_gate]
    apply head_ne_query parity turn a.1 (uniformLaunch a.2.1 ph)
    exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- All actual N roles and all faces are excluded; neither output parity
is assumed absent merely from an informal family name. -/
theorem new_no_head (parity : Bool) (turn : Fin 4) (a : Params) (j : Fin 4)
    (i : Fin (newPoints a).length) (e : Direction 3) :
    newTile a j i e ≠ some (FrozenFrames.label turn (outputLabel parity)) := by
  intro hface
  rcases newTile_boundary_or_fresh a j i e _ hface with
    ⟨_, _, hspell⟩ | ⟨n, hfresh⟩ | ⟨d, l, hf, _, hspell⟩
  · rw [DelayDepositBoundaryEncoding.boundary_reset] at hspell
    exact head_ne_query parity turn a.1 a.2.1 _
      (Or.inl ⟨key a, DelayDepositRepairFibres.key_live a, rfl⟩) j hspell
  · have hold : ordinaryHead parity turn ∈ DelayDepositRepairLabels.oldStock := by
      rw [DelayDepositRepairLabels.oldStock]
      exact Finset.mem_union_right _ (member_U5 parity turn)
    exact DelayDepositRepairLabels.freshRendered_ne_old_face (fields a n) j
      (ordinaryHead parity turn) hold (output turn)
      (FrozenFrames.label turn (outputLabel parity)) (output_face parity turn)
      hfresh.symm
  · exact head_ne_final parity turn a j d l hf hspell

theorem N_no_head (parity : Bool) (turn : Fin 4) (x : PhysicalTile 3 String)
    (hx : x ∈ N) (e : Direction 3) :
    x e ≠ some (FrozenFrames.label turn (outputLabel parity)) := by
  obtain ⟨a,j,i,rfl⟩ := (mem_N_iff x).mp hx
  exact new_no_head parity turn a j i e

end Tile.Section4.Round3.R5StarHeadNewExclusion
