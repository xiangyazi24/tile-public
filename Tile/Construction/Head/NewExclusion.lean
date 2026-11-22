/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Orientation.Heads
public import Tile.Construction.Passes.Delay.DepositPrefixForeign
public import Tile.Construction.Passes.Delay.DepositRepairFibres

@[expose] public section


/-!
# New DELAY deposit tiles cannot receive either ordinary HEAD output

The complete new-source face classification is
used: entry reset, fresh interior and the real final tail/gate handoff.
-/
set_option autoImplicit false

namespace Tile.Construction.Head.NewExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic Tile.Construction.Orientation.Heads
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock
open Tile.Construction.Passes.Delay.DepositRepairInternal
open Tile.Construction.Passes.Delay.DepositPrefixForeign

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem head_ne_query (parity : Bool) (turn : Fin 4)
    (μ : Mode) (p : Parity) (g : String) (hg : ForeignQuery μ p g) (j : Fin 4) :
    Tile.Construction.Frames.Frozen.label turn (outputLabel parity) ≠
      Tile.Construction.Family.F0DelayTagged.render (g,j) :=
  ((q6_label_head (.north (.ln parity .head 0))).frame turn).ne_query
    (foreign_query_rendered μ p g hg j)

theorem head_ne_final (parity : Bool) (turn : Fin 4) (a : Params) (j : Fin 4)
    (d : Direction 3) (l : Tile.Construction.Passes.Delay.Core.Label)
    (hf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,l)) :
    Tile.Construction.Frames.Frozen.label turn (outputLabel parity) ≠
      Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j := by
  obtain ⟨ph,bit,first,final,hk⟩ := key_deposit a
  rw [hk] at hf
  cases final with
  | false =>
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hf
    have hl := congrArg Prod.snd (Option.some.inj hf)
    dsimp only [Prod.snd] at hl
    rw [← hl, Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_tail]
    apply head_ne_query parity turn a.1 a.2.1
    exact Or.inr (Or.inr (Or.inl
      ⟨.deposit ph bit first false, by rfl, rfl⟩))
  | true =>
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hf
    have hl := congrArg Prod.snd (Option.some.inj hf)
    dsimp only [Prod.snd] at hl
    rw [← hl, Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate]
    apply head_ne_query parity turn a.1 (uniformLaunch a.2.1 ph)
    exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- All actual N roles and all faces are excluded; neither output parity
is assumed absent merely from an informal family name. -/
theorem new_no_head (parity : Bool) (turn : Fin 4) (a : Params) (j : Fin 4)
    (i : Fin (newPoints a).length) (e : Direction 3) :
    newTile a j i e ≠ some (Tile.Construction.Frames.Frozen.label turn (outputLabel parity)) := by
  intro hface
  rcases newTile_boundary_or_fresh a j i e _ hface with
    ⟨_, _, hspell⟩ | ⟨n, hfresh⟩ | ⟨d, l, hf, _, hspell⟩
  · rw [Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_reset] at hspell
    exact head_ne_query parity turn a.1 a.2.1 _
      (Or.inl ⟨key a, Tile.Construction.Passes.Delay.DepositRepairFibres.key_live a, rfl⟩) j hspell
  · have hold : ordinaryHead parity turn ∈
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock := by
      rw [Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock]
      exact Finset.mem_union_right _ (member_U5 parity turn)
    exact Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered_ne_old_face (fields a n)
        j
      (ordinaryHead parity turn) hold (output turn)
      (Tile.Construction.Frames.Frozen.label turn (outputLabel parity)) (output_face parity turn)
      hfresh.symm
  · exact head_ne_final parity turn a j d l hf hspell

theorem N_no_head (parity : Bool) (turn : Fin 4) (x : PhysicalTile 3 String)
    (hx : x ∈ N) (e : Direction 3) :
    x e ≠ some (Tile.Construction.Frames.Frozen.label turn (outputLabel parity)) := by
  obtain ⟨a,j,i,rfl⟩ := (mem_N_iff x).mp hx
  exact new_no_head parity turn a j i e

end Tile.Construction.Head.NewExclusion
