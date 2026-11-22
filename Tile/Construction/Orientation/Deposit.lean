/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Orientation.Projection

@[expose] public section


/-!
# Complete local all-stock contact split for the inserted N generator

CHECK-01 elaboration repairs; awaiting controller reCHECK.
Uses the existing structural fresh-wire and boundary fibre theorems. The
external tail/TRAVEL children retain their exact physical functions, frame,
parity and predecessor directions; they must still be inserted into the final
joined source carrier. This module alone is not ExistsCertificate.
-/
set_option autoImplicit false

namespace Tile.Construction.Orientation.Deposit

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock
open Tile.Construction.Passes.Delay.DepositRepairInternal
open Tile.Construction.Passes.Delay.DepositRepairContacts
open Tile.Construction.Passes.Delay.DepositRepairFibres
open Tile.Construction.Passes.Delay.DepositFBoundary
open Tile.Construction.Passes.Delay.DepositProbeTailBoundary
open Tile.Construction.Orientation.Projection

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock starInventory E N
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Platform.Construction.simulator

def input (a : Params) (turn : Fin 4) (i : Fin (newPoints a).length) : Direction 3 :=
  (Tile.Construction.Family.FrameAction.standard String).rotDir turn (newInputFace a i)

theorem input_face (a : Params) (turn : Fin 4) (i : Fin (newPoints a).length) :
    newTile a turn i (input a turn i) =
      some (Tile.Construction.Family.F0DelayTagged.render
        ((Tile.Construction.Family.FrameAction.standard String).rotLabel turn (newInput a i))) := by
  rw [newTile,renderTile_face]
  simp only [input,Equiv.symm_apply_apply,newTaggedTile,serialPort_input,Option.map_some]

theorem nonblank (a : Params) (turn : Fin 4) (i : Fin (newPoints a).length) :
    Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.nonblank (newTile a turn i) = true :=
  nonblank_of_face _ (input a turn i) _ (input_face a turn i)

/-- An installed N generator, with membership in the exact fixed carrier. -/
noncomputable def paperTile (a : Params) (turn : Fin 4) (i : Fin (newPoints a).length) :
    Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile :=
  ⟨newTile a turn i,(mem_nonblankStock_iff _).mpr
    ⟨Tile.Construction.Passes.Delay.DepositRepairStock.new_mem_star a turn i,nonblank a turn i⟩⟩

/-- Source-specified children; no child is chosen from an arbitrary stock
witness. Each boundary constructor retains the actual deposit-key equation. -/
inductive Exit (a : Params) (turn : Fin 4) (i : Fin (newPoints a).length) where
  | internal (next : i.val + 1 < (newPoints a).length)
  | tail (ph : Nat) (bit first : Bool)
      (key_eq : key a = .deposit ph bit first false)
      (last : ¬ i.val + 1 < (newPoints a).length)
  | travel (ph : Nat) (bit first : Bool)
      (key_eq : key a = .deposit ph bit first true)
      (last : ¬ i.val + 1 < (newPoints a).length)

def Exit.tile {a : Params} {turn : Fin 4} {i : Fin (newPoints a).length} :
    Exit a turn i → PhysicalTile 3 String
  | .internal h => newTile a turn ⟨i.val+1,h⟩
  | .tail _ _ _ _ _ => dlyRenderedTile turn
      (Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile a.1 a.2.1 (key a))
  | .travel ph _ _ _ _ => Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU
                              ((1 : Fin 4)+turn)
      a.1 (uniformLaunch a.2.1 ph)

def Exit.input {a : Params} {turn : Fin 4} {i : Fin (newPoints a).length} :
    Exit a turn i → Direction 3
  | .internal h => Tile.Construction.Orientation.Deposit.input
      a turn ⟨i.val+1,h⟩
  | .tail _ _ _ _ _ => (Tile.Construction.Family.FrameAction.standard String).rotDir turn xp
  | .travel _ _ _ _ _ => zm

/-- Normalize the parameter-key wrapper before rewriting the installed fibre
theorem. The underlying state and actual whole U* fibre are unchanged. -/
theorem tail_fibre (a : Params) (turn : Fin 4)
    (hc : Tile.Construction.Passes.Delay.West.continuing (key a) = true) :
    starInventory.fibre ((Tile.Construction.Family.FrameAction.standard String).rotDir turn xp)
      (some (framedQuery (.tail a.1 a.2.1 (key a)) turn)) =
      {dlyRenderedTile turn
        (Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile a.1 a.2.1
            (key a))} := by
  simpa only [key] using
    continuing_tail_fibre turn a.1 a.2.1 a.2.2.val hc

/-- Every positive neighbour in the whole U* is either on the designated
input, or is an actual structural successor with the back-pointing input. -/
theorem positive_contact (a : Params) (turn : Fin 4) (i : Fin (newPoints a).length)
    (tile : PhysicalTile 3 String) (e : Direction 3)
    (hstock : tile ∈ starInventory.stock)
    (hpositive : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (newTile a turn i) tile e) :
    (e = input a turn i ∧ ∃ label : String,
      newTile a turn i (input a turn i) = some label ∧
      tile (input a turn i).opposite = some label) ∨
    ∃ child : Exit a turn i, tile = child.tile ∧ e.opposite = child.input := by
  obtain ⟨label,hsource,hother⟩ := positive_faces _ _ _ hpositive
  rcases newTile_face_source a turn i e label hsource with hzero | hprev | hnext | hlast
  · exact Or.inl ⟨hzero.2.1,label,by simpa only [input,← hzero.2.1] using hsource,
      by simpa only [input,← hzero.2.1] using hother⟩
  · exact Or.inl ⟨hprev.2.1,label,by simpa only [input,← hprev.2.1] using hsource,
      by simpa only [input,← hprev.2.1] using hother⟩
  · obtain ⟨hi,he,hlabel⟩ := hnext
    have hm : tile ∈ starInventory.fibre
        (((Tile.Construction.Family.FrameAction.standard String).rotDir turn
            (internalOut a i hi)).opposite)
        (some (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a i.val)
            turn)) := by
      exact Tile.Construction.Family.Inventory.mem_fibre.mpr
          ⟨hstock,by simpa only [he,hlabel] using hother⟩
    rw [star_internal_fibre a turn i hi,Finset.mem_singleton] at hm
    refine Or.inr ⟨.internal hi,hm,?_⟩
    change e.opposite = input a turn ⟨i.val+1,hi⟩
    rw [he,input,successor_input,frame_opposite]
  · obtain ⟨d,l,hfinal,hf,he,hlabel⟩ := hlast
    obtain ⟨ph,bit,first,final,hk⟩ := key_deposit a
    rw [hk] at hf
    cases final with
    | false =>
      simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hf
      have hd : xm = d := congrArg Prod.fst (Option.some.inj hf)
      have hl : Tile.Construction.Passes.Delay.Core.Label.route a.1 a.2.1
          (.deposit ph bit first false) .tailFork = l :=
        congrArg Prod.snd (Option.some.inj hf)
      subst d
      subst l
      have hc : Tile.Construction.Passes.Delay.West.continuing (key a) = true := by
        simp only [hk,Tile.Construction.Passes.Delay.West.continuing]
      have hdir : e.opposite = (Tile.Construction.Family.FrameAction.standard String).rotDir turn
          xp := by
        calc
          e.opposite = ((Tile.Construction.Family.FrameAction.standard String).rotDir turn
              xm).opposite :=
            congrArg Direction.opposite he
          _ = (Tile.Construction.Family.FrameAction.standard String).rotDir turn xm.opposite :=
            (frame_opposite turn xm).symm
          _ = (Tile.Construction.Family.FrameAction.standard String).rotDir turn xp := rfl
      have hlabel' : label = framedQuery (.tail a.1 a.2.1 (key a)) turn := by
        simpa only [Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_tail,hk,
          framedQuery,querySpell] using hlabel
      have hm : tile ∈ starInventory.fibre ((Tile.Construction.Family.FrameAction.standard
          String).rotDir turn xp)
          (some (framedQuery (.tail a.1 a.2.1 (key a)) turn)) := by
        exact Tile.Construction.Family.Inventory.mem_fibre.mpr
            ⟨hstock,by simpa only [hdir,hlabel'] using hother⟩
      rw [tail_fibre a turn hc,Finset.mem_singleton] at hm
      exact Or.inr ⟨.tail ph bit first hk hfinal,hm,hdir⟩
    | true =>
      simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hf
      have hd : zp = d := congrArg Prod.fst (Option.some.inj hf)
      have hl : Tile.Construction.Passes.Delay.Core.Label.gate a.1 (uniformLaunch a.2.1 ph) = l :=
        congrArg Prod.snd (Option.some.inj hf)
      subst d
      subst l
      have hdir : e.opposite = zm := by
        calc
          e.opposite = ((Tile.Construction.Family.FrameAction.standard String).rotDir turn
              zp).opposite :=
            congrArg Direction.opposite he
          _ = zp.opposite := congrArg Direction.opposite (frame_zp turn)
          _ = zm := rfl
      have hlabel' : label = Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Family.F0DelayTagged.gateBase a.1 (uniformLaunch a.2.1 ph),
              (1 : Fin 4)+turn) := by
        simpa only [Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate] using hlabel
      have hm : tile ∈ starInventory.fibre zm (some (Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Family.F0DelayTagged.gateBase a.1 (uniformLaunch a.2.1 ph),
              (1 : Fin 4)+turn))) := by
        exact Tile.Construction.Family.Inventory.mem_fibre.mpr
            ⟨hstock,by simpa only [hdir,hlabel'] using hother⟩
      rw [travel_gate_fibre,Finset.mem_singleton] at hm
      exact Or.inr ⟨.travel ph bit first hk hfinal,hm,hdir⟩

end Tile.Construction.Orientation.Deposit

#check Tile.Construction.Orientation.Deposit.positive_contact
#print axioms Tile.Construction.Orientation.Deposit.positive_contact
