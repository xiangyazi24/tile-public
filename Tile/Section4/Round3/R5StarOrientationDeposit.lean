/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5StarOrientationProjection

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

namespace Tile.Section4.Round3.R5StarOrientationDeposit

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock
open Tile.Section4.U4
open DelayStructuralControl DelayDepositRepairStock DelayDepositRepairInternal
open DelayDepositRepairContacts DelayDepositRepairFibres
open DelayDepositFBoundary DelayDepositP5Boundary
open R5StarOrientationProjection

attribute [local irreducible] Inventory.stock Family.stock starInventory E N
  P5SeamRepair.r5InventorySeam R5StarConstruction.simulator

def input (a : Params) (turn : Fin 4) (i : Fin (newPoints a).length) : Direction 3 :=
  (FrameAction.standard String).rotDir turn (newInputFace a i)

theorem input_face (a : Params) (turn : Fin 4) (i : Fin (newPoints a).length) :
    newTile a turn i (input a turn i) =
      some (FamilyF0DelayTagged.render
        ((FrameAction.standard String).rotLabel turn (newInput a i))) := by
  rw [newTile,renderTile_face]
  simp only [input,Equiv.symm_apply_apply,newTaggedTile,serialPort_input,Option.map_some]

theorem nonblank (a : Params) (turn : Fin 4) (i : Fin (newPoints a).length) :
    R5StarOutgoingSource.PaperStatic.nonblank (newTile a turn i) = true :=
  nonblank_of_face _ (input a turn i) _ (input_face a turn i)

/-- An installed N generator, with membership in the exact fixed carrier. -/
noncomputable def paperTile (a : Params) (turn : Fin 4) (i : Fin (newPoints a).length) :
    R5StarOutgoingSource.PaperStatic.Tile :=
  ⟨newTile a turn i,(mem_nonblankStock_iff _).mpr
    ⟨DelayDepositRepairStock.new_mem_star a turn i,nonblank a turn i⟩⟩

/-- No inserted fresh function occurs in the unchanged native seed. -/
theorem seed_absent (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (position : Position 3)
    (a : Params) (turn : Fin 4) (i : Fin (newPoints a).length) :
    (R5StarConstruction.simulator code hcode hseed 0 []).seed position ≠
      some (newTile a turn i) := by
  intro hvalue
  rw [R5StarConstruction.simulator_seed_eq_native] at hvalue
  have hold : newTile a turn i ∈
      (R5TakeLastNative.ND code hcode hseed 0 []).simulator.tileSet :=
    (R5TakeLastNative.ND code hcode hseed 0 []).simulator.seedState.property.1
      position (newTile a turn i) hvalue
  change newTile a turn i ∈ P5SeamRepair.r5InventorySeam.stock at hold
  exact Finset.disjoint_left.mp N_disjoint_U5
    ((mem_N_iff _).mpr ⟨a,turn,i,rfl⟩) hold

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
      (DelayStructuralRouteContinuation.tailForkTile a.1 a.2.1 (key a))
  | .travel ph _ _ _ _ => DelayDepositTravelBoundary.renderedLU ((1 : Fin 4)+turn)
      a.1 (uniformLaunch a.2.1 ph)

def Exit.input {a : Params} {turn : Fin 4} {i : Fin (newPoints a).length} :
    Exit a turn i → Direction 3
  | .internal h => Tile.Section4.Round3.R5StarOrientationDeposit.input
      a turn ⟨i.val+1,h⟩
  | .tail _ _ _ _ _ => (FrameAction.standard String).rotDir turn xp
  | .travel _ _ _ _ _ => zm

/-- Normalize the parameter-key wrapper before rewriting the installed fibre
theorem. The underlying state and actual whole U* fibre are unchanged. -/
theorem tail_fibre (a : Params) (turn : Fin 4)
    (hc : DelayStructuralWest.continuing (key a) = true) :
    starInventory.fibre ((FrameAction.standard String).rotDir turn xp)
      (some (framedQuery (.tail a.1 a.2.1 (key a)) turn)) =
      {dlyRenderedTile turn
        (DelayStructuralRouteContinuation.tailForkTile a.1 a.2.1 (key a))} := by
  simpa only [key] using
    continuing_tail_fibre turn a.1 a.2.1 a.2.2.val hc

theorem Exit.mem_star {a : Params} {turn : Fin 4} {i : Fin (newPoints a).length}
    (child : Exit a turn i) : child.tile ∈ starInventory.stock := by
  cases child with
  | internal h => exact DelayDepositRepairStock.new_mem_star a turn ⟨i.val+1,h⟩
  | tail ph bit first hk _ => exact (continuing_contact a turn ph bit first hk).2.1
  | travel ph bit first hk _ => exact (final_contact a turn ph bit first hk).2.1

theorem Exit.input_nonblank {a : Params} {turn : Fin 4} {i : Fin (newPoints a).length}
    (child : Exit a turn i) : ∃ label : String, child.tile child.input = some label := by
  cases child with
  | internal h => exact ⟨_,input_face a turn ⟨i.val+1,h⟩⟩
  | tail ph bit first hk _ =>
    have hc : DelayStructuralWest.continuing (key a) = true := by
      simp only [hk,DelayStructuralWest.continuing]
    have hm : dlyRenderedTile turn
        (DelayStructuralRouteContinuation.tailForkTile a.1 a.2.1 (key a)) ∈
        starInventory.fibre ((FrameAction.standard String).rotDir turn xp)
          (some (framedQuery (.tail a.1 a.2.1 (key a)) turn)) := by
      rw [tail_fibre a turn hc]
      exact Finset.mem_singleton_self _
    exact ⟨_,(Inventory.mem_fibre.mp hm).2⟩
  | travel ph bit first hk _ =>
    have hm : DelayDepositTravelBoundary.renderedLU ((1 : Fin 4)+turn)
        a.1 (uniformLaunch a.2.1 ph) ∈ starInventory.fibre zm
        (some (FamilyF0DelayTagged.render
          (FamilyF0DelayTagged.gateBase a.1 (uniformLaunch a.2.1 ph),(1 : Fin 4)+turn))) := by
      rw [travel_gate_fibre]
      exact Finset.mem_singleton_self _
    exact ⟨_,(Inventory.mem_fibre.mp hm).2⟩

/-- Every positive neighbour in the whole U* is either on the designated
input, or is an actual structural successor with the back-pointing input. -/
theorem positive_contact (a : Params) (turn : Fin 4) (i : Fin (newPoints a).length)
    (tile : PhysicalTile 3 String) (e : Direction 3)
    (hstock : tile ∈ starInventory.stock)
    (hpositive : 0 < bondStrength R5Platform.glue.interactionLaw (newTile a turn i) tile e) :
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
        (((FrameAction.standard String).rotDir turn (internalOut a i hi)).opposite)
        (some (DelayDepositRepairLabels.freshRendered (fields a i.val) turn)) := by
      exact Inventory.mem_fibre.mpr ⟨hstock,by simpa only [he,hlabel] using hother⟩
    rw [star_internal_fibre a turn i hi,Finset.mem_singleton] at hm
    refine Or.inr ⟨.internal hi,hm,?_⟩
    change e.opposite = input a turn ⟨i.val+1,hi⟩
    rw [he,input,successor_input,frame_opposite]
  · obtain ⟨d,l,hfinal,hf,he,hlabel⟩ := hlast
    obtain ⟨ph,bit,first,final,hk⟩ := key_deposit a
    rw [hk] at hf
    cases final with
    | false =>
      simp only [DelayStructuralRoutePrefix.prefixFinal] at hf
      have hd : xm = d := congrArg Prod.fst (Option.some.inj hf)
      have hl : DelayStructuralCore.Label.route a.1 a.2.1
          (.deposit ph bit first false) .tailFork = l :=
        congrArg Prod.snd (Option.some.inj hf)
      subst d
      subst l
      have hc : DelayStructuralWest.continuing (key a) = true := by
        simp only [hk,DelayStructuralWest.continuing]
      have hdir : e.opposite = (FrameAction.standard String).rotDir turn xp := by
        calc
          e.opposite = ((FrameAction.standard String).rotDir turn xm).opposite :=
            congrArg Direction.opposite he
          _ = (FrameAction.standard String).rotDir turn xm.opposite :=
            (frame_opposite turn xm).symm
          _ = (FrameAction.standard String).rotDir turn xp := rfl
      have hlabel' : label = framedQuery (.tail a.1 a.2.1 (key a)) turn := by
        simpa only [DelayDepositBoundaryEncoding.boundary_tail,hk,
          framedQuery,querySpell] using hlabel
      have hm : tile ∈ starInventory.fibre ((FrameAction.standard String).rotDir turn xp)
          (some (framedQuery (.tail a.1 a.2.1 (key a)) turn)) := by
        exact Inventory.mem_fibre.mpr ⟨hstock,by simpa only [hdir,hlabel'] using hother⟩
      rw [tail_fibre a turn hc,Finset.mem_singleton] at hm
      exact Or.inr ⟨.tail ph bit first hk hfinal,hm,hdir⟩
    | true =>
      simp only [DelayStructuralRoutePrefix.prefixFinal] at hf
      have hd : zp = d := congrArg Prod.fst (Option.some.inj hf)
      have hl : DelayStructuralCore.Label.gate a.1 (uniformLaunch a.2.1 ph) = l :=
        congrArg Prod.snd (Option.some.inj hf)
      subst d
      subst l
      have hdir : e.opposite = zm := by
        calc
          e.opposite = ((FrameAction.standard String).rotDir turn zp).opposite :=
            congrArg Direction.opposite he
          _ = zp.opposite := congrArg Direction.opposite (frame_zp turn)
          _ = zm := rfl
      have hlabel' : label = FamilyF0DelayTagged.render
          (FamilyF0DelayTagged.gateBase a.1 (uniformLaunch a.2.1 ph),(1 : Fin 4)+turn) := by
        simpa only [DelayDepositRepairLabels.boundary_gate] using hlabel
      have hm : tile ∈ starInventory.fibre zm (some (FamilyF0DelayTagged.render
          (FamilyF0DelayTagged.gateBase a.1 (uniformLaunch a.2.1 ph),(1 : Fin 4)+turn))) := by
        exact Inventory.mem_fibre.mpr ⟨hstock,by simpa only [hdir,hlabel'] using hother⟩
      rw [travel_gate_fibre,Finset.mem_singleton] at hm
      exact Or.inr ⟨.travel ph bit first hk hfinal,hm,hdir⟩

end Tile.Section4.Round3.R5StarOrientationDeposit

#check Tile.Section4.Round3.R5StarOrientationDeposit.positive_contact
#check Tile.Section4.Round3.R5StarOrientationDeposit.seed_absent
#print axioms Tile.Section4.Round3.R5StarOrientationDeposit.positive_contact
#print axioms Tile.Section4.Round3.R5StarOrientationDeposit.seed_absent
