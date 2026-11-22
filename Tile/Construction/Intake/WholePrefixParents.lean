/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Intake.DeliveryPrefixParents
import Tile.Construction.Intake.DeliveryPrefixStock
import Tile.Construction.Arm.Serial
import Tile.Construction.Passes.Fan.TrunkArmSeam
import Tile.Construction.Arm.HeadSeam

set_option autoImplicit false

namespace Tile.Construction.Intake.WholePrefixParents
open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Passes.Cbp.Adm0
open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)
open Tile.Construction.Intake.SourceSelection (SourceSelection)
open Tile.Construction.Intake.DeliveryMoves (delivery)
open Tile.Construction.Intake.DeliveryPrefixStock (pre)
open Tile.Construction.Intake.DeliveryLinks (Move Serial Linked)
open Tile.Construction.Passes.Fup.Links (Seam)

noncomputable section

/-- A serial extension receives its first parent from the actual last
entry of the preceding nonempty linked list. -/
private theorem linked_append_serial {ctx : Move → Prop} {l m : List Move}
    (hl : Linked ctx l) (hm : Serial m) (hne : l ≠ [])
    (hs : Seam l m) : Linked ctx (l ++ m) := by
  apply hl.append
  apply Tile.Construction.Intake.DeliveryLinks.linked_of_serial hm
  intro hpos
  cases he : l.getLast? with
  | none => exact False.elim (hne (List.getLast?_eq_none_iff.mp he))
  | some a =>
    refine ⟨a,Or.inr (List.mem_of_getLast? he),?_⟩
    apply hs a _ he
    cases m with
    | nil => simp at hpos
    | cons b rest => rfl

private theorem flatMap_ne_nil_of_mem {α β : Type} {xs : List α}
    (F : α → List β) {a : α} (ha : a ∈ xs) (hF : F a ≠ []) :
    xs.flatMap F ≠ [] := by
  intro he
  cases hfa : F a with
  | nil => exact hF hfa
  | cons b rest =>
    have hb : b ∈ xs.flatMap F :=
      List.mem_flatMap.mpr ⟨a,ha,by rw [hfa]; exact List.mem_cons_self⟩
    rw [he] at hb
    cases hb

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
  {cert : LineageCertificate code hcode hseed G alpha}

/-- The original FAN gate singleton survives at the end of delivery. -/
private theorem delivery_ne_nil {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : SourceSelection cert x u) (bay : Fin 3) : delivery sel bay ≠ [] := by
  intro he
  have hg : (Tile.Construction.Intake.DeliveryMoves.pieceMoves
      (.fanGate sel.root (Tile.Construction.Transport.BayWord.fanFinalState_done sel.root)
          bay)).length=1 := by
    simp only [Tile.Construction.Intake.DeliveryMoves.pieceMoves,
        Tile.Construction.Intake.DeliveryMoves.placed,
      Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.moves, List.length_map,
          List.length_singleton]
  have hlen := congrArg List.length he
  simp only [delivery,Tile.Construction.Intake.DeliveryMoves.trunkMoves,
      Tile.Construction.Intake.DeliveryMoves.fanMoves,
    List.length_append,List.length_nil] at hlen
  rw [hg] at hlen
  omega

/-- Actual productivity gives a real last TDN route, whose first emitted
move witnesses nonemptiness of the exact retained arm. -/
private theorem productive_arm_ne_nil {x : Position 2}
    {u : TileType 2 (GluePort code.Label)}
    (sel : SourceSelection cert x u) (bay : Fin 3) (fork : EntryRef)
    (hex : Nonempty (Tile.Construction.Passes.Out.OutgoingSource.OutExit
      (sel.root.bayWord bay fork) sel.root.side (!sel.root.fanParity))) :
    Tile.Construction.Arm.Passes.armMoves sel.root bay fork ≠ [] := by
  obtain ⟨s,hs,w,p,f,hlast,idx,i,hA⟩ :=
    Tile.Construction.Arm.Passes.arm_last sel.anchored sel.canonical bay fork hex
  change (Tile.Construction.Arm.Passes.arm sel.root bay fork).flatMap
    (fun x => Tile.Construction.Intake.DeliveryMoves.placed x.2 (x.1.moves x.2.turn)) ≠ []
  apply flatMap_ne_nil_of_mem _ (List.mem_of_getLast? hlast)
  exact Tile.Construction.Passes.Fup.Links.ne_nil_of_head?
    (Tile.Construction.Arm.Parents.tdnRoute_head w ⟨11,by omega⟩ p f)

/-- Every move of the retained prefix has an earlier positive parent or
an actual parent in the original certificate state. -/
theorem pre_linked_of_bond (y : Position 2) (e : Direction 2)
    {u : TileType 2 (GluePort code.Label)}
    (sel : SourceSelection cert (Position.translate e.step y) u)
    (bay : Fin 3)
    (hface : Tile.Construction.Model.ServiceInstallLayout.destination
        (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay)=y)
    (fork : EntryRef) (t : TileType 2 (GluePort code.Label))
    (ht : t∈(code.system hcode).tileSet)
    (hbond : 0<bondStrength (code.system hcode).glue.interactionLaw t u e) :
    Linked (fun a => G.1 a.1=some a.2) (pre sel bay fork) := by
  exact linked_append_serial
    (Tile.Construction.Intake.DeliveryPrefixParents.delivery_linked sel bay)
    (Tile.Construction.Arm.Serial.armMoves_serial sel.anchored sel.canonical bay fork)
    (delivery_ne_nil sel bay)
    (Tile.Construction.Passes.Fan.TrunkArmSeam.delivery_arm_seam_of_bond y e sel bay hface fork t ht
        hbond)

/-- The same exact prefix followed by the prospective HEAD has positive
parents in the original finite or omega state. No future birth is assumed. -/
theorem pre_head_linked_of_bond (y : Position 2) (e : Direction 2)
    {u : TileType 2 (GluePort code.Label)}
    (sel : SourceSelection cert (Position.translate e.step y) u)
    (bay : Fin 3)
    (hface : Tile.Construction.Model.ServiceInstallLayout.destination
        (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay)=y)
    (fork : EntryRef) (t : TileType 2 (GluePort code.Label))
    (ht : t∈(code.system hcode).tileSet)
    (hbond : 0<bondStrength (code.system hcode).glue.interactionLaw t u e) :
    Linked (fun a => G.1 a.1=some a.2)
      (pre sel bay fork ++ [Tile.Construction.Intake.DeliveryScript.headEntry code.tiles.length y
        (Tile.Construction.Model.ServiceInstallLayout.receivingSide
            (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay))]) := by
  have hex := Tile.Construction.Intake.ProductiveOut.outExit_of_bond y e sel bay hface fork t ht
      hbond
  have harm := productive_arm_ne_nil sel bay fork hex
  have hedge : Tile.Construction.Intake.ProspectiveReceiver.edge sel bay =
      Tile.Construction.Model.ServiceInstallLayout.incoming y
          (Tile.Construction.Model.ServiceInstallLayout.receivingSide
          (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay)) := by
    exact (Tile.Construction.Model.ServiceInstallLayout.incoming_destination
      (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay)).symm.trans
        (congrArg (fun z => Tile.Construction.Model.ServiceInstallLayout.incoming z
          (Tile.Construction.Model.ServiceInstallLayout.receivingSide
              (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay))) hface)
  have hseam := Tile.Construction.Arm.HeadSeam.productive_arm_head_seam sel bay fork hex y
    (Tile.Construction.Model.ServiceInstallLayout.receivingSide
        (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay)) hedge
  apply linked_append_serial (pre_linked_of_bond y e sel bay hface fork t ht hbond)
    (Tile.Construction.Intake.DeliveryLinks.serial_singleton _) ?_ ?_
  · intro he
    exact delivery_ne_nil sel bay ((List.append_eq_nil_iff.mp he).1)
  · exact Tile.Construction.Passes.Fup.Links.seam_congr hseam
      (Tile.Construction.Intake.DeliveryPrefixParents.last_append_nonempty (delivery sel bay)
        (Tile.Construction.Arm.Passes.armMoves sel.root bay fork) harm) rfl

/-- Exact `ParentAt` consumer for the retained program of DeliveryScriptLocal. -/
theorem pre_head_parentAt_of_bond (y : Position 2) (e : Direction 2)
    {u : TileType 2 (GluePort code.Label)}
    (sel : SourceSelection cert (Position.translate e.step y) u)
    (bay : Fin 3)
    (hface : Tile.Construction.Model.ServiceInstallLayout.destination
        (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay)=y)
    (fork : EntryRef) (t : TileType 2 (GluePort code.Label))
    (ht : t∈(code.system hcode).tileSet)
    (hbond : 0<bondStrength (code.system hcode).glue.interactionLaw t u e)
    (i : Fin (pre sel bay fork ++ [Tile.Construction.Intake.DeliveryScript.headEntry
        code.tiles.length y
      (Tile.Construction.Model.ServiceInstallLayout.receivingSide
          (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay))]).length) :
    Tile.Construction.Progress.FirstMissing.ParentAt (simulator code hcode hseed) G.1
      (pre sel bay fork ++ [Tile.Construction.Intake.DeliveryScript.headEntry code.tiles.length y
        (Tile.Construction.Model.ServiceInstallLayout.receivingSide
            (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay))]) i :=
  Tile.Construction.Intake.DeliveryLinks.parentAt_of_linked code hcode hseed G.1 _
    (pre_head_linked_of_bond y e sel bay hface fork t ht hbond) i

#check @pre_head_parentAt_of_bond
#print axioms pre_linked_of_bond
#print axioms pre_head_linked_of_bond
#print axioms pre_head_parentAt_of_bond

end
end Tile.Construction.Intake.WholePrefixParents
