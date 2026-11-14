/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarDeliveryPrefixParents
import Tile.Section4.Round3.R5StarDeliveryPrefixStock
import Tile.Section4.Round3.R5StarArmSerial
import Tile.Section4.Round3.R5StarTrunkArmSeam
import Tile.Section4.Round3.R5StarArmHeadSeam

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarWholePrefixParents
open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarAdm0
open R5StarOutgoingSource (EntryRef)
open R5StarSourceSelection (SourceSelection)
open R5StarDeliveryMoves (delivery)
open R5StarDeliveryPrefixStock (pre)
open R5StarDeliveryLinks (Move Serial Linked)
open R5StarFupLinks (Seam)

noncomputable section

/-- A serial extension receives its first parent from the actual last
entry of the preceding nonempty linked list. -/
private theorem linked_append_serial {ctx : Move → Prop} {l m : List Move}
    (hl : Linked ctx l) (hm : Serial m) (hne : l ≠ [])
    (hs : Seam l m) : Linked ctx (l ++ m) := by
  apply hl.append
  apply R5StarDeliveryLinks.linked_of_serial hm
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
  have hg : (R5StarDeliveryMoves.pieceMoves
      (.fanGate sel.root (R5StarBayWord.fanFinalState_done sel.root) bay)).length=1 := rfl
  have hlen := congrArg List.length he
  simp only [delivery,R5StarDeliveryMoves.trunkMoves,R5StarDeliveryMoves.fanMoves,
    List.length_append,List.length_nil] at hlen
  rw [hg] at hlen
  omega

/-- Actual productivity gives a real last TDN route, whose first emitted
move witnesses nonemptiness of the exact retained arm. -/
private theorem productive_arm_ne_nil {x : Position 2}
    {u : TileType 2 (GluePort code.Label)}
    (sel : SourceSelection cert x u) (bay : Fin 3) (fork : EntryRef)
    (hex : Nonempty (R5StarOutgoingSource.OutExit
      (sel.root.bayWord bay fork) sel.root.side (!sel.root.fanParity))) :
    R5StarArmPasses.armMoves sel.root bay fork ≠ [] := by
  obtain ⟨s,hs,w,p,f,hlast,idx,i,hA⟩ :=
    R5StarArmPasses.arm_last sel.anchored sel.canonical bay fork hex
  change (R5StarArmPasses.arm sel.root bay fork).flatMap
    (fun x => R5StarDeliveryMoves.placed x.2 (x.1.moves x.2.turn)) ≠ []
  apply flatMap_ne_nil_of_mem _ (List.mem_of_getLast? hlast)
  exact R5StarFupLinks.ne_nil_of_head?
    (R5StarArmParents.tdnRoute_head w ⟨11,by omega⟩ p f)

/-- Every move of the retained prefix has an earlier positive parent or
an actual parent in the original certificate state. -/
theorem pre_linked_of_bond (y : Position 2) (e : Direction 2)
    {u : TileType 2 (GluePort code.Label)}
    (sel : SourceSelection cert (Position.translate e.step y) u)
    (bay : Fin 3)
    (hface : R5ServiceInstallLayout.destination (R5StarProspectiveReceiver.edge sel bay)=y)
    (fork : EntryRef) (t : TileType 2 (GluePort code.Label))
    (ht : t∈(code.system hcode).tileSet)
    (hbond : 0<bondStrength (code.system hcode).glue.interactionLaw t u e) :
    Linked (fun a => G.1 a.1=some a.2) (pre sel bay fork) := by
  exact linked_append_serial
    (R5StarDeliveryPrefixParents.delivery_linked sel bay)
    (R5StarArmSerial.armMoves_serial sel.anchored sel.canonical bay fork)
    (delivery_ne_nil sel bay)
    (R5StarTrunkArmSeam.delivery_arm_seam_of_bond y e sel bay hface fork t ht hbond)

/-- The same exact prefix followed by the prospective HEAD has positive
parents in the original finite or omega state. No future birth is assumed. -/
theorem pre_head_linked_of_bond (y : Position 2) (e : Direction 2)
    {u : TileType 2 (GluePort code.Label)}
    (sel : SourceSelection cert (Position.translate e.step y) u)
    (bay : Fin 3)
    (hface : R5ServiceInstallLayout.destination (R5StarProspectiveReceiver.edge sel bay)=y)
    (fork : EntryRef) (t : TileType 2 (GluePort code.Label))
    (ht : t∈(code.system hcode).tileSet)
    (hbond : 0<bondStrength (code.system hcode).glue.interactionLaw t u e) :
    Linked (fun a => G.1 a.1=some a.2)
      (pre sel bay fork ++ [R5StarDeliveryScript.headEntry code.tiles.length y
        (R5ServiceInstallLayout.receivingSide (R5StarProspectiveReceiver.edge sel bay))]) := by
  have hex := R5StarProductiveOut.outExit_of_bond y e sel bay hface fork t ht hbond
  have harm := productive_arm_ne_nil sel bay fork hex
  have hedge : R5StarProspectiveReceiver.edge sel bay =
      R5ServiceInstallLayout.incoming y (R5ServiceInstallLayout.receivingSide (R5StarProspectiveReceiver.edge sel bay)) := by
    exact (R5ServiceInstallLayout.incoming_destination
      (R5StarProspectiveReceiver.edge sel bay)).symm.trans
        (congrArg (fun z => R5ServiceInstallLayout.incoming z
          (R5ServiceInstallLayout.receivingSide (R5StarProspectiveReceiver.edge sel bay))) hface)
  have hseam := R5StarArmHeadSeam.productive_arm_head_seam sel bay fork hex y
    (R5ServiceInstallLayout.receivingSide (R5StarProspectiveReceiver.edge sel bay)) hedge
  apply linked_append_serial (pre_linked_of_bond y e sel bay hface fork t ht hbond)
    (R5StarDeliveryLinks.serial_singleton _) ?_ ?_
  · intro he
    exact delivery_ne_nil sel bay ((List.append_eq_nil_iff.mp he).1)
  · exact R5StarFupLinks.seam_congr hseam
      (R5StarDeliveryPrefixParents.last_append_nonempty (delivery sel bay)
        (R5StarArmPasses.armMoves sel.root bay fork) harm) rfl

/-- Exact `ParentAt` consumer for the retained program of DeliveryScriptLocal. -/
theorem pre_head_parentAt_of_bond (y : Position 2) (e : Direction 2)
    {u : TileType 2 (GluePort code.Label)}
    (sel : SourceSelection cert (Position.translate e.step y) u)
    (bay : Fin 3)
    (hface : R5ServiceInstallLayout.destination (R5StarProspectiveReceiver.edge sel bay)=y)
    (fork : EntryRef) (t : TileType 2 (GluePort code.Label))
    (ht : t∈(code.system hcode).tileSet)
    (hbond : 0<bondStrength (code.system hcode).glue.interactionLaw t u e)
    (i : Fin (pre sel bay fork ++ [R5StarDeliveryScript.headEntry code.tiles.length y
      (R5ServiceInstallLayout.receivingSide (R5StarProspectiveReceiver.edge sel bay))]).length) :
    R5StarFirstMissing.ParentAt (simulator code hcode hseed) G.1
      (pre sel bay fork ++ [R5StarDeliveryScript.headEntry code.tiles.length y
        (R5ServiceInstallLayout.receivingSide (R5StarProspectiveReceiver.edge sel bay))]) i :=
  R5StarDeliveryLinks.parentAt_of_linked code hcode hseed G.1 _
    (pre_head_linked_of_bond y e sel bay hface fork t ht hbond) i

#check @pre_head_parentAt_of_bond
#print axioms pre_linked_of_bond
#print axioms pre_head_linked_of_bond
#print axioms pre_head_parentAt_of_bond

end
end Tile.Section4.Round3.R5StarWholePrefixParents
