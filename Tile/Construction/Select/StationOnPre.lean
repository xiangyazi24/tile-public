/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Select.StationSite
import Tile.Construction.Arm.OwnReceiverApart

/-! # Old SELECT stations at sites of the delivery prefix (AMB-PA item A, closed)

`docs/r5-m3-proof.md` §7.2–§7.3, `docs/r5-colored-one-step-proof.md` §5 case 1
(`SamePathIdentity`, SELECT stations).

* `arm_ne_station`: no outgoing arm move of `sel.root` sits on an owner-`x` SELECT station.
  Inside the sender cube the arm is at centred height `≥ 13`
  (`Tile.Construction.Arm.OwnReceiverApart.o_home_high`), while an anchored even SELECT station is a
  lane point of height `≤ 7` (`Tile.Construction.Select.Clearance.station_lane`,
  `station_local_bounds`); across the exit face the arm leaves the sender cube, which contains every
  anchored station (`Tile.Construction.Select.Cube.selectCube`).
* **`station_pre_site`**: an owner-`x` SELECT station at a site of `pre sel bay fork` has its
  move in `pre sel bay fork` (on the SELECT/dispatch delivery it IS the move at that site,
  `Tile.Construction.Select.StationSite.station_delivery_site`).
* **`selectStation_mem_pre`**: the same for the actual old occurrence, in the assembler's form.
-/
set_option autoImplicit false
namespace Tile.Construction.Select.StationOnPre
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0
open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)
open Tile.Construction.Model.ServiceInstallLayout (rotSide)
noncomputable section
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

/-- **The outgoing arm misses every owner-`x` SELECT station.** -/
theorem arm_ne_station (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) (bay : Fin 3)
        (fork : EntryRef)
    {o : cert.history.NonseedOccurrence} {r : SelectStationRole} {c : Option EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectStation r c)
    (hsender : r.word.sender = x) :
    ∀ m ∈ Tile.Construction.Arm.Passes.armMoves sel.root bay fork, m.1 ≠ r.position := by
  obtain ⟨hw, hs, hodd, hf⟩ := Tile.Construction.Select.StationSamePath.station_script cert sel hreg
      hsender
  have hsr : Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed sel.context r :=
    ⟨hw.trans sel.word_eq, hs.trans sel.side_eq, hodd, hf.trans sel.frame_eq⟩
  have hrx : sel.context.receiver = sel.root.word.sender :=
      sel.receiver_eq.trans sel.root_sender.symm
  intro m hm heq
  obtain ⟨xo, hO, hpos, -⟩ := Tile.Construction.Arm.Geometry.armMoves_O sel.anchored sel.canonical
      bay fork hm
  have hcube := Tile.Construction.Select.Cube.selectCube (hcode := hcode) (hseed := hseed) r
      ⟨sel.context, hsr⟩
  rw [hsender, ← sel.root_sender, ← heq, ← hpos] at hcube
  rcases Tile.Construction.Arm.Cube.o_cube hO with hin | hin
  · obtain ⟨w, hwz, hxw⟩ := Tile.Construction.Arm.OwnReceiverApart.o_home_high hO hin
    have hlane := Tile.Construction.Select.Clearance.station_lane sel.context r hsr
    obtain ⟨-, -, -, -, -, hz7⟩ := Tile.Construction.Select.Clearance.station_local_bounds
        sel.context r hsr
    rw [Tile.Construction.Intake.Bands.place_eq_at, hrx] at hlane
    rw [hpos, heq, hlane] at hxw
    have he := Tile.Construction.Intake.Bands.at_inj _ _ hxw
    have h2 := congrArg (fun v : Tile.Construction.Model.Scale.Pt => v.2.2) he
    simp only [Tile.Construction.Arm.OwnReceiverApart.rotSide_z, Position.translate_apply,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2
    omega
  · unfold Tile.Construction.Progress.FiniteEnvelope.InCube at hin
    rw [hin] at hcube
    exact Tile.Construction.Model.ServiceInstallLayout.destination_ne_source _
      (Tile.Construction.Model.ServiceInstallLayout.embed_injective hcube)

/-- **An owner-`x` SELECT station at a site of the delivery prefix has its move in it.** -/
theorem station_pre_site (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) (bay : Fin 3)
        (fork : EntryRef)
    {o : cert.history.NonseedOccurrence} {r : SelectStationRole} {c : Option EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectStation r c)
    (hsender : r.word.sender = x)
    (a : Tile.Construction.Intake.DeliveryLinks.Move) (ha : a ∈
        Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork)
    (hpos : r.position = a.1) :
    (r.position, r.tile) ∈ Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork := by
  unfold Tile.Construction.Intake.DeliveryPrefixStock.pre at ha
  rcases List.mem_append.mp ha with hd | harm
  · exact Tile.Construction.Select.StationSite.station_mem_pre_of_delivery cert sel bay fork hreg
      hsender a hd hpos
  · exact absurd hpos.symm (arm_ne_station cert sel bay fork hreg hsender a harm)

/-- **AMB-PA (SELECT stations), assembler form.** Every actual old occurrence whose registered
source is an owner-`x` SELECT station and whose site is a site of `pre sel bay fork` has its
placed move in `pre sel bay fork`. -/
theorem selectStation_mem_pre (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) (bay : Fin 3)
        (fork : EntryRef)
    {o : cert.history.NonseedOccurrence} {r : SelectStationRole} {c : Option EntryRef}
    (hreg : (cert.ancestry.registration o).source = .selectStation r c)
    (hown : (cert.ancestry.registration o).source.owner = x)
    (a : Tile.Construction.Intake.DeliveryLinks.Move) (ha : a ∈
        Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork)
    (hsite : (cert.history.placement o).position = a.1) :
    ((cert.history.placement o).position, (cert.history.placement o).tile) ∈
      Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork := by
  have hsender : r.word.sender = x := by rw [hreg] at hown; exact hown
  have hnode := (cert.ancestry.registration o).node_eq
  rw [hreg] at hnode
  change (r.position, r.tile) = _ at hnode
  rw [← hnode]
  have hpos : r.position = a.1 := (congrArg Prod.fst hnode).trans hsite
  exact station_pre_site cert sel bay fork hreg hsender a ha hpos

end
end Tile.Construction.Select.StationOnPre

#print axioms Tile.Construction.Select.StationOnPre.arm_ne_station
#print axioms Tile.Construction.Select.StationOnPre.station_pre_site
#print axioms Tile.Construction.Select.StationOnPre.selectStation_mem_pre
