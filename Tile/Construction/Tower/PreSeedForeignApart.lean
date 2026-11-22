/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Out.OutgoingSiteApart
import Tile.Construction.Intake.DeliveryPrefixDeep
import Tile.Construction.Intake.DeliveryPrefixStock
import Tile.Construction.Intake.ProspectiveReceiverAmbient

/-! # AMB-S: no seed tile and no foreign-owned occurrence on the delivery prefix

`docs/r5-m3-proof.md` §7.2 and `docs/r5-colored-one-step-proof.md` §5, cases 3
(`ForeignApart`), 4 (owner `y`) and 5 (`SeedApart`), for the exact non-seed prefix
`pre sel bay fork = selectContinuation sel ++ trunkMoves sel.root bay ++
armMoves sel.root bay fork`.

* `seed_apart`: the native seed is vacant at every prefix site. The SELECT
  continuation and trunk are deep in the source block `x ≠` seed block
  (`Tile.Construction.Intake.DeliveryPrefixDeep.delivery_deep`,
  `Tile.Construction.Seed.Interior.seed_vacant_of_deep`); every arm move is an `O[sel.root,bay]`
  occurrence outside the seed block
  (`Tile.Construction.Passes.Out.OutgoingSiteApart.o_seed_vacant`).
* `foreign_apart`: no actual old occurrence whose registered source has an owner other
  than the source block `x = sel.root.word.sender` lies on a prefix site. Non-outgoing
  sources stay in their owner's cube; the owner is neither `x` nor the undecoded `y`.
  Foreign outgoing material is at depth `≤ 122` (`RegistrationEnvelope`), so it misses
  the deep SELECT/trunk sites; on the arm, two outgoing occurrences at one site have one
  sender (`Tile.Construction.Passes.Out.OutgoingSiteApart.o_sender_unique`).
* `occupant_own`: hence every occupied prefix site holds an actual old occurrence, at
  that site with that tile, whose source is owned by `x` (input of the AMB-O/AMB-P
  cases and of the assembly). -/
set_option autoImplicit false
namespace Tile.Construction.Tower.PreSeedForeignApart
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Invariant.RootOwnership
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

/-- Every arm move is an outgoing occurrence of the selected root in the source or
destination cube. -/
theorem arm_occurrence (cert : LineageCertificate code hcode hseed G alpha)
    (y : Position 2) (e : Direction 2) {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert
        (Position.translate e.step y) u)
    (bay : Fin 3) (hface : Tile.Construction.Model.ServiceInstallLayout.destination
        (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay) = y)
    (fork : EntryRef) {a : Tile.Construction.Intake.DeliveryLinks.Move}
    (ha : a ∈ Tile.Construction.Arm.Passes.armMoves sel.root bay fork) :
    ∃ z : Occurrence, Tile.Construction.Passes.Out.OutgoingEnvelope.O_at code hcode hseed sel.root
        bay z ∧
      z.position = a.1 ∧
      (Tile.Construction.Progress.FiniteEnvelope.InCube code sel.root.word.sender a.1 ∨
        Tile.Construction.Progress.FiniteEnvelope.InCube code y a.1) := by
  obtain ⟨z, hz, hpos, -⟩ := Tile.Construction.Arm.Geometry.armMoves_O sel.anchored sel.canonical
      bay fork ha
  refine ⟨z, hz, hpos, ?_⟩
  rw [← hpos]
  rcases Tile.Construction.Arm.Cube.o_cube hz with hc | hc
  · exact Or.inl hc
  · right
    have hc' : Tile.Construction.Progress.FiniteEnvelope.InCube code
        (Tile.Construction.Model.ServiceInstallLayout.destination
            (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay)) z.position := hc
    rwa [hface] at hc'

/-- **SeedApart: the native seed is vacant at every site of the delivery prefix.** -/
theorem seed_apart (cert : LineageCertificate code hcode hseed G alpha)
    (y : Position 2) (hy : alpha.1 y = none) (e : Direction 2)
    {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert
        (Position.translate e.step y) u)
    (bay : Fin 3) (hface : Tile.Construction.Model.ServiceInstallLayout.destination
        (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay) = y)
    (fork : EntryRef) :
    ∀ a ∈ Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork,
      (simulator code hcode hseed).seed a.1 = none := by
  have hx := Tile.Construction.Intake.ProspectiveReceiverAmbient.selection_sender_ne_seed cert sel
  have hyR : (representation code hcode hseed).represented
      Tile.Construction.Encoding.GridLayout.slice G.1 y = none := by
    rw [cert.decode_eq]; exact hy
  have hyS := Tile.Construction.Seed.Interior.ne_origin_of_undecoded cert.history.producible hyR
  intro a ha
  rcases List.mem_append.mp ha with hd | harm
  · exact Tile.Construction.Seed.Interior.seed_vacant_of_deep hx
      (Tile.Construction.Intake.DeliveryPrefixCube.delivery_source_cube sel bay a hd)
      (Tile.Construction.Intake.DeliveryPrefixDeep.delivery_deep sel bay a hd)
  · obtain ⟨z, hz, hpos, hcube⟩ := arm_occurrence cert y e sel bay hface fork harm
    rw [← hpos]
    apply Tile.Construction.Passes.Out.OutgoingSiteApart.o_seed_vacant hz hx
    intro hS
    rw [hpos] at hS
    rcases hcube with hc | hc
    · exact hx (embed_injective (hc.symm.trans hS))
    · exact hyS (embed_injective (hc.symm.trans hS))

/-- **ForeignApart: no actual old occurrence owned outside the source block lies on the
delivery prefix** (owner `y` included: it is undecoded). -/
theorem foreign_apart (cert : LineageCertificate code hcode hseed G alpha)
    (y : Position 2) (hy : alpha.1 y = none) (e : Direction 2)
    {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert
        (Position.translate e.step y) u)
    (bay : Fin 3) (hface : Tile.Construction.Model.ServiceInstallLayout.destination
        (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay) = y)
    (fork : EntryRef) :
    ∀ a ∈ Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork, ∀ o :
        cert.history.NonseedOccurrence,
      (cert.ancestry.registration o).source.owner ≠ sel.root.word.sender →
      (cert.history.placement o).position = a.1 → False := by
  intro a ha o hne hp
  have hney := Tile.Construction.Intake.ProspectiveReceiverAmbient.owner_ne_undecoded cert y hy o
  have he := Tile.Construction.Tower.Sites.registrationEnvelope code hcode hseed G cert.history
    cert.raw cert.ancestry cert.materials o
  rcases List.mem_append.mp ha with hd | harm
  · have hc := Tile.Construction.Intake.DeliveryPrefixCube.delivery_source_cube sel bay a hd
    have hdeep := Tile.Construction.Intake.DeliveryPrefixDeep.delivery_deep sel bay a hd
    rcases he with hin | ⟨-, f, -, hdepth⟩
    · rw [hp, hc] at hin
      exact hne (embed_injective hin).symm
    · rw [hp] at hdepth
      have := hdeep f
      omega
  · obtain ⟨z, hz, hpos, hcube⟩ := arm_occurrence cert y e sel bay hface fork harm
    rcases he with hin | ⟨hout, -⟩
    · rw [hp] at hin
      rcases hcube with hc | hc
      · exact hne (embed_injective (hin.symm.trans hc))
      · exact hney (embed_injective (hin.symm.trans hc))
    · cases hs : (cert.ancestry.registration o).source with
      | outgoing w =>
        obtain ⟨ρ, bay', hw⟩ := Tile.Construction.Labels.ForeignIntakeGeometry.registered_O_at
            cert.ancestry o w hs
        have hn := (cert.ancestry.registration o).node_eq
        rw [hs] at hn
        have hwpos : w.position = (cert.history.placement o).position := congrArg Prod.fst hn
        have hsame := Tile.Construction.Passes.Out.OutgoingSiteApart.o_sender_unique hz hw
            (hpos.trans (hp.symm.trans hwpos.symm))
        have howner : w.owner = ρ.word.sender := by
          obtain ⟨-, -, s, -, idx, i, -, hsend, -⟩ := hw
          exact hsend
        apply hne
        rw [hs]
        exact howner.trans hsame.symm
      | receiver c r => simp only [hs, IsOutgoingSource] at hout
      | selectStation r choice => simp only [hs, IsOutgoingSource] at hout
      | selectReturn r choice => simp only [hs, IsOutgoingSource] at hout
      | dispatch d => simp only [hs, IsOutgoingSource] at hout

/-- **Every occupied delivery-prefix site holds an actual old occurrence owned by the
source block**, at that site with that tile (finite or omega history). -/
theorem occupant_own (cert : LineageCertificate code hcode hseed G alpha)
    (y : Position 2) (hy : alpha.1 y = none) (e : Direction 2)
    {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert
        (Position.translate e.step y) u)
    (bay : Fin 3) (hface : Tile.Construction.Model.ServiceInstallLayout.destination
        (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay) = y)
    (fork : EntryRef) (a : Tile.Construction.Intake.DeliveryLinks.Move)
    (ha : a ∈ Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork)
    {t : TileType 3 (GluePort String)} (hG : G.1 a.1 = some t) :
    ∃ o : cert.history.NonseedOccurrence,
      (cert.history.placement o).position = a.1 ∧ (cert.history.placement o).tile = t ∧
      (cert.ancestry.registration o).source.owner = sel.root.word.sender := by
  rcases final_seed_or_occurrence cert.history hG with hs | ⟨o, hpos, htile⟩
  · rw [seed_apart cert y hy e sel bay hface fork a ha] at hs
    cases hs
  · refine ⟨o, hpos, htile, ?_⟩
    by_contra hne
    exact foreign_apart cert y hy e sel bay hface fork a ha o hne hpos

end
end Tile.Construction.Tower.PreSeedForeignApart

open Tile.Construction.Tower.PreSeedForeignApart in
#print axioms seed_apart
open Tile.Construction.Tower.PreSeedForeignApart in
#print axioms foreign_apart
open Tile.Construction.Tower.PreSeedForeignApart in
#print axioms occupant_own
