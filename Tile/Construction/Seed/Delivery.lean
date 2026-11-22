/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Seed.ReceiverAmbient
import Tile.Construction.Tower.HseExtraction

/-! A complete DeliveryWitness for the original native-seed-neighbour
branch. Its prefix is empty: the literal seed gate parents the HEAD of
the same specified receiver continuation, with ambient vacancy in G. -/
set_option autoImplicit false
namespace Tile.Construction.Seed.Delivery
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Intake.DeliveryScript
open Tile.Construction.Seed.DesiredReceiver (context)
noncomputable section
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
    Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

/-- The literal seed gate is directly below this context's HEAD. -/
theorem head_gate_position (branch : Fin 4) (futureHead :
    Tile.Construction.Passes.Out.OutgoingSource.EntryRef) :
    Position.translate Tile.Checker.TreeStock.zm.step
      (Tile.Construction.Progress.CaseNoHead.headSite code.tiles.length
          (seedQ6Receiver code hseed branch)
        (context (hcode := hcode) (hseed := hseed) branch futureHead).side)=
      seedQ6GatePosition code hseed branch := by
  let c := context (hcode := hcode) (hseed := hseed) branch futureHead
  have ht : Tile.Construction.Family.OwnedFrame.turnJ c.firstFrame.turn
      Tile.Checker.TreeStock.zm=Tile.Checker.TreeStock.zm := by
    fin_cases branch <;> rfl
  have hp := Tile.Construction.Intake.DeliveryLinks.place_step c.firstFrame
    (Tile.Checker.TreeStock.pos (-1) 1 1) Tile.Checker.TreeStock.zm
  rw [ht,Tile.Construction.Intake.DeliveryGeometry.firstFrame_place,
      Tile.Construction.Intake.DeliveryGeometry.firstFrame_place] at hp
  have hl : Position.translate Tile.Checker.TreeStock.zm.step (Tile.Checker.TreeStock.pos (-1) 1 1)=
      Tile.Checker.TreeStock.pos (-1) 1 0 := by decide
  rw [hl] at hp
  exact hp.symm.trans (Tile.Construction.Seed.DesiredReceiver.context_gatePosition branch
      futureHead)

/-- The initialized full gate tile makes a positive link to the HEAD. -/
theorem gate_head_link (branch : Fin 4) (futureHead :
    Tile.Construction.Passes.Out.OutgoingSource.EntryRef) :
    Tile.Construction.Intake.DeliveryLinks.SLink
      (seedQ6GatePosition code hseed branch,Tile.Construction.Native.KeyData.tdnGate
          (Tile.Construction.Seed.MacroSeedLane.sideIdx branch) false)
      (headEntry code.tiles.length (seedQ6Receiver code hseed branch)
        (context (hcode := hcode) (hseed := hseed) branch futureHead).side) := by
  obtain ⟨g,hgate,hreader⟩ := Tile.Construction.Native.SeedGate.native_gate_odd_reader_port
      (Tile.Construction.Seed.MacroSeedLane.sideIdx branch)
  apply Tile.Construction.Intake.DeliveryLinks.sLink_of_port Tile.Checker.TreeStock.zm
      (head_gate_position branch futureHead) g
  · change Tile.Construction.Frames.Frozen.tile (Tile.Construction.Model.ServiceInstallLayout.opp
      (Tile.Construction.Seed.MacroSeedLane.sideIdx branch)+2)
      (Tile.Construction.Prefix.Spelling.physicalSpell
          (Tile.Construction.Prefix.PrefixStructuralReader.readerTile true .head true .lu))
      Tile.Checker.TreeStock.zm=some g
    have ht : Tile.Construction.Model.ServiceInstallLayout.opp
        (Tile.Construction.Seed.MacroSeedLane.sideIdx
        branch)+2=Tile.Construction.Seed.MacroSeedLane.sideIdx branch := by
      fin_cases branch <;> rfl
    rw [ht]
    exact hreader
  · exact hgate

/-- Serial list parents can be assembled while the list and its first
entry are abstract, avoiding expansion of the literal native word. -/
theorem parents_of_serial_head (script : List Tile.Construction.Intake.DeliveryLinks.Move)
    (head gate : Tile.Construction.Intake.DeliveryLinks.Move)
        (hs : Tile.Construction.Intake.DeliveryLinks.Serial script)
    (hh : script.head?=some head) (hg : G.1 gate.1=some gate.2)
    (hl : Tile.Construction.Intake.DeliveryLinks.SLink gate head) :
    ∀ i : Fin script.length,
      Tile.Construction.Progress.FirstMissing.ParentAt (simulator code hcode hseed) G.1 script
          i := by
  have hf : ∀ hlen : 0<script.length, ∃ a : Tile.Construction.Intake.DeliveryLinks.Move,
      G.1 a.1=some a.2 ∧ Tile.Construction.Intake.DeliveryLinks.SLink a (script[0]'hlen) := by
    intro hlen
    refine ⟨gate,hg,?_⟩
    have he : script[0]'hlen=head := by
      cases script with
      | nil => simp at hlen
      | cons a tail =>
        exact Option.some.inj hh
    rw [he]
    exact hl
  exact Tile.Construction.Intake.DeliveryLinks.parentAt_of_linked code hcode hseed G.1 script
    (Tile.Construction.Intake.DeliveryLinks.linked_of_serial hs hf)

/-- Parents for the complete desired list, with its first parent supplied
by the actual seed gate and every later parent by the serial continuation. -/
theorem parents (cert : LineageCertificate code hcode hseed G alpha)
    (branch : Fin 4) (futureHead : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (ha : (nativeSeedInput code hseed).mask hcode branch=true)
    (take : SelectStationRole) (htake : Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed
      (context (hcode := hcode) (hseed := hseed) branch futureHead) take)
    (hcol : 0<take.column.val) :
    ∀ i : Fin (Tile.Construction.Intake.DesiredTakeContinuation.desiredList (hcode := hcode)
        (hseed := hseed)
      (context (hcode := hcode) (hseed := hseed) branch futureHead) take).length,
      Tile.Construction.Progress.FirstMissing.ParentAt (simulator code hcode hseed) G.1
        (Tile.Construction.Intake.DesiredTakeContinuation.desiredList (hcode := hcode)
            (hseed := hseed)
          (context (hcode := hcode) (hseed := hseed) branch futureHead) take) i := by
  let c := context (hcode := hcode) (hseed := hseed) branch futureHead
  let script := Tile.Construction.Intake.DesiredTakeContinuation.desiredList (hcode := hcode)
      (hseed := hseed) c take
  have hs := Tile.Construction.Intake.DesiredTakeContinuation.serial (hcode := hcode)
      (hseed := hseed) c take htake hcol
  have hp : G.1 (seedQ6GatePosition code hseed branch)=
      some (Tile.Construction.Native.KeyData.tdnGate (Tile.Construction.Seed.MacroSeedLane.sideIdx
          branch) false) :=
    Tile.Construction.Tower.HseExtraction.seed_sub cert.history.producible
      (Tile.Construction.Native.SeedGate.active_gate_present code hcode hseed branch ha)
  exact parents_of_serial_head script
    (headEntry code.tiles.length c.receiver c.side)
    (seedQ6GatePosition code hseed branch,Tile.Construction.Native.KeyData.tdnGate
        (Tile.Construction.Seed.MacroSeedLane.sideIdx branch) false)
    hs (Tile.Construction.Intake.DesiredTakeContinuation.head_first (hcode := hcode)
        (hseed := hseed) c take)
    hp (gate_head_link branch futureHead)

/-- Complete seed-neighbour branch of DeliveryScript, with pre=[] and no
future occurrence or carried ambient-compatibility hypothesis. -/
theorem delivery_of_seedCentre (cert : LineageCertificate code hcode hseed G alpha)
    (y : Position 2) (e : Direction 2) (u t : TileType 2 (GluePort code.Label))
    (hy : alpha.1 y=none) (ht : t∈(code.system hcode).tileSet)
    (hbond : 0<bondStrength (code.system hcode).glue.interactionLaw t u e)
    (tau : TileType 3 (GluePort String))
    (hp : (simulator code hcode hseed).seed (Blocks.cellOf
        (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      (Tile.Construction.Encoding.GridLayout.slice.embed (Position.translate e.step y))
          (Tile.Construction.Model.Repr.centerOff code.tiles.length))=some tau)
    (hd : (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).seedOf tau=some
        u) :
    ∃ w : DeliveryWitness (hcode := hcode) G y e t,w.pre=[] := by
  let futureHead : Tile.Construction.Passes.Out.OutgoingSource.EntryRef := .birth 0
  obtain ⟨branch,ha,hrecv,hanchor,take,k,hrole,htake,hk,hcol,hcand,hdecode⟩ :=
    Tile.Construction.Seed.DesiredReceiver.seedContextAndSpecifiedTake_of_seedCentre y e t u ht
        hbond tau hp hd futureHead
  let c := context (hcode := hcode) (hseed := hseed) branch futureHead
  change c.receiver=y at hrecv
  obtain ⟨rest,hsplit⟩ := Tile.Construction.Intake.DesiredTakeContinuation.head_split c take
  have hpos : 0<take.column.val := by
      rw [hcol]; unfold Tile.Construction.Select.Sites.siteBit; omega
  have hyc : alpha.1 c.receiver=none := by rw [hrecv]; exact hy
  have hhead := Tile.Construction.Intake.DesiredTakeContinuation.head_first (hcode := hcode)
      (hseed := hseed) c take
  have hheadmem : headEntry code.tiles.length c.receiver c.side∈
      Tile.Construction.Intake.DesiredTakeContinuation.desiredList (hcode := hcode) (hseed := hseed)
          c take := by
    rw [hsplit]; exact List.mem_cons_self
  have hv := Tile.Construction.Seed.ReceiverAmbient.vacant cert branch futureHead hyc take hrole
  have hc := Tile.Construction.Intake.DesiredTakeContinuation.cube c take hrole
  have hlist : (([] ++ [headEntry code.tiles.length y c.side]) ++ rest)=
      Tile.Construction.Intake.DesiredTakeContinuation.desiredList (hcode := hcode) (hseed := hseed)
          c take := by
    rw [hsplit,hrecv]; rfl
  refine ⟨{
    pre := []
    side := c.side
    rest := rest
    edge := ?_
    head_vacant := ?_
    head_cube := ?_
    stock := ?_
    parent := ?_
    compatible := ?_
    consistent := ?_
    pre_cube := by simp
    rest_cube := ?_
    decodes := ?_
  },rfl⟩
  · have hx := (Tile.Construction.Seed.DesiredReceiver.seed_centre_identifies tau hp hd).1
    have he : (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver
        c.side).1=(nativeSeedInput code hseed).origin :=
      congrArg Prod.fst (Tile.Construction.Model.ServiceInstallLayout.incoming_destination
        ((nativeSeedInput code hseed).origin,Tile.Construction.Seed.MacroSeedLane.sideIdx branch))
    simpa only [hrecv] using he.trans hx.symm
  · have hh := hv _ hheadmem
    simpa only [headEntry,hrecv] using hh
  · have hh := hc _ hheadmem
    simpa only [headEntry,hrecv] using hh
  · rw [hlist]
    exact Tile.Construction.Intake.DesiredTakeContinuation.stock c take
  · rw [hlist]
    exact parents cert branch futureHead ha take hrole hpos
  · rw [hlist]
    exact Tile.Construction.Seed.ReceiverAmbient.compatible cert branch futureHead hyc take hrole
  · rw [hlist]
    exact Tile.Construction.Intake.DesiredTakeContinuation.consistent c take hrole
  · intro a hm
    have hh := hc a (by rw [hsplit]; exact List.mem_cons_of_mem _ hm)
    simpa only [hrecv] using hh
  · intro X hsub hall
    rw [hlist] at hall
    exact hdecode X hall

#print axioms gate_head_link
#print axioms parents
#print axioms delivery_of_seedCentre
end
end Tile.Construction.Seed.Delivery
