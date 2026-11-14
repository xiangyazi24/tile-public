/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarSeedReceiverAmbient
import Tile.Section4.Round3.R5StarHseExtraction

/-! A complete DeliveryWitness for the original native-seed-neighbour
branch. Its prefix is empty: the literal seed gate parents the HEAD of
the same specified receiver continuation, with ambient vacancy in G. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarSeedDelivery
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarAdm0 R5StarDeliveryScript
open R5StarSeedDesiredReceiver (context)
noncomputable section
attribute [local irreducible] Inventory.stock Family.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData
attribute [local irreducible] DelayDepositRepairLabels.oldStock DelayDepositRepairLabels.oldStrings
  DelayDepositRepairLabels.oldLengths DelayDepositRepairLabels.M
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

/-- The literal seed gate is directly below this context's HEAD. -/
theorem head_gate_position (branch : Fin 4) (futureHead : R5StarOutgoingSource.EntryRef) :
    Position.translate Tile.Checker.TreeStock.zm.step
      (R5StarCaseNoHead.headSite code.tiles.length (seedQ6Receiver code hseed branch)
        (context (hcode := hcode) (hseed := hseed) branch futureHead).side)=
      seedQ6GatePosition code hseed branch := by
  let c := context (hcode := hcode) (hseed := hseed) branch futureHead
  have ht : OwnedFrame.turnJ c.firstFrame.turn Tile.Checker.TreeStock.zm=Tile.Checker.TreeStock.zm := by
    fin_cases branch <;> rfl
  have hp := R5StarDeliveryLinks.place_step c.firstFrame
    (Tile.Checker.TreeStock.pos (-1) 1 1) Tile.Checker.TreeStock.zm
  rw [ht,R5StarDeliveryGeometry.firstFrame_place,R5StarDeliveryGeometry.firstFrame_place] at hp
  have hl : Position.translate Tile.Checker.TreeStock.zm.step (Tile.Checker.TreeStock.pos (-1) 1 1)=
      Tile.Checker.TreeStock.pos (-1) 1 0 := by decide
  rw [hl] at hp
  exact hp.symm.trans (R5StarSeedDesiredReceiver.context_gatePosition branch futureHead)

/-- The initialized full gate tile makes a positive link to the HEAD. -/
theorem gate_head_link (branch : Fin 4) (futureHead : R5StarOutgoingSource.EntryRef) :
    R5StarDeliveryLinks.SLink
      (seedQ6GatePosition code hseed branch,R5NativeKeyData.tdnGate (MacroSeedR5Lane.sideIdx branch) false)
      (headEntry code.tiles.length (seedQ6Receiver code hseed branch)
        (context (hcode := hcode) (hseed := hseed) branch futureHead).side) := by
  obtain ⟨g,hgate,hreader⟩ := R5StarNativeSeedGate.native_gate_odd_reader_port (MacroSeedR5Lane.sideIdx branch)
  apply R5StarDeliveryLinks.sLink_of_port Tile.Checker.TreeStock.zm (head_gate_position branch futureHead) g
  · change FrozenFrames.tile (R5ServiceInstallLayout.opp (MacroSeedR5Lane.sideIdx branch)+2)
      (Q6StructuralSpelling.physicalSpell (Q6StructuralReader.readerTile true .head true .lu))
      Tile.Checker.TreeStock.zm=some g
    have ht : R5ServiceInstallLayout.opp (MacroSeedR5Lane.sideIdx branch)+2=MacroSeedR5Lane.sideIdx branch := by
      fin_cases branch <;> rfl
    rw [ht]
    exact hreader
  · exact hgate

/-- Serial list parents can be assembled while the list and its first
entry are abstract, avoiding expansion of the literal native word. -/
theorem parents_of_serial_head (script : List R5StarDeliveryLinks.Move)
    (head gate : R5StarDeliveryLinks.Move) (hs : R5StarDeliveryLinks.Serial script)
    (hh : script.head?=some head) (hg : G.1 gate.1=some gate.2)
    (hl : R5StarDeliveryLinks.SLink gate head) :
    ∀ i : Fin script.length,
      R5StarFirstMissing.ParentAt (simulator code hcode hseed) G.1 script i := by
  have hf : ∀ hlen : 0<script.length, ∃ a : R5StarDeliveryLinks.Move,
      G.1 a.1=some a.2 ∧ R5StarDeliveryLinks.SLink a (script[0]'hlen) := by
    intro hlen
    refine ⟨gate,hg,?_⟩
    have he : script[0]'hlen=head := by
      cases script with
      | nil => simp at hlen
      | cons a tail =>
        exact Option.some.inj hh
    rw [he]
    exact hl
  exact R5StarDeliveryLinks.parentAt_of_linked code hcode hseed G.1 script
    (R5StarDeliveryLinks.linked_of_serial hs hf)

/-- Parents for the complete desired list, with its first parent supplied
by the actual seed gate and every later parent by the serial continuation. -/
theorem parents (cert : LineageCertificate code hcode hseed G alpha)
    (branch : Fin 4) (futureHead : R5StarOutgoingSource.EntryRef)
    (ha : (nativeSeedInput code hseed).mask hcode branch=true)
    (take : SelectStationRole) (htake : R5StarCaseEntry.ScriptRole hcode hseed
      (context (hcode := hcode) (hseed := hseed) branch futureHead) take)
    (hcol : 0<take.column.val) :
    ∀ i : Fin (R5StarDesiredTakeContinuation.desiredList (hcode := hcode) (hseed := hseed)
      (context (hcode := hcode) (hseed := hseed) branch futureHead) take).length,
      R5StarFirstMissing.ParentAt (simulator code hcode hseed) G.1
        (R5StarDesiredTakeContinuation.desiredList (hcode := hcode) (hseed := hseed)
          (context (hcode := hcode) (hseed := hseed) branch futureHead) take) i := by
  let c := context (hcode := hcode) (hseed := hseed) branch futureHead
  let script := R5StarDesiredTakeContinuation.desiredList (hcode := hcode) (hseed := hseed) c take
  have hs := R5StarDesiredTakeContinuation.serial (hcode := hcode) (hseed := hseed) c take htake hcol
  have hp : G.1 (seedQ6GatePosition code hseed branch)=
      some (R5NativeKeyData.tdnGate (MacroSeedR5Lane.sideIdx branch) false) :=
    R5StarHseExtraction.seed_sub cert.history.producible
      (R5StarNativeSeedGate.active_gate_present code hcode hseed branch ha)
  exact parents_of_serial_head script
    (headEntry code.tiles.length c.receiver c.side)
    (seedQ6GatePosition code hseed branch,R5NativeKeyData.tdnGate (MacroSeedR5Lane.sideIdx branch) false)
    hs (R5StarDesiredTakeContinuation.head_first (hcode := hcode) (hseed := hseed) c take)
    hp (gate_head_link branch futureHead)

/-- Complete seed-neighbour branch of DeliveryScript, with pre=[] and no
future occurrence or carried ambient-compatibility hypothesis. -/
theorem delivery_of_seedCentre (cert : LineageCertificate code hcode hseed G alpha)
    (y : Position 2) (e : Direction 2) (u t : TileType 2 (GluePort code.Label))
    (hy : alpha.1 y=none) (ht : t∈(code.system hcode).tileSet)
    (hbond : 0<bondStrength (code.system hcode).glue.interactionLaw t u e)
    (tau : TileType 3 (GluePort String))
    (hp : (simulator code hcode hseed).seed (Blocks.cellOf (ReprR5.blockScale code.tiles.length)
      (Paper.GridLayout.slice.embed (Position.translate e.step y)) (ReprR5.centerOff code.tiles.length))=some tau)
    (hd : (R5StarConstruction.layout code hcode hseed 0 []).seedOf tau=some u) :
    ∃ w : DeliveryWitness (hcode := hcode) G y e t,w.pre=[] := by
  let futureHead : R5StarOutgoingSource.EntryRef := .birth 0
  obtain ⟨branch,ha,hrecv,hanchor,take,k,hrole,htake,hk,hcol,hcand,hdecode⟩ :=
    R5StarSeedDesiredReceiver.seedContextAndSpecifiedTake_of_seedCentre y e t u ht hbond tau hp hd futureHead
  let c := context (hcode := hcode) (hseed := hseed) branch futureHead
  change c.receiver=y at hrecv
  obtain ⟨rest,hsplit⟩ := R5StarDesiredTakeContinuation.head_split c take
  have hpos : 0<take.column.val := by rw [hcol]; unfold R5SelectSites.siteBit; omega
  have hyc : alpha.1 c.receiver=none := by rw [hrecv]; exact hy
  have hhead := R5StarDesiredTakeContinuation.head_first (hcode := hcode) (hseed := hseed) c take
  have hheadmem : headEntry code.tiles.length c.receiver c.side∈
      R5StarDesiredTakeContinuation.desiredList (hcode := hcode) (hseed := hseed) c take := by
    rw [hsplit]; exact List.mem_cons_self
  have hv := R5StarSeedReceiverAmbient.vacant cert branch futureHead hyc take hrole
  have hc := R5StarDesiredTakeContinuation.cube c take hrole
  have hlist : (([] ++ [headEntry code.tiles.length y c.side]) ++ rest)=
      R5StarDesiredTakeContinuation.desiredList (hcode := hcode) (hseed := hseed) c take := by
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
  · have hx := (R5StarSeedDesiredReceiver.seed_centre_identifies tau hp hd).1
    have he : (R5ServiceInstallLayout.incoming c.receiver c.side).1=(nativeSeedInput code hseed).origin :=
      congrArg Prod.fst (R5ServiceInstallLayout.incoming_destination
        ((nativeSeedInput code hseed).origin,MacroSeedR5Lane.sideIdx branch))
    simpa only [hrecv] using he.trans hx.symm
  · have hh := hv _ hheadmem
    simpa only [headEntry,hrecv] using hh
  · have hh := hc _ hheadmem
    simpa only [headEntry,hrecv] using hh
  · rw [hlist]
    exact R5StarDesiredTakeContinuation.stock c take
  · rw [hlist]
    exact parents cert branch futureHead ha take hrole hpos
  · rw [hlist]
    exact R5StarSeedReceiverAmbient.compatible cert branch futureHead hyc take hrole
  · rw [hlist]
    exact R5StarDesiredTakeContinuation.consistent c take hrole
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
end Tile.Section4.Round3.R5StarSeedDelivery
