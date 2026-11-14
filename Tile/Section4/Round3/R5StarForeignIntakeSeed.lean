/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarForeignIntakeQ6
import Tile.Section4.Round3.R5StarTowerSites

/-! The initialized seed centre excludes actual dispatch from the seed owner.
Together with the exact nonseed Q6 coupling, this discharges ForeignExportIntake
for its original Setting and complete physical tiles. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarForeignIntakeSeed
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarAdm0 R5StarOutgoingSource
open R5StarCaseHeadNoClaim
noncomputable section
attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- An actual dispatch cannot be rooted at the initialized native seed
owner: its actual claim would occupy the already initialized centre. -/
theorem registered_dispatch_sender_ne_native_seed
    {st : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed st} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw) (o : history.NonseedOccurrence)
    (d : Dispatch.Occurrence) (hd : (ancestry.registration o).source=.dispatch d) :
    d.source.root.word.sender≠(nativeSeedInput code hseed).origin := by
  intro heq
  obtain ⟨claim,c,hclaim,howner,-⟩ :=
    R5StarForeignIntakeCoupling.registered_dispatch_claim_side ancestry o d hd
  have hc : c.receiver=(nativeSeedInput code hseed).origin := howner.trans heq
  obtain ⟨tile,hseedTile,-⟩ := R5StarSenderPrime.seed_centre (code := code) (hcode := hcode) (hseed := hseed)
  have hcenter : (R5StarConstruction.layout code hcode hseed 0 []).center=
      ReprR5.centerOff code.tiles.length := by
    rw [R5StarConstruction.layout_eq_positional]
    rfl
  have hsite : R5StarWitnessTransport.cellPos (nativeSeedInput code hseed).origin
      (R5StarConstruction.layout code hcode hseed 0 []).center=c.centre hcode hseed := by
    rw [hcenter,R5StarReceiverCube.context_centre,hc]
  have hclaimpos : (history.placement claim).position=c.centre hcode hseed := by
    have hn := (ancestry.registration claim).node_eq
    rw [hclaim] at hn
    exact (congrArg Prod.fst hn).symm
  have hnone := R5StarTowerSites.history_nonseed history claim
  rw [hclaimpos,← hsite,hseedTile] at hnone
  cases hnone

/-- A genuinely seed-fed context retains the literal initialized sender. -/
theorem seedAnchored_incoming_sender (c : ReceiverContext code)
    (hs : R5StarReceiverInput.SeedAnchored (hcode := hcode) (hseed := hseed) c) :
    (R5ServiceInstallLayout.incoming c.receiver c.side).1=(nativeSeedInput code hseed).origin := by
  obtain ⟨anchor,hw,-,-⟩ := hs
  have hsender : c.original.sender=(nativeSeedInput code hseed).origin := by rw [hw]; rfl
  exact c.sender_eq.symm.trans hsender

/-- No actual foreign outgoing atom coincides with any Q6 script point.
The actual receiver registration is retained throughout the seed/nonseed split. -/
theorem foreign_q6_miss
    {st : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    {run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState placements st}
    {raw : RawSkeleton (SourceHistory.finite placements run)}
    (ancestry : AuthenticatedAncestry raw) (materials : SourceMaterial.AuthenticatedMaterials ancestry)
    (child : (SourceHistory.finite placements run).NonseedOccurrence)
    (c : ReceiverContext code) (role : ReceiverRole hcode hseed c)
    (hreg : (ancestry.registration child).source=.receiver c role)
    (o : (SourceHistory.finite placements run).NonseedOccurrence) (x : Occurrence)
    (hx : (ancestry.registration o).source=.outgoing x) (hne : x.owner≠c.receiver)
    (column : Fin c.original.bits.length) (index : Fin (c.q6Moves column).length)
    (hp : ((SourceHistory.finite placements run).placement o).position=
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.q6 column index)).1) : False := by
  have hs := R5StarForeignIntakeQ6.foreign_q6_seed_only ancestry materials child c role hreg
    o x hx hne column index hp
  obtain ⟨src,d,bay,hd,hanc,hlt,hO⟩ :=
    R5StarForeignIntakeCoupling.registered_outgoing_dispatch ancestry o x hx
  have he := R5StarForeignIntakeGeometry.foreign_edge ancestry materials o x hx c
    (.q6 column index) hne (mem_intakeRoles c _ trivial) hp hO
  exact registered_dispatch_sender_ne_native_seed ancestry src d hd
    ((congrArg Prod.fst he).trans (seedAnchored_incoming_sender c hs))

/-- Exact full-tile Q6 field under the unchanged original Setting. -/
theorem foreign_q6_tile_setting :
    Setting code hcode hseed fun _ placements run _ ancestry c =>
      ∀ (o : (SourceHistory.finite placements run).NonseedOccurrence) (x : Occurrence),
        (ancestry.registration o).source=.outgoing x → x.owner≠c.receiver →
        ∀ (column : Fin c.original.bits.length) (index : Fin (c.q6Moves column).length),
          ((SourceHistory.finite placements run).placement o).position=
            (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.q6 column index)).1 →
          ((SourceHistory.finite placements run).placement o).tile=
            (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.q6 column index)).2 := by
  intro st placements run raw ancestry materials child c role hreg hclaim hselect hund o x hx hne column index hp
  exact False.elim (foreign_q6_miss ancestry materials child c role hreg o x hx hne column index hp)

/-- ForeignExportIntake for the complete original intake script. Every
possible actual foreign coincidence has now been excluded. -/
theorem foreignExportIntake : ForeignExportIntake code hcode hseed := by
  intro st placements run raw ancestry materials child c role hreg hclaim hselect hund o x hx hne r hr hp
  obtain ⟨column,index,rfl,hinterface⟩ :=
    R5StarForeignIntakeDisjoint.foreign_intake_q6 ancestry materials o x hx c hne r hr hp
  exact False.elim (foreign_q6_miss ancestry materials child c role hreg o x hx hne column index hp)

end
end Tile.Section4.Round3.R5StarForeignIntakeSeed

open Tile.Section4.Round3.R5StarForeignIntakeSeed in
#print axioms registered_dispatch_sender_ne_native_seed
open Tile.Section4.Round3.R5StarForeignIntakeSeed in
#print axioms foreign_q6_tile_setting
open Tile.Section4.Round3.R5StarForeignIntakeSeed in
#print axioms foreignExportIntake
open Tile.Section4.Round3.R5StarForeignIntakeSeed in
#check @foreignExportIntake
