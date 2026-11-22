/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Cbp.Adm0
import Tile.Construction.Platform.Semantics
import Tile.Construction.Platform.StaticContracts
import Tile.Construction.Passes.Cbp.RawCbp
import Tile.Construction.Passes.Cbp.InstalledContracts
import Tile.Construction.Passes.Lift.LftCodebook
import Tile.Construction.Travel.RouteOK
import Tile.Construction.Progress.DemandSupport
import Tile.Construction.Progress.FirstMissing

/-! # Stage 9 of I2: the finite fixed-envelope M4 theorem

Field `Tile.Construction.Platform.PointwiseUniversalReduction.I2Open.finite_envelope_move`,
conclusion `Tile.Construction.Platform.Semantics.FiniteEnvelopeMoves`, paper `docs/r5-m4-proof.md`
§§1–3. This module proves the field's exact type from the four actual-state case
theorems of the paper, and fixes those four statements.

## Paper → Lean map

```
finite_envelope_move                                   (exact field type)
 ├─ actual history: FiniteProduces → PlacementRun        ✓ exists_of_finiteProduces
 │   authenticated records: BirthAuthentication           (field premise)
 ├─ §1 demand reduction (line 72)                        ✓ Tile.Construction.Progress.DemandSupport.demand_support
 │   y undecoded, face neighbour x decoded, positive bond
 ├─ §0.1 envelope E_y = demandCells, B(y),B(x) ⊆ E_y      ✓ Tile.Construction.Progress.DemandSupport.cells_subset_*
 │   |E_y| ≤ 5c³                                           ✓ Tile.Construction.Progress.DemandSupport.card_demandCells_le
 ├─ §0.3 first-missing rule                               ✓ Tile.Construction.Progress.FirstMissing.first_missing_canAttach
 ├─ §1 classification (lines 80–87), nested so exhaustive ✓ finite_envelope_move_of
 │   SelectPresent y        → §2.4  CaseEntry          OPEN (move in B(y))
 │   ClaimPresent y, no SELECT → §2.3  CaseClaimNoEntry OPEN (move in B(y))
 │   ReceiverPresent y (an actual HEAD, by RootBound),
 │     no claim, no SELECT  → §2.2  CaseHeadNoClaim    OPEN (move in B(y))
 │   no owner-y receiver material → §2.1 CaseNoHead     OPEN (move in E_y;
 │     gate present: HEAD in B(y); delivery: B(x) ∪ B(y))
 └─ §4 omega (Lemma 5)                                    ✓ Tile.Construction.Platform.Semantics.openFrontier_of_finiteEnvelope
```

The classification order makes the split exhaustive by construction. The
paper's lines 87 facts (claim descends from a HEAD, SELECT descends from the
claim, owner-y dispatch/outgoing need an earlier TAKE) are consumed INSIDE the
case proofs, not in this split.

The four cases quantify over EVERY finite actual history of the state and
EVERY authenticated ancestry/materials of it, as the paper fixes an arbitrary
actual birth history (§1, line 72). No Adm0, world, reserve or scheduling
hypothesis is placed on the state. -/
set_option autoImplicit false
namespace Tile.Construction.Progress.FiniteEnvelope
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness
open Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0
open Tile.Construction.Platform.Semantics
noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-! ## 1. Actual state of the demanded block -/

section State
variable {source : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed source} {raw : RawSkeleton history}

/-- Some actual occurrence is registered as SELECT station or return material
of a word whose sender (owner) is `y`: the actual native entry is present. -/
def SelectPresent (ancestry : AuthenticatedAncestry raw) (y : Position 2) : Prop :=
  ∃ child : history.NonseedOccurrence,
    (∃ role choice, (ancestry.registration child).source = .selectStation role choice ∧
      role.word.sender = y) ∨
    (∃ role choice, (ancestry.registration child).source = .selectReturn role choice ∧
      role.word.sender = y)

/-- Some actual occurrence is registered as the centre claim of a receiver
context anchored at `y`. -/
def ClaimPresent (ancestry : AuthenticatedAncestry raw) (y : Position 2) : Prop :=
  ∃ (child : history.NonseedOccurrence) (context : ReceiverContext code),
    (ancestry.registration child).source = .receiver context .claim ∧ context.receiver = y

/-- Some actual occurrence is registered as receiver material of a context
anchored at `y`. By `AuthSource.RootBound` such material has an actual HEAD
occurrence of that context, so this is the paper's "a HEAD exists". -/
def ReceiverPresent (ancestry : AuthenticatedAncestry raw) (y : Position 2) : Prop :=
  ∃ (child : history.NonseedOccurrence) (context : ReceiverContext code)
    (role : ReceiverRole hcode hseed context),
    (ancestry.registration child).source = .receiver context role ∧ context.receiver = y

/-- Receiver material of `y` has an actual HEAD occurrence of the same context
at the context's HEAD site, born no later (`AuthSource.RootBound`). -/
theorem ReceiverPresent.head {ancestry : AuthenticatedAncestry raw} {y : Position 2}
    (h : ReceiverPresent ancestry y) :
    ∃ (context : ReceiverContext code) (head : history.NonseedOccurrence),
      context.receiver = y ∧ context.head = .birth (history.rank head) ∧
        (history.placement head).position = context.headPosition ∧
        (history.placement head).tile = AuthSource.receiverHeadTile context := by
  obtain ⟨child,context,role,hreg,hy⟩ := h
  have hroot := (ancestry.registration child).root_bound
  rw [hreg] at hroot
  obtain ⟨⟨head,hhead,-,hpos,htile⟩,-⟩ := hroot
  exact ⟨context,head,hy,hhead,hpos,htile⟩

end State

/-! ## 2. The four case theorems -/

/-- The common hypotheses of every case: a finite actual history of a finitely
produced state, an authenticated ancestry with materials, and a raw target
demand at `y`. -/
def CaseHyp (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
    (P : ∀ {st : (simulator code hcode hseed).State}
      {placements : List (simulator code hcode hseed).Placement}
      {run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
        placements st}
      {raw : RawSkeleton (SourceHistory.finite placements run)},
      AuthenticatedAncestry raw → Position 2 → Prop)
    (Q : Position 2 → Position 3 → Prop) : Prop :=
  ∀ (st : (simulator code hcode hseed).State)
    (placements : List (simulator code hcode hseed).Placement)
    (run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      placements st)
    (raw : RawSkeleton (SourceHistory.finite placements run))
    (ancestry : AuthenticatedAncestry raw),
    SourceMaterial.AuthenticatedMaterials ancestry →
    ∀ (y : Position 2) (t : TileType 2 (GluePort code.Label)),
      Tile.Construction.Model.Witness.RawDemand (representation code hcode hseed)
          Tile.Construction.Encoding.GridLayout.slice
        (code.system hcode) st.1 y t →
      P ancestry y →
      ∃ (p : Position 3) (tile : TileType 3 (GluePort String)),
        Q y p ∧ (simulator code hcode hseed).CanAttach st p tile

/-- The native cube `B(y)` of target site `y`. -/
def InCube (code : CanonicalTargetCode 2) (y : Position 2) (p : Position 3) : Prop :=
  Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) p =
      Tile.Construction.Encoding.GridLayout.slice.embed y

/-- The fixed envelope `E_y`. -/
def InEnvelope (code : CanonicalTargetCode 2) (y : Position 2) (p : Position 3) : Prop :=
  p ∈ Tile.Construction.Model.Witness.demandCells (Tile.Construction.Model.Repr.blockScale
      code.tiles.length) Tile.Construction.Encoding.GridLayout.slice y

/-- OPEN, paper §2.4 (CP4 entry-present, the source analysis): with actual owner-`y` SELECT
material present, there is a move in `B(y)`. -/
def CaseEntry (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1) :
    Prop :=
  CaseHyp code hcode hseed (fun ancestry y => SelectPresent ancestry y) (InCube code)

/-- OPEN, paper §2.3 (M4-CLAIMED-PREENTRY, the source analysis): an actual claim of `y` and
no owner-`y` SELECT material give a move in `B(y)` (START/RET/CD/BGATE/LU list). -/
def CaseClaimNoEntry (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  CaseHyp code hcode hseed
    (fun ancestry y => ClaimPresent ancestry y ∧ ¬SelectPresent ancestry y) (InCube code)

/-- OPEN, paper §2.2 (CP3 unclaimed §§3–7): actual owner-`y` receiver
material (hence a HEAD) and no claim give a move in `B(y)` (intake list I(q)). -/
def CaseHeadNoClaim (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  CaseHyp code hcode hseed
    (fun ancestry y => ReceiverPresent ancestry y ∧ ¬ClaimPresent ancestry y ∧
      ¬SelectPresent ancestry y) (InCube code)

/-- OPEN, paper §2.1 (CP3 unclaimed §§2,8 and M4-NOHEAD §2): no owner-`y`
receiver material gives a move in `E_y` (the immediate HEAD at a present gate,
in `B(y)`; otherwise the first missing delivery tile, in `B(x) ∪ B(y)`). -/
def CaseNoHead (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1) :
    Prop :=
  CaseHyp code hcode hseed
    (fun ancestry y => ¬ReceiverPresent ancestry y ∧ ¬ClaimPresent ancestry y ∧
      ¬SelectPresent ancestry y) (InEnvelope code)

/-! ## 3. Assembly -/

/-- `B(y) ⊆ E_y`. -/
theorem inEnvelope_of_inCube {y : Position 2} {p : Position 3} (h : InCube code y p) :
    InEnvelope code y p :=
  Tile.Construction.Progress.DemandSupport.mem_demandCells_of_blockIndex
      Tile.Construction.Encoding.GridLayout.slice y h

/-- **Finite M4 for one code** from the four case theorems: the nested actual
state split of `docs/r5-m4-proof.md` §1 (lines 80–87) is exhaustive. -/
theorem finiteEnvelopeMoves_of_cases (entry : CaseEntry code hcode hseed)
    (claim : CaseClaimNoEntry code hcode hseed) (head : CaseHeadNoClaim code hcode hseed)
    (nohead : CaseNoHead code hcode hseed) (birth : BirthAuthentication code hcode hseed) :
    FiniteEnvelopeMoves code hcode hseed := by
  classical
  intro st hfin y t hdemand
  obtain ⟨placements,run⟩ := System.PlacementRun.exists_of_finiteProduces _ hfin
  obtain ⟨raw,ancestry,⟨materials⟩⟩ := birth st (SourceHistory.finite placements run)
  by_cases hsel : SelectPresent ancestry y
  · obtain ⟨p,tile,hp,hcan⟩ := entry st placements run raw ancestry materials y t hdemand hsel
    exact ⟨p,tile,inEnvelope_of_inCube hp,hcan⟩
  by_cases hclaim : ClaimPresent ancestry y
  · obtain ⟨p,tile,hp,hcan⟩ :=
      claim st placements run raw ancestry materials y t hdemand ⟨hclaim,hsel⟩
    exact ⟨p,tile,inEnvelope_of_inCube hp,hcan⟩
  by_cases hrecv : ReceiverPresent ancestry y
  · obtain ⟨p,tile,hp,hcan⟩ :=
      head st placements run raw ancestry materials y t hdemand ⟨hrecv,hclaim,hsel⟩
    exact ⟨p,tile,inEnvelope_of_inCube hp,hcan⟩
  · exact nohead st placements run raw ancestry materials y t hdemand ⟨hrecv,hclaim,hsel⟩

/-- The four open case theorems, under exactly the field's premises. -/
def FiniteEnvelopeCases : Prop :=
  ∀ (certificate : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Certificate),
    Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid certificate →
    Tile.Construction.Passes.Cbp.RawCbp.SourcePrefixCorrect →
        Tile.Construction.Passes.Cbp.InstalledContracts.InstalledHeaderFacts →
    Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKeyTables →
    Tile.Construction.Platform.StaticContracts.InstalledCbp.HeaderClosures →
    Tile.Construction.Platform.StaticContracts.InstalledCbp.ResidueAbsorption →
    Tile.Construction.Passes.Lift.LftCodebook.Codebook →
        Tile.Construction.Travel.RouteOK.TrvCodebook →
    ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
      (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
    BirthAuthentication code hcode hseed → CleanAndRootOwnership code hcode hseed →
    RepresentationCommitSound.CommitAttachable (representation code hcode hseed)
      Tile.Construction.Encoding.GridLayout.slice (simulator code hcode hseed) (code.system hcode) →
    CaseEntry code hcode hseed ∧ CaseClaimNoEntry code hcode hseed ∧
      CaseHeadNoClaim code hcode hseed ∧ CaseNoHead code hcode hseed

/-- The exact type of `I2Open.finite_envelope_move`, from the four case
theorems. This is a reduction, not a discharge. -/
theorem finite_envelope_move_of (h : FiniteEnvelopeCases) :
    ∀ (certificate : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Certificate),
      Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid certificate →
      Tile.Construction.Passes.Cbp.RawCbp.SourcePrefixCorrect →
          Tile.Construction.Passes.Cbp.InstalledContracts.InstalledHeaderFacts →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKeyTables →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.HeaderClosures →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.ResidueAbsorption →
      Tile.Construction.Passes.Lift.LftCodebook.Codebook →
          Tile.Construction.Travel.RouteOK.TrvCodebook →
      ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
        (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      BirthAuthentication code hcode hseed → CleanAndRootOwnership code hcode hseed →
      RepresentationCommitSound.CommitAttachable (representation code hcode hseed)
        Tile.Construction.Encoding.GridLayout.slice (simulator code hcode hseed)
            (code.system hcode) →
      FiniteEnvelopeMoves code hcode hseed := by
  intro certificate valid hsp hqc hlk hhc hra hcb htc code hcode h1 hseed hbirth hclean hcommit
  obtain ⟨entry,claim,head,nohead⟩ :=
    h certificate valid hsp hqc hlk hhc hra hcb htc code hcode h1 hseed hbirth hclean hcommit
  exact finiteEnvelopeMoves_of_cases entry claim head nohead hbirth

#print axioms SelectPresent
#print axioms ClaimPresent
#print axioms ReceiverPresent
#print axioms ReceiverPresent.head
#print axioms CaseHyp
#print axioms CaseEntry
#print axioms CaseClaimNoEntry
#print axioms CaseHeadNoClaim
#print axioms CaseNoHead
#print axioms inEnvelope_of_inCube
#print axioms finiteEnvelopeMoves_of_cases
#print axioms FiniteEnvelopeCases
#print axioms finite_envelope_move_of

end
end Tile.Construction.Progress.FiniteEnvelope
