/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5AlignChain
public import Tile.Section4.Round3.R5GateFibre4
public import Tile.Section4.Round3.R5OutRimBlank
public import Tile.Section4.Round3.R5SelectShapeFacts
public import Tile.Section4.Round3.R5StrongSelected2
public import Tile.Section4.Round3.R5ChainTemplatesAll
public import Tile.Section4.Round3.R5CdCoherence
public import Tile.Section4.Round3.R5Q6NativeSpell

@[expose] public section

-- Local prerequisite explicitly supplied by the source analysis; not present at the pin.

/-!
Pin: a449820bf4165d5ff23236d9a8c2258c0997b61f.
All source paths below are relative to Tile/Section4/Round3/.

Source interfaces:
* R5ResidualsAssembly2.lean:263-317: Asm2Data and its projections.
* R5FamNative.lean:113-168: OutHyps, FamNativeHyps, OutHyps.chain.
  `chain` is derived from nine pieces; it is not an OutHyps record field.
* R5ResidualsAssembly4.lean:65-100: LawTables and lawsOf.
* R5SelSlotsPinned.lean:201-218: lawsX_of_tables' (no slot-floor premise).
* R5WinnerOccurs.lean:378-404: LaunchChain, launchChain_of_forkLaunch.
* R5SeedFreeData.lean:57-81: selIdleNative, dIdleNative.
* R5ChainTemplatesAll.lean:91-106: genBoxes, chainTemplates.
* R5CentreFacts.lean:269-287: dispZoneH_of_box.

Restatement boundary:
1. atSide is a literal adapter for a consumer LOCAL to one intake side.
   legacy selects side zero only to reuse objects that IGNORE the fP field.
2. An old all-side IntakeTailIsConcrete / IntakeTailOccurs premise cannot
   be recovered by selecting side zero. Use IntakeTailOccursS instead;
   R5SelSlotsPinned already supplies the side-indexed winner/centre chain.
   R5ResidualsAssembly2.centreTransaction / world_step_asm2 and any retained
   old uniform-fP board wrappers must use that side-indexed chain, or be
   restated. The unchanged low-level tailC still takes one renderer.
3. The original LawTables.fC fixes fCS, not fCS'. Rather than pretending
   these are equal at the raw base renderer, insert the KONN patch INSIDE
   fCS. Then the existing lawsOf applies at the patched base renderer.

No inhabitant of NativeContracts, native OUT certificate, or native
pulled-back dispatch certificate is asserted by this module. No old
OutConcreteL, LegD, or direct-world nonzero-side Conditions is assumed.
-/

set_option autoImplicit false
set_option quotPrecheck false

namespace Tile.Section4.Round3.R5NativeBoardS

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.FiniteSingletonTrace (PhysicalTile)
open Tile.ATAM.R5Service (Macro Side Cell Tile3)
open Tile.Section4.U4 (R5Platform.platform R5Platform.tileIndex)
open Tile.Section4.U4.CDprimeStructural (Port sourceFaces)
open Tile.Section4.Round3.R5Witness (R5CodeData)
open Tile.Section4.Round3.R5NativeKeysClaims (nD)
open Tile.Section4.Round3.R5PayloadScale (r5C r5M)
open Tile.Section4.Round3.R5ServiceInstallLayout (Payload opp)
open Tile.Section4.Round3.R5ChainFootprint (ChainTemplates)

noncomputable section

abbrev CTile := PhysicalTile 3 Port
abbrev CMap := Side → CTile → Tile3 String
abbrev PTile := P5LawU.PTile
abbrev RetMask := Side → PassDriverReturnGenerated.PhysicalTile → Direction 3 → Prop

/-! 1. The side-indexed board tuple. -/

namespace Asm2DataS

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

end Asm2DataS

/-! 2. KONN repair, preserving the existing c0 and gate overrides. -/

/-- The actual RET KONN tile, not its one-face C'/D' reference stand-in. -/
def nativeKonn (s : Side) : Tile3 String :=
  R5RetResidue.fS 2 s
    (PassDriverReturnGenerated.inventoryTileAt R5CdNativeJ.konnR.row)

def konnPatch (s : Side) (g : CTile → Tile3 String) (t : CTile) : Tile3 String := by
  classical
  exact if t = R5CdNativeJ.konnTile then nativeKonn s else g t

/-- Place the KONN patch in the fallback of fCS, not over its c0/gate pins. -/
def fCS' (s : Side) (g : CTile → Tile3 String) : CTile → Tile3 String :=
  R5GateFibre3.fCS s (konnPatch s g)

def nativeCd : CMap := fun s => fCS' s (R5CdCoherence.spellCD 2 s)

private theorem konn_ne_c0 : R5CdNativeJ.konnTile ≠ sourceFaces (.c 0) := by
  intro h
  have he := congrFun h Tile.Section4.U4.CDprimeStructural.xp
  change none = some Port.konn at he
  cases he

private theorem konn_ne_gate : R5CdNativeJ.konnTile ≠ R5CdNativeJ.gateTile := by
  intro h
  have he := congrFun h Tile.Section4.U4.CDprimeStructural.xm
  change some Port.konn = none at he
  cases he

theorem fCS'_konn (s : Side) (g : CTile → Tile3 String) :
    fCS' s g R5CdNativeJ.konnTile = nativeKonn s := by
  classical
  simp [fCS', R5GateFibre3.fCS, konnPatch, konn_ne_c0, konn_ne_gate]

/-- Exactly the remaining RET/CD/gate fields of the committed table package.
The renderer is fixed here; no completed SelLaws value is an input. -/
structure NativeCDContracts (Xe : RetMask) : Prop where
  xSafe : ∀ s, R5RetNativeJ.RetXSafe (Xe s)
  retRel : ∀ s, R5GateFibre4.RetSpellRel s
  retInst : ∀ s, R5GateFibre4.RetInstalled s (Xe s)
  retOwn : ∀ s, R5GateFibre4.RetOwned s (Xe s)
  cdRel : ∀ s, R5GateFibre4.CdSpellRel s (nativeCd s)
  cdInst : ∀ s, R5GateFibre4.CdInstalled (nativeCd s)
  cdOwn : ∀ s, R5GateFibre4.CdOwned s (nativeCd s)
  gate : ∀ s, R5GateFibre4.GateLaunchSide s

/-! 3. Native zone choices and actual rigid transport. -/

/-- A fixed safe dispatch zone: the native cube minus the centre box.
This is a zone CHOICE. Coverage of the pending dispatch run is a contract. -/
def nativeDispBox (n : ℕ) (p : ScaleR5.Pt) : Prop :=
  RetentionR5Commit.InCube (ReprR5.halfScale n) p ∧ ¬ R5ZoneTable.C7Box p

def nativeDispZone (n : ℕ) (b : Macro) : Set Cell :=
  R5ZoneTable.dispZone n b (nativeDispBox n)

/-! 4. The pending repaired OUT producer's exact nine-piece interface. -/

section Out

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}

namespace OutBody

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {D : R5CodeData Tile.Section4.U4.R5Platform.platform Tile.Section4.U4.R5Platform.tileIndex code hcode}

end OutBody
end Out

/-! 5. Contracts, then the constructor. -/

section Native

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)
  (hseed : code.seed.length = 1) (scalePred : ℕ) (decoder : List (Option ℕ))

local notation "D₀" => nD code hcode hseed scalePred decoder
local notation "sel₀" => nativeSelT code hcode hseed scalePred decoder 2
local notation "DA" => DArgs code hcode hseed scalePred decoder

namespace NativeContracts

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1} {scalePred : ℕ} {decoder : List (Option ℕ)}

end NativeContracts



/-! 6. Installation equations and the original consumer bridges. -/

end Native

/-!
Remaining migration, not an inhabitance claim:

* Existing fP-independent famX/modelX/codecX/dwX/RestX and their proofs may
  receive Asm2DataS.legacy X. No physical family is modified by that adapter.
* Existing one-lane tailP5/tailC/probeWrites_of_placed consumers receive
  Asm2DataS.fP X s. NativeTail and NativeTailNeed already accept the full
  side-indexed map, as do IntakeTailOccursS and the primed centre chain in
  R5SelSlotsPinned. Do not reintroduce the old all-side uniform premise.
* A retained R5ClaimFactsS4.winner_writes4 or the old assembly-2 centre/step
  wrappers must be restated with IntakeTailOccursS and a per-lane fP s.
  R5ResidualsAssembly4.CentreFacts4 currently fixes fPN directly; its native
  path can be reused on legacy X, because native_fP identifies that map.
* NativeIntakeLaw.Conditions, out, dispatchPB, tipFibre, and the eight
  NativeCDContracts fields remain real obligations. outWindow (the bay
  footprint `footT` form) and dispatchWindow are the only additional geometry used here; the
  former OutZoneH form of outWindow is false at the intended frame
  (`R5OutWindowGate.window_not_outZone`). Choosing Zi does not prove IntakeZoneH.
  Linking forkAtS to the executed fork remains part of the pending physical
  dispatch/launch supplier, not LaunchChain.
* fCS'_konn proves the KONN assignment only. It does not certify the other
  CD spellings; the cdRel/cdInst/cdOwn fields intentionally remain explicit.
-/

end
end Tile.Section4.Round3.R5NativeBoardS

-- END ANSWER the source analysis 2cb147ab
