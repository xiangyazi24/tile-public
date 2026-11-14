/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.P5TChainPrivateClass
import Tile.ATAM.FiniteRun
import Tile.ATAM.GlueLift
import Tile.ATAM.InventoryExtension
import Tile.ATAM.PrivateBondTable
import Tile.ATAM.SpatialBlock
import Tile.ATAM.System
import Tile.ATAM.Terminal
import Tile.ATAM.TranslateForcedPrefix
import Tile.Checker.FiniteSingletonRouteEffect
import Tile.Checker.FiniteSingletonRouteRegional
import Tile.Checker.IndexTree
import Tile.Checker.PhysicalBonds
import Tile.Checker.ReceiverExtension
import Tile.Checker.RouteExposedReceiverTransport
import Tile.Checker.RouteTransport
import Tile.Gadgets.Competition.PinwheelQuadrant
import Tile.Gadgets.Competition.SerialUnionFrontier
import Tile.Geometry.Direction
import Tile.Geometry.Position
import Tile.Section4.Round3.P5TOwnPlatform
import Tile.Section4.Round3.P5DiagnosticInitialMaterial
import Tile.Section4.Round3.P5LawU
import Tile.Section4.Round3.PassDriver
import Tile.Section4.Round3.PassDriverChainProbeCut
import Tile.Section4.Round3.PassDriverDeclared
import Tile.Section4.Round3.PassDriverProbe
import Tile.Section4.Round3.PassDriverProbeReset
import Tile.Section4.Round3.PassDriverRaceChecks
import Tile.Section4.Round3.PassDriverRaceGenerated
import Tile.Section4.Round3.PassDriverRaceStock
import Tile.Section4.Round3.PassDriverReturnGenerated
import Tile.Section4.Round3.PassDriverReturnInstance
import Tile.Section4.Round3.PassDriverReturnStock
import Tile.Section4.Round3.ProbeRowChain
import Tile.Section4.Round3.ProbeRowLedger
import Tile.Section4.Round3.ProbeRowReset
import Tile.Section4.Round3.ProbeRowTransport
import Tile.Section4.Round3.ProbeRowsAllCuts
import Tile.Section4.Round3.ProbeRowsRegionalComplete
import Tile.Section4.Round3.ProbeScheduleIdx
import Tile.Section4.Round3.Q6StructuralStringLo3
import Tile.Section4.Round3.Q6serGen.StockOK
import Tile.Section4.Round3.Q6serRetFrame
import Tile.Section4.Round3.R5ClaimFactsS4
import Tile.Section4.Round3.R5ExemptWorld
import Tile.Section4.Round3.R5FamNativeIntake
import Tile.Section4.Round3.R5IntakeTailConcrete
import Tile.Section4.Round3.R5IntakeTailLaws
import Tile.Section4.Round3.R5Q6NativeSpell
import Tile.Section4.Round3.R5Q6ReaderCensus
import Tile.Section4.Round3.R5SpellFaithful3
import Tile.Section4.U4.P5ForkReplacementDesign
import Tile.Section4.U4.P5SeamRepair
import Tile.Section4.U4.Race55SourcePorts
import Tile.Section4.U4.Z10BString

/-! The actual installed receiver search for a private CHAIN label reduces to
Z10B, Q6E and F frames. Eighteen catalogue schemas are excluded by their source
grammars. The three residual families remain explicit; no ownership, F absence,
source fibre singleton, or chronological route assertion is assumed here. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.P5TChainPrivatePlatform
open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open P5TChainPrivateClass (ChainCls Residual foreign_absent)
open P5TOwnPlatform (Inv InstInv OnPlatform inst)
open P5TOwnFibre (Recv turn)
open Q6ESourceLabels (Closed)
open R5Witness (R5CodeData)

/-- Appending a frozen-frame suffix preserves the private CHAIN prefix. -/
theorem framed_class (j : Fin 4) (l : String) (hl : ChainCls l) :
    ChainCls (FrozenFrames.label j l) :=
  P5TOwnStrings.HeadIn.append hl (FrozenFrames.suffix j)

/-- Exactly the three residual catalogue schemas can receive a private CHAIN
query. This is an equality of the actual receiver membership conditions. -/
theorem incoming_iff_residual {U : System 3 String} (hU : OnPlatform U)
    (u : PhysicalTile 3 String) (e : Direction 3) (m : String)
    (hu : u e = some m) (hm : ChainCls m) (x : PhysicalTile 3 String) :
    x ∈ incomingTiles U u e ↔
      (∃ j : Fin 4, x ∈ Recv (Inv.family (.z10b j)) e.opposite m) ∨
      (∃ j : Fin 4, x ∈ Recv (Inv.family (.q6e j)) e.opposite m) ∨
      (∃ j : Fin 4, x ∈ Recv (Inv.family (.f j)) e.opposite m) := by
  rw [P5TOwnPlatform.mem_incoming_iff hU u e m hu]
  constructor
  · rintro ⟨k, hx⟩
    have hk : Residual k := by
      by_contra hn
      obtain ⟨hs, hf⟩ := Family.mem_fibre.mp hx
      exact foreign_absent k hn m hm x hs e.opposite hf
    cases k <;> simp only [Residual] at hk
    case z10b j => exact Or.inl ⟨j, hx⟩
    case q6e j => exact Or.inr (Or.inl ⟨j, hx⟩)
    case f j => exact Or.inr (Or.inr ⟨j, hx⟩)
  · rintro (⟨j, hx⟩ | ⟨j, hx⟩ | ⟨j, hx⟩)
    · exact ⟨.z10b j, hx⟩
    · exact ⟨.q6e j, hx⟩
    · exact ⟨.f j, hx⟩

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData R5Platform.platform R5Platform.tileIndex code hcode)

end Tile.Section4.Round3.P5TChainPrivatePlatform
#print axioms Tile.Section4.Round3.P5TChainPrivatePlatform.incoming_iff_residual