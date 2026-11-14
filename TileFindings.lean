/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
-- Small Lean counterexamples to printed statements, the negative-result modules they sit beside, and the
-- finite-or-omega Window Movie Lemma (Lemma 3.3) and Corollary 3.4 with their omega example.
import Tile.Negative.ThreeD.Capstone
import Tile.Movies.Counterexamples.TranslatedSeed
import Tile.Movies.Counterexamples.TranslatedSeedBoundary
import Tile.Movies.SeededGeneral
import Tile.Movies.BondGeneral
import Tile.Movies.SeededBondGeneral
import Tile.Movies.OmegaExample
import Tile.Negative.Counterexamples.WestBypass
import Tile.Negative.SelectionReplay
import Tile.Negative.Capstone2D
import Tile.Negative.Universality2D
import Tile.Negative.Universality3D

-- Complete paper modules and kernel fixtures accepted for the three-paper integration.
import Tile.Geometry.RealPlane.Join
import Tile.Geometry.RealPlane.PolyPath
import Tile.MRW20.BindingPath
import Tile.MRW20.CaseA
import Tile.MRW20.CaseAExamples
import Tile.MRW20.CaseB
import Tile.MRW20.CaseBReset
import Tile.MRW20.ClaimR
import Tile.MRW20.Confinement
import Tile.MRW20.Cor44
import Tile.MRW20.Corollary12
import Tile.MRW20.Corollary12Examples
import Tile.MRW20.Corollary12Headline
import Tile.MRW20.Corollary12Omega
import Tile.MRW20.Count.Capacity
import Tile.MRW20.Count.Cone
import Tile.MRW20.Count.Recurrence
import Tile.MRW20.Definitions
import Tile.MRW20.Dominant
import Tile.MRW20.EastSpans
import Tile.MRW20.Errata.LemmaB1
import Tile.MRW20.Errata.ProofSteps
import Tile.MRW20.Errata.ProofStepsB
import Tile.Negative.PrintedErrata
import Tile.Geometry.WindowCutSet
import Tile.MRW20.ErrataExamples
import Tile.MRW20.Headline
import Tile.MRW20.InductionExamples
import Tile.MRW20.Init
import Tile.MRW20.InitBridge
import Tile.MRW20.JK
import Tile.MRW20.Main
import Tile.MRW20.RegionD
import Tile.MRW20.ResetClaimR
import Tile.MRW20.ResetClaimRExamples
import Tile.MRW20.ResetCut
import Tile.MRW20.ResetInit
import Tile.MRW20.Route.Candidate
import Tile.MRW20.Route.CandidateExamples
import Tile.MRW20.Route.ContactCut
import Tile.MRW20.Route.Contacts
import Tile.MRW20.Route.ContactsExamples
import Tile.MRW20.Route.Selector
import Tile.MRW20.Route.SelectorExamples
import Tile.MRW20.RouteRegion
import Tile.MRW20.RouteRegionCut
import Tile.MRW20.RouteRegionDeparture
import Tile.MRW20.RouteRegionExchange
import Tile.MRW20.RouteRegionExcursion
import Tile.MRW20.RouteRegionReturn
import Tile.MRW20.RouteRegionSplice
import Tile.MRW20.Sec4Examples
import Tile.MRW20.Shield
import Tile.MRW20.ShieldConflict
import Tile.MRW20.ShieldExamples
import Tile.MRW20.ShieldInduction
import Tile.MRW20.ShieldLemmaFull
import Tile.MRW20.ShieldLemmaFullExamples
import Tile.MRW20.ShieldLemmaProof
import Tile.MRW20.SideRegion
import Tile.MRW20.SideTransport
import Tile.MRW20.Sides
import Tile.MRW20.SpanShield
import Tile.MRW20.Spans
import Tile.MRW20.Special
import Tile.MRW20.Theorem11
import Tile.MRW20.Theorem46
import Tile.MRW20.Transport
import Tile.MRW20.TwoWay
import Tile.MRW20.TwoWayExamples
import Tile.MRW20.Visibility
import Tile.MRW20.VisibleEast
import Tile.MRW20.WestGlues
import Tile.MRW20.Workspace
import Tile.MRW20.WorkspaceExamples
import Tile.MW17.Branch
import Tile.MW17.Frame
import Tile.MW17.FrameExamples
import Tile.MW17.Order
import Tile.MW17.PumpVisibility
import Tile.MW17.Setup
import Tile.MW17.Successful
import Tile.MW17.Terminal
import Tile.MW17.Visibility
import Tile.TwoHAM.Basic
import Tile.External.Schoenflies
import Tile.Geometry.RealPlane.AppendixBClosure
import Tile.Geometry.RealPlane.ClosedCurveJordan
import Tile.Geometry.RealPlane.CurveOps
import Tile.MRW20.Claim315Full
import Tile.MRW20.CoveragePackaging
import Tile.MRW20.RayPriority
import Tile.MRW20.RealClaim313
import Tile.MRW20.Section4Public
import Tile.MRW20.Section4Unconditional
import Tile.MW17.Errata.Corollary56

-- Local source-atom evidence retained against pruning.
import Tile.Section4.Paper.ErrataEvidence

-- the accepted build final: paper counterparts, printed-form errata and the strengthened MW17 closure.
import Tile.MRW20.RealAuxCurves
import Tile.Geometry.RealPlane.AppendixBGeneral
import Tile.MW17.Errata.ProofSteps
import Tile.MW17.Errata.Lemma55Typed
import Tile.MW17.Errata.Lemma55Aux
import Tile.MW17.Errata.SeedFuzz
import Tile.MW17.Errata.Lemma55
import Tile.MW17.Errata.Thm61Shape
import Tile.Negative.PaperInterfaces
import Tile.MW17.Errata.LatentRail
import Tile.MW17.Errata.Thm12Printed
import Tile.MW17.Errata.ShapePremiseWitness
import Tile.MW17.Errata.SeedCleanNecessary
import Tile.MW17.Closure
