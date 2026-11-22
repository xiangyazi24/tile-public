/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.CapA_Thm61
import Tile.MW17.Thm_MW17_ten
import Tile.MW17.Theorems.CapA_of_GB4
import Tile.MW17.Theorems.REP_Lemma58
import Tile.MW17.Lemmas.RepKey
import Tile.MW17.Lemmas.RepLemma58
import Tile.MW17.Lemmas.ClaimU
import Tile.MW17.Lemmas.CurveKit
import Tile.MW17.Lemmas.DLastContact
import Tile.MW17.Lemmas.DSplice
import Tile.MW17.Lemmas.Escape
import Tile.MW17.Lemmas.F11Pump
import Tile.MW17.Lemmas.F12Stop
import Tile.MW17.Lemmas.F9PUFinite
import Tile.MW17.Lemmas.F11Vis
import Tile.MW17.Lemmas.F12Turns
import Tile.MW17.Lemmas.F12LeafP4
import Tile.MW17.Lemmas.F12StopB
import Tile.MW17.Lemmas.F12LeafP8
import Tile.MW17.Lemmas.F12LeafP9
import Tile.MW17.Lemmas.F12Search
import Tile.MW17.Lemmas.F13Records
import Tile.MW17.Lemmas.GrowsProduced
import Tile.MW17.Lemmas.LowTerminal
import Tile.MW17.Lemmas.NoHighExtension
import Tile.MW17.Lemmas.PlanarToolkit
import Tile.MW17.Lemmas.Profile
import Tile.MW17.Lemmas.Record
import Tile.MW17.Lemmas.SP
import Tile.MW17.Lemmas.SeedBelow
import Tile.MW17.Lemmas.StopGeo
import Tile.MW17.Lemmas.SPrep
import Tile.MW17.Lemmas.SKey
import Tile.MW17.Lemmas.SStmt
import Tile.MW17.Lemmas.CombStmt
import Tile.MW17.Lemmas.SOrient
import Tile.MW17.Lemmas.SSetup
import Tile.MW17.Lemmas.SCase1
import Tile.MW17.Lemmas.SCase2
import Tile.MW17.Lemmas.LemmaS
import Tile.MW17.Lemmas.LemmaN
import Tile.MW17.Lemmas.ReplayOk
import Tile.MW17.Lemmas.TEscape
import Tile.MW17.Lemmas.LemmaT
import Tile.MW17.Lemmas.Combination
import Tile.MW17.Lemmas.CombInst
import Tile.MW17.Definitions.Def_MW17_shape
import Tile.MW17.Lemmas.ShapeFacts
import Tile.MW17.Lemmas.ScanRight
import Tile.MW17.Lemmas.Thm12Derive
import Tile.MW17.Lemmas.Sec7A
import Tile.MW17.Lemmas.Sec7B
import Tile.MW17.Lemmas.Sec7C1
import Tile.MW17.Lemmas.Sec7C2
import Tile.MW17.Lemmas.Sec7D
import Tile.MW17.Lemmas.Sec7D2
import Tile.MW17.Lemmas.Sec7E1
import Tile.MW17.Lemmas.Sec7E2
import Tile.MW17.Lemmas.Sec7E3
import Tile.MW17.Lemmas.Sec7F
import Tile.MW17.Lemmas.ShapeFactsOfEP
import Tile.MW17.Lemmas.TermShape
import Tile.MW17.Lemmas.Thm61Core
import Tile.MW17.Lemmas.CapB
import Tile.MW17.Lemmas.GB4Proof
import Tile.MW17.CapB_Thm11
import Tile.MW17.GB4_Section6
import Tile.MW17.Thm_MW17_shape
import Tile.MW17.Lemmas.CovA2
import Tile.MW17.Lemmas.Cov510
import Tile.MW17.Lemmas.CovS6
import Tile.MW17.Lemmas.Cov52
import Tile.MW17.Lemmas.Cov510S
import Tile.MW17.Lemmas.Cov510L
import Tile.MW17.Thm_MW17_thm12
import Tile.MW17.Lemmas.TypedToList
import Tile.Simulation.Zone
import Tile.Geometry.Planar.Turn
import Tile.Witness.FlippedL.Table
import Tile.Witness.FlippedL.Frontier
import Tile.Witness.FlippedL.Production
import Tile.Witness.FlippedL.Terminal
import Tile.MW17.Setup
import Tile.ATAM.Paths.Typed
import Tile.ATAM.Paths.Anchored
import Tile.ATAM.Paths.Compatible
import Tile.ATAM.Paths.Splice
import Tile.Geometry.Planar.Lattice
import Tile.Geometry.WalkConstancy
import Tile.Geometry.Planar.CycleParity
import Tile.Geometry.LatticePath
import Tile.Geometry.Planar.Visibility
import Tile.MW17.Successful
import Tile.MW17.Terminal
import Tile.Geometry.Planar.Polygon
import Tile.MW17.PumpVisibility
import Tile.ATAM.Paths.Pump
import Tile.MW17.Visibility
import Tile.ATAM.Paths.Priority
import Tile.MW17.Branch
import Tile.MW17.Order
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# MW17Closure: root of the MW17 thm_6_1 closure

Imports the statement `CapA_Thm61` (`MW17.thm_6_1`, the repaired shape form at `10 |U|`) and every
node module of the formalization (drafts/, port/, port-f/), so that `lake build` compiles all of
them. Generated sources live under `src/` (see scripts/materialize.sh); this file is
`MW17Closure.lean.txt` in the repository.
-/
