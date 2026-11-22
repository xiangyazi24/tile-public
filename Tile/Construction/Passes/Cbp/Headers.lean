/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Cbp.Residue
public import Tile.Construction.Take.PrimeRecognition
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Race.Generated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Passes.Tdn.KCells
import Tile.Checker.FiniteSeedCertificate
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Tile.Construction.Seed.ColumnsTdnGenerated
import all Tile.Construction.Family.OriginEProbeData
import all Tile.Construction.Prefix.EvenLabelData

@[expose] public section


/-! C5 on the installed CBP quotient. Every named TAKE row has a reachable
raw preimage; the actual raw stage/effect forces its origin to be SELECT.
Only four fixed option rows and their six names are inspected. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Cbp.Headers
open Tile.Construction.Select.Select
open Tile.Construction.Passes.Cbp.RawCbp
open Tile.Construction.Passes.Out.OutgoingSource (cbpData)
open Tile.Construction.Platform.StaticContracts
open Tile.Construction.Passes.Cbp.Residue (even_treeOK nameFromPositive_some)

/-- These optional names project the existing common array, without
constructing a second state numbering or computing a header closure. -/
theorem name_q0 : InstalledCbp.name 4 = some (.q 0) := by
  rw [InstalledCbp.name,← Tile.Construction.Select.PrefixNames.fastName_eq]
  rfl

theorem name_q1 : InstalledCbp.name 5 = some (.q 1) := by
  rw [InstalledCbp.name,← Tile.Construction.Select.PrefixNames.fastName_eq]
  exact nameFromPositive_some Tile.Construction.Family.SelectSpelling.stationPositiveQOrder 5 0
    (by decide) (by decide +kernel)

theorem name_q1666 : InstalledCbp.name 745 = some (.q 1666) := by
  rw [InstalledCbp.name,← Tile.Construction.Select.PrefixNames.fastName_eq]
  exact nameFromPositive_some Tile.Construction.Family.SelectSpelling.stationPositiveQOrder 745 1665
    (by decide) (by decide +kernel)

theorem name_q2357 : InstalledCbp.name 1513 = some (.q 2357) := by
  rw [InstalledCbp.name,← Tile.Construction.Select.PrefixNames.fastName_eq]
  exact nameFromPositive_some Tile.Construction.Family.SelectSpelling.stationPositiveQOrder 1513
      2356
    (by decide) (by decide +kernel)

theorem name_q2282 : InstalledCbp.name 1430 = some (.q 2282) := by
  rw [InstalledCbp.name,← Tile.Construction.Select.PrefixNames.fastName_eq]
  exact nameFromPositive_some Tile.Construction.Family.SelectSpelling.stationPositiveQOrder 1430
      2281
    (by decide) (by decide +kernel)

theorem name_q1046 : InstalledCbp.name 58 = some (.q 1046) := by
  rw [InstalledCbp.name,← Tile.Construction.Select.PrefixNames.fastName_eq]
  exact nameFromPositive_some Tile.Construction.Family.SelectSpelling.stationPositiveQOrder 58 1045
    (by decide) (by decide +kernel)

#print axioms name_q0
#print axioms name_q1
#print axioms name_q1666
#print axioms name_q2357
#print axioms name_q2282
#print axioms name_q1046
end Tile.Construction.Passes.Cbp.Headers
