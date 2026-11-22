/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.TypedFamily
public import Tile.Construction.Passes.Fup.IdentityTiles
import all Tile.Construction.Passes.Fup.TypedFamily
import all Tile.Construction.Passes.Fup.IdentityTiles
import all Init.Prelude
import all Init.Core
import all Init.Data.Bool
import all Init.Data.Zero
import all Init.Data.Cast
import all Init.Data.Repr
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.Int.Basic
import all Init.Data.Fin.Basic
import all Init.Data.Fin.Fold
import all Init.Data.List.Basic
import all Init.Data.List.Lemmas
import all Init.Data.List.FinRange
import all Init.Data.List.OfFn
import all Init.Data.Array.Basic
import all Init.Data.Array.DecidableEq
import all Init.GetElem

@[expose] public section


/-!
# G4-c: the number of pass-`0` templates from the piece lengths

`templatesP p` is station `0`'s tiles, station `1`'s bit-dependent tiles (`tileBitDep`) and the
route's tiles, each mapped to its faces (`Tile.Construction.Passes.Fup.TypedFamily`).  So its length
is the sum of three piece lengths (`templatesP_length`, symbolic: `List.length_map`,
`List.length_append`), and `templates0.length = 876` follows by arithmetic from:

* the sheared station `0` of each parity: `142` (even) and `146` (odd) tiles (`stationL_length_*`);
* the census of station `1`'s kept tiles, those carrying a bit-dependent label: `66` (even) and `72`
  (odd) (`stationBitDep_length_*`, counted on station `1` labelled at the identity transition,
  `Tile.Construction.Passes.Fup.IdentityTiles.idStationTiles`, which reads no transition table);
* the route's five sheared blocks `TR`, `LoR true`, `WR`, `LoR false`, `HR`: `14 + 61 + 31 + 61 +
  58 = 225` tiles, the same for both parities (`routeTiles_length`; the relabelling does not change
  the length).

Each of these evaluates one parameter-free piece (one station shape, or the route blocks);
`templates0`, `fupRows` and `tileRows` are not evaluated.  The counts were read first from
`scripts/data/fup-pass0-typed.tsv` (`EStationB0` 142 rows, `EStationB1` 66 rows with a bit-dependent
label, `OStationB0` 146, `OStationB1` 72; per parity `433 = 142 + 66 + 225`, `443 = 146 + 72 +
225`). Plain file, not imported by `Tile`.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Length

open Tile.Construction.Passes.Lift.Lift1J (Parity stationL)
open Tile.Construction.Passes.Lift.Lift1RouteJ (TR LoR WR HR)
open Tile.Construction.Passes.Fup.TypedFamily (templatesP templates0 stationTiles routeTiles
    tileBitDep)
open Tile.Construction.Passes.Fup.IdentityTiles (idStationTiles stationTiles_eq)

theorem stationTiles_length (p : Parity) (b : Bool) : (stationTiles p b).length =
    (stationL p b b).length := by
  unfold stationTiles
  rw [List.length_map]

/-- **The length of the pass-`0` templates of parity `p`**, as a sum of piece lengths (no
evaluation). -/
theorem templatesP_length (p : Parity) :
    (templatesP p).length = (stationL p false false).length +
      ((stationTiles p true).filter tileBitDep).length + (routeTiles p).length := by
  unfold templatesP
  rw [List.length_map, List.length_append, List.length_append, stationTiles_length]

theorem stationL_length_even : (stationL .even false false).length = 142 := by decide +kernel

theorem stationL_length_odd : (stationL .odd false false).length = 146 := by decide +kernel

/-- Station `1`'s bit-dependent tiles at the identity transition, even parity. -/
theorem idBitDep_length_even : ((idStationTiles .even true).filter tileBitDep).length = 66 := by
  decide +kernel

/-- Station `1`'s bit-dependent tiles at the identity transition, odd parity. -/
theorem idBitDep_length_odd : ((idStationTiles .odd true).filter tileBitDep).length = 72 := by
  decide +kernel

/-- Station `1`'s tiles kept by `templatesP` (a bit-dependent label), even parity. -/
theorem stationBitDep_length_even : ((stationTiles .even true).filter tileBitDep).length = 66 := by
  rw [stationTiles_eq]
  exact idBitDep_length_even

/-- Station `1`'s tiles kept by `templatesP` (a bit-dependent label), odd parity. -/
theorem stationBitDep_length_odd : ((stationTiles .odd true).filter tileBitDep).length = 72 := by
  rw [stationTiles_eq]
  exact idBitDep_length_odd

theorem routeMoves_length : (TR ++ LoR true ++ WR ++ LoR false ++ HR).length = 225 := by
    decide +kernel

theorem routeTiles_length (p : Parity) : (routeTiles p).length = 225 := by
  unfold routeTiles
  rw [List.length_map]
  exact routeMoves_length

/-- **G4-c: the number of pass-`0` templates**, `433 + 443 = 876`, from the piece lengths. -/
theorem templates0_length : templates0.length = 876 := by
  have he := templatesP_length .even
  have ho := templatesP_length .odd
  have h1 := stationL_length_even
  have h2 := stationL_length_odd
  have h3 := stationBitDep_length_even
  have h4 := stationBitDep_length_odd
  have h5 := routeTiles_length .even
  have h6 := routeTiles_length .odd
  show (templatesP .even ++ templatesP .odd).length = 876
  rw [List.length_append]
  omega

end Tile.Construction.Passes.Fup.G4Length
