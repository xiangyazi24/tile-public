/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Native.SeedFields
public import Tile.Construction.Seed.AllCodeSeedStockCentre
public import Tile.Construction.Seed.AllFrameStockTransport

@[expose] public section


/-! Native singleton seed construction for every valid canonical target code.

Installed generator witnesses discharge both centre and productive-side stock
requirements. The package supplies only the three seed fields; it does not
assert the remaining dynamical simulation obligations.
-/
set_option autoImplicit false
namespace Tile.Construction.Native.SeedFieldsAllCode
open Tile.ATAM Tile.Geometry Tile.Simulation

-- Transport through installed witnesses without enumerating the inventory.
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory

/-- Every valid singleton code has a native certified seed at arbitrary scale
predecessor and decoder. Both stock arguments are derived from installed
source generators, with no frame, tile-count, or mask restriction. -/
noncomputable def nativeSeedCertified (code : CanonicalTargetCode 2)
    (hcode : code.Valid) (hseed : code.seed.length = 1) (scalePred : ℕ)
    (decoder : List (Option ℕ)) : Tile.Construction.Native.SeedFields.NativeSeedCertified code
        hcode := by
  let input := Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed
  refine Tile.Construction.Native.SeedFields.nativeSeedCertifiedOfInput code hcode input
    input.seed_eq scalePred decoder ?_ ?_
  · exact (Tile.Construction.Seed.AllCodeSeedStockCentre.hstockC_input (input.mask hcode)).mpr
      (Tile.Construction.Seed.AllCodeSeedStockCentre.hstockC (input.mask hcode))
  · exact (Tile.Construction.Seed.AllFrameStockTransport.productiveSideKey_stock_iff_generator
      (input.mask hcode)).mpr
      (Tile.Construction.Seed.AllFrameStockTransport.productiveSideKey_generator (input.mask hcode))

/-- The concrete native code data underlying the all-code seed certificate. -/
noncomputable def nativeSeedData (code : CanonicalTargetCode 2)
    (hcode : code.Valid) (hseed : code.seed.length = 1) (scalePred : ℕ)
    (decoder : List (Option ℕ)) :
    Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
        Tile.Construction.Platform.TileNumbering.tileIndex code hcode :=
  (nativeSeedCertified code hcode hseed scalePred decoder).data

#print axioms nativeSeedCertified
#print axioms nativeSeedData
end Tile.Construction.Native.SeedFieldsAllCode
