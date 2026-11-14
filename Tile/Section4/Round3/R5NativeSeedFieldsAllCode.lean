/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5NativeSeedFields
public import Tile.Section4.Round3.R5AllCodeSeedStockCentre
public import Tile.Section4.U4.R5SeedAllFrameStockBridge

@[expose] public section


/-! Native singleton seed construction for every valid canonical target code.

Installed generator witnesses discharge both centre and productive-side stock
requirements. The package supplies only the three seed fields; it does not
assert the remaining dynamical simulation obligations.
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5NativeSeedFieldsAllCode
open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.U4

-- Transport through installed witnesses without enumerating the inventory.
attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory

/-- Every valid singleton code has a native certified seed at arbitrary scale
predecessor and decoder. Both stock arguments are derived from installed
source generators, with no frame, tile-count, or mask restriction. -/
noncomputable def nativeSeedCertified (code : CanonicalTargetCode 2)
    (hcode : code.Valid) (hseed : code.seed.length = 1) (scalePred : ℕ)
    (decoder : List (Option ℕ)) : R5NativeSeedFields.NativeSeedCertified code hcode := by
  let input := R5CodeBuilderSeedInput.ofSingleton code hseed
  refine R5NativeSeedFields.nativeSeedCertifiedOfInput code hcode input
    input.seed_eq scalePred decoder ?_ ?_
  · exact (R5AllCodeSeedStockCentre.hstockC_input (input.mask hcode)).mpr
      (R5AllCodeSeedStockCentre.hstockC (input.mask hcode))
  · exact (R5SeedAllFrameStockBridge.productiveSideKey_stock_iff_generator
      (input.mask hcode)).mpr
      (R5SeedAllFrameStockBridge.productiveSideKey_generator (input.mask hcode))

/-- The concrete native code data underlying the all-code seed certificate. -/
noncomputable def nativeSeedData (code : CanonicalTargetCode 2)
    (hcode : code.Valid) (hseed : code.seed.length = 1) (scalePred : ℕ)
    (decoder : List (Option ℕ)) :
    R5Witness.R5CodeData R5Platform.platform R5Platform.tileIndex code hcode :=
  (nativeSeedCertified code hcode hseed scalePred decoder).data

/-- The constructed certificate witnesses existence with no carried stock
hypothesis. This theorem is the proposition-level package audit target. -/
theorem nativeSeedCertified_exists (code : CanonicalTargetCode 2)
    (hcode : code.Valid) (hseed : code.seed.length = 1) (scalePred : ℕ)
    (decoder : List (Option ℕ)) :
    Nonempty (R5NativeSeedFields.NativeSeedCertified code hcode) :=
  ⟨nativeSeedCertified code hcode hseed scalePred decoder⟩

/-- The constructed native data witnesses the installed-platform data type. -/
theorem nativeSeedData_exists (code : CanonicalTargetCode 2)
    (hcode : code.Valid) (hseed : code.seed.length = 1) (scalePred : ℕ)
    (decoder : List (Option ℕ)) :
    Nonempty (R5Witness.R5CodeData R5Platform.platform R5Platform.tileIndex code hcode) :=
  ⟨nativeSeedData code hcode hseed scalePred decoder⟩

/-- The concrete all-code native seed represents the target system's seed. -/
theorem nativeSeedRepresented (code : CanonicalTargetCode 2)
    (hcode : code.Valid) (hseed : code.seed.length = 1) (scalePred : ℕ)
    (decoder : List (Option ℕ)) :
    (nativeSeedData code hcode hseed scalePred decoder).representation.represented
      Paper.GridLayout.slice
      (nativeSeedData code hcode hseed scalePred decoder).simulator.seed =
        (code.system hcode).seed :=
  (nativeSeedCertified code hcode hseed scalePred decoder).represented

/-- The concrete all-code native seed decodes at its constructed anchor. -/
theorem nativeSeedQuiescent (code : CanonicalTargetCode 2)
    (hcode : code.Valid) (hseed : code.seed.length = 1) (scalePred : ℕ)
    (decoder : List (Option ℕ)) :
    (nativeSeedData code hcode hseed scalePred decoder).representation.AnchorDecoded
      Paper.GridLayout.slice (nativeSeedData code hcode hseed scalePred decoder).anchor
      (nativeSeedData code hcode hseed scalePred decoder).simulator.seed :=
  (nativeSeedCertified code hcode hseed scalePred decoder).quiescent

/-- The concrete all-code seed state satisfies the represented block condition. -/
theorem nativeSeedBlockNear (code : CanonicalTargetCode 2)
    (hcode : code.Valid) (hseed : code.seed.length = 1) (scalePred : ℕ)
    (decoder : List (Option ℕ)) :
    System.StatewiseHolds (nativeSeedData code hcode hseed scalePred decoder).simulator
      (Tile.Section4.Rebuild.DynamicalObligations.BlockNearRepresented
        (nativeSeedData code hcode hseed scalePred decoder).representation
        Paper.GridLayout.slice (nativeSeedData code hcode hseed scalePred decoder).simulator)
      (nativeSeedData code hcode hseed scalePred decoder).simulator.seedState :=
  (nativeSeedCertified code hcode hseed scalePred decoder).blockNear

/-- The unconditional certificate supplies a seed-state block witness. The
existential binder keeps inventory evaluation out of the proposition while
retaining the exact block condition on the constructed package. -/
theorem nativeSeedBlockNear_exists (code : CanonicalTargetCode 2)
    (hcode : code.Valid) (hseed : code.seed.length = 1) (scalePred : ℕ)
    (decoder : List (Option ℕ)) :
    ∃ P : R5NativeSeedFields.NativeSeedCertified code hcode,
      System.StatewiseHolds P.data.simulator
        (Tile.Section4.Rebuild.DynamicalObligations.BlockNearRepresented
          P.data.representation Paper.GridLayout.slice P.data.simulator)
        P.data.simulator.seedState := by
  exact ⟨nativeSeedCertified code hcode hseed scalePred decoder,
    (nativeSeedCertified code hcode hseed scalePred decoder).blockNear⟩

#print axioms nativeSeedCertified
#print axioms nativeSeedData
#print axioms nativeSeedCertified_exists
#print axioms nativeSeedData_exists
#print axioms nativeSeedRepresented
#print axioms nativeSeedQuiescent
#print axioms nativeSeedBlockNear
#print axioms nativeSeedBlockNear_exists
end Tile.Section4.Round3.R5NativeSeedFieldsAllCode
