/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Family.Select
public import Tile.Construction.Select.BF1eCertificate
public import Tile.Construction.Select.BF2eCertificate
public import Tile.Construction.Select.BF3eCertificate
public import Tile.Construction.Select.BF1oCertificate
public import Tile.Construction.Select.BF2oCertificate
public import Tile.Construction.Select.BF3oCertificate

@[expose] public section


/-!
# The SELECT leaves of one parity share one stock

The SELECT data of sides `1`, `2`, `3` are the side-`0` data of the same parity (`BF.data`
for parity `e`, `BF0o.data` for parity `o`) with their own machine tables
(`BF{d}e.data_eq`, `BF{d}o.data_eq`, from the generated certificates), and changing the
machine tables leaves the stock alone (`Data.withTable_slots`, `Data.withTable_extras`).  So
the station shapes and the extras of `evenData i` are those of `BF.data`, and those of
`oddData i` are those of `BF0o.data`, for every side `i`.  A check that reads only these
fields is decided once per parity, on the side-`0` data.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.Select

theorem BF1e.slots_eq : BF1e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF1e.data_eq).trans (Data.withTable_slots _ _ _)
theorem BF2e.slots_eq : BF2e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF2e.data_eq).trans (Data.withTable_slots _ _ _)
theorem BF3e.slots_eq : BF3e.data.slots = BF.data.slots :=
  (congrArg Data.slots BF3e.data_eq).trans (Data.withTable_slots _ _ _)
theorem BF1o.slots_eq : BF1o.data.slots = BF0o.data.slots :=
  (congrArg Data.slots BF1o.data_eq).trans (Data.withTable_slots _ _ _)
theorem BF2o.slots_eq : BF2o.data.slots = BF0o.data.slots :=
  (congrArg Data.slots BF2o.data_eq).trans (Data.withTable_slots _ _ _)
theorem BF3o.slots_eq : BF3o.data.slots = BF0o.data.slots :=
  (congrArg Data.slots BF3o.data_eq).trans (Data.withTable_slots _ _ _)

theorem BF1e.extras_eq : BF1e.data.extras = BF.data.extras :=
  (congrArg Data.extras BF1e.data_eq).trans (Data.withTable_extras _ _ _)
theorem BF2e.extras_eq : BF2e.data.extras = BF.data.extras :=
  (congrArg Data.extras BF2e.data_eq).trans (Data.withTable_extras _ _ _)
theorem BF3e.extras_eq : BF3e.data.extras = BF.data.extras :=
  (congrArg Data.extras BF3e.data_eq).trans (Data.withTable_extras _ _ _)

end Tile.Construction.Select.Select

namespace Tile.Construction.Family.Select

open Tile.Construction.Select.Select

theorem evenData_slots : ∀ i : Fin 4, (evenData i).slots = BF.data.slots
  | 0 => rfl
  | 1 => BF1e.slots_eq
  | 2 => BF2e.slots_eq
  | 3 => BF3e.slots_eq

theorem evenData_extras : ∀ i : Fin 4, (evenData i).extras = BF.data.extras
  | 0 => rfl
  | 1 => BF1e.extras_eq
  | 2 => BF2e.extras_eq
  | 3 => BF3e.extras_eq

theorem oddData_slots : ∀ i : Fin 4, (oddData i).slots = BF0o.data.slots
  | 0 => rfl
  | 1 => BF1o.slots_eq
  | 2 => BF2o.slots_eq
  | 3 => BF3o.slots_eq

end Tile.Construction.Family.Select

#print axioms Tile.Construction.Family.Select.evenData_slots
#print axioms Tile.Construction.Family.Select.evenData_extras
#print axioms Tile.Construction.Family.Select.oddData_slots
