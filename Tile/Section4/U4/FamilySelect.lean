/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.CBPElbow
public import Tile.Section4.U4.FamilySelectSpelling
public import Tile.Section4.U4.FamilySelectKeyedRouteStructural
public import Tile.Section4.U4.FrozenFrames

@[expose] public section


/-!
# Symbolic SELECT/BF station families for the U4 inventory

The native family joins the even station stock, the elbowed odd station stock,
and the keyed-return routes at station counts one through five. The four
route heads already present among the station extras are selected out. The
parity-tagged structured labels are spelled by the BF generator's class map;
the spelling identifies parity-shared physical wires. The actual even b-gate
is excluded because the platform's BGATE family replaces it. In particular,
the `bterm` keyed-return head remains present.

The generated route table remains available through `cbpFamily`. The installed
String family uses the independent keyed-route constructor. Equality between
those route presentations, and the full physical stock cardinality, still await
kernel certificates; the Python census number is not stated as a Lean theorem.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.FamilySelect

open Tile.ATAM Tile.Section4.Round3.PassDriverSelect

/-- The source data selected by the four sides. -/
def evenData : Fin 4 → Data
  | 0 => BF.data
  | 1 => BF1e.data
  | 2 => BF2e.data
  | 3 => BF3e.data

def oddData : Fin 4 → Data
  | 0 => BF0o.data
  | 1 => BF1o.data
  | 2 => BF2o.data
  | 3 => BF3o.data

theorem cbp_data (d : Fin 4) :
    CBPElbow.cbp d = CBPElbow.cbpFamily (evenData d) (oddData d) := by
  fin_cases d <;> rfl

/-- Retained station and elbow stock, spelled by the existing source renderer. -/
def stationStringFamily (d : Fin 4) : Family String :=
  (CBPElbow.cbp d).lift (FamilySelectSpelling.spell d)

/-- Source-spelled stations together with the structural keyed-return supplement. -/
def stringFamily (d : Fin 4) : Family String :=
  (stationStringFamily d).union
    (FamilySelectKeyedRouteStructural.stringFamily d)

/-- Spell a framed label using `design-round3/TRAVEL/fam.py`'s `shift` rule.
The native CBP alphabet has no outer frame suffix, so frame zero is plain. -/
def frameSpell (d : Fin 4) (lf : CBPElbow.CL) : String :=
  let s := FamilySelectSpelling.spell d lf.1
  if lf.2.val = 0 then s else s ++ "@F" ++ toString lf.2.val

/-- The recipe-framed structural SELECT/BF family over string labels. -/
def physicalFamily (d : Fin 4) : Family String :=
  FrozenFrames.family (CBPElbow.cbpFrameIndex d) (stringFamily d)

/-- Physical stock is the fixed-frame image of the source String union. -/
theorem stock_physicalFamily (d : Fin 4) :
    (physicalFamily d).stock =
      (stringFamily d).stock.image
        (FrozenFrames.tile (CBPElbow.cbpFrameIndex d)) :=
  FrozenFrames.stock_family _ _

end Tile.Section4.U4.FamilySelect

#print axioms Tile.Section4.U4.FamilySelect.stringFamily
#print axioms Tile.Section4.U4.FamilySelect.physicalFamily
#print axioms Tile.Section4.U4.FamilySelect.stock_physicalFamily
