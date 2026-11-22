/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Lift.ProbeGeometry
public import Tile.Construction.Probe.Lu

@[expose] public section


set_option autoImplicit false
namespace Tile.Construction.Passes.Lift.ProbeNumericGeometry
open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Probe.Lu (sourceParity)
open Tile.Construction.Passes.Lift.ProbeGeometry (shape)

/-- The original template selector records only parity/read/emitted flags.
This checks the defining constructor clauses, not tiles or inventory rows. -/
theorem pgeoOf_flags (p : Tile.Construction.Prefix.Q6serGen.Parity)
    (s : Tile.Construction.Prefix.Q6serGen.PState) (b : Bool) :
    Tile.Construction.Prefix.Q6serGen.pgeoOf p s b = shape (sourceParity p) b
        (Tile.Construction.Prefix.Q6serGen.pdelta s b).1 := by
  cases p <;> cases s <;> cases b <;> rfl

/-- The unchanged numeric localMoves has the entire selected coordinate list.
The ordinal constructor clauses supply the zip-length equality. -/
theorem numeric_positions (p : Tile.Construction.Prefix.Q6serGen.Parity)
    (s : Tile.Construction.Prefix.Q6serGen.PState) (b : Bool) :
    (Tile.Construction.Probe.Probe.localMoves p s b).map Prod.fst =
      Tile.Construction.Prefix.Q6serGen.pgeom (shape (sourceParity p) b
          (Tile.Construction.Prefix.Q6serGen.pdelta s b).1) := by
  rw [Tile.Construction.Probe.Probe.localMoves_fst, Tile.Construction.Prefix.Q6serGen.ptemplate,
    List.map_fst_zip (le_of_eq (Tile.Construction.Prefix.Q6serGen.plen_ok p s b)),
    pgeoOf_flags]

#print axioms pgeoOf_flags
#print axioms numeric_positions
end Tile.Construction.Passes.Lift.ProbeNumericGeometry
