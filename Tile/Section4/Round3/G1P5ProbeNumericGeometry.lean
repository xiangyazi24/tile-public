/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.G1P5ProbeGeometry
public import Tile.Section4.Round3.ProbeLu

@[expose] public section


set_option autoImplicit false
namespace Tile.Section4.Round3.G1P5ProbeNumericGeometry
open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open ProbeLu (sourceParity)
open G1P5ProbeGeometry (shape)

/-- The original template selector records only parity/read/emitted flags.
This checks the defining constructor clauses, not tiles or inventory rows. -/
theorem pgeoOf_flags (p : Q6serGen.Parity) (s : Q6serGen.PState) (b : Bool) :
    Q6serGen.pgeoOf p s b = shape (sourceParity p) b (Q6serGen.pdelta s b).1 := by
  cases p <;> cases s <;> cases b <;> rfl

/-- The unchanged numeric localMoves has the entire selected coordinate list.
The ordinal constructor clauses supply the zip-length equality. -/
theorem numeric_positions (p : Q6serGen.Parity) (s : Q6serGen.PState) (b : Bool) :
    (PassDriverProbe.localMoves p s b).map Prod.fst =
      Q6serGen.pgeom (shape (sourceParity p) b (Q6serGen.pdelta s b).1) := by
  rw [PassDriverProbe.localMoves_fst, Q6serGen.ptemplate,
    List.map_fst_zip (le_of_eq (Q6serGen.plen_ok p s b)),
    pgeoOf_flags]

#print axioms pgeoOf_flags
#print axioms numeric_positions
end Tile.Section4.Round3.G1P5ProbeNumericGeometry
