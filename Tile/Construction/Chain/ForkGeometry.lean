/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Tower.PredCell
import Tile.Construction.Chain.Render
import Tile.Construction.Intake.Chain
import Tile.Construction.Chain.Data

/-!
# Original CHAIN indices and strict source prefixes

Every global index is decomposed in the original piece list, retaining its
full move and exact ordinal. Prefix statements apply to that same index.
These are the indexing adapters needed by the CHAIN fork-blocker proof.
-/

set_option autoImplicit false
namespace Tile.Construction.Chain.ForkGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0
open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial
open Tile.Construction.Prefix.ProbeTailDrivers (pmS routeS)

variable {code : CanonicalTargetCode 2}

/-- The original strict source prefix is already part of this same role's
blocked set; no independent occupancy or material assumption is used. -/
theorem prior_mem_Blk {hcode : code.Valid} {hseed : code.seed.length = 1}
    (context : ReceiverContext code) (index : Fin context.chainMoves.length)
    (point : Position 3)
    (prior : point ∈ (context.chainMoves.take index.val).map Prod.fst) :
    point ∈ (AuthSource.receiver context (.chain index) : AuthSource code hcode hseed).Blk := by
  simp only [AuthSource.Blk, AuthSource.prior,
    Tile.Construction.Tower.PredCell.receiverPrior, Tile.Construction.Tower.PredCell.cellsBefore,
    List.mem_cons, List.mem_append]
  exact Or.inr (Or.inr prior)


open Tile.Construction.Chain.Chain

#check @prior_mem_Blk
#print axioms prior_mem_Blk

end Tile.Construction.Chain.ForkGeometry
