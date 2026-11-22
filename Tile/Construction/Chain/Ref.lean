/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Chain.ProbeTailNonblankFaces
import Tile.Construction.Intake.ProbeTailApexWriteSeparation
import Tile.Construction.Family.CodebookPremisesProved
import Tile.Construction.Native.BoardS

set_option autoImplicit false

namespace Tile.Construction.Chain.Ref

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (yp zp)
open Tile.ATAM.R5Service (Side)
open Tile.Construction.Prefix.Q6serGen (Label CKind chainTmpl)
open Tile.Construction.Probe.ScheduleIdx (IdxEntry entryIdx)
open Tile.Construction.Passes.Lift.ProbeTailScheduleEntryFaces
  (chainEs)
open Tile.Construction.Native.ProbeTailLawU (refP5)

attribute [local irreducible] incomingTiles

/-- An actual whole-tile receiver, not merely a matching face code.
    The two assumptions describe a member of the certified literal table. -/
private theorem receiver_of_regular
    (es : List IdxEntry)
    (hreg : Tile.Construction.Chain.ProbeTailNonblankFaces.regularB es = true)
    (u : IdxEntry) (hu : u ∈ es) (e : Direction 3)
    (hn : (Tile.Construction.Prefix.Q6serGen.stock.rowAt u.2).code e ≠ 0) :
    ∃ t : PhysicalTile 3 Label,
      t ∈ incomingTiles refP5 (Tile.Construction.Prefix.PrefixReader.tileOf u.2) e := by
  obtain ⟨_, r, hr⟩ :=
    Tile.Construction.Chain.ProbeTailNonblankFaces.regular_sound hreg hu e hn
  refine ⟨Tile.Construction.Prefix.PrefixReader.tileOf r, ?_⟩
  rw [← indexedIncoming_eq_incomingTiles refP5 Tile.Construction.Chain.Chain.idx
    Tile.Construction.Native.ProbeTailLawU.idx_checkRef
        (Tile.Construction.Prefix.PrefixReader.tileOf u.2) e]
  change Tile.Construction.Prefix.Q6serGen.stock.tileAt
      (N := Tile.Construction.Prefix.Q6serGen.labelCount) r ∈
    indexedIncoming refP5
      (Tile.Construction.Prefix.Q6serGen.stock.portIndex
          (N := Tile.Construction.Prefix.Q6serGen.labelCount))
      (Tile.Construction.Prefix.Q6serGen.stock.tileAt (N :=
          Tile.Construction.Prefix.Q6serGen.labelCount) u.2) e
  rw [Tile.Checker.TreeStock.Stock.indexedIncoming_tileAt refP5
    Tile.Construction.Native.ProbeTailLawU.refP5_glue Tile.Construction.Prefix.Q6serGen.stock_ok]
  exact List.mem_toFinset.mpr (List.mem_map_of_mem hr)

/-- Every nonblank face of every literal CHAIN template has a genuine
    receiver in the original complete reference stock. -/
theorem chain_nonblank_reference_receiver (k : CKind)
    (a : Tile.Construction.Chain.Chain.Entry) (ha : a ∈ chainTmpl k)
    (e : Direction 3)
    (hn : (Tile.Construction.Prefix.Q6serGen.stock.rowAt a.2.2.2).code e ≠ 0) :
    ∃ t : PhysicalTile 3 Label,
      t ∈ incomingTiles refP5 (Tile.Construction.Prefix.PrefixReader.tileOf a.2.2.2) e := by
  have hm : entryIdx a ∈ chainEs k := by
    change entryIdx a ∈ (chainTmpl k).map entryIdx
    exact List.mem_map.mpr ⟨a, ha, rfl⟩
  exact receiver_of_regular _ (Tile.Construction.Chain.ProbeTailNonblankFaces.chain_regular k)
    _ hm e hn

end Tile.Construction.Chain.Ref

#print axioms Tile.Construction.Chain.Ref.chain_nonblank_reference_receiver