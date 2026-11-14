/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.P5NonblankFaces
import Tile.Section4.Round3.P5ApexWriteSeparation
import Tile.Section4.Round3.R5CodebookPremisesProved
import Tile.Section4.Round3.R5NativeBoardS

set_option autoImplicit false

namespace Tile.Section4.Round3.ChainRef

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (yp zp)
open Tile.ATAM.R5Service (Side)
open Tile.Section4.U4
open Tile.Section4.Round3.Q6serGen (Label CKind chainTmpl)
open Tile.Section4.Round3.ProbeScheduleIdx (IdxEntry entryIdx)
open Tile.Section4.Round3.P5ScheduleEntryFaces
  (chainEs rtailEs colEs rheadEs)
open Tile.Section4.Round3.P5LawU (refP5)

attribute [local irreducible] incomingTiles

/-- An actual whole-tile receiver, not merely a matching face code.
    The two assumptions describe a member of the certified literal table. -/
private theorem receiver_of_regular
    (es : List IdxEntry)
    (hreg : P5NonblankFaces.regularB es = true)
    (u : IdxEntry) (hu : u ∈ es) (e : Direction 3)
    (hn : (Q6serGen.stock.rowAt u.2).code e ≠ 0) :
    ∃ t : PhysicalTile 3 Label,
      t ∈ incomingTiles refP5 (PassDriverQ6ser.tileOf u.2) e := by
  obtain ⟨_, r, hr⟩ :=
    P5NonblankFaces.regular_sound hreg hu e hn
  refine ⟨PassDriverQ6ser.tileOf r, ?_⟩
  rw [← indexedIncoming_eq_incomingTiles refP5 PassDriverChain.idx
    P5LawU.idx_checkRef (PassDriverQ6ser.tileOf u.2) e]
  change Q6serGen.stock.tileAt (N := Q6serGen.labelCount) r ∈
    indexedIncoming refP5
      (Q6serGen.stock.portIndex (N := Q6serGen.labelCount))
      (Q6serGen.stock.tileAt (N := Q6serGen.labelCount) u.2) e
  rw [Tile.Checker.TreeStock.Stock.indexedIncoming_tileAt refP5
    P5LawU.refP5_glue Q6serGen.stock_ok]
  exact List.mem_toFinset.mpr (List.mem_map_of_mem hr)

/-- Every nonblank face of every literal CHAIN template has a genuine
    receiver in the original complete reference stock. -/
theorem chain_nonblank_reference_receiver (k : CKind)
    (a : PassDriverChain.Entry) (ha : a ∈ chainTmpl k)
    (e : Direction 3)
    (hn : (Q6serGen.stock.rowAt a.2.2.2).code e ≠ 0) :
    ∃ t : PhysicalTile 3 Label,
      t ∈ incomingTiles refP5 (PassDriverQ6ser.tileOf a.2.2.2) e := by
  have hm : entryIdx a ∈ chainEs k := by
    change entryIdx a ∈ (chainTmpl k).map entryIdx
    exact List.mem_map.mpr ⟨a, ha, rfl⟩
  exact receiver_of_regular _ (P5NonblankFaces.chain_regular k)
    _ hm e hn

/-- RESET tail: reference nonblank-fibre nonemptiness, both parities. -/
theorem reset_tail_nonblank_reference_receiver
    (p : Q6serGen.Parity) (u : IdxEntry) (hu : u ∈ rtailEs p)
    (e : Direction 3)
    (hn : (Q6serGen.stock.rowAt u.2).code e ≠ 0) :
    ∃ t : PhysicalTile 3 Label,
      t ∈ incomingTiles refP5 (PassDriverQ6ser.tileOf u.2) e :=
  receiver_of_regular _ (P5NonblankFaces.tail_regular p) _ hu e hn

/-- RESET continuing column: reference nonblank-fibre nonemptiness. -/
theorem reset_column_nonblank_reference_receiver
    (p : Q6serGen.Parity) (flag : Bool)
    (u : IdxEntry) (hu : u ∈ colEs p flag)
    (e : Direction 3)
    (hn : (Q6serGen.stock.rowAt u.2).code e ≠ 0) :
    ∃ t : PhysicalTile 3 Label,
      t ∈ incomingTiles refP5 (PassDriverQ6ser.tileOf u.2) e :=
  receiver_of_regular _ (P5NonblankFaces.column_regular p flag)
    _ hu e hn

/-- RESET head: reference nonblank-fibre nonemptiness. -/
theorem reset_head_nonblank_reference_receiver
    (p : Q6serGen.Parity) (u : IdxEntry) (hu : u ∈ rheadEs p)
    (e : Direction 3)
    (hn : (Q6serGen.stock.rowAt u.2).code e ≠ 0) :
    ∃ t : PhysicalTile 3 Label,
      t ∈ incomingTiles refP5 (PassDriverQ6ser.tileOf u.2) e :=
  receiver_of_regular _ (P5NonblankFaces.head_regular p)
    _ hu e hn

/-- Literal P-head and actual reference receiver. -/
theorem p_head_literal :
    ((-1, 2, 0, 64032) : PassDriverChain.Entry) ∈ chainTmpl .P := by
  decide +kernel

theorem p_head_nonblank :
    (Q6serGen.stock.rowAt 64032).code zp ≠ 0 := by
  decide +kernel

theorem p_head_receiver_rows :
    Q6serGen.stock.receiversIdx (Q6serGen.stock.rowAt 64032) zp =
      [369] := by
  decide +kernel

theorem p_head_reference_singleton :
    incomingTiles refP5 (PassDriverQ6ser.tileOf 64032) zp =
      {PassDriverQ6ser.tileOf 369} := by
  rw [← indexedIncoming_eq_incomingTiles refP5 PassDriverChain.idx
    P5LawU.idx_checkRef (PassDriverQ6ser.tileOf 64032) zp]
  change indexedIncoming refP5
    (Q6serGen.stock.portIndex (N := Q6serGen.labelCount))
    (Q6serGen.stock.tileAt (N := Q6serGen.labelCount) 64032) zp = _
  rw [Tile.Checker.TreeStock.Stock.indexedIncoming_tileAt refP5
    P5LawU.refP5_glue Q6serGen.stock_ok, p_head_receiver_rows]
  rfl

end Tile.Section4.Round3.ChainRef

#print axioms Tile.Section4.Round3.ChainRef.chain_nonblank_reference_receiver
#print axioms Tile.Section4.Round3.ChainRef.reset_tail_nonblank_reference_receiver
#print axioms Tile.Section4.Round3.ChainRef.reset_column_nonblank_reference_receiver
#print axioms Tile.Section4.Round3.ChainRef.reset_head_nonblank_reference_receiver
#print axioms Tile.Section4.Round3.ChainRef.p_head_literal
#print axioms Tile.Section4.Round3.ChainRef.p_head_nonblank
#print axioms Tile.Section4.Round3.ChainRef.p_head_receiver_rows
#print axioms Tile.Section4.Round3.ChainRef.p_head_reference_singleton