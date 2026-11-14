/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverReturn
public import Tile.Checker.PhysicalBonds
import all Tile.Section4.Round3.PassDriverReturnGenerated
import all Init.Prelude
import all Init.Core
import all Init.Data.Repr
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter.Basic
import all Init.Data.String.Iter.Intercalate
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.Pattern.String
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice
import all Mathlib.Data.Finset.Dedup
import all Mathlib.Data.Finset.Insert
import all Init.Data.List.Attach
import all Mathlib.Data.Multiset.AddSub
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Data.Fintype.Option
import all Mathlib.Order.Basic
import all Mathlib.Order.PropInstances
import all Init.Data.List.Basic
import all Mathlib.Data.Multiset.Filter
import all Init.Data.Zero
import all Mathlib.Data.Fin.Tuple.Basic
import all Init.WF
import all Mathlib.Logic.Function.Basic
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Prod
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Order.Defs.PartialOrder
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Mathlib.Algebra.BigOperators.Group.Finset.Defs
import all Mathlib.Order.Hom.Basic
import all Init.Data.Cast
import all Mathlib.Data.SProd
import all Mathlib.Data.Finset.Union
import all Mathlib.Algebra.Notation.Pi.Basic
import all Mathlib.Logic.Function.Defs
import all Mathlib.Data.Multiset.MapFold
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Order.RelIso.Basic
import all Mathlib.Order.Defs.Prop
import all Mathlib.Data.Set.Defs
import all Init.Data.Array.DecidableEq
import all Mathlib.Data.Finset.Empty
import all Mathlib.Algebra.Group.Int.Defs
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Init.Data.List.FinRange
import all Mathlib.Algebra.Notation.Pi.Defs
import all Mathlib.Data.FunLike.Equiv
import all Init.PropLemmas
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.Int.Basic
import all Mathlib.Algebra.Group.Basic
import all Init.Data.List.OfFn
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Set.Basic
import all Mathlib.Data.Finset.Filter
import all Mathlib.Algebra.Order.Group.Multiset
import all Mathlib.Data.Finset.Option
import all Mathlib.Data.Fintype.Defs
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Init.GetElem
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Order.Lattice
import all Mathlib.Data.FunLike.Basic

@[expose] public section


/-!
# RET on concrete rulers: the entry cut is reachable

`PassDriverReturn.ret_forced` is conditional on the entry cut `RetCut`.  This
module shows that the cut is met by genuine temperature-one systems: for
`(n, m) = (1, 1)` (two bit anchors, two rows) and `(n, m) = (2, 2)` the
generator emits a finite seed: the winning claim `WIN_CLAIM` at
`a_n + (49, 39, 0)`, one blank tile on every reader cell (`s_A` at `a_1 … a_n`,
`c_A` at `a_0`, `s_B` at `b_1 … b_m`, `c_B` at `b_0`), and scaffold chains of the
private label `c43-r1-RET:seed-link` that join them into one bonded assembly
(only on faces between two seed cells).  Each seed is checked as a legal
assembly (`seedGraphCheckB`), which yields a real `System` by
`systemOfCheckedSeed`.

At the seed state:

* `cutCheckB` (a kernel Bool check) gives the occupancy and vacancy fields of
  `RetCut` (`retCut_of_checks`);
* `boundaryCheckB` gives the frontier field: every face of every seed tile
  faces another seed cell or has no receiver in the stock, except the claim's
  `+z` face, whose only receiver is the first RET_START tile (`seed_frontier`).

The demo runs that applied `ret_forced` to two fixture seeds were removed (unreached).

The seeds are fixtures, not the probe: the readers are blank tiles placed by
hand.  That the real probe residue provides the same context is census C6-i.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverReturnInstance

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.FiniteSeed
open Tile.Section4.Round3.PassDriverReturnGenerated
open Tile.Section4.Round3.PassDriverReturn

/-! ## Seeds as manifests -/

/-- The seed manifest of a list of entries. -/
def manifestOf (L : List Entry) : Manifest 3 Label :=
  L.map fun e => ⟨cellPos e.cell, inventoryTileAt e.row⟩

/-- The spanning-tree certificate of a seed (root first). -/
def treeOf (L : List Entry) (parents : List (ParentStep 3)) : SpanningTreeCert 3 :=
  ⟨L.map fun e => cellPos e.cell, parents⟩

theorem manifestOf_positions (L : List Entry) :
    (manifestOf L).map SeedCell.position = (L.map Entry.cell).map cellPos := by
  simp [manifestOf, Function.comp_def]

theorem seedCheck_of (L : List Entry) (parents : List (ParentStep 3))
    (hnodup : (L.map Entry.cell).Nodup)
    (hrows : L.all (fun e => decide (e.row < stockCount)) = true)
    (htree : treeOKB physics.interactionLaw (manifestOf L) (treeOf L parents) = true) :
    seedGraphCheckB physics tileSet (manifestOf L) (treeOf L parents) = true := by
  have hpos : ((manifestOf L).map SeedCell.position).Nodup := by
    rw [manifestOf_positions]
    exact hnodup.map cellPos_injective
  have hvc : Manifest.valueConsistentB (manifestOf L) = true := by
    rw [Manifest.valueConsistentB_eq_true_iff]
    intro first hfirst second hsecond heq
    rw [List.inj_on_of_nodup_map hpos hfirst hsecond heq]
  have htiles : Manifest.tilesInB tileSet (manifestOf L) = true := by
    rw [Manifest.tilesInB_eq_true_iff]
    intro cell hcell
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hcell
    have h := List.all_eq_true.mp hrows e he
    exact inventoryTileAt_mem _ (by simpa using h)
  simp only [seedGraphCheckB, Bool.and_eq_true]
  exact ⟨⟨hvc, htiles⟩, htree⟩

theorem raw_occupied (L : List Entry) (hnodup : (L.map Entry.cell).Nodup)
    (c : Cell) (hc : c ∈ L.map Entry.cell) :
    ¬ Configuration.Vacant (Manifest.raw (manifestOf L)) (cellPos c) := by
  have hpos : ((manifestOf L).map SeedCell.position).Nodup := by
    rw [manifestOf_positions]
    exact hnodup.map cellPos_injective
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  have hm : (⟨cellPos e.cell, inventoryTileAt e.row⟩ : SeedCell 3 Label) ∈ manifestOf L :=
    List.mem_map.mpr ⟨e, he, rfl⟩
  have h := Manifest.raw_apply_of_mem_of_position_nodup hm hpos
  intro hv
  unfold Configuration.Vacant at hv
  simp only at h
  rw [h] at hv
  exact Option.some_ne_none _ hv

theorem raw_value (L : List Entry) (hnodup : (L.map Entry.cell).Nodup)
    (e : Entry) (he : e ∈ L) :
    Manifest.raw (manifestOf L) (cellPos e.cell) = some (inventoryTileAt e.row) := by
  have hpos : ((manifestOf L).map SeedCell.position).Nodup := by
    rw [manifestOf_positions]
    exact hnodup.map cellPos_injective
  have hm : (⟨cellPos e.cell, inventoryTileAt e.row⟩ : SeedCell 3 Label) ∈ manifestOf L :=
    List.mem_map.mpr ⟨e, he, rfl⟩
  exact Manifest.raw_apply_of_mem_of_position_nodup hm hpos

theorem raw_vacant (L : List Entry) (c : Cell) (hc : c ∉ L.map Entry.cell) :
    Configuration.Vacant (Manifest.raw (manifestOf L)) (cellPos c) := by
  apply Manifest.raw_apply_none_of_not_mem_position
  rw [manifestOf_positions]
  intro h
  obtain ⟨c', hc', heq⟩ := List.mem_map.mp h
  rw [cellPos_injective heq] at hc'
  exact hc hc'

theorem raw_eq_some (m : Manifest 3 Label) (q : Position 3) (n : PhysicalTile)
    (h : Manifest.raw m q = some n) : ∃ c ∈ m, c.position = q ∧ c.tile = n := by
  induction m with
  | nil => simp [Manifest.raw, Configuration.empty] at h
  | cons c rest ih =>
      rw [Manifest.raw] at h
      by_cases hq : q = c.position
      · subst hq
        rw [Configuration.place_same] at h
        exact ⟨c, List.mem_cons_self, rfl, Option.some.inj h⟩
      · rw [Configuration.place_of_ne _ _ hq] at h
        obtain ⟨c', hc', h1, h2⟩ := ih h
        exact ⟨c', List.mem_cons_of_mem _ hc', h1, h2⟩

/-! ## The frontier of a seed -/

/-- **The kernel boundary check of a seed**: every face of every seed tile
faces a seed cell or has no receiver in the stock, except the `+z` face of
the launch tile (cell `g`, row `gr`). -/
def boundaryCheckB (L : List Entry) (g : Cell) (gr : ℕ) : Bool :=
  L.all fun e => (directions 3).all fun d =>
    decide (cellNbr e.cell d ∈ L.map Entry.cell) ||
      decide (receiverIndices (inventoryTileAt e.row) d = #[]) ||
      (decide (e.cell = g) && decide (e.row = gr) && decide (d = zp))

/-- **The seed frontier.**  A seed that contains the launch tile `(g, gr)`,
passes the boundary check and leaves the target cell vacant, where the
launch's `+z` face has the target row as its only receiver, has exactly one
attachable move: the target. -/
theorem seed_frontier (S : System 3 Label) (hstock : S.tileSet = tileSet)
    (hphysics : S.glue = physics) (htemperature : S.temperature = 1)
    (L : List Entry) (st : S.State) (hst : st.1 = Manifest.raw (manifestOf L))
    (hnodup : (L.map Entry.cell).Nodup) (g : Cell) (gr : ℕ) (t : Entry)
    (hb : boundaryCheckB L g gr = true)
    (hgate : (g.1, g.2.1, g.2.2, gr) ∈ L) (hgr : gr < stockCount) (htr : t.row < stockCount)
    (hrecv : receiverIndices (inventoryTileAt gr) zp = #[t.row])
    (hup : cellNbr g zp = t.cell) (hdown : cellNbr t.cell zm = g)
    (hvac : t.cell ∉ L.map Entry.cell) :
    ∃ F : EnabledFrontier S st, F.moves = {decodeEntry t} := by
  have hindex : portIndex.checkB S.tileSet = true := by rw [hstock]; exact portIndex_check
  have hrecvS : ∀ (tile : PhysicalTile) (d : Direction 3) (t' : PhysicalTile),
      t' ∈ S.tileSet → 0 < S.glue.interactionLaw.strength (t' d.opposite) (tile d) →
      t' ∈ ((receiverIndices tile d).toList.map inventoryTileAt).toFinset := by
    intro tile d t' ht hpos
    rw [← receivers_indices, receivers_eq S hphysics,
      indexedIncoming_eq_incomingTiles S portIndex hindex, mem_incomingTiles]
    exact ⟨ht, hpos⟩
  have hgateEntry := raw_value L hnodup _ hgate
  refine ⟨⟨{decodeEntry t}, ?_⟩, rfl⟩
  intro p tile
  rw [Checker.canAttach_one_neighbor_iff S htemperature st p tile, Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hgt : inventoryTileAt gr ∈ S.tileSet := by
      rw [hstock]; exact inventoryTileAt_mem _ hgr
    refine ⟨by rw [hstock]; exact inventoryTileAt_mem _ htr, ?_, zm,
      inventoryTileAt gr, ?_, hgt, ?_⟩
    · rw [hst]; exact raw_vacant L _ hvac
    · show st.1 (nbr (cellPos t.cell) zm) = _
      rw [cellPos_nbr, hdown, hst]
      exact hgateEntry
    · have hmem : inventoryTileAt t.row ∈
          ((receiverIndices (inventoryTileAt gr) zp).toList.map inventoryTileAt).toFinset := by
        rw [hrecv]; simp
      rw [← receivers_indices, receivers_eq S hphysics,
        indexedIncoming_eq_incomingTiles S portIndex hindex, mem_incomingTiles] at hmem
      exact hmem.2
  · rintro ⟨htile, hvacant, e, n, hn, hnmem, hbond⟩
    rw [hst] at hn
    obtain ⟨c, hc, hcpos, hctile⟩ := raw_eq_some _ _ _ hn
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp hc
    simp only at hcpos hctile
    subst hctile
    have hp : p = nbr (cellPos e0.cell) e.opposite := by
      rw [hcpos]
      exact (nbr_nbr_opposite p e).symm
    have hbd := List.all_eq_true.mp (List.all_eq_true.mp hb e0 he0) e.opposite
      (mem_directions _)
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hbd
    have hpos : 0 < S.glue.interactionLaw.strength (tile e.opposite.opposite)
        (inventoryTileAt e0.row e.opposite) := by
      rw [Direction.opposite_opposite]
      exact hbond
    have ht := hrecvS _ _ tile htile hpos
    rcases hbd with (hin | hempty) | ⟨⟨hcell, hrow⟩, hdir⟩
    · exfalso
      apply raw_occupied L hnodup _ hin
      rw [← cellPos_nbr, ← hp, ← hst]
      exact hvacant
    · rw [hempty] at ht
      simp at ht
    · rw [hrow, hdir, hrecv] at ht
      simp at ht
      simp only [hp, hcell, hdir, cellPos_nbr, hup, ht, decodeEntry]

/-! ## The cut from the checks -/

/-- **The kernel check of the occupancy and vacancy fields of `RetCut`** on a
seed: every blocker is a seed cell, no cell of the walk or of the C' entry is. -/
def cutCheckB (n m : ℕ) (L : List Entry) : Bool :=
  (blockers n m).all (fun c => decide (c ∈ L.map Entry.cell)) &&
    (walk n m ++ [cprimeIn]).all (fun e => decide (e.cell ∉ L.map Entry.cell))

/-- **`RetCut` from the kernel checks.** -/
theorem retCut_of_checks (S : System 3 Label) (hstock : S.tileSet = tileSet)
    (hphysics : S.glue = physics) (htemperature : S.temperature = 1)
    (n m : ℕ) (L : List Entry) (st : S.State) (hst : st.1 = Manifest.raw (manifestOf L))
    (hnodup : (L.map Entry.cell).Nodup)
    (hb : boundaryCheckB L (addCell (aAnchor m n) claimCell) claimEntry.row = true)
    (hgate : ((addCell (aAnchor m n) claimCell).1, (addCell (aAnchor m n) claimCell).2.1,
      (addCell (aAnchor m n) claimCell).2.2, claimEntry.row) ∈ L)
    (hgr : claimEntry.row < stockCount) (htr : (atE (aAnchor m n) startHead).row < stockCount)
    (hrecv : receiverIndices (inventoryTileAt claimEntry.row) zp =
      #[(atE (aAnchor m n) startHead).row])
    (hup : cellNbr (addCell (aAnchor m n) claimCell) zp = (atE (aAnchor m n) startHead).cell)
    (hdown : cellNbr (atE (aAnchor m n) startHead).cell zm = addCell (aAnchor m n) claimCell)
    (hcheck : cutCheckB n m L = true) :
    RetCut S st n m := by
  unfold cutCheckB at hcheck
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨hblk, hwalk⟩ := hcheck
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    rw [hst]
    exact raw_occupied L hnodup _ (hblk c hc)
  · intro e he
    rw [hst]
    exact raw_vacant L _ (hwalk e he)
  · have hmem : atE (aAnchor m n) startHead ∈ walk n m ++ [cprimeIn] := by
      obtain ⟨r, hr⟩ := walk_cons n m
      rw [hr]
      exact List.mem_append_left _ List.mem_cons_self
    exact seed_frontier S hstock hphysics htemperature L st hst hnodup _ _ _ hb hgate hgr htr
      hrecv hup hdown (hwalk _ hmem)

/-! ## The demo seed -/

theorem seedN1M1_nodup : (seedN1M1.map Entry.cell).Nodup := by decide +kernel

theorem seedN1M1_check :
    seedGraphCheckB physics tileSet (manifestOf seedN1M1) (treeOf seedN1M1 treeN1M1Parents) = true :=
  seedCheck_of _ _ seedN1M1_nodup (by decide +kernel) (by decide +kernel)

/-- The system seeded with the claim and the readers of two bit anchors and two rows. -/
def systemN1M1 : System 3 Label := systemOfCheckedSeed physics tileSet _ _ seedN1M1_check

/-! The demo runs `retCut_N1M1`, `retCut_N2M2`, `ret_N1M1`, `ret_N2M2` and the second
demo seed (`seedN2M2_check`, `systemN2M2`) were removed on 2026-11-07: no root reaches them
and no module uses them (`reached-consts.tsv`; `docs/refactor/FUP-STRUCTURAL.md`).  The
general theorems `retCut_of_checks` and `ret_forced` stay. -/

#print axioms seed_frontier
#print axioms retCut_of_checks

end Tile.Section4.Round3.PassDriverReturnInstance
