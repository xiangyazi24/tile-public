/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.PrefixReader
public import Tile.Construction.Prefix.ReaderSeed
public import Tile.Checker.PhysicalBonds
import all Tile.Construction.Prefix.ReaderTemplates
import all Init.Prelude
import all Init.Core

@[expose] public section


/-!
# The Q6SER pass on the real n = 1 word: the entry cut is met

`Tile.Construction.Prefix.PrefixReader.q6ser_pass_forced` and the prefix theorem
`Driver.prefix_forced_follow` are conditional on an entry cut.  This module
exhibits one genuine temperature-one system in which the cut holds at the seed
for the first three stations of the **real** delivered word of the n = 1
fixture (`instBits = [1, 0, 1]`, the first bits of the 565-bit word whose 565
stations `fixture_match` of the generator checks against the fixture trace).

**The system** (`instSystem`): the Q6SER stock (the pinned overlay plus the 15
seed types of `Tile.Construction.Prefix.ReaderSeed`, appended after the pinned rows, with one private
seed-link label appended after the pinned labels), all strengths one,
temperature one, seeded with `seedCells`: a gate at the LU parent of the first
station whose `+z` face carries the launch label of `qInitial`, blank blockers
on the read guard and the nonfinal exit guard of each of the three stations,
and blank scaffold tiles bonded by the seed-link label.  The seed is checked as
a legal assembly (`seedGraphCheckB`), so the system is a real `System`
(`systemOfCheckedSeed`).

At the seed state:

* the occupancy and vacancy fields of the cut are kernel list checks
  (`carried_check`, `vacant_check`) over coordinate triples;
* the frontier field is `boundaryCheckB`: every face of every seed tile faces
  the seed or has no receiver in the stock, except the gate's `+z` face, whose
  only receiver is the LU of `qInitial` (`seed_frontier`).

`q6ser_instance` in `PassDriverQ6serInstanceForced` applies the prefix theorem:
from the seed, one forced
prefix places exactly the station schedule of `[1, 0, 1]`, and at its end the
only attachable move is the LU of the fourth station (state `instNext`).
-/

set_option autoImplicit false
set_option Elab.async false

namespace Tile.Construction.Prefix.ReaderInstance

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.FiniteSeed
open Tile.Checker.TreeStock
open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen
open Tile.Construction.Prefix.PrefixReader
open Tile.Construction.Prefix.ReaderWord (qrun)

/-! ## Seeds as manifests -/

/-- The seed manifest of a list of `(position, stock row)` entries. -/
def manifestOf (L : List (Position 3 × Nat)) : Manifest 3 Label :=
  L.map fun e => ⟨e.1, tileOf e.2⟩

/-- The spanning-tree certificate of a seed: the positions in order (root
first) with their parent steps. -/
def treeOf (L : List (Position 3 × Nat)) (parents : List (ParentStep 3)) : SpanningTreeCert 3 :=
  ⟨L.map Prod.fst, parents⟩

theorem manifestOf_positions (L : List (Position 3 × Nat)) :
    (manifestOf L).map SeedCell.position = L.map Prod.fst := by
  simp [manifestOf, Function.comp_def]

theorem tileOf_mem (i : Nat) (h : i < stock.count) : tileOf i ∈ tileSet :=
  (Tile.Checker.TreeStock.Stock.mem_tileSet_iff (s := stock) (N := labelCount) _).2 ⟨i, h, rfl⟩

/-- A seed with distinct positions, stock rows and a checked bonded spanning
tree passes the whole seed certificate. -/
theorem seedCheck_of (L : List (Position 3 × Nat)) (parents : List (ParentStep 3))
    (hnodup : (L.map Prod.fst).Nodup)
    (hrows : L.all (fun e => decide (e.2 < stock.count)) = true)
    (htree : treeOKB (physics labelCount).interactionLaw (manifestOf L) (treeOf L parents) = true) :
    seedGraphCheckB (physics labelCount) tileSet (manifestOf L) (treeOf L parents) = true := by
  have hpos : ((manifestOf L).map SeedCell.position).Nodup := by
    rw [manifestOf_positions]
    exact hnodup
  have hvc : Manifest.valueConsistentB (manifestOf L) = true := by
    rw [Manifest.valueConsistentB_eq_true_iff]
    intro first hfirst second hsecond heq
    rw [List.inj_on_of_nodup_map hpos hfirst hsecond heq]
  have htiles : Manifest.tilesInB tileSet (manifestOf L) = true := by
    rw [Manifest.tilesInB_eq_true_iff]
    intro cell hcell
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hcell
    have h := List.all_eq_true.mp hrows e he
    exact tileOf_mem _ (by simpa using h)
  simp only [seedGraphCheckB, Bool.and_eq_true]
  exact ⟨⟨hvc, htiles⟩, htree⟩

/-! ## Occupancy of a seed -/

theorem raw_value (L : List (Position 3 × Nat)) (hnodup : (L.map Prod.fst).Nodup)
    (e : Position 3 × Nat) (he : e ∈ L) :
    Manifest.raw (manifestOf L) e.1 = some (tileOf e.2) := by
  have hpos : ((manifestOf L).map SeedCell.position).Nodup := by
    rw [manifestOf_positions]
    exact hnodup
  have hm : (⟨e.1, tileOf e.2⟩ : SeedCell 3 Label) ∈ manifestOf L :=
    List.mem_map.mpr ⟨e, he, rfl⟩
  exact Manifest.raw_apply_of_mem_of_position_nodup hm hpos

/-! ## Coordinate triples

Membership of a cell in the seed is decided on integer triples, so that the
kernel never compares positions as functions. -/

theorem cellKey_inj {p q : Position 3} (h : cellKey p = cellKey q) : p = q := by
  simp only [cellKey, Prod.mk.injEq] at h
  obtain ⟨h0, h1, h2⟩ := h
  funext a
  fin_cases a
  · exact h0
  · exact h1
  · exact h2

/-! ## The frontier field -/

/-! ## The instance system -/

theorem seed_nodup : (seedCells.map Prod.fst).Nodup :=
  List.Nodup.of_map cellKey (by decide +kernel)

/-- The seed certificate: stock rows, distinct cells, a bonded spanning tree. -/
theorem seed_check :
    seedGraphCheckB (physics labelCount) tileSet (manifestOf seedCells)
      (treeOf seedCells seedParents) = true :=
  seedCheck_of _ _ seed_nodup (by decide +kernel) (by decide +kernel)

/-- **The instance system**: the Q6SER stock at temperature one, all strengths
one, seeded with `seedCells`. -/
def instSystem : System 3 Label :=
  systemOfCheckedSeed (physics labelCount) tileSet _ _ seed_check

/-- The seed state of a system is its seed (for a variable system, so that no
concrete seed is ever unfolded). -/
theorem seedState_val {S : System 3 Label} : S.seedState.1 = S.seed := rfl

theorem inst_seed : instSystem.seed = Manifest.raw (manifestOf seedCells) := rfl

/-! ## The cut at the seed -/

/-! ## The instance -/

end Tile.Construction.Prefix.ReaderInstance
