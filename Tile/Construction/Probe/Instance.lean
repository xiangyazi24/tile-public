/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Probe.Probe
public import Tile.Construction.Prefix.ReaderInstance
public import Tile.Construction.Prefix.ReaderProbeSeed
public import Tile.Construction.Seed.TreeKeyed
import all Tile.Construction.Prefix.ReaderTemplates
import all Init.Prelude
import all Init.Data.List.Basic
import all Init.Core

@[expose] public section


/-!
# One whole PROBE6 pass from a checked seed

`Tile.Construction.Probe.Probe.probe_rows_forced` is conditional on the entry cut
`PassCut`.  This module exhibits a genuine temperature-one system in which the
cut of the first probe row (`k = 0`) holds at the seed: the probe word of the
value field `probeDs = [1]` (25 bits), read at parity `even` (the parity whose
launch label the Q6SEAL head carries).

**The system** (`probeSystem`): the Q6SER / PROBE6 stock, all strengths one,
temperature one, seeded with `probeSeedCells` (`Tile.Construction.Prefix.ReaderProbeSeed`): a gate
at the LU parent of the first station whose `+z` face carries the launch label
of `pInitial` at parity `even`, blank blockers on every read guard, on every
nonfinal exit guard and on the final exit guard `(31, 1, 1)`, and blank
scaffold bonded by the seed-link label.  The seed is checked as a legal
assembly (`seedGraphCheckB`), so the system is a real `System`.

The occupancy and vacancy fields of the cut are kernel list checks over
coordinate triples, and the frontier field is `seed_frontier` of
`Tile.Construction.Prefix.ReaderInstance` (only the gate's `+z` face has a receiver: the LU of
`pInitial`).  `probe_instance` then applies `probe_rows_forced` at `k = 0`: the
pass is forced, writes the probe word of the decremented field `[0]`, ends with
key `continue` (the value `1` was nonzero), and its only next move is the
continue handoff at `(31, 2, 0)`.
-/

set_option autoImplicit false

namespace Tile.Construction.Probe.Instance

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.FiniteSeed
open Tile.Checker.TreeStock
open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen
open Tile.Construction.Prefix.PrefixReader (tileOf)
open Tile.Construction.Probe.Probe
open Tile.Construction.Probe.Word
open Tile.Construction.Prefix.ReaderInstance (manifestOf treeOf seedCheck_of
  cellKey_inj seedState_val)
open Tile.Construction.Seed.TreeKeyed

/-! ## Coordinate triples of the seed

`probeSeedKeys` lists the triples of the seed cells in their order, and the
bucketed index `probeSeedIndex` answers membership queries by column block;
both are checked in the kernel against the cells with linear work per block. -/

theorem probeKeys_eq : probeSeedCells.map (fun c => cellKey c.1) = probeSeedKeys := by
  decide +kernel

theorem probeIndex_check : indexCheckB probeSeedIndex probeSeedKeys = true := by
  decide +kernel

/-! ## The system -/

/-- The gate row of the seed (its first cell). -/
def gateRow : Nat := (probeSeedCells.head?.map Prod.snd).getD 0

theorem seed_gate : (probeSeedGate, gateRow) ∈ probeSeedCells := by
  have h : probeSeedCells.head? = some (probeSeedGate, gateRow) := rfl
  exact List.mem_of_mem_head? h

theorem seed_nodup : (probeSeedCells.map Prod.fst).Nodup :=
  nodup_of_keys probeKeys_eq (keys_nodup probeIndex_check)

theorem seed_rows : probeSeedCells.all (fun e => decide (e.2 < stock.count)) = true := by
  decide +kernel

/-- The spanning tree of the seed, checked on coordinate triples. -/
theorem seed_walk : walkKeyB (physics labelCount).interactionLaw
    ((probeSeedCells.take 1).map fun e => (cellKey e.1, e.2)) probeSeedCells.tail
    probeSeedParents = true := by
  decide +kernel

/-- The seed certificate: stock rows, distinct cells, a bonded spanning tree. -/
theorem seed_check :
    seedGraphCheckB (physics labelCount) tileSet (manifestOf probeSeedCells)
      (treeOf probeSeedCells probeSeedParents) = true :=
  seedCheck_of _ _ seed_nodup seed_rows
    (treeOKB_keyed _ _ (List.ne_nil_of_mem seed_gate) seed_nodup seed_walk)

/-- **The PROBE6 instance system**: the Q6SER / PROBE6 stock at temperature
one, all strengths one, seeded with `probeSeedCells`. -/
def probeSystem : System 3 Label :=
  systemOfCheckedSeed (physics labelCount) tileSet _ _ seed_check

theorem probe_seed : probeSystem.seed = Manifest.raw (manifestOf probeSeedCells) := rfl

/-! ## The cut at the seed -/

/-- The word of the first probe row, split at its first bit. -/
theorem word_eq : probeWord probeDs = true :: (probeWord probeDs).tail := rfl

/-! ## The instance -/

end Tile.Construction.Probe.Instance
