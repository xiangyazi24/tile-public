/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverProbe
public import Tile.Section4.Round3.PassDriverQ6serInstance
public import Tile.Section4.Round3.Q6serGen.ProbeSeed
public import Tile.Section4.Round3.SeedTreeKeyed
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT007
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT000
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT001
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT002
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT003
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT004
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT005
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT006
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT007
import all Tile.Section4.Round3.Q6serGen.Templates
import all Init.Prelude
import all Init.Data.List.Basic
import all Init.Core

@[expose] public section


/-!
# One whole PROBE6 pass from a checked seed

`PassDriverProbe.probe_rows_forced` is conditional on the entry cut
`PassCut`.  This module exhibits a genuine temperature-one system in which the
cut of the first probe row (`k = 0`) holds at the seed: the probe word of the
value field `probeDs = [1]` (25 bits), read at parity `even` (the parity whose
launch label the Q6SEAL head carries).

**The system** (`probeSystem`): the Q6SER / PROBE6 stock, all strengths one,
temperature one, seeded with `probeSeedCells` (`Q6serGen.ProbeSeed`): a gate
at the LU parent of the first station whose `+z` face carries the launch label
of `pInitial` at parity `even`, blank blockers on every read guard, on every
nonfinal exit guard and on the final exit guard `(31, 1, 1)`, and blank
scaffold bonded by the seed-link label.  The seed is checked as a legal
assembly (`seedGraphCheckB`), so the system is a real `System`.

The occupancy and vacancy fields of the cut are kernel list checks over
coordinate triples, and the frontier field is `seed_frontier` of
`PassDriverQ6serInstance` (only the gate's `+z` face has a receiver: the LU of
`pInitial`).  `probe_instance` then applies `probe_rows_forced` at `k = 0`: the
pass is forced, writes the probe word of the decremented field `[0]`, ends with
key `continue` (the value `1` was nonzero), and its only next move is the
continue handoff at `(31, 2, 0)`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverProbeInstance

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.FiniteSeed
open Tile.Checker.TreeStock
open Tile.Section4.Round3.PassDriver Tile.Section4.Round3.Q6serGen
open Tile.Section4.Round3.PassDriverQ6ser (tileOf)
open Tile.Section4.Round3.PassDriverProbe
open Tile.Section4.Round3.ProbeWord
open Tile.Section4.Round3.PassDriverQ6serInstance (manifestOf treeOf seedCheck_of raw_occupied
  raw_vacant cellKey_inj boundaryCheckB seed_frontier seedState_val)
open Tile.Section4.Round3.SeedTreeKeyed

/-! ## Coordinate triples of the seed

`probeSeedKeys` lists the triples of the seed cells in their order, and the
bucketed index `probeSeedIndex` answers membership queries by column block;
both are checked in the kernel against the cells with linear work per block. -/

theorem probeKeys_eq : probeSeedCells.map (fun c => cellKey c.1) = probeSeedKeys := by
  decide +kernel

theorem probeIndex_check : indexCheckB probeSeedIndex probeSeedKeys = true := by
  decide +kernel

theorem mem_seed_of_key {p : Position 3} (h : cellKey p ∈ probeSeedKeys) :
    p ∈ probeSeedCells.map Prod.fst :=
  (mem_of_keys probeKeys_eq p).mp h

theorem not_mem_seed_of_key {p : Position 3} (h : cellKey p ∉ probeSeedKeys) :
    p ∉ probeSeedCells.map Prod.fst :=
  fun hp => h ((mem_of_keys probeKeys_eq p).mpr hp)

theorem mem_seed_of_kmem {p : Position 3} (h : kmem probeSeedIndex (cellKey p) = true) :
    p ∈ probeSeedCells.map Prod.fst :=
  mem_seed_of_key ((kmem_iff probeIndex_check _).mp h)

theorem not_mem_seed_of_kmem {p : Position 3} (h : kmem probeSeedIndex (cellKey p) = false) :
    p ∉ probeSeedCells.map Prod.fst := by
  refine not_mem_seed_of_key fun hk => ?_
  rw [← kmem_iff probeIndex_check] at hk
  rw [hk] at h
  exact Bool.noConfusion h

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

theorem seed_boundary : boundaryCheckB probeSeedCells probeSeedKeys probeSeedGate = true :=
  boundaryCheckB_of_K probeIndex_check (by decide +kernel)

theorem gate_receivers :
    stock.receiversIdx (stock.rowAt gateRow) zp = [pLu .even pInitial] := by
  decide +kernel

theorem lu_count : pLu .even pInitial < stock.count := by decide +kernel

theorem gateRow_count : gateRow < stock.count := by decide +kernel

theorem gate_lu_vacant : nbr probeSeedGate zp ∉ probeSeedCells.map Prod.fst :=
  not_mem_seed_of_kmem (by decide +kernel)

theorem probe_seed : probeSystem.seed = Manifest.raw (manifestOf probeSeedCells) := rfl

theorem probe_seedState :
    probeSystem.seedState.1 = Manifest.raw (manifestOf probeSeedCells) := by
  rw [seedState_val, probe_seed]

/-! ## The cut at the seed -/

/-- The word of the first probe row, split at its first bit. -/
theorem word_eq : probeWord probeDs = true :: (probeWord probeDs).tail := rfl

/-- The carried blockers (read guard and exit guard) of every station are seed cells. -/
theorem carried_check :
    ((probeDriver .even).stations pInitial (probeWord probeDs)).all (fun t =>
      kmem probeSeedIndex (cellKey (Position.translate ((probeDriver .even).origin t.2.2.length)
        (readGuard t.2.1))) &&
      kmem probeSeedIndex (cellKey (Position.translate ((probeDriver .even).origin t.2.2.length)
        (exitGuard t.2.2.isEmpty)))) = true := by
  decide +kernel

/-- No cell of any station route is a seed cell. -/
theorem vacant_check :
    ((probeDriver .even).stations pInitial (probeWord probeDs)).all (fun t =>
      (ptemplate .even t.1 t.2.1).all fun e =>
        !kmem probeSeedIndex
          (cellKey (Position.translate ((probeDriver .even).origin t.2.2.length) e.1))) = true := by
  decide +kernel

set_option backward.isDefEq.respectTransparency false in
/-- **The seed state meets the entry cut** of the first probe row. -/
theorem probe_cut :
    (probeDriver .even).PassCut probeSystem probeSystem.seedState pInitial true
      (probeWord (rowWord probeDs 0)).tail := by
  have hst := probe_seedState
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht p hp
    rw [hst]
    apply raw_occupied _ seed_nodup
    apply mem_seed_of_kmem
    have hc := List.all_eq_true.mp carried_check t ht
    simp only [Bool.and_eq_true] at hc
    have hp' : p = readGuard t.2.1 ∨ p = exitGuard t.2.2.isEmpty := by
      simpa [probeDriver] using hp
    rcases hp' with rfl | rfl
    · exact hc.1
    · exact hc.2
  · intro p hp
    have hp' : p = pos (-1) 1 0 := by simpa [probeDriver] using hp
    subst hp'
    rw [hst]
    apply raw_occupied _ seed_nodup
    apply mem_seed_of_key
    decide +kernel
  · intro t ht m hm
    rw [hst]
    apply raw_vacant
    unfold Driver.placed at hm
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
    have hq' : q.1 ∈ (ptemplate .even t.1 t.2.1).map Prod.fst := by
      rw [← localMoves_fst]
      exact List.mem_map.mpr ⟨q, hq, rfl⟩
    obtain ⟨e, he, hqe⟩ := List.mem_map.mp hq'
    apply not_mem_seed_of_kmem
    have hc := List.all_eq_true.mp (List.all_eq_true.mp vacant_check t ht) e he
    simp only [Bool.not_eq_true'] at hc
    change kmem probeSeedIndex
      (cellKey (Position.translate ((probeDriver .even).origin t.2.2.length) q.1)) = false
    rw [← hqe]
    exact hc
  · rw [hst]
    apply raw_vacant
    apply not_mem_seed_of_key
    decide +kernel
  · obtain ⟨F, hF⟩ := seed_frontier probeSystem rfl rfl rfl probeSeedCells probeSeedKeys
      (fun _ h => mem_seed_of_key h) probeSystem.seedState hst seed_nodup probeSeedGate gateRow
      (pLu .even pInitial) seed_boundary seed_gate gate_receivers lu_count gateRow_count
      gate_lu_vacant
    refine ⟨F, ?_⟩
    rw [hF, Finset.singleton_inj]
    refine Prod.ext ?_ rfl
    apply cellKey_inj
    decide +kernel

/-! ## The instance -/

theorem probeDs_ne : probeDs ≠ [] := by decide

theorem probeDs_val : val probeDs = 1 := by decide

/-- **Non-vacuity of the PROBE6 pass.**  In the genuine system `probeSystem`,
from its seed, the first probe row on the value field `[1]` (parity `even`) is
forced: one forced prefix places exactly its station schedule; the row writes
the probe word of the field `[0]`; its key is `continue`; and at its end the
only attachable move is the handoff of its final state at `(31, 2, 0)`. -/
theorem probe_instance :
    (prun pInitial (probeWord probeDs)).1 = probeWord [false] ∧
    pkey (prun pInitial (probeWord probeDs)).2 = .cont ∧
    ∃ (L : ℕ) (F : ForcedPrefix probeSystem L),
      F.state 0 = probeSystem.seedState ∧
      List.ofFn (fun i : Fin L =>
        ({ position := F.pos i, tile := F.tile i } : probeSystem.Placement)) =
        (probeDriver .even).passSchedule probeSystem pInitial (probeWord probeDs) ∧
      ∃ fr : EnabledFrontier probeSystem (F.state (Fin.last L)),
        fr.moves = {(pos 31 2 0, headTile .even (prun pInitial (probeWord probeDs)).2)} := by
  obtain ⟨hw, hkey, rest⟩ := probe_rows_forced probeSystem rfl rfl rfl .even probeDs probeDs_ne 0
    (by rw [probeDs_val]; omega) probeSystem.seedState probe_cut
  refine ⟨?_, ?_, rest⟩
  · rw [show probeWord probeDs = probeWord (rowWord probeDs 0) from rfl, hw]
    decide
  · rw [show probeWord probeDs = probeWord (rowWord probeDs 0) from rfl, hkey, probeDs_val]
    rfl

end Tile.Section4.Round3.PassDriverProbeInstance

#print axioms Tile.Section4.Round3.PassDriverProbeInstance.probe_cut
#print axioms Tile.Section4.Round3.PassDriverProbeInstance.probe_instance
