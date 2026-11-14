/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverQ6ser
public import Tile.Section4.Round3.Q6serGen.Seed
public import Tile.Checker.PhysicalBonds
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
import all Init.Core

@[expose] public section


/-!
# The Q6SER pass on the real n = 1 word: the entry cut is met

`PassDriverQ6ser.q6ser_pass_forced` and the prefix theorem
`Driver.prefix_forced_follow` are conditional on an entry cut.  This module
exhibits one genuine temperature-one system in which the cut holds at the seed
for the first three stations of the **real** delivered word of the n = 1
fixture (`instBits = [1, 0, 1]`, the first bits of the 565-bit word whose 565
stations `fixture_match` of the generator checks against the fixture trace).

**The system** (`instSystem`): the Q6SER stock (the pinned overlay plus the 15
seed types of `Q6serGen.Seed`, appended after the pinned rows, with one private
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

namespace Tile.Section4.Round3.PassDriverQ6serInstance

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.FiniteSeed
open Tile.Checker.TreeStock
open Tile.Section4.Round3.PassDriver Tile.Section4.Round3.Q6serGen
open Tile.Section4.Round3.PassDriverQ6ser
open Tile.Section4.Round3.Q6serWord (qrun)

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
  (Stock.mem_tileSet_iff (s := stock) (N := labelCount) _).2 ⟨i, h, rfl⟩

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

theorem raw_occupied (L : List (Position 3 × Nat)) (hnodup : (L.map Prod.fst).Nodup)
    (c : Position 3) (hc : c ∈ L.map Prod.fst) :
    ¬ Configuration.Vacant (Manifest.raw (manifestOf L)) c := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  intro hv
  unfold Configuration.Vacant at hv
  rw [raw_value L hnodup e he] at hv
  exact Option.some_ne_none _ hv

theorem raw_vacant (L : List (Position 3 × Nat)) (c : Position 3) (hc : c ∉ L.map Prod.fst) :
    Configuration.Vacant (Manifest.raw (manifestOf L)) c := by
  apply Manifest.raw_apply_none_of_not_mem_position
  rw [manifestOf_positions]
  exact hc

theorem raw_eq_some (m : Manifest 3 Label) (q : Position 3)
    (n : Checker.FiniteSeed.PhysicalTile 3 Label)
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

theorem seedKeys_sound :
    seedKeys.all (fun k => (seedCells.map Prod.fst).any fun q => decide (cellKey q = k)) = true := by
  decide +kernel

theorem seedKeys_complete :
    (seedCells.map Prod.fst).all (fun q => decide (cellKey q ∈ seedKeys)) = true := by
  decide +kernel

theorem mem_seed_of_key {p : Position 3} (h : cellKey p ∈ seedKeys) :
    p ∈ seedCells.map Prod.fst := by
  have h1 := List.all_eq_true.mp seedKeys_sound _ h
  obtain ⟨q, hq, hkey⟩ := List.any_eq_true.mp h1
  rw [decide_eq_true_eq] at hkey
  rw [← cellKey_inj hkey]
  exact hq

theorem not_mem_seed_of_key {p : Position 3} (h : cellKey p ∉ seedKeys) :
    p ∉ seedCells.map Prod.fst := by
  intro hp
  have h1 := List.all_eq_true.mp seedKeys_complete p hp
  rw [decide_eq_true_eq] at h1
  exact h h1

/-! ## The frontier field -/

/-- **The kernel boundary check of a seed**: every face of every seed tile
faces a seed cell (its coordinate triple is in `keys`) or has no receiver in
the stock, except the `+z` face of the gate. -/
def boundaryCheckB (L : List (Position 3 × Nat)) (keys : List (ℤ × ℤ × ℤ)) (gate : Position 3) :
    Bool :=
  L.all fun e => (directions 3).all fun d =>
    decide (cellKey (nbr e.1 d) ∈ keys) ||
      decide (stock.receiversIdx (stock.rowAt e.2) d = []) ||
      (decide (cellKey e.1 = cellKey gate) && decide (d = zp))

/-- **The seed frontier.**  A seed whose gate `+z` face has the single
receiver row `lu`, which passes the boundary check and leaves the cell above
the gate vacant, has exactly one attachable move: row `lu` above the gate. -/
theorem seed_frontier (S : System 3 Label) (hstock : S.tileSet = tileSet)
    (hphysics : S.glue = physics labelCount) (htemperature : S.temperature = 1)
    (L : List (Position 3 × Nat)) (keys : List (ℤ × ℤ × ℤ))
    (hkeys : ∀ p, cellKey p ∈ keys → p ∈ L.map Prod.fst)
    (st : S.State) (hst : st.1 = Manifest.raw (manifestOf L))
    (hnodup : (L.map Prod.fst).Nodup) (gate : Position 3) (gateRow lu : Nat)
    (hb : boundaryCheckB L keys gate = true) (hgate : (gate, gateRow) ∈ L)
    (hrecv : stock.receiversIdx (stock.rowAt gateRow) zp = [lu]) (hlu : lu < stock.count)
    (hgateRow : gateRow < stock.count)
    (hvac : nbr gate zp ∉ L.map Prod.fst) :
    ∃ F : EnabledFrontier S st, F.moves = {(nbr gate zp, tileOf lu)} := by
  have hindex : (stock.portIndex (N := labelCount)).checkB S.tileSet = true := by
    rw [hstock]; exact portIndex_check
  have hincoming : ∀ (i : Nat) (d : Direction 3)
      (t : Checker.FiniteSingletonTrace.PhysicalTile 3 Label),
      t ∈ S.tileSet → 0 < S.glue.interactionLaw.strength (t d.opposite) (tileOf i d) →
      t ∈ ((stock.receiversIdx (stock.rowAt i) d).map (stock.tileAt (N := labelCount))).toFinset := by
    intro i d t ht hpos
    rw [← Stock.indexedIncoming_tileAt S hphysics stock_ok,
      indexedIncoming_eq_incomingTiles S _ hindex, mem_incomingTiles]
    exact ⟨ht, hpos⟩
  have hgateTile := raw_value L hnodup _ hgate
  refine ⟨⟨{(nbr gate zp, tileOf lu)}, ?_⟩, rfl⟩
  intro p t
  rw [Checker.canAttach_one_neighbor_iff S htemperature st p t, Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have hgt : tileOf gateRow ∈ S.tileSet := by
      rw [hstock]; exact tileOf_mem _ hgateRow
    refine ⟨by rw [hstock]; exact tileOf_mem _ hlu, ?_, zm, tileOf gateRow, ?_, hgt, ?_⟩
    · rw [hst]; exact raw_vacant L _ hvac
    · show st.1 (nbr (nbr gate zp) zm) = _
      have hz : nbr (nbr gate zp) zm = gate := nbr_nbr_opposite gate zp
      rw [hz, hst]
      exact hgateTile
    · have hmem : tileOf lu ∈ indexedIncoming S (stock.portIndex (N := labelCount))
          (stock.tileAt (N := labelCount) gateRow) zp := by
        rw [Stock.indexedIncoming_tileAt S hphysics stock_ok, hrecv]
        simp [tileOf]
      rw [indexedIncoming_eq_incomingTiles S _ hindex, mem_incomingTiles] at hmem
      exact hmem.2
  · rintro ⟨htile, hvacant, e, n, hn, -, hbond⟩
    rw [hst] at hn
    obtain ⟨c, hc, hcpos, hctile⟩ := raw_eq_some _ _ _ hn
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp hc
    try simp only at hcpos hctile
    subst hctile
    have hp : p = nbr e0.1 e.opposite := by
      rw [hcpos]
      exact (nbr_nbr_opposite p e).symm
    have hbd := List.all_eq_true.mp (List.all_eq_true.mp hb e0 he0) e.opposite
      (mem_directions _)
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hbd
    have hpos : 0 < S.glue.interactionLaw.strength (t e.opposite.opposite)
        (tileOf e0.2 e.opposite) := by
      rw [Direction.opposite_opposite]
      exact hbond
    have ht := hincoming _ _ t htile hpos
    rcases hbd with (hin | hempty) | ⟨hcell, hdir⟩
    · exfalso
      apply raw_occupied L hnodup _ (hkeys _ hin)
      rw [← hp, ← hst]
      exact hvacant
    · rw [hempty] at ht
      simp at ht
    · have hcell' := cellKey_inj hcell
      have hmem : (gate, e0.2) ∈ L := by
        rw [← hcell']
        exact he0
      have he : e0 = (gate, gateRow) := by
        have h1 : e0 = (gate, e0.2) := List.inj_on_of_nodup_map hnodup he0 hmem hcell'
        have h2 : (gate, e0.2) = (gate, gateRow) :=
          List.inj_on_of_nodup_map hnodup hmem hgate rfl
        exact h1.trans h2
      subst he
      dsimp only at ht hp
      rw [hdir, hrecv] at ht
      simp at ht
      subst ht
      rw [hp, hdir]
      rfl

/-! ## The instance system -/

/-- The gate row of the seed (its first cell). -/
def gateRow : Nat := (seedCells.head?.map Prod.snd).getD 0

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

theorem seed_boundary : boundaryCheckB seedCells seedKeys seedGate = true := by
  decide +kernel

theorem seed_gate : (seedGate, gateRow) ∈ seedCells := by
  have h : seedCells.head? = some (seedGate, gateRow) := rfl
  exact List.mem_of_mem_head? h

theorem gate_receivers : stock.receiversIdx (stock.rowAt gateRow) zp = [qLu qInitial] := by
  decide +kernel

theorem lu_count : qLu qInitial < stock.count := by decide +kernel

theorem gateRow_count : gateRow < stock.count := by decide +kernel

theorem gate_lu_vacant : nbr seedGate zp ∉ seedCells.map Prod.fst :=
  not_mem_seed_of_key (by decide +kernel)

/-- The seed state of a system is its seed (for a variable system, so that no
concrete seed is ever unfolded). -/
theorem seedState_val {S : System 3 Label} : S.seedState.1 = S.seed := rfl

theorem inst_seed : instSystem.seed = Manifest.raw (manifestOf seedCells) := rfl

theorem inst_seedState : instSystem.seedState.1 = Manifest.raw (manifestOf seedCells) := by
  rw [seedState_val, inst_seed]

/-! ## The cut at the seed -/

/-- The carried blockers (read guard, nonfinal exit guard) of every station of
`instBits` are seed cells. -/
theorem carried_check :
    (q6serDriver.stations qInitial instBits).all (fun t =>
      decide (cellKey (Position.translate (q6serDriver.origin t.2.2.length) (readGuard t.2.1))
        ∈ seedKeys) &&
      decide (cellKey (Position.translate (q6serDriver.origin t.2.2.length) (pos 31 2 0))
        ∈ seedKeys)) = true := by
  decide +kernel

/-- No cell of any station route of `instBits` is a seed cell. -/
theorem vacant_check :
    (q6serDriver.stations qInitial instBits).all (fun t =>
      (qtemplate t.1 t.2.1).all fun e =>
        !decide (cellKey (Position.translate (q6serDriver.origin t.2.2.length) e.1) ∈ seedKeys))
      = true := by
  decide +kernel

theorem instBits_eq : instBits = true :: [false, true] := rfl

set_option backward.isDefEq.respectTransparency false in
/-- **The seed state meets the entry cut** of the continuing Q6SER driver on
the first three bits of the real n = 1 word. -/
theorem inst_cut :
    q6serDriver.continuing.PassCut instSystem instSystem.seedState qInitial true [false, true] := by
  have hst := inst_seedState
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht p hp
    rw [Driver.continuing_stations] at ht
    rw [Driver.continuing_origin, hst]
    apply raw_occupied _ seed_nodup
    apply mem_seed_of_key
    have hc := List.all_eq_true.mp carried_check t ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hp' : p = readGuard t.2.1 ∨ p = pos 31 2 0 := by
      simpa [Driver.continuing, q6serDriver, exitGuard] using hp
    rcases hp' with rfl | rfl
    · exact hc.1
    · exact hc.2
  · intro p hp
    have hp' : p = pos (-1) 1 0 := by simpa [Driver.continuing, q6serDriver] using hp
    subst hp'
    rw [Driver.continuing_origin, hst]
    apply raw_occupied _ seed_nodup
    apply mem_seed_of_key
    decide +kernel
  · intro t ht m hm
    rw [Driver.continuing_stations] at ht
    rw [hst]
    apply raw_vacant
    unfold Driver.placed at hm
    rw [Driver.continuing_origin] at hm
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
    have hq' : q.1 ∈ (qtemplate t.1 t.2.1).map Prod.fst := by
      rw [← localMoves_fst]
      exact List.mem_map.mpr ⟨q, hq, rfl⟩
    obtain ⟨e, he, hqe⟩ := List.mem_map.mp hq'
    apply not_mem_seed_of_key
    have hc := List.all_eq_true.mp (List.all_eq_true.mp vacant_check t ht) e he
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc
    show cellKey (Position.translate (q6serDriver.origin t.2.2.length) q.1) ∉ seedKeys
    rw [← hqe]
    exact hc
  · rw [hst]
    apply raw_vacant
    apply not_mem_seed_of_key
    decide +kernel
  · obtain ⟨F, hF⟩ := seed_frontier instSystem rfl rfl rfl seedCells seedKeys
      (fun _ h => mem_seed_of_key h) instSystem.seedState hst seed_nodup seedGate gateRow
      (qLu qInitial) seed_boundary seed_gate gate_receivers lu_count gateRow_count gate_lu_vacant
    refine ⟨F, ?_⟩
    rw [hF, Driver.continuing_origin, Finset.singleton_inj]
    refine Prod.ext ?_ rfl
    apply cellKey_inj
    decide +kernel

/-! ## The instance -/

theorem inst_next : (qrun qInitial instBits).2 = instNext := by decide +kernel


end Tile.Section4.Round3.PassDriverQ6serInstance

#print axioms Tile.Section4.Round3.PassDriverQ6serInstance.seed_frontier
#print axioms Tile.Section4.Round3.PassDriverQ6serInstance.inst_cut
