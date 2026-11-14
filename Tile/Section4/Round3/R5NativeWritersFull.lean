/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5NativeWriters
public import Tile.Section4.Round3.R5ChainCrossSiteExact
public import Tile.Section4.Round3.R5ChainCrossFinalX
public import Tile.Section4.Round3.R5ChainCrossFinalZ
public import Tile.Section4.Round3.R5ChainCrossTdnPhase
public import Tile.Section4.Round3.P7RegionShallow
public import Tile.Section4.Round3.R5EvenTemplates
public import Tile.ATAM.SingletonRoot

@[expose] public section


/-!
# Native writers that also own the whole odd Q6SER lane (BOARD P2, M1.1)

`R5NativeWriters.nativeWriters` leaves the shallow Q6SER lane cells (chain
height `≤ 8`, neither guard nor chain cell) unowned.  This file adds them to
the receiver family and decides at which template the crossing/receiver seam
field `cross_recv_hand` survives.

## The Q6SER lane

`q6Lane n c`: for every incoming edge `e` of `c`, every column
`j < wordLengthR5 n` and every one of the seven odd Q6SER geometries
(`R5ServiceSeam.qGeo true g`, the `Q6serGen` stations the intake runs), the
geometry cell `cp j q` placed by `laneCell n e`, except the two read guards
(`isGuard`, they stay in the handoff interface of `e`) and except interface
(gate/reader) cells.  It contains every placement of the real odd Q6SER row
that is not a guard or port (`qSchedule_owned`).  All of it lies in the lane
box (`q6_box`), so in the destination block.

## (a) With `tpl := passTemplates n` the seam field is false

`passTemplates_q6_collision`: for every `n` and every edge `e`, the cell
`laneCell n e (cp (r5C n + 1) (-1,-1,2))` (last Q6SER column, geometry `0`,
chain-frame point `(32 (r5C n + 1) - 1, -1, 2)`, receiver depth `113`) is

* a crossing cell of the sender `e.1`: the station cell `(-1,16,-5)` of the
  **odd** TDN station table for bit `0` (`stationCells true false`), at slot `0`
  of the final chain-0 TDN pass (site `c0tdn`, pass `11`), on the word
  `0^(r5C n + 2)`; it is in `tdnCells n`, hence in `passTemplates n`
  (`R5ChainCrossSiteExact.passTemplates_cells_exact`);
* a `q6Lane` cell of `destination e` (geometry `0` contains `(-1,-1,2)`, not a
  guard, not a port);
* in no handoff set (it is one row nearer the face than either guard row).

So no `R5Writers` with `tpl := passTemplates n`, `recvOwn ⊇ q6Lane` and
`hand := handBlock` satisfies `cross_recv_hand`.  This is the world form of
`P7RegionShallow.odd_sameParity_overlap_world`, now placed as an actual
`crossCells` member.

## (b) Parity-specific templates remove it

`evenTemplates n`: the same templates, except that the three final TDN passes
(`c0tdn` 11, `c1tdn` 8, `c3tdn` 2, the only passes reaching receiver depth
`≥ 113`, `RetentionR5Notch.notch_is_tdn12`) keep only the cells of **even**
(`e`) TDN passes (`tdnEven`).  This is the `TDN_12` parity that feeds the odd
Q6SER (`R5TdnParity.q6serOdd_eq`), and the parity the selector design delivers
on all three chains (`R5TdnParity.selector_tdn12_even`; chain 0 keeps its
SELECT parity, `c0_tdn12_parity`).

With it every field holds (`nativeWritersFull`):

* a shallow crossing of a lane cell is a final-pass TDN cell of the sender
  `e.1` on face `e.2` in the consumer frame (`shallow_final`, any templates);
  its even piece and slot (`tdnEven_shape`) meet an odd Q6SER cell only at a
  read guard (`R5ServiceSeam.seam_static_guards`), so `q6_not_cross`;
* the deep and chain parts are handled through `crossCells_mono` and the
  existing `R5NativeWriters.cross_not_recv`;
* `hand_disjoint`, `hand_not_port` are those of `R5NativeWriters` (the handoff
  cells are unchanged); `rest_ports` for `q6Lane` holds by its definition.

## What this does not claim

* `evenTemplates` is not the crossing set of `chainTemplates`: the odd
  final-pass TDN cells of `chainTemplates` are dropped, so
  `R5ChainCrossSplit.chainCells_split` is not available for it.  A consumer
  that needs every own-chain cell of the sender to be owned must use that the
  final TDN pass actually runs at parity `e` (the selector design), which is a
  dynamic fact not proved here.
* `R5Writers` still has no coverage field; coverage of the Q6SER row is
  `qSchedule_owned`.

No `sorry`, `axiom` or `native_decide`; the only `decide` is on the
two-element `isGuard` of a literal cell.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5NativeWritersFull

open Tile.ATAM Tile.Geometry Tile.Blocks
open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)
open Tile.Section4.Round3.CrossBlock
open Tile.Section4.Round3.R5ServiceInstallLayout
open Tile.Section4.Round3.R5ServiceModel
open Tile.Section4.Round3.RetentionR5Commit (InStrip InCube at_)
open Tile.Section4.Round3.ScaleR5 (Pt)
open Tile.Section4.Round3.RetentionR5Home (Lz hz Site leg PassTemplates)
open Tile.Section4.Round3.R5LaneR5 (laneCell lanePt)
open Tile.Section4.Round3.R5NativeWriters (handOwn handOwn_mem handOwn_disjoint
  handOwn_not_port guard_strip strip_rotSide stripAt_inj nbrIn viewReach core)
open Tile.Section4.Round3.PassDriverChain (cp)
open Tile.Section4.Round3.R5ServiceSeam (qGeo isGuard cp_coords)
open Tile.Section4.Round3.P7RegionOwned (InLaneBox)
open Tile.Section4.Round3.PassDriverTdnKSep (Kind kCells slotOK)
open Tile.Section4.Round3.R5EvenTemplates (IsFinal tdnEven evenTemplates)

/- Re-export so existing qualified references (`R5NativeWritersFull.evenTemplates`, etc.)
keep resolving after `IsFinal`/`tdnEven`/`evenTemplates` moved to `R5EvenTemplates` to let
`R5Witness` use `evenTemplates` without an import cycle (the source analysis). -/
export Tile.Section4.Round3.R5EvenTemplates (IsFinal tdnEven evenTemplates)

/-! ## 1. The odd Q6SER lane -/

/-- **The odd Q6SER lane cells of `c`**: for every incoming edge `e`, column
`j < wordLengthR5 n` and odd geometry `g < 7`, the geometry cell `cp j q`
placed at the receiving end of `e`, except the read guards (handoff cells) and
the interface cells. -/
def q6Lane (n : ℕ) (c : Macro) : Set Cell :=
  {p | ∃ e : Edge, destination e = c ∧ ∃ j : ℕ, j < ScaleR5.wordLengthR5 n ∧
    ∃ g : ℕ, g < 7 ∧ ∃ q ∈ qGeo true g, isGuard q = false ∧
      p = laneCell n e (cp (j : ℤ) q) ∧ ∀ c', p ∉ portOwn n c'}

/-- `Lz n = r5C n + 2`. -/
theorem Lz_eq (n : ℕ) : Lz n = (R5PayloadScale.r5C n : ℤ) + 2 := by
  have := R5PayloadScale.r5C_add_two n
  unfold Lz
  omega

/-- **Every odd Q6SER cell of a column `j < wordLengthR5 n` is in the lane box**
(`P7RegionShallow.qGeoBoxOK`: `x ∈ [-98, 31]`, `y ∈ [-1, 25]`, `z ∈ [-18, 7]`). -/
theorem q6_box (n : ℕ) {j g : ℕ} (hj : j < ScaleR5.wordLengthR5 n) (hg : g < 7)
    {q : ℤ × ℤ × ℤ} (hq : q ∈ qGeo true g) :
    InLaneBox n (R5PayloadScale.r5C n) 0 (cp (j : ℤ) q) := by
  have hbox := P7RegionShallow.qGeoBoxOK_true
  simp only [P7RegionShallow.qGeoBoxOK, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hbox
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := hbox g hg q hq
  obtain ⟨c0, c1, c2⟩ := cp_coords (j : ℤ) q
  have hC := R5PayloadScale.r5C_add_two n
  have hh := (P7RegionOwned.scale_facts n).2.2.2
  refine ⟨R5PayloadScale.r5C_le_Lz n, by simpa using hh, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [c0]; omega
  · rw [c0]; omega
  · rw [c1]; omega
  · rw [c1]; omega
  · rw [c2]; omega
  · rw [c2]; omega

/-- `q6Lane` cells lie in their block. -/
theorem q6_home (n : ℕ) (c : Macro) (p : Cell) (hp : p ∈ q6Lane n c) :
    blockIndex (ReprR5.blockScale n) p = slice.embed c := by
  obtain ⟨e, rfl, j, hj, g, hg, q, hq, -, rfl, -⟩ := hp
  exact P7RegionOwned.deep_home (q6_box n hj hg hq) e

/-- **Coverage of the real Q6SER row**: every placement of the real odd Q6SER
row of a word of the native length `r5C n + 2`, placed at the receiving end of
`e`, is a `q6Lane` cell of the destination, a handoff cell of `e`, or an
interface cell. -/
theorem qSchedule_owned (n : ℕ) (e : Edge) {S' : System 3 Q6serGen.Label} (b : Bool)
    (w : List Bool) (hlen : w.length = R5PayloadScale.r5C n + 1) {pl : S'.Placement}
    (hpl : pl ∈ Q6serChainMaterial.qSchedule S' (R5PayloadScale.r5C n) (b :: w)) :
    laneCell n e pl.position ∈ q6Lane n (destination e) ∨
      laneCell n e pl.position ∈ handOwn n e ∨ ∃ c, laneCell n e pl.position ∈ portOwn n c := by
  obtain ⟨j, hj, g, hg, -, q, hq, hy⟩ :=
    P7RegionShallow.q6_mem_intake n e (R5PayloadScale.r5C n) b w hlen hpl
  have hL := R5PayloadScale.r5C_add_two n
  simp only [List.length_cons] at hj
  have hj' : j < ScaleR5.wordLengthR5 n := by omega
  by_cases hgd : isGuard q = true
  · exact Or.inr (Or.inl ⟨j, hj', q, hgd, hy⟩)
  · by_cases hport : ∃ c, laneCell n e pl.position ∈ portOwn n c
    · exact Or.inr (Or.inr hport)
    · exact Or.inl ⟨e, rfl, j, hj', g, hg, q, hq, by simpa using hgd, hy,
        fun c hc => hport ⟨c, hc⟩⟩

/-! ## 2. A witness system for the TDN generator cells

`tdnCells` quantifies over a system; placement positions do not depend on it.
This is a one-tile system used only to name a placement. -/

/-- The empty tile. -/
def blankTile : TileType 3 (GluePort PassDriverTDNPieceGenerated.Label) := fun _ => none

/-- **A one-tile system over the TDN labels** (singleton seed). -/
noncomputable def witnessSys : System 3 PassDriverTDNPieceGenerated.Label where
  glue := PassDriverTDNPieceGenerated.physics
  tileSet := {blankTile}
  seed := System.SingletonRoot.raw 0 blankTile
  temperature := 1
  temperature_pos := Nat.one_pos
  seed_finite := by rw [System.SingletonRoot.raw_support]; exact Set.finite_singleton _
  seed_isAssembly := System.SingletonRoot.raw_isAssembly _ _
  seed_usesOnly := by
    intro p t ht
    by_cases hp : p = 0
    · subst p
      rw [System.SingletonRoot.raw_root] at ht
      exact Option.some.inj ht ▸ Finset.mem_singleton_self _
    · rw [System.SingletonRoot.raw_of_ne blankTile hp] at ht
      cases ht
  seed_stable := stable_one_of_bindingConnected
    (System.SingletonRoot.raw_bindingConnected _ _ _)

/-- The last station of an all-zero row reads `0` with empty suffix. -/
theorem last_station (j : Fin 12) (p : Bool) (k : ℕ) :
    (((), false, ([] : List Bool)) : Unit × Bool × List Bool) ∈
      (PassDriverTdnKPass.tdnDriver j p).stations () (false :: List.replicate k false) := by
  induction k with
  | zero => exact List.mem_cons_self
  | succ k ih =>
    set_option backward.isDefEq.respectTransparency false in
      rw [List.replicate_succ, PassDriver.Driver.stations_cons]
    exact List.mem_cons_of_mem _ ih

/-! ## 3. (a) The collision with `passTemplates` -/

/-- **The final chain-0 TDN pass in the receiver's lane frame**: pass `11` of
site `c0tdn`, sender `b` on side `s`, places the leg-local cell `u` on the lane
cell `q` of edge `(b, s)` with `q = (u.x, u.y - 17, u.z + 7)`. -/
theorem final_c0_place (n : ℕ) (b : Macro) (s : Side) (u : Pt) (q : Position 3)
    (h0 : q 0 = u.1) (h1 : q 1 = u.2.1 - 17) (h2 : q 2 = u.2.2 + 7) :
    RetentionR5Home.place n (slice.embed b) (s : ℕ) ((leg n .c0tdn).place 11 u) =
      laneCell n (b, s) q := by
  rw [RetentionR5Commit.place_eq_at, RetentionR5Commit.at_recv n _ s]
  unfold R5LaneR5.laneCell
  rw [embed_destination (b, s)]
  dsimp only
  congr 1
  rw [rot_eq_rotSide]
  unfold R5LaneR5.lanePt
  rw [h0, h1, h2]
  have hc := RetentionR5Home.scale_eq n
  obtain ⟨u1, u2, u3⟩ := u
  fin_cases s <;>
    simp [RetentionR5Commit.recv, RetentionR5Commit.dirOf, rotSide, gX, gY,
      RetentionR5Home.leg, RetentionR5Home.Leg.place, ScaleR5.rot,
      ScaleR5.px] <;>
    omega

/-- The colliding chain-frame point: last column `r5C n + 1`, geometry-0 cell
`(-1,-1,2)`. -/
def collQ (n : ℕ) : Position 3 :=
  cp (((R5PayloadScale.r5C n + 1 : ℕ)) : ℤ) ((-1 : ℤ), (-1 : ℤ), (2 : ℤ))

theorem collQ_coords (n : ℕ) :
    collQ n 0 = 32 * ((R5PayloadScale.r5C n : ℤ) + 1) - 1 ∧ collQ n 1 = -1 ∧ collQ n 2 = 2 := by
  obtain ⟨c0, c1, c2⟩ := cp_coords (((R5PayloadScale.r5C n + 1 : ℕ)) : ℤ)
    ((-1 : ℤ), (-1 : ℤ), (2 : ℤ))
  simp only at c0 c1 c2
  refine ⟨?_, c1, c2⟩
  unfold collQ
  rw [c0]
  push_cast
  ring

theorem collQ_geo : ((-1 : ℤ), (-1 : ℤ), (2 : ℤ)) ∈ qGeo true 0 :=
  P7RegionShallow.odd_sameParity_overlap.2.1

theorem collQ_box (n : ℕ) : InLaneBox n (R5PayloadScale.r5C n) 0 (collQ n) :=
  q6_box n (by have := R5PayloadScale.r5C_add_two n; omega) (by norm_num) collQ_geo

/-- The colliding cell is no interface cell (its chain height is `-1`, the
gate and reader are at height `1`). -/
theorem collQ_not_port (n : ℕ) (e : Edge) (c : Macro) : laneCell n e (collQ n) ∉ portOwn n c := by
  rintro ⟨r, -, hr⟩
  have h := (P7RegionOwned.lane_port (collQ_box n) e r hr.symm).2.1
  have := (collQ_coords n).2.1
  omega

/-- The leg-local TDN cell of the collision: `(32 (r5C n + 1) - 1, 16, -5)`, the odd
bit-0 station cell `(-1,16,-5)` at slot `0`. -/
def collU (n : ℕ) : Pt := ((-1 : ℤ) + 32 * ((R5PayloadScale.r5C n : ℤ) + 1), 16, -5)

/-- **The colliding leg-local cell is a generated TDN cell**: the odd (`o`)
station table for bit `0` of `TDN.12` contains `(-1,16,-5)`; on the row
`0^(r5C n + 2)` its last station (slot `0`) places it at `collU n`. -/
theorem collU_mem_tdnCells (n : ℕ) : collU n ∈ R5ChainTemplatesGen.tdnCells n := by
  have hmem : ((-1 : ℤ), (16 : ℤ), (-5 : ℤ)) ∈ PassDriverTdnKTables.stationCells true false :=
    P7RegionShallow.odd_sameParity_overlap.1
  obtain ⟨e, he, hec⟩ := PassDriverTdnKTables.exists_mkE
    (PassDriverTdnKTables.stationRows_length 11 true false) hmem
  obtain ⟨pl, hpl, hpos⟩ := PassDriverTdnKPass.passSched_mem (S := witnessSys)
    (b := false) (w := List.replicate (R5PayloadScale.r5C n + 1) false)
    (u := (0 : Position 3)) (p := true) 11 _
    (last_station 11 true (R5PayloadScale.r5C n + 1)) e he
  refine ⟨11, witnessSys, true, false, List.replicate (R5PayloadScale.r5C n + 1) false, 0,
    ?_, pl, ?_, ?_⟩
  · rw [List.length_replicate, Lz_eq]; push_cast; ring
  · unfold PassDriverTdnKPass.fullSched
    simp [hpl]
  · rw [hpos, R5ChainTdnBox.legLocal_cAt_slot, hec, List.length_replicate]
    simp only [List.length_nil, CharP.cast_eq_zero, mul_zero, sub_zero, collU]
    push_cast
    ring_nf

/-- **(a) The collision.**  For every `n` and edge `e`, the lane cell
`laneCell n e (collQ n)` is a crossing cell of the sender `e.1` for
`passTemplates n`, a `q6Lane` cell of `destination e`, and in no handoff set. -/
theorem passTemplates_q6_collision (n : ℕ) (e : Edge) :
    laneCell n e (collQ n) ∈ crossCells n (R5ChainCrossSplit.passTemplates n) e.1 ∧
      laneCell n e (collQ n) ∈ q6Lane n (destination e) ∧
      ∀ e', laneCell n e (collQ n) ∉ handOwn n e' := by
  obtain ⟨b, s⟩ := e
  obtain ⟨q0, q1, q2⟩ := collQ_coords n
  refine ⟨⟨⟨⟨s, .c0tdn, 11, by norm_num [RetentionR5Home.leg],
      by norm_num [RetentionR5Home.leg], collU n,
      (R5ChainCrossSiteExact.passTemplates_cells_exact n .c0tdn 11 (collU n)).2
        (collU_mem_tdnCells n), ?_⟩, ?_⟩, fun c => collQ_not_port n (b, s) c⟩, ?_, ?_⟩
  · refine (final_c0_place n b s (collU n) (collQ n) ?_ ?_ ?_).symm <;>
      simp only [collU] <;> omega
  · rw [P7RegionOwned.deep_home (collQ_box n) (b, s)]
    intro h
    exact destination_ne_source (b, s) (embed_injective h)
  · exact ⟨(b, s), rfl, R5PayloadScale.r5C n + 1,
      by have := R5PayloadScale.r5C_add_two n; omega, 0, by norm_num, _, collQ_geo,
      P7RegionShallow.odd_sameParity_overlap.2.2.2.2, rfl, fun c => collQ_not_port n (b, s) c⟩
  · intro e' hp
    obtain ⟨j, hj, t, ht, heq⟩ := handOwn_mem hp
    have hH := RetentionR5Home.halfScale_eq n
    have hW := RetentionR5SeedLayout.half_ge_width n
    have hL := Lz_eq n
    have hh := (P7RegionOwned.scale_facts n).2.2.2
    have hs1 : InStrip (ReprR5.halfScale n) s
        (rotSide s (gX n + collQ n 0 + 1, gY n + collQ n 1 - 1, collQ n 2)) := by
      apply strip_rotSide <;> simp only [gX, gY, q0, q1, q2] <;> omega
    change at_ n (slice.embed (destination (b, s)))
        (rotSide s (gX n + collQ n 0 + 1, gY n + collQ n 1 - 1, collQ n 2)) = _ at heq
    obtain ⟨-, -, hw⟩ := stripAt_inj n hs1 (guard_strip n e'.2 hj ht) heq
    have hy := congrArg (fun w : Pt => w.2.1) hw
    simp only [q1] at hy
    rcases ht with rfl | rfl <;> omega

/-! ## 4. Shallow crossings of lane cells (any templates) -/

/-- Off the lane's own face, every lane-box cell at chain height `≤ 8` is at
receiver depth `≥ 123`. -/
theorem offFace_depth {n C K : ℕ} {q : Position 3} (hb : InLaneBox n C K q) (hy : q 1 ≤ 8)
    (s f : Fin 4) (hne : f ≠ s) :
    123 ≤ RetentionR5Notch.depthOf (ReprR5.halfScale n) f (lanePt n s q) := by
  obtain ⟨hH, hgap, hL, hh⟩ := P7RegionOwned.scale_facts n
  have := hb.hC; have := hb.x_lo; have := hb.x_hi; have := hb.y_lo
  rw [hH]
  fin_cases s <;> fin_cases f <;>
    simp [RetentionR5Notch.depthOf, R5LaneR5.lanePt, rotSide, gX, gY] at hne ⊢ <;>
    omega

theorem face_of_vec_eq (f g : Fin 4)
    (h : RetentionR5Home.vec (RetentionR5Commit.dirOf f) =
      RetentionR5Home.vec (RetentionR5Commit.dirOf g)) : f = g := by
  fin_cases f <;> fin_cases g <;>
    simp [RetentionR5Commit.dirOf, RetentionR5Home.vec] at h ⊢

/-- **A shallow crossing of a lane cell is a final TDN cell in the consumer
frame** (any templates): if the lane cell `q` of edge `e` (lane box, chain
height in `[-1, 8]`) is a crossing cell of `b`, then `b = e.1` and the crossing
is a final-pass template cell `u` with `u = (q.x, q.y + 17, q.z - 7)`. -/
theorem shallow_final {n C K : ℕ} {tpl : PassTemplates n} {q : Position 3}
    (hb : InLaneBox n C K q) (hylo : -1 ≤ q 1) (hyhi : q 1 ≤ 8) (e : Edge) (b : Macro)
    (hc : laneCell n e q ∈ crossCells n tpl b) :
    b = e.1 ∧ ∃ (side : Fin 4) (s : Site) (i : ℤ) (u : Pt),
      (leg n s).lo ≤ i ∧ i ≤ (leg n s).hi ∧ u ∈ tpl.cells s i ∧ IsFinal s i ∧
      u.1 = q 0 ∧ u.2.1 = q 1 + 17 ∧ q 2 = 7 + u.2.2 := by
  have hsrc : b = e.1 := by
    obtain ⟨f, hblk, hd⟩ := R5ServiceModel.transit_depth_le hc.1
    have hhome := P7RegionOwned.deep_home hb e
    rw [hhome] at hblk
    have hd' := hd
    rw [← hblk] at hd'
    unfold R5LaneR5.laneCell at hd'
    rw [R5ServiceModel.centred_at] at hd'
    have hf : f = e.2 := by
      by_contra hne
      have := offFace_depth hb hyhi e.2 f hne
      omega
    rw [hf, embed_destination e] at hblk
    exact (embed_injective (add_right_cancel hblk)).symm
  refine ⟨hsrc, ?_⟩
  subst hsrc
  obtain ⟨side, s, i, hlo, hhi, u, hu, hp⟩ := hc.1.1
  have hne := hc.1.2
  have hout : ¬ InCube (ReprR5.halfScale n) (ScaleR5.rot ((leg n s).place i u) side) := by
    intro hin
    apply hne
    rw [hp, RetentionR5Commit.place_eq_at]
    exact RetentionR5Commit.blockIndex_at n _ hin
  have hs := RetentionR5Commit.strip_of_outside n side s i u hlo hhi (tpl.box s i u hu) hout
  have hsrcblk : blockIndex (ReprR5.blockScale n) (laneCell n e q) =
      slice.embed e.1 + RetentionR5Home.vec (RetentionR5Commit.dirOf
        (RetentionR5Commit.face side s)) := by
    rw [hp, RetentionR5Commit.place_eq_at,
      RetentionR5Commit.at_recv n (slice.embed e.1) (RetentionR5Commit.face side s)]
    exact RetentionR5Commit.blockIndex_at n _
      (RetentionR5Commit.inCube_of_inStrip (RetentionR5Commit.half_ge' n) hs)
  rw [P7RegionOwned.deep_home hb e, embed_destination e] at hsrcblk
  have hf : RetentionR5Commit.face side s = e.2 :=
    (face_of_vec_eq e.2 _ (add_left_cancel hsrcblk)).symm
  have hcoordE : RetentionR5Commit.recv (ScaleR5.scaleR5 n) e.2
      (ScaleR5.rot ((leg n s).place i u) side) = lanePt n e.2 q := by
    have h := hp
    unfold R5LaneR5.laneCell at h
    rw [RetentionR5Commit.place_eq_at,
      RetentionR5Commit.at_recv n (slice.embed e.1) (RetentionR5Commit.face side s), hf,
      ← embed_destination e] at h
    have h' := congrArg (R5ServiceModel.centred n (slice.embed (destination e))) h
    simpa only [R5ServiceModel.centred_at] using h'.symm
  have hcoordF : RetentionR5Commit.recv (ScaleR5.scaleR5 n) (RetentionR5Commit.face side s)
      (ScaleR5.rot ((leg n s).place i u) side) =
      lanePt n (RetentionR5Commit.face side s) q := by
    rw [hf]; exact hcoordE
  have hd : 113 ≤ RetentionR5Notch.depthOf (ReprR5.halfScale n) (RetentionR5Commit.face side s)
      (RetentionR5Commit.recv (ScaleR5.scaleR5 n) (RetentionR5Commit.face side s)
        (ScaleR5.rot ((leg n s).place i u) side)) := by
    rw [hf, hcoordE, R5ChainCrossSelectedDepth.selected_depth]
    omega
  obtain ⟨hsite, hdepth, -⟩ :=
    RetentionR5Notch.notch_is_tdn12 n side s i u hlo hhi (tpl.box s i u hu) hout hd
  rw [hf, hcoordE, R5ChainCrossSelectedDepth.selected_depth] at hdepth
  have hx := R5ChainCrossFinalX.final_local_x n side s i u q hsite hcoordF
  have hz := congrFun hp 2
  have hslic : (slice.embed e.1) 2 = 0 := rfl
  rw [R5ChainCrossStageDepth.laneCell_z, RetentionR5Home.place_z, hslic, mul_zero, zero_add,
    R5ChainCrossFinalZ.final_site_z n s i u hsite] at hz
  exact ⟨side, s, i, u, hlo, hhi, hu, hsite, hx.symm, by omega, by omega⟩

/-! ## 5. Even final passes -/

theorem tdnEven_sub (n : ℕ) {v : Pt} (hv : v ∈ tdnEven n) : v ∈ R5ChainTemplatesGen.tdnCells n := by
  obtain ⟨j, S, bb, w, u, hw, pl, hpl, rfl⟩ := hv
  exact ⟨j, S, false, bb, w, u, hw, pl, hpl, rfl⟩

section Shape

open Tile.Section4.Round3.PassDriverTdnKPass
open Tile.Section4.Round3.PassDriverTdnKTables
open Tile.Section4.Round3.R5ChainTdnBox

/-- **An even TDN cell is an even piece cell at an admissible slot**, in the
leg-local frame (the parity-retaining form of
`R5ChainCrossTdnPhysicalShape.tdnCells_physical_shape`). -/
theorem tdnEven_shape (n : ℕ) {v : Pt} (hv : v ∈ tdnEven n) :
    ∃ (m k : ℕ) (κ : Kind) (c : ℤ × ℤ × ℤ), (m : ℤ) + 1 = Lz n ∧ c ∈ kCells false κ ∧
      slotOK m k κ ∧ v = (c.1 - 32 * (k : ℤ) + 32 * (m : ℤ), c.2.1, c.2.2) := by
  obtain ⟨j, S, b, w, u, hw, pl, hpl, rfl⟩ := hv
  refine ⟨w.length, ?_⟩
  unfold fullSched at hpl
  rcases List.mem_append.mp hpl with hpl | hpl
  · rcases List.mem_append.mp hpl with hpl | hpl
    · rcases List.mem_append.mp hpl with hpl | hpl
      · obtain ⟨t, ht, e, he, hpos⟩ := passSched_cell j pl hpl
        refine ⟨t.2.2.length, .st t.2.1, e.cell, hw, mem_mkE he, ?_, ?_⟩
        · have h := (tdnDriver j false).stations_length_lt _ _ t ht
          simp only [List.length_cons] at h
          show t.2.2.length ≤ w.length
          omega
        · rw [hpos, legLocal_cAt_slot]
      · obtain ⟨e, he, hpos⟩ := preSched_cell j pl hpl
        refine ⟨0, .pre, e.cell, hw, mem_mkE he, rfl, ?_⟩
        rw [hpos, ← slot_zero e.cell, legLocal_cAt_slot]
        simp
    · obtain ⟨t, ht, e, he, hpos, hphase⟩ :=
        R5ChainCrossTdnPhase.segSched_phase_slot j S false b w u pl hpl
      have hcell := mem_mkE he
      rcases hphase with ⟨h1, h0⟩ | ⟨h1, hk⟩
      · rw [h1] at hcell
        refine ⟨w.length - t.2.2.length, .segE, e.cell, hw, hcell, h0, ?_⟩
        rw [hpos, legLocal_cAt_slot]
      · rw [h1] at hcell
        refine ⟨w.length - t.2.2.length, .segW, e.cell, hw, hcell, ⟨hk, Nat.sub_le _ _⟩, ?_⟩
        rw [hpos, legLocal_cAt_slot]
  · simp only [hdSched, Tile.Section4.Round3.PassDriverTdnKPass.piece,
      List.map_map, List.mem_map, Function.comp_apply] at hpl
    obtain ⟨e, he, rfl⟩ := hpl
    refine ⟨w.length, .head, e.cell, hw, mem_mkE he, rfl, ?_⟩
    show legLocal w u (Geometry.Position.translate
        (Geometry.Position.translate u (west w.length))
        (Tile.Section4.Round3.PassDriverTDNPieceGenerated.cellPos e.cell)) = _
    rw [hd_pos, legLocal_cAt_slot]

end Shape

/-- Crossing cells are monotone in the templates. -/
theorem crossCells_mono {n : ℕ} {tpl tpl' : PassTemplates n}
    (h : ∀ s i u, u ∈ tpl.cells s i → u ∈ tpl'.cells s i) {b : Macro} {p : Cell}
    (hp : p ∈ crossCells n tpl b) : p ∈ crossCells n tpl' b := by
  obtain ⟨⟨⟨side, s, i, hlo, hhi, u, hu, rfl⟩, hne⟩, hport⟩ := hp
  exact ⟨⟨⟨side, s, i, hlo, hhi, u, h s i u hu, rfl⟩, hne⟩, hport⟩

theorem even_cross_sub {n : ℕ} {b : Macro} {p : Cell}
    (hp : p ∈ crossCells n (evenTemplates n) b) :
    p ∈ crossCells n (R5ChainCrossSplit.passTemplates n) b :=
  crossCells_mono (tpl := evenTemplates n) (fun _ _ _ hu => hu.1) hp

/-- **(b) No even crossing cell is a `q6Lane` cell**: a deep one by depth, a
shallow one by `shallow_final`, `tdnEven_shape` and the static seam
(`seam_static_guards`, even TDN against odd Q6SER meets only at guards). -/
theorem q6_not_cross (n : ℕ) {b c : Macro} {p : Cell}
    (hp : p ∈ crossCells n (evenTemplates n) b) (hq : p ∈ q6Lane n c) : False := by
  obtain ⟨e, -, j, hj, g, hg, q, hq6, hguard, rfl, -⟩ := hq
  have hbox := q6_box n hj hg hq6
  obtain ⟨c0, c1, c2⟩ := cp_coords (j : ℤ) q
  have hqy := R5ServiceSeam.qGeo_low true hg hq6
  by_cases hy : 9 ≤ (cp (j : ℤ) q) 1
  · exact P7RegionOwned.deep_not_cross hbox hy e _ b hp
  · obtain ⟨-, side, s, i, u, hlo, hhi, hu, hfin, hx, hyu, hz⟩ :=
      shallow_final hbox (by rw [c1]; exact hqy) (by omega) e b hp
    obtain ⟨m, k, κ, c', hm, hc', hk, rfl⟩ := tdnEven_shape n (hu.2 hfin)
    obtain ⟨a0, a1, a2⟩ := R5ServiceSeam.cAt_consumer_coords m k c'
    have heq : PassDriverTdnKPass.cAt (PassDriverTdnKPass.consumerBase m)
        (PassDriverTdnKPass.slot c' k) = cp (j : ℤ) q := by
      apply PassDriverTdnKPass.pos_ext
      · rw [a0]; simp only at hx; omega
      · rw [a1]; simp only at hyu; omega
      · rw [a2]; simp only at hz; omega
    have hL := Lz_eq n
    have hjm : j ≤ m := by
      have : (j : ℤ) < Lz n := by unfold Lz; exact_mod_cast hj
      omega
    have hg' := R5ServiceSeam.seam_static_guards false κ hc' m k hk hg hq6 j hjm heq
    have : isGuard q = true := by rcases hg' with rfl | rfl <;> decide
    rw [hguard] at this
    exact Bool.false_ne_true this

/-! ## 6. The full instance -/

end Tile.Section4.Round3.R5NativeWritersFull

#print axioms Tile.Section4.Round3.R5NativeWritersFull.q6_box
#print axioms Tile.Section4.Round3.R5NativeWritersFull.qSchedule_owned
#print axioms Tile.Section4.Round3.R5NativeWritersFull.final_c0_place
#print axioms Tile.Section4.Round3.R5NativeWritersFull.collU_mem_tdnCells
#print axioms Tile.Section4.Round3.R5NativeWritersFull.passTemplates_q6_collision
#print axioms Tile.Section4.Round3.R5NativeWritersFull.shallow_final
#print axioms Tile.Section4.Round3.R5NativeWritersFull.tdnEven_shape
#print axioms Tile.Section4.Round3.R5NativeWritersFull.q6_not_cross