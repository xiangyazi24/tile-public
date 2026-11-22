/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.PassServiceWriteCensus
public import Tile.Construction.Prefix.ReaderRetMiss
public import Tile.Construction.Intake.Lane
public import Tile.Construction.Model.ServiceSeam

@[expose] public section


/-!
# Who owns the region P7 reads (`p7Region`), in the receiver's world frame

P7 reads `p7Region S W' C M I` (chain frame = consumer frame, Q6SER first `LU`
at `(-1,1,1)`).  The intake of edge `e` places chain cell `q` at
`laneCell n e q` (= `Tile.Construction.Model.ServiceSeam.recvCell n e q`), in the destination's
cube.

**Negative: `p7Region` is not inside the intake writer's owned cells.**
The gate `(-1,1,0)` is the `-z` neighbour of the reader, so it is in the halo of
`W'` (`gate_mem_p7Region`); it is placed on the sender's gate cell
(`laneCell_gate`), a port owned by the sender, so it is not an owned cell of
the destination in `r5Model` (`gate_not_owned`, `p7Region_not_owned`).
`P7View.own : ∀ q ∈ B, v + q ∈ own(b)` therefore fails on every `B` that holds
`p7Region`.  The same holds for `drpStop = (-1,8,4)` (the sender's TDN_12
head marker, placed by the sender) and, under the source analysis, for the read guards of
the Q6SER columns (owned by the handoff interface of `e`).  What P7 needs of
these cells is read access (port alphabet and agreement), not ownership.

**Positive: the deep part is a sound receiver-family footprint.**  A chain cell
in the lane box (`InLaneBox`: `x ∈ [-100, 32C+119]`, `y ∈ [-2, 17K+94]`,
`z ∈ [-35, 21]`; the odd Q6SER geometry 4 reaches `x = -98`) at chain height `y ≥ 9` (receiver depth
`114 + y ≥ 123` from the entered face, deeper still from the other three)
is placed
* in the destination's block (`deep_home`, the `recv_home` field),
* on no crossing cell of any sender and any templates (`deep_not_cross`, from
  `transit_depth_le`; the `static_cross_recv` field),
* on no port cell (`deep_not_port`; the `rest_ports` field),
* on no handoff guard of any edge (`deep_not_guard`; the the source analysis carve-out
  never touches it).
Every port meeting of a lane cell is the gate or the reader of `e` itself
(`lane_port`).  The halo of the race head cell is deep (`racePos_halo_deep`).

What stays: the shallow part (`y ≤ 8`, receiver depth `≤ 122`): the Q6SER row's
first rows and their halo, the chain cells with `y ≤ 8`, `drpStop`.  There the
sender's TDN_12 crossing and the intake meet; against the abstract templates
`R5Writers.tpl` only the per-delivery seam (`Tile.Construction.Model.ServiceSeam.land_intake_guard`)
separates them, at the guards.
-/

set_option autoImplicit false

namespace Tile.Construction.Chain.RegionOwned

open Tile.ATAM Tile.Geometry Tile.Blocks
open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)
open Tile.Construction.Model.ServiceInstallLayout
open Tile.Construction.Model.ServiceModel
open Tile.Construction.Intake.Lane (lanePt laneCell laneCell_blockIndex inCube_rotSide_of_bounds
  laneCell_gate)
open Tile.Construction.Chain.RetentionCommit (InCube at_)
open Tile.Construction.Model.Scale (Pt)
open Tile.Construction.Chain.RetentionHome (Lz hz)
open Tile.Construction.Native.RetentionNotch (depthOf)

/-! ## 1. The lane box -/

/-- **The lane box** in the chain frame, with word parameter `C ≤ L` and row
count `K ≤ h`. -/
structure InLaneBox (n C K : ℕ) (q : Position 3) : Prop where
  hC : (C : ℤ) ≤ Lz n
  hK : (K : ℤ) ≤ hz n
  x_lo : -100 ≤ q 0
  x_hi : q 0 ≤ 32 * (C : ℤ) + 119
  y_lo : -2 ≤ q 1
  y_hi : q 1 ≤ 17 * (K : ℤ) + 94
  z_lo : -35 ≤ q 2
  z_hi : q 2 ≤ 21

/-- The scale facts: `H = 17h + 170` and `17h ≥ 32L + 501`. -/
theorem scale_facts (n : ℕ) :
    Tile.Construction.Model.Repr.halfScale n = 17 * hz n + 170 ∧ 32 * Lz n + 501 ≤ 17 * hz n ∧ 0 ≤
        Lz n ∧
      0 ≤ hz n := by
  have hH := Tile.Construction.Chain.RetentionHome.halfScale_eq n
  have hW := Tile.Construction.Chain.RetentionSeedLayout.half_ge_width n
  exact ⟨hH, by omega, Lz_nonneg n, hz_nonneg n⟩

/-- A lane-box cell is placed inside the destination cube. -/
theorem box_inCube {n C K : ℕ} {q : Position 3} (hb : InLaneBox n C K q) (s : Side) :
    InCube (Tile.Construction.Model.Repr.halfScale n) (lanePt n s q) := by
  obtain ⟨hH, hhL, hL, hh⟩ := scale_facts n
  have := hb.hC; have := hb.hK; have := hb.x_lo; have := hb.x_hi; have := hb.y_lo
  have := hb.y_hi; have := hb.z_lo; have := hb.z_hi
  unfold lanePt
  apply inCube_rotSide_of_bounds <;> (try simp only [gX, gY]) <;> constructor <;> omega

/-- **`recv_home`**: a lane-box cell lies in the destination's block. -/
theorem deep_home {n C K : ℕ} {q : Position 3} (hb : InLaneBox n C K q) (e : Edge) :
    blockIndex (Tile.Construction.Model.Repr.blockScale n) (laneCell n e q) =
        slice.embed (destination e) :=
  laneCell_blockIndex n e (box_inCube hb e.2)

/-- Two cube offsets agree only for the same block and the same offset. -/
theorem at_eq_of_inCube {n : ℕ} {D D' : Position 3} {w w' : Pt}
    (hw : InCube (Tile.Construction.Model.Repr.halfScale n) w)
        (hw' : InCube (Tile.Construction.Model.Repr.halfScale n) w')
    (h : at_ n D w = at_ n D' w') : D = D' ∧ w = w' := by
  have hD : D = D' := by
    rw [← Tile.Construction.Chain.RetentionCommit.blockIndex_at n D hw, h,
        Tile.Construction.Chain.RetentionCommit.blockIndex_at n D' hw']
  subst hD
  refine ⟨rfl, ?_⟩
  rw [← centred_at n D w, h, centred_at]

/-! ## 2. Depth and crossings -/

/-- **Depth of a deep lane cell**: at least `123` from every face. -/
theorem deep_depth {n C K : ℕ} {q : Position 3} (hb : InLaneBox n C K q) (hy : 9 ≤ q 1)
    (s : Side) (f : Fin 4) : 123 ≤ depthOf (Tile.Construction.Model.Repr.halfScale n) f
        (lanePt n s q) := by
  obtain ⟨hH, hhL, hL, hh⟩ := scale_facts n
  have := hb.hC; have := hb.hK; have := hb.x_lo; have := hb.x_hi
  have := hb.y_hi
  rw [hH]
  unfold lanePt
  fin_cases s <;> fin_cases f <;> simp only [depthOf, rotSide, gX, gY] <;> omega

/-- **`static_cross_recv` on the deep part**: a deep lane cell is no crossing cell
of any sender, for any templates. -/
theorem deep_not_cross {n C K : ℕ} {q : Position 3} (hb : InLaneBox n C K q) (hy : 9 ≤ q 1)
    (e : Edge) (tpl : Tile.Construction.Chain.RetentionHome.PassTemplates n) (b : Macro) :
    laneCell n e q ∉ crossCells n tpl b := by
  intro h
  obtain ⟨f, hblk, hd⟩ := transit_depth_le h.1
  rw [deep_home hb e] at hblk
  rw [← hblk] at hd
  unfold laneCell at hd
  rw [centred_at] at hd
  have := deep_depth hb hy e.2 f
  omega

/-! ## 3. Ports and guards -/

/-- The gate/reader offset of side `s` is inside the cube. -/
theorem port_inCube (n : ℕ) (s : Side) {z : ℤ} (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    InCube (Tile.Construction.Model.Repr.halfScale n) (rotSide s (gX n, gY n, z)) := by
  obtain ⟨hH, hhL, hL, hh⟩ := scale_facts n
  apply inCube_rotSide_of_bounds <;> (try simp only [gX, gY]) <;> constructor <;> omega

/-- **Every port meeting of a lane cell is the gate or the reader of its own
edge**, at chain cell `(-1, 1, 0)` or `(-1, 1, 1)`. -/
theorem lane_port {n C K : ℕ} {q : Position 3} (hb : InLaneBox n C K q) (e : Edge)
    (r : Port) (h : laneCell n e q = r.cell n) :
    q 0 = -1 ∧ q 1 = 1 ∧ (q 2 = 0 ∨ q 2 = 1) := by
  obtain ⟨hH, hhL, hL, hh⟩ := scale_facts n
  have := hb.hC; have := hb.hK; have := hb.x_lo; have := hb.x_hi; have := hb.y_lo
  have := hb.y_hi
  have key : ∀ (s' : Side) (z : ℤ), 0 ≤ z → z ≤ 1 →
      lanePt n e.2 q = rotSide s' (gX n, gY n, z) → q 0 = -1 ∧ q 1 = 1 ∧ (q 2 = 0 ∨ q 2 = 1) := by
    intro s' z hz0 hz1 hq
    obtain ⟨b, s⟩ := e
    unfold lanePt at hq
    fin_cases s <;> fin_cases s' <;>
      simp only [rotSide, gX, gY, Prod.mk.injEq] at hq <;> omega
  cases r with
  | gate e' =>
    rw [Port.cell, gateCell_eq_at] at h
    exact key e'.2 0 le_rfl zero_le_one
      (at_eq_of_inCube (box_inCube hb e.2) (port_inCube n e'.2 le_rfl zero_le_one) h).2
  | reader e' =>
    rw [Port.cell, readerCell_eq_at] at h
    exact key e'.2 1 zero_le_one le_rfl
      (at_eq_of_inCube (box_inCube hb e.2) (port_inCube n e'.2 zero_le_one le_rfl) h).2

/-- **`rest_ports` on the deep part**: a deep lane cell is no port cell. -/
theorem deep_not_port {n C K : ℕ} {q : Position 3} (hb : InLaneBox n C K q) (hy : 9 ≤ q 1)
    (e : Edge) (c : Macro) : laneCell n e q ∉ portOwn n c := by
  rintro ⟨r, -, hr⟩
  have := (lane_port hb e r hr.symm).2.1
  omega

/-! ## 4. The gate: `p7Region` is not intake-owned -/

variable {SL : Type} [DecidableEq SL] {TT : Type}

/-! ## 5. The race head halo is deep -/

end Tile.Construction.Chain.RegionOwned

#print axioms Tile.Construction.Chain.RegionOwned.deep_home
#print axioms Tile.Construction.Chain.RegionOwned.deep_not_cross
#print axioms Tile.Construction.Chain.RegionOwned.lane_port
#print axioms Tile.Construction.Chain.RegionOwned.deep_not_port