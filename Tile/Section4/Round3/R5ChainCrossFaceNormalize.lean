/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.P7RegionOwned
public import Tile.Section4.Round3.R5ChainCrossSplit
public import Tile.Section4.Round3.R5PayloadScale
public import Tile.Section4.Round3.R5LaneExtra
public import Tile.Section4.Round3.P5ScheduleEntryPieces

@[expose] public section


/-!
# P7 global face normalization

A shallow chain cell (local y <= 8) can cross only the face selected by its
lane rotation.  Consequently a crossing occurrence of laneCell n e q is
owned by the source macroblock e.1, uniformly in all four rotations.

The only finite computation here is over the fixed chainTmpl literals.
No world/reachability statement is used.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5ChainCrossFaceNormalize

open Tile.ATAM Tile.Geometry Tile.Blocks
open Tile.ATAM.R5Service (Macro Side Edge Cell)
open Tile.Section4.Round3.R5ServiceInstallLayout
open Tile.Section4.Round3.R5ServiceModel
open Tile.Section4.Round3.R5LaneR5
open Tile.Section4.Round3.P7RegionOwned
open Tile.Section4.Round3.RetentionR5Home (Lz hz vec)
open Tile.Section4.Round3.RetentionR5Notch (depthOf)
open Tile.Section4.Round3.ProbeScheduleIdx
open Tile.Section4.Round3.P5ScheduleEntryPieces (chainParts)
open Tile.Section4.Round3.Q6serGen (CKind chainTmpl)
open Tile.Section4.Round3.R5LaneExtra (keyPos)

/-! ## 1. Finite literal gate for shallow chain cells -/

/-- The exact local-x alternatives that can occur at height at most 8.

This deliberately excludes Q/W/HS/X.  The exclusion is not an assumption:
the Boolean theorem below checks every literal entry of every CKind. -/
def ShallowLocal (K : CKind) (t : ℤ × ℤ × ℤ × ℕ) : Prop :=
  2 ≤ t.2.1 ∧
    ((K = .P  ∧ (-1 : ℤ) ≤ t.1 ∧ t.1 ≤ 0) ∨
     (K = .F  ∧ (-1 : ℤ) ≤ t.1 ∧ t.1 ≤ 31) ∨
     (K = .M  ∧ (-1 : ℤ) ≤ t.1 ∧ t.1 ≤ 31) ∨
     (K = .HE ∧ (-35 : ℤ) ≤ t.1 ∧ t.1 ≤ 0) ∨
     (K = .TC ∧ (31 : ℤ) ≤ t.1 ∧ t.1 ≤ 33))

/-- A computable predicate for the finite shallow literal gate. -/
def shallowRowOK : CKind → (ℤ × ℤ × ℤ × ℕ) → Bool
  | .P, t => decide (t.2.1 ≤ 8 → 2 ≤ t.2.1 ∧ -1 ≤ t.1 ∧ t.1 ≤ 0)
  | .F, t => decide (t.2.1 ≤ 8 → 2 ≤ t.2.1 ∧ -1 ≤ t.1 ∧ t.1 ≤ 31)
  | .M, t => decide (t.2.1 ≤ 8 → 2 ≤ t.2.1 ∧ -1 ≤ t.1 ∧ t.1 ≤ 31)
  | .HE, t => decide (t.2.1 ≤ 8 → 2 ≤ t.2.1 ∧ -35 ≤ t.1 ∧ t.1 ≤ 0)
  | .TC, t => decide (t.2.1 ≤ 8 → 2 ≤ t.2.1 ∧ 31 ≤ t.1 ∧ t.1 ≤ 33)
  | _, t => decide (8 < t.2.1)

/-- Every exact source literal satisfies its kind-specific shallow bound. -/
theorem chainTmpl_shallow_check (K : CKind) :
    (chainTmpl K).all (shallowRowOK K) = true := by
  cases K <;> decide +kernel

theorem chainTmpl_shallow_of_mem {K : CKind}
    {t : ℤ × ℤ × ℤ × ℕ}
    (ht : t ∈ chainTmpl K) (hy : t.2.1 ≤ 8) :
    ShallowLocal K t := by
  have h := List.all_eq_true.mp (chainTmpl_shallow_check K) t ht
  cases K <;> simp [shallowRowOK, ShallowLocal] at h ⊢ <;> omega

/-- The actual chain route with C = r5C n, at shallow height, has
x in [-3, 32*L+1] and y in [2,8].  M is arbitrary. -/
theorem chainIdx_shallow_xy {n M : ℕ} {x : IdxEntry}
    (hx : x ∈ chainIdx (R5PayloadScale.r5C n) M)
    (hy : x.1.2.1 ≤ 8) :
    (-3 : ℤ) ≤ keyPos x.1 0 ∧
      keyPos x.1 0 ≤ 32 * Lz n + 1 ∧
      2 ≤ keyPos x.1 1 ∧ keyPos x.1 1 ≤ 8 := by
  simp only [R5LaneExtra.keyPos_0, R5LaneExtra.keyPos_1]
  have hx' :
      x ∈ chainRouteIdx
        (P5ScheduleEntryPieces.chainParts (R5PayloadScale.r5C n) M) := by
    simpa [ProbeScheduleIdx.chainIdx, P5ScheduleEntryPieces.chainParts] using hx
  obtain ⟨part, hpart, t, ht, hcoord⟩ :=
    R5LaneExtra.mem_chainRouteIdx
      (P5ScheduleEntryPieces.chainParts (R5PayloadScale.r5C n) M) x hx'
  rcases part with ⟨K, c⟩
  have hty : t.2.1 ≤ 8 := by
    rw [hcoord] at hy
    simpa using hy
  have hs := chainTmpl_shallow_of_mem ht hty
  have hcol :=
    (P5ScheduleEntryPieces.mem_chainParts
      (R5PayloadScale.r5C n) M K c).1 hpart
  have hCL :
      (R5PayloadScale.r5C n : ℤ) + 2 = Lz n := by
    have h :=
      congrArg (fun z : ℕ => (z : ℤ))
        (R5PayloadScale.r5C_add_two n)
    simpa [RetentionR5Home.Lz] using h
  rw [hcoord]
  change
    (-3 : ℤ) ≤ 32 * c + t.1 ∧
      32 * c + t.1 ≤ 32 * Lz n + 1 ∧
      2 ≤ t.2.1 ∧ t.2.1 ≤ 8
  cases K <;>
    simp [ShallowLocal] at hs <;>
    simp at hcol <;>
    omega

/-- The same shallow chain cell satisfies the existing P7 lane box.
The z bound is reused from the existing finite chainRouteIdx_box check. -/
theorem chainIdx_shallow_inLaneBox {n M : ℕ} {x : IdxEntry}
    (hx : x ∈ chainIdx (R5PayloadScale.r5C n) M)
    (hy : x.1.2.1 ≤ 8) :
    InLaneBox n (R5PayloadScale.r5C n) 0 (keyPos x.1) := by
  have hxy := chainIdx_shallow_xy hx hy
  have hx' :
      x ∈ chainRouteIdx
        (P5ScheduleEntryPieces.chainParts (R5PayloadScale.r5C n) M) := by
    simpa [ProbeScheduleIdx.chainIdx, P5ScheduleEntryPieces.chainParts] using hx
  have hyz :=
    R5LaneExtra.chainRouteIdx_box
      (P5ScheduleEntryPieces.chainParts (R5PayloadScale.r5C n) M) x hx'
  have hCL :
      (R5PayloadScale.r5C n : ℤ) + 2 = Lz n := by
    have h :=
      congrArg (fun z : ℕ => (z : ℤ))
        (R5PayloadScale.r5C_add_two n)
    simpa [RetentionR5Home.Lz] using h
  have hh : (0 : ℤ) ≤ hz n := (P7RegionOwned.scale_facts n).2.2.2
  rcases hxy with ⟨hxlo, hxhi, hylo, hyhi⟩
  simp only [R5LaneExtra.keyPos_0] at hxlo hxhi
  rcases hyz with ⟨_, _, hzlo, hzhi⟩
  refine ⟨R5PayloadScale.r5C_le_Lz n, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hh
  · simp only [R5LaneExtra.keyPos_0]
    omega
  · simp only [R5LaneExtra.keyPos_0]
    omega
  · simp only [R5LaneExtra.keyPos_1]
    omega
  · simp only [R5LaneExtra.keyPos_1]
    omega
  · simp only [R5LaneExtra.keyPos_2]
    omega
  · simp only [R5LaneExtra.keyPos_2]
    omega

/-! ## 2. Every non-lane face is much deeper than the transit bound -/

/-- If q is in the shallow chain rectangle, every face other than the
lane's selected face has receiver depth at least 123. -/
theorem offFace_depth {n : ℕ} {q : Position 3}
    (hxlo : (-3 : ℤ) ≤ q 0)
    (hxhi : q 0 ≤ 32 * Lz n + 1)
    (hylo : (2 : ℤ) ≤ q 1)
    (hyhi : q 1 ≤ 8)
    (s f : Fin 4) (hne : f ≠ s) :
    123 ≤ depthOf (ReprR5.halfScale n) f (lanePt n s q) := by
  obtain ⟨hH, hgap, hL, hh⟩ := P7RegionOwned.scale_facts n
  rw [hH]
  fin_cases s <;> fin_cases f <;>
    simp [RetentionR5Notch.depthOf, R5LaneR5.lanePt,
      R5ServiceInstallLayout.rotSide,
      R5ServiceInstallLayout.gX, R5ServiceInstallLayout.gY] at hne ⊢ <;>
    omega

/-! ## 3. Global face/source normalization -/

/-- A shallow lane cell that is in a sender crossing footprint can cross only
through the lane-selected face.  Therefore the sender macro is e.1.

No hypothesis b = e.1 is used. -/
theorem cross_source_of_shallow
    {n C K : ℕ} {q : Position 3}
    (hb : InLaneBox n C K q)
    (hxlo : (-3 : ℤ) ≤ q 0)
    (hxhi : q 0 ≤ 32 * Lz n + 1)
    (hylo : (2 : ℤ) ≤ q 1)
    (hyhi : q 1 ≤ 8)
    (e : Edge) (b : Macro)
    (hc :
      laneCell n e q ∈
        crossCells n (R5ChainCrossSplit.passTemplates n) b) :
    b = e.1 := by
  obtain ⟨f, hblk, hd⟩ :=
    R5ServiceModel.transit_depth_le hc.1

  -- deep_home is the existing box_inCube -> laneCell_blockIndex bridge.
  have hhome := P7RegionOwned.deep_home hb e
  rw [hhome] at hblk

  -- Rebase transit_depth_le's centred coordinate to the actual destination.
  have hd' := hd
  rw [← hblk] at hd'
  unfold R5LaneR5.laneCell at hd'
  rw [R5ServiceModel.centred_at] at hd'

  have hf : f = e.2 := by
    by_contra hne
    have hfar :=
      offFace_depth hxlo hxhi hylo hyhi e.2 f hne
    omega

  -- With f normalized, both sides name the same embedded neighbour.
  rw [hf, R5ServiceInstallLayout.embed_destination e] at hblk
  have hemb : slice.embed e.1 = slice.embed b :=
    add_right_cancel hblk
  exact (R5ServiceInstallLayout.embed_injective hemb).symm

/-- The requested source-level corollary for an actual shallow chain entry.
It is uniform in n, M, e, b and all four rotations. -/
theorem chain_cross_source
    {n M : ℕ} {x : IdxEntry}
    (hx : x ∈ chainIdx (R5PayloadScale.r5C n) M)
    (hy : x.1.2.1 ≤ 8)
    (e : Edge) (b : Macro)
    (hc :
      laneCell n e (keyPos x.1) ∈
        crossCells n (R5ChainCrossSplit.passTemplates n) b) :
    b = e.1 := by
  have hxy := chainIdx_shallow_xy hx hy
  have hb := chainIdx_shallow_inLaneBox hx hy
  exact cross_source_of_shallow
    hb hxy.1 hxy.2.1 hxy.2.2.1 hxy.2.2.2 e b hc

end Tile.Section4.Round3.R5ChainCrossFaceNormalize

#print axioms Tile.Section4.Round3.R5ChainCrossFaceNormalize.chainTmpl_shallow_check
#print axioms Tile.Section4.Round3.R5ChainCrossFaceNormalize.chainIdx_shallow_xy
#print axioms Tile.Section4.Round3.R5ChainCrossFaceNormalize.offFace_depth
#print axioms Tile.Section4.Round3.R5ChainCrossFaceNormalize.cross_source_of_shallow
#print axioms Tile.Section4.Round3.R5ChainCrossFaceNormalize.chain_cross_source
