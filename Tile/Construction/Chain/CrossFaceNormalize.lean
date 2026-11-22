/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Chain.RegionOwned
public import Tile.Construction.Chain.CrossSplit
public import Tile.Construction.Model.PayloadScale
public import Tile.Construction.Intake.LaneExtra
public import Tile.Construction.Chain.ProbeTailScheduleEntryPieces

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

namespace Tile.Construction.Chain.CrossFaceNormalize

open Tile.ATAM Tile.Geometry Tile.Blocks
open Tile.ATAM.R5Service (Macro Side Edge Cell)
open Tile.Construction.Model.ServiceInstallLayout
open Tile.Construction.Model.ServiceModel
open Tile.Construction.Intake.Lane
open Tile.Construction.Chain.RegionOwned
open Tile.Construction.Chain.RetentionHome (Lz hz vec)
open Tile.Construction.Native.RetentionNotch (depthOf)
open Tile.Construction.Probe.ScheduleIdx
open Tile.Construction.Chain.ProbeTailScheduleEntryPieces (chainParts)
open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)
open Tile.Construction.Intake.LaneExtra (keyPos)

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
  refine List.all_eq_true.mpr fun t ht => ?_
  cases K
  case F =>
    -- the only cells east of `x = 31` are at depth `y = 18`
    refine decide_eq_true ?_
    have hq := Tile.Construction.Intake.LaneExtra.tmpl_regions
      (rs := [(-100, 100, 9, 100, -100, 100), (-1, 31, 2, 100, -100, 100)])
      (by simp [SegmentCorners.PairsIn, SegmentCorners.InBounds, Segments.InReg,
        Tile.Construction.Chain.Chain.chainTurns]) ht
    simp [SegmentCorners.InBounds, Segments.InReg] at hq
    omega
  case TC =>
    -- the westbound run of the terminal is at depth `y = 16`
    refine decide_eq_true ?_
    have hq := Tile.Construction.Intake.LaneExtra.tmpl_regions
      (rs := [(-100, 100, 9, 100, -100, 100), (31, 33, 2, 100, -100, 100)])
      (by simp [SegmentCorners.PairsIn, SegmentCorners.InBounds, Segments.InReg,
        Tile.Construction.Chain.Chain.chainTurns]) ht
    simp [SegmentCorners.InBounds, Segments.InReg] at hq
    omega
  all_goals
    -- the other templates: their boxes suffice
    refine decide_eq_true ?_
    have h := Tile.Construction.Chain.TemplateBoxes.chainTmpl_box _ t ht
    simp only [Tile.Construction.Chain.TemplateBoxes.InChainBox,
        Tile.Construction.Chain.TemplateBoxes.chainLo,
      Tile.Construction.Chain.TemplateBoxes.chainHi, Tile.Construction.Chain.Chain.Entry.cell] at h
    omega

theorem chainTmpl_shallow_of_mem {K : CKind}
    {t : ℤ × ℤ × ℤ × ℕ}
    (ht : t ∈ chainTmpl K) (hy : t.2.1 ≤ 8) :
    ShallowLocal K t := by
  have h := List.all_eq_true.mp (chainTmpl_shallow_check K) t ht
  cases K <;> simp [shallowRowOK, ShallowLocal] at h ⊢ <;> omega

/-- The actual chain route with C = r5C n, at shallow height, has
x in [-3, 32*L+1] and y in [2,8].  M is arbitrary. -/
theorem chainIdx_shallow_xy {n M : ℕ} {x : IdxEntry}
    (hx : x ∈ chainIdx (Tile.Construction.Model.PayloadScale.r5C n) M)
    (hy : x.1.2.1 ≤ 8) :
    (-3 : ℤ) ≤ keyPos x.1 0 ∧
      keyPos x.1 0 ≤ 32 * Lz n + 1 ∧
      2 ≤ keyPos x.1 1 ∧ keyPos x.1 1 ≤ 8 := by
  simp only [Tile.Construction.Intake.LaneExtra.keyPos_0,
      Tile.Construction.Intake.LaneExtra.keyPos_1]
  have hx' :
      x ∈ chainRouteIdx
        (Tile.Construction.Chain.ProbeTailScheduleEntryPieces.chainParts
            (Tile.Construction.Model.PayloadScale.r5C n) M) := by
    simpa [Tile.Construction.Probe.ScheduleIdx.chainIdx,
        Tile.Construction.Chain.ProbeTailScheduleEntryPieces.chainParts] using hx
  obtain ⟨part, hpart, t, ht, hcoord⟩ :=
    Tile.Construction.Intake.LaneExtra.mem_chainRouteIdx
      (Tile.Construction.Chain.ProbeTailScheduleEntryPieces.chainParts
          (Tile.Construction.Model.PayloadScale.r5C n) M) x hx'
  rcases part with ⟨K, c⟩
  have hty : t.2.1 ≤ 8 := by
    rw [hcoord] at hy
    simpa using hy
  have hs := chainTmpl_shallow_of_mem ht hty
  have hcol :=
    (Tile.Construction.Chain.ProbeTailScheduleEntryPieces.mem_chainParts
      (Tile.Construction.Model.PayloadScale.r5C n) M K c).1 hpart
  have hCL :
      (Tile.Construction.Model.PayloadScale.r5C n : ℤ) + 2 = Lz n := by
    have h :=
      congrArg (fun z : ℕ => (z : ℤ))
        (Tile.Construction.Model.PayloadScale.r5C_add_two n)
    simpa [Tile.Construction.Chain.RetentionHome.Lz] using h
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
    (hx : x ∈ chainIdx (Tile.Construction.Model.PayloadScale.r5C n) M)
    (hy : x.1.2.1 ≤ 8) :
    InLaneBox n (Tile.Construction.Model.PayloadScale.r5C n) 0 (keyPos x.1) := by
  have hxy := chainIdx_shallow_xy hx hy
  have hx' :
      x ∈ chainRouteIdx
        (Tile.Construction.Chain.ProbeTailScheduleEntryPieces.chainParts
            (Tile.Construction.Model.PayloadScale.r5C n) M) := by
    simpa [Tile.Construction.Probe.ScheduleIdx.chainIdx,
        Tile.Construction.Chain.ProbeTailScheduleEntryPieces.chainParts] using hx
  have hyz :=
    Tile.Construction.Intake.LaneExtra.chainRouteIdx_box
      (Tile.Construction.Chain.ProbeTailScheduleEntryPieces.chainParts
          (Tile.Construction.Model.PayloadScale.r5C n) M) x hx'
  have hCL :
      (Tile.Construction.Model.PayloadScale.r5C n : ℤ) + 2 = Lz n := by
    have h :=
      congrArg (fun z : ℕ => (z : ℤ))
        (Tile.Construction.Model.PayloadScale.r5C_add_two n)
    simpa [Tile.Construction.Chain.RetentionHome.Lz] using h
  have hh : (0 : ℤ) ≤ hz n := (Tile.Construction.Chain.RegionOwned.scale_facts n).2.2.2
  rcases hxy with ⟨hxlo, hxhi, hylo, hyhi⟩
  simp only [Tile.Construction.Intake.LaneExtra.keyPos_0] at hxlo hxhi
  rcases hyz with ⟨_, _, hzlo, hzhi⟩
  refine ⟨Tile.Construction.Model.PayloadScale.r5C_le_Lz n, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hh
  · simp only [Tile.Construction.Intake.LaneExtra.keyPos_0]
    omega
  · simp only [Tile.Construction.Intake.LaneExtra.keyPos_0]
    omega
  · simp only [Tile.Construction.Intake.LaneExtra.keyPos_1]
    omega
  · simp only [Tile.Construction.Intake.LaneExtra.keyPos_1]
    omega
  · simp only [Tile.Construction.Intake.LaneExtra.keyPos_2]
    omega
  · simp only [Tile.Construction.Intake.LaneExtra.keyPos_2]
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
    123 ≤ depthOf (Tile.Construction.Model.Repr.halfScale n) f (lanePt n s q) := by
  obtain ⟨hH, hgap, hL, hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts n
  rw [hH]
  fin_cases s <;> fin_cases f <;>
    simp [Tile.Construction.Native.RetentionNotch.depthOf, Tile.Construction.Intake.Lane.lanePt,
      Tile.Construction.Model.ServiceInstallLayout.rotSide,
      Tile.Construction.Model.ServiceInstallLayout.gX,
          Tile.Construction.Model.ServiceInstallLayout.gY] at hne ⊢ <;>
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
        crossCells n (Tile.Construction.Chain.CrossSplit.passTemplates n) b) :
    b = e.1 := by
  obtain ⟨f, hblk, hd⟩ :=
    Tile.Construction.Model.ServiceModel.transit_depth_le hc.1
  -- deep_home is the existing box_inCube -> laneCell_blockIndex bridge.
  have hhome := Tile.Construction.Chain.RegionOwned.deep_home hb e
  rw [hhome] at hblk
  -- Rebase transit_depth_le's centred coordinate to the actual destination.
  have hd' := hd
  rw [← hblk] at hd'
  unfold Tile.Construction.Intake.Lane.laneCell at hd'
  rw [Tile.Construction.Model.ServiceModel.centred_at] at hd'
  have hf : f = e.2 := by
    by_contra hne
    have hfar :=
      offFace_depth hxlo hxhi hylo hyhi e.2 f hne
    omega
  -- With f normalized, both sides name the same embedded neighbour.
  rw [hf, Tile.Construction.Model.ServiceInstallLayout.embed_destination e] at hblk
  have hemb : slice.embed e.1 = slice.embed b :=
    add_right_cancel hblk
  exact (Tile.Construction.Model.ServiceInstallLayout.embed_injective hemb).symm

/-- The requested source-level corollary for an actual shallow chain entry.
It is uniform in n, M, e, b and all four rotations. -/
theorem chain_cross_source
    {n M : ℕ} {x : IdxEntry}
    (hx : x ∈ chainIdx (Tile.Construction.Model.PayloadScale.r5C n) M)
    (hy : x.1.2.1 ≤ 8)
    (e : Edge) (b : Macro)
    (hc :
      laneCell n e (keyPos x.1) ∈
        crossCells n (Tile.Construction.Chain.CrossSplit.passTemplates n) b) :
    b = e.1 := by
  have hxy := chainIdx_shallow_xy hx hy
  have hb := chainIdx_shallow_inLaneBox hx hy
  exact cross_source_of_shallow
    hb hxy.1 hxy.2.1 hxy.2.2.1 hxy.2.2.2 e b hc

end Tile.Construction.Chain.CrossFaceNormalize

#print axioms Tile.Construction.Chain.CrossFaceNormalize.chainTmpl_shallow_check
#print axioms Tile.Construction.Chain.CrossFaceNormalize.chainIdx_shallow_xy
#print axioms Tile.Construction.Chain.CrossFaceNormalize.offFace_depth
#print axioms Tile.Construction.Chain.CrossFaceNormalize.cross_source_of_shallow
#print axioms Tile.Construction.Chain.CrossFaceNormalize.chain_cross_source
