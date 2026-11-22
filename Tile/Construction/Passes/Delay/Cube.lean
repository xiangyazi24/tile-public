/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Out.OutgoingFrames

/-! # Repaired DELAY stages lie in the sender cube (DelayCube)

`docs/r5-outgoing-envelope-proof.md` §6.2 (CP37 OUTGOING-ACTUAL-PREFIX-ENVELOPE §§6.2, 10).

**The `dlyBox` mismatch.** `Tile.Construction.Chain.Footprint.dlyBox` bounds a DELAY pass by
`x ≤ 32L + 19` (the measured extent of the *unrepaired* gate route,
`Tile.Construction.Chain.DelayBox.last_reaches`). The installed source uses the repaired deposit
(`Tile.Construction.Passes.Delay.DepositRepairGeometry.points`, the excursion corners translated by
`+1` in `x`), whose driver reaches `x = 52` at the last column, i.e. `32(L-1) + 52 = 32L + 20` in
the pass frame (CP37 §6.2: "the old +19 envelope is not used"). So DELAY pieces are **not**
routed through `kindBox .dly` / `chain_split`. Instead the repaired box

  `dlyBoxR n u : -3 ≤ u.x ≤ 32L + 20, -15 ≤ u.y ≤ 25, -8 ≤ u.z ≤ 18`

is placed directly in the sender cube for each of the four DELAY legs and every
generation `g ≤ G` (`17 G ≤ 32 L - 16`): `delay_leg_cube`. The stage boxes are those of
CP37 §10 (chain 1 turn `x ∈ [-32L-20, 3]`, `y ∈ [14, 32L+38]`; chain 3 turns
analogously), all strictly inside the half-width `H = 17h + 170 ≥ 32L + 671`. -/
set_option autoImplicit false
noncomputable section

namespace Tile.Construction.Passes.Delay.Cube
open Tile.ATAM Tile.Geometry Tile.Blocks
open Tile.Construction.Chain.RetentionHome (vec place Leg Lz hz)
open Tile.Construction.Model.Scale (Pt)
open Tile.Construction.Chain.RetentionCommit (InCube)

/-- The repaired DELAY pass box (in the pass frame of the current generation). -/
def dlyBoxR (n : ℕ) (u : Pt) : Prop :=
  -3 ≤ u.1 ∧ u.1 ≤ 32 * Lz n + 20 ∧ -15 ≤ u.2.1 ∧ u.2.1 ≤ 25 ∧ -8 ≤ u.2.2 ∧ u.2.2 ≤ 18

/-- The four DELAY legs of `Tile.Construction.Chain.Footprint.chain1/chain3`. -/
def delayLegs (n : ℕ) : List Leg :=
  [⟨Tile.Construction.Model.Scale.px (Lz n), 29, 63, 0, (0, 0, 0), 0, 0,
      Tile.Construction.Chain.Footprint.dlyLast n⟩,
   ⟨Tile.Construction.Model.Scale.px (Lz n), 63, 42, 0, (0, 0, 0), 0, 0,
       Tile.Construction.Chain.Footprint.dlyLast n⟩,
   ⟨0, 119, 21, 1, Tile.Construction.Chain.Footprint.T31 n, 0, 0,
       Tile.Construction.Chain.Footprint.dlyLast n⟩,
   ⟨0, 68, 21, 2, Tile.Construction.Chain.Footprint.T32 n, 0, 0,
       Tile.Construction.Chain.Footprint.dlyLast n⟩]

/-- A quarter turn keeps a centred point with `|x|, |y| < H` and `-H < z < H` in the cube. -/
theorem inCube_rot (H : ℤ) (w : Pt) (s : ℕ) (hx : -H < w.1 ∧ w.1 < H)
    (hy : -H < w.2.1 ∧ w.2.1 < H) (hz : -H ≤ w.2.2 ∧ w.2.2 < H) :
    InCube H (Tile.Construction.Model.Scale.rot w s) := by
  have h : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  obtain ⟨x, y, z⟩ := w
  unfold Tile.Construction.Model.Scale.rot InCube
  rcases h with h | h | h | h <;> rw [h] <;> simp [Tile.Construction.Model.Scale.rot1]
                                              at hx hy hz ⊢ <;> omega

/-- **DelayCube, the placement half**: every point of the repaired box at an admissible
generation of a DELAY leg lies in the sender cube. -/
theorem delay_leg_cube (n : ℕ) (b : Position 3) (s : ℕ) {ℓ : Leg} (hℓ : ℓ ∈ delayLegs n)
    {g : ℤ} (hg0 : 0 ≤ g) (hg : 17 * g ≤ 32 * Lz n - 16) {u : Pt} (hu : dlyBoxR n u) :
    blockIndex (Tile.Construction.Model.Repr.blockScale n) (place n b s (ℓ.place g u)) = b := by
  rw [Tile.Construction.Chain.RetentionCommit.place_eq_at]
  apply Tile.Construction.Chain.RetentionCommit.blockIndex_at
  obtain ⟨hH, hsc, hL, hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts n
  obtain ⟨x, y, z⟩ := u
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hu
  simp only at h1 h2 h3 h4 h5 h6
  simp only [delayLegs, List.mem_cons, List.not_mem_nil, or_false] at hℓ
  apply inCube_rot <;> rw [hH] <;>
    rcases hℓ with rfl | rfl | rfl | rfl <;>
    simp [Leg.place, Tile.Construction.Model.Scale.rot, Tile.Construction.Model.Scale.rot1,
        Tile.Construction.Model.Scale.px, Tile.Construction.Chain.Footprint.T31,
      Tile.Construction.Chain.Footprint.T32] <;> omega

/-! ## 2. Boxes of source polylines -/

/-- A three-dimensional box. -/
def InBox (xlo xhi ylo yhi zlo zhi : ℤ) (q : Pt) : Prop :=
  xlo ≤ q.1 ∧ q.1 ≤ xhi ∧ ylo ≤ q.2.1 ∧ q.2.1 ≤ yhi ∧ zlo ≤ q.2.2 ∧ q.2.2 ≤ zhi

theorem natAbs_cast (d : ℤ) : ((d.natAbs : ℕ) : ℤ) = if 0 ≤ d then d else -d := by
  split <;> omega

/-- Axis interpolation stays in every box containing both endpoints. -/
theorem axisSegment_box {xlo xhi ylo yhi zlo zhi : ℤ} (a b q : Pt)
    (ha : InBox xlo xhi ylo yhi zlo zhi a) (hb : InBox xlo xhi ylo yhi zlo zhi b)
    (hq : q ∈ Tile.Construction.Passes.Fan.StructuralGuide.axisSegment a b) :
    InBox xlo xhi ylo yhi zlo zhi q := by
  obtain ⟨ax, ay, az⟩ := a
  obtain ⟨bx, by', bz⟩ := b
  unfold Tile.Construction.Passes.Fan.StructuralGuide.axisSegment at hq
  unfold InBox at ha hb ⊢
  simp only at ha hb hq ⊢
  split_ifs at hq with h1 h2 <;> obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq <;>
    simp only [List.mem_range] at hi <;> simp only <;>
    · have hc := natAbs_cast (bx - ax)
      have hc' := natAbs_cast (by' - ay)
      have hc'' := natAbs_cast (bz - az)
      have hi' : ((i : ℕ) : ℤ) < _ := Int.ofNat_lt.mpr hi
      simp only [bne_iff_ne, ne_eq] at *
      split_ifs at hc hc' hc'' ⊢ <;> push_cast at hi' ⊢ <;> omega

/-- A source polyline stays in every box containing its corners. -/
theorem polyline_box {xlo xhi ylo yhi zlo zhi : ℤ} :
    ∀ xs : List Pt, (∀ q ∈ xs, InBox xlo xhi ylo yhi zlo zhi q) →
      ∀ q ∈ Tile.Construction.Passes.Fan.StructuralGuide.polyline xs,
          InBox xlo xhi ylo yhi zlo zhi q
  | [], _, q, hq => by simp [Tile.Construction.Passes.Fan.StructuralGuide.polyline] at hq
  | [a], h, q, hq => by
      simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline, List.mem_singleton] at hq
      subst q; exact h a (by simp)
  | a :: b :: rest, h, q, hq => by
      simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline, List.mem_cons,
          List.mem_append,
        or_assoc] at hq
      rcases hq with rfl | hs | ht
      · exact h q (by simp)
      · exact axisSegment_box a b q (h a (by simp)) (h b (by simp)) hs
      · exact polyline_box (b :: rest) (fun r hr => h r (List.mem_cons_of_mem a hr)) q
          (List.mem_of_mem_drop ht)

theorem mem_cleanAfter (previous : Pt) (xs : List Tile.Construction.Model.Scale.Pt) {q : Pt}
    (hq : q ∈ Tile.Construction.Passes.Delay.StructuralRouteGeometry.cleanAfter previous xs) : q ∈
        xs := by
  induction xs generalizing previous with
  | nil => simp [Tile.Construction.Passes.Delay.StructuralRouteGeometry.cleanAfter] at hq
  | cons a rest ih =>
    simp only [Tile.Construction.Passes.Delay.StructuralRouteGeometry.cleanAfter] at hq
    split_ifs at hq
    · exact List.mem_cons_of_mem _ (ih _ hq)
    · rcases List.mem_cons.mp hq with heq | hr
      · exact List.mem_cons.mpr (Or.inl heq)
      · exact List.mem_cons_of_mem _ (ih _ hr)

theorem mem_cleanCorners (xs : List Tile.Construction.Model.Scale.Pt) {q : Pt}
    (hq : q ∈ Tile.Construction.Passes.Delay.StructuralRouteGeometry.cleanCorners xs) : q ∈ xs := by
  cases xs with
  | nil => simp [Tile.Construction.Passes.Delay.StructuralRouteGeometry.cleanCorners] at hq
  | cons a rest =>
    rcases List.mem_cons.mp hq with heq | hr
    · exact List.mem_cons.mpr (Or.inl heq)
    · exact List.mem_cons_of_mem _ (mem_cleanAfter a rest hr)

/-! ## 3. Corner boxes of the DELAY source routes -/

section Routes
open Tile.Construction.Passes.Delay.StructuralRouteGeometry
open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

theorem tail_box (x : ℤ) (z1 : Bool) : ∀ q ∈ tailPoints x 0 z1, InBox x (x + 1) 2 8 0 5 q := by
  apply polyline_box
  cases z1 <;> simp only [List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
                  false_implies, implies_true, and_true, InBox, ite_true, ite_false,
                  Bool.false_eq_true] <;> omega

theorem lower_box (x : ℤ) (first : Bool) :
    ∀ q ∈ lowerPoints x 0 first, InBox (x - 1) (x + 1) 8 19 (-1) 9 q := by
  apply polyline_box
  cases first <;> simp only [lowerCorners, List.cons_append, List.nil_append, List.forall_mem_cons,
                      List.not_mem_nil, false_implies, implies_true, and_true, InBox, ite_true,
                      ite_false, Bool.false_eq_true] <;> omega

theorem head_box (x : ℤ) : ∀ q ∈ headPoints x 0, InBox (x - 2) (x + 2) 8 25 (-1) 11 q := by
  apply polyline_box
  simp only [headCorners, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true, InBox] <;> omega

/-- The excursion corners at the last column, for an actual deposit offset. -/
theorem excursion_box (v : ℤ) (bit first final : Bool) (hv : 1 ≤ v ∧ v ≤ 17)
    (hf : first = true → v = 17) :
    ∀ q ∈ excursionCorners 31 0 v bit first final, InBox 31 51 (-15) 21 (-3) 4 q := by
  cases bit <;> cases first <;> cases final <;>
    simp [excursionCorners, InBox] at hf ⊢ <;> omega

/-- The repaired deposit corners
(`Tile.Construction.Passes.Delay.DepositRepairGeometry.corners`). -/
theorem repaired_box (v : ℤ) (bit first final : Bool) (hv : 1 ≤ v ∧ v ≤ 17)
    (hf : first = true → v = 17) :
    ∀ q ∈ Tile.Construction.Passes.Delay.DepositRepairGeometry.corners v bit first final,
        InBox 31 52 (-12) 24 (-3) 5 q := by
  have hold : ∀ r ∈ (excursionCorners 31 0 v bit first final).map
      Tile.Construction.Passes.Delay.DepositRepairGeometry.translate,
      InBox 31 52 (-12) 24 (-3) 5 r := by
    intro r hr
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
    have := excursion_box v bit first final hv hf r0 hr0
    simp only [InBox, Tile.Construction.Passes.Delay.DepositRepairGeometry.translate] at this ⊢
    omega
  have hhead : ∀ r ∈ ([(31, 2, 0), (32, 2, 0)] : List Tile.Construction.Model.Scale.Pt),
      InBox 31 52 (-12) 24 (-3) 5 r := by
    simp only [List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
        false_implies, implies_true, and_true, InBox]; omega
  have hdet : ∀ r ∈ (if final then [((51 : ℤ), v + 4, (3 : ℤ)), (51, v + 4 + 1, 3),
      (51, v + 4 + 1, 1),
      (51, v + 4, 1)] else [((46 : ℤ), v + 4 + 1, (3 : ℤ)), (46, v + 4 + 1, 1), (46, v + 4, 1)] :
                              List Tile.Construction.Model.Scale.Pt),
      InBox 31 52 (-12) 24 (-3) 5 r := by
    cases final <;> simp only [List.cons_append, List.nil_append, List.forall_mem_cons,
                        List.not_mem_nil, false_implies, implies_true, and_true, InBox, ite_true,
                        ite_false, Bool.false_eq_true] <;> omega
  have htl : ∀ r ∈ (if final then [] else [((31 : ℤ), (5 : ℤ), (1 : ℤ)), (31, 2, 1), (31, 2, 5),
      (32, 2, 5), (32, 8, 5)] : List Tile.Construction.Model.Scale.Pt),
          InBox 31 52 (-12) 24 (-3) 5 r := by
    cases final <;> simp only [List.cons_append, List.nil_append, List.forall_mem_cons,
        List.not_mem_nil, false_implies, implies_true, and_true, InBox, ite_true, ite_false,
        Bool.false_eq_true,
      List.forall_mem_nil] <;> omega
  intro q hq
  simp only [Tile.Construction.Passes.Delay.DepositRepairGeometry.corners,
      Tile.Construction.Passes.Delay.DepositRepairGeometry.repairedExcursionCorners,
    List.mem_append] at hq
  rcases hq with ((h0 | (ht | hd) | hdr) | htl')
  · exact hhead q h0
  · exact hold q (List.mem_of_mem_take ht)
  · exact hdet q hd
  · exact hold q (List.mem_of_mem_drop hdr)
  · exact htl q htl'

end Routes

/-! ## 4. Every DELAY source piece lies in the repaired pass box -/

section Pieces
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.StructuralRouteGeometry
open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)
open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece DelayRun)

theorem ptOf_pos (a b c : ℤ) : ptOf (Tile.Checker.TreeStock.pos a b c) = (a, b, c) := rfl

theorem ptOf_translate (v p : Position 3) :
    ptOf (Position.translate v p) = (v 0 + p 0, v 1 + p 1, v 2 + p 2) := rfl

/-- A point-list piece places exactly its listed points. -/
theorem mem_points {α : Type} (xs : List Tile.Construction.Model.Scale.Pt) (T : Fin xs.length → α)
    {m : Position 3 × α}
    (hm : m ∈ (List.finRange xs.length).map (fun i =>
      (Tile.Checker.TreeStock.pos (xs[i.val]'i.isLt).1 (xs[i.val]'i.isLt).2.1
        (xs[i.val]'i.isLt).2.2, T i))) :
    ptOf m.1 ∈ xs := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  rw [ptOf_pos]
  exact List.getElem_mem _

theorem station_z (p : Parity) (b w : Bool) :
    ∀ q ∈ Tile.Construction.Passes.Delay.Positions.stationPositions p b w, -8 ≤ q 2 ∧ q 2 ≤ 18 := by
  intro q hq
  simp only [Tile.Construction.Passes.Delay.Positions.stationPositions, List.mem_append,
    List.mem_singleton] at hq
  rcases hq with (((hr | hs) | ht) | hg) | rfl
  · revert q; cases b <;> decide
  · revert q; cases p <;> cases b <;> cases w <;> decide
  · revert q; cases p <;> cases w <;> decide
  · revert q; decide
  · decide

/-- The station path: the measured rectangle plus the `z` range. -/
theorem station_box (p : Parity) (b w : Bool) :
    ∀ q ∈ Tile.Construction.Passes.Delay.Positions.stationPositions p b w,
      InBox (-3) 51 (-1) 25 (-8) 18 (ptOf q) := by
  intro q hq
  have h1 := Tile.Construction.Passes.Delay.StageGeometry.station_bound p b w q hq
  have h2 := station_z p b w q hq
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.1, h2.2⟩

/-- The continuing route after its prefix: fork, segments and head. -/
theorem rest_box (μ : Mode) (p : Parity) (k : DKey) (L : ℕ) (hL : 1 ≤ L)
    {m : Position 3 × Tile.Checker.FiniteSingletonTrace.PhysicalTile 3
        Tile.Construction.Passes.Delay.Core.Label}
    (hm : m ∈ [(Tile.Checker.TreeStock.pos (0 - 1 + 32 * (L : ℤ)) (0 + 8) 5,
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile μ p k)] ++
      ((List.range L).reverse.flatMap fun i =>
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece μ p k
            (decide (i + 1 = L))
          (0 - 1 + 32 * ((i + 1 : ℕ) : ℤ)) 0) ++
      Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece μ p k
        (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch μ p k) (0 - 1) 0) :
    InBox (-3) (32 * L) 8 25 (-1) 11 (ptOf m.1) := by
  simp only [List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_reverse,
    List.mem_range] at hm
  rcases hm with (rfl | ⟨i, hi, hseg⟩) | hhead
  · rw [ptOf_pos]; simp only [InBox]; omega
  · simp only [Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece,
      List.mem_append,
      List.mem_singleton] at hseg
    rcases hseg with (hlow | hwest) | rfl
    · unfold Tile.Construction.Passes.Delay.StructuralRouteContinuation.lowerPiece at hlow
      have := lower_box _ _ _ (mem_points _ _ hlow)
      simp only [InBox] at this ⊢; push_cast at this; omega
    · obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hwest
      have := i'.isLt
      rw [ptOf_pos]; simp only [InBox]; push_cast
      simp only [and_true]
      omega
    · rw [ptOf_pos]; simp only [InBox]; push_cast
      simp only [and_true]
      omega
  · unfold Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece at hhead
    have := head_box _ _ (mem_points _ _ hhead)
    simp only [InBox] at this ⊢; omega

/-- A continuing route splits into its prefix and the rest. -/
theorem mem_continuing (μ : Mode) (p : Parity) (k : DKey) (L : ℕ)
    {m : Position 3 × Tile.Checker.FiniteSingletonTrace.PhysicalTile 3
        Tile.Construction.Passes.Delay.Core.Label}
    (hm : m ∈ Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece μ p k 0 0
        L) :
    m ∈ Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece μ p k
        (0 - 1 + 32 * (L : ℤ)) 0 ∨
      m ∈ [(Tile.Checker.TreeStock.pos (0 - 1 + 32 * (L : ℤ)) (0 + 8) 5,
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile μ p k)] ++
      ((List.range L).reverse.flatMap fun i =>
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece μ p k
            (decide (i + 1 = L))
          (0 - 1 + 32 * ((i + 1 : ℕ) : ℤ)) 0) ++
      Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece μ p k
        (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch μ p k) (0 - 1)
            0 := by
  unfold Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece at hm
  simp only [List.mem_append] at hm ⊢
  tauto

/-- The continuing route without its prefix (`delayTail`'s moves). -/
theorem drop_continuing (μ : Mode) (p : Parity) (k : DKey) (L : ℕ) :
    (Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece μ p k 0 0 L).drop
        (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints (32 * (L : ℤ) - 1) 0
            k).length =
      [(Tile.Checker.TreeStock.pos (0 - 1 + 32 * (L : ℤ)) (0 + 8) 5,
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile μ p k)] ++
      ((List.range L).reverse.flatMap fun i =>
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.segmentPiece μ p k
            (decide (i + 1 = L))
          (0 - 1 + 32 * ((i + 1 : ℕ) : ℤ)) 0) ++
      Tile.Construction.Passes.Delay.StructuralRouteContinuation.headPiece μ p k
        (Tile.Construction.Passes.Delay.StructuralRouteContinuation.nextLaunch μ p k) (0 - 1)
            0 := by
  have hx : (32 * (L : ℤ) - 1) = 0 - 1 + 32 * (L : ℤ) := by ring
  unfold Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece
  rw [hx, List.append_assoc, List.append_assoc, List.append_assoc]
  apply List.drop_left'
  simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece]

/-- **Every DELAY source piece lies in the repaired pass box** of its current
generation frame: `x ∈ [-3, 32L+20]`, `y ∈ [-15, 25]`, `z ∈ [-8, 18]`. -/
theorem delay_moves_box (piece : SourcePiece) (run : DelayRun)
    (hk : piece.context.kind = .delay run) (hL : 1 ≤ run.word.bits.length) (j : Fin 4)
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove} (hm : m ∈ piece.moves j) :
    InBox (-3) (32 * (run.word.bits.length : ℤ) + 20) (-15) 25 (-8) 18 (ptOf m.1) := by
  cases piece with
  | delayStation run' c =>
    simp only [SourcePiece.context, Tile.Construction.Passes.Out.OutgoingSource.RunKind.delay.injEq]
        at hk
    subst hk
    simp only [SourcePiece.moves] at hm
    obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
    have hpos := (congrArg (m0.1 ∈ ·) (Tile.Construction.Passes.Delay.Positions.localMoves_positions
        run'.mode
      run'.parity (Tile.Construction.Passes.Out.OutgoingSource.Engine.stateAt (.delay run'.initial)
          run'.word.bits c.val)
      (run'.word.bits[c.val]'c.isLt))).mp (List.mem_map.mpr ⟨m0, hm0, rfl⟩)
    have hb := station_box _ _ _ _ hpos
    have hc := c.isLt
    rw [ptOf_translate, Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ hc]
    simp only [InBox, ptOf] at hb ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    omega
  | delayIdle run' phase key =>
    simp only [SourcePiece.context, Tile.Construction.Passes.Out.OutgoingSource.RunKind.delay.injEq]
        at hk
    subst hk
    simp only [SourcePiece.moves] at hm
    obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
    show InBox _ _ _ _ _ _ (ptOf m0.1)
    rcases mem_continuing _ _ _ _ hm0 with hpre | hrest
    · unfold Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece at hpre
      have := tail_box _ _ _ (mem_points _ _ hpre)
      simp only [InBox] at this ⊢; omega
    · have := rest_box _ _ _ _ hL hrest
      simp only [InBox] at this ⊢; omega
  | delayNew run' h =>
    simp only [SourcePiece.context, Tile.Construction.Passes.Out.OutgoingSource.RunKind.delay.injEq]
        at hk
    subst hk
    simp only [SourcePiece.moves] at hm
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
    obtain ⟨ph, bit, first, final, hkey⟩ := h
    obtain ⟨hv1, hv2, hf, -⟩ :=
        Tile.Construction.Passes.Delay.StageGeometry.keyOf_deposit_conditions
      run'.finalState ph bit first final hkey
    have hpts : Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
        (Tile.Construction.Passes.Out.OutgoingSource.depositParams run'
            ⟨ph, bit, first, final, hkey⟩) =
        Tile.Construction.Passes.Delay.DepositRepairGeometry.points ph bit first final := by
      have hk' : Tile.Construction.Passes.Delay.DepositRepairStock.key
          (Tile.Construction.Passes.Out.OutgoingSource.depositParams run'
              ⟨ph, bit, first, final, hkey⟩) =
          .deposit ph bit first final := hkey
      unfold Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
      rw [hk']
    have hbox : ∀ q ∈ Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
        (Tile.Construction.Passes.Out.OutgoingSource.depositParams run'
            ⟨ph, bit, first, final, hkey⟩),
        InBox 31 52 (-12) 24 (-3) 5 q := by
      rw [hpts]
      exact polyline_box _ (fun q hq => repaired_box _ bit first final ⟨hv1, hv2⟩ hf q
        (mem_cleanCorners _ hq))
    have hq := hbox _ (List.getElem_mem i.isLt)
    show InBox _ _ _ _ _ _ (ptOf (Position.translate _ _))
    rw [ptOf_translate, Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ (by omega)]
    simp only [InBox, Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,
        Tile.Checker.TreeStock.pos] at hq ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    omega
  | delayTail run' deposit continuing =>
    simp only [SourcePiece.context, Tile.Construction.Passes.Out.OutgoingSource.RunKind.delay.injEq]
        at hk
    subst hk
    simp only [SourcePiece.moves] at hm
    obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
    show InBox _ _ _ _ _ _ (ptOf m0.1)
    rw [drop_continuing] at hm0
    have := rest_box _ _ _ _ hL hm0
    simp only [InBox] at this ⊢; omega
  | _ => simp [SourcePiece.context] at hk

end Pieces

end Tile.Construction.Passes.Delay.Cube

#print axioms Tile.Construction.Passes.Delay.Cube.delay_leg_cube
#print axioms Tile.Construction.Passes.Delay.Cube.delay_moves_box
