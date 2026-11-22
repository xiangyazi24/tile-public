/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.Planar.TwoEndedCutContact
import Tile.Geometry.Planar.Embedding

/-!
# Non-vacuity examples for MRW20 group B (shared planar two-ended cut and embedding layer)

Five concrete cuts: a straight vertical line (`exLine`, singleton core, south/north), an L-shaped
core (`exL`, south/north), and one cut of each G1.3 closure shape besides the first mixed one:
the other mixed orientation (`exNS`, north/south) and the two same-direction shapes
(`exSS` south/south, `exNN` north/north).  They exercise the carrier, the value table G1.7, the
two dual components G1.10 and the nesting G1.11, the calibrated ray theorem G1.18, the turn-order
theorem G1.17, the contact lemmas G1.13/G1.14/G1.16′, and the embedding layer E1–E4.
-/

namespace Tile
namespace Geometry
namespace Planar

namespace TwoEndedCutExamples

/-- The singleton core path at the origin. -/
def pathPoint : MicroPath where
  vertices := [pos2 0 0]
  ne_nil := by simp
  chain := List.IsChain.singleton _
  nodup := by decide

/-- The two-step L-shaped core `(0,0) → (1,0) → (1,1)`. -/
def pathL : MicroPath where
  vertices := [pos2 0 0, pos2 1 0, pos2 1 1]
  ne_nil := by simp
  chain := by
    refine List.IsChain.cons_cons ⟨east, ?_⟩ (List.IsChain.cons_cons ⟨north, ?_⟩
      (List.IsChain.singleton _)) <;>
      funext j <;> fin_cases j <;>
      simp [east, north, Direction.step, AxisSign.coefficient, Position.translate,
        Pi.single_apply]
  nodup := by decide

/-- The one-step core `(0,0) → (1,0)`. -/
def pathStep : MicroPath where
  vertices := [pos2 0 0, pos2 1 0]
  ne_nil := by simp
  chain := by
    refine List.IsChain.cons_cons ⟨east, ?_⟩ (List.IsChain.singleton _)
    funext j; fin_cases j <;>
      simp [east, Direction.step, AxisSign.coefficient, Position.translate, Pi.single_apply]
  nodup := by decide

theorem pathPoint_len : pathPoint.len = 0 := rfl
theorem pathL_len : pathL.len = 2 := rfl
theorem pathStep_len : pathStep.len = 1 := rfl

/-- **G1.0, straight vertical line**: a singleton core with a south and a north tail. -/
def exLine : TwoEndedCut where
  core := pathPoint
  d0 := .negative
  d1 := .positive
  start_clear := by
    intro i hi _
    have : i = 0 := by have := pathPoint_len; omega
    subst this
    simp
  end_clear := by
    intro i hi _
    have : i = 0 := by have := pathPoint_len; omega
    subst this
    simp [pathPoint_len]
  nondegenerate := fun _ => by decide

/-- **G1.0, L-shaped core** with a south and a north tail. -/
def exL : TwoEndedCut where
  core := pathL
  d0 := .negative
  d1 := .positive
  start_clear := by
    intro i hi h
    have hi' : i ≤ 2 := hi
    interval_cases i <;> simp_all [MicroPath.pt, pathL, LatticePath.vertexAt, Point.ofPosition,
      pos2, AxisSign.coefficient] <;> omega
  end_clear := by
    intro i hi h
    have hi' : i ≤ 2 := hi
    interval_cases i <;> simp_all [MicroPath.pt, pathL, LatticePath.vertexAt, Point.ofPosition,
      pos2, AxisSign.coefficient, MicroPath.len] <;> omega
  nondegenerate := fun _ => by decide

/-- Clearance for a one-step core with any pair of tail signs whose clearance is automatic
(each end column contains only that end point). -/
def exStep (d0 d1 : AxisSign) : TwoEndedCut where
  core := pathStep
  d0 := d0
  d1 := d1
  start_clear := by
    intro i hi h
    have hi' : i ≤ 1 := hi
    interval_cases i <;> simp_all [MicroPath.pt, pathStep, LatticePath.vertexAt, Point.ofPosition,
      pos2]
  end_clear := by
    intro i hi h
    have hi' : i ≤ 1 := hi
    interval_cases i <;> simp_all [MicroPath.pt, pathStep, LatticePath.vertexAt, Point.ofPosition,
      pos2, MicroPath.len]
  nondegenerate := fun h => absurd h (by rw [pathStep_len]; decide)

/-- **G1.3, mixed shape (north, south)**. -/
abbrev exNS : TwoEndedCut := exStep .positive .negative
/-- **G1.3, same-direction shape (south, south)**. -/
abbrev exSS : TwoEndedCut := exStep .negative .negative
/-- **G1.3, same-direction shape (north, north)**. -/
abbrev exNN : TwoEndedCut := exStep .positive .positive

/-! ### G1.0 / G1.7 : the cut data and the value table -/

theorem exLine_data : exLine.X0 = 0 ∧ exLine.y0 = 0 ∧ exLine.m = 0 ∧ exLine.cutPt 3 = (0, 3) ∧
    exLine.cutPt (-2) = (0, -2) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩ <;> decide

theorem exL_data : exL.X1 = 1 ∧ exL.y1 = 1 ∧ exL.m = 2 ∧ exL.cutPt 1 = (1, 0) ∧
    exL.cutPt 4 = (1, 3) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩ <;> decide

/-- G1.7 on the straight line and on the L: `λ = 0`. -/
theorem exLine_leftValue : exLine.leftValue = 0 := exLine.g1_7.2.2.2.1 ⟨rfl, rfl⟩
theorem exL_leftValue : exL.leftValue = 0 := exL.g1_7.2.2.2.1 ⟨rfl, rfl⟩
/-- G1.7 for the reversed mixed shape: `λ = 1`. -/
theorem exNS_leftValue : exNS.leftValue = 1 := exNS.g1_7.2.2.2.2.1 ⟨rfl, rfl⟩
/-- G1.7 for the same-direction shapes: `λ = ind (X₁ < X₀)` resp. `ind (X₀ < X₁)`. -/
theorem exSS_leftValue : exSS.leftValue = 0 := by
  rw [exSS.g1_7.2.2.2.2.2.1 ⟨rfl, rfl⟩]; decide
theorem exNN_leftValue : exNN.leftValue = 1 := by
  rw [exNN.g1_7.2.2.2.2.2.2.1 ⟨rfl, rfl⟩]; decide

/-! ### Off-cut columns -/

theorem offcut_of_col (κ : TwoEndedCut) (x : ℤ) (hcore : ∀ i ≤ κ.m, (κ.core.pt i).1 ≠ x)
    (h0 : κ.X0 ≠ x) (h1 : κ.X1 ≠ x) (y : ℤ) : ¬κ.OnCut (x, y) := by
  rintro ⟨k, hk⟩
  have hx := congrArg Prod.fst hk
  rcases κ.cls k with ⟨-, e⟩ | ⟨n, -, hn, e⟩ | ⟨-, e⟩
  · rw [e] at hx; exact h0 hx
  · rw [e] at hx; exact hcore n hn hx
  · rw [e] at hx; exact h1 hx

theorem exLine_off (x y : ℤ) (hx : x ≠ 0) : ¬ exLine.OnCut (x, y) :=
  offcut_of_col exLine x (fun i hi => by
    have : i = 0 := by have : i ≤ 0 := hi; omega
    subst this; exact fun h => hx h.symm) (fun h => hx h.symm) (fun h => hx h.symm) y

theorem exL_off (x y : ℤ) (hx : x ≠ 0) (hx1 : x ≠ 1) : ¬ exL.OnCut (x, y) :=
  offcut_of_col exL x (fun i hi => by
    have hi' : i ≤ 2 := hi
    interval_cases i <;> (intro h; simp_all [MicroPath.pt, exL, pathL, LatticePath.vertexAt,
      Point.ofPosition, pos2] <;> omega))
    (fun h => hx h.symm) (fun h => hx1 h.symm) y

/-! ### B1 : G1.1 – G1.4, G1.15 -/

/-- G1.1: the origin is on the cut and hence neither strictly left nor strictly right. -/
theorem exL_g1_1 : ¬ exL.StrictLeft (0, 0) ∧ ¬ exL.StrictRight (0, 0) := by
  have hon : exL.OnCut (0, 0) := ⟨0, by decide⟩
  rcases (exL.g1_1 (0, 0)).1 with h | h | h
  · exact ⟨h.2.1, h.2.2⟩
  · exact absurd hon h.1
  · exact absurd hon h.1

/-- G1.2: the closed-walk parity identity, on the unit square. -/
theorem unitSquare_g1_2 (c : Cell) : ClosedWalk.unitSquare.parity c =
    ClosedWalk.unitSquare.leftParity c := ClosedWalk.parity_eq_leftParity _ c

/-- The covering boxes of the five examples. -/
def boxA : Box := ⟨-1, 2, -1, 2⟩

theorem exLine_covers : exLine.Covers boxA := by
  intro i hi
  have : i = 0 := by have : i ≤ 0 := hi; omega
  subst this; decide

theorem exL_covers : exL.Covers boxA := by
  intro i hi
  have hi' : i ≤ 2 := hi
  interval_cases i <;> decide

theorem exStep_covers (d0 d1 : AxisSign) : (exStep d0 d1).Covers boxA := by
  intro i hi
  have hi' : i ≤ 1 := hi
  interval_cases i
  · show boxA.Contains (pathStep.pt 0); decide
  · show boxA.Contains (pathStep.pt 1); decide

/-- G1.3: the canonical truncation is a simple closed walk, for each closure shape. -/
theorem g1_3_examples :
    (exLine.truncate exLine_covers).IsSimple ∧ (exL.truncate exL_covers).IsSimple ∧
    (exNS.truncate (exStep_covers _ _)).IsSimple ∧ (exSS.truncate (exStep_covers _ _)).IsSimple ∧
    (exNN.truncate (exStep_covers _ _)).IsSimple :=
  ⟨exLine.truncate_isSimple _, exL.truncate_isSimple _, exNS.truncate_isSimple _,
    exSS.truncate_isSimple _, exNN.truncate_isSimple _⟩

/-- G1.4: on the padded rectangle the truncation's parity is the intrinsic side parity. -/
theorem g1_4_example : (exL.truncate exL_covers).parity (0, 0) = exL.sideParity (0, 0) :=
  exL.truncate_parity exL_covers (by unfold TwoEndedCut.Padded boxA; decide)

/-- G1.15 (reversal): the reversed L has calibration `1`, and strict sides are exchanged. -/
theorem g1_15_reverse_example : exL.reverse.leftValue = 1 ∧
    (∀ p, exL.reverse.StrictLeft p ↔ exL.StrictRight p) := by
  refine ⟨?_, exL.g1_15_reverse.2.2.2.2.2.2.1⟩
  rw [exL.g1_15_reverse.2.2.2.2.2.1, exL_leftValue]; decide

/-- G1.15 (translation): translating the L by `(3, 5)` does not change `λ`. -/
theorem g1_15_translate_example (t : Position 2) : (exL.translate t).leftValue = 0 := by
  rw [(exL.g1_15_translate t).2.2.2.2.2.1, exL_leftValue]

/-! ### B2 : G1.5 – G1.8, G1.10, G1.11, G1.18 -/

/-- G1.5: the vertical edge `(0,-3)–(0,-2)` of the south tail is a cut edge, so its flanks have
different parity. -/
theorem g1_5_example : exL.sideParity (0, -3) ≠ exL.sideParity (-1, -3) :=
  (exL.g1_5.1 (.vertical (0, -3))).mpr ⟨-3, Or.inl ⟨by decide, by decide⟩⟩

/-- G1.8: the cut point `(1,0)` of the L has incident cells of both labels. -/
theorem g1_8_example : (∃ c, CellIncident (1, 0) c ∧ exL.LeftCell c) ∧
    (∃ c, CellIncident (1, 0) c ∧ exL.RightCell c) :=
  exL.g1_8.2 (1, 0) ⟨1, by decide⟩

/-- G1.18 (upward): the ray above `(5, −3)` is strictly right of the L. -/
theorem g1_18_example : ∀ n, 0 ≤ n →
    exL.pointParity (5, -3 + n) = ind (exL.X1 ≤ 5) ∧ exL.StrictRight (5, -3 + n) := by
  intro n hn
  have := exL.g1_18_up rfl rfl (5, -3) 0 (Or.inl rfl) (fun n => (5, -3 + (n : ℤ)))
    (fun _ => rfl) (fun n _ => exL_off _ _ (by norm_num) (by norm_num)) n.toNat (Nat.zero_le _)
  have e : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn
  simp only [e] at this
  exact ⟨this.1, this.2.2.mpr (by decide)⟩

/-- G1.18-cal on the same-direction shape `(south, south)`: the ray going south from `(-1, 4)`
stays left of everything (`F = 0`). -/
theorem g1_18_cal_example : ∀ n : ℕ, exSS.pointParity (-1, 4 - n) = 0 := by
  intro n
  have := exSS.g1_18_cal (-1, 4) .negative (Or.inl rfl) 0 (Or.inl rfl)
    (fun n => (-1, 4 - (n : ℤ))) (fun n => by simp [AxisSign.coefficient]; ring)
    (fun n _ => offcut_of_col exSS (-1) (fun i hi => by
      have hi' : i ≤ 1 := hi
      interval_cases i <;> (intro h; simp_all [MicroPath.pt, exStep, pathStep,
        LatticePath.vertexAt, Point.ofPosition, pos2])) (by decide) (by decide) _) n (Nat.zero_le _)
  rw [this.1]
  unfold TwoEndedCut.farCount
  decide

/-! ### The straight line: strict sides, G1.6, G1.13, G1.14, G1.16′ -/

theorem exLine_west (x y : ℤ) (hx : x < 0) : exLine.StrictLeft (x, y) := by
  refine ⟨exLine_off _ _ hx.ne, ?_⟩
  show exLine.sideParity (x, y) = exLine.leftValue
  rw [exLine.g1_7.1 (x, y) (fun i hi => by
    have : i = 0 := by have : i ≤ 0 := hi; omega
    subst this; exact hx), exLine_leftValue]

theorem exLine_east (y : ℤ) : exLine.StrictRight (1, y) := by
  have := exLine.g1_18_up rfl rfl (1, y) 0 (Or.inl rfl) (fun n => (1, y + (n : ℤ)))
    (fun _ => rfl) (fun n _ => exLine_off _ _ (by norm_num)) 0 (Nat.zero_le _)
  simpa using this.2.2.mpr (by exact (by decide : (0:ℤ) ≤ 1))

/-- G1.6: a walk from the strictly left point `(-1,0)` to the strictly right point `(1,0)` meets
the cut. -/
theorem g1_6_example : ∃ i : ℕ, i ≤ 2 ∧ exLine.OnCut (((i : ℤ) - 1, 0) : Point) :=
  exLine.contact_of_opposite (fun i => (((i : ℤ) - 1, 0) : Point)) 2
    (fun i _ => by
      beta_reduce
      left; refine ⟨?_, rfl⟩; push_cast; ring)
    (by simpa using exLine_west (-1) 0 (by norm_num))
    (by simpa using exLine_east 0)

/-- G1.13: from the cut point `(0,0)`, through the strictly right `(1,0)`, back to the cut. -/
theorem g1_13_example :
    let β : ℕ → Point := fun i => if i = 0 then (0, 0) else if i = 1 then (1, 0)
      else if i = 2 then (1, 1) else (0, 1)
    ∃ t, 1 ≤ t ∧ t ≤ 3 ∧ exLine.OnCut (β t) ∧
      (∀ i, 1 ≤ i → i < t → exLine.StrictRight (β i)) := by
  intro β
  have h0 : exLine.OnCut (β 0) := ⟨0, by decide⟩
  have h3 : exLine.OnCut (β 3) := ⟨1, by decide⟩
  obtain ⟨t, h1, h2, h3, -, h5⟩ := exLine.g1_13 β 3 (by norm_num)
    (fun i hi => by interval_cases i <;> decide) h0
    (fun e he hc => exLine_off 1 0 (by norm_num) (exLine.onCut_of_cutEdge he hc).2)
    (by simpa [β] using exLine_east 0)
    (fun h => h.1 h3)
  exact ⟨t, h1, h2, h3, h5⟩

/-- G1.14: from the cut point `(0,0)` westwards to the strictly left `(-2,0)`. -/
theorem g1_14_example :
    let β : ℕ → Point := fun i => (-(i : ℤ), 0)
    ∃ τ, τ < 2 ∧ exLine.OnCut (β τ) ∧ (∀ j, τ < j → j ≤ 2 → exLine.StrictLeft (β j)) := by
  intro β
  obtain ⟨τ, h1, h2, -, h4, -⟩ := exLine.g1_14 β 2
    (fun i _ => by
      beta_reduce
      right; left; refine ⟨?_, rfl⟩
      show -(((i + 1 : ℕ) : ℤ)) = -(i : ℤ) - 1
      push_cast; ring)
    ⟨0, by decide⟩
    (by simpa [β] using exLine_west (-2) 0 (by norm_num))
  exact ⟨τ, h1, h2, h4⟩

theorem zmod2_ne (a : ZMod 2) : a ≠ a + 1 := by revert a; decide

/-- G1.9: stepping from the cut point `(0,0)` to the strictly left point `(-1,0)`, the left cell
of the step has parity `λ`. -/
theorem g1_9_example : exLine.sideParity (leftCell ((0, 0) : Point) ((-1, 0) : Point)) =
    exLine.leftValue :=
  ((exLine.g1_9 (p := (0, 0)) (q := (-1, 0)) ⟨0, by decide⟩ (Or.inr (Or.inl ⟨rfl, rfl⟩))
    (exLine_off _ _ (by norm_num)) _ (Or.inl rfl)).1).mp (exLine_west (-1) 0 (by norm_num))

/-- G1.16′: the walk `(0,0) → (-1,0)` starts on the cut and its only step is not right; it leaves
the cut into the strictly left side. -/
theorem g1_16'_example :
    let β : ℕ → Point := fun i => if i = 0 then (0, 0) else (-1, 0)
    ∃ s, s < 1 ∧ ¬ exLine.RightStep (β s) (β (s + 1)) ∧ exLine.OnCut (β s) ∧
      (¬ exLine.OnCut (β (s + 1)) → exLine.StrictLeft (β (s + 1))) := by
  intro β
  have hq : ¬ exLine.OnCut (β 1) := exLine_off _ _ (by norm_num)
  have hbad : ¬ exLine.RightStep (β 0) (β 1) := by
    rintro ⟨e, he, hc | ⟨h1, h2⟩⟩
    · exact hq (exLine.onCut_of_cutEdge he hc).2
    · have := exLine.flank_parity_of_offcut he hq
      have hl : exLine.pointParity (β 1) = exLine.leftValue := (exLine_west (-1) 0 (by norm_num)).2
      have h1' : exLine.sideParity e.flankLo = exLine.leftValue + 1 := h1
      rw [this.1, hl] at h1'
      exact zmod2_ne _ h1'
  obtain ⟨s, hs, hb, -, hon, -, -, hend⟩ := exLine.g1_16' β 1
    (fun i hi => by
      have : i = 0 := by omega
      subst this; decide) ⟨0, by decide⟩ ⟨0, by omega, hbad⟩
  exact ⟨s, hs, hb, hon, hend⟩

/-- G1.10 on the L: the two label classes are the two dual components, and both are nonempty. -/
theorem g1_10_example :
    (∀ c c' : Cell, exL.sideParity c = exL.sideParity c' ↔ exL.DualReach c c') ∧
      (∃ c, exL.LeftCell c) ∧ (∃ c, exL.RightCell c) :=
  exL.g1_10 (by decide)

/-- G1.11 on the L (with `σ = κ`): nesting of the left sides. -/
theorem g1_11_example : ∀ p, exL.StrictLeft p → exL.StrictLeft p := by
  obtain ⟨w, hw⟩ := (exL.g1_10 (by decide)).2.1
  exact (exL.g1_11 exL (by decide) (by decide) (fun e h => Or.inl h) w hw hw).2.1

/-- G1.12 for two different cuts sharing the steps `(0,0) → (1,0) → (1,1)`. -/
theorem g1_12_example : ∀ q, UnitStep (1, 0) q → ¬ exL.OnCut
    q → ¬ (exStep .negative .positive).OnCut q →
    (exL.StrictLeft q ↔ (exStep .negative .positive).StrictLeft q) ∧
      (exL.StrictRight q ↔ (exStep .negative .positive).StrictRight q) :=
  (exL.g1_12 (exStep .negative .positive) (u := (0, 0)) (p := (1, 0)) (v := (1, 1))
    ⟨0, by decide, by decide⟩ ⟨1, by decide, by decide⟩ ⟨0, by decide, by decide⟩
    ⟨1, by decide, by decide⟩).2.1

theorem exL_off_corner : ¬ exL.OnCut (1, -1) := by
  rintro ⟨k, hk⟩
  rcases exL.cls k with ⟨h, e⟩ | ⟨n, rfl, hn, e⟩ | ⟨h, e⟩
  · rw [e] at hk
    have h1 := congrArg Prod.fst hk
    have h2 : exL.X0 = 0 := rfl
    dsimp only at h1
    omega
  · rw [e] at hk
    have hn' : n ≤ 2 := hn
    interval_cases n <;> exact absurd hk (by decide)
  · rw [e] at hk
    have h1 := congrArg Prod.snd hk
    have h2 : exL.y1 = 1 := rfl
    have h3 : exL.d1.coefficient = 1 := rfl
    have h4 : exL.m = 2 := rfl
    dsimp only at h1
    rw [h3] at h1
    omega

/-- G1.17 at the corner `(1,0)` of the L (incoming east, outgoing north): the point below is
strictly right, matching the turn order. -/
theorem g1_17_example : exL.StrictRight (1, -1) ↔ signedOutgoingOrder .positive east north south :=
  (exL.g1_17 (u := (0, 0)) (p := (1, 0)) (v := (1, 1)) (q := (1, -1)) (h := east) (o := north)
    (e := south) ⟨0, by decide, by decide⟩ ⟨1, by decide, by decide⟩
    (by rw [stepVector_east]; decide) (by rw [stepVector_north]; decide)
    (by rw [stepVector_south]; decide) exL_off_corner).1

/-- G1.17, `outgoingTurnOrder` form: the corner `(1,0)` of the L, incoming from `(0,0)`, leaving
to `(1,1)`, probing `(1,-1)`. -/
theorem g1_17_positional_example {hux : Adjacent (pos2 0 0) (pos2 1 0)}
    {hxy : Adjacent (pos2 1 0) (pos2 1 1)} {hxz : Adjacent (pos2 1 0) (pos2 1 (-1))} :
    exL.StrictRight (Point.ofPosition (pos2 1 (-1))) ↔
      outgoingTurnOrder .positive hux hxy hxz :=
  (exL.g1_17_positional hux hxy hxz ⟨0, by decide, by decide⟩ ⟨1, by decide, by decide⟩
    exL_off_corner).1

/-! ### B4 : E1 – E4 on `examplePath` -/

/-- E1: the micro-walk of `examplePath` (three bonds) has `12` steps, and micro-point `6`
(= point `2` of the bond `(1,0) → (1,1)`) is `(4, 2)`. -/
theorem e1_example : (microWalk examplePath).len = 12 ∧
    MicroPath.pt (microWalk examplePath) 6 = (4, 2) := by
  refine ⟨(e1 examplePath).1, ?_⟩
  have := (e1 examplePath).2.2.1 1 (by decide) 2 (by norm_num)
  exact this.trans (by decide)

/-- E2: micro-times `3` and `7` of `examplePath` give different points. -/
theorem e2_example : walkPt examplePath.vertexAt 0 3 ≠ walkPt examplePath.vertexAt 0 7 :=
  fun h => by
    have := walkPt_injective examplePath (by decide) (by decide) h
    omega

/-- E3: the top bond of `examplePath` meets the south ray of the bottom bond's midpoint in no
micro-point. -/
theorem e3_example : ¬ OnOpenRay (scale4Midpoint (pos2 0 0) (pos2 1 0)) south
    (segPt (pos2 1 1) (pos2 0 1) 2) := by
  have ht : (pos2 1 1, pos2 0 1) ∈ examplePath.bonds := by rw [examplePath_bonds]; simp
  exact e3_visible (example_visibility.1) (s := (pos2 1 1, pos2 0 1)) ht
    (examplePath.adjacent_of_mem_bonds ht) (k := 2) (by norm_num)

/-- E3 (clearance): every micro-point of `examplePath`'s micro-walk lies on an obstacle bond;
hence in the column of the midpoint `(2,0)` of the south-visible bottom bond, no micro-point lies
below it. -/
theorem e3_clearance_example :
    ∀ i ≤ (microWalk examplePath).len,
      (MicroPath.pt (microWalk examplePath) i).1 = (MicroPath.pt (microWalk examplePath) 2).1 →
      AxisSign.negative.coefficient * ((MicroPath.pt (microWalk examplePath) i).2 -
        (MicroPath.pt (microWalk examplePath) 2).2) ≤ 0 := by
  have hlen : (microWalk examplePath).len = 12 := (e1 examplePath).1
  have hm : MicroPath.pt (microWalk examplePath) 2 =
      scale4Midpoint (pos2 0 0) (pos2 1 0) :=
    (microWalk_pt examplePath (by decide)).trans (by decide)
  have hcov : ∀ i ≤ (microWalk examplePath).len, ∃ s ∈ pathObstacles examplePath,
      SegmentHits s (MicroPath.pt (microWalk examplePath) i) := by
    intro i hi
    rw [hlen] at hi
    obtain ⟨n, k, hn, hk, rfl⟩ : ∃ n k : ℕ, n < 3 ∧ k ≤ 4 ∧ i = 4 * n + k := by
      by_cases h : i < 12
      · exact ⟨i / 4, i % 4, by omega, by omega, by omega⟩
      · exact ⟨2, 4, by omega, le_rfl, by omega⟩
    have hl : n + 1 < examplePath.vertices.length := by
      have : examplePath.vertices.length = 4 := rfl
      omega
    refine ⟨(examplePath.vertexAt n, examplePath.vertexAt (n + 1)), ?_, ?_⟩
    · refine examplePath.mem_bonds_iff.mpr ⟨n, hl, ?_⟩
      rw [examplePath.vertexAt_eq (by omega), examplePath.vertexAt_eq hl]
    · rw [(segmentHits_iff (examplePath.adjacent_vertexAt hl) _)]
      have h4 : examplePath.vertices.length = 4 := rfl
      exact ⟨k, hk, (e1 examplePath).2.2.1 n (by omega) k hk⟩
  exact e3_clearance (microWalk examplePath) .negative (A := pos2 0 0) (B := pos2 1 0)
    example_visibility.1 2 hm hcov

/-- E4: the micro-point `(2, 0)` of the bond `(0,0) → (1,0)` is its midpoint. -/
theorem e4_example : segPt (pos2 0 0) (pos2 1 0) 2 = scale4Midpoint (pos2 0 0) (pos2 1 0) := by
  have hb : (pos2 0 0, pos2 1 0) ∈ examplePath.bonds := by rw [examplePath_bonds]; simp
  exact (e4.2.2.2 (examplePath.adjacent_of_mem_bonds hb) (k := 2) (by norm_num) (c := 0) (y := 0)
    (by decide)).2

end TwoEndedCutExamples

end Planar
end Geometry
end Tile
