/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.Positions
public import Tile.Construction.Passes.Delay.SegmentGeometry
public import Tile.Construction.Passes.Delay.Word

@[expose] public section


/-! Source coordinate families for the DELAY stage.  The lists below project
the structural path constructors; they contain no stock indices or generated
cell-code tables.  Bounds feed the stage's existing far-offset argument. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Control

def DKey.phase : DKey → Nat
  | .idle ph | .deposit ph _ _ _ => ph
  | .dormant => 0

def DKey.first : DKey → Bool
  | .deposit _ _ first _ => first
  | _ => false

def DKey.final : DKey → Bool
  | .deposit _ _ _ final => final
  | _ => false

end Tile.Construction.Passes.Delay.Control

namespace Tile.Construction.Passes.Delay.StageGeometry
open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.StructuralRouteGeometry
open Tile.Construction.Passes.Delay.StructuralRoutePrefix
open Tile.Construction.Passes.Delay.StructuralRouteContinuation
open Tile.Construction.Passes.Delay.SegmentGeometry
open Tile.Construction.Passes.Delay.Positions

abbrev Pt := Tile.Construction.Passes.Fan.StructuralGuide.Pt

def pointPosition (q : Pt) : Position 3 := pos q.1 q.2.1 q.2.2

/-- The serial prefix positions, before adding the continuing reset fork. -/
def serialPrefixPositions (k : DKey) : List (Position 3) :=
  (List.finRange (prefixPoints 31 0 k).length).map fun i =>
    pointPosition (point (prefixPoints 31 0 k) i)

/-- Continuing keys produce the complete prefix including its fork. -/
def prefixGeom (k : DKey) : List (Position 3) :=
  if Tile.Construction.Passes.Delay.West.continuing k then
    serialPrefixPositions k ++ [pos 31 8 5]
  else []

/-- A final key's source serial path ends at the gate tile. -/
def zGeom (k : DKey) : List (Position 3) :=
  if k.final then serialPrefixPositions k else []

abbrev segGeomF := segmentPositions true
abbrev segGeomM := segmentPositions false

def headGeom : List (Position 3) :=
  (List.finRange (headPoints (-1) 0).length).map fun i =>
    pointPosition (point (headPoints (-1) 0) i)

theorem prefixPiece_positions (μ : Mode) (p : Parity) (k : DKey) :
    (prefixPiece μ p k 31 0).map Prod.fst = serialPrefixPositions k := by
  simp [prefixPiece,serialPrefixPositions,pointPosition,List.map_map,Function.comp_def]

theorem headPiece_positions (μ : Mode) (p : Parity) (k : DKey)
    (next : Tile.Construction.Passes.Delay.Core.Label) :
    (headPiece μ p k next (-1) 0).map Prod.fst = headGeom := by
  simp [headPiece,headGeom,pointPosition,List.map_map,Function.comp_def]

/-- The same rectangle used by the stage far-offset separation proof. -/
def Bounded (ylo : Int) (cells : List (Position 3)) : Prop :=
  ∀ q ∈ cells, -3 ≤ q 0 ∧ q 0 ≤ 51 ∧ ylo ≤ q 1 ∧ q 1 ≤ 25

private theorem reader_bound (b : Bool) : Bounded (-1) (readerPositions b) := by
  unfold Bounded
  cases b <;> decide

private theorem store_bound (p : Parity) (b w : Bool) :
    Bounded (-1) (nativeStorePositions p b w) := by
  unfold Bounded
  cases p <;> cases b <;> cases w <;> decide

private theorem return_bound (p : Parity) (w : Bool) :
    Bounded (-1) (nativeReturnPositions p w) := by
  unfold Bounded
  cases p <;> cases w <;> decide

private theorem guide_bound : Bounded (-1) guidePositions := by
  unfold Bounded
  decide

/-- The station rectangle follows componentwise from its source paths.
Parity and bit cases are confined to each small coordinate component. -/
theorem station_bound (p : Parity) (b w : Bool) :
    Bounded (-1) (stationPositions p b w) := by
  intro q hq
  simp only [stationPositions,List.mem_append,List.mem_singleton,or_assoc] at hq
  rcases hq with hr | hs | ht | hg | hf
  · exact reader_bound b q hr
  · exact store_bound p b w q hs
  · exact return_bound p w q ht
  · exact guide_bound q hg
  · subst q; decide

theorem segment_bound (first : Bool) : Bounded (-1) (segmentPositions first) := by
  unfold Bounded
  cases first <;> decide

theorem head_bound : Bounded (-1) headGeom := by unfold Bounded; decide

/-- Scheduled output phases place the deposit offset between 1 and 17.
This arithmetic fact is checked on the source 32-phase controller only. -/
theorem depositOffset_bounds : ∀ ph : Fin 32, outputPhase ph = true →
    1 ≤ depositOffset ph.val ∧ depositOffset ph.val ≤ 17 := by decide

private def swapXY (q : Pt) : Pt := (q.2.1,q.1,q.2.2)

/-- Axis interpolation also stays between the endpoint y coordinates.
When x changes, y is constant; otherwise exchange x and y and reuse the
source interpolation theorem. -/
theorem axisSegment_y_between (a b q : Pt)
    (hq : q ∈ Tile.Construction.Passes.Fan.StructuralGuide.axisSegment a b) :
    min a.2.1 b.2.1 ≤ q.2.1 ∧ q.2.1 ≤ max a.2.1 b.2.1 := by
  by_cases hx : b.1-a.1 = 0
  · have hswap : (Tile.Construction.Passes.Fan.StructuralGuide.axisSegment a b).map swapXY =
        Tile.Construction.Passes.Fan.StructuralGuide.axisSegment (swapXY a) (swapXY b) := by
      simp [Tile.Construction.Passes.Fan.StructuralGuide.axisSegment,swapXY,hx,List.map_map,
          Function.comp_def]
      split_ifs <;> simp [List.map_map,Function.comp_def,swapXY]
    have hm := List.mem_map_of_mem (f := swapXY) hq
    rw [hswap] at hm
    exact Tile.Construction.Passes.Fan.StructuralGuide.axisSegment_x_between _ _ _ hm
  · have hm : q ∈ (List.range (b.1-a.1).natAbs).map (fun i =>
        (a.1 + (if 0 < b.1-a.1 then 1 else -1) * ((i+1 : Nat) : Int),
          a.2.1,a.2.2)) := by
      simpa [Tile.Construction.Passes.Fan.StructuralGuide.axisSegment,hx] using hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    exact ⟨min_le_left _ _,le_max_left _ _⟩

/-- A source polyline stays in every rectangle containing its corners.
The proof is independent of path length and of DELAY control labels. -/
theorem polyline_xy_bounds (xs : List Pt) (xlo xhi ylo yhi : Int) :
    (∀ q ∈ xs, xlo ≤ q.1 ∧ q.1 ≤ xhi ∧ ylo ≤ q.2.1 ∧ q.2.1 ≤ yhi) →
    ∀ q ∈ Tile.Construction.Passes.Fan.StructuralGuide.polyline xs,
      xlo ≤ q.1 ∧ q.1 ≤ xhi ∧ ylo ≤ q.2.1 ∧ q.2.1 ≤ yhi := by
  induction xs with
  | nil => simp [Tile.Construction.Passes.Fan.StructuralGuide.polyline]
  | cons a xs ih =>
    intro h q hq
    cases xs with
    | nil =>
      simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline,List.mem_singleton] at hq
      subst q
      exact h a (by simp)
    | cons b rest =>
      simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline,List.mem_cons,
          List.mem_append,or_assoc] at hq
      rcases hq with rfl | hs | ht
      · exact h q (by simp)
      · have ha := h a (by simp)
        have hb := h b (by simp)
        have hx := Tile.Construction.Passes.Fan.StructuralGuide.axisSegment_x_between a b q hs
        have hy := axisSegment_y_between a b q hs
        have hxl := le_min ha.1 hb.1
        have hxu := max_le ha.2.1 hb.2.1
        have hyl := le_min ha.2.2.1 hb.2.2.1
        have hyu := max_le ha.2.2.2 hb.2.2.2
        omega
      · exact ih (fun r hr => h r (List.mem_cons_of_mem a hr))
          q (List.mem_of_mem_drop ht)

private theorem mem_cleanAfter (previous : Pt) (xs : List Pt) {q : Pt}
    (hq : q ∈ cleanAfter previous xs) : q ∈ xs := by
  induction xs generalizing previous with
  | nil => simp [cleanAfter] at hq
  | cons a rest ih =>
    simp only [cleanAfter] at hq
    split_ifs at hq
    · exact List.mem_cons_of_mem _ (ih _ hq)
    · rcases List.mem_cons.mp hq with heq | hr
      · exact List.mem_cons.mpr (Or.inl heq)
      · exact List.mem_cons_of_mem _ (ih _ hr)

private theorem mem_cleanCorners (xs : List Pt) {q : Pt}
    (hq : q ∈ cleanCorners xs) : q ∈ xs := by
  cases xs with
  | nil => simp [cleanCorners] at hq
  | cons a rest =>
    rcases List.mem_cons.mp hq with heq | hr
    · exact List.mem_cons.mpr (Or.inl heq)
    · exact List.mem_cons_of_mem _ (mem_cleanAfter a rest hr)

/-- Bounds of the source excursion corners, with the first-pass cap
restricted to its actual offset 17.  No path cells are enumerated. -/
theorem excursionCorners_bounds (v : Int) (bit first final : Bool)
    (hvlo : 1 ≤ v) (hvhi : v ≤ 17) (hfirst : first = true → v = 17) :
    ∀ q ∈ excursionCorners 31 0 v bit first final,
      -3 ≤ q.1 ∧ q.1 ≤ 51 ∧ (if first then -15 else -1) ≤ q.2.1 ∧ q.2.1 ≤ 25 := by
  cases bit <;> cases first <;> cases final <;>
    simp [excursionCorners] at hfirst ⊢ <;> omega

theorem excursionPoints_bounds (ph : Nat) (bit first final : Bool)
    (hvlo : 1 ≤ depositOffset ph) (hvhi : depositOffset ph ≤ 17)
    (hfirst : first = true → depositOffset ph = 17) :
    ∀ q ∈ excursionPoints 31 0 ph bit first final,
      -3 ≤ q.1 ∧ q.1 ≤ 51 ∧ (if first then -15 else -1) ≤ q.2.1 ∧ q.2.1 ≤ 25 := by
  apply polyline_xy_bounds
  intro q hq
  exact excursionCorners_bounds _ _ _ _ hvlo hvhi hfirst q (mem_cleanCorners _ hq)

private theorem tailPoints_bounds (fromZ1 : Bool) :
    ∀ q ∈ tailPoints 31 0 fromZ1,
      -3 ≤ q.1 ∧ q.1 ≤ 51 ∧ -1 ≤ q.2.1 ∧ q.2.1 ≤ 25 := by
  cases fromZ1 <;> decide

/-- The actual controller supplies both the coordinate offset bounds and
the exceptional first/final conditions needed by stage geometry. -/
theorem keyOf_deposit_conditions (s : DState) (ph : Nat) (bit first final : Bool)
    (hkey : keyOf s = .deposit ph bit first final) :
    1 ≤ depositOffset ph ∧ depositOffset ph ≤ 17 ∧
    (first = true → depositOffset ph = 17) ∧
    (final = true → bit = true ∧ first = false) := by
  rcases s with ⟨sv,hvalid⟩
  cases sv with
  | idle n => simp [keyOf] at hkey
  | output n f held seen =>
    by_cases hguard : (!seen && (!held || f)) = true
    · simp [keyOf,hguard] at hkey
    · have heq : DKey.deposit n.val held f (!seen) = .deposit ph bit first final := by
        simpa [keyOf,hguard] using hkey
      have hh : n.val = ph ∧ held = bit ∧ f = first ∧ (!seen) = final := by
        simpa only [DKey.deposit.injEq] using heq
      rcases hh with ⟨hph,hbit,hfirst,hfinal⟩
      subst ph; subst bit; subst first; subst final
      have hv : outputPhase n = true ∧ (!f || n.val == 0) = true := by
        simpa only [valid,Bool.and_eq_true] using hvalid
      have hb := depositOffset_bounds n hv.1
      refine ⟨hb.1,hb.2,?_,?_⟩
      · intro hf
        have hn : n.val = 0 := by simpa [hf] using hv.2
        simp [depositOffset,hn]
      · intro hfinal
        cases f <;> cases held <;> cases seen <;> simp_all

private theorem prefixPoints_bounds (k : DKey)
    (hdep : ∀ ph bit first final, k = .deposit ph bit first final →
      1 ≤ depositOffset ph ∧ depositOffset ph ≤ 17 ∧
      (first = true → depositOffset ph = 17)) :
    ∀ q ∈ prefixPoints 31 0 k,
      -3 ≤ q.1 ∧ q.1 ≤ 51 ∧ (if k.first then -15 else -1) ≤ q.2.1 ∧ q.2.1 ≤ 25 := by
  cases k with
  | dormant => simp [prefixPoints]
  | idle ph => exact tailPoints_bounds false
  | deposit ph bit first final =>
    have hd := hdep ph bit first final rfl
    have he := excursionPoints_bounds ph bit first final hd.1 hd.2.1 hd.2.2
    intro q hq
    cases final
    · simp only [prefixPoints,Bool.false_eq_true,if_false,List.mem_append] at hq
      rcases hq with hex | ht
      · exact he q hex
      · have h := tailPoints_bounds true q (List.mem_of_mem_drop ht)
        change -3 ≤ q.1 ∧ q.1 ≤ 51 ∧ (if first then -15 else -1) ≤ q.2.1 ∧ q.2.1 ≤ 25
        cases first <;> simp_all <;> omega
    · exact he q hq

private theorem serial_prefix_bound (s : DState) :
    Bounded (if (keyOf s).first then -15 else -1)
      (serialPrefixPositions (keyOf s)) := by
  have hp := prefixPoints_bounds (keyOf s) (fun ph bit first final hk => by
    have h := keyOf_deposit_conditions s ph bit first final hk
    exact ⟨h.1,h.2.1,h.2.2.1⟩)
  intro q hq
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
  have h := hp _ (List.getElem_mem i.isLt)
  simpa [pointPosition,point,pos] using h

/-- The source continuing prefix, including its final fork, satisfies the
stage rectangle for every actual source control state. -/
theorem prefix_bound (s : DState) :
    Bounded (if (keyOf s).first then -15 else -1) (prefixGeom (keyOf s)) := by
  intro q hq
  unfold prefixGeom at hq
  split_ifs at hq
  · rcases List.mem_append.mp hq with hs | hf
    · exact serial_prefix_bound s q hs
    · simp only [List.mem_singleton] at hf
      subst q
      cases (keyOf s).first <;> decide
  · simp at hq

/-- Final output controls cannot carry the first-pass cap.  Thus their
gate paths satisfy the ordinary y lower bound, not the first-prefix bound. -/
theorem gate_bound (s : DState) : Bounded (-1) (zGeom (keyOf s)) := by
  intro q hq
  by_cases hf : (keyOf s).final = true
  · rw [zGeom,if_pos hf] at hq
    have hfirst : (keyOf s).first = false := by
      cases hk : keyOf s with
      | dormant => simp [hk,DKey.final] at hf
      | idle ph => simp [hk,DKey.final] at hf
      | deposit ph bit first final =>
        have hc := keyOf_deposit_conditions s ph bit first final hk
        have hz : final = true := by simpa [hk,DKey.final] using hf
        simpa [hk,DKey.first] using (hc.2.2.2 hz).2
    have h := serial_prefix_bound s q hq
    simpa [hfirst] using h
  · simp [zGeom,hf] at hq


/-- Consecutive scheduled output phases can only start at offsets 1 or 2.
This is arithmetic on the 32-phase controller, independent of route cells. -/
theorem consecutive_output_offset : ∀ ph : Fin 32, outputPhase ph = true →
    outputPhase ⟨(ph.val + 1) % 32, Nat.mod_lt _ (by omega)⟩ = true →
    depositOffset ph.val ≤ 2 := by decide

/-- A deposit key retains the valid source state's scheduled phase. -/
theorem keyOf_deposit_phase (s : DState) (ph : Nat) (bit first final : Bool)
    (hkey : keyOf s = .deposit ph bit first final) :
    ∃ hph : ph < 32, outputPhase ⟨ph,hph⟩ = true := by
  rcases s with ⟨sv,hvalid⟩
  cases sv with
  | idle n => simp [keyOf] at hkey
  | output n f held seen =>
    by_cases hguard : (!seen && (!held || f)) = true
    · simp [keyOf,hguard] at hkey
    · have heq : DKey.deposit n.val held f (!seen) = .deposit ph bit first final := by
        simpa [keyOf,hguard] using hkey
      have hp : n.val = ph := (DKey.deposit.inj heq).1
      subst ph
      refine ⟨n.isLt,?_⟩
      have hv : outputPhase n = true ∧ (!f || n.val == 0) = true := by
        simpa only [valid,Bool.and_eq_true] using hvalid
      exact hv.1

/-- Continuing excursions reach at most one cell above the output offset.
The first-pass cap extends downward and does not change this bound. -/
theorem excursion_upper (ph : Nat) (bit first : Bool) (U : Int)
    (hvlo : 1 ≤ depositOffset ph) (hvhi : depositOffset ph ≤ 17)
    (hfirst : first = true → depositOffset ph = 17)
    (hU : 8 ≤ U) (hvU : depositOffset ph + 1 ≤ U) :
    ∀ q ∈ excursionPoints 31 0 ph bit first false, q.2.1 ≤ U := by
  have hc : ∀ q ∈ excursionCorners 31 0 (depositOffset ph) bit first false,
      q.2.1 ≤ U := by
    cases bit <;> cases first <;>
      simp [excursionCorners] at hfirst ⊢ <;> omega
  have hb := polyline_xy_bounds
    (cleanCorners (excursionCorners 31 0 (depositOffset ph) bit first false))
    (-3) 51 (if first then -15 else -1) U (by
      intro q hq
      have hm := mem_cleanCorners _ hq
      have h := excursionCorners_bounds _ _ _ _ hvlo hvhi hfirst q hm
      exact ⟨h.1,h.2.1,h.2.2.1,hc q hm⟩)
  intro q hq
  exact (hb q hq).2.2.2

theorem tailPoints_y (fromZ1 : Bool) : ∀ q ∈ tailPoints 31 0 fromZ1,
    2 ≤ q.2.1 ∧ q.2.1 ≤ 8 := by cases fromZ1 <;> decide

/-- Upper bound for a continuing source prefix, parametrized by the
scheduled deposit offset. Final keys contribute no continuing prefix. -/
theorem prefix_upper (s : DState) (U : Int) (hU : 8 ≤ U)
    (hdep : ∀ ph bit first, keyOf s = .deposit ph bit first false →
      depositOffset ph + 1 ≤ U) :
    ∀ q ∈ prefixGeom (keyOf s), q 1 ≤ U := by
  intro q hq
  unfold prefixGeom at hq
  split_ifs at hq with hcont
  · rcases List.mem_append.mp hq with hq | hq
    · have hp : ∀ r ∈ prefixPoints 31 0 (keyOf s), r.2.1 ≤ U := by
        intro r hr
        cases hk : keyOf s with
        | dormant => simp [hk,Tile.Construction.Passes.Delay.West.continuing] at hcont
        | idle ph =>
          exact le_trans (tailPoints_y false r (by simpa [hk,prefixPoints] using hr)).2 hU
        | deposit ph bit first final =>
          cases final
          · have hd := keyOf_deposit_conditions s ph bit first false hk
            have he := excursion_upper ph bit first U hd.1 hd.2.1 hd.2.2.1 hU
              (hdep ph bit first hk)
            have hr' : r ∈ excursionPoints 31 0 ph bit first false ++
                (tailPoints 31 0 true).drop 1 := by simpa [hk,prefixPoints] using hr
            rcases List.mem_append.mp hr' with hr' | hr'
            · exact he r hr'
            · exact le_trans (tailPoints_y true r (List.mem_of_mem_drop hr')).2 hU
          · simp [hk,Tile.Construction.Passes.Delay.West.continuing] at hcont
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
      exact hp _ (List.getElem_mem i.isLt)
    · simp only [List.mem_singleton] at hq
      subst q
      exact hU
  · simp at hq

#print axioms station_bound
#print axioms prefix_upper
#print axioms keyOf_deposit_phase
#print axioms consecutive_output_offset
#print axioms segment_bound
#print axioms head_bound
#print axioms depositOffset_bounds
#print axioms polyline_xy_bounds
#print axioms keyOf_deposit_conditions
#print axioms prefix_bound
#print axioms gate_bound
end Tile.Construction.Passes.Delay.StageGeometry
