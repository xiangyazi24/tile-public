/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralPrefixAdjacency

@[expose] public section


/-! The fixed deposit-prefix replacement of paper §2.17.  The object is an
edit of source corners before interpolation; its parameter domain is the
deposit image of valid source controls, including every output phase. -/
set_option autoImplicit false
namespace Tile.Section4.U4.DelayDepositRepairGeometry
open Tile.Section4.U4.DelayStructuralControl
open Tile.Section4.U4.FanStructuralGuide (Pt polyline axisSegment toward)
open Tile.Section4.U4.DelayStructuralRouteGeometry (depositOffset excursionCorners cleanCorners)
open Tile.Section4.U4.DelayStructuralPrefixGeometry
open Tile.Section4.U4.DelayStructuralPrefixAdjacency

/-- A deposit parameter carries the actual valid source control, rather
than an arbitrary tuple of unbounded natural-number fields. -/
abbrev DepositState := {s : DState // ∃ ph bit first final,
  keyOf s = .deposit ph bit first final}

noncomputable instance depositStateFintype : Fintype DepositState := Fintype.ofFinite _

/-- The first flag is admitted only at source phase zero. -/
theorem first_phase_zero (s : DState) (ph : Nat) (bit first final : Bool)
    (hk : keyOf s = .deposit ph bit first final) (hf : first = true) : ph = 0 := by
  rcases s with ⟨sv,hvalid⟩
  cases sv with
  | idle n => simp [keyOf] at hk
  | output n f held seen =>
    by_cases hguard : (!seen && (!held || f)) = true
    · simp [keyOf,hguard] at hk
    · have heq : DKey.deposit n.val held f (!seen) = .deposit ph bit first final := by
        simpa [keyOf,hguard] using hk
      have hh : n.val = ph ∧ held = bit ∧ f = first ∧ (!seen) = final := by
        simpa only [DKey.deposit.injEq] using heq
      rcases hh with ⟨hph,hbit,hfirst,hfinal⟩
      have hf0 : f = true := hfirst.trans hf
      have hv : outputPhase n = true ∧ (!f || n.val == 0) = true := by
        simpa only [valid,Bool.and_eq_true] using hvalid
      have hn : n.val = 0 := by simpa [hf0] using hv.2
      exact hph.symm.trans hn

/-- The accepted translation is applied to the complete source excursion. -/
def translate (q : Pt) : Pt := (q.1 + 1, q.2.1 + 3, q.2.2)

/-- Replace the single source wall by its specified two-level detour. The
cut index is determined by source constructors, never by searching points. -/
def repairedExcursionCorners (v : Int) (bit first final : Bool) : List Pt :=
  let old := (excursionCorners 31 0 v bit first final).map translate
  let cut := (if first then 14 else 6) + (if final then 5 else 2)
  let Y := v + 4
  let detour : List Pt := if final then
    [(51,Y,3), (51,Y+1,3), (51,Y+1,1), (51,Y,1)]
    else [(46,Y+1,3), (46,Y+1,1), (46,Y,1)]
  old.take cut ++ detour ++ old.drop cut

/-- Entry and continuing reset rejoin, in the unchanged global frame. The
last three corners are the original tail after its shared initial corner. -/
def corners (v : Int) (bit first final : Bool) : List Pt :=
  [(31,2,0), (32,2,0)] ++ repairedExcursionCorners v bit first final ++
    (if final then [] else
      [(31,5,1), (31,2,1), (31,2,5), (32,2,5), (32,8,5)])

/-- Axis interpolation removes shared segment endpoints exactly once. -/
def points (ph : Nat) (bit first final : Bool) : List Pt :=
  polyline (cleanCorners (corners (depositOffset ph) bit first final))

/-- The separately scheduled source fork precedes the replacement. -/
def producer : Pt := (31,1,0)

theorem producer_ne_first : producer ≠ (31,2,0) := by
  intro he
  have hy := congrArg (fun q : Pt => q.2.1) he
  norm_num [producer] at hy

theorem corners_aligned (v : Int) (bit first final : Bool)
    (hf : final = true → bit = true ∧ first = false) :
    List.IsChain Aligned (corners v bit first final) := by
  cases final with
  | false => cases first <;>
      simp [corners, repairedExcursionCorners, excursionCorners, translate,
        List.isChain_cons_cons, Aligned] <;> omega
  | true => obtain ⟨rfl,rfl⟩ := hf rfl
            simp [corners, repairedExcursionCorners, excursionCorners, translate,
              List.isChain_cons_cons, Aligned] <;> omega

theorem points_chain (ph : Nat) (bit first final : Bool)
    (hf : final = true → bit = true ∧ first = false) :
    List.IsChain Adjacent (points ph bit first final) := by
  rw [points, polyline_cleanCorners]
  exact polyline_chain _ (corners_aligned _ _ _ _ hf)

/- The following three interval proofs compare source-open axis segments.
They keep the deposit height and bit coordinate symbolic. -/
theorem final_nodup (v : Int) (hv : 1 ≤ v ∧ v ≤ 17) :
    (producer :: polyline (corners v true false true)).Nodup := by
  dsimp [producer, corners, repairedExcursionCorners, excursionCorners, translate]
  simp only [List.map_cons, List.map_nil, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append]
  simp only [translate]
  simp only [polyline, List.cons_append, List.drop_succ_cons, List.drop_zero, List.append_nil]
  simp only [List.nodup_cons, List.nodup_append', axisSegment_nodup,
    List.mem_append, List.mem_cons, not_or, List.disjoint_append_right, List.disjoint_append_left, true_and]
  repeat' constructor
  all_goals first
  | exact producer_ne_first
  | (intro hm
     have hb := axisSegment_mem _ _ _ hm
     clear hm
     norm_num at hb <;> (try split_ifs at hb) <;>
       simp only [InSegment, Prod.ext_iff] at hb <;> norm_num at * <;> omega)
  | (apply List.disjoint_left.mpr
     intro q hq hr
     have hb := axisSegment_mem _ _ _ hq
     have hc := axisSegment_mem _ _ _ hr
     clear hq hr
     norm_num at hb hc <;> (try split_ifs at hb hc) <;>
       simp only [InSegment, Prod.ext_iff] at hb hc <;> norm_num at * <;> omega)

set_option maxHeartbeats 800000 in
theorem continuing_plain_nodup (v : Int) (bit : Bool) (hv : 1 ≤ v ∧ v ≤ 17) :
    (producer :: polyline (corners v bit false false)).Nodup := by
  have hb : 0 ≤ (if bit then (0 : Int) else 1) ∧
      (if bit then (0 : Int) else 1) ≤ 1 := by split_ifs <;> norm_num
  dsimp [producer, corners, repairedExcursionCorners, excursionCorners, translate]
  generalize he : (if bit then (0 : Int) else 1) = b at hb ⊢
  simp only [List.map_cons, List.map_nil, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append]
  simp only [translate]
  simp only [polyline, List.cons_append, List.drop_succ_cons, List.drop_zero, List.append_nil]
  simp only [List.nodup_cons, List.nodup_append', axisSegment_nodup,
    List.mem_append, List.mem_cons, not_or, List.disjoint_append_right, List.disjoint_append_left, true_and]
  repeat' constructor
  all_goals first
  | exact producer_ne_first
  | (intro hm
     have hc := axisSegment_mem _ _ _ hm
     clear hm
     norm_num at hc <;> (try split_ifs at hc) <;>
       simp only [InSegment, Prod.ext_iff] at hc <;> norm_num at * <;> omega)
  | (apply List.disjoint_left.mpr
     intro q hq hr
     have hc := axisSegment_mem _ _ _ hq
     have hd := axisSegment_mem _ _ _ hr
     clear hq hr
     norm_num at hc hd <;> (try split_ifs at hc hd) <;>
       simp only [InSegment, Prod.ext_iff] at hc hd <;> norm_num at * <;> omega)

set_option maxHeartbeats 800000 in
theorem continuing_first_nodup (bit : Bool) :
    (producer :: polyline (corners 17 bit true false)).Nodup := by
  have hb : 0 ≤ (if bit then (0 : Int) else 1) ∧
      (if bit then (0 : Int) else 1) ≤ 1 := by split_ifs <;> norm_num
  dsimp [producer, corners, repairedExcursionCorners, excursionCorners, translate]
  generalize he : (if bit then (0 : Int) else 1) = b at hb ⊢
  simp only [List.map_cons, List.map_nil, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append]
  simp only [translate]
  simp only [polyline, List.cons_append, List.drop_succ_cons, List.drop_zero, List.append_nil]
  simp only [List.nodup_cons, List.nodup_append', axisSegment_nodup,
    List.mem_append, List.mem_cons, not_or, List.disjoint_append_right, List.disjoint_append_left, true_and]
  repeat' constructor
  all_goals first
  | exact producer_ne_first
  | (intro hm
     have hc := axisSegment_mem _ _ _ hm
     clear hm
     norm_num at hc <;> (try split_ifs at hc) <;>
       simp only [InSegment, Prod.ext_iff] at hc <;> norm_num at * <;> omega)
  | (apply List.disjoint_left.mpr
     intro q hq hr
     have hc := axisSegment_mem _ _ _ hq
     have hd := axisSegment_mem _ _ _ hr
     clear hq hr
     norm_num at hc hd <;> (try split_ifs at hc hd) <;>
       simp only [InSegment, Prod.ext_iff] at hc hd <;> norm_num at * <;> omega)

theorem producer_points_nodup (s : DState) (ph : Nat) (bit first final : Bool)
    (hk : keyOf s = .deposit ph bit first final) : (producer :: points ph bit first final).Nodup := by
  have hc := DelayStructuralStageGeometry.keyOf_deposit_conditions s ph bit first final hk
  rw [points, polyline_cleanCorners]
  cases final with
  | true => obtain ⟨rfl,rfl⟩ := hc.2.2.2 rfl
            exact final_nodup _ ⟨hc.1,hc.2.1⟩
  | false => cases first with
    | false => exact continuing_plain_nodup _ _ ⟨hc.1,hc.2.1⟩
    | true => rw [hc.2.2.1 rfl]; exact continuing_first_nodup bit

theorem points_nodup (s : DState) (ph : Nat) (bit first final : Bool)
    (hk : keyOf s = .deposit ph bit first final) : (points ph bit first final).Nodup :=
  (producer_points_nodup s ph bit first final hk).of_cons

theorem points_head (ph : Nat) (bit first final : Bool) :
    (points ph bit first final).head? = some (31,2,0) := by
  rw [points, polyline_cleanCorners]
  simp [corners, polyline, List.cons_append]

theorem producer_adjacent : Adjacent producer (31,2,0) := by
  norm_num [producer, Adjacent]

theorem continuing_last (ph : Nat) (bit first : Bool) :
    (points ph bit first false).getLast? = some (32,8,5) := by
  rw [points, polyline_cleanCorners, polyline_last _ (corners_aligned _ _ _ _ (by simp))]
  simp only [corners, Bool.false_eq_true, ↓reduceIte, List.getLast?_append, List.getLast?_cons_cons]
  rfl

theorem final_last (ph : Nat) :
    (points ph true false true).getLast? = some (45,depositOffset ph+4,0) := by
  rw [points, polyline_cleanCorners, polyline_last _ (corners_aligned _ _ _ _ (by simp))]
  simp [corners, repairedExcursionCorners, excursionCorners, translate] <;> omega

/-- The actual producer participates in the same unit walk. -/
theorem producer_points_chain (ph : Nat) (bit first final : Bool)
    (hf : final = true → bit = true ∧ first = false) :
    List.IsChain Adjacent (producer :: points ph bit first final) := by
  have hh := points_head ph bit first final
  have hc := points_chain ph bit first final hf
  cases he : points ph bit first final with
  | nil => simp [he] at hh
  | cons a rest =>
    have ha : a = (31,2,0) := by simpa [he] using hh
    apply List.isChain_cons_cons.mpr
    exact ⟨by simpa [ha] using producer_adjacent, by simpa [he] using hc⟩

theorem pointPosition_injective :
    Function.Injective DelayStructuralStageGeometry.pointPosition := by
  intro a b h
  have hx := congrFun h 0
  have hy := congrFun h 1
  have hz := congrFun h 2
  rcases a with ⟨ax,ay,az⟩
  rcases b with ⟨bx,byy,bz⟩
  simp [DelayStructuralStageGeometry.pointPosition,Tile.Checker.TreeStock.pos] at hx hy hz
  exact Prod.ext hx (Prod.ext hy hz)

/-- A simple unit walk never uses its incoming face as its outgoing face. -/
theorem three_faces_distinct (a b c : Pt) (hab : Adjacent a b)
    (hbc : Adjacent b c) (hne : a ≠ c) : toward b a ≠ toward b c := by
  have hba : Adjacent b a := by
    simp only [Adjacent,Prod.ext_iff] at hab ⊢
    omega
  intro he
  apply hne
  apply pointPosition_injective
  calc
    DelayStructuralStageGeometry.pointPosition a =
        Tile.ATAM.nbr (DelayStructuralStageGeometry.pointPosition b) (toward b a) :=
      (adjacent_geometry b a hba).1.symm
    _ = Tile.ATAM.nbr (DelayStructuralStageGeometry.pointPosition b) (toward b c) := by rw [he]
    _ = DelayStructuralStageGeometry.pointPosition c := (adjacent_geometry b c hbc).1

/-- Indexed serial-face distinction, usable on the producer-extended walk.
The last tile's external boundary face is handled by the suffix equations. -/
theorem indexed_faces_distinct (xs : List Pt) (hn : xs.Nodup)
    (hc : List.IsChain Adjacent xs) (i : Nat) (hi : i+2 < xs.length) :
    toward (xs[i+1]'(by omega)) (xs[i]'(by omega)) ≠
      toward (xs[i+1]'(by omega)) (xs[i+2]'hi) := by
  apply three_faces_distinct
  · exact List.isChain_iff_getElem.mp hc i (by omega)
  · exact List.isChain_iff_getElem.mp hc (i+1) (by omega)
  · intro he
    have hh := hn.getElem_inj_iff.mp he
    omega

/-- The last continuing input is from the preceding northbound tail cell. -/
theorem continuing_suffix (ph : Nat) (bit first : Bool) :
    ∃ pre, points ph bit first false = pre ++ [(32,7,5),(32,8,5)] := by
  rw [points,polyline_cleanCorners]
  cases bit <;> cases first <;>
    dsimp [corners,repairedExcursionCorners,excursionCorners,translate]
  all_goals
    simp only [List.map_cons,List.map_nil,List.take_succ_cons,List.take_zero,
      List.drop_succ_cons,List.drop_zero,List.cons_append,List.nil_append]
    simp only [translate,polyline,List.cons_append,List.drop_succ_cons,List.drop_zero,List.append_nil]
    norm_num [axisSegment]
    simp only [show List.range 6 = List.range 4 ++ [4,5] from by decide,
      List.map_append,List.map_cons,List.map_nil,List.append_assoc]
    norm_num
    simp only [← List.cons_append,← List.append_assoc]
    exact ⟨_,rfl⟩

/-- The final gate is reached from directly below, before its upward exit. -/
theorem final_suffix (ph : Nat) :
    ∃ pre, points ph true false true =
      pre ++ [(45,depositOffset ph+4,-1),(45,depositOffset ph+4,0)] := by
  rw [points,polyline_cleanCorners]
  have hy : depositOffset ph + 1 + 3 = depositOffset ph + 4 := by omega
  dsimp [corners,repairedExcursionCorners,excursionCorners,translate]
  simp only [List.map_cons,List.map_nil,List.take_succ_cons,List.take_zero,
    List.drop_succ_cons,List.drop_zero,List.cons_append,List.nil_append]
  simp only [translate,polyline,List.cons_append,List.drop_succ_cons,List.drop_zero,List.append_nil]
  norm_num [axisSegment]
  simp only [show List.range 6 = List.range 5 ++ [5] from List.range_succ,
    List.map_append,List.map_cons,List.map_nil,List.append_assoc]
  norm_num
  simp only [← List.cons_append,← List.append_assoc]
  simp only [hy]
  exact ⟨_,rfl⟩

theorem continuing_boundary_faces_distinct :
    toward (32,8,5) (32,7,5) ≠ Tile.Checker.TreeStock.xm := by
  decide

theorem final_boundary_faces_distinct (ph : Nat) :
    toward (45,depositOffset ph+4,0) (45,depositOffset ph+4,-1) ≠
      Tile.Checker.TreeStock.zp := by
  have hm : depositOffset ph+4 ≠ depositOffset ph+4-1 := by omega
  simp [toward,hm,Tile.Checker.TreeStock.zm,Tile.Checker.TreeStock.zp]

#check @points_chain
#check @points_nodup
#check @continuing_last
#check @final_last
#print axioms DepositState
#print axioms depositStateFintype
#print axioms first_phase_zero
#print axioms translate
#print axioms repairedExcursionCorners
#print axioms corners
#print axioms points
#print axioms producer
#print axioms producer_ne_first
#print axioms corners_aligned
#print axioms points_chain
#print axioms final_nodup
#print axioms continuing_plain_nodup
#print axioms continuing_first_nodup
#print axioms producer_points_nodup
#print axioms points_nodup
#print axioms points_head
#print axioms producer_adjacent
#print axioms continuing_last
#print axioms final_last
#print axioms producer_points_chain
#print axioms pointPosition_injective
#print axioms three_faces_distinct
#print axioms indexed_faces_distinct
#print axioms continuing_suffix
#print axioms final_suffix
#print axioms continuing_boundary_faces_distinct
#print axioms final_boundary_faces_distinct
end Tile.Section4.U4.DelayDepositRepairGeometry
