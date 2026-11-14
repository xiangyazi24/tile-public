/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarQ6EvenStoreReceivers
import Tile.Section4.Round3.P5TSealGeometry
import Tile.Section4.Round3.Q6StructuralGuideInterior
import Tile.Section4.Round3.P5TRouteProbeGeom
import Tile.Section4.Round3.R5StarOrientationEvenSplice
import Tile.Section4.Round3.R5StarOrientationOrigin
import Tile.Section4.Round3.R5StarOrientationProbe

/-!
# Whole-star receivers for the original even Q6 DETOUR, GUIDE and FORK

The source ordinal ranges over the actual segment of Q6StructuralEvenRoute.
Geometry is proved from the source polylines and source-list boundaries.
NativeFibre reconstructs whole receiving tiles from their actual input ports.
The framed statements then use R5StarQ6EvenStationOwnership.star_owned.

The terminal reset child is an actual R5StarOrientationEvenSplice.Src.
The later retained-seal hand-off is an actual R5StarOrientationOrigin.Src.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader
open Q6StructuralEvenStation
open Q6StructuralEvenRoute
open Q6eTypedEven
open Q6StructuralSpelling (labelSpell)
open Q6StructuralEvenStoreStart (evenEdgeChars evenEdge_spell evenEdge_key)

theorem edge_injective : Function.Injective backwriteEdge := by
  intro n m h
  rw [evenEdge_spell, evenEdge_spell] at h
  have hc := congrArg String.toList h
  rw [String.toList_ofList, String.toList_ofList] at hc
  simp only [evenEdgeChars, List.append_assoc] at hc
  have ht := List.append_cancel_left hc
  exact (OwnedSpellInjFields.nat_sep (by decide) ht).1

theorem in_ne_edge (n : Nat) : backwriteIn ≠ backwriteEdge n := by
  intro h
  rw [backwriteIn_ofList, evenEdge_spell] at h
  have hc := congrArg String.toList h
  rw [String.toList_ofList, String.toList_ofList] at hc
  have hk := congrArg OwnedSpellInj.labelKey hc
  have hin : OwnedSpellInj.labelKey backwriteInC = 10 := by decide
  rw [hin, evenEdge_key] at hk
  omega

theorem resume_ne_edge (n : Nat) : backwriteResume ≠ backwriteEdge n := by
  intro h
  rw [backwriteResume_ofList, evenEdge_spell] at h
  have hc := congrArg String.toList h
  rw [String.toList_ofList, String.toList_ofList] at hc
  have hk := congrArg OwnedSpellInj.labelKey hc
  have hres : OwnedSpellInj.labelKey backwriteResumeC = 12 := by decide
  rw [hres, evenEdge_key] at hk
  omega

theorem evenLabel_ne_edge (l : Label) (hl : EvenL l) (n : Nat) :
    evenSpell l ≠ backwriteEdge n := by
  intro he
  rcases evenSpell_cases l with hspell | ⟨rfl, hspell⟩ | ⟨rfl, hspell⟩
  · rw [hspell, evenEdge_spell] at he
    have hc := congrArg String.toList he
    rw [OwnedSpellInjChars.labelSpell_eq, String.toList_ofList,
      String.toList_ofList] at hc
    have hk := congrArg OwnedSpellInj.labelKey hc
    rw [OwnedSpellInj.labelKey_eq, evenEdge_key] at hk
    cases l <;> simp only [OwnedSpellInj.labelIdx] at hk <;>
      first | omega | exact hl
  · exact in_ne_edge n (hspell.symm.trans he)
  · exact resume_ne_edge n (hspell.symm.trans he)

theorem typed_ne_edge (t : PhysicalTile 3 Label) (ht : AllEven t)
    (e : Direction 3) (n : Nat) :
    spellTile t e ≠ some (backwriteEdge n) := by
  intro hf
  obtain ⟨l, hl, he⟩ := Option.map_eq_some_iff.mp hf
  exact evenLabel_ne_edge l (ht e l hl) n he

/-- A resume label can occur on a detour tile only at its upward exit. -/
theorem resume_face (i : Fin detour.length) (e : Direction 3)
    (hf : detourTile i e = some backwriteResume) : e = zp := by
  unfold detourTile at hf
  split_ifs at hf
  all_goals first
    | assumption
    | exact (backwriteIn_ne_resume (Option.some.inj hf)).elim
    | exact (resume_ne_edge _ (Option.some.inj hf).symm).elim
    | cases hf

theorem resume_zm_none (i : Fin detour.length) :
    detourTile i zm ≠ some backwriteResume := by
  intro hf
  have hd := resume_face i zm hf
  exact (show zm ≠ zp by decide) hd

end Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Detour

namespace Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader
open Q6StructuralEvenStation
open Q6StructuralEvenRoute
open Q6StructuralNativeReturn (Pt toward)
open Q6StructuralGuide (axisSegment polyline guideTile thisPoint)
open Q6StructuralPathGeometry Q6StructuralPolylineAdjacency

def sourceSegments : List (Pt × Pt) :=
  Q6StructuralEvenStation.corners.zip Q6StructuralEvenStation.corners.tail

def segments : List (Pt × Pt) :=
  [(((7,1,1) : Pt),((7,1,0) : Pt))] ++ sourceSegments ++
    [(((8,1,-1) : Pt),((8,1,0) : Pt))]

/-- The 63 actual source runs are joined at their original corners. -/
theorem source_good : GoodSegments sourceSegments := by
  dsimp only [sourceSegments, Q6StructuralEvenStation.corners, List.zip, List.zipWith,
    List.tail, GoodSegments]
  repeat' apply And.intro
  all_goals decide

/-- The same source runs with their actual producer and final receiver. -/
theorem segments_good : GoodSegments segments := by
  dsimp only [segments, sourceSegments, Q6StructuralEvenStation.corners,
    List.zip, List.zipWith, List.tail, List.append, GoodSegments]
  repeat' apply And.intro
  all_goals decide

/-- Separation is checked at the source corner intervals; each interval's
interpolated cells remain symbolic. -/
theorem segments_apart : segments.Pairwise SegmentApart := by
  decide

theorem source_points :
    detour = sourceSegments.flatMap (fun ab => axisSegment ab.1 ab.2) :=
  polyline_drop_one_eq_pairSegments Q6StructuralEvenStation.corners

theorem extended_source :
    (7,1,0) :: (detour ++ [(8,1,0)]) =
      segments.flatMap (fun ab => axisSegment ab.1 ab.2) := by
  simp only [segments, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  rw [← source_points]
  change (7,1,0) :: (detour ++ [(8,1,0)]) =
    [(7,1,0)] ++ detour ++ [(8,1,0)]
  rfl

theorem extended_chain : Chain ((7,1,0) :: (detour ++ [(8,1,0)])) := by
  rw [extended_source]
  exact flatMap_axisSegment_chain _ segments_good

theorem extended_nodup : ((7,1,0) :: (detour ++ [(8,1,0)])).Nodup := by
  rw [extended_source]
  exact pairSegments_nodup _ segments_apart

private theorem last_exists {α : Type} (a : α) (xs : List α) :
    ∃ z, (a :: xs).getLast? = some z := by
  induction xs generalizing a with
  | nil => exact ⟨a, rfl⟩
  | cons b rest ih => exact ih b

private theorem flatMap_last (xs : List (Pt × Pt)) (hg : GoodSegments xs) :
    (xs.flatMap (fun ab => axisSegment ab.1 ab.2)).getLast? =
      xs.getLast?.map Prod.snd := by
  induction xs with
  | nil => rfl
  | cons ab xs ih =>
    cases xs with
    | nil =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact hg.2.2
    | cons cd rest =>
      have ht : GoodSegments (cd :: rest) := hg.2.2
      obtain ⟨z, hz⟩ := last_exists cd rest
      rw [List.flatMap_cons, List.getLast?_append, ih ht, hz]
      simp only [List.getLast?_cons_cons, hz, Option.map_some, Option.some_or]

theorem points_last : detour.getLast? = some ((8,1,-1) : Pt) := by
  rw [source_points, flatMap_last _ source_good]
  have hlast : sourceSegments.getLast? =
      some (((8,1,-10) : Pt),((8,1,-1) : Pt)) := by decide
  rw [hlast]
  rfl

attribute [local irreducible] Q6StructuralEvenStation.detour

private theorem finRange_get {n : Nat} (i : Fin n) :
    (List.finRange n)[i.val]'(by
      simpa only [List.length_finRange] using i.isLt) = i := by
  apply Fin.ext
  simp only [List.getElem_finRange, Fin.val_cast, Fin.val_mk]

def point (i : Fin detour.length) : Pt := detour[i.val]
def position (i : Fin detour.length) : Position 3 :=
  pos (point i).1 (point i).2.1 (point i).2.2
def previous (i : Fin detour.length) : Pt :=
  if i.val = 0 then (7,1,0) else detour[i.val-1]'(by omega)
def incoming (i : Fin detour.length) : Direction 3 := toward (point i) (previous i)
def outgoing (i : Fin detour.length) : Direction 3 :=
  if h : i.val+1 < detour.length then toward (point i) (detour[i.val+1]'h) else zp
def inputLabel (i : Fin detour.length) : String :=
  if i.val=0 then backwriteIn else backwriteEdge (i.val-1)
def outputLabel (i : Fin detour.length) : String :=
  if i.val+1 < detour.length then backwriteEdge i.val else backwriteResume
def move (i : Fin detour.length) : PhysicalMove 3 String := (position i,detourTile i)

private theorem extended_bound (i : Fin detour.length) :
    i.val + 2 < ((7,1,0) :: (detour ++ [(8,1,0)])).length := by
  simpa only [List.length_cons, List.length_append, List.length_nil,
    Nat.add_zero, Nat.add_assoc] using Nat.add_lt_add_right i.isLt 2

private theorem middle_get (i : Fin detour.length) :
    ((7,1,0) :: (detour ++ [(8,1,0)]))[i.val+1]'
      (Nat.lt_trans (Nat.lt_succ_self _) (extended_bound i)) = point i := by
  simp only [List.getElem_cons_succ, List.getElem_append_left i.isLt, point]

private theorem previous_get (i : Fin detour.length) :
    ((7,1,0) :: (detour ++ [(8,1,0)]))[i.val]'
      (Nat.lt_trans (Nat.lt_succ_self _)
        (Nat.lt_trans (Nat.lt_succ_self _) (extended_bound i))) = previous i := by
  by_cases hi : i.val = 0
  · simp only [List.getElem_cons, dif_pos hi, previous, if_pos hi]
  · simp only [List.getElem_cons, dif_neg hi, previous, if_neg hi,
      List.getElem_append_left (show i.val-1 < detour.length by omega)]

private theorem next_get (i : Fin detour.length) (hi : i.val+1 < detour.length) :
    ((7,1,0) :: (detour ++ [(8,1,0)]))[i.val+2]'(extended_bound i) =
      detour[i.val+1]'hi := by
  simp only [List.getElem_cons_succ, List.getElem_append_left hi]

private theorem final_get (i : Fin detour.length) (hi : ¬i.val+1 < detour.length) :
    ((7,1,0) :: (detour ++ [(8,1,0)]))[i.val+2]'(extended_bound i) = (8,1,0) := by
  simp only [List.getElem_cons_succ]
  rw [List.getElem_append_right (by omega)]
  have he : i.val+1-detour.length=0 := by omega
  simp only [he, List.getElem_cons_zero]

theorem last_point (i : Fin detour.length) (hi : ¬i.val+1 < detour.length) :
    point i = (8,1,-1) := by
  have h := points_last
  rw [List.getLast?_eq_getElem?] at h
  have hn : detour.length-1=i.val := by omega
  rw [hn, List.getElem?_eq_getElem i.isLt] at h
  exact Option.some.inj h

theorem detour_last_position :
    (detourPiece.getLast?).map Prod.fst = some (pos 8 1 (-1)) := by
  have hpositions : detourPiece.map Prod.fst =
      detour.map (fun q => pos q.1 q.2.1 q.2.2) := by
    apply List.ext_getElem
    · simp only [detourPiece, List.length_map, List.length_finRange]
    · intro j hj hk
      simp only [detourPiece, List.getElem_map, List.getElem_finRange,
        Fin.val_cast, Fin.val_mk]
  simpa only [List.getLast?_map, points_last, Option.map_some] using
    congrArg (fun xs : List (Position 3) => xs.getLast?) hpositions

theorem final_toward (i : Fin detour.length) (hi : ¬i.val+1 < detour.length) :
    toward (point i) (8,1,0) = zp := by
  rw [last_point i hi]
  rfl

theorem input_ne_output (i : Fin detour.length) : incoming i ≠ outgoing i := by
  have h := P5TSealGeometry.chain_no_backtrack
    ((7,1,0) :: (detour ++ [(8,1,0)])) extended_nodup extended_chain
    i.val (extended_bound i)
  rw [middle_get i, previous_get i] at h
  by_cases hi : i.val+1 < detour.length
  · rw [next_get i hi] at h
    simpa only [incoming, outgoing, dif_pos hi] using h
  · rw [final_get i hi, final_toward i hi] at h
    simpa only [incoming, outgoing, dif_neg hi] using h

def tile2 (d₁ : Direction 3) (g₁ : String)
    (d₂ : Direction 3) (g₂ : String) : PhysicalTile 3 String := fun e =>
  if e = d₁ then some g₁ else if e = d₂ then some g₂ else none

theorem tile_eq (i : Fin detour.length) :
    detourTile i = tile2 (incoming i) (inputLabel i) (outgoing i) (outputLabel i) := by
  funext e
  change
    (if e = incoming i then some (inputLabel i)
     else if h : i.val+1 < detour.length then
       if e = toward (point i) (detour[i.val+1]'h) then
         some (backwriteEdge i.val) else none
     else if e = zp then some backwriteResume else none) =
    (if e = incoming i then some (inputLabel i)
     else if e = outgoing i then some (outputLabel i) else none)
  by_cases hi : i.val+1 < detour.length
  · simp only [outgoing, outputLabel, dif_pos hi, if_pos hi]
  · simp only [outgoing, outputLabel, dif_neg hi, if_neg hi]

theorem input_face (i : Fin detour.length) :
    detourTile i (incoming i) = some (inputLabel i) := by
  rw [tile_eq, tile2, if_pos rfl]

theorem output_face (i : Fin detour.length) :
    detourTile i (outgoing i) = some (outputLabel i) := by
  rw [tile_eq, tile2, if_neg (Ne.symm (input_ne_output i)), if_pos rfl]

theorem support (i : Fin detour.length) (d : Direction 3)
    (hf : detourTile i d ≠ none) : d = incoming i ∨ d = outgoing i := by
  rw [tile_eq] at hf
  unfold tile2 at hf
  split_ifs at hf with hin hout
  · exact Or.inl hin
  · exact Or.inr hout
  · exact (hf rfl).elim

theorem next_geometry (i : Fin detour.length) (hi : i.val+1 < detour.length) :
    nbr (position i) (outgoing i) = position ⟨i.val+1,hi⟩ ∧
      incoming ⟨i.val+1,hi⟩ = (outgoing i).opposite := by
  have h := chain_indexed ((7,1,0) :: (detour ++ [(8,1,0)]))
    extended_chain (i.val+1) (extended_bound i)
  rw [middle_get i, next_get i hi] at h
  have hz : i.val+1 ≠ 0 := by omega
  constructor
  · have hg :
        nbr (position i) (toward (point i) (detour[i.val+1]'hi)) =
          position ⟨i.val+1,hi⟩ := by
      exact h.geometry
    simpa only [outgoing, dif_pos hi] using hg
  · simpa only [incoming, previous, point, outgoing, dif_pos hi, Fin.val_mk,
      if_neg hz, Nat.add_one_sub_one] using h.2.2.2

theorem final_geometry (i : Fin detour.length) (hi : ¬i.val+1 < detour.length) :
    nbr (position i) (outgoing i) = pos 8 1 0 := by
  have h := chain_indexed ((7,1,0) :: (detour ++ [(8,1,0)]))
    extended_chain (i.val+1) (extended_bound i)
  rw [middle_get i, final_get i hi] at h
  have hg :
      nbr (position i) (toward (point i) (8,1,0)) = pos 8 1 0 := by
    exact h.geometry
  rw [final_toward i hi] at hg
  simpa only [outgoing, dif_neg hi] using hg

theorem predecessor_geometry (i : Fin detour.length) :
    nbr (pos (previous i).1 (previous i).2.1 (previous i).2.2)
      (toward (previous i) (point i)) = position i ∧
      incoming i = (toward (previous i) (point i)).opposite := by
  have h := chain_indexed ((7,1,0) :: (detour ++ [(8,1,0)]))
    extended_chain i.val (Nat.lt_trans (Nat.lt_succ_self _) (extended_bound i))
  rw [previous_get i, middle_get i] at h
  exact ⟨h.geometry, h.2.2.2⟩

theorem trigger_not_tail (s : State) (b : Bool) (hs : isTrigger s b = true) :
    hasTail s = false := by
  obtain ⟨p, rfl, hp, rfl⟩ := (trigger_iff s b).mp hs
  simp only [hasTail, hp]
  rfl

theorem segment_length (s : State) (b : Bool) (hs : isTrigger s b = true) :
    (seg s b .detour).length = detour.length := by
  simp only [seg, hs, if_true, detourPiece, List.length_map, List.length_finRange]

theorem trigger_of_ordinal (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .detour).length) : isTrigger s b = true := by
  by_cases hs : isTrigger s b = true
  · exact hs
  · simp only [seg, if_neg hs, List.length_nil] at hi
    omega

theorem cell_detour (s : State) (b : Bool) (hs : isTrigger s b = true)
    (i : Fin detour.length) :
    cell s b (segStart s b .detour + i.val) = move i := by
  have hi : i.val < (seg s b .detour).length := by
    rw [segment_length s b hs]
    exact i.isLt
  rw [cell_seg s b .detour i.val hi]
  simp only [seg, hs, if_true, detourPiece, List.getElem_map,
    finRange_get i, move, position, point]

def guideFirst (s : State) (b : Bool) : PhysicalMove 3 String :=
  (pos 8 1 0, spellTile (Q6StructuralStation.firstGuideTile false s b
    (pos 8 1 0) (guideTile false (step s b).2 0)))

theorem guide_length (s : State) (b : Bool) : (seg s b .guide).length = 63 := by
  simp only [seg, spellMoves, Q6StructuralStation.patchedGuidePiece,
    Q6StructuralGuide.guidePiece, List.length_map, List.length_finRange]

theorem cell_guide_first (s : State) (b : Bool) :
    cell s b (segStart s b .guide) = guideFirst s b := by
  have h := cell_seg s b .guide 0 (by rw [guide_length]; decide)
  have hfirst : (List.finRange 63)[0]'(by
      simpa only [List.length_finRange] using (show 0 < 63 by decide)) = (0 : Fin 63) :=
    finRange_get (0 : Fin 63)
  have hpoint : thisPoint (0 : Fin 63) = ((8,1,0) : Pt) := rfl
  simpa only [Nat.add_zero, seg, spellMoves, Q6StructuralStation.patchedGuidePiece,
    Q6StructuralGuide.guidePiece, List.getElem_map, hfirst, hpoint, guideFirst] using h

theorem guide_start (s : State) (b : Bool) (hs : isTrigger s b = true) :
    segStart s b .guide = segStart s b .detour + detour.length := by
  simp only [segStart, before, List.length_append]
  rw [segment_length s b hs]

theorem cell_after (s : State) (b : Bool) (hs : isTrigger s b = true) :
    cell s b (segStart s b .detour + detour.length) = guideFirst s b := by
  rw [← guide_start s b hs]
  exact cell_guide_first s b

theorem detour_adjacent (s : State) (b : Bool) (hs : isTrigger s b = true)
    (i : Fin detour.length) :
    nbr (cell s b (segStart s b .detour+i.val)).1 (outgoing i) =
      (cell s b (segStart s b .detour+i.val+1)).1 := by
  rw [cell_detour s b hs i]
  by_cases hi : i.val+1 < detour.length
  · rw [Nat.add_assoc, cell_detour s b hs ⟨i.val+1,hi⟩]
    exact (next_geometry i hi).1
  · have hn : i.val+1=detour.length := by omega
    rw [Nat.add_assoc, hn, cell_after s b hs]
    exact final_geometry i hi

theorem detour_outDir (s : State) (b : Bool) (hs : isTrigger s b = true)
    (i : Fin detour.length) :
    outDir s b (segStart s b .detour+i.val) = outgoing i :=
  outDir_eq (detour_adjacent s b hs i)

theorem lo_length (s : State) (b : Bool) : (seg s b .lo).length = 3 := by
  simp only [seg, spellMoves, Q6StructuralStationShift.shiftedLoTail,
    Q6StructuralNativeReturn.evenLoTail, Bool.false_eq_true, if_false,
    List.length_map, List.length_cons, List.length_nil]

theorem detour_start (s : State) (b : Bool) (hs : isTrigger s b = true) :
    segStart s b .detour = segStart s b .lo + 3 := by
  have ht := trigger_not_tail s b hs
  have hm : (seg s b .marker).length=0 := by
    simp only [seg, spellMoves, ht, Bool.false_eq_true, if_false, List.map_nil, List.length_nil]
  simp only [segStart, before, List.length_append, lo_length, hm]

theorem last_lo_position (s : State) (b : Bool) :
    (cell s b (segStart s b .lo+2)).1 = pos 7 1 0 := by
  rw [cell_seg s b .lo 2 (by rw [lo_length]; decide)]
  have hshift (w : Bool) :
      Q6StructuralStationShift.northShift (Q6StructuralStore.sourceStoreY w)
        (pos 7 1 0) = pos 7 1 0 := by cases w <;> rfl
  simpa only [seg, spellMoves, Q6StructuralStationShift.shiftedLoTail,
    Bool.false_eq_true, if_false, Q6StructuralNativeReturn.evenLoTail,
    List.getElem_map, List.getElem_cons_succ, List.getElem_cons_zero, hshift]

theorem before_position (s : State) (b : Bool) (hs : isTrigger s b = true) :
    0 < segStart s b .detour ∧
    (cell s b (segStart s b .detour-1)).1 = pos 7 1 0 := by
  rw [detour_start s b hs]
  constructor
  · omega
  · rw [show segStart s b .lo+3-1=segStart s b .lo+2 by omega]
    exact last_lo_position s b

theorem detour_inDir (s : State) (b : Bool) (hs : isTrigger s b = true)
    (i : Fin detour.length) :
    inDir s b (segStart s b .detour+i.val) = incoming i := by
  have hstart := (before_position s b hs).1
  by_cases hi : i.val=0
  · have hpre := (before_position s b hs).2
    have hp := predecessor_geometry i
    have hprev : previous i = ((7,1,0) : Pt) := if_pos hi
    have hpoint : (cell s b (segStart s b .detour)).1=position i := by
      simpa only [hi, Nat.add_zero, move] using congrArg Prod.fst (cell_detour s b hs i)
    have hstep : nbr (cell s b (segStart s b .detour-1)).1
        (toward (previous i) (point i)) =
        (cell s b (segStart s b .detour-1+1)).1 := by
      rw [show segStart s b .detour-1+1=segStart s b .detour by omega,
        hpre, hpoint]
      simpa only [hprev] using hp.1
    have hd := outDir_eq hstep
    rw [hi, Nat.add_zero, show segStart s b .detour =
      (segStart s b .detour-1)+1 by omega, inDir, hd]
    exact hp.2.symm
  · let j : Fin detour.length := ⟨i.val-1, by omega⟩
    have hj : j.val+1 < detour.length := by dsimp [j]; omega
    have he : j.val+1=i.val := by dsimp [j]; omega
    have hdir := (next_geometry j hj).2
    have hji : (⟨j.val+1,hj⟩ : Fin detour.length)=i := Fin.ext he
    rw [hji] at hdir
    rw [show segStart s b .detour+i.val =
      (segStart s b .detour+j.val)+1 by omega, inDir, detour_outDir s b hs j]
    exact hdir.symm

end Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Detour

namespace Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader
open Q6StructuralEvenStation
open Q6StructuralEvenRoute
open Q6eTypedEven
open NativeGeometry.Detour

attribute [local irreducible] Q6StructuralEvenStation.detour

theorem station_edge_source (s : State) (b : Bool) (m : PhysicalMove 3 String)
    (hm : m ∈ stationPiece s b) (e : Direction 3) (n : Nat)
    (hf : m.2 e = some (backwriteEdge n)) :
    ∃ j : Fin detour.length, m.2 = detourTile j := by
  simp only [stationPiece, List.mem_append, or_assoc] at hm
  rcases hm with hn | hd | hg
  · obtain ⟨⟨q,t⟩,ht,he⟩ := List.mem_map.mp hn
    cases he
    have htyped : AllEven t := by
      rcases List.mem_append.mp ht with ht | ht
      · exact native_even s b q t ht
      · exact marker_even _ _ (mem_ite_nil ht)
    exact (typed_ne_edge t htyped e n hf).elim
  · obtain ⟨j,hj,he⟩ := List.mem_map.mp (mem_ite_nil hd)
    cases he
    exact ⟨j,rfl⟩
  · obtain ⟨⟨q,t⟩,ht,he⟩ := List.mem_map.mp hg
    cases he
    have htyped : AllEven t := by
      rcases List.mem_append.mp ht with hg | hf
      · obtain ⟨⟨q0,t0⟩,hguide,he⟩ := List.mem_map.mp hg
        cases he
        exact firstGuide_even s b _ (guide_even _ _ hguide)
      · have he := congrArg Prod.snd (List.mem_singleton.mp hf)
        dsimp only at he
        rw [he]
        exact fork_even s b
    exact (typed_ne_edge t htyped e n hf).elim

theorem family_edge_source (t : PhysicalTile 3 String)
    (ht : t ∈ Q6StructuralEvenStation.family.stock) (e : Direction 3) (n : Nat)
    (hf : t e = some (backwriteEdge n)) :
    ∃ j : Fin detour.length, t = detourTile j := by
  obtain ⟨s,b,k,hk,rfl⟩ := (mem_family_iff t).mp ht
  exact station_edge_source s b _ (List.getElem_mem hk) e n hf

theorem edge_receiver_index (i j : Fin detour.length)
    (hi : i.val+1 < detour.length)
    (hf : detourTile j (outgoing i).opposite = some (backwriteEdge i.val)) :
    j.val = i.val+1 := by
  rw [tile_eq] at hf
  unfold tile2 at hf
  split_ifs at hf with hin hout
  · have hl := Option.some.inj hf
    unfold inputLabel at hl
    split_ifs at hl with hz
    · exact (in_ne_edge i.val hl).elim
    · have he := edge_injective hl
      omega
  · have hl := Option.some.inj hf
    unfold outputLabel at hl
    split_ifs at hl with hj
    · have hv := edge_injective hl
      have he : j=i := Fin.ext hv
      subst j
      exact (Direction.opposite_ne_self _ hout).elim
    · exact (resume_ne_edge i.val hl).elim

theorem family_edge_unique (i : Fin detour.length) (hi : i.val+1 < detour.length)
    (t : PhysicalTile 3 String) (ht : t ∈ Q6StructuralEvenStation.family.stock)
    (hf : t (outgoing i).opposite = some (backwriteEdge i.val)) :
    t = detourTile ⟨i.val+1,hi⟩ := by
  obtain ⟨j,rfl⟩ := family_edge_source t ht _ _ hf
  have he : j = ⟨i.val+1,hi⟩ := Fin.ext (edge_receiver_index i j hi hf)
  rw [he]

end Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Detour

namespace Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Guide

attribute [local irreducible] Q6StructuralEvenStation.detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader
open Q6StructuralGuide Q6StructuralStation
open Q6StructuralNativeReturn (toward)
open Q6StructuralEvenStation (spellTile evenSpell)
open Q6StructuralEvenRoute

def position (i : Fin 63) : Position 3 :=
  pos (thisPoint i).1 (thisPoint i).2.1 (thisPoint i).2.2

def output (i : Fin 63) : Direction 3 := toward (thisPoint i) (nextPoint i)

def input (s : State) (b : Bool) (i : Fin 63) : Direction 3 :=
  if i.val = 0 ∧ (hasTail s || isTrigger s b) = true then zm
  else toward (thisPoint i) (prevPoint i)

def inputPort (s : State) (b : Bool) (i : Fin 63) : Label :=
  if i.val = 0 ∧ hasTail s = false ∧ isTrigger s b = true then .backwriteResume
  else .guide false (step s b).2 (incoming i)

def query (s : State) (b : Bool) (i : Fin 63) : Label :=
  .guide false (step s b).2 (outgoing i)

def tile (s : State) (b : Bool) (i : Fin 63) : PhysicalTile 3 Label :=
  firstGuideTile false s b (position i) (guideTile false (step s b).2 i)

def move (s : State) (b : Bool) (i : Fin 63) : PhysicalMove 3 String :=
  (position i, spellTile (tile s b i))

def nextTile (s : State) (b : Bool) (i : Fin 63) : PhysicalTile 3 Label :=
  if h : i.val + 1 < 63 then tile s b ⟨i.val + 1, h⟩ else forkTile false s b

def nextPosition (i : Fin 63) : Position 3 :=
  if h : i.val + 1 < 63 then position ⟨i.val + 1, h⟩ else pos 31 1 0

theorem position_zero : position 0 = pos 8 1 0 := rfl

theorem position_injective : Function.Injective position := by
  exact Q6StructuralOddContinuation.guide_position_injective .head false

theorem nonzero_position (i : Fin 63) (hi : i ≠ 0) :
    position i ≠ pos 8 1 0 := by
  intro h
  exact hi (position_injective (h.trans position_zero.symm))

theorem raw_input_ne_output (i : Fin 63) :
    toward (thisPoint i) (prevPoint i) ≠ output i := by
  exact P5TRouteProbeGeom.guide_in_ne_out i

theorem output_zero : output 0 = xp := rfl
theorem raw_input_zero : toward (thisPoint 0) (prevPoint 0) = xm := rfl
theorem output_last : output 62 = xp := rfl
theorem position_last : position 62 = pos 30 1 0 := rfl

theorem nonzero_tile (s : State) (b : Bool) (i : Fin 63) (hi : i ≠ 0) :
    tile s b i = guideTile false (step s b).2 i := by
  funext d
  simp [tile, firstGuideTile, nonzero_position i hi]

theorem tile_pair (s : State) (b : Bool) (i : Fin 63) :
    tile s b i =
      Q6StructuralStore.tile2 (input s b i) (inputPort s b i)
        (output i) (query s b i) := by
  by_cases hi : i = 0
  · subst i
    funext d
    cases ht : hasTail s <;> cases hr : isTrigger s b <;>
      by_cases hx : d = xm <;> by_cases hz : d = zm <;> by_cases hp : d = xp <;>
      simp_all [tile, firstGuideTile, position_zero, guideTile, raw_input_zero,
        output, show toward (thisPoint 0) (nextPoint 0) = xp from rfl,
        input, inputPort, query, incoming, outgoing,
        ht, hr, Q6StructuralStore.tile2, xp, xm, zm]
  · have hval : i.val ≠ 0 := fun h => hi (Fin.ext h)
    have hin : input s b i = toward (thisPoint i) (prevPoint i) := by
      unfold input
      exact if_neg (fun h => hval h.1)
    have hport : inputPort s b i = .guide false (step s b).2 (incoming i) := by
      unfold inputPort
      exact if_neg (fun h => hval h.1)
    rw [nonzero_tile s b i hi, hin, hport] <;> rfl

theorem input_ne_output (s : State) (b : Bool) (i : Fin 63) :
    input s b i ≠ output i := by
  unfold input
  split_ifs with h
  · have hi : i = 0 := Fin.ext h.1
    rw [hi, output_zero]
    decide
  · exact raw_input_ne_output i

theorem input_face (s : State) (b : Bool) (i : Fin 63) :
    tile s b i (input s b i) = some (inputPort s b i) := by
  rw [tile_pair]
  unfold Q6StructuralStore.tile2
  exact if_pos rfl

theorem output_face (s : State) (b : Bool) (i : Fin 63) :
    tile s b i (output i) = some (query s b i) := by
  rw [tile_pair]
  unfold Q6StructuralStore.tile2
  exact (if_neg (input_ne_output s b i).symm).trans (if_pos rfl)

theorem support (s : State) (b : Bool) (i : Fin 63) (d : Direction 3)
    (h : tile s b i d ≠ none) : d = input s b i ∨ d = output i := by
  rw [tile_pair] at h
  unfold Q6StructuralStore.tile2 at h
  split_ifs at h with hin hout
  · exact Or.inl hin
  · exact Or.inr hout
  · exact (h rfl).elim

theorem successor_input_direction (s : State) (b : Bool)
    (i : Fin 63) (hi : i.val + 1 < 63) :
    input s b ⟨i.val + 1, hi⟩ = (output i).opposite := by
  simp only [input, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
    false_and, if_false]
  exact P5TRouteProbeGeom.guide_in_succ i hi

theorem successor_face (s : State) (b : Bool) (i : Fin 63) :
    nextTile s b i (output i).opposite = some (query s b i) := by
  by_cases hi : i.val + 1 < 63
  · rw [nextTile, dif_pos hi, ← successor_input_direction s b i hi, input_face]
    have hz : i.val + 1 ≠ 0 := by omega
    simp only [inputPort, hz, false_and, if_false, query]
    exact congrArg some (guide_port_match false (step s b).2 i hi).symm
  · have he : i = 62 := Fin.ext (by have := i.isLt; omega)
    subst i
    rw [nextTile, dif_neg hi, output_last]
    exact Q6StructuralStation.fork_guide_bond false s b

theorem adjacent (i : Fin 63) :
    nbr (position i) (output i) = nextPosition i := by
  by_cases hi : i.val + 1 < 63
  · rw [nextPosition, dif_pos hi]
    exact P5TRouteProbeGeom.guide_adj i hi
  · have he : i = 62 := Fin.ext (by have := i.isLt; omega)
    subst i
    rw [nextPosition, dif_neg hi, position_last, output_last]
    exact P5TRoutePt.nbr_xp 30 1 0

theorem length (s : State) (b : Bool) : (seg s b .guide).length = 63 := by
  simp only [seg, spellMoves_length, patchedGuidePiece, guidePiece, List.length_map,
    List.length_finRange]

theorem cell_role (s : State) (b : Bool) (i : Fin 63) :
    cell s b (segStart s b .guide + i.val) = move s b i := by
  have hbound : i.val < (List.finRange 63).length := by
    simpa only [List.length_finRange] using i.isLt
  have hindex : (List.finRange 63)[i.val]'hbound = i := by
    apply Fin.ext
    simp only [List.getElem_finRange, Fin.val_cast, Fin.val_mk]
  rw [cell_seg s b .guide i.val (by rw [length]; exact i.isLt)]
  simp only [seg, spellMoves, patchedGuidePiece, guidePiece, List.getElem_map]
  change move s b ((List.finRange 63)[i.val]'hbound) = move s b i
  exact congrArg (move s b) hindex

theorem fork_start (s : State) (b : Bool) :
    segStart s b .fork = segStart s b .guide + 63 := by
  unfold segStart
  have he : before s b .fork = before s b .guide ++ seg s b .guide := by
    simp only [before, List.append_assoc]
  rw [he, List.length_append, length]

theorem cell_fork (s : State) (b : Bool) :
    cell s b (segStart s b .guide + 63) =
      (pos 31 1 0, spellTile (forkTile false s b)) := by
  have hbound : 0 < (seg s b .fork).length := by
    change 0 < 1
    exact Nat.zero_lt_succ 0
  have h := cell_seg s b .fork 0 hbound
  change cell s b (segStart s b .fork + 0) =
    (pos 31 1 0, spellTile (forkTile false s b)) at h
  simpa only [Nat.add_zero, fork_start] using h

theorem cell_next (s : State) (b : Bool) (i : Fin 63) :
    cell s b (segStart s b .guide + i.val + 1) =
      (nextPosition i, spellTile (nextTile s b i)) := by
  by_cases hi : i.val + 1 < 63
  · rw [Nat.add_assoc, cell_role s b ⟨i.val + 1, hi⟩]
    simp only [nextPosition, nextTile, dif_pos hi, move]
  · have hn : i.val + 1 = 63 := by have := i.isLt; omega
    rw [Nat.add_assoc, hn, cell_fork]
    simp only [nextPosition, nextTile, dif_neg hi]

theorem role_outDir (s : State) (b : Bool) (i : Fin 63) :
    outDir s b (segStart s b .guide + i.val) = output i := by
  apply outDir_eq
  rw [cell_role, cell_next]
  exact adjacent i

theorem role_Adjacent (s : State) (b : Bool) (i : Fin 63) :
    Q6StructuralEvenRoute.Adjacent s b (segStart s b .guide + i.val) := by
  unfold Q6StructuralEvenRoute.Adjacent
  rw [role_outDir, cell_role, cell_next]
  exact adjacent i

theorem role_inDir_succ (s : State) (b : Bool) (i : Fin 63)
    (hi : i.val + 1 < 63) :
    inDir s b (segStart s b .guide + i.val + 1) =
      input s b ⟨i.val + 1, hi⟩ := by
  change (outDir s b (segStart s b .guide + i.val)).opposite = _
  rw [role_outDir, successor_input_direction]

theorem role_mem (s : State) (b : Bool) (i : Fin 63) :
    spellTile (tile s b i) ∈ Q6StructuralEvenStation.family.stock := by
  have hi : i.val < (seg s b .guide).length := by rw [length]; exact i.isLt
  have hm := cell_mem s b _ (segStart_le s b .guide i.val hi)
  rw [cell_role] at hm
  exact hm

theorem spelled_output (s : State) (b : Bool) (i : Fin 63) :
    spellTile (tile s b i) (output i) = some (evenSpell (query s b i)) :=
  (spell_face_iff _ _ _).mpr (output_face s b i)

theorem next_bound (s : State) (b : Bool) (i : Fin 63) :
    segStart s b .guide + i.val + 1 < (route s b).length := by
  have hbound : 0 < (seg s b .fork).length := by
    change 0 < 1
    exact Nat.zero_lt_succ 0
  have h := segStart_le s b .fork 0 hbound
  rw [Nat.add_zero, fork_start] at h
  have := i.isLt
  omega


end Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Guide

namespace Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Guide

attribute [local irreducible] Q6StructuralEvenStation.detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader
open Q6StructuralNativeReturn Q6StructuralStationShift Q6StructuralTail
open Q6StructuralEvenRoute
open P5TRoutePt (nbr_xp nbr_zp)

private theorem last_finRange (n : Nat) (hn : 0 < n) :
    (List.finRange n).getLast? = some ⟨n - 1, by omega⟩ := by
  rw [List.getLast?_eq_getElem?]
  simp only [List.length_finRange]
  rw [List.getElem?_eq_getElem
    (by simpa only [List.length_finRange] using (show n - 1 < n by omega))]
  apply congrArg some
  apply Fin.ext
  simp only [List.getElem_finRange, Fin.val_cast, Fin.val_mk]

private def predecessorPosition (s : State) (b : Bool) : Position 3 :=
  if hasTail s || isTrigger s b then pos 8 1 (-1) else pos 7 1 0

private theorem marker_last_position (s : State) (b : Bool)
    (ht : hasTail s = true) :
    ((seg s b .marker).map Prod.fst).getLast? = some (pos 8 1 (-1)) := by
  have he : (List.finRange 90).getLast? = some (89 : Fin 90) := by
    simpa using last_finRange 90 (by decide)
  simp only [seg, ht, if_true, spellMoves, markerPiece, List.map_map,
    Function.comp_def, List.getLast?_map, he, Option.map_some]
  rfl

private theorem lo_last_position (s : State) (b : Bool) :
    ((seg s b .lo).map Prod.fst).getLast? = some (pos 7 1 0) := by
  simp only [seg, spellMoves, shiftedLoTail, Bool.false_eq_true, if_false,
    evenLoTail, List.map_cons, List.map_nil]
  change some (northShift (Q6StructuralStore.sourceStoreY (step s b).1)
    (pos 7 1 0)) = some (pos 7 1 0)
  congr 1
  cases hw : (step s b).1 <;>
    simp [R5StarQ6EvenStoreReceivers.NativeGeometry.northShift_pos,
      Q6StructuralStore.sourceStoreY, hw]

private theorem before_last_position (s : State) (b : Bool) :
    ((before s b .guide).map Prod.fst).getLast? =
      some (predecessorPosition s b) := by
  cases hd : isTrigger s b with
  | true =>
    have he : before s b .guide = before s b .detour ++ seg s b .detour := by
      simp only [before, List.append_assoc]
    have hlast : ((seg s b .detour).map Prod.fst).getLast? =
        some (pos 8 1 (-1)) := by
      simpa only [seg, hd, if_true, List.getLast?_map] using
        NativeGeometry.Detour.detour_last_position
    rw [he, List.map_append, List.getLast?_append, hlast]
    simp [predecessorPosition, hd]
  | false =>
    have hempty : seg s b .detour = [] := by
      simp only [seg, hd, Bool.false_eq_true, if_false]
    cases ht : hasTail s with
    | true =>
      have he : before s b .guide = before s b .marker ++ seg s b .marker := by
        simp only [before, hempty, List.append_nil, List.append_assoc]
      rw [he, List.map_append, List.getLast?_append, marker_last_position s b ht]
      simp [predecessorPosition, hd, ht]
    | false =>
      have hmarker : seg s b .marker = [] := by
        simp only [seg, ht, Bool.false_eq_true, if_false, spellMoves, List.map_nil]
      have he : before s b .guide = before s b .lo ++ seg s b .lo := by
        simp only [before, hempty, hmarker, List.append_nil, List.append_assoc]
      rw [he, List.map_append, List.getLast?_append, lo_last_position s b]
      simp [predecessorPosition, hd, ht]

attribute [local irreducible]
  Q6StructuralEvenRoute.cell Q6StructuralEvenRoute.segStart
  Q6StructuralEvenRoute.outDir
  R5StarQ6EvenTailReceivers.NativeGeometry.Guide.position

private theorem move_position (s : State) (b : Bool) (i : Fin 63) :
    (move s b i).1 = position i := rfl

private theorem route_input_successor (s : State) (b : Bool) (k : Nat) :
    inDir s b (k + 1) = (outDir s b k).opposite := rfl

attribute [local irreducible] Q6StructuralEvenRoute.inDir
  R5StarQ6EvenTailReceivers.NativeGeometry.Guide.move

private theorem cell_position_role (s : State) (b : Bool) (i : Fin 63) :
    (cell s b (segStart s b .guide + i.val)).1 = position i :=
  (congrArg (fun x : PhysicalMove 3 String => x.1) (cell_role s b i)).trans
    (move_position s b i)

private theorem first_cell_position (s : State) (b : Bool) :
    (cell s b (segStart s b .guide)).1 = pos 8 1 0 := by
  have h := cell_position_role s b (0 : Fin 63)
  simp only [Fin.val_zero, Nat.add_zero] at h
  exact h.trans position_zero

/-- The first GUIDE input is determined by the actual preceding source:
the last marker or DETOUR cell below it, or ordinary LO to its west. -/
theorem first_inDir (s : State) (b : Bool) :
    inDir s b (segStart s b .guide) = input s b 0 := by
  have hlast := before_last_position s b
  rw [List.getLast?_map] at hlast
  obtain ⟨m, hm, hp⟩ := Option.map_eq_some_iff.mp hlast
  obtain ⟨pre, hpre⟩ := List.getLast?_eq_some_iff.mp hm
  have hstart : segStart s b .guide = pre.length + 1 := by
    simp only [segStart, hpre, List.length_append, List.length_singleton]
  have hcell : cell s b pre.length = m := by
    unfold cell
    rw [route_split s b .guide, hpre]
    simp only [List.append_assoc]
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_refl pre.length), Nat.sub_self] <;> rfl
  have hprev : (cell s b pre.length).1 = predecessorPosition s b :=
    (congrArg (fun x : PhysicalMove 3 String => x.1) hcell).trans hp
  have hnext : (cell s b (pre.length + 1)).1 = pos 8 1 0 :=
    (congrArg (fun k : Nat => (cell s b k).1) hstart.symm).trans
      (first_cell_position s b)
  let d : Direction 3 := if hasTail s || isTrigger s b then zp else xp
  have hstep : nbr (predecessorPosition s b) d = pos 8 1 0 := by
    cases h : hasTail s || isTrigger s b with
    | false =>
      simp only [predecessorPosition, d, h, Bool.false_eq_true, if_false]
      rw [nbr_xp]
      norm_num
    | true =>
      simp only [predecessorPosition, d, h, if_true]
      rw [nbr_zp]
      norm_num
  have hadj : nbr (cell s b pre.length).1 d =
      (cell s b (pre.length + 1)).1 :=
    (congrArg (fun q : Position 3 => nbr q d) hprev).trans
      (hstep.trans hnext.symm)
  have hinput : input s b (0 : Fin 63) = d.opposite := by
    change (if (0 : Nat) = 0 ∧ (hasTail s || isTrigger s b) = true then zm
        else toward (Q6StructuralGuide.thisPoint (0 : Fin 63))
          (Q6StructuralGuide.prevPoint (0 : Fin 63))) =
      (if hasTail s || isTrigger s b then zp else xp).opposite
    cases h : hasTail s || isTrigger s b <;>
      simp only [h, raw_input_zero, Bool.false_eq_true, and_false, and_true,
        if_true, if_false] <;> rfl
  calc
    inDir s b (segStart s b .guide) = inDir s b (pre.length + 1) :=
      congrArg (inDir s b) hstart
    _ = (outDir s b pre.length).opposite := route_input_successor s b pre.length
    _ = d.opposite := congrArg (fun e : Direction 3 => e.opposite) (outDir_eq hadj)
    _ = input s b 0 := hinput.symm

theorem role_inDir (s : State) (b : Bool) (i : Fin 63) :
    inDir s b (segStart s b .guide + i.val) = input s b i := by
  by_cases hz : i.val = 0
  · have hi : i = 0 := Fin.ext hz
    have hk : segStart s b .guide + i.val = segStart s b .guide := by
      simp only [hz, Nat.add_zero]
    exact (congrArg (inDir s b) hk).trans
      ((first_inDir s b).trans (congrArg (input s b) hi.symm))
  · let j : Fin 63 := ⟨i.val - 1, by have := i.isLt; omega⟩
    have hj : j.val + 1 < 63 := by dsimp only [j]; have := i.isLt; omega
    have he : (⟨j.val + 1, hj⟩ : Fin 63) = i := Fin.ext (by dsimp only [j]; omega)
    have hk : segStart s b .guide + j.val + 1 =
        segStart s b .guide + i.val := by dsimp only [j]; omega
    have h := role_inDir_succ s b j hj
    rwa [he, hk] at h

theorem fork_inDir (s : State) (b : Bool) :
    inDir s b (segStart s b .fork) = xm := by
  have hk : segStart s b .fork = segStart s b .guide + 62 + 1 := by
    rw [fork_start] <;> omega
  have hout := role_outDir s b (62 : Fin 63)
  have hval : (62 : Fin 63).val = 62 := rfl
  simp only [hval] at hout
  calc
    inDir s b (segStart s b .fork) = inDir s b (segStart s b .guide + 62 + 1) :=
      congrArg (inDir s b) hk
    _ = (outDir s b (segStart s b .guide + 62)).opposite :=
      route_input_successor s b (segStart s b .guide + 62)
    _ = (output (62 : Fin 63)).opposite :=
      congrArg (fun e : Direction 3 => e.opposite) hout
    _ = xp.opposite := congrArg (fun e : Direction 3 => e.opposite) output_last
    _ = xm := rfl


end Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Guide

namespace Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Guide

attribute [local irreducible] Q6StructuralEvenStation.detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader Q6StructuralStore
open Q6StructuralNativeReturn Q6StructuralStationShift Q6StructuralStation
open Q6StructuralGuide
open Q6StructuralEvenStation (reader native spellTile evenSpell family)
open Q6StructuralEvenRoute
open R5StarQ6EvenTailReceivers.NativeGeometry.Guide

/-- Only guide interior/fork ports and the private resumed input. -/
def key : Label → Option Unit
  | .guide false _ (.edge _) => some ()
  | .guide false _ .fork => some ()
  | .backwriteResume => some ()
  | _ => none

def NoKey (t : PhysicalTile 3 Label) : Prop := ∀ d, (t d).bind key = none

theorem query_key (s : State) (b : Bool) (i : Fin 63) :
    key (query s b i) = some () := by
  unfold query outgoing
  split_ifs <;> rfl

theorem noKey_contra (t : PhysicalTile 3 Label) (h : NoKey t)
    (d : Direction 3) (l : Label) (hl : key l = some ()) (hf : t d = some l) : False := by
  have hh := h d
  rw [hf, Option.bind_some, hl] at hh
  cases hh

private theorem wrap_noKey (s : State) (t : PhysicalTile 3 Label)
    (h : NoKey t) : NoKey (wrapNative s t) := by
  intro d
  unfold wrapNative
  split_ifs
  · change ((t d).map Label.downDown).bind key = none
    cases ht : t d <;> rfl
  · exact h d

private theorem rawReader_noKey (s : State) (b : Bool) (r : Role) :
    NoKey (rawTile false s b r) := by
  intro d
  cases r <;> dsimp only [rawTile] <;> split_ifs <;> rfl

private theorem map_downDown_noKey (o : Option Label) :
    (o.map Label.downDown).bind key = none := by
  cases o <;> rfl

private theorem reader_noKey (s : State) (b : Bool) (r : Role) :
    NoKey (reader s b r) := by
  intro d
  unfold Q6StructuralEvenStation.reader
  split_ifs
  · exact rawReader_noKey s b r d
  · unfold readerTile
    split_ifs <;> first
      | exact rawReader_noKey s b r d
      | exact map_downDown_noKey (rawTile false s b r d)
      | rfl

private theorem store_noKey (s : State) (b : Bool)
    (r : R5StarQ6EvenStoreReceivers.NativeGeometry.StoreRole) :
    NoKey (R5StarQ6EvenStoreReceivers.NativeGeometry.tile s b r) := by
  intro d
  cases r <;>
    simp only [R5StarQ6EvenStoreReceivers.NativeGeometry.tile,
      R5StarQ6EvenStoreReceivers.NativeGeometry.inputPort,
      R5StarQ6EvenStoreReceivers.NativeGeometry.query,
      R5StarQ6EvenStoreReceivers.NativeGeometry.wrapped, tile2]
  all_goals split_ifs <;> rfl

private theorem double_noKey (s : State) (b : Bool) (i : Fin 28) :
    NoKey (Q6StructuralEvenStation.doubleTile s b i) := by
  intro d
  unfold Q6StructuralEvenStation.doubleTile
  split_ifs <;> rfl

private theorem return_path_noKey (s : State) (b : Bool)
    (i : Fin (returnPoints false (step s b).1).length) :
    NoKey (shiftedReturnTile false s b i) := by
  intro d
  unfold shiftedReturnTile returnTile
  split_ifs <;> rfl

private theorem nativeReturn_noKey (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoKey t) :
    NoKey (nativeReturnTile false s b q t) := by
  intro d
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_noKey s t h d

private theorem return_source_noKey (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedReturnPiece false s b) :
    NoKey (nativeReturnTile false s b q t) := by
  apply nativeReturn_noKey
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp h
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  · rcases hm with hm | hm
    · cases hm
      exact return_path_noKey s b i
    · cases hm
      intro d
      simp only [returnBridge, tile2]
      split_ifs <;> rfl
  · cases hm
    exact return_path_noKey s b i

private theorem nativeLo_noKey (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoKey t) :
    NoKey (nativeLoTile false s b q t) := by
  intro d
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noKey s t h d

private theorem lo_source_noKey (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedLoTail false s b) :
    NoKey (nativeLoTile false s b q t) := by
  apply nativeLo_noKey
  simp only [shiftedLoTail, Bool.false_eq_true, if_false, evenLoTail,
    List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    intro d <;> simp only [tile2] <;> split_ifs <;> rfl

private theorem native_noKey (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : (q,t) ∈ native s b) :
    NoKey t := by
  simp only [Q6StructuralEvenStation.native, List.mem_append, or_assoc] at h
  rcases h with hr | hs | hd | ht | hl
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    cases he
    exact reader_noKey s b r
  · obtain ⟨r,hr,rfl⟩ :=
      R5StarQ6EvenStoreReceivers.NativeFibre.store_source_cases s b q t hs
    exact store_noKey s b r
  · split_ifs at hd
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp hd
      cases he
      exact double_noKey s b i
    · simp at hd
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp ht
    cases he
    exact return_source_noKey s b q0 t0 hm
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp hl
    cases he
    exact lo_source_noKey s b q0 t0 hm

private theorem marker_noKey (next : State) (i : Fin 90) :
    NoKey (Q6StructuralTail.markerTile false next i) := by
  intro d
  unfold Q6StructuralTail.markerTile Q6StructuralTail.markerIncoming
    Q6StructuralTail.markerOutgoing
  split_ifs <;> rfl

/-- A wanted typed face in the actual even station is a patched guide face,
a fork face, or a face of the String-only detour. -/
theorem station_source (s : State) (b : Bool) (m : PhysicalMove 3 String)
    (hm : m ∈ Q6StructuralEvenStation.stationPiece s b)
    (d : Direction 3) (l : Label) (hl : key l = some ())
    (hf : m.2 d = some (evenSpell l)) :
    (∃ i : Fin 63, m.2 = spellTile (tile s b i)) ∨
    m.2 = spellTile (forkTile false s b) ∨
    ∃ i : Fin Q6StructuralEvenStation.detour.length,
      m.2 = Q6StructuralEvenStation.detourTile i := by
  simp only [Q6StructuralEvenStation.stationPiece, List.mem_append, or_assoc] at hm
  rcases hm with hn | hd | hg
  · obtain ⟨⟨q,t⟩,hm,he⟩ := List.mem_map.mp hn
    cases he
    have typed := (spell_face_iff t d l).mp hf
    rcases List.mem_append.mp hm with hn | hmark
    · exact (noKey_contra t (native_noKey s b q t hn) d l hl typed).elim
    · split_ifs at hmark
      · obtain ⟨i,hi,he⟩ := List.mem_map.mp hmark
        cases he
        exact (noKey_contra _ (marker_noKey (step s b).2 i) d l hl typed).elim
      · simp at hmark
  · split_ifs at hd
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp hd
      cases he
      exact Or.inr (Or.inr ⟨i,rfl⟩)
    · simp at hd
  · obtain ⟨⟨q,t⟩,hm,he⟩ := List.mem_map.mp hg
    cases he
    rcases List.mem_append.mp hm with hg | hfork
    · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp hg
      obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
      cases he0
      cases he
      exact Or.inl ⟨i,rfl⟩
    · cases List.mem_singleton.mp hfork
      exact Or.inr (Or.inl rfl)

theorem family_source (t : PhysicalTile 3 String) (ht : t ∈ family.stock)
    (d : Direction 3) (l : Label) (hl : key l = some ())
    (hf : t d = some (evenSpell l)) :
    (∃ s b i, t = spellTile (tile s b i)) ∨
    (∃ s b, t = spellTile (forkTile false s b)) ∨
    ∃ i : Fin Q6StructuralEvenStation.detour.length,
      t = Q6StructuralEvenStation.detourTile i := by
  obtain ⟨s,b,j,hj,rfl⟩ := (mem_family_iff t).mp ht
  rcases station_source s b _ (List.getElem_mem hj) d l hl hf with
    ⟨i,he⟩ | he | ⟨i,he⟩
  · exact Or.inl ⟨s,b,i,he⟩
  · exact Or.inr (Or.inl ⟨s,b,he⟩)
  · exact Or.inr (Or.inr ⟨i,he⟩)

theorem detour_no_guide (next : State) (p : GuidePort)
    (i : Fin Q6StructuralEvenStation.detour.length) (d : Direction 3) :
    Q6StructuralEvenStation.detourTile i d ≠
      some (evenSpell (.guide false next p)) := by
  intro hf
  rcases detour_face i d _ hf with he | he | ⟨n,he⟩
  · exact labelSpell_ne_backwriteIn (.guide false next p) he
  · exact labelSpell_ne_backwriteResume (.guide false next p) he
  · change Q6StructuralSpelling.labelSpell (.guide false next p) =
      Q6StructuralEvenStation.backwriteEdge n at he
    rw [Q6StructuralEvenStoreStart.evenEdge_spell] at he
    have hc := congrArg String.toList he
    rw [OwnedSpellInjChars.labelSpell_eq, String.toList_ofList,
      String.toList_ofList] at hc
    have hk := congrArg OwnedSpellInj.labelKey hc
    rw [OwnedSpellInj.labelKey_eq,
      Q6StructuralEvenStoreStart.evenEdge_key] at hk
    change (3 : Nat) = 11 at hk
    omega

private theorem patched_query_raw (s : State) (b : Bool) (j : Fin 63)
    (d : Direction 3) (next : State) (p : GuidePort) (hp : p ≠ .entrance)
    (h : tile s b j d = some (.guide false next p)) :
    guideTile false (step s b).2 j d = some (.guide false next p) := by
  unfold tile firstGuideTile at h
  split_ifs at h
  all_goals first
    | exact h
    | (exfalso
       exact hp ((Label.guide.inj (Option.some.inj h)).2.2.symm))
    | cases h

private theorem raw_edge_index (next next' : State)
    (i : Fin 63) (hi : i.val + 1 < 63) (j : Fin 63)
    (h : guideTile false next' j (output i).opposite =
      some (.guide false next (.edge ⟨i.val, by omega⟩))) :
    next' = next ∧ j.val = i.val + 1 := by
  by_cases hin : (output i).opposite = toward (thisPoint j) (prevPoint j)
  · simp only [guideTile, hin, if_true] at h
    have he := Label.guide.inj (Option.some.inj h)
    have hp : incoming j = .edge ⟨i.val, by omega⟩ := he.2.2
    by_cases hz : j.val = 0
    · simp [incoming, hz] at hp
    · simp [incoming, hz] at hp
      exact ⟨he.2.1, by omega⟩
  · by_cases hout : (output i).opposite = output j
    · change (if (output i).opposite = toward (thisPoint j) (prevPoint j) then _
        else if (output i).opposite = output j then _ else _) = _ at h
      rw [if_neg hin, if_pos hout] at h
      have he := Label.guide.inj (Option.some.inj h)
      have hp : outgoing j = .edge ⟨i.val, by omega⟩ := he.2.2
      by_cases hj : j.val + 1 < 63
      · simp [outgoing, hj] at hp
        have hji : j = i := Fin.ext (by omega)
        subst j
        exact ((output i).opposite_ne_self hout).elim
      · simp [outgoing, hj] at hp
    · change (if (output i).opposite = toward (thisPoint j) (prevPoint j) then _
        else if (output i).opposite = output j then _ else _) = _ at h
      rw [if_neg hin, if_neg hout] at h
      cases h

private theorem raw_fork_absent (next : State) (j : Fin 63)
    (h : guideTile false next j xm = some (.guide false next .fork)) : False := by
  by_cases hin : xm = toward (thisPoint j) (prevPoint j)
  · rw [guideTile, if_pos hin] at h
    have hp : incoming j = GuidePort.fork :=
      (Label.guide.inj (Option.some.inj h)).2.2
    have hnot : incoming j ≠ GuidePort.fork := by
      unfold incoming
      split_ifs <;> intro he <;> cases he
    exact hnot hp
  · by_cases hout : xm = toward (thisPoint j) (nextPoint j)
    · rw [guideTile, if_neg hin, if_pos hout] at h
      have hp : outgoing j = GuidePort.fork :=
        (Label.guide.inj (Option.some.inj h)).2.2
      have hbound : ¬ j.val + 1 < 63 := by
        intro hj
        have hport : outgoing j = .edge ⟨j.val, by omega⟩ := by
          unfold outgoing
          exact dif_pos hj
        have hbad := hport.symm.trans hp
        cases hbad
      have hlast : j = (62 : Fin 63) := by
        apply Fin.ext
        change j.val = 62
        have := j.isLt
        omega
      have ho : toward (thisPoint j) (nextPoint j) = xp :=
        (congrArg output hlast).trans output_last
      exact (show (xm : Direction 3) ≠ xp by decide) (hout.trans ho)
    · have hnone : guideTile false next j xm = none := by
        unfold guideTile
        rw [if_neg hin, if_neg hout]
      have hbad := hnone.symm.trans h
      cases hbad

private theorem guide_query_unique (s s' : State) (b b' : Bool) (i j : Fin 63)
    (hf : tile s' b' j (output i).opposite = some (query s b i)) :
    tile s' b' j = nextTile s b i := by
  by_cases hi : i.val + 1 < 63
  · have hp : outgoing i = .edge ⟨i.val, by omega⟩ := by simp [outgoing, hi]
    have hf' : tile s' b' j (output i).opposite =
        some (.guide false (step s b).2 (.edge ⟨i.val, by omega⟩)) := by
      simpa only [query, hp] using hf
    obtain ⟨hs,hj⟩ := raw_edge_index (step s b).2 (step s' b').2 i hi j
      (patched_query_raw s' b' j _ _ _ (by intro h; cases h) hf')
    have hj' : j = ⟨i.val + 1, hi⟩ := Fin.ext hj
    subst j
    have hz : (⟨i.val + 1, hi⟩ : Fin 63) ≠ 0 := by
      intro h
      have hh := congrArg Fin.val h
      simp only [Fin.val_zero] at hh
      omega
    rw [nextTile, dif_pos hi, nonzero_tile s' b' _ hz,
      nonzero_tile s b _ hz, hs]
  · have hi' : i = 62 := Fin.ext (by have := i.isLt; omega)
    subst i
    have hf' : tile s' b' j xm = some (.guide false (step s b).2 .fork) := hf
    have hraw := patched_query_raw s' b' j xm _ .fork (by intro h; cases h) hf'
    have hs : (step s' b').2 = (step s b).2 := by
      unfold guideTile at hraw
      split_ifs at hraw <;> first
        | exact (Label.guide.inj (Option.some.inj hraw)).2.1
        | cases hraw
    rw [hs] at hraw
    exact (raw_fork_absent _ j hraw).elim

private theorem fork_query_unique (s s' : State) (b b' : Bool) (i : Fin 63)
    (hf : forkTile false s' b' (output i).opposite = some (query s b i)) :
    forkTile false s' b' = nextTile s b i := by
  change
    (if (output i).opposite = xm then
      some (Label.guide false (step s' b').2 .fork)
    else if (output i).opposite = zp then
      some (Label.north (.lo false (step s' b').2 3))
    else if (output i).opposite = yp then
      some (Label.resetStart false (resetKey (step s' b').2))
    else none) = some (Label.guide false (step s b).2 (outgoing i)) at hf
  by_cases hxm : (output i).opposite = xm
  · rw [if_pos hxm] at hf
    have he := Label.guide.inj (Option.some.inj hf)
    have hp : GuidePort.fork = outgoing i := he.2.2
    have hn : ¬ i.val + 1 < 63 := by
      intro hi
      simp [outgoing, hi] at hp
    rw [nextTile, dif_neg hn]
    funext d
    simp only [forkTile, he.2.1]
  · exfalso
    rw [if_neg hxm] at hf
    by_cases hzp : (output i).opposite = zp
    · rw [if_pos hzp] at hf
      cases Option.some.inj hf
    · rw [if_neg hzp] at hf
      by_cases hyp : (output i).opposite = yp
      · rw [if_pos hyp] at hf
        cases Option.some.inj hf
      · rw [if_neg hyp] at hf
        cases hf

/-- Exact guide/fork receiver in the whole original even station family. -/
theorem family_query_unique (s : State) (b : Bool) (i : Fin 63)
    (t : PhysicalTile 3 String) (ht : t ∈ family.stock)
    (hf : t (output i).opposite = some (evenSpell (query s b i))) :
    t = spellTile (nextTile s b i) := by
  rcases family_source t ht _ (query s b i) (query_key s b i) hf with
    ⟨s',b',j,rfl⟩ | ⟨s',b',rfl⟩ | ⟨j,rfl⟩
  · exact congrArg spellTile
      (guide_query_unique s s' b b' i j ((spell_face_iff _ _ _).mp hf))
  · exact congrArg spellTile
      (fork_query_unique s s' b b' i ((spell_face_iff _ _ _).mp hf))
  · exact (detour_no_guide (step s b).2 (outgoing i) j _ hf).elim

theorem trigger_unique (s s' : State) (b b' : Bool)
    (h : isTrigger s b = true) (h' : isTrigger s' b' = true) :
    s = s' ∧ b = b' := by
  obtain ⟨p,rfl,hp,rfl⟩ := (trigger_iff s b).mp h
  obtain ⟨p',rfl,hp',rfl⟩ := (trigger_iff s' b').mp h'
  have he : p = p' := Subtype.ext (hp.trans hp'.symm)
  exact ⟨congrArg State.body he,rfl⟩

theorem guide_resume_shape (s : State) (b : Bool) (i : Fin 63)
    (hf : tile s b i zm = some Label.backwriteResume) :
    i = 0 ∧ isTrigger s b = true := by
  by_cases hi : i = 0
  · subst i
    cases ht : hasTail s <;> cases hr : isTrigger s b
    all_goals first
      | exact ⟨rfl,hr⟩
      | exact ⟨rfl,rfl⟩
      | (simp [tile, firstGuideTile, position_zero, guideTile, raw_input_zero,
          show toward (thisPoint 0) (nextPoint 0) = xp from rfl,
          incoming, ht, hr, xp, xm, zm] at hf)
  · rw [nonzero_tile s b i hi] at hf
    unfold guideTile at hf
    split_ifs at hf <;> cases hf

/-- The unique first guide tile reached by the even BACKWRITE resume. -/
theorem family_resume_unique (s : State) (b : Bool) (hs : isTrigger s b = true)
    (t : PhysicalTile 3 String) (ht : t ∈ family.stock)
    (hf : t zm = some Q6StructuralEvenStation.backwriteResume) :
    t = spellTile (tile s b 0) := by
  rcases family_source t ht zm Label.backwriteResume rfl hf with
    ⟨s',b',j,rfl⟩ | ⟨s',b',rfl⟩ | ⟨j,rfl⟩
  · obtain ⟨rfl,htr⟩ := guide_resume_shape s' b' j ((spell_face_iff _ _ _).mp hf)
    obtain ⟨rfl,rfl⟩ := trigger_unique s s' b b' hs htr
    rfl
  · have hraw := (spell_face_iff (forkTile false s' b') zm Label.backwriteResume).mp hf
    unfold forkTile at hraw
    split_ifs at hraw <;> cases hraw
  · exact (R5StarQ6EvenTailReceivers.NativeFibre.Detour.resume_zm_none j hf).elim

end Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Guide

namespace Tile.Section4.Round3.R5StarQ6EvenTailReceivers.Guide

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader Q6StructuralGuide
open Q6StructuralEvenStation (spellTile evenSpell)
open Q6StructuralEvenRoute
open R5StarQ6EvenTailReceivers.NativeGeometry.Guide
open R5StarQ6EvenTailReceivers.NativeFibre.Guide
open Q6StructuralSpelling
open OwnedFrame (turnJ turnJ_opp tile_face)
open P5TOwnStrings (HeadIn Sep not_headIn_of_sep)
open R5StarQ6EvenStationHeads (EvenNs doneE)
open R5StarQ6EvenStoreReceivers (pre_app self_pre)

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory P5SeamRepair.r5InventorySeam

theorem query_evenNs (s : State) (b : Bool) (i : Fin 63) :
    EvenNs (evenSpell (query s b i)) := by
  rcases R5StarQ6EvenStationHeads.station_label _ (role_mem s b i)
    (output i) _ (spelled_output s b i) with ⟨n,he⟩ | h
  · have typed : query s b i = .north (.lo false .head n) := evenSpell_injective he
    cases typed
  · exact h

theorem query_prefix (s : State) (b : Bool) (i : Fin 63) :
    (∃ suffix, evenSpell (query s b i) = "c43-r1-edge[guide," ++ suffix) ∨
    (∃ suffix, evenSpell (query s b i) = "c43-r1-guide-fork[" ++ suffix) := by
  by_cases hi : i.val + 1 < 63
  · left
    rw [query, outgoing, dif_pos hi]
    exact pre_app _ (pre_app _ (pre_app _ (pre_app _ (pre_app _ (pre_app _
      (self_pre "c43-r1-edge[guide,"))))))
  · right
    rw [query, outgoing, dif_neg hi]
    exact pre_app _ (pre_app _ (pre_app _ (pre_app _
      (self_pre "c43-r1-guide-fork["))))

theorem query_not_done (s : State) (b : Bool) (i : Fin 63) :
    ¬ HeadIn [doneE] (evenSpell (query s b i)) := by
  rcases query_prefix s b i with ⟨suffix,he⟩ | ⟨suffix,he⟩
  all_goals rw [he]
  all_goals exact not_headIn_of_sep (by dsimp only [doneE]; decide)

theorem query_not_head (s : State) (b : Bool) (i : Fin 63) :
    evenSpell (query s b i) ≠ R5StarOrientationHeads.outputLabel false := by
  intro he
  have typed : query s b i = .north (.ln false .head 0) := evenSpell_injective he
  cases typed

/-- Every original GUIDE output has exactly its next full even-core tile
as its receiver in the repaired whole-star stock. -/
theorem output_receiver (turn : Fin 4) (s : State) (b : Bool) (i : Fin 63)
    (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn (output i)).opposite =
      some (FrozenFrames.label turn (evenSpell (query s b i)))) :
    u = FrozenFrames.tile turn (spellTile (nextTile s b i)) := by
  have hf' : u (turnJ turn (output i).opposite) =
      some (FrozenFrames.label turn (evenSpell (query s b i))) := by
    simpa only [turnJ_opp] using hf
  rcases R5StarQ6EvenStationOwnership.star_owned turn _ (role_mem s b i)
    (output i) _ (spelled_output s b i) (query_evenNs s b i)
    (output i).opposite u hu hf' with ⟨y,hy,he⟩ | ⟨hdone,_⟩ | ⟨_,_,hhead⟩
  · obtain ⟨hm,hf⟩ := Family.mem_fibre.mp hy
    exact he.trans (congrArg (FrozenFrames.tile turn)
      (family_query_unique s b i y hm hf))
  · exact (query_not_done s b i hdone).elim
  · exact (query_not_head s b i hhead).elim

theorem positive_contact_explicit (turn : Fin 4) (s : State) (b : Bool) (i : Fin 63)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength R5Platform.glue.interactionLaw
      (FrozenFrames.tile turn (spellTile (tile s b i))) u e) :
    e = turnJ turn (input s b i) ∨
    (u = FrozenFrames.tile turn (spellTile (nextTile s b i)) ∧
      e.opposite = turnJ turn (outDir s b (segStart s b .guide + i.val)).opposite) := by
  obtain ⟨d,rfl⟩ : ∃ d, e = turnJ turn d := ⟨(turnJ turn).symm e, by simp⟩
  obtain ⟨l,hs,hf⟩ := R5StarOrientationProjection.positive_faces _ _ _ hp
  have raw : tile s b i d ≠ none := by
    intro hn
    rw [tile_face, spellTile_face, hn] at hs
    cases hs
  rcases support s b i d raw with hin | hout
  · exact Or.inl (congrArg (turnJ turn) hin)
  · subst d
    have source : FrozenFrames.tile turn (spellTile (tile s b i))
        (turnJ turn (output i)) =
        some (FrozenFrames.label turn (evenSpell (query s b i))) := by
      rw [tile_face, spelled_output]
      rfl
    have labelEq := Option.some.inj (hs.symm.trans source)
    exact Or.inr ⟨output_receiver turn s b i u hu
      (hf.trans (congrArg some labelEq)),
      by rw [role_outDir, turnJ_opp]⟩

end Tile.Section4.Round3.R5StarQ6EvenTailReceivers.Guide

namespace Tile.Section4.Round3.R5StarQ6EvenTailReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader
open Q6StructuralEvenStation (spellTile evenSpell)
open Q6StructuralEvenRoute
open OwnedFrame (turnJ)
open NativeGeometry.Guide

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory P5SeamRepair.r5InventorySeam

/-- Exact source role and chronological faces at every original GUIDE ordinal. -/
theorem guide_source_spec (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .guide).length) :
    ∃ j : Fin 63, j.val = i ∧
      cell s b (segStart s b .guide + i) = move s b j ∧
      inDir s b (segStart s b .guide + i) = input s b j ∧
      outDir s b (segStart s b .guide + i) = output j := by
  rw [NativeGeometry.Guide.length] at hi
  exact ⟨⟨i,hi⟩,rfl,cell_role s b ⟨i,hi⟩,
    role_inDir s b ⟨i,hi⟩,role_outDir s b ⟨i,hi⟩⟩

/-- Every GUIDE source has its exact next occurrence, including guide62
followed by the original fork occurrence. -/
theorem guide_output_receiver (turn : Fin 4) (s : State) (b : Bool)
    (i : Nat) (hi : i < (seg s b .guide).length)
    (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn (outDir s b (segStart s b .guide + i))).opposite =
      ((cell s b (segStart s b .guide + i)).2
        (outDir s b (segStart s b .guide + i))).map (FrozenFrames.label turn)) :
    u = FrozenFrames.tile turn (cell s b (segStart s b .guide + i + 1)).2 := by
  rw [NativeGeometry.Guide.length] at hi
  let j : Fin 63 := ⟨i,hi⟩
  change u (turnJ turn (outDir s b (segStart s b .guide + j.val))).opposite =
    ((cell s b (segStart s b .guide + j.val)).2
      (outDir s b (segStart s b .guide + j.val))).map (FrozenFrames.label turn) at hf
  rw [role_outDir s b j, cell_role s b j] at hf
  have hf' : u (turnJ turn (output j)).opposite =
      some (FrozenFrames.label turn (evenSpell (query s b j))) := by
    simpa only [move, spelled_output, Option.map_some] using hf
  change u = FrozenFrames.tile turn
    (cell s b (segStart s b .guide + j.val + 1)).2
  rw [cell_next s b j]
  change u = FrozenFrames.tile turn (spellTile (nextTile s b j))
  exact Guide.output_receiver turn s b j u hu hf'

/-- Input contact or the exact next source input, over the complete U* stock. -/
theorem guide_positive_contact (turn : Fin 4) (s : State) (b : Bool)
    (i : Nat) (hi : i < (seg s b .guide).length)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength R5Platform.glue.interactionLaw
      (FrozenFrames.tile turn (cell s b (segStart s b .guide + i)).2) u e) :
    e = turnJ turn (inDir s b (segStart s b .guide + i)) ∨
    (u = FrozenFrames.tile turn (cell s b (segStart s b .guide + i + 1)).2 ∧
      e.opposite = turnJ turn (inDir s b (segStart s b .guide + i + 1))) := by
  rw [NativeGeometry.Guide.length] at hi
  let j : Fin 63 := ⟨i,hi⟩
  change 0 < bondStrength R5Platform.glue.interactionLaw
    (FrozenFrames.tile turn (cell s b (segStart s b .guide + j.val)).2) u e at hp
  rw [cell_role s b j] at hp
  change 0 < bondStrength R5Platform.glue.interactionLaw
    (FrozenFrames.tile turn (spellTile (tile s b j))) u e at hp
  change e = turnJ turn (inDir s b (segStart s b .guide + j.val)) ∨
    (u = FrozenFrames.tile turn (cell s b (segStart s b .guide + j.val + 1)).2 ∧
      e.opposite = turnJ turn (inDir s b (segStart s b .guide + j.val + 1)))
  rcases Guide.positive_contact_explicit turn s b j u e hu hp with hin | ⟨he,hd⟩
  · left
    rw [role_inDir s b j]
    exact hin
  · right
    constructor
    · rw [cell_next s b j]
      exact he
    · exact hd

theorem guide_last_output_receiver (turn : Fin 4) (s : State) (b : Bool)
    (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn xp).opposite =
      some (FrozenFrames.label turn
        (evenSpell (.guide false (step s b).2 .fork)))) :
    u = FrozenFrames.tile turn (spellTile (Q6StructuralStation.forkTile false s b)) := by
  have hquery : query s b (62 : Fin 63) = .guide false (step s b).2 .fork := rfl
  have hf' : u (turnJ turn (output (62 : Fin 63))).opposite =
      some (FrozenFrames.label turn (evenSpell (query s b (62 : Fin 63)))) := by
    simpa only [output_last, hquery] using hf
  have h := Guide.output_receiver turn s b (62 : Fin 63) u hu hf'
  change u = FrozenFrames.tile turn (spellTile (Q6StructuralStation.forkTile false s b)) at h
  exact h

theorem guide_next_bound (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .guide).length) :
    segStart s b .guide + i + 1 < (route s b).length := by
  rw [NativeGeometry.Guide.length] at hi
  exact NativeGeometry.Guide.next_bound s b ⟨i,hi⟩

theorem guide_OutFibre (s : State) (b : Bool) (j : Fin 63) :
    OutFibre s b (segStart s b .guide + j.val) := by
  unfold OutFibre
  rw [role_outDir, cell_role, cell_next]
  change spellTile (tile s b j) (output j) ≠ none ∧
    ∀ x ∈ Q6StructuralEvenStation.family.stock,
      (x (output j).opposite = spellTile (tile s b j) (output j) ↔
        x = spellTile (nextTile s b j))
  rw [spelled_output]
  constructor
  · intro h
    cases h
  · intro x hx
    constructor
    · exact NativeFibre.Guide.family_query_unique s b j x hx
    · rintro rfl
      exact (spell_face_iff _ _ _).mpr (successor_face s b j)

theorem guide_Support (s : State) (b : Bool) (j : Fin 63) :
    Support s b (segStart s b .guide + j.val) := by
  intro d hd
  rw [cell_role] at hd
  change spellTile (tile s b j) d ≠ none at hd
  have hraw : tile s b j d ≠ none :=
    fun h => hd ((spellTile_blank _ _).mpr h)
  rcases support s b j d hraw with hin | hout
  · exact Or.inl (hin.trans (role_inDir s b j).symm)
  · exact Or.inr (Or.inl (hout.trans (role_outDir s b j).symm))

theorem guide_stepOK (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .guide).length) :
    StepOK s b (segStart s b .guide + i) := by
  rw [NativeGeometry.Guide.length] at hi
  exact ⟨role_Adjacent s b ⟨i,hi⟩, guide_OutFibre s b ⟨i,hi⟩,
    guide_Support s b ⟨i,hi⟩⟩

end Tile.Section4.Round3.R5StarQ6EvenTailReceivers

namespace Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader
open Q6StructuralEvenStation Q6StructuralEvenRoute
open NativeGeometry.Detour

attribute [local irreducible] Q6StructuralEvenStation.detour

/-- The exact receiving tile for every detour output, including resume. -/
theorem family_output_unique (s : State) (b : Bool) (hs : isTrigger s b = true)
    (i : Fin detour.length) (t : PhysicalTile 3 String)
    (ht : t ∈ Q6StructuralEvenStation.family.stock)
    (hf : t (outgoing i).opposite = some (outputLabel i)) :
    t = (cell s b (segStart s b .detour+i.val+1)).2 := by
  by_cases hi : i.val+1 < detour.length
  · have he : t (outgoing i).opposite = some (backwriteEdge i.val) := by
      simpa only [outputLabel, if_pos hi] using hf
    rw [Nat.add_assoc, cell_detour s b hs ⟨i.val+1,hi⟩]
    exact family_edge_unique i hi t ht he
  · have he : t zm = some backwriteResume := by
      simpa only [outgoing, outputLabel, dif_neg hi, if_neg hi,
        show zp.opposite = zm from rfl] using hf
    have hn : i.val+1=detour.length := by omega
    rw [Nat.add_assoc, hn, cell_after s b hs]
    exact NativeFibre.Guide.family_resume_unique s b hs t ht he

end Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Detour

namespace Tile.Section4.Round3.R5StarQ6EvenTailReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader
open Q6StructuralEvenStation Q6StructuralEvenRoute
open NativeGeometry.Detour NativeFibre.Detour

attribute [local irreducible] Q6StructuralEvenStation.detour
open OwnedFrame (turnJ turnJ_opp tile_face)
open P5TOwnStrings (HeadIn not_headIn_of_sep)
open R5StarQ6EvenStationHeads (EvenNs doneE)
open R5StarQ6EvenStoreReceivers (pre_app self_pre)

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory P5SeamRepair.r5InventorySeam

theorem detour_role_mem (s : State) (b : Bool) (hs : isTrigger s b = true)
    (i : Fin detour.length) :
    detourTile i ∈ Q6StructuralEvenStation.family.stock := by
  have hi : i.val < (seg s b .detour).length := by
    rw [segment_length s b hs]
    exact i.isLt
  have hm := cell_mem s b (segStart s b .detour+i.val)
    (segStart_le s b .detour i.val hi)
  rw [cell_detour s b hs i] at hm
  exact hm

theorem detour_query_evenNs (i : Fin detour.length) : EvenNs (outputLabel i) := by
  unfold outputLabel
  split_ifs with hi
  · exact R5StarQ6EvenStationHeads.backwriteEdge_ns i.val
  · exact R5StarQ6EvenStationHeads.backwriteResume_ns

theorem detour_query_not_done (i : Fin detour.length) :
    ¬HeadIn [doneE] (outputLabel i) := by
  unfold outputLabel
  split_ifs with hi
  · have hp : ∃ suffix, backwriteEdge i.val =
        "c43-r1-edge[Q6SER,backwrite,e," ++ suffix :=
      pre_app _ (pre_app _ (self_pre "c43-r1-edge[Q6SER,backwrite,e,"))
    obtain ⟨suffix,he⟩ := hp
    rw [he]
    exact not_headIn_of_sep (by dsimp only [doneE]; decide)
  · have h : ¬HeadIn [doneE] (backwriteResume ++ "") :=
      not_headIn_of_sep (by dsimp only [doneE, backwriteResume]; decide)
    simpa only [String.append_empty] using h

theorem detour_query_not_head (i : Fin detour.length) :
    outputLabel i ≠ R5StarOrientationHeads.outputLabel false := by
  unfold outputLabel
  split_ifs with hi
  · exact (evenLabel_ne_edge (.north (.ln false .head 0)) rfl i.val).symm
  · intro he
    have htyped : (Label.backwriteResume : Label) = .north (.ln false .head 0) :=
      evenSpell_injective he
    cases htyped

/-- Framed whole-star ownership followed by the exact source-level inverse. -/
theorem detour_role_output_receiver
    (turn : Fin 4) (s : State) (b : Bool) (hs : isTrigger s b = true)
    (i : Fin detour.length) (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn (outgoing i)).opposite =
      some (FrozenFrames.label turn (outputLabel i))) :
    u = FrozenFrames.tile turn
      (cell s b (segStart s b .detour+i.val+1)).2 := by
  have hf' : u (turnJ turn (outgoing i).opposite) =
      some (FrozenFrames.label turn (outputLabel i)) := by
    simpa only [turnJ_opp] using hf
  rcases R5StarQ6EvenStationOwnership.star_owned turn _ (detour_role_mem s b hs i)
    (outgoing i) _ (output_face i) (detour_query_evenNs i)
    (outgoing i).opposite u hu hf' with ⟨y,hy,he⟩ | ⟨hdone,_⟩ | ⟨_,_,hhead⟩
  · obtain ⟨hm,hf⟩ := Family.mem_fibre.mp hy
    exact he.trans (congrArg (FrozenFrames.tile turn)
      (family_output_unique s b hs i y hm hf))
  · exact (detour_query_not_done i hdone).elim
  · exact (detour_query_not_head i hhead).elim

/-- The original ordinal determines its exact source tile and both faces. -/
theorem detour_source_spec (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .detour).length) :
    ∃ j : Fin detour.length, j.val=i ∧
      cell s b (segStart s b .detour+i)=NativeGeometry.Detour.move j ∧
      inDir s b (segStart s b .detour+i)=incoming j ∧
      outDir s b (segStart s b .detour+i)=outgoing j ∧
      detourTile j (incoming j)=some (inputLabel j) ∧
      detourTile j (outgoing j)=some (outputLabel j) := by
  have hs := trigger_of_ordinal s b i hi
  have hi' : i<detour.length := by
    rwa [segment_length s b hs] at hi
  let j : Fin detour.length := ⟨i,hi'⟩
  exact ⟨j,rfl,cell_detour s b hs j,detour_inDir s b hs j,
    detour_outDir s b hs j,input_face j,output_face j⟩

/-- Every successor remains in the original source list; the last one is GUIDE zero. -/
theorem detour_next_bound (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .detour).length) :
    segStart s b .detour+i+1 < (route s b).length := by
  have hfork : (seg s b .fork).length=1 := by
    simp only [seg, spellMoves, List.length_map, List.length_cons, List.length_nil]
  have hlen : (route s b).length =
      (before s b .detour).length + (seg s b .detour).length + (63+1) := by
    rw [route_split s b .detour]
    simp only [List.length_append, after, NativeGeometry.Detour.guide_length, hfork, Nat.add_assoc]
  dsimp only [segStart]
  omega

/-- Full-domain output receiver, matching the STORE theorem's interface. -/
theorem detour_output_receiver
    (turn : Fin 4) (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .detour).length)
    (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn (outDir s b (segStart s b .detour+i))).opposite =
      ((cell s b (segStart s b .detour+i)).2
        (outDir s b (segStart s b .detour+i))).map (FrozenFrames.label turn)) :
    u = FrozenFrames.tile turn
      (cell s b (segStart s b .detour+i+1)).2 := by
  have hs := trigger_of_ordinal s b i hi
  have hi' : i<detour.length := by rwa [segment_length s b hs] at hi
  let j : Fin detour.length := ⟨i,hi'⟩
  have hf' : u (turnJ turn (outgoing j)).opposite =
      some (FrozenFrames.label turn (outputLabel j)) := by
    rw [detour_outDir s b hs j, cell_detour s b hs j] at hf
    change u (turnJ turn (outgoing j)).opposite =
      (detourTile j (outgoing j)).map (FrozenFrames.label turn) at hf
    simpa only [output_face j, Option.map_some] using hf
  exact detour_role_output_receiver turn s b hs j u hu hf'

/-- Every positive contact is the chronological input or the exact next
original even-core source, on that next source's designated input. -/
theorem detour_positive_contact
    (turn : Fin 4) (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .detour).length)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength R5Platform.glue.interactionLaw
      (FrozenFrames.tile turn (cell s b (segStart s b .detour+i)).2) u e) :
    e = turnJ turn (inDir s b (segStart s b .detour+i)) ∨
    (u = FrozenFrames.tile turn (cell s b (segStart s b .detour+i+1)).2 ∧
      e.opposite = turnJ turn (inDir s b (segStart s b .detour+i+1))) := by
  have hs := trigger_of_ordinal s b i hi
  have hi' : i<detour.length := by rwa [segment_length s b hs] at hi
  let j : Fin detour.length := ⟨i,hi'⟩
  obtain ⟨d,rfl⟩ : ∃ d,e=turnJ turn d := ⟨(turnJ turn).symm e,by simp⟩
  obtain ⟨l,hsource,hreceiver⟩ := R5StarOrientationProjection.positive_faces _ _ _ hp
  have hraw : detourTile j d ≠ none := by
    intro hn
    rw [cell_detour s b hs j] at hsource
    change FrozenFrames.tile turn (detourTile j) (turnJ turn d)=some l at hsource
    rw [tile_face,hn] at hsource
    cases hsource
  rcases support j d hraw with hin | hout
  · exact Or.inl (congrArg (turnJ turn) (hin.trans (detour_inDir s b hs j).symm))
  · subst d
    have hsout : FrozenFrames.tile turn (cell s b (segStart s b .detour+i)).2
        (turnJ turn (outgoing j))=some (FrozenFrames.label turn (outputLabel j)) := by
      rw [cell_detour s b hs j]
      change FrozenFrames.tile turn (detourTile j) (turnJ turn (outgoing j))=_
      simp only [tile_face, output_face j, Option.map_some]
    have hlabel := Option.some.inj (hsource.symm.trans hsout)
    refine Or.inr ⟨detour_role_output_receiver turn s b hs j u hu
      (hreceiver.trans (congrArg some hlabel)), ?_⟩
    change (turnJ turn (outgoing j)).opposite =
      turnJ turn (outDir s b (segStart s b .detour+i)).opposite
    rw [detour_outDir s b hs j,turnJ_opp]

/-- The detour's final resume is consumed by the actual first GUIDE tile. -/
theorem detour_last_output_receiver
    (turn : Fin 4) (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .detour).length)
    (hlast : i+1=(seg s b .detour).length)
    (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn zp).opposite =
      some (FrozenFrames.label turn backwriteResume)) :
    u = FrozenFrames.tile turn (NativeGeometry.Detour.guideFirst s b).2 := by
  have hs := trigger_of_ordinal s b i hi
  have hi' : i<detour.length := by rwa [segment_length s b hs] at hi
  have hlast' : i+1=detour.length := by rwa [segment_length s b hs] at hlast
  let j : Fin detour.length := ⟨i,hi'⟩
  have hj : ¬j.val+1<detour.length := by dsimp [j]; omega
  have hf' : u (turnJ turn (outgoing j)).opposite =
      some (FrozenFrames.label turn (outputLabel j)) := by
    simpa only [outgoing,outputLabel,dif_neg hj,if_neg hj] using hf
  have h := detour_role_output_receiver turn s b hs j u hu hf'
  change u = FrozenFrames.tile turn
    (cell s b (segStart s b .detour+i+1)).2 at h
  rw [Nat.add_assoc,hlast',cell_after s b hs] at h
  exact h

end Tile.Section4.Round3.R5StarQ6EvenTailReceivers

namespace Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Fork

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader Q6StructuralStore
open Q6StructuralNativeReturn Q6StructuralStationShift Q6StructuralStation
open Q6StructuralGuide Q6StructuralTail
open Q6StructuralEvenStation (reader spellTile evenSpell)
open Q6StructuralEvenRoute
open Q6StructuralSpelling
open R5StarQ6EvenStoreReceivers (pre_app self_pre north_prefix)
open P5TOwnStrings (HeadIn Sep not_headIn_of_sep)

/-- The two fork output queries are excluded only at their receiving faces. -/
def Safe (d : Direction 3) : Label → Prop
  | .north (.lo false _ 3) => d ≠ zm
  | .resetStart false _ => d ≠ ym
  | _ => True

def Clear (t : PhysicalTile 3 Label) : Prop :=
  ∀ d l, t d = some l → Safe d l

def Clean (t : PhysicalTile 3 String) : Prop :=
  (∀ q : State, t zm ≠ some (evenSpell (.north (.lo false q 3)))) ∧
  (∀ k : ResetKey, t ym ≠ some (evenSpell (.resetStart false k)))

theorem wrap_clear (s : State) (t : PhysicalTile 3 Label)
    (h : Clear t) : Clear (wrapNative s t) := by
  intro d l hl
  unfold wrapNative at hl
  split_ifs at hl
  · obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp hl
    cases he
    trivial
  · exact h d l hl

theorem store_clear (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ (shiftedStorePiece false s b).map
      (fun (q,t) => (q,nativeStoreTile false s b q t))) : Clear t := by
  have hinput (d : Direction 3)
      (a : R5StarQ6EvenStoreReceivers.NativeGeometry.StoreRole) :
      Safe d (R5StarQ6EvenStoreReceivers.NativeGeometry.inputPort s b a) := by
    cases ht : hasTail s <;> cases a <;>
      simp only [R5StarQ6EvenStoreReceivers.NativeGeometry.inputPort,
        R5StarQ6EvenStoreReceivers.NativeGeometry.wrapped,ht,
        Bool.false_eq_true,if_true,if_false,Safe]
  have hquery (d : Direction 3)
      (a : R5StarQ6EvenStoreReceivers.NativeGeometry.StoreRole) :
      Safe d (R5StarQ6EvenStoreReceivers.NativeGeometry.query s b a) := by
    cases a with
    | start => exact hinput d .up
    | up => exact hinput d .corner
    | corner => exact hinput d (.run 0)
    | run j =>
      change Safe d
        (if j + 1 < R5StarQ6EvenStoreReceivers.NativeGeometry.count s b then
          R5StarQ6EvenStoreReceivers.NativeGeometry.inputPort s b (.run (j+1))
        else R5StarQ6EvenStoreReceivers.NativeGeometry.inputPort s b .bridge)
      by_cases hj : j + 1 < R5StarQ6EvenStoreReceivers.NativeGeometry.count s b
      · simpa only [if_pos hj] using hinput d (.run (j+1))
      · simpa only [if_neg hj] using hinput d .bridge
    | bridge => exact hinput d .turn
    | turn => exact hinput d .jog
    | jog => exact hinput d .dropTop
    | dropTop => exact hinput d .drop
    | drop => exact hinput d .last
    | last =>
      cases ht : hasTail s <;>
        simp only [R5StarQ6EvenStoreReceivers.NativeGeometry.query,ht,
          Bool.false_eq_true,if_true,if_false,Safe]
  rw [R5StarQ6EvenStoreReceivers.NativeGeometry.store_source] at h
  obtain ⟨r,hr,he⟩ := List.mem_map.mp h
  have ht : t = R5StarQ6EvenStoreReceivers.NativeGeometry.tile s b r :=
    (congrArg Prod.snd he).symm
  rw [ht]
  intro d l hl
  unfold R5StarQ6EvenStoreReceivers.NativeGeometry.tile tile2 at hl
  split_ifs at hl <;> first
    | exact (Option.some.inj hl) ▸ hinput d r
    | exact (Option.some.inj hl) ▸ hquery d r
    | cases hl

theorem double_clear (s : State) (b : Bool) (i : Fin 28) :
    Clear (Q6StructuralEvenStation.doubleTile s b i) := by
  intro d l hl
  unfold Q6StructuralEvenStation.doubleTile at hl
  split_ifs at hl <;> cases hl <;> trivial

theorem shiftedReturn_clear (s : State) (b : Bool)
    (i : Fin (returnPoints false (step s b).1).length) :
    Clear (shiftedReturnTile false s b i) := by
  intro d l hl
  unfold shiftedReturnTile returnTile at hl
  split_ifs at hl <;> cases hl <;> trivial

theorem returnBridge_clear (s : State) (b : Bool) :
    Clear (returnBridge false s b).2 := by
  intro d l hl
  simp only [returnBridge,tile2] at hl
  split_ifs at hl <;> cases hl <;> trivial

theorem nativeReturn_clear (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : Clear t) :
    Clear (nativeReturnTile false s b q t) := by
  intro d l hl
  unfold nativeReturnTile at hl
  split_ifs at hl <;> first
    | (cases hl; trivial)
    | exact wrap_clear s t h d l hl

theorem return_source_clear (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedReturnPiece false s b) :
    Clear (nativeReturnTile false s b q t) := by
  apply nativeReturn_clear
  obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp h
  dsimp only at he
  split_ifs at he <;> simp only [List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at he
  · rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact shiftedReturn_clear s b i
    · exact returnBridge_clear s b
  · rcases he with ⟨rfl,rfl⟩
    exact shiftedReturn_clear s b i

theorem lo_source_clear (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedLoTail false s b) :
    Clear (nativeLoTile false s b q t) := by
  have hn : Clear t := by
    simp only [shiftedLoTail,Bool.false_eq_true,↓reduceIte,evenLoTail,
      List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,
      or_false,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals
      intro d l hl
      simp only [tile2] at hl
      split_ifs at hl <;> cases hl
      all_goals simp_all [Safe,xm,xp,zp,zm]
  intro d l hl
  unfold nativeLoTile at hl
  split_ifs at hl <;> first
    | (cases hl; trivial)
    | exact wrap_clear s t hn d l hl

theorem marker_clear (s : State) (i : Fin 90) :
    Clear (markerTile false s i) := by
  intro d l hl
  unfold markerTile markerIncoming markerOutgoing at hl
  split_ifs at hl <;> cases hl <;> trivial

theorem guide_clear (s : State) (b : Bool) (q : Position 3) (i : Fin 63) :
    Clear (firstGuideTile false s b q (guideTile false (step s b).2 i)) := by
  intro d l hl
  unfold firstGuideTile guideTile at hl
  split_ifs at hl <;> cases hl <;> trivial

theorem fork_clear (s : State) (b : Bool) : Clear (forkTile false s b) := by
  intro d l hl
  unfold forkTile at hl
  split_ifs at hl <;> cases hl
  all_goals simp_all [Safe,xm,zp,yp,zm,ym]

theorem native_cases (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ Q6StructuralEvenStation.native s b) :
    (∃ r : Role, t = reader s b r) ∨ Clear t := by
  simp only [Q6StructuralEvenStation.native,List.mem_append,or_assoc] at h
  rcases h with h | h | h | h | h
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp h
    cases he
    exact Or.inl ⟨r,rfl⟩
  · exact Or.inr (store_clear s b q t h)
  · split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact Or.inr (double_clear s b i)
    · simp only [List.not_mem_nil] at h
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact Or.inr (return_source_clear s b q0 t0 hm)
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
    cases he
    exact Or.inr (lo_source_clear s b q0 t0 hm)

theorem spelled_clean (t : PhysicalTile 3 Label) (ht : Clear t) :
    Clean (spellTile t) := by
  constructor
  · intro q hf
    have hh := ht zm (.north (.lo false q 3)) ((spell_face_iff _ _ _).mp hf)
    exact hh rfl
  · intro k hf
    have hh := ht ym (.resetStart false k) ((spell_face_iff _ _ _).mp hf)
    exact hh rfl

theorem reset_prefix (k : ResetKey) :
    ∃ suffix, evenSpell (.resetStart false k) = "c43-r1-reset-start[" ++ suffix :=
  pre_app _ (pre_app _ (pre_app _ (pre_app _ (self_pre _))))

theorem detour_clean (i : Fin Q6StructuralEvenStation.detour.length) :
    Clean (Q6StructuralEvenStation.detourTile i) := by
  have reject (d : Direction 3) (l : Label)
      (hpre : (∃ suffix, evenSpell l = "c43-r1-north[" ++ suffix) ∨
        (∃ suffix, evenSpell l = "c43-r1-reset-start[" ++ suffix))
      (hspell : evenSpell l = labelSpell l) :
      Q6StructuralEvenStation.detourTile i d ≠ some (evenSpell l) := by
    intro hf
    rcases detour_face i d _ hf with h | h | ⟨j,h⟩
    · exact labelSpell_ne_backwriteIn l (hspell.symm.trans h)
    · exact labelSpell_ne_backwriteResume l (hspell.symm.trans h)
    · rcases hpre with ⟨r,hr⟩ | ⟨r,hr⟩
      all_goals
        rw [hr] at h
        have hc := congrArg (fun a : String => a.toList[7]?) h
        dsimp only [Q6StructuralEvenStation.backwriteEdge] at hc
        simp only [String.append_assoc] at hc
        rw [OddStationPrivateExclusion.prefix_char _ _ 7 (by decide),
          OddStationPrivateExclusion.prefix_char _ _ 7 (by decide)] at hc
        exact absurd hc (by decide)
  constructor
  · intro q
    have hpre : ∃ suffix,
        evenSpell (.north (.lo false q 3)) = "c43-r1-north[" ++ suffix := by
      change ∃ suffix,
        northPortSpell (.lo false q 3) = "c43-r1-north[" ++ suffix
      exact north_prefix (.lo false q 3)
    exact reject zm (.north (.lo false q 3)) (Or.inl hpre) rfl
  · intro k
    exact reject ym (.resetStart false k) (Or.inr (reset_prefix k)) rfl

theorem station_cases (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String)
    (h : (q,t) ∈ Q6StructuralEvenStation.stationPiece s b) :
    (∃ r : Role, t = spellTile (reader s b r)) ∨ Clean t := by
  simp only [Q6StructuralEvenStation.stationPiece,List.mem_append,or_assoc] at h
  rcases h with h | h | h
  · obtain ⟨⟨q0,t0⟩,hsource,he⟩ := List.mem_map.mp h
    cases he
    rcases List.mem_append.mp hsource with hn | hn
    · rcases native_cases s b q0 t0 hn with ⟨r,rfl⟩ | hc
      · exact Or.inl ⟨r,rfl⟩
      · exact Or.inr (spelled_clean t0 hc)
    · split_ifs at hn
      · obtain ⟨i,hi,he⟩ := List.mem_map.mp hn
        cases he
        exact Or.inr (spelled_clean _ (marker_clear (step s b).2 i))
      · simp only [List.not_mem_nil] at hn
  · split_ifs at h
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      cases he
      exact Or.inr (detour_clean i)
    · simp only [List.not_mem_nil] at h
  · obtain ⟨⟨q0,t0⟩,hsource,he⟩ := List.mem_map.mp h
    cases he
    right
    apply spelled_clean
    rcases List.mem_append.mp hsource with hg | hf
    · obtain ⟨⟨q1,t1⟩,hm,he⟩ := List.mem_map.mp hg
      obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
      cases he0
      cases he
      exact guide_clear s b _ i
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
      cases hf
      exact fork_clear s b

theorem family_cases (t : PhysicalTile 3 String)
    (ht : t ∈ Q6StructuralEvenStation.family.stock) :
    (∃ s b r, t = spellTile (reader s b r)) ∨ Clean t := by
  obtain ⟨s,b,j,hj,he⟩ := (Q6StructuralEvenRoute.mem_family_iff t).mp ht
  have hm : (route s b)[j] ∈ route s b := List.getElem_mem hj
  rcases station_cases s b ((route s b)[j]).1 ((route s b)[j]).2 hm with ⟨r,hr⟩ | hc
  · exact Or.inl ⟨s,b,r,he.symm.trans hr⟩
  · exact Or.inr (he ▸ hc)

theorem reader_launch (s q : State) (b : Bool) (r : Role)
    (hf : reader s b r zm = some (.north (.lo false q 3))) :
    s = q ∧ r = .lu := by
  by_cases hh : s = .head
  · subst s
    cases r <;> cases b <;>
      simp [Q6StructuralEvenStation.reader,readerTile,rawTile,hasTail,
        xp,xm,yp,ym,zp,zm] at hf ⊢
    all_goals exact hf
  · cases r <;> cases b <;> cases ht : hasTail s <;>
      simp [Q6StructuralEvenStation.reader,readerTile,rawTile,hh,ht,
        xp,xm,yp,ym,zp,zm] at hf ⊢
    all_goals exact hf

theorem reader_no_reset (s : State) (b : Bool) (r : Role) (k : ResetKey) :
    reader s b r ym ≠ some (.resetStart false k) := by
  intro hf
  by_cases hh : s = .head
  · subst s
    cases r <;> cases b <;>
      simp [Q6StructuralEvenStation.reader,readerTile,rawTile,hasTail,
        xp,xm,yp,ym,zp,zm] at hf
  · cases r <;> cases b <;> cases ht : hasTail s <;>
      simp [Q6StructuralEvenStation.reader,readerTile,rawTile,hh,ht,
        xp,xm,yp,ym,zp,zm] at hf

theorem reader_lu_bit (s : State) (b : Bool) :
    reader s b .lu = reader s false .lu := rfl

theorem launch_receiver (q : State) (t : PhysicalTile 3 String)
    (ht : t ∈ Q6StructuralEvenStation.family.stock)
    (hf : t zm = some (evenSpell (.north (.lo false q 3)))) :
    t = spellTile (reader q false .lu) := by
  rcases family_cases t ht with ⟨s,b,r,rfl⟩ | hc
  · obtain ⟨rfl,rfl⟩ := reader_launch s q b r ((spell_face_iff _ _ _).mp hf)
    rw [reader_lu_bit]
  · exact (hc.1 q hf).elim

theorem reset_no_receiver (k : ResetKey) (t : PhysicalTile 3 String)
    (ht : t ∈ Q6StructuralEvenStation.family.stock) :
    t ym ≠ some (evenSpell (.resetStart false k)) := by
  intro hf
  rcases family_cases t ht with ⟨s,b,r,rfl⟩ | hc
  · exact reader_no_reset s b r k ((spell_face_iff _ _ _).mp hf)
  · exact hc.2 k hf

end Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Fork

namespace Tile.Section4.Round3.R5StarQ6EvenTailReceivers.Fork

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader
open Q6StructuralStation (forkTile resetKey)
open Q6StructuralEvenStation (reader spellTile evenSpell)
open Q6StructuralEvenRoute
open Q6StructuralSpelling
open OwnedFrame (turnJ turnJ_opp tile_face)
open P5TOwnStrings (HeadIn Sep not_headIn_of_sep)
open R5StarQ6EvenStationHeads (EvenNs doneE)
open R5StarQ6EvenStoreReceivers (pre_app self_pre north_prefix)
open R5StarQ6EvenTailReceivers.NativeFibre.Fork

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory P5SeamRepair.r5InventorySeam

def tile (s : State) (b : Bool) : PhysicalTile 3 String :=
  spellTile (forkTile false s b)

def nextTile (s : State) (b : Bool) : PhysicalTile 3 String :=
  spellTile (reader (step s b).2 false .lu)

def firstReset : Q6StructuralStitch.StitchRole :=
  .workingReset .tail ⟨0,P5TRouteChainReceiver.reset_length_pos .tail⟩

theorem fork_segment (s : State) (b : Bool) :
    seg s b .fork = [(pos 31 1 0,tile s b)] := rfl

theorem fork_length (s : State) (b : Bool) : (seg s b .fork).length = 1 := rfl

theorem cell_fork (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .fork).length) :
    i = 0 ∧ cell s b (segStart s b .fork+i) = (pos 31 1 0,tile s b) := by
  have hi0 : i = 0 := by rw [fork_length] at hi; omega
  subst i
  refine ⟨rfl,?_⟩
  rw [cell_seg s b .fork 0 hi]
  rfl

theorem tile_mem (s : State) (b : Bool) :
    tile s b ∈ Q6StructuralEvenStation.family.stock := by
  have hi : 0 < (seg s b .fork).length := by rw [fork_length]; omega
  have hm := cell_mem s b (segStart s b .fork+0)
    (segStart_le s b .fork 0 hi)
  rw [(cell_fork s b 0 hi).2] at hm
  exact hm

theorem input_face (s : State) (b : Bool) :
    tile s b xm = some (evenSpell (.guide false (step s b).2 .fork)) := by
  change (forkTile false s b xm).map evenSpell = _
  rw [Q6StructuralStation.fork_guide_bond]
  rfl

theorem launch_face (s : State) (b : Bool) :
    tile s b zp = some (evenSpell (.north (.lo false (step s b).2 3))) := by
  change (forkTile false s b zp).map evenSpell = _
  have hf : forkTile false s b zp = some (.north (.lo false (step s b).2 3)) := by
    simp [forkTile,xp,xm,yp,ym,zp,zm]
  rw [hf]
  rfl

theorem reset_face (s : State) (b : Bool) :
    tile s b yp = some (evenSpell (.resetStart false (resetKey (step s b).2))) := by
  change (forkTile false s b yp).map evenSpell = _
  have hf : forkTile false s b yp = some (.resetStart false (resetKey (step s b).2)) := by
    simp [forkTile,xp,xm,yp,ym,zp,zm]
  rw [hf]
  rfl

theorem tile_support (s : State) (b : Bool) (d : Direction 3)
    (hf : tile s b d ≠ none) : d = xm ∨ d = zp ∨ d = yp := by
  have hr : forkTile false s b d ≠ none := by
    intro h
    apply hf
    change (forkTile false s b d).map evenSpell = none
    rw [h]
    rfl
  unfold forkTile at hr
  split_ifs at hr with hm hz hy
  · exact Or.inl hm
  · exact Or.inr (Or.inl hz)
  · exact Or.inr (Or.inr hy)
  · exact (hr rfl).elim

theorem launch_evenNs (s : State) (b : Bool) :
    EvenNs (evenSpell (.north (.lo false (step s b).2 3))) := by
  rcases R5StarQ6EvenStationHeads.station_label _ (tile_mem s b) zp _
    (launch_face s b) with ⟨n,he⟩ | h
  · have typed : (.north (.lo false (step s b).2 3) : Label) =
        .north (.lo false .head n) := evenSpell_injective he
    have hstate : (step s b).2 = .head :=
      Option.some.inj
        (congrArg
          (fun l : Label =>
            match l with
            | .north (.lo _ q _) => some q
            | _ => none)
          typed)
    exact (OwnedFrame.step_ne_head s b hstate).elim
  · exact h

theorem reset_evenNs (s : State) (b : Bool) :
    EvenNs (evenSpell (.resetStart false (resetKey (step s b).2))) := by
  rcases R5StarQ6EvenStationHeads.station_label _ (tile_mem s b) yp _
    (reset_face s b) with ⟨n,he⟩ | h
  · have typed : (.resetStart false (resetKey (step s b).2) : Label) =
        .north (.lo false .head n) := evenSpell_injective he
    cases typed
  · exact h

theorem launch_not_done (q : State) :
    ¬HeadIn [doneE] (evenSpell (.north (.lo false q 3))) := by
  obtain ⟨r,hr⟩ := north_prefix (.lo false q 3)
  rw [show evenSpell (.north (.lo false q 3)) = northPortSpell (.lo false q 3) from rfl,hr]
  exact not_headIn_of_sep (by dsimp only [doneE]; decide)

theorem dormant_prefix (q : State) :
    ∃ r, evenSpell (.resetStart false (.dormant q)) =
      "c43-r1-reset-start[e,dormant-" ++ r := by
  have h : ("c43-r1-reset-start[" ++ "e" ++ "," ++ "dormant-") =
      "c43-r1-reset-start[e,dormant-" := by decide
  change ∃ r, ("c43-r1-reset-start[" ++ "e" ++ "," ++ ("dormant-" ++ sourceName q) ++ "]") =
    "c43-r1-reset-start[e,dormant-" ++ r
  refine ⟨sourceName q ++ "]",?_⟩
  rw [← h]
  simp only [String.append_assoc]

theorem dormant_not_done (q : State) :
    ¬HeadIn [doneE] (evenSpell (.resetStart false (.dormant q))) := by
  obtain ⟨r,hr⟩ := dormant_prefix q
  rw [hr]
  exact not_headIn_of_sep (by dsimp only [doneE]; decide)

theorem launch_not_head (q : State) :
    evenSpell (.north (.lo false q 3)) ≠ R5StarOrientationHeads.outputLabel false := by
  intro he
  have typed : (.north (.lo false q 3) : Label) = .north (.ln false .head 0) :=
    evenSpell_injective he
  cases typed

theorem reset_not_head (k : ResetKey) :
    evenSpell (.resetStart false k) ≠ R5StarOrientationHeads.outputLabel false := by
  intro he
  have typed : (.resetStart false k : Label) = .north (.ln false .head 0) :=
    evenSpell_injective he
  cases typed

/-- The retained seal has only interior seal ports; its old reset entry was
removed with the discarded cap prefix. -/
theorem retained_seal_no_reset (t : PhysicalTile 3 String)
    (ht : t ∈ R5Q6Lo3Q6EStructural.sealFamily.stock) (d : Direction 3) :
    t d ≠ some Q6StructuralStitch.resetEntry := by
  intro hf
  obtain ⟨r,rfl⟩ := Family.mem_stock.mp ht
  let r0 : R5Q6Lo3Q6EStructural.SealRole := r
  have hmap :
      (Q6StructuralSealLN.typedFaces (R5StarQ6ESealContact.emb r0) d).map
        R5Q6Lo3Q6EStructural.sealSpell = some Q6StructuralStitch.resetEntry :=
    (R5StarQ6ESealContact.sealTile_apply r0 d).symm.trans hf
  obtain ⟨p,hp,he⟩ := Option.map_eq_some_iff.mp hmap
  have hw : P5TRouteChainTyped.TW (R5StarQ6ESealContact.cr r0) d =
      some (P5TRouteChainTyped.sealW p) :=
    (R5StarQ6ESealContact.tw_eq r0 d).symm.trans
      (congrArg (Option.map P5TRouteChainTyped.sealW) hp)
  have hs : R5StarQ6ESealContact.SealPort p := by
    rcases P5TRouteChainTyped.ioT_cases _ _ _ d _ hw with ⟨_,hl⟩ | ho
    · change R5StarQ6ESealContact.IsSealW (P5TRouteChainTyped.sealW p)
      exact hl.symm ▸ R5StarQ6ESealContact.in_sealW r0
    · exact (R5StarQ6ESealContact.out_sealW r0 ho).1
  have hc : R5StarQ6ESealContact.SealCls Q6StructuralStitch.resetEntry :=
    he ▸ R5StarQ6ESealContact.seal_cls hs
  exact R5StarQ6ESealContact.not_seal_reset hc

theorem stitch_reset_receiver (t : PhysicalTile 3 String)
    (ht : t ∈ Q6StructuralStitch.family.stock)
    (hf : t ym = some Q6StructuralStitch.resetEntry) :
    t = Q6StructuralStitch.faces firstReset := by
  obtain ⟨r,rfl,_⟩ :=
    (Q6StructuralStitch.mem_fibre_iff ym Q6StructuralStitch.resetEntry t).mp
      (Family.mem_fibre.mpr ⟨ht,hf⟩)
  change Q6StructuralStitch.faces r ym = some _ at hf
  cases hc : R5StarQ6EvenWire.toChain r with
  | none =>
    cases r with
    | capReentry =>
      change Q6StructuralStitch.capReentry ym = some _ at hf
      have hn : Q6StructuralStitch.capReentry ym = none := rfl
      rw [hn] at hf
      cases hf
    | _ => cases hc
  | some c =>
    rw [R5StarQ6EvenWire.faces_eq r c hc] at hf ⊢
    change (P5TRouteChainTyped.TW c ym).map R5StarQ6EvenWire.spellE =
      some (R5StarQ6EvenWire.spellE .resetEntry) at hf
    obtain ⟨w,hw,he⟩ := Option.map_eq_some_iff.mp hf
    have hwe : w = .resetEntry := R5StarQ6EvenWire.spellE_injective he
    subst w
    let n := P5TRouteChainReceiver.resetSerialNode .tail
      ⟨0,P5TRouteChainReceiver.reset_length_pos .tail⟩
    have hn : P5TRouteChainReceiver.recv .resetEntry = some n := rfl
    have hdir : P5TRouteChainReceiver.nodeInF n = ym := rfl
    have hface : P5TRouteChainReceiver.nodeTile (.role c)
        (P5TRouteChainReceiver.nodeInF n) =
        some (P5TRouteChainWire.spellW .resetEntry) := by
      rw [hdir]
      change G1P5ChainStock.faces c ym = _
      rw [P5TRouteChainTyped.faces_eq]
      change (P5TRouteChainTyped.TW c ym).map P5TRouteChainWire.spellW = _
      rw [hw]
      rfl
    have heq := P5TRouteChainReceiver.node_eq_of_receiver_face hn hface
    have hc' : c = .inl (.inl ⟨.tail,
        ⟨0,P5TRouteChainReceiver.reset_length_pos .tail⟩⟩) :=
      P5TRouteChainReceiver.Node.role.inj heq
    subst c
    exact (R5StarQ6EvenWire.faces_eq firstReset _ rfl).symm

theorem firstReset_input :
    R5StarQ6EStitchContact.roleIn firstReset = ym := rfl

/-- Every actual fork launch receives the original next-state LU, including
the LU of State.done; no terminal-state restriction is imposed. -/
theorem launch_output_receiver (turn : Fin 4) (s : State) (b : Bool)
    (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn zp).opposite =
      some (FrozenFrames.label turn (evenSpell (.north (.lo false (step s b).2 3))))) :
    u = FrozenFrames.tile turn (nextTile s b) := by
  have hf' : u (turnJ turn zm) =
      some (FrozenFrames.label turn (evenSpell (.north (.lo false (step s b).2 3)))) := by
    calc
      u (turnJ turn zm) = u (turnJ turn zp).opposite := by
        simpa only [show zp.opposite = zm from rfl] using
          congrArg u (turnJ_opp turn zp)
      _ = some (FrozenFrames.label turn
        (evenSpell (.north (.lo false (step s b).2 3)))) := hf
  rcases R5StarQ6EvenStationOwnership.star_owned turn _ (tile_mem s b) zp _
    (launch_face s b) (launch_evenNs s b) zm u hu hf' with
    ⟨y,hy,he⟩ | ⟨hdone,_⟩ | ⟨_,_,hhead⟩
  · obtain ⟨hmem,hrecv⟩ := Family.mem_fibre.mp hy
    exact he.trans (congrArg (FrozenFrames.tile turn)
      (NativeFibre.Fork.launch_receiver (step s b).2 y hmem hrecv))
  · exact (launch_not_done (step s b).2 hdone).elim
  · exact (launch_not_head (step s b).2 hhead).elim

/-- A positive reset receiver exists only for the authentic completed state,
and is exactly the first committed Q6ESTITCH working-reset source. -/
theorem reset_output_receiver (turn : Fin 4) (s : State) (b : Bool)
    (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn yp).opposite =
      some (FrozenFrames.label turn (evenSpell (.resetStart false (resetKey (step s b).2))))) :
    (step s b).2 = .done ∧
      u = R5StarOrientationEvenSplice.tileRaw (.stitch turn firstReset) := by
  have hf' : u (turnJ turn ym) =
      some (FrozenFrames.label turn (evenSpell (.resetStart false (resetKey (step s b).2)))) := by
    calc
      u (turnJ turn ym) = u (turnJ turn yp).opposite := by
        simpa only [show yp.opposite = ym from rfl] using
          congrArg u (turnJ_opp turn yp)
      _ = some (FrozenFrames.label turn
        (evenSpell (.resetStart false (resetKey (step s b).2)))) := hf
  rcases R5StarQ6EvenStationOwnership.star_owned turn _ (tile_mem s b) yp _
    (reset_face s b) (reset_evenNs s b) ym u hu hf' with
    ⟨y,hy,he⟩ | ⟨hdone,howner⟩ | ⟨_,_,hhead⟩
  · obtain ⟨hmem,hrecv⟩ := Family.mem_fibre.mp hy
    exact (NativeFibre.Fork.reset_no_receiver (resetKey (step s b).2) y hmem hrecv).elim
  · have hq : (step s b).2 = .done := by
      by_contra hq
      rw [resetKey,if_neg hq] at hdone
      exact dormant_not_done _ hdone
    refine ⟨hq,?_⟩
    have hk : resetKey (step s b).2 = .complete := by rw [resetKey,if_pos hq]
    rw [hk] at howner
    rcases howner with ⟨y,hy,he⟩ | ⟨y,hy,he⟩
    · obtain ⟨hmem,hrecv⟩ := Family.mem_fibre.mp hy
      have htile := stitch_reset_receiver y hmem hrecv
      exact he.trans (congrArg (FrozenFrames.tile turn) htile)
    · obtain ⟨hmem,hrecv⟩ := Family.mem_fibre.mp hy
      exact (retained_seal_no_reset y hmem ym hrecv).elim
  · exact (reset_not_head _ hhead).elim

/-- Original fork contact law. Its external direct child belongs to the
committed even-splice block; the launch child is an even-core LU. -/
theorem positive_contact (turn : Fin 4) (s : State) (b : Bool)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength R5Platform.glue.interactionLaw
      (FrozenFrames.tile turn (tile s b)) u e) :
    e = turnJ turn xm ∨
    (u = FrozenFrames.tile turn (nextTile s b) ∧ e.opposite = turnJ turn zm) ∨
    ((step s b).2 = .done ∧
      ∃ s' : R5StarOrientationEvenSplice.Src,
        R5StarOrientationEvenSplice.tileRaw s' = u ∧
        e.opposite = R5StarOrientationEvenSplice.input s') := by
  obtain ⟨d,rfl⟩ : ∃ d,e=turnJ turn d := ⟨(turnJ turn).symm e,by simp⟩
  obtain ⟨l,hs,hr⟩ := R5StarOrientationProjection.positive_faces _ _ _ hp
  have hs' : tile s b d ≠ none := by
    intro hn
    rw [tile_face,hn] at hs
    cases hs
  rcases tile_support s b d hs' with hm | hz | hy
  · exact Or.inl (congrArg (turnJ turn) hm)
  · subst d
    have hsource : FrozenFrames.tile turn (tile s b) (turnJ turn zp) =
        some (FrozenFrames.label turn (evenSpell (.north (.lo false (step s b).2 3)))) := by
      rw [tile_face,launch_face]
      rfl
    have he := Option.some.inj (hs.symm.trans hsource)
    refine Or.inr (Or.inl ⟨launch_output_receiver turn s b u hu
      (hr.trans (congrArg some he)),?_⟩)
    rw [←turnJ_opp]
    rfl
  · subst d
    have hsource : FrozenFrames.tile turn (tile s b) (turnJ turn yp) =
        some (FrozenFrames.label turn (evenSpell (.resetStart false (resetKey (step s b).2)))) := by
      rw [tile_face,reset_face]
      rfl
    have he := Option.some.inj (hs.symm.trans hsource)
    obtain ⟨hq,htile⟩ := reset_output_receiver turn s b u hu (hr.trans (congrArg some he))
    refine Or.inr (Or.inr ⟨hq,.stitch turn firstReset,htile.symm,?_⟩)
    change (turnJ turn yp).opposite = turnJ turn (R5StarQ6EStitchContact.roleIn firstReset)
    rw [firstReset_input,←turnJ_opp]
    rfl

/-- The entire original singleton FORK segment, indexed by its actual ordinal. -/
theorem fork_positive_contact (turn : Fin 4) (s : State) (b : Bool)
    (i : Nat) (hi : i < (seg s b .fork).length)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength R5Platform.glue.interactionLaw
      (FrozenFrames.tile turn (cell s b (segStart s b .fork+i)).2) u e) :
    e = turnJ turn xm ∨
    (u = FrozenFrames.tile turn (nextTile s b) ∧ e.opposite = turnJ turn zm) ∨
    ((step s b).2 = .done ∧
      ∃ s' : R5StarOrientationEvenSplice.Src,
        R5StarOrientationEvenSplice.tileRaw s' = u ∧
        e.opposite = R5StarOrientationEvenSplice.input s') := by
  rw [(cell_fork s b i hi).2] at hp
  exact positive_contact turn s b u e hu hp

end Tile.Section4.Round3.R5StarQ6EvenTailReceivers.Fork

namespace Tile.Section4.Round3.R5StarQ6EvenTailReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader
open Q6StructuralEvenStation (evenSpell)
open Q6StructuralEvenRoute
open OwnedFrame (turnJ)

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory P5SeamRepair.r5InventorySeam

/-- Complete source and face data for every original FORK ordinal. -/
theorem fork_source_spec (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .fork).length) :
    i = 0 ∧
    cell s b (segStart s b .fork + i) = (pos 31 1 0, Fork.tile s b) ∧
    inDir s b (segStart s b .fork + i) = xm ∧
    (cell s b (segStart s b .fork + i)).2 xm =
      some (evenSpell (.guide false (step s b).2 .fork)) ∧
    (cell s b (segStart s b .fork + i)).2 zp =
      some (evenSpell (.north (.lo false (step s b).2 3))) ∧
    (cell s b (segStart s b .fork + i)).2 yp =
      some (evenSpell (.resetStart false (Q6StructuralStation.resetKey (step s b).2))) := by
  obtain ⟨hi0,hcell⟩ := Fork.cell_fork s b i hi
  refine ⟨hi0,hcell,?_,?_,?_,?_⟩
  · rw [hi0,Nat.add_zero]
    exact NativeGeometry.Guide.fork_inDir s b
  · rw [hcell]
    exact Fork.input_face s b
  · rw [hcell]
    exact Fork.launch_face s b
  · rw [hcell]
    exact Fork.reset_face s b

/-- Whole-star launch receiver stated using the actual original FORK cell. -/
theorem fork_launch_output_receiver (turn : Fin 4) (s : State) (b : Bool)
    (i : Nat) (hi : i < (seg s b .fork).length)
    (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn zp).opposite =
      ((cell s b (segStart s b .fork + i)).2 zp).map (FrozenFrames.label turn)) :
    u = FrozenFrames.tile turn (Fork.nextTile s b) := by
  rw [(Fork.cell_fork s b i hi).2] at hf
  have hf' : u (turnJ turn zp).opposite =
      some (FrozenFrames.label turn (evenSpell (.north (.lo false (step s b).2 3)))) := by
    simpa only [Fork.launch_face,Option.map_some] using hf
  exact Fork.launch_output_receiver turn s b u hu hf'

/-- Whole-star reset receiver, with the completed state derived from the contact. -/
theorem fork_reset_output_receiver (turn : Fin 4) (s : State) (b : Bool)
    (i : Nat) (hi : i < (seg s b .fork).length)
    (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn yp).opposite =
      ((cell s b (segStart s b .fork + i)).2 yp).map (FrozenFrames.label turn)) :
    (step s b).2 = .done ∧
      u = R5StarOrientationEvenSplice.tileRaw (.stitch turn Fork.firstReset) := by
  rw [(Fork.cell_fork s b i hi).2] at hf
  have hf' : u (turnJ turn yp).opposite =
      some (FrozenFrames.label turn
        (evenSpell (.resetStart false (Q6StructuralStation.resetKey (step s b).2)))) := by
    simpa only [Fork.reset_face,Option.map_some] using hf
  exact Fork.reset_output_receiver turn s b u hu hf'

/-- The full FORK contact split uses the original occurrence's chronological
input and names the completed-reset child by its committed block source. -/
theorem fork_positive_contact (turn : Fin 4) (s : State) (b : Bool)
    (i : Nat) (hi : i < (seg s b .fork).length)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength R5Platform.glue.interactionLaw
      (FrozenFrames.tile turn (cell s b (segStart s b .fork + i)).2) u e) :
    e = turnJ turn (inDir s b (segStart s b .fork + i)) ∨
    (u = FrozenFrames.tile turn (Fork.nextTile s b) ∧ e.opposite = turnJ turn zm) ∨
    ((step s b).2 = .done ∧
      ∃ s' : R5StarOrientationEvenSplice.Src,
        R5StarOrientationEvenSplice.tileRaw s' = u ∧
        e.opposite = R5StarOrientationEvenSplice.input s') := by
  have hin : inDir s b (segStart s b .fork + i) = xm := by
    rw [(Fork.cell_fork s b i hi).1,Nat.add_zero]
    exact NativeGeometry.Guide.fork_inDir s b
  simpa only [hin] using Fork.fork_positive_contact turn s b i hi u e hu hp

end Tile.Section4.Round3.R5StarQ6EvenTailReceivers

namespace Tile.Section4.Round3.R5StarQ6EvenTailReceivers.Handoff

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open OwnedFrame (turnJ)

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory P5SeamRepair.r5InventorySeam

/-- The committed stitch path includes its receiving retained-seal cap
as an actual source of the same even-splice block. -/
theorem stitch_positive_contact
    (turn : Fin 4) (r : Q6StructuralStitch.StitchRole)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength R5Platform.glue.interactionLaw
      (R5StarOrientationEvenSplice.tileRaw (.stitch turn r)) u e) :
    e = R5StarOrientationEvenSplice.input (.stitch turn r) ∨
      ∃ s' : R5StarOrientationEvenSplice.Src,
        R5StarOrientationEvenSplice.tileRaw s' = u ∧
        e.opposite = R5StarOrientationEvenSplice.input s' :=
  R5StarOrientationEvenSplice.stitch_case turn r u e hu hp

/-- The retained even seal's external positive contact is represented by
the exact committed ORIGIN seal source. -/
theorem retained_seal_positive_contact
    (turn : Fin 4) (r : R5Q6Lo3Q6EStructural.SealRole)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength R5Platform.glue.interactionLaw
      (R5StarOrientationEvenSplice.tileRaw (.eseal turn r)) u e) :
    e = R5StarOrientationEvenSplice.input (.eseal turn r) ∨
    (∃ s' : R5StarOrientationEvenSplice.Src,
      R5StarOrientationEvenSplice.tileRaw s' = u ∧
      e.opposite = R5StarOrientationEvenSplice.input s') ∨
    (∃ s' : R5StarOrientationOrigin.Src,
      R5StarOrientationOrigin.tileRaw s' = u ∧
      e.opposite = R5StarOrientationOrigin.input s') := by
  rcases R5StarOrientationEvenSplice.seal_case turn r u e hu hp with
    (hin | hchild) | ⟨htile,hdir⟩
  · exact Or.inl hin
  · exact Or.inr (Or.inl hchild)
  · have hm : FamilyOriginE.rotate turn FamilyOriginE.seal0 ∈
        DelayDepositRepairStock.starInventory.stock := by
      rw [← htile]
      exact hu
    refine Or.inr (Or.inr ⟨.seal turn hm, htile.symm, ?_⟩)
    exact hdir

/-- Conversion of an independently established ordinary PROBE station child
to its committed block source. The even tail laws above do not need this premise. -/
theorem probe_station_child (turn : Fin 4) (u : PhysicalTile 3 String)
    (e : Direction 3)
    (h : R5StarProbeContact.StationChild turn u e.opposite) :
    ∃ s' : R5StarOrientationProbe.Src,
      R5StarOrientationProbe.tileRaw s' = u ∧
      e.opposite = R5StarOrientationProbe.input s' :=
  R5StarOrientationProbe.station_child h

end Tile.Section4.Round3.R5StarQ6EvenTailReceivers.Handoff

#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.detour_output_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.detour_positive_contact
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.guide_output_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.guide_positive_contact
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.fork_positive_contact
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.Handoff.retained_seal_positive_contact

#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Detour.edge_injective
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Detour.in_ne_edge
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Detour.resume_ne_edge
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Detour.evenLabel_ne_edge
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Detour.typed_ne_edge
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Detour.resume_face
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Detour.resume_zm_none
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Detour.source_good
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Detour.segments_good
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Detour.segments_apart
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Detour.source_points
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Detour.extended_source
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Detour.extended_chain
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Detour.extended_nodup
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Detour.points_last
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Detour.last_point
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Detour.detour_last_position
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Detour.final_toward
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Detour.input_ne_output
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Detour.tile_eq
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Detour.input_face
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Detour.output_face
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Detour.support
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Detour.next_geometry
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Detour.final_geometry
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Detour.predecessor_geometry
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Detour.trigger_not_tail
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Detour.segment_length
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Detour.trigger_of_ordinal
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Detour.cell_detour
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Detour.guide_length
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Detour.cell_guide_first
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Detour.guide_start
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Detour.cell_after
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Detour.detour_adjacent
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Detour.detour_outDir
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Detour.lo_length
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Detour.detour_start
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Detour.last_lo_position
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Detour.before_position
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Detour.detour_inDir
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Detour.station_edge_source
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Detour.family_edge_source
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Detour.edge_receiver_index
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Detour.family_edge_unique
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Guide.position_zero
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Guide.position_injective
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Guide.nonzero_position
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Guide.raw_input_ne_output
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Guide.output_zero
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Guide.raw_input_zero
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Guide.output_last
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Guide.position_last
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Guide.nonzero_tile
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Guide.tile_pair
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Guide.input_ne_output
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Guide.input_face
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Guide.output_face
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Guide.support
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Guide.successor_input_direction
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Guide.successor_face
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Guide.adjacent
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Guide.length
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Guide.cell_role
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Guide.fork_start
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Guide.cell_fork
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Guide.cell_next
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Guide.role_outDir
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Guide.role_Adjacent
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Guide.role_inDir_succ
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Guide.role_mem
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Guide.spelled_output
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Guide.next_bound
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Guide.first_inDir
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Guide.role_inDir
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeGeometry.Guide.fork_inDir
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Guide.query_key
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Guide.noKey_contra
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Guide.station_source
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Guide.family_source
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Guide.detour_no_guide
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Guide.family_query_unique
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Guide.trigger_unique
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Guide.guide_resume_shape
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Guide.family_resume_unique
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.Guide.query_evenNs
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.Guide.query_prefix
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.Guide.query_not_done
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.Guide.query_not_head
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.Guide.output_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.Guide.positive_contact_explicit
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.guide_source_spec
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.guide_output_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.guide_positive_contact
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.guide_last_output_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.guide_next_bound
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.guide_OutFibre
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.guide_Support
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.guide_stepOK
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Detour.family_output_unique
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.detour_role_mem
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.detour_query_evenNs
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.detour_query_not_done
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.detour_query_not_head
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.detour_role_output_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.detour_source_spec
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.detour_next_bound
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.detour_output_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.detour_positive_contact
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.detour_last_output_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Fork.wrap_clear
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Fork.store_clear
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Fork.double_clear
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Fork.shiftedReturn_clear
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Fork.returnBridge_clear
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Fork.nativeReturn_clear
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Fork.return_source_clear
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Fork.lo_source_clear
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Fork.marker_clear
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Fork.guide_clear
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Fork.fork_clear
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Fork.native_cases
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Fork.spelled_clean
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Fork.reset_prefix
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Fork.detour_clean
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Fork.station_cases
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Fork.family_cases
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Fork.reader_launch
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Fork.reader_no_reset
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Fork.reader_lu_bit
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Fork.launch_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.NativeFibre.Fork.reset_no_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.Fork.fork_segment
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.Fork.fork_length
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.Fork.cell_fork
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.Fork.tile_mem
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.Fork.input_face
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.Fork.launch_face
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.Fork.reset_face
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.Fork.tile_support
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.Fork.launch_evenNs
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.Fork.reset_evenNs
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.Fork.launch_not_done
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.Fork.dormant_prefix
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.Fork.dormant_not_done
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.Fork.launch_not_head
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.Fork.reset_not_head
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.Fork.retained_seal_no_reset
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.Fork.stitch_reset_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.Fork.firstReset_input
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.Fork.launch_output_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.Fork.reset_output_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.Fork.positive_contact
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.Fork.fork_positive_contact
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.fork_source_spec
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.fork_launch_output_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.fork_reset_output_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.fork_positive_contact
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.Handoff.stitch_positive_contact
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.Handoff.retained_seal_positive_contact
#print axioms Tile.Section4.Round3.R5StarQ6EvenTailReceivers.Handoff.probe_station_child
