/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarQ6EvenStoreReceivers
import Tile.Section4.Round3.Q6StructuralOddContinuation
import Tile.Section4.Round3.Q6StructuralPolylineAdjacency
import Tile.Section4.Round3.OwnedFrame
import Tile.Section4.Round3.Q6StructuralReturnLoTransition

/-!
# Whole-star receivers for the original even LO and MARKER segments

the source analysis repair of the the source analysis candidate for Lean 4.33 + Mathlib.
Source pin: xiangyazi24/tile, 4add288384c845ac24e698dcbf7491ff928e2a20.

The repair preserves the original public theorem statements. Dependent
segment lookups use optional getters or proof-transporting simplification;
typed face proofs expose their guards before rewriting. The local stock
transparency guard is present in both whole-star consumer scopes.

The final statements quantify over the original segment ordinal and the
actual repaired whole-star inventory. NativeGeometry proves the original
source and chronological geometry; NativeFibre proves exact native
receivers; the final consumers use the installed whole-star ownership
theorem and frozen frames.

A valid MARKER ordinal forces DETOUR to be empty. Its final successor is
the original patched GUIDE head. The trigger exit from LO is the genuine
entry into DETOUR.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.OutputLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralReader Q6StructuralSpelling
open Q6StructuralEvenStation (evenSpell spellTile)
open Q6StructuralEvenRoute (evenSpell_injective)
open P5TOwnStrings (HeadIn Sep not_headIn_of_sep)
open R5StarQ6EvenStationHeads (EvenNs doneE)
open R5StarQ6EvenStoreReceivers (pre_app self_pre north_prefix)

/-- An internal description of the actual output constructors. -/
inductive Good : Label → Prop
  | lo (q : State) (n : Nat) (hq : q ≠ .head) : Good (.north (.lo false q n))
  | wrappedLo (q : State) (n : Nat) : Good (.downDown (.north (.lo false q n)))
  | markIn (q : State) : Good (.markIn false q)
  | markEdge (q : State) (n : Nat) : Good (.markEdge false q n)
  | guide (q : State) : Good (.guide false q .entrance)
  | backwriteIn : Good .backwriteIn

theorem Good.even {l : Label} (h : Good l) : Q6eTypedEven.EvenL l := by
  cases h <;> first | exact rfl | exact True.intro

theorem Good.not_launch {l : Label} (h : Good l) (n : Nat) :
    l ≠ .north (.lo false .head n) := by
  intro he
  cases h with
  | lo q m hq => cases he; exact hq rfl
  | wrappedLo q m => cases he
  | markIn q => cases he
  | markEdge q m => cases he
  | guide q => cases he
  | backwriteIn => cases he

theorem Good.evenNs {l : Label} (h : Good l) : EvenNs (evenSpell l) := by
  rcases R5StarQ6EvenStationHeads.evenSpell_split l h.even with ⟨n, he⟩ | hn
  · exact (h.not_launch n he).elim
  · exact hn

private theorem not_done_of_prefix {p l : String}
    (hp : ∃ suffix, l = p ++ suffix) (hsep : Sep p [doneE]) :
    ¬ HeadIn [doneE] l := by
  obtain ⟨suffix, rfl⟩ := hp
  exact not_headIn_of_sep hsep

theorem Good.not_done {l : Label} (h : Good l) :
    ¬ HeadIn [doneE] (evenSpell l) := by
  cases h with
  | lo q n hq =>
    exact not_done_of_prefix (north_prefix (.lo false q n))
      (by dsimp only [doneE]; decide)
  | wrappedLo q n =>
    apply not_done_of_prefix (p := "z9-down[z9-down[")
    · exact ⟨northPortSpell (.lo false q n) ++ "]]", String.append_assoc⟩
    · dsimp only [doneE]
      decide
  | markIn q =>
    exact not_done_of_prefix
      (pre_app _ (pre_app _ (self_pre "c43-r1-Q6SEAL-mark[")))
      (by dsimp only [doneE]; decide)
  | markEdge q n =>
    exact not_done_of_prefix
      (pre_app _ (pre_app _ (pre_app _ (pre_app _
        (self_pre "c43-r1-edge[Q6SEAL,mark,")))))
      (by dsimp only [doneE]; decide)
  | guide q =>
    exact not_done_of_prefix
      (pre_app _ (pre_app _ (pre_app _ (pre_app _
        (self_pre "c43-r1-guide-in[")))))
      (by dsimp only [doneE]; decide)
  | backwriteIn =>
    exact not_done_of_prefix
      (self_pre Q6StructuralEvenStation.backwriteIn)
      (by dsimp only [Q6StructuralEvenStation.backwriteIn, doneE]; decide)

theorem Good.not_head {l : Label} (h : Good l) :
    evenSpell l ≠ R5StarOrientationHeads.outputLabel false := by
  intro he
  have typed : l = .north (.ln false .head 0) := evenSpell_injective he
  cases h <;> cases typed

end Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.OutputLabels

namespace Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader Q6StructuralStore
open Q6StructuralNativeReturn Q6StructuralStationShift Q6StructuralStation
open Q6StructuralEvenStation (evenSpell spellTile)
open Q6StructuralEvenRoute

abbrev lo_wrapped := R5StarQ6EvenStoreReceivers.NativeGeometry.wrapped

inductive LoRole where
  | first | middle | last
  deriving DecidableEq

def lo_ordinal : LoRole → Nat
  | .first => 0 | .middle => 1 | .last => 2

def lo_position : LoRole → Position 3
  | .first => pos 5 1 0 | .middle => pos 6 1 0 | .last => pos 7 1 0

def lo_inputPort (s : State) (b : Bool) (r : LoRole) : Label :=
  lo_wrapped s (.north (.lo false (step s b).2 (lo_ordinal r)))

def lo_output (s : State) (b : Bool) : LoRole → Direction 3
  | .first | .middle => xp
  | .last => if hasTail s || isTrigger s b then zm else xp

def lo_query (s : State) (b : Bool) : LoRole → Label
  | .first => lo_wrapped s (.north (.lo false (step s b).2 1))
  | .middle => lo_wrapped s (.north (.lo false (step s b).2 2))
  | .last => if hasTail s then .markIn false (step s b).2
      else if isTrigger s b then .backwriteIn
      else .guide false (step s b).2 .entrance

def lo_tile (s : State) (b : Bool) (r : LoRole) : PhysicalTile 3 Label :=
  tile2 xm (lo_inputPort s b r) (lo_output s b r) (lo_query s b r)

def lo_move (s : State) (b : Bool) (r : LoRole) : PhysicalMove 3 Label :=
  (lo_position r, lo_tile s b r)

def lo_spelledMove (s : State) (b : Bool) (r : LoRole) : PhysicalMove 3 String :=
  (lo_position r, spellTile (lo_tile s b r))

theorem lo_input_ne_output (s : State) (b : Bool) (r : LoRole) :
    xm ≠ lo_output s b r := by
  cases r <;> simp only [lo_output]
  all_goals first | exact (by decide) | (split_ifs <;> decide)

theorem lo_input_face (s : State) (b : Bool) (r : LoRole) :
    lo_tile s b r xm = some (lo_inputPort s b r) := by
  simp only [lo_tile, tile2, if_pos rfl, if_true]

theorem lo_output_face (s : State) (b : Bool) (r : LoRole) :
    lo_tile s b r (lo_output s b r) = some (lo_query s b r) := by
  simp only [lo_tile, tile2, if_neg (lo_input_ne_output s b r).symm,
    if_pos rfl, if_true]

theorem lo_tile_support (s : State) (b : Bool) (r : LoRole) (d : Direction 3)
    (h : lo_tile s b r d ≠ none) : d = xm ∨ d = lo_output s b r := by
  unfold lo_tile tile2 at h
  split_ifs at h with hi ho
  · exact Or.inl hi
  · exact Or.inr ho
  · exact (h rfl).elim

theorem lo_shift (w : Bool) (x : Int) :
    northShift (sourceStoreY w) (pos x 1 0) = pos x 1 0 := by
  cases w <;> rfl

theorem lo_native_first (s : State) (b : Bool) :
    nativeLoTile false s b (pos 5 1 0)
      (tile2 xm (.north (.lo false (step s b).2 0))
        xp (.north (.lo false (step s b).2 1))) = lo_tile s b .first := by
  have hp : pos 5 1 0 ≠ pos 7 1 0 := by
    intro he
    have hx := ((R5StarQ6EvenStoreReceivers.NativeGeometry.pos_eq_iff
      5 1 0 7 1 0).mp he).1
    omega
  simp only [nativeLoTile, hp, decide_false, Bool.false_and,
    Bool.false_eq_true, if_false]
  exact R5StarQ6EvenStoreReceivers.NativeGeometry.wrap_pair s _ _ _ _

theorem lo_native_middle (s : State) (b : Bool) :
    nativeLoTile false s b (pos 6 1 0)
      (tile2 xm (.north (.lo false (step s b).2 1))
        xp (.north (.lo false (step s b).2 2))) = lo_tile s b .middle := by
  have hp : pos 6 1 0 ≠ pos 7 1 0 := by
    intro he
    have hx := ((R5StarQ6EvenStoreReceivers.NativeGeometry.pos_eq_iff
      6 1 0 7 1 0).mp he).1
    omega
  simp only [nativeLoTile, hp, decide_false, Bool.false_and,
    Bool.false_eq_true, if_false]
  exact R5StarQ6EvenStoreReceivers.NativeGeometry.wrap_pair s _ _ _ _

theorem lo_native_last (s : State) (b : Bool) :
    nativeLoTile false s b (pos 7 1 0)
      (tile2 xm (.north (.lo false (step s b).2 2))
        zp (.north (.lo false (step s b).2 3))) = lo_tile s b .last := by
  funext d
  rcases d with ⟨a, sg⟩
  fin_cases a <;> cases sg <;>
    cases ht : hasTail s <;> cases hb : isTrigger s b <;>
    simp [nativeLoTile, wrapNative, lo_tile, lo_inputPort, lo_output, lo_query,
      lo_ordinal, lo_wrapped,
      R5StarQ6EvenStoreReceivers.NativeGeometry.wrapped,
      tile2, ht, hb, xm, xp, zp, zm]

theorem lo_source (s : State) (b : Bool) :
    (shiftedLoTail false s b).map
      (fun (q,t) => (q,nativeLoTile false s b q t)) =
      [lo_move s b .first,lo_move s b .middle,lo_move s b .last] := by
  simp only [shiftedLoTail,Bool.false_eq_true,if_false,evenLoTail,
    List.map_cons,List.map_nil,lo_shift]
  rw [lo_native_first,lo_native_middle,lo_native_last]
  rfl

theorem lo_segment (s : State) (b : Bool) :
    seg s b .lo =
      [lo_spelledMove s b .first,lo_spelledMove s b .middle,lo_spelledMove s b .last] := by
  simp only [seg,spellMoves,lo_source,List.map_cons,List.map_nil]
  rfl

theorem lo_length (s : State) (b : Bool) : (seg s b .lo).length=3 := by
  rw [lo_segment]
  rfl

theorem lo_ordinal_bound (r : LoRole) : lo_ordinal r<3 := by cases r <;> decide

theorem lo_role_of_ordinal (i : Nat) (hi : i<3) :
    ∃ r : LoRole,lo_ordinal r=i := by
  have h : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases h with h | h | h
  · exact ⟨.first,h.symm⟩
  · exact ⟨.middle,h.symm⟩
  · exact ⟨.last,h.symm⟩

theorem lo_cell_role (s : State) (b : Bool) (r : LoRole) :
    cell s b (segStart s b .lo+lo_ordinal r)=lo_spelledMove s b r := by
  rw [cell_seg s b .lo (lo_ordinal r) (by rw [lo_length]; exact lo_ordinal_bound r)]
  cases r <;> simp only [lo_segment,lo_ordinal,List.getElem_cons_zero,List.getElem_cons_succ]

theorem lo_detour_head : Q6StructuralEvenStation.detour.head?=some (7,1,-1) := rfl

theorem lo_detour_pos : 0<Q6StructuralEvenStation.detour.length := by
  cases he : Q6StructuralEvenStation.detour with
  | nil =>
    have h := lo_detour_head
    rw [he] at h
    cases h
  | cons q rest => simp only [he,List.length_cons]; omega

def lo_markerFirst (next : State) : PhysicalMove 3 String :=
  (pos 7 1 (-1),spellTile (Q6StructuralTail.markerTile false next 0))

def lo_detourFirst : PhysicalMove 3 String :=
  (let q := Q6StructuralEvenStation.detour[0]'lo_detour_pos
   pos q.1 q.2.1 q.2.2,
   Q6StructuralEvenStation.detourTile ⟨0,lo_detour_pos⟩)

def lo_guideFirst (s : State) (b : Bool) : PhysicalMove 3 String :=
  (pos 8 1 0,spellTile (firstGuideTile false s b (pos 8 1 0)
    (Q6StructuralGuide.guideTile false (step s b).2 0)))

def lo_exitMove (s : State) (b : Bool) : PhysicalMove 3 String :=
  if hasTail s then lo_markerFirst (step s b).2
  else if isTrigger s b then lo_detourFirst else lo_guideFirst s b

def lo_nextMove (s : State) (b : Bool) : LoRole → PhysicalMove 3 String
  | .first => lo_spelledMove s b .middle
  | .middle => lo_spelledMove s b .last
  | .last => lo_exitMove s b

theorem lo_detourFirst_position : lo_detourFirst.1=pos 7 1 (-1) := rfl

theorem lo_guideFirst_faces (s : State) (b : Bool)
    (ht : hasTail s=false) (hb : isTrigger s b=false) :
    (lo_guideFirst s b).2=spellTile
      (tile2 xm (.guide false (step s b).2 .entrance)
        xp (.guide false (step s b).2 (.edge 0))) := by
  apply congrArg spellTile
  funext d
  simp only [firstGuideTile, ht, hb, Bool.false_or, Bool.and_false,
    Bool.false_eq_true, if_false, ite_self] <;> rfl

theorem lo_marker_prefix (next : State) :
    ∃ rest,spellMoves (Q6StructuralTail.markerPiece false next)=lo_markerFirst next::rest := by
  unfold spellMoves Q6StructuralTail.markerPiece
  rw [List.map_map]
  exact R5StarQ6EvenStoreReceivers.NativeGeometry.finRange_map_prefix 90 (by decide) _

theorem lo_detour_prefix :
    ∃ rest,Q6StructuralEvenStation.detourPiece=lo_detourFirst::rest := by
  exact R5StarQ6EvenStoreReceivers.NativeGeometry.finRange_map_prefix
    Q6StructuralEvenStation.detour.length lo_detour_pos _

theorem lo_guide_prefix (s : State) (b : Bool) :
    ∃ rest,spellMoves (patchedGuidePiece false s b)=lo_guideFirst s b::rest := by
  unfold spellMoves patchedGuidePiece Q6StructuralGuide.guidePiece
  rw [List.map_map,List.map_map]
  exact R5StarQ6EvenStoreReceivers.NativeGeometry.finRange_map_prefix 63 (by decide) _

theorem lo_after_prefix (s : State) (b : Bool) :
    ∃ rest,after s b .lo=lo_exitMove s b::rest := by
  cases ht : hasTail s with
  | true =>
    obtain ⟨rest,he⟩ := lo_marker_prefix (step s b).2
    simp only [after,seg,lo_exitMove,ht,if_true,he,List.cons_append]
    exact ⟨_,rfl⟩
  | false =>
    cases hb : isTrigger s b with
    | true =>
      obtain ⟨rest,he⟩ := lo_detour_prefix
      simp only [after,seg,lo_exitMove,ht,hb,Bool.false_eq_true,if_false,if_true,
        spellMoves_nil,List.nil_append,he,List.cons_append]
      exact ⟨_,rfl⟩
    | false =>
      obtain ⟨rest,he⟩ := lo_guide_prefix s b
      simp only [after,seg,lo_exitMove,ht,hb,Bool.false_eq_true,if_false,
        spellMoves_nil,List.nil_append,he,List.cons_append]
      exact ⟨_,rfl⟩

theorem lo_cell_exit (s : State) (b : Bool) :
    cell s b (segStart s b .lo+3)=lo_exitMove s b := by
  obtain ⟨rest,he⟩ := lo_after_prefix s b
  unfold cell segStart
  rw [route_split s b .lo,he,List.getD_eq_getElem?_getD,List.append_assoc,
    List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
    List.getElem?_append_right (by rw [lo_length])]
  rw [lo_length,Nat.sub_self,List.getElem?_cons_zero]
  rfl

theorem lo_cell_next (s : State) (b : Bool) (r : LoRole) :
    cell s b (segStart s b .lo+lo_ordinal r+1)=lo_nextMove s b r := by
  cases r with
  | first => simpa only [lo_ordinal,lo_nextMove,Nat.add_zero] using lo_cell_role s b .middle
  | middle => simpa only [lo_ordinal,lo_nextMove,Nat.add_assoc] using lo_cell_role s b .last
  | last => simpa only [lo_ordinal,lo_nextMove,Nat.add_assoc] using lo_cell_exit s b

theorem lo_role_geometry (s : State) (b : Bool) (r : LoRole) :
    nbr (lo_position r) (lo_output s b r)=(lo_nextMove s b r).1 := by
  cases r <;> cases ht : hasTail s <;> cases hb : isTrigger s b <;>
    simp only [lo_position,lo_output,lo_nextMove,lo_exitMove,lo_spelledMove,
      lo_markerFirst,lo_guideFirst,lo_detourFirst_position,ht,hb,
      Bool.false_or,Bool.true_or,Bool.false_eq_true,if_false,if_true]
  all_goals
    ext a
    fin_cases a <;>
      simp [nbr,Position.translate,pos,Direction.step,AxisSign.coefficient,xp,zm]

theorem lo_role_outDir (s : State) (b : Bool) (r : LoRole) :
    outDir s b (segStart s b .lo+lo_ordinal r)=lo_output s b r := by
  apply outDir_eq
  rw [lo_cell_role,lo_cell_next]
  exact lo_role_geometry s b r

theorem lo_marker_start (s : State) (b : Bool) :
    segStart s b .marker=segStart s b .lo+3 := by
  simp only [segStart,before,List.length_append,lo_length]

theorem lo_last_outDir_tail (s : State) (b : Bool) (ht : hasTail s=true) :
    outDir s b (segStart s b .marker-1)=zm := by
  rw [lo_marker_start,show segStart s b .lo+3-1=segStart s b .lo+lo_ordinal .last by
    simp only [lo_ordinal]; omega,lo_role_outDir]
  simp only [lo_output,ht,Bool.true_or,if_true]

private theorem list_nonempty_suffix {α : Type} (l : List α) (hne : l≠[]) :
    ∃ pre a,l=pre++[a] := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons a l ih =>
    cases l with
    | nil => exact ⟨[],a,rfl⟩
    | cons b l =>
      obtain ⟨pre,z,he⟩ := ih (by simp)
      exact ⟨a::pre,z,by rw [he]; rfl⟩

private theorem finRange_suffix (n : Nat) (hn : 0<n) :
    ∃ (pre : List (Fin n)) (i : Fin n),
      List.finRange n = pre ++ [i] ∧ i.val + 1 = n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [List.finRange_succ_last]
    exact ⟨_, Fin.last n, rfl, rfl⟩

private theorem lo_return_last_geometry (w : Bool)
    (i : Fin (returnPoints false w).length)
    (hi : i.val+1=(returnPoints false w).length) :
    returnPoint false w i=(4,1,0) ∧ crossesDown false w i=false := by
  cases w with
  | false =>
    have hv : i.val = 24 := by
      have hlen : (returnPoints false false).length = 25 := rfl
      omega
    have he : i = ⟨24, by decide⟩ := Fin.ext hv
    subst i
    exact ⟨rfl, rfl⟩
  | true =>
    have hv : i.val = 26 := by
      have hlen : (returnPoints false true).length = 27 := rfl
      omega
    have he : i = ⟨26, by decide⟩ := Fin.ext hv
    subst i
    exact ⟨rfl, rfl⟩

theorem lo_return_suffix (s : State) (b : Bool) :
    ∃ rest t,seg s b .ret=rest++[(pos 4 1 0,t)] := by
  obtain ⟨pre,i,hpre,hi⟩ := finRange_suffix (returnPoints false (step s b).1).length
    (R5StarQ6EvenStoreReceivers.NativeGeometry.return_count_pos (step s b).1)
  obtain ⟨hp,hc⟩ := lo_return_last_geometry (step s b).1 i hi
  dsimp only [seg, spellMoves, shiftedReturnPiece]
  rw [hpre,List.flatMap_append]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,hp,hc,Bool.false_eq_true,if_false,lo_shift,
    List.map_append,List.map_cons,List.map_nil]
  exact ⟨_,_,rfl⟩

theorem lo_before_suffix (s : State) (b : Bool) :
    ∃ rest t,before s b .lo=rest++[(pos 4 1 0,t)] := by
  obtain ⟨rest,t,he⟩ := lo_return_suffix s b
  refine ⟨seg s b .reader++seg s b .store++seg s b .double++rest,t,?_⟩
  simp only [before,he,List.append_assoc]

theorem lo_start_pos (s : State) (b : Bool) : 0<segStart s b .lo := by
  obtain ⟨rest,t,he⟩ := lo_before_suffix s b
  simp only [segStart,he,List.length_append,List.length_singleton]
  omega

theorem lo_predecessor_position (s : State) (b : Bool) :
    (cell s b (segStart s b .lo-1)).1=pos 4 1 0 := by
  obtain ⟨rest,t,he⟩ := lo_before_suffix s b
  have hn : segStart s b .lo-1=rest.length := by
    simp only [segStart,he,List.length_append,List.length_singleton]
    omega
  rw [hn]
  unfold cell
  rw [route_split s b .lo,he,List.getD_eq_getElem?_getD]
  simp only [List.append_assoc]
  rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

theorem lo_role_inDir (s : State) (b : Bool) (r : LoRole) :
    inDir s b (segStart s b .lo+lo_ordinal r)=xm := by
  cases r with
  | first =>
    have hn := lo_start_pos s b
    have hi : segStart s b .lo = (segStart s b .lo - 1) + 1 := by omega
    simp only [lo_ordinal, Nat.add_zero]
    rw [hi]
    change (outDir s b (segStart s b .lo - 1)).opposite = xm
    have hd : outDir s b (segStart s b .lo - 1) = xp := by
      apply outDir_eq
      rw [lo_predecessor_position, ← hi]
      have hf := lo_cell_role s b .first
      simp only [lo_ordinal, Nat.add_zero] at hf
      rw [hf]
      change nbr (pos 4 1 0) xp = pos 5 1 0
      decide
    rw [hd]
    rfl
  | middle =>
    change (outDir s b (segStart s b .lo)).opposite = xm
    have h := lo_role_outDir s b .first
    have hop : xp.opposite = xm := rfl
    simpa only [lo_ordinal, Nat.add_zero, lo_output, hop] using
      congrArg Direction.opposite h
  | last =>
    change (outDir s b (segStart s b .lo + 1)).opposite = xm
    have h := lo_role_outDir s b .middle
    have hop : xp.opposite = xm := rfl
    simpa only [lo_ordinal, lo_output, hop] using
      congrArg Direction.opposite h

theorem lo_role_support (s : State) (b : Bool) (r : LoRole) :
    Support s b (segStart s b .lo+lo_ordinal r) := by
  intro d hd
  rw [lo_cell_role] at hd
  have ht : lo_tile s b r d≠none := (spellTile_blank _ _).not.mp hd
  rcases lo_tile_support s b r d ht with hi | ho
  · exact Or.inl (hi.trans (lo_role_inDir s b r).symm)
  · exact Or.inr (Or.inl (ho.trans (lo_role_outDir s b r).symm))

theorem lo_next_input (s : State) (b : Bool) (r : LoRole) :
    (lo_nextMove s b r).2 (lo_output s b r).opposite=some (evenSpell (lo_query s b r)) := by
  cases r with
  | first =>
    exact (spell_face_iff _ _ _).mpr (lo_input_face s b .middle)
  | middle =>
    exact (spell_face_iff _ _ _).mpr (lo_input_face s b .last)
  | last =>
    cases ht : hasTail s with
    | true =>
      simp only [lo_nextMove,lo_exitMove,lo_output,lo_query,ht,Bool.true_or,if_true]
      rfl
    | false =>
      cases hb : isTrigger s b with
      | true =>
        simp only [lo_nextMove,lo_exitMove,lo_output,lo_query,ht,hb,Bool.false_or,
          Bool.false_eq_true,if_false,if_true]
        rfl
      | false =>
        simp only [lo_nextMove,lo_exitMove,lo_output,lo_query,ht,hb,Bool.false_or,
          Bool.false_eq_true,if_false]
        rw [lo_guideFirst_faces s b ht hb]
        rfl

end Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry

namespace Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader Q6StructuralStore
open Q6StructuralNativeReturn (Pt toward)
open Q6StructuralStation Q6StructuralTail
open Q6StructuralEvenStation (evenSpell spellTile)
open Q6StructuralEvenRoute

def marker_input (i : Fin 90) : Direction 3 :=
  toward (markerPoint i) (markerPrev i)
def marker_output (i : Fin 90) : Direction 3 :=
  toward (markerPoint i) (markerNext i)
def marker_query (s : State) (b : Bool) (i : Fin 90) : Label :=
  markerOutgoing false (step s b).2 i
def marker_move (s : State) (b : Bool) (i : Fin 90) : PhysicalMove 3 Label :=
  let q := markerPoint i
  (pos q.1 q.2.1 q.2.2, markerTile false (step s b).2 i)
def marker_spelledMove (s : State) (b : Bool) (i : Fin 90) : PhysicalMove 3 String :=
  ((marker_move s b i).1, spellTile (marker_move s b i).2)
def marker_guideFirst (s : State) (b : Bool) : PhysicalMove 3 Label :=
  (pos 8 1 0, firstGuideTile false s b (pos 8 1 0)
    (Q6StructuralGuide.guideTile false (step s b).2 0))
def marker_nextMove (s : State) (b : Bool) (i : Fin 90) : PhysicalMove 3 Label :=
  if h : i.val + 1 < 90 then marker_move s b ⟨i.val + 1,h⟩
  else marker_guideFirst s b
def marker_spellMove (m : PhysicalMove 3 Label) : PhysicalMove 3 String :=
  (m.1, spellTile m.2)

theorem marker_tail_not_trigger (s : State) (b : Bool)
    (ht : hasTail s = true) : isTrigger s b = false := by
  cases hh : isTrigger s b
  · rfl
  · obtain ⟨p,rfl,hp,hb⟩ := (trigger_iff s b).mp hh
    simp [hasTail,hp] at ht

theorem marker_tail_of_bound (s : State) (b : Bool) (k : Nat)
    (hk : k < (seg s b .marker).length) : hasTail s = true := by
  cases ht : hasTail s
  · simp [seg,ht,spellMoves] at hk
  · rfl

theorem marker_segment (s : State) (b : Bool) (ht : hasTail s = true) :
    seg s b .marker = (List.finRange 90).map (marker_spelledMove s b) := by
  simp only [seg,ht,if_true,spellMoves,markerPiece,List.map_map]
  rfl

theorem marker_length (s : State) (b : Bool) (ht : hasTail s = true) :
    (seg s b .marker).length = 90 := by
  rw [marker_segment s b ht]
  simp only [List.length_map,List.length_finRange]

theorem marker_cell (s : State) (b : Bool) (ht : hasTail s = true) (i : Fin 90) :
    cell s b (segStart s b .marker + i.val) = marker_spelledMove s b i := by
  have hi : i.val < (seg s b .marker).length := by
    rw [marker_length s b ht]
    exact i.isLt
  have hc := cell_seg s b .marker i.val hi
  have hfin : i.val < (List.finRange 90).length := by
    simpa only [List.length_finRange] using i.isLt
  have hh : (seg s b .marker)[i.val]? = some (marker_spelledMove s b i) := by
    rw [marker_segment s b ht, List.getElem?_map,
      List.getElem?_eq_getElem hfin]
    simp only [List.getElem_finRange, Option.map_some]
    exact congrArg (fun j => some (marker_spelledMove s b j)) (Fin.ext rfl)
  rw [List.getElem?_eq_getElem hi] at hh
  exact hc.trans (Option.some.inj hh)

theorem marker_input_face (s : State) (b : Bool) (i : Fin 90) :
    (marker_move s b i).2 (marker_input i) =
      some (markerIncoming false (step s b).2 i) := by
  change (if marker_input i = marker_input i then
      some (markerIncoming false (step s b).2 i)
    else if marker_input i = marker_output i then
      some (markerOutgoing false (step s b).2 i) else none) =
    some (markerIncoming false (step s b).2 i)
  exact if_pos rfl

theorem marker_input_ne_output (i : Fin 90) :
    marker_input i ≠ marker_output i := by
  by_cases hi : i.val + 1 < 90
  · have ho := Q6StructuralOddContinuation.marker_edge_output .bad false i hi
    change markerTile true (step .bad false).2 i (marker_output i) =
      some (.markEdge true (step .bad false).2 i.val) at ho
    intro he
    rw [← he] at ho
    change (if marker_input i = marker_input i then
        some (markerIncoming true (step .bad false).2 i)
      else if marker_input i = marker_output i then
        some (markerOutgoing true (step .bad false).2 i) else none) =
      some (.markEdge true (step .bad false).2 i.val) at ho
    rw [if_pos rfl] at ho
    unfold markerIncoming at ho
    by_cases hz : i.val = 0
    · rw [if_pos hz] at ho
      cases ho
    · rw [if_neg hz] at ho
      have h := Option.some.inj ho
      have hn : i.val - 1 = i.val := congrArg
        (fun l : Label => match l with | .markEdge _ _ n => n | _ => 0) h
      omega
  · have he : i = 89 := Fin.ext (by have := i.isLt; omega)
    subst i
    decide

theorem marker_output_face (s : State) (b : Bool) (i : Fin 90) :
    (marker_move s b i).2 (marker_output i) = some (marker_query s b i) := by
  change (if marker_output i = marker_input i then
      some (markerIncoming false (step s b).2 i)
    else if marker_output i = marker_output i then
      some (markerOutgoing false (step s b).2 i) else none) =
    some (markerOutgoing false (step s b).2 i)
  rw [if_neg (marker_input_ne_output i).symm, if_pos rfl]

theorem marker_tile_support (s : State) (b : Bool) (i : Fin 90)
    (d : Direction 3) (hd : (marker_move s b i).2 d ≠ none) :
    d = marker_input i ∨ d = marker_output i := by
  change markerTile false (step s b).2 i d ≠ none at hd
  unfold markerTile at hd
  split_ifs at hd with hin hout
  · exact Or.inl hin
  · exact Or.inr hout
  · exact (hd rfl).elim

theorem marker_guideFirst_faces (s : State) (b : Bool) (ht : hasTail s = true) :
    (marker_guideFirst s b).2 =
      tile2 zm (.guide false (step s b).2 .entrance)
        xp (.guide false (step s b).2 (.edge 0)) := by
  have raw : Q6StructuralGuide.guideTile false (step s b).2 0 =
      tile2 xm (.guide false (step s b).2 .entrance)
        xp (.guide false (step s b).2 (.edge 0)) := rfl
  change firstGuideTile false s b (pos 8 1 0)
    (Q6StructuralGuide.guideTile false (step s b).2 0) = _
  rw [raw]
  funext d
  rcases d with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;>
    simp [firstGuideTile, ht, tile2, xp, xm, zm]

theorem marker_guide_prefix (s : State) (b : Bool) :
    ∃ rest, seg s b .guide =
      marker_spellMove (marker_guideFirst s b) :: rest := by
  have hp := R5StarQ6EvenStoreReceivers.NativeGeometry.finRange_map_prefix
    63 (by decide)
    (fun i : Fin 63 =>
      let q := Q6StructuralGuide.thisPoint i
      (pos q.1 q.2.1 q.2.2,
        spellTile (firstGuideTile false s b (pos q.1 q.2.1 q.2.2)
          (Q6StructuralGuide.guideTile false (step s b).2 i))))
  have hz : (⟨0, by decide⟩ : Fin 63) = 0 := Fin.ext rfl
  rw [hz] at hp
  have hq : Q6StructuralGuide.thisPoint 0 = (8, 1, 0) := by decide
  rw [hq] at hp
  simpa only [seg, spellMoves, patchedGuidePiece, Q6StructuralGuide.guidePiece,
    List.map_map, Function.comp_def, marker_spellMove, marker_guideFirst] using hp

theorem marker_guide_start (s : State) (b : Bool) (ht : hasTail s = true) :
    segStart s b .guide = segStart s b .marker + 90 := by
  have hd : seg s b .detour = [] := by
    simp only [seg, marker_tail_not_trigger s b ht, Bool.false_eq_true, if_false]
  have hm := marker_length s b ht
  simp only [segStart, before, List.length_append, hd, List.length_nil, add_zero]
  omega

theorem marker_next_cell (s : State) (b : Bool) (ht : hasTail s = true) (i : Fin 90) :
    cell s b (segStart s b .marker + i.val + 1) =
      marker_spellMove (marker_nextMove s b i) := by
  by_cases hi : i.val + 1 < 90
  · rw [marker_nextMove, dif_pos hi]
    simpa only [Fin.val_mk, Nat.add_assoc, marker_spelledMove, marker_spellMove]
      using marker_cell s b ht ⟨i.val + 1, hi⟩
  · have hi89 : i.val = 89 := by have := i.isLt; omega
    rw [marker_nextMove, dif_neg hi]
    obtain ⟨rest, hr⟩ := marker_guide_prefix s b
    have hg : 0 < (seg s b .guide).length := by
      rw [hr]
      simp only [List.length_cons]
      omega
    have hc : cell s b (segStart s b .guide) =
        marker_spellMove (marker_guideFirst s b) := by
      simpa only [hr, Nat.add_zero, List.getElem_cons_zero]
        using cell_seg s b .guide 0 hg
    have he : segStart s b .marker + i.val + 1 = segStart s b .guide := by
      rw [marker_guide_start s b ht]
      omega
    rw [he]
    exact hc

theorem marker_geometry (s : State) (b : Bool) (i : Fin 90) :
    nbr (marker_move s b i).1 (marker_output i) = (marker_nextMove s b i).1 := by
  by_cases hi : i.val + 1 < 90
  · have hg := (Q6StructuralPolylineAdjacency.marker_indexed_geometry i.val hi).1
    change nbr
      (pos (markerPoint i).1 (markerPoint i).2.1 (markerPoint i).2.2)
      (toward (markerPoint i) (markerPoint ⟨i.val + 1, hi⟩)) =
      pos (markerPoint ⟨i.val + 1, hi⟩).1
        (markerPoint ⟨i.val + 1, hi⟩).2.1
        (markerPoint ⟨i.val + 1, hi⟩).2.2 at hg
    simpa only [marker_move, marker_output, markerNext, dif_pos hi,
      marker_nextMove] using hg
  · have he : i = 89 := Fin.ext (by have := i.isLt; omega)
    subst i
    change nbr (pos 8 1 (-1)) zp = pos 8 1 0
    funext d
    fin_cases d <;> decide

theorem marker_outDir (s : State) (b : Bool) (ht : hasTail s = true) (i : Fin 90) :
    outDir s b (segStart s b .marker+i.val) = marker_output i := by
  apply outDir_eq
  rw [marker_cell s b ht,marker_next_cell s b ht]
  exact marker_geometry s b i

theorem marker_next_input (s : State) (b : Bool) (ht : hasTail s = true) (i : Fin 90) :
    (marker_nextMove s b i).2 (marker_output i).opposite =
      some (marker_query s b i) := by
  by_cases hi : i.val+1<90
  · have hp : markerPrev ⟨i.val+1,hi⟩ = markerPoint i := by
      simp only [markerPrev,show i.val+1≠0 by omega,if_false]
      congr 1
    have hg := (Q6StructuralPolylineAdjacency.marker_indexed_geometry i.val hi).2
    have hd : (marker_output i).opposite = marker_input ⟨i.val+1,hi⟩ := by
      simp only [marker_output,markerNext,hi,dif_pos,marker_input,hp]
      exact hg.symm
    rw [marker_nextMove,dif_pos hi,hd,marker_input_face]
    simp only [marker_query,markerOutgoing,hi,if_true,markerIncoming,
      show i.val+1≠0 by omega,if_false,Nat.add_sub_cancel]
  · have he : i=89 := Fin.ext (by have := i.isLt; omega)
    subst i
    rw [marker_nextMove,dif_neg hi,marker_guideFirst_faces s b ht]
    change tile2 zm (.guide false (step s b).2 .entrance)
      xp (.guide false (step s b).2 (.edge 0)) zm = _
    simp only [tile2,if_pos rfl]
    rfl

theorem marker_inDir (s : State) (b : Bool) (ht : hasTail s = true) (i : Fin 90) :
    inDir s b (segStart s b .marker+i.val) = marker_input i := by
  by_cases hz : i.val=0
  · have he : i=0 := Fin.ext hz
    subst i
    have hs : 0<segStart s b .marker := by
      rw [lo_marker_start]
      omega
    change inDir s b (segStart s b .marker) = marker_input 0
    rw [show segStart s b .marker =
      (segStart s b .marker - 1) + 1 by omega,
      inDir, lo_last_outDir_tail s b ht] <;> rfl
  · let j : Fin 90 := ⟨i.val-1,by have := i.isLt; omega⟩
    have hji : j.val+1=i.val := by dsimp [j]; omega
    have hi : j.val+1<90 := by rw [hji]; exact i.isLt
    have he : segStart s b .marker+i.val = (segStart s b .marker+j.val)+1 := by omega
    rw [he,inDir,marker_outDir s b ht j]
    have hp : markerPrev i=markerPoint j := by simp [markerPrev,hz,j]
    have hn : markerNext j=markerPoint i := by
      rw [markerNext,dif_pos hi]
      congr 1
      exact Fin.ext hji
    have hg := (Q6StructuralPolylineAdjacency.marker_indexed_geometry j.val hi).2
    have ie : (⟨j.val+1,hi⟩ : Fin 90)=i := Fin.ext hji
    rw [ie] at hg
    simpa only [marker_input,marker_output,hp,hn] using hg.symm

end Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry

namespace Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre
open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader
open Q6StructuralStation Q6StructuralStationShift
open Q6eTypedEven (PureE)

def PostKey : Label → Option Unit
  | .markIn false _ => some ()
  | .markEdge false _ _ => some ()
  | .guide false _ .entrance => some ()
  | _ => none

def NoPost (t : PhysicalTile 3 Label) : Prop :=
  ∀ d, (t d).bind PostKey = none

theorem pure_noPost {t : PhysicalTile 3 Label} (ht : PureE t) : NoPost t := by
  intro d
  cases hf : t d with
  | none => rfl
  | some l =>
    obtain ⟨g, rfl, hg⟩ := ht d l hf
    rfl

theorem map_noPost (o : Option Label) : (o.map Label.downDown).bind PostKey = none := by
  cases o <;> rfl

theorem wrap_noPost (s : State) (t : PhysicalTile 3 Label) (ht : NoPost t) :
    NoPost (wrapNative s t) := by
  intro d
  unfold wrapNative
  split_ifs
  · exact map_noPost (t d)
  · exact ht d

theorem reader_noPost (s : State) (b : Bool) (r : Role) :
    NoPost (Q6StructuralEvenStation.reader s b r) := by
  have hraw := pure_noPost (Q6eTypedEven.raw_pure s b r)
  intro d
  unfold Q6StructuralEvenStation.reader
  split_ifs
  · exact hraw d
  · unfold readerTile
    split_ifs <;> first
      | rfl
      | exact map_noPost (rawTile false s b r d)
      | exact hraw d

theorem nativeStore_noPost (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (ht : PureE t) :
    NoPost (nativeStoreTile false s b q t) := by
  intro d
  unfold nativeStoreTile
  split_ifs <;> first
    | rfl
    | exact wrap_noPost s t (pure_noPost ht) d

theorem double_noPost (s : State) (b : Bool) (i : Fin 28) :
    NoPost (Q6StructuralEvenStation.doubleTile s b i) := by
  intro d
  unfold Q6StructuralEvenStation.doubleTile
  split_ifs <;> rfl

theorem nativeReturn_noPost (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (ht : PureE t) :
    NoPost (nativeReturnTile false s b q t) := by
  intro d
  unfold nativeReturnTile
  split_ifs <;> first
    | rfl
    | exact wrap_noPost s t (pure_noPost ht) d

theorem fork_noPost (s : State) (b : Bool) : NoPost (forkTile false s b) := by
  intro d
  unfold forkTile
  split_ifs <;> rfl

theorem native_post_source (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hm : (q, t) ∈ Q6StructuralEvenStation.native s b) :
    (∃ q0 t0, PureE t0 ∧ t = nativeLoTile false s b q0 t0) ∨ NoPost t := by
  simp only [Q6StructuralEvenStation.native, List.mem_append, or_assoc] at hm
  rcases hm with hr | hs | hd | ht | hl
  · obtain ⟨r, hr, he⟩ := List.mem_map.mp hr
    cases he
    exact Or.inr (reader_noPost s b r)
  · obtain ⟨⟨q0, t0⟩, hm, he⟩ := List.mem_map.mp hs
    cases he
    exact Or.inr (nativeStore_noPost s b q0 t0
      (Q6eTypedEven.shiftedStore_pure s b (q0, t0) hm))
  · split_ifs at hd
    · obtain ⟨i, hi, he⟩ := List.mem_map.mp hd
      cases he
      exact Or.inr (double_noPost s b i)
    · simp only [List.not_mem_nil] at hd
  · obtain ⟨⟨q0, t0⟩, hm, he⟩ := List.mem_map.mp ht
    cases he
    exact Or.inr (nativeReturn_noPost s b q0 t0
      (Q6eTypedEven.shiftedReturn_pure s b (q0, t0) hm))
  · obtain ⟨⟨q0, t0⟩, hm, he⟩ := List.mem_map.mp hl
    cases he
    exact Or.inl ⟨q0, t0, Q6eTypedEven.loTail_pure s b q0 t0 hm, rfl⟩

theorem nativeLo_post (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (ht : PureE t)
    (d : Direction 3) (l : Label) (hk : PostKey l ≠ none)
    (hf : nativeLoTile false s b q t d = some l) :
    (l = .guide false (step s b).2 .entrance ∧ d = xp) ∨
      (l = .markIn false (step s b).2 ∧ d = zm) := by
  have hw := wrap_noPost s t (pure_noPost ht)
  dsimp only [nativeLoTile] at hf
  split_ifs at hf
  all_goals simp only [Bool.and_eq_true, decide_eq_true_eq] at *
  all_goals first
    | (solve | cases hf)
    | (solve |
        have hn := hw d
        rw [hf] at hn
        exact (hk hn).elim)
    | (solve |
        have he := Option.some.inj hf
        cases he
        exact (hk rfl).elim)
    | (solve | exact Or.inl ⟨(Option.some.inj hf).symm, by tauto⟩)
    | (solve | exact Or.inr ⟨(Option.some.inj hf).symm, by tauto⟩)

theorem native_post (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hm : (q, t) ∈ Q6StructuralEvenStation.native s b)
    (d : Direction 3) (l : Label) (hk : PostKey l ≠ none)
    (hf : t d = some l) :
    (l = .guide false (step s b).2 .entrance ∧ d = xp) ∨
      (l = .markIn false (step s b).2 ∧ d = zm) := by
  rcases native_post_source s b q t hm with ⟨q0, t0, hp, rfl⟩ | hn
  · exact nativeLo_post s b q0 t0 hp d l hk hf
  · have he := hn d
    rw [hf] at he
    exact (hk he).elim

theorem native_no_markIn (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hm : (q, t) ∈ Q6StructuralEvenStation.native s b) (next : State) :
    t zp ≠ some (.markIn false next) := by
  intro hf
  rcases native_post s b q t hm zp _ (by intro h; cases h) hf with
    ⟨he, hd⟩ | ⟨he, hd⟩
  · cases he
  · exact (show zp ≠ zm by decide) hd

theorem native_no_markEdge (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hm : (q, t) ∈ Q6StructuralEvenStation.native s b)
    (d : Direction 3) (next : State) (i : Nat) :
    t d ≠ some (.markEdge false next i) := by
  intro hf
  rcases native_post s b q t hm d _ (by intro h; cases h) hf with
    ⟨he, hd⟩ | ⟨he, hd⟩ <;> cases he

theorem native_no_guideEntrance (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hm : (q, t) ∈ Q6StructuralEvenStation.native s b)
    (d : Direction 3) (hd : d ≠ xp) (next : State) :
    t d ≠ some (.guide false next .entrance) := by
  intro hf
  rcases native_post s b q t hm d _ (by intro h; cases h) hf with
    ⟨he, hd'⟩ | ⟨he, hd'⟩
  · exact hd hd'
  · cases he
end Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre

namespace Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader Q6StructuralStore
open Q6StructuralNativeReturn (Pt toward)
open Q6StructuralStation Q6StructuralTail
open Q6StructuralEvenStation (evenSpell spellTile family)
open Q6StructuralEvenRoute
open R5StarQ6EvenLoMarkerReceivers.NativeGeometry

def postGuideTile (s : State) (b : Bool) (i : Fin 63) : PhysicalTile 3 Label :=
  let q := Q6StructuralGuide.thisPoint i
  firstGuideTile false s b (pos q.1 q.2.1 q.2.2)
    (Q6StructuralGuide.guideTile false (step s b).2 i)

def PostLabel (l : Label) : Prop :=
  (∃ q, l = .markIn false q) ∨
  (∃ q j, l = .markEdge false q j) ∨
  (∃ q, l = .guide false q .entrance)

theorem post_spells (l : Label) (hl : PostLabel l) :
    evenSpell l = Q6StructuralSpelling.labelSpell l := by
  rcases hl with ⟨q,rfl⟩ | ⟨q,j,rfl⟩ | ⟨q,rfl⟩ <;> rfl

theorem post_idx (l : Label) (hl : PostLabel l) :
    OwnedSpellInj.labelIdx l=8 ∨ OwnedSpellInj.labelIdx l=9 ∨
      OwnedSpellInj.labelIdx l=3 := by
  rcases hl with ⟨q,rfl⟩ | ⟨q,j,rfl⟩ | ⟨q,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem detour_no_post (l : Label) (hl : PostLabel l)
    (i : Fin Q6StructuralEvenStation.detour.length) (d : Direction 3) :
    Q6StructuralEvenStation.detourTile i d ≠ some (evenSpell l) := by
  intro hf
  rcases detour_face i d _ hf with he | he | ⟨n,he⟩
  · rw [post_spells l hl] at he
    exact labelSpell_ne_backwriteIn l he
  · rw [post_spells l hl] at he
    exact labelSpell_ne_backwriteResume l he
  · rw [post_spells l hl,Q6StructuralEvenStoreStart.evenEdge_spell] at he
    have hc := congrArg String.toList he
    rw [OwnedSpellInjChars.labelSpell_eq,String.toList_ofList,
      String.toList_ofList] at hc
    have hk := congrArg OwnedSpellInj.labelKey hc
    rw [OwnedSpellInj.labelKey_eq,Q6StructuralEvenStoreStart.evenEdge_key] at hk
    rcases post_idx l hl with hh | hh | hh <;> omega

inductive PostSource (t : PhysicalTile 3 Label) : Prop where
  | native (s : State) (b : Bool) (q : Position 3)
      (hm : (q,t) ∈ Q6StructuralEvenStation.native s b)
  | marker (next : State) (i : Fin 90) (he : t=markerTile false next i)
  | guide (s : State) (b : Bool) (i : Fin 63) (he : t=postGuideTile s b i)
  | fork (s : State) (b : Bool) (he : t=forkTile false s b)

theorem station_post_source (s : State) (b : Bool) (m : PhysicalMove 3 String)
    (hm : m ∈ Q6StructuralEvenStation.stationPiece s b)
    (d : Direction 3) (l : Label) (hl : PostLabel l)
    (hf : m.2 d=some (evenSpell l)) :
    ∃ t : PhysicalTile 3 Label, m.2=spellTile t ∧ PostSource t ∧ t d=some l := by
  simp only [Q6StructuralEvenStation.stationPiece,List.mem_append,or_assoc] at hm
  rcases hm with hn | hd | hg
  · obtain ⟨⟨q,t⟩,hm,he⟩ := List.mem_map.mp hn
    cases he
    refine ⟨t,rfl,?_,(spell_face_iff t d l).mp hf⟩
    rcases List.mem_append.mp hm with hnative | hmarker
    · exact .native s b q hnative
    · split_ifs at hmarker
      · obtain ⟨i,hi,he⟩ := List.mem_map.mp hmarker
        cases he
        exact .marker (step s b).2 i rfl
      · simp at hmarker
  · split_ifs at hd
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp hd
      cases he
      exact (detour_no_post l hl i d hf).elim
    · simp at hd
  · obtain ⟨⟨q,t⟩,hm,he⟩ := List.mem_map.mp hg
    cases he
    refine ⟨t,rfl,?_,(spell_face_iff t d l).mp hf⟩
    rcases List.mem_append.mp hm with hguide | hfork
    · obtain ⟨⟨q0,t0⟩,hm0,he⟩ := List.mem_map.mp hguide
      obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm0
      cases he0
      cases he
      exact .guide s b i rfl
    · have he := congrArg Prod.snd (List.mem_singleton.mp hfork)
      exact .fork s b he

theorem family_post_source (t : PhysicalTile 3 String) (ht : t ∈ family.stock)
    (d : Direction 3) (l : Label) (hl : PostLabel l)
    (hf : t d=some (evenSpell l)) :
    ∃ u : PhysicalTile 3 Label, t=spellTile u ∧ PostSource u ∧ u d=some l := by
  obtain ⟨s,b,j,hj,rfl⟩ := (mem_family_iff t).mp ht
  exact station_post_source s b _ (List.getElem_mem hj) d l hl hf

theorem marker_entry_unique (next next' : State) (i : Fin 90) (d : Direction 3)
    (hf : markerTile false next' i d=some (.markIn false next)) :
    markerTile false next' i=markerTile false next 0 := by
  unfold markerTile at hf
  split_ifs at hf
  · unfold markerIncoming at hf
    split_ifs at hf with hi
    · have he := Option.some.inj hf
      cases he
      have hi0 : i=0 := Fin.ext hi
      subst i
      rfl
    · cases hf
  · unfold markerOutgoing at hf
    split_ifs at hf <;> cases hf

theorem marker_edge_index (next' : State) (i : Fin 90) (d : Direction 3)
    (next : State) (j : Nat)
    (hf : markerTile false next' i d=some (.markEdge false next j)) :
    next'=next ∧ (i.val=j ∨ i.val=j+1) := by
  unfold markerTile at hf
  split_ifs at hf
  · unfold markerIncoming at hf
    split_ifs at hf with hi
    · cases hf
    · have he := Option.some.inj hf
      cases he
      exact ⟨rfl,Or.inr (by omega)⟩
  · unfold markerOutgoing at hf
    split_ifs at hf with hi
    · have he := Option.some.inj hf
      cases he
      exact ⟨rfl,Or.inl rfl⟩
    · cases hf

theorem marker_producer_not_receiver (next : State) (i : Fin 90)
    (d : Direction 3) (hd : d ≠ marker_output i) :
    markerTile false next i d ≠ some (.markEdge false next i.val) := by
  intro hf
  change d ≠ toward (markerPoint i) (markerNext i) at hd
  unfold markerTile at hf
  split_ifs at hf with hin hout
  · unfold markerIncoming at hf
    split_ifs at hf with hz
    · cases hf
    · have he := Option.some.inj hf
      have hn : i.val - 1 = i.val := congrArg
        (fun l : Label => match l with | .markEdge _ _ n => n | _ => 0) he
      omega

theorem marker_internal_unique (next next' : State) (i j : Fin 90)
    (hi : i.val+1<90)
    (hf : markerTile false next' j (marker_output i).opposite =
      some (.markEdge false next i.val)) :
    markerTile false next' j=markerTile false next ⟨i.val+1,hi⟩ := by
  obtain ⟨hn,hj⟩ := marker_edge_index next' j _ next i.val hf
  rcases hj with hj | hj
  · have hji : j=i := Fin.ext hj
    subst j
    rw [hn] at hf
    exact (marker_producer_not_receiver next i (marker_output i).opposite
      (Direction.opposite_ne_self _) hf).elim
  · have hji : j=⟨i.val+1,hi⟩ := Fin.ext hj
    rw [hn,hji]

theorem marker_no_guideEntrance (next next' : State) (i : Fin 90)
    (d : Direction 3) (hd : d=xm ∨ d=zm) :
    markerTile false next' i d ≠ some (.guide false next .entrance) := by
  intro hf
  unfold markerTile at hf
  split_ifs at hf with hin hout
  · unfold markerIncoming at hf
    split_ifs at hf <;> cases hf
  · unfold markerOutgoing at hf
    split_ifs at hf with hi
    · cases hf
    · have he : i=89 := Fin.ext (by have := i.isLt; omega)
      subst i
      have ho : toward (markerPoint 89) (markerNext 89)=zp := rfl
      rw [ho] at hout
      rcases hd with rfl | rfl <;> simp [xm,zm,zp] at hout

theorem guide_no_markIn (s : State) (b : Bool) (i : Fin 63)
    (d : Direction 3) (next : State) :
    postGuideTile s b i d ≠ some (.markIn false next) := by
  intro hf
  unfold postGuideTile firstGuideTile Q6StructuralGuide.guideTile
    Q6StructuralGuide.incoming Q6StructuralGuide.outgoing at hf
  split_ifs at hf <;> cases hf

theorem guide_no_markEdge (s : State) (b : Bool) (i : Fin 63)
    (d : Direction 3) (next : State) (j : Nat) :
    postGuideTile s b i d ≠ some (.markEdge false next j) := by
  intro hf
  unfold postGuideTile firstGuideTile Q6StructuralGuide.guideTile
    Q6StructuralGuide.incoming Q6StructuralGuide.outgoing at hf
  split_ifs at hf <;> cases hf

theorem guide_position_zero (i : Fin 63)
    (hq : pos (Q6StructuralGuide.thisPoint i).1
      (Q6StructuralGuide.thisPoint i).2.1
      (Q6StructuralGuide.thisPoint i).2.2 = pos 8 1 0) : i=0 := by
  apply Q6StructuralOddContinuation.guide_position_injective .bad false
  exact hq

theorem guide_nonzero_no_guideEntrance (s : State) (b : Bool) (i : Fin 63)
    (hi : i≠0) (d : Direction 3) (next : State) :
    postGuideTile s b i d ≠ some (.guide false next .entrance) := by
  intro hf
  have hq : pos (Q6StructuralGuide.thisPoint i).1
      (Q6StructuralGuide.thisPoint i).2.1
      (Q6StructuralGuide.thisPoint i).2.2 ≠ pos 8 1 0 := by
    intro h
    exact hi (guide_position_zero i h)
  have hn : i.val≠0 := by intro h; exact hi (Fin.ext h)
  simp only [postGuideTile,firstGuideTile,hq,decide_false,Bool.false_and,
    false_and,Bool.false_eq_true,if_false,↓reduceIte] at hf
  unfold Q6StructuralGuide.guideTile Q6StructuralGuide.incoming
    Q6StructuralGuide.outgoing at hf
  split_ifs at hf <;> first | cases hf | contradiction

theorem guide_zero_shape (s : State) (b : Bool) :
    postGuideTile s b 0 =
      if hasTail s then
        tile2 zm (.guide false (step s b).2 .entrance)
          xp (.guide false (step s b).2 (.edge 0))
      else if isTrigger s b then
        tile2 zm .backwriteResume xp (.guide false (step s b).2 (.edge 0))
      else tile2 xm (.guide false (step s b).2 .entrance)
        xp (.guide false (step s b).2 (.edge 0)) := by
  have raw : Q6StructuralGuide.guideTile false (step s b).2 0 =
      tile2 xm (.guide false (step s b).2 .entrance)
        xp (.guide false (step s b).2 (.edge 0)) := rfl
  change firstGuideTile false s b (pos 8 1 0)
    (Q6StructuralGuide.guideTile false (step s b).2 0) = _
  rw [raw]
  funext d
  cases ht : hasTail s <;> cases hb : isTrigger s b <;>
    by_cases hx : d=xm <;> by_cases hz : d=zm <;> by_cases hp : d=xp <;>
    simp_all [firstGuideTile,tile2,xm,xp,zm]

theorem guide_entry_unique (s : State) (b : Bool) (i : Fin 63)
    (next : State) (d : Direction 3) (hd : d=xm ∨ d=zm)
    (hf : postGuideTile s b i d=some (.guide false next .entrance)) :
    postGuideTile s b i =
      tile2 d (.guide false next .entrance) xp (.guide false next (.edge 0)) := by
  have hi : i=0 := by
    by_contra hi
    exact guide_nonzero_no_guideEntrance s b i hi d next hf
  subst i
  rw [guide_zero_shape] at hf ⊢
  cases ht : hasTail s <;> cases hb : isTrigger s b <;>
    simp only [ht,hb,Bool.false_eq_true,if_false,if_true] at hf ⊢
  all_goals rcases hd with rfl | rfl
  all_goals simp only [tile2,if_pos rfl,show xm≠zm by decide,
    show xm≠xp by decide,show zm≠xm by decide,show zm≠xp by decide,if_false] at hf
  all_goals first
    | (have he := Option.some.inj hf
       have hn : (step s b).2=next := congrArg
         (fun l : Label => match l with | .guide _ q _ => q | _ => .bad) he
       rw [hn])
    | cases hf

end Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre

namespace Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader Q6StructuralStore
open Q6StructuralNativeReturn Q6StructuralStationShift Q6StructuralStation
open Q6StructuralEvenStation (reader native evenSpell spellTile family)
open Q6StructuralEvenRoute
open R5StarQ6EvenLoMarkerReceivers.NativeGeometry

private inductive LoKey where
  | one (next : State) | two (next : State) | detour
  deriving DecidableEq

private def lo_key : Label → Option LoKey
  | .north (.lo false next 1) => some (.one next)
  | .north (.lo false next 2) => some (.two next)
  | .downDown l => lo_key l
  | .backwriteIn => some .detour
  | _ => none

private def LoFree (t : PhysicalTile 3 Label) : Prop :=
  ∀ d,(t d).bind lo_key=none

private theorem lo_down_bind (v : Option Label) :
    (v.map Label.downDown).bind lo_key=v.bind lo_key := by
  cases v <;> rfl

private theorem lo_wrap_free (s : State) (t : PhysicalTile 3 Label) (ht : LoFree t) :
    LoFree (wrapNative s t) := by
  intro d
  unfold wrapNative
  split_ifs
  · rw [lo_down_bind]
    exact ht d
  · exact ht d

private theorem lo_raw_reader_free (s : State) (b : Bool) (r : Role) :
    LoFree (rawTile false s b r) := by
  intro d
  cases r <;> simp only [rawTile] <;> split_ifs <;> rfl

private theorem lo_reader_free (s : State) (b : Bool) (r : Role) :
    LoFree (reader s b r) := by
  intro d
  unfold Q6StructuralEvenStation.reader
  split_ifs
  · exact lo_raw_reader_free s b r d
  · unfold readerTile
    split_ifs
    all_goals first
      | rfl
      | exact lo_raw_reader_free s b r d
      | (rw [lo_down_bind]; exact lo_raw_reader_free s b r d)

private theorem lo_store_role_free (s : State) (b : Bool)
    (r : R5StarQ6EvenStoreReceivers.NativeGeometry.StoreRole) :
    LoFree (R5StarQ6EvenStoreReceivers.NativeGeometry.tile s b r) := by
  intro d
  cases r <;>
    simp only [R5StarQ6EvenStoreReceivers.NativeGeometry.tile,tile2,
      R5StarQ6EvenStoreReceivers.NativeGeometry.inputPort,
      R5StarQ6EvenStoreReceivers.NativeGeometry.query,
      R5StarQ6EvenStoreReceivers.NativeGeometry.wrapped]
  all_goals split_ifs <;> rfl

private theorem lo_store_free (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label)
    (ht : (q,t) ∈ (shiftedStorePiece false s b).map
      (fun (q,t) => (q,nativeStoreTile false s b q t))) : LoFree t := by
  obtain ⟨r,hr,rfl⟩ :=
    R5StarQ6EvenStoreReceivers.NativeFibre.store_source_cases s b q t ht
  exact lo_store_role_free s b r

private theorem lo_double_free (s : State) (b : Bool) (i : Fin 28) :
    LoFree (Q6StructuralEvenStation.doubleTile s b i) := by
  intro d
  unfold Q6StructuralEvenStation.doubleTile
  split_ifs <;> rfl

private theorem lo_return_free (s : State) (b : Bool)
    (i : Fin (returnPoints false (step s b).1).length) :
    LoFree (shiftedReturnTile false s b i) := by
  intro d
  unfold shiftedReturnTile returnTile
  split_ifs <;> rfl

private theorem lo_native_return_free (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (ht : LoFree t) :
    LoFree (nativeReturnTile false s b q t) := by
  intro d
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact lo_wrap_free s t ht d

private theorem lo_return_bridge_free (s : State) (b : Bool) :
    LoFree (returnBridge false s b).2 := by
  intro d
  simp only [returnBridge,tile2]
  split_ifs <;> rfl

private theorem lo_return_source_free (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (ht : (q,t) ∈ shiftedReturnPiece false s b) :
    LoFree (nativeReturnTile false s b q t) := by
  apply lo_native_return_free
  obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp ht
  dsimp only at he
  split_ifs at he <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  · rcases he with he | he
    · cases he
      exact lo_return_free s b i
    · cases he
      exact lo_return_bridge_free s b
  · cases he
    exact lo_return_free s b i

private theorem lo_marker_free (next : State) (i : Fin 90) :
    LoFree (Q6StructuralTail.markerTile false next i) := by
  intro d
  unfold Q6StructuralTail.markerTile Q6StructuralTail.markerIncoming
    Q6StructuralTail.markerOutgoing
  split_ifs <;> rfl

private theorem lo_guide_free (s : State) (b : Bool) (q : Position 3) (i : Fin 63) :
    LoFree (firstGuideTile false s b q
      (Q6StructuralGuide.guideTile false (step s b).2 i)) := by
  intro d
  unfold firstGuideTile Q6StructuralGuide.guideTile
  split_ifs <;> rfl

private theorem lo_fork_free (s : State) (b : Bool) : LoFree (forkTile false s b) := by
  intro d
  unfold forkTile
  split_ifs <;> rfl

private theorem lo_native_cases (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (hm : (q,t) ∈ native s b) :
    (∃ r : LoRole,t=lo_tile s b r) ∨ LoFree t := by
  simp only [Q6StructuralEvenStation.native,List.mem_append,or_assoc] at hm
  rcases hm with hr | hs | hd | ht | hl
  · obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    cases he
    exact Or.inr (lo_reader_free s b r)
  · exact Or.inr (lo_store_free s b q t hs)
  · split_ifs at hd
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp hd
      cases he
      exact Or.inr (lo_double_free s b i)
    · cases hd
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp ht
    cases he
    exact Or.inr (lo_return_source_free s b q0 t0 hm)
  · rw [lo_source] at hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with he | he | he
    · exact Or.inl ⟨.first,congrArg Prod.snd he⟩
    · exact Or.inl ⟨.middle,congrArg Prod.snd he⟩
    · exact Or.inl ⟨.last,congrArg Prod.snd he⟩

private theorem lo_free_contra (t : PhysicalTile 3 Label) (ht : LoFree t)
    (d : Direction 3) (l : Label) (hl : lo_key l≠none) (hf : t d=some l) : False := by
  have h := ht d
  rw [hf,Option.bind_some] at h
  exact hl h

private theorem lo_station_sources (s : State) (b : Bool) (m : PhysicalMove 3 String)
    (hm : m ∈ Q6StructuralEvenStation.stationPiece s b)
    (d : Direction 3) (l : Label) (hl : lo_key l≠none)
    (hf : m.2 d=some (evenSpell l)) :
    (∃ r : LoRole,m.2=spellTile (lo_tile s b r) ∧ lo_tile s b r d=some l) ∨
      ∃ i : Fin Q6StructuralEvenStation.detour.length,
        m.2=Q6StructuralEvenStation.detourTile i := by
  simp only [Q6StructuralEvenStation.stationPiece,List.mem_append,or_assoc] at hm
  rcases hm with hn | hd | hg
  · obtain ⟨⟨q,t⟩,hm,he⟩ := List.mem_map.mp hn
    cases he
    have ht := (spell_face_iff t d l).mp hf
    rcases List.mem_append.mp hm with hn | hm
    · rcases lo_native_cases s b q t hn with ⟨r,rfl⟩ | hfree
      · exact Or.inl ⟨r,rfl,ht⟩
      · exact (lo_free_contra t hfree d l hl ht).elim
    · split_ifs at hm
      · obtain ⟨i,hi,he⟩ := List.mem_map.mp hm
        cases he
        exact (lo_free_contra _ (lo_marker_free _ i) d l hl ht).elim
      · cases hm
  · split_ifs at hd
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp hd
      cases he
      exact Or.inr ⟨i,rfl⟩
    · cases hd
  · obtain ⟨⟨q,t⟩,hm,he⟩ := List.mem_map.mp hg
    cases he
    have ht := (spell_face_iff t d l).mp hf
    rcases List.mem_append.mp hm with hg | hf
    · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp hg
      obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
      cases he0
      cases he
      exact (lo_free_contra _ (lo_guide_free s b _ i) d l hl ht).elim
    · have he := congrArg Prod.snd (List.mem_singleton.mp hf)
      dsimp only at he
      rw [he] at ht
      exact (lo_free_contra _ (lo_fork_free s b) d l hl ht).elim

private theorem lo_family_sources (t : PhysicalTile 3 String) (ht : t ∈ family.stock)
    (d : Direction 3) (l : Label) (hl : lo_key l≠none)
    (hf : t d=some (evenSpell l)) :
    (∃ (s : State) (b : Bool) (r : LoRole),
      t=spellTile (lo_tile s b r) ∧ lo_tile s b r d=some l) ∨
      ∃ i : Fin Q6StructuralEvenStation.detour.length,
        t=Q6StructuralEvenStation.detourTile i := by
  obtain ⟨s,b,j,hj,rfl⟩ := (mem_family_iff t).mp ht
  rcases lo_station_sources s b _ (List.getElem_mem hj) d l hl hf with hr | hd
  · obtain ⟨r,he,hf⟩ := hr
    exact Or.inl ⟨s,b,r,he,hf⟩
  · exact Or.inr hd

private theorem lo_input_shape (s s' : State) (b b' : Bool) (r r' : LoRole)
    (he : lo_inputPort s b r=lo_inputPort s' b' r') :
    hasTail s=hasTail s' ∧ (step s b).2=(step s' b').2 ∧
      lo_ordinal r=lo_ordinal r' := by
  cases ht : hasTail s <;> cases ht' : hasTail s' <;>
    simp [lo_inputPort,lo_wrapped,R5StarQ6EvenStoreReceivers.NativeGeometry.wrapped,
      ht,ht'] at he
  all_goals exact ⟨by simp [ht,ht'],he.1,he.2⟩

private theorem lo_tile_shape (s s' : State) (b b' : Bool) (r : LoRole)
    (ht : hasTail s=hasTail s') (hn : (step s b).2=(step s' b').2) :
    lo_tile s b r=lo_tile s' b' r := by
  have hb := Q6StructuralReturnLoTransition.isTrigger_eq_of_next_eq s s' b b' hn
  cases r <;>
    simp only [lo_tile,lo_inputPort,lo_query,lo_output,lo_wrapped,
      R5StarQ6EvenStoreReceivers.NativeGeometry.wrapped,ht,hn,hb]

private theorem lo_internal_unique (s s' : State) (b b' : Bool)
    (r r' : LoRole) (hr : r≠.last)
    (hf : lo_tile s' b' r' xm=some (lo_query s b r)) :
    spellTile (lo_tile s' b' r')=(lo_nextMove s b r).2 := by
  cases r with
  | first =>
    have he : lo_inputPort s' b' r'=lo_inputPort s b .middle :=
      Option.some.inj ((lo_input_face s' b' r').symm.trans hf)
    obtain ⟨ht,hn,hi⟩ := lo_input_shape s' s b' b r' .middle he
    have hr' : r'=.middle := by cases r' <;> simp_all [lo_ordinal]
    subst r'
    exact congrArg spellTile (lo_tile_shape s' s b' b .middle ht hn)
  | middle =>
    have he : lo_inputPort s' b' r'=lo_inputPort s b .last :=
      Option.some.inj ((lo_input_face s' b' r').symm.trans hf)
    obtain ⟨ht,hn,hi⟩ := lo_input_shape s' s b' b r' .last he
    have hr' : r'=.last := by cases r' <;> simp_all [lo_ordinal]
    subst r'
    exact congrArg spellTile (lo_tile_shape s' s b' b .last ht hn)
  | last => exact (hr rfl).elim

private theorem lo_port_spells (s next : State) (n : Nat) :
    evenSpell (lo_wrapped s (.north (.lo false next n)))=
      Q6StructuralSpelling.labelSpell (lo_wrapped s (.north (.lo false next n))) := by
  unfold lo_wrapped R5StarQ6EvenStoreReceivers.NativeGeometry.wrapped
  split_ifs <;> rfl

private theorem lo_port_idx (s next : State) (n : Nat) :
    OwnedSpellInj.labelIdx (lo_wrapped s (.north (.lo false next n)))=0 ∨
    OwnedSpellInj.labelIdx (lo_wrapped s (.north (.lo false next n)))=1 := by
  unfold lo_wrapped R5StarQ6EvenStoreReceivers.NativeGeometry.wrapped
  split_ifs <;> simp only [OwnedSpellInj.labelIdx] <;> simp

private theorem lo_detour_no_port (s next : State) (n : Nat)
    (i : Fin Q6StructuralEvenStation.detour.length) (d : Direction 3) :
    Q6StructuralEvenStation.detourTile i d ≠
      some (evenSpell (lo_wrapped s (.north (.lo false next n)))) := by
  intro hf
  rcases detour_face i d _ hf with he | he | ⟨j,he⟩
  · rw [lo_port_spells] at he
    exact labelSpell_ne_backwriteIn _ he
  · rw [lo_port_spells] at he
    exact labelSpell_ne_backwriteResume _ he
  · rw [lo_port_spells,Q6StructuralEvenStoreStart.evenEdge_spell] at he
    have hc := congrArg String.toList he
    rw [OwnedSpellInjChars.labelSpell_eq,String.toList_ofList,String.toList_ofList] at hc
    have hk := congrArg OwnedSpellInj.labelKey hc
    rw [OwnedSpellInj.labelKey_eq,Q6StructuralEvenStoreStart.evenEdge_key] at hk
    rcases lo_port_idx s next n with h | h <;> omega

private theorem lo_internal_key (s : State) (b : Bool) (r : LoRole) (hr : r≠.last) :
    lo_key (lo_query s b r)≠none := by
  cases r with
  | first =>
    unfold lo_query lo_wrapped R5StarQ6EvenStoreReceivers.NativeGeometry.wrapped
    split_ifs
    all_goals
      change (some (LoKey.one (step s b).2) : Option LoKey) ≠ none
      intro h
      cases h
  | middle =>
    unfold lo_query lo_wrapped R5StarQ6EvenStoreReceivers.NativeGeometry.wrapped
    split_ifs
    all_goals
      change (some (LoKey.two (step s b).2) : Option LoKey) ≠ none
      intro h
      cases h
  | last =>
    exact (hr rfl).elim

theorem family_lo_internal_unique (s : State) (b : Bool) (r : LoRole)
    (hr : r≠.last) (t : PhysicalTile 3 String) (ht : t ∈ family.stock)
    (hf : t xm=some (evenSpell (lo_query s b r))) :
    t=(lo_nextMove s b r).2 := by
  rcases lo_family_sources t ht xm (lo_query s b r) (lo_internal_key s b r hr) hf with
    ⟨s',b',r',rfl,hf'⟩ | ⟨i,rfl⟩
  · exact lo_internal_unique s s' b b' r r' hr hf'
  · cases r with
    | first => exact (lo_detour_no_port s (step s b).2 1 i xm hf).elim
    | middle => exact (lo_detour_no_port s (step s b).2 2 i xm hf).elim
    | last => exact (hr rfl).elim

private theorem lo_backwriteIn_ne_edge (n : Nat) :
    Q6StructuralEvenStation.backwriteIn ≠ Q6StructuralEvenStation.backwriteEdge n := by
  intro h
  rw [backwriteIn_ofList,Q6StructuralEvenStoreStart.evenEdge_spell] at h
  have hc := congrArg String.toList h
  rw [String.toList_ofList,String.toList_ofList] at hc
  have hk := congrArg OwnedSpellInj.labelKey hc
  have hi : OwnedSpellInj.labelKey backwriteInC=10 := by decide
  rw [hi,Q6StructuralEvenStoreStart.evenEdge_key] at hk
  cases hk

private theorem lo_detour_entry_index (i : Fin Q6StructuralEvenStation.detour.length)
    (hf : Q6StructuralEvenStation.detourTile i zp=some Q6StructuralEvenStation.backwriteIn) :
    i=⟨0,lo_detour_pos⟩ := by
  unfold Q6StructuralEvenStation.detourTile at hf
  split_ifs at hf
  all_goals first
    | exact Fin.ext (by assumption)
    | exact (lo_backwriteIn_ne_edge _ (Option.some.inj hf).symm).elim
    | exact (backwriteIn_ne_resume (Option.some.inj hf).symm).elim
    | cases hf

private theorem lo_zp_none (s : State) (b : Bool) (r : LoRole) :
    lo_tile s b r zp=none := by
  cases r <;> cases ht : hasTail s <;> cases hb : isTrigger s b <;>
    simp [lo_tile,tile2,lo_output,ht,hb,xp,xm,zp,zm]

theorem family_detour_entry_unique (t : PhysicalTile 3 String) (ht : t ∈ family.stock)
    (hf : t zp=some Q6StructuralEvenStation.backwriteIn) :
    t=lo_detourFirst.2 := by
  have hkey : lo_key Label.backwriteIn≠none := by intro h; cases h
  rcases lo_family_sources t ht zp .backwriteIn hkey hf with
    ⟨s,b,r,rfl,hf'⟩ | ⟨i,rfl⟩
  · rw [lo_zp_none] at hf'
    cases hf'
  · have he := lo_detour_entry_index i hf
    exact congrArg Q6StructuralEvenStation.detourTile he

end Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre

namespace Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader Q6StructuralStore
open Q6StructuralStation Q6StructuralTail
open Q6StructuralEvenStation (evenSpell spellTile family)
open Q6StructuralEvenRoute
open R5StarQ6EvenLoMarkerReceivers.NativeGeometry

theorem post_has_key (l : Label) (hl : PostLabel l) : PostKey l=some () := by
  rcases hl with ⟨q,rfl⟩ | ⟨q,j,rfl⟩ | ⟨q,rfl⟩ <;> rfl

theorem post_noPost_contra (t : PhysicalTile 3 Label) (hn : NoPost t)
    (d : Direction 3) (l : Label) (hl : PostLabel l) (hf : t d=some l) : False := by
  have he := hn d
  rw [hf,Option.bind_some,post_has_key l hl] at he
  cases he

theorem family_marker_entry_unique (next : State) (t : PhysicalTile 3 String)
    (ht : t ∈ family.stock) (hf : t zp=some (evenSpell (.markIn false next))) :
    t=spellTile (markerTile false next 0) := by
  have hl : PostLabel (.markIn false next) := Or.inl ⟨next,rfl⟩
  obtain ⟨u,he,hs,hf⟩ := family_post_source t ht zp _ hl hf
  rw [he]
  apply congrArg spellTile
  cases hs with
  | native s b q hm =>
      exact (native_no_markIn s b q u hm next hf).elim
  | marker q i he =>
      rw [he] at hf ⊢
      exact marker_entry_unique next q i zp hf
  | guide s b i he =>
      rw [he] at hf ⊢
      exact (guide_no_markIn s b i zp next hf).elim
  | fork s b he =>
      rw [he] at hf ⊢
      exact (post_noPost_contra _ (fork_noPost s b) zp _ hl hf).elim

theorem family_marker_edge_unique (next : State) (i : Fin 90)
    (hi : i.val+1<90) (t : PhysicalTile 3 String) (ht : t ∈ family.stock)
    (hf : t (marker_output i).opposite =
      some (evenSpell (.markEdge false next i.val))) :
    t=spellTile (markerTile false next ⟨i.val+1,hi⟩) := by
  have hl : PostLabel (.markEdge false next i.val) :=
    Or.inr (Or.inl ⟨next,i.val,rfl⟩)
  obtain ⟨u,he,hs,hf⟩ := family_post_source t ht _ _ hl hf
  rw [he]
  apply congrArg spellTile
  cases hs with
  | native s b q hm =>
      exact (native_no_markEdge s b q u hm _ next i.val hf).elim
  | marker q j he =>
      rw [he] at hf ⊢
      exact marker_internal_unique next q i j hi hf
  | guide s b j he =>
      rw [he] at hf ⊢
      exact (guide_no_markEdge s b j _ next i.val hf).elim
  | fork s b he =>
      rw [he] at hf ⊢
      exact (post_noPost_contra _ (fork_noPost s b) _ _ hl hf).elim

theorem family_guide_entry_unique (next : State) (d : Direction 3)
    (hd : d=xm ∨ d=zm) (t : PhysicalTile 3 String) (ht : t ∈ family.stock)
    (hf : t d=some (evenSpell (.guide false next .entrance))) :
    t=spellTile (tile2 d (.guide false next .entrance)
      xp (.guide false next (.edge 0))) := by
  have hl : PostLabel (.guide false next .entrance) := Or.inr (Or.inr ⟨next,rfl⟩)
  obtain ⟨u,he,hs,hf⟩ := family_post_source t ht d _ hl hf
  rw [he]
  apply congrArg spellTile
  cases hs with
  | native s b q hm =>
      have hx : d≠xp := by rcases hd with rfl | rfl <;> decide
      exact (native_no_guideEntrance s b q u hm d hx next hf).elim
  | marker q i he =>
      rw [he] at hf ⊢
      exact (marker_no_guideEntrance next q i d hd hf).elim
  | guide s b i he =>
      rw [he] at hf ⊢
      exact guide_entry_unique s b i next d hd hf
  | fork s b he =>
      rw [he] at hf ⊢
      exact (post_noPost_contra _ (fork_noPost s b) d _ hl hf).elim

theorem family_marker_query_unique (s : State) (b : Bool) (i : Fin 90)
    (hs : hasTail s=true) (t : PhysicalTile 3 String) (ht : t ∈ family.stock)
    (hf : t (marker_output i).opposite=some (evenSpell (marker_query s b i))) :
    t=spellTile (marker_nextMove s b i).2 := by
  by_cases hi : i.val+1<90
  · rw [marker_query,markerOutgoing,if_pos hi] at hf
    rw [marker_nextMove,dif_pos hi]
    exact family_marker_edge_unique (step s b).2 i hi t ht hf
  · have he : i=89 := Fin.ext (by have := i.isLt; omega)
    subst i
    rw [marker_nextMove,dif_neg hi,marker_guideFirst_faces s b hs]
    change t zm=some (evenSpell (.guide false (step s b).2 .entrance)) at hf
    exact family_guide_entry_unique (step s b).2 zm (Or.inr rfl) t ht hf

theorem marker_StepOK (s : State) (b : Bool) (k : Nat)
    (hk : k < (seg s b .marker).length) :
    StepOK s b (segStart s b .marker+k) := by
  have ht := marker_tail_of_bound s b k hk
  have hi : k<90 := by simpa only [marker_length s b ht] using hk
  let i : Fin 90 := ⟨k,hi⟩
  change StepOK s b (segStart s b .marker+i.val)
  refine ⟨?_,?_,?_⟩
  · unfold Q6StructuralEvenRoute.Adjacent
    rw [marker_outDir s b ht i,marker_cell s b ht i,marker_next_cell s b ht i]
    exact marker_geometry s b i
  · unfold OutFibre
    rw [marker_outDir s b ht i,marker_cell s b ht i,marker_next_cell s b ht i]
    change spellTile (marker_move s b i).2 (marker_output i)≠none ∧
      ∀ t ∈ family.stock,
        (t (marker_output i).opposite =
          spellTile (marker_move s b i).2 (marker_output i) ↔
          t=spellTile (marker_nextMove s b i).2)
    rw [spellTile_face,marker_output_face,Option.map_some]
    constructor
    · intro h
      cases h
    · intro t hm
      constructor
      · exact family_marker_query_unique s b i ht t hm
      · rintro rfl
        exact (spell_face_iff _ _ _).mpr (marker_next_input s b ht i)
  · intro d hd
    rw [marker_cell s b ht i] at hd
    change spellTile (marker_move s b i).2 d ≠ none at hd
    have hn : (marker_move s b i).2 d ≠ none := by
      intro he
      rw [spellTile_face,he] at hd
      exact hd rfl
    rcases marker_tile_support s b i d hn with hin | hout
    · exact Or.inl (hin.trans (marker_inDir s b ht i).symm)
    · exact Or.inr (Or.inl (hout.trans (marker_outDir s b ht i).symm))

end Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre

namespace Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader Q6StructuralStore
open Q6StructuralEvenStation (evenSpell spellTile family)
open Q6StructuralEvenRoute
open R5StarQ6EvenLoMarkerReceivers.NativeGeometry

theorem family_lo_query_unique (s : State) (b : Bool) (r : LoRole)
    (t : PhysicalTile 3 String) (hstock : t ∈ family.stock)
    (hf : t (lo_output s b r).opposite=some (evenSpell (lo_query s b r))) :
    t=(lo_nextMove s b r).2 := by
  cases r with
  | first => exact family_lo_internal_unique s b .first (by decide) t hstock hf
  | middle => exact family_lo_internal_unique s b .middle (by decide) t hstock hf
  | last =>
    cases ht : hasTail s with
    | true =>
      simp only [lo_output,lo_query,ht,Bool.true_or,if_true] at hf
      simp only [lo_nextMove,lo_exitMove,ht,if_true,lo_markerFirst]
      exact family_marker_entry_unique (step s b).2 t hstock hf
    | false =>
      cases hb : isTrigger s b with
      | true =>
        simp only [lo_output,lo_query,ht,hb,Bool.false_or,Bool.false_eq_true,if_false,if_true] at hf
        simp only [lo_nextMove,lo_exitMove,ht,hb,Bool.false_eq_true,if_false,if_true]
        exact family_detour_entry_unique t hstock hf
      | false =>
        simp only [lo_output,lo_query,ht,hb,Bool.false_or,Bool.false_eq_true,if_false] at hf
        simp only [lo_nextMove,lo_exitMove,ht,hb,Bool.false_eq_true,if_false]
        rw [lo_guideFirst_faces s b ht hb]
        exact family_guide_entry_unique (step s b).2 xm (Or.inl rfl) t hstock hf

theorem lo_role_OutFibre (s : State) (b : Bool) (r : LoRole) :
    OutFibre s b (segStart s b .lo+lo_ordinal r) := by
  unfold OutFibre
  rw [lo_role_outDir,lo_cell_role,lo_cell_next]
  change spellTile (lo_tile s b r) (lo_output s b r)≠none ∧
    ∀ t ∈ family.stock,
      (t (lo_output s b r).opposite=spellTile (lo_tile s b r) (lo_output s b r) ↔
        t=(lo_nextMove s b r).2)
  rw [spellTile_face,lo_output_face,Option.map_some]
  constructor
  · intro h
    cases h
  · intro t ht
    constructor
    · exact family_lo_query_unique s b r t ht
    · rintro rfl
      exact lo_next_input s b r

theorem lo_StepOK (s : State) (b : Bool) (i : Nat)
    (hi : i<(seg s b .lo).length) :
    StepOK s b (segStart s b .lo+i) := by
  rw [lo_length] at hi
  obtain ⟨r,he⟩ := lo_role_of_ordinal i hi
  rw [←he]
  refine ⟨?_,lo_role_OutFibre s b r,lo_role_support s b r⟩
  unfold Q6StructuralEvenRoute.Adjacent
  rw [lo_role_outDir,lo_cell_role,lo_cell_next]
  exact lo_role_geometry s b r

end Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre

namespace Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader
open Q6StructuralEvenRoute

theorem lo_not_en (s : State) (b : Bool) (i : Nat) :
    4<segStart s b .lo+i := by
  have hr : (seg s b .reader).length=8 := rfl
  simp only [segStart,before,List.length_append,hr]
  omega

theorem lo_next_bound (s : State) (b : Bool) (i : Nat)
    (hi : i<(seg s b .lo).length) :
    segStart s b .lo+i+1<(route s b).length := by
  obtain ⟨rest,he⟩ := lo_after_prefix s b
  have hlen : (route s b).length=
      (before s b .lo).length+(seg s b .lo).length+(rest.length+1) := by
    rw [route_split s b .lo,he]
    simp only [List.length_append,List.length_cons]
  dsimp only [segStart]
  omega

end Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry

namespace Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader
open Q6StructuralEvenStation (spellTile evenSpell)
open Q6StructuralEvenRoute
open OwnedFrame (turnJ turnJ_opp tile_face)

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory P5SeamRepair.r5InventorySeam

/-- This intermediate fact is produced from the original source constructors. -/
def OutputGood (s : State) (b : Bool) (k : Nat) : Prop :=
  ∃ l : Label, (cell s b k).2 (outDir s b k) = some (evenSpell l) ∧
    OutputLabels.Good l

private theorem route_output_receiver
    (turn : Fin 4) (s : State) (b : Bool) (k : Nat)
    (hk : k < (route s b).length) (hs : StepOK s b k)
    (hg : OutputGood s b k)
    (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn (outDir s b k)).opposite =
      ((cell s b k).2 (outDir s b k)).map (FrozenFrames.label turn)) :
    u = FrozenFrames.tile turn (cell s b (k + 1)).2 := by
  obtain ⟨l, hl, hgood⟩ := hg
  have hf' : u (turnJ turn (outDir s b k).opposite) =
      some (FrozenFrames.label turn (evenSpell l)) := by
    simpa only [turnJ_opp, hl, Option.map_some] using hf
  rcases R5StarQ6EvenStationOwnership.star_owned turn _ (cell_mem s b k hk)
      (outDir s b k) _ hl hgood.evenNs (outDir s b k).opposite u hu hf' with
      ⟨y, hy, he⟩ | ⟨hdone, _⟩ | ⟨_, _, hhead⟩
  · obtain ⟨hym, hyf⟩ := Family.mem_fibre.mp hy
    have hnext : y = (cell s b (k + 1)).2 :=
      (hs.2.1.2 y hym).mp (hyf.trans hl.symm)
    exact he.trans (congrArg (FrozenFrames.tile turn) hnext)
  · exact (hgood.not_done hdone).elim
  · exact (hgood.not_head hhead).elim

private theorem route_positive_contact
    (turn : Fin 4) (s : State) (b : Bool) (k : Nat)
    (hk : k < (route s b).length) (hk4 : k ≠ 4)
    (hs : StepOK s b k) (hg : OutputGood s b k)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength R5Platform.glue.interactionLaw
      (FrozenFrames.tile turn (cell s b k).2) u e) :
    e = turnJ turn (inDir s b k) ∨
      (u = FrozenFrames.tile turn (cell s b (k + 1)).2 ∧
        e.opposite = turnJ turn (inDir s b (k + 1))) := by
  obtain ⟨d, rfl⟩ : ∃ d, e = turnJ turn d :=
    ⟨(turnJ turn).symm e, by simp⟩
  obtain ⟨l, hsource, hrecv⟩ := R5StarOrientationProjection.positive_faces _ _ _ hp
  have hnonblank : (cell s b k).2 d ≠ none := by
    intro hn
    rw [tile_face, hn] at hsource
    cases hsource
  rcases hs.2.2 d hnonblank with hin | hout | ⟨hen, _⟩
  · exact Or.inl (congrArg (turnJ turn) hin)
  · subst d
    right
    constructor
    · apply route_output_receiver turn s b k hk hs hg u hu
      exact hrecv.trans (hsource.symm.trans (tile_face turn (cell s b k).2
        (outDir s b k)))
    · change (turnJ turn (outDir s b k)).opposite =
        turnJ turn (outDir s b k).opposite
      exact (turnJ_opp turn (outDir s b k)).symm
  · exact (hk4 hen).elim

theorem reader_length (s : State) (b : Bool) :
    (seg s b .reader).length = 8 := by
  simp only [seg, spellMoves, readerRoles, List.length_map,
    List.length_cons, List.length_nil]

theorem lo_index_gt_four (s : State) (b : Bool) (i : Nat) :
    4 < segStart s b .lo + i := by
  simp only [segStart, before, List.length_append, reader_length]
  omega

theorem marker_index_gt_four (s : State) (b : Bool) (i : Nat) :
    4 < segStart s b .marker + i := by
  simp only [segStart, before, List.length_append, reader_length]
  omega

end Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers

namespace Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader
open Q6StructuralEvenStation (spellTile evenSpell)
open Q6StructuralEvenRoute
open OwnedFrame (turnJ)
open NativeGeometry

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory P5SeamRepair.r5InventorySeam

private theorem lo_query_good (s : State) (b : Bool) (r : LoRole) :
    OutputLabels.Good (lo_query s b r) := by
  cases r with
  | first =>
    change OutputLabels.Good
      (if hasTail s then .downDown (.north (.lo false (step s b).2 1))
        else .north (.lo false (step s b).2 1))
    split_ifs
    · exact OutputLabels.Good.wrappedLo _ _
    · exact OutputLabels.Good.lo _ _ (OwnedFrame.step_ne_head s b)
  | middle =>
    change OutputLabels.Good
      (if hasTail s then .downDown (.north (.lo false (step s b).2 2))
        else .north (.lo false (step s b).2 2))
    split_ifs
    · exact OutputLabels.Good.wrappedLo _ _
    · exact OutputLabels.Good.lo _ _ (OwnedFrame.step_ne_head s b)
  | last =>
    change OutputLabels.Good
      (if hasTail s then .markIn false (step s b).2
        else if isTrigger s b then .backwriteIn
        else .guide false (step s b).2 .entrance)
    split_ifs <;> first
      | exact OutputLabels.Good.markIn _
      | exact OutputLabels.Good.backwriteIn
      | exact OutputLabels.Good.guide _

private theorem marker_query_good (s : State) (b : Bool) (i : Fin 90) :
    OutputLabels.Good (marker_query s b i) := by
  unfold marker_query Q6StructuralTail.markerOutgoing
  split_ifs
  · exact OutputLabels.Good.markEdge _ _
  · exact OutputLabels.Good.guide _

theorem lo_role_output_label (s : State) (b : Bool) (r : LoRole) :
    (cell s b (segStart s b .lo + lo_ordinal r)).2
        (outDir s b (segStart s b .lo + lo_ordinal r)) =
      some (evenSpell (lo_query s b r)) := by
  rw [lo_role_outDir, lo_cell_role]
  change spellTile (lo_tile s b r) (lo_output s b r) =
    some (evenSpell (lo_query s b r))
  exact (spell_face_iff _ _ _).mpr (lo_output_face s b r)

private theorem marker_role_output_label (s : State) (b : Bool)
    (ht : hasTail s = true) (i : Fin 90) :
    (cell s b (segStart s b .marker + i.val)).2
        (outDir s b (segStart s b .marker + i.val)) =
      some (evenSpell (marker_query s b i)) := by
  rw [marker_outDir s b ht i, marker_cell s b ht i]
  change spellTile (marker_move s b i).2 (marker_output i) =
    some (evenSpell (marker_query s b i))
  exact (spell_face_iff _ _ _).mpr (marker_output_face s b i)

private theorem lo_output_good (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .lo).length) :
    OutputGood s b (segStart s b .lo + i) := by
  rw [lo_length] at hi
  obtain ⟨r, he⟩ := lo_role_of_ordinal i hi
  rw [← he]
  exact ⟨lo_query s b r, lo_role_output_label s b r, lo_query_good s b r⟩

private theorem marker_output_good (s : State) (b : Bool) (k : Nat)
    (hk : k < (seg s b .marker).length) :
    OutputGood s b (segStart s b .marker + k) := by
  have ht := marker_tail_of_bound s b k hk
  have hi : k < 90 := by simpa only [marker_length s b ht] using hk
  let i : Fin 90 := ⟨k, hi⟩
  change OutputGood s b (segStart s b .marker + i.val)
  exact ⟨marker_query s b i, marker_role_output_label s b ht i,
    marker_query_good s b i⟩

/-- All original LO roles, including the conditional last output.
The entire original tile is retained by the source equation. -/
theorem lo_source_spec (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .lo).length) :
    ∃ r : LoRole, lo_ordinal r = i ∧
      cell s b (segStart s b .lo + i) = lo_spelledMove s b r ∧
      inDir s b (segStart s b .lo + i) = xm ∧
      outDir s b (segStart s b .lo + i) = lo_output s b r ∧
      (cell s b (segStart s b .lo + i)).2
          (outDir s b (segStart s b .lo + i)) =
        some (evenSpell (lo_query s b r)) := by
  rw [lo_length] at hi
  obtain ⟨r, he⟩ := lo_role_of_ordinal i hi
  refine ⟨r, he, ?_, ?_, ?_, ?_⟩
  · simpa only [he] using lo_cell_role s b r
  · simpa only [he] using lo_role_inDir s b r
  · simpa only [he] using lo_role_outDir s b r
  · simpa only [he] using lo_role_output_label s b r

/-- Every original MARKER ordinal gives its original indexed tile,
its input/output directions, and its actual output label. -/
theorem marker_source_spec (s : State) (b : Bool) (k : Nat)
    (hk : k < (seg s b .marker).length) :
    ∃ i : Fin 90, i.val = k ∧
      cell s b (segStart s b .marker + k) = marker_spelledMove s b i ∧
      inDir s b (segStart s b .marker + k) = marker_input i ∧
      outDir s b (segStart s b .marker + k) = marker_output i ∧
      (cell s b (segStart s b .marker + k)).2
          (outDir s b (segStart s b .marker + k)) =
        some (evenSpell (marker_query s b i)) := by
  have ht := marker_tail_of_bound s b k hk
  have hi : k < 90 := by simpa only [marker_length s b ht] using hk
  let i : Fin 90 := ⟨k, hi⟩
  exact ⟨i, rfl, marker_cell s b ht i, marker_inDir s b ht i,
    marker_outDir s b ht i, marker_role_output_label s b ht i⟩

/-- The whole-star receiver of the actual framed LO output is the
exact next original even-core tile. -/
theorem lo_output_receiver
    (turn : Fin 4) (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .lo).length)
    (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn (outDir s b (segStart s b .lo + i))).opposite =
      ((cell s b (segStart s b .lo + i)).2
        (outDir s b (segStart s b .lo + i))).map (FrozenFrames.label turn)) :
    u = FrozenFrames.tile turn
      (cell s b (segStart s b .lo + i + 1)).2 := by
  exact route_output_receiver turn s b (segStart s b .lo + i)
    (segStart_le s b .lo i hi)
    (NativeFibre.lo_StepOK s b i hi)
    (lo_output_good s b i hi) u hu hf

/-- The whole-star receiver of the actual framed MARKER output is
the exact next original even-core tile, also at the last ordinal. -/
theorem marker_output_receiver
    (turn : Fin 4) (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .marker).length)
    (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn (outDir s b (segStart s b .marker + i))).opposite =
      ((cell s b (segStart s b .marker + i)).2
        (outDir s b (segStart s b .marker + i))).map (FrozenFrames.label turn)) :
    u = FrozenFrames.tile turn
      (cell s b (segStart s b .marker + i + 1)).2 := by
  exact route_output_receiver turn s b (segStart s b .marker + i)
    (segStart_le s b .marker i hi)
    (NativeFibre.marker_StepOK s b i hi)
    (marker_output_good s b i hi) u hu hf

/-- The original full-domain positive-contact split for every LO ordinal. -/
theorem lo_positive_contact
    (turn : Fin 4) (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .lo).length)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength R5Platform.glue.interactionLaw
      (FrozenFrames.tile turn (cell s b (segStart s b .lo + i)).2) u e) :
    e = turnJ turn (inDir s b (segStart s b .lo + i)) ∨
      (u = FrozenFrames.tile turn (cell s b (segStart s b .lo + i + 1)).2 ∧
        e.opposite = turnJ turn (inDir s b (segStart s b .lo + i + 1))) := by
  exact route_positive_contact turn s b (segStart s b .lo + i)
    (segStart_le s b .lo i hi)
    (ne_of_gt (lo_index_gt_four s b i))
    (NativeFibre.lo_StepOK s b i hi)
    (lo_output_good s b i hi) u e hu hp

/-- The original full-domain positive-contact split for every MARKER ordinal. -/
theorem marker_positive_contact
    (turn : Fin 4) (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .marker).length)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength R5Platform.glue.interactionLaw
      (FrozenFrames.tile turn (cell s b (segStart s b .marker + i)).2) u e) :
    e = turnJ turn (inDir s b (segStart s b .marker + i)) ∨
      (u = FrozenFrames.tile turn (cell s b (segStart s b .marker + i + 1)).2 ∧
        e.opposite = turnJ turn (inDir s b (segStart s b .marker + i + 1))) := by
  exact route_positive_contact turn s b (segStart s b .marker + i)
    (segStart_le s b .marker i hi)
    (ne_of_gt (marker_index_gt_four s b i))
    (NativeFibre.marker_StepOK s b i hi)
    (marker_output_good s b i hi) u e hu hp

/-- These are proved from the original source, rather than supplied
as per-occurrence receiver certificates. -/
theorem lo_stepOK (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .lo).length) :
    StepOK s b (segStart s b .lo + i) :=
  NativeFibre.lo_StepOK s b i hi

theorem marker_stepOK (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .marker).length) :
    StepOK s b (segStart s b .marker + i) :=
  NativeFibre.marker_StepOK s b i hi

theorem lo_next_bound (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .lo).length) :
    segStart s b .lo + i + 1 < (route s b).length :=
  NativeGeometry.lo_next_bound s b i hi

theorem marker_next_bound (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .marker).length) :
    segStart s b .marker + i + 1 < (route s b).length := by
  have ht := marker_tail_of_bound s b i hi
  have hm := marker_length s b ht
  have hg : 0 < (seg s b .guide).length := by
    obtain ⟨rest, hr⟩ := marker_guide_prefix s b
    rw [hr]
    simp only [List.length_cons]
    omega
  have hb := segStart_le s b .guide 0 hg
  rw [marker_guide_start s b ht, Nat.add_zero] at hb
  omega

/-- A reachable MARKER ordinal forces the original DETOUR segment
to be empty. There is no MARKER-to-DETOUR boundary in this source. -/
theorem marker_detour_empty (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .marker).length) :
    seg s b .detour = [] := by
  have ht := marker_tail_of_bound s b i hi
  simp only [seg, marker_tail_not_trigger s b ht, Bool.false_eq_true, if_false]

/-- The last LO occurrence enters the authentic conditional
MARKER, DETOUR, or GUIDE source head. -/
theorem lo_last_next_cell (s : State) (b : Bool) :
    cell s b (segStart s b .lo + (seg s b .lo).length) = lo_exitMove s b := by
  rw [lo_length]
  exact lo_cell_exit s b

/-- The last MARKER occurrence enters the original patched GUIDE head. -/
theorem marker_last_next_cell (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .marker).length) :
    cell s b (segStart s b .marker + (seg s b .marker).length) =
      marker_spellMove (marker_guideFirst s b) := by
  have ht := marker_tail_of_bound s b i hi
  have h := marker_next_cell s b ht (89 : Fin 90)
  have hn : ¬ ((89 : Fin 90).val + 1 < 90) := by decide
  rw [marker_nextMove, dif_neg hn] at h
  have he : segStart s b .marker + (89 : Fin 90).val + 1 =
      segStart s b .marker + 90 := by omega
  rw [he] at h
  rw [marker_length s b ht]
  exact h

/-- All three genuine last-LO receivers, selected by the original
source parameters, with the full original successor tile. -/
theorem lo_last_output_receiver (turn : Fin 4) (s : State) (b : Bool)
    (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn (if hasTail s || isTrigger s b then zm else xp)).opposite =
      some (FrozenFrames.label turn
        (evenSpell (if hasTail s then .markIn false (step s b).2
          else if isTrigger s b then .backwriteIn
          else .guide false (step s b).2 .entrance)))) :
    u = FrozenFrames.tile turn (lo_exitMove s b).2 := by
  have hi : lo_ordinal .last < (seg s b .lo).length := by
    rw [lo_length]
    exact lo_ordinal_bound .last
  have hf' :
      u (turnJ turn
          (outDir s b (segStart s b .lo + lo_ordinal .last))).opposite =
        ((cell s b (segStart s b .lo + lo_ordinal .last)).2
          (outDir s b (segStart s b .lo + lo_ordinal .last))).map
            (FrozenFrames.label turn) := by
    rw [lo_role_output_label s b .last, lo_role_outDir s b .last, Option.map_some]
    exact hf
  have h := lo_output_receiver turn s b (lo_ordinal .last) hi u hu hf'
  rw [lo_cell_next s b .last] at h
  exact h

/-- The last MARKER output receives the original patched GUIDE0
tile on its zm input. Existence of a MARKER ordinal discharges the tail guard. -/
theorem marker_last_output_receiver
    (turn : Fin 4) (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .marker).length)
    (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn zp).opposite =
      some (FrozenFrames.label turn (evenSpell (.guide false (step s b).2 .entrance)))) :
    u = FrozenFrames.tile turn (spellTile (marker_guideFirst s b).2) := by
  have ht := marker_tail_of_bound s b i hi
  have h89 : (89 : Fin 90).val < (seg s b .marker).length := by
    rw [marker_length s b ht]
    exact (89 : Fin 90).isLt
  have hd : marker_output (89 : Fin 90) = zp := by
    decide
  have hf' :
      u (turnJ turn
          (outDir s b (segStart s b .marker + (89 : Fin 90).val))).opposite =
        ((cell s b (segStart s b .marker + (89 : Fin 90).val)).2
          (outDir s b (segStart s b .marker + (89 : Fin 90).val))).map
            (FrozenFrames.label turn) := by
    rw [marker_role_output_label s b ht (89 : Fin 90),
      marker_outDir s b ht (89 : Fin 90), hd, Option.map_some]
    exact hf
  have h := marker_output_receiver turn s b (89 : Fin 90).val h89 u hu hf'
  rw [marker_next_cell s b ht (89 : Fin 90)] at h
  have hn : ¬ ((89 : Fin 90).val + 1 < 90) := by
    decide
  rw [marker_nextMove, dif_neg hn] at h
  exact h

end Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers

#check @Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.lo_source_spec
#check @Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.marker_source_spec
#check @Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.lo_output_receiver
#check @Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.marker_output_receiver
#check @Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.lo_positive_contact
#check @Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.marker_positive_contact
#check @Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.lo_last_output_receiver
#check @Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.marker_last_output_receiver

#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.OutputLabels.Good.even
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.OutputLabels.Good.not_launch
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.OutputLabels.Good.evenNs
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.OutputLabels.Good.not_done
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.OutputLabels.Good.not_head
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.lo_input_ne_output
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.lo_input_face
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.lo_output_face
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.lo_tile_support
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.lo_shift
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.lo_native_first
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.lo_native_middle
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.lo_native_last
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.lo_source
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.lo_segment
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.lo_length
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.lo_ordinal_bound
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.lo_role_of_ordinal
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.lo_cell_role
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.lo_detour_head
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.lo_detour_pos
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.lo_detourFirst_position
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.lo_guideFirst_faces
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.lo_marker_prefix
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.lo_detour_prefix
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.lo_guide_prefix
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.lo_after_prefix
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.lo_cell_exit
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.lo_cell_next
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.lo_role_geometry
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.lo_role_outDir
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.lo_marker_start
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.lo_last_outDir_tail
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.lo_return_suffix
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.lo_before_suffix
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.lo_start_pos
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.lo_predecessor_position
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.lo_role_inDir
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.lo_role_support
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.lo_next_input
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.marker_tail_not_trigger
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.marker_tail_of_bound
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.marker_segment
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.marker_length
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.marker_cell
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.marker_input_face
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.marker_input_ne_output
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.marker_output_face
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.marker_tile_support
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.marker_guideFirst_faces
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.marker_guide_prefix
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.marker_guide_start
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.marker_next_cell
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.marker_geometry
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.marker_outDir
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.marker_next_input
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.marker_inDir
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.pure_noPost
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.map_noPost
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.wrap_noPost
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.reader_noPost
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.nativeStore_noPost
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.double_noPost
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.nativeReturn_noPost
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.fork_noPost
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.native_post_source
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.nativeLo_post
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.native_post
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.native_no_markIn
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.native_no_markEdge
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.native_no_guideEntrance
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.post_spells
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.post_idx
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.detour_no_post
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.station_post_source
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.family_post_source
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.marker_entry_unique
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.marker_edge_index
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.marker_producer_not_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.marker_internal_unique
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.marker_no_guideEntrance
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.guide_no_markIn
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.guide_no_markEdge
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.guide_position_zero
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.guide_nonzero_no_guideEntrance
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.guide_zero_shape
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.guide_entry_unique
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.family_lo_internal_unique
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.family_detour_entry_unique
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.post_has_key
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.post_noPost_contra
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.family_marker_entry_unique
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.family_marker_edge_unique
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.family_guide_entry_unique
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.family_marker_query_unique
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.marker_StepOK
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.family_lo_query_unique
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.lo_role_OutFibre
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeFibre.lo_StepOK
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.lo_not_en
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.NativeGeometry.lo_next_bound
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.reader_length
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.lo_index_gt_four
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.marker_index_gt_four
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.lo_role_output_label
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.lo_source_spec
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.marker_source_spec
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.lo_output_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.marker_output_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.lo_positive_contact
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.marker_positive_contact
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.lo_stepOK
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.marker_stepOK
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.lo_next_bound
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.marker_next_bound
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.marker_detour_empty
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.lo_last_next_cell
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.marker_last_next_cell
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.lo_last_output_receiver
#print axioms Tile.Section4.Round3.R5StarQ6EvenLoMarkerReceivers.marker_last_output_receiver
