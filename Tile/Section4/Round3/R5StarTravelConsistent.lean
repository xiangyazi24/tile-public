/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarArmPasses
import Tile.Section4.Round3.R5StarDispatchCube
import Tile.Section4.Round3.R5StarLiftCopyConsistent

/-!
# Position consistency of the actual TRAVEL source lists

Local stations retain their actual prefix control states and read bits. The
return is its emitted reset-tail head followed by the original keyed body.
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarTravelConsistent
open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.U4
open R5Lift1J (Parity Pt Ent P3 parentC)
open R5OutBtermLiftJ (P P_injective)
open R5ChainLiftOutBox (sx)
open R5StarOutgoingSource (SourcePiece WordVersion NativeFrame Engine)
noncomputable section

/-- Every source TRAVEL station retains exactly the annotated native cells. -/
theorem native_station_positions (p : Parity) (s : TravelTrvR5Control.State) (b : Bool) :
    (TravelTrvR5Station.stationPiece p s b).map Prod.fst =
    (R5TravelJ.entsT p b (TravelTrvR5Control.written s b)).map (fun en => P en.c) := by
  rw [R5TravelJ.stationPiece_eqT,←R5TravelJ.entsT_map]
  simp only [List.map_map,Function.comp_def,R5Lift1J.relabelMove]

/-- Each actual local station has distinct positions. -/
theorem native_station_positions_nodup (p : Parity) (s : TravelTrvR5Control.State) (b : Bool) :
    ((TravelTrvR5Station.stationPiece p s b).map Prod.fst).Nodup := by
  rw [native_station_positions]
  simpa only [List.map_map,Function.comp_def] using
    ((R5TravelJ.allShapesT p b (TravelTrvR5Control.written s b)).cells).map P_injective

/-- The actual reset-tail head is not in the emitted body; the whole
source return, with that head retained, has distinct positions. -/
theorem native_route_positions_nodup (p : Parity) (k : TravelTrvR5Key.Key) (m : Nat) :
    ((R5TravelJ.trvRoute p k m).map Prod.fst).Nodup := by
  have hfull : ((R5OutBtermLiftJ.routeM m).map Prod.fst).Nodup := by
    rw [R5OutBtermLiftJ.routeM_fst]
    exact (R5OutBtermLiftJ.cellsM_nodup m).map P_injective
  have hbody : ((R5OutBtermLiftJ.bodyM m).map Prod.fst).Nodup := by
    rw [R5OutBtermLiftJ.routeM_eq,List.map_append] at hfull
    exact (List.nodup_append.mp hfull).1
  have hhead : P (R5OutBtermLiftJ.headCell m) ∉
      ((R5OutBtermLiftJ.bodyM m).map Prod.fst) := by
    intro hm
    have hf : P (R5OutBtermLiftJ.headCell m) ∈
        ((R5OutBtermLiftJ.routeM m).map Prod.fst) := by
      rw [R5OutBtermLiftJ.routeM_eq,List.map_append]
      exact List.mem_append_left _ hm
    rw [R5OutBtermLiftJ.routeM_fst] at hf
    obtain ⟨c,hc,he⟩ := List.mem_map.mp hf
    have he' := P_injective he
    subst c
    exact R5OutBtermLiftJ.cellsM_off m _ hc (by simp [R5OutBtermLiftJ.blockersL])
  have hsrc := List.nodup_cons.mpr ⟨hhead,hbody⟩
  simpa only [R5TravelJ.trvRoute,R5TravelJ.outRouteRL,List.map_map,List.map_cons,
    Function.comp_def,R5Lift1J.relabelMove] using hsrc

/-- The native station slabs separate distinct positive source columns. -/
theorem native_station_columns_disjoint (p : Parity) (b w c v : Bool)
    (a z : Ent) (ha : a ∈ R5TravelJ.entsT p b w) (hz : z ∈ R5TravelJ.entsT p c v)
    (i j : Nat) (hij : i < j) :
    sx (32*(i : Int)) a.c ≠ sx (32*(j : Int)) z.c := by
  obtain ⟨hax,hal,har⟩ := (R5TravelJ.allShapesT p b w).slab a ha
  obtain ⟨hzx,hzl,hzr⟩ := (R5TravelJ.allShapesT p c v).slab z hz
  intro he
  have hx := congrArg Prod.fst he
  have hy := congrArg (fun q : Pt => q.2.1) he
  have hh := congrArg (fun q : Pt => q.2.2) he
  simp only [sx] at hx hy hh
  have hij' : (i : Int) < j := by exact_mod_cast hij
  have hright : a.c.1=31 := by omega
  have hleft : z.c.1= -1 := by omega
  obtain ⟨hboundary,hnot⟩ := hzl hleft
  rcases har hright with haend | haband
  · apply hnot
    apply Prod.ext hleft
    apply Prod.ext
    · have heq : a.c.2.1 = 1 := congrArg (fun q : Pt => q.2.1) haend
      simp only [parentC]
      omega
    · have heq : a.c.2.2 = 0 := congrArg (fun q : Pt => q.2.2) haend
      simp only [parentC]
      omega
  · rcases hboundary with hhigh | hlow <;> omega


/-- The actual source station uses the positive column index, its actual
prefix control state and its actual read bit. -/
theorem station_positions (w : WordVersion) (p : Parity) (mode : TravelTrvR5Key.Mode)
    (c : Fin w.bits.length) (turn : Fin 4) :
    ((SourcePiece.travelStation w p mode c).moves turn).map Prod.fst =
    (R5TravelJ.entsT p (w.bits[c.val])
      (TravelTrvR5Control.written (Engine.stateAt (.travel mode) w.bits c.val)
        (w.bits[c.val]))).map (fun en => P (sx (32*(c.val : Int)) en.c)) := by
  simp only [SourcePiece.moves,R5StarOutgoingSource.shiftMoves,List.map_map,Function.comp_def]
  change (TravelTrvR5Station.stationPiece p
      (Engine.stateAt (.travel mode) w.bits c.val) (w.bits[c.val])).map
      (fun m => Position.translate (R5StarOutgoingSource.columnOrigin w.bits.length c.val) m.1) = _
  have h := congrArg (List.map (Position.translate
    (R5StarOutgoingSource.columnOrigin w.bits.length c.val)))
    (native_station_positions p (Engine.stateAt (.travel mode) w.bits c.val) (w.bits[c.val]))
  simp only [List.map_map,Function.comp_def] at h
  rw [h]
  apply List.map_congr_left
  intro en hen
  rw [R5StarDispatchCube.columnOrigin_coords _ _ c.isLt]
  funext q
  fin_cases q <;> simp [P,sx,Position.translate,add_comm]

/-- Distinct actual station columns share no source position. -/
theorem station_positions_disjoint (w : WordVersion) (p : Parity) (mode : TravelTrvR5Key.Mode)
    (c d : Fin w.bits.length) (hcd : c ≠ d) (turn : Fin 4) :
    List.Disjoint (((SourcePiece.travelStation w p mode c).moves turn).map Prod.fst)
      (((SourcePiece.travelStation w p mode d).moves turn).map Prod.fst) := by
  intro q hqc hqd
  rw [station_positions] at hqc hqd
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hqc
  obtain ⟨z,hz,he⟩ := List.mem_map.mp hqd
  have hh := P_injective he
  rcases lt_or_gt_of_ne (show c.val ≠ d.val from fun h => hcd (Fin.ext h)) with hlt | hgt
  · exact native_station_columns_disjoint p _ _ _ _ a z ha hz c.val d.val hlt hh.symm
  · exact native_station_columns_disjoint p _ _ _ _ z a hz ha d.val c.val hgt hh

/-- Every actual source station has distinct positions after its column shift. -/
theorem station_positions_nodup (w : WordVersion) (p : Parity) (mode : TravelTrvR5Key.Mode)
    (c : Fin w.bits.length) (turn : Fin 4) :
    (((SourcePiece.travelStation w p mode c).moves turn).map Prod.fst).Nodup := by
  have h := native_station_positions_nodup p
    (Engine.stateAt (.travel mode) w.bits c.val) (w.bits[c.val])
  have hs := h.map (Position.translate_injective
    (R5StarOutgoingSource.columnOrigin w.bits.length c.val))
  simpa only [SourcePiece.moves,R5StarOutgoingSource.shiftMoves,List.map_map,
    Function.comp_def] using hs

/-- All actual stations together have distinct source positions. -/
theorem stations_positions_nodup (w : WordVersion) (p : Parity)
    (mode : TravelTrvR5Key.Mode) (turn : Fin 4) :
    (((List.finRange w.bits.length).flatMap fun c =>
      (SourcePiece.travelStation w p mode c).moves turn).map Prod.fst).Nodup := by
  rw [List.map_flatMap,List.nodup_flatMap]
  refine ⟨fun c hc => station_positions_nodup w p mode c turn,?_⟩
  exact (List.nodup_finRange _).pairwise_of_forall_ne
    (fun c hc d hd hcd => station_positions_disjoint w p mode c d hcd turn)

/-- The actual rendered return retains its reset-tail head and has distinct
positions for the original word and actual live key. -/
theorem route_positions_nodup (w : WordVersion) (p : Parity) (mode : TravelTrvR5Key.Mode)
    (key : TravelTrvR5Key.Key)
    (live : TravelTrvR5Control.finalKey (Engine.finalState (.travel mode) w.bits)=some (.live key))
    (turn : Fin 4) :
    (((SourcePiece.travelRoute w p mode key live).moves turn).map Prod.fst).Nodup := by
  simpa only [SourcePiece.moves,List.map_map,Function.comp_def] using
    native_route_positions_nodup p key (w.bits.length-1)

/-- The point map of the installed +7 shear. -/
def shearCell (c : Pt) : Pt :=
  (c.1,c.2.1,c.2.2 + if 13 ≤ c.2.1 then 7 else 0)

/-- The shear leaves x translations independent of the y threshold. -/
theorem shearCell_sx (d : Int) (c : Pt) :
    shearCell (sx d c) = sx d (shearCell c) := rfl

/-- Even when its faces are repaired, the pending previous move is emitted
at its retained position. -/
theorem shearGoL_previous_mem (old shifted : R5Lift1J.MoveL) (rest : List R5Lift1J.MoveL) :
    shifted.1 ∈ (R5Lift1J.shearGoL old shifted rest).map Prod.fst := by
  cases rest with
  | nil => exact List.mem_singleton_self _
  | cons cur rest =>
    simp only [R5Lift1J.shearGoL]
    split_ifs <;> exact List.mem_cons_self

/-- Every original tail vertex occurs at its shifted position. Bridge
insertion and face edits do not remove original vertices. -/
theorem shearGoL_tail_mem (rest : List R5Lift1J.MoveL) :
    ∀ (old shifted m : R5Lift1J.MoveL), m ∈ rest →
      (R5Lift1J.shiftedL m).1 ∈ (R5Lift1J.shearGoL old shifted rest).map Prod.fst := by
  induction rest with
  | nil => intro old shifted m hm; cases hm
  | cons cur rest ih =>
    intro old shifted m hm
    have hrec (next : R5Lift1J.MoveL) (hn : next.1=(R5Lift1J.shiftedL cur).1) :
        (R5Lift1J.shiftedL m).1 ∈ (R5Lift1J.shearGoL cur next rest).map Prod.fst := by
      rcases List.mem_cons.mp hm with he | hm
      · subst m
        rw [←hn]
        exact shearGoL_previous_mem cur next rest
      · exact ih cur next m hm
    simp only [R5Lift1J.shearGoL]
    split_ifs
    · simp only [List.map_cons,List.map_append]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (hrec _ rfl))
    · simp only [List.map_cons,List.map_append]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (hrec _ rfl))
    · simp only [List.map_cons]
      exact List.mem_cons_of_mem _ (hrec _ rfl)

/-- Every vertex of the exact original move list has an actual emitted
sheared vertex; no equality of its possibly repaired tile is asserted. -/
theorem shearMovesL_position_mem (ms : List R5Lift1J.MoveL) (m : R5Lift1J.MoveL)
    (hm : m ∈ ms) :
    (R5Lift1J.shiftedL m).1 ∈ (R5Lift1J.shearMovesL ms).map Prod.fst := by
  cases ms with
  | nil => cases hm
  | cons first rest =>
    rcases List.mem_cons.mp hm with he | hm
    · subst m
      exact shearGoL_previous_mem first (R5Lift1J.shiftedL first) rest
    · exact shearGoL_tail_mem rest first (R5Lift1J.shiftedL first) m hm

/-- An original unsheared station move has a genuinely emitted annotated
sheared station entry at its shifted position. -/
theorem stationPieceL_shifted_mem (p : Parity) (b v : Bool) (m : R5Lift1J.MoveL)
    (hm : m ∈ R5Lift1J.stationPieceL p b v) :
    ∃ en ∈ R5Lift1J.ents p b v, en.c = shearCell (P3 m.1) := by
  have hs := shearMovesL_position_mem _ m hm
  change (R5Lift1J.shiftedL m).1 ∈ (R5Lift1J.stationL p b v).map Prod.fst at hs
  rw [←R5Lift1J.ents_map,List.map_map] at hs
  obtain ⟨en,hen,he⟩ := List.mem_map.mp hs
  have hc := congrArg P3 he
  change en.c = shearCell (P3 m.1) at hc
  exact ⟨en,hen,hc⟩

/-- The complete source station, with its actual control/read spelling,
retains the same vertex membership bridge to the checked sheared shapes. -/
theorem source_station_shifted_mem (p : Parity) (state : TravelTrvR5Control.State)
    (b : Bool) (m : R5StarOutgoingSource.StringMove)
    (hm : m ∈ TravelTrvR5Station.stationPiece p state b) :
    ∃ en ∈ R5Lift1J.ents p b (TravelTrvR5Control.written state b),
      en.c = shearCell (P3 m.1) := by
  rw [R5TravelJ.stationPiece_eqT] at hm
  obtain ⟨raw,hraw,rfl⟩ := List.mem_map.mp hm
  exact stationPieceL_shifted_mem p b (TravelTrvR5Control.written state b) raw hraw

/-- A vertex of an actual positioned source station maps into its actual
column of the checked sheared shape, with the same threshold shear. -/
theorem actual_station_shifted_mem (w : WordVersion) (p : Parity)
    (mode : TravelTrvR5Key.Mode) (c : Fin w.bits.length) (turn : Fin 4)
    (a : R5StarOutgoingSource.StringMove)
    (ha : a ∈ (SourcePiece.travelStation w p mode c).moves turn) :
    ∃ en ∈ R5Lift1J.ents p (w.bits[c.val])
        (TravelTrvR5Control.written (Engine.stateAt (.travel mode) w.bits c.val) (w.bits[c.val])),
      shearCell (P3 a.1) = sx (32*(c.val : Int)) en.c := by
  have hp : a.1 ∈ ((SourcePiece.travelStation w p mode c).moves turn).map Prod.fst :=
    List.mem_map.mpr ⟨a,ha,rfl⟩
  rw [station_positions] at hp
  obtain ⟨enT,henT,he⟩ := List.mem_map.mp hp
  have hm : (P enT.c,enT.t) ∈ R5Lift1J.stationPieceL p (w.bits[c.val])
      (TravelTrvR5Control.written (Engine.stateAt (.travel mode) w.bits c.val) (w.bits[c.val])) := by
    rw [←R5TravelJ.entsT_map]
    exact List.mem_map.mpr ⟨enT,henT,rfl⟩
  obtain ⟨en,hen,hcell⟩ := stationPieceL_shifted_mem _ _ _ _ hm
  refine ⟨en,hen,?_⟩
  rw [←he]
  change shearCell (sx (32*(c.val : Int)) enT.c) = sx (32*(c.val : Int)) en.c
  rw [shearCell_sx]
  change en.c = shearCell enT.c at hcell
  rw [hcell]

/-- Every actual station avoids the emitted reset-tail head. This uses the
right station slab face, not a coarse box or the non-emitted next LU. -/
theorem actual_station_ne_head (w : WordVersion) (p : Parity)
    (mode : TravelTrvR5Key.Mode) (c : Fin w.bits.length) (turn : Fin 4)
    (a : R5StarOutgoingSource.StringMove)
    (ha : a ∈ (SourcePiece.travelStation w p mode c).moves turn) :
    a.1 ≠ P (R5OutBtermLiftJ.headCell (w.bits.length-1)) := by
  have hp : a.1 ∈ ((SourcePiece.travelStation w p mode c).moves turn).map Prod.fst :=
    List.mem_map.mpr ⟨a,ha,rfl⟩
  rw [station_positions] at hp
  obtain ⟨en,hen,he⟩ := List.mem_map.mp hp
  obtain ⟨hslab,-,hright⟩ := (R5TravelJ.allShapesT p _ _).slab en hen
  intro hh
  have hcell := P_injective (he.trans hh)
  have hx := congrArg Prod.fst hcell
  have hy := congrArg (fun q : Pt => q.2.1) hcell
  have hz := congrArg (fun q : Pt => q.2.2) hcell
  have hlen : w.bits.length-1+1=w.bits.length := by have := c.isLt;omega
  simp only [sx,R5OutBtermLiftJ.headCell,hlen,R5OutBtermLiftJ.sh,
    Prod.fst_add,Prod.snd_add,zero_add,add_zero] at hx hy hz
  have hx31 : en.c.1=31 := by have := c.isLt;omega
  rcases hright hx31 with hend | hhigh
  · have hy1 : en.c.2.1=1 := congrArg (fun q : Pt => q.2.1) hend
    omega
  · omega

open Tile.Checker.FiniteSingletonTrace (PhysicalMove)
open R5OutBtermLiftJ (sh tailC segC headC cellsM mem_segsC)
open R5Lift1RouteJ (cT cS cH sh32 cellsR)

private theorem sigma_shift (c : Pt) (k : Nat) :
    shearCell (c + sh k) =
      shearCell (c + sh 1) + sh32 ((k : Int) - 1) := by
  rcases c with ⟨x, y, z⟩
  apply Prod.ext
  · simp [shearCell, sh, sh32]
    ring
  · simp [shearCell, sh, sh32]

/-
Four fixed *geometric-path* certificates, independent of m, word, state,
route key, stock, and repetitions. cT, cS and cH are the ORIGINAL checked
sheared LIFT route sources, not a newly generated certificate.
-/
private theorem tailPath_check :
    (tailC.all fun c =>
      decide (shearCell (c + sh 1) ∈ cT)) = true := by
  decide +kernel

private theorem firstPath_check :
    ((segC .first).all fun c =>
      decide (shearCell (c + sh 1) ∈ cS true)) = true := by
  decide +kernel

private theorem middlePath_check :
    ((segC .middle).all fun c =>
      decide (shearCell (c + sh 1) ∈ cS false)) = true := by
  decide +kernel

private theorem headPath_check :
    (headC.all fun c =>
      decide (shearCell (c + sh 0) ∈ cH)) = true := by
  decide +kernel

private theorem tailPath_mem {c : Pt} (h : c ∈ tailC) :
    shearCell (c + sh 1) ∈ cT :=
  of_decide_eq_true ((List.all_eq_true.mp tailPath_check) c h)

private theorem firstPath_mem {c : Pt} (h : c ∈ segC .first) :
    shearCell (c + sh 1) ∈ cS true :=
  of_decide_eq_true ((List.all_eq_true.mp firstPath_check) c h)

private theorem middlePath_mem {c : Pt} (h : c ∈ segC .middle) :
    shearCell (c + sh 1) ∈ cS false :=
  of_decide_eq_true ((List.all_eq_true.mp middlePath_check) c h)

private theorem headPath_mem {c : Pt} (h : c ∈ headC) :
    shearCell (c + sh 0) ∈ cH :=
  of_decide_eq_true ((List.all_eq_true.mp headPath_check) c h)

/--
Structural membership for EVERY number m of return segments. Importantly,
the source's mem_segsC is an induction over arbitrary repetitions; nothing
is enumerated as m varies.
-/
theorem cellsM_sigma_mem (m : Nat) {q : Pt} (hq : q ∈ cellsM m) :
    shearCell q ∈ cellsR (m + 1) := by
  simp only [cellsM, List.mem_append] at hq
  rcases hq with ht | hf | hm | hh
  · -- Tail at sh (m+1); it is a subset of the sheared LIFT tail cT.
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    unfold cellsR
    apply List.mem_append.mpr
    left
    exact List.mem_map.mpr
      ⟨shearCell (u + sh 1), tailPath_mem hu,
        (sigma_shift u (m + 1)).symm⟩
  · -- First (east-most) segment; source index m in the LIFT list.
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hf
    unfold cellsR
    apply List.mem_append.mpr
    right
    apply List.mem_append.mpr
    left
    apply List.mem_flatMap.mpr
    refine ⟨m, ?_, ?_⟩
    · exact List.mem_reverse.mpr
        (List.mem_range.mpr (by omega))
    · have hfirst : decide (m + 1 = m + 1) = true := by simp
      simp only [hfirst]
      apply List.mem_map.mpr
      refine ⟨shearCell (u + sh 1), firstPath_mem hu, ?_⟩
      have hindex : (((m + 1 : Nat) : Int) - 1) = (m : Int) := by
        push_cast
        omega
      simpa only [hindex] using (sigma_shift u (m + 1)).symm
  · -- Arbitrarily many middle segments, decomposed by mem_segsC.
    obtain ⟨k, hk1, hkm, u, hu, rfl⟩ := mem_segsC hm
    unfold cellsR
    apply List.mem_append.mpr
    right
    apply List.mem_append.mpr
    left
    apply List.mem_flatMap.mpr
    refine ⟨k - 1, ?_, ?_⟩
    · exact List.mem_reverse.mpr
        (List.mem_range.mpr (by omega))
    · have hnotfirst : decide ((k - 1) + 1 = m + 1) = false :=
        decide_eq_false (by omega)
      simp only [hnotfirst]
      apply List.mem_map.mpr
      refine ⟨shearCell (u + sh 1), middlePath_mem hu, ?_⟩
      have hindex : (((k - 1 : Nat) : Int)) = (k : Int) - 1 := by
        omega
      simpa only [hindex] using (sigma_shift u k).symm
  · -- The terminal head and (unemitted) LU in cellsM.
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hh
    unfold cellsR
    apply List.mem_append.mpr
    right
    apply List.mem_append.mpr
    right
    exact List.mem_map.mpr
      ⟨shearCell (u + sh 0), headPath_mem hu,
        by simp [sh32]⟩

/--
REQUESTED EXACT SOURCE LEMMA.
Here r is a real element of R5OutBtermLiftJ.bodyM m, with its original Port
tile intact. The predicate refers only to its position, sheared by sigmaPos.
No key, mode, live witness, or new disjointness assumption is required.
-/
theorem bodyM_sigma_mem (m : Nat)
    (r : PhysicalMove 3 FamilySelectKeyedRouteStructural.Port)
    (hr : r ∈ R5OutBtermLiftJ.bodyM m) :
    shearCell (P3 r.1) ∈ R5Lift1RouteJ.cellsR (m + 1) := by
  have hroute : r ∈ R5OutBtermLiftJ.routeM m := by
    rw [R5OutBtermLiftJ.routeM_eq]
    exact List.mem_append.mpr (Or.inl hr)
  have hpos : r.1 ∈
      ((R5OutBtermLiftJ.routeM m).map Prod.fst) :=
    List.mem_map_of_mem hroute
  rw [R5OutBtermLiftJ.routeM_fst] at hpos
  obtain ⟨q, hq, heq⟩ := List.mem_map.mp hpos
  rw [← heq]
  change shearCell q ∈ R5Lift1RouteJ.cellsR (m+1)
  exact cellsM_sigma_mem m hq


/-- Exact positions of the actually emitted return, retaining its reset
head and its original body and excluding the reference successor LU. -/
theorem route_positions (w : WordVersion) (p : Parity) (mode : TravelTrvR5Key.Mode)
    (key : TravelTrvR5Key.Key)
    (live : TravelTrvR5Control.finalKey (Engine.finalState (.travel mode) w.bits)=some (.live key))
    (turn : Fin 4) :
    ((SourcePiece.travelRoute w p mode key live).moves turn).map Prod.fst =
      P (R5OutBtermLiftJ.headCell (w.bits.length-1)) ::
        (R5OutBtermLiftJ.bodyM (w.bits.length-1)).map Prod.fst := by
  simp only [SourcePiece.moves,R5TravelJ.trvRoute,R5TravelJ.outRouteRL,
    List.map_map,List.map_cons,Function.comp_def,R5Lift1J.relabelMove]

/-- An actual source station and the actual keyed return share no position.
The body case transfers a hypothetical collision through the same shear
into the checked sheared LIFT station/route separation theorem. -/
theorem station_route_positions_disjoint (w : WordVersion) (p : Parity)
    (mode : TravelTrvR5Key.Mode) (key : TravelTrvR5Key.Key)
    (live : TravelTrvR5Control.finalKey (Engine.finalState (.travel mode) w.bits)=some (.live key))
    (c : Fin w.bits.length) (turn : Fin 4) (a b : R5StarOutgoingSource.StringMove)
    (ha : a ∈ (SourcePiece.travelStation w p mode c).moves turn)
    (hb : b ∈ (SourcePiece.travelRoute w p mode key live).moves turn) : a.1 ≠ b.1 := by
  have hp : b.1 ∈ ((SourcePiece.travelRoute w p mode key live).moves turn).map Prod.fst :=
    List.mem_map.mpr ⟨b,hb,rfl⟩
  rw [route_positions] at hp
  intro heq
  rcases List.mem_cons.mp hp with hhead | hbody
  · exact actual_station_ne_head w p mode c turn a ha (heq.trans hhead)
  · obtain ⟨r,hr,hrpos⟩ := List.mem_map.mp hbody
    obtain ⟨en,hen,hshift⟩ := actual_station_shifted_mem w p mode c turn a ha
    have hroute := bodyM_sigma_mem (w.bits.length-1) r hr
    have hlen : w.bits.length-1+1=w.bits.length := by have := c.isLt;omega
    rw [hlen] at hroute
    apply R5Lift1RouteJ.station_route_disjoint p _ _ en hen w.bits.length c.val c.isLt
      (shearCell (P3 r.1)) hroute
    have hs : en.c + sh32 (c.val : Int) = sx (32*(c.val : Int)) en.c := by
      rcases en.c with ⟨x,y,z⟩
      simp only [sx,sh32,Prod.mk_add_mk,add_zero]
    exact hs.trans (hshift.symm.trans
      (congrArg (fun q => shearCell (P3 q)) (heq.trans hrpos.symm)))

/-- All positions in the exact emitted TRAVEL pass are distinct, on every
original word and mode. The optional return uses its own actual live key. -/
theorem travel_positions_nodup (w : WordVersion) (p : Parity)
    (mode : TravelTrvR5Key.Mode) (turn : Fin 4) :
    (((R5StarArmPasses.travelPieces w p mode).flatMap
      (fun piece => piece.moves turn)).map Prod.fst).Nodup := by
  simp only [R5StarArmPasses.travelPieces,List.flatMap_append,List.flatMap_map,
    Function.comp_def,List.map_append]
  split_ifs with hkey
  · simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append]
    apply List.nodup_append.mpr
    refine ⟨stations_positions_nodup w p mode turn,
      route_positions_nodup w p mode hkey.choose hkey.choose_spec turn,?_⟩
    intro x hx y hy he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨c,hc,hac⟩ := List.mem_flatMap.mp ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    exact station_route_positions_disjoint w p mode hkey.choose hkey.choose_spec c turn a b hac hb he
  · simpa only [List.flatMap_nil,List.map_nil,List.append_nil] using
      stations_positions_nodup w p mode turn

/-- Native placement preserves the full emitted TRAVEL pass's distinct
positions, including the actual route head and complete original body. -/
theorem travel_placed_positions_nodup (w : WordVersion) (p : Parity)
    (mode : TravelTrvR5Key.Mode) (f : NativeFrame) :
    ((R5StarDeliveryMoves.placed f ((R5StarArmPasses.travelPieces w p mode).flatMap
      (fun piece => piece.moves f.turn))).map Prod.fst).Nodup :=
  R5StarLiftCopyConsistent.placed_positions_nodup f _ (travel_positions_nodup w p mode f.turn)

end
end Tile.Section4.Round3.R5StarTravelConsistent

#print axioms Tile.Section4.Round3.R5StarTravelConsistent.stations_positions_nodup
#print axioms Tile.Section4.Round3.R5StarTravelConsistent.route_positions_nodup

#print axioms Tile.Section4.Round3.R5StarTravelConsistent.shearMovesL_position_mem
#print axioms Tile.Section4.Round3.R5StarTravelConsistent.actual_station_shifted_mem

#print axioms Tile.Section4.Round3.R5StarTravelConsistent.actual_station_ne_head

#check @Tile.Section4.Round3.R5StarTravelConsistent.travel_placed_positions_nodup
#print axioms Tile.Section4.Round3.R5StarTravelConsistent.bodyM_sigma_mem
#print axioms Tile.Section4.Round3.R5StarTravelConsistent.travel_placed_positions_nodup
