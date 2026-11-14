/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.SpatialBlock
public import Tile.Checker.FiniteSingletonRouteEffect
public import Tile.Section4.Round3.PassDriverDeclared
public import Tile.Section4.Round3.PassDriverProbe
public import Tile.Section4.U4.FanStructuralReleaseCut
public import Tile.Section4.U4.FanStructuralHeadFibre
public import Tile.Checker.FiniteSingletonRouteHandoff
public import Tile.Section4.Round3.WindowRunAppend

@[expose] public section


/-! The release route's first lower tile hands its private edge to the
second lower cell in the source-native FAN stock. -/
set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralReleaseLowerHandoff

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralMachine
open Tile.Section4.U4.FanStructuralDriver
open Tile.Section4.U4.FanStructuralGuide
open Tile.Section4.U4.FanStructuralRoute
open Tile.Section4.U4.FanStructuralRouteRoles
open Tile.Section4.U4.FanStructuralStation
open Tile.Section4.U4.FanStructuralSerialReceivers
open Tile.Section4.U4.FanStructuralCanonicalInventory
open Tile.Section4.U4.FanStructuralReleaseExclusion
open Tile.Section4.U4.FanStructuralReleaseForkBranch
open Tile.Section4.U4.FanStructuralReleaseCut
open Tile.Section4.U4.FanStructuralReleasePassHandoff
open Tile.Section4.U4.FanStructuralReleaseTailPrefix
open Tile.Section4.U4.FanStructuralReleaseHandoff
open Tile.Section4.Round3.CrossBlock
open Tile.Section4.Round3.PassDriver

def lowerIndex0 : Fin (lowerPoints true 31).length :=
  ⟨0, by decide +kernel⟩
def lowerIndex1 : Fin (lowerPoints true 31).length :=
  ⟨1, by decide +kernel⟩

def lowerSecond (p : Parity) : PhysicalMove 3 Label :=
  (pos 31 9 4,roleTile p (.lowerFirst lowerIndex1))

private theorem lowerEdge_injective (p : Parity) :
    Function.Injective (fun k : Nat => Label.route p (.lowerEdge true k)) := by
  intro a b h
  exact (RoutePort.lowerEdge.inj ((Label.route.inj h).2)).2

private theorem lowerSecond_receiver (p : Parity) :
    roleTile p (.lowerFirst lowerIndex1) ym =
      some (.route p (.lowerEdge true 0)) := by
  cases p <;> decide +kernel

private theorem lower_role_receiver (q p : Parity) (r : Role)
    (hface : roleTile q r ym = some (.route p (.lowerEdge true 0))) :
    q = p ∧ r = .lowerFirst lowerIndex1 := by
  cases r with
  | lowerFirst j =>
    by_cases hqp : q = p
    · subst q
      have hj := serialTile_edge_index (lowerPoints true 31) (31,8,5)
        (.route p (.lowerStart true)) (fun n => .route p (.lowerEdge true n))
        (some (xm,.west p .entrance)) j 0 ym
        (by simp) (lowerEdge_injective p)
        (by intro d g hf; cases hf; simp) hface
      rcases hj with hnext | hself
      · exact ⟨rfl, congrArg Role.lowerFirst (Fin.ext hnext)⟩
      · have hj0 : j = lowerIndex0 := Fin.ext hself
        subst j
        have hbad : roleTile p (.lowerFirst lowerIndex0) ym =
            (some (.route p (.lowerEdge true 0))) := hface
        have hno : roleTile p (.lowerFirst lowerIndex0) ym ≠
            (some (.route p (.lowerEdge true 0))) := by
          cases p <;> decide +kernel
        exact False.elim (hno hbad)
    · have h := serialTile_ne_label (lowerPoints true 31) (31,8,5)
        (.route q (.lowerStart true)) (fun n => .route q (.lowerEdge true n))
        (some (xm,.west q .entrance)) j (.route p (.lowerEdge true 0))
        (by simp) (by intro n; simp [hqp])
        (by intro d g hf; cases hf; simp) ym
      exact False.elim (h hface)
  | lowerMiddle j =>
    have h := serialTile_ne_label (lowerPoints false 31) (31,8,5)
      (.route q (.lowerStart false)) (fun n => .route q (.lowerEdge false n))
      (some (xm,.west q .entrance)) j (.route p (.lowerEdge true 0))
      (by simp) (by intro n; simp) (by intro d g hf; cases hf; simp) ym
    exact False.elim (h hface)
  | tail j =>
    have h := serialTile_ne_label (tailPoints 31) (31,1,0)
      (.resetStart q .live) (fun n => .route q (.tailEdge n))
      (some (xm,.route q .tailFork)) j (.route p (.lowerEdge true 0))
      (by simp) (by intro n; simp) (by intro d g hf; cases hf; simp) ym
    exact False.elim (h hface)
  | head j =>
    have h := serialTile_ne_label (headPoints (-1)) (-1,8,5)
      (.route q .upperStart) (fun n => .route q (.headEdge n)) none j
      (.route p (.lowerEdge true 0)) (by simp) (by intro n; simp)
      (by intro d g hf; cases hf) ym
    simpa [roleTile,headTile,ym,zp] using h hface
  | tailFork => simp [roleTile,tailForkTile] at hface; split_ifs at hface <;> simp_all
  | middleFork => simp [roleTile,middleForkTile] at hface; split_ifs at hface <;> simp_all
  | west j => simp [roleTile,westTile] at hface; split_ifs at hface <;> simp_all
  | gate bay => simp [roleTile,gateTile] at hface; split_ifs at hface <;> simp_all

private theorem lowerEdge0_fibre (p : Parity) :
    canonicalFanFamily.fibre ym (some (.route p (.lowerEdge true 0))) =
      {roleTile p (.lowerFirst lowerIndex1)} := by
  have hr : routeRoleFamily.fibre ym (some (.route p (.lowerEdge true 0))) =
      {roleTile p (.lowerFirst lowerIndex1)} := by
    ext t
    rw [Family.mem_fibre]
    constructor
    · rintro ⟨ht,hface⟩
      obtain ⟨⟨q,r⟩,he⟩ := Family.mem_stock.mp ht
      change roleTile q r = t at he
      rw [← he] at hface ⊢
      obtain ⟨rfl,rfl⟩ := lower_role_receiver q p r hface
      simp
    · intro ht
      simp only [Finset.mem_singleton] at ht
      subst t
      exact ⟨Tile.Section4.U4.FanStructuralRouteCoverage.role_mem p (.lowerFirst lowerIndex1),
        lowerSecond_receiver p⟩
  simp only [canonicalFanFamily,Family.fibre_union]
  have hs : stationFamily.fibre ym (some (.route p (.lowerEdge true 0))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    exact stationFamily_noRoute ym p (.lowerEdge true 0) t
      (Family.mem_fibre.mp ht).1 (Family.mem_fibre.mp ht).2
  have hb : bfLauncherFamily.fibre ym (some (.route p (.lowerEdge true 0))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨q,rfl⟩ := Family.mem_stock.mp (Family.mem_fibre.mp ht).1
    have hface := (Family.mem_fibre.mp ht).2
    change bfLauncherTile q ym = _ at hface
    simp only [bfLauncherTile] at hface
    split_ifs at hface <;> simp_all
  rw [hs,hb,hr]
  simp


private theorem lowerFirst_outgoing (p : Parity) :
    roleTile p (.lowerFirst lowerIndex0) yp =
      some (.route p (.lowerEdge true 0)) := by
  cases p <;> decide +kernel

private theorem lowerFirst_receivers_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (t : PhysicalTile 3 Label) :
    t ∈ incomingTiles S (roleTile p (.lowerFirst lowerIndex0)) yp ↔
      t = roleTile p (.lowerFirst lowerIndex1) := by
  rw [mem_incomingTiles,lowerFirst_outgoing]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t ym)
    (some (.route p (.lowerEdge true 0)))) ↔ _
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hface : t ym = some (.route p (.lowerEdge true 0)) := by
      rw [hg,Option.some.inj he]
    have hm : t ∈ canonicalFanFamily.fibre ym
        (some (.route p (.lowerEdge true 0))) :=
      Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hface⟩
    rw [lowerEdge0_fibre] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ canonicalFanFamily.fibre ym
        (some (.route p (.lowerEdge true 0))) := by
      rw [lowerEdge0_fibre]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hs,hface⟩ := Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hs,?_⟩
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.route p (.lowerEdge true 0),hface,rfl,hpos _⟩

def lowerStartOccupied : Finset (Position 3) :=
  insert (pos 31 8 5) FanStructuralReleaseForkJoint.forkOccupied

/-- The first lower source tile has exactly the second lower tile as its new
forward receiver; its return face points to the already placed release fork. -/
theorem lowerFirst_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    LocalStepOK S (canonicalIndex S.tileSet) lowerStartOccupied
      ⟨(pos 31 8 4,roleTile p (.lowerFirst lowerIndex0)),yp,lowerSecond p⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · change nbr (pos 31 8 4) yp = pos 31 9 4
    decide +kernel
  · change pos 31 9 4 ∉ lowerStartOccupied
    decide +kernel
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (lowerFirst_receivers_iff S hstock hpos p t).trans
      Finset.mem_singleton.symm
  · intro d hd
    by_cases hzp : d = zp
    · subst d
      left
      change nbr (pos 31 8 4) zp ∈ lowerStartOccupied
      decide +kernel
    right
    rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    apply incomingTiles_of_blank
    change d ≠ yp at hd
    fin_cases d <;>
      first
      | exact False.elim (hd (by decide +kernel))
      | exact False.elim (hzp (by decide +kernel))
      | (cases p <;> decide +kernel)


private theorem tailLast_lowerSecond_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    RouteOK S (canonicalIndex S.tileSet)
      FanStructuralReleaseTailFork.tailLastOccupied
      [FanStructuralReleaseTailPrefix.tailMove p
          FanStructuralReleaseForkJoint.tailLastIndex,
       (pos 31 8 5,tailForkTile p),
       (pos 31 8 4,roleTile p (.lowerFirst lowerIndex0)),
       lowerSecond p] := by
  change (∃ out, LocalStepOK S (canonicalIndex S.tileSet)
    FanStructuralReleaseTailFork.tailLastOccupied
    ⟨FanStructuralReleaseTailPrefix.tailMove p
      FanStructuralReleaseForkJoint.tailLastIndex,out,(pos 31 8 5,tailForkTile p)⟩) ∧ _
  constructor
  · exact ⟨xm,FanStructuralReleaseTailFork.tailLast_fork_localStep S hstock hpos p⟩
  · change RouteOK S (canonicalIndex S.tileSet)
      (insert (FanStructuralReleaseTailPrefix.tailPosition
        FanStructuralReleaseForkJoint.tailLastIndex)
        FanStructuralReleaseTailFork.tailLastOccupied) _
    rw [← FanStructuralReleaseTailFork.forkOccupied_eq_tailLast]
    change (∃ out,LocalStepOK S (canonicalIndex S.tileSet)
      FanStructuralReleaseForkJoint.forkOccupied
      ⟨(pos 31 8 5,tailForkTile p),out,
        (pos 31 8 4,roleTile p (.lowerFirst lowerIndex0))⟩) ∧ _
    constructor
    · exact ⟨zm,FanStructuralReleaseForkJoint.fork_lower_localStep S hstock hpos p⟩
    · change RouteOK S (canonicalIndex S.tileSet) lowerStartOccupied
        [(pos 31 8 4,roleTile p (.lowerFirst lowerIndex0)),lowerSecond p]
      exact ⟨⟨yp,lowerFirst_localStep S hstock hpos p⟩,trivial⟩

private theorem tail_range_lowerSecond_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity)
    (n k : Nat) (hk : k < (tailPoints 31).length)
    (hend : k+n = (tailPoints 31).length) :
    RouteOK S (canonicalIndex S.tileSet)
      (FanStructuralReleaseTailFork.tailOccupiedWithGuide ⟨k,hk⟩)
      (((List.range' k n).map (FanStructuralReleaseTailPrefix.tailMoveNat p)) ++
        [(pos 31 8 5,tailForkTile p),
         (pos 31 8 4,roleTile p (.lowerFirst lowerIndex0)),lowerSecond p]) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have hlast : k = FanStructuralReleaseForkJoint.tailLastIndex.val := by
        simp only [FanStructuralReleaseForkJoint.tailLastIndex] at *
        omega
      subst k
      have hfin : (⟨FanStructuralReleaseForkJoint.tailLastIndex.val,hk⟩ :
          Fin (tailPoints 31).length) =
          FanStructuralReleaseForkJoint.tailLastIndex := Fin.ext rfl
      simpa only [List.range'_succ,List.range'_zero,List.map_cons,
        List.map_nil,List.nil_append,
        FanStructuralReleaseTailPrefix.tailMoveNat_eq p
          FanStructuralReleaseForkJoint.tailLastIndex.val hk,
        hfin,FanStructuralReleaseTailFork.tailOccupiedWithGuide,
        FanStructuralReleaseTailFork.tailLastOccupied,
        FanStructuralReleaseTailPrefix.tailOccupied,
        List.cons_append] using
        tailLast_lowerSecond_route S hstock hpos p
    | succ n =>
      rw [List.range'_succ,List.map_cons]
      change (∃ out,LocalStepOK S (canonicalIndex S.tileSet)
        (FanStructuralReleaseTailFork.tailOccupiedWithGuide ⟨k,hk⟩)
        ⟨FanStructuralReleaseTailPrefix.tailMoveNat p k,out,
          FanStructuralReleaseTailPrefix.tailMoveNat p (k+1)⟩) ∧ _
      constructor
      · have hk1 : k+1 < (tailPoints 31).length := by omega
        refine ⟨FanStructuralReleaseTailPrefix.tailDirection ⟨k,hk⟩ hk1,?_⟩
        simpa only [FanStructuralReleaseTailPrefix.tailMoveNat_eq p k hk,
          FanStructuralReleaseTailPrefix.tailMoveNat_eq p (k+1) hk1,
          FanStructuralReleaseTailPrefix.tailNext] using
          FanStructuralReleaseTailFork.tail_localStep_withGuide S hstock hpos p
            ⟨k,hk⟩ hk1
      · have hk1 : k+1 < (tailPoints 31).length := by omega
        have h := ih (k+1) hk1 (by omega)
        rw [FanStructuralReleaseTailPrefix.tailMoveNat_eq p k hk]
        change RouteOK S (canonicalIndex S.tileSet)
          (insert (FanStructuralReleaseTailPrefix.tailPosition ⟨k,hk⟩)
            (FanStructuralReleaseTailFork.tailOccupiedWithGuide ⟨k,hk⟩)) _
        rw [← FanStructuralReleaseTailFork.tailOccupiedWithGuide_succ ⟨k,hk⟩ hk1]
        change RouteOK S (canonicalIndex S.tileSet)
          (FanStructuralReleaseTailFork.tailOccupiedWithGuide ⟨k+1,hk1⟩)
          (((List.range' (k+1) (n+1)).map
            (FanStructuralReleaseTailPrefix.tailMoveNat p)) ++
            [(pos 31 8 5,tailForkTile p),
             (pos 31 8 4,roleTile p (.lowerFirst lowerIndex0)),lowerSecond p])
        exact h

/-- The complete source release prefix has a checked second-lower sentinel. -/
theorem release_lowerSecond_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    RouteOK S (canonicalIndex S.tileSet) {pos 31 8 6,pos 31 1 0}
      (releasePrefix p ++ [lowerSecond p]) := by
  have h := tail_range_lowerSecond_route S hstock hpos p
    (tailPoints 31).length 0 (by decide +kernel) (by omega)
  have hidx : lowerIndex0 = lowerFirstIndex := Fin.ext rfl
  rw [hidx] at h
  simpa only [releasePrefix,FanStructuralReleaseTailPrefix.tailPiece_eq_moves,
    FanStructuralReleaseTailFork.tailOccupiedWithGuide,
    FanStructuralReleaseTailPrefix.tailOccupied,List.take_zero,List.map_nil,
    List.toFinset_nil,Finset.insert_empty,List.append_assoc,
    List.cons_append,List.nil_append]
    using h


private theorem release_lowerSecond_nodup (p : Parity) :
    ((releasePrefix p ++ [lowerSecond p]).map Prod.fst).Nodup := by
  cases p <;> decide +kernel

/-- The actual station endpoint frontier runs the complete source release
prefix and hands an exact singleton frontier to the next lower cell. -/
theorem release_lowerSecond_handoff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (hτ : S.temperature = 1)
    (p : Parity) (s : State) (b : Bool) (w : List Bool)
    (L : Nat) (F : ForcedPrefix S L)
    (hplaces : List.ofFn (fun i : Fin L =>
      ({ position := F.pos i, tile := F.tile i } : S.Placement)) =
      (fanDriver p).passSchedule S s (b :: w))
    (fr : EnabledFrontier S (F.state (Fin.last L)))
    (hfront : fr.moves = {tailMove p (tailIndex0 31)})
    (hrelease : InitialReleaseVacancy S p s b w (F.state 0))
    (hsecond : Configuration.Vacant (F.state (Fin.last L)).1
      (lowerSecond p).1) :
    ∃ G : ForcedPrefix S (releasePrefix p).length,
      G.state 0 = F.state (Fin.last L) ∧
      List.ofFn (fun i : Fin (releasePrefix p).length =>
        ({ position := G.pos i, tile := G.tile i } : S.Placement)) =
          (releasePrefix p).map (Move.toPlacement S) ∧
      ∃ fr' : EnabledFrontier S (G.state (Fin.last _)),
        fr'.moves = {lowerSecond p} := by
  have hcut0 := station_end_release_cut S p s b w L F hplaces hrelease
  have hcut : RouteCut S (F.state (Fin.last L))
      {pos 31 8 6,pos 31 1 0} (releasePrefix p ++ [lowerSecond p]) := by
    refine ⟨hcut0.1,?_⟩
    intro m hm
    rcases List.mem_append.mp hm with h | h
    · exact hcut0.2 m h
    · have he : m = lowerSecond p := List.mem_singleton.mp h
      subst m
      exact hsecond
  apply route_forcedPrefix_handoff S (canonicalIndex S.tileSet)
    (canonicalIndex_checkB S.tileSet) hτ (lowerSecond p)
    (releasePrefix p) (F.state (Fin.last L)) fr
    {pos 31 8 6,pos 31 1 0}
    (release_lowerSecond_nodup p) hcut
  · intro first rest heq
    -- The release list is nonempty, so its first move is the tail reset head.
    have hfirst : first = tailMove p (tailIndex0 31) := by
      cases hrel : releasePrefix p with
      | nil =>
        have hh := releasePrefix_head p
        rw [hrel] at hh
        cases hh
      | cons a xs =>
        rw [hrel] at heq
        have he := (List.cons.inj heq).1
        have hhead := releasePrefix_head p
        rw [hrel] at hhead
        simp only [List.head?_cons,Option.some.injEq] at hhead
        exact he.symm.trans hhead
    simpa only [hfirst] using hfront
  · exact release_lowerSecond_route S hstock hpos p

/-- The second lower source cell is beyond every translated station write. -/
private theorem lowerSecond_separate_station (S : System 3 Label)
    (p : Parity) (s : State) (b : Bool) (w : List Bool)
    (placed : S.Placement)
    (hp : placed ∈ (fanDriver p).passSchedule S s (b :: w)) :
    (lowerSecond p).1 ≠ placed.position := by
  set_option backward.isDefEq.respectTransparency false in
    rw [Driver.mem_passSchedule] at hp
  obtain ⟨t,_,q,hq,rfl⟩ := hp
  have hg := template_geometry p t.1 t.2.1 q hq
  intro heq
  have haxis := congrArg (fun r : Position 3 => r 0) heq
  simp only [translateMove,Move.toPlacement,
    Position.translate_apply,Driver.origin_apply] at haxis
  change (lowerSecond p).1 0 =
    (t.2.2.length : ℤ) * (fanDriver p).shift 0 + q.1 0 at haxis
  have hshift : (fanDriver p).shift 0 = -32 := by rfl
  rw [hshift] at haxis
  by_cases hzero : t.2.2.length = 0
  · have horigin : (fanDriver p).origin t.2.2.length = 0 := by simp [hzero]
    simp only [translateMove,Move.toPlacement,horigin,
      translate_zero] at heq
    by_cases h31 : q.1 0 = 31
    · have hhigh := hg.2.2.2 h31
      rcases hhigh with hqparent | hqhigh
      · have hp : (lowerSecond p).1 ≠ pos 31 1 0 := by
          change pos 31 9 4 ≠ pos 31 1 0
          decide +kernel
        exact hp (heq.trans hqparent)
      · have hz : (lowerSecond p).1 2 = q.1 2 :=
          congrArg (fun r : Position 3 => r 2) heq
        have hlow : (lowerSecond p).1 2 ≤ 5 := by
          change (pos 31 9 4) 2 ≤ 5
          decide +kernel
        omega
    · have hbound : q.1 0 ≤ 31 := hg.2.1
      have hsame : (lowerSecond p).1 0 = q.1 0 :=
        congrArg (fun r : Position 3 => r 0) heq
      have hlow : 31 ≤ (lowerSecond p).1 0 := by
        change 31 ≤ (pos 31 9 4) 0
        decide +kernel
      omega
  · have hpositive : 1 ≤ t.2.2.length := Nat.one_le_iff_ne_zero.mpr hzero
    have hbound : q.1 0 ≤ 31 := hg.2.1
    have hlow : 31 ≤ (lowerSecond p).1 0 := by
      change 31 ≤ (pos 31 9 4) 0
      decide +kernel
    omega

#print axioms release_lowerSecond_handoff
#print axioms release_lowerSecond_route

#print axioms lowerFirst_localStep

#print axioms lowerEdge0_fibre

end Tile.Section4.U4.FanStructuralReleaseLowerHandoff
