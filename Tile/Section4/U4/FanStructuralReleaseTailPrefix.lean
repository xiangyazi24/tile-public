/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralReleaseExclusion

@[expose] public section


/-! Every private edge of the finite source tail has the same unique next-row
receiver in the canonical FAN stock, including the two turns. -/
set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralReleaseTailPrefix

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralGuide
open Tile.Section4.U4.FanStructuralRoute
open Tile.Section4.U4.FanStructuralRouteRoles
open Tile.Section4.U4.FanStructuralStation
open Tile.Section4.U4.FanStructuralSerialReceivers
open Tile.Section4.U4.FanStructuralCanonicalInventory
open Tile.Section4.U4.FanStructuralReleaseExclusion

private theorem tailEdge_injective (p : Parity) :
    Function.Injective (fun k : Nat => Label.route p (.tailEdge k)) := by
  intro a b h
  exact RoutePort.tailEdge.inj ((Label.route.inj h).2)

def tailNext (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length) :
    Fin (tailPoints 31).length := ⟨i.val + 1,hi⟩

def tailDirection (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length) : Direction 3 :=
  toward (point (tailPoints 31) i) (point (tailPoints 31) (tailNext i hi))

/-- The source tail's finite geometry has reverse incoming faces at every
edge, including the corners. -/
theorem tail_reverse (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length) :
    toward (point (tailPoints 31) (tailNext i hi)) (point (tailPoints 31) i) =
      (tailDirection i hi).opposite := by
  revert i hi
  decide

/-- A route role carrying a private tail edge on its receiver face is the
successor tail role; the current row cannot receive its own outgoing edge. -/
theorem routeRole_tailEdge_receiver (q p : Parity) (r : Role)
    (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length)
    (hface : roleTile q r (tailDirection i hi).opposite =
      some (.route p (.tailEdge i.val))) :
    q = p ∧ r = .tail (tailNext i hi) := by
  cases r with
  | tail j =>
    by_cases hqp : q = p
    · subst q
      have hj := serialTile_edge_index (tailPoints 31) (31,1,0)
        (.resetStart p .live) (fun k => .route p (.tailEdge k))
        (some (xm, .route p .tailFork)) j i.val (tailDirection i hi).opposite
        (by simp) (tailEdge_injective p)
        (by intro d g hf; cases hf; simp) hface
      rcases hj with hnext | hself
      · exact ⟨rfl, by exact congrArg Role.tail (Fin.ext hnext)⟩
      · have hj0 : j = i := Fin.ext hself
        subst j
        change serialTile (tailPoints 31) (31,1,0) (.resetStart p .live)
          (fun k => .route p (.tailEdge k)) (some (xm, .route p .tailFork)) i
          (tailDirection i hi).opposite = _ at hface
        exact False.elim (serialTile_no_own_edge (tailPoints 31) (31,1,0)
          (.resetStart p .live) (fun k => .route p (.tailEdge k))
          (some (xm, .route p .tailFork)) i hi (by simp)
          (tailEdge_injective p) hface)
    · have h := serialTile_ne_label (tailPoints 31) (31,1,0)
        (.resetStart q .live) (fun k => .route q (.tailEdge k))
        (some (xm, .route q .tailFork)) j (.route p (.tailEdge i.val))
        (by simp) (by intro k; simp [hqp])
        (by intro d g hf; cases hf; simp) (tailDirection i hi).opposite
      exact False.elim (h hface)
  | lowerFirst j =>
    have h := serialTile_ne_label (lowerPoints true 31) (31,8,5)
      (.route q (.lowerStart true)) (fun k => .route q (.lowerEdge true k))
      (some (xm, .west q .entrance)) j (.route p (.tailEdge i.val))
      (by simp) (by intro k; simp) (by intro d g hf; cases hf; simp)
      (tailDirection i hi).opposite
    exact False.elim (h hface)
  | lowerMiddle j =>
    have h := serialTile_ne_label (lowerPoints false 31) (31,8,5)
      (.route q (.lowerStart false)) (fun k => .route q (.lowerEdge false k))
      (some (xm, .west q .entrance)) j (.route p (.tailEdge i.val))
      (by simp) (by intro k; simp) (by intro d g hf; cases hf; simp)
      (tailDirection i hi).opposite
    exact False.elim (h hface)
  | head j =>
    have h := serialTile_ne_label (headPoints (-1)) (-1,8,5)
      (.route q .upperStart) (fun k => .route q (.headEdge k)) none j
      (.route p (.tailEdge i.val)) (by simp) (by intro k; simp)
      (by intro d g hf; cases hf) (tailDirection i hi).opposite
    by_cases hd : (tailDirection i hi).opposite = zp
    · simp only [roleTile, headTile, hd, ↓reduceIte] at hface
      split at hface <;> simp_all
    · simp only [roleTile, headTile, hd, ↓reduceIte] at hface
      exact False.elim (h hface)
  | tailFork => simp [roleTile, tailForkTile] at hface; split_ifs at hface <;> simp_all
  | middleFork => simp [roleTile, middleForkTile] at hface; split_ifs at hface <;> simp_all
  | west j => simp [roleTile, westTile] at hface; split_ifs at hface <;> simp_all
  | gate bay => simp [roleTile, gateTile] at hface; split_ifs at hface <;> simp_all

/-- The receiver fibre of each private tail edge is a singleton in the
complete canonical stock; station and BF launchers have no route labels. -/
theorem canonical_tailEdge_fibre (p : Parity)
    (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length) :
    canonicalFanFamily.fibre (tailDirection i hi).opposite
      (some (.route p (.tailEdge i.val))) =
      {roleTile p (.tail (tailNext i hi))} := by
  have hr : routeRoleFamily.fibre (tailDirection i hi).opposite
      (some (.route p (.tailEdge i.val))) =
      {roleTile p (.tail (tailNext i hi))} := by
    ext t
    rw [Family.mem_fibre]
    constructor
    · rintro ⟨ht,hface⟩
      obtain ⟨⟨q,r⟩,hr⟩ := Family.mem_stock.mp ht
      change roleTile q r = t at hr
      rw [← hr] at hface ⊢
      obtain ⟨rfl,rfl⟩ := routeRole_tailEdge_receiver q p r i hi hface
      simp
    · intro ht
      simp only [Finset.mem_singleton] at ht
      subst t
      refine ⟨Family.gen_mem_stock routeRoleFamily (p,.tail (tailNext i hi)), ?_⟩
      change serialTile (tailPoints 31) (31,1,0) (.resetStart p .live)
        (fun k => .route p (.tailEdge k)) (some (xm, .route p .tailFork))
        (tailNext i hi) (tailDirection i hi).opposite = _
      exact serial_next_receiver (tailPoints 31) (31,1,0)
        (.resetStart p .live) (fun k => .route p (.tailEdge k))
        (some (xm, .route p .tailFork)) i hi (tail_reverse i hi)
  simp only [canonicalFanFamily, Family.fibre_union]
  have hs : stationFamily.fibre (tailDirection i hi).opposite
      (some (.route p (.tailEdge i.val))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    exact stationFamily_noRoute _ p (.tailEdge i.val) t
      (Family.mem_fibre.mp ht).1 (Family.mem_fibre.mp ht).2
  have hb : bfLauncherFamily.fibre (tailDirection i hi).opposite
      (some (.route p (.tailEdge i.val))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    obtain ⟨q,rfl⟩ := Family.mem_stock.mp (Family.mem_fibre.mp ht).1
    have hface := (Family.mem_fibre.mp ht).2
    change bfLauncherTile q (tailDirection i hi).opposite = _ at hface
    simp only [bfLauncherTile] at hface
    split_ifs at hface <;> simp_all
  rw [hs,hb,hr]
  simp

def tailPosition (i : Fin (tailPoints 31).length) : Position 3 :=
  let q := point (tailPoints 31) i
  pos q.1 q.2.1 q.2.2

def tailOccupied (i : Fin (tailPoints 31).length) : Finset (Position 3) :=
  insert (pos 31 1 0)
    (((tailPoints 31).take i.val).map fun q => pos q.1 q.2.1 q.2.2).toFinset

def tailMove (p : Parity) (i : Fin (tailPoints 31).length) :
    Position 3 × PhysicalTile 3 Label :=
  (tailPosition i, roleTile p (.tail i))

/-- The producer's private edge points to the next source cell. -/
theorem tail_neighbor (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length) :
    nbr (tailPosition i) (tailDirection i hi) = tailPosition (tailNext i hi) := by
  revert i hi
  decide

/-- The next source cell is absent from the occupied prefix. -/
theorem tail_next_vacant (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length) :
    tailPosition (tailNext i hi) ∉ tailOccupied i := by
  revert i hi
  decide

/-- The current row exposes precisely its next private edge on the source
forward face. -/
theorem tail_outgoing (p : Parity) (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length) :
    roleTile p (.tail i) (tailDirection i hi) =
      some (.route p (.tailEdge i.val)) := by
  cases p
  all_goals revert i hi; decide

/-- Every nonforward face is either blank or faces an already occupied
source prefix cell (the reset parent at index zero). -/
theorem tail_other_guard (p : Parity) (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length) (d : Direction 3)
    (hd : d ≠ tailDirection i hi) :
    nbr (tailPosition i) d ∈ tailOccupied i ∨ roleTile p (.tail i) d = none := by
  cases p
  all_goals revert i hi d hd; decide

/-- Physical incoming membership transports the canonical singleton fibre
through the actual glue and stock equations. -/
theorem mem_tail_receivers_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length)
    (t : PhysicalTile 3 Label) :
    t ∈ incomingTiles S (roleTile p (.tail i)) (tailDirection i hi) ↔
      t = roleTile p (.tail (tailNext i hi)) := by
  rw [mem_incomingTiles, tail_outgoing p i hi]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t (tailDirection i hi).opposite)
    (some (.route p (.tailEdge i.val)))) ↔ _
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hface : t (tailDirection i hi).opposite =
        some (.route p (.tailEdge i.val)) := by
      rw [hg, Option.some.inj he]
    have hm : t ∈ canonicalFanFamily.fibre (tailDirection i hi).opposite
        (some (.route p (.tailEdge i.val))) :=
      Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hface⟩
    rw [canonical_tailEdge_fibre] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ canonicalFanFamily.fibre (tailDirection i hi).opposite
        (some (.route p (.tailEdge i.val))) := by
      rw [canonical_tailEdge_fibre]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hs,hface⟩ := Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hs, ?_⟩
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.route p (.tailEdge i.val),hface,rfl,hpos _⟩

/-- Every pre-fork source tail edge satisfies the indexed singleton-step
contract with the exact carried reset-parent blocker. -/
theorem tail_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length) :
    LocalStepOK S (canonicalIndex S.tileSet) (tailOccupied i)
      ⟨tailMove p i, tailDirection i hi, tailMove p (tailNext i hi)⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact tail_neighbor i hi
  · exact tail_next_vacant i hi
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (mem_tail_receivers_iff S hstock hpos p i hi t).trans
      Finset.mem_singleton.symm
  · intro d hd
    rcases tail_other_guard p i hi d hd with hoccupied | hblank
    · exact Or.inl hoccupied
    · right
      rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
      exact incomingTiles_of_blank hblank

theorem tailOccupied_succ (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length) :
    tailOccupied (tailNext i hi) = insert (tailPosition i) (tailOccupied i) := by
  revert i hi
  decide

/-- The total Nat-indexed move function is used only inside a bounded source
range; its fallback branch is outside the tail and never enters the route. -/
def tailMoveNat (p : Parity) (k : Nat) : Position 3 × PhysicalTile 3 Label :=
  if h : k < (tailPoints 31).length then tailMove p ⟨k,h⟩
  else tailMove p ⟨0,by decide⟩

theorem tailMoveNat_eq (p : Parity) (k : Nat)
    (hk : k < (tailPoints 31).length) :
    tailMoveNat p k = tailMove p ⟨k,hk⟩ := by
  simp [tailMoveNat, hk]

/-- Recursive RouteOK for every bounded suffix of the physical source tail.
The occupied set is exactly the reset parent plus earlier tail cells. -/
theorem tail_range_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (n k : Nat)
    (hk : k < (tailPoints 31).length)
    (hbound : k + n ≤ (tailPoints 31).length) :
    RouteOK S (canonicalIndex S.tileSet) (tailOccupied ⟨k,hk⟩)
      ((List.range' k n).map (tailMoveNat p)) := by
  induction n generalizing k with
  | zero => simp [RouteOK]
  | succ n ih =>
    cases n with
    | zero => simp [List.range',RouteOK]
    | succ n =>
      rw [List.range'_succ,List.map_cons]
      change (∃ out, LocalStepOK S (canonicalIndex S.tileSet)
        (tailOccupied ⟨k,hk⟩)
        ⟨tailMoveNat p k,out,tailMoveNat p (k+1)⟩) ∧ _
      constructor
      · have hk1 : k + 1 < (tailPoints 31).length := by omega
        refine ⟨tailDirection ⟨k,hk⟩ hk1, ?_⟩
        simpa only [tailMoveNat_eq p k hk,tailMoveNat_eq p (k+1) hk1,
          tailNext]
          using tail_localStep S hstock hpos p ⟨k,hk⟩ hk1
      · have hk1 : k + 1 < (tailPoints 31).length := by omega
        have h := ih (k+1) hk1 (by omega)
        have hocc : tailOccupied ⟨k+1,hk1⟩ =
            insert (tailPosition ⟨k,hk⟩) (tailOccupied ⟨k,hk⟩) :=
          tailOccupied_succ ⟨k,hk⟩ hk1
        rw [tailMoveNat_eq p k hk]
        change RouteOK S (canonicalIndex S.tileSet)
          (insert (tailPosition ⟨k,hk⟩) (tailOccupied ⟨k,hk⟩)) _
        rw [← hocc]
        simpa only [List.range'_succ,List.map_cons] using h

/-- The source tail list is the bounded role sequence used above. -/
theorem tailPiece_eq_moves (p : Parity) :
    tailPiece p 31 =
      ((List.range' 0 (tailPoints 31).length).map (tailMoveNat p)) := by
  cases p <;> rfl

/-- The complete pre-fork tail is a local singleton route from the carried
reset-parent blocker. No frontier statement is made past the first gate. -/
theorem tailPiece_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) :
    RouteOK S (canonicalIndex S.tileSet) {pos 31 1 0} (tailPiece p 31) := by
  have h := tail_range_route S hstock hpos p (tailPoints 31).length 0
    (by decide) (by omega)
  simpa only [tailPiece_eq_moves, tailOccupied,List.take_zero,List.map_nil,
    List.toFinset_nil,Finset.insert_empty] using h

/-- The source tail does not revisit a cell before its fork. -/
theorem tailPiece_nodup (p : Parity) :
    ((tailPiece p 31).map Prod.fst).Nodup := by
  cases p <;> decide

/-- The checked tail yields a forced prefix from a state whose frontier has
the actual tail head as its sole move. The station-to-release frontier handoff
is a separate obligation; this theorem makes that premise explicit. -/
theorem tail_forcedPrefix (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (htemperature : S.temperature = 1)
    (p : Parity) (start : S.State)
    (initial : EnabledFrontier S start)
    (hcut : RouteCut S start {pos 31 1 0} (tailPiece p 31))
    (hfront : ∀ first rest, tailPiece p 31 = first :: rest →
      initial.moves = {first}) :
    ∃ forced : ForcedPrefix S (tailPiece p 31).length,
      forced.state 0 = start ∧
      List.ofFn (fun i : Fin (tailPiece p 31).length =>
        ({ position := forced.pos i, tile := forced.tile i } : S.Placement)) =
        (tailPiece p 31).map (Move.toPlacement S) := by
  exact route_forcedPrefix S (canonicalIndex S.tileSet)
    (canonicalIndex_checkB S.tileSet) htemperature (tailPiece p 31)
    (tailPiece_nodup p) start initial {pos 31 1 0} hcut hfront
    (tailPiece_route S hstock hpos p)

#print axioms tail_reverse
#print axioms routeRole_tailEdge_receiver
#print axioms canonical_tailEdge_fibre
#print axioms tail_localStep
#print axioms tail_range_route
#print axioms tailPiece_route
#print axioms tail_forcedPrefix

end Tile.Section4.U4.FanStructuralReleaseTailPrefix
