/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.ReleaseForkJoint

@[expose] public section


/-! The last private source tail row enters the first release fork. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReleaseTailFork

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.StructuralGuide
open Tile.Construction.Passes.Fan.Station
open Tile.Construction.Passes.Fan.Route
open Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.StructuralSerialReceivers
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory
open Tile.Construction.Passes.Fan.ReleaseExclusion
open Tile.Construction.Passes.Fan.ReleaseTailPrefix
open Tile.Construction.Passes.Fan.ReleaseForkBranch
open Tile.Construction.Passes.Fan.ReleaseForkJoint

/-- A route role receiving tailFork on the east face is the physical fork
role itself; the final tail row exposes that port only on its west face. -/
theorem routeRole_tailFork_receiver (q p : Parity) (r : Role)
    (hface : roleTile q r xp = some (.route p .tailFork)) :
    q = p ∧ r = .tailFork := by
  cases r with
  | tail j =>
    have h := serialTile_ne_face (tailPoints 31) (31,1,0)
      (.resetStart q .live) (fun k => .route q (.tailEdge k))
      (some (xm,.route q .tailFork)) j (.route p .tailFork) xp
      (by simp) (by intro k; simp)
      (by intro d g hf hd; cases hf; exact False.elim (by simpa [xp,xm] using hd))
    exact False.elim (h hface)
  | lowerFirst j =>
    have h := serialTile_ne_label (lowerPoints true 31) (31,8,5)
      (.route q (.lowerStart true)) (fun k => .route q (.lowerEdge true k))
      (some (xm,.west q .entrance)) j (.route p .tailFork)
      (by simp) (by intro k; simp) (by intro d g hf; cases hf; simp) xp
    exact False.elim (h hface)
  | lowerMiddle j =>
    have h := serialTile_ne_label (lowerPoints false 31) (31,8,5)
      (.route q (.lowerStart false)) (fun k => .route q (.lowerEdge false k))
      (some (xm,.west q .entrance)) j (.route p .tailFork)
      (by simp) (by intro k; simp) (by intro d g hf; cases hf; simp) xp
    exact False.elim (h hface)
  | head j =>
    have h := serialTile_ne_label (headPoints (-1)) (-1,8,5)
      (.route q .upperStart) (fun k => .route q (.headEdge k)) none j
      (.route p .tailFork) (by simp) (by intro k; simp)
      (by intro d g hf; cases hf) xp
    simp only [roleTile,headTile,show xp ≠ zp by decide,↓reduceIte] at hface
    exact False.elim (h hface)
  | tailFork =>
    have hp : q = p := by
      simpa [roleTile,tailForkTile,xp] using hface
    exact ⟨hp,rfl⟩
  | middleFork => simp [roleTile,middleForkTile,xp] at hface
  | west j => simp [roleTile,westTile,xp] at hface
  | gate bay => simp [roleTile,gateTile,xp,zp,zm] at hface

theorem canonical_tailFork_fibre (p : Parity) :
    canonicalFanFamily.fibre xp (some (.route p .tailFork)) =
      {tailForkTile p} := by
  have hr : routeRoleFamily.fibre xp (some (.route p .tailFork)) =
      {tailForkTile p} := by
    ext t
    rw [Tile.Construction.Family.Family.mem_fibre]
    constructor
    · rintro ⟨ht,hface⟩
      obtain ⟨⟨q,r⟩,he⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
      change roleTile q r = t at he
      rw [← he] at hface ⊢
      obtain ⟨rfl,rfl⟩ := routeRole_tailFork_receiver q p r hface
      simp [roleTile]
    · intro ht
      simp only [Finset.mem_singleton] at ht
      subst t
      exact ⟨Tile.Construction.Passes.Fan.StructuralRouteCoverage.role_mem p .tailFork,
        by cases p <;> decide⟩
  have hs : stationFamily.fibre xp (some (.route p .tailFork)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    exact stationFamily_noRoute xp p .tailFork t
      (Tile.Construction.Family.Family.mem_fibre.mp ht).1
          (Tile.Construction.Family.Family.mem_fibre.mp ht).2
  have hb : bfLauncherFamily.fibre xp (some (.route p .tailFork)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨q,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp
        (Tile.Construction.Family.Family.mem_fibre.mp ht).1
    have hface := (Tile.Construction.Family.Family.mem_fibre.mp ht).2
    change bfLauncherTile q xp = _ at hface
    simpa [bfLauncherTile,xp,zm] using hface
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  rw [hs,hb,hr]
  simp

theorem mem_tailFork_receivers_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity)
    (t : PhysicalTile 3 Label) :
    t ∈ incomingTiles S (roleTile p (.tail tailLastIndex)) xm ↔
      t = tailForkTile p := by
  have hout : roleTile p (.tail tailLastIndex) xm = some (.route p .tailFork) := by
    cases p <;> decide
  rw [mem_incomingTiles,hout]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t xp)
    (some (.route p .tailFork))) ↔ _
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hface : t xp = some (.route p .tailFork) := by
      rw [hg,Option.some.inj he]
    have hm : t ∈ canonicalFanFamily.fibre xp (some (.route p .tailFork)) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hface⟩
    rw [canonical_tailFork_fibre] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ canonicalFanFamily.fibre xp (some (.route p .tailFork)) := by
      rw [canonical_tailFork_fibre]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hs,hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hs,?_⟩
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.route p .tailFork,hface,rfl,hpos _⟩

def tailLastOccupied : Finset (Position 3) :=
  insert (pos 31 8 6) (tailOccupied tailLastIndex)

/-- The final serial tail edge has a unique fork receiver, with its earlier
tail predecessor occupied. The upper guide blocker is carried for the next
step but is not needed to guard the last tail row. -/
theorem tailLast_fork_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    LocalStepOK S (canonicalIndex S.tileSet) tailLastOccupied
      ⟨(tailPosition tailLastIndex,roleTile p (.tail tailLastIndex)),xm,
        (pos 31 8 5,tailForkTile p)⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · change nbr (tailPosition tailLastIndex) xm = pos 31 8 5
    decide
  · change pos 31 8 5 ∉ tailLastOccupied
    decide
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (mem_tailFork_receivers_iff S hstock hpos p t).trans
      Finset.mem_singleton.symm
  · intro d hd
    by_cases hprev : d = ym
    · subst d
      left
      change nbr (tailPosition tailLastIndex) ym ∈ tailLastOccupied
      decide
    right
    rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    apply incomingTiles_of_blank
    change d ≠ xm at hd
    fin_cases d <;>
      first
      | exact False.elim (hd (by decide))
      | exact False.elim (hprev (by decide))
      | (cases p <;> decide)

/-- The occupied set after the last tail row is exactly the fork joint's
carried set: the reset parent, earlier tail, final tail, and guide blocker. -/
theorem forkOccupied_eq_tailLast :
    forkOccupied = insert (tailPosition tailLastIndex) tailLastOccupied := by
  simp only [forkOccupied,tailLastOccupied,Finset.insert_comm]

/-- The two physical handoffs at the tail fork use the same carried blocker. -/
theorem tailLast_fork_lower_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    RouteOK S (canonicalIndex S.tileSet) tailLastOccupied
      [tailMove p tailLastIndex,
       (pos 31 8 5,tailForkTile p),
       (pos 31 8 4,roleTile p (.lowerFirst lowerFirstIndex))] := by
  change (∃ out, LocalStepOK S (canonicalIndex S.tileSet)
    tailLastOccupied
    ⟨tailMove p tailLastIndex,out,(pos 31 8 5,tailForkTile p)⟩) ∧
    RouteOK S (canonicalIndex S.tileSet)
      (insert (tailPosition tailLastIndex) tailLastOccupied)
      [(pos 31 8 5,tailForkTile p),
       (pos 31 8 4,roleTile p (.lowerFirst lowerFirstIndex))]
  constructor
  · exact ⟨xm,tailLast_fork_localStep S hstock hpos p⟩
  · rw [← forkOccupied_eq_tailLast]
    exact ⟨⟨zm,fork_lower_localStep S hstock hpos p⟩,trivial⟩

def tailOccupiedWithGuide (i : Fin (tailPoints 31).length) :
    Finset (Position 3) := insert (pos 31 8 6) (tailOccupied i)

theorem tail_next_ne_guide (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length) :
    tailPosition (tailNext i hi) ≠ pos 31 8 6 := by
  revert i hi
  decide

theorem tail_localStep_withGuide (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length) :
    LocalStepOK S (canonicalIndex S.tileSet) (tailOccupiedWithGuide i)
      ⟨tailMove p i, tailDirection i hi, tailMove p (tailNext i hi)⟩ := by
  obtain ⟨hn,hvac,hfiber,hguard⟩ := tail_localStep S hstock hpos p i hi
  refine ⟨hn,?_,hfiber,?_⟩
  · simp only [tailOccupiedWithGuide,Finset.mem_insert,not_or]
    exact ⟨tail_next_ne_guide i hi,hvac⟩
  · intro d hd
    rcases hguard d hd with hocc | hblank
    · exact Or.inl (Finset.mem_insert_of_mem hocc)
    · exact Or.inr hblank

theorem tailOccupiedWithGuide_succ (i : Fin (tailPoints 31).length)
    (hi : i.val + 1 < (tailPoints 31).length) :
    tailOccupiedWithGuide (tailNext i hi) =
      insert (tailPosition i) (tailOccupiedWithGuide i) := by
  simp only [tailOccupiedWithGuide,tailOccupied_succ i hi,Finset.insert_comm]

/-- The bounded source tail continues through the physical fork and the
selected lower attachment, carrying the already occupied station guide cell. -/
theorem tail_range_fork_lower_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) (n k : Nat)
    (hk : k < (tailPoints 31).length)
    (hend : k + n = (tailPoints 31).length) :
    RouteOK S (canonicalIndex S.tileSet) (tailOccupiedWithGuide ⟨k,hk⟩)
      (((List.range' k n).map (tailMoveNat p)) ++
        [(pos 31 8 5,tailForkTile p),
         (pos 31 8 4,roleTile p (.lowerFirst lowerFirstIndex))]) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have hlast : k = tailLastIndex.val := by
        simp only [tailLastIndex] at *
        omega
      subst k
      have hfin : (⟨tailLastIndex.val,hk⟩ : Fin (tailPoints 31).length) =
          tailLastIndex := Fin.ext rfl
      simpa only [List.range'_succ,List.range'_zero,List.map_cons,
        List.map_nil,List.nil_append,tailMoveNat_eq p tailLastIndex.val hk,
        hfin,tailOccupiedWithGuide,tailLastOccupied,List.cons_append] using
        tailLast_fork_lower_route S hstock hpos p
    | succ n =>
      rw [List.range'_succ,List.map_cons]
      change (∃ out, LocalStepOK S (canonicalIndex S.tileSet)
        (tailOccupiedWithGuide ⟨k,hk⟩)
        ⟨tailMoveNat p k,out,tailMoveNat p (k+1)⟩) ∧ _
      constructor
      · have hk1 : k + 1 < (tailPoints 31).length := by omega
        refine ⟨tailDirection ⟨k,hk⟩ hk1,?_⟩
        simpa only [tailMoveNat_eq p k hk,tailMoveNat_eq p (k+1) hk1,
          tailNext] using tail_localStep_withGuide S hstock hpos p ⟨k,hk⟩ hk1
      · have hk1 : k + 1 < (tailPoints 31).length := by omega
        have h := ih (k+1) hk1 (by omega)
        rw [tailMoveNat_eq p k hk]
        change RouteOK S (canonicalIndex S.tileSet)
          (insert (tailPosition ⟨k,hk⟩) (tailOccupiedWithGuide ⟨k,hk⟩)) _
        rw [← tailOccupiedWithGuide_succ ⟨k,hk⟩ hk1]
        change RouteOK S (canonicalIndex S.tileSet)
          (tailOccupiedWithGuide ⟨k+1,hk1⟩)
          (((List.range' (k+1) (n+1)).map (tailMoveNat p)) ++
            [(pos 31 8 5,tailForkTile p),
             (pos 31 8 4,roleTile p (.lowerFirst lowerFirstIndex))])
        exact h

theorem tailPiece_fork_lower_route (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    RouteOK S (canonicalIndex S.tileSet) {pos 31 8 6,pos 31 1 0}
      (tailPiece p 31 ++
        [(pos 31 8 5,tailForkTile p),
         (pos 31 8 4,roleTile p (.lowerFirst lowerFirstIndex))]) := by
  have h := tail_range_fork_lower_route S hstock hpos p
    (tailPoints 31).length 0 (by decide) (by omega)
  simpa only [tailPiece_eq_moves,tailOccupiedWithGuide,tailOccupied,
    List.take_zero,List.map_nil,List.toFinset_nil,Finset.insert_empty,
    ] using h

#print axioms routeRole_tailFork_receiver
#print axioms canonical_tailFork_fibre
#print axioms mem_tailFork_receivers_iff
#print axioms tailLast_fork_localStep
#print axioms tailLast_fork_lower_route
#print axioms tailPiece_fork_lower_route

end Tile.Construction.Passes.Fan.ReleaseTailFork
