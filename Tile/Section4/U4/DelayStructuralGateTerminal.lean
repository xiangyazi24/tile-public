/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralStationExclusion
public import Tile.Section4.U4.DelayStructuralSerialClassifier
public import Tile.Section4.U4.DelayStructuralInventory
public import Tile.Checker.FiniteSingletonTraceCertificate

@[expose] public section


/-! The physical final DELAY gate has no receiver above it. Station tiles
exclude gate labels, and the only route occurrence is an outgoing +z face
of a final prefix, never the receiving -z face. -/
set_option autoImplicit false
namespace Tile.Section4.U4.DelayStructuralGateTerminal
open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.DelayStructuralControl Tile.Section4.U4.DelayStructuralCore
open Tile.Section4.U4.DelayStructuralRouteGeometry Tile.Section4.U4.DelayStructuralRoutePrefix
open Tile.Section4.U4.DelayStructuralRouteContinuation Tile.Section4.U4.DelayStructuralRouteRoles
open Tile.Section4.U4.DelayStructuralSerialClassifier Tile.Section4.U4.DelayStructuralSerialReceivers
open Tile.Section4.U4.DelayStructuralInventory

/-- A prefix's gate label occurs only on its declared positive-z output. -/
theorem prefix_gate_direction (μ ν : Mode) (launch p : Parity) (k : DKey)
    (i : Fin (prefixPoints 31 0 k).length) (d : Direction 3)
    (h : prefixTile ν p k 31 0 i d = some (.gate μ launch)) : d = zp := by
  obtain hin | hout | hfinal := serialTile_face_cases (prefixPoints 31 0 k) (31,1,0)
    (.resetStart ν p (.live k)) (prefixEdge ν p k) (prefixFinal ν p k) i d (.gate μ launch) h
  · obtain ⟨hd,hg⟩ := hin
    split_ifs at hg <;> cases k <;> simp_all [prefixEdge]
  · obtain ⟨hn,hd,hg⟩ := hout
    cases k <;> simp [prefixEdge] at hg
  · cases k with
    | idle ph => simp [prefixFinal] at hfinal
    | dormant => simp [prefixFinal] at hfinal
    | deposit ph bit first final =>
      cases final <;> simp [prefixFinal] at hfinal
      exact hfinal.2.1.symm

/-- Every nonprefix source route role excludes a gate label entirely. -/
theorem role_no_gate_zm (μ ν : Mode) (launch p : Parity) (k : DKey) (r : Role k) :
    roleTile ν p k r zm ≠ some (.gate μ launch) := by
  intro hf
  cases r with
  | «prefix» i =>
    have := prefix_gate_direction μ ν launch p k i zm hf
    exact (by decide : zm ≠ zp) this
  | head h i =>
    apply serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
      (.route ν p k .upperStart) (fun n => .route ν p k (.headEdge n))
      (some (zp,nextLaunch ν p k)) i (.gate μ launch) zm (by simp)
      (by intro n; simp) ?_ hf
    intro d l hfinal hd; cases hfinal; simp [nextLaunch]
  | lowerFirst h i =>
    apply serialTile_ne_face (lowerPoints 31 0 true) (31,8,5)
      (.route ν p k (.lowerStart true)) (fun n => .route ν p k (.lowerEdge true n))
      (some (xm,.west (DelayStructuralWest.label ν p k .entrance))) i (.gate μ launch) zm
      (by simp) (by intro n; simp) ?_ hf
    intro d l hfinal hd; cases hfinal; simp
  | lowerMiddle h i =>
    apply serialTile_ne_face (lowerPoints 31 0 false) (31,8,5)
      (.route ν p k (.lowerStart false)) (fun n => .route ν p k (.lowerEdge false n))
      (some (xm,.west (DelayStructuralWest.label ν p k .entrance))) i (.gate μ launch) zm
      (by simp) (by intro n; simp) ?_ hf
    intro d l hfinal hd; cases hfinal; simp
  | tailFork h => simp only [roleTile,tailForkTile] at hf; split_ifs at hf <;> simp_all
  | middleFork h => simp only [roleTile,middleForkTile] at hf; split_ifs at hf <;> simp_all
  | west h i =>
    simp only [roleTile,westTile,DelayStructuralWest.westTile] at hf
    split_ifs at hf <;> simp_all

/-- No tile in the whole operational DELAY family receives the gate above
its producer. This consumes the station exclusion and every route role. -/
theorem delayFamily_gate_fibre_empty (μ : Mode) (launch : Parity) :
    delayFamily.fibre zm (some (.gate μ launch)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hstock,hface⟩ := Family.mem_fibre.mp ht
  rcases (mem_delayFamily_stock_iff t).mp hstock with hs | hr
  · exact DelayStructuralStationExclusion.stationFamily_noForbidden zm (.gate μ launch) t hs hface
  · obtain ⟨⟨⟨ν,p,s⟩,r⟩,heq⟩ := Family.mem_stock.mp hr
    change roleTile ν p (keyOf s.val) r = t at heq
    rw [← heq] at hface
    exact role_no_gate_zm μ ν launch p (keyOf s.val) r hface

/-- A physical positive-z gate output contributes no enabled move, for any
strength function on the actual family stock. -/
theorem gate_incoming_empty (S : System 3 Label) (hstock : S.tileSet = delayFamily.stock)
    (μ : Mode) (launch : Parity) (tile : PhysicalTile 3 Label) (hface : tile zp = some (.gate μ launch)) :
    incomingTiles S tile zp = ∅ := by
  rw [← indexedIncoming_eq_incomingTiles S (canonicalIndex S.tileSet)
    (canonicalIndex_checkB S.tileSet)]
  simp only [indexedIncoming,hface]
  split_ifs
  · ext t
    rw [PortIndex.mem_lookup_iff (canonicalIndex S.tileSet) S.tileSet
      (canonicalIndex_checkB S.tileSet) (_,_) t]
    rw [hstock,← Family.mem_fibre]
    change t ∈ delayFamily.fibre zm (some (.gate μ launch)) ↔ t ∈ ∅
    rw [delayFamily_gate_fibre_empty]
  · rfl

#print axioms delayFamily_gate_fibre_empty
#print axioms gate_incoming_empty
end Tile.Section4.U4.DelayStructuralGateTerminal
