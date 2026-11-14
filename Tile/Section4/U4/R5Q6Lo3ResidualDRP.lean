/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.R5Q6Lo3ForeignResidualStrings
public import Tile.Section4.U4.R5Q6Lo3ForeignFrames

@[expose] public section


/-! Source-role separation for the frame-zero DRP family at the odd Q6SER
LO3 receiving port. Namespace-preserving replacement and the serial source
constructor establish the invariant without evaluating physical stock. -/
set_option autoImplicit false

namespace Tile.Section4.U4.R5Q6Lo3ResidualDRP

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (xm xp ym yp zm zp)
open Tile.Section4.Round3 Q6StructuralState Q6StructuralSpelling
open R5Inventory R5Q6Lo3ForeignFrames

/-- The namespace invariant is proved on source constructors, at every face. -/
private def PrivateLabel (a : String) : Prop := a.toList[7]? ≠ some 'n'
private def PrivateTile (t : PhysicalTile 3 String) : Prop :=
  ∀ d a, t d = some a → PrivateLabel a

private theorem drp_private (a : String) : PrivateLabel (DRPString.drp a) := by
  simp [PrivateLabel, DRPString.drp, String.toList_append]

/-! The source spelling has a fixed literal head. Its state and transition
suffixes remain opaque during prefix extraction. -/
private def SourcePre (p a : String) : Prop := ∃ rest, a = p ++ rest

private theorem SourcePre.lit {p a : String} (h : p.toList <+: a.toList) :
    SourcePre p a := by
  obtain ⟨tail, ht⟩ := h
  refine ⟨String.ofList tail, ?_⟩
  apply String.toList_injective
  simpa only [String.toList_append, String.toList_ofList] using ht.symm

private theorem SourcePre.append {p a : String} (h : SourcePre p a) (tail : String) :
    SourcePre p (a ++ tail) := by
  obtain ⟨rest, rfl⟩ := h
  exact ⟨rest ++ tail, String.append_assoc ..⟩

private theorem nativeLabel_private (g : Q6StructuralProbeReader.Label) :
    PrivateLabel (DRPSourceNative.nativeLabel g) := by
  have hp : SourcePre "c43-r1-" (Q6StructuralProbeReader.labelSpell g) := by
    cases g with
    | north port =>
      cases port <;>
        (dsimp only [Q6StructuralProbeReader.labelSpell,
          Q6StructuralProbeReader.northPortSpell, Q6StructuralProbeReader.northBase]
         simp only [String.append_assoc]
         exact SourcePre.append (SourcePre.lit (by decide)) _)
    | guide p s port =>
      cases port <;>
        (dsimp only [Q6StructuralProbeReader.labelSpell,
          Q6StructuralProbeReader.guidePortSpell]
         simp only [String.append_assoc]
         exact SourcePre.append (SourcePre.lit (by decide)) _)
    | resetStart p k =>
      dsimp only [Q6StructuralProbeReader.labelSpell]
      simp only [String.append_assoc]
      exact SourcePre.append (SourcePre.lit (by decide)) _
  obtain ⟨tail, ht⟩ := hp
  obtain ⟨rest, hr⟩ := R5P5StringReplacePrefix.replace_prefix_of_first_byte
    "c43-r1-" tail "PROBE6.BAD" "DRP.c" (by decide) (by
      intro i hi
      change i < 7 at hi
      interval_cases i <;> decide +kernel +revert)
  obtain ⟨out, ho⟩ := R5Q6Lo3ForeignResidual.replace_initial_prefix
    "c43-r1-" rest "c43-r1-DRP:" (by decide)
  unfold DRPSourceNative.nativeLabel
  rw [ht,hr,ho]
  exact drp_private out

private theorem native_tile_private (t : PhysicalTile 3 Q6StructuralProbeReader.Label) :
    PrivateTile (GlueLift.liftTile DRPSourceNative.nativeLabel t) := by
  intro d a ha
  obtain ⟨g, _, rfl⟩ := Option.map_eq_some_iff.mp ha
  exact nativeLabel_private g

private theorem station_private (p b : Bool) (t : PhysicalTile 3 String)
    (ht : t ∈ DRPString.stationTiles p b) : PrivateTile t := by
  simp only [DRPString.stationTiles, List.mem_append, List.mem_singleton] at ht
  rcases ht with (ht | ht) | rfl
  · simp only [DRPSourceNative.nativeTiles, DRPSourceNative.nativePiece,
      List.mem_map] at ht
    obtain ⟨_, ⟨⟨q,u⟩, _, rfl⟩, rfl⟩ := ht
    exact native_tile_private u
  · obtain ⟨⟨q,u⟩, _, rfl⟩ := List.mem_map.mp ht
    exact native_tile_private u
  · intro d a ha
    unfold DRPString.stationFork at ha
    split_ifs at ha <;> cases ha <;> apply drp_private

private theorem serial_private (points : List DRPString.Pt) (producer : DRPString.Pt)
    (incoming : String) (edge : Nat → String) (finalFace : Direction 3 × String)
    (hin : PrivateLabel incoming) (hedge : ∀ n, PrivateLabel (edge n))
    (hfinal : PrivateLabel finalFace.2) (i : Fin points.length) :
    PrivateTile (DRPString.serialTile points producer incoming edge finalFace i) := by
  intro d a ha
  by_cases hz : i.val = 0 <;> by_cases hn : i.val + 1 < points.length
  all_goals
    simp only [DRPString.serialTile, hz, hn, ↓reduceIte, ↓reduceDIte] at ha
    split_ifs at ha <;> cases ha
  all_goals first | exact hin | exact hedge _ | exact hfinal

private theorem serial_list_private (points : List DRPString.Pt) (producer : DRPString.Pt)
    (incoming : String) (edge : Nat → String) (finalFace : Direction 3 × String)
    (hin : PrivateLabel incoming) (hedge : ∀ n, PrivateLabel (edge n))
    (hfinal : PrivateLabel finalFace.2) (t : PhysicalTile 3 String)
    (ht : t ∈ DRPString.serialTiles points producer incoming edge finalFace) :
    PrivateTile t := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
  exact serial_private points producer incoming edge finalFace hin hedge hfinal i

private theorem route_label_private (p : Bool) (key name : String) :
    PrivateLabel (DRPString.routePort p key name) := drp_private _
private theorem lower_label_private (p : Bool) (key : String) (first : Bool) :
    PrivateLabel (DRPString.lowerPort p key first) := drp_private _
private theorem edge_private (p : Bool) (key phase : String) (n : Nat) :
    PrivateLabel (DRPString.routeEdge p key phase n) := drp_private _
private theorem lower_edge_private (p : Bool) (key : String) (first : Bool) (n : Nat) :
    PrivateLabel (DRPString.lowerEdge p key first n) := drp_private _

private theorem tail_private (p : Bool) (key : String) (x : Int)
    (t : PhysicalTile 3 String) (ht : t ∈ DRPString.tailTiles p key x) : PrivateTile t :=
  serial_list_private (DRPString.tailPoints x) (x,1,0)
    (DRPString.drp ("reset-start[" ++ DRPString.parityText p ++ "," ++ key ++ "]"))
    (DRPString.routeEdge p key "tail") (xm, DRPString.routePort p key "reset-tail-fork")
    (drp_private _) (edge_private p key "tail")
    (route_label_private p key "reset-tail-fork") t ht
private theorem lower_private (p : Bool) (key : String) (x : Int) (first : Bool)
    (t : PhysicalTile 3 String) (ht : t ∈ DRPString.lowerTiles p key x first) : PrivateTile t :=
  serial_list_private (DRPString.lowerPoints x first) (x,8,5)
    (DRPString.lowerPort p key first) (DRPString.lowerEdge p key first)
    (xm, DRPString.routePort p key "reset-west-in") (lower_label_private p key first)
    (lower_edge_private p key first) (route_label_private p key "reset-west-in") t ht
private theorem west_private (p : Bool) (key : String) (x : Int)
    (t : PhysicalTile 3 String) (ht : t ∈ DRPString.westTiles p key x) : PrivateTile t :=
  serial_list_private (DRPString.westPoints x) (x-1,8,5)
    (DRPString.routePort p key "reset-west-in") (DRPString.routeEdge p key "west")
    (xm, DRPString.routePort p key "reset-arrive") (route_label_private p key "reset-west-in")
    (edge_private p key "west") (route_label_private p key "reset-arrive") t ht
private theorem tail_fork_private (p : Bool) (key : String) :
    PrivateTile (DRPString.tailFork p key) := by
  intro d a ha
  unfold DRPString.tailFork at ha
  split_ifs at ha <;> cases ha <;> apply drp_private
private theorem middle_fork_private (p : Bool) (key : String) :
    PrivateTile (DRPString.middleFork p key) := by
  intro d a ha
  unfold DRPString.middleFork at ha
  split_ifs at ha <;> cases ha <;> apply drp_private
private theorem launch_private (p cont : Bool) :
    PrivateLabel (if cont then DRPString.contLaunch p else DRPString.oldLaunch p) := by
  cases cont <;> cases p <;>
    simp [PrivateLabel, DRPString.contLaunch, DRPString.oldLaunch, DRPString.drp,
      String.toList_append]
private theorem head_private (p cont : Bool) (key : String)
    (t : PhysicalTile 3 String)
    (ht : t ∈ DRPString.headTiles p key
      (if cont then DRPString.contLaunch p else DRPString.oldLaunch p)) : PrivateTile t :=
  serial_list_private DRPString.headPoints (-1,8,5) _ _ _ (route_label_private p key "reset-upper")
    (edge_private p key "head") (launch_private p cont) t ht

private theorem route_private (p cont : Bool) (n : Fin 5) (t : PhysicalTile 3 String)
    (ht : t ∈ DRPString.routeTiles p cont n) : PrivateTile t := by
  simp only [DRPString.routeTiles, List.mem_append, List.mem_singleton] at ht
  rcases ht with ((ht | rfl) | ht) | ht
  · exact tail_private _ _ _ t ht
  · exact tail_fork_private _ _
  · obtain ⟨j, _, ht⟩ := List.mem_flatMap.mp ht
    simp only [List.mem_append, List.mem_singleton] at ht
    rcases ht with (ht | ht) | rfl
    · exact lower_private _ _ _ _ t ht
    · exact west_private _ _ _ t ht
    · exact middle_fork_private _ _
  · exact head_private _ _ _ t ht

/-- Every raw role carries only DRP/BF labels; arbitrary route length and
source positions are handled by list membership and the serial constructor. -/
theorem raw_zm_private (i : DRPString.SourceRole) :
    match DRPString.rawGen i zm with
    | none => True
    | some a => a.toList[7]? ≠ some 'n' := by
  have h : PrivateTile (DRPString.rawGen i) := by
    rcases i with (⟨s,k⟩ | ⟨r,k⟩) | ⟨p,cont⟩
    · exact station_private _ _ _ (List.getElem_mem k.isLt)
    · exact route_private _ _ _ _
        (List.mem_of_mem_dropLast (List.getElem_mem k.isLt))
    · intro d a ha
      simp only [DRPString.rawGen, DRPString.routeHead, DRPString.headTile] at ha
      split_ifs at ha <;> cases ha
      · exact edge_private p (DRPString.keyText cont) "head" 49
      · exact launch_private p true
      · exact launch_private p false
  cases he : DRPString.rawGen i zm with
  | none => trivial
  | some a => exact h zm a he

/-- The replacement head receives a private route edge from below. -/
theorem repaired_zm_private :
    match DRPString.repairedHead zm with
    | none => True
    | some a => a.toList[7]? ≠ some 'n' := by
  simp [DRPString.repairedHead, DRPString.headTile, DRPString.routeEdge,
    DRPString.routeLabel, DRPString.drp, zm, zp]

#print axioms raw_zm_private
#print axioms repaired_zm_private
end Tile.Section4.U4.R5Q6Lo3ResidualDRP
