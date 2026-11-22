/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.FupExclusion

@[expose] public section


/-! TRV station constructors expose closed source ports. State rows and path
indices remain symbolic; terminal receiver overrides belong to routeFamily. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.TrvStationExclusion
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Travel.TrvControl Tile.Construction.Travel.TrvSpelling
open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore
open Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide
open Tile.Construction.Travel.TrvStation
open Tile.Construction.Passes.Delay.FrameExclusion Tile.Construction.Passes.Delay.OriginBoundary
open Tile.Construction.Passes.Delay.OriginBoundary

private def ClosedString (s : String) : Prop := ∃ a, s = a ++ "]"
private def ClosedTile (t : PhysicalTile 3 String) : Prop :=
  ∀ e s, t e = some s → ClosedString s
private def ClosedPiece (xs : List (Position 3 × PhysicalTile 3 String)) : Prop :=
  ∀ m ∈ xs, ClosedTile m.2

private theorem closed_one (a : String) : ClosedString (a ++ "]") := ⟨a,rfl⟩
private theorem closed_two (a : String) : ClosedString (a ++ "]]") :=
  ⟨a ++ "]", by simp [String.append_assoc]⟩

private theorem north_base_closed (raw : String) : ClosedString (northBase raw) := by
  change ClosedString ("c43-r1-north[north17[base," ++ raw ++ "]]")
  exact closed_two _

private theorem north_closed (port : NorthPort) : ClosedString (northPortSpell port) := by
  cases port <;> dsimp only [northPortSpell]
  all_goals first | exact north_base_closed _ | exact closed_two _

private theorem guide_closed (p : Parity) (s : State) (port : GuidePort) :
    ClosedString (guidePortSpell p s port) := by
  cases port <;> dsimp only [guidePortSpell] <;> exact closed_one _

private theorem reset_closed (p : Parity) (s : State) :
    ClosedString (resetStartSpell p s) := closed_one _

private theorem tile2_closed (d₁ d₂ : Direction 3) (g₁ g₂ : String)
    (h₁ : ClosedString g₁) (h₂ : ClosedString g₂) :
    ClosedTile (tile2 d₁ g₁ d₂ g₂) := by
  intro e s h
  unfold tile2 at h
  split_ifs at h <;> cases h
  · exact h₁
  · exact h₂

private theorem north_tile2_closed (d₁ d₂ : Direction 3) (a b : NorthPort) :
    ClosedTile (tile2 d₁ (northPortSpell a) d₂ (northPortSpell b)) :=
  tile2_closed _ _ _ _ (north_closed a) (north_closed b)

@[simp] private theorem piece_nil : ClosedPiece [] := by simp [ClosedPiece]
@[simp] private theorem piece_cons (m) (xs) :
    ClosedPiece (m :: xs) ↔ ClosedTile m.2 ∧ ClosedPiece xs := by
  simp [ClosedPiece]
@[simp] private theorem piece_append (xs ys) :
    ClosedPiece (xs ++ ys) ↔ ClosedPiece xs ∧ ClosedPiece ys := by
  simp [ClosedPiece,or_imp,forall_and]
@[simp] private theorem piece_map {α : Type} (xs : List α)
    (f : α → Position 3 × PhysicalTile 3 String) :
    ClosedPiece (xs.map f) ↔ ∀ a ∈ xs, ClosedTile (f a).2 := by
  simp [ClosedPiece]
@[simp] private theorem piece_flatMap {α : Type} (xs : List α)
    (f : α → List (Position 3 × PhysicalTile 3 String)) :
    ClosedPiece (xs.flatMap f) ↔ ∀ a ∈ xs, ClosedPiece (f a) := by
  constructor
  · intro h a ha m hm
    exact h m (List.mem_flatMap.mpr ⟨a,ha,hm⟩)
  · intro h m hm
    obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hm
    exact h a ha m hm

private theorem reader_closed (p : Parity) (s : State) (b : Bool) (r : Role) :
    ClosedTile (readerTile p s b r) := by
  intro e l h
  cases r <;> simp only [readerTile] at h <;>
    split_ifs at h <;> cases h <;> exact north_closed _

private theorem reader_piece_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (readerPiece p s b) := by
  rw [readerPiece,piece_map]
  intro r _
  exact reader_closed p s b r

private theorem basic_store_closed (p : Parity) (s : State) (b : Bool) :
    ClosedTile (startTile p s b) ∧ ClosedTile (startSecondTile p s b) ∧
      ClosedTile (bridgeStartTile p s b) ∧ ClosedTile (northCornerTile p s b) := by
  simp only [startTile,startSecondTile,bridgeStartTile,northCornerTile]
  split_ifs <;> exact ⟨north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,
    north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _⟩

private theorem terminal_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (evenTerminal p s b) ∧ ClosedPiece (oddTerminal p s b) := by
  simp only [evenTerminal,oddTerminal,piece_cons,piece_nil,and_true]
  exact ⟨⟨north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,
    north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _⟩,
    ⟨north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,
      north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _⟩⟩

private theorem raw_store_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (rawStorePiece p s b) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := basic_store_closed p s b
  obtain ⟨he,ho⟩ := terminal_closed p s b
  unfold rawStorePiece
  split_ifs <;> simp only [piece_append,piece_cons,piece_nil,piece_map,and_true]
  all_goals
    repeat' constructor
    all_goals first | assumption | (intro i _; exact north_tile2_closed _ _ _ _)

private theorem store_bridge_closed (p : Parity) (s : State) (b : Bool) :
    ClosedTile (storeBridge p s b).2 := north_tile2_closed _ _ _ _
private theorem changed_store_closed (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : ClosedTile t) :
    ClosedTile (changedStoreTile p s b q t) := by
  intro e l h
  simp only [changedStoreTile] at h
  split_ifs at h
  · cases h; exact north_closed _
  · cases h; exact north_closed _
  · exact ht e l h

private theorem native_store_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (nativeStorePiece p s b) := by
  unfold nativeStorePiece
  rw [piece_flatMap]
  rintro ⟨q,t⟩ hm
  have ht := changed_store_closed p s b q t (raw_store_closed p s b _ hm)
  dsimp only
  split_ifs <;> simp only [piece_cons,piece_nil,and_true]
  · exact ⟨store_bridge_closed p s b,ht⟩
  · exact ht

private theorem return_closed (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) : ClosedTile (returnTile p s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> cases h <;> exact north_closed _

private theorem return_bridge_closed (p : Parity) (s : State) (b : Bool) :
    ClosedTile (returnBridge p s b).2 := north_tile2_closed _ _ _ _
private theorem changed_return_closed (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    ClosedTile (changedReturnTile p s b i) := by
  intro e l h
  simp only [changedReturnTile] at h
  split_ifs at h
  · cases h; exact north_closed _
  · cases h; exact north_closed _
  · exact return_closed p s b i e l h

private theorem native_return_path_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (nativeReturnPath p s b) := by
  unfold nativeReturnPath
  rw [piece_flatMap]
  intro i _
  split_ifs <;> simp only [piece_cons,piece_nil,and_true]
  · exact ⟨changed_return_closed p s b i,return_bridge_closed p s b⟩
  · exact changed_return_closed p s b i

private theorem lo_tail_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (evenLoTail p s b) ∧ ClosedPiece (oddLoTail p s b) := by
  simp only [evenLoTail,oddLoTail,piece_cons,piece_nil,and_true]
  exact ⟨⟨north_tile2_closed _ _ _ _,north_tile2_closed _ _ _ _,
    north_tile2_closed _ _ _ _⟩,north_tile2_closed _ _ _ _⟩

private theorem changed_lo_closed (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : ClosedTile t) :
    ClosedTile (changedLoTile p s b q t) := by
  intro e l h
  simp only [changedLoTile] at h
  split_ifs at h
  · cases h; exact guide_closed _ _ _
  · exact ht e l h

private theorem native_return_closed (p : Parity) (s : State) (b : Bool) :
    ClosedPiece (nativeReturnPiece p s b) := by
  rw [nativeReturnPiece,piece_append]
  refine ⟨native_return_path_closed p s b,?_⟩
  rw [piece_map]
  rintro ⟨q,t⟩ hm
  apply changed_lo_closed p s b q t
  split_ifs at hm
  · exact (lo_tail_closed p s b).2 _ hm
  · exact (lo_tail_closed p s b).1 _ hm

private theorem guide_tile_closed (p : Parity) (s : State) (i : Fin 63) :
    ClosedTile (guideTile p s i) := by
  intro e l h
  simp only [guideTile] at h
  split_ifs at h <;> cases h <;> exact guide_closed _ _ _

private theorem guide_piece_closed (p : Parity) (s : State) :
    ClosedPiece (guidePiece p s) := by
  rw [guidePiece,piece_map]
  intro i _
  exact guide_tile_closed p s i

private theorem fork_closed (p : Parity) (s : State) (b : Bool) :
    ClosedTile (forkTile p s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h <;> cases h
  · exact guide_closed _ _ _
  · exact north_closed _
  · exact reset_closed _ _

/-- Every live face in the actual station constructor image is closed. -/
theorem station_face_closed (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : (q,t) ∈ stationPiece p s b)
    (e : Direction 3) (l : String) (hf : t e = some l) : ∃ a, l = a ++ "]" := by
  have hc : ClosedPiece (stationPiece p s b) := by
    simp only [stationPiece,nativeStationPiece,piece_append,piece_cons,piece_nil,and_true]
    exact ⟨⟨⟨⟨reader_piece_closed p s b,native_store_closed p s b⟩,
      native_return_closed p s b⟩,guide_piece_closed p (step s b)⟩,fork_closed p s b⟩
  exact hc _ ht e l hf

theorem station_no_internal_member {e : Direction 3} {g : Tile.Construction.Passes.Delay.Core.Label}
    (hq : InternalReceiverQuery e g) (t : PhysicalTile 3 String)
    (ht : t ∈ stationFamily.fibre e (some (Tile.Construction.Passes.Delay.Spelling.spell g))) :
        False := by
  obtain ⟨hs,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  obtain ⟨p,s,b,q,hm⟩ := mem_stationFamily_stock_iff t |>.mp hs
  obtain ⟨a,ha⟩ := station_face_closed p s b q t hm e _ hf
  exact query_ne_closed_port hq a ha

/-- Internal DELAY receiver origins in the actual TRV component must come
from its routes; their terminal launch alternatives remain explicit work. -/
theorem trv_internal_receiver_iff {e : Direction 3} {g : Tile.Construction.Passes.Delay.Core.Label}
    (hq : InternalReceiverQuery e g) (t : PhysicalTile 3 String) :
    t ∈ Tile.Construction.Travel.TrvFamily.trvFamily.fibre e
        (some (Tile.Construction.Passes.Delay.Spelling.spell g)) ↔
      t ∈ Tile.Construction.Travel.TrvRoute.routeFamily.fibre e
          (some (Tile.Construction.Passes.Delay.Spelling.spell g)) := by
  rw [Tile.Construction.Travel.TrvFamily.trv_fibre_eq_union,Finset.mem_union]
  exact or_iff_right (station_no_internal_member hq t)

#print axioms station_face_closed
#print axioms station_no_internal_member
#print axioms trv_internal_receiver_iff
end Tile.Construction.Passes.Delay.TrvStationExclusion
