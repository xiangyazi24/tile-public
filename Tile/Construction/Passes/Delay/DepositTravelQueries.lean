/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.DepositFBoundary

@[expose] public section


/-! The actual TRAVEL component excludes all three DELAY query classes.
The positive TRAVEL gate receiver remains in
Tile.Construction.Passes.Delay.DepositTravelBoundary. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.DepositTravelQueries
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.DepositProbeTailBoundary
open Tile.Construction.Passes.Delay.DepositCatalogForeign
open Tile.Construction.Passes.Delay.DepositCatalogSources
open Tile.Construction.Passes.Delay.DepositPrefixForeign
open Tile.Construction.Passes.Delay.DepositFBoundary
open Tile.Construction.Travel.TrvRoute

def QueryFree (s : String) : Prop :=
  ∀ (q : Query) (r j : Fin 4), framedQuery q r ≠ Tile.Construction.Labels.SourceSpell.frame s j

theorem head_free (s : String) (hs : Head s) : QueryFree s := (head_separated s hs).1

theorem closed_free (s : String) (hs : Tile.Construction.Labels.SourceLabelGrammar.Closed s) :
    QueryFree s := by
  intro q r j
  obtain ⟨stem,μ,h⟩ := query_mode q
  unfold framedQuery
  rw [h]
  exact mode_ne_closed stem μ s hs r j

theorem north_free (s : String) (hn : s.toList[7]? = some 'n') : QueryFree s := by
  intro q r j h
  rw [framedQuery,render_eq_frame] at h
  have hs := frame_char s j 7 'n' hn
  rcases query_namespace q with hq | hq
  all_goals
    have hquery := frame_char (querySpell q) r 7 _ hq
    rw [h,hs] at hquery
    contradiction

theorem key_prefix (key : Tile.Construction.Travel.TrvKey.Key) :
    ∃ tail, Tile.Construction.Travel.TrvKey.keyName key = "TRV" ++ tail := by
  cases key with
  | contD => exact ⟨"cD",rfl⟩
  | contT => exact ⟨"cT",rfl⟩
  | nextD => exact ⟨"nD",rfl⟩
  | nextT => exact ⟨"nT",rfl⟩
  | delayD => exact ⟨"dlyD",rfl⟩
  | delayT => exact ⟨"dlyT",rfl⟩
  | tdmD => exact ⟨"tdmD",rfl⟩
  | tdmT => exact ⟨"tdmT",rfl⟩
  | tdn0 => exact ⟨"tdn0",rfl⟩
  | tdn1 => exact ⟨"tdn1",rfl⟩
  | tdn3 => exact ⟨"tdn3",rfl⟩

theorem reset_free (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) :
    QueryFree (resetStart p key) := closed_free _ (append_closed _)

theorem tailFork_free (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) :
    QueryFree (tailFork p key) := by
  obtain ⟨tail,ht⟩ := key_prefix key
  apply head_free
  cases p <;> dsimp only [tailFork,routeLabel,keyed,
      Tile.Construction.Travel.TrvSpelling.paritySpell]
  all_goals simp only [String.intercalate_singleton,ht]
  all_goals q6foreign_head_tac

theorem nextLaunch_free (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) :
    QueryFree (nextLaunch p key) := by
  apply north_free
  cases key <;> dsimp only [nextLaunch,trvLaunch,delayLaunch,tdmLaunch,tdnLaunch,
    Tile.Construction.Travel.TrvSpelling.northPortSpell,
        Tile.Construction.Travel.TrvSpelling.northBase,
    Tile.Construction.Passes.Delay.NorthSpelling.spell,
        Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
    Tile.Construction.Passes.Delay.NorthSpelling.northBase,Tile.Construction.Passes.Tdm.North.lo,
        Tile.Construction.Passes.Tdm.North.localLab,
    Tile.Construction.Passes.Tdm.North.baseLab,Tile.Construction.Passes.Tdm.North.rawLab,
        Tile.Construction.Passes.Tdm.Core.modeSpell]
  all_goals repeat (apply char_append)
  all_goals decide

macro "ddtq_route_free" : tactic =>
  `(tactic| (apply head_free; dsimp only [tailEdge,lowerStart,lowerEdge,westIn,westEdge,westArrive,
      upperStart,headEdge,routeLabel,keyed]; simp only [String.intercalate_cons_cons,
      String.intercalate_singleton]; q6foreign_head_tac))

abbrev QueryTile (t : PhysicalTile 3 String) : Prop := FaceIn (fun _ => QueryFree) t
abbrev QueryPiece (xs : List (Position 3 × PhysicalTile 3 String)) : Prop :=
  MovesIn (fun _ => QueryFree) xs

theorem queryPiece_append (xs ys : List (Position 3 × PhysicalTile 3 String)) :
    QueryPiece (xs ++ ys) ↔ QueryPiece xs ∧ QueryPiece ys :=
  movesIn_append (fun _ => QueryFree) xs ys

theorem serial_free (xs : List Pt) (producer : Pt) (incoming : String) (edge : Nat → String)
    (d : Direction 3) (g : String) (i : Fin xs.length)
    (hin : QueryFree incoming) (hedge : ∀ n, QueryFree (edge n)) (hg : QueryFree g) :
    QueryTile (serialTile xs producer incoming edge (some (d,g)) i) := by
  intro e l h
  simp only [serialTile] at h
  split_ifs at h <;> simp_all <;>
    first | (subst h; exact hedge _) | (obtain ⟨_,rfl⟩ := h; exact hedge _)

theorem serialPiece_free (xs : List Pt) (producer : Pt) (incoming : String) (edge : Nat → String)
    (d : Direction 3) (g : String)
    (hin : QueryFree incoming) (hedge : ∀ n, QueryFree (edge n)) (hg : QueryFree g) :
    QueryPiece (serialPiece xs producer incoming edge (some (d,g))) := by
  intro m hm
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
  exact serial_free xs producer incoming edge d g i hin hedge hg

theorem tail_piece_free (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) (x : Int) :
    QueryPiece (tailPiece p key x) := by
  dsimp only [tailPiece]
  apply serialPiece_free
  · exact reset_free p key
  · intro n; ddtq_route_free
  · exact tailFork_free p key

theorem lower_piece_free (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key)
    (first : Bool) (x : Int) : QueryPiece (lowerPiece p key first x) := by
  dsimp only [lowerPiece]
  apply serialPiece_free
  · ddtq_route_free
  · intro n; ddtq_route_free
  · ddtq_route_free

theorem head_piece_free (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) :
    QueryPiece (headPiece p key) := by
  dsimp only [headPiece]
  apply serialPiece_free
  · ddtq_route_free
  · intro n; ddtq_route_free
  · exact nextLaunch_free p key

theorem fork_tiles_free (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) :
    QueryTile (tailForkTile p key) ∧ QueryTile (middleForkTile p key) := by
  constructor
  all_goals intro e s h
  · simp only [tailForkTile] at h
    split_ifs at h
    · cases h; exact tailFork_free p key
    · cases h; ddtq_route_free
    · cases h; ddtq_route_free
  · simp only [middleForkTile] at h
    split_ifs at h <;> cases h <;> ddtq_route_free

theorem west_piece_free (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) (x : Int) :
    QueryPiece (westPiece p key x) := by
  intro m hm e s h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
  dsimp only [westTile] at h
  split_ifs at h <;> cases h <;> ddtq_route_free

theorem route_piece_free (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) (n : Fin 5) :
    QueryPiece (routePiece p key n) := by
  unfold routePiece
  simp only [queryPiece_append]
  refine ⟨⟨⟨tail_piece_free p key _,?_⟩,?_⟩,head_piece_free p key⟩
  · intro m hm
    obtain rfl := List.mem_singleton.mp hm
    exact (fork_tiles_free p key).1
  · intro m hm
    obtain ⟨i,_,hm⟩ := List.mem_flatMap.mp hm
    have hs : QueryPiece (segmentPiece p key (decide (i+1=n.val+1)) (i+1)) := by
      unfold segmentPiece
      simp only [queryPiece_append]
      refine ⟨⟨lower_piece_free p key _ _,west_piece_free p key _⟩,?_⟩
      intro m hm
      obtain rfl := List.mem_singleton.mp hm
      exact (fork_tiles_free p key).2
    exact hs m hm

theorem source_free (t : PhysicalTile 3 String) (ht : t ∈
    Tile.Construction.Travel.TrvFamily.trvFamily.stock) :
    QueryTile t := by
  rcases (Tile.Construction.Travel.TrvFamily.mem_trvFamily_stock_iff t).mp ht with hs | hs
  · obtain ⟨p,s,b,q,hm⟩ := (Tile.Construction.Travel.TrvStation.mem_stationFamily_stock_iff t).mp hs
    intro e l hf
    obtain ⟨a,rfl⟩ := Tile.Construction.Passes.Delay.TrvStationExclusion.station_face_closed p s b q
        t hm e l hf
    exact closed_free _ (append_closed _)
  · obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hs
    exact route_piece_free i.1.1 i.1.2.1 i.1.2.2 _ (List.getElem_mem i.2.isLt)

/-- Complete query exclusion for the actual framed TRAVEL component. -/
theorem trv_query_empty (j r : Fin 4) (q : Query) (e : Direction 3) :
    (Tile.Construction.Passes.Delay.DepositTravelBoundary.trvComponent j).fibre e
        (some (framedQuery q r)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.component_stock] at hs
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hs
  rw [Tile.Construction.Frames.Frozen.tile_apply] at hf
  obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp hf
  exact source_free u hu _ a ha q r j (by simpa only [frozen_eq_frame] using he.symm)

#check @trv_query_empty
#print axioms QueryFree
#print axioms head_free
#print axioms closed_free
#print axioms north_free
#print axioms key_prefix
#print axioms reset_free
#print axioms tailFork_free
#print axioms nextLaunch_free
#print axioms QueryTile
#print axioms QueryPiece
#print axioms queryPiece_append
#print axioms serial_free
#print axioms serialPiece_free
#print axioms tail_piece_free
#print axioms lower_piece_free
#print axioms head_piece_free
#print axioms fork_tiles_free
#print axioms west_piece_free
#print axioms route_piece_free
#print axioms source_free
#print axioms trv_query_empty
end Tile.Construction.Passes.Delay.DepositTravelQueries
