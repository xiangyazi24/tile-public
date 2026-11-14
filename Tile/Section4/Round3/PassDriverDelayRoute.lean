/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverDelay
public import Tile.Section4.Round3.PassDriverShift
public import Tile.Section4.U4.DelayStructuralRouteDriver
public import Tile.Checker.FiniteSingletonRouteHandoff
public import Tile.Checker.FiniteSingletonRouteEffect
public import Mathlib.Tactic.Linarith

@[expose] public section


/-! Physical DELAY route forcing and the structural reset-segment driver. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.PassDriverDelayRoute
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.PassDriver
open Tile.Section4.U4.DelayStructuralControl Tile.Section4.U4.DelayStructuralCore
open Tile.Section4.U4.DelayStructuralInventory

/-- A physical route placed at offset `v`. -/
def piece {PieceLabel : Type*} (v : Position 3)
    (route : List (PhysicalMove 3 PieceLabel)) : List (PhysicalMove 3 PieceLabel) :=
  route.map (fun e => translateMove v e)

/-- **A checked physical route is forced at any offset.** -/
theorem checked_piece_forced (S : System 3 Label) (hτ : S.temperature = 1)
    (route : List (PhysicalMove 3 Label)) (ex : PhysicalMove 3 Label) (occ : List (Position 3))
    (hcheck : RouteOK S (canonicalIndex S.tileSet) occ.toFinset (route ++ [ex]))
    (hnodup : ((route ++ [ex]).map Prod.fst).Nodup)
    (v : Position 3) (st : S.State)
    (hocc : ∀ q ∈ occ, ¬ Configuration.Vacant st.1 (Position.translate v q))
    (hvac : ∀ m ∈ route ++ [ex], Configuration.Vacant st.1 (Position.translate v m.1))
    (hfront : ∃ F : EnabledFrontier S st,
      F.moves = {translateMove v ((route ++ [ex]).headD ex)}) :
    ∃ forced : ForcedPrefix S (piece v route).length,
      forced.state 0 = st ∧
      List.ofFn (fun i : Fin (piece v route).length =>
        ({ position := forced.pos i, tile := forced.tile i } : S.Placement)) =
        (piece v route).map (Move.toPlacement S) ∧
      ∃ fr : EnabledFrontier S (forced.state (Fin.last (piece v route).length)),
        fr.moves = {translateMove v ex} := by
  have hindex := canonicalIndex_checkB S.tileSet
  have hroute := RouteOK.translate _ _ hcheck v
  obtain ⟨initial, hinit⟩ := hfront
  have hmap : (route ++ [ex]).map (translateMove v) =
      piece v route ++ [translateMove v ex] := by
    simp [piece, List.map_append]
  rw [hmap] at hroute
  obtain ⟨forced, h0, hpl, fr, hfr⟩ :=
    route_forcedPrefix_handoff S _ hindex hτ (translateMove v ex)
      (piece v route) st initial
      ((occ.toFinset).image (Position.translate v))
      (by
        have := hnodup.map (Position.translate_injective v)
        simpa [piece, List.map_map, Function.comp_def, translateMove] using this)
      (by
        constructor
        · intro q hq
          obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
          exact hocc q0 (List.mem_toFinset.mp hq0)
        · intro m hm
          rw [List.mem_append, piece, List.mem_map, List.mem_singleton] at hm
          rcases hm with ⟨e, he, rfl⟩ | rfl
          · exact hvac e (List.mem_append_left _ he)
          · exact hvac ex (by simp))
      (by
        intro first rest heq
        rw [hinit]
        cases route with
        | nil =>
            simp only [piece, List.map_nil, List.nil_append, List.cons.injEq] at heq
            rw [← heq.1]; rfl
        | cons e r =>
            simp only [piece, List.map_cons, List.cons_append, List.cons.injEq] at heq
            rw [← heq.1]; rfl)
      hroute
  exact ⟨forced, h0, hpl, fr, hfr⟩

/-- A placement whose every face is blocked or has no receiver enables nothing. -/
theorem newMoves_eq_empty_of_faces (S : System 3 Label) (A : RawAssembly 3 (GluePort Label))
    (n : Position 3) (u : PhysicalTile 3 Label)
    (h : ∀ e, ¬ Configuration.Vacant A (nbr n e) ∨ incomingTiles S u e = ∅) :
    newMoves S A n u = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro m hm
  simp only [newMoves, Finset.mem_biUnion, Finset.mem_image, mem_vacantOutDirs] at hm
  obtain ⟨e, hvac, t, ht, -⟩ := hm
  rcases h e with h1 | h1
  · exact h1 hvac
  · rw [h1] at ht; simp at ht

/-- Every face of the final physical tile is blocked or has no receiver. -/
def terminalOK (S : System 3 Label) (cells : List (Position 3))
    (e : PhysicalMove 3 Label) : Prop :=
  ∀ d, nbr e.1 d ∈ cells ∨ incomingTiles S e.2 d = ∅

set_option backward.isDefEq.respectTransparency false in
/-- **A checked physical route ending in a terminal tile is forced and leaves
nothing enabled.** -/
theorem checked_piece_terminal (S : System 3 Label) (hτ : S.temperature = 1)
    (route : List (PhysicalMove 3 Label)) (last : PhysicalMove 3 Label) (occ : List (Position 3))
    (hcheck : RouteOK S (canonicalIndex S.tileSet) occ.toFinset (route ++ [last]))
    (hnodup : ((route ++ [last]).map Prod.fst).Nodup)
    (hterm : terminalOK S (occ ++ (route ++ [last]).map Prod.fst) last)
    (v : Position 3) (st : S.State)
    (hocc : ∀ q ∈ occ, ¬ Configuration.Vacant st.1 (Position.translate v q))
    (hvac : ∀ m ∈ route ++ [last], Configuration.Vacant st.1 (Position.translate v m.1))
    (hfront : ∃ F : EnabledFrontier S st,
      F.moves = {translateMove v ((route ++ [last]).headD last)}) :
    ∃ (n : ℕ) (forced : ForcedPrefix S n),
      forced.state 0 = st ∧
      List.ofFn (fun i : Fin n =>
        ({ position := forced.pos i, tile := forced.tile i } : S.Placement)) =
        (piece v (route ++ [last])).map (Move.toPlacement S) ∧
      ∃ fr : EnabledFrontier S (forced.state (Fin.last n)), fr.moves = ∅ := by
  obtain ⟨left, h0, hpl, fr, hfr⟩ :=
    checked_piece_forced S hτ route last occ hcheck hnodup v st hocc hvac hfront
  have hunique := fr.canAttach_iff_of_singleton hfr
  have enabled : S.CanAttach (left.state (Fin.last (piece v route).length))
      (Position.translate v last.1) last.2 := (hunique _ _).mpr ⟨rfl, rfl⟩
  let right : ForcedPrefix S 1 :=
    ForcedPrefix.prepend (ForcedPrefix.nil (S.attachState _ _ _ enabled)) _ _ _
      enabled hunique rfl
  refine ⟨(piece v route).length + 1, ForcedPrefix.append left right rfl, ?_, ?_, ?_⟩
  · rw [ForcedPrefix.append_state_zero]; exact h0
  · rw [placements_append left right rfl, hpl]
    simp [piece, right, ForcedPrefix.prepend, Move.toPlacement, List.map_append, translateMove]
  · rw [ForcedPrefix.append_state_last]
    refine ⟨fr.advance hτ enabled, ?_⟩
    show (fr.moves.filter fun m => m.1 ≠ Position.translate v last.1) ∪
      newMoves S (left.state (Fin.last (piece v route).length)).1
        (Position.translate v last.1) last.2 = ∅
    rw [advance_moves_eq fr hfr, newMoves_eq_empty_of_faces]
    intro e
    have hh := hterm e
    rcases hh with hin | hempty
    · left
      have hnbr : nbr (Position.translate v last.1) e = Position.translate v (nbr last.1 e) := route_nbr_translate _ _ _
      rw [hnbr]
      rcases List.mem_append.mp hin with hocc' | hroute
      · exact ForcedPrefix.endpoint_occupied_of_initial left _ (h0 ▸ hocc _ hocc')
      · obtain ⟨m, hm, hmeq⟩ := List.mem_map.mp hroute
        rcases List.mem_append.mp hm with hm | hm
        · have hmem : Move.toPlacement S (translateMove v m) ∈
              (piece v route).map (Move.toPlacement S) :=
            List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨m, hm, rfl⟩, rfl⟩
          have hocc2 := ForcedPrefix.endpoint_occupied_of_mem left _ hpl _ hmem
          rw [← hmeq]
          exact hocc2
        · -- the last tile's own cell is not adjacent to itself
          rw [List.mem_singleton] at hm
          subst hm
          exact absurd hmeq.symm (nbr_ne_self _ _)
    · exact Or.inr hempty

/-- Source reset driver, with an actual control state as key witness. -/
abbrev routeDriver := Tile.Section4.U4.DelayStructuralRouteDriver.routeDriver

/-- All seven obligations for the actual reset-segment consumer. -/
theorem route_obligations (S : System 3 Label)
    (hstock : S.tileSet = delayFamily.stock) (hpositive : ∀ g, 0 < S.glue.strength g)
    (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Section4.U4.DelayStructuralWest.continuing (keyOf s) = true) :
    (routeDriver μ p s).Obligations S (canonicalIndex S.tileSet) :=
  Tile.Section4.U4.DelayStructuralRouteDriver.route_obligations S hstock hpositive μ p s hs

#print axioms checked_piece_forced
#print axioms checked_piece_terminal
#print axioms route_obligations
end Tile.Section4.Round3.PassDriverDelayRoute
