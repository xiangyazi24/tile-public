/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Checker.FiniteSingletonRouteNodup
import Tile.Gadgets.CertifiedRouteFromRouteOK
import Tile.Section4.Round3.Q6StructuralGuideFork
import Tile.Section4.Round3.R5ClaimFactsS4
import Tile.Section4.Round3.R5ExemptWorld
import Tile.Section4.Round3.R5NativeIntakeSeparation
import Tile.Section4.Round3.R5Q6NativeSpell
import Tile.ATAM.Replay
import Tile.Section4.Round3.Q6StructuralPositiveParent

/-! The odd Q6 chronology directly from the installed semantic constructors.
This module proves the whole-word stock and positive-chain facts without a
numeric tile decoder or an installed receiver uniqueness premise. -/
set_option autoImplicit false

namespace Tile.Section4.Round3.G1SemanticWord
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock Tile.Gadgets.Competition
open Tile.Section4.U4
open Q6StructuralState Q6StructuralTransition Q6StructuralReader
open Q6StructuralStation Q6StructuralSpelling

attribute [local irreducible] R5Platform.platform

def station (T : System 3 String) (u : Position 3) (s : State) (b : Bool) :
    List T.Placement :=
  (stationPiece true s b).map fun m =>
    ⟨Position.translate u m.1, physicalSpell m.2⟩

def first (T : System 3 String) (u : Position 3) (s : State) (b : Bool) :
    T.Placement :=
  ⟨Position.translate u (readerPos b .lu), physicalSpell (readerTile true s b .lu)⟩

def last (T : System 3 String) (u : Position 3) (s : State) (b : Bool) :
    T.Placement :=
  ⟨Position.translate u (pos 31 1 0), physicalSpell (forkTile true s b)⟩

def nextOrigin (u : Position 3) : Position 3 :=
  Position.translate u (pos 32 0 0)

def word (T : System 3 String) (u : Position 3) (s : State) :
    List Bool → List T.Placement
  | [] => []
  | b :: w => station T u s b ++ word T (nextOrigin u) (step s b).2 w

theorem station_head (T : System 3 String) (u : Position 3) (s : State) (b : Bool) :
    (station T u s b).head? = some (first T u s b) := rfl

theorem station_last (T : System 3 String) (u : Position 3) (s : State) (b : Bool) :
    (station T u s b).getLast? = some (last T u s b) := by
  simp only [station, stationPiece, List.map_append, List.map_cons, List.map_nil,
    List.getLast?_append, List.getLast?_singleton, Option.some_or]
  rfl

theorem word_head (T : System 3 String) (u : Position 3) (s : State)
    (b : Bool) (w : List Bool) :
    (word T u s (b :: w)).head? = some (first T u s b) := by
  simp only [word, List.head?_append, station_head, Option.some_or]

theorem station_chain (T : System 3 String)
    (hstrength : ∀ l, 0 < T.glue.strength l)
    (u : Position 3) (s : State) (b : Bool) :
    List.IsChain (PositiveBond T) (station T u s b) := by
  apply Q6StructuralPositiveParent.installed_station_chain hstrength
  intro p e
  exact Position.translate_commute u e.step p

/-- The outgoing fork of every station supports the next station's LU,
including tail and BACKWRITE states. -/
theorem seam (T : System 3 String)
    (hstrength : ∀ l, 0 < T.glue.strength l)
    (u : Position 3) (s : State) (b c : Bool) :
    PositiveBond T (last T u s b)
      (first T (nextOrigin u) (step s b).2 c) := by
  refine ⟨zm, ?_, ?_⟩
  · change Position.translate zm.step
        (Position.translate (nextOrigin u) (readerPos c .lu)) =
      Position.translate u (pos 31 1 0)
    funext i
    fin_cases i <;>
      simp [nextOrigin, readerPos, Position.translate_apply, pos, zm,
        Direction.step, AxisSign.coefficient] <;> omega
  · apply (GluePhysics.bond_pos_iff _ _ _).mpr
    refine ⟨labelSpell (.north (.lo true (step s b).2 3)), ?_, ?_, hstrength _⟩
    · simp [first, physicalSpell, readerTile, rawTile, zm, xp]
    · simp [last, physicalSpell, forkTile, zm, zp, xm, Direction.opposite,
        AxisSign.opposite]

/-- A whole semantic word is one positive chain, with no condition on
the input grammar needed for this static adjacency statement. -/
theorem word_chain (T : System 3 String)
    (hstrength : ∀ l, 0 < T.glue.strength l)
    (u : Position 3) (s : State) (w : List Bool) :
    List.IsChain (PositiveBond T) (word T u s w) := by
  induction w generalizing u s with
  | nil => simp [word]
  | cons b w ih =>
      apply List.IsChain.append (station_chain T hstrength u s b)
        (ih (nextOrigin u) (step s b).2)
      intro a ha c hc
      rw [station_last] at ha
      cases w with
      | nil => simp [word] at hc
      | cons d rest =>
          rw [word_head] at hc
          simp only [Option.mem_def, Option.some.injEq] at ha hc
          subst a
          subst c
          exact seam T hstrength u s b d

/-- Convert the already concrete word chain to the replay engine's path
representation; this changes only the list's packaging. -/
theorem path_of_chain (T : System 3 String) (a : T.Placement)
    (rest : List T.Placement) (h : List.IsChain (PositiveBond T) (a :: rest)) :
    PositiveLabeledPath T.glue.interactionLaw (a.position, a.tile)
      (rest.map fun m => (m.position, m.tile)) := by
  induction rest generalizing a with
  | nil => exact .nil _
  | cons b rest ih =>
      have hh := List.isChain_cons_cons.mp h
      exact .cons hh.1 (ih b hh.2)

#print axioms word_chain
#print axioms path_of_chain
end Tile.Section4.Round3.G1SemanticWord
