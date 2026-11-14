/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarArmPasses

/-!
# Geometry of the arm: the two-block cube and HEAD avoidance (transport proof §2.4 `pre_cube`)

Every move of the arm `R5StarArmPasses.armMoves ρ bay fork` is the move of an outgoing
occurrence satisfying `O[ρ,bay]`:

* `mkOcc`: the occurrence of move `j` of a piece at a frame (its frame constraint and word are
  supplied by `At`: `at_frameCompatible`, `at_word_ne`);
* `armMoves_O`: every arm move is the position/tile of an `O[ρ,bay]` occurrence;
* **`armMoves_cube`** (`pre_cube`, arm part): every arm move lies in the cube of the sender
  block or of the block across the chain's exit side (`R5StarArmCube.o_cube`);
* **`armMoves_ne_head`**: no arm move is at the HEAD site of a block other than the sender
  (`R5StarHeadVacant.o_ne_head`).
-/

set_option autoImplicit false
noncomputable section

namespace Tile.Section4.Round3.R5StarArmGeometry
open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.U4
open Tile.Section4.Round3.R5StarOutgoingSource (RunContext RunKind DelayRun NativeFrame
  SourcePiece Occurrence EntryRef)
open Tile.Section4.Round3.R5StarOutgoingSource.Dispatch (Root)
open Tile.Section4.Round3.R5StarOutgoingLegs (segAt legAt len)
open Tile.Section4.Round3.R5StarOutgoingFrames (legFrame)
open R5ServiceInstallLayout (destination exitSide)
open R5StarOutgoingEnvelope R5StarArmPasses

/-- The occurrence of move `j` of the piece `P` at frame `f`. -/
def mkOcc (P : SourcePiece) (f : NativeFrame) (hf : P.FrameCompatible f)
    (hw : P.context.word.bits ≠ []) (j : Fin (P.moves f.turn).length) : Occurrence where
  ref := .birth 0
  parent := .birth 0
  source := P
  frame := f
  frame_eq := hf
  nonemptyWord := hw
  index := j
  choice := if P.choiceReached j.val then some (.birth 0) else none
  choice_eq := by split <;> simp_all

section At
variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {f : NativeFrame} {P : SourcePiece}

/-- `At` fixes the frame constraint of the piece. -/
theorem at_frameCompatible (hturn : ρ.frame.turn.val = s % 4)
    (hA : At n ρ bay s idx i P.context f) : P.FrameCompatible f := by
  obtain ⟨hidx, -, -, -, hcl⟩ := hA
  unfold SourcePiece.FrameCompatible
  cases hseg : segAt bay idx with
  | out =>
      rw [hseg] at hcl
      obtain ⟨rfl, hfr, hkind, -⟩ := hcl
      obtain ⟨rfl, -, -⟩ := R5StarOutgoingLegs.out_leg n bay hidx hseg
      rw [hkind]
      show f.turn = _
      rw [← ρ.frame_eq, hfr]
      apply Fin.ext
      show ((legAt n bay 0).j + s) % 4 = ρ.frame.turn.val
      rw [legAt_zero, hturn]
      simp [R5StarOutgoingFrames.bayLeg]
  | lift =>
      rw [hseg] at hcl
      rcases hcl.2 with ⟨-, ⟨p, hp⟩, -⟩ | ⟨-, ⟨p, hp⟩, -⟩ | ⟨-, ⟨p, hp⟩, -⟩ <;> rw [hp] <;> trivial
  | trv j => rw [hseg] at hcl; obtain ⟨-, -, ⟨p, hp⟩, -⟩ := hcl; rw [hp]; trivial
  | dly j =>
      rw [hseg] at hcl
      obtain ⟨run, hctx, hfr, -⟩ := hcl
      rw [hctx]
      exact hfr
  | tdm j => rw [hseg] at hcl; obtain ⟨-, h3, p, hp, -⟩ := hcl; rw [hp]; trivial
  | tdn => rw [hseg] at hcl; obtain ⟨-, h3, p, hp, -⟩ := hcl; rw [hp]; trivial

/-- `At` words are nonempty. -/
theorem at_word_ne (hA : At n ρ bay s idx i P.context f) : P.context.word.bits ≠ [] := by
  intro h
  have hlen := hA.2.2.1
  rw [h] at hlen
  have := two_le_L n
  simp at hlen
  omega

end At

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- **Every arm move is the move of an `O[ρ,bay]` occurrence.** -/
theorem armMoves_O {ρ : Root} (ha : R5StarDispatchAnchor.AnchoredRoot code hcode hseed ρ)
    (hc : R5StarDispatchAnchor.CanonicalRoot code hcode ρ) (bay : Fin 3) (fork : EntryRef)
    {m : R5StarDeliveryLinks.Move} (hm : m ∈ armMoves ρ bay fork) :
    ∃ x : Occurrence, O_at code hcode hseed ρ bay x ∧ x.position = m.1 ∧ x.tile = m.2 := by
  obtain ⟨s, hs, hat⟩ := arm_at ha hc bay fork
  unfold armMoves at hm
  obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp hm
  unfold R5StarDeliveryMoves.placed at hm
  obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
  obtain ⟨j, hj, hjm⟩ := List.getElem_of_mem hm0
  obtain ⟨idx, i, hA⟩ := hat x hx
  refine ⟨mkOcc x.1 x.2 (at_frameCompatible hs hA) (at_word_ne hA) ⟨j, hj⟩,
    ⟨ha, hc, s, hs, idx, i, hA⟩, ?_, ?_⟩
  · show x.2.place ((x.1.moves x.2.turn)[j]'hj).1 = _
    rw [hjm]
  · show ((x.1.moves x.2.turn)[j]'hj).2 = _
    rw [hjm]

/-- **`pre_cube` on the arm**: every arm move is in the cube of the sender block or of the block
across the chain's exit side. -/
theorem armMoves_cube {ρ : Root} (ha : R5StarDispatchAnchor.AnchoredRoot code hcode hseed ρ)
    (hc : R5StarDispatchAnchor.CanonicalRoot code hcode ρ) (bay : Fin 3) (fork : EntryRef) :
    ∀ m ∈ armMoves ρ bay fork,
      R5StarFiniteEnvelope.InCube code ρ.word.sender m.1 ∨
        R5StarFiniteEnvelope.InCube code
          (destination (ρ.word.sender, exitSide (CBPElbow.cbpFrameIndex ρ.side) bay)) m.1 := by
  intro m hm
  obtain ⟨x, hO, hpos, -⟩ := armMoves_O ha hc bay fork hm
  rw [← hpos]
  exact R5StarArmCube.o_cube hO

/-- **HEAD avoidance on the arm**: no arm move is at the HEAD site of a block other than the
sender. -/
theorem armMoves_ne_head {ρ : Root} (ha : R5StarDispatchAnchor.AnchoredRoot code hcode hseed ρ)
    (hc : R5StarDispatchAnchor.CanonicalRoot code hcode ρ) (bay : Fin 3) (fork : EntryRef)
    (y : Position 2) (side : Fin 4) (hy : y ≠ ρ.word.sender) :
    ∀ m ∈ armMoves ρ bay fork, m.1 ≠ R5StarCaseNoHead.headSite code.tiles.length y side := by
  intro m hm
  obtain ⟨x, hO, hpos, -⟩ := armMoves_O ha hc bay fork hm
  rw [← hpos]
  exact R5StarHeadVacant.o_ne_head hO y side hy

end Tile.Section4.Round3.R5StarArmGeometry

#print axioms Tile.Section4.Round3.R5StarArmGeometry.armMoves_O
#print axioms Tile.Section4.Round3.R5StarArmGeometry.armMoves_cube
#print axioms Tile.Section4.Round3.R5StarArmGeometry.armMoves_ne_head
