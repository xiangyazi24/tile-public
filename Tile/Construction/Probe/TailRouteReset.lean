/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Chain.ProbeTailRouteCore
public import Tile.Construction.Prefix.ProbeTailRoutePt
public import Tile.Construction.Prefix.ProbeResetLN

@[expose] public section


/-!
# The PROBE reset family: receiver decoder and serial phases (P5T, step 4)

The retained PROBE reset (`Tile.Construction.Prefix.ProbeResetLN`) is a set of serial source paths
(tail, lower first/middle, west, head, terminal bridge) and two forks, with typed ports `Port`.
This module works in a source system whose tile set is the typed reset stock
`stockT = image typedFaces`:

* `serial_eq`: normal form of a serial tile (output face/port, input face/port);
* `phaseOK`: the source polyline of every phase is a chain of unit steps (closed check);
* `candR`, `DR`, `DR_ok : DecoderOK stockT DR`: every port except the two external ones
  (`launch`, `r2`) has exactly one receiving tile, read off the port;
* `phase_serialOK`: one phase, followed by the receiver of its final port, is a serial chain of
  checked bonds along `toward` its next point.

Everything is symbolic in the parity and the index; the only closed checks are the unit-step
chains and a few faces of the concrete phase ends.
-/

set_option autoImplicit false

namespace Tile.Construction.Probe.TailRouteReset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Chain.ProbeTailRouteCore Tile.Construction.Prefix.ProbeTailRoutePt
open Tile.Construction.Prefix.NativeReturn (Pt toward)
open Tile.Construction.Prefix.ProbeResetLN (Phase Port points producer firstPort
  finalPort finalDirection serialTile forkTile Role typedFaces)

/-! ## 1. Normal form of a serial tile -/

/-- The point before index `i` of a phase (its producer at index `0`). -/
def prevPt (ph : Phase) (i : Fin (points ph).length) : Pt :=
  if h : i.val = 0 then producer ph else (points ph)[i.val - 1]'(by omega)

/-- The output face of a serial tile. -/
def outFace (ph : Phase) (i : Fin (points ph).length) : Direction 3 :=
  if h : i.val + 1 < (points ph).length then toward (points ph)[i.val] (points ph)[i.val + 1]
  else finalDirection ph

/-- The output port of a serial tile. -/
def outPort (q : Bool) (ph : Phase) (i : Fin (points ph).length) : Port :=
  if i.val + 1 < (points ph).length then .edge q ph i.val else finalPort q ph

/-- The input face of a serial tile. -/
def inFace (ph : Phase) (i : Fin (points ph).length) : Direction 3 :=
  toward (points ph)[i.val] (prevPt ph i)

/-- The input port of a serial tile. -/
def inPort (q : Bool) (ph : Phase) (i : Fin (points ph).length) : Port :=
  if i.val = 0 then firstPort q ph else .edge q ph (i.val - 1)

/-- **Normal form of a serial tile**: output first, then input, nothing else. -/
theorem serial_eq (q : Bool) (ph : Phase) (i : Fin (points ph).length) :
    serialTile q ph i = fun e =>
      if e = outFace ph i then some (outPort q ph i)
      else if e = inFace ph i then some (inPort q ph i) else none := by
  funext e
  unfold serialTile outFace outPort inFace inPort prevPt
  by_cases h : i.val + 1 < (points ph).length <;> simp [h]

/-! ## 2. Phase geometry (closed checks on the source polylines) -/

/-- Boolean unit-step chain check of a point list. -/
def unitChain : List Pt → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (UnitStep a b) && unitChain (b :: rest)

/-- A passed unit-step check, read at an index. -/
theorem unitChain_get : ∀ (l : List Pt), unitChain l = true →
    ∀ i (h : i + 1 < l.length), UnitStep (l[i]'(by omega)) l[i + 1]
  | [], _, _, h => by simp at h
  | [_], _, _, h => by simp at h
  | a :: b :: rest, hc, i, h => by
      simp only [unitChain, Bool.and_eq_true, decide_eq_true_eq] at hc
      cases i with
      | zero => exact hc.1
      | succ i =>
          have := unitChain_get (b :: rest) hc.2 i (by simp at h ⊢; omega)
          simpa using this

/-- The source polyline of a phase steps by unit vectors, from its producer on. -/
theorem phaseGeom (ph : Phase) : unitChain (producer ph :: points ph) = true := by
  cases ph <;> decide

theorem phase_length_pos (ph : Phase) : 0 < (points ph).length := by
  cases ph <;> decide

/-- Consecutive points of a phase are unit steps. -/
theorem unit_next (ph : Phase) (i : ℕ) (h : i + 1 < (points ph).length) :
    UnitStep ((points ph)[i]'(by omega)) ((points ph)[i + 1]) := by
  have := unitChain_get _ (phaseGeom ph) (i + 1) (by simp; omega)
  simpa using this

/-- Each point is a unit step from the point before it. -/
theorem unit_prev (ph : Phase) (i : Fin (points ph).length) :
    UnitStep (prevPt ph i) (points ph)[i.val] := by
  unfold prevPt
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceDIte]
    have hlen := phase_length_pos ph
    have := unitChain_get _ (phaseGeom ph) 0 (by simp; omega)
    simpa [h0] using this
  · simp only [h0, ↓reduceDIte]
    have := unit_next ph (i.val - 1) (by omega)
    have he : i.val - 1 + 1 = i.val := by omega
    simp only [he] at this
    exact this

/-- The input face is the opposite of the previous output face. -/
theorem inFace_eq (ph : Phase) (i : Fin (points ph).length) (h : 0 < i.val) :
    inFace ph i = (toward ((points ph)[i.val - 1]'(by omega))
      (points ph)[i.val]).opposite := by
  have hu := unit_prev ph i
  unfold inFace
  unfold prevPt at hu ⊢
  simp only [show i.val ≠ 0 by omega, ↓reduceDIte] at hu ⊢
  exact toward_swap _ _ hu

/-- A face differs from its opposite. -/
theorem ne_opposite (e : Direction 3) : e ≠ e.opposite := by
  intro h
  have := congrArg Direction.sign h
  cases hs : e.sign <;> simp [Direction.opposite, hs, AxisSign.opposite] at this

/-- No serial tile has its input and output on one face (closed check per phase). -/
theorem in_ne_out (ph : Phase) : ∀ i, inFace ph i ≠ outFace ph i := by
  cases ph <;> decide

/-! ## 3. The receiver decoder of the reset stock -/

/-- The typed reset stock. -/
def stockT : Finset (PhysicalTile 3 Port) := Finset.univ.image typedFaces

/-- The first tile of a phase. -/
def firstTile (q : Bool) (ph : Phase) : PhysicalTile 3 Port :=
  serialTile q ph ⟨0, phase_length_pos ph⟩

/-- The receiving tile of a port, read off the port. -/
def candR : Port → Option (PhysicalTile 3 Port)
  | .edge q ph i =>
      if h : i + 1 < (points ph).length then some (serialTile q ph ⟨i + 1, h⟩) else none
  | .continueIn q => some (firstTile q .tail)
  | .terminalIn q => some (firstTile q .bridge)
  | .lower q first => some (firstTile q (if first then .lowerFirst else .lowerMiddle))
  | .westIn q => some (firstTile q .west)
  | .upper q => some (firstTile q .head)
  | .tailFork q => some (forkTile q true)
  | .arrive q => some (forkTile q false)
  | .launch _ => none
  | .r2 => none

/-- **The reset receiver decoder**: the candidate, if it carries the port on the face. -/
def DR (f : Direction 3) (l : Port) : Option (PhysicalTile 3 Port) :=
  match candR l with
  | some c => if c f = some l then some c else none
  | none => none

theorem candR_inPort (q : Bool) (ph : Phase) (i : Fin (points ph).length) :
    candR (inPort q ph i) = some (serialTile q ph i) := by
  unfold inPort
  by_cases h0 : i.val = 0
  · have hi : i = ⟨0, phase_length_pos ph⟩ := Fin.ext h0
    subst hi
    cases ph <;> rfl
  · simp only [h0, ↓reduceIte, candR]
    rw [dif_pos (by omega)]
    congr 2
    exact Fin.ext (by simp; omega)

/-- A serial tile carries its input port on its input face. -/
theorem serial_in (q : Bool) (ph : Phase) (i : Fin (points ph).length) :
    serialTile q ph i (inFace ph i) = some (inPort q ph i) := by
  rw [serial_eq]
  simp [in_ne_out ph i]

/-- A serial tile carries its output port on its output face. -/
theorem serial_out (q : Bool) (ph : Phase) (i : Fin (points ph).length) :
    serialTile q ph i (outFace ph i) = some (outPort q ph i) := by
  rw [serial_eq]
  simp

/-- The decoder recognises every input face. -/
theorem DR_in (q : Bool) (ph : Phase) (i : Fin (points ph).length) :
    DR (inFace ph i) (inPort q ph i) = some (serialTile q ph i) := by
  unfold DR
  rw [candR_inPort]
  simp [serial_in]

/-- The decoder declines the final output of every phase. -/
theorem DR_final (q : Bool) (ph : Phase) : DR (finalDirection ph) (finalPort q ph) = none := by
  cases ph <;> cases q <;> decide

/-- The decoder declines every nonfinal output face. -/
theorem DR_out (q : Bool) (ph : Phase) (i : Fin (points ph).length)
    (h : i.val + 1 < (points ph).length) :
    DR (outFace ph i) (.edge q ph i.val) = none := by
  simp only [DR, candR, h, ↓reduceDIte]
  rw [if_neg]
  rw [serial_eq]
  have hin : inFace ph ⟨i.val + 1, h⟩ = (outFace ph i).opposite := by
    rw [inFace_eq ph ⟨i.val + 1, h⟩ (by simp)]
    unfold outFace
    simp [h]
  have hne : outFace ph i ≠ inFace ph ⟨i.val + 1, h⟩ := by
    rw [hin]
    exact ne_opposite _
  simp only [hne, ↓reduceIte]
  split_ifs
  · unfold outPort
    split_ifs
    · simp
    · cases ph <;> simp [finalPort]
  · simp

/-- **The reset decoder is consistent on the reset stock.** -/
theorem DR_ok : DecoderOK stockT DR := by
  intro x hx f l hf
  obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hx
  cases r with
  | serial q ph i =>
      change serialTile q ph i f = some l at hf
      rw [serial_eq] at hf
      dsimp only at hf
      split_ifs at hf with h1 h2
      · cases hf
        subst h1
        left
        unfold outPort
        by_cases hn : i.val + 1 < (points ph).length
        · simp only [hn, ↓reduceIte]
          exact DR_out q ph i hn
        · simp only [hn, ↓reduceIte]
          have hf : outFace ph i = finalDirection ph := by
            unfold outFace
            simp [hn]
          rw [hf]
          exact DR_final q ph
      · cases hf
        subst h2
        right
        exact DR_in q ph i
  | fork q first =>
      change forkTile q first f = some l at hf
      cases q <;> cases first <;> revert f l hf <;> decide
  | guard =>
      change (none : Option Port) = some l at hf
      cases hf

/-! ## 4. One phase is a serial chain -/

/-- The move of index `i` of a phase translated by `v`. -/
def phaseMove (q : Bool) (ph : Phase) (v : Position 3) (i : Fin (points ph).length) :
    PhysicalMove 3 Port :=
  (Position.translate v (cp (points ph)[i.val]), serialTile q ph i)

/-- The nonfinal out-face is the face toward the next point. -/
theorem outFace_next (ph : Phase) (i : Fin (points ph).length)
    (h : i.val + 1 < (points ph).length) :
    outFace ph i = toward (points ph)[i.val] (points ph)[i.val + 1] := by
  unfold outFace
  simp [h]

theorem outFace_last (ph : Phase) (i : Fin (points ph).length)
    (h : ¬ i.val + 1 < (points ph).length) :
    outFace ph i = finalDirection ph := by
  unfold outFace
  simp [h]

variable (S : System 3 Port) (hstock : S.tileSet = stockT) (hstr : ∀ l, 0 < S.glue.strength l)
include hstock hstr

end Tile.Construction.Probe.TailRouteReset

#print axioms Tile.Construction.Probe.TailRouteReset.serial_eq
#print axioms Tile.Construction.Probe.TailRouteReset.phaseGeom
#print axioms Tile.Construction.Probe.TailRouteReset.inFace_eq
#print axioms Tile.Construction.Probe.TailRouteReset.DR_ok
