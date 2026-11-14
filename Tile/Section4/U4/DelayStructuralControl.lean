/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Mathlib.Tactic

@[expose] public section


/-! Source DELAY control from `design-round3/TRAVEL/dly.py:29-101`.
The phase schedule is the arithmetic image of the 17 output pass numbers;
state constructors carry only phase, first-pass, held-bit and seen-one data.
The valid subtype removes controls absent from the actual 87-state machine.
No generated state ordinal or stock row is part of this primary definition. -/

set_option autoImplicit false

namespace Tile.Section4.U4.DelayStructuralControl

inductive Mode where
  | D | T
  deriving DecidableEq, Repr

/-- Finite enumeration of the two source modes. -/
instance : Fintype Mode :=
  Fintype.ofEquiv Bool
    { toFun := fun
        | false => .D
        | true => .T
      invFun := fun
        | .D => false
        | .T => true
      left_inv := by intro b; cases b <;> rfl
      right_inv := by intro m; cases m <;> rfl }

inductive Parity where
  | even | odd
  deriving DecidableEq, Repr

/-- Finite enumeration of pass parities by their Boolean encoding. -/
instance : Fintype Parity :=
  Fintype.ofEquiv Bool
    { toFun := fun
        | false => .even
        | true => .odd
      invFun := fun
        | .even => false
        | .odd => true
      left_inv := by intro b; cases b <;> rfl
      right_inv := by intro p; cases p <;> rfl }

def Parity.flip : Parity → Parity
  | .even => .odd
  | .odd => .even

/-- `p_m = ceil(32m/17)` for `m = 0,...,16`. -/
def outputPhase (phase : Fin 32) : Bool :=
  (List.range 17).any fun m => phase.val == (32 * m + 16) / 17

inductive StateView where
  | idle (phase : Fin 32)
  | output (phase : Fin 32) (first held seen : Bool)
  deriving DecidableEq, Fintype

def valid : StateView → Bool
  | .idle phase => !outputPhase phase
  | .output phase first _ _ =>
      outputPhase phase && (!first || phase.val == 0)

abbrev DState := {v : StateView // valid v = true}

inductive DKey where
  | idle (phase : Nat)
  | deposit (phase : Nat) (bit first final : Bool)
  | dormant
  deriving DecidableEq, Repr

/-- Encode source parity as the pass-parity bit (`false` is even). -/
def Parity.toBool : Parity → Bool
  | .even => false
  | .odd => true

/-- Decode a pass-parity bit into the source alphabet. -/
def Parity.ofBool (b : Bool) : Parity := if b then .odd else .even

/-- UNIFORM recovers the first DELAY pass parity from the current parity and
final phase. The phase is `(D - 1) % 32`, whose parity is `(D - 1) % 2`. -/
def uniformLaunch (p : Parity) (phase : Nat) : Parity :=
  if phase % 2 = 0 then p else p.flip

/-- The final key already carries the phase needed by UNIFORM. The value on
non-deposit keys is only a total-function convention; they emit no turn gate. -/
def DKey.launchParity (k : DKey) (p : Parity) : Parity :=
  match k with
  | .deposit phase _ _ _ => uniformLaunch p phase
  | _ => p

@[simp] theorem uniformLaunch_zero (p : Parity) : uniformLaunch p 0 = p := by
  simp [uniformLaunch]

/-- Period 32 does not discard the parity information used by UNIFORM. -/
theorem uniformLaunch_mod32 (p : Parity) (phase : Nat) :
    uniformLaunch p (phase % 32) = uniformLaunch p phase := by
  have hm : phase % 32 % 2 = phase % 2 := Nat.mod_mod_of_dvd phase (by decide : 2 ∣ 32)
  simp only [uniformLaunch, hm]

def DKey.live : DKey → Bool
  | .dormant => false
  | _ => true

/-- Source transducer: output phases write the held bit, then hold the read
bit and remember if a one has passed; idle phases copy. -/
def delta (s : DState) (read : Bool) : Bool × DState :=
  match s with
  | ⟨.idle _, _⟩ => (read, s)
  | ⟨.output phase first held seen, h⟩ =>
      (held, ⟨.output phase first read (seen || held), h⟩)

/-- The source suppresses a deposit when the header is invalid or when the
first output pass would end a one-symbol word. Dormant reset spellings retain
full state identity in `ResetToken`, outside this keyed route result. -/
def keyOf (s : DState) : DKey :=
  match s.val with
  | .idle phase => .idle phase.val
  | .output phase first held seen =>
      if !seen && (!held || first) then .dormant
      else .deposit phase.val held first (!seen)

/-- The next pass starts at the next phase, with zero held and seen bits. -/
def startOf (phase : Nat) (first : Bool) : DState := by
  let ph : Fin 32 := ⟨phase % 32, Nat.mod_lt _ (by omega)⟩
  by_cases ho : outputPhase ph = true
  · refine ⟨.output ph (first && ph.val == 0) false false, ?_⟩
    simp [valid, ho]
    cases first <;> by_cases hz : ph = 0 <;> simp [hz]
  · refine ⟨.idle ph, ?_⟩
    simp [valid, ho]

def initial : DState := startOf 0 true

def bitName (b : Bool) : String := if b then "1" else "0"

def stateName (s : DState) : String :=
  match s.val with
  | .idle phase => "DLY.I" ++ toString phase.val
  | .output phase first held seen =>
      "DLY.O" ++ toString phase.val ++ (if first then "F" else "") ++
        "p" ++ bitName held ++ "s" ++ bitName seen

def sourceStateName (p : Parity) (s : DState) : String :=
  (if p == .even then "e" else "o") ++ ":k" ++ stateName s

def keyName : DKey → String
  | .idle phase => "DLYi" ++ toString phase
  | .deposit phase bit first final =>
      "DLYd" ++ toString phase ++ "b" ++ bitName bit ++
        (if first then "F" else "") ++ (if final then "Z" else "")
  | .dormant => "DLYdormant"

def mkIdle (phase : Fin 32) (h : outputPhase phase = false) : DState :=
  ⟨.idle phase, by simp [valid, h]⟩

def mkOutput (phase : Fin 32) (h : outputPhase phase = true)
    (first held seen : Bool) : DState := by
  refine ⟨.output phase (first && phase.val == 0) held seen, ?_⟩
  simp [valid, h]
  cases first <;> by_cases hz : phase = 0 <;> simp [hz]

/-- Source control grammar enumeration for the external FSM regression. -/
def allStates : List DState :=
  (List.finRange 32).flatMap fun phase =>
    if h : outputPhase phase = true then
      (if phase.val = 0 then [false, true] else [false]).flatMap fun first =>
        [false, true].flatMap fun held =>
          [false, true].map fun seen => mkOutput phase h first held seen
    else [mkIdle phase (Bool.eq_false_iff.mpr h)]


end Tile.Section4.U4.DelayStructuralControl
