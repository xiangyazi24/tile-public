/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6serGen.Driver
public import Tile.Section4.Round3.Q6StructuralProbeState

@[expose] public section


/-! the source analysis constructor interpretation, prepared only as infrastructure for
actual pdelta/step correspondence. Name translation alone supplies no numeric
spelling, inventory membership, or original stock theorem. -/
set_option autoImplicit false

namespace Tile.Section4.Round3.ProbeState

open Tile.Section4.Round3.Q6StructuralState

/-- Produce membership in the existing prefix set by its defining witness. -/
def prefixFromWord (words : Finset Word) (w : Word)
    (hw : w ∈ words) (n : Fin 6) : Prefix words :=
  ⟨w.take n.val, by
    unfold prefixes
    apply Finset.mem_biUnion.mpr
    refine ⟨w, hw, ?_⟩
    apply Finset.mem_image.mpr
    exact ⟨n.val, Finset.mem_range.mpr n.isLt, rfl⟩⟩

def startPrefix (n : Fin 6) :
    Prefix Q6StructuralProbeState.startWords :=
  prefixFromWord Q6StructuralProbeState.startWords (separatorWord false)
    (by simp [Q6StructuralProbeState.startWords]) n

def digitPrefix (x : Bool) (n : Fin 6) : Prefix bitWords :=
  prefixFromWord bitWords (bitWord x)
    (by cases x <;> simp [bitWords]) n

def probeDigitPrefix (x : Bool) (n : Fin 6) :
    Prefix bitOrZeroSeparator :=
  prefixFromWord bitOrZeroSeparator (bitWord x)
    (by cases x <;> simp [bitOrZeroSeparator, bitWords]) n

def probeSeparatorPrefix (n : Fin 6) :
    Prefix bitOrZeroSeparator :=
  prefixFromWord bitOrZeroSeparator (separatorWord false)
    (by simp [bitOrZeroSeparator]) n

def endingPrefix (n : Fin 6) : Prefix endWords :=
  prefixFromWord endWords endWord (by simp [endWords]) n

/-- A typed constructor together with its independently spelled phase name. -/
structure NamedState where
  state : Q6StructuralProbeState.State
  name : String
  name_eq : Q6StructuralProbeState.sourceName state = name

def namedHead : NamedState :=
  ⟨.head, "PROBE6.HEAD", rfl⟩

def namedBad : NamedState :=
  ⟨.bad, "PROBE6.BAD", rfl⟩

def namedStart (p : Prefix Q6StructuralProbeState.startWords) :
    NamedState :=
  ⟨.start p, "PROBE6.S.b1.seen0.p" ++ bitsCode p.1, rfl⟩

def namedDigits0 (p : Prefix bitWords) : NamedState :=
  ⟨.digits0 p, "PROBE6.P.b1.seen0.p" ++ bitsCode p.1, rfl⟩

def namedDigits1 (borrow : Bool) (p : Prefix bitOrZeroSeparator) :
    NamedState :=
  ⟨.digits1 borrow p,
    "PROBE6.P.b" ++ Q6StructuralProbeState.boolCode borrow ++
      ".seen1.p" ++ bitsCode p.1,
    rfl⟩

def namedEnding (borrow : Bool) (p : Prefix endWords) : NamedState :=
  ⟨.ending borrow p,
    "PROBE6.E.b" ++ Q6StructuralProbeState.boolCode borrow ++
      ".seen1.p" ++ bitsCode p.1,
    rfl⟩

def namedDone (borrow : Bool) : NamedState :=
  ⟨.done borrow,
    "PROBE6.DONE.b" ++ Q6StructuralProbeState.boolCode borrow ++ ".seen1.p",
    rfl⟩

/-- Mathematical constructor translation, retaining exact source names. -/
def sourceImage : Q6serGen.PState → NamedState
  | .p_BAD => namedBad
  | .p_DONE_b0_seen1_p => namedDone false
  | .p_DONE_b1_seen1_p => namedDone true
  | .p_E_b0_seen1_p => namedEnding false (endingPrefix 0)
  | .p_E_b0_seen1_p0 => namedEnding false (endingPrefix 1)
  | .p_E_b0_seen1_p00 => namedEnding false (endingPrefix 2)
  | .p_E_b0_seen1_p001 => namedEnding false (endingPrefix 3)
  | .p_E_b0_seen1_p0010 => namedEnding false (endingPrefix 4)
  | .p_E_b0_seen1_p00100 => namedEnding false (endingPrefix 5)
  | .p_E_b1_seen1_p => namedEnding true (endingPrefix 0)
  | .p_E_b1_seen1_p0 => namedEnding true (endingPrefix 1)
  | .p_E_b1_seen1_p00 => namedEnding true (endingPrefix 2)
  | .p_E_b1_seen1_p001 => namedEnding true (endingPrefix 3)
  | .p_E_b1_seen1_p0010 => namedEnding true (endingPrefix 4)
  | .p_E_b1_seen1_p00100 => namedEnding true (endingPrefix 5)
  | .p_HEAD => namedHead
  | .p_P_b0_seen1_p => namedDigits1 false (probeDigitPrefix false 0)
  | .p_P_b0_seen1_p0 => namedDigits1 false (probeDigitPrefix false 1)
  | .p_P_b0_seen1_p00 => namedDigits1 false (probeDigitPrefix false 2)
  | .p_P_b0_seen1_p000 => namedDigits1 false (probeDigitPrefix false 3)
  | .p_P_b0_seen1_p0000 => namedDigits1 false (probeDigitPrefix false 4)
  | .p_P_b0_seen1_p00000 => namedDigits1 false (probeDigitPrefix false 5)
  | .p_P_b0_seen1_p00001 => namedDigits1 false (probeDigitPrefix true 5)
  | .p_P_b0_seen1_p0001 => namedDigits1 false (probeSeparatorPrefix 4)
  | .p_P_b0_seen1_p00010 => namedDigits1 false (probeSeparatorPrefix 5)
  | .p_P_b1_seen0_p => namedDigits0 (digitPrefix false 0)
  | .p_P_b1_seen0_p0 => namedDigits0 (digitPrefix false 1)
  | .p_P_b1_seen0_p00 => namedDigits0 (digitPrefix false 2)
  | .p_P_b1_seen0_p000 => namedDigits0 (digitPrefix false 3)
  | .p_P_b1_seen0_p0000 => namedDigits0 (digitPrefix false 4)
  | .p_P_b1_seen0_p00000 => namedDigits0 (digitPrefix false 5)
  | .p_P_b1_seen0_p00001 => namedDigits0 (digitPrefix true 5)
  | .p_P_b1_seen1_p => namedDigits1 true (probeDigitPrefix false 0)
  | .p_P_b1_seen1_p0 => namedDigits1 true (probeDigitPrefix false 1)
  | .p_P_b1_seen1_p00 => namedDigits1 true (probeDigitPrefix false 2)
  | .p_P_b1_seen1_p000 => namedDigits1 true (probeDigitPrefix false 3)
  | .p_P_b1_seen1_p0000 => namedDigits1 true (probeDigitPrefix false 4)
  | .p_P_b1_seen1_p00000 => namedDigits1 true (probeDigitPrefix false 5)
  | .p_P_b1_seen1_p00001 => namedDigits1 true (probeDigitPrefix true 5)
  | .p_P_b1_seen1_p0001 => namedDigits1 true (probeSeparatorPrefix 4)
  | .p_P_b1_seen1_p00010 => namedDigits1 true (probeSeparatorPrefix 5)
  | .p_S_b1_seen0_p => namedStart (startPrefix 0)
  | .p_S_b1_seen0_p0 => namedStart (startPrefix 1)
  | .p_S_b1_seen0_p00 => namedStart (startPrefix 2)
  | .p_S_b1_seen0_p000 => namedStart (startPrefix 3)
  | .p_S_b1_seen0_p0001 => namedStart (startPrefix 4)
  | .p_S_b1_seen0_p00010 => namedStart (startPrefix 5)

/-- The state used to index the existing typed source station. -/
def sourceState (s : Q6serGen.PState) : Q6StructuralProbeState.State :=
  (sourceImage s).state

/-- Exact PROBE6 source spelling assigned by the constructor translation. -/
def sourceNameP (s : Q6serGen.PState) : String :=
  (sourceImage s).name

/-- Uniform name correctness, obtained from the constructed phase witness. -/
theorem sourceState_sourceName (s : Q6serGen.PState) :
    Q6StructuralProbeState.sourceName (sourceState s) = sourceNameP s :=
  (sourceImage s).name_eq

theorem sourceState_pInitial :
    sourceState Q6serGen.pInitial = .head := rfl

theorem sourceState_pS :
    sourceState Q6serGen.pS =
      .start Q6StructuralProbeState.emptyStart := rfl

theorem sourceState_pE (borrow : Bool) :
    sourceState (Q6serGen.pE borrow) =
      .ending borrow Q6StructuralTransition.emptyEnd := by
  cases borrow <;> rfl

theorem sourceState_pDone (borrow : Bool) :
    sourceState (Q6serGen.pDone borrow) = .done borrow := by
  cases borrow <;> rfl

/-- pP denotes phase-entry states only; its impossible pair remains BAD. -/
theorem sourceState_pP (borrow seen : Bool) :
    sourceState (Q6serGen.pP borrow seen) =
      (if seen then .digits1 borrow Q6StructuralTransition.emptyProbe
       else if borrow then .digits0 Q6StructuralTransition.emptyBit
       else .bad) := by
  cases borrow <;> cases seen <;> rfl

theorem sourceNameP_pInitial :
    sourceNameP Q6serGen.pInitial = "PROBE6.HEAD" := rfl

theorem sourceNameP_pDone (borrow : Bool) :
    sourceNameP (Q6serGen.pDone borrow) =
      "PROBE6.DONE.b" ++ Q6StructuralProbeState.boolCode borrow ++ ".seen1.p" := by
  cases borrow <;> rfl

theorem terminal_pDone (borrow : Bool) :
    Q6StructuralProbeState.terminal
      (sourceState (Q6serGen.pDone borrow)) = borrow := by
  rw [sourceState_pDone]
  rfl

#print axioms sourceState_sourceName
#print axioms sourceState_pInitial
#print axioms sourceState_pS
#print axioms sourceState_pE
#print axioms sourceState_pDone
#print axioms sourceState_pP
#print axioms terminal_pDone

end Tile.Section4.Round3.ProbeState
