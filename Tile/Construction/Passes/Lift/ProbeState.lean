/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.ReaderDriver
public import Tile.Construction.Prefix.ProbeState

@[expose] public section


/-! the source analysis constructor interpretation, prepared only as infrastructure for
actual pdelta/step correspondence. Name translation alone supplies no numeric
spelling, inventory membership, or original stock theorem. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.ProbeState

open Tile.Construction.Prefix.State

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
    Prefix Tile.Construction.Prefix.ProbeState.startWords :=
  prefixFromWord Tile.Construction.Prefix.ProbeState.startWords (separatorWord false)
    (by simp [Tile.Construction.Prefix.ProbeState.startWords]) n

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
  state : Tile.Construction.Prefix.ProbeState.State
  name : String
  name_eq : Tile.Construction.Prefix.ProbeState.sourceName state = name

def namedHead : NamedState :=
  ⟨.head, "PROBE6.HEAD", rfl⟩

def namedBad : NamedState :=
  ⟨.bad, "PROBE6.BAD", rfl⟩

def namedStart (p : Prefix Tile.Construction.Prefix.ProbeState.startWords) :
    NamedState :=
  ⟨.start p, "PROBE6.S.b1.seen0.p" ++ bitsCode p.1, rfl⟩

def namedDigits0 (p : Prefix bitWords) : NamedState :=
  ⟨.digits0 p, "PROBE6.P.b1.seen0.p" ++ bitsCode p.1, rfl⟩

def namedDigits1 (borrow : Bool) (p : Prefix bitOrZeroSeparator) :
    NamedState :=
  ⟨.digits1 borrow p,
    "PROBE6.P.b" ++ Tile.Construction.Prefix.ProbeState.boolCode borrow ++
      ".seen1.p" ++ bitsCode p.1,
    rfl⟩

def namedEnding (borrow : Bool) (p : Prefix endWords) : NamedState :=
  ⟨.ending borrow p,
    "PROBE6.E.b" ++ Tile.Construction.Prefix.ProbeState.boolCode borrow ++
      ".seen1.p" ++ bitsCode p.1,
    rfl⟩

def namedDone (borrow : Bool) : NamedState :=
  ⟨.done borrow,
    "PROBE6.DONE.b" ++ Tile.Construction.Prefix.ProbeState.boolCode borrow ++ ".seen1.p",
    rfl⟩

/-- Mathematical constructor translation, retaining exact source names. -/
def sourceImage : Tile.Construction.Prefix.Q6serGen.PState → NamedState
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
def sourceState (s : Tile.Construction.Prefix.Q6serGen.PState) :
    Tile.Construction.Prefix.ProbeState.State :=
  (sourceImage s).state

/-- Exact PROBE6 source spelling assigned by the constructor translation. -/
def sourceNameP (s : Tile.Construction.Prefix.Q6serGen.PState) : String :=
  (sourceImage s).name

theorem sourceState_pInitial :
    sourceState Tile.Construction.Prefix.Q6serGen.pInitial = .head := rfl

theorem sourceState_pS :
    sourceState Tile.Construction.Prefix.Q6serGen.pS =
      .start Tile.Construction.Prefix.ProbeState.emptyStart := rfl

theorem sourceState_pE (borrow : Bool) :
    sourceState (Tile.Construction.Prefix.Q6serGen.pE borrow) =
      .ending borrow Tile.Construction.Prefix.Transition.emptyEnd := by
  cases borrow <;> rfl

theorem sourceState_pDone (borrow : Bool) :
    sourceState (Tile.Construction.Prefix.Q6serGen.pDone borrow) = .done borrow := by
  cases borrow <;> rfl

theorem sourceNameP_pInitial :
    sourceNameP Tile.Construction.Prefix.Q6serGen.pInitial = "PROBE6.HEAD" := rfl

#print axioms sourceState_pInitial
#print axioms sourceState_pS
#print axioms sourceState_pE
#print axioms sourceState_pDone

end Tile.Construction.Passes.Lift.ProbeState
