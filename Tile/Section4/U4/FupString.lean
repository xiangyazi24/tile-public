/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FupSpellingData
public import Tile.Section4.U4.FupRestrict
public import Tile.Section4.U4.FrozenFrames
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Tile.Section4.U4.FupSpellingData
import all Init.Prelude
import all Init.Data.Repr
import all Init.Data.String.Defs
import all Init.Data.String.Bootstrap

@[expose] public section


/-! The side-specific FUP source spelling, followed by the source's outer
rotation by `(-side) mod 4`.  The two FAN handoff labels keep their FAN namespace. -/

set_option autoImplicit false

namespace Tile.Section4.U4.FupString

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.FupSpellingData

def sideText (side : Fin 4) : String := toString side.val

def fupPrefix (side : Fin 4) : String := "c43-r1-FUP" ++ sideText side ++ ":"

def fanPrefix (side : Fin 4) : String := "c43-r1-FAN" ++ sideText side ++ ":"

def fanEven (side : Fin 4) : String :=
  fanPrefix side ++ "north[north17[base,lo[e,e:kFAN" ++ sideText side ++ ".14,3]]]"

def fanOdd (side : Fin 4) : String :=
  fanPrefix side ++ "north[north17[base,lo[o,o:kFAN" ++ sideText side ++ ".14,3]]]"

/-- All ordinary source labels take the FUP namespace.  Exactly the two
FAN launch faces retain their FAN namespace, as in `fup_iface`. -/
def labelName (side : Fin 4) (i : Fin 7888) : String :=
  if i.val = 4574 then fanEven side
  else if i.val = 4611 then fanOdd side
  else fupPrefix side ++ tailName i

private theorem fup_fan_ne (x y : String) :
    "c43-r1-FUP" ++ x ≠ "c43-r1-FAN" ++ y := by
  intro h
  have hchar := congrArg (fun s : String => s.toList[8]?) h
  simp [String.toList_append] at hchar

private theorem fup_ne_fanEven (side : Fin 4) (x : String) :
    fupPrefix side ++ x ≠ fanEven side := by
  intro h
  exact fup_fan_ne (sideText side ++ ":" ++ x)
    (sideText side ++ ":north[north17[base,lo[e,e:kFAN" ++ sideText side ++ ".14,3]]]")
    (by simpa [fanEven, fanPrefix, fupPrefix, String.append_assoc] using h)

private theorem fup_ne_fanOdd (side : Fin 4) (x : String) :
    fupPrefix side ++ x ≠ fanOdd side := by
  intro h
  exact fup_fan_ne (sideText side ++ ":" ++ x)
    (sideText side ++ ":north[north17[base,lo[o,o:kFAN" ++ sideText side ++ ".14,3]]]")
    (by simpa [fanOdd, fanPrefix, fupPrefix, String.append_assoc] using h)

private theorem fanEven_ne_fanOdd (side : Fin 4) : fanEven side ≠ fanOdd side := by
  fin_cases side <;> decide

theorem labelName_injective (side : Fin 4) : Function.Injective (labelName side) := by
  intro i j h
  by_cases hie : i.val = 4574
  · by_cases hje : j.val = 4574
    · exact Fin.ext (hie.trans hje.symm)
    · by_cases hjo : j.val = 4611
      · have hf : fanEven side = fanOdd side := by
          simpa [labelName, hie, hje, hjo] using h
        exact False.elim ((fanEven_ne_fanOdd side) hf)
      · have hf : fanEven side = fupPrefix side ++ tailName j := by
          simpa [labelName, hie, hje, hjo] using h
        exact False.elim (fup_ne_fanEven side (tailName j) hf.symm)
  · by_cases hio : i.val = 4611
    · by_cases hje : j.val = 4574
      · have hf : fanOdd side = fanEven side := by
          simpa [labelName, hie, hio, hje] using h
        exact False.elim ((fanEven_ne_fanOdd side) hf.symm)
      · by_cases hjo : j.val = 4611
        · exact Fin.ext (hio.trans hjo.symm)
        · have hf : fanOdd side = fupPrefix side ++ tailName j := by
            simpa [labelName, hie, hio, hje, hjo] using h
          exact False.elim (fup_ne_fanOdd side (tailName j) hf.symm)
    · by_cases hje : j.val = 4574
      · have hf : fupPrefix side ++ tailName i = fanEven side := by
          simpa [labelName, hie, hio, hje] using h
        exact False.elim (fup_ne_fanEven side (tailName i) hf)
      · by_cases hjo : j.val = 4611
        · have hf : fupPrefix side ++ tailName i = fanOdd side := by
            simpa [labelName, hie, hio, hje, hjo] using h
          exact False.elim (fup_ne_fanOdd side (tailName i) hf)
        · have hf : tailName i = tailName j :=
            (String.append_right_inj (fupPrefix side)).mp
              (by simpa [labelName, hie, hio, hje, hjo] using h)
          exact tailName_injective hf

/-- The source builds each side before rotating it into its U4 placement. -/
def sourceFamily (side : Fin 4) : Family String :=
  FupRestrict.fupFamily.map (GlueLift.liftTile (labelName side))

def outerFrame (side : Fin 4) : Fin 4 :=
  ⟨(4 - side.val) % 4, Nat.mod_lt _ (by decide)⟩

def family (side : Fin 4) : Family String :=
  FrozenFrames.family (outerFrame side) (sourceFamily side)

#print axioms labelName_injective
end Tile.Section4.U4.FupString
