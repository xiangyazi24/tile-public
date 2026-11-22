/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.G4Spell
public import Tile.Construction.Passes.Fup.Restrict
public import Tile.Construction.Frames.Frozen
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Init.Prelude
import all Init.Data.Repr
import all Init.Data.String.Defs
import all Init.Data.String.Bootstrap

@[expose] public section


/-! The side-specific FUP source spelling, followed by the source's outer
rotation by `(-side) mod 4`.  The two FAN handoff labels keep their FAN namespace.

The name of code `i` is the construction's spelling of the label the codec decodes
(`Tile.Construction.Passes.Fup.G4Spell.tailG i = tailT (dec i)`); FAN's two launch codes are `enc
(.fan p)` = `7884`/`7885` (`Tile.Construction.Passes.Fup.G4Spell.labelNameG_eq`). -/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.String

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Fup.G4Spell (tailG tailG_inj)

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
  if i.val = 7884 then fanEven side
  else if i.val = 7885 then fanOdd side
  else fupPrefix side ++ tailG i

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
  by_cases hie : i.val = 7884
  · by_cases hje : j.val = 7884
    · exact Fin.ext (hie.trans hje.symm)
    · by_cases hjo : j.val = 7885
      · have hf : fanEven side = fanOdd side := by
          simpa [labelName, hie, hje, hjo] using h
        exact False.elim ((fanEven_ne_fanOdd side) hf)
      · have hf : fanEven side = fupPrefix side ++ tailG j := by
          simpa [labelName, hie, hje, hjo] using h
        exact False.elim (fup_ne_fanEven side (tailG j) hf.symm)
  · by_cases hio : i.val = 7885
    · by_cases hje : j.val = 7884
      · have hf : fanOdd side = fanEven side := by
          simpa [labelName, hie, hio, hje] using h
        exact False.elim ((fanEven_ne_fanOdd side) hf.symm)
      · by_cases hjo : j.val = 7885
        · exact Fin.ext (hio.trans hjo.symm)
        · have hf : fanOdd side = fupPrefix side ++ tailG j := by
            simpa [labelName, hie, hio, hje, hjo] using h
          exact False.elim (fup_ne_fanOdd side (tailG j) hf.symm)
    · by_cases hje : j.val = 7884
      · have hf : fupPrefix side ++ tailG i = fanEven side := by
          simpa [labelName, hie, hio, hje] using h
        exact False.elim (fup_ne_fanEven side (tailG i) hf)
      · by_cases hjo : j.val = 7885
        · have hf : fupPrefix side ++ tailG i = fanOdd side := by
            simpa [labelName, hie, hio, hje, hjo] using h
          exact False.elim (fup_ne_fanOdd side (tailG i) hf)
        · have hf : tailG i = tailG j :=
            (String.append_right_inj (fupPrefix side)).mp
              (by simpa [labelName, hie, hio, hje, hjo] using h)
          exact tailG_inj i j hie hio hje hjo hf

/-- The source builds each side before rotating it into its U4 placement. -/
def sourceFamily (side : Fin 4) : Tile.Construction.Family.Family String :=
  Tile.Construction.Passes.Fup.Restrict.fupFamily.map (GlueLift.liftTile (labelName side))

def outerFrame (side : Fin 4) : Fin 4 :=
  ⟨(4 - side.val) % 4, Nat.mod_lt _ (by decide)⟩

def family (side : Fin 4) : Tile.Construction.Family.Family String :=
  Tile.Construction.Frames.Frozen.family (outerFrame side) (sourceFamily side)

#print axioms labelName_injective
end Tile.Construction.Passes.Fup.String
