/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Mathlib.Data.String.Basic
import all Init.Data.Repr
import all Init.Prelude
import all Init.Data.String.Defs
import all Init.Data.String.Bootstrap

@[expose] public section


/-!
Source spelling operations shared by the CDPRIME, RET, RACE55, and FUP
structural sources. `lab` takes already rendered Python arguments; in
particular a walker chain's singleton tuple is represented by `ChainFamily`
instead of a generic string conversion. Physical side rotation and frame
rotation belong to the family constructors, not to this String layer.
-/

set_option autoImplicit false

namespace Tile.Construction.Labels.SourceSpell

/-- Source parity, with the letters used in finite glue labels. -/
inductive Parity where
  | e | o
  deriving DecidableEq, Repr

def Parity.text : Parity → String
  | .e => "e"
  | .o => "o"

/-- Singleton tuple arguments actually passed to `walker.chain` by the
return, CDPRIME, and race source constructors. -/
inductive ChainFamily where
  | start | ain | acont | astop | bin | bcont | bstop | c | dcont | dstop
  deriving DecidableEq, Repr

/-- Python's rendering of the source's closed set of singleton tuples.
These quotes and the trailing comma distinguish a tuple from a direct
argument such as `D` in `ret[D,entry]`. -/
def ChainFamily.tupleText : ChainFamily → String
  | .start => "('start',)"
  | .ain => "('Ain',)"
  | .acont => "('Acont',)"
  | .astop => "('Astop',)"
  | .bin => "('Bin',)"
  | .bcont => "('Bcont',)"
  | .bstop => "('Bstop',)"
  | .c => "('C',)"
  | .dcont => "('Dcont',)"
  | .dstop => "('Dstop',)"

/-- `c3_row_repair.lab`: bracketed, comma-separated source arguments. -/
def lab (family : String) (args : List String) : String :=
  family ++ "[" ++ String.intercalate "," args ++ "]"

/-- The restart namespace wrapper around `lab`. -/
def rlab (family : String) (args : List String) : String :=
  lab ("c43-r1-" ++ family) args

/-- A walker chain edge; its first argument is a singleton Python tuple. -/
def chain (family : ChainFamily) (k : Nat) : String :=
  rlab "ret" [family.tupleText, toString k]

/-- `pfx.py` driver transport. A rooted label receives the driver after
`c43-r1-`; an unrooted label receives it at the front. Facewise handling of
blank glues and interface overrides remains with the source constructor. -/
def pfx (driver base : String) : String :=
  if base.startsWith "c43-r1-" then
    "c43-r1-" ++ driver ++ ":" ++ String.ofList (base.toList.drop 7)
  else driver ++ ":" ++ base

/-- Explicit source suffix operation, used for route keys and side tags. -/
def suffix (base tag : String) : String := base ++ tag

/-- The `#key` source suffix, with the key supplied by its source role. -/
def key (base name : String) : String := suffix base ("#" ++ name)

/-- RACE and repaired RET source-side label suffix. -/
def side (base : String) (j : Fin 4) : String :=
  suffix base ("#side" ++ toString j.val)

/-- The FUP route's source-side namespace. The FAN handoff is an explicit
role so it keeps the FAN namespace at the final pass. -/
inductive HandoffFamily where
  | fup | fan
  deriving DecidableEq, Repr

def HandoffFamily.text : HandoffFamily → String
  | .fup => "FUP"
  | .fan => "FAN"

def sideNamespace (family : HandoffFamily) (j : Fin 4)
    (raw : String) : String :=
  "c43-r1-" ++ family.text ++ toString j.val ++ ":" ++ raw

/-- The outer frozen-frame label suffix; frame zero leaves its source label
untagged. Direction rotation is supplied separately by `Tile.Construction.Frames.Frozen.tile`. -/
def frame (base : String) (j : Fin 4) : String :=
  suffix base (if j.val = 0 then "" else "@F" ++ toString j.val)

/-- Direct arguments remain distinct from tuple-valued chain arguments. -/
theorem d_entry : pfx "RET" (rlab "ret" ["D", "entry"]) =
    "c43-r1-RET:ret[D,entry]" := by
  simp [pfx, rlab, lab, String.startsWith_string_iff]

/-- The race source retains an unprefixed restart label before side tagging. -/
theorem race_start_side_zero : side (chain .start 0) 0 =
    "c43-r1-ret[('start',),0]#side0" := (rfl)

/-- The final FUP head lands in the FAN namespace at its chosen side. -/
theorem fan_handoff_side_zero :
    sideNamespace .fan 0 "north[north17[base,lo[e,e:kFAN0.14,3]]]" =
      "c43-r1-FAN0:north[north17[base,lo[e,e:kFAN0.14,3]]]" := (rfl)

#print axioms d_entry
#print axioms race_start_side_zero
#print axioms fan_handoff_side_zero

end Tile.Construction.Labels.SourceSpell
