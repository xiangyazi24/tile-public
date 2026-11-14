/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module

@[expose] public section

set_option autoImplicit false

namespace Tile.Section4.U4.ReturnSource

/-- The RET names needed by the first-nine-character census. -/
inductive SourceLabel where
  | prbClimb
  | retWire (body : String)
  | seedLink
  | centre
  deriving DecidableEq

namespace SourceLabel

def spell : SourceLabel → String
  | .prbClimb => "c43-r1-PRB:win-climb[in]"
  | .retWire body => "c43-r1-RET:" ++ ("ret[" ++ (body ++ "]"))
  | .seedLink => "c43-r1-RET:seed-link"
  | .centre => "c43-r1-RET:R5-centre-port[]"

end SourceLabel

inductive NonCentreLabel where
  | prbClimb
  | retWire (body : String)
  | seedLink

namespace NonCentreLabel

def toSource : NonCentreLabel → SourceLabel
  | .prbClimb => .prbClimb
  | .retWire body => .retWire body
  | .seedLink => .seedLink

theorem toSource_ne_centre (a : NonCentreLabel) :
    toSource a ≠ SourceLabel.centre := by
  cases a <;> intro h <;> cases h

end NonCentreLabel

/-- The distinguished index is the only path to the centre constructor. -/
def decodeWith {n : Nat} (ci : Fin n)
    (other : Fin n → NonCentreLabel) (i : Fin n) : SourceLabel :=
  if i = ci then .centre else (other i).toSource

theorem decodeWith_centre {n : Nat} (ci : Fin n)
    (other : Fin n → NonCentreLabel) :
    decodeWith ci other ci = SourceLabel.centre := by
  simp [decodeWith]

theorem decodeWith_eq_centre_iff {n : Nat} (ci : Fin n)
    (other : Fin n → NonCentreLabel) (i : Fin n) :
    decodeWith ci other i = SourceLabel.centre ↔ i = ci := by
  by_cases h : i = ci
  · simp [decodeWith, h]
  · simp only [decodeWith, if_neg h]
    constructor
    · intro he
      exact False.elim ((NonCentreLabel.toSource_ne_centre (other i)) he)
    · intro he
      exact False.elim (h he)

#print axioms decodeWith_eq_centre_iff

end Tile.Section4.U4.ReturnSource
