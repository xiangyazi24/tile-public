/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.Direction

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.Geometry.AxisSign
section

def mw17Signature_opposite_opposite (s : AxisSign) : Prop := s.opposite.opposite = s
end
end Tile.Geometry.AxisSign

namespace Tile.Geometry.AxisSign
section

def mw17Signature_coefficient_opposite (s : AxisSign) : Prop :=
    s.opposite.coefficient = -s.coefficient
end
end Tile.Geometry.AxisSign

namespace Tile.Geometry.AxisSign
section

def mw17Signature_coefficient_ne_zero (s : AxisSign) : Prop := s.coefficient ≠ 0
end
end Tile.Geometry.AxisSign

namespace Tile.Geometry.AxisSign
section

def mw17Signature_coefficient_injective : Prop := Function.Injective coefficient
end
end Tile.Geometry.AxisSign

namespace Tile.Geometry.Direction
section

def mw17Signature_opposite_axis {d : ℕ} (e : Direction d) : Prop := e.opposite.axis = e.axis
end
end Tile.Geometry.Direction

namespace Tile.Geometry.Direction
section

def mw17Signature_opposite_sign {d : ℕ} (e : Direction d) : Prop :=
    e.opposite.sign = e.sign.opposite
end
end Tile.Geometry.Direction

namespace Tile.Geometry.Direction
section

def mw17Signature_opposite_opposite {d : ℕ} (e : Direction d) : Prop := e.opposite.opposite = e
end
end Tile.Geometry.Direction

namespace Tile.Geometry.Direction
section

def mw17Signature_opposite_ne_self {d : ℕ} (e : Direction d) : Prop := e.opposite ≠ e
end
end Tile.Geometry.Direction

namespace Tile.Geometry.Direction
section

def mw17Signature_opposite_injective {d : ℕ} : Prop := Function.Injective (@opposite d)
end
end Tile.Geometry.Direction

namespace Tile.Geometry.Direction
section

def mw17Signature_step_axis {d : ℕ} (e : Direction d) : Prop :=
    e.step e.axis = e.sign.coefficient
end
end Tile.Geometry.Direction

namespace Tile.Geometry.Direction
section

def mw17Signature_step_opposite {d : ℕ} (e : Direction d) : Prop := e.opposite.step = -e.step
end
end Tile.Geometry.Direction

namespace Tile.Geometry.Direction
section

def mw17Signature_step_ne_zero {d : ℕ} (e : Direction d) : Prop := e.step ≠ 0
end
end Tile.Geometry.Direction

namespace Tile.Geometry.Direction
section

def mw17Signature_step_injective {d : ℕ} : Prop := Function.Injective (@step d)
end
end Tile.Geometry.Direction

