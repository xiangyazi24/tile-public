/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Assembly.GridConfiguration

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.Configuration
section

def mw17Signature_translate_apply {d : ℕ} {α : Type*} (v : Geometry.Position d)
    (c : Configuration (Geometry.Position d) α) (p : Geometry.Position d) : Prop :=
    c.translate v (Geometry.Position.translate v p) = c p
end
end Tile.Configuration

namespace Tile.Configuration
section

def mw17Signature_onSide_isSubconfiguration {d : ℕ} {α : Type*}
    (c : Configuration (Geometry.Position d) α) (w : Geometry.Window d)
    (side : Bool) : Prop := IsSubconfiguration (c.onSide w side) c
end
end Tile.Configuration

namespace Tile.Configuration
section

def mw17Signature_onSide_compatible {d : ℕ} {α : Type*}
    (c : Configuration (Geometry.Position d) α) (w : Geometry.Window d) : Prop :=
    Compatible (c.onSide w false) (c.onSide w true)
end
end Tile.Configuration

namespace Tile.Configuration
section

def mw17Signature_join_onSides {d : ℕ} {α : Type*}
    (c : Configuration (Geometry.Position d) α) (w : Geometry.Window d) : Prop :=
    join (c.onSide w false) (c.onSide w true) (onSide_compatible c w) = c
end
end Tile.Configuration

namespace Tile.Configuration
section

def mw17Signature_translate_onSide {d : ℕ} {α : Type*}
    (v : Geometry.Position d) (c : Configuration (Geometry.Position d) α)
    (w : Geometry.Window d) (side : Bool) : Prop :=
    (c.onSide w side).translate v =
      (c.translate v).onSide (w.translate v) side
end
end Tile.Configuration

namespace Tile.Configuration
section

def mw17Signature_translate_place {d : ℕ} {α : Type*}
    (v : Geometry.Position d)
    (c : Configuration (Geometry.Position d) α)
    (p : Geometry.Position d) (value : α) : Prop :=
    (c.place p value).translate v =
      (c.translate v).place (Geometry.Position.translate v p) value
end
end Tile.Configuration

