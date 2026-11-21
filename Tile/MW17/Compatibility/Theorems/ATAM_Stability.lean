/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Stability

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.ATAM
section

def Stable.mw17Signature_mono_temperature {d : ℕ} {PortState : Type*}
    {low high : ℕ} (hle : low ≤ high) {law : Model.InteractionLaw PortState}
    {assembly : RawAssembly d PortState} (hstable : Stable high law assembly) : Prop :=
    Stable low law assembly
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_stable_zero {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState) : Prop :=
    Stable 0 law assembly
end
end Tile.ATAM

namespace Tile.ATAM
section

def CutFace.mw17Signature_not_mate {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    {side : Geometry.Window d} {f : Geometry.Face d}
    (h : CutFace law assembly side f) : Prop :=
    ¬CutFace law assembly side f.mate
end
end Tile.ATAM

namespace Tile.ATAM
section

def CutHasWeightAtLeast.mw17Signature_place {d : ℕ} {PortState : Type*}
    {temperature : ℕ} {law : Model.InteractionLaw PortState}
    {assembly : RawAssembly d PortState} {side : Geometry.Window d}
    {p : Geometry.Position d} {tile : TileType d PortState}
    (hfree : Configuration.Vacant assembly p)
    (hcut : CutHasWeightAtLeast temperature law assembly side) : Prop :=
    CutHasWeightAtLeast temperature law (assembly.place p tile) side
end
end Tile.ATAM

namespace Tile.ATAM
section

def CutHasWeightAtLeast.mw17Signature_mono {d : ℕ} {PortState : Type*}
    {temperature : ℕ} {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState} {side : Geometry.Window d}
    (hsub : Configuration.IsSubconfiguration small large)
    (hcut : CutHasWeightAtLeast temperature law small side) : Prop :=
    CutHasWeightAtLeast temperature law large side
end
end Tile.ATAM

