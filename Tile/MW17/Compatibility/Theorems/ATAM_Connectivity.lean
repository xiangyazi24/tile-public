/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Connectivity

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.ATAM
section

def mw17Signature_bindingGraph_adj {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p q : Geometry.Position d) : Prop :=
    (bindingGraph law assembly).Adj p q ↔ Bonded law assembly p q
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_restrictedBonded_mono {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState}
    (hsub : Configuration.IsSubconfiguration small large) : Prop :=
    Geometry.RestrictedEdge (Bonded law small) small.support ≤
      Geometry.RestrictedEdge (Bonded law large) large.support
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_cutHasWeightAtLeast_one_of_positiveBond_crossing
    {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    {side : Geometry.Window d} {f : Geometry.Face d}
    (hpositive : PositiveBond law assembly f)
    (hcross : side f.cell ≠ side f.neighbor) : Prop :=
    CutHasWeightAtLeast 1 law assembly side
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_bindingConnected_of_stable_one {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    (hstable : Stable 1 law assembly) : Prop :=
    BindingConnected law assembly
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_stable_one_of_bindingConnected {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    (hconnected : BindingConnected law assembly) : Prop :=
    Stable 1 law assembly
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_stable_one_iff_bindingConnected {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState) : Prop :=
    Stable 1 law assembly ↔ BindingConnected law assembly
end
end Tile.ATAM

