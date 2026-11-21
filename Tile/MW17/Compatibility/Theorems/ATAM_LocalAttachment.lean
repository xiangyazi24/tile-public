/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.LocalAttachment

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.ATAM
section

def mw17Signature_enabledAt_of_singleSideSufficient {d : ℕ} {PortState : Type*}
    {temperature : ℕ} {law : Model.InteractionLaw PortState}
    {assembly : RawAssembly d PortState} {p : Geometry.Position d}
    {tile : TileType d PortState}
    (hfree : Configuration.Vacant assembly p)
    (hside : SingleSideSufficient temperature law assembly p tile) : Prop :=
    EnabledAt temperature law assembly p tile
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_contribution_translate {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (v p : Geometry.Position d) (tile : TileType d PortState)
    (e : Geometry.Direction d) : Prop :=
    contribution law (Configuration.translate v assembly)
        (Geometry.Position.translate v p) tile e =
      contribution law assembly p tile e
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_contribution_mono {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState}
    (hsub : Configuration.IsSubconfiguration small large)
    (p : Geometry.Position d) (tile : TileType d PortState)
    (e : Geometry.Direction d) : Prop :=
    contribution law small p tile e ≤ contribution law large p tile e
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_attachmentStrength_mono {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState}
    (hsub : Configuration.IsSubconfiguration small large)
    (p : Geometry.Position d) (tile : TileType d PortState) : Prop :=
    attachmentStrength law small p tile ≤
      attachmentStrength law large p tile
end
end Tile.ATAM

namespace Tile.ATAM
section

def EnabledAt.mw17Signature_mono {d : ℕ} {PortState : Type*}
    {temperature : ℕ} {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState}
    {p : Geometry.Position d} {tile : TileType d PortState}
    (henabled : EnabledAt temperature law small p tile)
    (hsub : Configuration.IsSubconfiguration small large)
    (hfree : Configuration.Vacant large p) : Prop :=
    EnabledAt temperature law large p tile
end
end Tile.ATAM

namespace Tile.ATAM
section

def EnabledAt.mw17Signature_of_contribution_le {d : ℕ} {PortState : Type*}
    {temperature : ℕ} {law : Model.InteractionLaw PortState}
    {source target : RawAssembly d PortState}
    {p : Geometry.Position d} {tile : TileType d PortState}
    (henabled : EnabledAt temperature law source p tile)
    (hfree : Configuration.Vacant target p)
    (hcontribution : ∀ direction,
      contribution law source p tile direction ≤
        contribution law target p tile direction) : Prop :=
    EnabledAt temperature law target p tile
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_attachmentStrength_translate {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (v p : Geometry.Position d) (tile : TileType d PortState) : Prop :=
    attachmentStrength law (Configuration.translate v assembly)
        (Geometry.Position.translate v p) tile =
      attachmentStrength law assembly p tile
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_enabledAt_translate_iff {d : ℕ} {PortState : Type*}
    (temperature : ℕ) (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly d PortState) (v p : Geometry.Position d)
    (tile : TileType d PortState) : Prop :=
    EnabledAt temperature law (assembly.translate v)
        (Geometry.Position.translate v p) tile ↔
      EnabledAt temperature law assembly p tile
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_attachmentStrength_pos_iff {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState) : Prop :=
    0 < attachmentStrength law assembly p tile ↔
      ∃ e, SupportingSide law assembly p tile e
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_enabledAt_one_iff {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState) : Prop :=
    EnabledAt 1 law assembly p tile ↔
      Configuration.Vacant assembly p ∧
        ∃ e, SupportingSide law assembly p tile e
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_not_cooperativeEvent_one {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState) : Prop :=
    ¬CooperativeEvent 1 law assembly p tile
end
end Tile.ATAM

