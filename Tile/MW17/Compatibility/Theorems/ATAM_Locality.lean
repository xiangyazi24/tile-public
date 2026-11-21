/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Locality

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.ATAM
section

def mw17Signature_mem_attachmentRegion_self {d : ℕ} (p : Geometry.Position d) : Prop :=
    p ∈ attachmentRegion p
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_mem_attachmentRegion_neighbor {d : ℕ}
    (p : Geometry.Position d) (direction : Geometry.Direction d) : Prop :=
    Geometry.Position.translate direction.step p ∈ attachmentRegion p
end
end Tile.ATAM

namespace Tile.ATAM
section

def SameAttachmentView.mw17Signature_center {d : ℕ} {PortState : Type*}
    {small large : RawAssembly d PortState} {p : Geometry.Position d}
    (h : SameAttachmentView small large p) : Prop := small p = large p
end
end Tile.ATAM

namespace Tile.ATAM
section

def SameAttachmentView.mw17Signature_neighbor {d : ℕ} {PortState : Type*}
    {small large : RawAssembly d PortState} {p : Geometry.Position d}
    (h : SameAttachmentView small large p)
    (direction : Geometry.Direction d) : Prop :=
    small (Geometry.Position.translate direction.step p) =
      large (Geometry.Position.translate direction.step p)
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_contribution_eq_of_sameAttachmentView
    {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState} {p : Geometry.Position d}
    (h : SameAttachmentView small large p)
    (tile : TileType d PortState) (direction : Geometry.Direction d) : Prop :=
    contribution law small p tile direction =
      contribution law large p tile direction
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_attachmentStrength_eq_of_sameAttachmentView
    {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState} {p : Geometry.Position d}
    (h : SameAttachmentView small large p)
    (tile : TileType d PortState) : Prop :=
    attachmentStrength law small p tile =
      attachmentStrength law large p tile
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_enabledAt_iff_of_sameAttachmentView
    {d : ℕ} {PortState : Type*}
    {temperature : ℕ} {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState} {p : Geometry.Position d}
    (h : SameAttachmentView small large p)
    (tile : TileType d PortState) : Prop :=
    EnabledAt temperature law small p tile ↔
      EnabledAt temperature law large p tile
end
end Tile.ATAM

namespace Tile.ATAM.System.OmegaSequence
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_eventually_sameAttachmentView (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial)
    (p : Geometry.Position d) : Prop :=
    ∃ N, ∀ n, N ≤ n →
      SameAttachmentView (run.state n).1 (run.limitRaw S) p
end
end Tile.ATAM.System.OmegaSequence

namespace Tile.ATAM.System.OmegaSequence
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_canAttach_eventually_of_limit (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial)
    {p : Geometry.Position d}
    {tile : TileType d (GluePort Label)}
    (hattach : S.CanAttach (run.limitState S) p tile) : Prop :=
    ∃ N, ∀ n, N ≤ n → S.CanAttach (run.state n) p tile
end
end Tile.ATAM.System.OmegaSequence

