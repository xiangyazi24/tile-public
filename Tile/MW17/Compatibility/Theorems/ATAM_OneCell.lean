/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.OneCell

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.ATAM
section

def mw17Signature_isolatingWindow_self {d : ℕ} (p : Geometry.Position d) : Prop :=
    isolatingWindow p p = true
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_isolatingWindow_eq_true_iff {d : ℕ} (p q : Geometry.Position d) : Prop :=
    isolatingWindow p q = true ↔ q = p
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_isolatingWindow_eq_false_iff {d : ℕ} (p q : Geometry.Position d) : Prop :=
    isolatingWindow p q = false ↔ q ≠ p
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_outwardFace_cell {d : ℕ} (p : Geometry.Position d)
    (e : Geometry.Direction d) : Prop := (outwardFace p e).cell = p
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_outwardFace_neighbor {d : ℕ} (p : Geometry.Position d)
    (e : Geometry.Direction d) : Prop :=
    (outwardFace p e).neighbor = Geometry.Position.translate e.step p
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_inwardFace_cell {d : ℕ} (p : Geometry.Position d)
    (e : Geometry.Direction d) : Prop :=
    (inwardFace p e).cell = Geometry.Position.translate e.step p
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_inwardFace_neighbor {d : ℕ} (p : Geometry.Position d)
    (e : Geometry.Direction d) : Prop := (inwardFace p e).neighbor = p
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_inwardFace_direction {d : ℕ} (p : Geometry.Position d)
    (e : Geometry.Direction d) : Prop :=
    (inwardFace p e).direction = e.opposite
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_outwardFace_injective {d : ℕ} (p : Geometry.Position d) : Prop :=
    Function.Injective (outwardFace p)
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_inwardFace_injective {d : ℕ} (p : Geometry.Position d) : Prop :=
    Function.Injective (inwardFace p)
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_mem_positiveDirections_iff {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState)
    (e : Geometry.Direction d) : Prop :=
    e ∈ positiveDirections law assembly p tile ↔
      0 < contribution law assembly p tile e
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_sum_positiveDirections {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState) : Prop :=
    ∑ e ∈ positiveDirections law assembly p tile,
        contribution law assembly p tile e =
      attachmentStrength law assembly p tile
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_sum_outward_positiveFaces {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState) : Prop :=
    ∑ f ∈ (positiveDirections law assembly p tile).image (outwardFace p),
        faceStrength law (assembly.place p tile) f =
      attachmentStrength law assembly p tile
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_sum_inward_positiveFaces {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState) : Prop :=
    ∑ f ∈ (positiveDirections law assembly p tile).image (inwardFace p),
        faceStrength law (assembly.place p tile) f =
      attachmentStrength law assembly p tile
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_all_false_or_all_true_of_not_nontrivialCut
    {d : ℕ} {PortState : Type*} {assembly : RawAssembly d PortState}
    (hne : assembly.support.Nonempty) (side : Geometry.Window d)
    (htrivial : ¬NontrivialCut assembly side) : Prop :=
    (∀ q, q ∈ assembly.support → side q = false) ∨
      (∀ q, q ∈ assembly.support → side q = true)
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_new_side_true_of_old_all_false {d : ℕ} {PortState : Type*}
    {assembly : RawAssembly d PortState} {p : Geometry.Position d}
    {tile : TileType d PortState} {side : Geometry.Window d}
    (hall : ∀ q, q ∈ assembly.support → side q = false)
    (hcut : NontrivialCut (assembly.place p tile) side) : Prop :=
    side p = true
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_new_side_false_of_old_all_true {d : ℕ} {PortState : Type*}
    {assembly : RawAssembly d PortState} {p : Geometry.Position d}
    {tile : TileType d PortState} {side : Geometry.Window d}
    (hall : ∀ q, q ∈ assembly.support → side q = true)
    (hcut : NontrivialCut (assembly.place p tile) side) : Prop :=
    side p = false
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_outward_cutFace_of_old_all_true {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    {p : Geometry.Position d} {tile : TileType d PortState}
    {side : Geometry.Window d} (hp : side p = false)
    (hall : ∀ q, q ∈ assembly.support → side q = true)
    {e : Geometry.Direction d}
    (he : e ∈ positiveDirections law assembly p tile) : Prop :=
    CutFace law (assembly.place p tile) side (outwardFace p e)
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_inward_cutFace_of_old_all_false {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    {p : Geometry.Position d} {tile : TileType d PortState}
    {side : Geometry.Window d} (hp : side p = true)
    (hall : ∀ q, q ∈ assembly.support → side q = false)
    {e : Geometry.Direction d}
    (he : e ∈ positiveDirections law assembly p tile) : Prop :=
    CutFace law (assembly.place p tile) side (inwardFace p e)
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_eq_inwardFace_of_neighbor_eq {d : ℕ} {f : Geometry.Face d}
    {p : Geometry.Position d} (h : f.neighbor = p) : Prop :=
    f = inwardFace p f.direction.opposite
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_oppositeDirection_injOn_of_neighbor_eq {d : ℕ}
    {edges : Finset (Geometry.Face d)} {p : Geometry.Position d}
    (hneighbor : ∀ f ∈ edges, f.neighbor = p) : Prop :=
    Set.InjOn (fun f : Geometry.Face d => f.direction.opposite) edges
end
end Tile.ATAM

namespace Tile.ATAM
section

def IsAssembly.mw17Signature_place_of_attachmentStrength {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    (hassembly : IsAssembly assembly) (p : Geometry.Position d)
    (tile : TileType d PortState)
    (hpositive : 0 < attachmentStrength law assembly p tile) : Prop :=
    IsAssembly (assembly.place p tile)
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_stable_place_iff_attachmentStrength {d : ℕ} {PortState : Type*}
    {temperature : ℕ} {law : Model.InteractionLaw PortState}
    {assembly : RawAssembly d PortState} {p : Geometry.Position d}
    {tile : TileType d PortState}
    (hstable : Stable temperature law assembly)
    (hne : assembly.support.Nonempty)
    (hfree : Configuration.Vacant assembly p) : Prop :=
    Stable temperature law (assembly.place p tile) ↔
      temperature ≤ attachmentStrength law assembly p tile
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_stable_place_iff_attachmentStrength_of_isAssembly
    {d : ℕ} {PortState : Type*} {temperature : ℕ}
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    {p : Geometry.Position d} {tile : TileType d PortState}
    (hstable : Stable temperature law assembly) (hassembly : IsAssembly assembly)
    (hfree : Configuration.Vacant assembly p) : Prop :=
    Stable temperature law (assembly.place p tile) ↔
      temperature ≤ attachmentStrength law assembly p tile
end
end Tile.ATAM

