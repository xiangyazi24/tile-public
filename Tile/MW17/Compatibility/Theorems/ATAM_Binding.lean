/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Binding

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.ATAM
section

def mw17Signature_faceStrength_mate {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (f : Geometry.Face d) : Prop :=
    faceStrength law assembly f.mate = faceStrength law assembly f
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_positiveBond_mate_iff {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (f : Geometry.Face d) : Prop :=
    PositiveBond law assembly f.mate ↔ PositiveBond law assembly f
end
end Tile.ATAM

namespace Tile.ATAM
section

def Bonded.mw17Signature_symm {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    {p q : Geometry.Position d} (h : Bonded law assembly p q) : Prop :=
    Bonded law assembly q p
end
end Tile.ATAM

namespace Tile.ATAM
section

def Bonded.mw17Signature_adjacent {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    {p q : Geometry.Position d} (h : Bonded law assembly p q) : Prop :=
    Geometry.Adjacent p q
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_faceStrength_translate {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (v : Geometry.Position d) (f : Geometry.Face d) : Prop :=
    faceStrength law (Configuration.translate v assembly) (f.translate v) =
      faceStrength law assembly f
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_faceStrength_place_at {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState)
    (e : Geometry.Direction d) : Prop :=
    faceStrength law (assembly.place p tile) (Geometry.Face.based p e) =
      contribution law assembly p tile e
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_faceStrength_place_mate_at {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState)
    (e : Geometry.Direction d) : Prop :=
    faceStrength law (assembly.place p tile) (Geometry.Face.based p e).mate =
      contribution law assembly p tile e
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_faceStrength_place_of_away {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState)
    (f : Geometry.Face d) (hcell : f.cell ≠ p) (hneighbor : f.neighbor ≠ p) : Prop :=
    faceStrength law (assembly.place p tile) f =
      faceStrength law assembly f
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_exists_neighbor_of_contribution_pos {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    {p : Geometry.Position d} {tile : TileType d PortState}
    {e : Geometry.Direction d}
    (h : 0 < contribution law assembly p tile e) : Prop :=
    ∃ neighbor,
      assembly (Geometry.Position.translate e.step p) = some neighbor
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_exists_cell_tile_of_positiveBond {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    {f : Geometry.Face d} (h : PositiveBond law assembly f) : Prop :=
    ∃ tile, assembly f.cell = some tile
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_exists_neighbor_tile_of_positiveBond {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    {f : Geometry.Face d} (h : PositiveBond law assembly f) : Prop :=
    ∃ tile, assembly f.neighbor = some tile
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_exists_label_of_positiveBond {d : ℕ} {Label : Type*}
    [DecidableEq Label] (glue : GluePhysics Label)
    (assembly : RawAssembly d (GluePort Label)) (f : Geometry.Face d)
    (hpositive : PositiveBond glue.interactionLaw assembly f) : Prop :=
    ∃ tile neighbor label,
      assembly f.cell = some tile ∧
        assembly f.neighbor = some neighbor ∧
          tile f.direction = some label ∧
            neighbor f.direction.opposite = some label ∧
              0 < glue.strength label
end
end Tile.ATAM

namespace Tile.ATAM
section

def PositiveBond.mw17Signature_mono {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState} {f : Geometry.Face d}
    (hsub : Configuration.IsSubconfiguration small large)
    (hpositive : PositiveBond law small f) : Prop :=
    PositiveBond law large f
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_faceStrength_eq_of_subconfiguration_of_positiveBond
    {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState} {f : Geometry.Face d}
    (hsub : Configuration.IsSubconfiguration small large)
    (hpositive : PositiveBond law small f) : Prop :=
    faceStrength law large f = faceStrength law small f
end
end Tile.ATAM

namespace Tile.ATAM
section

def Bonded.mw17Signature_mono {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState} {p q : Geometry.Position d}
    (hsub : Configuration.IsSubconfiguration small large)
    (hbonded : Bonded law small p q) : Prop :=
    Bonded law large p q
end
end Tile.ATAM

namespace Tile.ATAM
section

def Bonded.mw17Signature_of_place_of_away {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {assembly : RawAssembly d PortState} {p x y : Geometry.Position d}
    {tile : TileType d PortState}
    (hbonded : Bonded law (assembly.place p tile) x y)
    (hx : x ≠ p) (hy : y ≠ p) : Prop :=
    Bonded law assembly x y
end
end Tile.ATAM

namespace Tile.ATAM
section

def Bonded.mw17Signature_place_old_or_incident {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {assembly : RawAssembly d PortState} {p x y : Geometry.Position d}
    {tile : TileType d PortState}
    (hbonded : Bonded law (assembly.place p tile) x y) : Prop :=
    Bonded law assembly x y ∨ x = p ∨ y = p
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_positiveBond_endpoints_ne_of_vacant {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    {f : Geometry.Face d} {p : Geometry.Position d}
    (hpositive : PositiveBond law assembly f)
    (hfree : Configuration.Vacant assembly p) : Prop :=
    f.cell ≠ p ∧ f.neighbor ≠ p
end
end Tile.ATAM

namespace Tile.ATAM
section

def mw17Signature_faceStrength_place_of_positiveBond {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState)
    (f : Geometry.Face d) (hpositive : PositiveBond law assembly f)
    (hfree : Configuration.Vacant assembly p) : Prop :=
    faceStrength law (assembly.place p tile) f = faceStrength law assembly f
end
end Tile.ATAM

