/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.FiniteRun

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.ATAM.System.PlacementRun
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_append (S : System d Label)
    {start middle finish : S.State}
    {left right : List S.Placement}
    (first : S.PlacementRun start left middle)
    (second : S.PlacementRun middle right finish) : Prop :=
    S.PlacementRun start (left ++ right) finish
end
end Tile.ATAM.System.PlacementRun

namespace Tile.ATAM.System.PlacementRun
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_final_unique (S : System d Label)
    {start firstFinish secondFinish : S.State}
    {placements : List S.Placement}
    (first : S.PlacementRun start placements firstFinish)
    (second : S.PlacementRun start placements secondFinish) : Prop :=
    firstFinish = secondFinish
end
end Tile.ATAM.System.PlacementRun

namespace Tile.ATAM.System.PlacementRun
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_support_eq (S : System d Label)
    {start finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun start placements finish) : Prop :=
    finish.1.support = start.1.support ∪ placedSupport placements
end
end Tile.ATAM.System.PlacementRun

namespace Tile.ATAM.System.PlacementRun
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_splitAt (S : System d Label)
    {start finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun start placements finish)
    (n : ℕ) (hn : n ≤ placements.length) : Prop :=
    ∃ middle : S.State,
      S.PlacementRun start (placements.take n) middle ∧
        S.PlacementRun middle (placements.drop n) finish
end
end Tile.ATAM.System.PlacementRun

namespace Tile.ATAM.System.PlacementRun
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_splitAppend (S : System d Label)
    {start finish : S.State} (left right : List S.Placement)
    (run : S.PlacementRun start (left ++ right) finish) : Prop :=
    ∃ middle : S.State,
      S.PlacementRun start left middle ∧
        S.PlacementRun middle right finish
end
end Tile.ATAM.System.PlacementRun

namespace Tile.ATAM.System.PlacementRun
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_toFiniteProduces (S : System d Label)
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish) : Prop :=
    S.FiniteProduces before finish
end
end Tile.ATAM.System.PlacementRun

namespace Tile.ATAM.System.PlacementRun
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_snoc (S : System d Label)
    {before middle finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements middle)
    {placement : S.Placement}
    (enabled : S.CanAttach middle placement.position placement.tile)
    (hfinish : finish =
      S.attachState middle placement.position placement.tile enabled) : Prop :=
    S.PlacementRun before (placements ++ [placement]) finish
end
end Tile.ATAM.System.PlacementRun

namespace Tile.ATAM.System.PlacementRun
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_exists_of_finiteProduces (S : System d Label)
    {before finish : S.State} (run : S.FiniteProduces before finish) : Prop :=
    ∃ placements : List S.Placement,
      S.PlacementRun before placements finish
end
end Tile.ATAM.System.PlacementRun

namespace Tile.ATAM.System.PlacementRun
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_nil_iff (S : System d Label) (before finish : S.State) : Prop :=
    S.PlacementRun before [] finish ↔ finish = before
end
end Tile.ATAM.System.PlacementRun

namespace Tile.ATAM.System.PlacementRun
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_tile_mem (S : System d Label)
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish)
    {placement : S.Placement} (hmem : placement ∈ placements) : Prop :=
    placement.tile ∈ S.tileSet
end
end Tile.ATAM.System.PlacementRun

namespace Tile.ATAM.System.PlacementRun
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_isSubconfiguration (S : System d Label)
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish) : Prop :=
    Configuration.IsSubconfiguration before.1 finish.1
end
end Tile.ATAM.System.PlacementRun

namespace Tile.ATAM.System.PlacementRun
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_final_value_of_mem (S : System d Label)
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish)
    {placement : S.Placement} (hmem : placement ∈ placements) : Prop :=
    finish.1 placement.position = some placement.tile
end
end Tile.ATAM.System.PlacementRun

namespace Tile.ATAM.System.PlacementRun
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_position_ne_of_start_value (S : System d Label)
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish)
    {p : Geometry.Position d} {tile : TileType d (GluePort Label)}
    (hvalue : before.1 p = some tile)
    {placement : S.Placement} (hmem : placement ∈ placements) : Prop :=
    placement.position ≠ p
end
end Tile.ATAM.System.PlacementRun

namespace Tile.ATAM.System.PlacementRun
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_positions_nodup (S : System d Label)
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish) : Prop :=
    (placements.map Placement.position).Nodup
end
end Tile.ATAM.System.PlacementRun

namespace Tile.ATAM.System.PlacementRun
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_start_value_or_exists_placement (S : System d Label)
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish)
    {p : Geometry.Position d} {tile : TileType d (GluePort Label)}
    (hfinal : finish.1 p = some tile) : Prop :=
    before.1 p = some tile ∨
      ∃ placement ∈ placements,
        placement.position = p ∧ placement.tile = tile
end
end Tile.ATAM.System.PlacementRun

namespace Tile.ATAM.System.PlacementRun
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_final_vacant_of_start_vacant (S : System d Label)
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish)
    {position : Geometry.Position d}
    (hstart : Configuration.Vacant before.1 position)
    (hpositions : ∀ placement ∈ placements,
      placement.position ≠ position) : Prop :=
    Configuration.Vacant finish.1 position
end
end Tile.ATAM.System.PlacementRun

namespace Tile.ATAM.System.PlacementRun
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_exists_first_transition (S : System d Label)
    {start finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun start placements finish)
    (P : S.State → Prop) (hstart : ¬P start) (hfinish : P finish) : Prop :=
    ∃ (leading : List S.Placement) (placement : S.Placement)
        (trailing : List S.Placement) (before : S.State)
        (enabled : S.CanAttach before placement.position placement.tile),
      placements = leading ++ placement :: trailing ∧
        S.PlacementRun start leading before ∧
          ¬P before ∧
            P (S.attachState before placement.position placement.tile enabled) ∧
              S.PlacementRun
                (S.attachState before placement.position placement.tile enabled)
                trailing finish
end
end Tile.ATAM.System.PlacementRun

