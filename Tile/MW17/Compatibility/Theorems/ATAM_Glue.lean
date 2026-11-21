/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Glue

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.ATAM.GluePhysics
section

def mw17Signature_bond_none_left {Label : Type*} [DecidableEq Label]
    (G : GluePhysics Label) (b : GluePort Label) : Prop := G.bond none b = 0
end
end Tile.ATAM.GluePhysics

namespace Tile.ATAM.GluePhysics
section

def mw17Signature_bond_none_right {Label : Type*} [DecidableEq Label]
    (G : GluePhysics Label) (a : GluePort Label) : Prop := G.bond a none = 0
end
end Tile.ATAM.GluePhysics

namespace Tile.ATAM.GluePhysics
section

def mw17Signature_bond_same {Label : Type*} [DecidableEq Label]
    (G : GluePhysics Label) (a : Label) : Prop :=
    G.bond (some a) (some a) = G.strength a
end
end Tile.ATAM.GluePhysics

namespace Tile.ATAM.GluePhysics
section

def mw17Signature_bond_mismatch {Label : Type*} [DecidableEq Label]
    (G : GluePhysics Label) {a b : Label} (h : a ≠ b) : Prop :=
    G.bond (some a) (some b) = 0
end
end Tile.ATAM.GluePhysics

namespace Tile.ATAM.GluePhysics
section

def mw17Signature_bond_pos_iff {Label : Type*} [DecidableEq Label]
    (G : GluePhysics Label) (a b : GluePort Label) : Prop :=
    0 < G.bond a b ↔
      ∃ label, a = some label ∧ b = some label ∧ 0 < G.strength label
end
end Tile.ATAM.GluePhysics

namespace Tile.ATAM.GluePhysics
section

def mw17Signature_bond_symmetric {Label : Type*} [DecidableEq Label]
    (G : GluePhysics Label) (a b : GluePort Label) : Prop :=
    G.bond a b = G.bond b a
end
end Tile.ATAM.GluePhysics

