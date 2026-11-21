/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Assembly.Configuration

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.Configuration
section

def mw17Signature_empty_apply {ι α : Type*} (p : ι) : Prop :=
    (empty : Configuration ι α) p = none
end
end Tile.Configuration

namespace Tile.Configuration
section

def mw17Signature_mem_support {ι α : Type*} (c : Configuration ι α) (p : ι) : Prop :=
    p ∈ c.support ↔ c p ≠ none
end
end Tile.Configuration

namespace Tile.Configuration
section

def mw17Signature_value_unique {ι α : Type*} {c : Configuration ι α} {p : ι} {x y : α}
    (hx : c p = some x) (hy : c p = some y) : Prop := x = y
end
end Tile.Configuration

namespace Tile.Configuration
section

def mw17Signature_isSubconfiguration_refl {ι α : Type*} (c : Configuration ι α) : Prop :=
    IsSubconfiguration c c
end
end Tile.Configuration

namespace Tile.Configuration
section

def IsSubconfiguration.mw17Signature_trans {ι α : Type*}
    {a b c : Configuration ι α}
    (hab : IsSubconfiguration a b) (hbc : IsSubconfiguration b c) : Prop :=
    IsSubconfiguration a c
end
end Tile.Configuration

namespace Tile.Configuration
section

def IsSubconfiguration.mw17Signature_antisymm {ι α : Type*}
    {a b : Configuration ι α}
    (hab : IsSubconfiguration a b) (hba : IsSubconfiguration b a) : Prop :=
    a = b
end
end Tile.Configuration

namespace Tile.Configuration
section

def IsSubconfiguration.mw17Signature_support_mono {ι α : Type*}
    {a b : Configuration ι α} (h : IsSubconfiguration a b) : Prop :=
    a.support ⊆ b.support
end
end Tile.Configuration

namespace Tile.Configuration
section

def mw17Signature_compatible_refl {ι α : Type*} (c : Configuration ι α) : Prop :=
    Compatible c c
end
end Tile.Configuration

namespace Tile.Configuration
section

def Compatible.mw17Signature_symm {ι α : Type*} {a b : Configuration ι α}
    (h : Compatible a b) : Prop := Compatible b a
end
end Tile.Configuration

namespace Tile.Configuration
section

def mw17Signature_join_left {ι α : Type*} {a b : Configuration ι α}
    (h : Compatible a b) : Prop := IsSubconfiguration a (join a b h)
end
end Tile.Configuration

namespace Tile.Configuration
section

def mw17Signature_join_right {ι α : Type*} {a b : Configuration ι α}
    (h : Compatible a b) : Prop := IsSubconfiguration b (join a b h)
end
end Tile.Configuration

namespace Tile.Configuration
section

def mw17Signature_baseOverlay_of_base_some {ι α : Type*}
    (base approx later : Configuration ι α) {p : ι} {value : α}
    (hbase : base p = some value) : Prop :=
    baseOverlay base approx later p = approx p
end
end Tile.Configuration

namespace Tile.Configuration
section

def mw17Signature_baseOverlay_of_base_none {ι α : Type*}
    (base approx later : Configuration ι α) {p : ι}
    (hbase : base p = none) : Prop :=
    baseOverlay base approx later p = later p
end
end Tile.Configuration

namespace Tile.Configuration
section

def mw17Signature_isSubconfiguration_baseOverlay {ι α : Type*}
    {base approx later : Configuration ι α}
    (happrox : IsSubconfiguration approx base) : Prop :=
    IsSubconfiguration approx (baseOverlay base approx later)
end
end Tile.Configuration

namespace Tile.Configuration
section

def mw17Signature_baseOverlay_isSubconfiguration {ι α : Type*}
    {base approx later : Configuration ι α}
    (happrox : IsSubconfiguration approx base)
    (hlater : IsSubconfiguration base later) : Prop :=
    IsSubconfiguration (baseOverlay base approx later) later
end
end Tile.Configuration

namespace Tile.Configuration
section

def mw17Signature_baseOverlay_self_right {ι α : Type*}
    {base approx : Configuration ι α}
    (happrox : IsSubconfiguration approx base) : Prop :=
    baseOverlay base approx base = approx
end
end Tile.Configuration

namespace Tile.Configuration
section

def mw17Signature_baseOverlay_place_approx {ι α : Type*} [DecidableEq ι]
    (base approx later : Configuration ι α) {p : ι} (value : α)
    (hbase : base p ≠ none) : Prop :=
    baseOverlay base (approx.place p value) later =
      (baseOverlay base approx later).place p value
end
end Tile.Configuration

namespace Tile.Configuration
section

def mw17Signature_baseOverlay_place_later {ι α : Type*} [DecidableEq ι]
    (base approx later : Configuration ι α) {p : ι} (value : α)
    (hbase : base p = none) : Prop :=
    baseOverlay base approx (later.place p value) =
      (baseOverlay base approx later).place p value
end
end Tile.Configuration

namespace Tile.Configuration
section

def mw17Signature_join_least {ι α : Type*} {a b c : Configuration ι α}
    (h : Compatible a b) (ha : IsSubconfiguration a c)
    (hb : IsSubconfiguration b c) : Prop :=
    IsSubconfiguration (join a b h) c
end
end Tile.Configuration

namespace Tile.Configuration
section

def mw17Signature_compatible_iff_exists_commonExtension {ι α : Type*}
    (a b : Configuration ι α) : Prop :=
    Compatible a b ↔
      ∃ c, IsSubconfiguration a c ∧ IsSubconfiguration b c
end
end Tile.Configuration

namespace Tile.Configuration
section

def mw17Signature_not_compatible_of_overlap_ne {ι α : Type*}
    {a b : Configuration ι α} {p : ι} {x y : α}
    (hx : a p = some x) (hy : b p = some y) (hne : x ≠ y) : Prop :=
    ¬Compatible a b
end
end Tile.Configuration

namespace Tile.Configuration
section

def mw17Signature_place_same {ι α : Type*} [DecidableEq ι]
    (c : Configuration ι α) (p : ι) (x : α) : Prop :=
    c.place p x p = some x
end
end Tile.Configuration

namespace Tile.Configuration
section

def mw17Signature_place_of_ne {ι α : Type*} [DecidableEq ι]
    (c : Configuration ι α) {p q : ι} (x : α) (h : q ≠ p) : Prop :=
    c.place p x q = c q
end
end Tile.Configuration

namespace Tile.Configuration
section

def mw17Signature_place_comm_of_ne {ι α : Type*} [DecidableEq ι]
    (c : Configuration ι α) {p q : ι} (x y : α) (hpq : p ≠ q) : Prop :=
    (c.place p x).place q y = (c.place q y).place p x
end
end Tile.Configuration

namespace Tile.Configuration
section

def mw17Signature_isSubconfiguration_place {ι α : Type*} [DecidableEq ι]
    {c : Configuration ι α} {p : ι} {x : α} (hfree : Vacant c p) : Prop :=
    IsSubconfiguration c (c.place p x)
end
end Tile.Configuration

namespace Tile.Configuration
section

def IsSubconfiguration.mw17Signature_place {ι α : Type*} [DecidableEq ι]
    {small large : Configuration ι α} (h : IsSubconfiguration small large)
    (p : ι) (value : α) : Prop :=
    IsSubconfiguration (small.place p value) (large.place p value)
end
end Tile.Configuration

namespace Tile.Configuration
section

def mw17Signature_place_le_of_le_of_value {ι α : Type*} [DecidableEq ι]
    {small large : Configuration ι α}
    (h : IsSubconfiguration small large) (p : ι) (value : α)
    (hp : large p = some value) : Prop :=
    IsSubconfiguration (small.place p value) large
end
end Tile.Configuration

namespace Tile.Configuration
section

def mw17Signature_support_place {ι α : Type*} [DecidableEq ι]
    (c : Configuration ι α) (p : ι) (x : α) : Prop :=
    (c.place p x).support = insert p c.support
end
end Tile.Configuration

namespace Tile.Configuration
section

def mw17Signature_runPlacements_nil {ι α : Type*} [DecidableEq ι] (c : Configuration ι α) : Prop :=
    runPlacements c [] = c
end
end Tile.Configuration

namespace Tile.Configuration
section

def mw17Signature_runPlacements_cons {ι α : Type*} [DecidableEq ι] (c : Configuration ι α)
    (s : Placement ι α) (rest : List (Placement ι α)) : Prop :=
    runPlacements c (s :: rest) = runPlacements (c.place s.pos s.payload) rest
end
end Tile.Configuration

namespace Tile.Configuration
section

def mw17Signature_runPlacements_of_not_mem {ι α : Type*} [DecidableEq ι]
    {c : Configuration ι α} {l : List (Placement ι α)} {q : ι}
    (h : q ∉ l.map Placement.pos) : Prop := runPlacements c l q = c q
end
end Tile.Configuration

namespace Tile.Configuration
section

def mw17Signature_place_runPlacements_of_not_mem {ι α : Type*} [DecidableEq ι]
    {c : Configuration ι α} {l : List (Placement ι α)} {q : ι} {x : α}
    (h : q ∉ l.map Placement.pos) : Prop :=
    runPlacements (c.place q x) l q = some x
end
end Tile.Configuration

namespace Tile.Configuration
section

def mw17Signature_runPlacements_append {ι α : Type*} [DecidableEq ι]
    (c : Configuration ι α) (l m : List (Placement ι α)) : Prop :=
    runPlacements c (l ++ m) = runPlacements (runPlacements c l) m
end
end Tile.Configuration

