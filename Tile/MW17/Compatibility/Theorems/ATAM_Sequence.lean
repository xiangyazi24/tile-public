/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Sequence

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.ATAM.System.OmegaSequence
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_stage_le_limitRaw (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial) (n : Nat) : Prop :=
    Configuration.IsSubconfiguration (run.state n).1 (run.limitRaw S)
end
end Tile.ATAM.System.OmegaSequence

namespace Tile.ATAM.System.OmegaSequence
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_limitRaw_eq_some_iff (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial) (p : Geometry.Position d)
    (tile : TileType d (GluePort Label)) : Prop :=
    run.limitRaw S p = some tile ↔
      ∃ n, (run.state n).1 p = some tile
end
end Tile.ATAM.System.OmegaSequence

namespace Tile.ATAM.System.OmegaSequence
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_finite_eventually_eq_limitRaw (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial)
    (region : Finset (Geometry.Position d)) : Prop :=
    ∃ N, ∀ n, N ≤ n → ∀ p ∈ region,
      (run.state n).1 p = run.limitRaw S p
end
end Tile.ATAM.System.OmegaSequence

namespace Tile.ATAM.System.OmegaSequence
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_limitRaw_usesOnly (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial) : Prop :=
    UsesOnly S.tileSet (run.limitRaw S)
end
end Tile.ATAM.System.OmegaSequence

namespace Tile.ATAM.System.OmegaSequence
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_limitRaw_isAssembly (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial) : Prop :=
    IsAssembly (run.limitRaw S)
end
end Tile.ATAM.System.OmegaSequence

namespace Tile.ATAM.System.OmegaSequence
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_limitRaw_stable (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial) : Prop :=
    Stable S.temperature S.glue.interactionLaw (run.limitRaw S)
end
end Tile.ATAM.System.OmegaSequence

namespace Tile.ATAM.System.OmegaSequence
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_limitState_val (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial) : Prop :=
    (run.limitState S).1 = run.limitRaw S
end
end Tile.ATAM.System.OmegaSequence

namespace Tile.ATAM.System.OmegaSequence
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_finite_result_stabilizes (S : System d Label) {initial : S.State}
    (run : S.OmegaSequence initial)
    (hfinite : (run.limitState S).1.support.Finite) : Prop :=
    ∃ N, ∀ n, N ≤ n → run.state n = run.limitState S
end
end Tile.ATAM.System.OmegaSequence

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def FiniteProduces.mw17Signature_toProduces (S : System d Label) {before after : S.State}
    (h : S.FiniteProduces before after) : Prop := S.Produces before after
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def OmegaProduces.mw17Signature_toProduces (S : System d Label) {before after : S.State}
    (h : S.OmegaProduces before after) : Prop := S.Produces before after
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def OmegaProduces.mw17Signature_toFiniteProduces_of_finite_result
    (S : System d Label) {before after : S.State}
    (h : S.OmegaProduces before after)
    (hfinite : after.1.support.Finite) : Prop :=
    S.FiniteProduces before after
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_finite_omega_result_stabilizes
    (S : System d Label) {before after : S.State}
    (h : S.OmegaProduces before after)
    (hfinite : after.1.support.Finite) : Prop :=
    ∃ run : S.OmegaSequence before, run.limitState S = after ∧
      ∃ N, ∀ n, N ≤ n → run.state n = after
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def Produces.mw17Signature_toFiniteProduces_of_finite_result
    (S : System d Label) {before after : S.State}
    (h : S.Produces before after)
    (hfinite : after.1.support.Finite) : Prop :=
    S.FiniteProduces before after
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_seed_produces_self (S : System d Label) : Prop :=
    S.Produces S.seedState S.seedState
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def Produces.mw17Signature_seedBondReachable (S : System d Label)
    (htemperature : S.TemperatureOne) {after : S.State}
    (hproduces : S.Produces S.seedState after) : Prop :=
    S.SeedBondReachable after.1
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def Produces.mw17Signature_seedBondPath (S : System d Label)
    (htemperature : S.TemperatureOne) {after : S.State}
    (hproduces : S.Produces S.seedState after) : Prop :=
    S.SeedBondPath after.1
end
end Tile.ATAM.System

