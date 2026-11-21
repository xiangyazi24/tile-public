/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Assembly.Omega

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.Configuration.OmegaChain
section
variable {location payload : Type*}

def mw17Signature_mono (chain : OmegaChain location payload) {m n : Nat} (h : m ≤ n) : Prop :=
    IsSubconfiguration (chain.state m) (chain.state n)
end
end Tile.Configuration.OmegaChain

namespace Tile.Configuration.OmegaChain
section
variable {location payload : Type*}

def mw17Signature_compatible (chain : OmegaChain location payload) (m n : Nat) : Prop :=
    Compatible (chain.state m) (chain.state n)
end
end Tile.Configuration.OmegaChain

namespace Tile.Configuration.OmegaChain
section
variable {location payload : Type*}

def mw17Signature_stage_le_limit (chain : OmegaChain location payload) (n : Nat) : Prop :=
    IsSubconfiguration (chain.state n) chain.limit
end
end Tile.Configuration.OmegaChain

namespace Tile.Configuration.OmegaChain
section
variable {location payload : Type*}

def mw17Signature_limit_eq_some_iff (chain : OmegaChain location payload)
    (p : location) (value : payload) : Prop :=
    chain.limit p = some value ↔
      ∃ n, chain.state n p = some value
end
end Tile.Configuration.OmegaChain

namespace Tile.Configuration.OmegaChain
section
variable {location payload : Type*}

def mw17Signature_limit_least (chain : OmegaChain location payload)
    {upper : Configuration location payload}
    (hupper : ∀ n, IsSubconfiguration (chain.state n) upper) : Prop :=
    IsSubconfiguration chain.limit upper
end
end Tile.Configuration.OmegaChain

namespace Tile.Configuration.OmegaChain
section
variable {location payload : Type*}

def mw17Signature_support_limit (chain : OmegaChain location payload) : Prop :=
    chain.limit.support = ⋃ n, (chain.state n).support
end
end Tile.Configuration.OmegaChain

namespace Tile.Configuration.OmegaChain
section
variable {location payload : Type*}

def mw17Signature_eventually_eq_limit (chain : OmegaChain location payload)
    (p : location) : Prop :=
    ∃ N, ∀ n, N ≤ n → chain.state n p = chain.limit p
end
end Tile.Configuration.OmegaChain

namespace Tile.Configuration.OmegaChain
section
variable {location payload : Type*}

def mw17Signature_finite_eventually_eq_limit (chain : OmegaChain location payload)
    (region : Finset location) : Prop :=
    ∃ N, ∀ n, N ≤ n → ∀ p ∈ region,
      chain.state n p = chain.limit p
end
end Tile.Configuration.OmegaChain

namespace Tile.Configuration.OmegaChain
section
variable {location payload : Type*}

def mw17Signature_eventually_eq_limit_of_finite_support
    (chain : OmegaChain location payload)
    (hfinite : chain.limit.support.Finite) : Prop :=
    ∃ N, ∀ n, N ≤ n → chain.state n = chain.limit
end
end Tile.Configuration.OmegaChain

namespace Tile.Configuration.OmegaChain
section
variable {location payload : Type*}

def mw17Signature_limit_support_nonempty (chain : OmegaChain location payload)
    {n : ℕ} (h : (chain.state n).support.Nonempty) : Prop :=
    chain.limit.support.Nonempty
end
end Tile.Configuration.OmegaChain

namespace Tile.Configuration.OmegaChain
section
variable {location payload : Type*}

def mw17Signature_connectedWithin_limit (chain : OmegaChain location payload)
    {relation : location → location → Prop}
    (hconnected : ∀ n,
      Geometry.ConnectedWithin relation (chain.state n).support) : Prop :=
    Geometry.ConnectedWithin relation chain.limit.support
end
end Tile.Configuration.OmegaChain

