/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Ancestry

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def OneStep.mw17Signature_exists_earlier_positive_parent (S : System d Label)
    (htemperature : S.TemperatureOne) {before after : S.State}
    (hstep : S.OneStep before after) : Prop :=
    ∃ child parent,
      Configuration.Vacant before.1 child ∧
        parent ∈ before.1.support ∧
          after.1.support = Set.insert child before.1.support ∧
            Bonded S.glue.interactionLaw after.1 parent child
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def SeedBondReachable.mw17Signature_oneStep (S : System d Label)
    (htemperature : S.TemperatureOne) {before after : S.State}
    (hrooted : S.SeedBondReachable before.1)
    (hstep : S.OneStep before after) : Prop :=
    S.SeedBondReachable after.1
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def FiniteProduces.mw17Signature_seedBondReachable (S : System d Label)
    (htemperature : S.TemperatureOne) {after : S.State}
    (hproduces : S.FiniteProduces S.seedState after) : Prop :=
    S.SeedBondReachable after.1
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def SeedBondReachable.mw17Signature_seedBondPath (S : System d Label)
    {assembly : RawAssembly d (GluePort Label)}
    (hrooted : S.SeedBondReachable assembly) : Prop :=
    S.SeedBondPath assembly
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def FiniteProduces.mw17Signature_seedBondPath (S : System d Label)
    (htemperature : S.TemperatureOne) {after : S.State}
    (hproduces : S.FiniteProduces S.seedState after) : Prop :=
    S.SeedBondPath after.1
end
end Tile.ATAM.System

