/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Reseed

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.ATAM.System.Reseed
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) (newSeed : S.State)
  (hfinite : newSeed.1.support.Finite)

def mw17Signature_toOriginalState_val (state : (S.reseed newSeed hfinite).State) : Prop :=
    (toOriginalState S newSeed hfinite state).1 = state.1
end
end Tile.ATAM.System.Reseed

namespace Tile.ATAM.System.Reseed
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) (newSeed : S.State)
  (hfinite : newSeed.1.support.Finite)

def mw17Signature_ofOriginalState_val (state : S.State) : Prop :=
    (ofOriginalState S newSeed hfinite state).1 = state.1
end
end Tile.ATAM.System.Reseed

namespace Tile.ATAM.System.Reseed
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) (newSeed : S.State)
  (hfinite : newSeed.1.support.Finite)

def mw17Signature_toOriginalState_ofOriginalState (state : S.State) : Prop :=
    toOriginalState S newSeed hfinite
      (ofOriginalState S newSeed hfinite state) = state
end
end Tile.ATAM.System.Reseed

namespace Tile.ATAM.System.Reseed
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) (newSeed : S.State)
  (hfinite : newSeed.1.support.Finite)

def mw17Signature_ofOriginalState_toOriginalState
    (state : (S.reseed newSeed hfinite).State) : Prop :=
    ofOriginalState S newSeed hfinite
      (toOriginalState S newSeed hfinite state) = state
end
end Tile.ATAM.System.Reseed

namespace Tile.ATAM.System.Reseed
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) (newSeed : S.State)
  (hfinite : newSeed.1.support.Finite)

def mw17Signature_toOriginalState_seedState : Prop :=
    toOriginalState S newSeed hfinite
      (S.reseed newSeed hfinite).seedState = newSeed
end
end Tile.ATAM.System.Reseed

namespace Tile.ATAM.System.Reseed
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) (newSeed : S.State)
  (hfinite : newSeed.1.support.Finite)

def mw17Signature_ofOriginalState_newSeed : Prop :=
    ofOriginalState S newSeed hfinite newSeed =
      (S.reseed newSeed hfinite).seedState
end
end Tile.ATAM.System.Reseed

namespace Tile.ATAM.System.Reseed
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) (newSeed : S.State)
  (hfinite : newSeed.1.support.Finite)

def mw17Signature_canAttach_iff (state : (S.reseed newSeed hfinite).State)
    (p : Geometry.Position d) (tile : TileType d (GluePort Label)) : Prop :=
    (S.reseed newSeed hfinite).CanAttach state p tile ↔
      S.CanAttach (toOriginalState S newSeed hfinite state) p tile
end
end Tile.ATAM.System.Reseed

namespace Tile.ATAM.System.Reseed
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) (newSeed : S.State)
  (hfinite : newSeed.1.support.Finite)

def mw17Signature_canAttach_ofOriginalState_iff (state : S.State)
    (p : Geometry.Position d) (tile : TileType d (GluePort Label)) : Prop :=
    (S.reseed newSeed hfinite).CanAttach
        (ofOriginalState S newSeed hfinite state) p tile ↔
      S.CanAttach state p tile
end
end Tile.ATAM.System.Reseed

namespace Tile.ATAM.System.Reseed
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) (newSeed : S.State)
  (hfinite : newSeed.1.support.Finite)

def mw17Signature_oneStep_iff (before after : (S.reseed newSeed hfinite).State) : Prop :=
    (S.reseed newSeed hfinite).OneStep before after ↔
      S.OneStep (toOriginalState S newSeed hfinite before)
        (toOriginalState S newSeed hfinite after)
end
end Tile.ATAM.System.Reseed

namespace Tile.ATAM.System.Reseed
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) (newSeed : S.State)
  (hfinite : newSeed.1.support.Finite)

def mw17Signature_oneStep_ofOriginalState_iff (before after : S.State) : Prop :=
    (S.reseed newSeed hfinite).OneStep
        (ofOriginalState S newSeed hfinite before)
        (ofOriginalState S newSeed hfinite after) ↔
      S.OneStep before after
end
end Tile.ATAM.System.Reseed

namespace Tile.ATAM.System.Reseed
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) (newSeed : S.State)
  (hfinite : newSeed.1.support.Finite)

def mw17Signature_finiteProduces_toOriginal
    {before after : (S.reseed newSeed hfinite).State}
    (h : (S.reseed newSeed hfinite).FiniteProduces before after) : Prop :=
    S.FiniteProduces (toOriginalState S newSeed hfinite before)
      (toOriginalState S newSeed hfinite after)
end
end Tile.ATAM.System.Reseed

namespace Tile.ATAM.System.Reseed
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) (newSeed : S.State)
  (hfinite : newSeed.1.support.Finite)

def mw17Signature_finiteProduces_ofOriginal
    {before after : S.State} (h : S.FiniteProduces before after) : Prop :=
    (S.reseed newSeed hfinite).FiniteProduces
      (ofOriginalState S newSeed hfinite before)
      (ofOriginalState S newSeed hfinite after)
end
end Tile.ATAM.System.Reseed

namespace Tile.ATAM.System.Reseed
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) (newSeed : S.State)
  (hfinite : newSeed.1.support.Finite)

def mw17Signature_omegaToOriginal_state_val
    {initial : (S.reseed newSeed hfinite).State}
    (run : (S.reseed newSeed hfinite).OmegaSequence initial) (n : ℕ) : Prop :=
    ((omegaToOriginal S newSeed hfinite run).state n).1 = (run.state n).1
end
end Tile.ATAM.System.Reseed

namespace Tile.ATAM.System.Reseed
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) (newSeed : S.State)
  (hfinite : newSeed.1.support.Finite)

def mw17Signature_omegaOfOriginal_state_val {initial : S.State}
    (run : S.OmegaSequence initial) (n : ℕ) : Prop :=
    ((omegaOfOriginal S newSeed hfinite run).state n).1 = (run.state n).1
end
end Tile.ATAM.System.Reseed

namespace Tile.ATAM.System.Reseed
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) (newSeed : S.State)
  (hfinite : newSeed.1.support.Finite)

def mw17Signature_omegaToOriginal_limitRaw
    {initial : (S.reseed newSeed hfinite).State}
    (run : (S.reseed newSeed hfinite).OmegaSequence initial) : Prop :=
    (omegaToOriginal S newSeed hfinite run).limitRaw S =
      run.limitRaw (S.reseed newSeed hfinite)
end
end Tile.ATAM.System.Reseed

namespace Tile.ATAM.System.Reseed
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) (newSeed : S.State)
  (hfinite : newSeed.1.support.Finite)

def mw17Signature_omegaOfOriginal_limitRaw {initial : S.State}
    (run : S.OmegaSequence initial) : Prop :=
    (omegaOfOriginal S newSeed hfinite run).limitRaw
        (S.reseed newSeed hfinite) = run.limitRaw S
end
end Tile.ATAM.System.Reseed

namespace Tile.ATAM.System.Reseed
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) (newSeed : S.State)
  (hfinite : newSeed.1.support.Finite)

def mw17Signature_omegaToOriginal_limitState
    {initial : (S.reseed newSeed hfinite).State}
    (run : (S.reseed newSeed hfinite).OmegaSequence initial) : Prop :=
    toOriginalState S newSeed hfinite
        (run.limitState (S.reseed newSeed hfinite)) =
      (omegaToOriginal S newSeed hfinite run).limitState S
end
end Tile.ATAM.System.Reseed

namespace Tile.ATAM.System.Reseed
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) (newSeed : S.State)
  (hfinite : newSeed.1.support.Finite)

def mw17Signature_omegaOfOriginal_limitState {initial : S.State}
    (run : S.OmegaSequence initial) : Prop :=
    ofOriginalState S newSeed hfinite (run.limitState S) =
      (omegaOfOriginal S newSeed hfinite run).limitState
        (S.reseed newSeed hfinite)
end
end Tile.ATAM.System.Reseed

namespace Tile.ATAM.System.Reseed
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) (newSeed : S.State)
  (hfinite : newSeed.1.support.Finite)

def mw17Signature_omegaProduces_toOriginal
    {before after : (S.reseed newSeed hfinite).State}
    (h : (S.reseed newSeed hfinite).OmegaProduces before after) : Prop :=
    S.OmegaProduces (toOriginalState S newSeed hfinite before)
      (toOriginalState S newSeed hfinite after)
end
end Tile.ATAM.System.Reseed

namespace Tile.ATAM.System.Reseed
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) (newSeed : S.State)
  (hfinite : newSeed.1.support.Finite)

def mw17Signature_omegaProduces_ofOriginal {before after : S.State}
    (h : S.OmegaProduces before after) : Prop :=
    (S.reseed newSeed hfinite).OmegaProduces
      (ofOriginalState S newSeed hfinite before)
      (ofOriginalState S newSeed hfinite after)
end
end Tile.ATAM.System.Reseed

namespace Tile.ATAM.System.Reseed
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) (newSeed : S.State)
  (hfinite : newSeed.1.support.Finite)

def mw17Signature_produces_toOriginal
    {before after : (S.reseed newSeed hfinite).State}
    (h : (S.reseed newSeed hfinite).Produces before after) : Prop :=
    S.Produces (toOriginalState S newSeed hfinite before)
      (toOriginalState S newSeed hfinite after)
end
end Tile.ATAM.System.Reseed

namespace Tile.ATAM.System.Reseed
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) (newSeed : S.State)
  (hfinite : newSeed.1.support.Finite)

def mw17Signature_produces_ofOriginal {before after : S.State}
    (h : S.Produces before after) : Prop :=
    (S.reseed newSeed hfinite).Produces
      (ofOriginalState S newSeed hfinite before)
      (ofOriginalState S newSeed hfinite after)
end
end Tile.ATAM.System.Reseed

namespace Tile.ATAM.System.Reseed
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) (newSeed : S.State)
  (hfinite : newSeed.1.support.Finite)

def mw17Signature_producible_iff_tailProduces
    (state : (S.reseed newSeed hfinite).State) : Prop :=
    (S.reseed newSeed hfinite).Producible state ↔
      S.Produces newSeed (toOriginalState S newSeed hfinite state)
end
end Tile.ATAM.System.Reseed

namespace Tile.ATAM.System.Reseed
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) (newSeed : S.State)
  (hfinite : newSeed.1.support.Finite)

def mw17Signature_producible_to_original
    (hnewSeed : S.Producible newSeed)
    {state : (S.reseed newSeed hfinite).State}
    (hstate : (S.reseed newSeed hfinite).Producible state) : Prop :=
    S.Producible (toOriginalState S newSeed hfinite state)
end
end Tile.ATAM.System.Reseed

namespace Tile.ATAM.System.Reseed
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable (S : System d Label) (newSeed : S.State)
  (hfinite : newSeed.1.support.Finite)

def mw17Signature_terminal_iff (state : (S.reseed newSeed hfinite).State) : Prop :=
    (S.reseed newSeed hfinite).Terminal state ↔
      S.Terminal (toOriginalState S newSeed hfinite state)
end
end Tile.ATAM.System.Reseed

