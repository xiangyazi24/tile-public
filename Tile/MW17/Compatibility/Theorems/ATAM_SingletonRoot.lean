/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.SingletonRoot

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.ATAM.System.SingletonRoot
section
variable {d : ℕ} {Label : Type*}

def mw17Signature_raw_support (root : Geometry.Position d)
    (tile : TileType d (GluePort Label)) : Prop :=
    (raw root tile).support = {root}
end
end Tile.ATAM.System.SingletonRoot

namespace Tile.ATAM.System.SingletonRoot
section
variable {d : ℕ} {Label : Type*}

def mw17Signature_raw_root (root : Geometry.Position d)
    (tile : TileType d (GluePort Label)) : Prop :=
    raw root tile root = some tile
end
end Tile.ATAM.System.SingletonRoot

namespace Tile.ATAM.System.SingletonRoot
section
variable {d : ℕ} {Label : Type*}

def mw17Signature_raw_of_ne {root p : Geometry.Position d}
    (tile : TileType d (GluePort Label)) (hne : p ≠ root) : Prop :=
    raw root tile p = none
end
end Tile.ATAM.System.SingletonRoot

namespace Tile.ATAM.System.SingletonRoot
section
variable {d : ℕ} {Label : Type*}

def mw17Signature_raw_isAssembly (root : Geometry.Position d)
    (tile : TileType d (GluePort Label)) : Prop :=
    IsAssembly (raw root tile)
end
end Tile.ATAM.System.SingletonRoot

namespace Tile.ATAM.System.SingletonRoot
section
variable {d : ℕ} {Label : Type*}

def mw17Signature_raw_bindingConnected (law : Model.InteractionLaw (GluePort Label))
    (root : Geometry.Position d) (tile : TileType d (GluePort Label)) : Prop :=
    BindingConnected law (raw root tile)
end
end Tile.ATAM.System.SingletonRoot

namespace Tile.ATAM.System.SingletonRoot
section
variable {d : ℕ} {Label : Type*}
variable [DecidableEq Label]

def mw17Signature_raw_le_seed (T : System d Label) {root : Geometry.Position d}
    {tile : TileType d (GluePort Label)} (hroot : T.seed root = some tile) : Prop :=
    Configuration.IsSubconfiguration (raw root tile) T.seed
end
end Tile.ATAM.System.SingletonRoot

namespace Tile.ATAM.System.SingletonRoot
section
variable {d : ℕ} {Label : Type*}
variable [DecidableEq Label]

def mw17Signature_state_val (T : System d Label) (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {tile : TileType d (GluePort Label)}
    (hroot : T.seed root = some tile) : Prop :=
    (state T htemperature hroot).1 = raw root tile
end
end Tile.ATAM.System.SingletonRoot

namespace Tile.ATAM.System.SingletonRoot
section
variable {d : ℕ} {Label : Type*}
variable [DecidableEq Label]

def mw17Signature_state_finite (T : System d Label) (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {tile : TileType d (GluePort Label)}
    (hroot : T.seed root = some tile) : Prop :=
    (state T htemperature hroot).1.support.Finite
end
end Tile.ATAM.System.SingletonRoot

namespace Tile.ATAM.System.SingletonRoot
section
variable {d : ℕ} {Label : Type*}
variable [DecidableEq Label]
omit [DecidableEq Label] in

def mw17Signature_exists_value_of_mem_support
    {assembly : RawAssembly d (GluePort Label)} {p : Geometry.Position d}
    (hp : p ∈ assembly.support) : Prop :=
    ∃ tile, assembly p = some tile
end
end Tile.ATAM.System.SingletonRoot

namespace Tile.ATAM.System.SingletonRoot
section
variable {d : ℕ} {Label : Type*}
variable [DecidableEq Label]

def mw17Signature_grow_along_binding_path
    (T : System d Label) (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hrootSeed : T.seed root = some rootTile)
    {current : T.State}
    (hrootCurrent : current.1 root = some rootTile)
    (hcurrentSeed : Configuration.IsSubconfiguration current.1 T.seed)
    {p : Geometry.Position d} {tile : TileType d (GluePort Label)}
    (hpSeed : T.seed p = some tile)
    (hpath : Relation.ReflTransGen
      (Geometry.RestrictedEdge (Bonded T.glue.interactionLaw T.seed)
        T.seed.support) root p) : Prop :=
    ∃ finish : T.State,
      T.FiniteProduces current finish ∧
        Configuration.IsSubconfiguration finish.1 T.seed ∧
          finish.1 p = some tile
end
end Tile.ATAM.System.SingletonRoot

namespace Tile.ATAM.System.SingletonRoot
section
variable {d : ℕ} {Label : Type*}
variable [DecidableEq Label]

def mw17Signature_grow_finite_seed_subset
    (T : System d Label) (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hrootSeed : T.seed root = some rootTile)
    (hconnected : BindingConnected T.glue.interactionLaw T.seed)
    (points : Finset (Geometry.Position d))
    (hpoints : ∀ p ∈ points, p ∈ T.seed.support)
    {current : T.State}
    (hrootCurrent : current.1 root = some rootTile)
    (hcurrentSeed : Configuration.IsSubconfiguration current.1 T.seed) : Prop :=
    ∃ finish : T.State,
      T.FiniteProduces current finish ∧
        Configuration.IsSubconfiguration finish.1 T.seed ∧
          ∀ p ∈ points, finish.1 p = T.seed p
end
end Tile.ATAM.System.SingletonRoot

namespace Tile.ATAM.System.SingletonRoot
section
variable {d : ℕ} {Label : Type*}
variable [DecidableEq Label]

def mw17Signature_finiteProduces_seed (T : System d Label)
    (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hroot : T.seed root = some rootTile) : Prop :=
    T.FiniteProduces (state T htemperature hroot) T.seedState
end
end Tile.ATAM.System.SingletonRoot

namespace Tile.ATAM.System.SingletonRoot
section
variable {d : ℕ} {Label : Type*}
variable [DecidableEq Label]

def mw17Signature_system_glue (T : System d Label) (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hroot : T.seed root = some rootTile) : Prop :=
    (system T htemperature hroot).glue = T.glue
end
end Tile.ATAM.System.SingletonRoot

namespace Tile.ATAM.System.SingletonRoot
section
variable {d : ℕ} {Label : Type*}
variable [DecidableEq Label]

def mw17Signature_system_tileSet (T : System d Label) (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hroot : T.seed root = some rootTile) : Prop :=
    (system T htemperature hroot).tileSet = T.tileSet
end
end Tile.ATAM.System.SingletonRoot

namespace Tile.ATAM.System.SingletonRoot
section
variable {d : ℕ} {Label : Type*}
variable [DecidableEq Label]

def mw17Signature_system_temperature (T : System d Label)
    (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hroot : T.seed root = some rootTile) : Prop :=
    (system T htemperature hroot).temperature = T.temperature
end
end Tile.ATAM.System.SingletonRoot

namespace Tile.ATAM.System.SingletonRoot
section
variable {d : ℕ} {Label : Type*}
variable [DecidableEq Label]

def mw17Signature_system_seed (T : System d Label) (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hroot : T.seed root = some rootTile) : Prop :=
    (system T htemperature hroot).seed = raw root rootTile
end
end Tile.ATAM.System.SingletonRoot

namespace Tile.ATAM.System.SingletonRoot
section
variable {d : ℕ} {Label : Type*}
variable [DecidableEq Label]

def mw17Signature_system_temperatureOne (T : System d Label)
    (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hroot : T.seed root = some rootTile) : Prop :=
    (system T htemperature hroot).TemperatureOne
end
end Tile.ATAM.System.SingletonRoot

namespace Tile.ATAM.System.SingletonRoot
section
variable {d : ℕ} {Label : Type*}
variable [DecidableEq Label]

def mw17Signature_stateEquiv_apply_val (T : System d Label)
    (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hroot : T.seed root = some rootTile)
    (assembly : (system T htemperature hroot).State) : Prop :=
    (stateEquiv T htemperature hroot assembly).1 = assembly.1
end
end Tile.ATAM.System.SingletonRoot

namespace Tile.ATAM.System.SingletonRoot
section
variable {d : ℕ} {Label : Type*}
variable [DecidableEq Label]

def mw17Signature_originalSeedState_val (T : System d Label)
    (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hroot : T.seed root = some rootTile) : Prop :=
    (originalSeedState T htemperature hroot).1 = T.seed
end
end Tile.ATAM.System.SingletonRoot

namespace Tile.ATAM.System.SingletonRoot
section
variable {d : ℕ} {Label : Type*}
variable [DecidableEq Label]

def mw17Signature_reseed_originalSeed_eq (T : System d Label)
    (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hroot : T.seed root = some rootTile)
    (hfinite :
      (originalSeedState T htemperature hroot).1.support.Finite) : Prop :=
    (system T htemperature hroot).reseed
      (originalSeedState T htemperature hroot) hfinite = T
end
end Tile.ATAM.System.SingletonRoot

namespace Tile.ATAM.System.SingletonRoot
section
variable {d : ℕ} {Label : Type*}
variable [DecidableEq Label]

def mw17Signature_system_finiteProduces_originalSeed (T : System d Label)
    (htemperature : T.TemperatureOne)
    {root : Geometry.Position d} {rootTile : TileType d (GluePort Label)}
    (hroot : T.seed root = some rootTile) : Prop :=
    (system T htemperature hroot).FiniteProduces
      (system T htemperature hroot).seedState
      (originalSeedState T htemperature hroot)
end
end Tile.ATAM.System.SingletonRoot

namespace Tile.ATAM.System.SingletonRoot
section
variable {d : ℕ} {Label : Type*}
variable [DecidableEq Label]

def mw17Signature_exists_singleton_rooting (T : System d Label)
    (htemperature : T.TemperatureOne) : Prop :=
    ∃ (root : Geometry.Position d)
        (rootTile : TileType d (GluePort Label))
        (hroot : T.seed root = some rootTile),
      let U := system T htemperature hroot
      let target := originalSeedState T htemperature hroot
      U.glue = T.glue ∧
        U.tileSet = T.tileSet ∧
          U.temperature = T.temperature ∧
            U.seed.support = {root} ∧
              target.1 = T.seed ∧
                U.FiniteProduces U.seedState target
end
end Tile.ATAM.System.SingletonRoot

