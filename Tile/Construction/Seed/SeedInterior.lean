/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Seed.StaticFacts
public import Tile.Construction.Native.ZoneTable
public import Tile.Construction.Chain.RegionOwned

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Seed.SeedInterior

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.ATAM.R5Service (Macro Cell)
open Tile.Construction.Chain.RetentionCommit (InCube at_)
open Tile.Construction.Chain.RetentionHome (Lz hz)
open Tile.Construction.Seed.StaticFacts (Y₀ seed_hit)
open Tile.Construction.Seed.MacroSeedCensus (rho)
open Tile.Construction.Seed.MacroSeedLane (half_ge Lz_nonneg)

noncomputable section

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)
  (hseed : code.seed.length = 1) (sp : ℕ)
  (dec : List (Option ℕ))

local notation "D₀" => Tile.Construction.Native.KeysClaims.nD code hcode hseed sp dec
local notation "U₀" => Tile.Construction.Model.Witness.R5CodeData.simulator D₀
local notation "H₀" => Tile.Construction.Model.Repr.halfScale code.tiles.length

/-- A non-seed block's interior, past the 122-cell seed boundary strip,
is vacant at the native seed. -/
theorem interior_seed_vacant
    (b : Macro) (hb : b ≠ Y₀ code hseed) (w : Tile.Construction.Model.Scale.Pt)
    (hw : InCube H₀ w)
    (hx : -H₀ + 123 ≤ w.1 ∧ w.1 ≤ H₀ - 123)
    (hy : -H₀ + 123 ≤ w.2.1 ∧ w.2.1 ≤ H₀ - 123) :
    (U₀).seedState.1
      (at_ code.tiles.length (Tile.Construction.Model.ServiceInstallLayout.slice.embed b) w) =
          none := by
  by_contra hne
  have hH := half_ge code.tiles.length
  have hL := Lz_nonneg code.tiles.length
  obtain ⟨k, q, d0, d1, hQ, _, hd0, hd1,
      hd0c, hd1c, e0, e1, _⟩ :=
    seed_hit code hcode hseed sp dec hne b w hw rfl
  have hqpos : q = Tile.Construction.Seed.MacroSeedCensus.pos (q 0) (q 1) (q 2) := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨⟨hq0lo, hq0hi, hq1lo, hq1hi, _, _, _, _⟩, _⟩ := hQ
  rw [hqpos] at e0 e1
  have hd : d0 = 0 ∧ d1 = 0 := by
    fin_cases k <;>
      simp [rho, Tile.Construction.Seed.MacroSeedCensus.pos] at e0 e1 <;>
      rcases hd0c with rfl | rfl | rfl <;>
      rcases hd1c with rfl | rfl | rfl <;> omega
  apply hb
  funext i
  fin_cases i
  · show b 0 = Y₀ code hseed 0
    omega
  · show b 1 = Y₀ code hseed 1
    omega

end

#print axioms interior_seed_vacant

end Tile.Construction.Seed.SeedInterior
