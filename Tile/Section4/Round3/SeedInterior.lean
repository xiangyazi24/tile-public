/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5SeedStaticFacts
public import Tile.Section4.Round3.R5ZoneTable
public import Tile.Section4.Round3.P7RegionOwned

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.SeedInterior

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.ATAM.R5Service (Macro Cell)
open Tile.Section4.Round3.RetentionR5Commit (InCube at_)
open Tile.Section4.Round3.RetentionR5Home (Lz hz)
open Tile.Section4.Round3.R5SeedStaticFacts (Y₀ seed_hit)
open Tile.Section4.Round3.MacroSeedR5Census (rho)
open Tile.Section4.Round3.MacroSeedR5Lane (half_ge Lz_nonneg)

noncomputable section

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)
  (hseed : code.seed.length = 1) (sp : ℕ)
  (dec : List (Option ℕ))

local notation "D₀" => R5NativeKeysClaims.nD code hcode hseed sp dec
local notation "U₀" => R5Witness.R5CodeData.simulator D₀
local notation "H₀" => ReprR5.halfScale code.tiles.length

/-- A non-seed block's interior, past the 122-cell seed boundary strip,
is vacant at the native seed. -/
theorem interior_seed_vacant
    (b : Macro) (hb : b ≠ Y₀ code hseed) (w : ScaleR5.Pt)
    (hw : InCube H₀ w)
    (hx : -H₀ + 123 ≤ w.1 ∧ w.1 ≤ H₀ - 123)
    (hy : -H₀ + 123 ≤ w.2.1 ∧ w.2.1 ≤ H₀ - 123) :
    (U₀).seedState.1
      (at_ code.tiles.length (R5ServiceInstallLayout.slice.embed b) w) = none := by
  by_contra hne
  have hH := half_ge code.tiles.length
  have hL := Lz_nonneg code.tiles.length
  obtain ⟨k, q, d0, d1, hQ, _, hd0, hd1,
      hd0c, hd1c, e0, e1, _⟩ :=
    seed_hit code hcode hseed sp dec hne b w hw rfl
  have hqpos : q = MacroSeedR5Census.pos (q 0) (q 1) (q 2) := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨⟨hq0lo, hq0hi, hq1lo, hq1hi, _, _, _, _⟩, _⟩ := hQ
  rw [hqpos] at e0 e1
  have hd : d0 = 0 ∧ d1 = 0 := by
    fin_cases k <;>
      simp [rho, MacroSeedR5Census.pos] at e0 e1 <;>
      rcases hd0c with rfl | rfl | rfl <;>
      rcases hd1c with rfl | rfl | rfl <;> omega
  apply hb
  funext i
  fin_cases i
  · show b 0 = Y₀ code hseed 0
    omega
  · show b 1 = Y₀ code hseed 1
    omega

/-- The deep SELECT zone lies in that vacant interior for every rotation.
This statement uses zone membership, not a generated-table enumeration. -/
theorem deep_select_seed_vacant
    (b : Macro) (hb : b ≠ Y₀ code hseed)
    (d : Fin 4) (q : Cell)
    (hq : q ∈ R5ZoneTable.selZoneD code.tiles.length b d) :
    (U₀).seedState.1 q = none := by
  rcases hq with ⟨w, ⟨⟨x, y, z⟩, hbox, rfl⟩, rfl⟩
  rcases hbox with ⟨⟨hx0, hx1, hy0, hy1, hz0, hz1⟩, hydeep⟩
  try dsimp only at hx0 hx1 hy0 hy1 hz0 hz1 hydeep
  have hH := half_ge code.tiles.length
  have hL := Lz_nonneg code.tiles.length
  have hscale := (P7RegionOwned.scale_facts code.tiles.length).1
  apply interior_seed_vacant code hcode hseed sp dec b hb
    (ScaleR5.rot (x, y, z) d)
  · fin_cases d <;>
      simp [InCube, ScaleR5.rot, ScaleR5.rot1, Function.iterate_succ] <;> omega
  · fin_cases d <;>
      simp [ScaleR5.rot, ScaleR5.rot1, Function.iterate_succ] <;> omega
  · fin_cases d <;>
      simp [ScaleR5.rot, ScaleR5.rot1, Function.iterate_succ] <;> omega

end

#print axioms interior_seed_vacant
#print axioms deep_select_seed_vacant

end Tile.Section4.Round3.SeedInterior
