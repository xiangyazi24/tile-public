/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.System
import Tile.Geometry.Planar.Turn

/-!
# The flipped-L witness: tile table and system

Plan §7.2 row `Witness/FlippedL/{Table, ...}` and §7.10 row `Witness/FlippedL/Table`
(contract: *parametric N+3 types, lifted labels, unlisted ports null*), node W1.
Paper source: MW17 Definition 3.1 / Figure 3.1 (p. 14), made precise in F r01 §4.1
and P r07 C2.2 (identical to D cp02 §7).

For a natural number `N` the label type is `ULift.{u} (Fin (N+2))`: the labels
`g_0, …, g_N` are `0, …, N` and `u` is `N+1`; every label has strength one.  The
inventory has exactly `N+3` types:

* the seed type, east `g_0`;
* `H_k` for `k < N`, west `g_k`, east `g_{k+1}`;
* the corner, west `g_N`, north `u`;
* the vertical type, south `u`, north `u`;

and every unlisted port is null (`none`).  The seed is the seed type at the origin and
the temperature is one.

The four types are presented uniformly by a *rank* `r : ℕ` (`typeAt N r`): rank `0` is
the seed type, rank `k+1 ≤ N` is `H_k`, rank `N+1` is the corner and every rank
`≥ N+2` is the vertical type.  Rank `r` is the type the canonical growth places at its
`r`-th cell (`Tile/Witness/FlippedL/Frontier.lean`).  The faces of rank `r` are given by
four arithmetic port functions; the table lemmas below restate them per named type.

## Exported declarations (plan §7.10 row `Witness/FlippedL/Table`)

* `Tile.Witness.FlippedL.Label`, `Tile.Witness.FlippedL.g`, `Tile.Witness.FlippedL.uLabel`
  — universe-lifted labels `g_0..g_N`, `u` [W1].
* `Tile.Witness.FlippedL.point` (+ `point_zero`, `point_one`, `point_eq_point`,
  `translate_point`, `eq_point`, `point_zero_zero`, `step_east`, `step_west`,
  `step_north`, `step_south`, `translate_opposite_step`) — planar coordinates [W1 support].
* `Tile.Witness.FlippedL.mkTile`, `Tile.Witness.FlippedL.eastPort`, `westPort`,
  `northPort`, `southPort`, `Tile.Witness.FlippedL.typeAt` (+ `typeAt_east`,
  `typeAt_west`, `typeAt_north`, `typeAt_south`, `typeAt_of_le`) — ranked types [W1].
* `Tile.Witness.FlippedL.eastPort_eq_some`, `westPort_eq_some`, `northPort_eq_some`,
  `southPort_eq_some` — a nonnull port determines rank range and label [W1 support].
* `Tile.Witness.FlippedL.seedTile`, `horizTile`, `cornerTile`, `vertTile` and the table
  lemmas `seedTile_ports`, `horizTile_ports`, `cornerTile_ports`, `vertTile_ports`
  (all unlisted ports null) [W1].
* `Tile.Witness.FlippedL.tileSet`, `Tile.Witness.FlippedL.mem_tileSet_iff`,
  `Tile.Witness.FlippedL.typeAt_mem_tileSet`, `Tile.Witness.FlippedL.typeAt_injOn` [W1].
* `Tile.Witness.FlippedL.gluePhysics`, `Tile.Witness.FlippedL.rawSeed` (+ `rawSeed_support`)
  [W1].
* `Tile.Witness.FlippedL.system` — the flipped-L system `T_N` [W1].
* `Tile.Witness.FlippedL.system_legal` — the seed is finite, an assembly, uses only the
  inventory and is stable at the system temperature [W1].
* `Tile.Witness.FlippedL.temperature_one` — `(system N).TemperatureOne` [W1].
* `Tile.Witness.FlippedL.singleton_seed` — the seed is the seed type at the origin and
  nothing else [W1].
* `Tile.Witness.FlippedL.inventory_card` — `(system N).tileSet.card = N + 3` [W1].
* `Tile.Witness.FlippedL.strength_one` — every label has strength one [W1].
-/

namespace Tile
namespace Witness
namespace FlippedL

open ATAM Geometry
open Geometry.Planar (east west north south)

universe u

/-! ### Labels -/

/-- The universe-lifted label type: `g_k = k` for `k ≤ N`, `u = N+1`. -/
abbrev Label (N : ℕ) : Type u := ULift.{u} (Fin (N + 2))

/-- The horizontal label `g_k`, `k ≤ N`. -/
def g (N : ℕ) (k : Fin (N + 1)) : Label.{u} N := ULift.up k.castSucc

/-- The vertical label `u`. -/
def uLabel (N : ℕ) : Label.{u} N := ULift.up (Fin.last (N + 1))

/-! ### Planar coordinates -/

/-- Cartesian notation for the planar lattice. -/
def point (x y : ℤ) : Position 2 := fun i => Fin.cases x (fun _ => y) i

@[simp] theorem point_zero (x y : ℤ) : point x y 0 = x := rfl
@[simp] theorem point_one (x y : ℤ) : point x y 1 = y := rfl

theorem eq_point (p : Position 2) : p = point (p 0) (p 1) := by
  funext i
  fin_cases i <;> rfl

@[simp]
theorem point_eq_point {x y x' y' : ℤ} :
    point x y = point x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

@[simp]
theorem translate_point (dx dy x y : ℤ) :
    Position.translate (point dx dy) (point x y) = point (dx + x) (dy + y) := by
  funext i
  fin_cases i <;> rfl

theorem point_zero_zero : point 0 0 = Position.origin := by
  funext i
  fin_cases i <;> rfl

theorem step_east : east.step = point 1 0 := by
  funext i
  fin_cases i <;> rfl

theorem step_west : west.step = point (-1) 0 := by
  funext i
  fin_cases i <;> rfl

theorem step_north : north.step = point 0 1 := by
  funext i
  fin_cases i <;> rfl

theorem step_south : south.step = point 0 (-1) := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem east_opposite : east.opposite = west := rfl
@[simp] theorem west_opposite : west.opposite = east := rfl
@[simp] theorem north_opposite : north.opposite = south := rfl
@[simp] theorem south_opposite : south.opposite = north := rfl

/-- Stepping across a face and back returns to the start. -/
theorem translate_opposite_step (e : Direction 2) (p : Position 2) :
    Position.translate e.opposite.step (Position.translate e.step p) = p := by
  rw [Direction.step_opposite]
  simp [Position.translate]

/-! ### Ranked tile types -/

/-- A fixed-orientation planar tile from its north, east, south and west ports. -/
def mkTile {P : Type*} (n e s w : P) : TileType 2 P := fun dir =>
  if dir.axis = 0 then
    match dir.sign with
    | AxisSign.negative => w
    | AxisSign.positive => e
  else
    match dir.sign with
    | AxisSign.negative => s
    | AxisSign.positive => n

/-- East port of rank `r`: `g_r` for `r ≤ N`, else null. -/
def eastPort (N r : ℕ) : GluePort (Label.{u} N) :=
  if h : r ≤ N then some (ULift.up ⟨r, by omega⟩) else none

/-- West port of rank `r`: `g_{r-1}` for `1 ≤ r ≤ N+1`, else null. -/
def westPort (N r : ℕ) : GluePort (Label.{u} N) :=
  if h : 1 ≤ r ∧ r ≤ N + 1 then some (ULift.up ⟨r - 1, by omega⟩) else none

/-- North port of rank `r`: `u` for `r ≥ N+1`, else null. -/
def northPort (N r : ℕ) : GluePort (Label.{u} N) :=
  if N + 1 ≤ r then some (uLabel N) else none

/-- South port of rank `r`: `u` for `r ≥ N+2`, else null. -/
def southPort (N r : ℕ) : GluePort (Label.{u} N) :=
  if N + 2 ≤ r then some (uLabel N) else none

/-- The type of rank `r`: seed (`0`), `H_{r-1}` (`1 ≤ r ≤ N`), corner (`N+1`),
vertical (`≥ N+2`). -/
def typeAt (N r : ℕ) : TileType 2 (GluePort (Label.{u} N)) :=
  mkTile (northPort N r) (eastPort N r) (southPort N r) (westPort N r)

@[simp] theorem typeAt_east (N r : ℕ) : typeAt.{u} N r east = eastPort N r := rfl
@[simp] theorem typeAt_west (N r : ℕ) : typeAt.{u} N r west = westPort N r := rfl
@[simp] theorem typeAt_north (N r : ℕ) : typeAt.{u} N r north = northPort N r := rfl
@[simp] theorem typeAt_south (N r : ℕ) : typeAt.{u} N r south = southPort N r := rfl

theorem tile_ext {P : Type*} {a b : TileType 2 P} (hn : a north = b north)
    (he : a east = b east) (hs : a south = b south) (hw : a west = b west) : a = b := by
  funext dir
  rcases Planar.direction_cases dir with rfl | rfl | rfl | rfl <;> assumption

theorem eastPort_eq_some {N r : ℕ} {ℓ : Label.{u} N} (h : eastPort N r = some ℓ) :
    r ≤ N ∧ ℓ.down.val = r := by
  unfold eastPort at h
  split_ifs at h with hr
  cases Option.some.inj h
  exact ⟨hr, rfl⟩

theorem westPort_eq_some {N r : ℕ} {ℓ : Label.{u} N} (h : westPort N r = some ℓ) :
    1 ≤ r ∧ r ≤ N + 1 ∧ ℓ.down.val = r - 1 := by
  unfold westPort at h
  split_ifs at h with hr
  cases Option.some.inj h
  exact ⟨hr.1, hr.2, rfl⟩

theorem northPort_eq_some {N r : ℕ} {ℓ : Label.{u} N} (h : northPort N r = some ℓ) :
    N + 1 ≤ r ∧ ℓ = uLabel N := by
  unfold northPort at h
  split_ifs at h with hr
  exact ⟨hr, (Option.some.inj h).symm⟩

theorem southPort_eq_some {N r : ℕ} {ℓ : Label.{u} N} (h : southPort N r = some ℓ) :
    N + 2 ≤ r ∧ ℓ = uLabel N := by
  unfold southPort at h
  split_ifs at h with hr
  exact ⟨hr, (Option.some.inj h).symm⟩

/-- All ranks `≥ N+2` carry the same (vertical) type. -/
theorem typeAt_of_le {N r s : ℕ} (hr : N + 2 ≤ r) (hs : N + 2 ≤ s) :
    typeAt.{u} N r = typeAt.{u} N s := by
  apply tile_ext
  · simp [northPort, show N + 1 ≤ r by omega, show N + 1 ≤ s by omega]
  · simp [eastPort, show ¬ r ≤ N by omega, show ¬ s ≤ N by omega]
  · simp [southPort, hr, hs]
  · simp [westPort, show ¬ r ≤ N + 1 by omega, show ¬ s ≤ N + 1 by omega]

/-! ### The named types (the table of MW17 Figure 3.1) -/

/-- The seed type. -/
def seedTile (N : ℕ) : TileType 2 (GluePort (Label.{u} N)) := typeAt N 0
/-- `H_k`, `k < N`. -/
def horizTile (N : ℕ) (k : Fin N) : TileType 2 (GluePort (Label.{u} N)) := typeAt N (k.val + 1)
/-- The corner type. -/
def cornerTile (N : ℕ) : TileType 2 (GluePort (Label.{u} N)) := typeAt N (N + 1)
/-- The vertical type. -/
def vertTile (N : ℕ) : TileType 2 (GluePort (Label.{u} N)) := typeAt N (N + 2)

theorem seedTile_ports (N : ℕ) :
    seedTile.{u} N east = some (g N 0) ∧ seedTile.{u} N west = none ∧
      seedTile.{u} N north = none ∧ seedTile.{u} N south = none := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [seedTile, eastPort, westPort, northPort, southPort, g]

theorem horizTile_ports (N : ℕ) (k : Fin N) :
    horizTile.{u} N k west = some (g N k.castSucc) ∧
      horizTile.{u} N k east = some (g N k.succ) ∧
        horizTile.{u} N k north = none ∧ horizTile.{u} N k south = none := by
  have hk := k.isLt
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [horizTile, typeAt_west, westPort, g]
    rw [dif_pos (by omega)]
    rfl
  · simp only [horizTile, typeAt_east, eastPort, g]
    rw [dif_pos (by omega)]
    rfl
  · simp [horizTile, northPort, show ¬ N + 1 ≤ k.val + 1 by omega]
  · simp [horizTile, southPort, show ¬ N + 2 ≤ k.val + 1 by omega]

theorem cornerTile_ports (N : ℕ) :
    cornerTile.{u} N west = some (g N (Fin.last N)) ∧
      cornerTile.{u} N north = some (uLabel N) ∧
        cornerTile.{u} N east = none ∧ cornerTile.{u} N south = none := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [cornerTile, typeAt_west, westPort, g]
    rw [dif_pos (by omega)]
    rfl
  · simp [cornerTile, northPort]
  · simp [cornerTile, eastPort]
  · simp [cornerTile, southPort]

theorem vertTile_ports (N : ℕ) :
    vertTile.{u} N south = some (uLabel N) ∧ vertTile.{u} N north = some (uLabel N) ∧
      vertTile.{u} N east = none ∧ vertTile.{u} N west = none := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [vertTile, southPort]
  · simp [vertTile, northPort]
  · simp [vertTile, eastPort]
  · simp [vertTile, westPort]

/-! ### Inventory -/

/-- Distinct ranks below `N+3` give distinct types (compare east and south ports). -/
theorem typeAt_injOn (N : ℕ) {r s : ℕ} (hr : r < N + 3) (hs : s < N + 3)
    (h : typeAt.{u} N r = typeAt.{u} N s) : r = s := by
  have he : eastPort.{u} N r = eastPort N s := by
    simpa using congrFun h east
  have hS : southPort.{u} N r = southPort N s := by
    simpa using congrFun h south
  have hW : westPort.{u} N r = westPort N s := by
    simpa using congrFun h west
  unfold eastPort at he
  unfold southPort at hS
  unfold westPort at hW
  split_ifs at he hS hW <;> simp_all <;> omega

/-- The inventory: the types of ranks `0, …, N+2`. -/
def tileSet (N : ℕ) : Finset (TileType 2 (GluePort (Label.{u} N))) :=
  (Finset.range (N + 3)).image (typeAt N)

theorem mem_tileSet_iff {N : ℕ} {t : TileType 2 (GluePort (Label.{u} N))} :
    t ∈ tileSet N ↔ ∃ r, typeAt N r = t := by
  unfold tileSet
  rw [Finset.mem_image]
  constructor
  · rintro ⟨r, _, hr⟩
    exact ⟨r, hr⟩
  · rintro ⟨r, rfl⟩
    by_cases hr : r < N + 3
    · exact ⟨r, Finset.mem_range.mpr hr, rfl⟩
    · exact ⟨N + 2, Finset.mem_range.mpr (by omega), typeAt_of_le (by omega) (by omega)⟩

theorem typeAt_mem_tileSet (N r : ℕ) : typeAt.{u} N r ∈ tileSet N :=
  mem_tileSet_iff.mpr ⟨r, rfl⟩

theorem tileSet_card (N : ℕ) : (tileSet.{u} N).card = N + 3 := by
  unfold tileSet
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro r hr s hs h
  exact typeAt_injOn N (Finset.mem_range.mp hr) (Finset.mem_range.mp hs) h

/-! ### Glue, seed, system -/

/-- Every label has strength one. -/
def gluePhysics (N : ℕ) : GluePhysics (Label.{u} N) := ⟨fun _ => 1⟩

/-- The singleton seed: the seed type at the origin. -/
def rawSeed (N : ℕ) : RawAssembly 2 (GluePort (Label.{u} N)) :=
  Configuration.empty.place Position.origin (seedTile N)

theorem rawSeed_support (N : ℕ) : (rawSeed.{u} N).support = {Position.origin} := by
  rw [rawSeed, Configuration.support_place]
  simp [Configuration.support, Configuration.empty]

theorem rawSeed_isAssembly (N : ℕ) : IsAssembly (rawSeed.{u} N) := by
  rw [IsAssembly, rawSeed_support]
  constructor
  · exact Set.singleton_nonempty _
  · intro p hp q hq
    simp only [Set.mem_singleton_iff] at hp hq
    subst p
    subst q
    exact Relation.ReflTransGen.refl

theorem rawSeed_usesOnly (N : ℕ) : UsesOnly (tileSet.{u} N) (rawSeed N) := by
  intro p candidate hcandidate
  by_cases hp : p = Position.origin
  · subst p
    simp only [rawSeed, Configuration.place, if_true] at hcandidate
    cases Option.some.inj hcandidate
    exact typeAt_mem_tileSet N 0
  · simp [rawSeed, Configuration.place, hp] at hcandidate

theorem rawSeed_stable (N : ℕ) (τ : ℕ) :
    Stable τ (gluePhysics.{u} N).interactionLaw (rawSeed N) := by
  intro side hcut
  rcases hcut with ⟨⟨p, hp, hpfalse⟩, ⟨q, hq, hqtrue⟩⟩
  rw [rawSeed_support] at hp hq
  simp only [Set.mem_singleton_iff] at hp hq
  subst p
  subst q
  rw [hpfalse] at hqtrue
  contradiction

/-- The flipped-L system `T_N`: `N+3` types, singleton seed, temperature one. -/
def system (N : ℕ) : System 2 (Label.{u} N) where
  glue := gluePhysics N
  tileSet := tileSet N
  seed := rawSeed N
  temperature := 1
  temperature_pos := Nat.one_pos
  seed_finite := by rw [rawSeed_support]; exact Set.finite_singleton _
  seed_isAssembly := rawSeed_isAssembly N
  seed_usesOnly := rawSeed_usesOnly N
  seed_stable := rawSeed_stable N 1

/-- W1: the seed is a finite legal assembly of the system (inventory, assembly,
stability at the system temperature). -/
theorem system_legal (N : ℕ) :
    (system.{u} N).seed.support.Finite ∧ (system.{u} N).IsLegalAssembly (system.{u} N).seed :=
  ⟨(system N).seed_finite, (system N).seed_usesOnly, (system N).seed_isAssembly,
    (system N).seed_stable⟩

/-- W1: temperature one. -/
theorem temperature_one (N : ℕ) : (system.{u} N).TemperatureOne := rfl

/-- W1: the seed is the single seed type at the origin. -/
theorem singleton_seed (N : ℕ) :
    (system.{u} N).seed = Configuration.empty.place Position.origin (seedTile N) ∧
      (system.{u} N).seed.support = {Position.origin} :=
  ⟨rfl, rawSeed_support N⟩

/-- W1: exactly `N+3` distinct inventory types. -/
theorem inventory_card (N : ℕ) : (system.{u} N).tileSet.card = N + 3 :=
  tileSet_card N

/-- W1: every label has strength one. -/
theorem strength_one (N : ℕ) (ℓ : Label.{u} N) : (system.{u} N).glue.strength ℓ = 1 := rfl

end FlippedL
end Witness
end Tile
