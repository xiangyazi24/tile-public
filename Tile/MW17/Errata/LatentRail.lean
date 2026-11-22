/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Checked 2026-11-11 (controller, realplane stage): 105 theorems, standard axioms.

File: Tile/MW17/Errata/LatentRail.lean
the source analysis repair of the source analysis; source dependencies at xiangyazi24/tile,
972752c66.

A fixed six-type, temperature-one family refutes the repaired-order,
shape-only version of MW17 Theorem 6.1 (ext. 1765-1768).
The finite seed and the target type of the representation depend on N.
The inventory, glue physics, and scale two do not.

All existing theorem statements are retained. The changes supply an explicit
finite enumeration of Role, prove tile injectivity through face projections,
expose inventory membership and vacancy before rewriting, and replace the
coordinate-dependent bond evaluations by direct arithmetic proofs.

); accepted unchanged.
-/
import Tile.MW17.Definitions.Def_MW17_shape
import Tile.MW17.Lemmas.Term
import Tile.ATAM.LocalInvariant
import Tile.ATAM.TerminalExtension
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace Tile.MW17.Errata.LatentRail

open Geometry ATAM Blocks

inductive Role
  | left
  | rail
  | corner
  | root
  | arm
  | vertical
  deriving DecidableEq

/-- Explicit finite enumeration; no deriving handler is required. -/
instance instFintypeRole : Fintype Role where
  elems := {Role.left, Role.rail, Role.corner, Role.root, Role.arm, Role.vertical}
  complete r := by cases r <;> simp

abbrev Label := Fin 4
abbrev SourceTile := TileType 2 (GluePort Label)

def point (x y : ℤ) : Position 2 := ![x, y]

@[simp] theorem point_x (x y : ℤ) : point x y 0 = x := rfl
@[simp] theorem point_y (x y : ℤ) : point x y 1 = y := rfl

theorem point_eq_iff (p : Position 2) (x y : ℤ) :
    p = point x y ↔ p 0 = x ∧ p 1 = y := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨hx, hy⟩
    funext i
    fin_cases i
    · exact hx
    · exact hy

theorem point_eta (p : Position 2) : point (p 0) (p 1) = p :=
  ((point_eq_iff p (p 0) (p 1)).mpr ⟨rfl, rfl⟩).symm

/-- The labels 0, 1, 2, 3 are respectively g, r, a, v. -/
def tile : Role → SourceTile
  | .left =>
      _root_.MW17.mkTile (some 1) (some 0) none none
  | .rail =>
      _root_.MW17.mkTile (some 2) (some 0) none (some 0)
  | .corner =>
      _root_.MW17.mkTile (some 3) none none (some 0)
  | .root =>
      _root_.MW17.mkTile none none (some 1) none
  | .arm =>
      _root_.MW17.mkTile none none (some 2) none
  | .vertical =>
      _root_.MW17.mkTile (some 3) none (some 3) none

def physics : GluePhysics Label := ⟨fun _ => 1⟩

noncomputable def inventory : Finset SourceTile := by
  classical
  exact Finset.univ.image tile

theorem tile_injective : Function.Injective tile := by
  intro a b h
  have hn := congrFun h _root_.MW17.north
  have hs := congrFun h _root_.MW17.south
  cases a <;> cases b <;>
    simp_all [tile, _root_.MW17.mkTile,
      _root_.MW17.north, _root_.MW17.south]

theorem mem_inventory (t : SourceTile) :
    t ∈ inventory ↔ ∃ r : Role, t = tile r := by
  classical
  change t ∈ (Finset.univ : Finset Role).image tile ↔
    ∃ r : Role, t = tile r
  constructor
  · intro ht
    obtain ⟨r, -, hr⟩ := Finset.mem_image.mp ht
    exact ⟨r, hr.symm⟩
  · rintro ⟨r, rfl⟩
    exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩

theorem inventory_card : inventory.card = 6 := by
  classical
  rw [inventory, Finset.card_image_of_injective _ tile_injective]
  change ({Role.left, Role.rail, Role.corner, Role.root,
    Role.arm, Role.vertical} : Finset Role).card = 6
  decide

noncomputable def base : System 2 Label := by
  classical
  exact {
    glue := physics
    tileSet := inventory
    seed := System.SingletonRoot.raw (point 0 0) (tile .left)
    temperature := 1
    temperature_pos := Nat.one_pos
    seed_finite := by
      rw [System.SingletonRoot.raw_support]
      exact Set.finite_singleton _
    seed_isAssembly := System.SingletonRoot.raw_isAssembly _ _
    seed_usesOnly := by
      intro p t ht
      by_cases hp : p = point 0 0
      · subst p
        rw [System.SingletonRoot.raw_root] at ht
        cases ht
        exact (mem_inventory _).mpr ⟨.left, rfl⟩
      · rw [System.SingletonRoot.raw_of_ne (tile .left) hp] at ht
        cases ht
    seed_stable := stable_one_of_bindingConnected
      (System.SingletonRoot.raw_bindingConnected _ _ _) }

theorem tile_mem (r : Role) : tile r ∈ base.tileSet :=
  (mem_inventory _).mpr ⟨r, rfl⟩

def SeedRole (N : ℕ) (p : Position 2) : Role → Prop
  | .left => p 0 = 0 ∧ p 1 = 0
  | .rail => p 1 = 0 ∧ 1 ≤ p 0 ∧ p 0 ≤ 2 * (N : ℤ) + 2
  | .corner => p 0 = 2 * (N : ℤ) + 3 ∧ p 1 = 0
  | .root => p 0 = 0 ∧ p 1 = 1
  | .arm => False
  | .vertical => False


/-! ## A finite legal seed built by attachments -/

def rowRaw (n : ℕ) : RawAssembly 2 (GluePort Label) := fun p =>
  if p = point 0 0 then some (tile .left)
  else if p 1 = 0 ∧ 1 ≤ p 0 ∧ p 0 ≤ (n : ℤ)
    then some (tile .rail) else none

theorem row_at_left (n : ℕ) :
    rowRaw n (point 0 0) = some (tile .left) := by
  simp [rowRaw]

theorem row_at_rail (n : ℕ) (x : ℤ) (hlo : 1 ≤ x)
    (hhi : x ≤ (n : ℤ)) :
    rowRaw n (point x 0) = some (tile .rail) := by
  have hne : point x 0 ≠ point 0 0 := by
    intro h
    have hx := congrFun h 0
    simp only [point_x] at hx
    omega
  simp [rowRaw, hne, hlo, hhi]

theorem row_free (n : ℕ) :
    rowRaw n (point ((n : ℤ) + 1) 0) = none := by
  have hne : point ((n : ℤ) + 1) 0 ≠ point 0 0 := by
    intro h
    have hx := congrFun h 0
    simp only [point_x] at hx
    omega
  have hb : ¬ (point ((n : ℤ) + 1) 0 1 = 0 ∧
      1 ≤ point ((n : ℤ) + 1) 0 0 ∧
      point ((n : ℤ) + 1) 0 0 ≤ (n : ℤ)) := by
    simp only [point_x, point_y]
    omega
  rw [rowRaw, if_neg hne, if_neg hb]

theorem row_parent (n : ℕ) :
    rowRaw n (point (n : ℤ) 0) =
      some (tile (if n = 0 then .left else .rail)) := by
  by_cases hn : n = 0
  · subst n
    simpa using row_at_left 0
  · rw [if_neg hn]
    exact row_at_rail n (n : ℤ) (by omega) (le_refl _)

theorem row_zero : rowRaw 0 =
    System.SingletonRoot.raw (point 0 0) (tile .left) := by
  funext p
  by_cases hp : p = point 0 0
  · subst p
    rw [row_at_left, System.SingletonRoot.raw_root]
  · rw [System.SingletonRoot.raw_of_ne _ hp]
    have hb : ¬ (p 1 = 0 ∧ 1 ≤ p 0 ∧ p 0 ≤ ((0 : ℕ) : ℤ)) := by
      omega
    rw [rowRaw, if_neg hp, if_neg hb]

theorem row_place (n : ℕ) :
    (rowRaw n).place (point ((n : ℤ) + 1) 0) (tile .rail) =
      rowRaw (n + 1) := by
  funext p
  by_cases hp : p = point ((n : ℤ) + 1) 0
  · subst p
    rw [Configuration.place_same]
    exact (row_at_rail (n + 1) ((n : ℤ) + 1) (by omega) (by omega)).symm
  · rw [Configuration.place_of_ne _ _ hp]
    by_cases ho : p = point 0 0
    · subst p
      rw [row_at_left, row_at_left]
    · have heq : (p 1 = 0 ∧ 1 ≤ p 0 ∧ p 0 ≤ (n : ℤ)) ↔
          (p 1 = 0 ∧ 1 ≤ p 0 ∧ p 0 ≤ ((n + 1 : ℕ) : ℤ)) := by
        constructor
        · intro h
          exact ⟨h.1, h.2.1, by omega⟩
        · intro h
          have hn : p 0 ≠ (n : ℤ) + 1 := by
            intro hx
            exact hp ((point_eq_iff p ((n : ℤ) + 1) 0).mpr ⟨hx, h.1⟩)
          exact ⟨h.1, h.2.1, by omega⟩
      simp only [rowRaw, if_neg ho, heq]

theorem row_finite (n : ℕ) : (rowRaw n).support.Finite := by
  induction n with
  | zero =>
      rw [row_zero, System.SingletonRoot.raw_support]
      exact Set.finite_singleton _
  | succ n ih =>
      rw [← row_place n, Configuration.support_place]
      exact ih.insert _

theorem row_route (n : ℕ) (r : Role) (hr : r = .rail ∨ r = .corner) :
    PositiveRouteStep base.glue.interactionLaw
      (point (n : ℤ) 0, tile (if n = 0 then .left else .rail))
      (point ((n : ℤ) + 1) 0, tile r) := by
  refine ⟨_root_.MW17.west, ?_, ?_⟩
  · funext i
    fin_cases i
    · change (-1 : ℤ) + ((n : ℤ) + 1) = (n : ℤ)
      omega
    · rfl
  · rcases hr with rfl | rfl
    · by_cases hn : n = 0
      · rw [if_pos hn]
        change (0 : ℕ) < 1
        exact Nat.zero_lt_succ 0
      · rw [if_neg hn]
        change (0 : ℕ) < 1
        exact Nat.zero_lt_succ 0
    · by_cases hn : n = 0
      · rw [if_pos hn]
        change (0 : ℕ) < 1
        exact Nat.zero_lt_succ 0
      · rw [if_neg hn]
        change (0 : ℕ) < 1
        exact Nat.zero_lt_succ 0

theorem exists_row_state (n : ℕ) : ∃ a : base.State, a.1 = rowRaw n := by
  induction n with
  | zero =>
      refine ⟨base.seedState, ?_⟩
      change System.SingletonRoot.raw (point 0 0) (tile .left) = rowRaw 0
      exact row_zero.symm
  | succ n ih =>
      obtain ⟨a, ha⟩ := ih
      have hatt : base.CanAttach a (point ((n : ℤ) + 1) 0) (tile .rail) := by
        apply System.CanAttach.of_positiveRouteStep base rfl a
          (parent := (point (n : ℤ) 0, tile (if n = 0 then .left else .rail)))
          (child := (point ((n : ℤ) + 1) 0, tile .rail))
        · rw [ha]
          exact row_parent n
        · exact tile_mem .rail
        · rw [ha]
          exact row_free n
        · exact row_route n .rail (Or.inl rfl)
      refine ⟨base.attachState a (point ((n : ℤ) + 1) 0) (tile .rail) hatt, ?_⟩
      rw [System.attachState_val, ha, row_place]

noncomputable def rowState (n : ℕ) : base.State :=
  Classical.choose (exists_row_state n)

theorem row_state_val (n : ℕ) : (rowState n).1 = rowRaw n :=
  Classical.choose_spec (exists_row_state n)

theorem attach_corner (n : ℕ) :
    base.CanAttach (rowState n) (point ((n : ℤ) + 1) 0) (tile .corner) := by
  apply System.CanAttach.of_positiveRouteStep base rfl (rowState n)
    (parent := (point (n : ℤ) 0, tile (if n = 0 then .left else .rail)))
    (child := (point ((n : ℤ) + 1) 0, tile .corner))
  · rw [row_state_val]
    exact row_parent n
  · exact tile_mem .corner
  · rw [row_state_val]
    exact row_free n
  · exact row_route n .corner (Or.inr rfl)

noncomputable def cappedState (n : ℕ) : base.State :=
  base.attachState (rowState n) (point ((n : ℤ) + 1) 0) (tile .corner)
    (attach_corner n)

theorem capped_state_val (n : ℕ) : (cappedState n).1 =
    (rowRaw n).place (point ((n : ℤ) + 1) 0) (tile .corner) := by
  simp only [cappedState, System.attachState_val, row_state_val]

theorem attach_root (n : ℕ) :
    base.CanAttach (cappedState n) (point 0 1) (tile .root) := by
  have hleft : point 0 0 ≠ point ((n : ℤ) + 1) 0 := by
    intro h
    have hx := congrFun h 0
    simp only [point_x] at hx
    omega
  have hroot : point 0 1 ≠ point ((n : ℤ) + 1) 0 := by
    intro h
    have hy := congrFun h 1
    simp only [point_y] at hy
    omega
  apply System.CanAttach.of_positiveRouteStep base rfl (cappedState n)
    (parent := (point 0 0, tile .left)) (child := (point 0 1, tile .root))
  · rw [capped_state_val, Configuration.place_of_ne _ _ hleft, row_at_left]
  · exact tile_mem .root
  · change (cappedState n).1 (point 0 1) = none
    rw [capped_state_val, Configuration.place_of_ne _ _ hroot]
    simp [rowRaw, point_eq_iff]
  · exact ⟨_root_.MW17.south, by decide, by decide⟩

noncomputable def fullSeedState (n : ℕ) : base.State :=
  base.attachState (cappedState n) (point 0 1) (tile .root) (attach_root n)

theorem full_seed_val (n : ℕ) : (fullSeedState n).1 =
    ((rowRaw n).place (point ((n : ℤ) + 1) 0) (tile .corner)).place
      (point 0 1) (tile .root) := by
  simp only [fullSeedState, System.attachState_val, capped_state_val]

theorem full_seed_finite (n : ℕ) : (fullSeedState n).1.support.Finite := by
  rw [full_seed_val, Configuration.support_place, Configuration.support_place]
  exact ((row_finite n).insert _).insert _

noncomputable def system (N : ℕ) : System 2 Label :=
  base.reseed (fullSeedState (2 * N + 2)) (full_seed_finite (2 * N + 2))

def seedRaw (N : ℕ) : RawAssembly 2 (GluePort Label) :=
  ((rowRaw (2 * N + 2)).place (point (2 * (N : ℤ) + 3) 0)
    (tile .corner)).place (point 0 1) (tile .root)

theorem system_seed (N : ℕ) : (system N).seed = seedRaw N := by
  change (fullSeedState (2 * N + 2)).1 = seedRaw N
  simpa [seedRaw, Nat.cast_add, Nat.cast_mul, add_assoc] using
    full_seed_val (2 * N + 2)

theorem system_physics (N : ℕ) : (system N).glue = physics := rfl

theorem system_inventory (N : ℕ) : (system N).tileSet = inventory := rfl

theorem system_temperature (N : ℕ) : (system N).TemperatureOne := rfl


theorem row_some (n : ℕ) (p : Position 2) (t : SourceTile) :
    rowRaw n p = some t ↔
      (p = point 0 0 ∧ t = tile .left) ∨
      (p 1 = 0 ∧ 1 ≤ p 0 ∧ p 0 ≤ (n : ℤ) ∧ t = tile .rail) := by
  constructor
  · intro h
    by_cases hp : p = point 0 0
    · have ht : some (tile .left) = some t := by
        simpa only [rowRaw, if_pos hp] using h
      exact Or.inl ⟨hp, (Option.some.inj ht).symm⟩
    · have hr : p 1 = 0 ∧ 1 ≤ p 0 ∧ p 0 ≤ (n : ℤ) := by
        by_contra hn
        rw [rowRaw, if_neg hp, if_neg hn] at h
        cases h
      have ht : some (tile .rail) = some t := by
        simpa only [rowRaw, if_neg hp, if_pos hr] using h
      exact Or.inr ⟨hr.1, hr.2.1, hr.2.2, (Option.some.inj ht).symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hy, hlo, hhi, rfl⟩)
    · exact row_at_left n
    · have hp : p ≠ point 0 0 := by
        intro h
        have hx := congrFun h 0
        simp only [point_x] at hx
        omega
      rw [rowRaw, if_neg hp, if_pos ⟨hy, hlo, hhi⟩]

theorem seed_at_left (N : ℕ) :
    (system N).seed (point 0 0) = some (tile .left) := by
  have hroot : point 0 0 ≠ point 0 1 := by decide
  have hcorner : point 0 0 ≠ point (2 * (N : ℤ) + 3) 0 := by
    intro h
    have hx := congrFun h 0
    simp only [point_x] at hx
    omega
  rw [system_seed, seedRaw, Configuration.place_of_ne _ _ hroot,
    Configuration.place_of_ne _ _ hcorner, row_at_left]

theorem seed_at_rail (N : ℕ) (x : ℤ)
    (hlo : 1 ≤ x) (hhi : x ≤ 2 * (N : ℤ) + 2) :
    (system N).seed (point x 0) = some (tile .rail) := by
  have hroot : point x 0 ≠ point 0 1 := by
    intro h
    have hy := congrFun h 1
    simp only [point_y] at hy
    omega
  have hcorner : point x 0 ≠ point (2 * (N : ℤ) + 3) 0 := by
    intro h
    have hx := congrFun h 0
    simp only [point_x] at hx
    omega
  rw [system_seed, seedRaw, Configuration.place_of_ne _ _ hroot,
    Configuration.place_of_ne _ _ hcorner]
  exact row_at_rail (2 * N + 2) x hlo (by
    simpa [Nat.cast_add, Nat.cast_mul] using hhi)

theorem seed_at_corner (N : ℕ) :
    (system N).seed (point (2 * (N : ℤ) + 3) 0) = some (tile .corner) := by
  have hroot : point (2 * (N : ℤ) + 3) 0 ≠ point 0 1 := by
    intro h
    have hy := congrFun h 1
    simp only [point_y] at hy
    omega
  rw [system_seed, seedRaw, Configuration.place_of_ne _ _ hroot,
    Configuration.place_same]

theorem seed_at_root (N : ℕ) :
    (system N).seed (point 0 1) = some (tile .root) := by
  rw [system_seed, seedRaw, Configuration.place_same]

theorem seed_some (N : ℕ) (p : Position 2) (t : SourceTile) :
    (system N).seed p = some t ↔
      ∃ r, t = tile r ∧ SeedRole N p r := by
  constructor
  · intro h
    by_cases hroot : p = point 0 1
    · subst p
      exact ⟨.root, (Configuration.value_unique (seed_at_root N) h).symm,
        rfl, rfl⟩
    · by_cases hcorner : p = point (2 * (N : ℤ) + 3) 0
      · subst p
        exact ⟨.corner, (Configuration.value_unique (seed_at_corner N) h).symm,
          rfl, rfl⟩
      · rw [system_seed, seedRaw, Configuration.place_of_ne _ _ hroot,
          Configuration.place_of_ne _ _ hcorner] at h
        rcases (row_some (2 * N + 2) p t).mp h with
          ⟨hp, ht⟩ | ⟨hy, hlo, hhi, ht⟩
        · exact ⟨.left, ht, (point_eq_iff p 0 0).mp hp⟩
        · refine ⟨.rail, ht, hy, hlo, ?_⟩
          simpa [Nat.cast_add, Nat.cast_mul] using hhi
  · rintro ⟨r, rfl, hp⟩
    cases r with
    | left =>
        have heq : p = point 0 0 := (point_eq_iff p 0 0).mpr hp
        rw [heq]
        exact seed_at_left N
    | rail =>
        have heq : p = point (p 0) 0 :=
          (point_eq_iff p (p 0) 0).mpr ⟨rfl, hp.1⟩
        calc
          (system N).seed p = (system N).seed (point (p 0) 0) :=
            congrArg (system N).seed heq
          _ = some (tile .rail) := seed_at_rail N (p 0) hp.2.1 hp.2.2
    | corner =>
        have heq : p = point (2 * (N : ℤ) + 3) 0 :=
          (point_eq_iff p (2 * (N : ℤ) + 3) 0).mpr hp
        rw [heq]
        exact seed_at_corner N
    | root =>
        have heq : p = point 0 1 := (point_eq_iff p 0 1).mpr hp
        rw [heq]
        exact seed_at_root N
    | arm => exact hp.elim
    | vertical => exact hp.elim


/-! ## Structural control of every source production -/

/-- The intended location of each of the six physical tile types. -/
def AllowedRole (N : ℕ) (p : Position 2) : Role → Prop
  | .left => p 0 = 0 ∧ p 1 = 0
  | .rail => p 1 = 0 ∧ 1 ≤ p 0 ∧ p 0 ≤ 2 * (N : ℤ) + 2
  | .corner => p 0 = 2 * (N : ℤ) + 3 ∧ p 1 = 0
  | .root => p 0 = 0 ∧ p 1 = 1
  | .arm => p 1 = 1 ∧ 1 ≤ p 0 ∧ p 0 ≤ 2 * (N : ℤ) + 2
  | .vertical => p 0 = 2 * (N : ℤ) + 3 ∧ 1 ≤ p 1

def below (p : Position 2) : Position 2 :=
  Position.translate _root_.MW17.south.step p

theorem east_neighbor (p : Position 2) :
    Position.translate _root_.MW17.east.step p = point (p 0 + 1) (p 1) := by
  funext i
  fin_cases i <;>
    simp [point, Position.translate, Direction.step, _root_.MW17.east,
      AxisSign.coefficient, add_comm]

theorem west_neighbor (p : Position 2) :
    Position.translate _root_.MW17.west.step p = point (p 0 - 1) (p 1) := by
  funext i
  fin_cases i <;>
    simp [point, Position.translate, Direction.step, _root_.MW17.west,
      AxisSign.coefficient, sub_eq_add_neg, add_comm]

theorem north_neighbor (p : Position 2) :
    Position.translate _root_.MW17.north.step p = point (p 0) (p 1 + 1) := by
  funext i
  fin_cases i <;>
    simp [point, Position.translate, Direction.step, _root_.MW17.north,
      AxisSign.coefficient, add_comm]

theorem south_neighbor (p : Position 2) :
    Position.translate _root_.MW17.south.step p = point (p 0) (p 1 - 1) := by
  funext i
  fin_cases i <;>
    simp [point, Position.translate, Direction.step, _root_.MW17.south,
      AxisSign.coefficient, sub_eq_add_neg, add_comm]

theorem below_north (p : Position 2) :
    below (Position.translate _root_.MW17.north.step p) = p := by
  funext i
  fin_cases i <;>
    simp [below, Position.translate, Direction.step, _root_.MW17.south,
      _root_.MW17.north, AxisSign.coefficient] <;> omega

/-- Exhaustive constructor proof for the six roles and four directions. -/
theorem positive_bond_cases :
    ∀ (a b : Role) (e : Direction 2),
      0 < bondStrength physics.interactionLaw (tile a) (tile b) e →
      (a = .left ∧ b = .rail ∧ e = _root_.MW17.east) ∨
      (a = .left ∧ b = .corner ∧ e = _root_.MW17.east) ∨
      (a = .rail ∧ b = .rail ∧ e = _root_.MW17.east) ∨
      (a = .rail ∧ b = .corner ∧ e = _root_.MW17.east) ∨
      (a = .rail ∧ b = .left ∧ e = _root_.MW17.west) ∨
      (a = .rail ∧ b = .rail ∧ e = _root_.MW17.west) ∨
      (a = .corner ∧ b = .left ∧ e = _root_.MW17.west) ∨
      (a = .corner ∧ b = .rail ∧ e = _root_.MW17.west) ∨
      (a = .left ∧ b = .root ∧ e = _root_.MW17.north) ∨
      (a = .rail ∧ b = .arm ∧ e = _root_.MW17.north) ∨
      (a = .corner ∧ b = .vertical ∧ e = _root_.MW17.north) ∨
      (a = .vertical ∧ b = .vertical ∧ e = _root_.MW17.north) ∨
      (a = .root ∧ b = .left ∧ e = _root_.MW17.south) ∨
      (a = .arm ∧ b = .rail ∧ e = _root_.MW17.south) ∨
      (a = .vertical ∧ b = .corner ∧ e = _root_.MW17.south) ∨
      (a = .vertical ∧ b = .vertical ∧ e = _root_.MW17.south) := by
  intro a b e
  rcases e with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;> cases a <;> cases b <;>
    simp [bondStrength, physics, GluePhysics.interactionLaw, GluePhysics.bond,
      tile, _root_.MW17.mkTile, Direction.opposite, AxisSign.opposite,
      _root_.MW17.east, _root_.MW17.west,
      _root_.MW17.north, _root_.MW17.south]

/-- The predecessor clause excludes inserting a new C below an old V. -/
def Occurrence (N : ℕ) (a : (system N).State) (p : Position 2) : Prop :=
  ∃ r, a.1 p = some (tile r) ∧ AllowedRole N p r ∧
    (r = .vertical → a.1 (below p) ≠ none)

theorem seedRole_allowed (N : ℕ) {p : Position 2} {r : Role}
    (h : SeedRole N p r) : AllowedRole N p r := by
  cases r <;> simp_all [SeedRole, AllowedRole]

theorem occurrence_mono (N : ℕ) {a b : (system N).State}
    (hab : Configuration.IsSubconfiguration a.1 b.1) :
    ∀ p, Occurrence N a p → Occurrence N b p := by
  rintro p ⟨r, hr, hsite, hbelow⟩
  refine ⟨r, hab p (tile r) hr, hsite, ?_⟩
  intro hv
  exact hab.support_mono (hbelow hv)

/-- Every fresh attachment is an A or an upward V extension. -/
theorem attachment_data (N : ℕ) (before : (system N).State)
    (p : Position 2) (t : SourceTile)
    (hseed : Configuration.IsSubconfiguration (system N).seed before.1)
    (hbefore : ∀ q, before.1 q ≠ none → Occurrence N before q)
    (hattach : (system N).CanAttach before p t) :
    ∃ r, t = tile r ∧ AllowedRole N p r ∧
      (r = .vertical → before.1 (below p) ≠ none) := by
  have hmem : t ∈ inventory := by
    simpa only [system_inventory] using hattach.1
  obtain ⟨r, rfl⟩ := (mem_inventory t).mp hmem
  have hpositive :
      0 < attachmentStrength (system N).glue.interactionLaw before.1 p (tile r) :=
    (system N).temperature_pos.trans_le hattach.2.2
  obtain ⟨e, he⟩ :=
    (attachmentStrength_pos_iff (system N).glue.interactionLaw
      before.1 p (tile r)).mp hpositive
  obtain ⟨u, hu⟩ := exists_neighbor_of_contribution_pos he
  have hoccupied : before.1 (Position.translate e.step p) ≠ none := by
    rw [hu]
    exact Option.some_ne_none _
  obtain ⟨s, hs, hsite, hbelow⟩ := hbefore _ hoccupied
  have hb : 0 < bondStrength physics.interactionLaw (tile r) (tile s) e := by
    have hb' : 0 < bondStrength (system N).glue.interactionLaw
        (tile r) (tile s) e := by
      simpa only [SupportingSide, contribution, hs] using he
    simpa only [system_physics] using hb'
  have hfree : before.1 p = none := hattach.2.1
  have hnotseed : ∀ s, ¬ SeedRole N p s := by
    intro s hsite
    have hp := hseed p (tile s)
      ((seed_some N p (tile s)).mpr ⟨s, rfl, hsite⟩)
    rw [hfree] at hp
    cases hp
  have hnotrow : ¬ (p 1 = 0 ∧ 0 ≤ p 0 ∧ p 0 ≤ 2 * (N : ℤ) + 3) := by
    rintro ⟨hy, hlo, hhi⟩
    by_cases hz : p 0 = 0
    · exact hnotseed .left ⟨hz, hy⟩
    · by_cases hc : p 0 = 2 * (N : ℤ) + 3
      · exact hnotseed .corner ⟨hc, hy⟩
      · exact hnotseed .rail ⟨hy, by omega, by omega⟩
  rcases positive_bond_cases r s e hb with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩
  all_goals
    simp only [AllowedRole, east_neighbor, west_neighbor,
      north_neighbor, south_neighbor, point_x, point_y] at hsite
  all_goals try
    exact (hnotrow ⟨by omega, by omega, by omega⟩).elim
  · have hocc := hbelow rfl
    rw [below_north] at hocc
    exact (hocc hfree).elim
  · have hocc := hbelow rfl
    rw [below_north] at hocc
    exact (hocc hfree).elim
  · exact (hnotseed .root ⟨by omega, by omega⟩).elim
  · refine ⟨.arm, rfl, ⟨by omega, by omega, by omega⟩, ?_⟩
    intro hv
    cases hv
  · refine ⟨.vertical, rfl, ⟨by omega, by omega⟩, ?_⟩
    intro _
    change before.1 (Position.translate _root_.MW17.south.step p) ≠ none
    rw [hs]
    exact Option.some_ne_none _
  · refine ⟨.vertical, rfl, ⟨by omega, by omega⟩, ?_⟩
    intro _
    change before.1 (Position.translate _root_.MW17.south.step p) ≠ none
    rw [hs]
    exact Option.some_ne_none _


/-- The predecessor certificate survives finite and omega production. -/
theorem producible_occurrence (N : ℕ) {a : (system N).State}
    (ha : (system N).Producible a) :
    ∀ p, a.1 p ≠ none → Occurrence N a p := by
  refine System.producible_state_invariant
    (S := system N) (Q := Occurrence N) ?_ ?_ ?_ ha
  · intro before after hsub p hp
    exact occurrence_mono N hsub p hp
  · intro p hp
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hp
    obtain ⟨r, htr, hr⟩ := (seed_some N p t).mp ht
    refine ⟨r, ht.trans (congrArg some htr), seedRole_allowed N hr, ?_⟩
    intro hv
    subst r
    exact hr.elim
  · intro before after p t hrun hstep hattach hplaced ih
    obtain ⟨r, htr, hsite, hbelow⟩ :=
      attachment_data N before p t (hrun.isSubconfiguration (system N)) ih hattach
    refine ⟨r, hplaced.trans (congrArg some htr), hsite, ?_⟩
    intro hv
    exact (hstep.isSubconfiguration (system N)).support_mono (hbelow hv)

/-- No unexpected physical tile or physical location can occur. -/
theorem producible_role (N : ℕ) {a : (system N).State}
    (ha : (system N).Producible a) {p : Position 2} {t : SourceTile}
    (hvalue : a.1 p = some t) :
    ∃ r, t = tile r ∧ AllowedRole N p r := by
  have hocc : a.1 p ≠ none := by
    rw [hvalue]
    exact Option.some_ne_none _
  obtain ⟨r, hr, hsite, -⟩ := producible_occurrence N ha p hocc
  exact ⟨r, Option.some.inj (hvalue.symm.trans hr), hsite⟩

theorem allowed_role_unique (N : ℕ) {p : Position 2} {r s : Role}
    (hr : AllowedRole N p r) (hs : AllowedRole N p s) : r = s := by
  cases r <;> cases s <;> simp_all [AllowedRole] <;> omega

private theorem terminal_fill (N : ℕ) {a : (system N).State}
    (ha : (system N).Producible a) (hterminal : (system N).Terminal a)
    {p : Position 2} {r : Role} (hsite : AllowedRole N p r)
    (hattach : a.1 p = none → (system N).CanAttach a p (tile r)) :
    a.1 p = some (tile r) := by
  cases hvalue : a.1 p with
  | none =>
      exact ((System.terminal_iff_no_canAttach (system N) a).mp
        hterminal p (tile r) (hattach hvalue)).elim
  | some t =>
      obtain ⟨s, hts, hs⟩ := producible_role N ha hvalue
      have hsr : s = r := allowed_role_unique N hs hsite
      subst s
      simpa only [hvalue, hts]

/-- A terminal source fills every upward-facing arm socket. -/
theorem terminal_arm (N : ℕ) {a : (system N).State}
    (ha : (system N).Producible a) (hterminal : (system N).Terminal a)
    (x : ℤ) (hlo : 1 ≤ x) (hhi : x ≤ 2 * (N : ℤ) + 2) :
    a.1 (point x 1) = some (tile .arm) := by
  refine terminal_fill N ha hterminal ⟨rfl, hlo, hhi⟩ ?_
  intro hfree
  apply System.CanAttach.of_positiveRouteStep (system N) (system_temperature N) a
    (parent := (point x 0, tile .rail))
    (child := (point x 1, tile .arm))
  · exact System.Produces.isSubconfiguration (system N) ha _ _
      (seed_at_rail N x hlo hhi)
  · rw [system_inventory]
    exact (mem_inventory _).mpr ⟨.arm, rfl⟩
  · exact hfree
  · refine ⟨_root_.MW17.south, ?_, ?_⟩
    · simp only [south_neighbor, point_x, point_y, sub_self]
    · rw [system_physics]
      change (0 : ℕ) < 1
      exact Nat.zero_lt_succ 0

private theorem terminal_vertical_step (N : ℕ) {a : (system N).State}
    (ha : (system N).Producible a) (hterminal : (system N).Terminal a)
    (y : ℤ) (hy : 1 ≤ y) (r : Role)
    (hparent : a.1 (point (2 * (N : ℤ) + 3) (y - 1)) = some (tile r))
    (hbond : 0 < bondStrength physics.interactionLaw
      (tile .vertical) (tile r) _root_.MW17.south) :
    a.1 (point (2 * (N : ℤ) + 3) y) = some (tile .vertical) := by
  refine terminal_fill N ha hterminal ⟨rfl, hy⟩ ?_
  intro hfree
  apply System.CanAttach.of_positiveRouteStep (system N) (system_temperature N) a
    (parent := (point (2 * (N : ℤ) + 3) (y - 1), tile r))
    (child := (point (2 * (N : ℤ) + 3) y, tile .vertical))
  · exact hparent
  · rw [system_inventory]
    exact (mem_inventory _).mpr ⟨.vertical, rfl⟩
  · exact hfree
  · exact ⟨_root_.MW17.south,
      by simp only [south_neighbor, point_x, point_y],
      by simpa only [system_physics] using hbond⟩

private theorem terminal_vertical_nat (N : ℕ) {a : (system N).State}
    (ha : (system N).Producible a) (hterminal : (system N).Terminal a)
    (k : ℕ) :
    a.1 (point (2 * (N : ℤ) + 3) ((k : ℤ) + 1)) = some (tile .vertical) := by
  induction k with
  | zero =>
      apply terminal_vertical_step N ha hterminal 1 (by omega) .corner
      · simpa using
          (System.Produces.isSubconfiguration (system N) ha _ _ (seed_at_corner N))
      · change (0 : ℕ) < 1
        exact Nat.zero_lt_succ 0
  | succ k ih =>
      apply terminal_vertical_step N ha hterminal
        (((Nat.succ k : ℕ) : ℤ) + 1) (by omega) .vertical
      · have hy : (((Nat.succ k : ℕ) : ℤ) + 1) - 1 = (k : ℤ) + 1 := by
          omega
        simpa only [hy] using ih
      · change (0 : ℕ) < 1
        exact Nat.zero_lt_succ 0

/-- Terminality forces the entire infinite ray. -/
theorem terminal_vertical (N : ℕ) {a : (system N).State}
    (ha : (system N).Producible a) (hterminal : (system N).Terminal a)
    (y : ℤ) (hy : 1 ≤ y) :
    a.1 (point (2 * (N : ℤ) + 3) y) = some (tile .vertical) := by
  have hcast : (((y - 1).toNat : ℕ) : ℤ) + 1 = y := by omega
  simpa only [hcast] using terminal_vertical_nat N ha hterminal (y - 1).toNat

theorem exists_source_terminal (N : ℕ) :
    ∃ a : (system N).State, (system N).Producible a ∧ (system N).Terminal a :=
  (system N).exists_terminalExtension (system N).seedState


/-- Every intended typed site occurs in every producible terminal state. -/
theorem terminal_role (N : ℕ) {a : (system N).State}
    (ha : (system N).Producible a) (hterminal : (system N).Terminal a)
    {p : Position 2} {r : Role} (hsite : AllowedRole N p r) :
    a.1 p = some (tile r) := by
  have hseed := System.Produces.isSubconfiguration (system N) ha
  cases r with
  | left =>
      exact hseed p (tile .left)
        ((seed_some N p (tile .left)).mpr ⟨.left, rfl, hsite⟩)
  | rail =>
      exact hseed p (tile .rail)
        ((seed_some N p (tile .rail)).mpr ⟨.rail, rfl, hsite⟩)
  | corner =>
      exact hseed p (tile .corner)
        ((seed_some N p (tile .corner)).mpr ⟨.corner, rfl, hsite⟩)
  | root =>
      exact hseed p (tile .root)
        ((seed_some N p (tile .root)).mpr ⟨.root, rfl, hsite⟩)
  | arm =>
      change p 1 = 1 ∧ 1 ≤ p 0 ∧ p 0 ≤ 2 * (N : ℤ) + 2 at hsite
      have hp : p = point (p 0) 1 :=
        (point_eq_iff p (p 0) 1).mpr ⟨rfl, hsite.1⟩
      rw [hp]
      exact terminal_arm N ha hterminal (p 0) hsite.2.1 hsite.2.2
  | vertical =>
      change p 0 = 2 * (N : ℤ) + 3 ∧ 1 ≤ p 1 at hsite
      have hp : p = point (2 * (N : ℤ) + 3) (p 1) :=
        (point_eq_iff p (2 * (N : ℤ) + 3) (p 1)).mpr ⟨hsite.1, rfl⟩
      rw [hp]
      exact terminal_vertical N ha hterminal (p 1) hsite.2

theorem terminal_role_iff (N : ℕ) {a : (system N).State}
    (ha : (system N).Producible a) (hterminal : (system N).Terminal a)
    (p : Position 2) (r : Role) :
    a.1 p = some (tile r) ↔ AllowedRole N p r := by
  constructor
  · intro hp
    obtain ⟨s, hs, hsite⟩ := producible_role N ha hp
    have hrs : r = s := tile_injective hs
    simpa only [hrs] using hsite
  · exact terminal_role N ha hterminal

/-- Once all intended sites are filled, the bond table leaves no fresh placement. -/
theorem terminal_of_complete (N : ℕ) {a : (system N).State}
    (ha : (system N).Producible a)
    (hfull : ∀ p r, AllowedRole N p r → a.1 p = some (tile r)) :
    (system N).Terminal a := by
  apply (System.terminal_iff_no_canAttach (system N) a).mpr
  intro p t hattach
  obtain ⟨r, -, hsite, -⟩ := attachment_data N a p t
    (System.Produces.isSubconfiguration (system N) ha)
    (producible_occurrence N ha) hattach
  have hp := hfull p r hsite
  have hfree : a.1 p = none := hattach.2.1
  rw [hfree] at hp
  cases hp

theorem terminal_iff_complete (N : ℕ) {a : (system N).State}
    (ha : (system N).Producible a) :
    (system N).Terminal a ↔
      ∀ p r, AllowedRole N p r → a.1 p = some (tile r) := by
  constructor
  · intro hterminal p r hsite
    exact terminal_role N ha hterminal hsite
  · exact terminal_of_complete N ha

/-- Uniqueness includes physical tile values, without enumerating states. -/
theorem source_terminal_unique (N : ℕ) {a b : (system N).State}
    (ha : (system N).Producible a) (haterminal : (system N).Terminal a)
    (hb : (system N).Producible b) (hbterminal : (system N).Terminal b) :
    a = b := by
  apply Subtype.ext
  apply Configuration.IsSubconfiguration.antisymm
  · intro p t hp
    obtain ⟨r, rfl, hsite⟩ := producible_role N ha hp
    exact terminal_role N hb hbterminal hsite
  · intro p t hp
    obtain ⟨r, rfl, hsite⟩ := producible_role N hb hp
    exact terminal_role N ha haterminal hsite


/-! ## A persistent scale-two marker decoder -/

noncomputable def markerRepresentation {A B : Type*}
    (visible : A → Prop) (target : B) : Representation 2 2 2 A B := by
  classical
  exact {
    decode := fun c => if ∃ r t, visible t ∧ c r = some t
      then some target else none
    valid := by
      intro small large value hsub hdecode
      by_cases hm : ∃ r t, visible t ∧ small r = some t
      · obtain ⟨r, t, ht, hr⟩ := hm
        have hl : ∃ r t, visible t ∧ large r = some t :=
          ⟨r, t, ht, hsub r t hr⟩
        simpa only [if_pos (show ∃ r t, visible t ∧ small r = some t
          from ⟨r, t, ht, hr⟩), if_pos hl] using hdecode
      · rw [if_neg hm] at hdecode
        cases hdecode }

theorem marker_support_iff {A B : Type*}
    (visible : A → Prop) (target : B)
    (c : Configuration (Position 2) A) (q : Position 2) :
    q ∈ ((markerRepresentation visible target).represented
      (SliceEmbedding.sameDimension 2) c).support ↔
      ∃ p t, blockIndex 2 p = q ∧ visible t ∧ c p = some t := by
  classical
  change (if ∃ r t, visible t ∧ c (cellOf 2 q r) = some t
    then some target else none) ≠ none ↔ _
  constructor
  · intro h
    have hm : ∃ r t, visible t ∧ c (cellOf 2 q r) = some t := by
      by_contra hn
      exact h (if_neg hn)
    obtain ⟨r, t, ht, hr⟩ := hm
    exact ⟨cellOf 2 q r, t, blockIndex_cellOf 2 q r, ht, hr⟩
  · rintro ⟨p, t, hb, ht, hp⟩
    have hm : ∃ r t, visible t ∧ c (cellOf 2 q r) = some t := by
      refine ⟨offset 2 p, t, ht, ?_⟩
      rw [← hb, cellOf_address]
      exact hp
    rw [if_pos hm]
    exact Option.some_ne_none target

def markerSites (N : ℕ) (p : Position 2) : Prop :=
  (p 1 = 1 ∧ 0 ≤ p 0 ∧ p 0 ≤ 2 * (N : ℤ) + 2) ∨
    (p 0 = 2 * (N : ℤ) + 3 ∧ 1 ≤ p 1)

theorem marker_block_image (N : ℕ) (q : Position 2) :
    (∃ p, markerSites N p ∧ blockIndex 2 p = q) ↔
      q ∈ _root_.MW17.FlippedL.shape N := by
  constructor
  · rintro ⟨p, hp, hb⟩
    have hx := congrFun hb 0
    have hy := congrFun hb 1
    change p 0 / 2 = q 0 at hx
    change p 1 / 2 = q 1 at hy
    change (q 1 = 0 ∧ 0 ≤ q 0 ∧ q 0 ≤ (N : ℤ) + 1) ∨
      (q 0 = (N : ℤ) + 1 ∧ 0 ≤ q 1)
    rcases hp with ⟨hrow, hlo, hhi⟩ | ⟨hcol, hup⟩
    · exact Or.inl ⟨by omega, by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  · intro hq
    change (q 1 = 0 ∧ 0 ≤ q 0 ∧ q 0 ≤ (N : ℤ) + 1) ∨
      (q 0 = (N : ℤ) + 1 ∧ 0 ≤ q 1) at hq
    rcases hq with ⟨hrow, hlo, hhi⟩ | ⟨hcol, hup⟩
    · refine ⟨point (2 * q 0) 1, Or.inl ⟨rfl, ?_, ?_⟩, ?_⟩
      · change 0 ≤ 2 * q 0
        omega
      · change 2 * q 0 ≤ 2 * (N : ℤ) + 2
        omega
      · funext i
        fin_cases i
        · change (2 * q 0) / 2 = q 0
          omega
        · change (1 : ℤ) / 2 = q 1
          omega
    · refine ⟨point (2 * (N : ℤ) + 3) (2 * q 1 + 1),
        Or.inr ⟨rfl, ?_⟩, ?_⟩
      · change 1 ≤ 2 * q 1 + 1
        omega
      · funext i
        fin_cases i
        · change (2 * (N : ℤ) + 3) / 2 = q 0
          omega
        · change (2 * q 1 + 1) / 2 = q 1
          omega

theorem marker_seed_support {A B : Type*}
    (visible : A → Prop) (target : B)
    (seed : Configuration (Position 2) A)
    (hseed : ∀ p, (∃ t, visible t ∧ seed p = some t) ↔
      p = point 0 1) :
    ((markerRepresentation visible target).represented
      (SliceEmbedding.sameDimension 2) seed).support =
      {Position.origin} := by
  have horigin : blockIndex 2 (point 0 1) = Position.origin := by
    funext i
    fin_cases i <;> rfl
  ext q
  rw [marker_support_iff]
  constructor
  · rintro ⟨p, t, hb, ht, hp⟩
    have heq : p = point 0 1 := (hseed p).mp ⟨t, ht, hp⟩
    change q = Position.origin
    rw [heq, horigin] at hb
    exact hb.symm
  · intro hq
    have hqo : q = Position.origin := hq
    obtain ⟨t, ht, hp⟩ := (hseed (point 0 1)).mpr rfl
    exact ⟨point 0 1, t, horigin.trans hqo.symm, ht, hp⟩

theorem marker_terminal_support {A B : Type*}
    (visible : A → Prop) (target : B) (N : ℕ)
    (c : Configuration (Position 2) A)
    (hmarkers : ∀ p, (∃ t, visible t ∧ c p = some t) ↔
      markerSites N p) :
    ((markerRepresentation visible target).represented
      (SliceEmbedding.sameDimension 2) c).support =
      _root_.MW17.FlippedL.shape N := by
  ext q
  rw [marker_support_iff, ← marker_block_image N q]
  constructor
  · rintro ⟨p, t, hb, ht, hp⟩
    exact ⟨p, (hmarkers p).mp ⟨t, ht, hp⟩, hb⟩
  · rintro ⟨p, hp, hb⟩
    obtain ⟨t, ht, hc⟩ := (hmarkers p).mpr hp
    exact ⟨p, t, hb, ht, hc⟩


/-! ## The existing flipped-L target has exactly one terminal support -/

theorem target_shape_iff_lpos (N : ℕ) (p : Position 2) :
    p ∈ _root_.MW17.FlippedL.shape N ↔
      ∃ n : ℕ, p = _root_.MW17.FlippedL.lpos N n := by
  constructor
  · intro hp
    change
      (p 1 = 0 ∧ 0 ≤ p 0 ∧ p 0 ≤ (N : ℤ) + 1) ∨
        (p 0 = (N : ℤ) + 1 ∧ 0 ≤ p 1) at hp
    rcases hp with ⟨hy, hxlo, hxhi⟩ | ⟨hx, hylo⟩
    · refine ⟨(p 0).toNat, _root_.MW17.FlippedL.eq_lpos_of N ?_⟩
      exact Or.inl ⟨by omega, by omega, hy⟩
    · by_cases hy : p 1 = 0
      · refine ⟨N + 1, _root_.MW17.FlippedL.eq_lpos_of N ?_⟩
        exact Or.inl ⟨le_rfl, by omega, hy⟩
      · refine ⟨N + 1 + (p 1).toNat,
          _root_.MW17.FlippedL.eq_lpos_of N ?_⟩
        refine Or.inr ⟨by omega, hx, ?_⟩
        push_cast
        omega
  · rintro ⟨n, rfl⟩
    change
      (_root_.MW17.FlippedL.lpos N n 1 = 0 ∧
        0 ≤ _root_.MW17.FlippedL.lpos N n 0 ∧
        _root_.MW17.FlippedL.lpos N n 0 ≤ (N : ℤ) + 1) ∨
      (_root_.MW17.FlippedL.lpos N n 0 = (N : ℤ) + 1 ∧
        0 ≤ _root_.MW17.FlippedL.lpos N n 1)
    rcases _root_.MW17.FlippedL.lpos_coords N n with
      ⟨hn, hx, hy⟩ | ⟨hn, hx, hy⟩
    · exact Or.inl ⟨hy, by omega, by omega⟩
    · exact Or.inr ⟨hx, by omega⟩

theorem target_terminal_support (N : ℕ)
    {a : (_root_.MW17.FlippedL.system.{0} N).State}
    (ha : (_root_.MW17.FlippedL.system.{0} N).Producible a)
    (ht : (_root_.MW17.FlippedL.system.{0} N).Terminal a) :
    a.1.support = _root_.MW17.FlippedL.shape N := by
  apply Set.ext
  intro p
  constructor
  · intro hp
    obtain ⟨t, htile⟩ := Option.ne_none_iff_exists'.mp hp
    obtain ⟨n, hn, -, -⟩ :=
      _root_.MW17.FlippedL.tinv_of_producible N ha p t htile
    exact (target_shape_iff_lpos N p).mpr ⟨n, hn⟩
  · intro hp
    obtain ⟨n, rfl⟩ := (target_shape_iff_lpos N p).mp hp
    exact _root_.MW17.FlippedL.terminal_full_all N ha ht n

theorem target_terminal_shapes (N : ℕ) :
    _root_.MW17.TargetTerminalShapes.{0} N =
      {_root_.MW17.FlippedL.shape N} := by
  apply Set.ext
  intro D
  constructor
  · rintro ⟨a, ha, ht, hD⟩
    apply Set.mem_singleton_iff.mpr
    exact hD.symm.trans (target_terminal_support N ha ht)
  · intro hD
    have hDeq : D = _root_.MW17.FlippedL.shape N :=
      Set.mem_singleton_iff.mp hD
    subst D
    obtain ⟨a, ha, ht⟩ :=
      (_root_.MW17.FlippedL.system.{0} N).exists_terminalExtension
        (_root_.MW17.FlippedL.system.{0} N).seedState
    exact ⟨a, ha, ht, target_terminal_support N ha ht⟩


/-! ## Instantiating the decoder and comparing sets of terminal supports -/

def VisibleTile (t : SourceTile) : Prop :=
  t = tile .root ∨ t = tile .arm ∨ t = tile .vertical

noncomputable def representation (N : ℕ) :
    Representation 2 2 2 SourceTile
      (TileType 2 (GluePort (_root_.MW17.FlippedL.Label.{0} N))) :=
  markerRepresentation VisibleTile (_root_.MW17.FlippedL.seedTile.{0} N)

theorem seed_markers (N : ℕ) (p : Position 2) :
    (∃ t, VisibleTile t ∧ (system N).seed p = some t) ↔ p = point 0 1 := by
  constructor
  · rintro ⟨t, hvis, ht⟩
    obtain ⟨r, rfl, hr⟩ := (seed_some N p t).mp ht
    rcases hvis with heq | heq | heq
    · have hrroot : r = .root := tile_injective heq
      subst r
      exact (point_eq_iff p 0 1).mpr hr
    · have hrarm : r = .arm := tile_injective heq
      subst r
      exact False.elim hr
    · have hrvertical : r = .vertical := tile_injective heq
      subst r
      exact False.elim hr
  · rintro rfl
    exact ⟨tile .root, Or.inl rfl, seed_at_root N⟩

theorem terminal_markers (N : ℕ) {a : (system N).State}
    (ha : (system N).Producible a) (ht : (system N).Terminal a)
    (p : Position 2) :
    (∃ t, VisibleTile t ∧ a.1 p = some t) ↔ markerSites N p := by
  constructor
  · rintro ⟨t, hvis, hp⟩
    rcases hvis with rfl | rfl | rfl
    · have hs := (terminal_role_iff N ha ht p .root).mp hp
      change p 0 = 0 ∧ p 1 = 1 at hs
      exact Or.inl ⟨hs.2, by omega, by omega⟩
    · have hs := (terminal_role_iff N ha ht p .arm).mp hp
      change p 1 = 1 ∧ 1 ≤ p 0 ∧ p 0 ≤ 2 * (N : ℤ) + 2 at hs
      exact Or.inl ⟨hs.1, by omega, hs.2.2⟩
    · have hs := (terminal_role_iff N ha ht p .vertical).mp hp
      exact Or.inr hs
  · rintro (⟨hy, hlo, hhi⟩ | ⟨hx, hy⟩)
    · by_cases hx : p 0 = 0
      · refine ⟨tile .root, Or.inl rfl, ?_⟩
        exact terminal_role N ha ht ⟨hx, hy⟩
      · refine ⟨tile .arm, Or.inr (Or.inl rfl), ?_⟩
        exact terminal_role N ha ht ⟨hy, by omega, hhi⟩
    · refine ⟨tile .vertical, Or.inr (Or.inr rfl), ?_⟩
      exact terminal_role N ha ht ⟨hx, hy⟩

theorem seed_shape_matches (N : ℕ) :
    _root_.MW17.SeedShapeMatches (system N) N 2 (representation N) := by
  change ((representation N).represented (SliceEmbedding.sameDimension 2)
    (system N).seed).support = (_root_.MW17.FlippedL.seed.{0} N).support
  calc
    _ = {Position.origin} :=
      marker_seed_support VisibleTile (_root_.MW17.FlippedL.seedTile.{0} N)
        (system N).seed (seed_markers N)
    _ = (_root_.MW17.FlippedL.seed.{0} N).support :=
      (System.SingletonRoot.raw_support Position.origin
        (_root_.MW17.FlippedL.seedTile.{0} N)).symm

theorem represented_terminal_support (N : ℕ) {a : (system N).State}
    (ha : (system N).Producible a) (ht : (system N).Terminal a) :
    ((representation N).represented (SliceEmbedding.sameDimension 2) a.1).support =
      _root_.MW17.FlippedL.shape N :=
  marker_terminal_support VisibleTile (_root_.MW17.FlippedL.seedTile.{0} N)
    N a.1 (terminal_markers N ha ht)

theorem represented_terminal_shapes (N : ℕ) :
    _root_.MW17.RepresentedTerminalShapes (system N) N 2 (representation N) =
      {_root_.MW17.FlippedL.shape N} := by
  apply Set.ext
  intro D
  constructor
  · rintro ⟨a, ha, ht, hD⟩
    apply Set.mem_singleton_iff.mpr
    exact hD.symm.trans (represented_terminal_support N ha ht)
  · intro hD
    have hDeq : D = _root_.MW17.FlippedL.shape N :=
      Set.mem_singleton_iff.mp hD
    subst D
    obtain ⟨a, ha, ht⟩ := exists_source_terminal N
    exact ⟨a, ha, ht, represented_terminal_support N ha ht⟩

theorem equivalent_terminal_shapes (N : ℕ) :
    _root_.MW17.EquivalentTerminalShapes (system N) N 2 (representation N) := by
  unfold _root_.MW17.EquivalentTerminalShapes
  rw [represented_terminal_shapes, target_terminal_shapes]

/-- The exact repaired-order, shape-only counterexample requested in the source analysis. -/
theorem printed_thm_6_1_shape_only_false :
    ∃ (Label : Type) (_ : DecidableEq Label)
      (U : Finset (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))),
      ∀ N : ℕ, ∃ (S : Tile.ATAM.System 2 Label)
        (R : Tile.Blocks.Representation 2 2 2
          (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
          (Tile.ATAM.TileType 2
            (Tile.ATAM.GluePort (_root_.MW17.FlippedL.Label.{0} N)))),
        S.tileSet = U ∧ S.TemperatureOne ∧
          _root_.MW17.SeedShapeMatches S N 2 R ∧
          _root_.MW17.EquivalentTerminalShapes S N 2 R := by
  refine ⟨Label, inferInstance, inventory, ?_⟩
  intro N
  exact ⟨system N, representation N, system_inventory N, system_temperature N,
    seed_shape_matches N, equivalent_terminal_shapes N⟩

end Tile.MW17.Errata.LatentRail
