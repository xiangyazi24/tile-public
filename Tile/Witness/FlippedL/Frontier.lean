/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Witness.FlippedL.Table
import Tile.ATAM.Terminal

/-!
# The flipped-L witness: canonical states and their one-site frontier

Plan §7.10 row `Witness/FlippedL/Frontier` (contract: *structural horizontal, corner and
vertical stages*; K18: no `decide`/`fin_cases` over the inventory), node W2.
Paper proof: F r01 §4.2 (W5 there), P r07 C2.2, D r08 C4.

The canonical cell of rank `r` is `pos N r`: `(r, 0)` for `r ≤ N+1` and `(N+1, r-N-1)`
above.  `K_n = canonical N n` places the type of rank `r` (`typeAt N r`) at `pos N r` for
every `r ≤ n`; so `K_0` is the seed and `K_n` is the state after `n` nonseed canonical
additions (`N` horizontal tiles, then the corner, then the vertical ray).

Frontier argument (structural in `N` and `n`).  A temperature-one attachment of `t` at a
vacant `v` needs an occupied neighbour `pos N r` (`r ≤ n`) in some direction whose two
abutting ports carry one common label (`supportingSide_exposes`).  The port functions of
`Table` give four arithmetic cases (`neighbor_cases`): through an east or north port the
match forces `v = pos N (r+1)` and `t = typeAt N (r+1)`; through a west or south port it
forces `v = pos N (r-1)`, which is occupied.  Vacancy of `pos N (r+1)` forces `r = n`.
No inventory enumeration is used.

## Exported declarations (plan §7.10 row `Witness/FlippedL/Frontier`)

* `Tile.Witness.FlippedL.pos` (+ `pos_of_le`, `pos_of_lt`, `pos_zero`, `pos_injective`,
  `pos_east`, `pos_west`, `pos_north`, `pos_south`) — canonical cells [W2 support].
* `Tile.Witness.FlippedL.neighbor_cases` — port matching against a ranked type [W2].
* `Tile.Witness.FlippedL.supportingSide_exposes`, `supportingSide_of_match`,
  `canAttach_iff` — temperature-one attachment unpacked [W2 support].
* `Tile.Witness.FlippedL.rawPrefix` (+ `rawPrefix_eq_some_iff`, `rawPrefix_pos`,
  `rawPrefix_pos_eq_none`, `rawPrefix_legal`) — raw canonical prefixes [W2].
* `Tile.Witness.FlippedL.canonical` (+ `canonical_val`) — the legal states `K_n` [W2].
* `Tile.Witness.FlippedL.canAttach_next` — the canonical next placement attaches [W2].
* `Tile.Witness.FlippedL.canAttach_canonical_iff` — `t` attaches at `v` to `K_n` iff
  `v = pos N (n+1)` and `t = typeAt N (n+1)` [W2].
* `Tile.Witness.FlippedL.frontier_canonical` — the same in the three explicit stages:
  `H_n` at `(n+1,0)` if `n<N`; the corner at `(N+1,0)` if `n=N`; the vertical type at
  `(N+1,n-N)` if `n>N` [W2].
* `Tile.Witness.FlippedL.frontier_eq` — `frontier K_n = {pos N (n+1)}` [W2].
-/

namespace Tile
namespace Witness
namespace FlippedL

open ATAM Geometry
open Geometry.Planar (east west north south)

universe u

/-! ### Canonical cells -/

/-- The canonical cell of rank `r`: `(r,0)` for `r ≤ N+1`, `(N+1, r-N-1)` above. -/
def pos (N r : ℕ) : Position 2 :=
  if r ≤ N + 1 then point r 0 else point (N + 1) ((r : ℤ) - (N + 1))

theorem pos_of_le {N r : ℕ} (h : r ≤ N + 1) : pos N r = point r 0 := if_pos h

theorem pos_of_lt {N r : ℕ} (h : N + 1 < r) :
    pos N r = point (N + 1) ((r : ℤ) - (N + 1)) := if_neg (by omega)

theorem pos_zero (N : ℕ) : pos N 0 = Position.origin := by
  rw [pos_of_le (Nat.zero_le _), ← point_zero_zero]
  rfl

theorem pos_injective (N : ℕ) : Function.Injective (pos N) := by
  intro r s h
  unfold pos at h
  split_ifs at h <;> rw [point_eq_point] at h <;> omega

theorem pos_east {N r : ℕ} (h : r ≤ N) :
    Position.translate east.step (pos N r) = pos N (r + 1) := by
  rw [pos_of_le (by omega), pos_of_le (by omega), step_east, translate_point, point_eq_point]
  constructor <;> omega

theorem pos_west {N r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ N + 1) :
    Position.translate west.step (pos N r) = pos N (r - 1) := by
  rw [pos_of_le h2, pos_of_le (by omega), step_west, translate_point, point_eq_point]
  constructor <;> omega

theorem pos_north {N r : ℕ} (h : N + 1 ≤ r) :
    Position.translate north.step (pos N r) = pos N (r + 1) := by
  rw [pos_of_lt (show N + 1 < r + 1 by omega), step_north]
  by_cases hr : r ≤ N + 1
  · rw [pos_of_le hr, translate_point, point_eq_point]
    constructor <;> omega
  · rw [pos_of_lt (by omega), translate_point, point_eq_point]
    constructor <;> omega

theorem pos_south {N r : ℕ} (h : N + 2 ≤ r) :
    Position.translate south.step (pos N r) = pos N (r - 1) := by
  rw [pos_of_lt (show N + 1 < r by omega), step_south]
  by_cases hr : r - 1 ≤ N + 1
  · rw [pos_of_le hr, translate_point, point_eq_point]
    constructor <;> omega
  · rw [pos_of_lt (by omega), translate_point, point_eq_point]
    constructor <;> omega

/-! ### Port matching -/

/-- A ranked type of rank `r` exposing label `ℓ` in direction `e`, matched by the
opposite port of a ranked type of rank `s`: through east/north the neighbour cell is the
next canonical cell and `s` is the next type; through west/south it is the previous
canonical cell. -/
theorem neighbor_cases {N r s : ℕ} {e : Direction 2} {ℓ : Label.{u} N}
    (h1 : typeAt.{u} N r e = some ℓ) (h2 : typeAt.{u} N s e.opposite = some ℓ) :
    (Position.translate e.step (pos N r) = pos N (r + 1) ∧
        typeAt.{u} N s = typeAt N (r + 1)) ∨
      (1 ≤ r ∧ Position.translate e.step (pos N r) = pos N (r - 1)) := by
  rcases Planar.direction_cases e with rfl | rfl | rfl | rfl
  · rw [typeAt_east] at h1
    rw [east_opposite, typeAt_west] at h2
    obtain ⟨hr, hl⟩ := eastPort_eq_some h1
    obtain ⟨hs1, _, hl'⟩ := westPort_eq_some h2
    refine Or.inl ⟨pos_east hr, ?_⟩
    have hs : s = r + 1 := by omega
    rw [hs]
  · rw [typeAt_west] at h1
    obtain ⟨hr1, hr2, _⟩ := westPort_eq_some h1
    exact Or.inr ⟨hr1, pos_west hr1 hr2⟩
  · rw [typeAt_north] at h1
    rw [north_opposite, typeAt_south] at h2
    obtain ⟨hr, _⟩ := northPort_eq_some h1
    obtain ⟨hs, _⟩ := southPort_eq_some h2
    exact Or.inl ⟨pos_north hr, typeAt_of_le hs (by omega)⟩
  · rw [typeAt_south] at h1
    obtain ⟨hr, _⟩ := southPort_eq_some h1
    exact Or.inr ⟨by omega, pos_south hr⟩

/-! ### Temperature-one attachment, unpacked -/

/-- A positive side exposes an occupied neighbour and a common label. -/
theorem supportingSide_exposes {N : ℕ} {asm : RawAssembly 2 (GluePort (Label.{u} N))}
    {v : Position 2} {t : TileType 2 (GluePort (Label.{u} N))} {e : Direction 2}
    (h : SupportingSide (gluePhysics N).interactionLaw asm v t e) :
    ∃ nb ℓ, asm (Position.translate e.step v) = some nb ∧ t e = some ℓ ∧
      nb e.opposite = some ℓ := by
  unfold SupportingSide contribution at h
  cases hq : asm (Position.translate e.step v) with
  | none => simp [hq] at h
  | some nb =>
      simp only [hq] at h
      obtain ⟨ℓ, h1, h2, _⟩ := ((gluePhysics N).bond_pos_iff (t e) (nb e.opposite)).mp h
      exact ⟨nb, ℓ, rfl, h1, h2⟩

/-- A common label against an occupied neighbour is a positive side. -/
theorem supportingSide_of_match {N : ℕ} {asm : RawAssembly 2 (GluePort (Label.{u} N))}
    {v : Position 2} {t nb : TileType 2 (GluePort (Label.{u} N))} {e : Direction 2}
    (ℓ : Label.{u} N) (hq : asm (Position.translate e.step v) = some nb)
    (h1 : t e = some ℓ) (h2 : nb e.opposite = some ℓ) :
    SupportingSide (gluePhysics N).interactionLaw asm v t e := by
  unfold SupportingSide contribution
  simp only [hq]
  show 0 < (gluePhysics N).bond (t e) (nb e.opposite)
  rw [h1, h2, GluePhysics.bond_same]
  exact Nat.one_pos

theorem canAttach_iff {N : ℕ} (β : (system.{u} N).State) (v : Position 2)
    (t : TileType 2 (GluePort (Label.{u} N))) :
    (system N).CanAttach β v t ↔ t ∈ tileSet N ∧ Configuration.Vacant β.1 v ∧
      ∃ e, SupportingSide (gluePhysics N).interactionLaw β.1 v t e :=
  and_congr Iff.rfl (enabledAt_one_iff (gluePhysics N).interactionLaw β.1 v t)

/-! ### Canonical prefixes -/

/-- `K_n` as a raw assembly: rank `r` at `pos N r` for `r ≤ n`. -/
def rawPrefix (N : ℕ) : ℕ → RawAssembly 2 (GluePort (Label.{u} N))
  | 0 => rawSeed N
  | n + 1 => (rawPrefix N n).place (pos N (n + 1)) (typeAt N (n + 1))

theorem rawPrefix_eq_some_iff {N n : ℕ} {p : Position 2}
    {t : TileType 2 (GluePort (Label.{u} N))} :
    rawPrefix.{u} N n p = some t ↔ ∃ r ≤ n, pos N r = p ∧ typeAt N r = t := by
  induction n with
  | zero =>
      constructor
      · intro h
        refine ⟨0, le_rfl, ?_⟩
        by_cases hp : p = Position.origin
        · subst hp
          simp only [rawPrefix, rawSeed, Configuration.place, if_true] at h
          exact ⟨pos_zero N, Option.some.inj h⟩
        · simp [rawPrefix, rawSeed, Configuration.place, hp] at h
      · rintro ⟨r, hr, hpr, rfl⟩
        obtain rfl : r = 0 := by omega
        rw [← hpr, pos_zero]
        simp [rawPrefix, rawSeed, Configuration.place, seedTile]
  | succ n ih =>
      simp only [rawPrefix, Configuration.place]
      by_cases hp : p = pos N (n + 1)
      · subst hp
        rw [if_pos rfl]
        constructor
        · intro h
          exact ⟨n + 1, le_rfl, rfl, Option.some.inj h⟩
        · rintro ⟨r, _, hpr, rfl⟩
          rw [pos_injective N hpr]
      · rw [if_neg hp, ih]
        constructor
        · rintro ⟨r, hr, h⟩
          exact ⟨r, by omega, h⟩
        · rintro ⟨r, hr, hpr, ht⟩
          refine ⟨r, ?_, hpr, ht⟩
          by_contra hlt
          obtain rfl : r = n + 1 := by omega
          exact hp hpr.symm

theorem rawPrefix_pos {N n r : ℕ} (h : r ≤ n) :
    rawPrefix.{u} N n (pos N r) = some (typeAt N r) :=
  rawPrefix_eq_some_iff.mpr ⟨r, h, rfl, rfl⟩

theorem rawPrefix_pos_eq_none {N n r : ℕ} (h : n < r) :
    rawPrefix.{u} N n (pos N r) = none := by
  cases hq : rawPrefix.{u} N n (pos N r) with
  | none => rfl
  | some t =>
      obtain ⟨s, hs, hps, _⟩ := rawPrefix_eq_some_iff.mp hq
      have := pos_injective N hps
      omega

/-- The canonical next placement attaches to any state with value `K_n`. -/
theorem canAttach_next {N n : ℕ} (β : (system.{u} N).State) (hβ : β.1 = rawPrefix N n) :
    (system N).CanAttach β (pos N (n + 1)) (typeAt N (n + 1)) := by
  rw [canAttach_iff]
  refine ⟨typeAt_mem_tileSet N _, ?_, ?_⟩
  · show β.1 (pos N (n + 1)) = none
    rw [hβ]
    exact rawPrefix_pos_eq_none (Nat.lt_succ_self n)
  · by_cases hn : n ≤ N
    · refine ⟨west, supportingSide_of_match (nb := typeAt N n)
        (ULift.up ⟨n, by omega⟩) ?_ ?_ ?_⟩
      · rw [hβ, pos_west (by omega) (by omega), Nat.add_sub_cancel]
        exact rawPrefix_pos le_rfl
      · rw [typeAt_west]
        unfold westPort
        rw [dif_pos ⟨by omega, by omega⟩]
        simp
      · rw [west_opposite, typeAt_east]
        unfold eastPort
        rw [dif_pos hn]
    · refine ⟨south, supportingSide_of_match (nb := typeAt N n) (uLabel N) ?_ ?_ ?_⟩
      · rw [hβ, pos_south (by omega), Nat.add_sub_cancel]
        exact rawPrefix_pos le_rfl
      · rw [typeAt_south]
        unfold southPort
        rw [if_pos (by omega)]
      · rw [south_opposite, typeAt_north]
        unfold northPort
        rw [if_pos (by omega)]

/-- Every canonical prefix is a legal assembly (one stable attachment at a time). -/
theorem rawPrefix_legal (N : ℕ) : ∀ n, (system.{u} N).IsLegalAssembly (rawPrefix N n)
  | 0 => (system N).seedState.2
  | n + 1 => by
      have h := canAttach_next (n := n) ⟨rawPrefix N n, rawPrefix_legal N n⟩ rfl
      have hl := ((system N).attachState _ _ _ h).2
      rw [System.attachState_val] at hl
      exact hl

/-- The canonical state `K_n`. -/
def canonical (N n : ℕ) : (system.{u} N).State := ⟨rawPrefix N n, rawPrefix_legal N n⟩

@[simp] theorem canonical_val (N n : ℕ) : (canonical.{u} N n).1 = rawPrefix N n := rfl

/-! ### The frontier of `K_n` -/

/-- W2, rank form: `t` attaches at `v` to `K_n` iff it is the rank-`(n+1)` type at the
rank-`(n+1)` cell. -/
theorem canAttach_canonical_iff (N n : ℕ) (v : Position 2)
    (t : TileType 2 (GluePort (Label.{u} N))) :
    (system N).CanAttach (canonical N n) v t ↔ v = pos N (n + 1) ∧ t = typeAt N (n + 1) := by
  constructor
  · intro h
    rw [canAttach_iff] at h
    obtain ⟨ht, hvac, e, hside⟩ := h
    have hvac' : rawPrefix N n v = none := hvac
    obtain ⟨nb, ℓ, hq, h1, h2⟩ := supportingSide_exposes hside
    obtain ⟨r, hr, hpr, rfl⟩ := rawPrefix_eq_some_iff.mp hq
    obtain ⟨s, rfl⟩ := mem_tileSet_iff.mp ht
    have h2' : typeAt.{u} N s e.opposite.opposite = some ℓ := by
      rw [Direction.opposite_opposite]
      exact h1
    have hv : Position.translate e.opposite.step (pos N r) = v := by
      rw [hpr]
      exact translate_opposite_step e v
    rcases neighbor_cases h2 h2' with ⟨hstep, htype⟩ | ⟨hr1, hstep⟩
    · rw [hstep] at hv
      have hrn : r = n := by
        by_contra hne
        have hocc := rawPrefix_pos (N := N) (show r + 1 ≤ n by omega)
        rw [hv, hvac'] at hocc
        cases hocc
      subst hrn
      exact ⟨hv.symm, htype⟩
    · rw [hstep] at hv
      have hocc := rawPrefix_pos (N := N) (show r - 1 ≤ n by omega)
      rw [hv, hvac'] at hocc
      cases hocc
  · rintro ⟨rfl, rfl⟩
    exact canAttach_next (canonical N n) rfl

/-- W2 (`frontier_canonical`): `t` attaches at `v` to `K_n` exactly when the placement is
`H_n` at `(n+1,0)` if `n<N`; the corner at `(N+1,0)` if `n=N`; the vertical type at
`(N+1,n-N)` if `n>N`. -/
theorem frontier_canonical (N n : ℕ) (v : Position 2)
    (t : TileType 2 (GluePort (Label.{u} N))) :
    (system N).CanAttach (canonical N n) v t ↔
      (∃ h : n < N, v = point (n + 1) 0 ∧ t = horizTile N ⟨n, h⟩) ∨
        (n = N ∧ v = point (N + 1) 0 ∧ t = cornerTile N) ∨
          (N < n ∧ v = point (N + 1) (n - N) ∧ t = vertTile N) := by
  rw [canAttach_canonical_iff]
  rcases lt_trichotomy n N with hn | hn | hn
  · have hp : pos N (n + 1) = point (n + 1) 0 := by
      rw [pos_of_le (by omega), point_eq_point]
      constructor <;> omega
    constructor
    · rintro ⟨rfl, rfl⟩
      exact Or.inl ⟨hn, hp, rfl⟩
    · rintro (⟨_, rfl, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · exact ⟨hp.symm, rfl⟩
      · omega
      · omega
  · have hp : pos N (n + 1) = point (N + 1) 0 := by
      rw [pos_of_le (by omega), point_eq_point]
      constructor <;> omega
    have ht : typeAt.{u} N (n + 1) = cornerTile N := by
      rw [hn]
      rfl
    constructor
    · rintro ⟨rfl, rfl⟩
      exact Or.inr (Or.inl ⟨hn, hp, ht⟩)
    · rintro (⟨h, _⟩ | ⟨_, rfl, rfl⟩ | ⟨h, _⟩)
      · omega
      · exact ⟨hp.symm, ht.symm⟩
      · omega
  · have hp : pos N (n + 1) = point (N + 1) (n - N) := by
      rw [pos_of_lt (by omega), point_eq_point]
      constructor <;> omega
    have ht : typeAt.{u} N (n + 1) = vertTile N := typeAt_of_le (by omega) le_rfl
    constructor
    · rintro ⟨rfl, rfl⟩
      exact Or.inr (Or.inr ⟨hn, hp, ht⟩)
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl, rfl⟩)
      · omega
      · omega
      · exact ⟨hp.symm, ht.symm⟩

/-- W2, set form: the frontier of `K_n` is the single next canonical cell. -/
theorem frontier_eq (N n : ℕ) :
    (system.{u} N).frontier (canonical N n) = {pos N (n + 1)} := by
  ext v
  rw [System.mem_frontier_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨t, ht⟩
    exact ((canAttach_canonical_iff N n v t).mp ht).1
  · rintro rfl
    exact ⟨typeAt N (n + 1), (canAttach_canonical_iff N n _ _).mpr ⟨rfl, rfl⟩⟩

end FlippedL
end Witness
end Tile
