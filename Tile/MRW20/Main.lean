/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.Transport
import Tile.MRW20.Spans
import Tile.MRW20.Count.Cone
import Tile.Geometry.Planar.SeedBounds

/-!
# MRW20 Theorem 1.1 from Theorem 4.6 (node 37, row 37a)

MRW20 PLAN v10 §2 row **37** (Theorem 1.1 from Theorem 4.6, mrw. 2424–2453; P8-2 Steps
1–11) and row **37a** (mrw. 2457–2459), statement shape §1.3 (finite and one-way-infinite
forms, X2; K12: no finite-only public statement).

> **Theorem 1.1** (mrw. 115–117, restated 2425–2427).  Let `T = (T, σ, 1)` be any tile
> assembly system in the aTAM, and let `P` be a path producible by `T`.  If `P` has vertical
> height or horizontal width at least `(8|T|)^(4|T|+1)(5|σ|+6)`, then `P` is pumpable or
> fragile.

Theorem 4.6 (mrw. 2605–2607) is **one explicit hypothesis** `thm46 : Theorem46 Label`: for
every temperature-one system and producible path whose final tile is the unique easternmost
tile of the path and lies at least `theorem46Bound |T| |σ|` east of every seed tile, the path
is pumpable or fragile.  Everything else of the paper's proof is proved here:

* SL11 (P8-2 Step 2): every seed tile is within `|σ|` of `P₀` along each axis
  (`seed_near_head`; seed connectivity from `IsAssembly`, the parent bond, and
  `Geometry.Planar.coord_span_le`).
* Constants (P8-2 Step 1): with `K = theorem46Bound t s` and `M = K + s`,
  `2M ≤ (8t)^(4t+1)(5s+6)` for `t ≥ 1` (`two_mul_radius_le_theorem11Bound`); `t ≥ 1` because `P₀` is
  an inventory tile.
* First exit, rotate, translate (Steps 3–6): `Transport.exists_eastCanonical` through
  `pumpableOrFragile_of_eastCanonical`; in normal form `M − s = K` is the eastward margin.
* Row 37a (mrw. 2457–2459): on the finite canonical prefix the last glue points east and
  `X = x(last) − 1 = M − 1` is the largest glue column (`EastCanonical.lastGlue`).  No `X` is
  assigned to a ray.
* ω form (Steps 10–11): `RayExtentAtLeast.prefixPath` captures the two extent witnesses in
  one prefix, `rayAnchored_prefixPath` makes it producible, and both alternatives lift to
  the ray (`RayPumpable`, `FragileRay`) through that prefix.
-/

namespace Tile
namespace MRW20

open Geometry ATAM ATAM.Paths ATAM.Paths.TypedWord ATAM.Transport2D
open ATAM.Transport2D.LatticeSymmetry

variable {Label : Type*} [DecidableEq Label]

/-! ## 1. Constants -/

/-- **Row 37** (mrw. 116, 2427): the printed constant `(8|T|)^(4|T|+1)(5|σ|+6)`. -/
def theorem11Bound (t s : ℕ) : ℕ := (8 * t) ^ (4 * t + 1) * (5 * s + 6)

/-- PLAN §5.11.7: `t = s = 1` gives `H = 8^5 · 11 = 360448`. -/
theorem theorem11Bound_one_one : theorem11Bound 1 1 = 360448 := by
  unfold theorem11Bound; norm_num

theorem one_le_theorem46Bound (t s : ℕ) (ht : 1 ≤ t) : 1 ≤ theorem46Bound t s := by
  unfold theorem46Bound
  have hA : 1 ≤ (4 * t) ^ (4 * t + 1) := Nat.one_le_pow _ _ (by omega)
  calc 1 ≤ 1 * 1 := le_refl 1
    _ ≤ (4 * t) ^ (4 * t + 1) * (4 * s + 6) := Nat.mul_le_mul hA (by omega)

/-- **Row 37, constant arithmetic** (P8-2 Step 1).  With `K = (4t)^(4t+1)(4s+6)` and the
square radius `M = K + s`, the printed threshold satisfies `2M − 1 ≤ H` (indeed `2M ≤ H`):
`(8t)^(4t+1) = 2^(4t+1)(4t)^(4t+1) ≥ 2(4t)^(4t+1)` and `5s + 6 ≥ (4s + 6) + s`. -/
theorem two_mul_radius_le_theorem11Bound (t s : ℕ) (ht : 1 ≤ t) :
    2 * (theorem46Bound t s + s) ≤ theorem11Bound t s := by
  have hA : 0 < (4 * t) ^ (4 * t + 1) := pow_pos (by omega) _
  have h2 : 2 ≤ 2 ^ (4 * t + 1) :=
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (4 * t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h8 : (8 * t) ^ (4 * t + 1) = 2 ^ (4 * t + 1) * (4 * t) ^ (4 * t + 1) := by
    rw [show 8 * t = 2 * (4 * t) by ring, mul_pow]
  have key : 2 * (theorem46Bound t s + s) ≤ theorem11Bound t s := by
    unfold theorem46Bound theorem11Bound
    rw [h8]
    have hs : s ≤ (4 * t) ^ (4 * t + 1) * s := Nat.le_mul_of_pos_left s hA
    calc 2 * ((4 * t) ^ (4 * t + 1) * (4 * s + 6) + s)
        ≤ 2 * ((4 * t) ^ (4 * t + 1) * (4 * s + 6) + (4 * t) ^ (4 * t + 1) * s) :=
          Nat.mul_le_mul_left 2 (Nat.add_le_add_left hs _)
      _ = 2 * (4 * t) ^ (4 * t + 1) * (5 * s + 6) := by ring
      _ ≤ 2 ^ (4 * t + 1) * (4 * t) ^ (4 * t + 1) * (5 * s + 6) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
  exact key

/-- Compatibility estimate at the former coordinate-extent threshold. -/
theorem theorem11Bound_ge (t s : ℕ) (ht : 1 ≤ t) :
    2 * ((theorem46Bound t s : ℤ) + s) - 1 ≤ (theorem11Bound t s : ℤ) := by
  have hk : (2 * (theorem46Bound t s + s) : ℤ) ≤ theorem11Bound t s := by
    exact_mod_cast two_mul_radius_le_theorem11Bound t s ht
  linarith

/-- The same box-exit estimate also holds one unit below the printed bound.
The subtraction is in ℤ, as required by coordinate extent. -/
theorem theorem11Bound_ge_sub_one (t s : ℕ) (ht : 1 ≤ t) :
    2 * ((theorem46Bound t s : ℤ) + s) - 1 ≤ (theorem11Bound t s : ℤ) - 1 := by
  have hk : (2 * (theorem46Bound t s + s) : ℤ) ≤ theorem11Bound t s := by
    exact_mod_cast two_mul_radius_le_theorem11Bound t s ht
  linarith

/-! ## 2. Seed radius (SL11, P8-2 Step 2) -/

/-- **SL11** (P8-2 Step 2).  Every seed tile lies within `|σ|` of `P₀` along each axis: the
seed is grid-connected (`IsAssembly`), so its coordinate span is at most `|σ| − 1`
(`coord_span_le`), and `P₀` is adjacent to the occupied parent seed tile. -/
theorem seed_near_head (S : System 2 Label) {parent : Node 2 (GluePort Label)}
    {P : TypedPath 2 S.glue.interactionLaw} (hanch : SeedAnchored S parent P) :
    ∀ q ∈ S.seed.support, ∀ i, |q i - P.head.1 i| ≤ (S.seed.support.ncard : ℤ) := by
  intro q hq i
  set V := S.seed_finite.toFinset with hV
  have hmem : ∀ x, x ∈ V ↔ x ∈ S.seed.support := fun x => Set.Finite.mem_toFinset _
  have hconn : Planar.UnitConnected V := by
    intro x hx y hy
    have h := S.seed_isAssembly.connected ((hmem x).mp hx) ((hmem y).mp hy)
    clear hx hy
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih => exact ih.tail ⟨(hmem _).mpr hab.1, (hmem _).mpr hab.2.1, hab.2.2⟩
  have hpar : parent.1 ∈ S.seed.support := by
    have h := hanch.parent_occupied
    change S.seed parent.1 ≠ none
    change S.seed parent.1 = some parent.2 at h
    rw [h]
    exact Option.some_ne_none _
  have hcard : (V.card : ℤ) = S.seed.support.ncard := by
    rw [Set.ncard_eq_toFinset_card S.seed.support S.seed_finite]
  have h1 := Planar.coord_span_le V hconn i ((hmem _).mpr hpar) ((hmem _).mpr hq)
  have h2 := Planar.coord_span_le V hconn i ((hmem _).mpr hq) ((hmem _).mpr hpar)
  have h3 := PositiveRouteStep.coord_le hanch.parent_step i
  have h4 := PositiveRouteStep.le_coord hanch.parent_step i
  rw [hcard] at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-! ## 3. Row 37a: the largest glue column of the canonical prefix -/

omit [DecidableEq Label] in
theorem getElem_ne_last {law : Model.InteractionLaw (GluePort Label)} (P : TypedPath 2 law)
    (k : ℕ) (hk : k + 1 < P.nodes.length) : P.nodes[k] ≠ P.last := by
  intro h
  have hlast : P.last = P.nodes[P.nodes.length - 1]'(by omega) := by
    unfold TypedPath.last
    rw [List.getLast_eq_getElem]
  rw [hlast] at h
  have hinj := (List.Nodup.getElem_inj_iff P.nodup (i := k) (j := P.nodes.length - 1)
    (hi := by simp; omega) (hj := by simp; omega)).mp (by simp [h])
  omega

/-- **Row 37a** (mrw. 2457–2459, repaired per P10-3 §3.3; finite canonical prefix only).
In eastward normal form the path has at least two tiles, its last glue points east, its
glue column is `M − 1 = x(last) − 1`, and no glue of the path lies on a column east of it:
`X = M − 1` is the largest glue column. -/
theorem EastCanonical.lastGlue {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {M R : ℤ} (h : EastCanonical S P M R) :
    2 ≤ P.nodes.length ∧ GluePoints P (P.nodes.length - 2) Planar.east ∧
      glueColumn P (P.nodes.length - 2) = M - 1 ∧
      ∀ a, a + 1 < P.nodes.length → glueColumn P a ≤ M - 1 := by
  have hMpos : 0 < M := lt_of_le_of_lt (abs_nonneg _) h.last_inner
  have hlast : P.last = P.nodes[P.nodes.length - 1]'(by have := P.nodes_length_pos; omega) := by
    unfold TypedPath.last
    rw [List.getLast_eq_getElem]
  have hlen : 2 ≤ P.nodes.length := by
    by_contra hlt
    have h1 : P.nodes.length = 1 := by have := P.nodes_length_pos; omega
    have hhl : P.head = P.last := by
      rw [hlast, TypedPath.head_eq_getElem]
      simp [h1]
    have e0 := congrFun h.head_origin 0
    rw [hhl, h.last_east] at e0
    simp at e0
    omega
  have hcol : ∀ a (ha : a + 1 < P.nodes.length), (P.nodes[a]'(by omega)).1 0 ≤ M - 1 := by
    intro a ha
    have := h.inner _ (List.getElem_mem _) (getElem_ne_last P a ha) 0
    rw [abs_lt] at this
    omega
  refine ⟨hlen, ?_, ?_, ?_⟩
  · set a := P.nodes.length - 2 with ha
    have ha1 : a + 1 < P.nodes.length := by omega
    have hidx : a + 1 = P.nodes.length - 1 := by omega
    rcases P.chain.getElem a ha1 with ⟨e, hpos, -⟩
    have hx : (P.nodes[a + 1]).1 = P.last.1 := by
      rw [hlast]
      simp only [hidx]
    have hin := h.inner _ (List.getElem_mem _) (getElem_ne_last P a ha1)
    have hc0 := congrFun hpos 0
    have hc1 := congrFun hpos 1
    simp only [Position.translate_apply] at hc0 hc1
    rw [hx] at hc0 hc1
    have hi0 := hin 0
    rw [abs_lt] at hi0
    rw [h.last_east] at hc0
    have hw : (P.nodes[a]).1 0 = M - 1 ∧ (P.nodes[a]).1 1 = P.last.1 1 := by
      obtain ⟨ax, sg⟩ := e
      fin_cases ax <;> cases sg <;>
        simp [Direction.step, AxisSign.coefficient] at hc0 hc1 <;> omega
    rw [gluePoints_east_iff, pathPos_eq_getElem P ha1, pathPos_eq_getElem P (by omega), hx,
      h.last_east]
    exact ⟨ha1, by omega, hw.2.symm⟩
  · have ha1 : P.nodes.length - 2 + 1 < P.nodes.length := by omega
    have hidx : P.nodes.length - 2 + 1 = P.nodes.length - 1 := by omega
    unfold glueColumn
    rw [pathPos_eq_getElem P ha1, pathPos_eq_getElem P (by omega)]
    have hx : (P.nodes[P.nodes.length - 2 + 1]).1 0 = M := by
      rw [← h.last_east, hlast]
      simp only [hidx]
    rw [hx]
    have hc := hcol _ ha1
    -- the last step is eastward, so `x(P_{len-2}) = M - 1`
    rcases P.chain.getElem _ ha1 with ⟨e, hpos, -⟩
    have hc0 := congrFun hpos 0
    simp only [Position.translate_apply] at hc0
    rw [hx] at hc0
    have hi0 := h.inner _ (List.getElem_mem _) (getElem_ne_last P _ ha1) 0
    rw [abs_lt] at hi0
    obtain ⟨ax, sg⟩ := e
    fin_cases ax <;> cases sg <;>
      simp [Direction.step, AxisSign.coefficient] at hc0 <;> omega
  · intro a ha
    unfold glueColumn
    rw [pathPos_eq_getElem P (by omega)]
    exact le_trans (min_le_left _ _) (hcol a ha)

/-! ## 4. Theorem 4.6 as one hypothesis, and Theorem 1.1 -/

/-- **Row 45 interface** (Theorem 4.6, mrw. 2605–2607, as applied in node 37): for every
temperature-one system and producible path whose final tile is the unique easternmost tile
of the path and lies at least `(4|T|)^(4|T|+1)(4|σ|+6)` east of every seed tile, the path is
pumpable or fragile.  (Seed tiles are then strictly west of the final tile as well.) -/
def Theorem46 (Label : Type*) [DecidableEq Label] : Prop :=
  ∀ (S : System 2 Label) (P : TypedPath 2 S.glue.interactionLaw),
    S.TemperatureOne → ProduciblePath S P →
    (∀ z ∈ P.nodes, z ≠ P.last → z.1 0 < P.last.1 0) →
    (∀ q ∈ S.seed.support,
      (theorem46Bound S.tileSet.card S.seed.support.ncard : ℤ) ≤ P.last.1 0 - q 0) →
    Pumpable S P ∨ FragilePath S P

/-- A producible path has at least one tile type in the inventory. -/
theorem one_le_card_of_producible {d : ℕ} (S : System d Label)
    {P : TypedPath d S.glue.interactionLaw} (hP : ProduciblePath S P) : 1 ≤ S.tileSet.card := by
  obtain ⟨parent, hanch⟩ := hP
  exact Finset.card_pos.mpr ⟨_, hanch.inventory _ P.head_mem⟩

/-- Lowering an extent threshold preserves its two occurrence witnesses. -/
theorem ExtentAtLeast.mono {d : ℕ} {PortState : Type*}
    {w : TypedWord d PortState} {i : Fin d} {A B : ℤ}
    (h : ExtentAtLeast w i B) (hAB : A ≤ B) : ExtentAtLeast w i A := by
  rcases h with ⟨a, ha, b, hb, hab⟩
  exact ⟨a, ha, b, hb, hAB.trans hab⟩

/-- The ray form lowers the threshold without changing either index. -/
theorem RayExtentAtLeast.mono {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState} {R : TypedRay d law} {i : Fin d} {A B : ℤ}
    (h : RayExtentAtLeast R i B) (hAB : A ≤ B) : RayExtentAtLeast R i A := by
  rcases h with ⟨a, b, hab⟩
  exact ⟨a, b, hAB.trans hab⟩

/-- **Theorem 1.1, finite form** (mrw. 115–117, 2425–2453; node 37), from Theorem 4.6.  A
producible finite path of horizontal width or vertical height (coordinate extent, S16) at
least `(8|T|)^(4|T|+1)(5|σ|+6) - 1` in a temperature-one system is pumpable or fragile. -/
theorem theorem_1_1_finite_of_theorem46 (thm46 : Theorem46 Label) (S : System 2 Label)
    (htemperature : S.TemperatureOne) (P : TypedPath 2 S.glue.interactionLaw)
    (hP : ProduciblePath S P)
    (hlarge : ExtentAtLeast P.nodes 0 ((theorem11Bound S.tileSet.card S.seed.support.ncard : ℤ) -
        1) ∨
      ExtentAtLeast P.nodes 1 ((theorem11Bound S.tileSet.card S.seed.support.ncard : ℤ) - 1)) :
    Pumpable S P ∨ FragilePath S P := by
  have ht := one_le_card_of_producible S hP
  obtain ⟨parent, hanch⟩ := hP
  have hconst := theorem11Bound_ge_sub_one S.tileSet.card S.seed.support.ncard ht
  have hK := one_le_theorem46Bound S.tileSet.card S.seed.support.ncard ht
  have hM : (0 : ℤ) < (theorem46Bound S.tileSet.card S.seed.support.ncard : ℤ) +
      S.seed.support.ncard := by
    have : (1 : ℤ) ≤ theorem46Bound S.tileSet.card S.seed.support.ncard := by exact_mod_cast hK
    have : (0 : ℤ) ≤ S.seed.support.ncard := Int.natCast_nonneg _
    linarith
  have hfar : ∃ n ∈ P.nodes, ∃ i, (theorem46Bound S.tileSet.card S.seed.support.ncard : ℤ) +
      S.seed.support.ncard ≤ |n.1 i - P.head.1 i| := by
    rcases hlarge with h | h
    · exact exists_far_of_extentAtLeast P 0 _ _ hconst h
    · exact exists_far_of_extentAtLeast P 1 _ _ hconst h
  refine pumpableOrFragile_of_eastCanonical S P parent hanch _ _ hM (seed_near_head S hanch)
    hfar ?_
  intro S' P' parent' htemp hcard hncard hanch' hcan
  refine thm46 S' P' (htemp.trans htemperature) ⟨parent', hanch'⟩
    (fun z hz hne => hcan.lt_last hz hne) ?_
  intro q hq
  have := hcan.seed_margin hq
  rw [hcard, hncard]
  linarith

/-- **SL5** (P8-2 Step 4 for rays): every finite prefix of a seed-anchored ray is a
seed-anchored (producible) path. -/
theorem rayAnchored_prefixPath {d : ℕ} {S : System d Label} {parent : Node d (GluePort Label)}
    {R : TypedRay d S.glue.interactionLaw} (h : RayAnchored S S.seedState parent R) (N : ℕ) :
    SeedAnchored S parent (R.prefixPath N) where
  parent_occupied := h.parent_occupied
  parent_step := by
    have : (R.prefixPath N).head = R.node 0 := by
      rw [TypedPath.head_eq_getElem]
      simp [TypedRay.prefixPath_nodes]
    rw [this]
    exact h.parent_step
  inventory := by
    intro n hn
    simp only [TypedRay.prefixPath_nodes, List.mem_map] at hn
    obtain ⟨k, -, rfl⟩ := hn
    exact h.inventory k
  vacant := by
    intro n hn
    simp only [TypedRay.prefixPath_nodes, List.mem_map] at hn
    obtain ⟨k, -, rfl⟩ := hn
    exact h.vacant k

/-- **Theorem 1.1, one-way-infinite form** (X2, P8-2 Steps 10–11), from Theorem 4.6.  A
seed-anchored typed ray whose horizontal or vertical extent (two finite witnesses) reaches
`(8|T|)^(4|T|+1)(5|σ|+6) - 1` is pumpable or fragile as a ray. -/
theorem theorem_1_1_omega_of_theorem46 (thm46 : Theorem46 Label) (S : System 2 Label)
    (htemperature : S.TemperatureOne) (R : TypedRay 2 S.glue.interactionLaw)
    (hR : ∃ parent, RayAnchored S S.seedState parent R)
    (hlarge : RayExtentAtLeast R 0 ((theorem11Bound S.tileSet.card S.seed.support.ncard : ℤ) - 1) ∨
      RayExtentAtLeast R 1 ((theorem11Bound S.tileSet.card S.seed.support.ncard : ℤ) - 1)) :
    RayPumpable S R ∨ FragileRay S R := by
  obtain ⟨parent, hanch⟩ := hR
  have lift : ∀ N, (Pumpable S (R.prefixPath N) ∨ FragilePath S (R.prefixPath N)) →
      RayPumpable S R ∨ FragileRay S R := by
    intro N h
    rcases h with h | ⟨β, hβ, hc⟩
    · exact Or.inl ⟨N, h⟩
    · exact Or.inr ⟨β, N, hβ, hc⟩
  rcases hlarge with h | h
  · obtain ⟨N, hN⟩ := h.prefixPath
    exact lift N (theorem_1_1_finite_of_theorem46 thm46 S htemperature (R.prefixPath N)
      ⟨parent, rayAnchored_prefixPath hanch N⟩ (Or.inl hN))
  · obtain ⟨N, hN⟩ := h.prefixPath
    exact lift N (theorem_1_1_finite_of_theorem46 thm46 S htemperature (R.prefixPath N)
      ⟨parent, rayAnchored_prefixPath hanch N⟩ (Or.inr hN))

/-! ## 5. Non-vacuity (PLAN §5.11.7: `t = s = 1`, `H = 360448`)

The one-type planar system of `ATAM/Transport2D` (`planeSystem`: one tile type with glue on
all four sides, seed one tile at the origin, temperature one) and its east ray
`P_n = (n + 1, 0)`.  The ray has horizontal extent `H` with the witnesses `0` and `H`; its
prefix `P_0 … P_H` (`H + 1` tiles) is a producible finite path of width `H`. -/

namespace Example

open ATAM.Transport2D.Example

theorem pt2_inj {x y x' y' : ℤ} : pt2 x y = pt2 x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    exact ⟨by simpa [pt2] using congrFun h 0, by simpa [pt2] using congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The east ray `P_n = (n + 1, 0)`. -/
def eastRay : TypedRay 2 planeSystem.glue.interactionLaw where
  node n := (pt2 ((n : ℤ) + 1) 0, allTile)
  injective := by
    intro m n h
    have := (pt2_inj.mp h).1
    omega
  step n := by
    show PositiveRouteStep _ (pt2 ((n : ℤ) + 1) 0, allTile) (pt2 (((n + 1 : ℕ) : ℤ) + 1) 0, allTile)
    rw [Nat.cast_succ]
    exact allTile_step _ 0

theorem eastRay_anchored :
    RayAnchored planeSystem planeSystem.seedState (pt2 0 0, allTile) eastRay where
  parent_occupied := by simp [System.seedState, planeSystem, seedRaw]
  parent_step := by simpa [eastRay] using allTile_step 0 0
  inventory := fun _ => by simp [eastRay, planeSystem]
  vacant := by
    intro n
    have hne : pt2 ((n : ℤ) + 1) 0 ≠ pt2 0 0 := by
      rw [Ne, pt2_inj]
      omega
    simp [Configuration.Vacant, System.seedState, planeSystem, seedRaw, eastRay, hne]

theorem planeSystem_card : planeSystem.tileSet.card = 1 := by simp [planeSystem]

theorem planeSystem_ncard : planeSystem.seed.support.ncard = 1 := by
  rw [show planeSystem.seed = seedRaw from rfl, seedRaw_support, Set.ncard_singleton]

theorem eastRay_extent : RayExtentAtLeast eastRay 0
    (theorem11Bound planeSystem.tileSet.card planeSystem.seed.support.ncard) := by
  rw [planeSystem_card, planeSystem_ncard, theorem11Bound_one_one]
  refine ⟨0, 360448, ?_⟩
  simp [eastRay, pt2]

/-- The hypotheses of the ω form hold on the PLAN §5.11.7 instance; with Theorem 4.6 the
east ray is pumpable or fragile. -/
example (thm46 : Theorem46 Unit) : RayPumpable planeSystem eastRay ∨
    FragileRay planeSystem eastRay :=
  theorem_1_1_omega_of_theorem46 thm46 planeSystem rfl eastRay ⟨_, eastRay_anchored⟩
      (Or.inl (eastRay_extent.mono (by omega)))

/-- The finite form on `P_0 … P_H` (`H + 1` tiles), width `H` witnessed by `P_0` and `P_H`. -/
example (thm46 : Theorem46 Unit) :
    Pumpable planeSystem (eastRay.prefixPath 360448) ∨
      FragilePath planeSystem (eastRay.prefixPath 360448) := by
  refine theorem_1_1_finite_of_theorem46 thm46 planeSystem rfl _
      ⟨_, rayAnchored_prefixPath eastRay_anchored _⟩
    (Or.inl ?_)
  refine ExtentAtLeast.mono
    (B := (theorem11Bound planeSystem.tileSet.card planeSystem.seed.support.ncard : ℤ))
    ?_ (by omega)
  rw [planeSystem_card, planeSystem_ncard, theorem11Bound_one_one]
  refine ⟨eastRay.node 0, ?_, eastRay.node 360448, ?_, ?_⟩
  · simp only [TypedRay.prefixPath_nodes, List.mem_map, List.mem_range]
    exact ⟨0, by norm_num, rfl⟩
  · simp only [TypedRay.prefixPath_nodes, List.mem_map, List.mem_range]
    exact ⟨360448, by norm_num, rfl⟩
  · simp [eastRay, pt2]

end Example

end MRW20
end Tile
