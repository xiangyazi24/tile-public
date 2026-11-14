/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.Planar.Turn
import Tile.Geometry.LatticePath

/-!
# Open-ray visibility (VIS0) and its sign transport (VIS4)

Plan §7.2 row `Geometry/Planar/Visibility` (P's signature: an oriented grid bond, a viewing
direction, an explicit obstacle-segment set; MW17 instance on horizontal bonds, E2) and
§7.10 row `Geometry/Planar/Visibility` (declarations `visible_openRay` [VIS0],
`visible_signTransport` [VIS4]; contract: *explicit obstacles and direction; lowest
crossing only when the path crosses the column*).  Paper source: MW17 Def. 5.1 repaired
(F r01 §3.5 VIS2, P r01 V0: "at half-integer x, horizontal midpoint south visibility ⇔ open
south ray meets no other edge of the embedded path … uniqueness of the lowest crossing"),
the direction/obstacle parameters of F r02 §D / P r02 F12 (MRW20 §2.5.4 fn. 8 adds seed
adjacency segments), the frozen binders P r07 C2.5 / D r08 C4, and P r09/r10 ("existence of
a lowest crossing is conditional on crossing the column").

Geometry on the common 4× microgrid (`Geometry/Planar/Lattice`, plan D9).  A tile bond or
obstacle segment `(a, b)` (grid-adjacent tile positions) is the closed axis-parallel segment
from `4a` to `4b`; a bond `(p, q)` is seen from its midpoint `scale4Midpoint p q`.  The open
ray in direction `e` consists of the microgrid points `m + k·e`, `k > 0`.  Because all
segments are axis-parallel with lattice endpoints and the ray runs along a lattice line from
a lattice point, the real ray meets a real segment exactly when they share a microgrid
point; the definitions below are this discrete form (no real plane, plan §5.2).

* `VisibleFrom O e p q`: the open ray from the midpoint of `(p, q)` in direction `e` meets
  no segment of `O`.  Obstacles and direction are explicit parameters.  The originating
  midpoint itself is excluded (open ray), so the bond may belong to `O`.
* **South rays on horizontal bonds** (`visible_south_iff`): the open south ray from a
  horizontal bond in tile column `c` (between `x = c` and `x = c + 1`) at row `y` meets an
  obstacle segment exactly when that segment is horizontal, in the same column, at a row
  `< y` (vertical segments sit on `x ≡ 0 mod 4`, the ray on `x ≡ 2 mod 4`).
* **VIS0, MW17 instance** (`visible_openRay`): for a simple lattice path with its bonds as
  obstacles, a horizontal bond is south-visible iff its row is strictly least among the
  other horizontal bonds of its column.  If the path crosses the column, the least crossing
  exists and is unique (`lowestCrossing_existsUnique`); without a crossing nothing is
  claimed.  The east/west orientation of the bond is a separate datum
  (`visibleFrom_swap`: visibility does not depend on it).
* **VIS4** (`visible_signTransport`): a coordinate-axis reflection applied to the bond, the
  viewing direction and the obstacles together preserves visibility; it maps lattice paths
  to lattice paths (`LatticePath.reflect`, `obstacles_reflect`), horizontal bonds to
  horizontal bonds (`horizontalAt_reflect_zero`, `horizontalAt_reflect_one`), swaps east
  and west under `x ↦ -x` (`reflectDirection_zero_east`) and left and right turns
  (`signTransport_turn` in `Geometry/Planar/Turn`).  It transports geometry only; a
  typed-system transport also transforms ports, physics, inventory and seed.  The north
  instance `visible_north_iff` is derived from the south instance by VIS4.

## Exported declarations (plan §7.10 row `Geometry/Planar/Visibility`)

* `Tile.Geometry.Planar.Segment`, `Tile.Geometry.Planar.OnSegment`,
  `Tile.Geometry.Planar.OnOpenRay`, `Tile.Geometry.Planar.SegmentHits`,
  `Tile.Geometry.Planar.VisibleFrom`, `Tile.Geometry.Planar.visibleFrom_swap`,
  `Tile.Geometry.Planar.HorizontalAt`, `Tile.Geometry.Planar.horizontalAt_same_edge`,
  `Tile.Geometry.Planar.southRay_hits_iff`, `Tile.Geometry.Planar.visible_south_iff` —
  VIS0 definitions (direction- and obstacle-parametric) and the south-ray arithmetic.
* `Tile.Geometry.Planar.pathObstacles`, `Tile.Geometry.Planar.swap_not_mem_bonds`,
  `Tile.Geometry.Planar.visible_openRay` — **VIS0** (§7.10 `visible_openRay`), MW17 south
  instance on a simple path.
* `Tile.Geometry.Planar.lowestCrossing_existsUnique` — VIS0 lowest crossing, conditional on
  crossing the column.
* `Tile.Geometry.Planar.visible_signTransport` — **VIS4** (§7.10 `visible_signTransport`),
  with `Tile.Geometry.Planar.reflectPoint`, `reflectSegment`, `reflectPoint_reflectPoint`,
  `reflectSegment_reflectSegment`, `scale4Position_reflect`, `scale4Midpoint_reflect`,
  `stepVector_reflect`, `onSegment_reflect`, `onOpenRay_reflect`,
  `reflectSegment_injective`, `reflectPosition_zero_apply`, `reflectPosition_one_apply`,
  `Tile.Geometry.Planar.LatticePath.reflect`, `Tile.Geometry.Planar.obstacles_reflect`,
  `Tile.Geometry.Planar.mem_bonds_reflect`,
  `Tile.Geometry.Planar.horizontalAt_reflect_zero`,
  `Tile.Geometry.Planar.horizontalAt_reflect_one`,
  `Tile.Geometry.Planar.reflectDirection_zero_east`,
  `Tile.Geometry.Planar.reflectDirection_one_north`.
* `Tile.Geometry.Planar.visible_north_iff` — the north instance, obtained by VIS4.
* Supporting: `Tile.Geometry.Planar.position2_ext`, `stepVector_east`, `stepVector_west`,
  `stepVector_north`, `stepVector_south`.
* Non-vacuity: `Tile.Geometry.Planar.examplePath` (the path
  `(0,0) → (1,0) → (1,1) → (0,1)`, with `examplePath_bonds`),
  `Tile.Geometry.Planar.example_visibility` (its bottom
  bond is south-visible and the unique lowest crossing of column `0`, its top bond is not
  south-visible but is north-visible).
-/

namespace Tile
namespace Geometry
namespace Planar

/-! ### Definitions -/

/-- An obstacle segment or bond: an ordered pair of tile positions (the segment from `4a`
to `4b` on the microgrid). -/
abbrev Segment := Position 2 × Position 2

/-- The microgrid point `x` lies in the closed axis-parallel box spanned by `a` and `b`;
for an axis-parallel segment this is the closed segment. -/
def OnSegment (a b x : Point) : Prop :=
  ((a.1 ≤ x.1 ∧ x.1 ≤ b.1) ∨ (b.1 ≤ x.1 ∧ x.1 ≤ a.1)) ∧
    ((a.2 ≤ x.2 ∧ x.2 ≤ b.2) ∨ (b.2 ≤ x.2 ∧ x.2 ≤ a.2))

/-- The microgrid point `x` lies on the open ray from `m` in direction `e`. -/
def OnOpenRay (m : Point) (e : Direction 2) (x : Point) : Prop :=
  ∃ k : ℤ, 0 < k ∧ x.1 = m.1 + k * (stepVector e).1 ∧ x.2 = m.2 + k * (stepVector e).2

/-- The segment of `s` contains the microgrid point `x`. -/
def SegmentHits (s : Segment) (x : Point) : Prop :=
  OnSegment (scale4Position s.1) (scale4Position s.2) x

/-- **VIS0 visibility** (plan §7.3): the open ray from the midpoint of the bond `(p, q)` in
the viewing direction `e` meets no segment of the obstacle set `O`. -/
def VisibleFrom (O : Set Segment) (e : Direction 2) (p q : Position 2) : Prop :=
  ∀ s ∈ O, ∀ x, OnOpenRay (scale4Midpoint p q) e x → ¬SegmentHits s x

/-- Visibility depends on the bond, not on its orientation; the east/west sign of a bond is
a separate datum. -/
theorem visibleFrom_swap (O : Set Segment) (e : Direction 2) (p q : Position 2) :
    VisibleFrom O e p q ↔ VisibleFrom O e q p := by
  unfold VisibleFrom; rw [scale4Midpoint_comm]

/-- The segment `s` is a horizontal bond in tile column `c` (between `x = c` and
`x = c + 1`) at row `r`. -/
def HorizontalAt (s : Segment) (c r : ℤ) : Prop :=
  s.1 1 = r ∧ s.2 1 = r ∧ ((s.1 0 = c ∧ s.2 0 = c + 1) ∨ (s.1 0 = c + 1 ∧ s.2 0 = c))

instance (s : Segment) (c r : ℤ) : Decidable (HorizontalAt s c r) := by
  unfold HorizontalAt; infer_instance

theorem position2_ext {a b : Position 2} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  funext j
  fin_cases j
  · exact h0
  · exact h1

/-- Two horizontal bonds in the same column and row are the same edge. -/
theorem horizontalAt_same_edge {s t : Segment} {c r : ℤ} (hs : HorizontalAt s c r)
    (ht : HorizontalAt t c r) : s = t ∨ s = t.swap := by
  obtain ⟨hs1, hs2, hs3⟩ := hs
  obtain ⟨ht1, ht2, ht3⟩ := ht
  rcases hs3 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases ht3 with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · left; exact Prod.ext (position2_ext (by omega) (by omega)) (position2_ext (by omega) (by omega))
  · right; exact Prod.ext (position2_ext (by simp; omega) (by simp; omega))
      (position2_ext (by simp; omega) (by simp; omega))
  · right; exact Prod.ext (position2_ext (by simp; omega) (by simp; omega))
      (position2_ext (by simp; omega) (by simp; omega))
  · left; exact Prod.ext (position2_ext (by omega) (by omega)) (position2_ext (by omega) (by omega))

theorem stepVector_east : stepVector east = (1, 0) := by
  simp [stepVector, east, Point.ofPosition, Direction.step, AxisSign.coefficient]
theorem stepVector_west : stepVector west = (-1, 0) := by
  simp [stepVector, west, Point.ofPosition, Direction.step, AxisSign.coefficient]
theorem stepVector_north : stepVector north = (0, 1) := by
  simp [stepVector, north, Point.ofPosition, Direction.step, AxisSign.coefficient]
theorem stepVector_south : stepVector south = (0, -1) := by
  simp [stepVector, south, Point.ofPosition, Direction.step, AxisSign.coefficient]

/-! ### South rays on horizontal bonds -/

/-- **The south ray meets only horizontal segments of its column below it.**  For a
horizontal bond `(p, q)` in column `c` and a grid-adjacent obstacle `(a, b)`, the open south
ray from the bond midpoint meets the obstacle segment iff the obstacle is a horizontal bond
of column `c` at some row `r < p 1`. -/
theorem southRay_hits_iff {p q a b : Position 2} {c : ℤ} (hpq : HorizontalAt (p, q) c (p 1))
    (hab : Adjacent a b) :
    (∃ x, OnOpenRay (scale4Midpoint p q) south x ∧ SegmentHits (a, b) x) ↔
      ∃ r < p 1, HorizontalAt (a, b) c r := by
  have hs := unitStep_ofPosition_iff.mpr hab
  simp only [UnitStep, Point.ofPosition_fst, Point.ofPosition_snd] at hs
  obtain ⟨-, h2, h3⟩ := hpq
  simp only at h2 h3
  constructor
  · rintro ⟨x, ⟨k, hk, hx1, hx2⟩, hseg⟩
    change OnSegment (scale4Position a) (scale4Position b) x at hseg
    simp only [OnSegment, scale4Position, scale4Midpoint, stepVector_south] at hseg hx1 hx2
    have hx : x.1 = 4 * c + 2 := by omega
    have hy : x.2 < 4 * p 1 := by omega
    obtain ⟨hsx, hsy⟩ := hseg
    have hb1 : b 1 = a 1 := by
      rcases hs with h | h | h | h
      · omega
      · omega
      · exfalso; omega
      · exfalso; omega
    refine ⟨a 1, by omega, ?_⟩
    show a 1 = a 1 ∧ b 1 = a 1 ∧ ((a 0 = c ∧ b 0 = c + 1) ∨ (a 0 = c + 1 ∧ b 0 = c))
    refine ⟨rfl, hb1, ?_⟩
    omega
  · rintro ⟨r, hr, ha1, hb1, hcol⟩
    simp only at ha1 hb1 hcol
    refine ⟨(4 * c + 2, 4 * r), ⟨4 * (p 1 - r), by omega, ?_, ?_⟩, ?_⟩
    · simp only [scale4Midpoint, stepVector_south]; omega
    · simp only [scale4Midpoint, stepVector_south]; omega
    · change OnSegment (scale4Position a) (scale4Position b) _
      simp only [OnSegment, scale4Position]; omega

/-- **South visibility for an arbitrary obstacle set** of grid-adjacent segments: the
horizontal bond `(p, q)` of column `c` is south-visible iff no obstacle is a horizontal bond
of column `c` strictly below it. -/
theorem visible_south_iff (O : Set Segment) (hO : ∀ s ∈ O, Adjacent s.1 s.2)
    {p q : Position 2} {c : ℤ} (hpq : HorizontalAt (p, q) c (p 1)) :
    VisibleFrom O south p q ↔ ∀ s ∈ O, ¬∃ r < p 1, HorizontalAt s c r := by
  constructor
  · intro hv s hs hhit
    obtain ⟨x, hx, hseg⟩ := (southRay_hits_iff (a := s.1) (b := s.2) hpq (hO s hs)).mpr hhit
    exact hv s hs x hx hseg
  · intro h s hs x hx hseg
    exact h s hs ((southRay_hits_iff (a := s.1) (b := s.2) hpq (hO s hs)).mp ⟨x, hx, hseg⟩)

/-! ### VIS0: the MW17 instance on a simple path -/

/-- The bonds of a lattice path as an obstacle set (MW17's path-only visibility). -/
def pathObstacles (P : LatticePath 2) : Set Segment := {s | s ∈ P.bonds}

/-- A simple path never traverses one edge in both orientations. -/
theorem swap_not_mem_bonds (P : LatticePath 2) {s : Segment} (hs : s ∈ P.bonds) :
    s.swap ∉ P.bonds := by
  intro hs'
  obtain ⟨i, hi, rfl⟩ := P.mem_bonds_iff.mp hs
  obtain ⟨j, hj, hji⟩ := P.mem_bonds_iff.mp hs'
  simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hji
  have e1 := (P.nodup.getElem_inj_iff).mp hji.1
  have e2 := (P.nodup.getElem_inj_iff).mp hji.2
  omega

/-- **VIS0** (plan §7.10 `visible_openRay`; MW17 Def. 5.1 repaired, south instance).  A
horizontal bond `(p, q)` of a simple lattice path, lying in column `c`, is visible from the
south — the open south ray from its midpoint meets no bond of the path — iff every other
horizontal bond of the path in column `c` lies strictly above it. -/
theorem visible_openRay (P : LatticePath 2) {p q : Position 2} (hpq : (p, q) ∈ P.bonds)
    {c : ℤ} (hh : HorizontalAt (p, q) c (p 1)) :
    VisibleFrom (pathObstacles P) south p q ↔
      ∀ s ∈ P.bonds, ∀ r, HorizontalAt s c r → s ≠ (p, q) → p 1 < r := by
  rw [visible_south_iff (pathObstacles P) (fun s hs => P.adjacent_of_mem_bonds hs) hh]
  constructor
  · intro h s hs r hr hne
    rcases lt_trichotomy r (p 1) with hlt | heq | hgt
    · exact absurd ⟨r, hlt, hr⟩ (h s hs)
    · subst heq
      rcases horizontalAt_same_edge hr hh with rfl | rfl
      · exact absurd rfl hne
      · exact absurd hs (swap_not_mem_bonds P hpq)
    · exact hgt
  · rintro h s hs ⟨r, hr, hsr⟩
    have hne : s ≠ (p, q) := by
      rintro rfl; exact absurd hsr.1 (by simp only; omega)
    exact absurd (h s hs r hsr hne) (by omega)

/-- **VIS0, lowest crossing.**  If a simple path has a horizontal bond in column `c` (it
crosses the column), then exactly one horizontal bond of the path in column `c` is
south-visible; it is the one of least row.  No existence is claimed without a crossing. -/
theorem lowestCrossing_existsUnique (P : LatticePath 2) (c : ℤ)
    (hcross : ∃ s ∈ P.bonds, ∃ r, HorizontalAt s c r) :
    ∃! s : Segment, s ∈ P.bonds ∧ HorizontalAt s c (s.1 1) ∧
      VisibleFrom (pathObstacles P) south s.1 s.2 := by
  classical
  let S : Finset Segment := (P.bonds.filter fun s => decide (HorizontalAt s c (s.1 1))).toFinset
  have memS : ∀ s, s ∈ S ↔ s ∈ P.bonds ∧ HorizontalAt s c (s.1 1) := by
    intro s; simp [S]
  have hrow : ∀ s r, HorizontalAt s c r → HorizontalAt s c (s.1 1) := by
    intro s r h; rw [h.1]; exact h
  obtain ⟨s0, hs0, r0, hr0⟩ := hcross
  have hne : S.Nonempty := ⟨s0, (memS s0).mpr ⟨hs0, hrow s0 r0 hr0⟩⟩
  obtain ⟨m, hmS, hmin⟩ := S.exists_min_image (fun s => s.1 1) hne
  obtain ⟨hmb, hmh⟩ := (memS m).mp hmS
  have hvis : ∀ t, t ∈ P.bonds → HorizontalAt t c (t.1 1) →
      (VisibleFrom (pathObstacles P) south t.1 t.2 ↔
        ∀ s ∈ P.bonds, ∀ r, HorizontalAt s c r → s ≠ t → t.1 1 < r) := by
    intro t ht hth
    exact visible_openRay P (p := t.1) (q := t.2) ht hth
  refine ⟨m, ⟨hmb, hmh, ?_⟩, ?_⟩
  · rw [hvis m hmb hmh]
    intro s hs r hr hsm
    have hle : m.1 1 ≤ s.1 1 := hmin s ((memS s).mpr ⟨hs, hrow s r hr⟩)
    have hsr : s.1 1 = r := hr.1
    rcases lt_or_eq_of_le hle with hlt | heq
    · omega
    · exfalso
      rw [heq] at hmh
      rcases horizontalAt_same_edge (hrow s r hr) hmh with h | h
      · exact hsm h
      · exact swap_not_mem_bonds P hmb (h ▸ hs)
  · rintro t ⟨htb, hth, htv⟩
    by_contra htm
    have h1 := (hvis t htb hth).mp htv m hmb (m.1 1) hmh (Ne.symm htm)
    have h2 : m.1 1 ≤ t.1 1 := hmin t ((memS t).mpr ⟨htb, hth⟩)
    omega

/-! ### VIS4: sign transport -/

/-- Reflection of a microgrid point in the coordinate axis `i`. -/
def reflectPoint (i : Fin 2) (x : Point) : Point :=
  if i = 0 then (-x.1, x.2) else (x.1, -x.2)

/-- Reflection of a segment (both endpoints). -/
def reflectSegment (i : Fin 2) (s : Segment) : Segment :=
  (reflectPosition i s.1, reflectPosition i s.2)

@[simp] theorem reflectPoint_reflectPoint (i : Fin 2) (x : Point) :
    reflectPoint i (reflectPoint i x) = x := by
  fin_cases i <;> simp [reflectPoint]

@[simp] theorem reflectSegment_reflectSegment (i : Fin 2) (s : Segment) :
    reflectSegment i (reflectSegment i s) = s := by
  simp [reflectSegment]

theorem reflectSegment_injective (i : Fin 2) : Function.Injective (reflectSegment i) := by
  intro a b h; simpa using congrArg (reflectSegment i) h

theorem reflectPosition_zero_apply (p : Position 2) :
    reflectPosition 0 p 0 = -p 0 ∧ reflectPosition 0 p 1 = p 1 := by
  simp [reflectPosition]

theorem reflectPosition_one_apply (p : Position 2) :
    reflectPosition 1 p 0 = p 0 ∧ reflectPosition 1 p 1 = -p 1 := by
  simp [reflectPosition]

theorem scale4Position_reflect (i : Fin 2) (p : Position 2) :
    scale4Position (reflectPosition i p) = reflectPoint i (scale4Position p) := by
  fin_cases i <;> simp [scale4Position, reflectPoint, reflectPosition]

theorem scale4Midpoint_reflect (i : Fin 2) (p q : Position 2) :
    scale4Midpoint (reflectPosition i p) (reflectPosition i q) =
      reflectPoint i (scale4Midpoint p q) := by
  fin_cases i <;> simp [scale4Midpoint, reflectPoint, reflectPosition] <;> ring

theorem stepVector_reflect (i : Fin 2) (e : Direction 2) :
    stepVector (reflectDirection i e) = reflectPoint i (stepVector e) := by
  unfold stepVector
  rw [← reflectPosition_step]
  fin_cases i <;> simp [Point.ofPosition, reflectPoint, reflectPosition]

theorem onSegment_reflect (i : Fin 2) (a b x : Point) :
    OnSegment (reflectPoint i a) (reflectPoint i b) (reflectPoint i x) ↔ OnSegment a b x := by
  fin_cases i <;> simp only [OnSegment, reflectPoint] <;> simp <;> omega

theorem onOpenRay_reflect (i : Fin 2) (m : Point) (e : Direction 2) (x : Point) :
    OnOpenRay (reflectPoint i m) (reflectDirection i e) (reflectPoint i x) ↔ OnOpenRay m e x := by
  unfold OnOpenRay
  rw [stepVector_reflect]
  fin_cases i <;> rcases direction_cases e with rfl | rfl | rfl | rfl <;>
    simp only [reflectPoint, stepVector_east, stepVector_west, stepVector_north,
      stepVector_south] <;> simp <;>
    exact ⟨fun ⟨k, hk, h1, h2⟩ => ⟨k, hk, by omega, by omega⟩,
      fun ⟨k, hk, h1, h2⟩ => ⟨k, hk, by omega, by omega⟩⟩

/-- **VIS4 — sign transport of visibility** (plan §7.10 `visible_signTransport`).  The
reflection in the coordinate axis `i`, applied together to the bond, the viewing direction
and the obstacle set, preserves visibility in both directions. -/
theorem visible_signTransport (i : Fin 2) (O : Set Segment) (e : Direction 2)
    (p q : Position 2) :
    VisibleFrom (reflectSegment i '' O) (reflectDirection i e) (reflectPosition i p)
        (reflectPosition i q) ↔ VisibleFrom O e p q := by
  have key : ∀ (O : Set Segment) (e : Direction 2) (p q : Position 2), VisibleFrom O e p q →
      VisibleFrom (reflectSegment i '' O) (reflectDirection i e) (reflectPosition i p)
        (reflectPosition i q) := by
    intro O e p q h s hs x hx hhit
    obtain ⟨s0, hs0, rfl⟩ := hs
    rw [scale4Midpoint_reflect, ← reflectPoint_reflectPoint i x, onOpenRay_reflect] at hx
    apply h s0 hs0 (reflectPoint i x) hx
    unfold SegmentHits at hhit ⊢
    rw [← onSegment_reflect i, reflectPoint_reflectPoint, ← scale4Position_reflect,
      ← scale4Position_reflect]
    exact hhit
  constructor
  · intro h
    have h' := key _ _ _ _ h
    rwa [Set.image_image, reflectDirection_reflectDirection, reflectPosition_reflectPosition,
      reflectPosition_reflectPosition, show (fun s => reflectSegment i (reflectSegment i s)) = id
        from funext (reflectSegment_reflectSegment i), Set.image_id] at h'
  · exact key O e p q

/-- Reflection of a lattice path (VIS4: simplicity and incidence are transported). -/
def LatticePath.reflect (i : Fin 2) (P : LatticePath 2) : LatticePath 2 :=
  P.map (reflectPosition i) (reflectPosition_injective i) (fun _ _ h => adjacent_reflect i h)

/-- The obstacles of the reflected path are the reflected obstacles. -/
theorem obstacles_reflect (i : Fin 2) (P : LatticePath 2) :
    pathObstacles (LatticePath.reflect i P) = reflectSegment i '' pathObstacles P := by
  ext s
  simp only [pathObstacles, LatticePath.reflect, LatticePath.bonds_map, Set.mem_ofPred_eq,
    List.mem_map, Set.mem_image]
  rfl

theorem mem_bonds_reflect (i : Fin 2) (P : LatticePath 2) {s : Segment} :
    reflectSegment i s ∈ (LatticePath.reflect i P).bonds ↔ s ∈ P.bonds := by
  have := congrArg (fun A => reflectSegment i s ∈ A) (obstacles_reflect i P)
  simp only [pathObstacles, Set.mem_ofPred_eq, Set.mem_image] at this
  rw [this]
  constructor
  · rintro ⟨t, ht, hts⟩
    rwa [← reflectSegment_injective i hts]
  · intro h; exact ⟨s, h, rfl⟩

/-- `x ↦ -x` maps column `c` to column `-c-1` and keeps rows. -/
theorem horizontalAt_reflect_zero (s : Segment) (c r : ℤ) :
    HorizontalAt (reflectSegment 0 s) (-c - 1) r ↔ HorizontalAt s c r := by
  simp only [HorizontalAt, reflectSegment, (reflectPosition_zero_apply _).1,
    (reflectPosition_zero_apply _).2]
  omega

/-- `y ↦ -y` keeps columns and maps row `r` to `-r`. -/
theorem horizontalAt_reflect_one (s : Segment) (c r : ℤ) :
    HorizontalAt (reflectSegment 1 s) c (-r) ↔ HorizontalAt s c r := by
  simp only [HorizontalAt, reflectSegment, (reflectPosition_one_apply _).1,
    (reflectPosition_one_apply _).2]
  omega

/-- `x ↦ -x` swaps east and west (the east/west sign of a horizontal bond). -/
theorem reflectDirection_zero_east : reflectDirection 0 east = west ∧
    reflectDirection 0 west = east ∧ reflectDirection 0 north = north ∧
    reflectDirection 0 south = south := by decide

/-- `y ↦ -y` swaps north and south. -/
theorem reflectDirection_one_north : reflectDirection 1 north = south ∧
    reflectDirection 1 south = north ∧ reflectDirection 1 east = east ∧
    reflectDirection 1 west = west := by decide

/-- **North instance, by sign transport.**  A horizontal bond of a simple path in column
`c` is visible from the north iff every other horizontal bond of the path in column `c`
lies strictly below it. -/
theorem visible_north_iff (P : LatticePath 2) {p q : Position 2} (hpq : (p, q) ∈ P.bonds)
    {c : ℤ} (hh : HorizontalAt (p, q) c (p 1)) :
    VisibleFrom (pathObstacles P) north p q ↔
      ∀ s ∈ P.bonds, ∀ r, HorizontalAt s c r → s ≠ (p, q) → r < p 1 := by
  rw [← visible_signTransport 1, reflectDirection_one_north.1, ← obstacles_reflect]
  have hpq' : reflectSegment 1 (p, q) ∈ (LatticePath.reflect 1 P).bonds :=
    (mem_bonds_reflect 1 P).mpr hpq
  have hp1 : reflectPosition 1 p 1 = -p 1 := (reflectPosition_one_apply p).2
  have hh' : HorizontalAt (reflectPosition 1 p, reflectPosition 1 q) c
      (reflectPosition 1 p 1) := by
    rw [hp1]; exact (horizontalAt_reflect_one (p, q) c (p 1)).mpr hh
  rw [visible_openRay (LatticePath.reflect 1 P) hpq' hh', hp1]
  constructor
  · intro h s hs r hr hne
    have := h (reflectSegment 1 s) ((mem_bonds_reflect 1 P).mpr hs) (-r)
      ((horizontalAt_reflect_one s c r).mpr hr)
      (fun heq => hne (reflectSegment_injective 1 heq))
    omega
  · intro h s' hs' r' hr' hne
    have hs : reflectSegment 1 s' ∈ P.bonds := by
      rw [← mem_bonds_reflect 1 P, reflectSegment_reflectSegment]; exact hs'
    have hr : HorizontalAt (reflectSegment 1 s') c (-r') := by
      rw [← horizontalAt_reflect_one (reflectSegment 1 s') c (-r'), reflectSegment_reflectSegment,
        neg_neg]
      exact hr'
    have hne' : reflectSegment 1 s' ≠ (p, q) := by
      intro heq
      apply hne
      conv_lhs => rw [← reflectSegment_reflectSegment 1 s']
      rw [heq]; rfl
    have := h _ hs (-r') hr hne'
    omega

/-! ### Non-vacuity -/

/-- The path `(0,0) → (1,0) → (1,1) → (0,1)`: two horizontal bonds in column `0`, at rows
`0` and `1`, joined by a vertical bond. -/
def examplePath : LatticePath 2 where
  vertices := [pos2 0 0, pos2 1 0, pos2 1 1, pos2 0 1]
  ne_nil := by simp
  chain := by
    refine List.IsChain.cons_cons ⟨east, ?_⟩ (List.IsChain.cons_cons ⟨north, ?_⟩
      (List.IsChain.cons_cons ⟨west, ?_⟩ (List.IsChain.singleton _))) <;>
      funext j <;> fin_cases j <;>
      simp [east, west, north, Direction.step, AxisSign.coefficient, Position.translate,
        Pi.single_apply]
  nodup := by decide

theorem examplePath_bonds :
    examplePath.bonds = [(pos2 0 0, pos2 1 0), (pos2 1 0, pos2 1 1), (pos2 1 1, pos2 0 1)] :=
  rfl

/-- **Non-vacuity of VIS0 and VIS4.**  In `examplePath` the bottom bond `(0,0)–(1,0)` is
south-visible and is the unique lowest crossing of column `0`; the top bond `(1,1)–(0,1)` is
not south-visible (the bottom bond lies below it) but is north-visible. -/
theorem example_visibility :
    VisibleFrom (pathObstacles examplePath) south (pos2 0 0) (pos2 1 0) ∧
      ¬VisibleFrom (pathObstacles examplePath) south (pos2 1 1) (pos2 0 1) ∧
      VisibleFrom (pathObstacles examplePath) north (pos2 1 1) (pos2 0 1) ∧
      (∃! s : Segment, s ∈ examplePath.bonds ∧ HorizontalAt s 0 (s.1 1) ∧
        VisibleFrom (pathObstacles examplePath) south s.1 s.2) := by
  have hb : (pos2 0 0, pos2 1 0) ∈ examplePath.bonds := by rw [examplePath_bonds]; simp
  have ht : (pos2 1 1, pos2 0 1) ∈ examplePath.bonds := by rw [examplePath_bonds]; simp
  have hhb : HorizontalAt (pos2 0 0, pos2 1 0) 0 ((pos2 0 0) 1) := by decide
  have hht : HorizontalAt (pos2 1 1, pos2 0 1) 0 ((pos2 1 1) 1) := by decide
  have cases3 : ∀ s ∈ examplePath.bonds, s = (pos2 0 0, pos2 1 0) ∨
      s = (pos2 1 0, pos2 1 1) ∨ s = (pos2 1 1, pos2 0 1) := by
    intro s hs; rw [examplePath_bonds] at hs; simpa using hs
  refine ⟨?_, ?_, ?_, lowestCrossing_existsUnique examplePath 0 ⟨_, hb, _, hhb⟩⟩
  · rw [visible_openRay examplePath hb hhb]
    intro s hs r hr hne
    rcases cases3 s hs with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact absurd hr (by unfold HorizontalAt; simp)
    · have := hr.1; simp at this; simp; omega
  · rw [visible_openRay examplePath ht hht]
    intro h
    have := h _ hb 0 (by decide) (by decide)
    simp at this
  · rw [visible_north_iff examplePath ht hht]
    intro s hs r hr hne
    rcases cases3 s hs with rfl | rfl | rfl
    · have := hr.1; simp at this; simp; omega
    · exact absurd hr (by unfold HorizontalAt; simp)
    · exact absurd rfl hne

end Planar
end Geometry
end Tile
