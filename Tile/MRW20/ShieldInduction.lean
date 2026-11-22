/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.Definitions
import Tile.MRW20.RegionD
import Tile.MRW20.Route.Candidate

/-!
# MRW20 Lemma 3.1, the induction (row 36 and sub-rows 36a–36k)

MRW20 PLAN v10 §2 rows **36–36k** (mrw. 1908–2366): the induction of Lemma 3.1 on a triple
`(u_n, m_n, v_n)` of indices of `P` and a one-ended curve `f_n` (draft
`reading-S2b-the source analysis.lean`, adapted to the existing carriers).

Reading at scale four (as in `Workspace`/`Dominant`):
* `w = P_iP_j` acts on micro points as `shiftPt P i j q = 4q·w`;
* `E[P_{a..b}] + q·w` is `TransEmb P i j a b q` (micro points `t ∈ [4a, 4b]` of `E[P]`,
  translated); `[P_k, l^k(0)]` is `ExitHalfPoint P k` (micro points `t ∈ [4k, 4k+2]`);
* the one-ended curve `f_n` is a map `f : ℤ → Point` read on `z ≤ 0`, normalised so that its
  endpoint `pos(P_{m_n})` is `f 0`; below the cutoff `a ≤ 0` it is the south ray
  `L_{m₀} + s_n·w` (`f (a − n) = domRayPt P m₀ n + s_n·w`).
  Two unit-step lattice curves meet in the plane iff they share a micro point, so every
  intersection in H2–H4 is read on micro points (edge-aware, draft (a)4).

Rows in this module:
* row 36 data: `StateCurveShape` (H1), `StateCurveInWorkspace` (H2), `StateCurveSeparated`
  (H3), `StateBoundaryPoint` (the curve `g_n`), `StateContact` (H4), `PartialState` (H1–H3),
  `OrdinaryState` (H1–H4), `SpecialState` (special case with SC-H4′, row 36c),
  `PumpsWithVector`, `MacroTransition` (X4-1 §8 packaging);
* row 36b, H1–H3 of the initial curve `f₀ = L_{m₀}^←`: `IsShield.initial_partialState`;
* row 36e: `ContactCandidate`, `ExtremalContact`, `IsShield.exists_extremal_contact`
  (finite nonempty lexicographic maximum; consumes row 14a `x(P_iP_j) > 0`),
  `ExtremalContact.index_unique`;
* row 36i data: `caseBCurve`, `caseBCutoff` (`f_{n+1} = concat(f_n, E[P_{a..m_n}]^←) + t·w`);
* row 36k: `macro_measure_decreases`, `IsShield.ordinary_state_termination` (well-founded
  recursion on `k − m` over completed ordinary-state macro-transitions).
-/

namespace Tile
namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

/-! ## Row 36: carriers -/

section Carriers

variable {law : Model.InteractionLaw (GluePort Label)}

/-- **Row 36 helper.** The micro displacement `q·P_iP_j` (scale four). -/
def shiftPt (P : TypedPath 2 law) (i j : ℕ) (q : ℤ) : Point :=
  (4 * (q * (pathPos P j 0 - pathPos P i 0)), 4 * (q * (pathPos P j 1 - pathPos P i 1)))

/-- **Row 36 helper.** `x ∈ E[P_{a..b}] + q·P_iP_j`: a micro point `t ∈ [4a, 4b]` of `E[P]`,
translated by `q·P_iP_j`. -/
def TransEmb (P : TypedPath 2 law) (i j a b : ℕ) (q : ℤ) (x : Point) : Prop :=
  ∃ t, 4 * a ≤ t ∧ t ≤ 4 * b ∧ x = embPt P t + shiftPt P i j q

/-- **Row 36 helper** (mrw. 1936, 1945).  `x` is on the closed exit half-segment
`[P_k, l^k(0)]`: a micro point `t ∈ [4k, 4k + 2]` of `E[P]`. -/
def ExitHalfPoint (P : TypedPath 2 law) (k : ℕ) (x : Point) : Prop :=
  ∃ t, 4 * k ≤ t ∧ t ≤ 4 * k + 2 ∧ embPt P t = x

/-- **Row 36 helper.** The point `L_m(n)` of the south ray from `pos(P_m)` (`domRay`). -/
def domRayPt (P : TypedPath 2 law) (m n : ℕ) : Point :=
  (4 * pathPos P m 0, 4 * pathPos P m 1 - n)

/-- **Row 36, H1(b) piece** (mrw. 1929–1931).  On the parameter window `[b, b + 4(q − p)]`
the curve `f` runs along `E[P_{p..q}] + r·P_iP_j`, forward (`rev = false`) or reversed. -/
def CurvePiece (P : TypedPath 2 law) (i j : ℕ) (f : ℤ → Point) (b : ℤ) (p q r : ℕ)
    (rev : Bool) : Prop :=
  ∀ n : ℕ, n ≤ 4 * (q - p) →
    f (b + n) = embPt P (if rev then 4 * q - n else 4 * p + n) + shiftPt P i j r

/-- **Row 36, H1** (mrw. 1928–1931).  `f` (read on `z ≤ 0`) is a simple curve which is the
concatenation of (a) `L_{m₀}^← + s·P_iP_j` (the parameters `z ≤ a`) and (b) a concatenation of
embeddings of translations (by `r·P_iP_j`, `r ≥ 0`) of segments `P_{p..q}` of `P_{i+1..k}`
(the window `[a, 0]`, pieces seamed at their end tiles, zero-length pieces allowed), ending at
`f 0 = pos(P_m)` with `i + 1 ≤ m ≤ k`.  `s` and the cutoff `a` are the data of H1 (draft (a)2). -/
structure StateCurveShape (P : TypedPath 2 law) (i j k m₀ m s : ℕ) (a : ℤ) (f : ℤ → Point) :
    Prop where
  cutoff_nonpos : a ≤ 0
  step : ∀ z : ℤ, z < 0 → UnitStep (f z) (f (z + 1))
  simple : ∀ z z' : ℤ, z ≤ 0 → z' ≤ 0 → f z = f z' → z = z'
  endpoint : f 0 = scale4Position (pathPos P m)
  tail : ∀ n : ℕ, f (a - n) = domRayPt P m₀ n + shiftPt P i j s
  pieces : ∃ (N : ℕ) (b : ℕ → ℤ) (p q r : ℕ → ℕ) (rev : ℕ → Bool), b 0 = a ∧ b N = 0 ∧
    ∀ l < N, i + 1 ≤ p l ∧ p l ≤ q l ∧ q l ≤ k ∧
      b (l + 1) = b l + 4 * ((q l : ℤ) - p l) ∧ CurvePiece P i j f (b l) (p l) (q l) (r l) (rev l)
  m_lo : i + 1 ≤ m
  m_hi : m ≤ k

/-- **Row 36, the curve `g_n`** (mrw. 1937–1939):
`g_n = concat(f_n, E[P_{m..k}], [P_k, l^k(0)], l^k)`, as a set of micro points. -/
def StateBoundaryPoint (P : TypedPath 2 law) (k m : ℕ) (f : ℤ → Point) (x : Point) : Prop :=
  (∃ z : ℤ, z ≤ 0 ∧ f z = x) ∨ (∃ t, 4 * m ≤ t ∧ t ≤ 4 * k + 2 ∧ embPt P t = x) ∨
    OnOpenRay (glueMid P k) north x

/-- **Row 36b helper.** The initial curve `f₀ = L_{m₀}^←` (mrw. 1978), normalised with
endpoint `f₀ 0 = pos(P_{m₀})`. -/
def initialCurve (P : TypedPath 2 law) (m₀ : ℕ) : ℤ → Point :=
  fun z => (4 * pathPos P m₀ 0, 4 * pathPos P m₀ 1 + z)

/-- **Row 36i helper** (mrw. 2108–2109).  The Case-B curve
`f_{n+1} = concat(f_n, E[P_{a..m}]^←) + t·P_iP_j`, normalised with endpoint at `0`:
the old curve is shifted by `4(m − a)` parameters, the window `[−4(m − a), 0]` runs along
`E[P_{a..m}]` backwards from `P_m` to `P_a`. -/
def caseBCurve (P : TypedPath 2 law) (i j a m t : ℕ) (f : ℤ → Point) : ℤ → Point :=
  fun z => if z ≤ -(4 * ((m : ℤ) - a)) then f (z + 4 * ((m : ℤ) - a)) + shiftPt P i j t
    else embPt P (4 * a + (-z).toNat) + shiftPt P i j t

/-- **Row 36i helper.** The cutoff of `caseBCurve` (the old cutoff, shifted). -/
def caseBCutoff (a m : ℕ) (a₀ : ℤ) : ℤ := a₀ - 4 * ((m : ℤ) - a)

/-- **Row 36e helper** (mrw. 2099–2101).  `(a, t)` is a contact: `u ≤ a ≤ m`, `t ≥ 1` and
`pos(P_a) + t·P_iP_j = pos(P_{m'})` for some `m' ∈ {i+1, …, k}`. -/
def ContactCandidate (P : TypedPath 2 law) (i j k u m a t m' : ℕ) : Prop :=
  u ≤ a ∧ a ≤ m ∧ 1 ≤ t ∧ i + 1 ≤ m' ∧ m' ≤ k ∧
    pathPos P a + (t : ℤ) • (pathPos P j - pathPos P i) = pathPos P m'

/-- **Row 36e** (mrw. 2099–2101).  `(a, t)` is the largest contact pair, ordered first by `a`,
then by `t`, with target index `m'` (`m_{n+1}`). -/
structure ExtremalContact (P : TypedPath 2 law) (i j k u m a t m' : ℕ) : Prop where
  cand : ContactCandidate P i j k u m a t m'
  max : ∀ a' t' q, ContactCandidate P i j k u m a' t' q → a' < a ∨ (a' = a ∧ t' ≤ t)

/-- **Row 36k helper.** The measure `k − m` of a state. -/
def stateMeasure (k m : ℕ) : ℕ := k - m

end Carriers

/-! ## Row 36: states -/

section States

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- **Row 36, H2** (mrw. 1932).  `f` is entirely in `C` and meets `c` exactly once, at its
endpoint `f 0 = pos(P_m)`. -/
def StateCurveInWorkspace (h : IsShield S P i j k) (f : ℤ → Point) : Prop :=
  ∀ z : ℤ, z ≤ 0 → h.cut.ClosedRight (f z) ∧ (h.cut.OnCut (f z) ↔ z = 0)

/-- **Row 36, H3** (mrw. 1933–1934).  For every integer `q > 0`, `f + q·P_iP_j` meets neither
`f` nor `c`. -/
def StateCurveSeparated (h : IsShield S P i j k) (f : ℤ → Point) : Prop :=
  ∀ q : ℕ, 1 ≤ q → (∀ z z' : ℤ, z ≤ 0 → z' ≤ 0 → f z + shiftPt P i j q ≠ f z') ∧
    ∀ z : ℤ, z ≤ 0 → ¬h.cut.OnCut (f z + shiftPt P i j q)

/-- **Row 36, H4** (mrw. 1935–1939, typed form B7).  `i + 1 ≤ u ≤ m ≤ v ≤ k`,
`pos(P_u) + P_iP_j = pos(P_v)` with `P_u`, `P_v` of the same tile type (typed H4, B7: the
seam of the pump), and `E[P_{u..m}] + P_iP_j` meets `c` and `g_n` only at
`pos(P_v)` (that point is on both: `i + 1 ≤ v ≤ k`). -/
structure StateContact (h : IsShield S P i j k) (u m v : ℕ) (f : ℤ → Point) : Prop where
  lo : i + 1 ≤ u
  um : u ≤ m
  mv : m ≤ v
  hi : v ≤ k
  shift : pathPos P v - pathPos P u = pathPos P j - pathPos P i
  typed : (pathNode P u).2 = (pathNode P v).2
  cut_once : ∀ x, TransEmb P i j u m 1 x → h.cut.OnCut x → x = scale4Position (pathPos P v)
  bdry_once : ∀ x, TransEmb P i j u m 1 x → StateBoundaryPoint P k m f x →
    x = scale4Position (pathPos P v)

/-- **Rows 36i/36j** (S40): H1–H3 only.  Not an ordinary state. -/
structure PartialState (h : IsShield S P i j k) (m₀ m s : ℕ) (a : ℤ) (f : ℤ → Point) :
    Prop where
  shape : StateCurveShape P i j k m₀ m s a f
  inC : StateCurveInWorkspace h f
  sep : StateCurveSeparated h f

/-- **Row 36** (mrw. 1923–1940).  An ordinary induction state `(u, m, v, f)`: exactly H1–H4.
`m₀` is the dominant index of the shield (row 21) and `s, a` the H1 data. -/
structure OrdinaryState (h : IsShield S P i j k) (m₀ u m v s : ℕ) (a : ℤ) (f : ℤ → Point) :
    Prop extends PartialState h m₀ m s a f where
  contact : StateContact h u m v f

/-- **Row 36c, the special case** (mrw. 1942–1946; SC-H4′, D1.3).  H1–H3, `i + 1 ≤ u ≤ m ≤ k`,
`v = k`: `pos(P_u) + P_iP_j = pos(P_k)` (same tile type, typed seam) and `pos(P_{u+1}) + P_iP_j =
pos(P_{k+1})`, and `E[P_{u..m}] + P_iP_j` meets `c`, and `g_n`, only inside `[P_k, l^k(0)]`. -/
structure SpecialState (h : IsShield S P i j k) (m₀ u m s : ℕ) (a : ℤ) (f : ℤ → Point) :
    Prop extends PartialState h m₀ m s a f where
  lo : i + 1 ≤ u
  um : u ≤ m
  m_le_k : m ≤ k
  shift_k : pathPos P k - pathPos P u = pathPos P j - pathPos P i
  typed : (pathNode P u).2 = (pathNode P k).2
  shift_k1 : pathPos P (k + 1) - pathPos P (u + 1) = pathPos P j - pathPos P i
  cut_half : ∀ x, TransEmb P i j u m 1 x → h.cut.OnCut x → ExitHalfPoint P k x
  bdry_half : ∀ x, TransEmb P i j u m 1 x → StateBoundaryPoint P k m f x → ExitHalfPoint P k x

variable (S P) in
/-- **Rows 36, 36c, 36h, 36j** (Def. 6 with vector, draft (a)9).  `P` is pumpable with pumping
vector `P_iP_j`: some pair `p < q` pumps and `P_pP_q = P_iP_j` (the left disjunct of
`ShieldLemmaStatement`). -/
def PumpsWithVector (i j : ℕ) : Prop :=
  ∃ p q, ∃ (hpq : p < q) (hq : q < P.nodes.length), PumpsAt S P p q hpq hq ∧
    pathPos P q - pathPos P p = pathPos P j - pathPos P i

/-- **Row 36, one completed macro-transition** (X4-1 §8).  From an ordinary state with middle
index `m`: `P` pumps with vector `P_iP_j`, or there is an ordinary state with a strictly larger
middle index.  The Claim-R intermediate tuple is never an output. -/
def MacroTransition (h : IsShield S P i j k) (m₀ m : ℕ) : Prop :=
  PumpsWithVector S P i j ∨
    ∃ u' m' v' s' : ℕ, ∃ a' : ℤ, ∃ f' : ℤ → Point, m < m' ∧ OrdinaryState h m₀ u' m' v' s' a' f'

end States

/-! ## Row 36b: H1–H3 of the initial curve -/

section Init

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ : ℕ}

theorem shiftPt_zero (P : TypedPath 2 S.glue.interactionLaw) (i j : ℕ) :
    shiftPt P i j 0 = (0, 0) := by
  simp [shiftPt]

/-- **Row 36b, H1–H3 for `f₀ = L_{m₀}^←`** (mrw. 1977–1993, `s₀ = 0`).  H1: `f₀` is the
reversed ray followed by the zero-length segment `pos(P_{m₀})`.  H2: by Claim 3.7 `f₀ ⊆ C`,
and off `pos(P_{m₀})` it is strictly right of `c`.  H3: `f₀ + q·P_iP_j` lies on the tile column
`4(x_{m₀} + q·v_x)`, east of `f₀` (`v_x > 0`), and is the ray `L_{m₀} + q·P_iP_j`, which misses
`E[P_{i+1..k}]` (Claim 3.6) and hence `c` (`offCut_column`). -/
theorem IsShield.initial_partialState (h : IsShield S P i j k) (hm : IsDominant P i j k m₀) :
    PartialState h m₀ m₀ 0 0 (initialCurve P m₀) := by
  have hk := h.lt_len
  have hlo := hm.eligible.lo
  have hhi := hm.eligible.hi
  have hv := h.vector_east
  refine ⟨⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro z _
    right; right; left
    refine ⟨rfl, ?_⟩
    simp only [initialCurve]
    ring
  · intro z z' _ _ e
    have := (Prod.ext_iff.mp e).2
    simp only [initialCurve] at this
    omega
  · simp [initialCurve, scale4Position]
  · intro n
    rw [Nat.cast_zero, shiftPt_zero]
    simp only [initialCurve, domRayPt, Prod.mk_add_mk, add_zero]
    refine Prod.ext rfl ?_
    dsimp only
    ring
  · refine ⟨1, fun _ => 0, fun _ => m₀, fun _ => m₀, fun _ => 0, fun _ => false, rfl, rfl, ?_⟩
    intro l _
    refine ⟨hlo, le_rfl, hhi, by simp, ?_⟩
    intro n hn
    have hn0 : n = 0 := by omega
    subst hn0
    dsimp only
    rw [Nat.cast_zero, shiftPt_zero]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.cast_zero, Prod.mk_add_mk]
    rw [embPt_tile P (by omega)]
    simp [initialCurve, scale4Position]
  · exact hlo
  · exact hhi
  · intro z hz
    rcases eq_or_lt_of_le hz with rfl | hz
    · have hon : h.cut.OnCut (initialCurve P m₀ 0) := by
        have := h.onCut_segPt (n := m₀) (t := 0) (by omega) hhi (by omega) (by omega)
          (fun _ => by omega)
        rw [segPt_zero] at this
        simpa [initialCurve, scale4Position] using this
      exact ⟨Or.inl hon, iff_of_true hon rfl⟩
    · have hray : initialCurve P m₀ z ∈ domRay P m₀ :=
        ⟨rfl, by simp only [initialCurve]; omega⟩
      have hne : initialCurve P m₀ z ≠ scale4Position (pathPos P m₀) := by
        intro e
        have := (Prod.ext_iff.mp e).2
        simp only [initialCurve, scale4Position] at this
        omega
      have hR := (h.claim37 hm).2 _ hray hne
      exact ⟨Or.inr hR, iff_of_false hR.1 (by omega)⟩
  · intro q hq
    have hqv : 0 < (q : ℤ) * (pathPos P j 0 - pathPos P i 0) :=
      mul_pos (by exact_mod_cast hq) (by omega)
    refine ⟨?_, ?_⟩
    · intro z z' _ _ e
      have := (Prod.ext_iff.mp e).1
      simp only [initialCurve, shiftPt, Prod.fst_add] at this
      omega
    · intro z hz
      refine h.offCut_column (c := pathPos P m₀ 0 + q * (pathPos P j 0 - pathPos P i 0))
        (by simp only [initialCurve, shiftPt, Prod.fst_add]; ring) ?_
      intro t h1 h2 e
      refine (h.claim36 hm).2 q (by omega) t h1 h2 ?_
      rw [e]
      simp only [domRayShift, initialCurve, shiftPt, Prod.fst_add, Prod.snd_add,
        Set.mem_ofPred_eq]
      constructor
      · ring
      · nlinarith

end Init

/-! ## Row 36e: the extremal contact -/

section Extremal

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- **Row 36e** (mrw. 2099–2101; v10 sign-off P10-3 §3.1).  For an H4 state the contact set
is nonempty (`(u, 1, v)`) and finite (one exponent `t` per target since `x(P_iP_j) > 0`,
row 14a), so it has a lexicographically largest pair `(a, t)`.  No confinement is bundled. -/
theorem IsShield.exists_extremal_contact (h : IsShield S P i j k) {u m v : ℕ}
    {f : ℤ → Point} (hc : StateContact h u m v f) :
    ∃ a t m', ExtremalContact P i j k u m a t m' := by
  classical
  have hv := h.vector_east
  have hum := hc.um
  have hmv := hc.mv
  have hvk := hc.hi
  set B : ℕ := 2 * ∑ n ∈ Finset.range (k + 1), (pathPos P n 0).natAbs with hB
  have habs : ∀ n ≤ k, ((pathPos P n 0).natAbs : ℤ) ≤ ∑ n ∈ Finset.range (k + 1),
      ((pathPos P n 0).natAbs : ℤ) := fun n hn =>
    Finset.single_le_sum (f := fun n => ((pathPos P n 0).natAbs : ℤ)) (fun _ _ => by positivity)
      (Finset.mem_range.mpr (by omega))
  -- every candidate exponent is bounded by `B`
  have hbound : ∀ a t q, ContactCandidate P i j k u m a t q → t ≤ B := by
    rintro a t q ⟨-, ham, ht, -, hq, e⟩
    have e0 := congrFun e 0
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e0
    have h1 : (t : ℤ) ≤ t * (pathPos P j 0 - pathPos P i 0) := by
      have : (1 : ℤ) ≤ pathPos P j 0 - pathPos P i 0 := by omega
      nlinarith
    have ha := habs a (by omega)
    have hq' := habs q hq
    have hsum : (B : ℤ) = 2 * ∑ n ∈ Finset.range (k + 1), ((pathPos P n 0).natAbs : ℤ) := by
      rw [hB]; push_cast; rfl
    have hx1 : pathPos P q 0 ≤ ((pathPos P q 0).natAbs : ℤ) := Int.le_natAbs
    have hx2 : -pathPos P a 0 ≤ ((pathPos P a 0).natAbs : ℤ) := by
      rw [← Int.natAbs_neg]; exact Int.le_natAbs
    have : (t : ℤ) ≤ B := by linarith
    exact_mod_cast this
  let F : Finset (ℕ × ℕ) := ((Finset.range (m + 1)) ×ˢ (Finset.range (B + 1))).filter
    (fun p => ∃ q ∈ Finset.range (k + 1), ContactCandidate P i j k u m p.1 p.2 q)
  have hmemF : ∀ a t q, ContactCandidate P i j k u m a t q → (a, t) ∈ F := by
    intro a t q hcand
    have := hbound a t q hcand
    simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by have := hcand.2.1; omega, by omega⟩, q, by have := hcand.2.2.2.2.1; omega, hcand⟩
  have hu1 : ContactCandidate P i j k u m u 1 v := by
    refine ⟨le_rfl, hum, le_rfl, by have := hc.lo; omega, hvk, ?_⟩
    rw [Nat.cast_one, one_smul, ← hc.shift]
    funext x
    simp only [Pi.add_apply, Pi.sub_apply]
    omega
  obtain ⟨⟨a, t⟩, hF, hmax⟩ := F.exists_max_image (fun p => p.1 * (B + 1) + p.2)
    ⟨_, hmemF _ _ _ hu1⟩
  simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hF
  obtain ⟨⟨-, htB⟩, q, -, hq⟩ := hF
  refine ⟨a, t, q, hq, ?_⟩
  intro a' t' q' hcand
  have hle := hmax _ (hmemF _ _ _ hcand)
  have ht'B := hbound _ _ _ hcand
  dsimp only at hle
  rcases lt_trichotomy a' a with hlt | heq | hgt
  · exact Or.inl hlt
  · subst heq
    exact Or.inr ⟨rfl, by omega⟩
  · exfalso
    have : (a + 1) * (B + 1) ≤ a' * (B + 1) := Nat.mul_le_mul_right _ hgt
    rw [Nat.add_mul, one_mul] at this
    omega

/-- **Row 36e** (simplicity of `P`).  The target index of a contact is unique. -/
theorem ExtremalContact.index_unique (P : TypedPath 2 S.glue.interactionLaw) {u m a t m' q : ℕ}
    (hq : q < P.nodes.length) (hm' : m' < P.nodes.length)
    (he : pathPos P a + (t : ℤ) • (pathPos P j - pathPos P i) = pathPos P q)
    (hext : ExtremalContact P i j k u m a t m') : q = m' := by
  have e : pathPos P q = pathPos P m' := he.symm.trans hext.cand.2.2.2.2.2
  exact pathPos_inj P hq hm' e

end Extremal

/-! ## Row 36k: termination -/

section Termination

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- **Row 36k** (mrw. 2361–2366; X4-1 §8).  A completed continuing macro-transition `m < m'`
into an ordinary state (`m' ≤ v' ≤ k`) strictly decreases the measure `k − m`. -/
theorem macro_measure_decreases (h : IsShield S P i j k) {m₀ m u' m' v' s' : ℕ} {a' : ℤ}
    {f' : ℤ → Point} (hnext : OrdinaryState h m₀ u' m' v' s' a' f') (hinc : m < m') :
    stateMeasure k m' < stateMeasure k m := by
  have := hnext.contact.mv
  have := hnext.contact.hi
  unfold stateMeasure
  omega

/-- **Row 36k / row 36, well-founded recursion** (mrw. 2361–2366).  If every ordinary state
admits a completed macro-transition (rows 36a–36j, `ordinary_state_macro_step`), then from
every ordinary state the recursion on `k − m` ends in a pump with vector `P_iP_j`. -/
theorem IsShield.ordinary_state_termination (h : IsShield S P i j k) {m₀ : ℕ}
    (hstep : ∀ u m v s a f, OrdinaryState h m₀ u m v s a f → MacroTransition h m₀ m)
    {u m v s : ℕ} {a : ℤ} {f : ℤ → Point} (hst : OrdinaryState h m₀ u m v s a f) :
    PumpsWithVector S P i j := by
  suffices H : ∀ n, ∀ u m v s a f, stateMeasure k m = n → OrdinaryState h m₀ u m v s a f →
      PumpsWithVector S P i j from H _ u m v s a f rfl hst
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u m v s a f hn hst
    rcases hstep u m v s a f hst with hp | ⟨u', m', v', s', a', f', hlt, hst'⟩
    · exact hp
    · exact ih _ (hn ▸ macro_measure_decreases h hst' hlt) u' m' v' s' a' f' rfl hst'

end Termination

end MRW20
end Tile
