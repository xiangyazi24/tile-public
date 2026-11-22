/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.Cov510S
set_option autoImplicit false
set_option relaxedAutoImplicit false


namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

/-! # A local counterexample to the printed clause of Lemma 5.10(ii)

Cold Pro the source analysis, section Q3: in the one-tile-type, `m = 1` system with seed `{(6,2)}`,
the local data of conclusion 2 of Lemma 5.10 hold for an enclosing branch `D` of an `h`-successful
`P`, a candidate `Q = P_{0..10} D_{0..1} R` is `h`-successful and turns right, `glue(P_k P_{k+1})`
stays visible, the suffix-global clause (repaired form) holds with the junction glue `D_1 R_0` as
witness, but `R` has no glue on `ℓ` at all. This kernel-checks the configuration (all coordinates as
printed in the source analysis). -/

namespace Lemma510Local

/-- The all-glue tile: every side carries the single glue. -/
def tile : TileType 2 (GluePort Unit) := fun _ => some ()

/-- One tile type, strength-1 glue on every side, temperature 1, singleton seed at `(6, 2)`. -/
def sys : System 2 Unit where
  glue := ⟨fun _ => 1⟩
  tileSet := {tile}
  seed := System.SingletonRoot.raw (![6, 2] : Pos) tile
  temperature := 1
  temperature_pos := Nat.one_pos
  seed_finite := by
    rw [System.SingletonRoot.raw_support]
    exact Set.finite_singleton _
  seed_isAssembly := System.SingletonRoot.raw_isAssembly _ _
  seed_usesOnly := by
    intro p t hp
    by_cases hpo : p = (![6, 2] : Pos)
    · subst hpo
      rw [System.SingletonRoot.raw_root] at hp
      cases hp
      simp
    · rw [System.SingletonRoot.raw_of_ne _ hpo] at hp
      cases hp
  seed_stable := stable_one_of_bindingConnected
    (System.SingletonRoot.raw_bindingConnected _ _ _)

theorem temperatureOne : sys.TemperatureOne := rfl

theorem ell2_sys : ell2 sys 1 = 15 := by
  simp [ell2, sys]

/-- The tile of `sys` at an integer point. -/
def pt (q : ℤ × ℤ) : PTile Unit := (![q.1, q.2], tile)

/-- The `i`-th point of a list of integer points (default `(0,0)`). -/
def g (L : List (ℤ × ℤ)) (i : ℕ) : ℤ × ℤ := L.getD i (0, 0)

/-- Grid adjacency. -/
def adj (a b : ℤ × ℤ) : Prop :=
  (a.1 = b.1 + 1 ∧ a.2 = b.2) ∨ (a.1 + 1 = b.1 ∧ a.2 = b.2) ∨
    (a.2 = b.2 + 1 ∧ a.1 = b.1) ∨ (a.2 + 1 = b.2 ∧ a.1 = b.1)

instance (a b : ℤ × ℤ) : Decidable (adj a b) := by unfold adj; infer_instance

theorem interacts_of (p c : Pos) (d : Direction 2) (h : Position.translate d.step c = p) :
    Interacts sys (p, tile) (c, tile) := by
  refine ⟨d, h, ?_⟩
  show 0 < sys.glue.interactionLaw.strength (tile d) (tile d.opposite)
  simp [tile, sys, GluePhysics.interactionLaw]

theorem interacts_pt {a b : ℤ × ℤ} (h : adj a b) : Interacts sys (pt a) (pt b) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact interacts_of _ _ east (by
      funext k; fin_cases k <;> simp [east, Direction.step, AxisSign.coefficient,
                                  Position.translate] <;> omega)
  · exact interacts_of _ _ west (by
      funext k; fin_cases k <;> simp [west, Direction.step, AxisSign.coefficient,
                                  Position.translate] <;> omega)
  · exact interacts_of _ _ north (by
      funext k; fin_cases k <;> simp [north, Direction.step, AxisSign.coefficient,
                                  Position.translate] <;> omega)
  · exact interacts_of _ _ south (by
      funext k; fin_cases k <;> simp [south, Direction.step, AxisSign.coefficient,
                                  Position.translate] <;> omega)

theorem tl_map {L : List (ℤ × ℤ)} {i : ℕ} (h : i < L.length) : tl (L.map pt) i = pt (g L i) := by
  unfold tl g
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem h]
  rfl

theorem ps_map {L : List (ℤ × ℤ)} {i : ℕ} (h : i < L.length) :
    ps (L.map pt) i = ![(g L i).1, (g L i).2] := by
  unfold ps
  rw [tl_map h]
  rfl

theorem ps0 {L : List (ℤ × ℤ)} {i : ℕ} (h : i < L.length) : ps (L.map pt) i 0 = (g L i).1 := by
  rw [ps_map h]; rfl

theorem ps1 {L : List (ℤ × ℤ)} {i : ℕ} (h : i < L.length) : ps (L.map pt) i 1 = (g L i).2 := by
  rw [ps_map h]; rfl

theorem ps_eq_iff {L : List (ℤ × ℤ)} {i j : ℕ} (hi : i < L.length) (hj : j < L.length) :
    ps (L.map pt) i = ps (L.map pt) j ↔ g L i = g L j := by
  rw [ps_map hi, ps_map hj]
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    exact Prod.ext h0 h1
  · intro h; rw [h]

theorem mid0 {L : List (ℤ × ℤ)} {i : ℕ} (h : i + 1 < L.length) :
    mid2 (L.map pt) i 0 = (g L i).1 + (g L (i + 1)).1 := by
  unfold mid2
  rw [Pi.add_apply, ps0 (by omega), ps0 h]

theorem mid1 {L : List (ℤ × ℤ)} {i : ℕ} (h : i + 1 < L.length) :
    mid2 (L.map pt) i 1 = (g L i).2 + (g L (i + 1)).2 := by
  unfold mid2
  rw [Pi.add_apply, ps1 (by omega), ps1 h]

theorem len_map (L : List (ℤ × ℤ)) : (L.map pt).length = L.length := List.length_map _

theorem isPath_map (L : List (ℤ × ℤ))
    (h1 : ∀ i, i < L.length → i + 1 < L.length → adj (g L i) (g L (i + 1)))
    (h2 : ∀ i, i < L.length → ∀ j, j < L.length → g L i = g L j → i = j) :
    IsPath sys (L.map pt) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    rw [len_map] at hi
    rw [tl_map (by omega), tl_map hi]
    exact interacts_pt (h1 i (by omega) hi)
  · intro i j hi hj h
    rw [len_map] at hi hj
    exact h2 i hi j hj ((ps_eq_iff hi hj).1 h)

theorem growsFrom_map (L : List (ℤ × ℤ)) (hp : IsPath sys (L.map pt)) (hne : L ≠ [])
    (hvac : ∀ q ∈ L, q ≠ (6, 2)) (hseed : adj (6, 2) (g L 0)) :
    GrowsFrom sys sys.seedState (L.map pt) := by
  have h0 : 0 < L.length := List.length_pos_of_ne_nil hne
  refine ⟨hp, by simpa using hne, ?_, ?_, ?_⟩
  · intro a ha
    show System.SingletonRoot.raw (![6, 2] : Pos) tile a.1 = none
    apply System.SingletonRoot.raw_of_ne
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
    intro h
    apply hvac q hq
    have h0' := congrFun h 0
    have h1' := congrFun h 1
    exact Prod.ext h0' h1'
  · refine ⟨![6, 2], tile, ?_, ?_⟩
    · exact (System.SingletonRoot.raw_root (![6, 2] : Pos) tile :
        System.SingletonRoot.raw (![6, 2] : Pos) tile (![6, 2] : Pos) = some tile)
    · rw [tl_map h0]
      exact interacts_pt (a := (6, 2)) hseed
  · intro a ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
    simp [sys, pt]

theorem hsucc_map (L : List (ℤ × ℤ)) (hg : GrowsFrom sys sys.seedState (L.map pt))
    (h : ∀ i, i < L.length → ((g L i).2 = 10 ↔ i + 1 = L.length)) :
    HSuccessful sys 1 (L.map pt) := by
  refine ⟨hg, ?_⟩
  intro i hi
  rw [len_map] at hi ⊢
  rw [ps1 hi]
  exact h i hi

theorem vgo_iff (L : List (ℤ × ℤ)) (x2 : ℤ) (i : ℕ) :
    VisibleGlueOn (L.map pt) x2 i ↔
      i + 1 < L.length ∧ (g L i).1 + (g L (i + 1)).1 = x2 ∧
        ∀ j, j < L.length → j + 1 < L.length → j ≠ i → (g L j).1 + (g L (j + 1)).1 = x2 →
          ¬ ((g L j).2 + (g L (j + 1)).2 < (g L i).2 + (g L (i + 1)).2) := by
  unfold VisibleGlueOn HasGlue
  rw [len_map]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, by rw [← mid0 h1]; exact h2, ?_⟩
    intro j hj hj1 hji hx
    have := h3 j hj1 hji (by rw [mid0 hj1]; exact hx)
    rwa [mid1 hj1, mid1 h1] at this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, by rw [mid0 h1]; exact h2, ?_⟩
    intro j hj hji hx
    have := h3 j (by omega) hj hji (by rw [← mid0 hj]; exact hx)
    rwa [mid1 hj, mid1 h1]

theorem visible_map (L : List (ℤ × ℤ)) (i : ℕ) (hi : i + 1 < L.length)
    (hy : (g L (i + 1)).2 = (g L i).2)
    (h : ∀ j, j < L.length → j + 1 < L.length → j ≠ i →
      ¬ ((g L j).1 + (g L (j + 1)).1 = (g L i).1 + (g L (i + 1)).1 ∧
        (g L j).2 + (g L (j + 1)).2 ≤ (g L i).2 + (g L (i + 1)).2)) :
    Visible (L.map pt) i := by
  refine ⟨by unfold HasGlue; rw [len_map]; exact hi, ?_, ?_⟩
  · rw [ps1 hi, ps1 (by omega)]; exact hy
  · intro j hj hji
    unfold HasGlue at hj
    rw [len_map] at hj
    rw [mid0 hj, mid1 hj, mid0 hi, mid1 hi]
    exact h j (by omega) hj hji

theorem bounded_iff {n c : ℕ} {p : ℕ → Prop} (hp : ∀ i, p i → i < n)
    (h : ∀ i, i < n → (p i ↔ i = c))
    (hc : c < n) : ∀ i, p i ↔ i = c := by
  intro i
  constructor
  · intro hi; exact (h i (hp i hi)).1 hi
  · intro hi; subst hi; exact (h _ hc).2 rfl


theorem vgo_unique (L : List (ℤ × ℤ)) (x2 : ℤ) (c : ℕ) (hc : c < L.length)
    (h : ∀ i, i < L.length →
      ((i + 1 < L.length ∧ (g L i).1 + (g L (i + 1)).1 = x2 ∧
        ∀ j, j < L.length → j + 1 < L.length → j ≠ i → (g L j).1 + (g L (j + 1)).1 = x2 →
          ¬ ((g L j).2 + (g L (j + 1)).2 < (g L i).2 + (g L (i + 1)).2)) ↔ i = c)) :
    ∀ i, VisibleGlueOn (L.map pt) x2 i ↔ i = c := by
  intro i
  rw [vgo_iff]
  by_cases hi : i < L.length
  · exact h i hi
  · constructor
    · intro h'; exfalso; have := h'.1; omega
    · intro h'; subst h'; exact absurd hc hi

/-- `P` (28 tiles, the source analysis Q3 section 2). -/
def Pl : List (ℤ × ℤ) :=
  [(7, 2), (8, 2), (8, 3), (7, 3), (6, 3), (5, 3), (5, 2), (5, 1), (5, 0), (5, -1), (6, -1),
      (7, -1),
    (7, -2), (6, -2), (5, -2), (4, -2), (4, -1), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5),
        (4, 6),
    (4, 7), (4, 8), (4, 9), (4, 10)]

/-- The enclosing branch `D` (4 tiles, section 3). -/
def Dl : List (ℤ × ℤ) := [(7, -1), (7, 0), (7, 1), (7, 2)]

/-- The continuation `R` (12 tiles, section 4). -/
def Rl : List (ℤ × ℤ) :=
  [(8, 0), (9, 0), (9, 1), (9, 2), (9, 3), (9, 4), (9, 5), (9, 6), (9, 7), (9, 8), (9, 9), (9, 10)]

/-- `Q = P_{0..10} D_0 D_1 R`. -/
def Ql : List (ℤ × ℤ) := Pl.take 11 ++ Dl.take 2 ++ Rl

/-- `E = P_{0..10} D_{0..2}`. -/
def El : List (ℤ × ℤ) := Pl.take 11 ++ Dl.dropLast

/-- The turn reference `P_{0..10} D`. -/
def Fl : List (ℤ × ℤ) := Pl.take 11 ++ Dl

theorem hQ : (Pl.map pt).take (10 + 1) ++ (Dl.map pt).take (1 + 1) ++ Rl.map pt = Ql.map pt := by
  simp only [Ql, List.map_append, List.map_take]

theorem hE : (Pl.map pt).take (10 + 1) ++ (Dl.map pt).dropLast = El.map pt := by
  simp only [El, List.map_append, List.map_take, List.map_dropLast]

theorem hF : (Pl.map pt).take (10 + 1) ++ Dl.map pt = Fl.map pt := by
  simp only [Fl, List.map_append, List.map_take]

theorem P_path : IsPath sys (Pl.map pt) := isPath_map Pl (by decide) (by decide)
theorem D_path : IsPath sys (Dl.map pt) := isPath_map Dl (by decide) (by decide)
theorem E_path : IsPath sys (El.map pt) := isPath_map El (by decide) (by decide)
theorem Q_path : IsPath sys (Ql.map pt) := isPath_map Ql (by decide) (by decide)

theorem P_grows : GrowsFrom sys sys.seedState (Pl.map pt) :=
  growsFrom_map Pl P_path (by decide) (by decide) (by decide)
theorem E_grows : GrowsFrom sys sys.seedState (El.map pt) :=
  growsFrom_map El E_path (by decide) (by decide) (by decide)
theorem Q_grows : GrowsFrom sys sys.seedState (Ql.map pt) :=
  growsFrom_map Ql Q_path (by decide) (by decide) (by decide)

theorem P_hsucc : HSuccessful sys 1 (Pl.map pt) := hsucc_map Pl P_grows (by decide)
theorem Q_hsucc : HSuccessful sys 1 (Ql.map pt) := hsucc_map Ql Q_grows (by decide)

set_option synthInstance.maxSize 2000 in
/-- `P`'s visible glue on `ℓ` is `glue(P_0 P_1)`. -/
theorem P_vgo : ∀ v, VisibleGlueOn (Pl.map pt) 15 v ↔ v = 0 :=
  vgo_unique Pl 15 0 (by decide) (by decide)

set_option synthInstance.maxSize 2000 in
theorem E_vgo : ∀ v, VisibleGlueOn (El.map pt) 15 v ↔ v = 0 :=
  vgo_unique El 15 0 (by decide) (by decide)

set_option synthInstance.maxSize 2000 in
/-- The visible glue of `Q` on `ℓ` is the junction glue `D_1 R_0` (index `12 = k + a + 1`). -/
theorem Q_vgo : ∀ v, VisibleGlueOn (Ql.map pt) 15 v ↔ v = 12 :=
  vgo_unique Ql 15 12 (by decide) (by decide)

/-- `R` has no glue on `ℓ`. -/
theorem R_no_vgo : ∀ v, ¬ VisibleGlueOn (Rl.map pt) 15 v := by
  intro v h
  rw [vgo_iff] at h
  have : ∀ i, i < Rl.length → i + 1 < Rl.length → (g Rl i).1 + (g Rl (i + 1)).1 ≠ 15 := by decide
  exact this v (by omega) h.1 h.2.1


theorem tau_two : tauIndex ![0, -1] ![0, 1] = 2 := by
  simp [tauIndex, rho, funext_iff, Fin.forall_fin_two]

theorem tau_three : tauIndex ![0, -1] ![1, 0] = 3 := by
  simp [tauIndex, rho, funext_iff, Fin.forall_fin_two]

theorem enclosing : EnclosingBranch sys 1 (Pl.map pt) 10 (Dl.map pt) := by
  refine ⟨P_hsucc, ?_, ?_, ?_, D_path, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ell2_sys]; exact ⟨0, (P_vgo 0).2 rfl, by omega⟩
  · rw [len_map]; decide
  · rw [Ne, List.map_eq_nil_iff]; decide
  · intro a ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
    simp [sys, pt]
  · rw [hF]
    intro t ht
    rw [len_map] at ht
    intro h
    have h' := (ps_eq_iff (by omega) (by omega)).1 h
    have key : ∀ t, t < Fl.length → t + 2 < Fl.length → g Fl (t + 2) ≠ g Fl t := by decide
    exact key t (by omega) ht h'
  · rw [hE]; exact E_grows
  · rw [ps_map (by decide), ps_map (by decide)]
    have : g Dl 0 = g Pl (10 + 1) := by decide
    rw [this]
  · rw [tl_map (by decide), tl_map (by decide)]
    exact interacts_pt (by decide)
  · rw [hE]; exact visible_map El 10 (by decide) (by decide) (by decide)
  · left; right
    refine ⟨pt (7, 2), ?_, ?_⟩
    · rw [← List.map_take]; exact List.mem_map.2 ⟨(7, 2), by decide, rfl⟩
    · rw [len_map, ps_map (by decide)]
      rfl

/-- Local counterexample to the printed (strict-local) clause of Lemma 5.10(ii) (cold Pro the source
analysis, section Q3).

One tile type with the same strength-1 glue on all four sides, temperature 1, seed `{(6,2)}`, `m =
1` (`h = 10`, `ℓ : x = 15/2`).  `P` is `h`-successful with visible glue `glue(P_0 P_1) ∈ V⁺` on `ℓ`;
`D` is an enclosing branch at `k = 10`; the candidate `Q = P_{0..10} D_{0..1} R` is `h`-successful,
turns right from `P_{0..10} D`, and `glue(P_k P_{k+1})` stays visible in `Q`, so the first
alternative of 5.10(ii) fails.  The suffix-global (repaired) clause `LowerVisibleGlueFrom (k+a+1)`
holds with the junction glue `D_1 R_0` at height `0` as witness, but the printed clause
`RHasLowerVisibleGlueOnEll` ("`R` has a lower visible glue on `ℓ`") fails, and so does the
junction-excluding global clause `LowerVisibleGlueFrom (k+a+2)`: `R` has no glue on `ℓ`.

(Only the local data of conclusion 2 are checked: this is not an instance of the hypotheses of
Lemma 5.10, whose `Lemma58Pair` and `ShapeFacts` hypotheses are not asserted here; the hypotheses of
Lemma 5.10 are jointly contradictory, see `lemma_5_10_printed`.) -/
theorem local_counterexample :
    ∃ (S : System 2 Unit) (m : ℕ+) (P D Rp : List (PTile Unit)) (k a : ℕ),
      S.TemperatureOne ∧ ell2 S m = 15 ∧
      HSuccessful S m P ∧ VisibleOnEllIn S m P .plus ∧
      EnclosingBranch S m P k D ∧
      NowhereHSuccessful m (P.take (k + 1) ++ D.dropLast) ∧
      SameVisibleGlueOnEll S m (P.take (k + 1) ++ D.dropLast) P ∧
      a + 2 ≤ D.length ∧
      HSuccessful S m (P.take (k + 1) ++ D.take (a + 1) ++ Rp) ∧
      TurnsFrom S .plus (P.take (k + 1) ++ D.take (a + 1) ++ Rp) (P.take (k + 1) ++ D) ∧
      Visible (P.take (k + 1) ++ D.take (a + 1) ++ Rp) k ∧
      LowerVisibleGlueFrom S m (k + a + 1) (P.take (k + 1) ++ D.take (a + 1) ++ Rp) P ∧
      ¬ RHasLowerVisibleGlueOnEll S m Rp P ∧
      ¬ LowerVisibleGlueFrom S m (k + a + 2) (P.take (k + 1) ++ D.take (a + 1) ++ Rp) P := by
  refine ⟨sys, 1, Pl.map pt, Dl.map pt, Rl.map pt, 10, 1, temperatureOne, ell2_sys, P_hsucc, ?_,
    enclosing, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold VisibleOnEllIn; rw [ell2_sys]
    exact ⟨0, (P_vgo 0).2 rfl, by unfold HasGlue; rw [len_map]; decide, by decide⟩
  · rw [hE]
    intro a ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
    have : ∀ q ∈ El, q.2 ≠ 10 := by decide
    exact this q hq
  · rw [hE]; unfold SameVisibleGlueOnEll; rw [ell2_sys]
    exact ⟨0, (P_vgo 0).2 rfl, (E_vgo 0).2 rfl⟩
  · rw [len_map]; decide
  · rw [hQ]; exact Q_hsucc
  · rw [hQ, hF]
    refine ⟨12, ?_, ?_, ?_⟩
    · rw [len_map]; decide
    · rw [← List.map_take, ← List.map_take]
      have : Ql.take 13 = Fl.take 13 := by decide
      rw [this]
    · have e0 : ps (Fl.map pt) (12 - 1) - ps (Fl.map pt) 12 = ![0, -1] := by decide
      have e1 : ps (Fl.map pt) (12 + 1) - ps (Fl.map pt) 12 = ![0, 1] := by decide
      have e2 : (tl (Ql.map pt) (12 + 1)).1 - ps (Fl.map pt) 12 = ![1, 0] := by decide
      refine ⟨by omega, by rw [len_map]; decide, ?_, ?_, ?_⟩
      · have : (Fl.map pt).take (12 + 1) ++ [tl (Ql.map pt) (12 + 1)]
            = (Fl.take 13 ++ [g Ql 13]).map pt := by
          rw [tl_map (by decide)]
          simp only [List.map_append, List.map_take, List.map_cons, List.map_nil]
        rw [this]
        exact isPath_map _ (by decide) (by decide)
      · rw [e0, e1, tau_two]; omega
      · rw [e0, e1, e2, tau_two, tau_three]; omega
  · rw [hQ]; exact visible_map Ql 10 (by decide) (by decide) (by decide)
  · rw [hQ]; unfold LowerVisibleGlueFrom; rw [ell2_sys]
    refine ⟨12, by omega, (Q_vgo 12).2 rfl, ?_⟩
    intro v hv
    have := (P_vgo v).1 hv
    subst this
    rw [mid1 (by decide), mid1 (by decide)]
    decide
  · rintro ⟨r, hr, -⟩
    rw [ell2_sys] at hr
    exact R_no_vgo r hr
  · rintro ⟨r, hr, hv, -⟩
    rw [hQ, ell2_sys] at hv
    have := (Q_vgo r).1 hv
    omega

end Lemma510Local

end MW17
