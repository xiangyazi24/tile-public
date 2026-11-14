/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.M2Core
import Tile.MW17.Lemmas.NLarge
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# THEOREM M2: no temperature-one simulation of `T_N` at block size `2` once `N ≥ 2q + 1`

`MW17.m2`: for a temperature-one planar system `S` with `q = |S.tileSet|`, block size `m = 2`
and `N ≥ 2q + 1`, there is no `R` with `ProductionCore R (sameDimension 2) S (FlippedL.system N)`;
hence no `EquivalentProductions` (`m2_equivalentProductions`), and the conclusion of
`MW17.section6_blocker` holds at `m = 2` under `20 (q + 1) ≤ N` (`section6_blocker_m_two`).

Proof (cold audits a cold audit, a cold audit; the TURN note sec. 1 with the TURN-1 erratum).
1. Completeness at the `T_N` prefix with a column tile gives a producible `α` with block
   `(N + 1, 1)` occupied (`empty_undefined`).  Temperature one gives a simple positive-bond path
   from the seed to a tile of that block (`seed_path`: loop-erased binding-graph walk, trimmed
   after its last seed cell).  Its prefixes `σ ∪ H_{<t}` are producible (`replay_grow`), and the
   full path decodes every column `≤ N + 1` (clean mapping near block `(N + 1, 1)` plus D1).
2. For a column `k ∈ [2, N + 1]` let `t_k` be the activation index and `a` the first index with
   `x ≥ 2k`.  The halo before activation confines the path in block column `k` to block `(k, 0)`;
   the activation tile lies in block `(k, 0)`; `a ≥ 1` (the first tile has `x ≤ 3`).
3. `no_retreat` (the `2 × 2` lemma): every index in `[a, t_k]` has `x ≥ 2k`.  A westward exit
   uses the second west-edge cell, and a re-entry would need a third.
4. Hence `H_a .. H_{t_k}` is an entry at column `k` with datum `(type H_{a-1}, y(H_a))`
   (`entry_of_path`), and `card_le_of_entries` (CROSS + pigeonhole) gives `N ≤ 2q`.
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v

theorem vec2_zero (a b : ℤ) : (![a, b] : Pos) 0 = a := rfl
theorem vec2_one (a b : ℤ) : (![a, b] : Pos) 1 = b := rfl

theorem scaleInt_two : scaleInt (2 : ℕ+) = 2 := rfl

theorem blk2 (c : Pos) (i : Fin 2) : blockIndex 2 c i = c i / 2 := rfl

/-! ## Lists and labelled routes -/

section Lists

variable {α : Type*}

/-- The last entry of `p :: L`. -/
def lastN : α → List α → α
  | p, [] => p
  | _, c :: rest => lastN c rest

theorem lastN_mem_or (x : α) (L : List α) : lastN x L = x ∨ lastN x L ∈ L := by
  induction L generalizing x with
  | nil => exact Or.inl rfl
  | cons c rest ih =>
      rcases ih c with h | h
      · right
        show lastN c rest ∈ c :: rest
        rw [h]
        exact List.mem_cons.mpr (Or.inl rfl)
      · right
        exact List.mem_cons.mpr (Or.inr h)

end Lists

section Routes

variable {Label : Type v} [DecidableEq Label] {law : Model.InteractionLaw (GluePort Label)}

omit [DecidableEq Label] in
theorem plp_take {parent : PTile Label} {l : List (PTile Label)}
    (h : PositiveLabeledPath law parent l) (t : ℕ) :
    PositiveLabeledPath law parent (l.take t) := by
  induction h generalizing t with
  | nil => rw [List.take_nil]; exact .nil _
  | cons hs _ ih =>
      cases t with
      | zero => exact .nil _
      | succ t => exact .cons hs (ih t)

omit [DecidableEq Label] in
theorem plp_drop {parent : PTile Label} {l : List (PTile Label)}
    (h : PositiveLabeledPath law parent l) :
    ∀ i, i < l.length → PositiveLabeledPath law (tl l i) (l.drop (i + 1)) := by
  induction h with
  | nil => intro i hi; simp at hi
  | cons hs hr ih =>
      intro i hi
      cases i with
      | zero => simpa [tl] using hr
      | succ i => simpa [tl] using ih i (by simpa using hi)

omit [DecidableEq Label] in
theorem plp_step {parent : PTile Label} {l : List (PTile Label)}
    (h : PositiveLabeledPath law parent l) :
    ∀ i, i + 1 < l.length → PositiveRouteStep law (tl l i) (tl l (i + 1)) := by
  induction h with
  | nil => intro i hi; simp at hi
  | cons hs hr ih =>
      intro i hi
      cases i with
      | zero =>
          cases hr with
          | nil => simp at hi
          | cons hs2 _ => simpa [tl] using hs2
      | succ i => simpa [tl] using ih i (by simpa using hi)

omit [DecidableEq Label] in
/-- Trim a route from a seed cell after its last seed cell. -/
theorem trim (σ : RawAssembly 2 (GluePort Label)) (L : List (PTile Label)) :
    ∀ parent : PTile Label, PositiveLabeledPath law parent L →
      (∀ n ∈ L, ∀ t, σ n.1 = some t → t = n.2) →
      (∃ parent' L', σ parent'.1 = some parent'.2 ∧ PositiveLabeledPath law parent' L' ∧
        L'.Sublist L ∧ (∀ n ∈ L', σ n.1 = none) ∧ lastN parent' L' = lastN parent L) ∨
      (∀ n ∈ L, σ n.1 = none) := by
  induction L with
  | nil =>
      intro parent _ _
      right
      intro n hn
      cases hn
  | cons c rest ih =>
      intro parent hch hcomp
      cases hch with
      | cons hs hr =>
          have hcomp' : ∀ n ∈ rest, ∀ t, σ n.1 = some t → t = n.2 :=
            fun n hn => hcomp n (List.mem_cons.mpr (Or.inr hn))
          rcases ih c hr hcomp' with ⟨p', L', h1, h2, h3, h4, h5⟩ | hno
          · left
            exact ⟨p', L', h1, h2, h3.trans (List.sublist_cons_self _ _), h4, h5⟩
          · cases hc : σ c.1 with
            | none =>
                right
                intro n hn
                rcases List.mem_cons.mp hn with rfl | hn
                · exact hc
                · exact hno n hn
            | some t =>
                left
                have := hcomp c (List.mem_cons.mpr (Or.inl rfl)) t hc
                subst this
                exact ⟨c, rest, hc, hr, List.sublist_cons_self _ _, hno, rfl⟩

/-- The tile of `α` at `c`, with a default for empty cells. -/
def tA (α : RawAssembly 2 (GluePort Label)) (c : Pos) : TileType 2 (GluePort Label) :=
  (α c).getD default

omit [DecidableEq Label] in
theorem tA_spec {α : RawAssembly 2 (GluePort Label)} {c : Pos} (h : α c ≠ none) :
    α c = some (tA α c) := by
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp h
  simp [tA, ht]

/-- A binding-graph walk is a positive labelled route. -/
theorem walk_chain (G : GluePhysics Label) (α : RawAssembly 2 (GluePort Label)) {u w : Pos}
    (wk : (bindingGraph G.interactionLaw α).Walk u w) :
    α u ≠ none →
      PositiveLabeledPath G.interactionLaw (u, tA α u)
          (wk.support.tail.map fun c => (c, tA α c)) ∧
        (∀ c ∈ wk.support, α c ≠ none) ∧
        lastN (u, tA α u) (wk.support.tail.map fun c => (c, tA α c)) = (w, tA α w) := by
  induction wk with
  | nil =>
      intro hu
      simp only [SimpleGraph.Walk.support_nil, List.tail_cons, List.map_nil]
      refine ⟨.nil _, ?_, rfl⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hu
      · cases hc
  | @cons a b c hadj p ih =>
      intro hu
      have hb : Bonded G.interactionLaw α a b := hadj
      obtain ⟨f, _, hf2, hfp⟩ := hb
      have hv : α b ≠ none := by
        obtain ⟨t, ht⟩ := exists_neighbor_tile_of_positiveBond hfp
        rw [← hf2, ht]
        simp
      obtain ⟨ih1, ih2, ih3⟩ := ih hv
      simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
      refine ⟨?_, ?_, ?_⟩
      · rw [← SimpleGraph.Walk.cons_tail_support p, List.map_cons]
        rw [← SimpleGraph.Walk.cons_tail_support p] at ih1
        exact .cons (PositiveRouteStep.of_bonded (tA_spec hu) (tA_spec hv) hadj) ih1
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hu
        · exact ih2 x hx
      · rw [← SimpleGraph.Walk.cons_tail_support p, List.map_cons]
        rw [← SimpleGraph.Walk.cons_tail_support p] at ih3
        exact ih3

/-- **Seed path.**  At temperature one every non-seed tile of a producible state is the end
of a simple positive route from a seed tile that avoids the seed. -/
theorem seed_path (S : System 2 Label) (htemp : S.TemperatureOne) {α : S.State}
    (hα : S.Producible α) {p : Pos} (hp : α.1 p ≠ none) (hps : S.seed p = none) :
    ∃ (root : PTile Label) (H : List (PTile Label)), S.seed root.1 = some root.2 ∧
      PositiveLabeledPath S.glue.interactionLaw root H ∧ (H.map Prod.fst).Nodup ∧
      (∀ n ∈ H, n.2 ∈ S.tileSet) ∧ (∀ n ∈ H, S.seed n.1 = none) ∧ ∃ n ∈ H, n.1 = p := by
  have hsub : Configuration.IsSubconfiguration S.seed α.1 :=
    System.Produces.isSubconfiguration S hα
  obtain ⟨r, hr, ⟨⟨wk, hwk⟩⟩⟩ := System.Produces.seedBondPath S htemp hα hp
  obtain ⟨t0, ht0⟩ := Option.ne_none_iff_exists'.mp hr
  have hαr : α.1 r = some t0 := hsub r t0 ht0
  have hαr' : α.1 r ≠ none := by rw [hαr]; simp
  obtain ⟨hch, hocc, hlast⟩ := walk_chain S.glue α.1 wk hαr'
  have htA : tA α.1 r = t0 := by simp [tA, hαr]
  have hmemL : ∀ n ∈ wk.support.tail.map (fun c => (c, tA α.1 c)),
      n.1 ∈ wk.support ∧ n.2 = tA α.1 n.1 := by
    intro n hn
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
    exact ⟨List.mem_of_mem_tail hc, rfl⟩
  have hcomp : ∀ n ∈ wk.support.tail.map (fun c => (c, tA α.1 c)),
      ∀ t, S.seed n.1 = some t → t = n.2 := by
    intro n hn t ht
    obtain ⟨h1, h2⟩ := hmemL n hn
    have := hsub _ t ht
    rw [tA_spec (hocc _ h1)] at this
    rw [h2]
    exact (Option.some.inj this).symm
  have hrootσ : S.seed (r, tA α.1 r).1 = some (r, tA α.1 r).2 := by
    rw [htA]
    exact ht0
  have hmapL : (wk.support.tail.map (fun c => (c, tA α.1 c))).map Prod.fst =
      wk.support.tail := by
    simp [List.map_map, Function.comp_def]
  have hndL : ((wk.support.tail.map (fun c => (c, tA α.1 c))).map Prod.fst).Nodup := by
    rw [hmapL]
    exact hwk.support_nodup.sublist (List.tail_sublist _)
  obtain ⟨root, H, h1, h2, h3, h4, h5⟩ : ∃ (root : PTile Label) (H : List (PTile Label)),
      S.seed root.1 = some root.2 ∧ PositiveLabeledPath S.glue.interactionLaw root H ∧
      H.Sublist (wk.support.tail.map (fun c => (c, tA α.1 c))) ∧
      (∀ n ∈ H, S.seed n.1 = none) ∧
      lastN root H = lastN (r, tA α.1 r) (wk.support.tail.map (fun c => (c, tA α.1 c))) := by
    rcases trim S.seed _ _ hch hcomp with h | h
    · exact h
    · exact ⟨_, _, hrootσ, hch, List.Sublist.refl _, h, rfl⟩
  refine ⟨root, H, h1, h2, hndL.sublist (h3.map _), ?_, h4, ?_⟩
  · intro n hn
    obtain ⟨hs, he⟩ := hmemL n (h3.subset hn)
    rw [he]
    exact α.2.1 _ _ (tA_spec (hocc _ hs))
  · rw [hlast] at h5
    rcases lastN_mem_or root H with h | h
    · exfalso
      rw [h] at h5
      rw [h5] at h1
      rw [hps] at h1
      cases h1
    · exact ⟨_, h, by rw [h5]⟩

/-! ## Prefixes of a route -/

omit [DecidableEq Label] in
theorem tl_eq {l : List (PTile Label)} {i : ℕ} (h : i < l.length) : tl l i = l[i] :=
  List.getD_eq_getElem _ _ h

omit [DecidableEq Label] in
theorem tl_mem {l : List (PTile Label)} {i : ℕ} (h : i < l.length) : tl l i ∈ l := by
  rw [tl_eq h]
  simp

omit [DecidableEq Label] in
theorem ps_inj {H : List (PTile Label)} (hnd : (H.map Prod.fst).Nodup) {i j : ℕ}
    (hi : i < H.length) (hj : j < H.length) (h : ps H i = ps H j) : i = j := by
  have hi' : i < (H.map Prod.fst).length := by simpa using hi
  have hj' : j < (H.map Prod.fst).length := by simpa using hj
  apply (List.Nodup.getElem_inj_iff hnd (hi := hi') (hj := hj')).mp
  simp only [List.getElem_map]
  rw [← tl_eq hi, ← tl_eq hj]
  exact h

omit [DecidableEq Label] in
theorem grow_take_succ (c : RawAssembly 2 (GluePort Label)) {H : List (PTile Label)} {t : ℕ}
    (ht : t < H.length) :
    grow c (H.take (t + 1)) = (grow c (H.take t)).place (ps H t) (ty H t) := by
  rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some, grow_append,
    grow_singleton]
  simp only [ps, ty, tl_eq ht]

theorem grow_take_lt (c : RawAssembly 2 (GluePort Label)) {H : List (PTile Label)}
    (hnd : (H.map Prod.fst).Nodup) :
    ∀ t, t ≤ H.length → ∀ i, i < t → grow c (H.take t) (ps H i) = some (ty H i) := by
  intro t
  induction t with
  | zero => intro _ i hi; omega
  | succ t ih =>
      intro ht i hi
      rw [grow_take_succ c (by omega)]
      by_cases h : i = t
      · subst h
        exact Configuration.place_same _ _ _
      · rw [Configuration.place_of_ne _ _
          (fun he => h (ps_inj hnd (by omega) (by omega) he))]
        exact ih (by omega) i (by omega)

omit [DecidableEq Label] in
theorem grow_take_not (c : RawAssembly 2 (GluePort Label)) {H : List (PTile Label)} :
    ∀ t, t ≤ H.length → ∀ c', (∀ i, i < t → ps H i ≠ c') →
      grow c (H.take t) c' = c c' := by
  intro t
  induction t with
  | zero => intro _ c' _; rfl
  | succ t ih =>
      intro ht c' hc
      rw [grow_take_succ c (by omega),
        Configuration.place_of_ne _ _ (fun he => hc t (by omega) he.symm)]
      exact ih (by omega) c' (fun i hi => hc i (by omega))

end Routes

/-! ## The `2 × 2` non-retreat lemma -/

theorem adj_coords {Label : Type v} {law : Model.InteractionLaw (GluePort Label)}
    {a b : PTile Label} (h : PositiveRouteStep law a b) :
    (a.1 0 = b.1 0 + 1 ∧ a.1 1 = b.1 1) ∨ (a.1 0 = b.1 0 - 1 ∧ a.1 1 = b.1 1) ∨
      (a.1 0 = b.1 0 ∧ a.1 1 = b.1 1 + 1) ∨ (a.1 0 = b.1 0 ∧ a.1 1 = b.1 1 - 1) := by
  obtain ⟨e, he, -⟩ := h
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  simp only [Position.translate_apply] at h0 h1
  rcases dir_cases e with rfl | rfl | rfl | rfl <;>
    simp only [east_step_zero, east_step_one, west_step_zero, west_step_one,
      north_step_zero, north_step_one, south_step_zero, south_step_one] at h0 h1 <;>
    omega

/-- **The `2 × 2` lemma.**  A simple unit-step walk `(x i, y i)` that, up to the index `tk`,
stays in `x ≤ 2k + 1` with `y ∈ {0, 1}` whenever `x ≥ 2k`, enters the strip `x ≥ 2k` at index
`a` from `x < 2k`, and is in the strip at `tk`, never leaves the strip between `a` and `tk`. -/
theorem no_retreat (x y : ℕ → ℤ) (k : ℤ) (a tk : ℕ)
    (hadj : ∀ i, i < tk →
      (x i = x (i + 1) + 1 ∧ y i = y (i + 1)) ∨ (x i = x (i + 1) - 1 ∧ y i = y (i + 1)) ∨
        (x i = x (i + 1) ∧ y i = y (i + 1) + 1) ∨ (x i = x (i + 1) ∧ y i = y (i + 1) - 1))
    (hinj : ∀ i j, i ≤ tk → j ≤ tk → i ≠ j → x i ≠ x j ∨ y i ≠ y j)
    (hrange : ∀ i, i ≤ tk → x i ≤ 2 * k + 1 ∧ (2 * k ≤ x i → 0 ≤ y i ∧ y i ≤ 1))
    (ha1 : 1 ≤ a) (hatk : a ≤ tk) (hxa : 2 * k ≤ x a) (hxa' : x (a - 1) < 2 * k)
    (htk : 2 * k ≤ x tk) : ∀ i, a ≤ i → i ≤ tk → 2 * k ≤ x i := by
  classical
  by_contra hcon
  push Not at hcon
  have hrspec := Nat.find_spec hcon
  have hrmin : ∀ i < Nat.find hcon, ¬ (a ≤ i ∧ i ≤ tk ∧ x i < 2 * k) :=
    fun i hi => Nat.find_min hcon hi
  generalize Nat.find hcon = r at hrspec hrmin
  obtain ⟨hr1, hr2, hr3⟩ := hrspec
  have hra : a < r := by
    rcases Nat.lt_or_ge a r with h | h
    · exact h
    · have : r = a := by omega
      subst this
      omega
  have hr' : 2 * k ≤ x (r - 1) := by
    have := hrmin (r - 1) (by omega)
    push Not at this
    exact this (by omega) (by omega)
  have hadjr := hadj (r - 1) (by omega)
  rw [show r - 1 + 1 = r by omega] at hadjr
  have hrtk : r < tk := by
    rcases Nat.lt_or_ge r tk with h | h
    · exact h
    · have : r = tk := by omega
      subst this
      omega
  have hex2 : ∃ s, r < s ∧ s ≤ tk ∧ 2 * k ≤ x s := ⟨tk, hrtk, le_rfl, htk⟩
  have hsspec := Nat.find_spec hex2
  have hsmin : ∀ i < Nat.find hex2, ¬ (r < i ∧ i ≤ tk ∧ 2 * k ≤ x i) :=
    fun i hi => Nat.find_min hex2 hi
  generalize Nat.find hex2 = s at hsspec hsmin
  obtain ⟨hs1, hs2, hs3⟩ := hsspec
  have hs' : x (s - 1) < 2 * k := by
    by_cases h : s - 1 = r
    · rw [h]
      exact hr3
    · have := hsmin (s - 1) (by omega)
      push Not at this
      exact this (by omega) (by omega)
  have hadjs := hadj (s - 1) (by omega)
  rw [show s - 1 + 1 = s by omega] at hadjs
  have hadja := hadj (a - 1) (by omega)
  rw [show a - 1 + 1 = a by omega] at hadja
  have Fr : x (r - 1) = 2 * k ∧ x r = 2 * k - 1 ∧ y r = y (r - 1) := by omega
  have Fs : x s = 2 * k := by omega
  have Fa : x a = 2 * k ∧ x (a - 1) = 2 * k - 1 ∧ y (a - 1) = y a := by omega
  have Ya := (hrange a hatk).2 hxa
  have Yr := (hrange (r - 1) (by omega)).2 hr'
  have Ys := (hrange s hs2).2 hs3
  by_cases har : a = r - 1
  · have i1 := hinj r (a - 1) hr2 (by omega) (by omega)
    rw [← har] at Fr
    omega
  · have i2 := hinj a (r - 1) hatk (by omega) har
    have i3 := hinj a s hatk hs2 (by omega)
    have i4 := hinj (r - 1) s (by omega) hs2 (by omega)
    omega

/-! ## Entries from a seed path -/

section Entry

variable {Label : Type v} [DecidableEq Label] {S : System 2 Label} {N : ℕ}
  {R : Representation 2 2 2 (TileType 2 (GluePort Label))
    (TileType 2 (GluePort (FlippedL.Label.{u} N)))}
  (hcore : Simulation.ProductionCore R (SliceEmbedding.sameDimension 2) S
    (FlippedL.system.{u} N))

include hcore

/-- **Entry at every column `k ∈ [2, N + 1]`** along a seed route whose prefixes are producible
and whose full growth decodes every column `≤ N + 1`. -/
theorem entry_of_path {root : PTile Label} {H : List (PTile Label)}
    (hch : PositiveLabeledPath S.glue.interactionLaw root H)
    (hnd : (H.map Prod.fst).Nodup) (hinv : ∀ n ∈ H, n.2 ∈ S.tileSet)
    (A : ℕ → S.State)
    (hA : ∀ t, S.FiniteProduces S.seedState (A t) ∧ (A t).1 = grow S.seed (H.take t))
    (hfinal : ∀ k, k ≤ N + 1 →
      R.decode (extract 2 (A H.length).1 (FlippedL.lpos N k)) ≠ none)
    {k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ N + 1) :
    ∃ P y, P ∈ S.tileSet ∧ 0 ≤ y ∧ y < scaleInt 2 ∧ IsEntry S N 2 R k P y := by
  classical
  have hprod : ∀ t, S.Producible (A t) := fun t => Or.inl (hA t).1
  have hseed_blk : ∀ c, S.seed c ≠ none → blockIndex 2 c 0 ≤ 1 := fun c hc =>
    (halo hcore S.seed_producible le_rfl (by omega) (seed_image_none hcore le_rfl) hc).1
  have hlposk : FlippedL.lpos N k = ![(k : ℤ), 0] := FlippedL.lpos_of_le N hkN
  -- the activation index
  have hex : ∃ t, R.decode (extract 2 (A t).1 (FlippedL.lpos N k)) ≠ none :=
    ⟨_, hfinal k hkN⟩
  have hTspec := Nat.find_spec hex
  have hTmin : ∀ t < Nat.find hex, R.decode (extract 2 (A t).1 (FlippedL.lpos N k)) = none :=
    fun t ht => by simpa using Nat.find_min hex ht
  generalize Nat.find hex = T at hTspec hTmin
  have hA0 : (A 0).1 = S.seed := by rw [(hA 0).2]; rfl
  have hT0 : T ≠ 0 := by
    rintro rfl
    rw [hA0, seed_image_none hcore (by omega)] at hTspec
    exact hTspec rfl
  obtain ⟨tk, rfl⟩ : ∃ tk, T = tk + 1 := ⟨T - 1, by omega⟩
  have hnone_tk := hTmin tk (by omega)
  have hlen : tk < H.length := by
    by_contra hc
    have h1 : H.take (tk + 1) = H.take tk := by
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    apply hTspec
    rw [(hA _).2, h1, ← (hA tk).2]
    exact hnone_tk
  have hstep : (A (tk + 1)).1 = (A tk).1.place (ps H tk) (ty H tk) := by
    rw [(hA _).2, (hA _).2, grow_take_succ _ hlen]
  -- the activation tile lies in block `(k, 0)`
  have hact : blockIndex 2 (ps H tk) = FlippedL.lpos N k := by
    by_contra hc
    apply hTspec
    rw [hstep, extract_place_of_blockIndex_ne 2 _ _ _ _ hc]
    exact hnone_tk
  have hact0 : ps H tk 0 / 2 = k := by
    have := congrFun hact 0
    rw [blk2, hlposk, vec2_zero] at this
    exact this
  have hact1 : ps H tk 1 / 2 = 0 := by
    have := congrFun hact 1
    rw [blk2, hlposk, vec2_one] at this
    exact this
  -- confinement before activation
  have hrange : ∀ i, i ≤ tk →
      ps H i 0 ≤ 2 * k + 1 ∧ (2 * k ≤ ps H i 0 → 0 ≤ ps H i 1 ∧ ps H i 1 ≤ 1) := by
    intro i hi
    rcases Nat.lt_or_ge i tk with hlt | hge
    · have hocc : (A tk).1 (ps H i) ≠ none := by
        rw [(hA tk).2, grow_take_lt _ hnd tk (by omega) i hlt]
        simp
      obtain ⟨h1, h2⟩ := halo hcore (hprod tk) (by omega) hkN hnone_tk hocc
      rw [blk2] at h1
      rw [blk2, blk2, imp_iff_not_or] at h2
      omega
    · have : i = tk := by omega
      subst this
      omega
  -- the first entry index `a`
  have hexa : ∃ i, 2 * (k : ℤ) ≤ ps H i 0 := ⟨tk, by omega⟩
  have haspec := Nat.find_spec hexa
  have hamin : ∀ i < Nat.find hexa, ps H i 0 < 2 * k := fun i hi => by
    have := Nat.find_min hexa hi
    omega
  have hatk : Nat.find hexa ≤ tk := Nat.find_min' hexa (by omega : 2 * (k : ℤ) ≤ ps H tk 0)
  generalize Nat.find hexa = a at haspec hamin hatk
  -- the first tile of the route has `x ≤ 3`, so `a ≥ 1`
  have hx0 : ps H 0 0 ≤ 3 := by
    have hlen0 : 0 < H.length := by omega
    have hA1 : (A 1).1 = S.seed.place (ps H 0) (ty H 0) := by
      rw [(hA 1).2, grow_take_succ _ hlen0]
      rfl
    by_cases hb : blockIndex 2 (ps H 0) = FlippedL.lpos N 1
    · have := congrFun hb 0
      rw [blk2, FlippedL.lpos_of_le N (by omega), vec2_zero] at this
      omega
    · have hn1 : R.decode (extract 2 (A 1).1 (FlippedL.lpos N 1)) = none := by
        rw [hA1, extract_place_of_blockIndex_ne 2 _ _ _ _ hb]
        exact seed_image_none hcore le_rfl
      have hocc : (A 1).1 (ps H 0) ≠ none := by
        rw [hA1, Configuration.place_same]
        simp
      have := (halo hcore (hprod 1) le_rfl (by omega) hn1 hocc).1
      rw [blk2] at this
      omega
  have ha1 : 1 ≤ a := by
    by_contra h
    have : a = 0 := by omega
    subst this
    omega
  -- adjacency and simplicity
  have hadj : ∀ i, i < tk →
      (ps H i 0 = ps H (i + 1) 0 + 1 ∧ ps H i 1 = ps H (i + 1) 1) ∨
        (ps H i 0 = ps H (i + 1) 0 - 1 ∧ ps H i 1 = ps H (i + 1) 1) ∨
        (ps H i 0 = ps H (i + 1) 0 ∧ ps H i 1 = ps H (i + 1) 1 + 1) ∨
        (ps H i 0 = ps H (i + 1) 0 ∧ ps H i 1 = ps H (i + 1) 1 - 1) :=
    fun i hi => adj_coords (plp_step hch i (by omega))
  have hinj : ∀ i j, i ≤ tk → j ≤ tk → i ≠ j →
      ps H i 0 ≠ ps H j 0 ∨ ps H i 1 ≠ ps H j 1 := by
    intro i j hi hj hij
    by_cases h0 : ps H i 0 = ps H j 0
    · by_cases h1 : ps H i 1 = ps H j 1
      · exact absurd (ps_inj hnd (by omega) (by omega) (pos_ext h0 h1)) hij
      · exact Or.inr h1
    · exact Or.inl h0
  have hxa' : ps H (a - 1) 0 < 2 * k := hamin (a - 1) (by omega)
  have hnr := no_retreat (fun i => ps H i 0) (fun i => ps H i 1) k a tk hadj hinj hrange
    ha1 hatk haspec hxa' (by show 2 * (k : ℤ) ≤ ps H tk 0; omega)
  -- the parent tile `H_{a-1}` at `(2k - 1, y)`
  have hadja := hadj (a - 1) (by omega)
  rw [show a - 1 + 1 = a by omega] at hadja
  have hya := (hrange a hatk).2 haspec
  have hpos : (![scaleInt 2 * (k : ℤ) - 1, ps H a 1] : Pos) = ps H (a - 1) := by
    apply pos_ext
    · rw [vec2_zero, scaleInt_two]
      omega
    · rw [vec2_one]
      omega
  have hparent : (![scaleInt 2 * (k : ℤ) - 1, ps H a 1], ty H (a - 1)) = tl H (a - 1) := by
    rw [hpos]
    rfl
  have hsegsub : ((H.drop a).take (tk + 1 - a)).Sublist H :=
    (List.take_sublist _ _).trans (List.drop_sublist _ _)
  refine ⟨ty H (a - 1), ps H a 1, hinv _ (tl_mem (by omega)), hya.1,
    by rw [scaleInt_two]; omega, A a, (H.drop a).take (tk + 1 - a), (hA a).1,
    ?_, ?_, ?_, hnd.sublist (hsegsub.map _), fun n hn => hinv n (hsegsub.subset hn), ?_, ?_⟩
  · rw [hpos, (hA a).2]
    exact grow_take_lt _ hnd a (by omega) (a - 1) (by omega)
  · intro c hc
    have h0 := congrFun hc 0
    rw [blk2, hlposk, vec2_zero] at h0
    rw [(hA a).2, grow_take_not _ a (by omega) c (fun i hi he => by
      have := hamin i hi
      rw [he] at this
      omega)]
    by_contra hc'
    have := hseed_blk c hc'
    rw [blk2] at this
    omega
  · have hdrop := plp_drop hch (a - 1) (by omega)
    rw [show a - 1 + 1 = a by omega] at hdrop
    rw [hparent]
    exact plp_take hdrop _
  · intro n hn
    rw [List.mem_iff_getElem] at hn
    obtain ⟨j, hj, rfl⟩ := hn
    simp only [List.length_take, List.length_drop] at hj
    have hi : a + j < H.length := by omega
    have hget : ((H.drop a).take (tk + 1 - a))[j] = H[a + j] := by
      simp [List.getElem_take, List.getElem_drop]
    rw [hget, ← tl_eq hi]
    show blockIndex 2 (ps H (a + j)) = FlippedL.lpos N k
    have hx := hnr (a + j) (by omega) (by omega)
    have hr := hrange (a + j) (by omega)
    rw [imp_iff_not_or] at hr
    rw [hlposk]
    apply pos_ext
    · rw [blk2, vec2_zero]
      omega
    · rw [blk2, vec2_one]
      omega
  · have htake : H.take (tk + 1) = H.take a ++ (H.drop a).take (tk + 1 - a) := by
      conv_lhs => rw [show tk + 1 = a + (tk + 1 - a) by omega]
      rw [List.take_add]
    rw [(hA a).2, ← grow_append, ← htake, ← (hA (tk + 1)).2]
    exact hTspec

/-- Every column `k ∈ [2, N + 1]` has an entry. -/
theorem m2_entries (htemp : S.TemperatureOne) (hN1 : 1 ≤ N) :
    ∀ k, 2 ≤ k → k ≤ N + 1 →
      ∃ P y, P ∈ S.tileSet ∧ 0 ≤ y ∧ y < scaleInt 2 ∧ IsEntry S N 2 R k P y := by
  classical
  obtain ⟨τ, hτ, -, -, -, hcol⟩ := FlippedL.exists_prefix_state.{u} N
  obtain ⟨α, hα, himg⟩ := hcore.complete τ hτ
  have hdec : R.decode (extract 2 α.1 (FlippedL.columnPos N)) =
      some (FlippedL.columnTile.{u} N) := by
    have := congrFun himg (FlippedL.columnPos N)
    rw [Representation.represented_apply, SliceEmbedding.sameDimension_embed] at this
    rw [this]
    exact hcol
  have hEU : R.decode Configuration.empty = none := empty_undefined hcore
  have hocc : OccupiedBlock 2 α.1 (FlippedL.columnPos N) := by
    by_contra h
    rw [extract_eq_empty_of_not_occupiedBlock h, hEU] at hdec
    cases hdec
  obtain ⟨cell, hcell, hcellα⟩ := (occupiedBlock_iff_exists_physical α.1 _).mp hocc
  have hcb : blockIndex 2 cell = FlippedL.columnPos N := (mem_cells_iff 2 _ cell).mp hcell
  have hcb0 : cell 0 / 2 = (N : ℤ) + 1 := by
    have := congrFun hcb 0
    rw [blk2, FlippedL.columnPos, vec2_zero] at this
    exact this
  have hcs : S.seed cell = none := by
    by_contra h
    have := (halo hcore S.seed_producible le_rfl (by omega)
      (seed_image_none hcore le_rfl) h).1
    rw [blk2] at this
    omega
  obtain ⟨root, H, hroot, hch, hnd, hinv, hvac, n0, hn0, hn0p⟩ :=
    seed_path S htemp hα hcellα hcs
  have hpre : ∀ t, ∃ F : S.State, S.FiniteProduces S.seedState F ∧
      F.1 = grow S.seed (H.take t) := by
    intro t
    exact replay_grow S htemp S.seedState root (H.take t) hroot (plp_take hch t)
      (hnd.sublist ((List.take_sublist _ _).map _))
      (fun n hn => hinv n ((List.take_sublist _ _).subset hn))
      (fun n hn => hvac n ((List.take_sublist _ _).subset hn))
  choose A hA using hpre
  have hfin : ∀ k, k ≤ N + 1 →
      R.decode (extract 2 (A H.length).1 (FlippedL.lpos N k)) ≠ none := by
    have hAL : (A H.length).1 = grow S.seed H := by rw [(hA _).2, List.take_length]
    have hcellA : (A H.length).1 cell = some n0.2 := by
      rw [hAL, ← hn0p]
      exact grow_of_mem hnd hn0
    have hoccA : OccupiedBlock 2 (A H.length).1 (FlippedL.columnPos N) :=
      (occupiedBlock_iff_exists_physical _ _).mpr
        ⟨cell, hcell, by
          show (A H.length).1 cell ≠ none
          rw [hcellA]
          simp⟩
    obtain ⟨q, hq, hface⟩ := MapsCleanlyTo.nearRepresented_of_occupiedBlock
      (hcore.clean _ (Or.inl (hA _).1)) (FlippedL.columnPos_ne_origin N) hoccA
    rw [SliceEmbedding.sameDimension_embed] at hface
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hq
    have ht' : R.decode (extract 2 (A H.length).1 q) = some t := by simpa using ht
    obtain ⟨n, rfl⟩ := img_lpos hcore (Or.inl (hA _).1) ht'
    have hn : N + 1 ≤ n := by
      rcases FlippedL.lpos_coords N n with ⟨a, b, c⟩ | ⟨a, _, _⟩
      · rcases hface with heq | ⟨e, he⟩
        · have := congrFun heq 1
          rw [c, FlippedL.columnPos, vec2_one] at this
          omega
        · have h0 := congrFun he 0
          have h1 := congrFun he 1
          simp only [Position.translate_apply] at h0 h1
          rw [b, FlippedL.columnPos, vec2_zero] at h0
          rw [c, FlippedL.columnPos, vec2_one] at h1
          rcases dir_cases e with rfl | rfl | rfl | rfl <;>
            simp only [east_step_zero, east_step_one, west_step_zero, west_step_one,
              north_step_zero, north_step_one, south_step_zero, south_step_one] at h0 h1 <;>
            omega
      · omega
    intro k hk
    exact img_occ_le hcore (Or.inl (hA _).1) (by rw [ht']; simp) (by omega : k ≤ n)
  intro k hk2 hkN
  exact entry_of_path hcore hch hnd hinv A hA hfin hk2 hkN

end Entry

/-! ## THEOREM M2 and corollaries -/

/-- **THEOREM M2.**  For a temperature-one planar system `S` with `q = |S.tileSet|`, block
size `2` and `N ≥ 2q + 1`, no representation `R` gives the production core (soundness,
completeness, clean mapping) of `S` against `T_N`. -/
theorem m2 {Label : Type v} [DecidableEq Label] (S : System 2 Label)
    (htemp : S.TemperatureOne) (N : ℕ) (hN : 2 * S.tileSet.card + 1 ≤ N)
    (R : Representation 2 2 2 (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N)))) :
    ¬ Simulation.ProductionCore R (SliceEmbedding.sameDimension 2) S
      (FlippedL.system.{u} N) := by
  intro hcore
  have h := card_le_of_entries hcore htemp (m2_entries hcore htemp (by omega))
  have h2 : ((2 : ℕ+) : ℕ) = 2 := rfl
  rw [h2] at h
  omega

/-- M2 for the node's `EquivalentProductions`. -/
theorem m2_equivalentProductions {Label : Type v} [DecidableEq Label] (S : System 2 Label)
    (htemp : S.TemperatureOne) (N : ℕ) (hN : 2 * S.tileSet.card + 1 ≤ N)
    (R : Representation 2 2 2 (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N)))) :
    ¬ Simulation.EquivalentProductions R (SliceEmbedding.sameDimension 2) S
      (FlippedL.system.{u} N) :=
  fun h => m2 S htemp N hN R h.productionCore

/-- `MW17.section6_blocker` with its exact hypotheses at block size `m = 2`: since
`20 * (|S.tileSet| + 1) ≤ N` gives `2 |S.tileSet| + 1 ≤ N`, the hypotheses are inconsistent. -/
theorem section6_blocker_m_two {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N)
    (R : Tile.Blocks.Representation 2 2 2 (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N))))
    (hEP : Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N)) :
    ∃ α : S.State, S.Producible α ∧ (∀ p ∈ α.1.support, p 1 ≠ hHeight 2) ∧
      ∀ P : List (PTile Label), HSuccessful S 2 P → ConflictsWith P α.1 :=
  absurd hEP (m2_equivalentProductions S htemp N (by omega) R)

end MW17

#print axioms MW17.no_retreat
#print axioms MW17.seed_path
#print axioms MW17.entry_of_path
#print axioms MW17.m2_entries
#print axioms MW17.m2
#print axioms MW17.m2_equivalentProductions
#print axioms MW17.section6_blocker_m_two
