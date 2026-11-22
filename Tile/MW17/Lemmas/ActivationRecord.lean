/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.M2
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# Activation records and THEOREM A (`N ≤ C_m(q)`)

Source: a cold audit.md sec. 2-4 (claim), a cold audit.md (cold audit, VALID; the
`a_2 = 0` write-up gap is absorbed here by recording crossings from the seed parent of the
route, so a first entry bonded to a seed tile is an ordinary crossing).

* `events X p L`: the crossings of the vertical line `x = X - 1/2` by the route `p :: L`, in
  order.  An eastward crossing `a → b` (`a.x < X ≤ b.x`) records `(y(b), type a)`, a westward
  crossing records `(y(a), type b)`: the height and the full tile type on the west side.
* `activationRecord m ρ k t`: the crossings of `x = mk - 1/2` by the seed route `ρ` up to its
  activation index `t` at column `k` (`IsActivation`).
* `record_props`: an activation record has odd length `≤ m`, pairwise distinct heights in
  `[0, m)` and tile types in `S.tileSet` (item 1).
* `splice`, `splice_spec`: the alternating splice, a lockstep recursion over the recipient
  route.  Recipient tiles west of the line are kept; at every recipient entry the next donor
  inside piece, translated by `v`, is inserted.  If the donor and recipient crossing lists agree,
  the result is a positive labelled route, simple, whose tiles are the recipient's western tiles
  and all translated donor inside tiles.
* `record_cross`: equal activation records at different columns `k, k' ∈ [2, N + 1]` (any two
  seed routes, possibly equal) contradict `ProductionCore` (item 2).
* `recordBound m q = ∑_{s odd, s ≤ m} m!/(m-s)! q^s`; `theorem_A`: `ProductionCore` forces
  `N ≤ recordBound m |S.tileSet|` (item 3), and `section6_blocker_of_lt_C`.
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v

/-! ## 1. Crossing lists, pieces and the alternating splice (pure list geometry) -/

section Lists

variable {Label : Type v}

/-- Translate a labelled tile. -/
def tr (v : Pos) (n : PTile Label) : PTile Label := (Position.translate v n.1, n.2)

/-- The ordered crossings of the line `x = X - 1/2` by the route `p :: L`. -/
def events (X : ℤ) : PTile Label → List (PTile Label) → List (ℤ × TileType 2 (GluePort Label))
  | _, [] => []
  | p, c :: rest =>
      (if p.1 0 < X ∧ X ≤ c.1 0 then [(c.1 1, p.2)]
        else if X ≤ p.1 0 ∧ c.1 0 < X then [(p.1 1, c.2)] else []) ++ events X c rest

theorem events_nil (X : ℤ) (p : PTile Label) : events X p [] = [] := rfl

theorem events_cons_E {X : ℤ} {p c : PTile Label} {rest : List (PTile Label)}
    (hp : p.1 0 < X) (hc : X ≤ c.1 0) :
    events X p (c :: rest) = (c.1 1, p.2) :: events X c rest := by
  show (if p.1 0 < X ∧ X ≤ c.1 0 then [(c.1 1, p.2)]
    else if X ≤ p.1 0 ∧ c.1 0 < X then [(p.1 1, c.2)] else []) ++ events X c rest = _
  rw [if_pos ⟨hp, hc⟩]
  rfl

theorem events_cons_W {X : ℤ} {p c : PTile Label} {rest : List (PTile Label)}
    (hp : X ≤ p.1 0) (hc : c.1 0 < X) :
    events X p (c :: rest) = (p.1 1, c.2) :: events X c rest := by
  show (if p.1 0 < X ∧ X ≤ c.1 0 then [(c.1 1, p.2)]
    else if X ≤ p.1 0 ∧ c.1 0 < X then [(p.1 1, c.2)] else []) ++ events X c rest = _
  rw [if_neg (by omega), if_pos ⟨hp, hc⟩]
  rfl

theorem events_cons_oo {X : ℤ} {p c : PTile Label} {rest : List (PTile Label)}
    (hp : p.1 0 < X) (hc : c.1 0 < X) : events X p (c :: rest) = events X c rest := by
  show (if p.1 0 < X ∧ X ≤ c.1 0 then [(c.1 1, p.2)]
    else if X ≤ p.1 0 ∧ c.1 0 < X then [(p.1 1, c.2)] else []) ++ events X c rest = _
  rw [if_neg (by omega), if_neg (by omega)]
  rfl

theorem events_cons_ii {X : ℤ} {p c : PTile Label} {rest : List (PTile Label)}
    (hp : X ≤ p.1 0) (hc : X ≤ c.1 0) : events X p (c :: rest) = events X c rest := by
  show (if p.1 0 < X ∧ X ≤ c.1 0 then [(c.1 1, p.2)]
    else if X ≤ p.1 0 ∧ c.1 0 < X then [(p.1 1, c.2)] else []) ++ events X c rest = _
  rw [if_neg (by omega), if_neg (by omega)]
  rfl

theorem events_out_nil {X : ℤ} :
    ∀ (D : List (PTile Label)) (p : PTile Label), p.1 0 < X → events X p D = [] →
      ∀ d ∈ D, d.1 0 < X
  | [], _, _, _ => fun _ h => by cases h
  | n :: r, p, hp, h => by
      by_cases hn : n.1 0 < X
      · rw [events_cons_oo hp hn] at h
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hn
        · exact events_out_nil r n hn h d hd
      · rw [events_cons_E hp (not_lt.mp hn)] at h
        cases h

/-- Drop the western tiles at the front of a route (keeping the last one as parent). -/
def skipOut (X : ℤ) : PTile Label → List (PTile Label) → PTile Label × List (PTile Label)
  | p, [] => (p, [])
  | p, n :: r => if n.1 0 < X then skipOut X n r else (p, n :: r)

/-- Split off the maximal run of eastern tiles at the front of a route; also return the last
tile of the run (or the parent if the run is empty). -/
def runIn (X : ℤ) :
    PTile Label → List (PTile Label) → List (PTile Label) × PTile Label × List (PTile Label)
  | p, [] => ([], p, [])
  | p, n :: r =>
      if X ≤ n.1 0 then (n :: (runIn X n r).1, (runIn X n r).2.1, (runIn X n r).2.2)
      else ([], p, n :: r)

variable (law : Model.InteractionLaw (GluePort Label))

theorem skipOut_spec (X : ℤ) : ∀ (D : List (PTile Label)) (p : PTile Label),
    (PositiveLabeledPath law p D →
      PositiveLabeledPath law (skipOut X p D).1 (skipOut X p D).2) ∧
    (p.1 0 < X → (skipOut X p D).1.1 0 < X) ∧
    (p.1 0 < X → events X p D = events X (skipOut X p D).1 (skipOut X p D).2) ∧
    (∀ d1 D1, (skipOut X p D).2 = d1 :: D1 → X ≤ d1.1 0) ∧
    (∀ d ∈ D, X ≤ d.1 0 → d ∈ (skipOut X p D).2) ∧
    (skipOut X p D).2.Sublist D
  | [], p => ⟨id, id, fun _ => rfl, fun _ _ h => (by cases h), fun _ h => (by cases h),
      List.Sublist.refl _⟩
  | n :: r, p => by
      by_cases hn : n.1 0 < X
      · have ih := skipOut_spec X r n
        have hs : skipOut X p (n :: r) = skipOut X n r := if_pos hn
        rw [hs]
        refine ⟨fun h => ?_, fun _ => ih.2.1 hn, fun hp => ?_, ih.2.2.2.1, fun d hd hdin => ?_,
          ih.2.2.2.2.2.trans (List.sublist_cons_self _ _)⟩
        · cases h with
          | cons _ hr => exact ih.1 hr
        · rw [events_cons_oo hp hn]
          exact ih.2.2.1 hn
        · rcases List.mem_cons.mp hd with rfl | hd
          · omega
          · exact ih.2.2.2.2.1 d hd hdin
      · have hs : skipOut X p (n :: r) = (p, n :: r) := if_neg hn
        rw [hs]
        refine ⟨id, id, fun _ => rfl, fun d1 D1 h => ?_, fun d hd _ => hd, List.Sublist.refl _⟩
        cases h
        omega

theorem runIn_spec (X : ℤ) : ∀ (D : List (PTile Label)) (p : PTile Label),
    (PositiveLabeledPath law p D →
      PositiveLabeledPath law p (runIn X p D).1 ∧
        PositiveLabeledPath law (runIn X p D).2.1 (runIn X p D).2.2) ∧
    lastN p (runIn X p D).1 = (runIn X p D).2.1 ∧
    (X ≤ p.1 0 → events X p D = events X (runIn X p D).2.1 (runIn X p D).2.2) ∧
    (X ≤ p.1 0 → X ≤ (runIn X p D).2.1.1 0) ∧
    (∀ n ∈ (runIn X p D).1, X ≤ n.1 0) ∧
    (runIn X p D).1 ++ (runIn X p D).2.2 = D ∧
    (∀ d1 D1, (runIn X p D).2.2 = d1 :: D1 → d1.1 0 < X)
  | [], p => ⟨fun _ => ⟨.nil _, .nil _⟩, rfl, fun _ => rfl, id, fun _ h => (by cases h), rfl,
      fun _ _ h => (by cases h)⟩
  | n :: r, p => by
      by_cases hn : X ≤ n.1 0
      · have ih := runIn_spec X r n
        have hs : runIn X p (n :: r) =
            (n :: (runIn X n r).1, (runIn X n r).2.1, (runIn X n r).2.2) := if_pos hn
        rw [hs]
        refine ⟨fun h => ?_, ih.2.1, fun hp => ?_, fun _ => ih.2.2.2.1 hn, fun x hx => ?_,
          by rw [List.cons_append, ih.2.2.2.2.2.1], ih.2.2.2.2.2.2⟩
        · cases h with
          | cons hs' hr => exact ⟨.cons hs' (ih.1 hr).1, (ih.1 hr).2⟩
        · rw [events_cons_ii hp hn]
          exact ih.2.2.1 hn
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact hn
          · exact ih.2.2.2.2.1 x hx
      · have hs : runIn X p (n :: r) = ([], p, n :: r) := if_neg hn
        rw [hs]
        refine ⟨fun h => ⟨.nil _, h⟩, rfl, fun _ => rfl, id, fun _ h => (by cases h), rfl,
          fun d1 D1 h => ?_⟩
        cases h
        omega

omit law in
theorem plp_append {law : Model.InteractionLaw (GluePort Label)} {p : PTile Label}
    {A B : List (PTile Label)} (hA : PositiveLabeledPath law p A)
    (hB : PositiveLabeledPath law (lastN p A) B) : PositiveLabeledPath law p (A ++ B) := by
  induction hA with
  | nil => exact hB
  | cons hs _ ih => exact .cons hs (ih hB)

omit law in
theorem lastN_map_tr (v : Pos) : ∀ (A : List (PTile Label)) (p : PTile Label),
    lastN (tr v p) (A.map (tr v)) = tr v (lastN p A)
  | [], _ => rfl
  | c :: rest, _ => lastN_map_tr v rest c

omit law in
theorem cross_E {law : Model.InteractionLaw (GluePort Label)} {a b : PTile Label} {X : ℤ}
    (h : PositiveRouteStep law a b) (ha : a.1 0 < X) (hb : X ≤ b.1 0) :
    a.1 0 = X - 1 ∧ b.1 0 = X ∧ a.1 1 = b.1 1 := by
  rcases adj_coords h with h1 | h1 | h1 | h1 <;> omega

omit law in
theorem cross_W {law : Model.InteractionLaw (GluePort Label)} {a b : PTile Label} {X : ℤ}
    (h : PositiveRouteStep law a b) (ha : X ≤ a.1 0) (hb : b.1 0 < X) :
    a.1 0 = X ∧ b.1 0 = X - 1 ∧ a.1 1 = b.1 1 := by
  rcases adj_coords h with h1 | h1 | h1 | h1 <;> omega

omit law in
theorem tr_x (X X' : ℤ) (d : PTile Label) : (tr ![X' - X, 0] d).1 0 = X' - X + d.1 0 := by
  simp only [tr, Position.translate_apply, vec2_zero]

omit law in
theorem tr_y (X X' : ℤ) (d : PTile Label) : (tr ![X' - X, 0] d).1 1 = d.1 1 := by
  simp only [tr, Position.translate_apply, vec2_one, zero_add]

omit law in
theorem map_fst_tr (v : Pos) (l : List (PTile Label)) :
    (l.map (tr v)).map Prod.fst = (l.map Prod.fst).map (Position.translate v) := by
  simp [List.map_map, Function.comp_def, tr]

/-- **The alternating splice.**  Walk along the recipient route; keep its tiles west of `X'`;
at each recipient entry insert the next donor piece east of `X`, translated by `v`. -/
def splice (X X' : ℤ) (v : Pos) :
    PTile Label → List (PTile Label) → PTile Label → List (PTile Label) → List (PTile Label)
  | _, _, _, [] => []
  | dp, D, rp, c :: rest =>
      if c.1 0 < X' then
        if X' ≤ rp.1 0 then c :: splice X X' v (D.headD dp) D.tail c rest
        else c :: splice X X' v dp D c rest
      else if rp.1 0 < X' then
        (((skipOut X dp D).2.headD dp ::
            (runIn X ((skipOut X dp D).2.headD dp) (skipOut X dp D).2.tail).1).map (tr v)) ++
          splice X X' v (runIn X ((skipOut X dp D).2.headD dp) (skipOut X dp D).2.tail).2.1
            (runIn X ((skipOut X dp D).2.headD dp) (skipOut X dp D).2.tail).2.2 c rest
      else splice X X' v dp D c rest

omit law in
theorem splice_oo {X X' : ℤ} {v : Pos} {dp rp c : PTile Label} {D rest : List (PTile Label)}
    (hc : c.1 0 < X') (hr : ¬ X' ≤ rp.1 0) :
    splice X X' v dp D rp (c :: rest) = c :: splice X X' v dp D c rest := by
  simp only [splice, if_pos hc, if_neg hr]

omit law in
theorem splice_exit {X X' : ℤ} {v : Pos} {dp rp c : PTile Label} {D rest : List (PTile Label)}
    (hc : c.1 0 < X') (hr : X' ≤ rp.1 0) :
    splice X X' v dp D rp (c :: rest) = c :: splice X X' v (D.headD dp) D.tail c rest := by
  simp only [splice, if_pos hc, if_pos hr]

omit law in
theorem splice_entry {X X' : ℤ} {v : Pos} {dp rp c : PTile Label} {D rest : List (PTile Label)}
    (hc : ¬ c.1 0 < X') (hr : rp.1 0 < X') :
    splice X X' v dp D rp (c :: rest) =
      (((skipOut X dp D).2.headD dp ::
          (runIn X ((skipOut X dp D).2.headD dp) (skipOut X dp D).2.tail).1).map (tr v)) ++
        splice X X' v (runIn X ((skipOut X dp D).2.headD dp) (skipOut X dp D).2.tail).2.1
          (runIn X ((skipOut X dp D).2.headD dp) (skipOut X dp D).2.tail).2.2 c rest := by
  simp only [splice, if_neg hc, if_pos hr]

omit law in
theorem splice_ii {X X' : ℤ} {v : Pos} {dp rp c : PTile Label} {D rest : List (PTile Label)}
    (hc : ¬ c.1 0 < X') (hr : ¬ rp.1 0 < X') :
    splice X X' v dp D rp (c :: rest) = splice X X' v dp D c rest := by
  simp only [splice, if_neg hc, if_neg hr]

/-- **Splice specification.**  If donor and recipient have the same crossing list, the splice is
a positive labelled route from the current parent `ℓ`, simple, made of the recipient's western
tiles and all translated donor eastern tiles.  The invariant is either "both west, parent is the
recipient tile" or "both east, parent is the translated last donor tile, next donor tile west". -/
theorem splice_spec (X X' : ℤ) :
    ∀ (R : List (PTile Label)) (dp : PTile Label) (D : List (PTile Label)) (rp ℓ : PTile Label),
      PositiveLabeledPath law dp D → PositiveLabeledPath law rp R →
      (D.map Prod.fst).Nodup → (R.map Prod.fst).Nodup →
      events X dp D = events X' rp R →
      ((dp.1 0 < X ∧ rp.1 0 < X' ∧ ℓ = rp) ∨
        (X ≤ dp.1 0 ∧ X' ≤ rp.1 0 ∧ ℓ = tr ![X' - X, 0] dp ∧
          ∀ d D', D = d :: D' → d.1 0 < X)) →
      PositiveLabeledPath law ℓ (splice X X' ![X' - X, 0] dp D rp R) ∧
      ((splice X X' ![X' - X, 0] dp D rp R).map Prod.fst).Nodup ∧
      (∀ n ∈ splice X X' ![X' - X, 0] dp D rp R,
        (n ∈ R ∧ n.1 0 < X') ∨ ∃ d ∈ D, X ≤ d.1 0 ∧ n = tr ![X' - X, 0] d) ∧
      (∀ d ∈ D, X ≤ d.1 0 → tr ![X' - X, 0] d ∈ splice X X' ![X' - X, 0] dp D rp R) := by
  intro R
  induction R with
  | nil =>
      intro dp D rp ℓ _ _ _ _ hev hinv
      refine ⟨.nil _, List.nodup_nil, fun n hn => (by cases hn), fun d hd hdin => ?_⟩
      exfalso
      rw [events_nil] at hev
      rcases hinv with ⟨hdp, -, -⟩ | ⟨hdp, -, -, hhead⟩
      · exact absurd (events_out_nil D dp hdp hev d hd) (not_lt.mpr hdin)
      · cases D with
        | nil => cases hd
        | cons d0 D0 =>
            rw [events_cons_W hdp (hhead d0 D0 rfl)] at hev
            cases hev
  | cons c rest ih =>
      intro dp D rp ℓ hD hR hDn hRn hev hinv
      obtain ⟨hstep, hrest⟩ : PositiveRouteStep law rp c ∧ PositiveLabeledPath law c rest := by
        cases hR with
        | cons h1 h2 => exact ⟨h1, h2⟩
      rw [List.map_cons, List.nodup_cons] at hRn
      obtain ⟨hcR, hRn'⟩ := hRn
      by_cases hc : c.1 0 < X'
      · rcases hinv with ⟨hdp, hrp, rfl⟩ | ⟨hdp, hrp, rfl, hhead⟩
        · -- both west: keep `c`
          rw [splice_oo hc (not_le.mpr hrp)]
          rw [events_cons_oo hrp hc] at hev
          obtain ⟨i1, i2, i3, i4⟩ := ih dp D c c hD hrest hDn hRn' hev (Or.inl ⟨hdp, hc, rfl⟩)
          refine ⟨.cons hstep i1, ?_, ?_, fun d hd hdin => List.mem_cons_of_mem _ (i4 d hd hdin)⟩
          · rw [List.map_cons, List.nodup_cons]
            refine ⟨fun hmem => ?_, i2⟩
            obtain ⟨n, hn, hne⟩ := List.mem_map.mp hmem
            rcases i3 n hn with ⟨hnr, _⟩ | ⟨d, _, hdin, rfl⟩
            · exact hcR (List.mem_map.mpr ⟨n, hnr, hne⟩)
            · have := congrFun hne 0
              rw [tr_x] at this
              omega
          · intro n hn
            rcases List.mem_cons.mp hn with rfl | hn
            · exact Or.inl ⟨List.mem_cons.mpr (Or.inl rfl), hc⟩
            · rcases i3 n hn with ⟨h1, h2⟩ | h
              · exact Or.inl ⟨List.mem_cons_of_mem _ h1, h2⟩
              · exact Or.inr h
        · -- exit: the recipient leaves, the donor leaves at the same height
          rw [events_cons_W hrp hc] at hev
          cases D with
          | nil =>
              rw [events_nil] at hev
              cases hev
          | cons d D' =>
              have hd : d.1 0 < X := hhead d D' rfl
              rw [events_cons_W hdp hd] at hev
              simp only [List.cons.injEq, Prod.mk.injEq] at hev
              obtain ⟨⟨hy, hty⟩, hev'⟩ := hev
              rw [splice_exit hc hrp]
              simp only [List.headD_cons, List.tail_cons]
              obtain ⟨hstepD, hD'⟩ : PositiveRouteStep law dp d ∧ PositiveLabeledPath law d D' := by
                cases hD with
                | cons h1 h2 => exact ⟨h1, h2⟩
              rw [List.map_cons, List.nodup_cons] at hDn
              obtain ⟨i1, i2, i3, i4⟩ :=
                ih d D' c c hD' hrest hDn.2 hRn' hev' (Or.inl ⟨hd, hc, rfl⟩)
              have g1 := cross_W hstepD hdp hd
              have g2 := cross_W hstep hrp hc
              have htrd : tr ![X' - X, 0] d = c := by
                apply Prod.ext
                · apply pos_ext
                  · rw [tr_x]
                    omega
                  · rw [tr_y]
                    omega
                · exact hty
              have hseam : PositiveRouteStep law (tr ![X' - X, 0] dp) (tr ![X' - X, 0] d) :=
                hstepD.translate _
              rw [htrd] at hseam
              refine ⟨.cons hseam i1, ?_, ?_, ?_⟩
              · rw [List.map_cons, List.nodup_cons]
                refine ⟨fun hmem => ?_, i2⟩
                obtain ⟨n, hn, hne⟩ := List.mem_map.mp hmem
                rcases i3 n hn with ⟨hnr, _⟩ | ⟨d0, _, hdin, rfl⟩
                · exact hcR (List.mem_map.mpr ⟨n, hnr, hne⟩)
                · have := congrFun hne 0
                  rw [tr_x] at this
                  omega
              · intro n hn
                rcases List.mem_cons.mp hn with rfl | hn
                · exact Or.inl ⟨List.mem_cons.mpr (Or.inl rfl), hc⟩
                · rcases i3 n hn with ⟨h1, h2⟩ | ⟨d0, hd0, h3, h4⟩
                  · exact Or.inl ⟨List.mem_cons_of_mem _ h1, h2⟩
                  · exact Or.inr ⟨d0, List.mem_cons_of_mem _ hd0, h3, h4⟩
              · intro d0 hd0 hdin
                rcases List.mem_cons.mp hd0 with rfl | hd0
                · omega
                · exact List.mem_cons_of_mem _ (i4 d0 hd0 hdin)
      · have hc' : X' ≤ c.1 0 := not_lt.mp hc
        rcases hinv with ⟨hdp, hrp, hℓ⟩ | ⟨hdp, hrp, rfl, hhead⟩
        · -- entry: insert the next donor piece
          subst ℓ
          rw [events_cons_E hrp hc'] at hev
          obtain ⟨S1, S2, S3, S4, S5, S6⟩ := skipOut_spec law X D dp
          rw [S3 hdp] at hev
          have hdq : (skipOut X dp D).1.1 0 < X := S2 hdp
          rw [splice_entry hc hrp]
          rcases hs : (skipOut X dp D).2 with _ | ⟨d1, D1⟩
          · rw [hs, events_nil] at hev
            cases hev
          · rw [hs] at hev S1 S6
            simp only [List.headD_cons, List.tail_cons]
            have hd1 : X ≤ d1.1 0 := S4 d1 D1 hs
            rw [events_cons_E hdq hd1] at hev
            simp only [List.cons.injEq, Prod.mk.injEq] at hev
            obtain ⟨⟨hy, hty⟩, hev'⟩ := hev
            obtain ⟨hstepq, hD1⟩ : PositiveRouteStep law (skipOut X dp D).1 d1 ∧
                PositiveLabeledPath law d1 D1 := by
              cases S1 hD with
              | cons h1 h2 => exact ⟨h1, h2⟩
            obtain ⟨R1, R2, R3, R4, R5, R6, R7⟩ := runIn_spec law X D1 d1
            obtain ⟨hrun, hrest'⟩ := R1 hD1
            have hev'' := (R3 hd1).symm.trans hev'
            -- positions of `d1 :: run ++ rest'` are distinct
            have hnd1 : ((d1 :: D1).map Prod.fst).Nodup := hDn.sublist (S6.map _)
            rw [← R6] at hnd1
            have hnd2 : ((d1 :: (runIn X d1 D1).1).map Prod.fst ++
                (runIn X d1 D1).2.2.map Prod.fst).Nodup := by
              rw [← List.map_append]
              exact hnd1
            rw [List.nodup_append] at hnd2
            obtain ⟨hndA, hndB, hdisj⟩ := hnd2
            obtain ⟨i1, i2, i3, i4⟩ := ih _ _ c _ hrest' hrest hndB hRn' hev''
              (Or.inr ⟨R4 hd1, hc', rfl, R7⟩)
            have hsub1 : ∀ x ∈ d1 :: (runIn X d1 D1).1, x ∈ D := by
              intro x hx
              apply S6.subset
              rcases List.mem_cons.mp hx with rfl | hx
              · exact List.mem_cons.mpr (Or.inl rfl)
              · rw [← R6]
                exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)
            have hsub2 : ∀ x ∈ (runIn X d1 D1).2.2, x ∈ D := by
              intro x hx
              apply S6.subset
              rw [← R6]
              exact List.mem_cons_of_mem _ (List.mem_append_right _ hx)
            have hinA : ∀ x ∈ d1 :: (runIn X d1 D1).1, X ≤ x.1 0 := by
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact hd1
              · exact R5 x hx
            have g1 := cross_E hstepq hdq hd1
            have g2 := cross_E hstep hrp hc'
            have htrq : tr ![X' - X, 0] (skipOut X dp D).1 = rp := by
              apply Prod.ext
              · apply pos_ext
                · rw [tr_x]
                  omega
                · rw [tr_y]
                  omega
              · exact hty
            have hseam : PositiveRouteStep law (tr ![X' - X, 0] (skipOut X dp D).1)
                (tr ![X' - X, 0] d1) := hstepq.translate _
            rw [htrq] at hseam
            have hA : PositiveLabeledPath law rp
                ((d1 :: (runIn X d1 D1).1).map (tr ![X' - X, 0])) :=
              .cons hseam (hrun.translate _)
            have hlast : lastN rp ((d1 :: (runIn X d1 D1).1).map (tr ![X' - X, 0])) =
                tr ![X' - X, 0] (runIn X d1 D1).2.1 := by
              rw [List.map_cons]
              show lastN (tr ![X' - X, 0] d1) ((runIn X d1 D1).1.map (tr ![X' - X, 0])) = _
              rw [lastN_map_tr, R2]
            refine ⟨plp_append hA (by rw [hlast]; exact i1), ?_, ?_, ?_⟩
            · rw [List.map_append, List.nodup_append]
              refine ⟨?_, i2, ?_⟩
              · rw [map_fst_tr]
                exact hndA.map (Position.translate_injective _)
              · intro a ha b hb hab
                rw [map_fst_tr] at ha
                obtain ⟨xa, hxa, rfl⟩ := List.mem_map.mp ha
                obtain ⟨xA, hxA, rfl⟩ := List.mem_map.mp hxa
                obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hb
                rcases i3 n hn with ⟨_, hnx⟩ | ⟨y, hy0, _, rfl⟩
                · have := congrFun hab 0
                  have hx := hinA xA hxA
                  simp only [Position.translate_apply, vec2_zero] at this
                  omega
                · have hab' : xA.1 = y.1 := Position.translate_injective _ hab
                  exact hdisj _ (List.mem_map.mpr ⟨xA, hxA, rfl⟩) _
                    (List.mem_map.mpr ⟨y, hy0, rfl⟩) hab'
            · intro n hn
              rcases List.mem_append.mp hn with hn | hn
              · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hn
                exact Or.inr ⟨x, hsub1 x hx, hinA x hx, rfl⟩
              · rcases i3 n hn with ⟨h1, h2⟩ | ⟨y, hy0, h3, h4⟩
                · exact Or.inl ⟨List.mem_cons_of_mem _ h1, h2⟩
                · exact Or.inr ⟨y, hsub2 y hy0, h3, h4⟩
            · intro d hd hdin
              have hd' := S5 d hd hdin
              rw [hs] at hd'
              rcases List.mem_cons.mp hd' with rfl | hd'
              · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_cons.mpr (Or.inl rfl),
                  rfl⟩)
              · rw [← R6] at hd'
                rcases List.mem_append.mp hd' with hd' | hd'
                · exact List.mem_append_left _
                    (List.mem_map.mpr ⟨d, List.mem_cons_of_mem _ hd', rfl⟩)
                · exact List.mem_append_right _ (i4 d hd' hdin)
        · -- both east: skip the recipient tile
          rw [splice_ii hc (not_lt.mpr hrp)]
          rw [events_cons_ii hrp hc'] at hev
          obtain ⟨i1, i2, i3, i4⟩ :=
            ih dp D c _ hD hrest hDn hRn' hev (Or.inr ⟨hdp, hc', rfl, hhead⟩)
          refine ⟨i1, i2, fun n hn => ?_, i4⟩
          rcases i3 n hn with ⟨h1, h2⟩ | h
          · exact Or.inl ⟨List.mem_cons_of_mem _ h1, h2⟩
          · exact Or.inr h

/-! ### Properties of crossing lists -/

omit law in
theorem events_types : ∀ (L : List (PTile Label)) (p : PTile Label) (X : ℤ),
    ∀ e ∈ events X p L, ∃ n ∈ p :: L, e.2 = n.2
  | [], _, _ => fun _ h => by cases h
  | c :: rest, p, X => by
      intro e he
      rw [show events X p (c :: rest) = _ from rfl] at he
      rcases List.mem_append.mp he with he | he
      · split_ifs at he
        · rw [List.mem_singleton] at he
          exact ⟨p, List.mem_cons.mpr (Or.inl rfl), by rw [he]⟩
        · rw [List.mem_singleton] at he
          exact ⟨c, List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl rfl)), by rw [he]⟩
        · cases he
      · obtain ⟨n, hn, h⟩ := events_types rest c X e he
        exact ⟨n, List.mem_cons_of_mem _ hn, h⟩

omit law in
theorem events_heights : ∀ (L : List (PTile Label)) (p : PTile Label) (X : ℤ),
    ∀ e ∈ events X p L, ∃ n ∈ p :: L, X ≤ n.1 0 ∧ n.1 1 = e.1
  | [], _, _ => fun _ h => by cases h
  | c :: rest, p, X => by
      intro e he
      rw [show events X p (c :: rest) = _ from rfl] at he
      rcases List.mem_append.mp he with he | he
      · split_ifs at he with h1 h2
        · rw [List.mem_singleton] at he
          exact ⟨c, List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl rfl)), h1.2, by rw [he]⟩
        · rw [List.mem_singleton] at he
          exact ⟨p, List.mem_cons.mpr (Or.inl rfl), h2.1, by rw [he]⟩
        · cases he
      · obtain ⟨n, hn, h⟩ := events_heights rest c X e he
        exact ⟨n, List.mem_cons_of_mem _ hn, h⟩

/-- Both cells of the crossed edge belong to the route. -/
theorem events_edge (X : ℤ) : ∀ (L : List (PTile Label)) (p : PTile Label),
    PositiveLabeledPath law p L →
    ∀ e ∈ events X p L, ∃ u ∈ p :: L, ∃ w ∈ p :: L,
      u.1 0 = X - 1 ∧ u.1 1 = e.1 ∧ w.1 0 = X ∧ w.1 1 = e.1
  | [], _, _ => fun _ h => by cases h
  | c :: rest, p, hch => by
      obtain ⟨hstep, hrest⟩ : PositiveRouteStep law p c ∧ PositiveLabeledPath law c rest := by
        cases hch with
        | cons h1 h2 => exact ⟨h1, h2⟩
      intro e he
      rw [show events X p (c :: rest) = _ from rfl] at he
      rcases List.mem_append.mp he with he | he
      · split_ifs at he with h1 h2
        · rw [List.mem_singleton] at he
          subst he
          have g := cross_E hstep h1.1 h1.2
          exact ⟨p, List.mem_cons.mpr (Or.inl rfl), c,
            List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl rfl)), g.1, g.2.2, g.2.1, rfl⟩
        · rw [List.mem_singleton] at he
          subst he
          have g := cross_W hstep h2.1 h2.2
          exact ⟨c, List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl rfl)), p,
            List.mem_cons.mpr (Or.inl rfl), g.2.1, g.2.2.symm, g.1, rfl⟩
        · cases he
      · obtain ⟨u, hu, w, hw, h⟩ := events_edge X rest c hrest e he
        exact ⟨u, List.mem_cons_of_mem _ hu, w, List.mem_cons_of_mem _ hw, h⟩

/-- The heights of a simple route's crossings are pairwise distinct: two crossings at one
height use the same lattice edge. -/
theorem events_nodup (X : ℤ) : ∀ (L : List (PTile Label)) (p : PTile Label),
    PositiveLabeledPath law p L → ((p :: L).map Prod.fst).Nodup →
    ((events X p L).map Prod.fst).Nodup
  | [], _, _, _ => List.nodup_nil
  | c :: rest, p, hch, hnd => by
      obtain ⟨hstep, hrest⟩ : PositiveRouteStep law p c ∧ PositiveLabeledPath law c rest := by
        cases hch with
        | cons h1 h2 => exact ⟨h1, h2⟩
      have hnd' := hnd
      rw [List.map_cons, List.nodup_cons] at hnd'
      have ih := events_nodup X rest c hrest hnd'.2
      have hp : p.1 ∉ (c :: rest).map Prod.fst := hnd'.1
      have key : ∀ y : ℤ, (p.1 0 = X - 1 ∨ p.1 0 = X) → p.1 1 = y →
          y ∉ (events X c rest).map Prod.fst := by
        intro y hpx hpy hy
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
        obtain ⟨u, hu, w, hw, hu0, hu1, hw0, hw1⟩ := events_edge law X rest c hrest e he
        rcases hpx with hpx | hpx
        · exact hp (List.mem_map.mpr ⟨u, hu, pos_ext (by rw [hu0, hpx]) (by rw [hu1, hpy])⟩)
        · exact hp (List.mem_map.mpr ⟨w, hw, pos_ext (by rw [hw0, hpx]) (by rw [hw1, hpy])⟩)
      by_cases h1 : p.1 0 < X ∧ X ≤ c.1 0
      · rw [events_cons_E h1.1 h1.2, List.map_cons, List.nodup_cons]
        have g := cross_E hstep h1.1 h1.2
        exact ⟨key _ (Or.inl g.1) g.2.2, ih⟩
      · by_cases h2 : X ≤ p.1 0 ∧ c.1 0 < X
        · rw [events_cons_W h2.1 h2.2, List.map_cons, List.nodup_cons]
          have g := cross_W hstep h2.1 h2.2
          exact ⟨key _ (Or.inr g.1) rfl, ih⟩
        · have he : events X p (c :: rest) = events X c rest := by
            show (if p.1 0 < X ∧ X ≤ c.1 0 then [(c.1 1, p.2)]
              else if X ≤ p.1 0 ∧ c.1 0 < X then [(p.1 1, c.2)] else []) ++
                events X c rest = _
            rw [if_neg h1, if_neg h2]
            rfl
          rw [he]
          exact ih

omit law in
/-- Parity: a route from a western parent to an eastern last tile crosses an odd number of
times. -/
theorem events_parity (X : ℤ) : ∀ (L : List (PTile Label)) (p : PTile Label),
    ((events X p L).length + (if X ≤ p.1 0 then 1 else 0)) % 2 =
      (if X ≤ (lastN p L).1 0 then 1 else 0)
  | [], p => by
      show (0 + (if X ≤ p.1 0 then 1 else 0)) % 2 = (if X ≤ p.1 0 then 1 else 0)
      split_ifs <;> rfl
  | c :: rest, p => by
      have ih := events_parity X rest c
      have hl : lastN p (c :: rest) = lastN c rest := rfl
      rw [hl]
      generalize (if X ≤ (lastN c rest).1 0 then 1 else 0) = r at ih ⊢
      by_cases hp : X ≤ p.1 0 <;> by_cases hc : X ≤ c.1 0
      · rw [events_cons_ii hp hc, if_pos hp]
        rw [if_pos hc] at ih
        exact ih
      · rw [events_cons_W hp (not_le.mp hc), if_pos hp, List.length_cons]
        rw [if_neg hc] at ih
        omega
      · rw [events_cons_E (not_le.mp hp) hc, if_neg hp, List.length_cons]
        rw [if_pos hc] at ih
        omega
      · rw [events_cons_oo (not_le.mp hp) (not_le.mp hc), if_neg hp]
        rw [if_neg hc] at ih
        exact ih

end Lists

/-! ## 2. Block coordinates at a general block size -/

section Coords

variable {m : ℕ+} {c : Pos} {i : Fin 2} {k : ℤ}

theorem lt_of_blk_le (h : blockIndex m c i ≤ k) : c i < scaleInt m * k + scaleInt m := by
  obtain ⟨-, h2⟩ := coordinate_bounds_of_blockIndex_eq m c i _ rfl
  have h3 : scaleInt m * (blockIndex m c i + 1) ≤ scaleInt m * (k + 1) :=
    mul_le_mul_of_nonneg_left (by omega) (scaleInt_pos m).le
  have e : scaleInt m * (k + 1) = scaleInt m * k + scaleInt m := by ring
  linarith

theorem le_of_blk_ge (h : k ≤ blockIndex m c i) : scaleInt m * k ≤ c i := by
  obtain ⟨h1, -⟩ := coordinate_bounds_of_blockIndex_eq m c i _ rfl
  have h3 : scaleInt m * k ≤ scaleInt m * blockIndex m c i :=
    mul_le_mul_of_nonneg_left h (scaleInt_pos m).le
  linarith

theorem blk_ge_of_le (h : scaleInt m * k ≤ c i) : k ≤ blockIndex m c i := by
  by_contra hc
  have h1 := lt_of_blk_le (m := m) (c := c) (i := i) (k := k - 1) (by omega)
  have e : scaleInt m * (k - 1) + scaleInt m = scaleInt m * k := by ring
  linarith

theorem blk_le_of_lt (h : c i < scaleInt m * k + scaleInt m) : blockIndex m c i ≤ k := by
  by_contra hc
  have h1 := le_of_blk_ge (m := m) (c := c) (i := i) (k := k + 1) (by omega)
  have e : scaleInt m * (k + 1) = scaleInt m * k + scaleInt m := by ring
  linarith

theorem two_mul_le (hk : 2 ≤ k) : 2 * scaleInt m ≤ scaleInt m * k := by
  have := mul_le_mul_of_nonneg_left hk (scaleInt_pos m).le
  linarith

end Coords

/-! ## 3. Seed routes, activation, and the activation record -/

/-- A seed route: a simple positive labelled route of tiles of `S`, starting at a seed tile
and avoiding the seed. -/
structure SeedRoute {Label : Type v} [DecidableEq Label] (S : System 2 Label) where
  root : PTile Label
  path : List (PTile Label)
  root_seed : S.seed root.1 = some root.2
  chain : PositiveLabeledPath S.glue.interactionLaw root path
  nodup : (path.map Prod.fst).Nodup
  inventory : ∀ n ∈ path, n.2 ∈ S.tileSet
  off_seed : ∀ n ∈ path, S.seed n.1 = none

section Record

variable {Label : Type v} [DecidableEq Label] {S : System 2 Label} {N : ℕ} {m : ℕ+}

/-- `t` is an activation index of column `k` along `ρ`: block `(k, 0)` is undecoded on the
prefix `σ ∪ ρ_{<t}` and decoded on `σ ∪ ρ_{≤t}`. -/
def IsActivation (R : Representation 2 2 m (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N))))
    (ρ : SeedRoute S) (k t : ℕ) : Prop :=
  t < ρ.path.length ∧
    R.decode (extract m (grow S.seed (ρ.path.take t)) (FlippedL.lpos N k)) = none ∧
    R.decode (extract m (grow S.seed (ρ.path.take (t + 1))) (FlippedL.lpos N k)) ≠ none

/-- **The activation record** of column `k` along `ρ` with activation index `t`: the ordered
crossings of the west boundary `x = mk - 1/2` of block column `k` by the route from the seed
tile `ρ.root` up to and including the activation tile, each with its height and the full tile
type on the west side. -/
def activationRecord (m : ℕ+) (ρ : SeedRoute S) (k t : ℕ) :
    List (ℤ × TileType 2 (GluePort Label)) :=
  events (scaleInt m * k) ρ.root (ρ.path.take (t + 1))

omit [DecidableEq Label] in
theorem lastN_concat {α : Type*} : ∀ (p : α) (l : List α) (a : α), lastN p (l ++ [a]) = a
  | _, [], _ => rfl
  | _, c :: rest, a => lastN_concat c rest a

theorem SeedRoute.prefix (htemp : S.TemperatureOne) (ρ : SeedRoute S) (t : ℕ) :
    ∃ F : S.State, S.FiniteProduces S.seedState F ∧ F.1 = grow S.seed (ρ.path.take t) :=
  replay_grow S htemp S.seedState ρ.root (ρ.path.take t) ρ.root_seed (plp_take ρ.chain t)
    (ρ.nodup.sublist ((List.take_sublist _ _).map _))
    (fun n hn => ρ.inventory n ((List.take_sublist _ _).subset hn))
    (fun n hn => ρ.off_seed n ((List.take_sublist _ _).subset hn))

theorem SeedRoute.nodup_root (ρ : SeedRoute S) (t : ℕ) :
    ((ρ.root :: ρ.path.take t).map Prod.fst).Nodup := by
  rw [List.map_cons, List.nodup_cons]
  refine ⟨fun h => ?_, ρ.nodup.sublist ((List.take_sublist _ _).map _)⟩
  obtain ⟨n, hn, he⟩ := List.mem_map.mp h
  have := ρ.off_seed n ((List.take_sublist _ _).subset hn)
  rw [he, ρ.root_seed] at this
  cases this

variable {R : Representation 2 2 m (TileType 2 (GluePort Label))
    (TileType 2 (GluePort (FlippedL.Label.{u} N)))}
  (hcore : Simulation.ProductionCore R (SliceEmbedding.sameDimension 2) S
    (FlippedL.system.{u} N))

include hcore

/-- Seed tiles lie west of `x = 2m`. -/
theorem seed_west {c : Pos} (hc : S.seed c ≠ none) : c 0 < 2 * scaleInt m := by
  have h1 := (halo hcore S.seed_producible le_rfl (by omega)
    (seed_image_none hcore le_rfl) hc).1
  have h2 := lt_of_blk_le (k := 1) h1
  linarith

/-- **Confinement up to activation** (halo before activation, activation-location fact). -/
theorem activation_confine (htemp : S.TemperatureOne) {ρ : SeedRoute S} {k t : ℕ}
    (hk2 : 2 ≤ k) (hkN : k ≤ N + 1) (hact : IsActivation R ρ k t) :
    (∀ n ∈ ρ.root :: ρ.path.take (t + 1), n.1 0 < scaleInt m * k + scaleInt m ∧
      (scaleInt m * k ≤ n.1 0 → 0 ≤ n.1 1 ∧ n.1 1 < scaleInt m)) ∧
    ρ.root.1 0 < scaleInt m * k ∧
    scaleInt m * k ≤ (lastN ρ.root (ρ.path.take (t + 1))).1 0 := by
  obtain ⟨hlen, hnone, hdec⟩ := hact
  obtain ⟨A, hA, hAv⟩ := ρ.prefix htemp t
  have hAp : S.Producible A := Or.inl hA
  have hnoneA : R.decode (extract m A.1 (FlippedL.lpos N k)) = none := by rw [hAv]; exact hnone
  have hlposk : FlippedL.lpos N k = ![(k : ℤ), 0] := FlippedL.lpos_of_le N hkN
  have hk2' : (2 : ℤ) ≤ k := by exact_mod_cast hk2
  have h2m := two_mul_le (m := m) hk2'
  have hroot : ρ.root.1 0 < scaleInt m * k := by
    have := seed_west hcore (c := ρ.root.1) (by rw [ρ.root_seed]; simp)
    linarith
  have htake : ρ.path.take (t + 1) = ρ.path.take t ++ [tl ρ.path t] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hlen, Option.toList_some, tl_eq hlen]
  -- the activation tile lies in block `(k, 0)`
  have hact : blockIndex m (ps ρ.path t) = FlippedL.lpos N k := by
    by_contra hc
    apply hdec
    rw [grow_take_succ _ hlen, extract_place_of_blockIndex_ne m _ _ _ _ hc]
    exact hnone
  have ha0 : blockIndex m (ps ρ.path t) 0 = k := by
    have := congrFun hact 0
    rwa [hlposk, vec2_zero] at this
  have ha1 : blockIndex m (ps ρ.path t) 1 = 0 := by
    have := congrFun hact 1
    rwa [hlposk, vec2_one] at this
  have hbox : ∀ c : Pos, blockIndex m c 0 ≤ k → (blockIndex m c 0 = k → blockIndex m c 1 = 0) →
      c 0 < scaleInt m * k + scaleInt m ∧
        (scaleInt m * k ≤ c 0 → 0 ≤ c 1 ∧ c 1 < scaleInt m) := by
    intro c h1 h2
    refine ⟨lt_of_blk_le h1, fun hx => ?_⟩
    have h3 := blk_ge_of_le hx
    have h4 := h2 (by omega)
    have h5 := le_of_blk_ge (k := 0) (le_of_eq h4.symm)
    have h6 := lt_of_blk_le (k := 0) (le_of_eq h4)
    simp only [mul_zero, zero_add] at h5 h6
    exact ⟨h5, h6⟩
  refine ⟨fun n hn => ?_, hroot, ?_⟩
  · rcases List.mem_cons.mp hn with rfl | hn
    · exact ⟨by linarith [scaleInt_pos m], fun hx => absurd hx (not_le.mpr hroot)⟩
    · rw [htake] at hn
      rcases List.mem_append.mp hn with hn | hn
      · have hocc : A.1 n.1 ≠ none := by
          rw [hAv, grow_of_mem (ρ.nodup.sublist ((List.take_sublist _ _).map _)) hn]
          simp
        obtain ⟨h1, h2⟩ := halo hcore hAp (by omega) hkN hnoneA hocc
        exact hbox n.1 h1 h2
      · rw [List.mem_singleton] at hn
        subst hn
        exact hbox (ps ρ.path t) (le_of_eq ha0) (fun _ => ha1)
  · rw [htake, lastN_concat]
    exact le_of_blk_ge (le_of_eq ha0.symm)

/-- **Activation-record properties** (item 1): odd length at most `m`, pairwise distinct
heights in `[0, m)`, west-side tile types in `S.tileSet`. -/
theorem record_props (htemp : S.TemperatureOne) {ρ : SeedRoute S} {k t : ℕ}
    (hk2 : 2 ≤ k) (hkN : k ≤ N + 1) (hact : IsActivation R ρ k t) :
    (activationRecord m ρ k t).length % 2 = 1 ∧
    (activationRecord m ρ k t).length ≤ m ∧
    ((activationRecord m ρ k t).map Prod.fst).Nodup ∧
    (∀ e ∈ activationRecord m ρ k t, 0 ≤ e.1 ∧ e.1 < scaleInt m) ∧
    (∀ e ∈ activationRecord m ρ k t, e.2 ∈ S.tileSet) := by
  obtain ⟨hconf, hroot, hlast⟩ := activation_confine hcore htemp hk2 hkN hact
  have hpar := events_parity (scaleInt m * k) (ρ.path.take (t + 1)) ρ.root
  rw [if_neg (not_le.mpr hroot), if_pos hlast] at hpar
  have hnd := events_nodup S.glue.interactionLaw (scaleInt m * k) (ρ.path.take (t + 1)) ρ.root
    (plp_take ρ.chain _) (ρ.nodup_root _)
  have hy : ∀ e ∈ activationRecord m ρ k t, 0 ≤ e.1 ∧ e.1 < scaleInt m := by
    intro e he
    obtain ⟨n, hn, hx, hny⟩ := events_heights _ _ _ e he
    rw [← hny]
    exact (hconf n hn).2 hx
  refine ⟨by simpa only [activationRecord, Nat.add_zero] using hpar, ?_, hnd, hy, ?_⟩
  · -- distinct heights in `[0, m)`
    have hnd' : (((activationRecord m ρ k t).map Prod.fst).map Int.toNat).Nodup := by
      refine hnd.map_on fun a ha b hb hab => ?_
      obtain ⟨ea, hea, rfl⟩ := List.mem_map.mp ha
      obtain ⟨eb, heb, rfl⟩ := List.mem_map.mp hb
      have h1 := (hy ea hea).1
      have h2 := (hy eb heb).1
      omega
    have hsub : (((activationRecord m ρ k t).map Prod.fst).map Int.toNat).toFinset ⊆
        Finset.range m := by
      intro x hx
      rw [List.mem_toFinset] at hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      have := (hy e he).2
      have hm := m.pos
      rw [Finset.mem_range]
      simp only [scaleInt] at this
      omega
    have := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd', Finset.card_range, List.length_map,
      List.length_map] at this
    exact this
  · intro e he
    obtain ⟨n, hn, hne⟩ := events_types _ _ _ e he
    rw [hne]
    rcases List.mem_cons.mp hn with rfl | hn
    · exact S.seed_usesOnly _ _ ρ.root_seed
    · exact ρ.inventory n ((List.take_sublist _ _).subset hn)

/-- **ACTIVATION-RECORD CROSS** (item 2).  Equal activation records at different columns
`k, k' ∈ [2, N + 1]` (along any two seed routes) contradict the production core. -/
theorem record_cross (htemp : S.TemperatureOne) (ρ ρ' : SeedRoute S) {k k' t t' : ℕ}
    (hk2 : 2 ≤ k) (hkN : k ≤ N + 1) (hk2' : 2 ≤ k') (hkN' : k' ≤ N + 1) (hne : k ≠ k')
    (hact : IsActivation R ρ k t) (hact' : IsActivation R ρ' k' t')
    (heq : activationRecord m ρ k t = activationRecord m ρ' k' t') : False := by
  obtain ⟨-, hroot, -⟩ := activation_confine hcore htemp hk2 hkN hact
  obtain ⟨-, hroot', -⟩ := activation_confine hcore htemp hk2' hkN' hact'
  set X := scaleInt m * k with hX
  set X' := scaleInt m * k' with hX'
  have hk2'' : (2 : ℤ) ≤ k' := by exact_mod_cast hk2'
  have h2m' := two_mul_le (m := m) hk2''
  have hk2k : (2 : ℤ) ≤ k := by exact_mod_cast hk2
  have h2m := two_mul_le (m := m) hk2k
  set D := ρ.path.take (t + 1) with hD
  set Rr := ρ'.path.take (t' + 1) with hRr
  have hDnd : (D.map Prod.fst).Nodup := ρ.nodup.sublist ((List.take_sublist _ _).map _)
  have hRnd : (Rr.map Prod.fst).Nodup := ρ'.nodup.sublist ((List.take_sublist _ _).map _)
  obtain ⟨i1, i2, i3, i4⟩ := splice_spec S.glue.interactionLaw X X' Rr ρ.root D ρ'.root ρ'.root
    (plp_take ρ.chain _) (plp_take ρ'.chain _) hDnd hRnd heq (Or.inl ⟨hroot, hroot', rfl⟩)
  set W := splice X X' ![X' - X, 0] ρ.root D ρ'.root Rr with hW
  -- replay the splice from the seed
  obtain ⟨F, hF, hFv⟩ := replay_grow S htemp S.seedState ρ'.root W ρ'.root_seed i1 i2
    (by
      intro n hn
      rcases i3 n hn with ⟨h1, -⟩ | ⟨d, hd, -, rfl⟩
      · exact ρ'.inventory n ((List.take_sublist _ _).subset h1)
      · exact ρ.inventory d ((List.take_sublist _ _).subset hd))
    (by
      intro n hn
      rcases i3 n hn with ⟨h1, -⟩ | ⟨d, hd, hdx, rfl⟩
      · exact ρ'.off_seed n ((List.take_sublist _ _).subset h1)
      · by_contra hc
        have h1 := seed_west hcore hc
        rw [tr_x] at h1
        linarith)
  have hFp : S.Producible F := Or.inl hF
  -- the donor decodes `lval k`
  obtain ⟨A, hA, hAv⟩ := ρ.prefix htemp (t + 1)
  have hAp : S.Producible A := Or.inl hA
  obtain ⟨t0, ht0⟩ := Option.ne_none_iff_exists'.mp hact.2.2
  have hAt0 : R.decode (extract m A.1 (FlippedL.lpos N k)) = some t0 := by rw [hAv]; exact ht0
  have htk := img_val hcore hAp hAt0
  -- block `(k', 0)` of the splice carries the donor content of block `(k, 0)`
  obtain ⟨w, hw⟩ : ∃ w : Pos, w = ![(k' : ℤ) - k, 0] := ⟨_, rfl⟩
  have hsv : scaleVector m w = ![X' - X, 0] := by
    apply pos_ext
    · simp only [scaleVector, hw, vec2_zero, hX, hX']
      ring
    · simp [scaleVector, hw]
  have hlposT : FlippedL.lpos N k' = Position.translate w (FlippedL.lpos N k) := by
    rw [FlippedL.lpos_of_le N hkN', FlippedL.lpos_of_le N hkN]
    apply pos_ext <;> simp [hw]
  have hext : extract m F.1 (FlippedL.lpos N k') = extract m A.1 (FlippedL.lpos N k) := by
    rw [hlposT, ← extract_translate_scale m w (FlippedL.lpos N k) A.1]
    apply extract_eq_of_eq_on_cells
    intro p hp
    rw [mem_cells_iff] at hp
    obtain ⟨p0, rfl⟩ : ∃ p0, p = Position.translate (scaleVector m w) p0 :=
      ⟨_, (Position.translate_neg_left _ p).symm⟩
    rw [blockIndex_translate_scale] at hp
    have hb0 : blockIndex m p0 = FlippedL.lpos N k := Position.translate_injective w hp
    have hp0x : X ≤ p0 0 := by
      have := congrFun hb0 0
      rw [FlippedL.lpos_of_le N hkN, vec2_zero] at this
      exact le_of_blk_ge (le_of_eq this.symm)
    rw [Configuration.translate_apply, hFv, hAv, hsv]
    by_cases hmem : p0 ∈ D.map Prod.fst
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hmem
      rw [grow_of_mem hDnd hd]
      exact grow_of_mem i2 (i4 d hd hp0x)
    · rw [grow_of_not_mem hmem]
      have hs0 : S.seed p0 = none := by
        by_contra hc
        have := seed_west hcore hc
        linarith
      have hnotW : Position.translate ![X' - X, 0] p0 ∉ W.map Prod.fst := by
        intro h
        obtain ⟨n, hn, he⟩ := List.mem_map.mp h
        rcases i3 n hn with ⟨-, hnx⟩ | ⟨d, hd, -, rfl⟩
        · have := congrFun he 0
          simp only [Position.translate_apply, vec2_zero] at this
          omega
        · exact hmem (List.mem_map.mpr ⟨d, hd, Position.translate_injective _ he⟩)
      rw [grow_of_not_mem hnotW, hs0]
      by_contra hc
      have h1 := seed_west hcore hc
      simp only [Position.translate_apply, vec2_zero] at h1
      linarith
  have hFt0 : R.decode (extract m F.1 (FlippedL.lpos N k')) = some t0 := by
    rw [hext]
    exact hAt0
  have htk' := img_val hcore hFp hFt0
  exact hne (FlippedL.lval_injective N hkN hkN' (htk.symm.trans htk'))

/-- **The full route.**  Completeness at the `T_N` prefix with a column tile gives a seed route
whose full growth decodes every column `≤ N + 1`. -/
theorem exists_full_route (htemp : S.TemperatureOne) (hN1 : 1 ≤ N) :
    ∃ ρ : SeedRoute S, ∀ k, k ≤ N + 1 →
      R.decode (extract m (grow S.seed ρ.path) (FlippedL.lpos N k)) ≠ none := by
  classical
  obtain ⟨τ, hτ, -, -, -, hcol⟩ := FlippedL.exists_prefix_state.{u} N
  obtain ⟨α, hα, himg⟩ := hcore.complete τ hτ
  have hdec : R.decode (extract m α.1 (FlippedL.columnPos N)) =
      some (FlippedL.columnTile.{u} N) := by
    have := congrFun himg (FlippedL.columnPos N)
    rw [Representation.represented_apply, SliceEmbedding.sameDimension_embed] at this
    rw [this]
    exact hcol
  have hEU : R.decode Configuration.empty = none := empty_undefined hcore
  have hocc : OccupiedBlock m α.1 (FlippedL.columnPos N) := by
    by_contra h
    rw [extract_eq_empty_of_not_occupiedBlock h, hEU] at hdec
    cases hdec
  obtain ⟨cell, hcell, hcellα⟩ := (occupiedBlock_iff_exists_physical α.1 _).mp hocc
  have hcb : blockIndex m cell = FlippedL.columnPos N := (mem_cells_iff m _ cell).mp hcell
  have hcb0 : blockIndex m cell 0 = (N : ℤ) + 1 := by
    have := congrFun hcb 0
    rwa [FlippedL.columnPos, vec2_zero] at this
  have hcs : S.seed cell = none := by
    by_contra h
    have := (halo hcore S.seed_producible le_rfl (by omega)
      (seed_image_none hcore le_rfl) h).1
    omega
  obtain ⟨root, H, hroot, hch, hnd, hinv, hvac, n0, hn0, hn0p⟩ :=
    seed_path S htemp hα hcellα hcs
  let ρ : SeedRoute S := ⟨root, H, hroot, hch, hnd, hinv, hvac⟩
  refine ⟨ρ, ?_⟩
  obtain ⟨F, hF, hFv⟩ := ρ.prefix htemp H.length
  have hFv' : F.1 = grow S.seed H := by rw [hFv]; exact congrArg _ (List.take_length)
  have hcellF : F.1 cell = some n0.2 := by
    rw [hFv', ← hn0p]
    exact grow_of_mem hnd hn0
  have hoccF : OccupiedBlock m F.1 (FlippedL.columnPos N) :=
    (occupiedBlock_iff_exists_physical _ _).mpr
      ⟨cell, hcell, by
        show F.1 cell ≠ none
        rw [hcellF]
        simp⟩
  obtain ⟨q, hq, hface⟩ := MapsCleanlyTo.nearRepresented_of_occupiedBlock
    (hcore.clean _ (Or.inl hF)) (FlippedL.columnPos_ne_origin N) hoccF
  rw [SliceEmbedding.sameDimension_embed] at hface
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hq
  have ht' : R.decode (extract m F.1 q) = some t := by simpa using ht
  obtain ⟨n, rfl⟩ := img_lpos hcore (Or.inl hF) ht'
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
  rw [← hFv']
  exact img_occ_le hcore (Or.inl hF) (by rw [ht']; simp) (by omega : k ≤ n)

/-- Every column `k ∈ [1, N + 1]` decoded by the full route has an activation index. -/
theorem exists_activation {ρ : SeedRoute S} {k : ℕ} (hk1 : 1 ≤ k)
    (hfin : R.decode (extract m (grow S.seed ρ.path) (FlippedL.lpos N k)) ≠ none) :
    ∃ t, IsActivation R ρ k t := by
  classical
  have hex : ∃ t, R.decode (extract m (grow S.seed (ρ.path.take t)) (FlippedL.lpos N k)) ≠
      none := ⟨ρ.path.length, by rw [List.take_length]; exact hfin⟩
  have hTspec := Nat.find_spec hex
  have hTmin : ∀ t < Nat.find hex,
      R.decode (extract m (grow S.seed (ρ.path.take t)) (FlippedL.lpos N k)) = none :=
    fun t ht => by simpa using Nat.find_min hex ht
  generalize Nat.find hex = T at hTspec hTmin
  have hT0 : T ≠ 0 := by
    rintro rfl
    exact hTspec (seed_image_none hcore hk1)
  obtain ⟨t, rfl⟩ : ∃ t, T = t + 1 := ⟨T - 1, by omega⟩
  have hnone := hTmin t (by omega)
  refine ⟨t, ?_, hnone, hTspec⟩
  by_contra hc
  apply hTspec
  rw [List.take_of_length_le (by omega)]
  rw [List.take_of_length_le (by omega)] at hnone
  exact hnone

end Record

/-! ## 4. Counting records: THEOREM A -/

/-- `C_m(q) = ∑_{s odd, s ≤ m} m!/(m - s)! q^s`, the number of possible activation records. -/
def recordBound (m q : ℕ) : ℕ :=
  ∑ s ∈ (Finset.range (m + 1)).filter (fun s => s % 2 = 1), m.descFactorial s * q ^ s

section Count

open scoped Classical in
/-- All lists of odd length `s ≤ m` with distinct heights in `[0, m)` and entries from `T`. -/
noncomputable def recordSet {τ : Type*} (m : ℕ) (T : Finset τ) : Finset (List (ℤ × τ)) :=
  ((Finset.range (m + 1)).filter (fun s => s % 2 = 1)).biUnion fun s =>
    (Finset.univ : Finset ((Fin s ↪ Fin m) × (Fin s → T))).image
      fun eg => List.ofFn fun i => (((eg.1 i : ℕ) : ℤ), (eg.2 i).1)

theorem card_recordSet {τ : Type*} (m : ℕ) (T : Finset τ) :
    (recordSet m T).card ≤ recordBound m T.card := by
  classical
  unfold recordSet recordBound
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun s _ => ?_)
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_coe]

theorem mem_recordSet {τ : Type*} {m : ℕ} {T : Finset τ} (L : List (ℤ × τ))
    (hodd : L.length % 2 = 1) (hlen : L.length ≤ m) (hnd : (L.map Prod.fst).Nodup)
    (hy : ∀ e ∈ L, 0 ≤ e.1 ∧ e.1 < m) (hT : ∀ e ∈ L, e.2 ∈ T) : L ∈ recordSet m T := by
  classical
  unfold recordSet
  rw [Finset.mem_biUnion]
  refine ⟨L.length, by rw [Finset.mem_filter, Finset.mem_range]; omega, ?_⟩
  rw [Finset.mem_image]
  have hyi : ∀ i : Fin L.length, 0 ≤ (L[i.1]'i.2).1 ∧ (L[i.1]'i.2).1 < m :=
    fun i => hy _ (List.getElem_mem _)
  let e : Fin L.length ↪ Fin m :=
    ⟨fun i => ⟨((L[i.1]'i.2).1).toNat, by have := hyi i; omega⟩, by
      intro i j hij
      simp only [Fin.mk.injEq] at hij
      have h1 := hyi i
      have h2 := hyi j
      have hval : (L.map Prod.fst)[i.1]'(by simp) = (L.map Prod.fst)[j.1]'(by simp) := by
        simp only [List.getElem_map]
        omega
      exact Fin.ext ((hnd.getElem_inj_iff).mp hval)⟩
  let g : Fin L.length → T := fun i => ⟨(L[i.1]'i.2).2, hT _ (List.getElem_mem _)⟩
  refine ⟨(e, g), Finset.mem_univ _, ?_⟩
  apply List.ext_getElem (by simp)
  intro i h1 h2
  rw [List.getElem_ofFn]
  apply Prod.ext
  · exact Int.toNat_of_nonneg (hy _ (List.getElem_mem h2)).1
  · rfl

end Count

section TheoremA

variable {Label : Type v} [DecidableEq Label] {S : System 2 Label} {N : ℕ} {m : ℕ+}
  {R : Representation 2 2 m (TileType 2 (GluePort Label))
    (TileType 2 (GluePort (FlippedL.Label.{u} N)))}
  (hcore : Simulation.ProductionCore R (SliceEmbedding.sameDimension 2) S
    (FlippedL.system.{u} N))

include hcore

/-- **THEOREM A.**  A production core of `S` against `T_N` at block size `m` forces
`N ≤ C_m(q)`, `q = |S.tileSet|`. -/
theorem theorem_A (htemp : S.TemperatureOne) : N ≤ recordBound m S.tileSet.card := by
  classical
  rcases Nat.eq_zero_or_pos N with hN0 | hN1
  · rw [hN0]
    exact Nat.zero_le _
  obtain ⟨ρ, hfin⟩ := exists_full_route hcore htemp hN1
  have hact : ∀ k, 2 ≤ k → k ≤ N + 1 → ∃ t, IsActivation R ρ k t := fun k hk2 hkN =>
    exists_activation hcore (by omega) (hfin k hkN)
  choose! t ht using hact
  have hcard := Finset.card_le_card_of_injOn (fun k => activationRecord m ρ k (t k))
    (s := Finset.Icc 2 (N + 1)) (t := recordSet (m : ℕ) S.tileSet)
    (by
      intro k hk
      rw [Finset.coe_Icc, Set.mem_Icc] at hk
      obtain ⟨h1, h2, h3, h4, h5⟩ := record_props hcore htemp hk.1 hk.2 (ht k hk.1 hk.2)
      exact mem_recordSet _ h1 h2 h3 h4 h5)
    (by
      intro k hk k' hk' heq
      rw [Finset.coe_Icc, Set.mem_Icc] at hk hk'
      by_contra hne
      exact record_cross hcore htemp ρ ρ hk.1 hk.2 hk'.1 hk'.2 hne (ht k hk.1 hk.2)
        (ht k' hk'.1 hk'.2) heq)
  simp only [Nat.card_Icc] at hcard
  have := card_recordSet (m : ℕ) S.tileSet
  omega

end TheoremA

/-- THEOREM A, contrapositive form: no production core once `C_m(q) < N`. -/
theorem no_productionCore_of_lt_C {Label : Type v} [DecidableEq Label] (S : System 2 Label)
    (htemp : S.TemperatureOne) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N))))
    (hC : recordBound m S.tileSet.card < N) :
    ¬ Simulation.ProductionCore R (SliceEmbedding.sameDimension 2) S
      (FlippedL.system.{u} N) := fun hcore => by
  have := theorem_A hcore htemp
  omega

/-- THEOREM A for the node's `EquivalentProductions`. -/
theorem no_equivalentProductions_of_lt_C {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N))))
    (hC : recordBound m S.tileSet.card < N) :
    ¬ Simulation.EquivalentProductions R (SliceEmbedding.sameDimension 2) S
      (FlippedL.system.{u} N) :=
  fun h => no_productionCore_of_lt_C S htemp N m R hC h.productionCore

set_option linter.unusedVariables false in
/-- `MW17.section6_blocker` with its exact hypotheses plus `C_m(q) < N`: the hypotheses are
inconsistent, so the conclusion holds. -/
theorem section6_blocker_of_lt_C {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N))))
    (hEP : Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (hC : recordBound m S.tileSet.card < N) :
    ∃ α : S.State, S.Producible α ∧ (∀ p ∈ α.1.support, p 1 ≠ hHeight m) ∧
      ∀ P : List (PTile Label), HSuccessful S m P → ConflictsWith P α.1 :=
  absurd hEP (no_equivalentProductions_of_lt_C S htemp N m R hC)

/-- Consistency with M2: at `m = 2` THEOREM A is `N ≤ 2q`. -/
theorem recordBound_two (q : ℕ) : recordBound 2 q = 2 * q := by
  simp [recordBound, Finset.sum_filter, Finset.sum_range_succ, Nat.descFactorial]

theorem recordBound_three (q : ℕ) : recordBound 3 q = 3 * q + 6 * q ^ 3 := by
  simp [recordBound, Finset.sum_filter, Finset.sum_range_succ, Nat.descFactorial]

/-- At `m = 3` THEOREM A alone settles `q ≤ 2`: `C_3(q) = 3q + 6q^3 < 20(q + 1)`. -/
theorem section6_blocker_m_three_q_le_two {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N)
    (R : Tile.Blocks.Representation 2 2 3 (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N))))
    (hEP : Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (hq : S.tileSet.card ≤ 2) :
    ∃ α : S.State, S.Producible α ∧ (∀ p ∈ α.1.support, p 1 ≠ hHeight 3) ∧
      ∀ P : List (PTile Label), HSuccessful S 3 P → ConflictsWith P α.1 := by
  refine section6_blocker_of_lt_C S htemp N hN 3 R hEP ?_
  have h3 : ((3 : ℕ+) : ℕ) = 3 := rfl
  rw [h3, recordBound_three]
  interval_cases h : S.tileSet.card <;> omega

end MW17

#print axioms MW17.splice_spec
#print axioms MW17.record_props
#print axioms MW17.record_cross
#print axioms MW17.theorem_A
#print axioms MW17.section6_blocker_of_lt_C
#print axioms MW17.section6_blocker_m_three_q_le_two
