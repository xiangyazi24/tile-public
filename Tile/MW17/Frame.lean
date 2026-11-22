/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Order
import Tile.Geometry.LatticePath

/-!
# MW17: the replay frame of Section 6 (batch 1b/1c)

Plan §7.10 row `MW17/Frame` (declarations `referenceReplay_history` [GB1],
`referenceReplay_oldConflict` [GB3, 1c], `firstContact_connector` [C2.conn],
`compatible_minimum` [INV], `retainedOriginal_firstConflict` [FL1],
`retainedPrefix_splice` [FL2], `recordedGamma_crossings` [FL3],
`recordedGamma_route_or_bridge` [FL4], `oppositeSigns_earlier` [C1, 1c],
`equalSuffix_conflict` [C3.eq]; contract: *supplied active-stage history; Γ = seed binding
edges, explicit anchors, retained consecutive edges; no Case 3 producer*).  Frozen statements:
PLAN §7.8 rows 49–56, the 1c contracts, the D r08 C2 interface notes and the round-9
qualifications; complete binders P r07 C2.8 (with the SKIP schedule, P r07 B1.6 and the
per-lemma table P r09 B6).  Paper proofs: F r03 §B1.1–B1.6, P r04 B3.1–B3.5 (corrected
frame on the recorded-edge graph Γ), D r04 check-frame / D cf §3, §5, F r05 §D.3,
C2.conn P r02 C11 with the connector correction P r07 A6.

## The replay history (GB1, GB3)

The history is **supplied**: a finite list of stages, each either *skipped*
(`none`, SKIP identity, P r07 B1.6) or *active* with a supplied reference
(`some R`: a parent node and a typed path).  Starting from the seed, an active stage
replays its reference against the current configuration by the compatible-prefix scan of
PATH3 and adds the retained prefix `F^s = compatiblePrefix α^s E^s`:
`α^(s+1) = α^s ∪ asm(F^s)`.  This file never claims that a search returns the references.

## Exported declarations (plan §7.10 row `MW17/Frame`)

* `Tile.MW17.Reference`, `Tile.MW17.Reference.Valid` — supplied references [GB1 binders].
* `Tile.MW17.retainedWord`, `Tile.MW17.extendBy`, `Tile.MW17.stageStep`,
  `Tile.MW17.historyState`, `Tile.MW17.retainedAt`, `Tile.MW17.recordedWordAt` — the replay
  history, its retained prefixes and its recorded (anchored) words [GB1].
* `Tile.MW17.referenceReplay_history` — **GB1**.
* `Tile.MW17.historyState_value_cases` — every tile of `α^s` is a seed tile or a node of an
  earlier retained prefix [GB3 input].
* `Tile.MW17.referenceReplay_oldConflict` — **GB3**.
* `Tile.MW17.compatible_minimum`, `Tile.MW17.compatible_minimum_successfulOrder` — **INV**
  (one-way), generic and with the ORD2 order.
* `Tile.MW17.retainedOriginal_firstConflict` — **FL1** (corrected (i)–(iii); (iv) rejected).
* `Tile.MW17.retainedPrefix_splice` — **FL2**.
* `Tile.MW17.equalSuffix_conflict` — **C3.eq** (literal typed post-ℓ suffix equality).
* `Tile.MW17.WordEdge`, `Tile.MW17.RecordedRel`, `Tile.MW17.recordedGraph`,
  `Tile.MW17.recordedVertices`, `Tile.MW17.recordedAllowed` — the recorded-edge graph `Γ`
  of a list of recorded words: seed binding edges of the actual seed and consecutive edges
  of the (anchored) recorded words only [FL3, FL4, C2.conn].
* `Tile.MW17.recordedGraph_connected`, `Tile.MW17.recordedAllowed_connected` — `Γ` is
  connected at temperature one when every recorded word starts at a seed cell; this is the
  GEO9 hypothesis `G.Connected`, proved from the model [C2.conn, FL4].
* `Tile.MW17.connectorWords`, `Tile.MW17.firstContact_connector` — **C2.conn**: GEO9
  instantiated with the actual seed binding graph of the connector set `σ ∪ F ∪ P[0..p]`.
* Helpers: `Tile.MW17.wordEdge_iff`, `Tile.MW17.bonded_left_mem`, `Tile.MW17.anchored_chain`,
  `Tile.MW17.segment_interior_mem`, `Tile.MW17.segment_toLatticePath_head`,
  `Tile.MW17.segment_toLatticePath_last`, `Tile.MW17.take_prefix_takeWhile`.
* `Tile.MW17.posAt`, `Tile.MW17.posAt_inj`, `Tile.MW17.edge_unique`,
  `Tile.MW17.glueAt_eq_glueIdx`, `Tile.MW17.glueRow_lt_of_ne`, `Tile.MW17.glueRow_le_of_order`,
  `Tile.MW17.eastKey_eq`, `Tile.MW17.horizontalAt_row`, `Tile.MW17.horizontalAt_swap` — edge
  bookkeeping on typed paths [FL3].
* `Tile.MW17.splice_glue_cases`, `Tile.MW17.splice_glue_left`, `Tile.MW17.splice_head`,
  `Tile.MW17.splice_last`, `Tile.MW17.splice_earlier_of_omits`,
  `Tile.MW17.splice_lowest_of_contains` — the crossings of a last-contact splice [FL3 (2)–(4)].
* `Tile.MW17.historyWords`, `Tile.MW17.lowestEdge`, `Tile.MW17.retainedPath`,
  `Tile.MW17.retainedPath_anchored`, `Tile.MW17.wordEdge_cons_prefix` — the history's `Γ`.
* `Tile.MW17.recordedGamma_crossings` — **FL3** ((1) and the comparisons (2)–(4)).
* `Tile.MW17.oppositeSigns_earlier`, `Tile.MW17.oppositeSigns_incompatible` — **C1**.
* `Tile.MW17.dropEdge`, `Tile.MW17.reachable_dropEdge`, `Tile.MW17.positiveRouteStep_symm`,
  `Tile.MW17.exists_cut`, `Tile.MW17.gamma_step`, `Tile.MW17.anchor_left`,
  `Tile.MW17.word_reach`, `Tile.MW17.route_path` — routes in `Γ` as typed paths [FL4].
* `Tile.MW17.recordedGamma_route_or_bridge` — **FL4** (`Γ`-bridgehood only).

No Case 3 producer is stated or assumed: every frame lemma takes the supplied history and its
stated per-stage facts (reference crossing bounds, preserved lowest edge, processing order,
seed/anchor margin, INV's predecessor conflicts) as explicit hypotheses.
-/

namespace Tile
namespace MW17

open Geometry Geometry.Planar ATAM ATAM.Paths ATAM.Paths.TypedWord

variable {Label : Type*} [DecidableEq Label]

/-! ## Supplied references -/

/-- A supplied reference of a stage: a parent node and a typed path (the reference word
`E^s` of the original `P^s`). -/
structure Reference (S : System 2 Label) where
  /-- The occupied seed node anchoring the reference. -/
  parent : Node 2 (GluePort Label)
  /-- The reference path `E^s`. -/
  path : TypedPath 2 S.glue.interactionLaw

/-- A reference is *valid below `h`*: seed-anchored through its parent and nowhere at height
`≥ h` (P r07 C2.8 GB1: "a supplied seed-anchored nowhere-h reference"). -/
def Reference.Valid (S : System 2 Label) (h : ℤ) (R : Reference S) : Prop :=
  SeedAnchored S R.parent R.path ∧ ∀ n ∈ R.path.nodes, n.1 1 < h

/-! ## Retained prefixes and one replay update -/

section Update

variable {law : Model.InteractionLaw (GluePort Label)}

/-- The retained prefix `F = compatiblePrefix α E` of a reference `E` against `α` (PATH3). -/
noncomputable def retainedWord (α : RawAssembly 2 (GluePort Label)) (E : TypedPath 2 law) :
    TypedWord 2 (GluePort Label) :=
  compatiblePrefix α E.nodes

theorem retainedWord_prefix (α : RawAssembly 2 (GluePort Label)) (E : TypedPath 2 law) :
    retainedWord α E <+: E.nodes :=
  compatiblePrefix_prefix _ _

theorem retainedWord_nodup (α : RawAssembly 2 (GluePort Label)) (E : TypedPath 2 law) :
    (positions (retainedWord α E)).Nodup := by
  have h := (retainedWord_prefix α E).sublist.map Prod.fst
  exact E.nodup.sublist h

theorem retainedWord_compatible (α : RawAssembly 2 (GluePort Label)) (E : TypedPath 2 law) :
    Configuration.Compatible α (asm (retainedWord α E)) :=
  (compatible_iff_compatibleWith (retainedWord_nodup α E) α).mpr (compatiblePrefix_agrees _ _)

/-- One active update `α ∪ asm(F)` with `F` the retained prefix of `E` against `α`. -/
noncomputable def extendBy (α : RawAssembly 2 (GluePort Label)) (E : TypedPath 2 law) :
    RawAssembly 2 (GluePort Label) :=
  Configuration.join α (asm (retainedWord α E)) (retainedWord_compatible α E)

theorem le_extendBy (α : RawAssembly 2 (GluePort Label)) (E : TypedPath 2 law) :
    Configuration.IsSubconfiguration α (extendBy α E) :=
  Configuration.join_left _

theorem extendBy_retained (α : RawAssembly 2 (GluePort Label)) (E : TypedPath 2 law) :
    ∀ n ∈ retainedWord α E, extendBy α E n.1 = some n.2 :=
  fun n hn => Configuration.join_right _ _ _ (asm_of_mem (retainedWord_nodup α E) hn)

theorem extendBy_value_cases {α : RawAssembly 2 (GluePort Label)} {E : TypedPath 2 law}
    {p : Position 2} {t : TileType 2 (GluePort Label)} (h : extendBy α E p = some t) :
    α p = some t ∨ (p, t) ∈ retainedWord α E := by
  unfold extendBy Configuration.join at h
  cases hα : α p with
  | some x =>
      rw [hα] at h
      exact Or.inl (by rw [← h])
  | none =>
      rw [hα] at h
      exact Or.inr (mem_of_asm_eq_some h)

end Update

/-! ## The history -/

section History

variable (S : System 2 Label)

/-- One stage: a skipped stage (`none`) leaves the configuration unchanged (SKIP identity);
an active stage adds the retained prefix of its reference. -/
noncomputable def stageStep (α : RawAssembly 2 (GluePort Label)) :
    Option (Reference S) → RawAssembly 2 (GluePort Label)
  | none => α
  | some R => extendBy α R.path

/-- The configuration `α^s` after the first `s` stages, starting from the seed (`α^0 = σ`,
the plan's `α^(−1)`). -/
noncomputable def historyState (refs : List (Option (Reference S))) (s : ℕ) :
    RawAssembly 2 (GluePort Label) :=
  (refs.take s).foldl (stageStep S) S.seed

/-- The retained prefix `F^r` recorded at stage `r` (empty for skipped or absent stages). -/
noncomputable def retainedAt (refs : List (Option (Reference S))) (r : ℕ) :
    TypedWord 2 (GluePort Label) :=
  match refs[r]? with
  | some (some R) => retainedWord (historyState S refs r) R.path
  | _ => []

/-- The recorded word of stage `r`: the anchoring parent followed by the retained prefix
(one explicit seed-anchoring edge per retained prefix); empty for skipped stages. -/
noncomputable def recordedWordAt (refs : List (Option (Reference S))) (r : ℕ) :
    TypedWord 2 (GluePort Label) :=
  match refs[r]? with
  | some (some R) => R.parent :: retainedWord (historyState S refs r) R.path
  | _ => []

variable {S}

theorem historyState_zero (refs : List (Option (Reference S))) :
    historyState S refs 0 = S.seed := by
  simp [historyState]

theorem historyState_succ (refs : List (Option (Reference S))) (s : ℕ) :
    historyState S refs (s + 1) =
      match refs[s]? with
      | some st => stageStep S (historyState S refs s) st
      | none => historyState S refs s := by
  unfold historyState
  rcases Nat.lt_or_ge s refs.length with hs | hs
  · have htake : refs.take (s + 1) = refs.take s ++ [refs[s]] := by
      rw [List.take_succ, List.getElem?_eq_getElem hs]; rfl
    rw [htake, List.foldl_append, List.getElem?_eq_getElem hs]
    rfl
  · rw [List.getElem?_eq_none hs, List.take_of_length_le (by omega),
      List.take_of_length_le hs]

theorem le_historyState_succ (refs : List (Option (Reference S))) (s : ℕ) :
    Configuration.IsSubconfiguration (historyState S refs s) (historyState S refs (s + 1)) := by
  rw [historyState_succ]
  rcases refs[s]? with _ | _ | R
  · exact Configuration.isSubconfiguration_refl _
  · exact Configuration.isSubconfiguration_refl _
  · exact le_extendBy _ _

/-- Monotonicity of the history in the stage index. -/
theorem historyState_mono (refs : List (Option (Reference S))) {s s' : ℕ} (hss : s ≤ s') :
    Configuration.IsSubconfiguration (historyState S refs s) (historyState S refs s') := by
  induction hss with
  | refl => exact Configuration.isSubconfiguration_refl _
  | step _ ih => exact ih.trans (le_historyState_succ refs _)

theorem seed_le_historyState (refs : List (Option (Reference S))) (s : ℕ) :
    Configuration.IsSubconfiguration S.seed (historyState S refs s) := by
  have := historyState_mono refs (Nat.zero_le s)
  rwa [historyState_zero] at this

theorem retainedAt_of_getElem? {refs : List (Option (Reference S))} {r : ℕ} {R : Reference S}
    (hr : refs[r]? = some (some R)) :
    retainedAt S refs r = retainedWord (historyState S refs r) R.path := by
  unfold retainedAt; rw [hr]

theorem recordedWordAt_of_getElem? {refs : List (Option (Reference S))} {r : ℕ}
    {R : Reference S} (hr : refs[r]? = some (some R)) :
    recordedWordAt S refs r = R.parent :: retainedWord (historyState S refs r) R.path := by
  unfold recordedWordAt; rw [hr]

theorem retainedAt_eq_nil {refs : List (Option (Reference S))} {r : ℕ}
    (hr : ∀ R, refs[r]? ≠ some (some R)) : retainedAt S refs r = [] := by
  unfold retainedAt
  split
  · next R h => exact absurd h (hr R)
  · rfl

theorem historyState_succ_of_some {refs : List (Option (Reference S))} {s : ℕ}
    {R : Reference S} (hs : refs[s]? = some (some R)) :
    historyState S refs (s + 1) = extendBy (historyState S refs s) R.path := by
  rw [historyState_succ, hs]; rfl

theorem historyState_succ_of_not_some {refs : List (Option (Reference S))} {s : ℕ}
    (hs : ∀ R, refs[s]? ≠ some (some R)) :
    historyState S refs (s + 1) = historyState S refs s := by
  rw [historyState_succ]
  rcases h : refs[s]? with _ | _ | R
  · rfl
  · rfl
  · exact absurd h (hs R)

/-- The retained prefix of stage `r` is placed in every later configuration. -/
theorem retainedAt_placed (refs : List (Option (Reference S))) {r s : ℕ} (hrs : r < s) :
    ∀ n ∈ retainedAt S refs r, historyState S refs s n.1 = some n.2 := by
  intro n hn
  rcases h : refs[r]? with _ | _ | R
  · rw [retainedAt_eq_nil (by intro R; rw [h]; simp)] at hn; simp at hn
  · rw [retainedAt_eq_nil (by intro R; rw [h]; simp)] at hn; simp at hn
  · rw [retainedAt_of_getElem? h] at hn
    have h1 := extendBy_retained _ _ n hn
    rw [← historyState_succ_of_some h] at h1
    exact historyState_mono refs hrs _ _ h1

/-- Every tile of `α^s` is a seed tile or a node of an earlier retained prefix. -/
theorem historyState_value_cases (refs : List (Option (Reference S))) :
    ∀ (s : ℕ) {p : Position 2} {t : TileType 2 (GluePort Label)},
      historyState S refs s p = some t →
        S.seed p = some t ∨ ∃ r < s, (p, t) ∈ retainedAt S refs r
  | 0, p, t, hv => by rw [historyState_zero] at hv; exact Or.inl hv
  | s + 1, p, t, hv => by
      rcases hsome : refs[s]? with _ | _ | R
      · rw [historyState_succ_of_not_some (by intro R; rw [hsome]; simp)] at hv
        rcases historyState_value_cases refs s hv with h | ⟨r, hr, hm⟩
        · exact Or.inl h
        · exact Or.inr ⟨r, by omega, hm⟩
      · rw [historyState_succ_of_not_some (by intro R; rw [hsome]; simp)] at hv
        rcases historyState_value_cases refs s hv with h | ⟨r, hr, hm⟩
        · exact Or.inl h
        · exact Or.inr ⟨r, by omega, hm⟩
      · rw [historyState_succ_of_some hsome] at hv
        rcases extendBy_value_cases hv with h | h
        · rcases historyState_value_cases refs s h with h | ⟨r, hr, hm⟩
          · exact Or.inl h
          · exact Or.inr ⟨r, by omega, hm⟩
        · exact Or.inr ⟨s, by omega, by rw [retainedAt_of_getElem? hsome]; exact h⟩

end History

/-! ## GB1: the replay history -/

/-- **GB1** (plan §7.10 `referenceReplay_history`; P r07 C2.8 GB1, P r09 B6 SKIP table).
At temperature one, let the seed lie strictly below `h` and let every active stage carry a
valid reference (seed-anchored, strictly below `h`).  Then for every stage `s`:

1. `α^s` is the configuration of a legal state finitely produced from the seed;
2. `α^s` lies strictly below `h`;
3. `α^s ⊆ α^(s')` for `s ≤ s'` (monotone);
4. every retained prefix `F^r`, `r < s`, is placed in `α^s` node for node.

Skipped stages are the identity.  The references are supplied: this statement does not
prove that any search returns them. -/
theorem referenceReplay_history (S : System 2 Label) (htemp : S.TemperatureOne) (h : ℤ)
    (hseed : ∀ p t, S.seed p = some t → p 1 < h) (refs : List (Option (Reference S)))
    (hrefs : ∀ R, some R ∈ refs → R.Valid S h) (s : ℕ) :
    (∃ β : S.State, β.1 = historyState S refs s ∧ S.FiniteProduces S.seedState β) ∧
      (∀ p t, historyState S refs s p = some t → p 1 < h) ∧
      (∀ s', s ≤ s' →
        Configuration.IsSubconfiguration (historyState S refs s) (historyState S refs s')) ∧
      ∀ r < s, ∀ n ∈ retainedAt S refs r, historyState S refs s n.1 = some n.2 := by
  refine ⟨?_, ?_, fun s' hss => historyState_mono refs hss,
    fun r hr => retainedAt_placed refs hr⟩
  · induction s with
    | zero =>
        exact ⟨S.seedState, (historyState_zero refs).symm, S.seed_finitelyProduces_self⟩
    | succ s ih =>
        obtain ⟨β, hβ, hprod⟩ := ih
        rcases hsome : refs[s]? with _ | _ | R
        · exact ⟨β, by rw [historyState_succ_of_not_some (by intro R; rw [hsome]; simp), hβ],
            hprod⟩
        · exact ⟨β, by rw [historyState_succ_of_not_some (by intro R; rw [hsome]; simp), hβ],
            hprod⟩
        · have hR : R.Valid S h := hrefs R (List.mem_of_getElem? hsome)
          have hpar : β.1 R.parent.1 = some R.parent.2 := by
            rw [hβ]
            exact seed_le_historyState refs s _ _ hR.1.parent_occupied
          rcases compatiblePrefix_replay S htemp β R.parent R.path hpar hR.1.parent_step
              hR.1.inventory with ⟨_, _, _, _, β', _, hfin, ⟨hc, hβ'⟩, _, _, _⟩
          refine ⟨β', ?_, S.dynamics.produces_trans hprod hfin⟩
          rw [hβ', historyState_succ_of_some hsome]
          have key : ∀ (x y : RawAssembly 2 (GluePort Label)) (_ : x = y)
              (hc : Configuration.Compatible x (asm (compatiblePrefix x R.path.nodes))),
              Configuration.join x (asm (compatiblePrefix x R.path.nodes)) hc =
                extendBy y R.path := by
            intro x y hxy hc; subst hxy; rfl
          exact key _ _ hβ hc
  · induction s with
    | zero => intro p t hv; rw [historyState_zero] at hv; exact hseed p t hv
    | succ s ih =>
        intro p t hv
        rcases hsome : refs[s]? with _ | _ | R
        · rw [historyState_succ_of_not_some (by intro R; rw [hsome]; simp)] at hv
          exact ih p t hv
        · rw [historyState_succ_of_not_some (by intro R; rw [hsome]; simp)] at hv
          exact ih p t hv
        · rw [historyState_succ_of_some hsome] at hv
          rcases extendBy_value_cases hv with hv | hv
          · exact ih p t hv
          · exact (hrefs R (List.mem_of_getElem? hsome)).2 _
              ((retainedWord_prefix _ _).subset hv)

/-! ## GB3: the earlier obstruction -/

/-- **GB3** (plan §7.10 `referenceReplay_oldConflict`, batch 1c; P r07 C2.8 GB3, D r08 C3).
Let `α^s` be a stage of a supplied history, `E` a new reference avoiding the seed support and
`F = compatiblePrefix α^s E` its **proper** maximal compatible prefix.  Then:

1. no earlier `E`-index conflicts: every `E[i]`, `i < |F|`, agrees with `α^s`;
2. the next node `E[|F|]` (the minimum obstruction index) sits at a nonseed position
   occupied in `α^s` by a different tile type `t`;
3. that old tile is witnessed by an earlier retained prefix: `(pos, t) ∈ F^r` for some
   `r < s`, and `r` may be chosen least, i.e. no earlier retained prefix visits `pos`.

This does not prove BLK1, and it does not assert that two compatible prefixes stop at the
same index or that `E[|F|]` is a first geometric contact (D r07 D3). -/
theorem referenceReplay_oldConflict {S : System 2 Label} (refs : List (Option (Reference S)))
    (s : ℕ) (E : TypedPath 2 S.glue.interactionLaw)
    (hvac : ∀ n ∈ E.nodes, S.seed n.1 = none)
    (hproper : (retainedWord (historyState S refs s) E).length < E.nodes.length) :
    (∀ i (hi : i < (retainedWord (historyState S refs s) E).length),
        AgreesWith (historyState S refs s) (E.nodes[i]'(hi.trans hproper))) ∧
      ∃ t, historyState S refs s (E.nodes[(retainedWord (historyState S refs s) E).length]).1 =
          some t ∧
        t ≠ (E.nodes[(retainedWord (historyState S refs s) E).length]).2 ∧
        S.seed (E.nodes[(retainedWord (historyState S refs s) E).length]).1 = none ∧
        ∃ r < s, ((E.nodes[(retainedWord (historyState S refs s) E).length]).1, t) ∈
            retainedAt S refs r ∧
          ∀ r' < r, (E.nodes[(retainedWord (historyState S refs s) E).length]).1 ∉
            positions (retainedAt S refs r') := by
  classical
  have hpre : retainedWord (historyState S refs s) E <+: E.nodes := retainedWord_prefix _ E
  refine ⟨?_, ?_⟩
  · intro i hi
    have hFi := hpre.getElem hi
    rw [← hFi]
    exact compatiblePrefix_agrees _ E.nodes _ (List.getElem_mem hi)
  obtain ⟨t, ht, hne⟩ : ∃ t, historyState S refs s
      (E.nodes[(retainedWord (historyState S refs s) E).length]).1 = some t ∧
      t ≠ (E.nodes[(retainedWord (historyState S refs s) E).length]).2 :=
    compatiblePrefix_next_conflict _ E.nodes hproper
  have hseedv : S.seed (E.nodes[(retainedWord (historyState S refs s) E).length]).1 = none :=
    hvac _ (List.getElem_mem _)
  refine ⟨t, ht, hne, hseedv, ?_⟩
  generalize (E.nodes[(retainedWord (historyState S refs s) E).length]).1 = pos at ht hseedv ⊢
  have hex : ∃ r, r < s ∧ (pos, t) ∈ retainedAt S refs r := by
    rcases historyState_value_cases refs s ht with h | ⟨r, hr, hm⟩
    · rw [hseedv] at h; cases h
    · exact ⟨r, hr, hm⟩
  let r := Nat.find hex
  obtain ⟨hrs, hrm⟩ := Nat.find_spec hex
  refine ⟨r, hrs, hrm, ?_⟩
  intro r' hr' hmem
  obtain ⟨n, hn, hnp⟩ := mem_positions.mp hmem
  have hplaced := retainedAt_placed refs (hr'.trans hrs) n hn
  rw [hnp, ht] at hplaced
  have htn : t = n.2 := Option.some.inj hplaced
  have : (pos, t) ∈ retainedAt S refs r' := by
    have : n = (pos, t) := Prod.ext hnp htn.symm
    rw [← this]; exact hn
  exact Nat.find_min hex hr' ⟨hr'.trans hrs, this⟩

/-! ## INV: minimum compatibility (one-way) -/

omit [DecidableEq Label] in
/-- **INV** (plan §7.10 `compatible_minimum`; P r07 C2.8 INV, P r04 A1/B3.1, D r08 C2).
Let `≺` be a strict order on a family `H`, total on `H`; let `α ⊆ α′` and `P ∈ H`, and let
every `≺`-predecessor of `P` in `H` conflict with `α`.  Then every predecessor conflicts with
`α′` (PATH5), and if `P` is compatible with `α′`, it is the least compatible member of `H`:
every compatible `Q ∈ H` is `P` or comes after `P`.  One-way only: no converse and no
existence of a compatible member is asserted. -/
theorem compatible_minimum {law : Model.InteractionLaw (GluePort Label)}
    (H : Set (TypedPath 2 law)) (lt : TypedPath 2 law → TypedPath 2 law → Prop)
    (htot : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → lt A B ∨ lt B A)
    {α α' : RawAssembly 2 (GluePort Label)} (hsub : Configuration.IsSubconfiguration α α')
    {P : TypedPath 2 law} (hP : P ∈ H) (hpred : ∀ Q ∈ H, lt Q P → Conflict α Q.nodes) :
    (∀ Q ∈ H, lt Q P → Conflict α' Q.nodes) ∧
      (Configuration.Compatible α' (asm P.nodes) →
        ∀ Q ∈ H, Configuration.Compatible α' (asm Q.nodes) → Q = P ∨ lt P Q) := by
  have hpers : ∀ Q ∈ H, lt Q P → Conflict α' Q.nodes :=
    fun Q hQ hlt => (conflict_mono Q hsub (hpred Q hQ hlt)).1
  refine ⟨hpers, fun _ Q hQ hcQ => ?_⟩
  by_cases hQP : Q = P
  · exact Or.inl hQP
  · rcases htot Q hQ P hP hQP with hlt | hlt
    · exact absurd hcQ ((conflict_iff_not_compatible Q.nodup α').mp (hpers Q hQ hlt))
    · exact Or.inr hlt

/-- **INV with the ORD2 order** (h-successful paths, `SuccessfulOrder` for one rank and one
code injective on them; totality from `successfulOrder_strictTotal`). -/
theorem compatible_minimum_successfulOrder (S : System 2 Label) (h c : ℤ)
    (R : TileRank (GluePort Label)) (hR : ∀ t ∈ S.tileSet, t ∈ R.inventory)
    (code : TypedPath 2 S.glue.interactionLaw → ℕ) (hcode : Set.InjOn code {P | HSucc S h P})
    {α α' : RawAssembly 2 (GluePort Label)} (hsub : Configuration.IsSubconfiguration α α')
    {P : TypedPath 2 S.glue.interactionLaw} (hP : HSucc S h P)
    (hpred : ∀ Q, HSucc S h Q → SuccessfulOrder c R code Q P → Conflict α Q.nodes) :
    (∀ Q, HSucc S h Q → SuccessfulOrder c R code Q P → Conflict α' Q.nodes) ∧
      (Configuration.Compatible α' (asm P.nodes) →
        ∀ Q, HSucc S h Q → Configuration.Compatible α' (asm Q.nodes) →
          Q = P ∨ SuccessfulOrder c R code P Q) :=
  compatible_minimum {P | HSucc S h P} (SuccessfulOrder c R code)
    (fun A hA B hB hAB => (successfulOrder_strictTotal S h c R hR code hcode).2.2 A B hA hB hAB)
    hsub hP hpred

/-! ## FL1: the retained original prefix -/

/-- If every node of `l.take m` satisfies `p`, then `l.take m` is a prefix of
`l.takeWhile p`. -/
theorem take_prefix_takeWhile {β : Type*} (p : β → Bool) :
    ∀ (l : List β) (m : ℕ), (∀ x ∈ l.take m, p x = true) → l.take m <+: l.takeWhile p
  | [], m, _ => by simp
  | _ :: _, 0, _ => by simp
  | a :: l, m + 1, h => by
      have ha : p a = true := h a (by simp)
      rw [List.take_succ_cons, List.takeWhile_cons_of_pos ha]
      exact List.cons_prefix_cons.mpr
        ⟨rfl, take_prefix_takeWhile p l m fun x hx => h x (by simp [hx])⟩

/-- **FL1** (plan §7.10 `retainedOriginal_firstConflict`; corrected (i)–(iii), P r04 A2/B3.1,
D r08 C2; F r03 §B1.2 (iv) is **rejected** and not stated).  Let `E` be a reference agreeing
with the current original `P` through the cutoff `κ` (`E[0..κ] = P[0..κ]`) and conflicting
with `P` (`asm E`, `asm P` incompatible); let `F = compatiblePrefix α E` be PATH3's retained
prefix against the old `α` and `α′ = α ∪ asm F`, and let `P` be compatible with `α′`.  Then

* (i) `F` contains `P[0..κ]` (as a prefix);
* (ii) `F ≠ E`, i.e. `|F| < |E|`;
* (iii) the next node `E[|F|]` meets an old tile of `α` of a different type `t`, and if `P`
  visits that position, `P`'s node there has the old type `t`.

There is no indexwise equality of `P` and `E` after `κ`. -/
theorem retainedOriginal_firstConflict {law : Model.InteractionLaw (GluePort Label)}
    (α : RawAssembly 2 (GluePort Label)) (P E : TypedPath 2 law) (κ : ℕ)
    (hagree : E.nodes.take (κ + 1) = P.nodes.take (κ + 1))
    (hconf : ¬Configuration.Compatible (asm E.nodes) (asm P.nodes))
    (hcompat : Configuration.Compatible (extendBy α E) (asm P.nodes)) :
    P.nodes.take (κ + 1) <+: retainedWord α E ∧ retainedWord α E ≠ E.nodes ∧
      ∃ hlt : (retainedWord α E).length < E.nodes.length,
        ∃ t, α (E.nodes[(retainedWord α E).length]).1 = some t ∧
          t ≠ (E.nodes[(retainedWord α E).length]).2 ∧
          ∀ y ∈ P.nodes, y.1 = (E.nodes[(retainedWord α E).length]).1 → y.2 = t := by
  classical
  have hcompα : Configuration.Compatible α (asm P.nodes) :=
    fun p x y hx hy => hcompat p x y (le_extendBy α E p x hx) hy
  -- (i)
  have hi : P.nodes.take (κ + 1) <+: retainedWord α E := by
    rw [← hagree]
    unfold retainedWord compatiblePrefix
    apply take_prefix_takeWhile
    intro n hn
    have hnP : n ∈ P.nodes := by
      rw [hagree] at hn; exact List.mem_of_mem_take hn
    simp only [decide_eq_true_eq]
    intro t ht
    exact hcompα n.1 t n.2 ht (asm_of_mem P.nodup hnP)
  -- (ii)
  have hne : retainedWord α E ≠ E.nodes := by
    intro heq
    apply hconf
    intro p x y hx hy
    have hxE := mem_of_asm_eq_some hx
    have hxF : (p, x) ∈ retainedWord α E := by rw [heq]; exact hxE
    exact hcompat p x y (extendBy_retained α E _ hxF) hy
  have hlt : (retainedWord α E).length < E.nodes.length := by
    have hpre := retainedWord_prefix α E
    rcases Nat.lt_or_ge (retainedWord α E).length E.nodes.length with h | h
    · exact h
    · exact absurd (hpre.eq_of_length (le_antisymm hpre.length_le h)) hne
  refine ⟨hi, hne, hlt, ?_⟩
  -- (iii)
  obtain ⟨t, ht, htne⟩ : ∃ t, α (E.nodes[(retainedWord α E).length]).1 = some t ∧
      t ≠ (E.nodes[(retainedWord α E).length]).2 :=
    compatiblePrefix_next_conflict α E.nodes hlt
  refine ⟨t, ht, htne, fun y hy hyp => ?_⟩
  rw [← hyp] at ht
  exact (hcompα y.1 t y.2 ht (asm_of_mem P.nodup hy)).symm

/-! ## FL2: the retained-prefix splice -/

/-- **FL2** (plan §7.10 `retainedPrefix_splice`; P r07 C2.8 FL2, P r04 B3.2, D r08 C2).  At
temperature one, let `F` be a seed-anchored retained prefix strictly below `h` whose nodes are
placed in `α`, let `P` be h-successful and compatible with `α`, and let `b` be the last
`P`-index whose position lies in `F`, at `F`-index `a`.  Then `b` is nonfinal, `F[a] = P[b]`,
and PATH7's splice `Q = F[0..a] ++ P[b+1..]` is a typed path, seed-anchored through `F`'s
parent, h-successful, realised by an exact placement run from the seed, with `Q.last =
P.last`, and compatible with `α`.  Whole-word equality and equality after the `ℓ`-edge are
different tests; no ray-visibility conclusion is drawn. -/
theorem retainedPrefix_splice (S : System 2 Label) (htemp : S.TemperatureOne) (h : ℤ)
    {parentF : Node 2 (GluePort Label)} {F P : TypedPath 2 S.glue.interactionLaw}
    (hF : SeedAnchored S parentF F) (hFbelow : ∀ n ∈ F.nodes, n.1 1 < h)
    (α : RawAssembly 2 (GluePort Label)) (hFα : ∀ n ∈ F.nodes, α n.1 = some n.2)
    (hP : HSucc S h P) (hcompat : Configuration.Compatible α (asm P.nodes))
    {a b : ℕ} (ha : a < F.nodes.length) (hb : b < P.nodes.length)
    (hcontact : (F.nodes[a]).1 = (P.nodes[b]).1)
    (hlast : ∀ k (hk : k < P.nodes.length), b < k → (P.nodes[k]).1 ∉ positions F.nodes) :
    b + 1 < P.nodes.length ∧ F.nodes[a] = P.nodes[b] ∧
      ∃ Q : TypedPath 2 S.glue.interactionLaw,
        Q.nodes = F.nodes.take (a + 1) ++ P.nodes.drop (b + 1) ∧
          SeedAnchored S parentF Q ∧ HSucc S h Q ∧ Q.last = P.last ∧
          (∃ β : S.State,
            S.PlacementRun S.seedState (Q.nodes.map (System.placementOfNode S)) β ∧
              ∀ n ∈ Q.nodes, β.1 n.1 = some n.2) ∧
          Configuration.Compatible α (asm Q.nodes) := by
  obtain ⟨⟨parentP, hPanch⟩, hPlast⟩ := hP
  have hαF : Configuration.Compatible α (asm F.nodes) := by
    intro p x y hx hy
    have := hFα _ (mem_of_asm_eq_some hy)
    exact Configuration.value_unique hx this
  have hFP : Configuration.Compatible (asm F.nodes) (asm P.nodes) := by
    intro p x y hx hy
    exact hcompat p x y (hFα _ (mem_of_asm_eq_some hx)) hy
  obtain ⟨hnf, hnode, -, Q, hQ, hanch, hsucc, hQlast, hrun, hcomp⟩ :=
    lastContact_splice S htemp 1 h hF hFbelow hPanch hPlast hFP ha hb hcontact hlast
  exact ⟨hnf, hnode, Q, hQ, hanch, ⟨⟨parentF, hanch⟩, hsucc⟩, hQlast, hrun,
    hcomp α hαF hcompat⟩

/-! ## C3.eq: equal-suffix transfer -/

omit [DecidableEq Label] in
/-- **C3.eq** (plan §7.10 `equalSuffix_conflict`; P r07 C2.8 C3.eq, D r08 C2: *literal typed
post-ℓ suffix equality*).  Let the old original `Pˢ` cross the column `c` of `ℓ`, let `α`
conflict with `Pˢ`, let `α` contain `Pˢ` through both endpoints of its lowest `ℓ`-edge
(`Pˢ[0..p+1]`, `p = glueIdx c Pˢ`), and let the typed post-`ℓ` suffixes of `Pˢ` and of the
current `P` be literally equal.  Then the old conflict lies beyond the included prefix (at an
index `> p + 1`), its node belongs to `P`'s post-`ℓ` suffix, and `α` conflicts with `P`.
Mere positional suffix equality does not suffice; no unequal-suffix claim is included. -/
theorem equalSuffix_conflict {law : Model.InteractionLaw (GluePort Label)} (c : ℤ)
    (α : RawAssembly 2 (GluePort Label)) (Ps P : TypedPath 2 law) (hcs : Crosses c Ps)
    (hconf : Conflict α Ps.nodes)
    (hincl : ∀ k (hk : k < Ps.nodes.length), k ≤ glueIdx c Ps + 1 →
      α (Ps.nodes[k]).1 = some (Ps.nodes[k]).2)
    (hsuf : postSuffix c Ps = postSuffix c P) :
    ∃ k, ∃ hk : k < Ps.nodes.length, glueIdx c Ps + 1 < k ∧
      (∃ t, α (Ps.nodes[k]).1 = some t ∧ t ≠ (Ps.nodes[k]).2) ∧
      Ps.nodes[k] ∈ postSuffix c P ∧ Conflict α P.nodes := by
  obtain ⟨n, hn, t, ht, hne⟩ := hconf
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hn
  have hkgt : glueIdx c Ps + 1 < k := by
    by_contra hle
    have := hincl k hk (by omega)
    rw [this] at ht
    exact hne (Option.some.inj ht).symm
  have hmemS : Ps.nodes[k] ∈ postSuffix c Ps := by
    rw [postSuffix_eq hcs]
    have : Ps.nodes[k] = (Ps.nodes.drop (glueIdx c Ps))[k - glueIdx c Ps]'(by
        rw [List.length_drop]; omega) := by
      rw [List.getElem_drop]; congr 1; omega
    rw [this]
    exact List.getElem_mem _
  have hmemP : Ps.nodes[k] ∈ postSuffix c P := hsuf ▸ hmemS
  have hcP : Crosses c P := by
    by_contra hn
    rw [postSuffix_nil hn] at hmemP
    simp at hmemP
  have hinP : Ps.nodes[k] ∈ P.nodes := by
    rw [postSuffix_eq hcP] at hmemP
    exact List.mem_of_mem_drop hmemP
  exact ⟨k, hk, hkgt, ⟨t, ht, hne⟩, hmemP, ⟨_, hinP, t, ht, hne⟩⟩

/-! ## The recorded-edge graph Γ -/

section Recorded

variable (S : System 2 Label)

/-- `x → y` is a consecutive pair of positions of the recorded word `w`. -/
def WordEdge (w : TypedWord 2 (GluePort Label)) (x y : Position 2) : Prop :=
  (x, y) ∈ (positions w).zip (positions w).tail

/-- The recorded-edge relation: a positive seed binding edge, or a consecutive pair of a
recorded word (P r04 B3.4: never an arbitrary binding edge of the union). -/
def RecordedRel (words : List (TypedWord 2 (GluePort Label))) (x y : Position 2) : Prop :=
  Bonded S.glue.interactionLaw S.seed x y ∨ ∃ w ∈ words, WordEdge w x y

/-- The recorded-edge graph `Γ` of a list of recorded words (undirected). -/
def recordedGraph (words : List (TypedWord 2 (GluePort Label))) : SimpleGraph (Position 2) :=
  SimpleGraph.fromRel (RecordedRel S words)

/-- The vertices of `Γ`: the seed support and the positions of the recorded words. -/
def recordedVertices (words : List (TypedWord 2 (GluePort Label))) : Set (Position 2) :=
  Configuration.support S.seed ∪ {x | ∃ w ∈ words, x ∈ positions w}

variable {S}

theorem wordEdge_iff {w : TypedWord 2 (GluePort Label)} {x y : Position 2} :
    WordEdge w x y ↔ ∃ i, ∃ h : i + 1 < w.length, x = (w[i]'(by omega)).1 ∧ y = (w[i + 1]).1 := by
  unfold WordEdge
  rw [mem_zip_tail_iff]
  constructor
  · rintro ⟨i, hi, he⟩
    simp only [positions, List.length_map] at hi
    refine ⟨i, hi, ?_, ?_⟩ <;> simp [positions] at he <;> simp [he]
  · rintro ⟨i, hi, rfl, rfl⟩
    exact ⟨i, by simpa [positions] using hi, by simp [positions]⟩

theorem bonded_left_mem {law : Model.InteractionLaw (GluePort Label)}
    {σ : RawAssembly 2 (GluePort Label)} {x y : Position 2} (h : Bonded law σ x y) :
    x ∈ Configuration.support σ := by
  rcases h with ⟨f, rfl, -, hpos⟩
  intro hnone
  unfold PositiveBond faceStrength at hpos
  rw [hnone] at hpos
  simp at hpos

theorem wordEdge_mem {w : TypedWord 2 (GluePort Label)} {x y : Position 2}
    (h : WordEdge w x y) : x ∈ positions w ∧ y ∈ positions w := by
  obtain ⟨i, hi, rfl, rfl⟩ := wordEdge_iff.mp h
  exact ⟨mem_positions.mpr ⟨_, List.getElem_mem _, rfl⟩,
    mem_positions.mpr ⟨_, List.getElem_mem _, rfl⟩⟩

theorem wordEdge_adjacent {w : TypedWord 2 (GluePort Label)}
    (hw : w.IsChain (PositiveRouteStep S.glue.interactionLaw)) {x y : Position 2}
    (h : WordEdge w x y) : Adjacent x y := by
  obtain ⟨i, hi, rfl, rfl⟩ := wordEdge_iff.mp h
  obtain ⟨e, he, -⟩ := hw.getElem i hi
  exact Adjacent.symm ⟨e, he.symm⟩

theorem recordedRel_adjacent {words : List (TypedWord 2 (GluePort Label))}
    (hchain : ∀ w ∈ words, w.IsChain (PositiveRouteStep S.glue.interactionLaw))
    {x y : Position 2} (h : RecordedRel S words x y) : Adjacent x y := by
  rcases h with h | ⟨w, hw, he⟩
  · exact h.adjacent
  · exact wordEdge_adjacent (hchain w hw) he

theorem recordedRel_mem {words : List (TypedWord 2 (GluePort Label))} {x y : Position 2}
    (h : RecordedRel S words x y) :
    x ∈ recordedVertices S words ∧ y ∈ recordedVertices S words := by
  rcases h with h | ⟨w, hw, he⟩
  · exact ⟨Or.inl (bonded_left_mem h), Or.inl (bonded_left_mem h.symm)⟩
  · exact ⟨Or.inr ⟨w, hw, (wordEdge_mem he).1⟩, Or.inr ⟨w, hw, (wordEdge_mem he).2⟩⟩

theorem recordedGraph_adj {words : List (TypedWord 2 (GluePort Label))} {x y : Position 2} :
    (recordedGraph S words).Adj x y ↔ x ≠ y ∧ (RecordedRel S words x y ∨ RecordedRel S words y x) :=
  SimpleGraph.fromRel_adj _ _ _

/-- `Γ` as a GEO9 allowed graph (every recorded edge is a grid edge between recorded
vertices). -/
def recordedAllowed (S : System 2 Label) (words : List (TypedWord 2 (GluePort Label)))
    (hchain : ∀ w ∈ words, w.IsChain (PositiveRouteStep S.glue.interactionLaw)) :
    AllowedGraph 2 where
  vertexSet := recordedVertices S words
  graph := recordedGraph S words
  adj_adjacent := by
    intro p q h
    rcases recordedGraph_adj.mp h with ⟨-, h | h⟩
    · exact recordedRel_adjacent hchain h
    · exact (recordedRel_adjacent hchain h).symm
  adj_mem := by
    intro p q h
    rcases recordedGraph_adj.mp h with ⟨-, h | h⟩
    · exact (recordedRel_mem h).1
    · exact (recordedRel_mem h).2

theorem recordedGraph_reachable_of_rel {words : List (TypedWord 2 (GluePort Label))}
    {x y : Position 2} (h : RecordedRel S words x y) : (recordedGraph S words).Reachable x y := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · exact (recordedGraph_adj.mpr ⟨hxy, Or.inl h⟩).reachable

/-- Along a recorded word, every position is reachable in `Γ` from the first one. -/
theorem recordedGraph_reachable_word {words : List (TypedWord 2 (GluePort Label))}
    {w : TypedWord 2 (GluePort Label)} (hw : w ∈ words) :
    ∀ i (hi : i < w.length), (recordedGraph S words).Reachable (w[0]'(by omega)).1 (w[i]).1
  | 0, _ => by rfl
  | i + 1, hi => by
      refine (recordedGraph_reachable_word hw i (by omega)).trans
        (recordedGraph_reachable_of_rel (Or.inr ⟨w, hw, wordEdge_iff.mpr ⟨i, hi, rfl, rfl⟩⟩))

/-- At temperature one the seed support is connected by seed binding edges of `Γ`. -/
theorem recordedGraph_reachable_seed (htemp : S.TemperatureOne)
    (words : List (TypedWord 2 (GluePort Label))) {x y : Position 2}
    (hx : x ∈ Configuration.support S.seed) (hy : y ∈ Configuration.support S.seed) :
    (recordedGraph S words).Reachable x y := by
  have hstable := S.seed_stable
  rw [show S.temperature = 1 from htemp] at hstable
  have key : ∀ z, Relation.ReflTransGen (RestrictedEdge (Bonded S.glue.interactionLaw S.seed)
      (Configuration.support S.seed)) x z → (recordedGraph S words).Reachable x z := by
    intro z hz
    induction hz with
    | refl => rfl
    | tail _ hbc ih => exact ih.trans (recordedGraph_reachable_of_rel (Or.inl hbc.2.2))
  exact key y (bindingConnected_of_stable_one hstable hx hy)

/-- **`Γ` is connected** (P r04 B3.4: "it is connected because each retained path is
seed-anchored and the temperature-one seed's binding graph is connected").  At temperature
one, if every recorded word is nonempty with its first node at a seed position, any two
vertices of `Γ` are joined in `Γ`. -/
theorem recordedGraph_connected (htemp : S.TemperatureOne)
    (words : List (TypedWord 2 (GluePort Label)))
    (hhead : ∀ w ∈ words, ∀ hw : w ≠ [], (w.head hw).1 ∈ Configuration.support S.seed) :
    ∀ x ∈ recordedVertices S words, ∀ y ∈ recordedVertices S words,
      (recordedGraph S words).Reachable x y := by
  have hroot : ∀ x ∈ recordedVertices S words, ∃ z ∈ Configuration.support S.seed,
      (recordedGraph S words).Reachable z x := by
    rintro x (hx | ⟨w, hw, hxw⟩)
    · exact ⟨x, hx, by rfl⟩
    · obtain ⟨n, hn, rfl⟩ := mem_positions.mp hxw
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hn
      have hne : w ≠ [] := List.ne_nil_of_mem hn
      refine ⟨(w[0]'(by omega)).1, ?_, recordedGraph_reachable_word hw i hi⟩
      have := hhead w hw hne
      rwa [List.head_eq_getElem] at this
  intro x hx y hy
  obtain ⟨zx, hzx, hrx⟩ := hroot x hx
  obtain ⟨zy, hzy, hry⟩ := hroot y hy
  exact hrx.symm.trans ((recordedGraph_reachable_seed htemp words hzx hzy).trans hry)

theorem recordedAllowed_connected (htemp : S.TemperatureOne)
    (words : List (TypedWord 2 (GluePort Label)))
    (hchain : ∀ w ∈ words, w.IsChain (PositiveRouteStep S.glue.interactionLaw))
    (hhead : ∀ w ∈ words, ∀ hw : w ≠ [], (w.head hw).1 ∈ Configuration.support S.seed) :
    (recordedAllowed S words hchain).Connected :=
  recordedGraph_connected htemp words hhead

end Recorded

/-! ## C2.conn: the first-contact connector -/

/-- The recorded words of the connector set `σ ∪ F ∪ P[0..p]`: the anchored retained word
`parentF :: F` and the anchored original prefix `parentP :: P[0..p]`. -/
def connectorWords {law : Model.InteractionLaw (GluePort Label)}
    (parentF parentP : Node 2 (GluePort Label)) (F P : TypedPath 2 law) (p : ℕ) :
    List (TypedWord 2 (GluePort Label)) :=
  [parentF :: F.nodes, parentP :: P.nodes.take (p + 1)]

theorem anchored_chain {S : System 2 Label} {α : S.State} {parent : Node 2 (GluePort Label)}
    {P : TypedPath 2 S.glue.interactionLaw} (h : Anchored S α parent P) :
    (parent :: P.nodes).IsChain (PositiveRouteStep S.glue.interactionLaw) := by
  rw [List.isChain_cons]
  refine ⟨?_, P.chain⟩
  intro y hy
  rw [List.head?_eq_head P.ne_nil, Option.mem_some_iff] at hy
  subst y
  exact h.parent_step

/-- The interior of the position arc `E[p..a]` consists of the positions `E[k]`,
`p < k < a`. -/
theorem segment_interior_mem {law : Model.InteractionLaw (GluePort Label)}
    (E : TypedPath 2 law) {p a : ℕ} (hpa : p ≤ a) (ha : a < E.nodes.length) {x : Position 2}
    (hx : x ∈ (E.segment p a hpa ha).toLatticePath.interior) :
    ∃ k, ∃ hk : k < E.nodes.length, p < k ∧ k < a ∧ x = (E.nodes[k]).1 := by
  unfold LatticePath.interior at hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have hlen : (E.segment p a hpa ha).toLatticePath.vertices.length = a + 1 - p := by
    rw [TypedPath.toLatticePath_vertices, List.length_map, TypedPath.segment_length]
  simp only [List.length_dropLast, List.length_tail, hlen] at hj
  refine ⟨p + (j + 1), by omega, by omega, by omega, ?_⟩
  rw [List.getElem_dropLast, List.getElem_tail]
  simp only [TypedPath.toLatticePath_vertices, List.getElem_map, TypedPath.segment_nodes,
    List.getElem_take, List.getElem_drop]

theorem segment_toLatticePath_head {law : Model.InteractionLaw (GluePort Label)}
    (E : TypedPath 2 law) {p a : ℕ} (hpa : p ≤ a) (ha : a < E.nodes.length) :
    (E.segment p a hpa ha).toLatticePath.head = (E.nodes[p]'(by omega)).1 := by
  unfold LatticePath.head
  rw [List.head_eq_getElem]
  simp only [TypedPath.toLatticePath_vertices, List.getElem_map, TypedPath.segment_nodes,
    List.getElem_take, List.getElem_drop, Nat.add_zero]

theorem segment_toLatticePath_last {law : Model.InteractionLaw (GluePort Label)}
    (E : TypedPath 2 law) {p a : ℕ} (hpa : p ≤ a) (ha : a < E.nodes.length) :
    (E.segment p a hpa ha).toLatticePath.last = (E.nodes[a]).1 := by
  unfold LatticePath.last
  rw [List.getLast_eq_getElem]
  have hlen : (E.segment p a hpa ha).toLatticePath.vertices.length = a + 1 - p := by
    rw [TypedPath.toLatticePath_vertices, List.length_map, TypedPath.segment_length]
  simp only [hlen]
  simp only [TypedPath.toLatticePath_vertices, List.getElem_map, TypedPath.segment_nodes,
    List.getElem_take, List.getElem_drop]
  congr 2
  omega

/-- **C2.conn** (plan §7.10 `firstContact_connector`; P r07 C2.8 "C2.conn and GEO9", P r02
C11, P r07 A6, D r08 C2/C4, round-9 qualification).  At temperature one let `F` (a retained
prefix) and the current original `P` be seed-anchored through `parentF`, `parentP`; let `p`
index `P`; let `E` be a seed-avoiding typed path agreeing with `P` through `p`
(`E[0..p] = P[0..p]`), and let `a > p` be the **first** index after `p` at which `E` meets
`F`.  Let `Γ_C` be the recorded graph of the connector set `σ ∪ F ∪ P[0..p]` (seed binding
edges of the actual seed, the anchor edges and the consecutive edges of `F` and of
`P[0..p]`).  Then

1. `Γ_C` is connected — **proved from the model** (temperature-one seed binding
   connectivity and the two anchored words), not supplied by the caller;
2. `E[p+1..a−1]` misses every vertex of `Γ_C`;
3. GEO9 gives a simple connector `C` from `E_a` to `P_p` along edges of `Γ_C`, avoiding the
   open arc `E[p+1..a−1]`;
4. if `a ≥ p + 2`, `C` followed by the interior of the arc `E[p..a]` is a nondegenerate
   simple cycle (no common edge, by GEO9's sufficient condition).  For `a = p + 1` no cycle is
   claimed: a connector may retrace the one-edge arc (P r07 A6). -/
theorem firstContact_connector (S : System 2 Label) (htemp : S.TemperatureOne)
    {parentF parentP : Node 2 (GluePort Label)} {F P E : TypedPath 2 S.glue.interactionLaw}
    (hF : SeedAnchored S parentF F) (hP : SeedAnchored S parentP P)
    (p : ℕ) (hp : p < P.nodes.length)
    (hEseed : ∀ n ∈ E.nodes, S.seed n.1 = none)
    (hEP : E.nodes.take (p + 1) = P.nodes.take (p + 1))
    (a : ℕ) (hpa : p < a) (ha : a < E.nodes.length)
    (hcontact : (E.nodes[a]).1 ∈ positions F.nodes)
    (hfirst : ∀ k (hk : k < E.nodes.length), p < k → k < a →
      (E.nodes[k]).1 ∉ positions F.nodes) :
    (∀ x ∈ recordedVertices S (connectorWords parentF parentP F P p),
      ∀ y ∈ recordedVertices S (connectorWords parentF parentP F P p),
        (recordedGraph S (connectorWords parentF parentP F P p)).Reachable x y) ∧
      (∀ k (hk : k < E.nodes.length), p < k → k < a →
        (E.nodes[k]).1 ∉ recordedVertices S (connectorWords parentF parentP F P p)) ∧
      ∃ C : LatticePath 2, C.head = (E.nodes[a]).1 ∧ C.last = (P.nodes[p]).1 ∧
        (∀ s ∈ C.bonds, (recordedGraph S (connectorWords parentF parentP F P p)).Adj s.1 s.2) ∧
        (∀ x ∈ C.vertices, x ∈ recordedVertices S (connectorWords parentF parentP F P p)) ∧
        (∀ x ∈ C.vertices, x ∉ (E.segment p a hpa.le ha).toLatticePath.interior) ∧
        (p + 2 ≤ a →
          IsSimpleCycle (C.vertices ++ (E.segment p a hpa.le ha).toLatticePath.interior)) := by
  set W := connectorWords parentF parentP F P p with hW
  have hpE : p < E.nodes.length := by omega
  have hEPp : E.nodes[p] = P.nodes[p] := by
    have h1 : (E.nodes.take (p + 1))[p]'(by simp; omega) = E.nodes[p] := by simp
    have h2 : (P.nodes.take (p + 1))[p]'(by simp; omega) = P.nodes[p] := by simp
    rw [← h1, ← h2]
    congr 1
  have hchain : ∀ w ∈ W, w.IsChain (PositiveRouteStep S.glue.interactionLaw) := by
    intro w hw
    simp only [hW, connectorWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact anchored_chain hF
    · have := (anchored_chain hP).take (p + 2)
      simpa using this
  have hhead : ∀ w ∈ W, ∀ hw : w ≠ [], (w.head hw).1 ∈ Configuration.support S.seed := by
    intro w hw _
    simp only [hW, connectorWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · simp only [List.head_cons, Configuration.mem_support]
      have := hF.parent_occupied
      change S.seed parentF.1 = some parentF.2 at this
      rw [this]; simp
    · simp only [List.head_cons, Configuration.mem_support]
      have := hP.parent_occupied
      change S.seed parentP.1 = some parentP.2 at this
      rw [this]; simp
  have hconn := recordedGraph_connected htemp W hhead
  -- (2) the open arc misses the connector set
  have havoid : ∀ k (hk : k < E.nodes.length), p < k → k < a →
      (E.nodes[k]).1 ∉ recordedVertices S W := by
    intro k hk hpk hka hmem
    have hseedk := hEseed _ (List.getElem_mem hk)
    rcases hmem with hs | ⟨w, hw, hxw⟩
    · exact hs hseedk
    simp only [hW, connectorWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · rw [positions_cons, List.mem_cons] at hxw
      rcases hxw with hx | hx
      · have := hF.parent_occupied
        change S.seed parentF.1 = some parentF.2 at this
        rw [← hx, hseedk] at this; cases this
      · exact hfirst k hk hpk hka hx
    · rw [positions_cons, List.mem_cons] at hxw
      rcases hxw with hx | hx
      · have := hP.parent_occupied
        change S.seed parentP.1 = some parentP.2 at this
        rw [← hx, hseedk] at this; cases this
      · rw [← hEP] at hx
        obtain ⟨n, hn, hnx⟩ := mem_positions.mp hx
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hn
        simp only [List.length_take] at hj
        have hjk : (E.nodes[j]'(by omega)).1 = (E.nodes[k]).1 := by
          rw [← hnx]; simp
        have := (List.Nodup.getElem_inj_iff E.nodup).mp
          (by simpa using hjk : (E.nodes.map Prod.fst)[j]'(by simp; omega) =
            (E.nodes.map Prod.fst)[k]'(by simp; omega))
        omega
  refine ⟨hconn, havoid, ?_⟩
  -- (3) GEO9 on the actual recorded graph
  set A := (E.segment p a hpa.le ha).toLatticePath with hA
  have hAint : ∀ x ∈ A.interior, x ∉ (recordedAllowed S W hchain).vertexSet := by
    intro x hx
    obtain ⟨k, hk, hpk, hka, rfl⟩ := segment_interior_mem E hpa.le ha hx
    exact havoid k hk hpk hka
  have hu : (E.nodes[a]).1 ∈ (recordedAllowed S W hchain).vertexSet :=
    Or.inr ⟨parentF :: F.nodes, by simp [hW, connectorWords],
      by rw [positions_cons]; exact List.mem_cons_of_mem _ hcontact⟩
  have hv : (P.nodes[p]).1 ∈ (recordedAllowed S W hchain).vertexSet := by
    refine Or.inr ⟨parentP :: P.nodes.take (p + 1), by simp [hW, connectorWords], ?_⟩
    rw [positions_cons]
    refine List.mem_cons_of_mem _ (mem_positions.mpr ⟨P.nodes[p], ?_, rfl⟩)
    exact List.mem_iff_getElem.mpr ⟨p, by simp; omega, by simp⟩
  obtain ⟨C, hCh, hCl, hCb, hCv, hCa⟩ :=
    simpleConnector_avoidsOpenArc (recordedAllowed S W hchain)
      (recordedAllowed_connected htemp W hchain hhead) hu hv A hAint
  refine ⟨C, hCh, hCl, hCb, hCv, hCa, ?_⟩
  -- (4) the cycle for `a ≥ p + 2`
  intro h2
  have hAh : A.head = (P.nodes[p]).1 := by
    rw [hA, segment_toLatticePath_head, hEPp]
  have hAl : A.last = (E.nodes[a]).1 := by rw [hA, segment_toLatticePath_last]
  have hne : C.head ≠ C.last := by
    rw [hCh, hCl, ← hEPp]
    intro heq
    have := (List.Nodup.getElem_inj_iff E.nodup).mp
      (by simpa using heq : (E.nodes.map Prod.fst)[a]'(by simp; omega) =
        (E.nodes.map Prod.fst)[p]'(by simp; omega))
    omega
  have h3 : 3 ≤ A.vertices.length := by
    simp [hA, TypedPath.segment_length]; omega
  exact connector_arc_isSimpleCycle C A (hCl.trans hAh.symm) (hAl.trans hCh.symm) hne
    (fun x hx => hCa x (C.interior_subset x hx))
    (noCommonEdge_of_avoids_interior C A h3 hCa)

/-! ## Edge bookkeeping on typed paths -/

/-- A horizontal bond in column `c` is horizontal at its own row. -/
theorem horizontalAt_row {s : Segment} {c r : ℤ} (h : HorizontalAt s c r) :
    HorizontalAt s c (s.1 1) := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨rfl, h2.trans h1.symm, h3⟩

/-- Reversing a horizontal bond keeps it horizontal in the same column and row. -/
theorem horizontalAt_swap {s : Segment} {c r : ℤ} (h : HorizontalAt s c r) :
    HorizontalAt s.swap c r := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases h3 with ⟨a1, a2⟩ | ⟨a1, a2⟩
  · exact ⟨h2, h1, Or.inr ⟨a2, a1⟩⟩
  · exact ⟨h2, h1, Or.inl ⟨a2, a1⟩⟩

section Edges

variable {law : Model.InteractionLaw (GluePort Label)}

/-- The position at index `k` (the head past the end). -/
abbrev posAt (X : TypedPath 2 law) (k : ℕ) : Position 2 := (nodeAt X k).1

omit [DecidableEq Label] in
theorem posAt_eq (X : TypedPath 2 law) {k : ℕ} (hk : k < X.nodes.length) :
    posAt X k = (X.nodes[k]).1 := by
  unfold posAt; rw [nodeAt_eq X hk]

omit [DecidableEq Label] in
/-- Positions of a typed path are pairwise distinct. -/
theorem posAt_inj (X : TypedPath 2 law) {i j : ℕ} (hi : i < X.nodes.length)
    (hj : j < X.nodes.length) (h : posAt X i = posAt X j) : i = j := by
  rw [posAt_eq X hi, posAt_eq X hj] at h
  exact (List.Nodup.getElem_inj_iff X.nodup).mp
    (by simpa using h : (X.nodes.map Prod.fst)[i]'(by rw [List.length_map]; exact hi) =
      (X.nodes.map Prod.fst)[j]'(by rw [List.length_map]; exact hj))

omit [DecidableEq Label] in
/-- An unordered edge occurs at most once along a typed path, in one direction. -/
theorem edge_unique (X : TypedPath 2 law) {i j : ℕ} (hi : i + 1 < X.nodes.length)
    (hj : j + 1 < X.nodes.length)
    (h : (posAt X i, posAt X (i + 1)) = (posAt X j, posAt X (j + 1)) ∨
      (posAt X i, posAt X (i + 1)) = (posAt X j, posAt X (j + 1)).swap) : i = j := by
  rcases h with h | h
  · exact posAt_inj X (by omega) (by omega) (Prod.mk.inj h).1
  · simp only [Prod.swap_prod_mk, Prod.mk.injEq] at h
    have e1 := posAt_inj X (by omega) (by omega) h.1
    have e2 := posAt_inj X (by omega) (by omega) h.2
    omega

omit [DecidableEq Label] in
/-- A crossing of `ℓ` at the height of the lowest `ℓ`-edge is the lowest `ℓ`-edge. -/
theorem glueAt_eq_glueIdx {c : ℤ} {X : TypedPath 2 law} (hX : Crosses c X) {j : ℕ}
    (hj : GlueAt c X j) (hrow : (posAt X j) 1 = glueRow c X) : j = glueIdx c X := by
  obtain ⟨hg, -⟩ := glueIdx_spec hX
  apply edge_unique X hj.1 hg.1
  have h1 := hj.2
  have h2 := hg.2
  change HorizontalAt (posAt X j, posAt X (j + 1)) c ((posAt X j) 1) at h1
  change HorizontalAt (posAt X (glueIdx c X), posAt X (glueIdx c X + 1)) c (glueRow c X) at h2
  rw [hrow] at h1
  exact horizontalAt_same_edge h1 h2

omit [DecidableEq Label] in
/-- Every other crossing of `ℓ` is strictly higher than the lowest `ℓ`-edge. -/
theorem glueRow_lt_of_ne {c : ℤ} {X : TypedPath 2 law} (hX : Crosses c X) {j : ℕ}
    (hj : GlueAt c X j) (hne : j ≠ glueIdx c X) : glueRow c X < (posAt X j) 1 := by
  have hle := (glueIdx_spec hX).2 j hj
  rcases lt_or_eq_of_le hle with h | h
  · exact h
  · exact absurd (glueAt_eq_glueIdx hX hj h.symm) hne

omit [DecidableEq Label] in
/-- An earlier path in the ORD2 order has its lowest `ℓ`-edge no lower. -/
theorem glueRow_le_of_order {c : ℤ} {R : TileRank (GluePort Label)}
    {code : TypedPath 2 law → ℕ} {A B : TypedPath 2 law} (hA : Crosses c A) (hB : Crosses c B)
    (h : SuccessfulOrder c R code A B ∨ A = B) : glueRow c B ≤ glueRow c A := by
  rcases h with (h | ⟨⟨-, h, -⟩, -⟩) | rfl
  · unfold KeyLT at h
    rw [crossKey_eq_zero hA, crossKey_eq_zero hB] at h
    omega
  · omega
  · exact le_refl _

omit [DecidableEq Label] in
/-- A prefix has the same nodes at its indices. -/
theorem nodeAt_of_prefix {F E : TypedPath 2 law} (hpre : F.nodes <+: E.nodes) {k : ℕ}
    (hk : k < F.nodes.length) : nodeAt F k = nodeAt E k := by
  rw [nodeAt_eq F hk, nodeAt_eq E (lt_of_lt_of_le hk hpre.length_le)]
  exact hpre.getElem hk

omit [DecidableEq Label] in
theorem glueAt_of_prefix {c : ℤ} {F E : TypedPath 2 law} (hpre : F.nodes <+: E.nodes) {k : ℕ}
    (hk : GlueAt c F k) : GlueAt c E k := by
  refine ⟨lt_of_lt_of_le hk.1 hpre.length_le, ?_⟩
  rw [← nodeAt_of_prefix hpre (by have := hk.1; omega), ← nodeAt_of_prefix hpre hk.1]
  exact hk.2

omit [DecidableEq Label] in
/-- The east key computed from the oriented lowest edge. -/
theorem eastKey_eq {c : ℤ} (X : TypedPath 2 law) :
    eastKey c X = if (posAt X (glueIdx c X + 1)) 0 = (posAt X (glueIdx c X)) 0 + 1 then 0 else 1 :=
  rfl

end Edges

/-! ## The last-contact splice, edge by edge -/

section SpliceEdges

variable {law : Model.InteractionLaw (GluePort Label)} {F P Q : TypedPath 2 law} {a b : ℕ}

omit [DecidableEq Label] in
theorem splice_length (hQ : Q.nodes = F.nodes.take (a + 1) ++ P.nodes.drop (b + 1))
    (ha : a < F.nodes.length) :
    Q.nodes.length = a + 1 + (P.nodes.length - (b + 1)) := by
  rw [hQ, List.length_append, List.length_take, List.length_drop]; omega

omit [DecidableEq Label] in
theorem splice_nodeAt_left (hQ : Q.nodes = F.nodes.take (a + 1) ++ P.nodes.drop (b + 1))
    (ha : a < F.nodes.length) {k : ℕ} (hk : k ≤ a) : nodeAt Q k = nodeAt F k := by
  have hkQ : k < Q.nodes.length := by rw [splice_length hQ ha]; omega
  rw [nodeAt_eq Q hkQ, nodeAt_eq F (by omega)]
  have h1 : Q.nodes[k]? = F.nodes[k]? := by
    rw [hQ, List.getElem?_append_left (by rw [List.length_take]; omega), List.getElem?_take,
      if_pos (by omega)]
  rw [List.getElem?_eq_getElem hkQ, List.getElem?_eq_getElem (by omega)] at h1
  exact Option.some.inj h1

omit [DecidableEq Label] in
theorem splice_nodeAt_right (hQ : Q.nodes = F.nodes.take (a + 1) ++ P.nodes.drop (b + 1))
    (ha : a < F.nodes.length) (hb : b < P.nodes.length) (hnode : F.nodes[a] = P.nodes[b])
    {k : ℕ} (hak : a ≤ k) (hk : k < Q.nodes.length) : nodeAt Q k = nodeAt P (b + (k - a)) := by
  rcases Nat.eq_or_lt_of_le hak with rfl | hlt
  · rw [splice_nodeAt_left hQ ha le_rfl, nodeAt_eq F ha, Nat.sub_self, Nat.add_zero,
      nodeAt_eq P hb, hnode]
  have hlen := splice_length hQ ha
  rw [nodeAt_eq Q hk, nodeAt_eq P (by omega)]
  have h1 : Q.nodes[k]? = P.nodes[b + (k - a)]? := by
    rw [hQ, List.getElem?_append_right (by rw [List.length_take]; omega), List.getElem?_drop,
      List.length_take, Nat.min_eq_left (by omega)]
    congr 1; omega
  rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (by omega)] at h1
  exact Option.some.inj h1

omit [DecidableEq Label] in
/-- Every `ℓ`-crossing of the splice is an `ℓ`-crossing of `F[0..a]` or of `P` at an index
`≥ b`, at the same positions. -/
theorem splice_glue_cases {c : ℤ}
    (hQ : Q.nodes = F.nodes.take (a + 1) ++ P.nodes.drop (b + 1))
    (ha : a < F.nodes.length) (hb : b < P.nodes.length) (hnode : F.nodes[a] = P.nodes[b])
    {k : ℕ} (hg : GlueAt c Q k) :
    (k < a ∧ GlueAt c F k ∧ posAt Q k = posAt F k ∧ posAt Q (k + 1) = posAt F (k + 1)) ∨
      (a ≤ k ∧ GlueAt c P (b + (k - a)) ∧ posAt Q k = posAt P (b + (k - a)) ∧
        posAt Q (k + 1) = posAt P (b + (k - a) + 1)) := by
  have hlen := splice_length hQ ha
  have hk1 := hg.1
  rcases Nat.lt_or_ge k a with hka | hka
  · have e0 := splice_nodeAt_left hQ ha (le_of_lt hka)
    have e1 := splice_nodeAt_left hQ ha (show k + 1 ≤ a by omega)
    refine Or.inl ⟨hka, ⟨by omega, ?_⟩, by unfold posAt; rw [e0], by unfold posAt; rw [e1]⟩
    have := hg.2
    rw [e0, e1] at this
    exact this
  · have e0 := splice_nodeAt_right hQ ha hb hnode hka (by omega)
    have e1 := splice_nodeAt_right hQ ha hb hnode (show a ≤ k + 1 by omega) hk1
    have e1' : b + (k + 1 - a) = b + (k - a) + 1 := by omega
    rw [e1'] at e1
    refine Or.inr ⟨hka, ⟨by omega, ?_⟩, by unfold posAt; rw [e0], by unfold posAt; rw [e1]⟩
    have := hg.2
    rw [e0, e1] at this
    exact this

omit [DecidableEq Label] in
theorem splice_glue_left {c : ℤ}
    (hQ : Q.nodes = F.nodes.take (a + 1) ++ P.nodes.drop (b + 1))
    (ha : a < F.nodes.length) {k : ℕ} (hka : k < a) (hg : GlueAt c F k) :
    GlueAt c Q k ∧ posAt Q k = posAt F k ∧ posAt Q (k + 1) = posAt F (k + 1) := by
  have hlen := splice_length hQ ha
  have e0 := splice_nodeAt_left hQ ha (le_of_lt hka)
  have e1 := splice_nodeAt_left hQ ha (show k + 1 ≤ a by omega)
  refine ⟨⟨by omega, ?_⟩, by unfold posAt; rw [e0], by unfold posAt; rw [e1]⟩
  rw [e0, e1]
  exact hg.2

omit [DecidableEq Label] in
theorem splice_head (hQ : Q.nodes = F.nodes.take (a + 1) ++ P.nodes.drop (b + 1))
    (ha : a < F.nodes.length) : Q.head = F.head := by
  rw [TypedPath.head_eq_getElem, TypedPath.head_eq_getElem, ← nodeAt_eq Q, ← nodeAt_eq F]
  exact splice_nodeAt_left hQ ha (Nat.zero_le a)

omit [DecidableEq Label] in
theorem splice_last (hQ : Q.nodes = F.nodes.take (a + 1) ++ P.nodes.drop (b + 1))
    (ha : a < F.nodes.length) (hb : b < P.nodes.length) (hnode : F.nodes[a] = P.nodes[b]) :
    Q.last = P.last := by
  have hlen := splice_length hQ ha
  have hP : P.last = P.nodes[P.nodes.length - 1]'(by omega) := by
    unfold TypedPath.last; rw [List.getLast_eq_getElem]
  have hQl : Q.last = Q.nodes[Q.nodes.length - 1]'(by omega) := by
    unfold TypedPath.last; rw [List.getLast_eq_getElem]
  rw [hQl, hP, ← nodeAt_eq Q, ← nodeAt_eq P,
    splice_nodeAt_right hQ ha hb hnode (by omega) (by omega)]
  congr 1; omega

end SpliceEdges

/-! ## FL3 (2)–(4): the splice comparisons -/

section Comparisons

variable {law : Model.InteractionLaw (GluePort Label)}

omit [DecidableEq Label] in
/-- **FL3 (2), core.**  Let `Q = F[0..a] ++ P[b+1..]` be a last-contact splice with contact
index `b ≥ p + 1` (`p` the lowest `ℓ`-edge of the crossing path `P`).  If every crossing of
`F` is at height `≥ ν = glueRow c P`, no edge of `F[0..a]` is the geometric edge `g*` of
`P`, `F` starts left of `ℓ` and `P` ends right of `ℓ`, then `Q` crosses `ℓ`, its lowest
crossing is strictly higher than `ν`, and `Q` is earlier than `P`. -/
theorem splice_earlier_of_omits {c : ℤ} {R : TileRank (GluePort Label)}
    {code : TypedPath 2 law → ℕ} {F P Q : TypedPath 2 law} {a b : ℕ}
    (hQ : Q.nodes = F.nodes.take (a + 1) ++ P.nodes.drop (b + 1))
    (ha : a < F.nodes.length) (hb : b < P.nodes.length) (hnode : F.nodes[a] = P.nodes[b])
    (hPc : Crosses c P) (hb1 : glueIdx c P + 1 ≤ b)
    (hFlow : ∀ k, GlueAt c F k → glueRow c P ≤ (posAt F k) 1)
    (homit : ∀ k, k < a →
      ¬((posAt F k, posAt F (k + 1)) = (posAt P (glueIdx c P), posAt P (glueIdx c P + 1)) ∨
        (posAt F k, posAt F (k + 1)) = (posAt P (glueIdx c P), posAt P (glueIdx c P + 1)).swap))
    (hhead : F.head.1 0 ≤ c) (hlastP : c < P.last.1 0) :
    Crosses c Q ∧ glueRow c P < glueRow c Q ∧ SuccessfulOrder c R code Q P := by
  have hQc : Crosses c Q := by
    apply crosses_of_bonds
    apply Paths.TypedPath.crosses_column
    · rw [splice_head hQ ha]; exact hhead
    · rw [splice_last hQ ha hb hnode]; exact hlastP
  -- every crossing of `Q` is strictly above `ν`
  have hall : ∀ k, GlueAt c Q k → glueRow c P < (posAt Q k) 1 := by
    intro k hk
    rcases splice_glue_cases hQ ha hb hnode hk with ⟨hka, hF, e0, e1⟩ | ⟨-, hP, e0, -⟩
    · rw [e0]
      rcases lt_or_eq_of_le (hFlow k hF) with h | h
      · exact h
      · exfalso
        apply homit k hka
        obtain ⟨hg, -⟩ := glueIdx_spec hPc
        have h1 := hF.2
        have h2 := hg.2
        change HorizontalAt (posAt F k, posAt F (k + 1)) c ((posAt F k) 1) at h1
        change HorizontalAt (posAt P (glueIdx c P), posAt P (glueIdx c P + 1)) c
          (glueRow c P) at h2
        rw [← h] at h1
        exact horizontalAt_same_edge h1 h2
    · rw [e0]
      exact glueRow_lt_of_ne hPc hP (by omega)
  have hrow : glueRow c P < glueRow c Q := hall _ (glueIdx_spec hQc).1
  exact ⟨hQc, hrow, successfulOrder_of_rowLt hQc hPc hrow⟩

omit [DecidableEq Label] in
/-- **FL3 (3)/(4), core.**  If `F[0..a]` contains the geometric edge `g*` of `P` (at an index
`k < a`) and every crossing of `F` is at height `≥ ν`, then `Q` crosses `ℓ`, its lowest
`ℓ`-edge is that copy of `g*` (index `k`), and it has height `ν`. -/
theorem splice_lowest_of_contains {c : ℤ} {F P Q : TypedPath 2 law} {a b : ℕ}
    (hQ : Q.nodes = F.nodes.take (a + 1) ++ P.nodes.drop (b + 1))
    (ha : a < F.nodes.length) (hb : b < P.nodes.length) (hnode : F.nodes[a] = P.nodes[b])
    (hPc : Crosses c P) (hFlow : ∀ k, GlueAt c F k → glueRow c P ≤ (posAt F k) 1)
    {k : ℕ} (hka : k < a)
    (hcont : (posAt F k, posAt F (k + 1)) = (posAt P (glueIdx c P), posAt P (glueIdx c P + 1)) ∨
      (posAt F k, posAt F (k + 1)) = (posAt P (glueIdx c P), posAt P (glueIdx c P + 1)).swap) :
    Crosses c Q ∧ glueIdx c Q = k ∧ glueRow c Q = glueRow c P ∧
      posAt Q k = posAt F k ∧ posAt Q (k + 1) = posAt F (k + 1) := by
  obtain ⟨hg, -⟩ := glueIdx_spec hPc
  have hlen := splice_length hQ ha
  -- the copy of `g*` in `F` is an `ℓ`-crossing of `F` at height `ν`
  have h2 := hg.2
  change HorizontalAt (posAt P (glueIdx c P), posAt P (glueIdx c P + 1)) c (glueRow c P) at h2
  have hFν : HorizontalAt (posAt F k, posAt F (k + 1)) c (glueRow c P) := by
    rcases hcont with h | h
    · rw [h]; exact h2
    · rw [h]; exact horizontalAt_swap h2
  have hFrow : (posAt F k) 1 = glueRow c P := hFν.1
  have hFg : GlueAt c F k := ⟨by omega, horizontalAt_row hFν⟩
  obtain ⟨hQg, e0, e1⟩ := splice_glue_left hQ ha hka hFg
  have hQc : Crosses c Q := ⟨k, hQg⟩
  -- every crossing of `Q` is at height `≥ ν`
  have hall : ∀ j, GlueAt c Q j → glueRow c P ≤ (posAt Q j) 1 := by
    intro j hj
    rcases splice_glue_cases hQ ha hb hnode hj with ⟨-, hF, f0, -⟩ | ⟨-, hP, f0, -⟩
    · rw [f0]; exact hFlow j hF
    · rw [f0]; exact (glueIdx_spec hPc).2 _ hP
  have hrowQ : glueRow c Q = glueRow c P := by
    apply le_antisymm
    · have := (glueIdx_spec hQc).2 k hQg
      change glueRow c Q ≤ (posAt Q k) 1 at this
      rw [e0, hFrow] at this
      exact this
    · exact hall _ (glueIdx_spec hQc).1
  have hidx : k = glueIdx c Q := glueAt_eq_glueIdx hQc hQg (by rw [e0, hFrow, hrowQ])
  exact ⟨hQc, hidx.symm, hrowQ, e0, e1⟩

end Comparisons

/-! ## The recorded graph of a history -/

section HistoryGraph

variable {S : System 2 Label}

/-- The recorded words of all stages of a history (one anchored word per active stage). -/
noncomputable def historyWords (S : System 2 Label) (refs : List (Option (Reference S))) :
    List (TypedWord 2 (GluePort Label)) :=
  (List.range refs.length).map (recordedWordAt S refs)

theorem mem_historyWords {refs : List (Option (Reference S))} {w : TypedWord 2 (GluePort Label)} :
    w ∈ historyWords S refs ↔ ∃ r < refs.length, recordedWordAt S refs r = w := by
  simp [historyWords]

/-- The edges of an anchored prefix word `parent :: F` with `F` a prefix of `E`: the anchor
edge `parent → E₀`, or a consecutive edge `E_j → E_(j+1)` with `j + 1 < |F|`. -/
theorem wordEdge_cons_prefix {law : Model.InteractionLaw (GluePort Label)}
    (parent : Node 2 (GluePort Label)) {E : TypedPath 2 law} {F : TypedWord 2 (GluePort Label)}
    (hpre : F <+: E.nodes) {x y : Position 2} (h : WordEdge (parent :: F) x y) :
    (F ≠ [] ∧ x = parent.1 ∧ y = posAt E 0) ∨
      ∃ j, j + 1 < F.length ∧ x = posAt E j ∧ y = posAt E (j + 1) := by
  obtain ⟨i, hi, rfl, rfl⟩ := wordEdge_iff.mp h
  simp only [List.length_cons] at hi
  rcases i with _ | j
  · refine Or.inl ⟨List.ne_nil_of_length_pos (by omega), rfl, ?_⟩
    simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    rw [posAt_eq E (lt_of_lt_of_le (by omega) hpre.length_le)]
    rw [hpre.getElem (by omega)]
  · refine Or.inr ⟨j, by omega, ?_, ?_⟩
    · simp only [List.getElem_cons_succ]
      rw [posAt_eq E (lt_of_lt_of_le (by omega) hpre.length_le), hpre.getElem (by omega)]
    · simp only [List.getElem_cons_succ]
      rw [posAt_eq E (lt_of_lt_of_le (by omega) hpre.length_le), hpre.getElem (by omega)]

theorem wordEdge_cons_prefix_of {law : Model.InteractionLaw (GluePort Label)}
    (parent : Node 2 (GluePort Label)) {E : TypedPath 2 law} {F : TypedWord 2 (GluePort Label)}
    (hpre : F <+: E.nodes) {j : ℕ} (hj : j + 1 < F.length) :
    WordEdge (parent :: F) (posAt E j) (posAt E (j + 1)) := by
  refine wordEdge_iff.mpr ⟨j + 1, by simp; omega, ?_, ?_⟩
  · rw [List.getElem_cons_succ, posAt_eq E (lt_of_lt_of_le (by omega) hpre.length_le),
      hpre.getElem (by omega)]
  · rw [List.getElem_cons_succ, posAt_eq E (lt_of_lt_of_le (by omega) hpre.length_le),
      hpre.getElem (by omega)]

/-- A nonempty retained prefix as a typed path (a prefix of the reference path). -/
def retainedPath {law : Model.InteractionLaw (GluePort Label)} (E : TypedPath 2 law)
    (F : TypedWord 2 (GluePort Label)) (hpre : F <+: E.nodes) (hne : F ≠ []) :
    TypedPath 2 law where
  nodes := F
  ne_nil := hne
  simple := by
    rw [List.prefix_iff_eq_take.mp hpre]
    exact E.simple.take _

/-- A nonempty prefix of a seed-anchored path is seed-anchored through the same parent. -/
theorem retainedPath_anchored {R : Reference S} {F : TypedWord 2 (GluePort Label)}
    (hR : SeedAnchored S R.parent R.path) (hpre : F <+: R.path.nodes) (hne : F ≠ []) :
    SeedAnchored S R.parent (retainedPath R.path F hpre hne) where
  parent_occupied := hR.parent_occupied
  parent_step := by
    have : (retainedPath R.path F hpre hne).head = R.path.head := by
      rw [TypedPath.head_eq_getElem, TypedPath.head_eq_getElem]
      exact hpre.getElem _
    rw [this]; exact hR.parent_step
  inventory := fun n hn => hR.inventory n (hpre.subset hn)
  vacant := fun n hn => hR.vacant n (hpre.subset hn)

omit [DecidableEq Label] in
/-- A last index of a list satisfying a decidable predicate. -/
theorem exists_lastIndex {β : Type*} (l : List β) (q : β → Prop) [DecidablePred q]
    (h : ∃ i, ∃ hi : i < l.length, q (l[i])) :
    ∃ b, ∃ hb : b < l.length, q (l[b]) ∧ ∀ k (hk : k < l.length), b < k → ¬q (l[k]) := by
  classical
  obtain ⟨i0, hi0, hq0⟩ := h
  let T := (Finset.range l.length).filter (fun i => ∃ hi : i < l.length, q (l[i]))
  have hT : T.Nonempty := ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi0, hi0, hq0⟩⟩
  obtain ⟨hbT, hb, hqb⟩ := Finset.mem_filter.mp (T.max'_mem hT)
  refine ⟨T.max' hT, hb, hqb, fun k hk hbk hqk => ?_⟩
  have := T.le_max' k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hk, hqk⟩)
  omega

end HistoryGraph

/-- The lowest `ℓ`-edge `g*` of `P` as an oriented position pair. -/
noncomputable def lowestEdge {law : Model.InteractionLaw (GluePort Label)} (c : ℤ)
    (P : TypedPath 2 law) : Position 2 × Position 2 :=
  (posAt P (glueIdx c P), posAt P (glueIdx c P + 1))

/-! ## FL3: recorded crossings and the splice comparisons -/

/-- **FL3** (plan §7.10 `recordedGamma_crossings`; P r07 C2.8 FL3, P r04 B3.4, D r08 C2:
*Γ has only seed binding edges, explicit anchors and retained consecutive edges*).  Let a
supplied history `refs` have, at each active stage `r`, a reference `Eʳ` of an original
`Oʳ` that crosses `ℓ`, is processed no later than the current crossing path `P`
(`Oʳ ≺ P` in ORD2 or `Oʳ = P`), whose lowest `ℓ`-edge `Eʳ` preserves (same oriented
positions) and below which `Eʳ` has no `ℓ`-crossing; let the seed and every anchor edge lie
left of `ℓ` (seed cells and reference heads have `x ≤ c`).  Let `g*` be `P`'s lowest
`ℓ`-edge at height `ν`.  Then:

1. every edge of `Γ` crossing `ℓ` has height `≥ ν`, and at height `ν` it is `g*`
   geometrically;
2. for a last-contact splice `Q = Fʳ[0..a] ++ P[b+1..]` (FL2) with `b ≥ p + 1` whose prefix
   `Fʳ[0..a]` omits `g*`, `Q` is earlier than `P` (strictly higher lowest crossing; `P` ends
   right of `ℓ`);
3. if `Fʳ[0..a]` contains `g*` in the direction opposite to `P`, then `b ≥ p + 1`, `P` is
   west (`eastKey = 1`; the other sign ordering contradicts the processing order) and `Q` is
   earlier than `P` by east-before-west;
4. if `Fʳ[0..a]` contains `g*` in `P`'s direction, then `b ≥ p + 1` and `Q`, `P` have equal
   numeric keys: `Q ≺ P` holds exactly by the post-`ℓ` suffix priority or the final code
   tie-break — an earlier comparison is not automatic. -/
theorem recordedGamma_crossings (S : System 2 Label) (c : ℤ) (Rk : TileRank (GluePort Label))
    (code : TypedPath 2 S.glue.interactionLaw → ℕ) (refs : List (Option (Reference S)))
    (O : ℕ → TypedPath 2 S.glue.interactionLaw) (P : TypedPath 2 S.glue.interactionLaw)
    (hPc : Crosses c P)
    (hseedLeft : ∀ x t, S.seed x = some t → x 0 ≤ c)
    (hanchor : ∀ (r : ℕ) (R : Reference S), refs[r]? = some (some R) → R.parent.1 0 ≤ c ∧
        R.path.head.1 0 ≤ c)
    (hOc : ∀ (r : ℕ) (R : Reference S), refs[r]? = some (some R) → Crosses c (O r))
    (horder : ∀ (r : ℕ) (R : Reference S), refs[r]? = some (some R) →
        SuccessfulOrder c Rk code (O r) P ∨ O r = P)
    (hlow : ∀ (r : ℕ) (R : Reference S), refs[r]? = some (some R) → ∀ k, GlueAt c R.path k →
      glueRow c (O r) ≤ (posAt R.path k) 1)
    (hpres : ∀ (r : ℕ) (R : Reference S), refs[r]? = some (some R) → ∃ k, k + 1 <
        R.path.nodes.length ∧
      posAt R.path k = posAt (O r) (glueIdx c (O r)) ∧
      posAt R.path (k + 1) = posAt (O r) (glueIdx c (O r) + 1)) :
    (∀ x y r, (recordedGraph S (historyWords S refs)).Adj x y → HorizontalAt (x, y) c r →
        glueRow c P ≤ r ∧ (r = glueRow c P → (x, y) = lowestEdge c P ∨
          (x, y) = (lowestEdge c P).swap)) ∧
      ∀ (r : ℕ) (R : Reference S), refs[r]? = some (some R) →
        ∀ F Q : TypedPath 2 S.glue.interactionLaw, F.nodes = retainedAt S refs r →
        ∀ a b (ha : a < F.nodes.length) (hb : b < P.nodes.length),
          F.nodes[a] = P.nodes[b] →
          (∀ k (hk : k < P.nodes.length), b < k → (P.nodes[k]).1 ∉ positions F.nodes) →
          Q.nodes = F.nodes.take (a + 1) ++ P.nodes.drop (b + 1) → c < P.last.1 0 →
          (glueIdx c P + 1 ≤ b →
              (∀ k, k < a → ¬((posAt F k, posAt F (k + 1)) = lowestEdge c P ∨
                (posAt F k, posAt F (k + 1)) = (lowestEdge c P).swap)) →
              SuccessfulOrder c Rk code Q P) ∧
            ((∃ k, k < a ∧ (posAt F k, posAt F (k + 1)) = (lowestEdge c P).swap) →
              glueIdx c P + 1 ≤ b ∧ eastKey c P = 1 ∧ SuccessfulOrder c Rk code Q P) ∧
            ((∃ k, k < a ∧ (posAt F k, posAt F (k + 1)) = lowestEdge c P) →
              glueIdx c P + 1 ≤ b ∧ KeyEq c Q P ∧
                (SuccessfulOrder c Rk code Q P ↔
                  TypedPriority (glueSign c Q) Rk (postSuffix c Q) (postSuffix c P) ∨
                    (postSuffix c Q = postSuffix c P ∧ code Q < code P))) := by
  obtain ⟨hgP, -⟩ := glueIdx_spec hPc
  have hgH : HorizontalAt (lowestEdge c P) c (glueRow c P) := hgP.2
  -- the height bound for one oriented recorded relation
  have hrel : ∀ u v r, RecordedRel S (historyWords S refs) u v → HorizontalAt (u, v) c r →
      glueRow c P ≤ r := by
    intro u v r hr hh
    obtain ⟨h1, h2, h3⟩ := hh
    rcases hr with hb | ⟨w, hw, he⟩
    · have hu := bonded_left_mem hb
      have hv := bonded_left_mem hb.symm
      obtain ⟨tu, htu⟩ := Option.ne_none_iff_exists'.mp hu
      obtain ⟨tv, htv⟩ := Option.ne_none_iff_exists'.mp hv
      have := hseedLeft u tu htu
      have := hseedLeft v tv htv
      simp only at h3
      omega
    · obtain ⟨r0, hr0, rfl⟩ := mem_historyWords.mp hw
      rcases hsome : refs[r0]? with _ | _ | R
      · unfold recordedWordAt at he; rw [hsome] at he
        simp [WordEdge, positions] at he
      · unfold recordedWordAt at he; rw [hsome] at he
        simp [WordEdge, positions] at he
      · rw [recordedWordAt_of_getElem? hsome] at he
        rcases wordEdge_cons_prefix R.parent (retainedWord_prefix _ R.path) he with
          ⟨-, hx, hy⟩ | ⟨j, hj, hx, hy⟩
        · exfalso
          obtain ⟨hpx, hhx⟩ := hanchor r0 R hsome
          have hhx' : (posAt R.path 0) 0 ≤ c := by
            rw [posAt_eq R.path R.path.nodes_length_pos, ← TypedPath.head_eq_getElem]; exact hhx
          rw [← hx] at hpx
          rw [← hy] at hhx'
          simp only at h3
          omega
        · have hjE : j + 1 < R.path.nodes.length :=
            lt_of_lt_of_le hj (retainedWord_prefix _ R.path).length_le
          have hg : GlueAt c R.path j := by
            refine ⟨hjE, ?_⟩
            change HorizontalAt (posAt R.path j, posAt R.path (j + 1)) c ((posAt R.path j) 1)
            rw [← hx, ← hy]
            exact horizontalAt_row ⟨h1, h2, h3⟩
          have e1 := hlow r0 R hsome j hg
          have e2 := glueRow_le_of_order (hOc r0 R hsome) hPc (horder r0 R hsome)
          rw [← hx] at e1
          simp only at h1
          omega
  refine ⟨?_, ?_⟩
  -- (1)
  · intro x y r hadj hh
    refine ⟨?_, fun hr => horizontalAt_same_edge (hr ▸ hh) hgH⟩
    rcases (recordedGraph_adj.mp hadj).2 with h | h
    · exact hrel x y r h hh
    · exact hrel y x r h (horizontalAt_swap hh)
  -- (2)–(4)
  intro r R hsome F Q hF a b ha hb hnode hlast hQ hlastP
  have hpreF : F.nodes <+: R.path.nodes := by
    rw [hF, retainedAt_of_getElem? hsome]; exact retainedWord_prefix _ _
  have hOrowP : glueRow c P ≤ glueRow c (O r) :=
    glueRow_le_of_order (hOc r R hsome) hPc (horder r R hsome)
  have hFlow : ∀ k, GlueAt c F k → glueRow c P ≤ (posAt F k) 1 := by
    intro k hk
    have hE := glueAt_of_prefix hpreF hk
    have e : posAt F k = posAt R.path k := by
      unfold posAt; rw [nodeAt_of_prefix hpreF (by have := hk.1; omega)]
    rw [e]
    exact le_trans hOrowP (hlow r R hsome k hE)
  have hhead : F.head.1 0 ≤ c := by
    have : F.head = R.path.head := by
      rw [TypedPath.head_eq_getElem, TypedPath.head_eq_getElem]; exact hpreF.getElem _
    rw [this]; exact (hanchor r R hsome).2
  have hp1 := hgP.1
  -- `b ≥ p + 1` once `F` holds the second endpoint of `g*`
  have hbge : ∀ j, j < F.nodes.length → posAt F j = posAt P (glueIdx c P + 1) →
      glueIdx c P + 1 ≤ b := by
    intro j hj hpj
    by_contra hlt
    apply hlast (glueIdx c P + 1) hp1 (by omega)
    rw [← posAt_eq P hp1, ← hpj, posAt_eq F hj]
    exact mem_positions.mpr ⟨_, List.getElem_mem hj, rfl⟩
  refine ⟨fun hb1 homit =>
    (splice_earlier_of_omits hQ ha hb hnode hPc hb1 hFlow homit hhead hlastP).2.2, ?_, ?_⟩
  -- (3) opposite direction
  · rintro ⟨k, hka, hk⟩
    have hFν : HorizontalAt (posAt F k, posAt F (k + 1)) c (glueRow c P) := by
      rw [hk]; exact horizontalAt_swap hgH
    obtain ⟨hQc, hidx, hrowQ, e0, e1⟩ :=
      splice_lowest_of_contains hQ ha hb hnode hPc hFlow hka (Or.inr hk)
    simp only [lowestEdge, Prod.swap_prod_mk, Prod.mk.injEq] at hk
    have hb1 := hbge k (by omega) hk.1
    -- the original `Oʳ` has lowest edge `g*`, traversed as in `Eʳ`, i.e. opposite to `P`
    have hFg : GlueAt c F k := ⟨by omega, horizontalAt_row hFν⟩
    have hEg := glueAt_of_prefix hpreF hFg
    have eE0 : posAt F k = posAt R.path k := by
      unfold posAt; rw [nodeAt_of_prefix hpreF (by omega)]
    have eE1 : posAt F (k + 1) = posAt R.path (k + 1) := by
      unfold posAt; rw [nodeAt_of_prefix hpreF (by omega)]
    have hOrow : glueRow c (O r) = glueRow c P := by
      refine le_antisymm ?_ hOrowP
      have := hlow r R hsome k hEg
      have hrowF : (posAt F k) 1 = glueRow c P := hFν.1
      rw [← eE0, hrowF] at this
      exact this
    obtain ⟨k', hk'1, hp1', hp2'⟩ := hpres r R hsome
    have hOH := (glueIdx_spec (hOc r R hsome)).1.2
    change HorizontalAt (posAt (O r) (glueIdx c (O r)), posAt (O r) (glueIdx c (O r) + 1)) c
      (glueRow c (O r)) at hOH
    rw [← hp1', ← hp2', hOrow] at hOH
    have hEν : HorizontalAt (posAt R.path k, posAt R.path (k + 1)) c (glueRow c P) := by
      rw [← eE0, ← eE1]; exact hFν
    have hkk : k = k' := edge_unique R.path hEg.1 hk'1 (horizontalAt_same_edge hEν hOH)
    subst hkk
    have hKQ : eastKey c Q = if (posAt P (glueIdx c P)) 0 = (posAt P (glueIdx c P + 1)) 0 + 1
        then 0 else 1 := by
      rw [eastKey_eq, hidx, e1, e0, hk.1, hk.2]
    have hKO : eastKey c (O r) = if (posAt P (glueIdx c P)) 0 =
        (posAt P (glueIdx c P + 1)) 0 + 1 then 0 else 1 := by
      rw [eastKey_eq, ← hp1', ← hp2', ← eE0, ← eE1, hk.1, hk.2]
    have hKP : eastKey c P = if (posAt P (glueIdx c P + 1)) 0 =
        (posAt P (glueIdx c P)) 0 + 1 then 0 else 1 := eastKey_eq P
    obtain ⟨-, -, hx⟩ := hgH
    simp only [lowestEdge] at hx
    rcases hx with ⟨x1, x2⟩ | ⟨x1, x2⟩
    · -- `P` east, `Oʳ` west: contradicts `Oʳ` being processed no later than `P`
      exfalso
      rw [if_neg (by omega)] at hKQ hKO
      rw [if_pos (by omega)] at hKP
      rcases horder r R hsome with ho | ho
      · rcases ho with ho | ⟨⟨-, -, ho⟩, -⟩
        · unfold KeyLT at ho
          rw [crossKey_eq_zero (hOc r R hsome), crossKey_eq_zero hPc, hOrow, hKO, hKP] at ho
          omega
        · rw [hKO, hKP] at ho; omega
      · rw [ho] at hKO; rw [hKO] at hKP; omega
    · -- `P` west: the splice (east) is earlier
      rw [if_pos (by omega)] at hKQ
      rw [if_neg (by omega)] at hKP
      exact ⟨hb1, hKP, successfulOrder_of_sign hQc hPc hrowQ hKQ hKP⟩
  -- (4) same direction
  · rintro ⟨k, hka, hk⟩
    obtain ⟨hQc, hidx, hrowQ, e0, e1⟩ :=
      splice_lowest_of_contains hQ ha hb hnode hPc hFlow hka (Or.inl hk)
    simp only [lowestEdge, Prod.mk.injEq] at hk
    have hb1 := hbge (k + 1) (by omega) hk.2
    have hKQ : eastKey c Q = eastKey c P := by
      rw [eastKey_eq, eastKey_eq P, hidx, e1, e0, hk.1, hk.2]
    have hkey : KeyEq c Q P := ⟨by rw [crossKey_eq_zero hQc, crossKey_eq_zero hPc], hrowQ, hKQ⟩
    refine ⟨hb1, hkey, ⟨?_, fun h => Or.inr ⟨hkey, h⟩⟩⟩
    rintro (hlt | ⟨-, h⟩)
    · unfold KeyLT at hlt
      obtain ⟨k1, k2, k3⟩ := hkey
      omega
    · exact h

/-! ## C1: opposite signs -/

/-- **C1** (plan §7.10 `oppositeSigns_earlier`, batch 1c; P r07 C2.8 C1, D r08 C3: *FL2/FL3
sign comparison plus processing order; not an independent planar separation theorem*).  In
the setting of GB1 and FL3, let the current original `P` be h-successful, crossing `ℓ` and
ending right of `ℓ`, compatible with the final configuration `α` of the history, and let the
retained prefix `Fʳ` of an active stage contain `P`'s lowest geometric `ℓ`-edge `g*` with the
**opposite** orientation.  Then the last-contact splice of `P` through `Fʳ` (FL2) is an
h-successful path compatible with `α` and **earlier** than `P`: through omission of `g*`
(FL3 (2), the contact index being `≥ p + 1` because `Fʳ` holds both endpoints) or through
east-before-west (FL3 (3)); the other sign ordering contradicts the processing order. -/
theorem oppositeSigns_earlier (S : System 2 Label) (htemp : S.TemperatureOne) (h c : ℤ)
    (Rk : TileRank (GluePort Label)) (code : TypedPath 2 S.glue.interactionLaw → ℕ)
    (refs : List (Option (Reference S))) (O : ℕ → TypedPath 2 S.glue.interactionLaw)
    (P : TypedPath 2 S.glue.interactionLaw)
    (hrefs : ∀ R, some R ∈ refs → R.Valid S h)
    (hP : HSucc S h P) (hPc : Crosses c P) (hlastP : c < P.last.1 0)
    (hseedLeft : ∀ x t, S.seed x = some t → x 0 ≤ c)
    (hanchor : ∀ (r : ℕ) (R : Reference S), refs[r]? = some (some R) →
      R.parent.1 0 ≤ c ∧ R.path.head.1 0 ≤ c)
    (hOc : ∀ (r : ℕ) (R : Reference S), refs[r]? = some (some R) → Crosses c (O r))
    (horder : ∀ (r : ℕ) (R : Reference S), refs[r]? = some (some R) →
      SuccessfulOrder c Rk code (O r) P ∨ O r = P)
    (hlow : ∀ (r : ℕ) (R : Reference S), refs[r]? = some (some R) → ∀ k, GlueAt c R.path k →
      glueRow c (O r) ≤ (posAt R.path k) 1)
    (hpres : ∀ (r : ℕ) (R : Reference S), refs[r]? = some (some R) →
      ∃ k, k + 1 < R.path.nodes.length ∧
        posAt R.path k = posAt (O r) (glueIdx c (O r)) ∧
        posAt R.path (k + 1) = posAt (O r) (glueIdx c (O r) + 1))
    (hcompat : Configuration.Compatible (historyState S refs refs.length) (asm P.nodes))
    (r : ℕ) (R : Reference S) (hsome : refs[r]? = some (some R))
    (hopp : ∃ k, ∃ hk : k + 1 < (retainedAt S refs r).length,
      (((retainedAt S refs r)[k]'(by omega)).1, ((retainedAt S refs r)[k + 1]).1) =
        (lowestEdge c P).swap) :
    ∃ Q : TypedPath 2 S.glue.interactionLaw, HSucc S h Q ∧
      Configuration.Compatible (historyState S refs refs.length) (asm Q.nodes) ∧
      SuccessfulOrder c Rk code Q P := by
  classical
  obtain ⟨k, hk, hkedge⟩ := hopp
  have hrN : r < refs.length := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at hsome
    cases hsome
  have hR : R.Valid S h := hrefs R (List.mem_of_getElem? hsome)
  have hpre : retainedAt S refs r <+: R.path.nodes := by
    rw [retainedAt_of_getElem? hsome]; exact retainedWord_prefix _ _
  have hne : retainedAt S refs r ≠ [] := List.ne_nil_of_length_pos (by omega)
  set F := retainedPath R.path (retainedAt S refs r) hpre hne with hFdef
  have hFnodes : F.nodes = retainedAt S refs r := rfl
  have hFanch : SeedAnchored S R.parent F := retainedPath_anchored hR.1 hpre hne
  have hFbelow : ∀ n ∈ F.nodes, n.1 1 < h := fun n hn => hR.2 n (hpre.subset hn)
  have hFα : ∀ n ∈ F.nodes, historyState S refs refs.length n.1 = some n.2 :=
    retainedAt_placed refs hrN
  have hFk : (posAt F k, posAt F (k + 1)) = (lowestEdge c P).swap := by
    rw [posAt_eq F (by rw [hFnodes]; omega), posAt_eq F (by rw [hFnodes]; omega)]
    exact hkedge
  have hk2 : posAt F k = posAt P (glueIdx c P + 1) := by
    simp only [lowestEdge, Prod.swap_prod_mk, Prod.mk.injEq] at hFk; exact hFk.1
  have hp1 := (glueIdx_spec hPc).1.1
  -- the last contact of `P` with `F`
  obtain ⟨b, hb, hqb, hmax⟩ := exists_lastIndex P.nodes (fun n => n.1 ∈ positions F.nodes)
    ⟨glueIdx c P + 1, hp1, by
      rw [← posAt_eq P hp1, ← hk2, posAt_eq F (by rw [hFnodes]; omega)]
      exact mem_positions.mpr ⟨_, List.getElem_mem _, rfl⟩⟩
  obtain ⟨n, hn, hnb⟩ := mem_positions.mp hqb
  obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hn
  obtain ⟨-, hnode, Q, hQ, -, hQs, -, -, hQcomp⟩ :=
    retainedPrefix_splice S htemp h hFanch hFbelow _ hFα hP hcompat ha hb hnb
      (fun j hj hbj => hmax j hj hbj)
  obtain ⟨-, hcmp⟩ := recordedGamma_crossings S c Rk code refs O P hPc hseedLeft hanchor hOc
    horder hlow hpres
  obtain ⟨h2, h3, -⟩ := hcmp r R hsome F Q hFnodes a b ha hb hnode
    (fun j hj hbj => hmax j hj hbj) hQ hlastP
  refine ⟨Q, hQs, hQcomp, ?_⟩
  rcases Nat.lt_or_ge k a with hka | hka
  · exact (h3 ⟨k, hka, hFk⟩).2.2
  · have hb1 : glueIdx c P + 1 ≤ b := by
      by_contra hlt
      apply hmax (glueIdx c P + 1) hp1 (by omega)
      rw [← posAt_eq P hp1, ← hk2, posAt_eq F (by rw [hFnodes]; omega)]
      exact mem_positions.mpr ⟨_, List.getElem_mem _, rfl⟩
    refine h2 hb1 fun k' hk' hcont => ?_
    have hk'F : k' + 1 < F.nodes.length := by omega
    have hkF : k + 1 < F.nodes.length := by rw [hFnodes]; exact hk
    have : k' = k := by
      apply edge_unique F hk'F hkF
      rcases hcont with hc | hc
      · right; rw [hc, hFk]; rfl
      · left; rw [hc, hFk]
    omega

/-- **C1 with INV**: under the minimum-compatibility hypothesis (every `ORD2`-predecessor of
`P` among the h-successful paths conflicts with `α`), the configuration of C1 is
impossible. -/
theorem oppositeSigns_incompatible (S : System 2 Label) (htemp : S.TemperatureOne) (h c : ℤ)
    (Rk : TileRank (GluePort Label)) (code : TypedPath 2 S.glue.interactionLaw → ℕ)
    (refs : List (Option (Reference S))) (O : ℕ → TypedPath 2 S.glue.interactionLaw)
    (P : TypedPath 2 S.glue.interactionLaw)
    (hrefs : ∀ R, some R ∈ refs → R.Valid S h)
    (hP : HSucc S h P) (hPc : Crosses c P) (hlastP : c < P.last.1 0)
    (hseedLeft : ∀ x t, S.seed x = some t → x 0 ≤ c)
    (hanchor : ∀ (r : ℕ) (R : Reference S), refs[r]? = some (some R) →
      R.parent.1 0 ≤ c ∧ R.path.head.1 0 ≤ c)
    (hOc : ∀ (r : ℕ) (R : Reference S), refs[r]? = some (some R) → Crosses c (O r))
    (horder : ∀ (r : ℕ) (R : Reference S), refs[r]? = some (some R) →
      SuccessfulOrder c Rk code (O r) P ∨ O r = P)
    (hlow : ∀ (r : ℕ) (R : Reference S), refs[r]? = some (some R) → ∀ k, GlueAt c R.path k →
      glueRow c (O r) ≤ (posAt R.path k) 1)
    (hpres : ∀ (r : ℕ) (R : Reference S), refs[r]? = some (some R) →
      ∃ k, k + 1 < R.path.nodes.length ∧
        posAt R.path k = posAt (O r) (glueIdx c (O r)) ∧
        posAt R.path (k + 1) = posAt (O r) (glueIdx c (O r) + 1))
    (hcompat : Configuration.Compatible (historyState S refs refs.length) (asm P.nodes))
    (hpred : ∀ Q, HSucc S h Q → SuccessfulOrder c Rk code Q P →
      Conflict (historyState S refs refs.length) Q.nodes)
    (r : ℕ) (R : Reference S) (hsome : refs[r]? = some (some R))
    (hopp : ∃ k, ∃ hk : k + 1 < (retainedAt S refs r).length,
      (((retainedAt S refs r)[k]'(by omega)).1, ((retainedAt S refs r)[k + 1]).1) =
        (lowestEdge c P).swap) : False := by
  obtain ⟨Q, hQs, hQc, hlt⟩ := oppositeSigns_earlier S htemp h c Rk code refs O P hrefs hP hPc
    hlastP hseedLeft hanchor hOc horder hlow hpres hcompat r R hsome hopp
  exact (conflict_iff_not_compatible Q.nodup _).mp (hpred Q hQs hlt) hQc

/-! ## FL4: route or bridge -/

section DropEdge

variable {V : Type*}

/-- `G` with the single undirected edge `{a, b}` removed. -/
def dropEdge (G : SimpleGraph V) (a b : V) : SimpleGraph V :=
  G \ SimpleGraph.fromEdgeSet {s(a, b)}

theorem dropEdge_adj (G : SimpleGraph V) (a b : V) {x y : V} :
    (dropEdge G a b).Adj x y ↔ G.Adj x y ∧ s(x, y) ≠ s(a, b) := by
  unfold dropEdge
  rw [SimpleGraph.sdiff_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, hn⟩; exact ⟨h, fun he => hn ⟨he, h.ne⟩⟩
  · rintro ⟨h, hn⟩; exact ⟨h, fun he => hn he.1⟩

/-- If the two ends of `{a, b}` stay connected without that edge, deleting it disconnects
nothing. -/
theorem reachable_dropEdge (G : SimpleGraph V) (a b : V) (hab : (dropEdge G a b).Reachable a b)
    {x y : V} (h : G.Reachable x y) : (dropEdge G a b).Reachable x y := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | @cons u v w hadj p ih =>
      by_cases he : s(u, v) = s(a, b)
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hab.trans ih
        · exact hab.symm.trans ih
      · exact ((dropEdge_adj G a b).mpr ⟨hadj, he⟩).reachable.trans ih

end DropEdge

/-- A positive route step read backwards is a positive route step (bond strength is
symmetric). -/
theorem positiveRouteStep_symm {PortState : Type*} {law : Model.InteractionLaw PortState}
    {x y : Node 2 PortState} (h : PositiveRouteStep law x y) : PositiveRouteStep law y x := by
  obtain ⟨e, he, hb⟩ := h
  refine ⟨e.opposite, ?_, ?_⟩
  · rw [← he]
    funext i
    simp [Position.translate_apply, Direction.step_opposite]
  · rw [bondStrength_reverse]; exact hb

omit [DecidableEq Label] in
/-- Cut a list after its last vertex satisfying `q`: if some entry satisfies `q` and the last
one does not, a suffix `z :: T` has `q z`, `T` nonempty and no entry of `T` satisfying `q`. -/
theorem exists_cut {β : Type*} (q : β → Prop) :
    ∀ (L : List β), (∃ x ∈ L, q x) → (∀ hL : L ≠ [], ¬q (L.getLast hL)) →
      ∃ i z T, L.drop i = z :: T ∧ q z ∧ T ≠ [] ∧ ∀ v ∈ T, ¬q v
  | [], h, _ => by simp at h
  | x :: rest, h, hl => by
      classical
      by_cases hr : ∃ v ∈ rest, q v
      · have hne : rest ≠ [] := by rintro rfl; simp at hr
        obtain ⟨i, z, T, hd, hz, hT, hTq⟩ := exists_cut q rest hr (fun hL => by
          have := hl (List.cons_ne_nil _ _)
          rwa [List.getLast_cons hL] at this)
        exact ⟨i + 1, z, T, by simpa using hd, hz, hT, hTq⟩
      · push_neg at hr
        have hx : q x := by
          obtain ⟨v, hv, hqv⟩ := h
          rcases List.mem_cons.mp hv with rfl | hv
          · exact hqv
          · exact absurd hqv (hr v hv)
        refine ⟨0, x, rest, rfl, hx, ?_, hr⟩
        rintro rfl
        exact hl (List.cons_ne_nil _ _) (by simpa using hx)

section FrameGraph

variable {S : System 2 Label}

/-- The recorded words of a history of valid references are chains of positive steps. -/
theorem historyWords_chain {h : ℤ} {refs : List (Option (Reference S))}
    (hrefs : ∀ R, some R ∈ refs → R.Valid S h) :
    ∀ w ∈ historyWords S refs, w.IsChain (PositiveRouteStep S.glue.interactionLaw) := by
  intro w hw
  obtain ⟨r, -, rfl⟩ := mem_historyWords.mp hw
  rcases hsome : refs[r]? with _ | _ | R
  · unfold recordedWordAt; rw [hsome]; exact List.isChain_nil
  · unfold recordedWordAt; rw [hsome]; exact List.isChain_nil
  · rw [recordedWordAt_of_getElem? hsome]
    have hR := hrefs R (List.mem_of_getElem? hsome)
    have hpre := retainedWord_prefix (historyState S refs r) R.path
    rw [List.prefix_iff_eq_take.mp hpre]
    have := (anchored_chain hR.1).take ((retainedWord (historyState S refs r) R.path).length + 1)
    simpa using this

/-- Every node of a recorded word is placed in the final configuration. -/
theorem historyWords_placed {h : ℤ} {refs : List (Option (Reference S))}
    (hrefs : ∀ R, some R ∈ refs → R.Valid S h) :
    ∀ w ∈ historyWords S refs, ∀ n ∈ w,
      historyState S refs refs.length n.1 = some n.2 := by
  intro w hw n hn
  obtain ⟨r, hr, rfl⟩ := mem_historyWords.mp hw
  rcases hsome : refs[r]? with _ | _ | R
  · unfold recordedWordAt at hn; rw [hsome] at hn; simp at hn
  · unfold recordedWordAt at hn; rw [hsome] at hn; simp at hn
  · rw [recordedWordAt_of_getElem? hsome] at hn
    rcases List.mem_cons.mp hn with rfl | hn
    · have hR := hrefs R (List.mem_of_getElem? hsome)
      exact seed_le_historyState refs _ _ _ hR.1.parent_occupied
    · rw [← retainedAt_of_getElem? hsome] at hn
      exact retainedAt_placed refs hr n hn

/-- A nonseed node of a recorded word uses an inventory tile. -/
theorem historyWords_inventory {h : ℤ} {refs : List (Option (Reference S))}
    (hrefs : ∀ R, some R ∈ refs → R.Valid S h) :
    ∀ w ∈ historyWords S refs, ∀ n ∈ w, S.seed n.1 = none → n.2 ∈ S.tileSet := by
  intro w hw n hn hns
  obtain ⟨r, -, rfl⟩ := mem_historyWords.mp hw
  rcases hsome : refs[r]? with _ | _ | R
  · unfold recordedWordAt at hn; rw [hsome] at hn; simp at hn
  · unfold recordedWordAt at hn; rw [hsome] at hn; simp at hn
  · rw [recordedWordAt_of_getElem? hsome] at hn
    have hR := hrefs R (List.mem_of_getElem? hsome)
    rcases List.mem_cons.mp hn with hnp | hn
    · have := hR.1.parent_occupied
      change S.seed R.parent.1 = some R.parent.2 at this
      rw [hnp] at hns; rw [hns] at this; cases this
    · exact hR.1.inventory n ((retainedWord_prefix _ _).subset hn)

/-- Every nonempty recorded word starts at a seed cell (its anchoring parent). -/
theorem historyWords_head {h : ℤ} {refs : List (Option (Reference S))}
    (hrefs : ∀ R, some R ∈ refs → R.Valid S h) :
    ∀ w ∈ historyWords S refs, ∀ hw : w ≠ [], (w.head hw).1 ∈ Configuration.support S.seed := by
  intro w hw hne
  obtain ⟨r, -, rfl⟩ := mem_historyWords.mp hw
  rcases hsome : refs[r]? with _ | _ | R
  · unfold recordedWordAt at hne; rw [hsome] at hne; exact absurd rfl hne
  · unfold recordedWordAt at hne; rw [hsome] at hne; exact absurd rfl hne
  · have hR := hrefs R (List.mem_of_getElem? hsome)
    have hw' : recordedWordAt S refs r = R.parent :: _ := recordedWordAt_of_getElem? hsome
    simp only [hw', List.head_cons, Configuration.mem_support]
    have := hR.1.parent_occupied
    change S.seed R.parent.1 = some R.parent.2 at this
    rw [this]; simp

/-- The positions of an anchored recorded word are pairwise distinct. -/
theorem recordedWordAt_nodup {h : ℤ} {refs : List (Option (Reference S))}
    (hrefs : ∀ R, some R ∈ refs → R.Valid S h) {r : ℕ} {R : Reference S}
    (hsome : refs[r]? = some (some R)) : (positions (recordedWordAt S refs r)).Nodup := by
  have hR := hrefs R (List.mem_of_getElem? hsome)
  rw [recordedWordAt_of_getElem? hsome, positions_cons, List.nodup_cons]
  refine ⟨fun hmem => ?_, retainedWord_nodup _ _⟩
  obtain ⟨n, hn, hnp⟩ := mem_positions.mp hmem
  have hv := hR.1.vacant n ((retainedWord_prefix _ _).subset hn)
  have hp := hR.1.parent_occupied
  change S.seed n.1 = none at hv
  change S.seed R.parent.1 = some R.parent.2 at hp
  rw [← hnp, hv] at hp; cases hp

/-- A recorded edge whose second end is not a seed cell is a positive step of the tiles of
any configuration holding every recorded node. -/
theorem gamma_step {words : List (TypedWord 2 (GluePort Label))}
    (hchain : ∀ w ∈ words, w.IsChain (PositiveRouteStep S.glue.interactionLaw))
    {α : RawAssembly 2 (GluePort Label)} (hplaced : ∀ w ∈ words, ∀ n ∈ w, α n.1 = some n.2)
    (dflt : TileType 2 (GluePort Label)) {x y : Position 2}
    (hadj : (recordedGraph S words).Adj x y) (hy : y ∉ Configuration.support S.seed) :
    PositiveRouteStep S.glue.interactionLaw (x, (α x).getD dflt) (y, (α y).getD dflt) := by
  have key : ∀ w ∈ words, ∀ i (hi : i + 1 < w.length),
      ((w[i]'(by omega)).1, (α (w[i]'(by omega)).1).getD dflt) = w[i]'(by omega) ∧
        ((w[i + 1]).1, (α (w[i + 1]).1).getD dflt) = w[i + 1] := by
    intro w hw i hi
    constructor
    · rw [hplaced w hw _ (List.getElem_mem _)]; rfl
    · rw [hplaced w hw _ (List.getElem_mem _)]; rfl
  rcases (recordedGraph_adj.mp hadj).2 with hr | hr
  · rcases hr with hb | ⟨w, hw, he⟩
    · exact absurd (bonded_left_mem hb.symm) hy
    · obtain ⟨i, hi, rfl, rfl⟩ := wordEdge_iff.mp he
      rw [(key w hw i hi).1, (key w hw i hi).2]
      exact (hchain w hw).getElem i hi
  · rcases hr with hb | ⟨w, hw, he⟩
    · exact absurd (bonded_left_mem hb) hy
    · obtain ⟨i, hi, rfl, rfl⟩ := wordEdge_iff.mp he
      rw [(key w hw i hi).1, (key w hw i hi).2]
      exact positiveRouteStep_symm ((hchain w hw).getElem i hi)

/-- The anchor of a recorded route: a `Γ`-edge from a seed cell to a nonseed cell is an
anchoring edge `parent → E₀`, so its far end lies left of `ℓ` when every reference head
does. -/
theorem anchor_left {h c : ℤ} {refs : List (Option (Reference S))}
    (hrefs : ∀ R, some R ∈ refs → R.Valid S h)
    (hanchor : ∀ (r : ℕ) (R : Reference S), refs[r]? = some (some R) →
      R.parent.1 0 ≤ c ∧ R.path.head.1 0 ≤ c)
    {x y : Position 2} (hadj : (recordedGraph S (historyWords S refs)).Adj x y)
    (hx : x ∈ Configuration.support S.seed) (hy : y ∉ Configuration.support S.seed) :
    y 0 ≤ c := by
  have hvacE : ∀ (R : Reference S), some R ∈ refs → ∀ j, j < R.path.nodes.length →
      posAt R.path j ∉ Configuration.support S.seed := by
    intro R hR j hj hmem
    apply hmem
    rw [posAt_eq R.path hj]
    exact (hrefs R hR).1.vacant _ (List.getElem_mem _)
  have hparent : ∀ (R : Reference S), some R ∈ refs →
      R.parent.1 ∈ Configuration.support S.seed := by
    intro R hR hnone
    have := (hrefs R hR).1.parent_occupied
    change S.seed R.parent.1 = some R.parent.2 at this
    rw [hnone] at this; cases this
  rcases (recordedGraph_adj.mp hadj).2 with hr | hr
  · rcases hr with hb | ⟨w, hw, he⟩
    · exact absurd (bonded_left_mem hb.symm) hy
    obtain ⟨r, -, rfl⟩ := mem_historyWords.mp hw
    rcases hsome : refs[r]? with _ | _ | R
    · unfold recordedWordAt at he; rw [hsome] at he; simp [WordEdge, positions] at he
    · unfold recordedWordAt at he; rw [hsome] at he; simp [WordEdge, positions] at he
    · rw [recordedWordAt_of_getElem? hsome] at he
      have hRm := List.mem_of_getElem? hsome
      have hpre := retainedWord_prefix (historyState S refs r) R.path
      rcases wordEdge_cons_prefix R.parent hpre he with ⟨-, -, rfl⟩ | ⟨j, hj, rfl, -⟩
      · rw [posAt_eq R.path R.path.nodes_length_pos, ← TypedPath.head_eq_getElem]
        exact (hanchor r R hsome).2
      · exact absurd hx (hvacE R hRm j (by have := hpre.length_le; omega))
  · rcases hr with hb | ⟨w, hw, he⟩
    · exact absurd (bonded_left_mem hb) hy
    obtain ⟨r, -, rfl⟩ := mem_historyWords.mp hw
    rcases hsome : refs[r]? with _ | _ | R
    · unfold recordedWordAt at he; rw [hsome] at he; simp [WordEdge, positions] at he
    · unfold recordedWordAt at he; rw [hsome] at he; simp [WordEdge, positions] at he
    · rw [recordedWordAt_of_getElem? hsome] at he
      have hRm := List.mem_of_getElem? hsome
      have hpre := retainedWord_prefix (historyState S refs r) R.path
      rcases wordEdge_cons_prefix R.parent hpre he with ⟨-, rfl, -⟩ | ⟨j, hj, -, rfl⟩
      · exact absurd (hparent R hRm) hy
      · exact absurd hx (hvacE R hRm (j + 1) (by have := hpre.length_le; omega))

/-- Along a recorded word, consecutive positions not forming `{a, b}` keep their ends
connected in `Γ` with `{a, b}` deleted. -/
theorem word_reach {words : List (TypedWord 2 (GluePort Label))}
    {w : TypedWord 2 (GluePort Label)} (hw : w ∈ words) (a b : Position 2) (m0 : ℕ) :
    ∀ m (hm : m < w.length) (_ : m0 ≤ m),
      (∀ i (hi : i + 1 < w.length), m0 ≤ i → i < m →
        s((w[i]'(by omega)).1, (w[i + 1]).1) ≠ s(a, b)) →
      (dropEdge (recordedGraph S words) a b).Reachable (w[m0]'(by omega)).1 (w[m]).1
  | 0, hm, h0, _ => by
      have : m0 = 0 := by omega
      subst this; rfl
  | m + 1, hm, hle, hav => by
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · rfl
      refine (word_reach hw a b m0 m (by omega) (by omega)
        (fun i hi h1 h2 => hav i hi h1 (by omega))).trans ?_
      by_cases heq : (w[m]'(by omega)).1 = (w[m + 1]).1
      · rw [heq]
      · refine ((dropEdge_adj _ a b).mpr ⟨recordedGraph_adj.mpr ⟨heq, Or.inl (Or.inr
          ⟨w, hw, wordEdge_iff.mpr ⟨m, hm, rfl, rfl⟩⟩)⟩, hav m hm (by omega) (by omega)⟩).reachable

end FrameGraph

omit [DecidableEq Label] in
/-- In a word with distinct positions, a position occurs at one index. -/
theorem word_pos_inj {w : TypedWord 2 (GluePort Label)} (hnd : (positions w).Nodup)
    {a b : ℕ} (ha : a < w.length) (hb : b < w.length) (h : (w[a]).1 = (w[b]).1) : a = b :=
  (List.Nodup.getElem_inj_iff hnd).mp
    (by simpa [positions] using h : (positions w)[a]'(by simp [positions]; omega) =
      (positions w)[b]'(by simp [positions]; omega))

omit [DecidableEq Label] in
/-- In a word with distinct positions, an unordered consecutive pair occurs once. -/
theorem word_edge_unique {w : TypedWord 2 (GluePort Label)} (hnd : (positions w).Nodup)
    {i j : ℕ} (hi : i + 1 < w.length) (hj : j + 1 < w.length)
    (h : s((w[i]'(by omega)).1, (w[i + 1]).1) = s((w[j]'(by omega)).1, (w[j + 1]).1)) :
    i = j := by
  have inj : ∀ {a b : ℕ} (ha : a < w.length) (hb : b < w.length),
      (w[a]).1 = (w[b]).1 → a = b := by
    intro a b ha hb hab
    exact (List.Nodup.getElem_inj_iff hnd).mp
      (by simpa [positions] using hab : (positions w)[a]'(by simp [positions]; omega) =
        (positions w)[b]'(by simp [positions]; omega))
  rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact inj _ _ h1
  · have e1 := inj _ _ h1
    have e2 := inj _ _ h2
    omega

section Route

variable {S : System 2 Label}

/-- **The recorded route as a typed path.**  A `Γ`-chain `z :: T` from a seed cell `z`
through nonseed cells `T` (positions distinct), typed by a configuration holding every
recorded node, is a typed path seed-anchored through `z`, all of whose nodes are tiles of that
configuration. -/
theorem route_path {words : List (TypedWord 2 (GluePort Label))}
    (hchain : ∀ w ∈ words, w.IsChain (PositiveRouteStep S.glue.interactionLaw))
    {α : RawAssembly 2 (GluePort Label)} (hplaced : ∀ w ∈ words, ∀ n ∈ w, α n.1 = some n.2)
    (hinv : ∀ w ∈ words, ∀ n ∈ w, S.seed n.1 = none → n.2 ∈ S.tileSet)
    (hseedα : Configuration.IsSubconfiguration S.seed α) (dflt : TileType 2 (GluePort Label))
    {z : Position 2} {T : List (Position 2)} (hz : z ∈ Configuration.support S.seed)
    (hT : T ≠ []) (hTs : ∀ v ∈ T, v ∉ Configuration.support S.seed)
    (hc : (z :: T).IsChain (recordedGraph S words).Adj) (hnd : T.Nodup) :
    ∃ F : TypedPath 2 S.glue.interactionLaw,
      F.nodes = T.map (fun v => (v, (α v).getD dflt)) ∧
        SeedAnchored S (z, (α z).getD dflt) F ∧ ∀ n ∈ F.nodes, α n.1 = some n.2 := by
  have hTc : T.IsChain (recordedGraph S words).Adj := (List.isChain_cons.mp hc).2
  -- every route vertex is a recorded node
  have hword : ∀ v ∈ T, ∃ w ∈ words, ∃ n ∈ w, n.1 = v := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    have hadj := hc.getElem i (by simp; omega)
    simp only [List.getElem_cons_succ] at hadj
    have hvert : T[i] ∈ recordedVertices S words := by
      rcases (recordedGraph_adj.mp hadj).2 with h | h
      · exact (recordedRel_mem h).2
      · exact (recordedRel_mem h).1
    rcases hvert with hs | ⟨w, hw, hxw⟩
    · exact absurd hs (hTs _ hv)
    · obtain ⟨n, hn, hnx⟩ := mem_positions.mp hxw
      exact ⟨w, hw, n, hn, hnx⟩
  have hty : ∀ v ∈ T, α v = some ((α v).getD dflt) ∧ (α v).getD dflt ∈ S.tileSet := by
    intro v hv
    obtain ⟨w, hw, n, hn, rfl⟩ := hword v hv
    rw [hplaced w hw n hn]
    refine ⟨rfl, hinv w hw n hn ?_⟩
    have := hTs _ hv
    rw [Configuration.mem_support, not_not] at this
    exact this
  have hstep : ∀ i (hi : i + 1 < T.length),
      PositiveRouteStep S.glue.interactionLaw (T[i], (α T[i]).getD dflt)
        (T[i + 1], (α T[i + 1]).getD dflt) := by
    intro i hi
    exact gamma_step hchain hplaced dflt (hTc.getElem i hi) (hTs _ (List.getElem_mem _))
  let F : TypedPath 2 S.glue.interactionLaw :=
    { nodes := T.map (fun v => (v, (α v).getD dflt))
      ne_nil := by simpa using hT
      simple := by
        refine ⟨?_, ?_⟩
        · simpa [positions, Function.comp_def] using hnd
        · rw [List.isChain_iff_getElem]
          intro i hi
          simp only [List.length_map] at hi
          simp only [List.getElem_map]
          exact hstep i hi }
  have hT0 : 0 < T.length := List.length_pos_iff.mpr hT
  refine ⟨F, rfl, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hz
    have hzα : α z = some t := hseedα _ _ ht
    refine
      { parent_occupied := ?_
        parent_step := ?_
        inventory := ?_
        vacant := ?_ }
    · change S.seed z = some ((α z).getD dflt)
      rw [hzα]; exact ht
    · have hhead : F.head = (T[0], (α T[0]).getD dflt) := by
        rw [TypedPath.head_eq_getElem]; simp [F]
      rw [hhead]
      have hadj := hc.getElem 0 (by simp; omega)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hadj
      exact gamma_step hchain hplaced dflt hadj (hTs _ (List.getElem_mem _))
    · intro n hn
      simp only [F, List.mem_map] at hn
      obtain ⟨v, hv, rfl⟩ := hn
      exact (hty v hv).2
    · intro n hn
      simp only [F, List.mem_map] at hn
      obtain ⟨v, hv, rfl⟩ := hn
      have := hTs v hv
      rw [Configuration.mem_support, not_not] at this
      exact this
  · intro n hn
    simp only [F, List.mem_map] at hn
    obtain ⟨v, hv, rfl⟩ := hn
    exact (hty v hv).1

end Route

/-- **FL4** (plan §7.10 `recordedGamma_route_or_bridge`; P r07 C2.8 FL4, P r04 B3.5,
D r08 C2: *Γ-bridgehood only, never full binding-graph bridgehood*).  In the setting of GB1
and FL3 (with the current stage `n` in the history and `α` the final configuration), let the
current original `P` be h-successful, crossing `ℓ` and ending right of `ℓ`, compatible with
`α`, with every `ORD2`-predecessor conflicting with `α` (INV); let the retained current prefix
contain `P[0..κ]` with `κ ≥ p + 1`; and let `τ = P[e]` be the last tile of `P` in `α`.  Then:

1. (route) no seed cell is joined to `τ` in `Γ` with `g*` deleted — such a route would give,
   after cutting at its last seed vertex and splicing `P[e+1..]` (FL2), an earlier
   compatible h-successful path, contradicting INV;
2. (bridge) `g*` is an edge of `Γ` whose ends are disconnected in `Γ` without it: a bridge of
   the recorded graph `Γ` (not of the whole binding graph);
3. (orientation) every retained prefix through `τ` traverses `g*` in `P`'s direction, and its
   original has the same lowest `ℓ`-edge height and sign as `P`. -/
theorem recordedGamma_route_or_bridge (S : System 2 Label) (htemp : S.TemperatureOne) (h c : ℤ)
    (Rk : TileRank (GluePort Label)) (code : TypedPath 2 S.glue.interactionLaw → ℕ)
    (refs : List (Option (Reference S))) (O : ℕ → TypedPath 2 S.glue.interactionLaw)
    (P : TypedPath 2 S.glue.interactionLaw)
    (hseed : ∀ p t, S.seed p = some t → p 1 < h)
    (hrefs : ∀ R, some R ∈ refs → R.Valid S h)
    (hP : HSucc S h P) (hPc : Crosses c P) (hlastP : c < P.last.1 0)
    (hseedLeft : ∀ x t, S.seed x = some t → x 0 ≤ c)
    (hanchor : ∀ (r : ℕ) (R : Reference S), refs[r]? = some (some R) →
      R.parent.1 0 ≤ c ∧ R.path.head.1 0 ≤ c)
    (hOc : ∀ (r : ℕ) (R : Reference S), refs[r]? = some (some R) → Crosses c (O r))
    (horder : ∀ (r : ℕ) (R : Reference S), refs[r]? = some (some R) →
      SuccessfulOrder c Rk code (O r) P ∨ O r = P)
    (hlow : ∀ (r : ℕ) (R : Reference S), refs[r]? = some (some R) → ∀ k, GlueAt c R.path k →
      glueRow c (O r) ≤ (posAt R.path k) 1)
    (hpres : ∀ (r : ℕ) (R : Reference S), refs[r]? = some (some R) →
      ∃ k, k + 1 < R.path.nodes.length ∧
        posAt R.path k = posAt (O r) (glueIdx c (O r)) ∧
        posAt R.path (k + 1) = posAt (O r) (glueIdx c (O r) + 1))
    (hcompat : Configuration.Compatible (historyState S refs refs.length) (asm P.nodes))
    (hpred : ∀ Q, HSucc S h Q → SuccessfulOrder c Rk code Q P →
      Conflict (historyState S refs refs.length) Q.nodes)
    (n : ℕ) (Rn : Reference S) (hn : refs[n]? = some (some Rn)) (κ : ℕ)
    (hκ : glueIdx c P + 1 ≤ κ) (hκP : κ < P.nodes.length)
    (hret : P.nodes.take (κ + 1) <+: retainedAt S refs n)
    (e : ℕ) (he : e < P.nodes.length)
    (hτ : historyState S refs refs.length (P.nodes[e]).1 ≠ none)
    (hlastC : ∀ k (hk : k < P.nodes.length), e < k →
      historyState S refs refs.length (P.nodes[k]).1 = none) :
    (∀ z ∈ Configuration.support S.seed,
      ¬(dropEdge (recordedGraph S (historyWords S refs)) (lowestEdge c P).1
        (lowestEdge c P).2).Reachable z (P.nodes[e]).1) ∧
      ((recordedGraph S (historyWords S refs)).Adj (lowestEdge c P).1 (lowestEdge c P).2 ∧
        ¬(dropEdge (recordedGraph S (historyWords S refs)) (lowestEdge c P).1
          (lowestEdge c P).2).Reachable (lowestEdge c P).1 (lowestEdge c P).2) ∧
      ∀ (r : ℕ) (R : Reference S), refs[r]? = some (some R) →
        (P.nodes[e]).1 ∈ positions (retainedAt S refs r) →
        (∃ k, ∃ hk : k + 1 < (retainedAt S refs r).length,
          ((retainedAt S refs r)[k]'(by omega)).1 = (lowestEdge c P).1 ∧
            ((retainedAt S refs r)[k + 1]).1 = (lowestEdge c P).2) ∧
        glueRow c (O r) = glueRow c P ∧ eastKey c (O r) = eastKey c P := by
  classical
  set W := historyWords S refs with hW
  set g1 := (lowestEdge c P).1 with hg1
  set g2 := (lowestEdge c P).2 with hg2
  set τ := (P.nodes[e]).1 with hτdef
  obtain ⟨hgP, -⟩ := glueIdx_spec hPc
  have hp1 : glueIdx c P + 1 < P.nodes.length := hgP.1
  have hg1P : g1 = (P.nodes[glueIdx c P]'(by omega)).1 := posAt_eq P (by omega)
  have hg2P : g2 = (P.nodes[glueIdx c P + 1]).1 := posAt_eq P hp1
  have hgH : HorizontalAt (g1, g2) c (glueRow c P) := hgP.2
  have hchainW := historyWords_chain hrefs
  have hplacedW := historyWords_placed hrefs
  have hinvW := historyWords_inventory hrefs
  have hheadW := historyWords_head hrefs
  have hseedα : Configuration.IsSubconfiguration S.seed (historyState S refs refs.length) :=
    seed_le_historyState refs _
  have hαbelow := (referenceReplay_history S htemp h hseed refs hrefs refs.length).2.1
  obtain ⟨⟨parentP, hPanch⟩, -⟩ := id hP
  have hPvac : ∀ k (hk : k < P.nodes.length), (P.nodes[k]).1 ∉ Configuration.support S.seed := by
    intro k hk hmem
    exact hmem (hPanch.vacant _ (List.getElem_mem hk))
  have hcross := (recordedGamma_crossings S c Rk code refs O P hPc hseedLeft hanchor hOc horder
    hlow hpres).1
  have hnN : n < refs.length := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at hn
    cases hn
  have hretlen : κ + 1 ≤ (retainedAt S refs n).length := by
    have := hret.length_le; simp only [List.length_take] at this; omega
  have hretP : ∀ j (hj : j ≤ κ), (retainedAt S refs n)[j]'(by omega) = P.nodes[j]'(by omega) := by
    intro j hj
    rw [← hret.getElem (by simp; omega)]
    simp
  have heκ : κ ≤ e := by
    by_contra hlt
    have hplaced := retainedAt_placed refs hnN _
      (List.getElem_mem (show κ < (retainedAt S refs n).length by omega))
    rw [hretP κ le_rfl, hlastC κ hκP (by omega)] at hplaced
    cases hplaced
  have hb1 : glueIdx c P + 1 ≤ e := by omega
  have hτs : τ ∉ Configuration.support S.seed := hPvac e he
  -- the current anchored word
  have hwn : recordedWordAt S refs n = Rn.parent :: retainedAt S refs n := by
    rw [recordedWordAt_of_getElem? hn, retainedAt_of_getElem? hn]
  have hwnW : Rn.parent :: retainedAt S refs n ∈ W :=
    hwn ▸ mem_historyWords.mpr ⟨n, hnN, rfl⟩
  have hwnd : (positions (Rn.parent :: retainedAt S refs n)).Nodup :=
    hwn ▸ recordedWordAt_nodup hrefs hn
  have hRnparent : Rn.parent.1 ∈ Configuration.support S.seed := by
    intro hnone
    have := (hrefs Rn (List.mem_of_getElem? hn)).1.parent_occupied
    change S.seed Rn.parent.1 = some Rn.parent.2 at this
    rw [hnone] at this; cases this
  -- (1) no avoiding route
  have hroute : ∀ z ∈ Configuration.support S.seed,
      ¬(dropEdge (recordedGraph S W) g1 g2).Reachable z τ := by
    intro z hz hreach
    obtain ⟨wk⟩ := hreach
    let pw : (dropEdge (recordedGraph S W) g1 g2).Walk z τ := (wk.toPath : _)
    have hpath : pw.IsPath := (wk.toPath).2
    have hLc : pw.support.IsChain (dropEdge (recordedGraph S W) g1 g2).Adj :=
      pw.isChain_adj_support
    have hLnd : pw.support.Nodup := hpath.support_nodup
    have hLne : pw.support ≠ [] := pw.support_ne_nil
    have hLh : pw.support.head hLne = z := pw.head_support
    have hLl : pw.support.getLast hLne = τ := pw.getLast_support
    obtain ⟨i, z', T, hd, hz', hT, hTs⟩ := exists_cut (fun v => v ∈ Configuration.support S.seed)
      pw.support ⟨z, by have := List.head_mem hLne; rwa [hLh] at this, hz⟩
      (fun hL => by rw [hLl]; exact hτs)
    have hc' : (z' :: T).IsChain (dropEdge (recordedGraph S W) g1 g2).Adj := by
      rw [← hd]; exact hLc.drop i
    have hcΓ : (z' :: T).IsChain (recordedGraph S W).Adj :=
      hc'.imp fun _ _ hh => ((dropEdge_adj _ _ _).mp hh).1
    have hTnd : T.Nodup := by
      have := hLnd.sublist (List.drop_sublist i _)
      rw [hd] at this
      exact (List.nodup_cons.mp this).2
    have hτT : τ ∈ T := by
      have hne' : pw.support.drop i ≠ [] := by rw [hd]; exact List.cons_ne_nil _ _
      have h1 : (pw.support.drop i).getLast hne' = τ := by
        rw [List.getLast_drop hne']; exact hLl
      have hmem := List.getLast_mem hne'
      rw [h1, hd] at hmem
      rcases List.mem_cons.mp hmem with hh | hh
      · exact absurd (hh ▸ hz') hτs
      · exact hh
    obtain ⟨F, hFn, hFanch, hFα⟩ := route_path hchainW hplacedW hinvW hseedα P.head.2 hz' hT hTs
      hcΓ hTnd
    have hFlen : F.nodes.length = T.length := by rw [hFn, List.length_map]
    have hposF : ∀ k (hk : k < F.nodes.length), posAt F k = T[k]'(by omega) := by
      intro k hk
      rw [posAt_eq F hk]
      simp [hFn]
    obtain ⟨a, haT, hTa⟩ := List.mem_iff_getElem.mp hτT
    have ha : a < F.nodes.length := by omega
    have hcontact : (F.nodes[a]).1 = (P.nodes[e]).1 := by
      rw [← posAt_eq F ha, hposF a ha, hTa]
    have hFbelow : ∀ m ∈ F.nodes, m.1 1 < h := fun m hm => hαbelow _ _ (hFα m hm)
    have hlastF : ∀ k (hk : k < P.nodes.length), e < k →
        (P.nodes[k]).1 ∉ positions F.nodes := by
      intro k hk hek hmem
      obtain ⟨m, hm, hmk⟩ := mem_positions.mp hmem
      have := hFα m hm
      rw [hmk, hlastC k hk hek] at this
      cases this
    obtain ⟨-, hnode, Q, hQ, -, hQs, -, -, hQcomp⟩ :=
      retainedPrefix_splice S htemp h hFanch hFbelow _ hFα hP hcompat ha he hcontact hlastF
    have hTc : T.IsChain (dropEdge (recordedGraph S W) g1 g2).Adj := (List.isChain_cons.mp hc').2
    have hFlow : ∀ k, GlueAt c F k → glueRow c P ≤ (posAt F k) 1 := by
      intro k hk
      have hk1 := hk.1
      have hadj := hTc.getElem k (by omega)
      have hH := hk.2
      change HorizontalAt (posAt F k, posAt F (k + 1)) c ((posAt F k) 1) at hH
      rw [hposF k (by omega), hposF (k + 1) hk1] at hH
      rw [hposF k (by omega)]
      exact (hcross _ _ _ ((dropEdge_adj _ _ _).mp hadj).1 hH).1
    have homit : ∀ k, k < a →
        ¬((posAt F k, posAt F (k + 1)) = (posAt P (glueIdx c P), posAt P (glueIdx c P + 1)) ∨
          (posAt F k, posAt F (k + 1)) =
            (posAt P (glueIdx c P), posAt P (glueIdx c P + 1)).swap) := by
      intro k hka hcont
      have hadj := hTc.getElem k (by omega)
      rw [dropEdge_adj] at hadj
      apply hadj.2
      rw [← hposF k (by omega), ← hposF (k + 1) (by omega)]
      rcases hcont with hh | hh
      · simp only [Prod.mk.injEq] at hh
        rw [hh.1, hh.2]; rfl
      · simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hh
        rw [hh.1, hh.2]; exact Sym2.eq_swap
    have hhead : F.head.1 0 ≤ c := by
      have hT0 : 0 < T.length := List.length_pos_iff.mpr hT
      have e0 : F.head.1 = T[0] := by
        rw [TypedPath.head_eq_getElem, ← posAt_eq F (by omega), hposF 0 (by omega)]
      rw [e0]
      have hadj := hcΓ.getElem 0 (by simp; omega)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hadj
      exact anchor_left hrefs hanchor hadj hz' (hTs _ (List.getElem_mem _))
    have hord := (splice_earlier_of_omits (R := Rk) (code := code) hQ ha he hnode hPc hb1 hFlow
      homit hhead hlastP).2.2
    exact (conflict_iff_not_compatible Q.nodup _).mp (hpred Q hQs hord) hQcomp
  -- `P[p] = g1` is reached from the seed avoiding `g*` along the current word
  have hwn_get : ∀ j (hj : j ≤ κ),
      ((Rn.parent :: retainedAt S refs n)[j + 1]'(by simp; omega)).1 =
        (P.nodes[j]'(by omega)).1 := by
    intro j hj
    rw [List.getElem_cons_succ, hretP j hj]
  have hreach_g1 : (dropEdge (recordedGraph S W) g1 g2).Reachable Rn.parent.1 g1 := by
    have := word_reach (S := S) hwnW g1 g2 0 (glueIdx c P + 1) (by simp; omega) (Nat.zero_le _)
      (fun i hi _ hlt heq => by
        -- `g2 = P[p+1]` sits at word index `p + 2`, outside the first `p + 2` entries
        have hidx : ((Rn.parent :: retainedAt S refs n)[glueIdx c P + 2]'(by simp; omega)).1 =
            g2 := by rw [hwn_get (glueIdx c P + 1) hκ, hg2P]
        rcases (Sym2.mem_iff.mp (show g2 ∈ s(((Rn.parent :: retainedAt S refs n)[i]'(by omega)).1,
            ((Rn.parent :: retainedAt S refs n)[i + 1]).1) by
                rw [heq]; exact Sym2.mem_mk_right _ _))
          with hh | hh
        · have := word_pos_inj hwnd (by omega) (by simp; omega) (hh.symm.trans hidx.symm)
          omega
        · have := word_pos_inj hwnd (by omega) (by simp; omega) (hh.symm.trans hidx.symm)
          omega)
    rw [hwn_get (glueIdx c P) (by omega), ← hg1P] at this
    exact this
  refine ⟨hroute, ⟨?_, ?_⟩, ?_⟩
  -- (2) `g*` is an edge of `Γ` …
  · have hne : g1 ≠ g2 := by
      intro heq
      have := posAt_inj P (i := glueIdx c P) (j := glueIdx c P + 1) (by omega) hp1 heq
      omega
    refine recordedGraph_adj.mpr ⟨hne, Or.inl (Or.inr ⟨_, hwnW, ?_⟩)⟩
    refine wordEdge_iff.mpr ⟨glueIdx c P + 1, by simp; omega, ?_, ?_⟩
    · rw [hwn_get (glueIdx c P) (by omega), hg1P]
    · rw [hwn_get (glueIdx c P + 1) hκ, hg2P]
  -- … whose removal disconnects its ends (a bridge of `Γ`)
  · intro hgg
    have hτv : τ ∈ recordedVertices S W := by
      obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hτ
      rcases historyState_value_cases refs refs.length ht with hs | ⟨r, hr, hm⟩
      · exact absurd (by rw [Configuration.mem_support, hs]; simp) hτs
      · refine Or.inr ⟨recordedWordAt S refs r, mem_historyWords.mpr ⟨r, hr, rfl⟩, ?_⟩
        rcases hsome : refs[r]? with _ | _ | R
        · rw [retainedAt_eq_nil (by intro R; rw [hsome]; simp)] at hm; simp at hm
        · rw [retainedAt_eq_nil (by intro R; rw [hsome]; simp)] at hm; simp at hm
        · rw [recordedWordAt_of_getElem? hsome, positions_cons]
          rw [retainedAt_of_getElem? hsome] at hm
          exact List.mem_cons_of_mem _ (mem_positions.mpr ⟨_, hm, rfl⟩)
    have hΓ := recordedGraph_connected htemp W hheadW Rn.parent.1 (Or.inl hRnparent) τ hτv
    exact hroute _ hRnparent (reachable_dropEdge _ g1 g2 hgg hΓ)
  -- (3) orientation of every retained prefix through `τ`
  · intro r R hsome hτr
    have hrN : r < refs.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hsome
      cases hsome
    have hR := hrefs R (List.mem_of_getElem? hsome)
    have hwr : recordedWordAt S refs r = R.parent :: retainedAt S refs r := by
      rw [recordedWordAt_of_getElem? hsome, retainedAt_of_getElem? hsome]
    have hwrW : R.parent :: retainedAt S refs r ∈ W :=
      hwr ▸ mem_historyWords.mpr ⟨r, hrN, rfl⟩
    have hwrnd : (positions (R.parent :: retainedAt S refs r)).Nodup :=
      hwr ▸ recordedWordAt_nodup hrefs hsome
    have hRparent : R.parent.1 ∈ Configuration.support S.seed := by
      intro hnone
      have := hR.1.parent_occupied
      change S.seed R.parent.1 = some R.parent.2 at this
      rw [hnone] at this; cases this
    obtain ⟨m, hm, hmτ⟩ := mem_positions.mp hτr
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
    set w := R.parent :: retainedAt S refs r with hwdef
    have hwj : (w[j + 1]'(by simp [hwdef]; omega)).1 = τ := by
      simp only [hwdef, List.getElem_cons_succ]; exact hmτ
    have hw0 : (w[0]'(by simp [hwdef])).1 = R.parent.1 := by simp [hwdef]
    -- some edge of `w[0..j+1]` is `g*`
    have hex : ∃ i, ∃ hi : i + 1 < w.length, i < j + 1 ∧
        s((w[i]'(by omega)).1, (w[i + 1]).1) = s(g1, g2) := by
      by_contra hno
      push Not at hno
      have := word_reach (S := S) hwrW g1 g2 0 (j + 1) (by simp [hwdef]; omega) (Nat.zero_le _)
        (fun i hi _ hlt => hno i hi hlt)
      rw [hw0, hwj] at this
      exact hroute _ hRparent this
    obtain ⟨i, hi, hij, hieq⟩ := hex
    have huniq : ∀ i' (hi' : i' + 1 < w.length), s((w[i']'(by omega)).1, (w[i' + 1]).1) =
        s(g1, g2) → i' = i := fun i' hi' h' =>
      word_edge_unique hwrnd hi' hi (h'.trans hieq.symm)
    -- the direction is `P`'s
    have hfwd : (w[i]'(by omega)).1 = g1 ∧ (w[i + 1]).1 = g2 := by
      rcases Sym2.eq_iff.mp hieq with hh | ⟨hh1, hh2⟩
      · exact hh
      · exfalso
        have hgτ : (dropEdge (recordedGraph S W) g1 g2).Reachable g1 τ := by
          have := word_reach (S := S) hwrW g1 g2 (i + 1) (j + 1) (by simp [hwdef]; omega) (by omega)
            (fun i' hi' h1 h2 heq => by have := huniq i' hi' heq; omega)
          rw [hh2, hwj] at this
          exact this
        exact hroute _ hRnparent (hreach_g1.trans hgτ)
    have hi0 : i ≠ 0 := by
      rintro rfl
      have : (w[0]'(by simp [hwdef])).1 = g1 := hfwd.1
      rw [hw0, hg1P] at this
      exact hPvac _ (by omega) (this ▸ hRparent)
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have hi'F : i' + 1 < (retainedAt S refs r).length := by simp [hwdef] at hi; omega
    have hF1 : ((retainedAt S refs r)[i']'(by omega)).1 = g1 := by
      have := hfwd.1; simp only [hwdef, List.getElem_cons_succ] at this; exact this
    have hF2 : ((retainedAt S refs r)[i' + 1]).1 = g2 := by
      have := hfwd.2; simp only [hwdef, List.getElem_cons_succ] at this; exact this
    refine ⟨⟨i', hi'F, hF1, hF2⟩, ?_⟩
    -- the original `Oʳ` has lowest edge `g*` in `P`'s direction
    have hpreE : retainedAt S refs r <+: R.path.nodes := by
      rw [retainedAt_of_getElem? hsome]; exact retainedWord_prefix _ _
    have hE1 : posAt R.path i' = g1 := by
      rw [posAt_eq R.path (lt_of_lt_of_le (by omega) hpreE.length_le), ← hpreE.getElem (by omega)]
      exact hF1
    have hE2 : posAt R.path (i' + 1) = g2 := by
      rw [posAt_eq R.path (lt_of_lt_of_le hi'F hpreE.length_le), ← hpreE.getElem hi'F]
      exact hF2
    have hEν : HorizontalAt (posAt R.path i', posAt R.path (i' + 1)) c (glueRow c P) := by
      rw [hE1, hE2]; exact hgH
    have hEg : GlueAt c R.path i' :=
      ⟨lt_of_lt_of_le hi'F hpreE.length_le, horizontalAt_row hEν⟩
    have hOrow : glueRow c (O r) = glueRow c P := by
      refine le_antisymm ?_ (glueRow_le_of_order (hOc r R hsome) hPc (horder r R hsome))
      have := hlow r R hsome i' hEg
      have hrowE : (posAt R.path i') 1 = glueRow c P := hEν.1
      rw [hrowE] at this
      exact this
    obtain ⟨k', hk'1, hp1', hp2'⟩ := hpres r R hsome
    have hOH := (glueIdx_spec (hOc r R hsome)).1.2
    change HorizontalAt (posAt (O r) (glueIdx c (O r)), posAt (O r) (glueIdx c (O r) + 1)) c
      (glueRow c (O r)) at hOH
    rw [← hp1', ← hp2', hOrow] at hOH
    have hkk : i' = k' := edge_unique R.path hEg.1 hk'1 (horizontalAt_same_edge hEν hOH)
    subst hkk
    refine ⟨hOrow, ?_⟩
    rw [eastKey_eq, eastKey_eq P, ← hp1', ← hp2', hE1, hE2]
    rfl

/-! ## Non-vacuity -/

namespace FrameExample

/-- The fully glued tile: every face carries the glue `()`. -/
def fullTile : TileType 2 (GluePort Unit) := fun _ => some ()

/-- A second tile type: glued on every face except north. -/
def otherTile : TileType 2 (GluePort Unit) :=
  fun e => if e = (⟨1, AxisSign.positive⟩ : Direction 2) then none else some ()

theorem fullTile_ne_otherTile : fullTile ≠ otherTile := by
  intro h
  have := congrFun h ⟨1, AxisSign.positive⟩
  simp [fullTile, otherTile] at this

/-- The frame witness: planar, temperature one, glue `()` of strength one, inventory
`{fullTile, otherTile}`, singleton seed `fullTile` at the origin. -/
def sys : System 2 Unit where
  glue := ⟨fun _ => 1⟩
  tileSet := {fullTile, otherTile}
  seed := System.SingletonRoot.raw 0 fullTile
  temperature := 1
  temperature_pos := Nat.one_pos
  seed_finite := by rw [System.SingletonRoot.raw_support]; exact Set.finite_singleton 0
  seed_isAssembly := System.SingletonRoot.raw_isAssembly 0 fullTile
  seed_usesOnly := by
    intro p c hc
    by_cases hp : p = 0
    · subst hp
      rw [System.SingletonRoot.raw_root] at hc
      cases hc
      simp
    · rw [System.SingletonRoot.raw_of_ne fullTile hp] at hc
      cases hc
  seed_stable := stable_one_of_bindingConnected
    (System.SingletonRoot.raw_bindingConnected _ 0 fullTile)

theorem sys_temp : sys.TemperatureOne := rfl

/-- The point `(x, y)`. -/
abbrev q (x y : ℤ) : Position 2 := ![x, y]

theorem q_ext {x y x' y' : ℤ} (h : q x y = q x' y') : x = x' ∧ y = y' :=
  ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩

theorem full_step {a b : Position 2} (e : Direction 2) (h : Position.translate e.step b = a) :
    PositiveRouteStep sys.glue.interactionLaw (a, fullTile) (b, fullTile) :=
  ⟨e, h, by simp [bondStrength, sys, fullTile, GluePhysics.interactionLaw, GluePhysics.bond]⟩

theorem east (x y : ℤ) :
    PositiveRouteStep sys.glue.interactionLaw (q x y, fullTile) (q (x + 1) y, fullTile) :=
  full_step ⟨0, AxisSign.negative⟩ (by
    funext j; fin_cases j <;> simp [Position.translate, Direction.step, AxisSign.coefficient])

theorem north (x y : ℤ) :
    PositiveRouteStep sys.glue.interactionLaw (q x y, fullTile) (q x (y + 1), fullTile) :=
  full_step ⟨1, AxisSign.negative⟩ (by
    funext j; fin_cases j <;> simp [Position.translate, Direction.step, AxisSign.coefficient])

theorem west (x y : ℤ) :
    PositiveRouteStep sys.glue.interactionLaw (q (x + 1) y, fullTile) (q x y, fullTile) :=
  positiveRouteStep_symm (east x y)

theorem south (x y : ℤ) :
    PositiveRouteStep sys.glue.interactionLaw (q x (y + 1), fullTile) (q x y, fullTile) :=
  positiveRouteStep_symm (north x y)

theorem seed_q (x y : ℤ) : sys.seed (q x y) = if x = 0 ∧ y = 0 then some fullTile else none := by
  by_cases h : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := h
    have : q 0 0 = 0 := by funext j; fin_cases j <;> rfl
    rw [if_pos ⟨rfl, rfl⟩, this]
    exact System.SingletonRoot.raw_root 0 fullTile
  · rw [if_neg h]
    apply System.SingletonRoot.raw_of_ne
    intro h0
    apply h
    exact ⟨by simpa using congrFun h0 0, by simpa using congrFun h0 1⟩

/-- The seed node at the origin. -/
def seedNode : Node 2 (GluePort Unit) := (q 0 0, fullTile)

theorem seedNode_occupied : sys.seedState.1 seedNode.1 = some seedNode.2 := by
  change sys.seed (q 0 0) = some fullTile
  rw [seed_q]; simp

/-- A typed path of full tiles from a list of positions with full steps. -/
def fullPath (L : List (Position 2)) (hne : L ≠ []) (hnd : L.Nodup)
    (hc : (L.map fun v => (v, fullTile)).IsChain (PositiveRouteStep sys.glue.interactionLaw)) :
    TypedPath 2 sys.glue.interactionLaw where
  nodes := L.map fun v => (v, fullTile)
  ne_nil := by simpa using hne
  simple := ⟨by simpa [positions, Function.comp_def] using hnd, hc⟩

/-- `(1,0)`: the one-node full path east of the seed. -/
def pathE : TypedPath 2 sys.glue.interactionLaw := TypedPath.single (q 1 0, fullTile)

/-- `(1,0), (1,1)`: east of the seed, then north to height `1`. -/
def pathEN : TypedPath 2 sys.glue.interactionLaw :=
  fullPath [q 1 0, q 1 1] (by simp) (by simp)
    (List.IsChain.cons_cons (by simpa using north 1 0) (List.isChain_singleton _))

theorem vacant_of {x y : ℤ} (h : ¬(x = 0 ∧ y = 0)) :
    Configuration.Vacant sys.seedState.1 (q x y) := by
  change sys.seed (q x y) = none
  rw [seed_q, if_neg h]

theorem pathE_anchored : SeedAnchored sys seedNode pathE where
  parent_occupied := seedNode_occupied
  parent_step := by simpa [seedNode, pathE] using east 0 0
  inventory := by intro n hn; simp [pathE] at hn; subst hn; simp [sys]
  vacant := by intro n hn; simp [pathE] at hn; subst hn; exact vacant_of (by simp)

theorem pathEN_anchored : SeedAnchored sys seedNode pathEN where
  parent_occupied := seedNode_occupied
  parent_step := by simpa [seedNode, pathEN, fullPath, TypedPath.head] using east 0 0
  inventory := by
    intro n hn; simp [pathEN, fullPath] at hn
    rcases hn with rfl | rfl <;> simp [sys]
  vacant := by
    intro n hn; simp [pathEN, fullPath] at hn
    rcases hn with rfl | rfl <;> exact vacant_of (by simp)

/-- **GB1 is non-vacuous**: one active stage with the valid reference `(1,0)` below height
`1`; the history state after it is finitely produced from the seed and contains `(1,0)`. -/
example : ∃ β : sys.State,
    β.1 = historyState sys [some ⟨seedNode, pathE⟩] 1 ∧ sys.FiniteProduces sys.seedState β ∧
      historyState sys [some ⟨seedNode, pathE⟩] 1 (q 1 0) = some fullTile := by
  have hval : ∀ R, some R ∈ [some (⟨seedNode, pathE⟩ : Reference sys)] → R.Valid sys 1 := by
    intro R hR
    simp only [List.mem_singleton, Option.some.injEq] at hR
    subst hR
    exact ⟨pathE_anchored, by intro n hn; simp [pathE] at hn; subst hn; simp⟩
  have hseed : ∀ p t, sys.seed p = some t → p 1 < 1 := by
    intro p t hp
    have hp0 : p = q (p 0) (p 1) := by funext j; fin_cases j <;> rfl
    rw [hp0, seed_q] at hp
    split_ifs at hp with h0
    · omega
  obtain ⟨⟨β, hβ, hprod⟩, -, -, hret⟩ :=
    referenceReplay_history sys sys_temp 1 hseed _ hval 1
  refine ⟨β, hβ, hprod, ?_⟩
  have hF : retainedAt sys [some ⟨seedNode, pathE⟩] 0 = pathE.nodes := by
    rw [retainedAt_of_getElem? (R := ⟨seedNode, pathE⟩) rfl, historyState_zero]
    apply compatiblePrefix_eq_self
    intro n hn t ht
    have hv := pathE_anchored.vacant n hn
    change sys.seed n.1 = none at hv
    rw [hv] at ht
    cases ht
  exact hret 0 (by omega) (q 1 0, fullTile) (by rw [hF]; simp [pathE])

/-- **FL2 is non-vacuous**: the retained prefix `(1,0)` placed in the seed-plus-`(1,0)`
configuration, the h-successful `P = (1,0), (1,1)` at `h = 1` compatible with it, last
contact `b = 0`, `a = 0`. -/
example : ∃ Q : TypedPath 2 sys.glue.interactionLaw,
    HSucc sys 1 Q ∧ Q.nodes = pathEN.nodes ∧
      Configuration.Compatible (Configuration.place sys.seed (q 1 0) fullTile)
        (asm Q.nodes) := by
  have hP : HSucc sys 1 pathEN :=
    ⟨⟨seedNode, pathEN_anchored⟩, by simp [TypedPath.last, pathEN, fullPath],
      by intro n hn; simp [pathEN, fullPath] at hn; subst hn; simp⟩
  have hα : ∀ n ∈ pathE.nodes, Configuration.place sys.seed (q 1 0) fullTile n.1 = some n.2 := by
    intro n hn; simp [pathE] at hn; subst hn; exact Configuration.place_same _ _ _
  have hcompat : Configuration.Compatible (Configuration.place sys.seed (q 1 0) fullTile)
      (asm pathEN.nodes) := by
    intro p x y hx hy
    have hy' := mem_of_asm_eq_some hy
    simp [pathEN, fullPath] at hy'
    rcases hy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [Configuration.place_same] at hx; exact (Option.some.inj hx).symm
    · rw [Configuration.place_of_ne _ _ (by intro h; have := (q_ext h).2; omega), seed_q,
        if_neg (by simp)] at hx
      cases hx
  obtain ⟨-, -, Q, hQ, -, hQs, -, -, hQc⟩ :=
    retainedPrefix_splice sys sys_temp 1 pathE_anchored
      (by intro n hn; simp [pathE] at hn; subst hn; simp) _ hα hP hcompat
      (a := 0) (b := 0) (by simp [pathE]) (by simp [pathEN, fullPath]) rfl
      (by
        intro k hk hbk hmem
        have hk1 : k = 1 := by simp [pathEN, fullPath] at hk; omega
        subst hk1
        simp [pathEN, fullPath, pathE, positions] at hmem)
  refine ⟨Q, hQs, ?_, hQc⟩
  rw [hQ]; rfl

/-- **INV is non-vacuous** on the scale-one identity self-simulation of `T_N` (`h = 10`,
`c = 2`, a rank and an injective code from `MW17/Order`): for the first path `P` of the ORD2
enumeration of the (finite, nonempty) h-successful paths, every predecessor conflicts with
`K_∞` (there is none), and INV gives that `P`, if compatible, is the least compatible path. -/
example (N : ℕ) : ∃ R : TileRank (GluePort (Witness.FlippedL.Label.{0} N)),
    ∃ code : TypedPath 2 (Witness.FlippedL.system.{0} N).glue.interactionLaw → ℕ,
    ∃ P : TypedPath 2 (Witness.FlippedL.system.{0} N).glue.interactionLaw,
      HSucc (Witness.FlippedL.system.{0} N) (height (Blocks.scaleInt 1)) P ∧
      (∀ Q, HSucc (Witness.FlippedL.system.{0} N) (height (Blocks.scaleInt 1)) Q →
        SuccessfulOrder 2 R code Q P → Conflict (Witness.FlippedL.full.{0} N).1 Q.nodes) ∧
      (Configuration.Compatible (Witness.FlippedL.full.{0} N).1 (asm P.nodes) →
        ∀ Q, HSucc (Witness.FlippedL.system.{0} N) (height (Blocks.scaleInt 1)) Q →
          Configuration.Compatible (Witness.FlippedL.full.{0} N).1 (asm Q.nodes) →
            Q = P ∨ SuccessfulOrder 2 R code P Q) := by
  obtain ⟨R, hR⟩ := exists_tileRank (Witness.FlippedL.system.{0} N).tileSet
  have hfin := identity_hsucc_finite.{0} N
  obtain ⟨code, hcode⟩ := exists_injOn_nat hfin
  have hRinv : ∀ t ∈ (Witness.FlippedL.system.{0} N).tileSet, t ∈ R.inventory :=
    fun t ht => by rw [hR]; exact ht
  obtain ⟨n, e, he, hsurj, hord⟩ := successfulOrder_enumeration
    (Witness.FlippedL.system.{0} N) (height (Blocks.scaleInt 1)) 2 R hRinv code hcode hfin
  obtain ⟨P0, hP0, -⟩ := identity_exists_hsucc.{0} N
  obtain ⟨i0, -⟩ := hsurj P0 hP0
  have hn : 0 < n := Fin.pos i0
  have hpred : ∀ Q, HSucc (Witness.FlippedL.system.{0} N) (height (Blocks.scaleInt 1)) Q →
      SuccessfulOrder 2 R code Q (e ⟨0, hn⟩) → Conflict (Witness.FlippedL.full.{0} N).1
          Q.nodes := by
    intro Q hQ hlt
    obtain ⟨i, rfl⟩ := hsurj Q hQ
    exact absurd (Fin.lt_def.mp ((hord i ⟨0, hn⟩).mpr hlt)) (Nat.not_lt_zero _)
  exact ⟨R, code, e ⟨0, hn⟩, he _, hpred,
    (compatible_minimum_successfulOrder _ _ 2 R hRinv code hcode
      (Configuration.isSubconfiguration_refl _) (he _) hpred).2⟩

/-- `(0,1)`: north of the seed. -/
def pathN : TypedPath 2 sys.glue.interactionLaw := TypedPath.single (q 0 1, fullTile)

theorem pathN_anchored : SeedAnchored sys seedNode pathN where
  parent_occupied := seedNode_occupied
  parent_step := by simpa [seedNode, pathN] using north 0 0
  inventory := by intro n hn; simp [pathN] at hn; subst hn; simp [sys]
  vacant := by intro n hn; simp [pathN] at hn; subst hn; exact vacant_of (by simp)

/-- `(1,0), (1,1), (0,1)`: a seed-avoiding arc from east of the seed to north of it. -/
def pathArc : TypedPath 2 sys.glue.interactionLaw :=
  fullPath [q 1 0, q 1 1, q 0 1] (by simp) (by simp)
    (List.IsChain.cons_cons (by simpa using north 1 0)
      (List.IsChain.cons_cons (by simpa using west 0 1) (List.isChain_singleton _)))

/-- **C2.conn is non-vacuous**: `F = (0,1)` and `P = (1,0)` are seed-anchored; the arc
`E = (1,0), (1,1), (0,1)` agrees with `P` through `p = 0` and first meets `F` at `a = 2`.  The
connector set `σ ∪ F ∪ P[0..0]` is connected (proved, not assumed), and since `a ≥ p + 2` the
connector closes with the arc interior to a nondegenerate simple cycle. -/
example : ∃ C : LatticePath 2, C.head = q 0 1 ∧ C.last = q 1 0 ∧
    IsSimpleCycle (C.vertices ++
      (pathArc.segment 0 2 (by omega) (by simp [pathArc, fullPath])).toLatticePath.interior) := by
  have hEseed : ∀ n ∈ pathArc.nodes, sys.seed n.1 = none := by
    intro n hn
    simp [pathArc, fullPath] at hn
    rcases hn with rfl | rfl | rfl <;> rw [seed_q, if_neg (by simp)]
  obtain ⟨-, -, C, hCh, hCl, -, -, -, hcyc⟩ :=
    firstContact_connector sys sys_temp pathN_anchored pathE_anchored 0 (by simp [pathE])
      hEseed (by simp [pathArc, fullPath, pathE]) 2 (by omega) (by simp [pathArc, fullPath])
      (by simp [pathArc, fullPath, pathN, positions])
      (by
        intro k hk h0 h2 hmem
        have hk1 : k = 1 := by omega
        subst hk1
        simp [pathArc, fullPath, pathN, positions] at hmem)
  exact ⟨C, by rw [hCh]; rfl, by rw [hCl]; rfl, hcyc (by omega)⟩

/-- The mixed step `(1, 0) full → (2, 0) other` (the other tile's west face is glued). -/
theorem east_other :
    PositiveRouteStep sys.glue.interactionLaw (q 1 0, fullTile) (q 2 0, otherTile) := by
  refine ⟨⟨0, AxisSign.negative⟩, ?_, ?_⟩
  · funext j; fin_cases j <;> simp [Position.translate, Direction.step, AxisSign.coefficient]
  · simp [bondStrength, sys, fullTile, otherTile, GluePhysics.interactionLaw, GluePhysics.bond]

/-- `(1,0), (2,0)` of full tiles. -/
def pathEE : TypedPath 2 sys.glue.interactionLaw :=
  fullPath [q 1 0, q 2 0] (by simp) (by simp)
    (List.IsChain.cons_cons (by simpa using east 1 0) (List.isChain_singleton _))

theorem pathEE_anchored : SeedAnchored sys seedNode pathEE where
  parent_occupied := seedNode_occupied
  parent_step := by simpa [seedNode, pathEE, fullPath, TypedPath.head] using east 0 0
  inventory := by
    intro n hn; simp [pathEE, fullPath] at hn
    rcases hn with rfl | rfl <;> simp [sys]
  vacant := by
    intro n hn; simp [pathEE, fullPath] at hn
    rcases hn with rfl | rfl <;> exact vacant_of (by simp)

/-- `(1,0) full, (2,0) other`: a reference agreeing with `pathEE` through `κ = 0` and
conflicting with it at `(2,0)`. -/
def pathMixed : TypedPath 2 sys.glue.interactionLaw where
  nodes := [(q 1 0, fullTile), (q 2 0, otherTile)]
  ne_nil := by simp
  simple := ⟨by simp [positions], List.IsChain.cons_cons east_other (List.isChain_singleton _)⟩

/-- **FL1 is non-vacuous**: grow `P = (1,0), (2,0)` (full) from the seed to `α`; the
reference `E = (1,0) full, (2,0) other` agrees with `P` through `κ = 0` and conflicts with it;
`P` is compatible with `α ∪ asm(compatiblePrefix α E)`.  FL1 then gives `F ⊇ P[0..0]`,
`F ≠ E` and the old different tile at `E[|F|]`. -/
example : ∃ α : sys.State, sys.FiniteProduces sys.seedState α ∧
    pathEE.nodes.take 1 <+: retainedWord α.1 pathMixed ∧ retainedWord α.1 pathMixed ≠
        pathMixed.nodes := by
  obtain ⟨α, -, hprod, hplaced, -⟩ := anchored_placementRun sys sys_temp pathEE_anchored
  have hconf : ¬Configuration.Compatible (asm pathMixed.nodes) (asm pathEE.nodes) := by
    intro hc
    have h1 : asm pathMixed.nodes (q 2 0) = some otherTile :=
      asm_of_mem pathMixed.nodup (n := (q 2 0, otherTile)) (by simp [pathMixed])
    have h2 : asm pathEE.nodes (q 2 0) = some fullTile :=
      asm_of_mem pathEE.nodup (n := (q 2 0, fullTile)) (by simp [pathEE, fullPath])
    exact fullTile_ne_otherTile (hc _ _ _ h1 h2).symm
  have hcompat : Configuration.Compatible (extendBy α.1 pathMixed) (asm pathEE.nodes) :=
    fun p x y hx hy => Configuration.value_unique hx
      (le_extendBy _ _ _ _ (hplaced _ (mem_of_asm_eq_some hy)))
  obtain ⟨hi, hne, -⟩ := retainedOriginal_firstConflict α.1 pathEE pathMixed 0
    (by simp [pathMixed, pathEE, fullPath]) hconf hcompat
  exact ⟨α, hprod, hi, hne⟩

/-- **GB3 is non-vacuous**: after one active stage placing `(1,0)` (full), the new
seed-avoiding reference `(1,0) other` is stopped at once (`|F| = 0 < 1`), and GB3 finds the
old tile and its earlier retained prefix. -/
example : ∃ t, historyState sys [some ⟨seedNode, pathE⟩] 1 (q 1 0) = some t ∧
    t ≠ otherTile ∧ ∃ r < 1, (q 1 0, t) ∈ retainedAt sys [some ⟨seedNode, pathE⟩] r := by
  have hvacE : ∀ n ∈ (TypedPath.single (law := sys.glue.interactionLaw)
      (q 1 0, otherTile)).nodes, sys.seed n.1 = none := by
    intro n hn; simp at hn; subst hn; rw [seed_q, if_neg (by simp)]
  have hF : retainedAt sys [some ⟨seedNode, pathE⟩] 0 = pathE.nodes := by
    rw [retainedAt_of_getElem? (R := ⟨seedNode, pathE⟩) rfl, historyState_zero]
    apply compatiblePrefix_eq_self
    intro n hn t ht
    have hv := pathE_anchored.vacant n hn
    change sys.seed n.1 = none at hv
    rw [hv] at ht
    cases ht
  have h10 : historyState sys [some ⟨seedNode, pathE⟩] 1 (q 1 0) = some fullTile :=
    retainedAt_placed (r := 0) _ (by omega) (q 1 0, fullTile) (by rw [hF]; simp [pathE])
  have hproper : (retainedWord (historyState sys [some ⟨seedNode, pathE⟩] 1)
      (TypedPath.single (law := sys.glue.interactionLaw) (q 1 0, otherTile))).length <
      (TypedPath.single (law := sys.glue.interactionLaw) (q 1 0, otherTile)).nodes.length := by
    by_contra hge
    have hpre := retainedWord_prefix (historyState sys [some ⟨seedNode, pathE⟩] 1)
      (TypedPath.single (law := sys.glue.interactionLaw) (q 1 0, otherTile))
    have heq := hpre.eq_of_length (le_antisymm hpre.length_le (by omega))
    have hag := compatiblePrefix_agrees (historyState sys [some ⟨seedNode, pathE⟩] 1)
      (TypedPath.single (law := sys.glue.interactionLaw) (q 1 0, otherTile)).nodes
      (q 1 0, otherTile) (by unfold retainedWord at heq; rw [heq]; simp)
    exact fullTile_ne_otherTile (hag fullTile h10)
  obtain ⟨-, t, ht, hne, -, r, hr, hm, -⟩ := referenceReplay_oldConflict _ 1 _ hvacE hproper
  have hlen : (retainedWord (historyState sys [some ⟨seedNode, pathE⟩] 1)
      (TypedPath.single (law := sys.glue.interactionLaw) (q 1 0, otherTile))).length = 0 := by
    simpa using hproper
  simp only [hlen, List.getElem_cons_zero] at ht hne hm
  exact ⟨t, ht, hne, r, hr, hm⟩

/-- `(0,-1), (1,-1), (1,0), (1,1)`: south of the seed, east across the column `c = 0` at
row `-1`, then north to height `1`. -/
def pathC : TypedPath 2 sys.glue.interactionLaw :=
  fullPath [q 0 (-1), q 1 (-1), q 1 0, q 1 1] (by simp) (by simp)
    (List.IsChain.cons_cons (by simpa using east 0 (-1))
      (List.IsChain.cons_cons (by simpa using north 1 (-1))
        (List.IsChain.cons_cons (by simpa using north 1 0) (List.isChain_singleton _))))

theorem pathC_anchored : SeedAnchored sys seedNode pathC where
  parent_occupied := seedNode_occupied
  parent_step := by simpa [seedNode, pathC, fullPath, TypedPath.head] using south 0 (-1)
  inventory := by
    intro n hn; simp [pathC, fullPath] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> simp [sys]
  vacant := by
    intro n hn; simp [pathC, fullPath] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> exact vacant_of (by simp)

theorem pathC_crosses : Crosses 0 pathC := by
  refine ⟨0, by simp [pathC, fullPath], ?_⟩
  rw [nodeAt_eq pathC (by simp [pathC, fullPath]), nodeAt_eq pathC (by simp [pathC, fullPath])]
  simp [pathC, fullPath, HorizontalAt]

/-- **FL3 is non-vacuous**: the history with one active stage replaying `pathC` itself (its
own original), at column `c = 0`: every hypothesis holds (seed and anchor left of `ℓ`, the
original crosses and is processed no later than `P = pathC`, no lower reference crossing,
preserved lowest edge), so FL3 (1) bounds every crossing of the actual recorded graph. -/
example : ∀ x y r,
    (recordedGraph sys (historyWords sys [some ⟨seedNode, pathC⟩])).Adj x y →
      HorizontalAt (x, y) 0 r → glueRow 0 pathC ≤ r ∧
        (r = glueRow 0 pathC → (x, y) = lowestEdge 0 pathC ∨ (x, y) =
            (lowestEdge 0 pathC).swap) := by
  obtain ⟨Rk, -⟩ := exists_tileRank sys.tileSet
  refine (recordedGamma_crossings sys 0 Rk (fun _ => 0) [some ⟨seedNode, pathC⟩]
    (fun _ => pathC) pathC pathC_crosses ?_ ?_ ?_ ?_ ?_ ?_).1
  · intro x t hx
    have hx0 : x = q (x 0) (x 1) := by funext j; fin_cases j <;> rfl
    rw [hx0, seed_q] at hx
    split_ifs at hx with h0
    · omega
  · intro r R hR
    have hr : r = 0 := by
      by_contra hne
      rw [List.getElem?_eq_none (by simp; omega)] at hR; cases hR
    subst hr
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hR
    subst hR
    exact ⟨by simp [seedNode], by simp [pathC, fullPath, TypedPath.head]⟩
  · intro _ _ _; exact pathC_crosses
  · intro _ _ _; exact Or.inr rfl
  · intro r R hR k hk
    have hr : r = 0 := by
      by_contra hne
      rw [List.getElem?_eq_none (by simp; omega)] at hR; cases hR
    subst hr
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hR
    subst hR
    exact (glueIdx_spec pathC_crosses).2 k hk
  · intro r R hR
    have hr : r = 0 := by
      by_contra hne
      rw [List.getElem?_eq_none (by simp; omega)] at hR; cases hR
    subst hr
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hR
    subst hR
    exact ⟨_, (glueIdx_spec pathC_crosses).1.1, rfl, rfl⟩

theorem pathC_glueIdx : glueIdx 0 pathC = 0 := by
  have hg := (glueIdx_spec pathC_crosses).1
  generalize glueIdx 0 pathC = k at hg
  rcases k with _ | _ | _ | k
  · rfl
  all_goals exfalso; obtain ⟨hk, hH⟩ := hg
  all_goals simp only [pathC, fullPath, List.length_map, List.length_cons,
    List.length_nil] at hk
  all_goals first
    | omega
    | (rw [nodeAt_eq pathC (by simp [pathC, fullPath]),
          nodeAt_eq pathC (by simp [pathC, fullPath])] at hH
       simp [pathC, fullPath, HorizontalAt] at hH)

/-- `(-1,-1), (0,-1), (1,-1), (1,0), (1,1)`: a different path with the same typed post-`ℓ`
suffix as `pathC` (its lowest `ℓ`-edge is at index `1`). -/
def pathC' : TypedPath 2 sys.glue.interactionLaw :=
  fullPath [q (-1) (-1), q 0 (-1), q 1 (-1), q 1 0, q 1 1] (by simp) (by simp)
    (List.IsChain.cons_cons (by simpa using east (-1) (-1))
      (List.IsChain.cons_cons (by simpa using east 0 (-1))
        (List.IsChain.cons_cons (by simpa using north 1 (-1))
          (List.IsChain.cons_cons (by simpa using north 1 0) (List.isChain_singleton _)))))

theorem pathC'_crosses : Crosses 0 pathC' := by
  refine ⟨1, by simp [pathC', fullPath], ?_⟩
  rw [nodeAt_eq pathC' (by simp [pathC', fullPath]), nodeAt_eq pathC' (by simp [pathC', fullPath])]
  simp [pathC', fullPath, HorizontalAt]

theorem pathC'_glueIdx : glueIdx 0 pathC' = 1 := by
  have hg := (glueIdx_spec pathC'_crosses).1
  generalize glueIdx 0 pathC' = k at hg
  rcases k with _ | _ | _ | _ | k
  · exfalso; obtain ⟨hk, hH⟩ := hg
    rw [nodeAt_eq pathC' (by simp [pathC', fullPath]),
      nodeAt_eq pathC' (by simp [pathC', fullPath])] at hH
    simp [pathC', fullPath, HorizontalAt] at hH
  · rfl
  all_goals exfalso; obtain ⟨hk, hH⟩ := hg
  all_goals simp only [pathC', fullPath, List.length_map, List.length_cons,
    List.length_nil] at hk
  all_goals first
    | omega
    | (rw [nodeAt_eq pathC' (by simp [pathC', fullPath]),
          nodeAt_eq pathC' (by simp [pathC', fullPath])] at hH
       simp [pathC', fullPath, HorizontalAt] at hH)

/-- The configuration holding `pathC[0..1]` with its own tiles and a different tile at
`(1,0)`. -/
def alphaC : RawAssembly 2 (GluePort Unit) :=
  Configuration.place (Configuration.place (Configuration.place Configuration.empty
    (q 0 (-1)) fullTile) (q 1 (-1)) fullTile) (q 1 0) otherTile

/-- **C3.eq is non-vacuous**: `alphaC` conflicts with the old `pathC` (at `(1,0)`), contains
`pathC` through both endpoints of its lowest `ℓ`-edge, and the different path `pathC'` has the
literally equal typed post-`ℓ` suffix; C3.eq transfers the conflict to `pathC'`. -/
example : Conflict alphaC pathC'.nodes := by
  have hconf : Conflict alphaC pathC.nodes := by
    refine ⟨(q 1 0, fullTile), by simp [pathC, fullPath], otherTile, ?_,
      fullTile_ne_otherTile.symm⟩
    simp [alphaC, Configuration.place_same]
  have hincl : ∀ k (hk : k < pathC.nodes.length), k ≤ glueIdx 0 pathC + 1 →
      alphaC (pathC.nodes[k]).1 = some (pathC.nodes[k]).2 := by
    intro k hk hle
    rw [pathC_glueIdx] at hle
    rcases k with _ | _ | k
    · simp only [pathC, fullPath, List.map_cons, List.getElem_cons_zero, alphaC]
      rw [Configuration.place_of_ne _ _ (by intro h; have := (q_ext h).2; omega),
        Configuration.place_of_ne _ _ (by intro h; have := (q_ext h).1; omega),
        Configuration.place_same]
    · simp only [pathC, fullPath, List.map_cons, List.getElem_cons_succ,
        List.getElem_cons_zero, alphaC]
      rw [Configuration.place_of_ne _ _ (by intro h; have := (q_ext h).2; omega),
        Configuration.place_same]
    · omega
  have hsuf : postSuffix 0 pathC = postSuffix 0 pathC' := by
    rw [postSuffix_eq pathC_crosses, postSuffix_eq pathC'_crosses, pathC_glueIdx,
      pathC'_glueIdx]
    simp [pathC, pathC', fullPath]
  obtain ⟨_, _, _, _, _, h⟩ :=
    equalSuffix_conflict 0 alphaC pathC pathC' pathC_crosses hconf hincl hsuf
  exact h

end FrameExample

end MW17
end Tile
