/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.TNPrefix
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# Infrastructure for THEOREM M2: images, halo, transplant and the entry-datum count

Throughout, `S` is a planar system, `R` a block representation at scale `m` into the tile types
of the flipped-L system `T_N`, and `hcore` the production core (soundness, completeness, clean)
of `S` against `T_N` (`Simulation.ProductionCore`, a consequence of `EquivalentProductions`).

* `img_val`, `img_lt`, `img_occ_le`: the decoded image of a producible state is a `T_N`
  prefix (D1, `FlippedL.tinv_of_producible`, via soundness).
* `seed_image_none`: the seed decodes to nothing at `(j, 0)`, `j ≥ 1` (seed normalisation, via
  completeness at the `T_N` seed).  `empty_undefined`: the empty block decodes to nothing.
* `halo`: if `(j, 0)` is not decoded, every tile lies in a block of column `≤ j`, and in row `0`
  when its block column is `j`.
* `grow`, `replay_grow`: the configuration obtained by placing a list of tiles, and
  temperature-one replay of a positive labelled route onto a state.
* `IsEntry`, `cross`: an entry at column `k` (a finitely produced state `D` with block `(k, 0)`
  empty and a parent tile `P` at `(mk - 1, y)`, plus a positive route inside block `(k, 0)`
  whose growth decodes block `(k, 0)`).  Two entries with the same datum `(P, y)` at different
  columns `k, k' ≤ N + 1` contradict soundness: the route translated by `(m (k' - k), 0)` replays
  on the second state and makes block `(k', 0)` decode `lval k ≠ lval k'` (TRANSPLANT/CROSS).
* `card_le_of_entries`: if every column `2..N+1` has an entry, then `N ≤ |S.tileSet| * m`.
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v

/-! ## Growing a list of placements -/

section Grow

variable {d : ℕ} {P : Type*}

/-- Place the tiles of a list in order. -/
def grow (c : RawAssembly d P) : List (Position d × TileType d P) → RawAssembly d P
  | [] => c
  | n :: rest => grow (c.place n.1 n.2) rest

theorem grow_append (c : RawAssembly d P) (l1 l2 : List (Position d × TileType d P)) :
    grow c (l1 ++ l2) = grow (grow c l1) l2 := by
  induction l1 generalizing c with
  | nil => rfl
  | cons n rest ih => exact ih _

theorem grow_singleton (c : RawAssembly d P) (n : Position d × TileType d P) :
    grow c [n] = c.place n.1 n.2 := rfl

theorem grow_of_not_mem {c : RawAssembly d P} {l : List (Position d × TileType d P)}
    {p : Position d} (h : p ∉ l.map Prod.fst) : grow c l p = c p := by
  induction l generalizing c with
  | nil => rfl
  | cons n rest ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at h
      show grow (c.place n.1 n.2) rest p = c p
      rw [ih h.2, Configuration.place_of_ne c n.2 h.1]

theorem grow_of_mem {c : RawAssembly d P} {l : List (Position d × TileType d P)}
    (hl : (l.map Prod.fst).Nodup) {n : Position d × TileType d P} (hn : n ∈ l) :
    grow c l n.1 = some n.2 := by
  induction l generalizing c with
  | nil => cases hn
  | cons a rest ih =>
      rw [List.map_cons, List.nodup_cons] at hl
      show grow (c.place a.1 a.2) rest n.1 = some n.2
      rcases List.mem_cons.mp hn with rfl | hn
      · rw [grow_of_not_mem hl.1, Configuration.place_same]
      · exact ih hl.2 hn

end Grow

section Replay

variable {Label : Type v} [DecidableEq Label] (S : System 2 Label)

theorem fp_trans {a b c : S.State} (h1 : S.FiniteProduces a b) (h2 : S.FiniteProduces b c) :
    S.FiniteProduces a c :=
  Relation.ReflTransGen.trans h1 h2

/-- Temperature-one replay of a positive labelled route, with the exact resulting value. -/
theorem replay_grow (htemp : S.TemperatureOne) (current : S.State) (parent : PTile Label)
    (tail : List (PTile Label)) (hparent : current.1 parent.1 = some parent.2)
    (hchain : PositiveLabeledPath S.glue.interactionLaw parent tail)
    (hnodup : (tail.map Prod.fst).Nodup) (hinv : ∀ n ∈ tail, n.2 ∈ S.tileSet)
    (hvac : ∀ n ∈ tail, current.1 n.1 = none) :
    ∃ F : S.State, S.FiniteProduces current F ∧ F.1 = grow current.1 tail := by
  obtain ⟨F, hF, hpl, hoff⟩ :=
    System.replayPositivePath S htemp current parent tail hparent hchain hnodup hinv hvac
  refine ⟨F, hF, funext fun p => ?_⟩
  by_cases hp : p ∈ tail.map Prod.fst
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hp
    rw [hpl n hn, grow_of_mem hnodup hn]
  · rw [hoff p hp, grow_of_not_mem hp]

end Replay

/-! ## Images of producible states -/

section Image

variable {Label : Type v} [DecidableEq Label] {S : System 2 Label} {N : ℕ} {m : ℕ+}
  {R : Representation 2 2 m (TileType 2 (GluePort Label))
    (TileType 2 (GluePort (FlippedL.Label.{u} N)))}
  (hcore : Simulation.ProductionCore R (SliceEmbedding.sameDimension 2) S
    (FlippedL.system.{u} N))

include hcore

theorem img_sound {α : S.State} (hα : S.Producible α) :
    ∃ τ : (FlippedL.system.{u} N).State, (FlippedL.system.{u} N).Producible τ ∧
      ∀ q, τ.1 q = R.decode (extract m α.1 q) := by
  obtain ⟨τ, hτ, hτv⟩ := hcore.sound α hα
  refine ⟨τ, hτ, fun q => ?_⟩
  rw [hτv]
  rfl

/-- A decoded block at `(j, 0)` carries `lval N j`. -/
theorem img_val {α : S.State} (hα : S.Producible α) {j : ℕ}
    {t : TileType 2 (GluePort (FlippedL.Label.{u} N))}
    (h : R.decode (extract m α.1 (FlippedL.lpos N j)) = some t) :
    t = FlippedL.lval.{u} N j := by
  obtain ⟨τ, hτ, hτv⟩ := img_sound hcore hα
  exact FlippedL.value_eq_lval N hτ (by rw [hτv]; exact h)

/-- If `(j, 0)` is not decoded, every decoded cell lies strictly before `j` on `L`. -/
theorem img_lt {α : S.State} (hα : S.Producible α) {j : ℕ}
    (h : R.decode (extract m α.1 (FlippedL.lpos N j)) = none) {q : Pos}
    {t : TileType 2 (GluePort (FlippedL.Label.{u} N))}
    (hq : R.decode (extract m α.1 q) = some t) : ∃ n, n < j ∧ q = FlippedL.lpos N n := by
  obtain ⟨τ, hτ, hτv⟩ := img_sound hcore hα
  exact FlippedL.lt_of_vacant N hτ (by rw [hτv]; exact h) (by rw [hτv]; exact hq)

/-- Every decoded cell is a cell of `L`. -/
theorem img_lpos {α : S.State} (hα : S.Producible α) {q : Pos}
    {t : TileType 2 (GluePort (FlippedL.Label.{u} N))}
    (hq : R.decode (extract m α.1 q) = some t) : ∃ n, q = FlippedL.lpos N n := by
  obtain ⟨τ, hτ, hτv⟩ := img_sound hcore hα
  obtain ⟨n, hn, -, -⟩ := FlippedL.tinv_of_producible N hτ q t (by rw [hτv]; exact hq)
  exact ⟨n, hn⟩

/-- Decoded cells are downward closed along `L`. -/
theorem img_occ_le {α : S.State} (hα : S.Producible α) {n : ℕ}
    (hn : R.decode (extract m α.1 (FlippedL.lpos N n)) ≠ none) {i : ℕ} (hi : i ≤ n) :
    R.decode (extract m α.1 (FlippedL.lpos N i)) ≠ none := by
  obtain ⟨τ, hτ, hτv⟩ := img_sound hcore hα
  rw [← hτv] at hn ⊢
  exact FlippedL.occupied_of_le N hτ hn hi

omit [DecidableEq Label] hcore in
theorem lpos_ne_origin {j : ℕ} (hj : 1 ≤ j) : FlippedL.lpos N j ≠ Position.origin := by
  intro h
  rw [← FlippedL.lpos_zero N] at h
  have := FlippedL.lpos_injective N h
  omega

omit hcore in
theorem seedState_val_T : (FlippedL.system.{u} N).seedState.1 = FlippedL.seed.{u} N := rfl

/-- Completeness at the `T_N` seed. -/
theorem seed_preimage :
    ∃ α0 : S.State, S.Producible α0 ∧
      R.represented (SliceEmbedding.sameDimension 2) α0.1 = FlippedL.seed.{u} N := by
  obtain ⟨α0, h0, himg⟩ :=
    hcore.complete (FlippedL.system.{u} N).seedState (System.seed_producible _)
  exact ⟨α0, h0, himg⟩

/-- Seed normalisation: the seed of `S` decodes to nothing at `(j, 0)`, `j ≥ 1`. -/
theorem seed_image_none {j : ℕ} (hj : 1 ≤ j) :
    R.decode (extract m S.seed (FlippedL.lpos N j)) = none := by
  obtain ⟨α0, h0, himg⟩ := seed_preimage hcore
  have hsub : Configuration.IsSubconfiguration S.seed α0.1 :=
    System.Produces.isSubconfiguration S h0
  cases hval : R.decode (extract m S.seed (FlippedL.lpos N j)) with
  | none => rfl
  | some t =>
      exfalso
      have h1 := R.represented_mono (SliceEmbedding.sameDimension 2) hsub
        (FlippedL.lpos N j) t (by simpa using hval)
      rw [himg, FlippedL.seed, System.SingletonRoot.raw_of_ne _ (lpos_ne_origin hj)] at h1
      cases h1

/-- The empty block decodes to nothing. -/
theorem empty_undefined : R.EmptyUndefined := by
  obtain ⟨α0, h0, himg⟩ := seed_preimage hcore
  have hfinT : (R.represented (SliceEmbedding.sameDimension 2) α0.1).support.Finite := by
    rw [himg]
    exact (FlippedL.system.{u} N).seed_finite
  have hfin : α0.1.support.Finite :=
    finite_support_of_mapsCleanlyTo (hcore.clean α0 h0) hfinT
  haveI : Infinite (Geometry.Position 2) :=
    Infinite.of_injective (fun z : ℤ => (fun _ => z : Fin 2 → ℤ))
      (fun a b h => congrFun h 0)
  exact R.emptyUndefined_of_finite_supports _ α0.1 hfin hfinT

/-- **Halo.**  If `(j, 0)` is not decoded (`1 ≤ j ≤ N + 1`), every tile lies in a block of
column at most `j`, and in block row `0` when its block column is `j`. -/
theorem halo {α : S.State} (hα : S.Producible α) {j : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N + 1)
    (hnone : R.decode (extract m α.1 (FlippedL.lpos N j)) = none) {c : Pos}
    (hc : α.1 c ≠ none) :
    blockIndex m c 0 ≤ j ∧ (blockIndex m c 0 = j → blockIndex m c 1 = 0) := by
  have hocc : OccupiedBlock m α.1 (blockIndex m c) :=
    (occupiedBlock_iff_exists_physical α.1 _).mpr ⟨c, (mem_cells_iff m _ c).mpr rfl, hc⟩
  by_cases hb : blockIndex m c = Position.origin
  · rw [hb]
    simp only [Position.origin_apply]
    omega
  · obtain ⟨q, hq, hface⟩ :=
      MapsCleanlyTo.nearRepresented_of_occupiedBlock (hcore.clean α hα) hb hocc
    rw [SliceEmbedding.sameDimension_embed] at hface
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hq
    obtain ⟨n, hn, rfl⟩ := img_lt hcore hα hnone (q := q) (t := t) (by simpa using ht)
    have hq0 : FlippedL.lpos N n 0 = n := by
      rcases FlippedL.lpos_coords N n with ⟨_, b, _⟩ | ⟨a, _, _⟩
      · exact b
      · omega
    have hq1 : FlippedL.lpos N n 1 = 0 := by
      rcases FlippedL.lpos_coords N n with ⟨_, _, c⟩ | ⟨a, _, _⟩
      · exact c
      · omega
    rcases hface with heq | ⟨e, he⟩
    · rw [heq, hq0, hq1]
      omega
    · have h0 := congrFun he 0
      have h1 := congrFun he 1
      simp only [Position.translate_apply] at h0 h1
      rw [hq0] at h0
      rw [hq1] at h1
      rcases dir_cases e with rfl | rfl | rfl | rfl <;>
        simp only [east_step_zero, east_step_one, west_step_zero, west_step_one,
          north_step_zero, north_step_one, south_step_zero, south_step_one] at h0 h1 <;>
        omega

end Image

/-! ## Entries and the transplant/cross lemma -/

section Cross

variable {Label : Type v} [DecidableEq Label]

/-- An entry at column `k` with datum `(P, y)`: a finitely produced state `D` with block
`(k, 0)` empty and the tile `P` at `(mk - 1, y)`, and a positive labelled route from that tile,
lying inside block `(k, 0)`, whose growth on `D` decodes block `(k, 0)`. -/
def IsEntry (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m (TileType 2 (GluePort Label))
      (TileType 2 (GluePort (FlippedL.Label.{u} N))))
    (k : ℕ) (P : TileType 2 (GluePort Label)) (y : ℤ) : Prop :=
  ∃ (D : S.State) (seg : List (PTile Label)),
    S.FiniteProduces S.seedState D ∧
    D.1 ![scaleInt m * k - 1, y] = some P ∧
    (∀ c, blockIndex m c = FlippedL.lpos N k → D.1 c = none) ∧
    PositiveLabeledPath S.glue.interactionLaw (![scaleInt m * k - 1, y], P) seg ∧
    (seg.map Prod.fst).Nodup ∧ (∀ n ∈ seg, n.2 ∈ S.tileSet) ∧
    (∀ n ∈ seg, blockIndex m n.1 = FlippedL.lpos N k) ∧
    R.decode (extract m (grow D.1 seg) (FlippedL.lpos N k)) ≠ none

variable {S : System 2 Label} {N : ℕ} {m : ℕ+}
  {R : Representation 2 2 m (TileType 2 (GluePort Label))
    (TileType 2 (GluePort (FlippedL.Label.{u} N)))}
  (hcore : Simulation.ProductionCore R (SliceEmbedding.sameDimension 2) S
    (FlippedL.system.{u} N))

include hcore

/-- **CROSS.**  Two entries with the same datum at different columns `k, k' ≤ N + 1` are
impossible. -/
theorem cross (htemp : S.TemperatureOne) {k k' : ℕ} (hk : k ≤ N + 1) (hk' : k' ≤ N + 1)
    (hne : k ≠ k') {P : TileType 2 (GluePort Label)} {y : ℤ}
    (h1 : IsEntry S N m R k P y) (h2 : IsEntry S N m R k' P y) : False := by
  obtain ⟨D, seg, hD, hP, hemp, hch, hnd, hinv, hblk, hdec⟩ := h1
  obtain ⟨D', -, hD', hP', hemp', -, -, -, -, -⟩ := h2
  -- the donor decodes `lval k`
  obtain ⟨F, hF, hFv⟩ :=
    replay_grow S htemp D _ seg hP hch hnd hinv (fun n hn => hemp _ (hblk n hn))
  have hFprod : S.Producible F := Or.inl (fp_trans S hD hF)
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hdec
  have htk : t = FlippedL.lval.{u} N k := img_val hcore hFprod (by rw [hFv]; exact ht)
  -- translate the donor route to column `k'`
  obtain ⟨w, hw⟩ : ∃ w : Pos, w = ![(k' : ℤ) - k, 0] := ⟨_, rfl⟩
  have hpar : Position.translate (scaleVector m w) ![scaleInt m * k - 1, y] =
      ![scaleInt m * k' - 1, y] := by
    apply pos_ext
    · simp [hw, scaleVector]
      ring
    · simp [hw, scaleVector]
  have hlposT : FlippedL.lpos N k' = Position.translate w (FlippedL.lpos N k) := by
    rw [FlippedL.lpos_of_le N hk', FlippedL.lpos_of_le N hk]
    apply pos_ext <;> simp [hw]
  have hchT := hch.translate (scaleVector m w)
  dsimp only at hchT
  rw [hpar] at hchT
  have hblkT : ∀ n ∈ seg.map (fun n : PTile Label =>
      (Position.translate (scaleVector m w) n.1, n.2)),
      blockIndex m n.1 = FlippedL.lpos N k' := by
    intro n hn
    obtain ⟨n0, hn0, rfl⟩ := List.mem_map.mp hn
    rw [blockIndex_translate_scale, hblk n0 hn0, hlposT]
  have hmapT : (seg.map (fun n : PTile Label =>
      (Position.translate (scaleVector m w) n.1, n.2))).map Prod.fst =
      (seg.map Prod.fst).map (Position.translate (scaleVector m w)) := by
    simp [List.map_map, Function.comp_def]
  have hndT : ((seg.map (fun n : PTile Label =>
      (Position.translate (scaleVector m w) n.1, n.2))).map Prod.fst).Nodup := by
    rw [hmapT]
    exact hnd.map (Position.translate_injective _)
  obtain ⟨F', hF', hF'v⟩ := replay_grow S htemp D' _ _ hP' hchT hndT
    (by
      intro n hn
      obtain ⟨n0, hn0, rfl⟩ := List.mem_map.mp hn
      exact hinv n0 hn0)
    (fun n hn => hemp' _ (hblkT n hn))
  have hF'prod : S.Producible F' := Or.inl (fp_trans S hD' hF')
  -- the content of block `(k', 0)` after the transplant is the donor content
  have hext : extract m F'.1 (FlippedL.lpos N k') = extract m F.1 (FlippedL.lpos N k) := by
    rw [hlposT, ← extract_translate_scale m w (FlippedL.lpos N k) F.1]
    apply extract_eq_of_eq_on_cells
    intro p hp
    rw [mem_cells_iff] at hp
    obtain ⟨p0, rfl⟩ : ∃ p0, p = Position.translate (scaleVector m w) p0 :=
      ⟨_, (Position.translate_neg_left _ p).symm⟩
    rw [blockIndex_translate_scale] at hp
    have hb0 : blockIndex m p0 = FlippedL.lpos N k := Position.translate_injective w hp
    rw [Configuration.translate_apply, hF'v, hFv]
    by_cases hmem : p0 ∈ seg.map Prod.fst
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hmem
      rw [grow_of_mem hnd hn]
      exact grow_of_mem hndT (List.mem_map.mpr ⟨n, hn, rfl⟩)
    · have hmemT : Position.translate (scaleVector m w) p0 ∉
          (seg.map (fun n : PTile Label =>
            (Position.translate (scaleVector m w) n.1, n.2))).map Prod.fst := by
        rw [hmapT]
        intro h
        obtain ⟨c, hc, he⟩ := List.mem_map.mp h
        exact hmem (by rw [← Position.translate_injective _ he]; exact hc)
      rw [grow_of_not_mem hmemT, grow_of_not_mem hmem, hemp _ hb0,
        hemp' _ (by rw [blockIndex_translate_scale, hb0, ← hlposT])]
  have ht' : R.decode (extract m F'.1 (FlippedL.lpos N k')) = some t := by
    rw [hext, hFv]
    exact ht
  have htk' := img_val hcore hF'prod ht'
  exact hne (FlippedL.lval_injective N hk hk' (htk.symm.trans htk'))

/-- **Entry-datum pigeonhole.**  If every column `2..N+1` has an entry, then
`N ≤ |S.tileSet| * m`. -/
theorem card_le_of_entries (htemp : S.TemperatureOne)
    (hent : ∀ k, 2 ≤ k → k ≤ N + 1 → ∃ P y, P ∈ S.tileSet ∧ 0 ≤ y ∧ y < scaleInt m ∧
      IsEntry S N m R k P y) :
    N ≤ S.tileSet.card * (m : ℕ) := by
  classical
  choose! P y hP using hent
  have hcard := Finset.card_le_card_of_injOn (fun k => (P k, (y k).toNat))
    (s := Finset.Icc 2 (N + 1)) (t := S.tileSet ×ˢ Finset.range (m : ℕ))
    (by
      intro k hk
      rw [Finset.coe_Icc, Set.mem_Icc] at hk
      obtain ⟨h1, h2, h3, -⟩ := hP k hk.1 hk.2
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
      refine ⟨h1, ?_⟩
      simp only [scaleInt] at h3
      omega)
    (by
      intro k hk k' hk' heq
      rw [Finset.coe_Icc, Set.mem_Icc] at hk hk'
      simp only [Prod.mk.injEq] at heq
      by_contra hne
      have e1 := (hP k hk.1 hk.2).2.2.2
      have e2 := (hP k' hk'.1 hk'.2).2.2.2
      have hy : y k' = y k := by
        have a1 := (hP k hk.1 hk.2).2.1
        have a2 := (hP k' hk'.1 hk'.2).2.1
        have := heq.2
        omega
      rw [← heq.1, hy] at e2
      exact cross hcore htemp hk.2 hk'.2 hne e1 e2)
  simp only [Nat.card_Icc, Finset.card_product, Finset.card_range] at hcard
  omega

end Cross

end MW17

#print axioms MW17.img_val
#print axioms MW17.seed_image_none
#print axioms MW17.empty_undefined
#print axioms MW17.halo
#print axioms MW17.replay_grow
#print axioms MW17.cross
#print axioms MW17.card_le_of_entries
