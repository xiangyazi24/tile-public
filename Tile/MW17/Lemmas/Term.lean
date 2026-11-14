/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.Alive
import Tile.MW17.Lemmas.ActivationRecord
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# TERM2 and TERM1

* `Proofs.term2_no_low_terminal` (TERM2): a producible terminal simulator state has a tile at height
  `≥ h = 10m`.  Its image is a terminal producible `T_N` state (`terminal_sound`), which contains
  every cell of the flipped L (`terminal_full_all`), in particular `(N + 1, 10)`; that block
  decodes, so it is occupied (`empty_undefined`), and its cells have `y ≥ 10m`.
* `Proofs.term1_terminal_extension_low` (TERM1): a blocking `α` (no tile at height `h`, conflicting with
  every h-successful path) has a terminal extension `β` below `h`.  Take any terminal extension
  `β ⊇ α` (`exists_terminalExtension`).  The seed lies below `2m` (`seed_low`, clean mapping and
  seed normalisation).  If `β` had a tile at height `≥ h`, a simple positive route of `β`-tiles
  from a seed tile to it (`seed_path_in`), cut at its first tile of height `≥ h`, is an
  h-successful path (steps change `y` by at most one, so that tile has height exactly `h`);
  its tiles agree with `β ⊇ α`, so it does not conflict with `α`.
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v

/-! ## 1. Terminal `T_N` states contain the whole flipped L -/

namespace FlippedL

variable (N : ℕ)

theorem lval_north {n : ℕ} (hn : N + 1 ≤ n) : lval.{u} N n north = some (glue.{u} N (N + 1)) := by
  unfold lval
  rw [if_neg (by omega), if_neg (by omega)]
  by_cases h : n = N + 1
  · rw [if_pos h]
    simp [cornerTile]
  · rw [if_neg h]
    simp [columnTile]

theorem lval_south_succ {n : ℕ} (hn : N + 1 ≤ n) :
    lval.{u} N (n + 1) south = some (glue.{u} N (N + 1)) := by
  unfold lval
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  simp [columnTile]

/-- Consecutive cells of the flipped L are joined by a positive step. -/
theorem step_lval_all (n : ℕ) :
    PositiveRouteStep (system.{u} N).glue.interactionLaw (lpos N n, lval.{u} N n)
      (lpos N (n + 1), lval.{u} N (n + 1)) := by
  by_cases hn : n ≤ N
  · exact step_lval N hn
  · refine routeStep N south (glue.{u} N (N + 1)) ?_ (lval_south_succ N (by omega)) ?_
    · show Position.translate south.step (lpos N (n + 1)) = lpos N n
      apply pos_ext
      · simp only [Position.translate_apply, south_step_zero, zero_add]
        rcases lpos_coords N (n + 1) with ⟨a, _, _⟩ | ⟨_, b, _⟩
        · omega
        · rw [b]
          rcases lpos_coords N n with ⟨_, b', _⟩ | ⟨_, b', _⟩
          · rw [b']
            omega
          · rw [b']
      · simp only [Position.translate_apply, south_step_one]
        rcases lpos_coords N (n + 1) with ⟨a, _, _⟩ | ⟨_, _, c⟩
        · omega
        · rw [c]
          rcases lpos_coords N n with ⟨_, _, c'⟩ | ⟨_, _, c'⟩
          · rw [c']
            push_cast
            omega
          · rw [c']
            push_cast
            ring
    · rw [south_opposite]
      exact lval_north N (by omega)

/-- **A terminal producible `T_N` state contains every cell of the flipped L.** -/
theorem terminal_full_all {τ : (system.{u} N).State} (hτ : (system.{u} N).Producible τ)
    (hterm : (system.{u} N).Terminal τ) : ∀ n, τ.1 (lpos N n) ≠ none
  | 0 => terminal_full N hτ hterm 0 (Nat.zero_le _)
  | j + 1 => by
      intro hv
      obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp (terminal_full_all hτ hterm j)
      obtain rfl := value_eq_lval N hτ ht
      have hatt := System.CanAttach.of_positiveRouteStep (system.{u} N) rfl τ
        (parent := (lpos N j, lval.{u} N j)) (child := (lpos N (j + 1), lval.{u} N (j + 1)))
        ht (lval_mem N (j + 1)) hv (step_lval_all N j)
      exact ((system.{u} N).terminal_iff_no_canAttach τ).mp hterm _ _ hatt

end FlippedL

/-! ## 2. Seed routes inside a producible state; the seed lies low -/

section Routes

variable {Label : Type v} [DecidableEq Label]

/-- `seed_path`, also recording that the route consists of tiles of `α`. -/
theorem seed_path_in (S : System 2 Label) (htemp : S.TemperatureOne) {α : S.State}
    (hα : S.Producible α) {p : Pos} (hp : α.1 p ≠ none) (hps : S.seed p = none) :
    ∃ (root : PTile Label) (H : List (PTile Label)), S.seed root.1 = some root.2 ∧
      PositiveLabeledPath S.glue.interactionLaw root H ∧ (H.map Prod.fst).Nodup ∧
      (∀ n ∈ H, n.2 ∈ S.tileSet) ∧ (∀ n ∈ H, S.seed n.1 = none) ∧
      (∀ n ∈ H, α.1 n.1 = some n.2) ∧ ∃ n ∈ H, n.1 = p := by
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
  refine ⟨root, H, h1, h2, hndL.sublist (h3.map _), ?_, h4, ?_, ?_⟩
  · intro n hn
    obtain ⟨hs, he⟩ := hmemL n (h3.subset hn)
    rw [he]
    exact α.2.1 _ _ (tA_spec (hocc _ hs))
  · intro n hn
    obtain ⟨hs, he⟩ := hmemL n (h3.subset hn)
    rw [he]
    exact tA_spec (hocc _ hs)
  · rw [hlast] at h5
    rcases lastN_mem_or root H with h | h
    · exfalso
      rw [h] at h5
      rw [h5] at h1
      rw [hps] at h1
      cases h1
    · exact ⟨_, h, by rw [h5]⟩

omit [DecidableEq Label] in
theorem tl_take {H : List (PTile Label)} {j k : ℕ} (hjk : j < k) (hj : j < H.length) :
    tl (H.take k) j = tl H j := by
  rw [tl_eq (by simp; omega), tl_eq hj]
  simp [List.getElem_take]

variable {S : System 2 Label} {N : ℕ} {m : ℕ+}
  {R : Representation 2 2 m (TileType 2 (GluePort Label))
    (TileType 2 (GluePort (FlippedL.Label.{u} N)))}
  (hcore : Simulation.ProductionCore R (SliceEmbedding.sameDimension 2) S
    (FlippedL.system.{u} N))

include hcore

/-- **The seed lies low**: seed tiles are in block rows `≤ 1`, so below `y = 2m`. -/
theorem seed_low {c : Pos} (hc : S.seed c ≠ none) : c 1 < 2 * scaleInt m := by
  have hrow : blockIndex m c 1 ≤ 1 := by
    have hocc : OccupiedBlock m S.seed (blockIndex m c) :=
      (occupiedBlock_iff_exists_physical S.seed _).mpr ⟨c, (mem_cells_iff m _ c).mpr rfl, hc⟩
    by_cases hb : blockIndex m c = Position.origin
    · rw [hb]
      simp only [Position.origin_apply]
      omega
    · obtain ⟨q, hq, hface⟩ := MapsCleanlyTo.nearRepresented_of_occupiedBlock
        (hcore.clean S.seedState S.seed_producible) hb hocc
      rw [SliceEmbedding.sameDimension_embed] at hface
      obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hq
      obtain ⟨n, hn, rfl⟩ := img_lt hcore S.seed_producible (seed_image_none hcore le_rfl)
        (q := q) (t := t) (by simpa using ht)
      obtain rfl : n = 0 := by omega
      rw [FlippedL.lpos_zero] at hface
      rcases hface with heq | ⟨e, he⟩
      · rw [heq]
        simp only [Position.origin_apply]
        omega
      · have h1 := congrFun he 1
        simp only [Position.translate_apply, Position.origin_apply] at h1
        rcases dir_cases e with rfl | rfl | rfl | rfl <;>
          simp only [east_step_one, west_step_one, north_step_one, south_step_one] at h1 <;>
          omega
  have := lt_of_blk_le (k := 1) hrow
  rw [mul_one] at this
  omega

end Routes

/-! ## 3. TERM2

The two headlines live in `MW17.Proofs` so that they can be compared by `type_of%` with the
stubs `MW17.term2_no_low_terminal` and `MW17.term1_terminal_extension_low` of `Theorems/`. -/

namespace Proofs

set_option linter.unusedVariables false in
/-- **TERM2.**  Under the fixed-target setup no producible terminal simulator assembly lies
entirely below height `h = 10m`. -/
theorem term2_no_low_terminal.{u', v'} {Label : Type v'} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u'} N))))
    (hEP : Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u'} N))
    (β : S.State) (hβ : S.Producible β) (hterm : S.Terminal β) :
    ∃ p ∈ β.1.support, hHeight m ≤ p 1 := by
  have hcore := hEP.productionCore
  obtain ⟨τ, hτ, hτterm, hτv⟩ := hEP.terminal_sound hβ hterm
  have hfull := FlippedL.terminal_full_all N hτ hτterm (N + 11)
  have hq : FlippedL.lpos N (N + 11) = ![(N : ℤ) + 1, 10] := by
    apply pos_ext
    · rcases FlippedL.lpos_coords N (N + 11) with ⟨a, _, _⟩ | ⟨_, b, _⟩
      · omega
      · rw [b]
        rfl
    · rcases FlippedL.lpos_coords N (N + 11) with ⟨a, _, _⟩ | ⟨_, _, c⟩
      · omega
      · rw [c, vec2_one]
        push_cast
        ring
  rw [hτv, hq] at hfull
  have hdec : R.decode (extract m β.1 ![(N : ℤ) + 1, 10]) ≠ none := by
    rw [Representation.represented_apply, SliceEmbedding.sameDimension_embed] at hfull
    simpa using hfull
  have hocc : OccupiedBlock m β.1 ![(N : ℤ) + 1, 10] := by
    by_contra h
    rw [extract_eq_empty_of_not_occupiedBlock h, empty_undefined hcore] at hdec
    exact hdec rfl
  obtain ⟨c, hc, hcβ⟩ := (occupiedBlock_iff_exists_physical β.1 _).mp hocc
  have hcb := congrFun ((mem_cells_iff m _ c).mp hc) 1
  rw [vec2_one] at hcb
  have := le_of_blk_ge (k := 10) (le_of_eq hcb.symm)
  refine ⟨c, hcβ, ?_⟩
  show 10 * scaleInt m ≤ c 1
  linarith

/-! ## 4. TERM1 -/

set_option linter.unusedVariables false in
/-- **TERM1.**  A producible assembly with no tile at height `h` that conflicts with every
h-successful path has a producible terminal extension with no tile at height `≥ h`. -/
theorem term1_terminal_extension_low.{u', v'} {Label : Type v'} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u'} N))))
    (hEP : Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u'} N))
    (α : S.State) (hα : S.Producible α)
    (hlow : ∀ p ∈ α.1.support, p 1 ≠ hHeight m)
    (hblock : ∀ P : List (PTile Label), HSuccessful S m P → ConflictsWith P α.1) :
    ∃ β : S.State, S.Producible β ∧ S.Terminal β ∧
      Tile.Configuration.IsSubconfiguration α.1 β.1 ∧ ∀ p ∈ β.1.support, p 1 < hHeight m := by
  classical
  have hcore := hEP.productionCore
  have hh : hHeight m = 10 * scaleInt m := rfl
  have hM := scaleInt_pos m
  obtain ⟨β, hαβ, hterm⟩ := S.exists_terminalExtension α
  have hβ : S.Producible β := System.Produces.trans S hα hαβ
  have hsub : Configuration.IsSubconfiguration α.1 β.1 :=
    System.Produces.isSubconfiguration S hαβ
  refine ⟨β, hβ, hterm, hsub, fun p hp => ?_⟩
  by_contra hge
  rw [not_lt] at hge
  have hps : S.seed p = none := by
    by_contra hc
    have := seed_low hcore hc
    omega
  obtain ⟨root, H, hroot, hch, hnd, hinv, hvac, hin, n0, hn0, hn0p⟩ :=
    seed_path_in S htemp hβ hp hps
  -- the first tile of the route at height `≥ h`
  have hex : ∃ i, i < H.length ∧ hHeight m ≤ ps H i 1 := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hn0
    refine ⟨i, hi, ?_⟩
    rw [ps, tl_eq hi, hn0p]
    exact hge
  have hspec := Nat.find_spec hex
  have hmin : ∀ j < Nat.find hex, ps H j 1 < hHeight m := by
    intro j hj
    have := Nat.find_min hex hj
    have hjl : j < H.length := by omega
    by_contra hc
    exact this ⟨hjl, not_lt.mp hc⟩
  generalize Nat.find hex = i at hspec hmin
  obtain ⟨hiH, hyi⟩ := hspec
  -- that tile has height exactly `h`
  have hroot_low : root.1 1 < 2 * scaleInt m := seed_low hcore (by rw [hroot]; simp)
  have hyeq : ps H i 1 = hHeight m := by
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · have hstep : PositiveRouteStep S.glue.interactionLaw root (tl H 0) := by
        cases H with
        | nil => simp at hiH
        | cons a rest =>
            cases hch with
            | cons hs _ => exact hs
      have hy0 : hHeight m ≤ (tl H 0).1 1 := hyi
      rcases adj_coords hstep with h1 | h1 | h1 | h1 <;>
        · show (tl H 0).1 1 = _
          omega
    · have hstep := plp_step hch (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at hstep
      have hprev := hmin (i - 1) (by omega)
      rcases adj_coords hstep with h1 | h1 | h1 | h1 <;>
        · show (tl H i).1 1 = _
          have : (tl H (i - 1)).1 1 < hHeight m := hprev
          have : hHeight m ≤ (tl H i).1 1 := hyi
          omega
  -- the cut route is h-successful
  set P := H.take (i + 1) with hP
  have hPlen : P.length = i + 1 := by rw [hP, List.length_take]; omega
  have hPsub : P.Sublist H := List.take_sublist _ _
  have hPnd : (P.map Prod.fst).Nodup := hnd.sublist (hPsub.map _)
  have hPch : PositiveLabeledPath S.glue.interactionLaw root P := plp_take hch _
  have hHS : HSuccessful S m P := by
    refine ⟨⟨⟨fun j hj => plp_step hPch j hj, fun a b ha hb hab => ps_inj hPnd ha hb hab⟩,
      ?_, fun a ha => hvac a (hPsub.subset ha), ?_, fun a ha => hinv a (hPsub.subset ha)⟩, ?_⟩
    · intro h
      rw [h] at hPlen
      simp at hPlen
    · rcases hPc : P with _ | ⟨a, rest⟩
      · rw [hPc] at hPlen
        simp at hPlen
      · rw [hPc] at hPch
        cases hPch with
        | cons hs _ => exact ⟨root.1, root.2, hroot, hs⟩
    · intro j hj
      rw [hPlen] at hj
      have hpj : ps P j = ps H j := by
        show (tl P j).1 = (tl H j).1
        rw [hP, tl_take (by omega) (by omega)]
      rw [hpj, hPlen]
      constructor
      · intro hjy
        by_contra hne
        have := hmin j (by omega)
        omega
      · intro hji
        obtain rfl : j = i := by omega
        exact hyeq
  -- its tiles are tiles of `β ⊇ α`, so it does not conflict with `α`
  obtain ⟨a, ha, t, hαa, hne⟩ := hblock P hHS
  have h1 := hsub a.1 t hαa
  rw [hin a (hPsub.subset ha)] at h1
  exact hne (Option.some.inj h1).symm

end Proofs

end MW17

#print axioms MW17.FlippedL.terminal_full_all
#print axioms MW17.seed_low
#print axioms MW17.Proofs.term2_no_low_terminal
#print axioms MW17.Proofs.term1_terminal_extension_low
