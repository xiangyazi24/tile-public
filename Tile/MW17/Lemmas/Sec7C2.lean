/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.Sec7C1
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# Section 7 reduction, part C2: the old-part approximation and the two invariants

For the Section 7 system `sys7 S H w`, every producible state `a` satisfies
* `RayStruct H a` (ray tiles come in columns rooted east of an `H'`), and
* `OldApprox S H w a`: the untagged old part of `a` is approximated, on every finite set, by
  finitely producible states of `S`.
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v w

namespace Sec7

set_option linter.unusedSectionVars false

variable {Label : Type v} [DecidableEq Label]

/-! ### Coordinates of neighbours -/

theorem tr_east_0 (p : Pos) : (Position.translate east.step p) 0 = p 0 + 1 := by
  simp [Position.translate]; omega
theorem tr_east_1 (p : Pos) : (Position.translate east.step p) 1 = p 1 := by
  simp [Position.translate]
theorem tr_west_0 (p : Pos) : (Position.translate west.step p) 0 = p 0 - 1 := by
  simp [Position.translate]; omega
theorem tr_west_1 (p : Pos) : (Position.translate west.step p) 1 = p 1 := by
  simp [Position.translate]
theorem tr_north_0 (p : Pos) : (Position.translate north.step p) 0 = p 0 := by
  simp [Position.translate]
theorem tr_north_1 (p : Pos) : (Position.translate north.step p) 1 = p 1 + 1 := by
  simp [Position.translate]; omega
theorem tr_south_0 (p : Pos) : (Position.translate south.step p) 0 = p 0 := by
  simp [Position.translate]
theorem tr_south_1 (p : Pos) : (Position.translate south.step p) 1 = p 1 - 1 := by
  simp [Position.translate]; omega

theorem tr_add (e : Direction 2) (w q : Pos) :
    Position.translate e.step (w + q) = w + Position.translate e.step q := by
  simp only [Position.translate]
  exact add_left_comm _ _ _

theorem east_ne (p : Pos) : Position.translate east.step p ≠ p := by
  intro h
  have := congrArg (fun z => z 0) h
  simp only [tr_east_0] at this
  omega

theorem west_ne (p : Pos) : Position.translate west.step p ≠ p := by
  intro h
  have := congrArg (fun z => z 0) h
  simp only [tr_west_0] at this
  omega

/-! ### Ray placements preserve `RayStruct` -/

theorem rayStruct_place_rayStart {G : GluePhysics Label} {V : Finset (TTy Label)}
    {H : TTy Label} {a : Raw (Section7Label Label)}
    (hU : UsesOnly (section7Inventory V H) a) (hR : RayStruct H a) {p : Pos}
    (hen : EnabledAt 1 (section7Physics G).interactionLaw a p (rayStart Label)) :
    RayStruct H (a.place p (rayStart Label)) := by
  obtain ⟨hvac, e, he⟩ := (enabledAt_one_iff _ _ _ _).mp hen
  unfold SupportingSide contribution at he
  cases hnb : a (Position.translate e.step p) with
  | none => rw [hnb] at he; exact absurd he (lt_irrefl 0)
  | some nb =>
    rw [hnb] at he
    dsimp only at he
    have hinv := invTile_of_mem hU hnb
    rcases dir_cases e with rfl | rfl | rfl | rfl
    · rw [bond_rayStart_east] at he; exact absurd he (lt_irrefl 0)
    · have hb := bond_rayStart_west G hinv he
      intro x hx
      by_cases hxp : x = p
      · subst hxp
        refine ⟨x, rfl, le_rfl, by rw [Configuration.place_same], ?_,
          fun q _ h1 h2 => by omega⟩
        rw [Configuration.place_of_ne _ _ (west_ne x), hnb, hb]
      · rcases hx with hx | hx <;>
          rw [Configuration.place_of_ne _ _ hxp] at hx <;>
          exact (hR x (by tauto)).mono (Configuration.isSubconfiguration_place hvac)
    · have hb := bond_rayStart_north G hinv he
      rw [hb] at hnb
      exact absurd hvac (rayStruct_south_occupied hR hnb)
    · rw [bond_rayStart_south] at he; exact absurd he (lt_irrefl 0)

theorem rayStruct_place_rayUp {G : GluePhysics Label} {V : Finset (TTy Label)}
    {H : TTy Label} {a : Raw (Section7Label Label)}
    (hU : UsesOnly (section7Inventory V H) a) (hR : RayStruct H a) {p : Pos}
    (hen : EnabledAt 1 (section7Physics G).interactionLaw a p (rayUp Label)) :
    RayStruct H (a.place p (rayUp Label)) := by
  obtain ⟨hvac, e, he⟩ := (enabledAt_one_iff _ _ _ _).mp hen
  unfold SupportingSide contribution at he
  cases hnb : a (Position.translate e.step p) with
  | none => rw [hnb] at he; exact absurd he (lt_irrefl 0)
  | some nb =>
    rw [hnb] at he
    dsimp only at he
    have hinv := invTile_of_mem hU hnb
    rcases dir_cases e with rfl | rfl | rfl | rfl
    · rw [bond_rayUp_east] at he; exact absurd he (lt_irrefl 0)
    · rw [bond_rayUp_west] at he; exact absurd he (lt_irrefl 0)
    · have hb := bond_rayUp_north G hinv he
      rw [hb] at hnb
      exact absurd hvac (rayStruct_south_occupied hR hnb)
    · have hb := bond_rayUp_south G hinv he
      have hray : a (Position.translate south.step p) = some (rayStart Label) ∨
          a (Position.translate south.step p) = some (rayUp Label) := by
        rcases hb with hb | hb <;> rw [hb] at hnb <;> tauto
      obtain ⟨p0, h0, h1, h2, h3, h4⟩ := hR _ hray
      rw [tr_south_0] at h0
      rw [tr_south_1] at h1
      have hp0 : p0 ≠ p := fun h => by subst h; omega
      have hp0w : Position.translate west.step p0 ≠ p := fun h => by
        have := congrArg (fun z => z 0) h
        simp only [tr_west_0] at this
        omega
      intro x hx
      by_cases hxp : x = p
      · subst hxp
        refine ⟨p0, h0, by omega, by rw [Configuration.place_of_ne _ _ hp0]; exact h2,
          by rw [Configuration.place_of_ne _ _ hp0w]; exact h3, ?_⟩
        intro q hq1 hq2 hq3
        by_cases hqp : q = x
        · subst hqp; rw [Configuration.place_same]
        · have hlt : q 1 < x 1 := by
            rcases lt_or_eq_of_le hq3 with h | h
            · exact h
            · exact absurd (pos_ext (by omega) h) hqp
          rw [Configuration.place_of_ne _ _ hqp]
          exact h4 q (by rw [tr_south_0]; omega) hq2 (by rw [tr_south_1]; omega)
      · rcases hx with hx | hx <;>
          rw [Configuration.place_of_ne _ _ hxp] at hx <;>
          exact (hR x (by tauto)).mono (Configuration.isSubconfiguration_place hvac)

/-! ### The old part -/

/-- The untagged old part of an augmented configuration, in `S`-coordinates. -/
noncomputable def oldPart (H : TTy Label) (w : Pos) (a : Raw (Section7Label Label)) :
    Raw Label :=
  fun p => (a (w + p)).bind (unretag H)

theorem oldPart_mono {H : TTy Label} {w : Pos} {a b : Raw (Section7Label Label)}
    (h : Configuration.IsSubconfiguration a b) {p : Pos} {σ : TTy Label}
    (hp : oldPart H w a p = some σ) : oldPart H w b p = some σ := by
  unfold oldPart at *
  cases hh : a (w + p) with
  | none => rw [hh] at hp; simp at hp
  | some τ =>
    rw [hh] at hp
    rw [h _ _ hh]
    exact hp

theorem oldPart_place_ray {H : TTy Label} {w : Pos} {a : Raw (Section7Label Label)} {p : Pos}
    {τ : TTy (Section7Label Label)} (hvac : a p = none)
    (hτ : τ = rayStart Label ∨ τ = rayUp Label) :
    oldPart H w (a.place p τ) = oldPart H w a := by
  funext q
  unfold oldPart
  by_cases hq : w + q = p
  · rw [hq, Configuration.place_same, hvac]
    rcases hτ with rfl | rfl
    · simp [unretag_rayStart]
    · simp [unretag_rayUp]
  · rw [Configuration.place_of_ne _ _ hq]

theorem oldPart_place_retag {H : TTy Label} {w : Pos} {a : Raw (Section7Label Label)}
    {q : Pos} {σ : TTy Label} :
    oldPart H w (a.place (w + q) (retagTile H σ)) = (oldPart H w a).place q σ := by
  funext q'
  unfold oldPart
  by_cases hq : q' = q
  · subst hq
    rw [Configuration.place_same, Configuration.place_same]
    simp [unretag_retag]
  · rw [Configuration.place_of_ne _ _ hq,
      Configuration.place_of_ne _ _ (fun h => hq (add_left_cancel h))]

theorem oldPart_seed (H : TTy Label) (w : Pos) (a : Raw Label) :
    oldPart H w ((retagAssembly H a).translate w) = a := by
  funext p
  unfold oldPart
  rw [translate_apply_add, retagAssembly_apply]
  cases a p with
  | none => rfl
  | some σ => simp [unretag_retag]

/-! ### Contributions of old tiles -/

theorem tile_mem_of_retag {S : System 2 Label} {H : TTy Label}
    {a : Raw (Section7Label Label)} (hU : UsesOnly (section7Inventory S.tileSet H) a)
    {p : Pos} {σ : TTy Label} (h : a p = some (retagTile H σ)) : σ ∈ S.tileSet := by
  rcases mem_inventory_cases (hU _ _ h) with ⟨σ', hσ', hσ⟩ | h' | h'
  · rw [← retag_injective H hσ]; exact hσ'
  · exact absurd h'.symm (rayStart_ne_retag H σ)
  · exact absurd h'.symm (rayUp_ne_retag H σ)

theorem contribution_old_eq {S : System 2 Label} {H : TTy Label}
    (hin : Inert S.glue S.tileSet H) {w : Pos} {a : Raw (Section7Label Label)}
    (hU : UsesOnly (section7Inventory S.tileSet H) a) (hR : RayStruct H a) {q : Pos}
    (hvac : a (w + q) = none) {σ : TTy Label} (hσ : σ ∈ S.tileSet) (e : Direction 2) :
    contribution (section7Physics S.glue).interactionLaw a (w + q) (retagTile H σ) e =
      contribution S.glue.interactionLaw (oldPart H w a) q σ e := by
  unfold contribution
  rw [tr_add]
  have hold : oldPart H w a (Position.translate e.step q) =
      (a (w + Position.translate e.step q)).bind (unretag H) := rfl
  rw [hold]
  cases hnb : a (w + Position.translate e.step q) with
  | none => simp
  | some nb =>
    rw [Option.bind_some]
    rcases invTile_of_mem hU hnb with ⟨σ', rfl⟩ | rfl | rfl
    · rw [unretag_retag]
      exact bondStrength_retag hin hσ (tile_mem_of_retag hU hnb) e
    · rw [unretag_rayStart]
      by_cases hc : σ = H ∧ e = east
      · exfalso
        obtain ⟨rfl, rfl⟩ := hc
        have := rayStruct_rayStart_west hR hnb
        rw [show Position.translate west.step (w + Position.translate east.step q) = w + q by
          rw [← tr_add]; exact west_translate_east _] at this
        rw [hvac] at this
        exact absurd this (by simp)
      · simp [bond_retag_rayStart _ _ _ _ hc]
    · rw [unretag_rayUp]
      simp [bond_retag_rayUp]

theorem attachmentStrength_old_eq {S : System 2 Label} {H : TTy Label}
    (hin : Inert S.glue S.tileSet H) {w : Pos} {a : Raw (Section7Label Label)}
    (hU : UsesOnly (section7Inventory S.tileSet H) a) (hR : RayStruct H a) {q : Pos}
    (hvac : a (w + q) = none) {σ : TTy Label} (hσ : σ ∈ S.tileSet) :
    attachmentStrength (section7Physics S.glue).interactionLaw a (w + q) (retagTile H σ) =
      attachmentStrength S.glue.interactionLaw (oldPart H w a) q σ := by
  unfold attachmentStrength
  exact Finset.sum_congr rfl (fun e _ => contribution_old_eq hin hU hR hvac hσ e)

/-! ### The approximation invariant -/

/-- The old part of `a` is approximated, on each finite set, by finitely produced `S`-states. -/
def OldApprox (S : System 2 Label) (H : TTy Label) (w : Pos)
    (a : Raw (Section7Label Label)) : Prop :=
  ∀ s : Finset Pos, ∃ O : S.State, S.FiniteProduces S.seedState O ∧
    (∀ p σ, O.1 p = some σ → oldPart H w a p = some σ) ∧
    ∀ p ∈ s, O.1 p = oldPart H w a p

theorem oldApprox_place_retag {S : System 2 Label} {H : TTy Label} (hT : S.temperature = 1)
    (hin : Inert S.glue S.tileSet H) {w : Pos} {a : Raw (Section7Label Label)}
    (hU : UsesOnly (section7Inventory S.tileSet H) a) (hR : RayStruct H a)
    (hO : OldApprox S H w a) {q : Pos} {σ : TTy Label} (hσ : σ ∈ S.tileSet)
    (hen : EnabledAt 1 (section7Physics S.glue).interactionLaw a (w + q) (retagTile H σ)) :
    OldApprox S H w (a.place (w + q) (retagTile H σ)) := by
  intro s
  obtain ⟨O, hOprod, hOsub, hOag⟩ :=
    hO (insert q (s ∪ Finset.univ.image (fun e : Direction 2 => Position.translate e.step q)))
  obtain ⟨hvac, hstr⟩ := hen
  have hvacO : O.1 q = none := by
    rw [hOag q (Finset.mem_insert_self _ _)]
    unfold oldPart
    rw [hvac]; rfl
  have hcan : S.CanAttach O q σ := by
    refine ⟨hσ, hvacO, ?_⟩
    rw [hT]
    have h1 : attachmentStrength S.glue.interactionLaw O.1 q σ =
        attachmentStrength S.glue.interactionLaw (oldPart H w a) q σ := by
      unfold attachmentStrength
      refine Finset.sum_congr rfl (fun e _ => ?_)
      unfold contribution
      rw [hOag _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ e))))]
    rw [h1, ← attachmentStrength_old_eq hin hU hR hvac hσ]
    exact hstr
  refine ⟨S.attachState O q σ hcan,
    Relation.ReflTransGen.tail hOprod (S.canAttach_oneStep O q σ hcan), ?_, ?_⟩
  · intro p σ' hp
    rw [System.attachState_val] at hp
    rw [oldPart_place_retag]
    by_cases hpq : p = q
    · subst hpq
      rw [Configuration.place_same] at hp ⊢
      exact hp
    · rw [Configuration.place_of_ne _ _ hpq] at hp ⊢
      exact hOsub p σ' hp
  · intro p hp
    rw [System.attachState_val, oldPart_place_retag]
    by_cases hpq : p = q
    · subst hpq
      rw [Configuration.place_same, Configuration.place_same]
    · rw [Configuration.place_of_ne _ _ hpq, Configuration.place_of_ne _ _ hpq]
      exact hOag p (Finset.mem_insert_of_mem (Finset.mem_union_left _ hp))

/-- One attachment preserves both invariants. -/
theorem inv_place {S : System 2 Label} {H : TTy Label} (hT : S.temperature = 1)
    (hin : Inert S.glue S.tileSet H) {w : Pos} {a : Raw (Section7Label Label)}
    (hU : UsesOnly (section7Inventory S.tileSet H) a) (hR : RayStruct H a)
    (hO : OldApprox S H w a) {p : Pos} {τ : TTy (Section7Label Label)}
    (hτ : τ ∈ section7Inventory S.tileSet H)
    (hen : EnabledAt 1 (section7Physics S.glue).interactionLaw a p τ) :
    OldApprox S H w (a.place p τ) ∧ RayStruct H (a.place p τ) := by
  rcases mem_inventory_cases hτ with ⟨σ, hσ, rfl⟩ | rfl | rfl
  · refine ⟨?_, rayStruct_place_nonray hR hen.1 (rayStart_ne_retag H σ).symm
      (rayUp_ne_retag H σ).symm⟩
    have hp : p = w + (p - w) := by simp
    rw [hp] at hen ⊢
    exact oldApprox_place_retag hT hin hU hR hO hσ hen
  · refine ⟨?_, rayStruct_place_rayStart hU hR hen⟩
    intro s
    obtain ⟨O, h1, h2, h3⟩ := hO s
    exact ⟨O, h1, by rw [oldPart_place_ray hen.1 (Or.inl rfl)]; exact h2,
      by intro p' hp'; rw [oldPart_place_ray hen.1 (Or.inl rfl)]; exact h3 p' hp'⟩
  · refine ⟨?_, rayStruct_place_rayUp hU hR hen⟩
    intro s
    obtain ⟨O, h1, h2, h3⟩ := hO s
    exact ⟨O, h1, by rw [oldPart_place_ray hen.1 (Or.inr rfl)]; exact h2,
      by intro p' hp'; rw [oldPart_place_ray hen.1 (Or.inr rfl)]; exact h3 p' hp'⟩

/-! ### The invariants hold for every producible state -/

theorem inv_seed {S : System 2 Label} {H : TTy Label} (w : Pos) :
    OldApprox S H w ((retagAssembly H S.seed).translate w) ∧
      RayStruct H ((retagAssembly H S.seed).translate w) := by
  refine ⟨?_, ?_⟩
  · intro s
    refine ⟨S.seedState, Relation.ReflTransGen.refl, ?_, ?_⟩
    · intro p σ hp
      rw [oldPart_seed]; exact hp
    · intro p _
      rw [oldPart_seed]; rfl
  · intro x hx
    exfalso
    have hx' : (S.seed (x - w)).map (retagTile H) = some (rayStart Label) ∨
        (S.seed (x - w)).map (retagTile H) = some (rayUp Label) := hx
    cases hh : S.seed (x - w) with
    | none => rw [hh] at hx'; simp at hx'
    | some σ =>
      rw [hh] at hx'
      simp only [Option.map_some, Option.some.injEq] at hx'
      rcases hx' with h | h
      · exact rayStart_ne_retag H σ h.symm
      · exact rayUp_ne_retag H σ h.symm

theorem inv_of_finiteProduces (S : System 2 Label) (H : TTy Label) (w : Pos)
    (hT : S.temperature = 1) (hin : Inert S.glue S.tileSet H)
    {α : (sys7 S H w hT hin).State}
    (h : (sys7 S H w hT hin).FiniteProduces (sys7 S H w hT hin).seedState α) :
    OldApprox S H w α.1 ∧ RayStruct H α.1 := by
  change Relation.ReflTransGen (sys7 S H w hT hin).OneStep _ α at h
  induction h with
  | refl => exact inv_seed w
  | @tail before after _ hstep ih =>
    rcases ((sys7 S H w hT hin).oneStep_iff_exists_canAttach before after).mp hstep with
      ⟨p, τ, hc, rfl⟩
    rw [System.attachState_val]
    obtain ⟨htile, hen⟩ := hc
    exact inv_place hT hin before.2.1 ih.2 ih.1 htile hen

theorem inv_of_producible (S : System 2 Label) (H : TTy Label) (w : Pos)
    (hT : S.temperature = 1) (hin : Inert S.glue S.tileSet H)
    {α : (sys7 S H w hT hin).State} (h : (sys7 S H w hT hin).Producible α) :
    OldApprox S H w α.1 ∧ RayStruct H α.1 := by
  rcases h with hfin | ⟨run, rfl⟩
  · exact inv_of_finiteProduces S H w hT hin hfin
  · rw [System.OmegaSequence.limitState_val]
    have hst := fun n => inv_of_finiteProduces S H w hT hin (run.finiteProduces_state n)
    refine ⟨?_, ?_⟩
    · intro s
      obtain ⟨N, hN⟩ := run.finite_eventually_eq_limitRaw _ (s.image (fun p => w + p))
      obtain ⟨O, h1, h2, h3⟩ := (hst N).1 s
      refine ⟨O, h1, fun p σ hp => oldPart_mono (run.stage_le_limitRaw _ N) (h2 p σ hp),
        fun p hp => ?_⟩
      rw [h3 p hp]
      unfold oldPart
      rw [hN N le_rfl (w + p) (Finset.mem_image_of_mem _ hp)]
    · intro x hx
      have hx' : ∃ n, (run.state n).1 x = some (rayStart Label) ∨
          (run.state n).1 x = some (rayUp Label) := by
        rcases hx with hx | hx
        · obtain ⟨n, hn⟩ := (run.limitRaw_eq_some_iff _ x _).mp hx
          exact ⟨n, Or.inl hn⟩
        · obtain ⟨n, hn⟩ := (run.limitRaw_eq_some_iff _ x _).mp hx
          exact ⟨n, Or.inr hn⟩
      obtain ⟨n, hn⟩ := hx'
      exact ((hst n).2 x hn).mono (run.stage_le_limitRaw _ n)

end Sec7

end MW17
