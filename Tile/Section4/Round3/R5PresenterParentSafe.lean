/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5FamilyAlphabetPresenter
public import Tile.Section4.Round3.R5AttributionSlots2
public import Tile.Section4.Round3.R5FamNativeIntake

@[expose] public section


/-!
# Presenter parents per slot (board input 3)

## 1. The Z10B DROP7 writers are not presenters

Both DROP7 writers (`Z10BStructuralDrop.oldFamily`, `privateFamily`) carry, on their `−z`
face, only labels with a literal stem prefix-incomparable with the Q6SER port
(`NP.Stem`): the DRP7 relabel `c43-r1-DRP7:…`/`DRP7:…`, the shear bridges `DRP7:dz[…`,
the B0 launch, and the private namespace `DRP7_Q6SER_PRIVATE:…`.  The private writer's
`portLabel` is preserved by the source only where the source puts it — on `+z` of the last
head tile (`keyedRoute`, `withFace … zp (some launch)`); its `−z` face is never the launch
(`private_pass_zm_free`), and the shear only adds bridge labels.  So (`drop_zDown_stem`)
no `−z` face of a DROP7 tile is a framed `portLabel`, and (`z10b_drop_not_presenter`) no
installed DROP7 tile, in any frame, is a presenter of `seedClosure`.  There is no second
Z10B presenter from DROP7.

## 2–4. Per-slot `ParentSafe` and the native board input 3

* OUT: `parentSafe_r5OutNative` from `OutParentOK` (parent written earlier in the chain or
  occupied at chain entry; the native OUT entry cut has empty need, so `OverEntry` is not
  the right form — the halo agreement of `windowPassNR` carries the run's occupancy).
* dispatch: `noPresenter_dispNative`; `disp_sched_tile` (chain tiles are FUP/FAN renderer
  images) and `fupRender_not_presenter` (installed FUP renderer is presenter-free).
* intake: `parentSafe_schedNR` (`OverEntry` on the schedule pass).
* SELECT: `noPresenter_selectFamilyC`, and `noPresenter_selectFamilyC_render` from the
  codebook certificate and the renderer identification `a.f = renderSelect d' odd`
  (`select_move_tile`, `renderSelect_not_presenter`).
* `finiteLaunchOnGate_r5_native`: `FiniteLaunchOnGate D.simulator (presenter D.simulator
  seedClosure)` with the remaining carried facts listed in its docstring.

No `sorry`, `axiom` or `native_decide`; the only `decide`s are on short literals.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5PresenterParentSafe

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.U4
open Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.R5SeedRootedNative (seedClosure presenter)
open Tile.Section4.Round3.R5FamilyAlphabetPresenter (NP.Stem NP.Sep NP.Stem.lit NP.Stem.append
  NP.Stem.not_port)

/-! ## 1. DROP7 -/

section Drop

open Tile.Checker.TreeStock (xm xp ym yp zm zp)
open Tile.Section4.Round3.Q6StructuralDropSource
open Tile.Section4.Round3.Q6StructuralSpelling

/-- An optional label is `none` or port-separated. -/
def OK (o : Option String) : Prop := ∀ ℓ, o = some ℓ → NP.Stem ℓ

theorem OK.none : OK none := fun _ h => by cases h

theorem OK.some {ℓ : String} (h : NP.Stem ℓ) : OK (some ℓ) := fun _ he => by
  cases he; exact h

/-- The `−z` invariant of a placed tile. -/
def Clean (t : TileAt) : Prop := OK (t.2 zm)

def CleanList (ts : List TileAt) : Prop := ∀ t ∈ ts, Clean t

theorem bridge_stem (g : String) (k : Nat) : NP.Stem (bridgeLabel g k) := by
  unfold bridgeLabel
  repeat (first | exact NP.Stem.lit (by decide) | apply NP.Stem.append)

theorem prefix7_stem (g : String) : NP.Stem (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs
  · rw [show "c43-r1-" ++ "DRP7" ++ ":" = "c43-r1-DRP7:" by decide]
    exact NP.Stem.append (NP.Stem.lit (by decide)) _
  · rw [show "DRP7" ++ ":" = "DRP7:" by decide]
    exact NP.Stem.append (NP.Stem.lit (by decide)) _

theorem ite_bridge_ok (P Q : Prop) [Decidable P] [Decidable Q] (g : String) (n m : Nat) :
    OK (if P then some (bridgeLabel g n) else if Q then some (bridgeLabel g m) else none) := by
  split_ifs
  · exact OK.some (bridge_stem _ _)
  · exact OK.some (bridge_stem _ _)
  · exact OK.none

theorem shearStep_clean (y : Int) (previous : Option TileAt) (rev : List TileAt) (t : TileAt)
    (out : List TileAt) (hr : CleanList rev) (ht : Clean t)
    (ho : shearStep y previous rev t = some out) : CleanList out := by
  cases previous with
  | none =>
    simp only [shearStep, Option.some.injEq] at ho
    subst out
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ht
    · exact hr u hu
  | some old =>
    cases rev with
    | nil =>
      simp only [shearStep, Option.some.injEq] at ho
      subst out
      intro u hu
      rcases List.mem_singleton.mp hu with rfl
      exact ht
    | cons a rest =>
      dsimp only [shearStep] at ho
      split at ho
      · cases ho
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ht
        · exact hr u hu
      · split at ho
        · contradiction
        · rename_i g hg
          split at ho
          · contradiction
          · split at ho
            · contradiction
            · cases ho
              intro u hu
              simp only [List.mem_cons, List.mem_append, List.mem_reverse,
                List.mem_map] at hu
              rcases hu with rfl | ⟨j, hj, rfl⟩ | rfl | hu
              · simp only [Clean, withFace]
                split_ifs <;> first | exact OK.some (bridge_stem _ _) | exact OK.none | exact ht
              · exact ite_bridge_ok _ _ g _ _
              · simp only [Clean, withFace]
                split_ifs <;> first | exact OK.some (bridge_stem _ _) | exact OK.none |
                  exact hr a (by simp)
              · exact hr u (by simp [hu])

theorem shearAux_clean (y : Int) (ts : List TileAt) (previous : Option TileAt)
    (rev out : List TileAt) (ht : CleanList ts) (hr : CleanList rev)
    (ho : shearAux y previous rev ts = some out) : CleanList out := by
  induction ts generalizing previous rev out with
  | nil =>
    simp only [shearAux, Option.some.injEq] at ho
    subst out
    intro u hu
    exact hr u (List.mem_reverse.mp hu)
  | cons t ts ih =>
    simp only [shearAux] at ho
    cases hs : shearStep y previous rev t with
    | none => simp [hs] at ho
    | some next =>
      simp only [hs, Option.bind_some] at ho
      exact ih (some t) next out
        (fun u hu => ht u (by simp [hu]))
        (shearStep_clean y previous rev t next hr (ht t (by simp)) hs) ho

theorem drp_prefix_ne_port (g : String) : prefixLabel "DRP" g ≠ DRPString.portLabel := by
  unfold prefixLabel
  split_ifs
  · intro he
    have hc := congrArg (fun a : String => a.toList[7]?) he
    simpa [DRPString.portLabel, String.toList_append] using hc
  · intro he
    have hc := congrArg (fun a : String => a.toList[0]?) he
    simpa [DRPString.portLabel, String.toList_append] using hc

theorem relabel_drp_zm_ne_port (t : TileAt) :
    (relabel "DRP" t).2 zm ≠ some DRPString.portLabel := by
  intro he
  change (t.2 zm).map (prefixLabel "DRP") = some DRPString.portLabel at he
  cases hx : t.2 zm with
  | none => simp [hx] at he
  | some g =>
    simp only [hx, Option.map_some, Option.some.injEq] at he
    exact drp_prefix_ne_port g he

/-- The source keyed route puts the launch on `+z` only. -/
theorem keyedRoute_zm_free (p : Bool) (ox y : Int) (n : Nat) :
    ∀ t ∈ keyedRoute p ox y n DRPString.portLabel, t.2 zm ≠ some DRPString.portLabel := by
  intro t ht
  unfold keyedRoute at ht
  obtain ⟨ti, hti, rfl⟩ := List.mem_map.mp ht
  dsimp only
  split_ifs <;> intro he
  all_goals
    apply relabel_drp_zm_ne_port _
    simpa [withFace, zm, zp] using he

/-- **The private writer's source pass never has the launch on `−z`.** -/
theorem private_pass_zm_free (bits : List Bool) (ox y : Int) :
    ∀ t ∈ passTiles bits ox y DRPString.portLabel, t.2 zm ≠ some DRPString.portLabel := by
  intro t ht
  simp only [passTiles, List.mem_append] at ht
  rcases ht with hs | hr
  · obtain ⟨bi, hbi, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
    exact relabel_drp_zm_ne_port _
  · exact keyedRoute_zm_free false _ _ _ t hr

theorem oldLaunch_stem : NP.Stem (DRPString.oldLaunch false) :=
  NP.Stem.lit (by unfold DRPString.oldLaunch; decide)

theorem relabel7_clean (launch : String) (hl : NP.Stem launch) (t : TileAt) :
    Clean (relabel7 launch t) := by
  intro ℓ he
  change (t.2 zm).map (fun l => if l = launch then l else prefixLabel "DRP7" l) = some ℓ at he
  cases hx : t.2 zm with
  | none => simp [hx] at he
  | some g =>
    simp only [hx, Option.map_some, Option.some.injEq] at he
    split_ifs at he with hg
    · subst he; rw [hg]; exact hl
    · subst he; exact prefix7_stem g

theorem relabel7_clean_of_free (launch : String) (t : TileAt) (hfree : t.2 zm ≠ some launch) :
    Clean (relabel7 launch t) := by
  intro ℓ he
  change (t.2 zm).map (fun l => if l = launch then l else prefixLabel "DRP7" l) = some ℓ at he
  cases hx : t.2 zm with
  | none => simp [hx] at he
  | some g =>
    simp only [hx, Option.map_some, Option.some.injEq] at he
    split_ifs at he with hg
    · exact absurd (hg ▸ hx) hfree
    · subst he; exact prefix7_stem g

/-- **Old (B0) DROP7 writer**: every `−z` label is port-separated. -/
theorem old_clean : CleanList Z10BStructuralDrop.oldTiles := by
  have hw := Z10BStructuralDrop.old_writer_eq
  simp only [writer, shear] at hw
  refine shearAux_clean 0 _ none [] _ ?_ (fun u hu => by simp at hu) hw
  intro t ht
  obtain ⟨u, -, rfl⟩ := List.mem_map.mp ht
  exact relabel7_clean _ oldLaunch_stem u

/-- **Private (Q6SER) DROP7 writer**: every `−z` label is port-separated. -/
theorem private_clean : CleanList Z10BStructuralDrop.privateTiles := by
  have hw := Z10BStructuralDrop.writer_output_eq
    Z10BStructuralWords.privateWord
    (Z10BStructuralDrop.sourceOrigin Z10BStructuralWords.privateWord) 0
    DRPString.portLabel
  change writer Z10BStructuralWords.privateWord
    (Z10BStructuralDrop.sourceOrigin Z10BStructuralWords.privateWord) 0
    DRPString.portLabel = some Z10BStructuralDrop.privateRawTiles at hw
  simp only [writer, shear] at hw
  have hraw := shearAux_clean 0 _ none [] Z10BStructuralDrop.privateRawTiles
    (by
      intro t ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      exact relabel7_clean_of_free _ u (private_pass_zm_free _ _ _ u hu))
    (fun u hu => by simp at hu) hw
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  intro ℓ he
  change (u.2 zm).map (fun l => if l = DRPString.portLabel then l
    else "DRP7_Q6SER_PRIVATE:" ++ l) = some ℓ at he
  cases hf : u.2 zm with
  | none => simp [hf] at he
  | some l =>
    simp only [hf, Option.map_some, Option.some.injEq] at he
    split_ifs at he with hl
    · exfalso
      have hs := hraw u hu l hf
      exact NP.Stem.not_port hs 0 (by rw [hl]; simp)
    · subst he
      exact NP.Stem.append (NP.Stem.lit (by decide)) _

/-- **DROP7 `−z` grammar**: every `−z` label of a DROP7 source tile is port-separated. -/
theorem drop_zDown_stem (s : PhysicalTile 3 String) (hs : s ∈ Z10BStructuralDrop.family.stock)
    (ℓ : String) (h : s zm = some ℓ) : NP.Stem ℓ := by
  rw [Z10BStructuralDrop.family_stock, Finset.mem_union] at hs
  rcases hs with hs | hs
  · obtain ⟨q, hq⟩ := (Z10BStructuralDrop.mem_old_stock s).mp hs
    exact old_clean _ hq ℓ h
  · obtain ⟨q, hq⟩ := (Z10BStructuralDrop.mem_private_stock s).mp hs
    exact private_clean _ hq ℓ h

theorem frame_zDown (j : Fin 4) :
    (FrameAction.dirPerm (QT.rhoPow j.val)).symm R5SeedRooted.zDown = zm := by
  fin_cases j <;> rfl

/-- **No installed DROP7 tile, in any frame, is a presenter of `seedClosure`.**  Its `−z`
label is a framed port-separated label, hence never a framed `portLabel`, while every
presenter of the installed Z10B family has `−z` a framed `portLabel`
(`R5FamilyAlphabetPresenter.z10b_ZDown`). -/
theorem z10b_drop_not_presenter (j : Fin 4) (S : System 3 String)
    (s : PhysicalTile 3 String) (hs : s ∈ Z10BStructuralDrop.family.stock) :
    ¬ presenter S seedClosure (FrozenFrames.tile j s) := by
  intro hp
  have hmem : FrozenFrames.tile j s ∈ (R5Inventory.r5Inventory.family (.z10b j)).stock := by
    change FrozenFrames.tile j s ∈ (FrozenFrames.family j Z10BStructural.base).stock
    rw [FrozenFrames.stock_family]
    exact Finset.mem_image_of_mem _
      ((Z10BStructural.mem_base_stock s).mpr (Or.inr (Or.inl hs)))
  obtain ⟨ℓ, hℓ, k, rfl⟩ := R5FamilyAlphabetPresenter.presenter_zDown_of_zDownIn
    (R5FamilyAlphabetPresenter.z10b_ZDown j) S _ hmem hp
  rw [FrozenFrames.tile_apply, frame_zDown] at hℓ
  obtain ⟨a, ha, hal⟩ := Option.map_eq_some_iff.mp hℓ
  exact NP.Stem.not_port ((drop_zDown_stem s hs a ha).append (FrozenFrames.suffix j)) k
    (by rw [← hal]; rfl)

end Drop

/-! ## 2. Per-slot classifiers from schedule facts

Each native slot family advertises the scheduled moves of its job.  `ParentSafe` therefore
reduces to a fact about the schedule:

* OUT (`outNative`, halo-agreeing window pass): every presenter move has its parent written
  at an earlier index of the same chain or occupied at every chain entry state
  (`OutParentOK`); then `parentSafe_outNative`.  (`OverEntry` is not the right form here: the
  native OUT entry cut has empty need; the parent fact lives in the run.)
* dispatch (`dispNative`): no scheduled move is a presenter; `noPresenter_dispNative`.
* intake (`schedProgDataNR`, window-agreeing only): every presenter move's parent is in the
  entry need (`OverEntry`); `parentSafe_schedNR`.
* SELECT (`selectFamilyC`): no move of the declared schedule is a presenter;
  `noPresenter_selectFamilyC`. -/



/-! ## 3. From schedules to renderers -/

section Render

open Tile.Section4.Round3.PassDriverChoice

variable {d : ℕ} {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

/-- **Every tile offered by a renamed driver's schedule is a renamed source tile.** -/
theorem passSchedule_mapRot_tiles (Dr : Driver d La) (ρ : Position d → Position d)
    (σ : Direction d → Direction d) (f : PhysicalTile d La → PhysicalTile d Lb)
    (L : Position d → Position d) :
    ∀ (w : List Dr.Sym) (s : Dr.State), ∀ e ∈ (Dr.mapRot ρ σ f L).passSchedule s w,
      ∀ t ∈ e.tiles, ∃ t0, t = f t0 := by
  intro w
  induction w with
  | nil => intro s e he; simp [Driver.passSchedule] at he
  | cons σ' w ih =>
    intro s e he t ht
    change e ∈ (Dr.mapRot ρ σ f L).placed s σ' w.length ++
      (Dr.mapRot ρ σ f L).passSchedule (Dr.step s σ') w at he
    rcases List.mem_append.mp he with h | h
    · simp only [Driver.placed] at h
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp h
      change e0 ∈ (Dr.template s σ').map (mapEntryR ρ f) at he0
      obtain ⟨e1, -, rfl⟩ := List.mem_map.mp he0
      have htiles : (translateEntry ((Dr.mapRot ρ σ f L).origin w.length)
          (mapEntryR ρ f e1)).tiles = (mapEntryR ρ f e1).tiles := by
        simp [translateEntry, Entry.tiles, Tile.Checker.FiniteSingletonTrace.translateMove]
      rw [htiles, mapEntryR_tiles] at ht
      obtain ⟨t0, -, rfl⟩ := Finset.mem_image.mp ht
      exact ⟨t0, rfl⟩
    · exact ih _ e h t ht

end Render

section SelectRender

open Tile.Section4.Round3.R5SeedRootedNative (CBPCodebookNamespaced)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5Witness.R5CodeData R5Platform.platform R5Platform.tileIndex code hcode)

/-- **A rendered SELECT tile is never a presenter** (given the SELECT codebook certificate):
all its faces are framed CBP station spellings, none of which is a `ZLabel`. -/
theorem renderSelect_not_presenter (hcb : CBPCodebookNamespaced) (d' : Fin 4) (odd : Bool)
    (t : PassDriverSelect.PTile) (S : System 3 String) :
    ¬ presenter S seedClosure (R5NativeSelectClassifier.renderSelect d' odd t) := by
  apply R5SeedClosureZLabels.not_presenter_of_not_ZLabel
  intro ℓ hℓ
  unfold R5NativeSelectClassifier.renderSelect at hℓ
  rw [FrozenFrames.tile_apply] at hℓ
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hℓ
  obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp ha
  exact ((R5FamilyAlphabetPresenter.cbp_spell_zstem hcb d' (odd, l)).label _).not_ZLabel

variable (inputAt : R5Service.Macro → R5Service.Side →
    R5ServiceInstallLayout.Payload (R5PayloadScale.r5C D.n) (R5PayloadScale.r5M D.n) →
      D.simulator.State → Prop)
  (idle : D.simulator.State → Prop) (frame : Fin 4)

end SelectRender


/-! ## 4. Board input 3 at the native slots -/


end Tile.Section4.Round3.R5PresenterParentSafe

#print axioms Tile.Section4.Round3.R5PresenterParentSafe.drop_zDown_stem
#print axioms Tile.Section4.Round3.R5PresenterParentSafe.z10b_drop_not_presenter
#print axioms Tile.Section4.Round3.R5PresenterParentSafe.renderSelect_not_presenter