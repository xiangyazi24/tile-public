/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarOrientationKeyed
import Tile.Section4.Round3.R5StarOrientationSelectKeyedLaunch
import Tile.Section4.Round3.R5StarOrientationFup
import Tile.Section4.Round3.R5StarCbpFupLaunch

/-!
# Orientation cone, keyed returns: the launch children resolved

The keyed-return block `R5StarOrientationKeyed` with its consumer launch split by key and parity
(`keyed_case`): a positive bond of a keyed tile with a U* tile is on its input, or the partner is a
keyed source on its input, or

* `fup` key: the FUP row receiving the `kFUP.1` launch, a source of the FUP block on its input
  (`FupChild`, from `R5StarCbpFupLaunch.launch_positive_contact`);
* odd ALIGN/PACE: the even SELECT station receiving the launch, on its native predecessor
  (`EvenChild`, from `R5StarOrientationSelectKeyedLaunch.positive_contact`);
* the even ALIGN/PACE launches and the `bterm` launches (`LaunchChild`, still outside).

`launch_role`: only the last head cell `head 50` carries the launch (from the source polyline).

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationKeyedChildren

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open FamilySelectKeyedRouteStructural (Key Port Role Index sourceFaces)
open R5StarOrientationSelectKeyedFibre (renderKeyed)
open R5StarOrientationSelectKeyedRoles (inputPort pred)
open R5SelExhaustion (σk σk_opp)
open R5OutBtermLiftJ (inDir)
open DelayDepositRepairStock (starInventory)
open R5StarOrientationKeyed (Src tileRaw input)

attribute [local irreducible] Inventory.stock Family.stock
  PassDriverSelect.Data.stock PassDriverSelect.Data.rows
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E DelayDepositRepairStock.N

/-! ## 1. The launch -/

/-- Only the last head cell carries the consumer launch. -/
theorem launch_role {r : Role} {d : Direction 3} (h : sourceFaces r d = some .launch) :
    r = .head 50 := by
  cases r with
  | tailFork =>
      simp only [sourceFaces] at h
      split_ifs at h <;> cases h
  | middleFork =>
      simp only [sourceFaces] at h
      split_ifs at h <;> cases h
  | tailRest i =>
      rcases FamilySelectKeyedRouteStructural.serial_elim _ _ _ _ h with ⟨-, hp⟩ | ⟨-, hp⟩
      · cases hp
      · simp only [FamilySelectKeyedRouteStructural.outgoing] at hp
        split_ifs at hp <;> cases hp
  | lower ph i =>
      rcases FamilySelectKeyedRouteStructural.serial_elim _ _ _ _ h with ⟨-, hp⟩ | ⟨-, hp⟩
      · simp only [FamilySelectKeyedRouteStructural.incoming] at hp
        split_ifs at hp <;> cases hp
      · simp only [FamilySelectKeyedRouteStructural.outgoing] at hp
        split_ifs at hp <;> cases hp
  | west i =>
      rcases FamilySelectKeyedRouteStructural.serial_elim _ _ _ _ h with ⟨-, hp⟩ | ⟨-, hp⟩
      · simp only [FamilySelectKeyedRouteStructural.incoming] at hp
        split_ifs at hp <;> cases hp
      · simp only [FamilySelectKeyedRouteStructural.outgoing] at hp
        split_ifs at hp <;> cases hp
  | head i =>
      rcases FamilySelectKeyedRouteStructural.serial_elim _ _ _ _ h with ⟨-, hp⟩ | ⟨-, hp⟩
      · simp only [FamilySelectKeyedRouteStructural.incoming] at hp
        split_ifs at hp <;> cases hp
      · simp only [FamilySelectKeyedRouteStructural.outgoing] at hp
        split_ifs at hp with hi <;> (try cases hp)
        obtain ⟨iv, hiv⟩ := i
        simp only at hi
        have h50 : iv = 50 := by omega
        subst h50
        rfl

theorem head50_pred (k : Fin 4) (parity : Bool) (key : Key) :
    pred k ⟨parity, key, .head 50⟩ = R5StarOrientationSelectKeyedLaunch.input k := rfl

theorem σk_zm : ∀ k : Fin 4, σk k ⟨2, .negative⟩ = ⟨2, .negative⟩ := by decide

/-! ## 2. The cone case -/

/-- A FUP child: the FUP source receiving the `fup` launch. -/
def FupChild (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∃ s' : R5StarOrientationFup.Src, R5StarOrientationFup.tileRaw s' = u ∧
    e.opposite = R5StarOrientationFup.input s'

/-- An even SELECT child: the even station receiving an odd ALIGN/PACE launch. -/
def EvenChild (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∃ (k : Fin 4) (o : R5StarOrientationSelectOccurrence.EvenOccurrence k),
    u = o.tile ∧ e.opposite = o.pred

/-- The remaining launch children: the even ALIGN/PACE launches and the `bterm` launches. -/
def LaunchChild (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∃ (k : Fin 4) (parity : Bool) (key : Key),
    (key = .bterm ∨ (parity = false ∧ (key = .align ∨ key = .pace))) ∧
    u e.opposite = some (R5StarOrientationSelectKeyedClassifier.queryLabel k parity key .launch)

/-- The `ConeLaw` clause of one source, with the launch children. -/
def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength R5Platform.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨ (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨
        FupChild u e ∨ EvenChild u e ∨ LaunchChild u e

/-- **The keyed-return contact law, every side, parity, key and role.** -/
theorem keyed_case (k : Fin 4) (idx : Index) : Case (.keyed k idx) := by
  intro u e hu hpos
  change 0 < bondStrength R5Platform.glue.interactionLaw (renderKeyed k idx) u e at hpos
  obtain ⟨L, hs, hr⟩ := R5StarOrientationProjection.positive_faces _ _ _ hpos
  let perm : Direction 3 ≃ Direction 3 :=
    FrameAction.dirPerm (QT.rhoPow (CBPElbow.cbpFrameIndex k).val)
  obtain ⟨d, rfl⟩ : ∃ d, σk k d = e := ⟨perm.symm e, Equiv.apply_symm_apply perm e⟩
  obtain ⟨p, hp, hpl⟩ :=
    R5StarOrientationSelectKeyedContact.rendered_face_some k idx d L hs
  by_cases hin : d = inDir (inputPort idx.role)
  · exact Or.inl (by rw [hin]; rfl)
  subst hpl
  by_cases hl : p = .launch
  · subst hl
    obtain ⟨parity, key, role⟩ := idx
    have hrole : role = .head 50 := launch_role hp
    subst hrole
    cases key with
    | fup =>
        rcases R5StarCbpFupLaunch.launch_positive_contact k parity u (σk k d) hu hpos with
          ⟨hz, -⟩ | ⟨k', hk', hpred, rfl, hop⟩
        · exact Or.inl (hz.trans (σk_zm k).symm)
        · refine Or.inr (Or.inr (Or.inl ⟨.fup k k' hk' _ hpred hu ?_, rfl, hop⟩))
          rw [← hop, hr]
          rfl
    | bterm => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, parity, .bterm, Or.inl rfl, hr⟩)))
    | align =>
        cases parity with
        | false =>
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, false, .align, Or.inr ⟨rfl, Or.inl rfl⟩, hr⟩)))
        | true =>
            rcases R5StarOrientationSelectKeyedLaunch.positive_contact k .align u hu _ hpos with
              h | ⟨o, ho, hd⟩
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, o, ho, hd⟩)))
    | pace =>
        cases parity with
        | false =>
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, false, .pace, Or.inr ⟨rfl, Or.inr rfl⟩, hr⟩)))
        | true =>
            rcases R5StarOrientationSelectKeyedLaunch.positive_contact k .pace u hu _ hpos with
              h | ⟨o, ho, hd⟩
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, o, ho, hd⟩)))
  · have hr' : u (σk k d.opposite) =
        some (R5StarKeyedFibre.keyedLabel k idx.parity idx.key p) := by
      rw [← σk_opp]; exact hr
    rcases R5StarKeyedFibre.star_fibre k idx.parity idx.key p hl u hu _ hr' with
      ⟨r, hrf, rfl⟩ | ⟨rfl, -⟩
    · have hq : (R5StarKeyedFibre.σ k).symm (σk k d.opposite) = d.opposite :=
        Equiv.symm_apply_apply _ _
      rw [hq] at hrf
      have hpred := R5StarOrientationSelectKeyedOrientation.matched_source_pred k idx
        ⟨idx.parity, idx.key, r⟩ d p hp hin hrf
      exact Or.inr (Or.inl ⟨.keyed k ⟨idx.parity, idx.key, r⟩, rfl, hpred.symm⟩)
    · exact absurd rfl
        (R5StarOrientationSelectKeyedContact.outgoing_ne_tail_zero idx.role d _ hp hin)

/-- **Every source of the block satisfies its case.** -/
theorem case : ∀ s : Src, Case s
  | .keyed k idx => keyed_case k idx

end Tile.Section4.Round3.R5StarOrientationKeyedChildren

#print axioms Tile.Section4.Round3.R5StarOrientationKeyedChildren.launch_role
#print axioms Tile.Section4.Round3.R5StarOrientationKeyedChildren.keyed_case
#print axioms Tile.Section4.Round3.R5StarOrientationKeyedChildren.case
