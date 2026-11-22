/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Orientation.Keyed
import Tile.Construction.Orientation.SelectKeyedLaunch
import Tile.Construction.Orientation.Fup
import Tile.Construction.Passes.Cbp.FupLaunch

/-!
# Orientation cone, keyed returns: the launch children resolved

The keyed-return block `Tile.Construction.Orientation.Keyed` with its consumer launch split by key
and parity (`keyed_case`): a positive bond of a keyed tile with a U* tile is on its input, or the
partner is a keyed source on its input, or

* `fup` key: the FUP row receiving the `kFUP.1` launch, a source of the FUP block on its input
  (`FupChild`, from `Tile.Construction.Passes.Cbp.FupLaunch.launch_positive_contact`);
* odd ALIGN/PACE: the even SELECT station receiving the launch, on its native predecessor
  (`EvenChild`, from `Tile.Construction.Orientation.SelectKeyedLaunch.positive_contact`);
* the even ALIGN/PACE launches and the `bterm` launches (`LaunchChild`, still outside).

`launch_role`: only the last head cell `head 50` carries the launch (from the source polyline).

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Construction.Orientation.KeyedChildren

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Family.SelectKeyedRoute (Key Port Role Index sourceFaces)
open Tile.Construction.Orientation.SelectKeyedFibre (renderKeyed)
open Tile.Construction.Orientation.SelectKeyedRoles (inputPort pred)
open Tile.Construction.Labels.SelExhaustion (σk σk_opp)
open Tile.Construction.Passes.Out.BtermLiftJ (inDir)
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)
open Tile.Construction.Orientation.Keyed (Src tileRaw input)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Select.Select.Data.stock Tile.Construction.Select.Select.Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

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
      rcases Tile.Construction.Family.SelectKeyedRoute.serial_elim _ _ _ _ h with ⟨-, hp⟩ | ⟨-, hp⟩
      · cases hp
      · simp only [Tile.Construction.Family.SelectKeyedRoute.outgoing] at hp
        split_ifs at hp <;> cases hp
  | lower ph i =>
      rcases Tile.Construction.Family.SelectKeyedRoute.serial_elim _ _ _ _ h with ⟨-, hp⟩ | ⟨-, hp⟩
      · simp only [Tile.Construction.Family.SelectKeyedRoute.incoming] at hp
        split_ifs at hp <;> cases hp
      · simp only [Tile.Construction.Family.SelectKeyedRoute.outgoing] at hp
        split_ifs at hp <;> cases hp
  | west i =>
      rcases Tile.Construction.Family.SelectKeyedRoute.serial_elim _ _ _ _ h with ⟨-, hp⟩ | ⟨-, hp⟩
      · simp only [Tile.Construction.Family.SelectKeyedRoute.incoming] at hp
        split_ifs at hp <;> cases hp
      · simp only [Tile.Construction.Family.SelectKeyedRoute.outgoing] at hp
        split_ifs at hp <;> cases hp
  | head i =>
      rcases Tile.Construction.Family.SelectKeyedRoute.serial_elim _ _ _ _ h with ⟨-, hp⟩ | ⟨-, hp⟩
      · simp only [Tile.Construction.Family.SelectKeyedRoute.incoming] at hp
        split_ifs at hp <;> cases hp
      · simp only [Tile.Construction.Family.SelectKeyedRoute.outgoing] at hp
        split_ifs at hp with hi <;> (try cases hp)
        obtain ⟨iv, hiv⟩ := i
        simp only at hi
        have h50 : iv = 50 := by omega
        subst h50
        rfl

theorem head50_pred (k : Fin 4) (parity : Bool) (key : Key) :
    pred k ⟨parity, key, .head 50⟩ = Tile.Construction.Orientation.SelectKeyedLaunch.input k := rfl

theorem σk_zm : ∀ k : Fin 4, σk k ⟨2, .negative⟩ = ⟨2, .negative⟩ := by decide

/-! ## 2. The cone case -/

/-- A FUP child: the FUP source receiving the `fup` launch. -/
def FupChild (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∃ s' : Tile.Construction.Orientation.Fup.Src, Tile.Construction.Orientation.Fup.tileRaw s' = u ∧
    e.opposite = Tile.Construction.Orientation.Fup.input s'

/-- An even SELECT child: the even station receiving an odd ALIGN/PACE launch. -/
def EvenChild (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∃ (k : Fin 4) (o : Tile.Construction.Orientation.SelectOccurrence.EvenOccurrence k),
    u = o.tile ∧ e.opposite = o.pred

/-- The remaining launch children: the even ALIGN/PACE launches and the `bterm` launches. -/
def LaunchChild (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∃ (k : Fin 4) (parity : Bool) (key : Key),
    (key = .bterm ∨ (parity = false ∧ (key = .align ∨ key = .pace))) ∧
    u e.opposite = some (Tile.Construction.Orientation.SelectKeyedClassifier.queryLabel k parity
        key .launch)

/-- The `ConeLaw` clause of one source, with the launch children. -/
def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨ (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨
        FupChild u e ∨ EvenChild u e ∨ LaunchChild u e

/-- **The keyed-return contact law, every side, parity, key and role.** -/
theorem keyed_case (k : Fin 4) (idx : Index) : Case (.keyed k idx) := by
  intro u e hu hpos
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (renderKeyed k idx) u e at hpos
  obtain ⟨L, hs, hr⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  let perm : Direction 3 ≃ Direction 3 :=
    Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k).val)
  obtain ⟨d, rfl⟩ : ∃ d, σk k d = e := ⟨perm.symm e, Equiv.apply_symm_apply perm e⟩
  obtain ⟨p, hp, hpl⟩ :=
    Tile.Construction.Orientation.SelectKeyedContact.rendered_face_some k idx d L hs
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
        rcases Tile.Construction.Passes.Cbp.FupLaunch.launch_positive_contact k parity u (σk k d) hu
            hpos with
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
            rcases Tile.Construction.Orientation.SelectKeyedLaunch.positive_contact k .align u hu _
                hpos with
              h | ⟨o, ho, hd⟩
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, o, ho, hd⟩)))
    | pace =>
        cases parity with
        | false =>
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, false, .pace, Or.inr ⟨rfl, Or.inr rfl⟩, hr⟩)))
        | true =>
            rcases Tile.Construction.Orientation.SelectKeyedLaunch.positive_contact k .pace u hu _
                hpos with
              h | ⟨o, ho, hd⟩
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k, o, ho, hd⟩)))
  · have hr' : u (σk k d.opposite) =
        some (Tile.Construction.Return.KeyedFibre.keyedLabel k idx.parity idx.key p) := by
      rw [← σk_opp]; exact hr
    rcases Tile.Construction.Return.KeyedFibre.star_fibre k idx.parity idx.key p hl u hu _ hr' with
      ⟨r, hrf, rfl⟩ | ⟨rfl, -⟩
    · have hq : (Tile.Construction.Return.KeyedFibre.σ k).symm (σk k d.opposite) = d.opposite :=
        Equiv.symm_apply_apply _ _
      rw [hq] at hrf
      have hpred := Tile.Construction.Orientation.SelectKeyedOrientation.matched_source_pred k idx
        ⟨idx.parity, idx.key, r⟩ d p hp hin hrf
      exact Or.inr (Or.inl ⟨.keyed k ⟨idx.parity, idx.key, r⟩, rfl, hpred.symm⟩)
    · exact absurd rfl
        (Tile.Construction.Orientation.SelectKeyedContact.outgoing_ne_tail_zero idx.role d _ hp hin)

/-- **Every source of the block satisfies its case.** -/
theorem case : ∀ s : Src, Case s
  | .keyed k idx => keyed_case k idx

end Tile.Construction.Orientation.KeyedChildren

#print axioms Tile.Construction.Orientation.KeyedChildren.launch_role
#print axioms Tile.Construction.Orientation.KeyedChildren.keyed_case
#print axioms Tile.Construction.Orientation.KeyedChildren.case
