/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarTdmRouteRef
import Tile.Section4.Round3.R5StarTdmLabelDir

/-!
# Functionality of the original TDM route receiving relation

Ordinary base labels transport to the checked TDN spelling by phi, followed
by the two-character mode suffix. The TDM.3 launch remains the original
DELAY north17 launch. Existing route constructor heads separate launch
from other labels, independently of the source contexts.

Only typed route-label equality is needed for receiving-face functionality.
Shear uses the original TDM prefix and symbolic right-comma decomposition.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarTdmRouteDir

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.U4.TdmStructuralCore (Pass Mode)
open Tile.Section4.Round3.R5Lift1RouteJ (LR)
open Tile.Section4.Round3.R5TdnRouteJ (EntR allE inLabR spellT)
open Tile.Section4.Round3.R5StarTdmRouteRef (spellTM RecvTMR)
open Tile.Section4.Round3.R5StarTdmSpellInj
  (phi castP modeStr phi_digits pass_lt)
open Tile.Section4.Round3.R5StarTdmLabelDir (modeStr_len)
open Tile.Section4.Round3.R5StarTdnRouteOrient
  (inLab_shallow inLabR_inj)
open Tile.Section4.Round3.R5SpellFaithful
  (NotShear Shallow rsplit_comma)
open Tile.Section4.Round3.R5SpellFaithful2
  (tagsT codeT codeT_lt tagsT_pairwise sep_of_pairwise
    shallow_of_notShear)
open Tile.Section4.Round3.R5StarFOrientCore (Functional)

/-! ## Literal transport for the ten ordinary route constructors -/

local syntax "tdm_route_phi" ident ident : tactic

macro_rules
  | `(tactic| tdm_route_phi $p:ident $μ:ident) => `(tactic| (
      dsimp only [
        spellTM, spellT, modeStr,
        TdmStructuralRouteFamily.resetStart,
        TdmStructuralRouteFamily.tailEdge,
        TdmStructuralRouteFamily.tailFork,
        TdmStructuralRouteFamily.lowerStart,
        TdmStructuralRouteFamily.lowerEdge,
        TdmStructuralRouteFamily.westIn,
        TdmStructuralRouteFamily.westEdge,
        TdmStructuralRouteFamily.westArrive,
        TdmStructuralRouteFamily.upperStart,
        TdmStructuralRouteFamily.headEdge,
        TdmStructuralRouteFamily.routeLabel,
        TdmStructuralRouteFamily.keyed,
        TdmStructuralRouteFamily.routeKey,
        TdmStructuralCore.modeSpell,
        TdmStructuralCore.parityName,
        TdnStructuralCore.resetStart,
        TdnStructuralCore.keyName,
        TdnStructuralCore.parityName,
        TdnStructuralRoute.tailEdge,
        TdnStructuralRoute.tailFork,
        TdnStructuralRoute.lowerStart,
        TdnStructuralRoute.lowerEdge,
        TdnStructuralRoute.westIn,
        TdnStructuralRoute.westEdge,
        TdnStructuralRoute.westArrive,
        TdnStructuralRoute.upperStart,
        TdnStructuralRoute.headEdge,
        TdnStructuralRoute.routeLabel,
        TdnStructuralRoute.keyed,
        R5SpellFaithful.intercalate1,
        R5SpellFaithful.intercalate2,
        R5SpellFaithful.intercalate3,
        R5SpellFaithful.intercalate4,
        castP]
      cases $p:ident <;> cases $μ:ident <;>
        simp [phi, phi_digits, pass_lt]))

theorem phi_resetStart (j : Pass) (μ : Mode) (p : Bool) :
    (spellTM j μ p .resetStart).toList.map phi =
      (spellT (castP j) p .resetStart).toList ++
        (modeStr μ).toList := by
  tdm_route_phi p μ

theorem phi_tailEdge (j : Pass) (μ : Mode) (p : Bool) (i : ℕ) :
    (spellTM j μ p (.tailEdge i)).toList.map phi =
      (spellT (castP j) p (.tailEdge i)).toList ++
        (modeStr μ).toList := by
  tdm_route_phi p μ

theorem phi_tailFork (j : Pass) (μ : Mode) (p : Bool) :
    (spellTM j μ p .tailFork).toList.map phi =
      (spellT (castP j) p .tailFork).toList ++
        (modeStr μ).toList := by
  tdm_route_phi p μ

theorem phi_lowerStart (j : Pass) (μ : Mode) (p f : Bool) :
    (spellTM j μ p (.lowerStart f)).toList.map phi =
      (spellT (castP j) p (.lowerStart f)).toList ++
        (modeStr μ).toList := by
  cases f <;> tdm_route_phi p μ

theorem phi_lowerEdge (j : Pass) (μ : Mode) (p f : Bool) (i : ℕ) :
    (spellTM j μ p (.lowerEdge f i)).toList.map phi =
      (spellT (castP j) p (.lowerEdge f i)).toList ++
        (modeStr μ).toList := by
  cases f <;> tdm_route_phi p μ

theorem phi_westIn (j : Pass) (μ : Mode) (p : Bool) :
    (spellTM j μ p .westIn).toList.map phi =
      (spellT (castP j) p .westIn).toList ++
        (modeStr μ).toList := by
  tdm_route_phi p μ

theorem phi_westEdge (j : Pass) (μ : Mode) (p : Bool) (i : ℕ) :
    (spellTM j μ p (.westEdge i)).toList.map phi =
      (spellT (castP j) p (.westEdge i)).toList ++
        (modeStr μ).toList := by
  tdm_route_phi p μ

theorem phi_westArrive (j : Pass) (μ : Mode) (p : Bool) :
    (spellTM j μ p .westArrive).toList.map phi =
      (spellT (castP j) p .westArrive).toList ++
        (modeStr μ).toList := by
  tdm_route_phi p μ

theorem phi_upperStart (j : Pass) (μ : Mode) (p : Bool) :
    (spellTM j μ p .upperStart).toList.map phi =
      (spellT (castP j) p .upperStart).toList ++
        (modeStr μ).toList := by
  tdm_route_phi p μ

theorem phi_headEdge (j : Pass) (μ : Mode) (p : Bool) (i : ℕ) :
    (spellTM j μ p (.headEdge i)).toList.map phi =
      (spellT (castP j) p (.headEdge i)).toList ++
        (modeStr μ).toList := by
  tdm_route_phi p μ

/-- Only the first two TDM gates launch another TDM pass. -/
theorem phi_launch (j : Pass) (μ : Mode) (p : Bool)
    (hj : j.val < 2) :
    (spellTM j μ p .launch).toList.map phi =
      (spellT (castP j) p .launch).toList ++
        (modeStr μ).toList := by
  have hN : (castP j).val < 11 := pass_lt j
  dsimp only [
    spellTM, spellT,
    TdmStructuralRouteFamily.nextLaunch,
    TdnStructuralCore.nextLaunch]
  simp only [hj, hN, dite_true]
  exact R5StarTdmSpellInj.phi_lo
    (⟨j.val + 1, by omega⟩ : Pass) μ (!p) false false 3

/-- The guard excludes the exceptional launch only from this helper. -/
theorem phi_spellTM (j : Pass) (μ : Mode) (p : Bool) (l : LR)
    (hl : NotShear l) (hj : l = .launch → j.val < 2) :
    (spellTM j μ p l).toList.map phi =
      (spellT (castP j) p l).toList ++ (modeStr μ).toList := by
  cases l with
  | resetStart => exact phi_resetStart j μ p
  | tailEdge i => exact phi_tailEdge j μ p i
  | tailFork => exact phi_tailFork j μ p
  | lowerStart f => exact phi_lowerStart j μ p f
  | lowerEdge f i => exact phi_lowerEdge j μ p f i
  | westIn => exact phi_westIn j μ p
  | westEdge i => exact phi_westEdge j μ p i
  | westArrive => exact phi_westArrive j μ p
  | upperStart => exact phi_upperStart j μ p
  | headEdge i => exact phi_headEdge j μ p i
  | launch => exact phi_launch j μ p (hj rfl)
  | shear l k => exact hl.elim
  | missing => exact hl.elim

/-! ## Existing constructor heads, including the actual DELAY launch -/

theorem spellTM_tag (j : Pass) (μ : Mode) (p : Bool)
    (l : LR) (hl : Shallow l) :
    ∃ r, (spellTM j μ p l).toList =
      tagsT[codeT l]'(codeT_lt hl) ++ r := by
  cases l with
  | launch =>
      dsimp only [spellTM, tagsT, codeT,
        TdmStructuralRouteFamily.nextLaunch]
      split <;>
        dsimp only [TdmStructuralNorth.lo,
          TdmStructuralNorth.localLab, TdmStructuralNorth.baseLab,
          TdmStructuralNorth.rawLab, TdmStructuralCore.modeSpell,
          DelayStructuralNorthSpelling.spell,
          DelayStructuralNorthSpelling.portSpell,
          DelayStructuralNorthSpelling.northBase,
          R5SpellFaithful.intercalate1,
          R5SpellFaithful.intercalate2,
          R5SpellFaithful.intercalate3,
          R5SpellFaithful.intercalate4] <;>
        simp <;> exact ⟨_, rfl⟩
  | _ =>
      first
        | exact absurd hl id
        | (dsimp only [spellTM, tagsT, codeT,
            TdmStructuralRouteFamily.resetStart,
            TdmStructuralRouteFamily.tailEdge,
            TdmStructuralRouteFamily.tailFork,
            TdmStructuralRouteFamily.lowerStart,
            TdmStructuralRouteFamily.lowerEdge,
            TdmStructuralRouteFamily.westIn,
            TdmStructuralRouteFamily.westEdge,
            TdmStructuralRouteFamily.westArrive,
            TdmStructuralRouteFamily.upperStart,
            TdmStructuralRouteFamily.headEdge,
            TdmStructuralRouteFamily.routeLabel,
            TdmStructuralRouteFamily.keyed,
            TdmStructuralCore.modeSpell,
            FamilyF0TdmStructural.shearSpelling,
            R5SpellFaithful.intercalate1,
            R5SpellFaithful.intercalate2,
            R5SpellFaithful.intercalate3,
            R5SpellFaithful.intercalate4]
           simp <;> exact ⟨_, rfl⟩)

/-- Equal shallow spellings determine the same constructor. -/
theorem codeTM_eq {j j' : Pass} {μ μ' : Mode} {p p' : Bool}
    {l l' : LR} (hl : Shallow l) (hl' : Shallow l')
    (h : (spellTM j μ p l).toList =
      (spellTM j' μ' p' l').toList) :
    codeT l = codeT l' := by
  obtain ⟨r, hr⟩ := spellTM_tag j μ p l hl
  obtain ⟨r', hr'⟩ := spellTM_tag j' μ' p' l' hl'
  exact sep_of_pairwise tagsT_pairwise
    (codeT_lt hl) (codeT_lt hl') (hr ▸ hr' ▸ h)

/-- Launch/launch is reflexive, including the TDM.3 DELAY launch. -/
theorem spellTM_inj_base
    (j j' : Pass) (μ μ' : Mode) (p p' : Bool)
    (l l' : LR) (hl : NotShear l) (hl' : NotShear l')
    (h : (spellTM j μ p l).toList =
      (spellTM j' μ' p' l').toList) :
    l = l' := by
  have hc := codeTM_eq
    (shallow_of_notShear hl) (shallow_of_notShear hl') h
  by_cases hlaunch : l = .launch
  · subst l
    cases l' <;> first
      | rfl
      | (dsimp only [codeT] at hc; omega)
  have hlaunch' : l' ≠ .launch := by
    intro he
    subst l'
    cases l <;> first
      | exact hlaunch rfl
      | (dsimp only [codeT] at hc; omega)
  have h1 := congrArg (List.map phi) h
  rw [
    phi_spellTM j μ p l hl (fun he => (hlaunch he).elim),
    phi_spellTM j' μ' p' l' hl' (fun he => (hlaunch' he).elim)]
      at h1
  obtain ⟨h2, -⟩ := List.append_inj' h1
    ((modeStr_len μ).trans (modeStr_len μ').symm)
  exact (R5SpellFaithful2.spellT_inj_base
    (castP j) (castP j') p p' l l' hl hl' h2).2.2

/-! ## The original TDM shear -/

theorem shearTM_toList (j : Pass) (μ : Mode) (p : Bool)
    (l : LR) (k : ℕ) :
    (spellTM j μ p (.shear l k)).toList =
      "c43-r1-shear[tdm,".toList ++
        ((spellTM j μ p l).toList ++
          ',' :: (Nat.toDigits 10 k ++ [']'])) := by
  dsimp only [spellTM, FamilyF0TdmStructural.shearSpelling]
  simp

/-- Independently quantified source contexts; only LR equality is concluded. -/
theorem spellTM_inj
    (j j' : Pass) (μ μ' : Mode) (p p' : Bool)
    (l l' : LR) (hl : Shallow l) (hl' : Shallow l')
    (h : spellTM j μ p l = spellTM j' μ' p' l') :
    l = l' := by
  have h' := congrArg String.toList h
  have hc := codeTM_eq hl hl' h'
  rcases l with
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨a, i⟩ | _ <;>
  rcases l' with
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨b, k⟩ | _
  all_goals first
    | exact absurd hl id
    | exact absurd hl' id
    | (dsimp only [codeT] at hc; omega)
    | exact spellTM_inj_base j j' μ μ' p p' _ _
        trivial trivial h'
    | (
        rw [shearTM_toList, shearTM_toList] at h'
        have h2 := (List.append_cancel_left_eq _ _ _).mp h'
        obtain ⟨hab, rfl⟩ := rsplit_comma i k h2
        have hab' := spellTM_inj_base
          j j' μ μ' p p' a b hl hl' hab
        cases hab'
        rfl)

/-! ## Functionality of the unchanged receiving relation -/

theorem recvTMR_functional : Functional RecvTMR := by
  rintro L d d'
    ⟨j, μ, p, en, hen, rfl, rfl⟩
    ⟨j', μ', p', en', hen', he, rfl⟩
  have hl := spellTM_inj j j' μ μ' p p' _ _
    (inLab_shallow en hen) (inLab_shallow en' hen') he.symm
  rw [inLabR_inj hen hen' hl]

end Tile.Section4.Round3.R5StarTdmRouteDir

#print axioms Tile.Section4.Round3.R5StarTdmRouteDir.phi_spellTM
#print axioms Tile.Section4.Round3.R5StarTdmRouteDir.spellTM_inj
#print axioms Tile.Section4.Round3.R5StarTdmRouteDir.recvTMR_functional

#check @Tile.Section4.Round3.R5StarTdmRouteDir.spellTM_inj
#check @Tile.Section4.Round3.R5StarTdmRouteDir.recvTMR_functional
