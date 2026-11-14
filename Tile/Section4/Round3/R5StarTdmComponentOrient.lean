/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarTdmRouteDir
import Tile.Section4.Round3.R5StarTdmLabelDir
import Tile.Section4.Round3.R5StarTdnComponentOrient

/-!
# Functionality, safety, and orientation of the original TDM component

Station and route contexts are independent. Equality of actual spellings
is transported to the checked TDN station-route theorem. The exceptional
TDM.3 launch keeps the original DELAY north17 spelling, and the TDM shear
prefix is parsed before transporting the crossed labels.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarTdmComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Tile.Section4.U4.TdmStructuralCore (Pass Mode)
open Tile.Section4.Round3.R5Lift1J (LL)
open Tile.Section4.Round3.R5Lift1RouteJ (LR)
open Tile.Section4.Round3.R5TdnStructJ (GLab spellG dirG)
open Tile.Section4.Round3.R5TdnRouteJ (EntR allE inLabR spellT)
open Tile.Section4.Round3.R5SpellFaithful (NotShear Shallow)
open Tile.Section4.Round3.R5SpellFaithful2 (tagsT codeT codeT_lt)
open Tile.Section4.Round3.R5SpellFaithful3 (CanonN NSN tagsN Shp shp_of_code
  shearN_form spellG_head codeG_lt ne_of_all_incomp)
open Tile.Section4.Round3.R5StarTdmStationRef (spellM)
open Tile.Section4.Round3.R5StarTdmSpellInj (phi phi_digits castP modeStr)
open Tile.Section4.Round3.R5StarTdmLabelDir (spellGM setP dirG_setP canon_setP
  phi_spellGM modeStr_len shearM_toList phi_shear_head tdm_head_incomp
  RecvM recvM_functional)
open Tile.Section4.Round3.R5StarTdmRouteRef (spellTM RecvTMR)
open Tile.Section4.Round3.R5StarTdmRouteDir (phi_spellTM shearTM_toList recvTMR_functional)
open Tile.Section4.Round3.R5StarTdnRouteOrient (inLab_shallow)
open Tile.Section4.Round3.R5StarFOrientCore (OrientedBy Functional Safe)
open Tile.Section4.Round3.R5StarTrvStationOrient (EndsBr endsBr_append endsBr_br)
open Tile.Section4.Round3.R5StarTrvComponentOrient (FrameSafe fs_append)

/-! The exact DELAY receiver launch; the original state is kept symbolic. -/

def delayBase (p : Bool) : String :=
  DelayStructuralNorthSpelling.portSpell
    (.lo (TdmStructuralRouteFamily.delayParity (!p)) DelayStructuralControl.initial 3)

theorem delay_name_head (s : DelayStructuralControl.DState) :
    ∃ r, DelayStructuralControl.stateName s = "DLY." ++ r := by
  rcases s with ⟨v, hv⟩
  cases v with
  | idle q =>
      refine ⟨"I" ++ toString q.val, ?_⟩
      dsimp only [DelayStructuralControl.stateName]
      rw [show "DLY.I" = "DLY." ++ "I" by decide] <;>
        exact String.append_assoc
  | output q f b c =>
      refine ⟨"O" ++ toString q.val ++ (if f then "F" else "") ++
        "p" ++ DelayStructuralControl.bitName b ++
        "s" ++ DelayStructuralControl.bitName c, ?_⟩
      dsimp only [DelayStructuralControl.stateName]
      rw [show "DLY.O" = "DLY." ++ "O" by decide] <;>
        simp only [String.append_assoc]

theorem phi_delay_name (s : DelayStructuralControl.DState) :
    (DelayStructuralControl.stateName s).toList.map phi =
      (DelayStructuralControl.stateName s).toList := by
  rcases s with ⟨v, hv⟩
  cases v with
  | idle q =>
      dsimp only [DelayStructuralControl.stateName]
      simp [phi, phi_digits]
  | output q f b c =>
      dsimp only [DelayStructuralControl.stateName, DelayStructuralControl.bitName]
      cases f <;> cases b <;> cases c <;> simp [phi, phi_digits]

theorem modeStr_phi (μ : Mode) : (modeStr μ).toList.map phi = (modeStr μ).toList := by
  cases μ <;> decide

theorem final_launch (j : Pass) (μ : Mode) (p : Bool) (hj : ¬ j.val < 2) :
    spellTM j μ p .launch = delayBase p ++ modeStr μ := by
  change TdmStructuralRouteFamily.nextLaunch j μ p = _
  dsimp only [TdmStructuralRouteFamily.nextLaunch]
  rw [dif_neg hj]
  cases μ <;>
    simp [DelayStructuralNorthSpelling.spell, TdmStructuralRouteFamily.delayMode,
      DelayStructuralWestSpelling.modeSpell, modeStr, delayBase, String.append_assoc]

theorem phi_delayBase (p : Bool) :
    (delayBase p).toList.map phi = (delayBase p).toList := by
  dsimp only [delayBase, DelayStructuralNorthSpelling.portSpell,
    DelayStructuralNorthSpelling.northBase, DelayStructuralControl.sourceStateName,
    TdmStructuralRouteFamily.delayParity, DelayStructuralWestSpelling.paritySpell]
  cases p <;> simp [phi, phi_delay_name, phi_digits]

theorem delayBase_head (p : Bool) :
    ∃ r, (delayBase p).toList = tagsN[0]'(by decide) ++ r := by
  dsimp only [delayBase, DelayStructuralNorthSpelling.portSpell,
    DelayStructuralNorthSpelling.northBase]
  simp only [String.toList_append, List.append_assoc]
  exact ⟨_, rfl⟩

theorem lo_ne_delay (j : Tile.Section4.U4.TdnStructuralCore.Pass)
    (p : Bool) (n : ℕ) (p0 : Bool) :
    Tile.Section4.U4.TdnStructuralCore.lo j p n ≠ delayBase p0 := by
  intro h
  obtain ⟨r, hr⟩ := delay_name_head DelayStructuralControl.initial
  have h' := congrArg String.toList h
  dsimp only [Tile.Section4.U4.TdnStructuralCore.lo,
    Tile.Section4.U4.TdnStructuralCore.northBase,
    Tile.Section4.U4.TdnStructuralCore.stateName,
    Tile.Section4.U4.TdnStructuralCore.parityName,
    Tile.Section4.U4.TdnStructuralCore.passName,
    delayBase, DelayStructuralNorthSpelling.portSpell,
    DelayStructuralNorthSpelling.northBase,
    DelayStructuralControl.sourceStateName] at h'
  rw [hr] at h'
  cases p <;> cases p0 <;>
    simp [TdmStructuralRouteFamily.delayParity,
      DelayStructuralWestSpelling.paritySpell] at h'

theorem stationN_ne_delay (γ : GLab) (hγ : CanonN γ = true) (p : Bool) :
    spellG γ ≠ delayBase p := by
  intro h
  obtain ⟨r, hr⟩ := delayBase_head p
  have hc := R5StarTdnComponentOrient.code_of_head (γ := γ) (k := 0)
    (by decide) ((congrArg String.toList h).trans hr)
  have hs : NSN γ = true :=
    R5StarTdnComponentOrient.nsn_of_code hγ (by rw [hc]; decide)
  have hsh : Shp 0 γ := hc ▸ shp_of_code γ hγ hs
  obtain ⟨j, p', n, rfl⟩ := hsh
  exact lo_ne_delay j p' n p h

theorem baseM_ne_final (jm : Pass) (μ : Mode) (γ : GLab)
    (hγ : CanonN γ = true) (hs : NSN γ = true)
    (jr : Pass) (ν : Mode) (p : Bool) (hj : ¬ jr.val < 2)
    (h : spellGM jm μ γ = spellTM jr ν p .launch) : False := by
  rw [final_launch jr ν p hj] at h
  have h1 := congrArg (fun s : String => s.toList.map phi) h
  rw [phi_spellGM jm μ γ hγ hs] at h1
  simp only [String.toList_append, List.map_append, phi_delayBase, modeStr_phi] at h1
  obtain ⟨hb, -⟩ := List.append_inj' h1 ((modeStr_len μ).trans (modeStr_len ν).symm)
  exact stationN_ne_delay (setP (castP jm) γ) ((canon_setP _ γ).trans hγ) p
    (String.toList_inj.mp hb)

/-! Ordinary transport and the literal TDM shear head. -/

theorem base_transport (jm : Pass) (μ : Mode) (γ : GLab)
    (hγ : CanonN γ = true) (hs : NSN γ = true)
    (jr : Pass) (ν : Mode) (p : Bool) (l : LR) (hl : NotShear l)
    (h : spellGM jm μ γ = spellTM jr ν p l) :
    spellG (setP (castP jm) γ) = spellT (castP jr) p l := by
  have hlaunch : l = .launch → jr.val < 2 := by
    intro hl0
    subst l
    by_contra hj
    exact baseM_ne_final jm μ γ hγ hs jr ν p hj h
  have h1 := congrArg (fun s : String => s.toList.map phi) h
  rw [phi_spellGM jm μ γ hγ hs, phi_spellTM jr ν p l hl hlaunch] at h1
  obtain ⟨hb, -⟩ := List.append_inj' h1 ((modeStr_len μ).trans (modeStr_len ν).symm)
  exact String.toList_inj.mp hb

theorem station_base_ne_route_shear (jm : Pass) (μ : Mode) (γ : GLab)
    (hγ : CanonN γ = true) (hs : NSN γ = true)
    (jr : Pass) (ν : Mode) (p : Bool) (l : LR) (k : ℕ)
    (h : (spellGM jm μ γ).toList = (spellTM jr ν p (.shear l k)).toList) : False := by
  have h1 := congrArg (List.map phi) h
  rw [phi_spellGM jm μ γ hγ hs, shearTM_toList, List.map_append, phi_shear_head] at h1
  obtain ⟨r, hr⟩ := spellG_head (setP (castP jm) γ)
  rw [hr, List.append_assoc] at h1
  exact ne_of_all_incomp tdm_head_incomp (codeG_lt _) h1

theorem route_tdm_head_incomp : ∀ (c : ℕ) (hc : c < 12), c ≠ 11 →
    ¬ tagsT[c]'hc <+: "c43-r1-shear[tdm,".toList ∧
    ¬ "c43-r1-shear[tdm,".toList <+: tagsT[c]'hc := by decide

theorem route_base_ne_station_shear (jr : Pass) (ν : Mode) (p : Bool)
    (l : LR) (hl : NotShear l) (jm : Pass) (μ : Mode)
    (jN : Tile.Section4.U4.TdnStructuralCore.Pass) (pN bN : Bool) (aN : LL) (kN : ℕ)
    (h : (spellTM jr ν p l).toList =
      (spellGM jm μ (.prv jN pN bN (.shear aN kN))).toList) : False := by
  have hsl := R5SpellFaithful2.shallow_of_notShear hl
  obtain ⟨r, hr⟩ := R5StarTdmRouteDir.spellTM_tag jr ν p l hsl
  have hn : codeT l ≠ 11 := by
    cases l <;> first | exact (hl : False).elim | (dsimp only [codeT]; decide)
  have hsep := route_tdm_head_incomp (codeT l) (codeT_lt hsl) hn
  have hp1 : tagsT[codeT l]'(codeT_lt hsl) <+: (spellTM jr ν p l).toList := by
    rw [hr]
    exact List.prefix_append _ _
  have hp2 : "c43-r1-shear[tdm,".toList <+: (spellTM jr ν p l).toList := by
    rw [h, shearM_toList]
    exact List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix hp1 hp2 with he | he
  · exact hsep.1 he
  · exact hsep.2 he

/-- The conclusion follows from equal actual spellings, including under one shear. -/
theorem spellGM_TM_transport (jm : Pass) (μ : Mode) (γ : GLab)
    (hγ : CanonN γ = true) (jr : Pass) (ν : Mode) (p : Bool)
    (l : LR) (hl : Shallow l) (h : spellGM jm μ γ = spellTM jr ν p l) :
    spellG (setP (castP jm) γ) = spellT (castP jr) p l := by
  cases hs : NSN γ with
  | false =>
      obtain ⟨jN, pN, bN, aN, kN, rfl⟩ := shearN_form hs
      have hc : CanonN (.prv jN pN bN aN) = true ∧
          NSN (.prv jN pN bN aN) = true := by
        cases aN <;> simp_all [CanonN, NSN, R5SpellFaithful2.privBase]
      cases l with
      | missing => exact (hl : False).elim
      | shear aR kR =>
          have h' := congrArg String.toList h
          rw [shearM_toList, shearTM_toList] at h'
          have h2 := (List.append_cancel_left_eq _ _ _).mp h'
          obtain ⟨hab, rfl⟩ := R5SpellFaithful.rsplit_comma kN kR h2
          have ht := base_transport jm μ (.prv jN pN bN aN) hc.1 hc.2
            jr ν p aR hl (String.toList_inj.mp hab)
          change Tile.Section4.U4.TdnStructuralCore.shearSpelling
            (spellG (setP (castP jm) (.prv jN pN bN aN))) kN =
            Tile.Section4.U4.TdnStructuralCore.shearSpelling
              (spellT (castP jr) p aR) kN
          exact congrArg (fun s => Tile.Section4.U4.TdnStructuralCore.shearSpelling s kN) ht
      | _ =>
          exact (route_base_ne_station_shear jr ν p _ (by trivial)
            jm μ jN pN bN aN kN (congrArg String.toList h).symm).elim
  | true =>
      cases l with
      | missing => exact (hl : False).elim
      | shear aR kR =>
          exact (station_base_ne_route_shear jm μ γ hγ hs jr ν p aR kR
            (congrArg String.toList h)).elim
      | _ => exact base_transport jm μ γ hγ hs jr ν p _ (by trivial) h

/-- The station and route contexts are independent. -/
theorem station_route (jm : Pass) (μ : Mode) (γ : GLab) (hγ : CanonN γ = true)
    (jr : Pass) (ν : Mode) (p : Bool) (en : EntR) (hen : en ∈ allE)
    (h : spellGM jm μ γ = spellTM jr ν p (inLabR en)) : dirG γ = en.ind := by
  have ht := spellGM_TM_transport jm μ γ hγ jr ν p (inLabR en)
    (inLab_shallow en hen) h
  rw [← dirG_setP (castP jm) γ]
  exact R5StarTdnComponentOrient.station_route (setP (castP jm) γ)
    ((canon_setP _ γ).trans hγ) (castP jr) p en hen ht

/-! The component receiving relation. -/

def RecvTdm (L : String) (d : Direction 3) : Prop := RecvM L d ∨ RecvTMR L d

theorem recvTdm_functional : Functional RecvTdm := by
  rintro L d d' (h | h) (h' | h')
  · exact recvM_functional L d d' h h'
  · obtain ⟨jm, μ, γ, hγ, rfl, rfl⟩ := h
    obtain ⟨jr, ν, p, en, hen, he, rfl⟩ := h'
    exact station_route jm μ γ hγ jr ν p en hen he.symm
  · obtain ⟨jm, μ, γ, hγ, rfl, rfl⟩ := h'
    obtain ⟨jr, ν, p, en, hen, he, rfl⟩ := h
    exact (station_route jm μ γ hγ jr ν p en hen he.symm).symm
  · exact recvTMR_functional L d d' h h'

/-! Every actual label is safe for the existing frame suffix. -/

theorem mode_suffix_fs (μ : Mode) (base : String) : FrameSafe (base ++ modeStr μ) :=
  fs_append _ _ (by cases μ <;> decide) (by cases μ <;> decide)

theorem modeSpell_fs (μ : Mode) (base : String) :
    FrameSafe (TdmStructuralCore.modeSpell μ base) := mode_suffix_fs μ base

theorem spellM_fs (jm : Pass) (μ : Mode) (p b : Bool) (l : LL) (hl : l ≠ .missing) :
    FrameSafe (spellM jm μ p b l) := by
  cases l with
  | missing => exact absurd rfl hl
  | shear l k =>
      left
      dsimp only [spellM, FamilyF0TdmStructural.shearSpelling]
      apply endsBr_append
      exact endsBr_br
  | guide g => cases g <;> exact modeSpell_fs μ _
  | _ => exact modeSpell_fs μ _

theorem spellGM_fs (jm : Pass) (μ : Mode) (γ : GLab) (hγ : CanonN γ = true) :
    FrameSafe (spellGM jm μ γ) := by
  rcases γ with ⟨j, p, l⟩ | ⟨j, p, b, l⟩
  · by_cases hm : l = .missing
    · subst l
      exact absurd hγ (Bool.eq_false_iff.mp rfl)
    · exact spellM_fs jm μ p false l hm
  · by_cases hm : l = .missing
    · subst l
      exact absurd hγ (Bool.eq_false_iff.mp rfl)
    · exact spellM_fs jm μ p b l hm

theorem route_fs (jr : Pass) (ν : Mode) (p : Bool) (l : LR) (hl : Shallow l) :
    FrameSafe (spellTM jr ν p l) := by
  cases l with
  | missing => exact (hl : False).elim
  | shear a k =>
      left
      dsimp only [spellTM, FamilyF0TdmStructural.shearSpelling]
      apply endsBr_append
      exact endsBr_br
  | launch =>
      by_cases hj : jr.val < 2
      · change FrameSafe (TdmStructuralRouteFamily.nextLaunch jr ν p)
        dsimp only [TdmStructuralRouteFamily.nextLaunch]
        rw [dif_pos hj]
        exact modeSpell_fs ν _
      · rw [final_launch jr ν p hj]
        exact mode_suffix_fs ν _
  | _ => exact modeSpell_fs ν _

theorem recvTdm_safe : Safe RecvTdm := by
  rintro L d (⟨jm, μ, γ, hγ, rfl, -⟩ | ⟨jr, ν, p, en, hen, rfl, -⟩)
  · exact spellGM_fs jm μ γ hγ
  · exact route_fs jr ν p _ (inLab_shallow en hen)

/-! The exact original component, including Guide, fork and sheared routes. -/

theorem tdm_oriented (t : PhysicalTile 3 String)
    (ht : t ∈ TdmStructuralPassFamily.componentFamily.stock) :
    ∃ i, OrientedBy RecvTdm t i ∧ (t i).isSome = true := by
  rw [TdmStructuralPassFamily.component_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hg) | hf) | hr
  · obtain ⟨j, μ, p, b, en, hen, rfl⟩ :=
      R5StarTdmStationRef.mem_station_cases t (Or.inl hs)
    exact ⟨en.ind, R5StarFOrientCore.mono (fun _ _ h => Or.inl h)
      (R5StarTdmLabelDir.station_oriented j μ p b en hen),
      R5StarTdmLabelDir.in_some j μ p b en hen⟩
  · obtain ⟨j, μ, p, b, en, hen, rfl⟩ :=
      R5StarTdmStationRef.mem_station_cases t (Or.inr (Or.inl hg))
    exact ⟨en.ind, R5StarFOrientCore.mono (fun _ _ h => Or.inl h)
      (R5StarTdmLabelDir.station_oriented j μ p b en hen),
      R5StarTdmLabelDir.in_some j μ p b en hen⟩
  · obtain ⟨j, μ, p, b, en, hen, rfl⟩ :=
      R5StarTdmStationRef.mem_station_cases t (Or.inr (Or.inr hf))
    exact ⟨en.ind, R5StarFOrientCore.mono (fun _ _ h => Or.inl h)
      (R5StarTdmLabelDir.station_oriented j μ p b en hen),
      R5StarTdmLabelDir.in_some j μ p b en hen⟩
  · obtain ⟨j, μ, p, en, hen, rfl⟩ := R5StarTdmRouteRef.mem_route_cases t hr
    exact ⟨en.ind, R5StarFOrientCore.mono (fun _ _ h => Or.inr h)
      (R5StarTdmRouteRef.route_oriented j μ p en hen),
      R5StarTdmRouteRef.in_some j μ p en hen⟩

/-- The within-component bond law from the original orientation core. -/
theorem tdm_pair {T U : PhysicalTile 3 String} {i i' : Direction 3}
    (hT : OrientedBy RecvTdm T i) (hU : OrientedBy RecvTdm U i')
    (e : Direction 3) (L : String)
    (h1 : T e = some L) (h2 : U e.opposite = some L) (he : e ≠ i) :
    e.opposite = i' :=
  R5StarFOrientCore.pair recvTdm_functional hT hU e L h1 h2 he

theorem tdm_framed {T U : PhysicalTile 3 String} {i i' : Direction 3}
    (hT : OrientedBy RecvTdm T i) (hU : OrientedBy RecvTdm U i')
    (j j' : Fin 4) (e : Direction 3) (L : String)
    (h1 : FrozenFrames.tile j T e = some L)
    (h2 : FrozenFrames.tile j' U e.opposite = some L)
    (he : e ≠ R5StarTrvStationOrient.rot j i) :
    j = j' ∧ e.opposite = R5StarTrvStationOrient.rot j' i' :=
  R5StarFOrientCore.framed recvTdm_functional recvTdm_safe hT hU j j' e L h1 h2 he

end Tile.Section4.Round3.R5StarTdmComponentOrient

#print axioms Tile.Section4.Round3.R5StarTdmComponentOrient.station_route
#print axioms Tile.Section4.Round3.R5StarTdmComponentOrient.recvTdm_functional
#print axioms Tile.Section4.Round3.R5StarTdmComponentOrient.recvTdm_safe
#print axioms Tile.Section4.Round3.R5StarTdmComponentOrient.tdm_oriented
#print axioms Tile.Section4.Round3.R5StarTdmComponentOrient.tdm_pair
#print axioms Tile.Section4.Round3.R5StarTdmComponentOrient.tdm_framed

#check @Tile.Section4.Round3.R5StarTdmComponentOrient.station_route
#check @Tile.Section4.Round3.R5StarTdmComponentOrient.recvTdm_functional
#check @Tile.Section4.Round3.R5StarTdmComponentOrient.recvTdm_safe
#check @Tile.Section4.Round3.R5StarTdmComponentOrient.tdm_oriented
#check @Tile.Section4.Round3.R5StarTdmComponentOrient.tdm_pair
#check @Tile.Section4.Round3.R5StarTdmComponentOrient.tdm_framed
