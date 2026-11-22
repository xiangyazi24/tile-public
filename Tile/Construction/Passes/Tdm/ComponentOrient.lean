/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Tdm.RouteDir
import Tile.Construction.Passes.Tdm.LabelDir
import Tile.Construction.Passes.Tdn.ComponentOrient

/-!
# Functionality, safety, and orientation of the original TDM component

Station and route contexts are independent. Equality of actual spellings
is transported to the checked TDN station-route theorem. The exceptional
TDM.3 launch keeps the original DELAY north17 spelling, and the TDM shear
prefix is parsed before transporting the crossed labels.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.ComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Tdm.Core (Pass Mode)
open Tile.Construction.Passes.Lift.Lift1J (LL)
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)
open Tile.Construction.Passes.Tdn.StructJ (GLab spellG dirG)
open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR spellT)
open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)
open Tile.Construction.Passes.Delay.SpellFaithful2 (tagsT codeT codeT_lt)
open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN tagsN Shp shp_of_code
  shearN_form spellG_head codeG_lt ne_of_all_incomp)
open Tile.Construction.Passes.Tdm.StationRef (spellM)
open Tile.Construction.Passes.Tdm.SpellInj (phi phi_digits castP modeStr)
open Tile.Construction.Passes.Tdm.LabelDir (spellGM setP dirG_setP canon_setP
  phi_spellGM modeStr_len shearM_toList phi_shear_head tdm_head_incomp
  RecvM recvM_functional)
open Tile.Construction.Passes.Tdm.RouteRef (spellTM RecvTMR)
open Tile.Construction.Passes.Tdm.RouteDir (phi_spellTM shearTM_toList recvTMR_functional)
open Tile.Construction.Passes.Tdn.RouteOrient (inLab_shallow)
open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)
open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_br)
open Tile.Construction.Travel.TrvComponentOrient (FrameSafe fs_append)

/-! The exact DELAY receiver launch; the original state is kept symbolic. -/

def delayBase (p : Bool) : String :=
  Tile.Construction.Passes.Delay.NorthSpelling.portSpell
    (.lo (Tile.Construction.Passes.Tdm.RouteFamily.delayParity (!p))
        Tile.Construction.Passes.Delay.Control.initial 3)

theorem delay_name_head (s : Tile.Construction.Passes.Delay.Control.DState) :
    ∃ r, Tile.Construction.Passes.Delay.Control.stateName s = "DLY." ++ r := by
  rcases s with ⟨v, hv⟩
  cases v with
  | idle q =>
      refine ⟨"I" ++ toString q.val, ?_⟩
      dsimp only [Tile.Construction.Passes.Delay.Control.stateName]
      rw [show "DLY.I" = "DLY." ++ "I" by decide] <;>
        exact String.append_assoc
  | output q f b c =>
      refine ⟨"O" ++ toString q.val ++ (if f then "F" else "") ++
        "p" ++ Tile.Construction.Passes.Delay.Control.bitName b ++
        "s" ++ Tile.Construction.Passes.Delay.Control.bitName c, ?_⟩
      dsimp only [Tile.Construction.Passes.Delay.Control.stateName]
      rw [show "DLY.O" = "DLY." ++ "O" by decide] <;>
        simp only [String.append_assoc]

theorem phi_delay_name (s : Tile.Construction.Passes.Delay.Control.DState) :
    (Tile.Construction.Passes.Delay.Control.stateName s).toList.map phi =
      (Tile.Construction.Passes.Delay.Control.stateName s).toList := by
  rcases s with ⟨v, hv⟩
  cases v with
  | idle q =>
      dsimp only [Tile.Construction.Passes.Delay.Control.stateName]
      simp [phi, phi_digits]
  | output q f b c =>
      dsimp only [Tile.Construction.Passes.Delay.Control.stateName,
          Tile.Construction.Passes.Delay.Control.bitName]
      cases f <;> cases b <;> cases c <;> simp [phi, phi_digits]

theorem modeStr_phi (μ : Mode) : (modeStr μ).toList.map phi = (modeStr μ).toList := by
  cases μ <;> decide

theorem final_launch (j : Pass) (μ : Mode) (p : Bool) (hj : ¬ j.val < 2) :
    spellTM j μ p .launch = delayBase p ++ modeStr μ := by
  change Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j μ p = _
  dsimp only [Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch]
  rw [dif_neg hj]
  cases μ <;>
    simp [Tile.Construction.Passes.Delay.NorthSpelling.spell,
        Tile.Construction.Passes.Tdm.RouteFamily.delayMode,
      Tile.Construction.Passes.Delay.WestSpelling.modeSpell, modeStr, delayBase,
          String.append_assoc]

theorem phi_delayBase (p : Bool) :
    (delayBase p).toList.map phi = (delayBase p).toList := by
  dsimp only [delayBase, Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
    Tile.Construction.Passes.Delay.NorthSpelling.northBase,
        Tile.Construction.Passes.Delay.Control.sourceStateName,
    Tile.Construction.Passes.Tdm.RouteFamily.delayParity,
        Tile.Construction.Passes.Delay.WestSpelling.paritySpell]
  cases p <;> simp [phi, phi_delay_name, phi_digits]

theorem delayBase_head (p : Bool) :
    ∃ r, (delayBase p).toList = tagsN[0]'(by decide) ++ r := by
  dsimp only [delayBase, Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
    Tile.Construction.Passes.Delay.NorthSpelling.northBase]
  simp only [String.toList_append, List.append_assoc]
  exact ⟨_, rfl⟩

theorem lo_ne_delay (j : Tile.Construction.Passes.Tdn.Core.Pass)
    (p : Bool) (n : ℕ) (p0 : Bool) :
    Tile.Construction.Passes.Tdn.Core.lo j p n ≠ delayBase p0 := by
  intro h
  obtain ⟨r, hr⟩ := delay_name_head Tile.Construction.Passes.Delay.Control.initial
  have h' := congrArg String.toList h
  dsimp only [Tile.Construction.Passes.Tdn.Core.lo,
    Tile.Construction.Passes.Tdn.Core.northBase,
    Tile.Construction.Passes.Tdn.Core.stateName,
    Tile.Construction.Passes.Tdn.Core.parityName,
    Tile.Construction.Passes.Tdn.Core.passName,
    delayBase, Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
    Tile.Construction.Passes.Delay.NorthSpelling.northBase,
    Tile.Construction.Passes.Delay.Control.sourceStateName] at h'
  rw [hr] at h'
  cases p <;> cases p0 <;>
    simp [Tile.Construction.Passes.Tdm.RouteFamily.delayParity,
      Tile.Construction.Passes.Delay.WestSpelling.paritySpell] at h'

theorem stationN_ne_delay (γ : GLab) (hγ : CanonN γ = true) (p : Bool) :
    spellG γ ≠ delayBase p := by
  intro h
  obtain ⟨r, hr⟩ := delayBase_head p
  have hc := Tile.Construction.Passes.Tdn.ComponentOrient.code_of_head (γ := γ) (k := 0)
    (by decide) ((congrArg String.toList h).trans hr)
  have hs : NSN γ = true :=
    Tile.Construction.Passes.Tdn.ComponentOrient.nsn_of_code hγ (by rw [hc]; decide)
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
    (jN : Tile.Construction.Passes.Tdn.Core.Pass) (pN bN : Bool) (aN : LL) (kN : ℕ)
    (h : (spellTM jr ν p l).toList =
      (spellGM jm μ (.prv jN pN bN (.shear aN kN))).toList) : False := by
  have hsl := Tile.Construction.Passes.Delay.SpellFaithful2.shallow_of_notShear hl
  obtain ⟨r, hr⟩ := Tile.Construction.Passes.Tdm.RouteDir.spellTM_tag jr ν p l hsl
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
        cases aN <;> simp_all [CanonN, NSN, Tile.Construction.Passes.Delay.SpellFaithful2.privBase]
      cases l with
      | missing => exact (hl : False).elim
      | shear aR kR =>
          have h' := congrArg String.toList h
          rw [shearM_toList, shearTM_toList] at h'
          have h2 := (List.append_cancel_left_eq _ _ _).mp h'
          obtain ⟨hab, rfl⟩ := Tile.Construction.Passes.Lift.SpellFaithful.rsplit_comma kN kR h2
          have ht := base_transport jm μ (.prv jN pN bN aN) hc.1 hc.2
            jr ν p aR hl (String.toList_inj.mp hab)
          change Tile.Construction.Passes.Tdn.Core.shearSpelling
            (spellG (setP (castP jm) (.prv jN pN bN aN))) kN =
            Tile.Construction.Passes.Tdn.Core.shearSpelling
              (spellT (castP jr) p aR) kN
          exact congrArg (fun s => Tile.Construction.Passes.Tdn.Core.shearSpelling s kN) ht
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
  exact Tile.Construction.Passes.Tdn.ComponentOrient.station_route (setP (castP jm) γ)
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
    FrameSafe (Tile.Construction.Passes.Tdm.Core.modeSpell μ base) := mode_suffix_fs μ base

theorem spellM_fs (jm : Pass) (μ : Mode) (p b : Bool) (l : LL) (hl : l ≠ .missing) :
    FrameSafe (spellM jm μ p b l) := by
  cases l with
  | missing => exact absurd rfl hl
  | shear l k =>
      left
      dsimp only [spellM, Tile.Construction.Family.F0Tdm.shearSpelling]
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
      dsimp only [spellTM, Tile.Construction.Family.F0Tdm.shearSpelling]
      apply endsBr_append
      exact endsBr_br
  | launch =>
      by_cases hj : jr.val < 2
      · change FrameSafe (Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch jr ν p)
        dsimp only [Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch]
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
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock) :
    ∃ i, OrientedBy RecvTdm t i ∧ (t i).isSome = true := by
  rw [Tile.Construction.Passes.Tdm.PassFamily.component_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hg) | hf) | hr
  · obtain ⟨j, μ, p, b, en, hen, rfl⟩ :=
      Tile.Construction.Passes.Tdm.StationRef.mem_station_cases t (Or.inl hs)
    exact ⟨en.ind, Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inl h)
      (Tile.Construction.Passes.Tdm.LabelDir.station_oriented j μ p b en hen),
      Tile.Construction.Passes.Tdm.LabelDir.in_some j μ p b en hen⟩
  · obtain ⟨j, μ, p, b, en, hen, rfl⟩ :=
      Tile.Construction.Passes.Tdm.StationRef.mem_station_cases t (Or.inr (Or.inl hg))
    exact ⟨en.ind, Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inl h)
      (Tile.Construction.Passes.Tdm.LabelDir.station_oriented j μ p b en hen),
      Tile.Construction.Passes.Tdm.LabelDir.in_some j μ p b en hen⟩
  · obtain ⟨j, μ, p, b, en, hen, rfl⟩ :=
      Tile.Construction.Passes.Tdm.StationRef.mem_station_cases t (Or.inr (Or.inr hf))
    exact ⟨en.ind, Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inl h)
      (Tile.Construction.Passes.Tdm.LabelDir.station_oriented j μ p b en hen),
      Tile.Construction.Passes.Tdm.LabelDir.in_some j μ p b en hen⟩
  · obtain ⟨j, μ, p, en, hen, rfl⟩ := Tile.Construction.Passes.Tdm.RouteRef.mem_route_cases t hr
    exact ⟨en.ind, Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inr h)
      (Tile.Construction.Passes.Tdm.RouteRef.route_oriented j μ p en hen),
      Tile.Construction.Passes.Tdm.RouteRef.in_some j μ p en hen⟩

theorem tdm_framed {T U : PhysicalTile 3 String} {i i' : Direction 3}
    (hT : OrientedBy RecvTdm T i) (hU : OrientedBy RecvTdm U i')
    (j j' : Fin 4) (e : Direction 3) (L : String)
    (h1 : Tile.Construction.Frames.Frozen.tile j T e = some L)
    (h2 : Tile.Construction.Frames.Frozen.tile j' U e.opposite = some L)
    (he : e ≠ Tile.Construction.Travel.TrvStationOrient.rot j i) :
    j = j' ∧ e.opposite = Tile.Construction.Travel.TrvStationOrient.rot j' i' :=
  Tile.Construction.Family.FOrientCore.framed recvTdm_functional recvTdm_safe hT hU j j' e L h1 h2
      he

end Tile.Construction.Passes.Tdm.ComponentOrient

#print axioms Tile.Construction.Passes.Tdm.ComponentOrient.station_route
#print axioms Tile.Construction.Passes.Tdm.ComponentOrient.recvTdm_functional
#print axioms Tile.Construction.Passes.Tdm.ComponentOrient.recvTdm_safe
#print axioms Tile.Construction.Passes.Tdm.ComponentOrient.tdm_oriented
#print axioms Tile.Construction.Passes.Tdm.ComponentOrient.tdm_framed

#check @Tile.Construction.Passes.Tdm.ComponentOrient.station_route
#check @Tile.Construction.Passes.Tdm.ComponentOrient.recvTdm_functional
#check @Tile.Construction.Passes.Tdm.ComponentOrient.recvTdm_safe
#check @Tile.Construction.Passes.Tdm.ComponentOrient.tdm_oriented
#check @Tile.Construction.Passes.Tdm.ComponentOrient.tdm_framed
