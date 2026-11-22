/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Tdm.SpellInj

/-!
# The receiving direction of a TDM station label, and the TDM stations are oriented

`spellGM jm μ γ`: the TDM spelling (pass `jm`, mode `μ`) of a TDN-reference station label `γ`
(its TDN pass is not read).  `RecvM L d`: `L = spellGM jm μ γ` for a canonical `γ` with
`dirG γ = d`.

* **`spellGM_dir`**: equal TDM station spellings of canonical labels have equal receiving faces.
  Non-shear labels: the transport `Tile.Construction.Passes.Tdm.SpellInj.phi_spellM` gives equal
  modes and equal TDN spellings, then `Tile.Construction.Probe.SpellFaithful3.spellN_inj`; shear
  labels: the crossed labels by `rsplit_comma`; a shear label against a non-shear label: the TDM
  shear head `c43-r1-shear[tdm,` is incomparable with every TDN station head.
* **`station_oriented`**: every TDM station entry tile `strTileM j μ p b en` is
  `OrientedBy RecvM` on its receiving face (the TDN station geometry,
  `Tile.Construction.Passes.Tdn.StationOrient`).

No `sorry`, `axiom` or `native_decide`; `decide` only on literal heads and characters.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.LabelDir

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Tdm.Core (Pass Mode)
open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel relabel_relabel inLab inFace_some)
open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN dirG tag entsN recv_in allShapesN)
open Tile.Construction.Passes.Tdm.StationRef (spellM strTileM)
open Tile.Construction.Passes.Tdm.SpellInj (phi castP modeStr NS phi_spellM)
open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN tagsN spellG_head codeG_lt ne_of_all_incomp
  shearN_form)
open Tile.Construction.Family.FOrientCore (OrientedBy Functional)

/-- The TDM spelling of a TDN-reference station label. -/
def spellGM (jm : Pass) (μ : Mode) : GLab → String
  | .rdr _ p l => spellM jm μ p false l
  | .prv _ p b l => spellM jm μ p b l

/-- The label with its TDN pass replaced. -/
def setP (j : Tile.Construction.Passes.Tdn.Core.Pass) : GLab → GLab
  | .rdr _ p l => .rdr j p l
  | .prv _ p b l => .prv j p b l

theorem dirG_setP (j : Tile.Construction.Passes.Tdn.Core.Pass) (γ : GLab) :
    dirG (setP j γ) = dirG γ := by
  cases γ <;> rfl

theorem canon_setP (j : Tile.Construction.Passes.Tdn.Core.Pass) (γ : GLab) :
    CanonN (setP j γ) = CanonN γ := by
  rcases γ with ⟨j', p, l⟩ | ⟨j', p, b, l⟩ <;> cases l <;> rfl

theorem ns_of_canon (γ : GLab) (hγ : CanonN γ = true) (hs : NSN γ = true) :
    ∃ j p b l, NS l ∧ (γ = .rdr j p l ∨ γ = .prv j p b l) := by
  rcases γ with ⟨j, p, l⟩ | ⟨j, p, b, l⟩
  · refine ⟨j, p, false, l, ?_, Or.inl rfl⟩
    cases l <;> first | trivial | exact absurd hγ (Bool.eq_false_iff.mp rfl)
  · refine ⟨j, p, b, l, ?_, Or.inr rfl⟩
    cases l <;> first | trivial | exact absurd hγ (Bool.eq_false_iff.mp rfl) |
      exact absurd hs (Bool.eq_false_iff.mp rfl)

theorem phi_spellGM (jm : Pass) (μ : Mode) (γ : GLab) (hγ : CanonN γ = true) (hs : NSN γ = true) :
    (spellGM jm μ γ).toList.map phi =
      (spellG (setP (castP jm) γ)).toList ++ (modeStr μ).toList := by
  obtain ⟨j, p, b, l, hl, rfl | rfl⟩ := ns_of_canon γ hγ hs
  · exact phi_spellM jm μ p false l hl
  · exact phi_spellM jm μ p b l hl

theorem modeStr_len (μ : Mode) : (modeStr μ).toList.length = 2 := by
  cases μ <;> decide

theorem modeStr_inj {μ μ' : Mode} (h : (modeStr μ).toList = (modeStr μ').toList) : μ = μ' := by
  cases μ <;> cases μ' <;> first | rfl | exact absurd h (by decide)

/-- Non-shear against non-shear. -/
theorem base_dir {jm jm' : Pass} {μ μ' : Mode} {γ γ' : GLab} (hγ : CanonN γ = true)
    (hγ' : CanonN γ' = true) (hs : NSN γ = true) (hs' : NSN γ' = true)
    (h : (spellGM jm μ γ).toList = (spellGM jm' μ' γ').toList) :
    setP (castP jm) γ = setP (castP jm') γ' ∧ μ = μ' := by
  have h1 := congrArg (List.map phi) h
  rw [phi_spellGM jm μ γ hγ hs, phi_spellGM jm' μ' γ' hγ' hs'] at h1
  obtain ⟨h2, h3⟩ := List.append_inj' h1 ((modeStr_len μ).trans (modeStr_len μ').symm)
  refine ⟨Tile.Construction.Probe.SpellFaithful3.spellN_inj _ _ ((canon_setP _ γ).trans hγ)
      ((canon_setP _ γ').trans hγ')
    (String.toList_inj.mp h2), modeStr_inj h3⟩

theorem shearM_toList (jm : Pass) (μ : Mode) (j : Tile.Construction.Passes.Tdn.Core.Pass)
    (p b : Bool) (l : LL) (k : ℕ) :
    (spellGM jm μ (.prv j p b (.shear l k))).toList =
      "c43-r1-shear[tdm,".toList ++ ((spellGM jm μ (.prv j p b l)).toList ++
        ',' :: (Nat.toDigits 10 k ++ [']'])) := by
  dsimp only [spellGM, spellM, Tile.Construction.Family.F0Tdm.shearSpelling]
  simp

theorem tdm_head_incomp : ∀ t ∈ tagsN, ¬ t <+: "c43-r1-shear[tdm,".toList ∧
    ¬ "c43-r1-shear[tdm,".toList <+: t := by decide

theorem phi_shear_head : ("c43-r1-shear[tdm,".toList).map phi = "c43-r1-shear[tdm,".toList := by
  decide

/-- A non-shear label against a shear label. -/
theorem base_ne_shear {jm jm' : Pass} {μ μ' : Mode} {γ : GLab} (hγ : CanonN γ = true)
    (hs : NSN γ = true) (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) (l : LL) (k : ℕ)
    (h : (spellGM jm μ γ).toList = (spellGM jm' μ' (.prv j p b (.shear l k))).toList) : False := by
  have h1 := congrArg (List.map phi) h
  rw [phi_spellGM jm μ γ hγ hs, shearM_toList, List.map_append, phi_shear_head] at h1
  obtain ⟨r, hr⟩ := spellG_head (setP (castP jm) γ)
  rw [hr, List.append_assoc] at h1
  exact ne_of_all_incomp tdm_head_incomp (codeG_lt _) h1

/-- **Equal TDM station spellings of canonical labels have equal receiving faces.** -/
theorem spellGM_dir {jm jm' : Pass} {μ μ' : Mode} {γ γ' : GLab} (hγ : CanonN γ = true)
    (hγ' : CanonN γ' = true) (h : spellGM jm μ γ = spellGM jm' μ' γ') : dirG γ = dirG γ' := by
  have h' := congrArg String.toList h
  cases hs : NSN γ <;> cases hs' : NSN γ'
  · obtain ⟨j, p, b, l, k, rfl⟩ := shearN_form hs
    obtain ⟨j', p', b', l', k', rfl⟩ := shearN_form hs'
    rw [shearM_toList, shearM_toList] at h'
    have h2 := (List.append_cancel_left_eq _ _ _).mp h'
    obtain ⟨hab, rfl⟩ := Tile.Construction.Passes.Lift.SpellFaithful.rsplit_comma k k' h2
    have hc : ∀ (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) (l : LL) (k : ℕ),
        CanonN (.prv j p b (.shear l k)) = true →
        CanonN (.prv j p b l) = true ∧ NSN (.prv j p b l) = true := by
      intro j p b l k h
      rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨l, k⟩ | _ <;>
        simp_all [CanonN, NSN, Tile.Construction.Passes.Delay.SpellFaithful2.privBase]
    obtain ⟨he, -⟩ := base_dir (hc j p b l k hγ).1 (hc j' p' b' l' k hγ').1 (hc j p b l k hγ).2
      (hc j' p' b' l' k hγ').2 hab
    simp only [setP, GLab.prv.injEq] at he
    obtain ⟨-, rfl, rfl, rfl⟩ := he
    rfl
  · obtain ⟨j, p, b, l, k, rfl⟩ := shearN_form hs
    exact (base_ne_shear hγ' hs' j p b l k h'.symm).elim
  · obtain ⟨j, p, b, l, k, rfl⟩ := shearN_form hs'
    exact (base_ne_shear hγ hs j p b l k h').elim
  · obtain ⟨he, -⟩ := base_dir hγ hγ' hs hs' h'
    rw [← dirG_setP (castP jm) γ, ← dirG_setP (castP jm') γ', he]

/-- `L` is a TDM station label received on `d`. -/
def RecvM (L : String) (d : Direction 3) : Prop :=
  ∃ (jm : Pass) (μ : Mode) (γ : GLab), CanonN γ = true ∧ spellGM jm μ γ = L ∧ dirG γ = d

theorem recvM_functional : Functional RecvM := by
  rintro L d d' ⟨jm, μ, γ, hγ, rfl, rfl⟩ ⟨jm', μ', γ', hγ', he, rfl⟩
  exact spellGM_dir hγ hγ' he.symm

/-! ## The TDM stations are oriented -/

theorem spellGM_tag (jm : Pass) (μ : Mode) (j : Tile.Construction.Passes.Tdn.Core.Pass)
    (p b : Bool) (l : LL) : spellGM jm μ (tag j p b l) = spellM jm μ p b l := by
  cases l with
  | lo nxt n => cases nxt <;> rfl
  | guide g => cases g <;> rfl
  | _ => rfl

theorem strTileM_eq (jm : Pass) (μ : Mode) (p b : Bool) (en : Ent) :
    strTileM jm μ p b en = relabel (spellGM jm μ) (relabel (tag 0 p b) en.t) := by
  rw [relabel_relabel]
  have : spellGM jm μ ∘ tag 0 p b = spellM jm μ p b := funext (spellGM_tag jm μ 0 p b)
  rw [this]
  rfl

/-- **Every TDM station entry tile is oriented on its receiving face.** -/
theorem station_oriented (jm : Pass) (μ : Mode) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b) :
    OrientedBy RecvM (strTileM jm μ p b en) en.ind := by
  constructor
  · intro L h
    rw [strTileM_eq] at h
    obtain ⟨γ, hγ, rfl⟩ := Option.map_eq_some_iff.mp h
    have hin := inFace_some ((allShapesN p b).ent en hen).1
    have hγ' : γ = tag 0 p b (inLab en) := by
      simp only [relabel, hin, Option.map_some, Option.some.injEq] at hγ
      exact hγ.symm
    subst hγ'
    exact ⟨jm, μ, _, Tile.Construction.Passes.Tdn.StationOrient.face_canon 0 p b en hen en.ind _
      (by simp only [relabel, hin, Option.map_some]), rfl,
      (recv_in 0 p b (allShapesN p b) en hen).2⟩
  · intro e L h he
    rw [strTileM_eq] at h
    obtain ⟨γ, hγ, rfl⟩ := Option.map_eq_some_iff.mp h
    have ho := Tile.Construction.Passes.Tdn.StationOrient.face_out 0 p b en hen e γ hγ he
    refine ⟨jm, μ, γ, Tile.Construction.Passes.Tdn.StationOrient.face_canon 0 p b en hen e γ hγ,
        rfl, ?_⟩
    rw [ho, Direction.opposite_opposite]

theorem in_some (jm : Pass) (μ : Mode) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b) :
    (strTileM jm μ p b en en.ind).isSome = true := by
  have h := inFace_some ((allShapesN p b).ent en hen).1
  simp only [strTileM, relabel, h, Option.map_some, Option.isSome_some]

end Tile.Construction.Passes.Tdm.LabelDir

#print axioms Tile.Construction.Passes.Tdm.LabelDir.spellGM_dir
#print axioms Tile.Construction.Passes.Tdm.LabelDir.recvM_functional
#print axioms Tile.Construction.Passes.Tdm.LabelDir.station_oriented
