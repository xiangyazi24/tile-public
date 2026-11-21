/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Tdn.RouteOrient
import Tile.Construction.Passes.Delay.DepositTdnBoundary

/-!
# The TDN component is oriented

`RecvTdn L d := RecvN L d ∨ RecvTR L d` (TDN station labels, TDN route labels).

* **`station_route`**: a TDN station label equal to a TDN route receiving label is received on
  the same face.  The route heads (`Tile.Construction.Probe.SpellFaithful3.tagsR`) are incomparable with the station
  heads (`tagsN`) except the reset start (both received on `ym`), the launch (the next pass's
  `lo … 3`, received on `zm`; the `TDN.12` launch `q6serLaunch` spells no station label) and
  the shear head, whose crossed labels separate the private station labels from the route
  labels.
* **`recvTdn_functional`**, **`recvTdn_safe`** (every TDN label ends in `]` or in the route key).
* **`tdn_oriented`**: every tile of `Tile.Construction.Family.F0Tdn.componentFamily` is
  `OrientedBy RecvTdn` on its receiving face; **`tdn_framed`**: the within-TDN outgoing law in
  every frame; `tdn_component_stock`.

No `sorry`, `axiom` or `native_decide`; `decide` only on literal heads and the fixed route
blocks.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.ComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Tdn.Core (Pass)
open Tile.Construction.Passes.Lift.Lift1J (relabel LL)
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)
open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN dirG)
open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR spellT)
open Tile.Construction.Probe.SpellFaithful3 (tagsN tagsR codeG codeL codeG_lt codeT_ltR spellG_head
  spellT_head tagsN_pairwise shp_of_code Shp code_ne_shear shearN_form shearN_toList CanonN NSN
  ne_of_all_incomp)
open Tile.Construction.Passes.Delay.SpellFaithful2 (codeT sep_of_pairwise)
open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)
open Tile.Construction.Passes.Tdn.StationOrient (RecvN recvN_functional)
open Tile.Construction.Passes.Tdn.RouteOrient (RecvTR recvTR_functional inLab_shallow)
open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_br endsBr_brbr)
open Tile.Construction.Travel.TrvComponentOrient (FrameSafe fs_append)

/-! ## Heads -/

/-- A route head is incomparable with every station head, or it is the station head of the
reset start (18), of `lo` (0) or of the shear (19). -/
theorem route_head_cases : ∀ (c : ℕ) (hc : c < 13), c ≠ 12 →
    (∀ t ∈ tagsN, ¬ t <+: tagsR[c]'hc ∧ ¬ tagsR[c]'hc <+: t) ∨
    (c = 0 ∧ tagsR[c]'hc = tagsN[18]'(by decide)) ∨
    (c = 10 ∧ tagsR[c]'hc = tagsN[0]'(by decide)) ∨
    (c = 11 ∧ tagsR[c]'hc = tagsN[19]'(by decide)) := by
  decide

theorem code_of_head {γ : GLab} {k : ℕ} (hk : k < tagsN.length) {r : List Char}
    (h : (spellG γ).toList = tagsN[k]'hk ++ r) : codeG γ = k := by
  obtain ⟨r0, hr0⟩ := spellG_head γ
  exact sep_of_pairwise tagsN_pairwise (codeG_lt γ) hk (hr0.symm.trans h)

theorem not_incomp {γ : GLab} {c : ℕ} (hc : c < tagsR.length) {r : List Char}
    (hX : ∀ t ∈ tagsN, ¬ t <+: tagsR[c]'hc ∧ ¬ tagsR[c]'hc <+: t)
    (h : (spellG γ).toList = tagsR[c]'hc ++ r) : False := by
  obtain ⟨r0, hr0⟩ := spellG_head γ
  exact ne_of_all_incomp hX (codeG_lt γ) (hr0.symm.trans h)

theorem nsn_of_code {γ : GLab} (hγ : CanonN γ = true) (hc : codeG γ ≠ 19) : NSN γ = true := by
  cases hs : NSN γ
  · obtain ⟨j, p, b, l, k, rfl⟩ := shearN_form hs
    exact absurd rfl hc
  · rfl

theorem priv_code (l : LL) (h : Tile.Construction.Passes.Delay.SpellFaithful2.privBase l = true) :
    codeL l ≠ 0 ∧ codeL l ≠ 18 := by
  cases l <;> simp_all [Tile.Construction.Passes.Delay.SpellFaithful2.privBase, codeL]

/-! ## Route facts on the fixed blocks -/

theorem rst_ind : ∀ en ∈ allE, inLabR en = .resetStart → en.ind = ym := by decide +kernel

theorem launch_ind : ∀ en ∈ allE, inLabR en = .launch → en.ind = zm := by decide +kernel

theorem shearT_toList (j : Pass) (p : Bool) (l : LR) (k : ℕ) :
    (spellT j p (.shear l k)).toList =
      "c43-r1-shear[tdn,".toList ++ ((spellT j p l).toList ++
        ',' :: (Nat.toDigits 10 k ++ [']'])) := by
  dsimp only [spellT, Tile.Construction.Passes.Tdn.Core.shearSpelling]
  simp

theorem lo_ne_q6 (j : Pass) (p : Bool) (n : ℕ) (p0 : Bool) :
    Tile.Construction.Passes.Tdn.Core.lo j p n ≠ Tile.Construction.Passes.Tdn.Core.q6serLaunch p0 := by
  intro h
  have h' := congrArg String.toList h
  dsimp only [Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.q6serLaunch,
    Tile.Construction.Passes.Tdn.Core.northBase, Tile.Construction.Passes.Tdn.Core.stateName,
    Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.passName] at h'
  cases p <;> cases p0 <;> simp at h'

/-! ## Station against route -/

/-- **A TDN station label equal to a TDN route receiving label is received on the same face.** -/
theorem station_route (γ : GLab) (hγ : CanonN γ = true) (j : Pass) (p : Bool) (en : EntR)
    (hen : en ∈ allE) (h : spellG γ = spellT j p (inLabR en)) : dirG γ = en.ind := by
  have hsh := inLab_shallow en hen
  generalize hl : inLabR en = l at h hsh
  have h' := congrArg String.toList h
  obtain ⟨r', hr'⟩ := spellT_head j p l
  have hne : codeT l ≠ 12 := by cases l <;> first | exact (hsh : False).elim | (dsimp only [codeT]; decide)
  rcases route_head_cases (codeT l) (codeT_ltR l) hne with hX | ⟨hc, ht⟩ | ⟨hc, ht⟩ | ⟨hc, ht⟩
  · exact (not_incomp (codeT_ltR l) hX (h'.trans hr')).elim
  · -- the reset start
    have hcode := code_of_head (by decide) (ht ▸ h'.trans hr')
    have hs := nsn_of_code hγ (by rw [hcode]; decide)
    have hshp : Shp 18 γ := hcode ▸ shp_of_code γ hγ hs
    obtain ⟨j', p', rfl⟩ := hshp
    have hl0 : l = .resetStart := by cases l <;> first | rfl | exact absurd hc (by dsimp only [codeT]; decide)
    rw [rst_ind en hen (hl.trans hl0)]
    rfl
  · -- the launch
    have hcode := code_of_head (by decide) (ht ▸ h'.trans hr')
    have hs := nsn_of_code hγ (by rw [hcode]; decide)
    have hshp : Shp 0 γ := hcode ▸ shp_of_code γ hγ hs
    obtain ⟨j', p', n, rfl⟩ := hshp
    have hl0 : l = .launch := by cases l <;> first | rfl | exact absurd hc (by dsimp only [codeT]; decide)
    subst hl0
    rw [launch_ind en hen hl]
    change Tile.Construction.Passes.Tdn.Core.lo j' p' n =
      Tile.Construction.Passes.Tdn.Core.nextLaunch j p at h
    by_cases hj : j.val < 11
    · rw [Tile.Construction.Passes.Tdn.Core.nextLaunch, dif_pos hj] at h
      have hg := Tile.Construction.Probe.SpellFaithful3.spellN_inj (.rdr j' p' (.lo false n))
        (.rdr ⟨j.val + 1, by omega⟩ (!p) (.lo false 3)) rfl rfl h
      have hn : n = 3 := by
        simp only [GLab.rdr.injEq, LL.lo.injEq] at hg
        exact hg.2.2.2
      subst hn
      rfl
    · rw [Tile.Construction.Passes.Tdn.Core.nextLaunch, dif_neg hj] at h
      exact (lo_ne_q6 j' p' n (!p) h).elim
  · -- the shear head
    exfalso
    have hcode := code_of_head (by decide) (ht ▸ h'.trans hr')
    have hs : NSN γ = false := by
      cases hs : NSN γ
      · rfl
      · exact absurd hcode (code_ne_shear γ hγ hs)
    obtain ⟨j', p', b', l1, k1, rfl⟩ := shearN_form hs
    have hpb : Tile.Construction.Passes.Delay.SpellFaithful2.privBase l1 = true := by simpa [CanonN] using hγ
    obtain ⟨l0, k0, rfl⟩ : ∃ l0 k0, l = .shear l0 k0 := by
      cases l <;> first | exact ⟨_, _, rfl⟩ | exact absurd hc (by dsimp only [codeT]; decide)
    rw [shearN_toList, shearT_toList] at h'
    have h2 := (List.append_cancel_left_eq _ _ _).mp h'
    obtain ⟨hab, -⟩ := Tile.Construction.Passes.Lift.SpellFaithful.rsplit_comma k1 k0 h2
    have hns : codeT l0 ≠ 12 := by cases l0 <;> first | exact (hsh : False).elim | (dsimp only [codeT]; decide)
    obtain ⟨r0, hr0⟩ := spellT_head j p l0
    have hst := hab.trans hr0
    rcases route_head_cases (codeT l0) (codeT_ltR l0) hns with hX | ⟨-, ht0⟩ | ⟨-, ht0⟩ | ⟨hc0, -⟩
    · exact not_incomp (codeT_ltR l0) hX hst
    · have := code_of_head (by decide) (ht0 ▸ hst)
      exact (priv_code l1 hpb).2 this
    · have := code_of_head (by decide) (ht0 ▸ hst)
      exact (priv_code l1 hpb).1 this
    · cases l0 <;> first | exact (hsh : False).elim | exact absurd hc0 (by dsimp only [codeT]; decide)

/-! ## The TDN relation -/

/-- `L` is a TDN label received on `d`. -/
def RecvTdn (L : String) (d : Direction 3) : Prop := RecvN L d ∨ RecvTR L d

theorem recvTdn_functional : Functional RecvTdn := by
  rintro L d d' (h | h) (h' | h')
  · exact recvN_functional L d d' h h'
  · obtain ⟨γ, hγ, rfl, rfl⟩ := h
    obtain ⟨j, p, en, hen, he, rfl⟩ := h'
    exact station_route γ hγ j p en hen he.symm
  · obtain ⟨γ, hγ, rfl, rfl⟩ := h'
    obtain ⟨j, p, en, hen, he, rfl⟩ := h
    exact (station_route γ hγ j p en hen he.symm).symm
  · exact recvTR_functional L d d' h h'

/-! ## Frame safety -/

theorem spellN_endsBr (j : Pass) (p b : Bool) (l : LL) (hl : l ≠ .missing) :
    EndsBr (spellN j p b l) := by
  cases l with
  | missing => exact absurd rfl hl
  | shear l k =>
    dsimp only [spellN, Tile.Construction.Passes.Tdn.Core.shearSpelling]
    apply endsBr_append; exact endsBr_br
  | guide g =>
    cases g <;>
    · dsimp only [spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, Tile.Construction.Passes.Tdn.Core.guideIn,
        Tile.Construction.Passes.Tdn.Core.guideEdge, Tile.Construction.Passes.Tdn.Core.guideFork]
      apply endsBr_append; exact endsBr_br
  | reset =>
    dsimp only [spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, Tile.Construction.Passes.Tdn.Core.resetStart]
    apply endsBr_append; exact endsBr_br
  | bridge k o =>
    dsimp only [spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, Tile.Construction.Passes.Tdn.Station.bridgeLab]
    apply endsBr_append; exact endsBr_brbr
  | _ =>
    dsimp only [spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, Tile.Construction.Passes.Tdn.Core.lo,
      Tile.Construction.Passes.Tdn.Core.northBase, Tile.Construction.Passes.Tdn.Station.localLab,
      Tile.Construction.Passes.Tdn.Station.transitionLab, Tile.Construction.Passes.Tdn.Station.sa,
      Tile.Construction.Passes.Tdn.Station.baseLab]
    apply endsBr_append; exact endsBr_brbr

theorem station_endsBr (γ : GLab) (hγ : CanonN γ = true) : EndsBr (spellG γ) := by
  rcases γ with ⟨j, p, l⟩ | ⟨j, p, b, l⟩
  · by_cases hm : l = .missing
    · subst hm; exact absurd hγ (Bool.eq_false_iff.mp rfl)
    · exact spellN_endsBr j p false l hm
  · by_cases hm : l = .missing
    · subst hm; exact absurd hγ (Bool.eq_false_iff.mp rfl)
    · exact spellN_endsBr j p b l hm

theorem keyed_fs (j : Pass) (base : String) :
    FrameSafe (Tile.Construction.Passes.Tdn.Route.keyed j base) := by
  unfold Tile.Construction.Passes.Tdn.Route.keyed
  apply fs_append
  · fin_cases j <;> decide
  · fin_cases j <;> decide

theorem route_fs (j : Pass) (p : Bool) (l : LR) (hl : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l) :
    FrameSafe (spellT j p l) := by
  cases l with
  | resetStart =>
    left
    dsimp only [spellT, Tile.Construction.Passes.Tdn.Core.resetStart]
    apply endsBr_append; exact endsBr_br
  | launch =>
    left
    change EndsBr (Tile.Construction.Passes.Tdn.Core.nextLaunch j p)
    unfold Tile.Construction.Passes.Tdn.Core.nextLaunch
    split
    · dsimp only [Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase]
      apply endsBr_append; exact endsBr_brbr
    · dsimp only [Tile.Construction.Passes.Tdn.Core.q6serLaunch,
        Tile.Construction.Passes.Tdn.Core.northBase]
      apply endsBr_append; exact endsBr_brbr
  | shear l' k =>
    left
    dsimp only [spellT, Tile.Construction.Passes.Tdn.Core.shearSpelling]
    apply endsBr_append; exact endsBr_br
  | missing => exact (hl : False).elim
  | _ => exact keyed_fs j _

theorem recvTdn_safe : Safe RecvTdn := by
  rintro L d (⟨γ, hγ, rfl, -⟩ | ⟨j, p, en, hen, rfl, -⟩)
  · exact Or.inl (station_endsBr γ hγ)
  · exact route_fs j p _ (inLab_shallow en hen)

/-! ## The TDN component -/

/-- **Every TDN tile is oriented on its receiving face**, which carries a label. -/
theorem tdn_oriented (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock) :
    ∃ i, OrientedBy RecvTdn t i ∧ (t i).isSome = true := by
  rw [Tile.Construction.Family.F0Tdn.component_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hg) | hf) | hr
  · obtain ⟨j, p, b, en, hen, rfl⟩ := Tile.Construction.Passes.Tdn.StationOrient.mem_station_cases t (Or.inl hs)
    exact ⟨en.ind, Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inl h)
      (Tile.Construction.Passes.Tdn.StationOrient.station_oriented j p b en hen),
      Tile.Construction.Passes.Tdn.StationOrient.in_some j p b en hen⟩
  · obtain ⟨j, p, b, en, hen, rfl⟩ := Tile.Construction.Passes.Tdn.StationOrient.mem_station_cases t (Or.inr (Or.inl hg))
    exact ⟨en.ind, Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inl h)
      (Tile.Construction.Passes.Tdn.StationOrient.station_oriented j p b en hen),
      Tile.Construction.Passes.Tdn.StationOrient.in_some j p b en hen⟩
  · obtain ⟨j, p, b, en, hen, rfl⟩ := Tile.Construction.Passes.Tdn.StationOrient.mem_station_cases t (Or.inr (Or.inr hf))
    exact ⟨en.ind, Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inl h)
      (Tile.Construction.Passes.Tdn.StationOrient.station_oriented j p b en hen),
      Tile.Construction.Passes.Tdn.StationOrient.in_some j p b en hen⟩
  · obtain ⟨j, p, en, hen, rfl⟩ := Tile.Construction.Passes.Tdn.RouteOrient.mem_route_cases t hr
    exact ⟨en.ind, Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inr h)
      (Tile.Construction.Passes.Tdn.RouteOrient.route_oriented j p en hen), Tile.Construction.Passes.Tdn.RouteOrient.in_some j p en hen⟩

theorem tdn_component_stock (j : Fin 4) :
    (Tile.Construction.Passes.Delay.DepositTdnBoundary.tdnComponent j).stock =
      Tile.Construction.Family.F0Tdn.componentFamily.stock.image (Tile.Construction.Frames.Frozen.tile j) := by
  rw [Tile.Construction.Passes.Delay.DepositTdnBoundary.tdnComponent, Tile.Construction.Family.Family.stock_lift, Tile.Construction.Family.Family.stock_frame,
    Tile.Construction.Family.F0.tdnTagged, Tile.Construction.Family.F0TaggedCore.plainTagged, Tile.Construction.Family.Family.stock_lift,
    Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro t _
  exact Tile.Construction.Passes.Delay.DepositTravelBoundary.plain_frame_tile j t

theorem tdn_mem_component (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock) :
    Tile.Construction.Frames.Frozen.tile j t ∈ (Tile.Construction.Passes.Delay.DepositTdnBoundary.tdnComponent j).stock := by
  rw [tdn_component_stock]
  exact Finset.mem_image_of_mem _ ht

end Tile.Construction.Passes.Tdn.ComponentOrient

#print axioms Tile.Construction.Passes.Tdn.ComponentOrient.station_route
#print axioms Tile.Construction.Passes.Tdn.ComponentOrient.recvTdn_functional
#print axioms Tile.Construction.Passes.Tdn.ComponentOrient.recvTdn_safe
#print axioms Tile.Construction.Passes.Tdn.ComponentOrient.tdn_oriented
#print axioms Tile.Construction.Passes.Tdn.ComponentOrient.tdn_mem_component
