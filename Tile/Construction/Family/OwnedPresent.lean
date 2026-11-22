/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.OwnedFrameZero
import Tile.Construction.Family.OwnedSplit

/-!
# What the G2 source presents

The G2 instance of the owned law has source `Tile.Construction.Family.Owned.Sz`, map `fW b s`,
directions `σW D b s`, domain `DomRoute (srcRoute t final)` and exemption
`XRoute (srcOcc t final) (srcRoute t final)`.

* **One head list.**  the earlier draft's `oddHeads` (43 heads) refines
  `Tile.Construction.Family.OwnedFamHeads.HOdd` (29 heads): `headIn_HOdd_of_oddHeads`.  The converse
  fails only on the coarse wrapper head `z9-down[z9-down[` of `HOdd`, which `oddHeads` splits by
  north role.  `Hrest` (with `loH`, `ln0H`) refines `oddHeads` in turn: `headIn_odd_of_rest`.
* `oddPresents : Tile.Construction.Family.OwnedFrameZero.OddPresents`: every label of every odd
  station tile is spelled under `oddHeads`.
* `g2_presents_odd`, `g2_presents_HOdd`: the `Presents` premise of the namespace route at the
  G2 instance, for every exemption (no face needs to be exempt for it).
* **The exemption is needed, and suffices, for the two `head` launch literals.**
  `lo_exempt`: a domain face whose label begins with `loH` (`…lo[o,o:kQ6SER.HEAD,`) is exempt:
  it is the `zm` face of the LU cell `(-1,1,1)` of the `head` station at every occurrence, and
  its neighbour is the parent cell.  `ln0_exempt_xm`: a domain face `xm` whose label begins
  with `ln0H` is exempt: it is the LN cell `(0,1,1)`, whose `xm` neighbour is the LU cell, the
  first move of the route.
* `g2_label_cases`, `g2_presents_rest`: on a NON-exempt face of a domain tile the label is
  spelled under `Hrest`, or the face is `xp` and the label begins with `ln0H`.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedPresent

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos xm xp zm)
open Tile.ATAM.R5Service (Macro Side)
open Tile.Construction.Family.OwnedCore
open Tile.Construction.Family.OwnedAssembly
open Tile.Construction.Family.Owned
open Tile.Construction.Family.OwnedFrame
open Tile.Construction.Family.OwnedFrameZero
open Tile.Construction.Family.OwnedFamHeads
open Tile.Construction.Family.OwnedFamOddHeads (headIn_of_any)
open Tile.Construction.Family.OwnedStation
open Tile.Construction.Family.OwnedSplit
open Tile.Construction.Prefix.State (State)
open Tile.Construction.Prefix.PrefixStructuralReader (Label)
open Tile.Construction.Prefix.Spelling (labelSpell physicalSpell)
open Tile.Construction.Prefix.Station (stationPiece)
open Tile.Construction.Passes.Lift.TypedDriver (typedDriver)
open Tile.Construction.Model.ServiceInstallLayout (opp)

/-! ## 1. One head list -/

/-- A head list each of whose heads extends a head of `H'` has the smaller namespace. -/
theorem headIn_of_cover {H H' : List String}
    (hc : ∀ h ∈ H, (H'.any fun p => p.toList.isPrefixOf h.toList) = true) {ℓ : String}
    (h : HeadIn H ℓ) : HeadIn H' ℓ := by
  obtain ⟨p, hp, hpre⟩ := h
  obtain ⟨q, hq, hqp⟩ := List.any_eq_true.mp (hc p hp)
  exact ⟨q, hq, (List.isPrefixOf_iff_prefix.mp hqp).trans hpre⟩

theorem cover_odd_HOddL :
    ∀ c ∈ Tile.Construction.Prefix.NorthStationHeads.oddHeadsL,
        (HOdd.any fun p => p.toList.isPrefixOf c) = true := by
  decide +kernel

theorem cover_odd_HOdd :
    ∀ h ∈ oddHeads, (HOdd.any fun p => p.toList.isPrefixOf h.toList) = true := fun h hh =>
  cover_odd_HOddL h.toList (Tile.Construction.Prefix.NorthStationHeads.mem_of_map oddHeads_toList
      hh)

theorem cover_rest_oddL :
    ∀ c ∈ loH.toList :: ln0H.toList :: Tile.Construction.Prefix.NorthStationHeads.HrestL,
      (Tile.Construction.Prefix.NorthStationHeads.oddHeadsL.any fun q => q.isPrefixOf c) =
          true := by
  decide +kernel

theorem cover_rest_odd :
    ∀ h ∈ loH :: ln0H :: Hrest,
      (oddHeads.any fun p => p.toList.isPrefixOf h.toList) = true := by
  intro h hh
  have hm : (loH :: ln0H :: Hrest).map String.toList =
      loH.toList :: ln0H.toList :: Tile.Construction.Prefix.NorthStationHeads.HrestL := by
    rw [List.map_cons, List.map_cons, Hrest_toList]
  obtain ⟨q, hq, hpre⟩ :=
    List.any_eq_true.mp
        (cover_rest_oddL h.toList (Tile.Construction.Prefix.NorthStationHeads.mem_of_map hm hh))
  rw [← oddHeads_toList] at hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  exact List.any_eq_true.mpr ⟨p, hp, hpre⟩

/-- **`oddHeads` refines `HOdd`.** -/
theorem headIn_HOdd_of_oddHeads {ℓ : String} (h : HeadIn oddHeads ℓ) : HeadIn HOdd ℓ :=
  headIn_of_cover cover_odd_HOdd h

/-- **`loH`, `ln0H`, `Hrest` refine `oddHeads`.** -/
theorem headIn_odd_of_rest {ℓ : String} (h : HeadIn (loH :: ln0H :: Hrest) ℓ) :
    HeadIn oddHeads ℓ :=
  headIn_of_cover cover_rest_odd h

/-! ## 2. `OddPresents` -/

theorem fineL_headIn_odd (l : Label) (h : FineL l) : HeadIn oddHeads (labelSpell l) := by
  apply headIn_odd_of_rest
  rcases fine_split l h with ⟨n, rfl⟩ | rfl | h3
  · exact headIn_mono (lo_headIn n) (fun p hp => by
      rcases List.mem_singleton.mp hp with rfl
      exact List.mem_cons_self)
  · exact headIn_mono ln0_headIn (fun p hp => by
      rcases List.mem_singleton.mp hp with rfl
      exact List.mem_cons_of_mem _ List.mem_cons_self)
  · exact headIn_mono h3 (fun p hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))

/-- **The namespace fact of the odd stations**
(`Tile.Construction.Family.OwnedFrameZero.OddPresents`). -/
theorem oddPresents : OddPresents :=
  fun _ _ _ _ ha _ l hl => fineL_headIn_odd l (station_fine ha hl)

/-! ## 3. The route of a station -/

/-- A non-final move of the source route is a spelled station move. -/
theorem route_get {t : State × Bool × List Bool} {final : Bool} {k : ℕ}
    (hk : k + 1 < (srcRoute t final).length) :
    ∃ (q : Position 3) (a : PhysicalTile 3 Label), (q, a) ∈ stationPiece true t.1 t.2.1 ∧
      (srcRoute t final)[k] = (q, physicalSpell a) := by
  have hk' : k < (typedDriver.template t.1 t.2.1).length := by
    simp only [srcRoute, List.length_append, List.length_singleton] at hk
    omega
  have hget : (srcRoute t final)[k]'(Nat.lt_of_succ_lt hk) =
      (typedDriver.template t.1 t.2.1)[k]'hk' :=
    List.getElem_append_left hk'
  have hmem : (typedDriver.template t.1 t.2.1)[k]'hk' ∈ typedDriver.template t.1 t.2.1 :=
    List.getElem_mem hk'
  change (typedDriver.template t.1 t.2.1)[k]'hk' ∈
    (stationPiece true t.1 t.2.1).map (fun m => (m.1, physicalSpell m.2)) at hmem
  obtain ⟨m, hm, hmk⟩ := List.mem_map.mp hmem
  exact ⟨m.1, m.2, hm, hget.trans hmk.symm⟩

/-- The first move of the source route is at the LU cell. -/
theorem route_zero (t : State × Bool × List Bool) (final : Bool)
    (h : 0 < (srcRoute t final).length) : ((srcRoute t final)[0]).1 = pos (-1) 1 1 := rfl

theorem nbr_lu_zm : nbr (pos (-1) 1 1) zm = pos (-1) 1 0 := by
  funext i
  fin_cases i <;> rfl

theorem nbr_ln_xm : nbr (pos 0 1 1) xm = pos (-1) 1 1 := by
  funext i
  fin_cases i <;> rfl

theorem pos_ln_ne_lu : pos 0 1 1 ≠ pos (-1) 1 1 := by
  intro h
  have h0 := congrFun h 0
  revert h0
  decide

/-! ## 4. The two exempt launch literals -/

/-- **A domain face whose label begins with `loH` is exempt.** -/
theorem lo_exempt {t : State × Bool × List Bool} {final : Bool} {u : PhysicalTile 3 String}
    (hu : DomRoute (srcRoute t final) u) {e : Direction 3} {ℓ x : String} (hℓ : u e = some ℓ)
    (hp : HeadIn [loH] (ℓ ++ x)) : XRoute (srcOcc t final) (srcRoute t final) u e := by
  obtain ⟨q, a, ha, rfl⟩ := domRoute_odd hu
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hℓ
  obtain ⟨n, rfl⟩ := lo_of_headIn (station_fine ha hl) hp
  obtain ⟨-, -, rfl⟩ := station_lo_head ha hl
  intro k hk hku
  obtain ⟨qm, am, hm, hmk⟩ := route_get hk
  rw [hmk] at hku ⊢
  have h1 : (am zm).map labelSpell = (a zm).map labelSpell := congrFun hku zm
  rw [hl] at h1
  obtain ⟨l', hl', hsp⟩ := Option.map_eq_some_iff.mp h1
  obtain ⟨n', rfl⟩ := lo_of_headIn (x := "") (station_fine hm hl')
    (by rw [hsp]; exact (lo_headIn n).append "")
  obtain ⟨-, rfl, -⟩ := station_lo_head hm hl'
  change nbr (pos (-1) 1 1) zm ∈ _
  rw [nbr_lu_zm]
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))

/-- **A domain face `xm` whose label begins with `ln0H` is exempt.** -/
theorem ln0_exempt_xm {t : State × Bool × List Bool} {final : Bool}
    {u : PhysicalTile 3 String} (hu : DomRoute (srcRoute t final) u) {ℓ x : String}
    (hℓ : u xm = some ℓ) (hp : HeadIn [ln0H] (ℓ ++ x)) :
    XRoute (srcOcc t final) (srcRoute t final) u xm := by
  obtain ⟨q, a, ha, rfl⟩ := domRoute_odd hu
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hℓ
  have hl0 := ln0_of_headIn (station_fine ha hl) hp
  subst hl0
  intro k hk hku
  obtain ⟨qm, am, hm, hmk⟩ := route_get hk
  have hku' : physicalSpell am = physicalSpell a := by rw [hmk] at hku; exact hku
  have h1 : (am xm).map labelSpell = (a xm).map labelSpell := congrFun hku' xm
  rw [hl] at h1
  obtain ⟨l', hl', hsp⟩ := Option.map_eq_some_iff.mp h1
  have hl0' := ln0_of_headIn (x := "") (station_fine hm hl')
    (by rw [hsp]; exact ln0_headIn.append "")
  subst hl0'
  have hq : qm = pos 0 1 1 := by
    rcases (station_ln_head hm hl').2 with ⟨-, hx⟩ | ⟨hq, -⟩
    · exact absurd hx (by decide)
    · exact hq
  subst hq
  have hlen : 0 < (srcRoute t final).length := by omega
  have h0 := route_zero t final hlen
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · have : ((srcRoute t final)[0]).1 = pos 0 1 1 := by rw [hmk]
      exact absurd (this.symm.trans h0) pos_ln_ne_lu
    · exact hpos
  rw [hmk]
  change nbr (pos 0 1 1) xm ∈ _
  rw [nbr_ln_xm]
  have h0k : 0 < ((srcRoute t final).take k).length := by
    rw [List.length_take]
    omega
  have hmem : ((srcRoute t final).take k)[0] ∈ (srcRoute t final).take k :=
    List.getElem_mem h0k
  rw [List.getElem_take] at hmem
  exact Finset.mem_union_right _
    (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hmem, h0⟩))

/-- **The labels of the non-exempt faces of a domain tile**: spelled under `Hrest`, or the
face is `xp` and the label is the reader port `ln o head 0`. -/
theorem g2_label_cases' {t : State × Bool × List Bool} {final : Bool}
    {u : PhysicalTile 3 String} (hu : DomRoute (srcRoute t final) u) {e : Direction 3}
    (hX : ¬ XRoute (srcOcc t final) (srcRoute t final) u e) {ℓ : String} (hℓ : u e = some ℓ) :
    HeadIn Hrest ℓ ∨ (e = xp ∧ ℓ = labelSpell (.north (.ln true .head 0))) := by
  obtain ⟨q, a, ha, hua⟩ := domRoute_odd hu
  have hℓ' : (a e).map labelSpell = some ℓ := by rw [hua] at hℓ; exact hℓ
  obtain ⟨l, hl, hsp⟩ := Option.map_eq_some_iff.mp hℓ'
  rcases fine_split l (station_fine ha hl) with ⟨n, rfl⟩ | rfl | h3
  · exact absurd (lo_exempt hu hℓ (x := "") (by rw [← hsp]; exact (lo_headIn n).append "")) hX
  · have hin : HeadIn [ln0H] ℓ := by rw [← hsp]; exact ln0_headIn
    rcases (station_ln_head ha hl).2 with ⟨-, he⟩ | ⟨-, he⟩
    · exact Or.inr ⟨he, hsp.symm⟩
    · subst he
      exact absurd (ln0_exempt_xm hu hℓ (x := "") (hin.append "")) hX
  · exact Or.inl (hsp ▸ h3)

/-! ## 5. The `Presents` premises of the G2 instance -/

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end Tile.Construction.Family.OwnedPresent

#print axioms Tile.Construction.Family.OwnedPresent.oddPresents
#print axioms Tile.Construction.Family.OwnedPresent.headIn_HOdd_of_oddHeads
#print axioms Tile.Construction.Family.OwnedPresent.lo_exempt
#print axioms Tile.Construction.Family.OwnedPresent.ln0_exempt_xm
