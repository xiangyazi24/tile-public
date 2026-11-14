/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarCbpFupFace
import Tile.Section4.Round3.R5StarFupCheckRun
import Tile.Section4.Round3.R5StarOrientationProjection

/-!
# FUP: whole-U* contact of every FUP row, every side

The installed FUP family of side `s` is the frozen frame `outerFrame s` of the 7,884 numeric
rows (`FupRestrict`), each label `c` renamed `labelName s c` (`c43-r1-FUP<s>:` and the source
tail, except the two FUP → FAN launch labels `4574`, `4611`, which keep `c43-r1-FAN<s>:`).
`fupTile s k` is the physical tile of row `k`.

`fup_positive_contact`: every positive bond of `fupTile s k` with a tile of U\*
(`DelayDepositRepairStock.starInventory.stock`) across a face `e` is

* its assigned input face (`R5StarFupCheck.predOf`, face turned by the frame), or
* a FUP row `k'` of the same side on its own assigned input face, or
* a FAN launch: the label is one of the two framed FAN launch labels and the partner is a FAN
  tile carrying it on `e.opposite`.

## Proof

A bond is a shared label (`R5StarOrientationProjection.positive_faces`).  On a non-input face
`d` the row carries a label `c`.

* `c` a FAN launch label: the partner presents a `c43-r1-FAN` label, so it is a FUP or a FAN
  tile (`R5StarFNs.fanNs_owner`).
* otherwise: a `c43-r1-FUP` label, so a FUP or a CBP tile (`R5StarFNs.fupNs_owner`).  A CBP
  tile presents such a label only on `+z` and only as the framed `kFUP.1` launch of its side
  (`R5StarCbpFupFace.cbp_hu`), which is `labelName s 4578` or `labelName s 4613`
  (`launch_eq`).  Then the row carries it on `-z`; the masks of `4578`, `4613` have the `+z` bit
  (rows `141`, `578`), and the checker forbids opposite bits (`R5StarFupCheck.pair_free`).
* A FUP partner of side `s'`, row `k'`: the side digit at position 10 gives `s' = s`, then the
  frame and `labelName_injective` give the same label on `d.opposite`, and the soundness of the
  checker (`R5StarFupCheck.child_input`) gives `predOf k' = d.opposite`.

No `sorry`, `axiom` or `native_decide`; the only kernel facts besides the one checker run are
four small lookups (two masks, two tail names) and direction checks.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarFupContact

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.U4.R5Inventory
open Tile.Section4.Round3.OwnedCore
open Tile.Section4.Round3.R5StarFupCheck
open Tile.Section4.Round3.R5StarFNs (HU HA)
open Tile.Section4.Round3.PassDriverFUPPieceGenerated (TileRow tileRows tileSet)
open DelayDepositRepairStock

/-! ## 1. Physical FUP tiles -/

attribute [local irreducible] PassDriverFUPPieceGenerated.tileRows

/-- The frame turn of side `s`. -/
abbrev R (s : Fin 4) : Direction 3 ≃ Direction 3 :=
  FrameAction.dirPerm (QT.rhoPow (FupString.outerFrame s).val)

/-- The physical tile of FUP row `k` at side `s`. -/
def fupTile (s : Fin 4) (k : Nat) : PhysicalTile 3 String :=
  FrozenFrames.tile (FupString.outerFrame s) (GlueLift.liftTile (FupString.labelName s) (rowTile k))

theorem fupTile_apply (s : Fin 4) (k : Nat) (e : Direction 3) :
    fupTile s k e = ((rowTile k ((R s).symm e)).map (FupString.labelName s)).map
      (FrozenFrames.label (FupString.outerFrame s)) := rfl

theorem R_symm_opposite : ∀ (s : Fin 4) (e : Direction 3),
    (R s).symm e.opposite = ((R s).symm e).opposite := by decide

theorem R_opposite : ∀ (s : Fin 4) (d : Direction 3), R s d.opposite = (R s d).opposite := by
  decide

theorem R_symm_zm : ∀ s : Fin 4, (R s).symm ⟨2, .negative⟩ = ⟨2, .negative⟩ := by decide

theorem nth_eq {α : Type} : ∀ (l : List α) (k : Nat) (a : α) (h : k < l.length),
    nth l k a = l[k]
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, k + 1, a, h => nth_eq xs k a (by simpa using h)

/-- **Every tile of the installed FUP family of side `s` is `fupTile s k` for a row `k < 7884`.** -/
theorem mem_fup_stock (s : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ (r5Inventory.family (Fam.fup s)).stock) : ∃ k, k < 7884 ∧ u = fupTile s k := by
  change u ∈ (FupString.family s).stock at hu
  rw [FupString.family, FrozenFrames.stock_family, FupString.sourceFamily, Family.stock_map,
    FupRestrict.fupFamily_eq, Family.stock_ofFinset] at hu
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨t0, ht0, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨hset, hex⟩ := Finset.mem_sdiff.mp ht0
  have hset' : t0 ∈ (tileRows.map TileRow.toPhysical).toFinset := hset
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hset')
  obtain ⟨k, hk, hkr⟩ := List.mem_iff_getElem.mp hr
  have hlen : tileRows.length = 7886 := PassDriverFUPPieceGenerated.tileRows_length
  have hk7 : k < 7884 := by
    by_contra hge
    apply hex
    change r.toPhysical ∈ ((tileRows.drop 7884).map TileRow.toPhysical).toFinset
    refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, ?_, rfl⟩)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 7884 ≤ k)
    refine List.mem_iff_getElem.mpr ⟨m, by rw [List.length_drop, hlen]; omega, ?_⟩
    rw [List.getElem_drop]
    exact hkr
  refine ⟨k, hk7, ?_⟩
  unfold fupTile rowTile
  rw [nth_eq tileRows k blank hk, hkr]

/-! ## 2. Label parsing -/

theorem sideText_pos : ∀ s : Fin 4, 0 < (FupString.sideText s).toList.length := by decide

theorem sideText_head_inj : ∀ s s' : Fin 4,
    (FupString.sideText s).toList[0]? = (FupString.sideText s').toList[0]? → s = s' := by
  decide

/-- Every FUP label is a ten-character head, the side digit, and a tail. -/
theorem labelName_split (s : Fin 4) (c : Fin 7888) :
    ∃ H r, FupString.labelName s c = H ++ (FupString.sideText s ++ r) ∧
      (H = "c43-r1-FUP" ∨ H = "c43-r1-FAN") := by
  unfold FupString.labelName FupString.fanEven FupString.fanOdd FupString.fanPrefix
    FupString.fupPrefix
  split_ifs
  · exact ⟨"c43-r1-FAN", ":" ++ ("north[north17[base,lo[e,e:kFAN" ++
      (FupString.sideText s ++ ".14,3]]]")), by simp only [String.append_assoc], Or.inr rfl⟩
  · exact ⟨"c43-r1-FAN", ":" ++ ("north[north17[base,lo[o,o:kFAN" ++
      (FupString.sideText s ++ ".14,3]]]")), by simp only [String.append_assoc], Or.inr rfl⟩
  · exact ⟨"c43-r1-FUP", ":" ++ FupSpellingData.tailName c, by simp only [String.append_assoc],
      Or.inl rfl⟩

/-- Position 10 of a framed FUP label is the side digit. -/
theorem char10 (H r x : String) (hH : H.toList.length = 10) (s : Fin 4) :
    (H ++ (FupString.sideText s ++ r) ++ x).toList[10]? = (FupString.sideText s).toList[0]? := by
  simp only [String.toList_append, List.append_assoc]
  rw [List.getElem?_append_right (by omega), hH, Nat.sub_self,
    List.getElem?_append_left (sideText_pos s)]

theorem head_len {H : String} (h : H = "c43-r1-FUP" ∨ H = "c43-r1-FAN") : H.toList.length = 10 := by
  rcases h with rfl | rfl <;> decide

/-- **Framed FUP labels determine side and label.** -/
theorem fupLabel_inj (s s' : Fin 4) (c c' : Fin 7888)
    (h : FrozenFrames.label (FupString.outerFrame s') (FupString.labelName s' c') =
      FrozenFrames.label (FupString.outerFrame s) (FupString.labelName s c)) :
    s' = s ∧ c' = c := by
  obtain ⟨H, r, hHr, hH⟩ := labelName_split s c
  obtain ⟨H', r', hHr', hH'⟩ := labelName_split s' c'
  have hs : s' = s := by
    have h10 := congrArg (fun x : String => x.toList[10]?) h
    simp only [FrozenFrames.label, hHr, hHr'] at h10
    rw [char10 _ _ _ (head_len hH'), char10 _ _ _ (head_len hH)] at h10
    exact sideText_head_inj _ _ h10
  subst hs
  exact ⟨rfl, FupString.labelName_injective s' (FrozenFrames.label_injective _ h)⟩

theorem labelName_hu (s : Fin 4) (c : Fin 7888) (hc : ¬ (c.val = 4574 ∨ c.val = 4611))
    (j : Fin 4) : HeadIn HU (FrozenFrames.label j (FupString.labelName s c)) := by
  have hl : FupString.labelName s c = "c43-r1-FUP" ++ (FupString.sideText s ++ ":" ++
      FupSpellingData.tailName c) := by
    unfold FupString.labelName FupString.fupPrefix
    rw [if_neg (fun h => hc (Or.inl h)), if_neg (fun h => hc (Or.inr h))]
    simp only [String.append_assoc]
  refine ⟨"c43-r1-FUP", List.Mem.head _, ?_⟩
  rw [FrozenFrames.label, hl, String.append_assoc, String.toList_append]
  exact List.prefix_append _ _

theorem labelName_ha (s : Fin 4) (c : Fin 7888) (hc : c.val = 4574 ∨ c.val = 4611)
    (j : Fin 4) : HeadIn HA (FrozenFrames.label j (FupString.labelName s c)) := by
  have hl : ∃ r, FupString.labelName s c = "c43-r1-FAN" ++ r := by
    unfold FupString.labelName FupString.fanEven FupString.fanOdd FupString.fanPrefix
    rcases hc with h | h
    · rw [if_pos h]
      exact ⟨FupString.sideText s ++ (":" ++ ("north[north17[base,lo[e,e:kFAN" ++
        (FupString.sideText s ++ ".14,3]]]"))), by simp only [String.append_assoc]⟩
    · rw [if_neg (by omega), if_pos h]
      exact ⟨FupString.sideText s ++ (":" ++ ("north[north17[base,lo[o,o:kFAN" ++
        (FupString.sideText s ++ ".14,3]]]"))), by simp only [String.append_assoc]⟩
  obtain ⟨r, hr⟩ := hl
  refine ⟨"c43-r1-FAN", List.Mem.head _, ?_⟩
  rw [FrozenFrames.label, hr, String.append_assoc, String.toList_append]
  exact List.prefix_append _ _

theorem labelName_fan (s : Fin 4) (c : Fin 7888) (hc : c.val = 4574 ∨ c.val = 4611) :
    FupString.labelName s c = FupString.fanEven s ∨ FupString.labelName s c = FupString.fanOdd s := by
  unfold FupString.labelName
  rcases hc with h | h
  · exact Or.inl (by rw [if_pos h])
  · exact Or.inr (by rw [if_neg (by omega), if_pos h])

/-- The two CBP `kFUP.1` launches are the FUP labels `4613` (even route) and `4578` (odd). -/
theorem launch_eq : ∀ side : Fin 4,
    FamilySelectKeyedRouteStructural.launchSpell side false .fup =
        FupString.labelName side ⟨4613, by decide⟩ ∧
      FamilySelectKeyedRouteStructural.launchSpell side true .fup =
        FupString.labelName side ⟨4578, by decide⟩ := by
  decide

theorem cbpFrame_eq : ∀ s : Fin 4, CBPElbow.cbpFrameIndex s = FupString.outerFrame s := by
  decide

/-- The masks of the two `kFUP.1` labels have the `+z` bit. -/
theorem mask_4578 : bit (maskOf 4578) 5 = true := by decide +kernel

theorem mask_4613 : bit (maskOf 4613) 5 = true := by decide +kernel

theorem idx_zm : idx ⟨2, .negative⟩ = 4 := by decide

theorem oppIdx_4 : oppIdx 4 = 5 := by decide

/-! ## 3. The contact law -/

attribute [local irreducible] E N starInventory

/-- A FUP partner of a non-input face is a FUP row on its own input face. -/
theorem fup_partner (hc : fupCheck = true) (s : Fin 4) (k : Nat) (hk : k < 7884)
    (p : Direction 3) (hp : predOf k = some p) (d : Direction 3) (hdp : d ≠ p) (c : Fin 7888)
    (hd : rowTile k d = some c) (s' : Fin 4) (tile : PhysicalTile 3 String)
    (hs' : tile ∈ (r5Inventory.family (Fam.fup s')).stock)
    (hT : tile (R s d).opposite =
      some (FrozenFrames.label (FupString.outerFrame s) (FupString.labelName s c))) :
    ∃ k' q, k' < 7884 ∧ predOf k' = some q ∧ tile = fupTile s k' ∧ (R s d).opposite = R s q := by
  obtain ⟨k', hk', rfl⟩ := mem_fup_stock s' tile hs'
  rw [fupTile_apply] at hT
  obtain ⟨x, hx, hxl⟩ := Option.map_eq_some_iff.mp hT
  obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨hs, hcc⟩ := fupLabel_inj s s' c c' hxl
  subst s'
  subst c'
  rw [← R_opposite, Equiv.symm_apply_apply] at hc'
  have hq := child_input hc hk hk' hp hd hdp hc'
  exact ⟨k', d.opposite, hk', hq, rfl, (R_opposite s d).symm⟩

set_option linter.constructorNameAsVariable false in
/-- **Whole-U* contact of the FUP family** (conditional on the checker). -/
theorem fup_contact (hc : fupCheck = true) (s : Fin 4) (k : Nat) (hk : k < 7884)
    (tile : PhysicalTile 3 String) (e : Direction 3) (ht : tile ∈ starInventory.stock)
    (hpos : 0 < bondStrength R5Platform.glue.interactionLaw (fupTile s k) tile e) :
    ∃ p, predOf k = some p ∧
      ((e = R s p ∧ ∃ label : String, fupTile s k (R s p) = some label ∧
          tile (R s p).opposite = some label) ∨
        (∃ k' q, k' < 7884 ∧ predOf k' = some q ∧ tile = fupTile s k' ∧ e.opposite = R s q) ∨
        (∃ s' label, tile ∈ (r5Inventory.family (Fam.fan s')).stock ∧ fupTile s k e = some label ∧
          tile e.opposite = some label ∧
          (label = FrozenFrames.label (FupString.outerFrame s) (FupString.fanEven s) ∨
            label = FrozenFrames.label (FupString.outerFrame s) (FupString.fanOdd s)))) := by
  obtain ⟨p, hp, hmask⟩ := out_mask hc k hk
  refine ⟨p, hp, ?_⟩
  obtain ⟨label, hX, hT⟩ := R5StarOrientationProjection.positive_faces _ _ _ hpos
  obtain ⟨d, rfl⟩ : ∃ d, R s d = e := ⟨(R s).symm e, Equiv.apply_symm_apply _ _⟩
  by_cases hdp : d = p
  · subst hdp
    exact Or.inl ⟨rfl, label, hX, hT⟩
  have hX' := hX
  rw [fupTile_apply, Equiv.symm_apply_apply] at hX'
  obtain ⟨x, hx, hxl⟩ := Option.map_eq_some_iff.mp hX'
  obtain ⟨c, hcd, rfl⟩ := Option.map_eq_some_iff.mp hx
  subst hxl
  by_cases hfan : c.val = 4574 ∨ c.val = 4611
  · rcases R5StarFNs.fanNs_owner tile ht _ _ hT (labelName_ha s c hfan _) with
      ⟨s', hs'⟩ | ⟨s', hs'⟩
    · exact Or.inr (Or.inl (fup_partner hc s k hk p hp d hdp c hcd s' tile hs' hT))
    · refine Or.inr (Or.inr ⟨s', _, hs', hX, hT, ?_⟩)
      rcases labelName_fan s c hfan with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h])
  · rcases R5StarFNs.fupNs_owner tile ht _ _ hT (labelName_hu s c hfan _) with
      ⟨s', hs'⟩ | ⟨s', hs'⟩
    · exact Or.inr (Or.inl (fup_partner hc s k hk p hp d hdp c hcd s' tile hs' hT))
    · exfalso
      obtain ⟨hz, parity, hpar⟩ := R5StarCbpFupFace.cbp_hu s' tile hs' _ _ hT
        (labelName_hu s c hfan _)
      -- the CBP launch is the FUP label 4578 or 4613 of the same side
      have hc' : c.val = 4578 ∨ c.val = 4613 := by
        rw [cbpFrame_eq] at hpar
        cases parity with
        | false =>
          rw [(launch_eq s').1] at hpar
          exact Or.inr (congrArg Fin.val (fupLabel_inj s' s _ _ hpar).2)
        | true =>
          rw [(launch_eq s').2] at hpar
          exact Or.inl (congrArg Fin.val (fupLabel_inj s' s _ _ hpar).2)
      -- the row carries it on `-z`
      have hzm : d = ⟨2, .negative⟩ := by
        have h1 : R s d = ⟨2, .negative⟩ := by
          rw [← Direction.opposite_opposite (R s d), hz]
          rfl
        rw [← R_symm_zm s, ← h1, Equiv.symm_apply_apply]
      have hb := hmask d c (by rw [hcd]) hdp
      rw [hzm, idx_zm] at hb
      have hpf := pair_free hc c.val c.isLt 4 (by decide)
      rw [oppIdx_4] at hpf
      rcases hc' with h | h
      · rw [h] at hb hpf
        exact hpf ⟨hb, mask_4578⟩
      · rw [h] at hb hpf
        exact hpf ⟨hb, mask_4613⟩

/-- **Whole-U* contact of the FUP family.** For every side `s` and row `k < 7884`, a positive
bond of `fupTile s k` with a U* tile is its assigned input face, a FUP row of the same side on
that row's input face, or the FUP → FAN launch into a FAN tile carrying the launch label. -/
theorem fup_positive_contact (s : Fin 4) (k : Nat) (hk : k < 7884)
    (tile : PhysicalTile 3 String) (e : Direction 3) (ht : tile ∈ starInventory.stock)
    (hpos : 0 < bondStrength R5Platform.glue.interactionLaw (fupTile s k) tile e) :
    ∃ p, predOf k = some p ∧
      ((e = R s p ∧ ∃ label : String, fupTile s k (R s p) = some label ∧
          tile (R s p).opposite = some label) ∨
        (∃ k' q, k' < 7884 ∧ predOf k' = some q ∧ tile = fupTile s k' ∧ e.opposite = R s q) ∨
        (∃ s' label, tile ∈ (r5Inventory.family (Fam.fan s')).stock ∧ fupTile s k e = some label ∧
          tile e.opposite = some label ∧
          (label = FrozenFrames.label (FupString.outerFrame s) (FupString.fanEven s) ∨
            label = FrozenFrames.label (FupString.outerFrame s) (FupString.fanOdd s)))) :=
  fup_contact R5StarFupCheckRun.fupCheck_true s k hk tile e ht hpos

end Tile.Section4.Round3.R5StarFupContact

#print axioms Tile.Section4.Round3.R5StarFupContact.mem_fup_stock
#print axioms Tile.Section4.Round3.R5StarFupContact.fupLabel_inj
#print axioms Tile.Section4.Round3.R5StarFupContact.fup_contact
#print axioms Tile.Section4.Round3.R5StarFupContact.fup_positive_contact
