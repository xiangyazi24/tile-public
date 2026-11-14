/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarFNs
import Tile.Section4.Round3.PassDriverBFCertificate
import Tile.Section4.Round3.PassDriverBF1eCertificate
import Tile.Section4.Round3.PassDriverBF2eCertificate
import Tile.Section4.Round3.PassDriverBF3eCertificate
import Tile.Section4.U4.SelectSpellInj

/-!
# CBP presents a FUP-namespace label only as the `kFUP.1` route launch, on `+z`

`cbp_hu`: if a tile of the installed CBP family of side `side` presents a label `L` of the FUP
namespace `HU = ["c43-r1-FUP"]` on face `e`, then `e = +z` and `L` is the framed launch spelling
`launchSpell side parity .fup` of the keyed route (`c43-r1-FUP<side>:…kFUP.1…`).

* **Station branch** (impossible).  Every station tile is a tile of the even data or of the
  elbowed odd data of the side; both are `Complete` (`PassDriverSelect.*.data_complete`,
  `CBPElbow.complete_elbow_*`), so every station label has class `< nClasses`, which is the
  number of class templates of its parity (`288`, `310`).  A class template spells in the
  `c43-r1-BF0:` namespace (`R5CodebookPremisesProved.cbpCodebookNamespaced`), and the side
  rename keeps `c43-r1-B`; an unfilled code spells `~CBP-invalid:`.  Neither is in `HU`.
* **Route branch.**  A non-launch port spells `c43-r1-BF<side>:…`; the launch of the ALIGN and
  PACE keys spells `c43-r1-BF<side>:…`, that of `bterm` the LFT literal.  So the port is the
  `fup` launch, whose source face is `+z` (`PortFace`); the CBP frame is a quarter turn about
  the `z` axis.

No `sorry`, `axiom` or `native_decide`; the class bounds are the existing completeness
certificates; the only new kernel facts are the template count `oddTemplates.size = 310` and
small direction checks.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarCbpFupFace

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.U4.R5Inventory
open Tile.Section4.U4.FamilySelectSpelling
open Tile.Section4.Round3.PassDriverSelect
open Tile.Section4.Round3.OwnedCore
open Tile.Section4.Round3.R5StarFNs (HU)

/-! ## 1. Class bounds of the station data -/

/-- A complete data's stock presents only classes below `nClasses`. -/
theorem class_lt (D : Data) (hC : D.Complete) (v : PTile) (hv : v ∈ D.stock)
    (q : Direction 3) (L : Label) (h : v q = some L) : L.1 < D.nClasses := by
  rcases (D.mem_stock v).mp hv with ⟨r, -, x, hx, rfl⟩ | hext
  · rw [Data.tile_apply] at h
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp h
    exact (hC.slots r.b r.bp x hx q f.1 (by simp [Kind.classAt, hf])).1
  · exact (hC.extras v hext q L h).1

theorem even_complete (d : Fin 4) : (FamilySelect.evenData d).Complete := by
  fin_cases d
  · exact Data.complete_of_completeB _ BF.data_complete
  · exact Data.complete_of_completeB _ BF1e.data_complete
  · exact Data.complete_of_completeB _ BF2e.data_complete
  · exact Data.complete_of_completeB _ BF3e.data_complete

theorem odd_complete (d : Fin 4) : (FamilySelect.oddData d).elbow.Complete := by
  fin_cases d
  · exact CBPElbow.complete_elbow_0
  · exact CBPElbow.complete_elbow_1
  · exact CBPElbow.complete_elbow_2
  · exact CBPElbow.complete_elbow_3

theorem even_nClasses (d : Fin 4) : (FamilySelect.evenData d).nClasses = 288 := by
  fin_cases d <;> rfl

theorem odd_nClasses (d : Fin 4) : (FamilySelect.oddData d).elbow.nClasses = 310 := by
  fin_cases d <;> rfl

theorem evenTemplates_size : evenTemplates.size = 288 := SelectSpellInj.tbl_ok.2.1

theorem oddTemplates_size : oddTemplates.size = 310 := by decide +kernel

/-- **Every station label of side `d` has an existing class template of its parity.** -/
theorem station_class_lt (d : Fin 4) (i : (CBPElbow.cbp d).Index) (e : Direction 3)
    (l : Bool × Label) (h : (CBPElbow.cbp d).gen i e = some l) :
    l.2.1 < (if l.1 then oddTemplates else evenTemplates).size := by
  have hm := Family.gen_mem_stock (CBPElbow.cbp d) i
  generalize (CBPElbow.cbp d).gen i = w at hm h
  rw [FamilySelect.cbp_data, CBPElbow.stock_cbpFamily] at hm
  rcases Finset.mem_union.mp hm with hm | hm
  · obtain ⟨v, hv, hve⟩ := Finset.mem_image.mp hm
    rw [← hve, GlueLift.liftTile_apply] at h
    obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
    have := class_lt _ (even_complete d) v hv e L hL
    rw [even_nClasses] at this
    simpa [evenTemplates_size] using this
  · obtain ⟨v, hv, hve⟩ := Finset.mem_image.mp hm
    rw [← hve, GlueLift.liftTile_apply] at h
    obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
    have := class_lt _ (odd_complete d) v hv e L hL
    rw [odd_nClasses] at this
    simpa [oddTemplates_size] using this

/-! ## 2. Station spellings are `c43-r1-B…` or `~CBP-invalid:…` -/

open Tile.Section4.Round3.R5SeedRootedNative (Pre cbp_fill_pre replace_hit replace_keep)

/-- The template branch of `R5SeedRootedNative.cbp_native_class`: a code with an existing
template spells in the `c43-r1-BF0:` namespace. -/
theorem template_pre (odd : Bool) (l : Label)
    (hlt : l.1 < (if odd then oddTemplates else evenTemplates).size) (x : String)
    (h : nativeSpell? odd l = some x) : Pre "c43-r1-BF0:" x := by
  have htpl : (if odd then oddTemplates else evenTemplates)[l.1]? =
      some ((if odd then oddTemplates else evenTemplates)[l.1]'hlt) :=
    Array.getElem?_eq_getElem hlt
  generalize (if odd then oddTemplates else evenTemplates)[l.1]'hlt = t at htpl
  obtain ⟨arity, keyMode, template⟩ := t
  have ht := R5CodebookPremisesProved.cbpCodebookNamespaced.1 odd l.1 (arity, keyMode, template) htpl
  simp only [nativeSpell?, htpl] at h
  generalize (if keyMode then keyNames else stationNames) = names at h
  split at h
  · simp only [Option.pure_def, Option.some.injEq] at h
    subst x
    exact ht
  · obtain ⟨arg, _, hx⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def, Option.some.injEq] at hx
    subst x
    exact cbp_fill_pre template arg "{0}" (Or.inl rfl) ht
  · obtain ⟨arg, _, hx⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨arg', _, hy⟩ := Option.bind_eq_some_iff.mp hx
    simp only [Option.pure_def, Option.some.injEq] at hy
    subst x
    exact cbp_fill_pre _ arg' "{1}" (Or.inr rfl) (cbp_fill_pre template arg "{0}" (Or.inl rfl) ht)
  · contradiction

theorem sideSpell_bf (d : Fin 4) (t : String) :
    ∃ r, sideSpell d ("c43-r1-BF0:" ++ t) = "c43-r1-B" ++ r := by
  unfold sideSpell
  have h0 : "c43-r1-BF0:" ++ t = "c43-r1-" ++ ("BF0" ++ (":" ++ t)) := by
    simp only [← String.append_assoc]; rfl
  rw [h0]
  obtain ⟨t1, h1⟩ := replace_hit "c43-r1-" (":" ++ t) "BF0" ("BF" ++ toString d.val)
    (by decide) (by decide)
  rw [h1]
  have h1' : "c43-r1-" ++ ("BF" ++ toString d.val ++ t1) =
      "c43-r1-B" ++ ("F" ++ toString d.val ++ t1) := by
    simp only [← String.append_assoc]; rfl
  rw [h1']
  exact replace_keep "c43-r1-B" ("F" ++ toString d.val ++ t1) "FUP0"
    ("FUP" ++ toString d.val) (by decide) (by decide)

theorem sideSpell_invalid (d : Fin 4) (n : Nat) :
    ∃ r, sideSpell d ("~CBP-invalid:" ++ toString n) = "~CBP-invalid:" ++ r := by
  unfold sideSpell
  obtain ⟨t1, h1⟩ := replace_keep "~CBP-invalid:" (toString n) "BF0" ("BF" ++ toString d.val)
    (by decide) (by decide)
  rw [h1]
  exact replace_keep "~CBP-invalid:" t1 "FUP0" ("FUP" ++ toString d.val) (by decide) (by decide)

/-- **A station label of CBP is not in the FUP namespace**, in any frame. -/
theorem station_not_hu (d : Fin 4) (i : (CBPElbow.cbp d).Index) (e : Direction 3)
    (l : Bool × Label) (h : (CBPElbow.cbp d).gen i e = some l) (j : Fin 4) :
    ¬ HeadIn HU (FrozenFrames.label j (spell d l)) := by
  have hlt := station_class_lt d i e l h
  unfold spell FrozenFrames.label
  cases hs : nativeSpell? l.1 l.2 with
  | none =>
    obtain ⟨r, hr⟩ := sideSpell_invalid d l.2.1
    simp only [Option.getD_none]
    rw [hr, String.append_assoc]
    exact not_headIn_of_sep (by decide)
  | some x =>
    obtain ⟨t, rfl⟩ := template_pre l.1 l.2 hlt x hs
    obtain ⟨r, hr⟩ := sideSpell_bf d t
    simp only [Option.getD_some]
    rw [hr, String.append_assoc]
    exact not_headIn_of_sep (by decide)

/-! ## 3. Route branch -/

/-- The launch face. -/
abbrev zp : Direction 3 := ⟨2, .positive⟩

/-- A quarter turn about the `z` axis fixes `+z`. -/
theorem symm_zp : ∀ (j : Fin 4) (e : Direction 3),
    (FrameAction.dirPerm (QT.rhoPow j.val)).symm e = zp → e = zp := by
  decide

/-- **A route label of CBP in the FUP namespace is the `fup` launch on `+z`.** -/
theorem route_hu (side : Fin 4) (e : Direction 3) (s : String)
    (h : FamilySelectKeyedRouteStructural.baseAllows side e s) (j : Fin 4)
    (hL : HeadIn HU (FrozenFrames.label j s)) :
    e = zp ∧ ∃ parity, s = FamilySelectKeyedRouteStructural.launchSpell side parity .fup := by
  have htoString : ∀ s : String, toString s = s := fun _ => rfl
  have hMergeBF : ("c43-r1-" : String) ++ "BF" = "c43-r1-BF" := by decide
  obtain ⟨parity, key, p, hpf, hl⟩ := h
  by_cases hp : p = FamilySelectKeyedRouteStructural.Port.launch
  · subst hp
    have he : e = zp := hpf
    refine ⟨he, parity, ?_⟩
    cases key with
    | fup => exact hl.symm
    | align =>
      exfalso
      have hl' : s = "c43-r1-BF" ++
          (toString side.val ++ ":north[north17[base,lo[" ++
            FamilySelectKeyedRouteStructural.parityName (!parity) ++ "," ++
            FamilySelectKeyedRouteStructural.parityName (!parity) ++ ":kH.al,3]]]") := by
        rw [← hl]; unfold FamilySelectKeyedRouteStructural.spell
          FamilySelectKeyedRouteStructural.launchSpell
        simp only [htoString, ← String.append_assoc]
        rw [hMergeBF]
        simp [String.append_assoc]
      rw [hl', FrozenFrames.label, String.append_assoc] at hL
      exact not_headIn_of_sep (by decide) hL
    | pace =>
      exfalso
      have hl' : s = "c43-r1-BF" ++
          (toString side.val ++ ":north[north17[base,lo[" ++
            FamilySelectKeyedRouteStructural.parityName (!parity) ++ "," ++
            FamilySelectKeyedRouteStructural.parityName (!parity) ++ ":kH.pa,3]]]") := by
        rw [← hl]; unfold FamilySelectKeyedRouteStructural.spell
          FamilySelectKeyedRouteStructural.launchSpell
        simp only [htoString, ← String.append_assoc]
        rw [hMergeBF]
        simp [String.append_assoc]
      rw [hl', FrozenFrames.label, String.append_assoc] at hL
      exact not_headIn_of_sep (by decide) hL
    | bterm =>
      exfalso
      have hl' : s = "c43-r1-north[north17[base,lo[" ++
          (FamilySelectKeyedRouteStructural.parityName (!parity) ++ "," ++
            FamilySelectKeyedRouteStructural.parityName (!parity) ++ ":kLFT1.H,3]]]") := by
        rw [← hl]; unfold FamilySelectKeyedRouteStructural.spell
          FamilySelectKeyedRouteStructural.launchSpell
        simp [String.append_assoc, htoString]
      rw [hl', FrozenFrames.label, String.append_assoc] at hL
      exact not_headIn_of_sep (by decide) hL
  · exfalso
    have hl' : s = "c43-r1-BF" ++
        (toString side.val ++ ":" ++ FamilySelectKeyedRouteStructural.stem parity p ++
          "#" ++ FamilySelectKeyedRouteStructural.keyName key) := by
      rw [← hl]
      cases p with
      | launch => exact absurd rfl hp
      | _ => unfold FamilySelectKeyedRouteStructural.spell; simp [String.append_assoc, htoString]
    rw [hl', FrozenFrames.label, String.append_assoc] at hL
    exact not_headIn_of_sep (by decide) hL

/-! ## 4. The installed family -/

/-- **A CBP tile presents a FUP-namespace label only on `+z`, and only as the framed `kFUP.1`
route launch of its own side.** -/
theorem cbp_hu (side : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (Inv.family (.cbp side)).stock) (e : Direction 3) (L : String)
    (h : t e = some L) (hL : HeadIn HU L) :
    e = zp ∧ ∃ parity, L = FrozenFrames.label (CBPElbow.cbpFrameIndex side)
      (FamilySelectKeyedRouteStructural.launchSpell side parity .fup) := by
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  obtain ⟨s, hs, rfl⟩ := R5LabelOwnershipCBP.installed_sound side i e L h
  rcases hs with ⟨i', l, hl, rfl⟩ | hs
  · exact (station_not_hu side i' _ l hl _ hL).elim
  · obtain ⟨he, parity, rfl⟩ := route_hu side _ s hs _ hL
    exact ⟨symm_zp _ e he, parity, rfl⟩

end Tile.Section4.Round3.R5StarCbpFupFace

#print axioms Tile.Section4.Round3.R5StarCbpFupFace.station_not_hu
#print axioms Tile.Section4.Round3.R5StarCbpFupFace.route_hu
#print axioms Tile.Section4.Round3.R5StarCbpFupFace.cbp_hu
