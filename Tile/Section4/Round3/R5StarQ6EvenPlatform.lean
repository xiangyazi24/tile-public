/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarChainPlatform
import Tile.Section4.Round3.R5StarQ6PeriodicReturnContact
import Tile.Section4.U4.R5Q6Lo3Q6EStructural
import Tile.Section4.U4.EvenStationPrivateExclusion

/-!
# Installed receivers of an even stitch label

The even splice `Q6StructuralStitch` (even working reset, even periodic return, cap re-entry)
spells its private labels under four even heads (`evenHeads`): `…working-reset-even[`,
`…direct-return-even[`, `c43-r1-Q6RET-even[`, `c43-r1-Q6SEAL-even[`.  This module locates every
installed U5 tile presenting such a label, in any query frame `k`:

* `platform_even`: **an installed tile presenting `label k L` (`L` under an even head) on a face
  `D` is a frozen-frame image of a Q6ESTITCH source tile or of a retained even-seal tile of the
  structural Q6E source, presenting the same label on `D`**, given that the F family carries no
  even-head label (`hF`, the one input outside this module: the F source walk).

The seventeen other catalogue families are excluded by their stem grammars (`foreign_free`);
in a Z10B frame the seed and DROP stems (`R5StarChainPlatform.seed_stem`, `drop_stem`) and the
six core components (odd station, odd working reset, odd return, odd seal by literal stems; the
two PROBE components by the private-`Q` fibre exclusion) present no even label; in a Q6E frame the
even station has the station stems and the PROBE components are excluded, leaving the even
seal.  The P5 seam repair fixes every tile presenting a `c43-r1-Q…` label.

No `sorry`, `axiom` or `native_decide`; no stock or generated table is inspected.
-/

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace Tile.Section4.Round3.R5StarQ6EvenPlatform

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.Round3.OwnedCore
open Tile.Section4.Round3.OwnedFamHeads
open Tile.Section4.Round3.OwnedFamGroupA
open Tile.Section4.Round3.OwnedFamGroupB
open Tile.Section4.Round3.OwnedFamRet
open Tile.Section4.Round3.OwnedFamCbp
open Tile.Section4.Round3.P5TOwnForeign (drpStems q6dStems drp_grammar q6d_grammar)

attribute [local irreducible] Tile.Section4.U4.Inventory.stock

/-! ## 1. The even heads -/

/-- The four private heads of the even splice.  The seal head is refined to the retained cap
edges (the cap re-entry output); ORIGIN_E_SEAL presents the even seal head edge 5. -/
def evenHeads : List String :=
  ["c43-r1-Q6SER-working-reset-even[", "c43-r1-Q6SER-direct-return-even[",
   "c43-r1-Q6RET-even[", "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL,cap,"]

/-- A label under an even head. -/
abbrev EvenCls (s : String) : Prop := HeadIn evenHeads s

theorem evenCls_append {s : String} (h : EvenCls s) (x : String) : EvenCls (s ++ x) := by
  obtain ⟨hd, hh, hp⟩ := h
  exact ⟨hd, hh, hp.trans (by rw [String.toList_append]; exact List.prefix_append _ _)⟩

/-- Every even label begins with `c43-r1-Q`. -/
theorem q_of_even {L : String} (h : EvenCls L) : ∃ tail, L = "c43-r1-Q" ++ tail := by
  obtain ⟨hd, hh, hp⟩ := h
  have hq : "c43-r1-Q".toList <+: hd.toList := by
    simp only [evenHeads, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨t, ht⟩ := hq.trans hp
  exact ⟨String.ofList t, by
    apply String.toList_injective
    rw [← ht]
    simp only [String.toList_append, String.toList_ofList]⟩

/-- A stemmed label is never a framed even label. -/
theorem framed_stem_ne {P : List String} (hsep : ∀ p ∈ P, Sep p evenHeads) {m : String}
    (hm : StemIn P m) (j k : Fin 4) {L : String} (hL : EvenCls L) :
    FrozenFrames.label j m ≠ FrozenFrames.label k L := by
  intro h
  have h1 : EvenCls (FrozenFrames.label k L) := evenCls_append hL _
  rw [← h] at h1
  exact not_headIn_of_stemIn hsep (hm.append _) h1

theorem stem_of_pre {P : List String} {l : String} (p : String) (hp : p ∈ P)
    (h : p.toList <+: l.toList) : StemIn P l := by
  obtain ⟨t, ht⟩ := h
  refine ⟨p, hp, String.ofList t, ?_⟩
  apply String.toList_injective
  rw [String.toList_append, String.toList_ofList, ht]

/-! ## 2. The seventeen foreign families -/

private theorem gateStems_sep : ∀ p ∈ gateStems, Sep p evenHeads := by decide
private theorem gateSideStems_sep : ∀ p ∈ gateSideStems, Sep p evenHeads := by decide
private theorem cbpStems_sep : ∀ p ∈ cbpStems, Sep p evenHeads := by decide
private theorem cdprimeStems_sep : ∀ p ∈ cdprimeStems, Sep p evenHeads := by decide
private theorem fanStems_sep : ∀ p ∈ fanStems, Sep p evenHeads := by decide
private theorem fupStems_sep : ∀ p ∈ fupStems, Sep p evenHeads := by decide
private theorem legStems_sep : ∀ p ∈ legStems, Sep p evenHeads := by decide
private theorem originGateStems_sep : ∀ p ∈ originGateStems, Sep p evenHeads := by decide
private theorem originTagStems_sep : ∀ p ∈ originTagStems, Sep p evenHeads := by decide
private theorem originSealStems_sep : ∀ p ∈ originSealStems, Sep p evenHeads := by decide
private theorem retStems_sep : ∀ p ∈ retStems, Sep p evenHeads := by decide
private theorem strippedStems_sep : ∀ p ∈ strippedStems, Sep p evenHeads := by decide
private theorem seedStems_sep : ∀ p ∈ seedStems, Sep p evenHeads := by decide
private theorem drpStems_sep : ∀ p ∈ drpStems, Sep p evenHeads := by decide
private theorem q6dStems_sep : ∀ p ∈ q6dStems, Sep p evenHeads := by decide
private theorem race55Stems_sep : ∀ p ∈ race55Stems, Sep p evenHeads := by decide
private theorem seamStems_sep : ∀ p ∈ seamStems, Sep p evenHeads := by decide

theorem installed_free_of_grammar {P : List String} {k : Inv.Fam}
    (hG : StemGrammar P (Inv.family k)) (hsep : ∀ p ∈ P, Sep p evenHeads) :
    Free EvenCls (InstInv.family k) :=
  free_installed_of_grammar hG hsep seamStems_sep

/-- The four catalogue schemas that are not excluded by their stem grammar. -/
def Residual : Inv.Fam → Prop
  | .z10b _ | .q6e _ | .f _ | .q6eStitch _ => True
  | _ => False

/-- **The other seventeen installed schemas carry no even label.** -/
theorem foreign_free (k : Inv.Fam) (hk : ¬ Residual k) :
    Free EvenCls (InstInv.family k) := by
  cases k with
  | bgate j => exact installed_free_of_grammar (bgate_grammar j) gateStems_sep
  | bgateSide s j => exact installed_free_of_grammar (bgateSide_grammar s j) gateSideStems_sep
  | cbp s => exact installed_free_of_grammar (cbp_grammar s) cbpStems_sep
  | cdprime j => exact installed_free_of_grammar (cdprime_grammar j) cdprimeStems_sep
  | drp j => exact installed_free_of_grammar (drp_grammar j) drpStems_sep
  | f j => exact (hk trivial).elim
  | fan s => exact installed_free_of_grammar (fan_grammar s) fanStems_sep
  | fup s => exact installed_free_of_grammar (fup_grammar s) fupStems_sep
  | leg j => exact installed_free_of_grammar (leg_grammar j) legStems_sep
  | originGate j => exact installed_free_of_grammar (originGate_grammar j) originGateStems_sep
  | originProbeRace j =>
    exact installed_free_of_grammar (originProbeRace_grammar j) originTagStems_sep
  | originRetCd j => exact installed_free_of_grammar (originRetCd_grammar j) originTagStems_sep
  | originSeal j => exact installed_free_of_grammar (originSeal_grammar j) originSealStems_sep
  | q6d j => exact installed_free_of_grammar (q6d_grammar j) q6dStems_sep
  | q6eStitch j => exact (hk trivial).elim
  | q6e j => exact (hk trivial).elim
  | race55 j => exact installed_free_of_grammar (race55_grammar j) race55Stems_sep
  | ret j => exact installed_free_of_grammar (ret_grammar j) retStems_sep
  | retSide s j => exact installed_free_of_grammar (retSide_grammar s j) strippedStems_sep
  | seed => exact installed_free_of_grammar seed_grammar seedStems_sep
  | z10b j => exact (hk trivial).elim

/-! ## 3. Literal stems of the odd core and of the even station -/

/-- Stems of the Z10B core components other than PROBE, and of the even station. -/
def coreStems : List String :=
  ["c43-r1-n", "z", "c43-r1-g", "c43-r1-r", "c43-r1-e", "c43-r1-Q6SER[",
   "c43-r1-Q6SER-double-", "c43-r1-Q6SEAL-mark[", "c43-r1-Q6SER-working-reset[",
   "c43-r1-Q6SER-periodic-return[", "c43-r1-Q6SER-direct-return[", "c43-r1-Q6SEAL-odd["]

theorem coreStems_sep : ∀ p ∈ coreStems, Sep p evenHeads := by decide

theorem SD_sep : ∀ p ∈ R5StarChainPlatform.SD, Sep p evenHeads := by decide

/-- Every production Q6 station label has a core stem. -/
theorem labelSpell_stem (g : Q6StructuralReader.Label) :
    StemIn coreStems (Q6StructuralSpelling.labelSpell g) := by
  obtain ⟨h, rest, he⟩ := OddStationPrivateExclusion.labelSpell_prefix g
  refine ⟨h.text, ?_, rest, he⟩
  cases h <;> simp [coreStems, OddStationPrivateExclusion.SpellingHead.text]

macro "ev_lit" : tactic =>
  `(tactic| first
    | exact stem_of_pre "c43-r1-n" (by simp [coreStems]) (by decide +kernel)
    | exact stem_of_pre "c43-r1-r" (by simp [coreStems]) (by decide +kernel)
    | exact stem_of_pre "c43-r1-e" (by simp [coreStems]) (by decide +kernel)
    | exact stem_of_pre "c43-r1-Q6SER[" (by simp [coreStems]) (by decide +kernel)
    | exact stem_of_pre "c43-r1-Q6SER-periodic-return[" (by simp [coreStems]) (by decide +kernel)
    | exact stem_of_pre "c43-r1-Q6SER-direct-return[" (by simp [coreStems]) (by decide +kernel)
    | exact stem_of_pre "c43-r1-Q6SER-working-reset[" (by simp [coreStems]) (by decide +kernel)
    | exact stem_of_pre "c43-r1-Q6SEAL-odd[" (by simp [coreStems]) (by decide +kernel))

theorem wr_stem (r : Q6StructuralWorkingReset.ResetRole) (e : Direction 3) (l : String)
    (h : Q6StructuralWorkingReset.faces r e = some l) : StemIn coreStems l := by
  rcases R5StarQ6PeriodicReturnContact.wr_label_cases r e l h with ⟨m, rfl⟩ | rfl | rfl
  · exact ⟨"c43-r1-Q6SER-working-reset[", by simp [coreStems], m ++ "]", String.append_assoc ..⟩
  · ev_lit
  · ev_lit

theorem return_stem (p : Q6StructuralReturn.Port) : StemIn coreStems (Q6StructuralReturn.spell p) := by
  cases p with
  | entrance n =>
    exact ⟨"c43-r1-Q6SER-periodic-return[", by simp [coreStems], "entrance" ++ "," ++ toString n ++ "]", by
      change "c43-r1-Q6SER-periodic-return[" ++ "entrance" ++ "," ++ toString n ++ "]" = _
      simp only [String.append_assoc]⟩
  | middle n =>
    exact ⟨"c43-r1-Q6SER-periodic-return[", by simp [coreStems], "middle" ++ "," ++ toString n ++ "]", by
      change "c43-r1-Q6SER-periodic-return[" ++ "middle" ++ "," ++ toString n ++ "]" = _
      simp only [String.append_assoc]⟩
  | terminal n =>
    exact ⟨"c43-r1-Q6SER-periodic-return[", by simp [coreStems], "terminal" ++ "," ++ toString n ++ "]", by
      change "c43-r1-Q6SER-periodic-return[" ++ "terminal" ++ "," ++ toString n ++ "]" = _
      simp only [String.append_assoc]⟩
  | _ => ev_lit

theorem seal_stem (p : Q6StructuralSealLN.Port) : StemIn coreStems (Q6StructuralSealLN.spell p) := by
  cases p with
  | edge ph i =>
    exact ⟨"c43-r1-Q6SEAL-odd[", by simp [coreStems],
      ("c43-r1-edge[Q6SEAL," ++ Q6StructuralSealLN.phaseName ph ++ "," ++ toString i ++ "]") ++ "]", by
      change "c43-r1-Q6SEAL-odd[" ++ ("c43-r1-edge[Q6SEAL," ++ Q6StructuralSealLN.phaseName ph ++
        "," ++ toString i ++ "]") ++ "]" = _
      simp only [String.append_assoc]⟩
  | forkIn =>
    exact ⟨"c43-r1-Q6SEAL-odd[", by simp [coreStems], "c43-r1-Q6SEAL[fork-in]" ++ "]", by
      change "c43-r1-Q6SEAL-odd[" ++ "c43-r1-Q6SEAL[fork-in]" ++ "]" = _
      simp only [String.append_assoc]⟩
  | continuePort =>
    exact ⟨"c43-r1-Q6SEAL-odd[", by simp [coreStems], "c43-r1-Q6SEAL[continue]" ++ "]", by
      change "c43-r1-Q6SEAL-odd[" ++ "c43-r1-Q6SEAL[continue]" ++ "]" = _
      simp only [String.append_assoc]⟩
  | stopPort =>
    exact ⟨"c43-r1-Q6SEAL-odd[", by simp [coreStems], "c43-r1-Q6SEAL[stop]" ++ "]", by
      change "c43-r1-Q6SEAL-odd[" ++ "c43-r1-Q6SEAL[stop]" ++ "]" = _
      simp only [String.append_assoc]⟩
  | launch =>
    refine ⟨"c43-r1-n", by simp [coreStems], "orth[north17[base," ++
      ("lo[" ++ Q6StructuralProbeReader.paritySpell false ++ "," ++
        Q6StructuralProbeReader.stateSpell false .head ++ "," ++ toString 3 ++ "]") ++ "]]", ?_⟩
    show Q6StructuralProbeReader.northBase _ = _
    unfold Q6StructuralProbeReader.northBase
    rw [show ("c43-r1-north[north17[base," : String) = "c43-r1-n" ++ "orth[north17[base," from rfl]
    simp only [String.append_assoc]
  | _ => ev_lit

theorem evenSpell_stem (g : Q6StructuralReader.Label) :
    StemIn coreStems (Q6StructuralEvenStation.evenSpell g) := by
  cases g with
  | backwriteIn => ev_lit
  | backwriteResume => ev_lit
  | _ => exact labelSpell_stem _

theorem backwriteEdge_stem (n : Nat) : StemIn coreStems (Q6StructuralEvenStation.backwriteEdge n) :=
  ⟨"c43-r1-e", by simp [coreStems], "dge[Q6SER,backwrite,e," ++ toString n ++ "]", by
    unfold Q6StructuralEvenStation.backwriteEdge
    rw [show ("c43-r1-edge[Q6SER,backwrite,e," : String) =
      "c43-r1-e" ++ "dge[Q6SER,backwrite,e," from rfl]
    simp only [String.append_assoc]⟩

theorem detour_stem (i : Fin Q6StructuralEvenStation.detour.length) (d : Direction 3) (l : String)
    (h : Q6StructuralEvenStation.detourTile i d = some l) : StemIn coreStems l := by
  unfold Q6StructuralEvenStation.detourTile at h
  split_ifs at h <;> (try cases h) <;>
    first
      | ev_lit
      | exact backwriteEdge_stem _

/-- Every even-station face label has a core stem. -/
theorem evenStation_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Q6StructuralEvenStation.family.stock) (d : Direction 3) (l : String)
    (h : t d = some l) : StemIn coreStems l := by
  change t ∈ Q6StructuralEvenStation.recipe.family.stock at ht
  rw [Q6StructuralIndex.Recipe.family_stock] at ht
  obtain ⟨i, rfl⟩ := (Q6StructuralIndex.Recipe.mem_stock_iff _).mp ht
  have hm := List.getElem_mem i.2.isLt
  change ((Q6StructuralEvenStation.stationPiece i.1.1 i.1.2)[i.2.val]'i.2.isLt).2 d = some l at h
  generalize (Q6StructuralEvenStation.stationPiece i.1.1 i.1.2)[i.2.val]'i.2.isLt = a at hm h
  change a.2 d = some l at h
  simp only [Q6StructuralEvenStation.stationPiece, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hm
    change (x.2 d).map Q6StructuralEvenStation.evenSpell = some l at h
    obtain ⟨g, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact evenSpell_stem g
  · split_ifs at hm
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
      exact detour_stem i d l h
    · cases hm
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hm
    change (x.2 d).map Q6StructuralEvenStation.evenSpell = some l at h
    obtain ⟨g, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact evenSpell_stem g

/-- The odd station, working reset, return and seal components have only core stems. -/
theorem core4_stem (y : PhysicalTile 3 String)
    (hy : y ∈ Q6StructuralOddFamily.stringFamily.stock ∨
      y ∈ Q6StructuralWorkingReset.family.stock ∨ y ∈ Q6StructuralReturn.family.stock ∨
      y ∈ Q6StructuralSealLN.family.stock) (d : Direction 3) (l : String)
    (h : y d = some l) : StemIn coreStems l := by
  rcases hy with hy | hy | hy | hy
  · obtain ⟨i, rfl⟩ := Family.mem_stock.mp hy
    obtain ⟨g, rfl⟩ := OddStationPrivateExclusion.source_faces i d l h
    exact labelSpell_stem g
  · obtain ⟨r, rfl, _⟩ := (Q6StructuralWorkingReset.mem_fibre_iff d l y).mp
      (Family.mem_fibre.mpr ⟨hy, h⟩)
    exact wr_stem r d l h
  · change y ∈ Q6StructuralReturn.recipe.family.stock at hy
    rw [Q6StructuralIndex.Recipe.family_stock] at hy
    obtain ⟨r, rfl⟩ := (Q6StructuralReturn.mem_stock_iff y).mp hy
    change (Q6StructuralReturn.typedFaces r d).map Q6StructuralReturn.spell = some l at h
    obtain ⟨p, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact return_stem p
  · obtain ⟨r, rfl⟩ := (Q6StructuralSealLN.mem_stock_iff y).mp hy
    change (Q6StructuralSealLN.typedFaces r d).map Q6StructuralSealLN.spell = some l at h
    obtain ⟨p, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact seal_stem p

/-! ## 4. The platform receivers -/

private theorem fam_of_mem (I : Tile.Section4.U4.Inventory String) (x : PhysicalTile 3 String)
    (hx : x ∈ I.stock) : ∃ f, x ∈ (I.family f).stock :=
  Tile.Section4.U4.Inventory.mem_stock.mp hx

/-- The Q6ESTITCH catalogue stock in frame `j`. -/
theorem q6eStitch_stock (j : Fin 4) :
    (Inv.family (.q6eStitch j)).stock =
      Q6StructuralStitch.family.stock.image (FrozenFrames.tile j) := by
  change (if j.val = 0 then Q6StructuralStitch.family
    else FrozenFrameFamilies.frame .q6estitch j).stock = _
  by_cases h : j.val = 0
  · have h0 : j = 0 := Fin.ext h
    subst h0
    rw [if_pos (show ((0 : Fin 4)).val = 0 from rfl)]
    ext t
    simp only [Finset.mem_image, FrozenFrames.tile_zero]
    constructor
    · intro ht
      exact ⟨t, ht, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact hu
  · rw [if_neg h]
    exact FrozenFrames.stock_family _ _

/-- A PROBE component never presents a private `c43-r1-Q…` label, in any frame. -/
private theorem probe_not (j k : Fin 4) (y : PhysicalTile 3 String) (D : Direction 3)
    (tail : String)
    (hy : y ∈ Z10BStructuralProbe.stationFamily.stock ∨ y ∈ Z10BStructuralProbe.resetFamily.stock)
    (hd : FrozenFrames.tile j y D = some (FrozenFrames.label k ("c43-r1-Q" ++ tail))) : False := by
  rcases hy with hy | hy
  · have hx : FrozenFrames.tile j y ∈ (FrozenFrames.family j Z10BStructuralProbe.stationFamily).fibre D
        (some (FrozenFrames.label k ("c43-r1-Q" ++ tail))) := by
      refine Family.mem_fibre.mpr ⟨?_, hd⟩
      rw [FrozenFrames.stock_family]
      exact Finset.mem_image_of_mem _ hy
    rw [ProbePrivateExclusion.probeStation_fibre_empty] at hx
    exact absurd hx (Finset.notMem_empty _)
  · have hx : FrozenFrames.tile j y ∈ (FrozenFrames.family j Z10BStructuralProbe.resetFamily).fibre D
        (some (FrozenFrames.label k ("c43-r1-Q" ++ tail))) := by
      refine Family.mem_fibre.mpr ⟨?_, hd⟩
      rw [FrozenFrames.stock_family]
      exact Finset.mem_image_of_mem _ hy
    rw [ProbePrivateExclusion.probeReset_fibre_empty] at hx
    exact absurd hx (Finset.notMem_empty _)

/-- **Installed receivers of an even label.**  Every installed U5 tile presenting `label k L`
(`L` under an even head) on a face `D` is a frozen-frame image of a Q6ESTITCH source tile or of
a retained even-seal tile of the structural Q6E source, with the same face, provided the F
family carries no even label. -/
theorem platform_even (hF : ∀ j, Free EvenCls (InstInv.family (.f j)))
    (k : Fin 4) (L : String) (hc : EvenCls L) (D : Direction 3)
    (x : PhysicalTile 3 String) (hx : x ∈ P5SeamRepair.r5InventorySeam.stock)
    (hxD : x D = some (FrozenFrames.label k L)) :
    (∃ j : Fin 4, x ∈ (FrozenFrames.family j Q6StructuralStitch.family).fibre D
      (some (FrozenFrames.label k L))) ∨
    (∃ j : Fin 4, x ∈ (FrozenFrames.family j R5Q6Lo3Q6EStructural.sealFamily).fibre D
      (some (FrozenFrames.label k L))) := by
  have hcf : EvenCls (FrozenFrames.label k L) := evenCls_append hc _
  obtain ⟨fam, hfam⟩ := fam_of_mem P5SeamRepair.r5InventorySeam x hx
  change x ∈ (R5Platform.installedInventory.family fam).stock at hfam
  by_cases hr : Residual fam
  · obtain ⟨tail, rfl⟩ := q_of_even hc
    cases fam with
    | z10b j =>
      exfalso
      have hmem : x ∈ ((FrozenFrames.family j Z10BStructural.base).map
          P5SeamRepair.seamRepairAll).fibre D
          (some (FrozenFrames.label k ("c43-r1-Q" ++ tail))) :=
        Family.mem_fibre.mpr ⟨hfam, hxD⟩
      rw [SeamRepairPrivateExclusion.repaired_q_fibre_eq] at hmem
      obtain ⟨hs, hd⟩ := Family.mem_fibre.mp hmem
      rw [FrozenFrames.stock_family] at hs
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hs
      have hface := hd
      rw [FrozenFrames.tile_apply] at hface
      obtain ⟨m, hm, hml⟩ := Option.map_eq_some_iff.mp hface
      rcases (Z10BStructural.mem_base_stock y).mp hy with hy' | hy' | hy'
      · exact framed_stem_ne SD_sep (R5StarChainPlatform.seed_stem y hy' _ m hm) j k hc hml
      · exact framed_stem_ne SD_sep (R5StarChainPlatform.drop_stem y hy' _ m hm) j k hc hml
      · rw [Z10BStructuralCore.coreFamily] at hy'
        simp only [Family.stock_union, Finset.mem_union] at hy'
        rcases hy' with hy' | hy' | hy' | hy' | hy' | hy'
        · exact framed_stem_ne coreStems_sep (core4_stem y (Or.inl hy') _ m hm) j k hc hml
        · exact framed_stem_ne coreStems_sep (core4_stem y (Or.inr (Or.inl hy')) _ m hm) j k hc hml
        · exact framed_stem_ne coreStems_sep
            (core4_stem y (Or.inr (Or.inr (Or.inl hy'))) _ m hm) j k hc hml
        · exact framed_stem_ne coreStems_sep
            (core4_stem y (Or.inr (Or.inr (Or.inr hy'))) _ m hm) j k hc hml
        · exact probe_not j k y _ tail (Or.inl hy') hd
        · exact probe_not j k y _ tail (Or.inr hy') hd
    | q6e j =>
      have hmem : x ∈ ((R5Q6Lo3Q6EStructural.sourceFamily j).map
          P5SeamRepair.seamRepairAll).fibre D
          (some (FrozenFrames.label k ("c43-r1-Q" ++ tail))) :=
        Family.mem_fibre.mpr ⟨hfam, hxD⟩
      rw [SeamRepairPrivateExclusion.repaired_q_fibre_eq] at hmem
      obtain ⟨hs, hd⟩ := Family.mem_fibre.mp hmem
      rw [R5Q6Lo3Q6EStructural.sourceFamily, FrozenFrames.stock_family] at hs
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hs
      have hface := hd
      rw [FrozenFrames.tile_apply] at hface
      obtain ⟨m, hm, hml⟩ := Option.map_eq_some_iff.mp hface
      rw [R5Q6Lo3Q6EStructural.sourceBase] at hy
      simp only [Family.stock_union, Finset.mem_union] at hy
      rcases hy with hy | hy | hy | hy
      · exact (framed_stem_ne coreStems_sep (evenStation_stem y hy _ m hm) j k hc hml).elim
      · right
        refine ⟨j, Family.mem_fibre.mpr ⟨?_, hd⟩⟩
        rw [FrozenFrames.stock_family]
        exact Finset.mem_image_of_mem _ hy
      · exact (probe_not j k y _ tail (Or.inl hy) hd).elim
      · exact (probe_not j k y _ tail (Or.inr hy) hd).elim
    | q6eStitch j =>
      have hmem : x ∈ ((Inv.family (.q6eStitch j)).map
          P5SeamRepair.seamRepairAll).fibre D
          (some (FrozenFrames.label k ("c43-r1-Q" ++ tail))) :=
        Family.mem_fibre.mpr ⟨hfam, hxD⟩
      rw [SeamRepairPrivateExclusion.repaired_q_fibre_eq] at hmem
      obtain ⟨hs, hd⟩ := Family.mem_fibre.mp hmem
      rw [q6eStitch_stock] at hs
      left
      refine ⟨j, Family.mem_fibre.mpr ⟨?_, hd⟩⟩
      rw [FrozenFrames.stock_family]
      exact hs
    | f j => exact (hF j x hfam D _ hxD hcf).elim
    | _ => exact hr.elim
  · exact (foreign_free fam hr x hfam D _ hxD hcf).elim

end Tile.Section4.Round3.R5StarQ6EvenPlatform

#print axioms Tile.Section4.Round3.R5StarQ6EvenPlatform.foreign_free
#print axioms Tile.Section4.Round3.R5StarQ6EvenPlatform.platform_even
