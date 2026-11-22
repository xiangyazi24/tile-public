/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Prefix.EvenStitchContact
import Tile.Construction.Prefix.PrefixeTypedOwned

/-!
# Whole-U* outgoing law of the retained even seal (Q6E)

The retained even seal of the structural Q6E source
(`Tile.Construction.Prefix.Lo3PrefixEven.sealFamily`: the cap suffix from source cell 15, the west
path, the head path without its last cell, and the fork) is the odd seal grammar
`Tile.Construction.Prefix.SealLN` spelled in the even seal namespace `c43-r1-Q6SEAL-even[`
(`sealSpell`).  Its first cap cell receives the Q6ESTITCH cap re-entry
(`Tile.Construction.Prefix.EvenStitchRoles.cap14_recv`); the deleted head exit is replaced by the
single ORIGIN seal tile `Tile.Construction.Family.OriginE.seal0` (`ORIGIN_E_SEAL`), which presents
the head edge 5 on `ym`.

* `platform_seal`: an installed tile presenting a framed label of the even seal namespace is a
  frozen Q6ESTITCH tile, a frozen retained even-seal tile, or an ORIGIN seal tile (the other
  catalogue families by their stem grammars, F by its six roots, the Z10B/Q6E components by
  their literal stems and the private-`Q` PROBE exclusion);
* `emb`, `typed_eq`: a retained role is the odd typed seal role with the same faces (cap index
  shifted by one), so the typed CHAIN wires of `Tile.Construction.Prefix.ProbeTailRouteChainTyped`
  describe it;
* `frame_mem_U5`, `frame_mem_star`: every framed retained even-seal role is installed in U*;
* `positive_contact`: **every positive contact of a framed retained even-seal role with a U*
  tile is on its designated input face `turnJ turn (sealIn r)`, or with a framed retained
  even-seal role whose designated input is the opposite face (`SealChild`), or (head cell 5) with
  the ORIGIN seal tile `Tile.Construction.Family.OriginE.rotate turn seal0` on its `ym` face.**

No `sorry`, `axiom` or `native_decide`; no stock, catalogue or state enumeration.
-/

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.EvenSealContact

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Family.OwnedCore
open Tile.Construction.Family.OwnedFamHeads
open Tile.Construction.Family.OwnedFamGroupA
open Tile.Construction.Family.OwnedFamGroupB
open Tile.Construction.Family.OwnedFamRet
open Tile.Construction.Family.OwnedFamCbp
open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems drp_grammar q6d_grammar)
open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face tile_face_opp)
open Tile.Construction.Labels.SourceLabelGrammar (Closed)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

/-! ## 1. The even seal namespace -/

def sealHead : String := "c43-r1-Q6SEAL-even["

def sealHeads : List String := [sealHead]

/-- A label in the even seal namespace. -/
abbrev SealCls (s : String) : Prop := HeadIn sealHeads s

theorem sealCls_append {s : String} (h : SealCls s) (x : String) : SealCls (s ++ x) := by
  obtain ⟨hd, hh, hp⟩ := h
  exact ⟨hd, hh, hp.trans (by rw [String.toList_append]; exact List.prefix_append _ _)⟩

theorem sealCls_iff (s : String) : SealCls s ↔ sealHead.toList <+: s.toList := by
  constructor
  · rintro ⟨hd, hh, hp⟩
    simp only [sealHeads, List.mem_singleton] at hh
    subst hh; exact hp
  · intro h; exact ⟨sealHead, List.mem_singleton_self _, h⟩

theorem q_of_seal {L : String} (h : SealCls L) : ∃ tail, L = "c43-r1-Q" ++ tail := by
  have hq : "c43-r1-Q".toList <+: L.toList :=
    (show "c43-r1-Q".toList <+: sealHead.toList by decide).trans ((sealCls_iff L).mp h)
  obtain ⟨t, ht⟩ := hq
  exact ⟨String.ofList t, by
    apply String.toList_injective
    rw [← ht]
    simp only [String.toList_append, String.toList_ofList]⟩

/-- A stemmed label is never a framed even-seal label. -/
theorem framed_stem_ne {P : List String} (hsep : ∀ p ∈ P, Sep p sealHeads) {m : String}
    (hm : StemIn P m) (j k : Fin 4) {L : String} (hL : SealCls L) :
    Tile.Construction.Frames.Frozen.label j m ≠ Tile.Construction.Frames.Frozen.label k L := by
  intro h
  have h1 : SealCls (Tile.Construction.Frames.Frozen.label k L) := sealCls_append hL _
  rw [← h] at h1
  exact not_headIn_of_stemIn hsep (hm.append _) h1

/-! ## 2. F and the seventeen foreign families -/

theorem fRoots_seal_sep : ∀ p ∈ Tile.Construction.Family.FRoot.fRoots, Sep p sealHeads := by decide

theorem seam_seal_sep : ∀ p ∈ seamStems, Sep p sealHeads := by decide

/-- The installed F family carries no even-seal label. -/
theorem f_seal_free (j : Fin 4) : Free SealCls (InstInv.family (.f j)) :=
  free_installed_of_old SealCls _ (Tile.Construction.Family.FRoot.f_free_of fRoots_seal_sep j)
    (fun j' p _ => not_headIn_of_stemIn seam_seal_sep (seam_grammar (j' + 2) p))

private theorem gateStems_sep : ∀ p ∈ gateStems, Sep p sealHeads := by decide
private theorem gateSideStems_sep : ∀ p ∈ gateSideStems, Sep p sealHeads := by decide
private theorem cbpStems_sep : ∀ p ∈ cbpStems, Sep p sealHeads := by decide
private theorem cdprimeStems_sep : ∀ p ∈ cdprimeStems, Sep p sealHeads := by decide
private theorem fanStems_sep : ∀ p ∈ fanStems, Sep p sealHeads := by decide
private theorem fupStems_sep : ∀ p ∈ fupStems, Sep p sealHeads := by decide
private theorem legStems_sep : ∀ p ∈ legStems, Sep p sealHeads := by decide
private theorem originGateStems_sep : ∀ p ∈ originGateStems, Sep p sealHeads := by decide
private theorem originTagStems_sep : ∀ p ∈ originTagStems, Sep p sealHeads := by decide
private theorem retStems_sep : ∀ p ∈ retStems, Sep p sealHeads := by decide
private theorem strippedStems_sep : ∀ p ∈ strippedStems, Sep p sealHeads := by decide
private theorem seedStems_sep : ∀ p ∈ seedStems, Sep p sealHeads := by decide
private theorem drpStems_sep : ∀ p ∈ drpStems, Sep p sealHeads := by decide
private theorem q6dStems_sep : ∀ p ∈ q6dStems, Sep p sealHeads := by decide
private theorem race55Stems_sep : ∀ p ∈ race55Stems, Sep p sealHeads := by decide

theorem installed_free_of_grammar' {P : List String} {k : Inv.Fam}
    (hG : StemGrammar P (Inv.family k)) (hsep : ∀ p ∈ P, Sep p sealHeads) :
    Free SealCls (InstInv.family k) :=
  free_installed_of_grammar hG hsep seam_seal_sep

/-- The five catalogue schemas not excluded by a stem grammar. -/
def Residual : Inv.Fam → Prop
  | .z10b _ | .q6e _ | .f _ | .q6eStitch _ | .originSeal _ => True
  | _ => False

/-- **The other sixteen installed schemas carry no even-seal label.** -/
theorem foreign_free (k : Inv.Fam) (hk : ¬ Residual k) :
    Free SealCls (InstInv.family k) := by
  cases k with
  | bgate j => exact installed_free_of_grammar' (bgate_grammar j) gateStems_sep
  | bgateSide s j => exact installed_free_of_grammar' (bgateSide_grammar s j) gateSideStems_sep
  | cbp s => exact installed_free_of_grammar' (cbp_grammar s) cbpStems_sep
  | cdprime j => exact installed_free_of_grammar' (cdprime_grammar j) cdprimeStems_sep
  | drp j => exact installed_free_of_grammar' (drp_grammar j) drpStems_sep
  | f j => exact (hk trivial).elim
  | fan s => exact installed_free_of_grammar' (fan_grammar s) fanStems_sep
  | fup s => exact installed_free_of_grammar' (fup_grammar s) fupStems_sep
  | leg j => exact installed_free_of_grammar' (leg_grammar j) legStems_sep
  | originGate j => exact installed_free_of_grammar' (originGate_grammar j) originGateStems_sep
  | originProbeRace j =>
    exact installed_free_of_grammar' (originProbeRace_grammar j) originTagStems_sep
  | originRetCd j => exact installed_free_of_grammar' (originRetCd_grammar j) originTagStems_sep
  | originSeal j => exact (hk trivial).elim
  | q6d j => exact installed_free_of_grammar' (q6d_grammar j) q6dStems_sep
  | q6eStitch j => exact (hk trivial).elim
  | q6e j => exact (hk trivial).elim
  | race55 j => exact installed_free_of_grammar' (race55_grammar j) race55Stems_sep
  | ret j => exact installed_free_of_grammar' (ret_grammar j) retStems_sep
  | retSide s j => exact installed_free_of_grammar' (retSide_grammar s j) strippedStems_sep
  | seed => exact installed_free_of_grammar' seed_grammar seedStems_sep
  | z10b j => exact (hk trivial).elim

theorem coreStems_sep : ∀ p ∈ Tile.Construction.Prefix.EvenPlatform.coreStems, Sep p sealHeads := by
    decide

theorem SD_sep : ∀ p ∈ Tile.Construction.Chain.Platform.SD, Sep p sealHeads := by decide

/-! ## 3. The platform receivers of an even-seal label -/

private theorem fam_of_mem (I : Tile.Construction.Family.Inventory String)
    (x : PhysicalTile 3 String)
    (hx : x ∈ I.stock) : ∃ f, x ∈ (I.family f).stock :=
  Tile.Construction.Family.Inventory.mem_stock.mp hx

/-- A PROBE component never presents a private `c43-r1-Q…` label, in any frame. -/
private theorem probe_not (j k : Fin 4) (y : PhysicalTile 3 String) (D : Direction 3)
    (tail : String)
    (hy : y ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock ∨ y ∈
        Tile.Construction.FrameZero.Probe.resetFamily.stock)
    (hd : Tile.Construction.Frames.Frozen.tile j y D =
        some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail))) : False := by
  rcases hy with hy | hy
  · have hx : Tile.Construction.Frames.Frozen.tile j y ∈
      (Tile.Construction.Frames.Frozen.family j
      Tile.Construction.FrameZero.Probe.stationFamily).fibre D
        (some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail))) := by
      refine Tile.Construction.Family.Family.mem_fibre.mpr ⟨?_, hd⟩
      rw [Tile.Construction.Frames.Frozen.stock_family]
      exact Finset.mem_image_of_mem _ hy
    rw [Tile.Construction.Probe.PrivateExclusion.probeStation_fibre_empty] at hx
    exact absurd hx (Finset.notMem_empty _)
  · have hx : Tile.Construction.Frames.Frozen.tile j y ∈
      (Tile.Construction.Frames.Frozen.family j Tile.Construction.FrameZero.Probe.resetFamily).fibre
      D
        (some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail))) := by
      refine Tile.Construction.Family.Family.mem_fibre.mpr ⟨?_, hd⟩
      rw [Tile.Construction.Frames.Frozen.stock_family]
      exact Finset.mem_image_of_mem _ hy
    rw [Tile.Construction.Probe.PrivateExclusion.probeReset_fibre_empty] at hx
    exact absurd hx (Finset.notMem_empty _)

/-- **Installed receivers of an even-seal label.**  Every installed U5 tile presenting
`label k L` (`L` in the even seal namespace) on a face `D` is a frozen-frame image of a
Q6ESTITCH source tile or of a retained even-seal tile (same face), or an ORIGIN seal tile. -/
theorem platform_seal (k : Fin 4) (L : String) (hc : SealCls L) (D : Direction 3)
    (x : PhysicalTile 3 String)
        (hx : x ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (hxD : x D = some (Tile.Construction.Frames.Frozen.label k L)) :
    (∃ j : Fin 4, x ∈ (Tile.Construction.Frames.Frozen.family j
        Tile.Construction.Prefix.Stitch.family).fibre D
      (some (Tile.Construction.Frames.Frozen.label k L))) ∨
    (∃ j : Fin 4, x ∈ (Tile.Construction.Frames.Frozen.family j
        Tile.Construction.Prefix.Lo3PrefixEven.sealFamily).fibre D
      (some (Tile.Construction.Frames.Frozen.label k L))) ∨
    (∃ j : Fin 4, x = Tile.Construction.Family.OriginE.rotate j
        Tile.Construction.Family.OriginE.seal0) := by
  have hcf : SealCls (Tile.Construction.Frames.Frozen.label k L) := sealCls_append hc _
  obtain ⟨fam, hfam⟩ := fam_of_mem Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam x hx
  change x ∈ (Tile.Construction.Platform.TileNumbering.installedInventory.family fam).stock at hfam
  by_cases hr : Residual fam
  · obtain ⟨tail, rfl⟩ := q_of_seal hc
    cases fam with
    | z10b j =>
      exfalso
      have hmem : x ∈ ((Tile.Construction.Frames.Frozen.family j
          Tile.Construction.FrameZero.Z10BStructural.base).map
          Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll).fibre D
          (some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail))) :=
        Tile.Construction.Family.Family.mem_fibre.mpr ⟨hfam, hxD⟩
      rw [Tile.Construction.Probe.SeamRepairPrivateExclusion.repaired_q_fibre_eq] at hmem
      obtain ⟨hs, hd⟩ := Tile.Construction.Family.Family.mem_fibre.mp hmem
      rw [Tile.Construction.Frames.Frozen.stock_family] at hs
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hs
      have hface := hd
      rw [Tile.Construction.Frames.Frozen.tile_apply] at hface
      obtain ⟨m, hm, hml⟩ := Option.map_eq_some_iff.mp hface
      rcases (Tile.Construction.FrameZero.Z10BStructural.mem_base_stock y).mp hy with
          hy' | hy' | hy'
      · exact framed_stem_ne SD_sep (Tile.Construction.Chain.Platform.seed_stem y hy' _ m hm) j k hc
          hml
      · exact framed_stem_ne SD_sep (Tile.Construction.Chain.Platform.drop_stem y hy' _ m hm) j k hc
          hml
      · rw [Tile.Construction.FrameZero.Core.coreFamily] at hy'
        simp only [Tile.Construction.Family.Family.stock_union, Finset.mem_union] at hy'
        rcases hy' with hy' | hy' | hy' | hy' | hy' | hy'
        · exact framed_stem_ne coreStems_sep
            (Tile.Construction.Prefix.EvenPlatform.core4_stem y (Or.inl hy') _ m hm) j k hc hml
        · exact framed_stem_ne coreStems_sep
            (Tile.Construction.Prefix.EvenPlatform.core4_stem y (Or.inr (Or.inl hy')) _ m hm) j k hc
                hml
        · exact framed_stem_ne coreStems_sep
            (Tile.Construction.Prefix.EvenPlatform.core4_stem y (Or.inr (Or.inr (Or.inl hy'))) _ m
                hm) j k hc hml
        · exact framed_stem_ne coreStems_sep
            (Tile.Construction.Prefix.EvenPlatform.core4_stem y (Or.inr (Or.inr (Or.inr hy'))) _ m
                hm) j k hc hml
        · exact probe_not j k y _ tail (Or.inl hy') hd
        · exact probe_not j k y _ tail (Or.inr hy') hd
    | q6e j =>
      have hmem : x ∈ ((Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).map
          Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll).fibre D
          (some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail))) :=
        Tile.Construction.Family.Family.mem_fibre.mpr ⟨hfam, hxD⟩
      rw [Tile.Construction.Probe.SeamRepairPrivateExclusion.repaired_q_fibre_eq] at hmem
      obtain ⟨hs, hd⟩ := Tile.Construction.Family.Family.mem_fibre.mp hmem
      rw [Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily,
          Tile.Construction.Frames.Frozen.stock_family] at hs
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hs
      have hface := hd
      rw [Tile.Construction.Frames.Frozen.tile_apply] at hface
      obtain ⟨m, hm, hml⟩ := Option.map_eq_some_iff.mp hface
      rw [Tile.Construction.Prefix.Lo3PrefixEven.sourceBase] at hy
      simp only [Tile.Construction.Family.Family.stock_union, Finset.mem_union] at hy
      rcases hy with hy | hy | hy | hy
      · exact (framed_stem_ne coreStems_sep
          (Tile.Construction.Prefix.EvenPlatform.evenStation_stem y hy _ m hm) j k hc hml).elim
      · right; left
        refine ⟨j, Tile.Construction.Family.Family.mem_fibre.mpr ⟨?_, hd⟩⟩
        rw [Tile.Construction.Frames.Frozen.stock_family]
        exact Finset.mem_image_of_mem _ hy
      · exact (probe_not j k y _ tail (Or.inl hy) hd).elim
      · exact (probe_not j k y _ tail (Or.inr hy) hd).elim
    | q6eStitch j =>
      have hmem : x ∈ ((Inv.family (.q6eStitch j)).map
          Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll).fibre D
          (some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail))) :=
        Tile.Construction.Family.Family.mem_fibre.mpr ⟨hfam, hxD⟩
      rw [Tile.Construction.Probe.SeamRepairPrivateExclusion.repaired_q_fibre_eq] at hmem
      obtain ⟨hs, hd⟩ := Tile.Construction.Family.Family.mem_fibre.mp hmem
      rw [Tile.Construction.Prefix.EvenPlatform.q6eStitch_stock] at hs
      left
      refine ⟨j, Tile.Construction.Family.Family.mem_fibre.mpr ⟨?_, hd⟩⟩
      rw [Tile.Construction.Frames.Frozen.stock_family]
      exact hs
    | originSeal j =>
      have hmem : x ∈ ((Inv.family (.originSeal j)).map
          Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll).fibre D
          (some (Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail))) :=
        Tile.Construction.Family.Family.mem_fibre.mpr ⟨hfam, hxD⟩
      rw [Tile.Construction.Probe.SeamRepairPrivateExclusion.repaired_q_fibre_eq] at hmem
      obtain ⟨hs, _⟩ := Tile.Construction.Family.Family.mem_fibre.mp hmem
      change x ∈ (Tile.Construction.Family.OriginE.sealFamily j).stock at hs
      simp only [Tile.Construction.Family.OriginE.sealFamily,
          Tile.Construction.Family.Family.stock_ofList, List.mem_toFinset,
        List.mem_singleton] at hs
      exact Or.inr (Or.inr ⟨j, hs⟩)
    | f j => exact (f_seal_free j x hfam D _ hxD hcf).elim
    | _ => exact hr.elim
  · exact (foreign_free fam hr x hfam D _ hxD hcf).elim

/-! ## 4. The retained roles as odd typed seal roles -/

abbrev SRole := Tile.Construction.Prefix.Lo3PrefixEven.SealRole

/-- The odd typed seal role with the same faces. -/
def emb : SRole → Tile.Construction.Prefix.SealLN.Role
  | .cap i => .cap ⟨i.val + 1, by have := i.isLt; omega⟩
  | .west i => .west i
  | .head i => .head ⟨i.val, by have := i.isLt; omega⟩
  | .fork => .fork

theorem typed_eq (r : SRole) :
    Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces r =
        Tile.Construction.Prefix.SealLN.typedFaces (emb r) := by
  cases r with
  | cap i =>
    funext e
    have hidx : (⟨i.val + 15, by have := i.isLt; omega⟩ :
        Fin (Tile.Construction.Prefix.SealLN.points .cap).length) =
        Tile.Construction.Prefix.SealLN.capIndex ⟨i.val + 1, by have := i.isLt; omega⟩ :=
      Fin.ext (by simp only [Tile.Construction.Prefix.SealLN.capIndex] <;> omega)
    change Tile.Construction.Prefix.SealLN.serialTile .cap _ e =
        Tile.Construction.Prefix.SealLN.capTile _ e
    unfold Tile.Construction.Prefix.SealLN.capTile
    rw [if_neg (by simp), if_neg (by simp), hidx]
  | west i => rfl
  | head i => rfl
  | fork => rfl

/-- The physical retained even-seal tile. -/
def sealTile (r : SRole) : PhysicalTile 3 String :=
    Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.gen r

theorem sealTile_apply (r : SRole) (d : Direction 3) :
    sealTile r d = (Tile.Construction.Prefix.SealLN.typedFaces (emb r) d).map
        Tile.Construction.Prefix.Lo3PrefixEven.sealSpell := by
  change (Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces r d).map _ = _
  rw [typed_eq]

/-- The designated input face of a retained role (the odd typed seal input face). -/
def sealIn (r : SRole) : Direction 3 := Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealInF
    (emb r)

/-- The framed retained role. -/
def frameSeal (turn : Fin 4) (r : SRole) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile turn (sealTile r)

/-- The odd CHAIN role of a retained role. -/
abbrev cr (r : SRole) : Tile.Construction.Passes.Lift.ChainStock.Role := .inr (.inr (emb r))

theorem tw_eq (r : SRole) (d : Direction 3) :
    (Tile.Construction.Prefix.SealLN.typedFaces (emb r) d).map
        Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealW =
      Tile.Construction.Prefix.ProbeTailRouteChainTyped.TW (cr r) d :=
  Tile.Construction.Prefix.ProbeTailRouteChainTyped.seal_typed_eq (emb r) d

/-! ## 5. The seal ports -/

/-- Wires of the seal interior. -/
def IsSealW : Tile.Construction.Prefix.ProbeTailRouteChainWire.W → Prop
  | .sEdge _ _ | .sFork | .sCont | .sStop => True
  | _ => False

/-- Ports of the seal interior. -/
def SealPort (p : Tile.Construction.Prefix.SealLN.Port) : Prop :=
    IsSealW (Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealW p)

theorem sealPort_cases {p : Tile.Construction.Prefix.SealLN.Port} (h : SealPort p) :
    (∃ ph i, p = .edge ph i) ∨ p = .forkIn ∨ p = .continuePort ∨ p = .stopPort := by
  cases p with
  | edge ph i => exact Or.inl ⟨ph, i, rfl⟩
  | forkIn => exact Or.inr (Or.inl rfl)
  | continuePort => exact Or.inr (Or.inr (Or.inl rfl))
  | stopPort => exact Or.inr (Or.inr (Or.inr rfl))
  | _ => exact h.elim

theorem edge_spell (ph : Tile.Construction.Prefix.SealLN.Phase) (i : Nat) :
    Tile.Construction.Prefix.Lo3PrefixEven.sealSpell (.edge ph i) =
      sealHead ++ ("c43-r1-edge[Q6SEAL," ++ (Tile.Construction.Prefix.SealLN.phaseName ph ++
        ("," ++ (toString i ++ "]]")))) := by
  change "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," ++ Tile.Construction.Prefix.SealLN.phaseName ph ++
      "," ++
    toString i ++ "]]" = _
  rw [show ("c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," : String) =
    "c43-r1-Q6SEAL-even[" ++ "c43-r1-edge[Q6SEAL," from rfl]
  simp only [sealHead, String.append_assoc]

theorem fork_spell : Tile.Construction.Prefix.Lo3PrefixEven.sealSpell .forkIn =
    sealHead ++ "c43-r1-Q6SEAL[fork-in]]" := rfl
theorem cont_spell : Tile.Construction.Prefix.Lo3PrefixEven.sealSpell .continuePort =
    sealHead ++ "c43-r1-Q6SEAL[continue]]" := rfl
theorem stop_spell : Tile.Construction.Prefix.Lo3PrefixEven.sealSpell .stopPort =
    sealHead ++ "c43-r1-Q6SEAL[stop]]" := rfl

theorem seal_cls {p : Tile.Construction.Prefix.SealLN.Port} (h : SealPort p) :
    SealCls (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p) := by
  rw [sealCls_iff]
  rcases sealPort_cases h with ⟨ph, i, rfl⟩ | rfl | rfl | rfl
  · rw [edge_spell, String.toList_append]; exact List.prefix_append _ _
  · rw [fork_spell, String.toList_append]; exact List.prefix_append _ _
  · rw [cont_spell, String.toList_append]; exact List.prefix_append _ _
  · rw [stop_spell, String.toList_append]; exact List.prefix_append _ _

theorem not_seal_reset : ¬ SealCls
    (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell .originalReset) := by
  rw [sealCls_iff]; decide
theorem not_seal_direct : ¬ SealCls
    (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell .directReturn) := by
  rw [sealCls_iff]; decide
theorem not_seal_launch : ¬ SealCls (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell .launch) := by
  rw [sealCls_iff]; decide +kernel

theorem edge_spell' (ph : Tile.Construction.Prefix.SealLN.Phase) (i : Nat) :
    Tile.Construction.Prefix.Lo3PrefixEven.sealSpell (.edge ph i) =
      "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," ++ (Tile.Construction.Prefix.SealLN.phaseName ph ++
        ("," ++ (toString i ++ "]]"))) := by
  change "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," ++ Tile.Construction.Prefix.SealLN.phaseName ph ++
      "," ++
    toString i ++ "]]" = _
  simp only [String.append_assoc]

theorem edge_char26 (ph : Tile.Construction.Prefix.SealLN.Phase) (i : Nat) :
    (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell (.edge ph i)).toList[26]? = some 'e' := by
  rw [edge_spell', Tile.Construction.Odd.StationPrivateExclusion.prefix_char _ _ 26 (by decide)]
  decide

theorem fork_char26 : (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell .forkIn).toList[26]? =
    some 'Q' := by
  decide +kernel
theorem cont_char26 : (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell .continuePort).toList[26]? =
    some 'Q' := by
  decide +kernel
theorem stop_char26 : (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell .stopPort).toList[26]? =
    some 'Q' := by
  decide +kernel

private theorem phase_tail_inj (ph ph' : Tile.Construction.Prefix.SealLN.Phase) (i i' : Nat)
    (h : Tile.Construction.Prefix.SealLN.phaseName ph ++ ("," ++ (toString i ++ "]]")) =
      Tile.Construction.Prefix.SealLN.phaseName ph' ++ ("," ++ (toString i' ++ "]]"))) :
    ph = ph' ∧ i = i' := by
  have hc0 := congrArg (fun s : String => s.toList[0]?) h
  cases ph <;> cases ph' <;>
  first
    | (simp only [Tile.Construction.Prefix.SealLN.phaseName, String.append_right_inj,
        String.append_left_inj] at h
       exact ⟨rfl, Tile.Construction.Family.DecimalNames.decimal_repr_injective _ _ h⟩)
    | (exfalso
       change (Tile.Construction.Prefix.SealLN.phaseName _ ++ _).toList[0]? =
         (Tile.Construction.Prefix.SealLN.phaseName _ ++ _).toList[0]? at hc0
       simp only [Tile.Construction.Prefix.SealLN.phaseName] at hc0
       rw [Tile.Construction.Odd.StationPrivateExclusion.prefix_char _ _ 0 (by decide),
         Tile.Construction.Odd.StationPrivateExclusion.prefix_char _ _ 0 (by decide)] at hc0
       exact absurd hc0 (by decide))

/-- **The even seal spelling is injective at the interior ports.** -/
theorem sealSpell_inj {p q : Tile.Construction.Prefix.SealLN.Port} (hp : SealPort p)
    (h : Tile.Construction.Prefix.Lo3PrefixEven.sealSpell q =
        Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p) : q = p := by
  have hq : SealPort q := by
    have hs : SealCls (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell q) := h ▸ seal_cls hp
    cases q with
    | originalReset => exact absurd hs not_seal_reset
    | directReturn => exact absurd hs not_seal_direct
    | launch => exact absurd hs not_seal_launch
    | _ => trivial
  rcases sealPort_cases hp with ⟨ph, i, rfl⟩ | rfl | rfl | rfl <;>
  rcases sealPort_cases hq with ⟨ph', i', rfl⟩ | rfl | rfl | rfl
  all_goals first
    | rfl
    | (rw [edge_spell, edge_spell, String.append_right_inj, String.append_right_inj] at h
       obtain ⟨rfl, rfl⟩ := phase_tail_inj _ _ _ _ h
       rfl)
    | (exfalso
       have hc := congrArg (fun s : String => s.toList[26]?) h
       simp only [edge_char26, fork_char26, cont_char26, stop_char26] at hc
       revert hc
       decide)
    | (exfalso; revert h; decide +kernel)

/-! ## 6. Input and output wires of the retained roles -/

theorem in_sealW (r : SRole) : IsSealW (Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealInW
    (emb r)) := by
  cases r with
  | cap i =>
    simp only [emb, Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealInW,
        Tile.Construction.Prefix.ProbeTailRouteChainTyped.sInW,
      Tile.Construction.Prefix.SealLN.capIndex]
    (try split_ifs) <;> trivial
  | west i =>
    simp only [emb, Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealInW,
        Tile.Construction.Prefix.ProbeTailRouteChainTyped.sInW]
    split_ifs <;> trivial
  | head i =>
    simp only [emb, Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealInW,
        Tile.Construction.Prefix.ProbeTailRouteChainTyped.sInW]
    split_ifs <;> trivial
  | fork => trivial

theorem head_len : (Tile.Construction.Prefix.SealLN.points .head).length = 7 := by decide

theorem out_sealW (r : SRole) {o : Direction 3}
    {w : Tile.Construction.Prefix.ProbeTailRouteChainWire.W}
    (h : (o, w) ∈ Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealOuts (emb r)) :
    IsSealW w ∧ w ≠ .sEdge .cap 14 := by
  cases r with
  | cap i =>
    simp only [emb, Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealOuts, List.mem_singleton,
        Prod.mk.injEq] at h
    rw [h.2]
    unfold Tile.Construction.Prefix.ProbeTailRouteChainTyped.sOutW
    split_ifs
    · refine ⟨trivial, ?_⟩
      simp only [Tile.Construction.Prefix.SealLN.capIndex, ne_eq,
          Tile.Construction.Prefix.ProbeTailRouteChainWire.W.sEdge.injEq,
        true_and]
      omega
    · exact ⟨trivial, by intro h; cases h⟩
  | west i =>
    simp only [emb, Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealOuts, List.mem_singleton,
        Prod.mk.injEq] at h
    rw [h.2]
    unfold Tile.Construction.Prefix.ProbeTailRouteChainTyped.sOutW
    split_ifs
    · exact ⟨trivial, by intro h; cases h⟩
    · exact ⟨trivial, by intro h; cases h⟩
  | head i =>
    simp only [emb, Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealOuts, List.mem_singleton,
        Prod.mk.injEq] at h
    rw [h.2]
    unfold Tile.Construction.Prefix.ProbeTailRouteChainTyped.sOutW
    split_ifs with hlt
    · exact ⟨trivial, by intro h; cases h⟩
    · exfalso
      have h1 := i.isLt
      simp only [head_len] at hlt h1
      omega
  | fork =>
    simp only [emb, Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealOuts, List.mem_cons,
        List.not_mem_nil,
      or_false, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨trivial, by intro h; cases h⟩

/-- A typed face of a retained role carrying a seal wire carries a seal port. -/
theorem port_of_wire {r : SRole} {d : Direction 3}
    {w : Tile.Construction.Prefix.ProbeTailRouteChainWire.W}
    (hw : Tile.Construction.Prefix.ProbeTailRouteChainTyped.TW (cr r) d = some w) (hs : IsSealW w) :
    ∃ p, Tile.Construction.Prefix.SealLN.typedFaces (emb r) d = some p ∧
      Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealW p = w ∧ SealPort p := by
  rw [← tw_eq] at hw
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hw
  exact ⟨p, hp, rfl, hs⟩

/-- The input face carries an interior seal port. -/
theorem input_port (r : SRole) :
    ∃ p, Tile.Construction.Prefix.SealLN.typedFaces (emb r) (sealIn r) = some p ∧ SealPort p := by
  have hw : Tile.Construction.Prefix.ProbeTailRouteChainTyped.TW (cr r) (sealIn r) =
      some (Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealInW (emb r)) :=
    Tile.Construction.Prefix.ProbeTailRouteChainTyped.ioT_in _ _ _
  obtain ⟨p, hp, _, hs⟩ := port_of_wire hw (in_sealW r)
  exact ⟨p, hp, hs⟩

theorem input_face (r : SRole) : (sealTile r (sealIn r)).isSome = true := by
  obtain ⟨p, hp, _⟩ := input_port r
  rw [sealTile_apply, hp]; rfl

/-! ## 7. The framed retained roles are installed -/

theorem seal_mem_base (r : SRole) : sealTile r ∈
    Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock :=
  (Tile.Construction.Prefix.PrefixeTypedFamily.mem_base_stock _).mpr
      (Or.inr (Or.inl (Tile.Construction.Family.Family.gen_mem_stock
      Tile.Construction.Prefix.Lo3PrefixEven.sealFamily r)))

theorem frame_fixed (turn : Fin 4) (r : SRole) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll (frameSeal turn r) =
        frameSeal turn r := by
  obtain ⟨p, hp, hs⟩ := input_port r
  obtain ⟨tail, ht⟩ := q_of_seal (seal_cls hs)
  apply Tile.Construction.Probe.SeamRepairPrivateExclusion.seamRepairAll_fixed_of_q _ turn
      (turnJ turn (sealIn r)) tail
  rw [frameSeal, tile_face, sealTile_apply, hp]
  change some (Tile.Construction.Frames.Frozen.label turn
      (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p)) = _
  rw [ht]

private theorem mem_of_family (I : Tile.Construction.Family.Inventory String) (f : I.Fam)
    (x : PhysicalTile 3 String) (h : x ∈ (I.family f).stock) : x ∈ I.stock :=
  Tile.Construction.Family.Inventory.mem_stock.mpr ⟨f, h⟩

/-- **Every framed retained even-seal role is an installed U5 tile.** -/
theorem frame_mem_U5 (turn : Fin 4) (r : SRole) :
    frameSeal turn r ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock := by
  have h : frameSeal turn r ∈ ((Tile.Construction.Labels.Inventory.r5Inventory.family
      (.q6e turn)).map
      Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll).stock := by
    rw [Tile.Construction.Family.Family.stock_map]
    refine Finset.mem_image.mpr ⟨frameSeal turn r, ?_, frame_fixed turn r⟩
    rw [show Tile.Construction.Labels.Inventory.r5Inventory.family (.q6e turn) =
        Tile.Construction.Prefix.PrefixeTypedFamily.q6eTyped turn from
      Tile.Construction.Prefix.PrefixeTypedOwned.repoint_holds turn,
          Tile.Construction.Prefix.PrefixeTypedFamily.q6eTyped_stock]
    exact ⟨_, seal_mem_base r, rfl⟩
  unfold Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  exact mem_of_family (Tile.Construction.FrameZero.ApexSeamRepair.mapInventory
      Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
    Tile.Construction.Labels.Inventory.r5Inventory) (Tile.Construction.Labels.Inventory.Fam.q6e
        turn) _ h

theorem sealTile_head (r : SRole) (d : Direction 3) (l : String) (h : sealTile r d = some l) :
    Tile.Construction.Passes.Delay.DepositPrefixForeign.Head l := by
  rw [sealTile_apply] at h
  obtain ⟨p, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact Tile.Construction.Passes.Delay.DepositPrefixForeign.even_seal_port_head p

/-- **Every framed retained even-seal role is a U* tile.** -/
theorem frame_mem_star (turn : Fin 4) (r : SRole) :
    frameSeal turn r ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock :=
  Tile.Construction.Passes.Delay.DepositRepairStock.old_mem_star _ (frame_mem_U5 turn r)
    (Tile.Construction.Prefix.WorkingResetContact.frozen_not_E _ (sealTile_head r) turn)

/-! ## 8. The ORIGIN seal tile -/

def head5 : String := "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL,head,5]]"

def writer : String := "WRITER_ORIGIN_E:c43-r1-north[north17[base,lo[o,o:kPROBE6.HEAD,3]]]"

theorem seal0_face (q : Direction 3) (a : String) (h : Tile.Construction.Family.OriginE.seal0 q =
    some a) :
    (q = Tile.Checker.TreeStock.ym ∧ a = head5) ∨ a = writer := by
  unfold Tile.Construction.Family.OriginE.seal0 Tile.Construction.Family.OriginE.mk at h
  split_ifs at h with h1 h2 h3 h4 h5 <;>
    first
      | (cases h; exact Or.inl ⟨h3, rfl⟩)
      | (cases h; exact Or.inr rfl)
      | cases h

theorem frameLabel_eq (j : Fin 4) (s : String) :
    Tile.Construction.Family.OriginE.frameLabel j s = Tile.Construction.Frames.Frozen.label j
        s := by
  unfold Tile.Construction.Family.OriginE.frameLabel Tile.Construction.Frames.Frozen.label
      Tile.Construction.Frames.Frozen.suffix
  split_ifs
  · simp
  · simp only [String.append_assoc]

theorem head5_eq : head5 = Tile.Construction.Prefix.Lo3PrefixEven.sealSpell (.edge .head 5) := rfl

/-- **An ORIGIN seal tile presenting a framed interior even-seal label presents the head edge 5,
in the query frame, on its `ym` face.** -/
theorem origin_face (j k : Fin 4) (D : Direction 3) (p : Tile.Construction.Prefix.SealLN.Port)
    (hp : SealPort p)
    (h : Tile.Construction.Family.OriginE.rotate j Tile.Construction.Family.OriginE.seal0 D =
      some
          (Tile.Construction.Frames.Frozen.label k (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell
          p))) :
    j = k ∧ p = .edge .head 5 ∧ (turnJ k).symm D = Tile.Checker.TreeStock.ym := by
  unfold Tile.Construction.Family.OriginE.rotate at h
  obtain ⟨a, ha, hal⟩ := Option.map_eq_some_iff.mp h
  rw [frameLabel_eq] at hal
  have hcl : Closed (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p) :=
      Tile.Construction.Prefix.EvenStitchRoles.sealSpell_closed p
  rcases seal0_face _ a ha with ⟨hq, rfl⟩ | rfl
  · have hc5 : Closed head5 := Tile.Construction.Prefix.WorkingResetContact.closed_lit (by decide)
    obtain ⟨rfl, he⟩ := Tile.Construction.Labels.SourceLabelGrammar.frame_eq_of_unframed
        hc5.unframed hcl.unframed hal
    refine ⟨rfl, ?_, hq⟩
    rw [head5_eq] at he
    exact (sealSpell_inj hp he).symm
  · exfalso
    have hcw : Closed writer := Tile.Construction.Prefix.WorkingResetContact.closed_lit (by decide)
    obtain ⟨rfl, he⟩ := Tile.Construction.Labels.SourceLabelGrammar.frame_eq_of_unframed
        hcw.unframed hcl.unframed hal
    have hs := (sealCls_iff _).mp (seal_cls hp)
    rw [← he] at hs
    revert hs
    decide

/-! ## 9. U* receivers of an interior even-seal label -/

/-- No Q6ESTITCH wire is spelled in the even seal namespace. -/
theorem preE_seal : ∀ t : Tile.Construction.Prefix.ProbeTailRouteChainWire.Tag,
    Tile.Construction.Prefix.ProbeTailRouteChainWire.Incomparable
        (Tile.Construction.Prefix.EvenWire.preE t).toList sealHead.toList := by
  decide +kernel

theorem spellE_not_seal (w : Tile.Construction.Prefix.ProbeTailRouteChainWire.W) : ¬ SealCls
    (Tile.Construction.Prefix.EvenWire.spellE w) := by
  rw [sealCls_iff, Tile.Construction.Prefix.EvenWire.spellE_eq, String.toList_append]
  intro h
  obtain ⟨h1, h2⟩ := preE_seal (Tile.Construction.Prefix.ProbeTailRouteChainWire.tag w)
  rcases List.prefix_or_prefix_of_prefix h (List.prefix_append _ _) with h3 | h3
  · exact h2 h3
  · exact h1 h3

/-- Every U* receiver of a framed interior even-seal label is a framed retained even-seal tile
presenting the label on the unframed receiving face, the ORIGIN seal tile on `ym` (head edge 5),
or a Q6ESTITCH tile (cap edge 14). -/
theorem star_recv (turn : Fin 4) (r : SRole) (d : Direction 3)
    (p : Tile.Construction.Prefix.SealLN.Port)
    (hp : SealPort p) (hl : Tile.Construction.Prefix.SealLN.typedFaces (emb r) d = some p)
    (x : PhysicalTile 3 String)
        (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hf : x (turnJ turn d).opposite =
      some
          (Tile.Construction.Frames.Frozen.label turn
          (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p))) :
    (∃ r', x = frameSeal turn r' ∧
      Tile.Construction.Prefix.SealLN.typedFaces (emb r') d.opposite = some p) ∨
    (x = Tile.Construction.Family.OriginE.rotate turn Tile.Construction.Family.OriginE.seal0 ∧
        p = .edge .head 5 ∧
      (turnJ turn).symm (turnJ turn d).opposite = Tile.Checker.TreeStock.ym) ∨
    p = .edge .cap 14 := by
  have hc : SealCls (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p) := seal_cls hp
  have hcl : Closed (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p) :=
      Tile.Construction.Prefix.EvenStitchRoles.sealSpell_closed p
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff x).mp hx with
      ⟨hold, _⟩ | hnew
  · rcases platform_seal turn _ hc _ x hold hf with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, rfl⟩
    · right; right
      obtain ⟨_, u, hu, rfl⟩ := Tile.Construction.Prefix.WorkingResetContact.frozen_closed_fibre
        Tile.Construction.Prefix.EvenStitchRoles.stitch_closed hcl hj
      obtain ⟨r', rfl, hr'⟩ := (Tile.Construction.Prefix.Stitch.mem_fibre_iff _ _ _).mp hu
      rcases Tile.Construction.Prefix.EvenStitchRoles.role_face r' _ _ hr' with ⟨_, w, _, _, hsp⟩ |
        ⟨_, ⟨_, hsp⟩ | ⟨_, hsp⟩⟩
      · rw [hsp] at hc; exact absurd hc (spellE_not_seal w)
      · rw [hsp] at hc; exact absurd hc (spellE_not_seal _)
      · exact Tile.Construction.Prefix.EvenStitchRoles.sealSpell_cap14 p hsp
    · left
      obtain ⟨_, u, hu, rfl⟩ := Tile.Construction.Prefix.WorkingResetContact.frozen_closed_fibre
        Tile.Construction.Prefix.EvenStitchRoles.sealE_closed hcl hj
      obtain ⟨hs, hd⟩ := Tile.Construction.Family.Family.mem_fibre.mp hu
      obtain ⟨r', rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hs
      rw [← turnJ_opp, Equiv.symm_apply_apply] at hd
      have hd2 := (sealTile_apply r' d.opposite).symm.trans hd
      obtain ⟨q, hq, hqs⟩ := Option.map_eq_some_iff.mp hd2
      exact ⟨r', rfl, by rw [hq, sealSpell_inj hp hqs]⟩
    · obtain ⟨rfl, hp5, hD⟩ := origin_face j turn _ p hp hf
      exact Or.inr (Or.inl ⟨rfl, hp5, hD⟩)
  · exfalso
    have hy : frameSeal turn r (turnJ turn d) =
        some
            (Tile.Construction.Frames.Frozen.label turn
            (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p)) := by
      rw [frameSeal, tile_face, sealTile_apply, hl]; rfl
    exact Tile.Construction.Prefix.WorkingResetContact.N_no_head
      (Tile.Construction.Passes.Delay.DepositPrefixForeign.even_seal_port_head p) turn _
          (frame_mem_U5 turn r) _ hy
      x hnew _ hf

/-! ## 10. The family law -/

/-- A framed retained even-seal role whose designated input is the given face. -/
def SealChild (turn : Fin 4) (x : PhysicalTile 3 String) (d : Direction 3) : Prop :=
  ∃ r' : SRole, x = frameSeal turn r' ∧ turnJ turn (sealIn r') = d

/-- **Whole-U* outgoing law of every framed retained even-seal role.** -/
theorem positive_contact (turn : Fin 4) (r : SRole) (x : PhysicalTile 3 String)
    (e : Direction 3)
        (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (frameSeal turn r) x e) :
    e = turnJ turn (sealIn r) ∨ SealChild turn x e.opposite ∨
      (x = Tile.Construction.Family.OriginE.rotate turn Tile.Construction.Family.OriginE.seal0 ∧
        e.opposite = turnJ turn Tile.Checker.TreeStock.ym) := by
  obtain ⟨g, hu, hv⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  obtain ⟨d, rfl⟩ : ∃ d, e = turnJ turn d := ⟨(turnJ turn).symm e, by simp⟩
  rw [frameSeal, tile_face, sealTile_apply] at hu
  obtain ⟨l, hl0, rfl⟩ := Option.map_eq_some_iff.mp hu
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hl0
  have hf : x (turnJ turn d).opposite =
      some
          (Tile.Construction.Frames.Frozen.label turn
          (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p)) := hv
  have hw : Tile.Construction.Prefix.ProbeTailRouteChainTyped.TW (cr r) d =
      some (Tile.Construction.Prefix.ProbeTailRouteChainTyped.sealW p) := by
    rw [← tw_eq, hp]; rfl
  rcases Tile.Construction.Prefix.ProbeTailRouteChainTyped.ioT_cases _ _ _ d _ hw with
      ⟨hin, _⟩ | hout
  · exact Or.inl (by rw [hin]; rfl)
  · obtain ⟨hsw, hne⟩ := out_sealW r hout
    have hps : SealPort p := hsw
    rcases star_recv turn r d p hps hp x hx hf with ⟨r', rfl, hr'⟩ | ⟨rfl, _, hD⟩ | hcap
    · right; left
      obtain ⟨q, hrecv, _, hdir⟩ :=
          Tile.Construction.Prefix.ProbeTailRouteChainReceiver.output_target hout
      have hq := Tile.Construction.Prefix.ProbeTailRouteChainReceiver.node_eq_of_receiver_face
          (q' := .role (cr r'))
        hrecv (by
          rw [hdir]
          change Tile.Construction.Passes.Lift.ChainStock.faces (cr r') d.opposite = _
          rw [Tile.Construction.Prefix.ProbeTailRouteChainTyped.faces_eq]
          change (Tile.Construction.Prefix.ProbeTailRouteChainTyped.TW (cr r') d.opposite).map
            Tile.Construction.Prefix.ProbeTailRouteChainWire.spellW = _
          rw [← tw_eq, hr']
          rfl)
      subst hq
      refine ⟨r', rfl, ?_⟩
      change Tile.Construction.Prefix.ProbeTailRouteChainTyped.inF (cr r') = d.opposite at hdir
      change turnJ turn (Tile.Construction.Prefix.ProbeTailRouteChainTyped.inF (cr r')) = _
      rw [hdir, turnJ_opp]
    · right; right
      refine ⟨rfl, ?_⟩
      rw [← hD, Equiv.apply_symm_apply]
    · exfalso
      subst hcap
      exact hne rfl

end Tile.Construction.Prefix.EvenSealContact

#print axioms Tile.Construction.Prefix.EvenSealContact.platform_seal
#print axioms Tile.Construction.Prefix.EvenSealContact.typed_eq
#print axioms Tile.Construction.Prefix.EvenSealContact.sealSpell_inj
#print axioms Tile.Construction.Prefix.EvenSealContact.frame_mem_star
#print axioms Tile.Construction.Prefix.EvenSealContact.origin_face
#print axioms Tile.Construction.Prefix.EvenSealContact.star_recv
#print axioms Tile.Construction.Prefix.EvenSealContact.positive_contact
