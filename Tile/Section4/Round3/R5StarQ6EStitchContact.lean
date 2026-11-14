/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarQ6EStitchRoles
import Tile.Section4.Round3.R5StarFRootFree

/-!
# Whole-U* outgoing contacts of every Q6ESTITCH role

For every installed frame `turn` and each of the 297 source roles of the even splice
(`Q6StructuralStitch.StitchRole`: even working reset, the two reset forks, the even periodic
return, the cap re-entry), every positive contact of the framed role with ANY tile of the actual
repaired stock U* is

* on the role's designated input face `turnJ turn (roleIn r)`, or
* with a framed stitch role whose designated input is the opposite face (`StitchChild`): the
  odd-route receiver `recv w` of the output wire, respelled, and the cap re-entry for the
  periodic return's last terminal exit, or
* (cap re-entry, `zm`) with the framed first retained even-seal cap of the structural Q6E source,
  on its `zp` input.

The F family presents no even-stitch label (`f_even_free`: every F face label begins with one
of the six coarse F roots, `R5StarFRoot.f_free_of`, and the seam output labels begin with the
reset-terminal stems; both separate from the four even heads).  U5 receivers come from
`R5StarQ6EvenPlatform.platform_even`,
frames from closedness, the stitch receiver from `R5StarQ6EvenWire.typed_recv`, the even-seal
receiver from `R5StarQ6EStitchRoles.cap14_recv`; N is excluded by the DELAY query separation.

No stock, catalogue or state enumeration; no new finite decision over a stock.
-/

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace Tile.Section4.Round3.R5StarQ6EStitchContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open OwnedFrame (turnJ turnJ_opp tile_face tile_face_opp)
open DelayDepositRepairStock
open Tile.Section4.U4.SourceLabelGrammar (Closed)
open Tile.Section4.Round3.OwnedCore
open Tile.Section4.Round3.OwnedFamHeads
open P5TRouteChainWire (W Tag tag Incomparable prefix_cases)
open P5TRouteChainTyped (TW inF inW outs ioT_cases)
open P5TRouteChainReceiver (output_target nodeInF)
open R5StarQ6EvenWire (spellE spellTileE toChain faces_eq cap14 preE spellE_eq restE
  spellE_injective typed_recv spellE_ne_cap14)
open R5StarQ6EvenPlatform (EvenCls evenHeads platform_even)
open R5StarQ6EStitchRoles (frameRole frame_mem_U5 role_face stitch_closed sealE_closed faces_mem
  evenCapTile cap14_recv seal_no_direct q_of_spellE)
open Q6StructuralReturn (xp zp zm)

/-! ## 0. The F family carries no even label (stated before the local irreducibility block) -/

theorem fRoots_even_sep : ∀ p ∈ R5StarFRoot.fRoots, Sep p evenHeads := by decide

theorem seam_even_sep : ∀ p ∈ seamStems, Sep p evenHeads := by decide

/-- **The installed F family carries no even-stitch label**, in every frame: the v7g F labels
begin with an F root (`R5StarFRoot.f_free_of`) and the P5 seam output labels with a
reset-terminal stem (`seam_grammar`); both separate from `evenHeads`. -/
theorem f_even_free (j : Fin 4) :
    Free EvenCls (InstInv.family (.f j)) :=
  free_installed_of_old EvenCls _ (R5StarFRoot.f_free_of fRoots_even_sep j)
    (fun j' p _ => not_headIn_of_stemIn seam_even_sep (seam_grammar (j' + 2) p))

attribute [local irreducible] Inventory.stock Family.stock
  starInventory E N DelayDepositRepairLabels.oldStock
  DelayDepositRepairLabels.oldStrings DelayDepositRepairLabels.oldLengths
  DelayDepositRepairLabels.M P5SeamRepair.r5InventorySeam

abbrev Role := Q6StructuralStitch.StitchRole

/-! ## 1. Roles, inputs and children -/

/-- The designated input face of a stitch role. -/
def roleIn (r : Role) : Direction 3 :=
  match toChain r with
  | some c => inF c
  | none => xp

/-- A framed stitch role whose designated input is the given face. -/
def StitchChild (turn : Fin 4) (x : PhysicalTile 3 String) (d : Direction 3) : Prop :=
  ∃ r' : Role, x = frameRole turn r' ∧ turnJ turn (roleIn r') = d

/-! ## 2. The output wires of the respelled roles -/

/-- Reset and return wire tags (not the seal wires or the launch). -/
def isRR : Tag → Bool
  | .sEdge _ | .sFork | .sCont | .sStop | .launch => false
  | _ => true

theorem out_rr (r : Role) (c : G1P5ChainStock.Role) (hc : toChain r = some c)
    {o : Direction 3} {w : W} (h : (o, w) ∈ outs c) :
    isRR (tag w) = true ∧ w ≠ .resetEntry := by
  cases r with
  | workingReset p i =>
    cases hc
    simp only [outs, List.mem_singleton, Prod.mk.injEq] at h
    rw [h.2]
    unfold P5TRouteChainTyped.rOutW
    split_ifs
    · exact ⟨rfl, by intro h; cases h⟩
    · cases p <;> exact ⟨rfl, by intro h; cases h⟩
  | resetFork b =>
    cases hc
    simp only [outs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, by intro h; cases h⟩
  | periodicReturn r =>
    cases hc
    cases r <;>
      simp only [outs, P5TRouteChainTyped.retOuts, List.mem_cons, List.not_mem_nil,
        or_false, Prod.mk.injEq] at h
    all_goals first
      | (rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, by intro h; cases h⟩)
      | (rw [h.2]; split_ifs <;> exact ⟨rfl, by intro h; cases h⟩)
  | capReentry => cases hc

theorem rr_even : ∀ t : Tag, isRR t = true → t ≠ .resetEntry →
    ∃ h ∈ evenHeads, h.toList <+: (preE t).toList := by
  decide +kernel

theorem rr_seal : ∀ t : Tag, isRR t = true →
    Incomparable (preE t).toList "c43-r1-Q6SEAL-even[".toList := by
  decide +kernel

theorem even_of_rr (w : W) (h : isRR (tag w) = true) (h' : w ≠ .resetEntry) :
    EvenCls (spellE w) := by
  have ht : tag w ≠ .resetEntry := by cases w <;> simp_all [tag]
  obtain ⟨hd, hh, hp⟩ := rr_even (tag w) h ht
  refine ⟨hd, hh, hp.trans ?_⟩
  rw [spellE_eq, String.toList_append]
  exact List.prefix_append _ _

/-- A reset/return wire is never spelled in the even-seal namespace. -/
theorem rr_ne_seal (w : W) (h : isRR (tag w) = true) (rest : String) :
    spellE w ≠ "c43-r1-Q6SEAL-even[" ++ rest := by
  intro he
  rw [spellE_eq] at he
  have hl := congrArg String.toList he
  rw [String.toList_append, String.toList_append] at hl
  obtain ⟨h1, h2⟩ := rr_seal (tag w) h
  rcases prefix_cases _ _ hl with h3 | h3
  · exact h1 h3
  · exact h2 h3

/-- A retained even-seal label is never the even spelling of a stitch output wire. -/
theorem seal_ne_out (p : Q6StructuralSealLN.Port) (hp : p ≠ .directReturn) (w : W)
    (h : isRR (tag w) = true) (h' : w ≠ .resetEntry) :
    R5Q6Lo3Q6EStructural.sealSpell p ≠ spellE w := by
  intro he
  cases p with
  | edge ph i =>
    refine rr_ne_seal w h ("c43-r1-edge[Q6SEAL," ++ Q6StructuralSealLN.phaseName ph ++ "," ++
      toString i ++ "]]") ?_
    rw [← he]
    change "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," ++ Q6StructuralSealLN.phaseName ph ++ "," ++
      toString i ++ "]]" = _
    rw [show ("c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," : String) =
      "c43-r1-Q6SEAL-even[" ++ "c43-r1-edge[Q6SEAL," from rfl]
    simp only [String.append_assoc]
  | forkIn => exact rr_ne_seal w h "c43-r1-Q6SEAL[fork-in]]" (by rw [← he]; rfl)
  | continuePort => exact rr_ne_seal w h "c43-r1-Q6SEAL[continue]]" (by rw [← he]; rfl)
  | stopPort => exact rr_ne_seal w h "c43-r1-Q6SEAL[stop]]" (by rw [← he]; rfl)
  | originalReset =>
    exact h' (spellE_injective (show spellE w = spellE .resetEntry from he.symm))
  | directReturn => exact hp rfl
  | launch =>
    have hw2 : w ≠ .launch := by intro hw; subst hw; exact absurd h (by decide)
    obtain ⟨tail, ht⟩ := q_of_spellE w h' hw2
    rw [ht] at he
    have hc : (R5Q6Lo3Q6EStructural.sealSpell .launch).toList[7]? =
        ("c43-r1-Q" ++ tail).toList[7]? := congrArg (fun s : String => s.toList[7]?) he
    rw [OddStationPrivateExclusion.prefix_char _ _ 7 (by decide)] at hc
    revert hc
    decide +kernel

/-! ## 3. U5 and N receivers of a stitch label -/


/-- Every U* receiver of a framed even stitch label produced by a stitch role is a framed source
tile of the stitch or of the retained even seal, on the unframed receiving face. -/
theorem star_recv
    (turn : Fin 4) (r : Role) (d : Direction 3) (l : String)
    (hl : Q6StructuralStitch.faces r d = some l) (hE : EvenCls l)
    (x : PhysicalTile 3 String) (hx : x ∈ starInventory.stock)
    (hf : x (turnJ turn d).opposite = some (FrozenFrames.label turn l)) :
    (∃ u ∈ Q6StructuralStitch.family.fibre d.opposite (some l), x = FrozenFrames.tile turn u) ∨
    (∃ u ∈ R5Q6Lo3Q6EStructural.sealFamily.fibre d.opposite (some l),
      x = FrozenFrames.tile turn u) := by
  have hc : Closed l := stitch_closed _ (faces_mem r) d l hl
  rcases (mem_star_iff x).mp hx with ⟨hold, _⟩ | hnew
  · rcases platform_even (fun j => f_even_free j) turn l hE _ x hold hf with ⟨j, hj⟩ | ⟨j, hj⟩
    · obtain ⟨_, u, hu, rfl⟩ := R5StarQ6WorkingResetContact.frozen_closed_fibre stitch_closed hc hj
      rw [← turnJ_opp, Equiv.symm_apply_apply] at hu
      exact Or.inl ⟨u, hu, rfl⟩
    · obtain ⟨_, u, hu, rfl⟩ := R5StarQ6WorkingResetContact.frozen_closed_fibre sealE_closed hc hj
      rw [← turnJ_opp, Equiv.symm_apply_apply] at hu
      exact Or.inr ⟨u, hu, rfl⟩
  · exfalso
    have hy : frameRole turn r (turnJ turn d) = some (FrozenFrames.label turn l) := by
      rw [frameRole, tile_face, hl]; rfl
    exact R5StarQ6WorkingResetContact.N_no_head
      (DelayDepositCatalogSources.stitch_role_head r d l hl) turn _ (frame_mem_U5 turn r) _ hy
      x hnew _ hf

/-! ## 4. The family law -/

/-- **Whole-U* outgoing law of every framed Q6ESTITCH role.** -/
theorem positive_contact
    (turn : Fin 4) (r : Role) (x : PhysicalTile 3 String) (e : Direction 3)
    (hx : x ∈ starInventory.stock)
    (hpos : 0 < bondStrength R5Platform.glue.interactionLaw (frameRole turn r) x e) :
    e = turnJ turn (roleIn r) ∨ StitchChild turn x e.opposite ∨
      (x = FrozenFrames.tile turn evenCapTile ∧ e.opposite = turnJ turn zp) := by
  obtain ⟨g, hu, hv⟩ := R5StarOrientationProjection.positive_faces _ _ _ hpos
  obtain ⟨d, rfl⟩ : ∃ d, e = turnJ turn d := ⟨(turnJ turn).symm e, by simp⟩
  rw [frameRole, tile_face] at hu
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hu
  have hf : x (turnJ turn d).opposite = some (FrozenFrames.label turn l) := hv
  rcases role_face r d l hl with ⟨c, w, hc, hw, rfl⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rcases ioT_cases _ _ _ d w hw with ⟨hin, _⟩ | hout
    · left
      rw [hin]
      simp only [roleIn, hc]
    · right; left
      obtain ⟨hrr, hne⟩ := out_rr r c hc hout
      obtain ⟨q, hrecv, _, hdir⟩ := output_target hout
      rcases star_recv turn r d _ hl (even_of_rr w hrr hne) x hx hf with
        ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · obtain ⟨r', rfl, hr'⟩ := (Q6StructuralStitch.mem_fibre_iff _ _ _).mp hu
        rcases role_face r' d.opposite _ hr' with ⟨c', w', hc', hw', hsp⟩ |
          ⟨rfl, ⟨hd, hsp⟩ | ⟨hd, hsp⟩⟩
        · have hww : w' = w := spellE_injective hsp.symm
          subst hww
          have hq := typed_recv hout hrecv (by
            change (TW c' d.opposite).map spellE = _
            rw [hw']; rfl)
          subst hq
          refine ⟨r', rfl, ?_⟩
          change inF c' = d.opposite at hdir
          simp only [roleIn, hc', hdir, turnJ_opp]
        · refine ⟨.capReentry, rfl, ?_⟩
          simp only [roleIn, toChain]
          rw [← hd, turnJ_opp]
        · exact absurd hsp (spellE_ne_cap14 w)
      · exfalso
        obtain ⟨hs, hd⟩ := Family.mem_fibre.mp hu
        obtain ⟨sr, rfl⟩ := Family.mem_stock.mp hs
        change (R5Q6Lo3Q6EStructural.sealTypedFaces sr _).map R5Q6Lo3Q6EStructural.sealSpell =
          some (spellE w) at hd
        obtain ⟨p, hp, hsp⟩ := Option.map_eq_some_iff.mp hd
        have hpd : p ≠ .directReturn := by
          rintro rfl; exact seal_no_direct sr _ hp
        exact seal_ne_out p hpd w hrr hne hsp
  · left; rfl
  · right
    have hE : EvenCls cap14 :=
      ⟨"c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL,cap,", by simp [evenHeads], by decide +kernel⟩
    rcases star_recv turn .capReentry zm _ hl hE x hx hf with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · exfalso
      obtain ⟨r', rfl, hr'⟩ := (Q6StructuralStitch.mem_fibre_iff _ _ _).mp hu
      rcases role_face r' _ _ hr' with ⟨_, w', _, _, hsp⟩ | ⟨_, ⟨hd, _⟩ | ⟨hd, _⟩⟩
      · exact spellE_ne_cap14 w' hsp.symm
      · exact absurd hd (by decide)
      · exact absurd hd (by decide)
    · right
      refine ⟨by rw [cap14_recv u hu], ?_⟩
      rw [← turnJ_opp]
      rfl

end Tile.Section4.Round3.R5StarQ6EStitchContact

#print axioms Tile.Section4.Round3.R5StarQ6EStitchContact.f_even_free
#print axioms Tile.Section4.Round3.R5StarQ6EStitchContact.star_recv
#print axioms Tile.Section4.Round3.R5StarQ6EStitchContact.positive_contact
