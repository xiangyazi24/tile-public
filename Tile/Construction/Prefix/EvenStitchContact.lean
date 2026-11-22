/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Prefix.EvenStitchRoles
import Tile.Construction.Family.FRootFree

/-!
# Whole-U* outgoing contacts of every Q6ESTITCH role

For every installed frame `turn` and each of the 297 source roles of the even splice
(`Tile.Construction.Prefix.Stitch.StitchRole`: even working reset, the two reset forks, the even
periodic return, the cap re-entry), every positive contact of the framed role with ANY tile of the
actual repaired stock U* is

* on the role's designated input face `turnJ turn (roleIn r)`, or
* with a framed stitch role whose designated input is the opposite face (`StitchChild`): the
  odd-route receiver `recv w` of the output wire, respelled, and the cap re-entry for the
  periodic return's last terminal exit, or
* (cap re-entry, `zm`) with the framed first retained even-seal cap of the structural Q6E source,
  on its `zp` input.

The F family presents no even-stitch label (`f_even_free`: every F face label begins with one
of the six coarse F roots, `Tile.Construction.Family.FRoot.f_free_of`, and the seam output labels
begin with the reset-terminal stems; both separate from the four even heads).  U5 receivers come
from `Tile.Construction.Prefix.EvenPlatform.platform_even`,
frames from closedness, the stitch receiver from `Tile.Construction.Prefix.EvenWire.typed_recv`, the
even-seal receiver from `Tile.Construction.Prefix.EvenStitchRoles.cap14_recv`; N is excluded by the
DELAY query separation.

No stock, catalogue or state enumeration; no new finite decision over a stock.
-/

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.EvenStitchContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face tile_face_opp)
open Tile.Construction.Passes.Delay.DepositRepairStock
open Tile.Construction.Labels.SourceLabelGrammar (Closed)
open Tile.Construction.Family.OwnedCore
open Tile.Construction.Family.OwnedFamHeads
open Tile.Construction.Prefix.ProbeTailRouteChainWire (W Tag tag Incomparable prefix_cases)
open Tile.Construction.Prefix.ProbeTailRouteChainTyped (TW inF inW outs ioT_cases)
open Tile.Construction.Prefix.ProbeTailRouteChainReceiver (output_target nodeInF)
open Tile.Construction.Prefix.EvenWire (spellE spellTileE toChain faces_eq cap14 preE spellE_eq
    restE
  spellE_injective typed_recv spellE_ne_cap14)
open Tile.Construction.Prefix.EvenPlatform (EvenCls evenHeads platform_even)
open Tile.Construction.Prefix.EvenStitchRoles (frameRole frame_mem_U5 role_face stitch_closed
    sealE_closed faces_mem
  evenCapTile cap14_recv seal_no_direct q_of_spellE)
open Tile.Construction.Prefix.Return (xp zp zm)

/-! ## 0. The F family carries no even label (stated before the local irreducibility block) -/

theorem fRoots_even_sep : ∀ p ∈ Tile.Construction.Family.FRoot.fRoots, Sep p evenHeads := by decide

theorem seam_even_sep : ∀ p ∈ seamStems, Sep p evenHeads := by decide

/-- **The installed F family carries no even-stitch label**, in every frame: the v7g F labels
begin with an F root (`Tile.Construction.Family.FRoot.f_free_of`) and the P5 seam output labels with
a reset-terminal stem (`seam_grammar`); both separate from `evenHeads`. -/
theorem f_even_free (j : Fin 4) :
    Free EvenCls (InstInv.family (.f j)) :=
  free_installed_of_old EvenCls _ (Tile.Construction.Family.FRoot.f_free_of fRoots_even_sep j)
    (fun j' p _ => not_headIn_of_stemIn seam_even_sep (seam_grammar (j' + 2) p))

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  starInventory E N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

abbrev Role := Tile.Construction.Prefix.Stitch.StitchRole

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

theorem out_rr (r : Role) (c : Tile.Construction.Passes.Lift.ChainStock.Role)
    (hc : toChain r = some c)
    {o : Direction 3} {w : W} (h : (o, w) ∈ outs c) :
    isRR (tag w) = true ∧ w ≠ .resetEntry := by
  cases r with
  | workingReset p i =>
    cases hc
    simp only [outs, List.mem_singleton, Prod.mk.injEq] at h
    rw [h.2]
    unfold Tile.Construction.Prefix.ProbeTailRouteChainTyped.rOutW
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
      simp only [outs, Tile.Construction.Prefix.ProbeTailRouteChainTyped.retOuts, List.mem_cons,
          List.not_mem_nil,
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
theorem seal_ne_out (p : Tile.Construction.Prefix.SealLN.Port) (hp : p ≠ .directReturn) (w : W)
    (h : isRR (tag w) = true) (h' : w ≠ .resetEntry) :
    Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p ≠ spellE w := by
  intro he
  cases p with
  | edge ph i =>
    refine rr_ne_seal w h ("c43-r1-edge[Q6SEAL," ++ Tile.Construction.Prefix.SealLN.phaseName ph ++
        "," ++
      toString i ++ "]]") ?_
    rw [← he]
    change "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," ++
        Tile.Construction.Prefix.SealLN.phaseName ph ++ "," ++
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
    have hc : (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell .launch).toList[7]? =
        ("c43-r1-Q" ++ tail).toList[7]? := congrArg (fun s : String => s.toList[7]?) he
    rw [Tile.Construction.Odd.StationPrivateExclusion.prefix_char _ _ 7 (by decide)] at hc
    revert hc
    decide +kernel

/-! ## 3. U5 and N receivers of a stitch label -/


/-- Every U* receiver of a framed even stitch label produced by a stitch role is a framed source
tile of the stitch or of the retained even seal, on the unframed receiving face. -/
theorem star_recv
    (turn : Fin 4) (r : Role) (d : Direction 3) (l : String)
    (hl : Tile.Construction.Prefix.Stitch.faces r d = some l) (hE : EvenCls l)
    (x : PhysicalTile 3 String) (hx : x ∈ starInventory.stock)
    (hf : x (turnJ turn d).opposite = some (Tile.Construction.Frames.Frozen.label turn l)) :
    (∃ u ∈ Tile.Construction.Prefix.Stitch.family.fibre d.opposite (some l), x =
        Tile.Construction.Frames.Frozen.tile turn u) ∨
    (∃ u ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.fibre d.opposite (some l),
      x = Tile.Construction.Frames.Frozen.tile turn u) := by
  have hc : Closed l := stitch_closed _ (faces_mem r) d l hl
  rcases (mem_star_iff x).mp hx with ⟨hold, _⟩ | hnew
  · rcases platform_even (fun j => f_even_free j) turn l hE _ x hold hf with ⟨j, hj⟩ | ⟨j, hj⟩
    · obtain ⟨_, u, hu, rfl⟩ := Tile.Construction.Prefix.WorkingResetContact.frozen_closed_fibre
        stitch_closed hc hj
      rw [← turnJ_opp, Equiv.symm_apply_apply] at hu
      exact Or.inl ⟨u, hu, rfl⟩
    · obtain ⟨_, u, hu, rfl⟩ := Tile.Construction.Prefix.WorkingResetContact.frozen_closed_fibre
        sealE_closed hc hj
      rw [← turnJ_opp, Equiv.symm_apply_apply] at hu
      exact Or.inr ⟨u, hu, rfl⟩
  · exfalso
    have hy : frameRole turn r (turnJ turn d) = some (Tile.Construction.Frames.Frozen.label turn
        l) := by
      rw [frameRole, tile_face, hl]; rfl
    exact Tile.Construction.Prefix.WorkingResetContact.N_no_head
      (Tile.Construction.Passes.Delay.DepositCatalogSources.stitch_role_head r d l hl) turn _
          (frame_mem_U5 turn r) _ hy
      x hnew _ hf

/-! ## 4. The family law -/

/-- **Whole-U* outgoing law of every framed Q6ESTITCH role.** -/
theorem positive_contact
    (turn : Fin 4) (r : Role) (x : PhysicalTile 3 String) (e : Direction 3)
    (hx : x ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (frameRole turn r) x e) :
    e = turnJ turn (roleIn r) ∨ StitchChild turn x e.opposite ∨
      (x = Tile.Construction.Frames.Frozen.tile turn evenCapTile ∧ e.opposite = turnJ turn zp) := by
  obtain ⟨g, hu, hv⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  obtain ⟨d, rfl⟩ : ∃ d, e = turnJ turn d := ⟨(turnJ turn).symm e, by simp⟩
  rw [frameRole, tile_face] at hu
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hu
  have hf : x (turnJ turn d).opposite = some (Tile.Construction.Frames.Frozen.label turn l) := hv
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
      · obtain ⟨r', rfl, hr'⟩ := (Tile.Construction.Prefix.Stitch.mem_fibre_iff _ _ _).mp hu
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
        obtain ⟨hs, hd⟩ := Tile.Construction.Family.Family.mem_fibre.mp hu
        obtain ⟨sr, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hs
        change (Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces sr _).map
            Tile.Construction.Prefix.Lo3PrefixEven.sealSpell =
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
      obtain ⟨r', rfl, hr'⟩ := (Tile.Construction.Prefix.Stitch.mem_fibre_iff _ _ _).mp hu
      rcases role_face r' _ _ hr' with ⟨_, w', _, _, hsp⟩ | ⟨_, ⟨hd, _⟩ | ⟨hd, _⟩⟩
      · exact spellE_ne_cap14 w' hsp.symm
      · exact absurd hd (by decide)
      · exact absurd hd (by decide)
    · right
      refine ⟨by rw [cap14_recv u hu], ?_⟩
      rw [← turnJ_opp]
      rfl

end Tile.Construction.Prefix.EvenStitchContact

#print axioms Tile.Construction.Prefix.EvenStitchContact.f_even_free
#print axioms Tile.Construction.Prefix.EvenStitchContact.star_recv
#print axioms Tile.Construction.Prefix.EvenStitchContact.positive_contact
