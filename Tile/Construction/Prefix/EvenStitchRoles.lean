/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Prefix.EvenPlatform
import Tile.Construction.Prefix.EvenWire
import Tile.Construction.Reset.SealDirectReturnSources
import Tile.Construction.Passes.Delay.DepositCatalogSources
import Tile.Construction.Prefix.ProbeTailChainPrivateWire

/-!
# The Q6ESTITCH roles in U* and the retained even-seal cap entry

* `stitch_closed`, `sealE_closed`: every Q6ESTITCH and every retained even-seal label is closed;
* `frame_fixed`, `frame_mem_U5`, `frame_mem_star`: every framed stitch role (all 297 source
  roles) is a fixed point of the P5 seam repair and a U* tile;
* `seal_no_direct`: no retained even-seal role carries the direct-return exit;
* `cap14_recv`: **the only retained even-seal tile carrying the cap re-entry edge
  `c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL,cap,14]]` on `zp` is the first retained cap role**
  (`evenCap0`, source cap cell 15).

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.EvenStitchRoles

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face tile_face_opp)
open Tile.Construction.Passes.Delay.DepositRepairStock
open Tile.Construction.Labels.SourceLabelGrammar (Closed)
open Tile.Construction.Prefix.ProbeTailRouteChainWire (W Tag tag)
open Tile.Construction.Prefix.ProbeTailRouteChainTyped (TW inF inW outs)
open Tile.Construction.Prefix.EvenWire (spellE spellTileE toChain faces_eq cap14 capReentry_some
    preE spellE_eq
  restE)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  starInventory E N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

abbrev Role := Tile.Construction.Prefix.Stitch.StitchRole

/-! ## 1. Closed labels -/

theorem closed_end (a : String) : Closed (a ++ "]") :=
  Tile.Construction.Labels.SourceLabelGrammar.lastChar_append a (b := "]") (by decide)

theorem closed_end2 (a : String) : Closed (a ++ "]]") :=
  Tile.Construction.Labels.SourceLabelGrammar.lastChar_append a (b := "]]") (by decide)

theorem spellE_closed (w : W) : Closed (spellE w) := by
  cases w with
  | rEdge p k => exact closed_end _
  | rLower b => cases b <;> exact closed_end _
  | rWestIn | rUpper | rTailFork | rArrive => exact closed_end _
  | resetEntry | fromHead | toQ0 => exact Tile.Construction.Prefix.WorkingResetContact.closed_lit
                                      (by decide)
  | retE i | retM i | retT i => exact closed_end _
  | retFork | retCont | retStop => exact closed_end _
  | sEdge p i => exact Tile.Construction.Prefix.ProbeTailChainPrivateWire.wire_closed (.sEdge p i)
  | sFork => exact Tile.Construction.Prefix.ProbeTailChainPrivateWire.wire_closed .sFork
  | sCont => exact Tile.Construction.Prefix.ProbeTailChainPrivateWire.wire_closed .sCont
  | sStop => exact Tile.Construction.Prefix.ProbeTailChainPrivateWire.wire_closed .sStop
  | launch => exact Tile.Construction.Prefix.ProbeTailChainPrivateWire.wire_closed .launch

/-- Every face of a stitch role is the respelled typed tile or a cap re-entry face. -/
theorem role_face (r : Role) (d : Direction 3) (l : String)
    (h : Tile.Construction.Prefix.Stitch.faces r d = some l) :
    (∃ c w, toChain r = some c ∧ TW c d = some w ∧ l = spellE w) ∨
      (r = .capReentry ∧ ((d = Tile.Construction.Prefix.Return.xp ∧ l = spellE .toQ0) ∨
        (d = Tile.Construction.Prefix.Return.zm ∧ l = cap14))) := by
  cases hc : toChain r with
  | some c =>
    rw [faces_eq r c hc] at h
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    exact Or.inl ⟨c, w, rfl, hw, rfl⟩
  | none =>
    cases r with
    | capReentry => exact Or.inr ⟨rfl, capReentry_some h⟩
    | _ => cases hc

theorem stitch_closed (u : PhysicalTile 3 String) (hu : u ∈
    Tile.Construction.Prefix.Stitch.family.stock)
    (e : Direction 3) (l : String) (h : u e = some l) : Closed l := by
  obtain ⟨r, rfl, _⟩ := (Tile.Construction.Prefix.Stitch.mem_fibre_iff e l u).mp
      (Tile.Construction.Family.Family.mem_fibre.mpr ⟨hu, h⟩)
  rcases role_face r e l h with ⟨_, w, _, _, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
  · exact spellE_closed w
  · exact spellE_closed _
  · exact Tile.Construction.Prefix.WorkingResetContact.closed_lit (by decide)

theorem sealSpell_closed (p : Tile.Construction.Prefix.SealLN.Port) :
    Closed (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p) := by
  cases p with
  | edge ph i => exact closed_end2 _
  | forkIn | continuePort | stopPort | originalReset | directReturn =>
    exact Tile.Construction.Prefix.WorkingResetContact.closed_lit (by decide)
  | launch => exact (Tile.Construction.Prefix.EvenSourceLabels.probeSpell_shaped _).2

theorem sealE_closed (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.stock)
    (e : Direction 3) (l : String) (h : u e = some l) : Closed l := by
  obtain ⟨r, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hu
  change (Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces r e).map
      Tile.Construction.Prefix.Lo3PrefixEven.sealSpell =
    some l at h
  obtain ⟨p, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact sealSpell_closed p

/-! ## 2. The framed stitch roles are installed -/

/-- The framed stitch role. -/
def frameRole (turn : Fin 4) (r : Role) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile turn (Tile.Construction.Prefix.Stitch.faces r)

theorem q_of_spellE (w : W) (h1 : w ≠ .resetEntry) (h2 : w ≠ .launch) :
    ∃ tail, spellE w = "c43-r1-Q" ++ tail := by
  have hpre : ∀ t : Tag, t ≠ .resetEntry → t ≠ .launch →
      "c43-r1-Q".toList <+: (preE t).toList := by decide +kernel
  have ht1 : tag w ≠ .resetEntry := by cases w <;> simp_all [tag]
  have ht2 : tag w ≠ .launch := by cases w <;> simp_all [tag]
  obtain ⟨t, ht⟩ := hpre (tag w) ht1 ht2
  refine ⟨String.ofList (t ++ (restE w).toList), ?_⟩
  apply String.toList_injective
  rw [spellE_eq, String.toList_append, ← ht]
  simp only [String.toList_append, String.toList_ofList, List.append_assoc]

/-- Every stitch role presents a private `c43-r1-Q…` label on some face. -/
theorem q_face (r : Role) : ∃ d tail, Tile.Construction.Prefix.Stitch.faces r d =
    some ("c43-r1-Q" ++ tail) := by
  cases hc : toChain r with
  | none =>
    cases r with
    | capReentry => exact ⟨Tile.Construction.Prefix.Return.xp,
        "6SER-direct-return-even[to-q0]", by decide +kernel⟩
    | _ => cases hc
  | some c =>
    by_cases hw : inW c = .resetEntry
    · -- only the first tail cell has the public reset entry as input
      cases r with
      | workingReset p i =>
        cases hc
        simp only [inW, Tile.Construction.Prefix.ProbeTailRouteChainTyped.rInW] at hw
        split_ifs at hw with h0
        · have hp : p = .tail := by cases p <;> first | rfl | cases hw
          subst hp
          have hi : i = ⟨0, by decide⟩ := Fin.ext h0
          subst hi
          exact
              ⟨Tile.Construction.Prefix.Return.zp, "6SER-working-reset-even[c43-r1-edge[tail,e,0]]",
            by decide +kernel⟩
      | resetFork b => cases hc; cases b <;> cases hw
      | periodicReturn r =>
        cases hc
        cases r <;> simp only [inW, Tile.Construction.Prefix.ProbeTailRouteChainTyped.retInW]
                        at hw <;>
          (try split_ifs at hw) <;> cases hw
      | capReentry => cases hc
    · have hl : inW c ≠ .launch := by
        cases r with
        | workingReset p i =>
          cases hc
          simp only [inW, Tile.Construction.Prefix.ProbeTailRouteChainTyped.rInW]
          split_ifs
          · cases p <;> (intro h; cases h)
          · intro h; cases h
        | resetFork b => cases hc; cases b <;> (intro h; cases h)
        | periodicReturn r =>
          cases hc
          cases r <;> simp only [inW, Tile.Construction.Prefix.ProbeTailRouteChainTyped.retInW] <;>
            (try split_ifs) <;> (intro h; cases h)
        | capReentry => cases hc
      obtain ⟨tail, ht⟩ := q_of_spellE _ hw hl
      refine ⟨inF c, tail, ?_⟩
      rw [faces_eq r c hc]
      change (TW c (inF c)).map spellE = _
      rw [show TW c (inF c) =
          some (inW c) from Tile.Construction.Prefix.ProbeTailRouteChainTyped.ioT_in _ _ _]
      exact congrArg some ht

/-- The seam repair fixes every framed stitch role. -/
theorem frame_fixed (turn : Fin 4) (r : Role) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll (frameRole turn r) =
        frameRole turn r := by
  obtain ⟨d, tail, hd⟩ := q_face r
  apply Tile.Construction.Probe.SeamRepairPrivateExclusion.seamRepairAll_fixed_of_q _ turn
      (turnJ turn d) tail
  rw [frameRole, tile_face, hd]
  rfl

private theorem mem_of_family (I : Tile.Construction.Family.Inventory String) (f : I.Fam)
    (x : PhysicalTile 3 String) (h : x ∈ (I.family f).stock) : x ∈ I.stock :=
  Tile.Construction.Family.Inventory.mem_stock.mpr ⟨f, h⟩

theorem faces_mem (r : Role) : Tile.Construction.Prefix.Stitch.faces r ∈
    Tile.Construction.Prefix.Stitch.family.stock := by
  change _ ∈ Tile.Construction.Prefix.Stitch.recipe.family.stock
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
      Tile.Construction.Prefix.Index.Recipe.mem_stock_iff]
  exact ⟨r, rfl⟩

/-- **Every framed stitch role is an installed U5 tile.** -/
theorem frame_mem_U5 (turn : Fin 4) (r : Role) :
    frameRole turn r ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock := by
  have h : frameRole turn r ∈ ((Tile.Construction.Labels.Inventory.r5Inventory.family
      (.q6eStitch turn)).map
      Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll).stock := by
    rw [Tile.Construction.Family.Family.stock_map]
    refine Finset.mem_image.mpr ⟨frameRole turn r, ?_, frame_fixed turn r⟩
    rw [Tile.Construction.Prefix.EvenPlatform.q6eStitch_stock]
    exact Finset.mem_image_of_mem _ (faces_mem r)
  unfold Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  exact mem_of_family (Tile.Construction.FrameZero.ApexSeamRepair.mapInventory
      Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
    Tile.Construction.Labels.Inventory.r5Inventory)
        (Tile.Construction.Labels.Inventory.Fam.q6eStitch turn) _ h

/-- **Every framed stitch role is a U* tile.** -/
theorem frame_mem_star (turn : Fin 4) (r : Role) :
    frameRole turn r ∈ starInventory.stock :=
  old_mem_star _ (frame_mem_U5 turn r) (Tile.Construction.Prefix.WorkingResetContact.frozen_not_E _
    (fun d l h => Tile.Construction.Passes.Delay.DepositCatalogSources.stitch_role_head r d l h)
        turn)

/-! ## 3. The retained even seal -/

open Tile.Construction.Prefix.SealLN (Phase serialTile firstPort finalPort)

/-- No retained even-seal role carries the direct-return exit. -/
theorem seal_no_direct (r : Tile.Construction.Prefix.Lo3PrefixEven.SealRole) (d : Direction 3) :
    Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces r d ≠ some .directReturn := by
  cases r with
  | cap i => exact Tile.Construction.Reset.SealDirectReturn.serial_ne_directReturn _ _ d
  | west i => exact Tile.Construction.Reset.SealDirectReturn.serial_ne_directReturn _ _ d
  | head i => exact Tile.Construction.Reset.SealDirectReturn.serial_ne_directReturn _ _ d
  | fork =>
    intro h
    change Tile.Construction.Prefix.SealLN.forkTile d = _ at h
    unfold Tile.Construction.Prefix.SealLN.forkTile at h
    split_ifs at h <;> cases h

/-- A serial seal tile carries an edge port only of its own phase, as output or input. -/
theorem serial_edge {p : Phase} {k : Fin (Tile.Construction.Prefix.SealLN.points p).length}
    {d : Direction 3}
    {p' : Phase} {n : Nat} (h : serialTile p k d = some (.edge p' n)) :
    p' = p ∧ (n = k.val ∨ n + 1 = k.val) := by
  unfold serialTile at h
  split_ifs at h with h1 h2 h3 h4 h5 h6
  all_goals first
    | (cases h; exact ⟨rfl, Or.inl rfl⟩)
    | (cases h; exact ⟨rfl, Or.inr (by omega)⟩)
    | (cases p <;> cases h <;> done)
    | (simp only [Option.some.injEq] at h
       split_ifs at h with h0
       · cases p <;> cases h <;> done
       · cases h; exact ⟨rfl, Or.inr (by omega)⟩)

def capRetained15 : Bool := decide (0 < (Tile.Construction.Prefix.SealLN.points .cap).length - 15)

theorem capRetained15_true : capRetained15 = true := by decide

/-- The first retained cap role of the even seal (source cap cell 15). -/
def evenCap0 : Tile.Construction.Prefix.Lo3PrefixEven.SealRole := .cap
    ⟨0, of_decide_eq_true capRetained15_true⟩

/-- Its physical tile. -/
abbrev evenCapTile : PhysicalTile 3 String := Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.gen
    evenCap0

theorem sealSpell_cap14 (p : Tile.Construction.Prefix.SealLN.Port)
    (h : Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p = cap14) : p = .edge .cap 14 := by
  have hc : cap14 = "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," ++ ("cap" ++ ("," ++ ("14" ++ "]]")))
    := rfl
  cases p with
  | edge ph i =>
    change "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," ++
        Tile.Construction.Prefix.SealLN.phaseName ph ++ "," ++
      toString i ++ "]]" = cap14 at h
    rw [hc] at h
    simp only [String.append_assoc, String.append_right_inj] at h
    cases ph with
    | cap =>
      change "cap" ++ ("," ++ (toString i ++ "]]")) = "cap" ++ ("," ++ ("14" ++ "]]")) at h
      simp only [String.append_right_inj, String.append_left_inj] at h
      have h14 : toString (14 : Nat) = "14" := rfl
      rw [← h14] at h
      rw [Tile.Construction.Family.DecimalNames.decimal_repr_injective _ _ h]
    | west =>
      exfalso
      have hc0 := congrArg (fun s : String => s.toList[0]?) h
      change ("west" ++ _).toList[0]? = ("cap" ++ _).toList[0]? at hc0
      rw [Tile.Construction.Odd.StationPrivateExclusion.prefix_char _ _ 0 (by decide),
        Tile.Construction.Odd.StationPrivateExclusion.prefix_char _ _ 0 (by decide)] at hc0
      exact absurd hc0 (by decide)
    | head =>
      exfalso
      have hc0 := congrArg (fun s : String => s.toList[0]?) h
      change ("head" ++ _).toList[0]? = ("cap" ++ _).toList[0]? at hc0
      rw [Tile.Construction.Odd.StationPrivateExclusion.prefix_char _ _ 0 (by decide),
        Tile.Construction.Odd.StationPrivateExclusion.prefix_char _ _ 0 (by decide)] at hc0
      exact absurd hc0 (by decide)
  | launch =>
    exfalso
    have hc7 := congrArg (fun s : String => s.toList[7]?) h
    revert hc7
    decide +kernel
  | _ => exfalso; revert h; decide +kernel

/-- **The cap re-entry edge on `zp` is received only by the first retained cap role.** -/
theorem cap14_recv (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.fibre
        Tile.Construction.Prefix.Return.zp (some cap14)) :
    u = evenCapTile := by
  obtain ⟨hs, hd⟩ := Tile.Construction.Family.Family.mem_fibre.mp hu
  obtain ⟨r, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hs
  change (Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces r _).map
      Tile.Construction.Prefix.Lo3PrefixEven.sealSpell =
    some cap14 at hd
  obtain ⟨p, hp, hsp⟩ := Option.map_eq_some_iff.mp hd
  have := sealSpell_cap14 p hsp
  subst this
  cases r with
  | cap i =>
    obtain ⟨_, hn⟩ := serial_edge hp
    have hi : i.val = 0 := by simp at hn; omega
    have : i = ⟨0, of_decide_eq_true capRetained15_true⟩ := Fin.ext hi
    subst this
    rfl
  | west i => exact absurd (serial_edge hp).1 (by decide)
  | head i => exact absurd (serial_edge hp).1 (by decide)
  | fork =>
    exfalso
    change Tile.Construction.Prefix.SealLN.forkTile _ = _ at hp
    unfold Tile.Construction.Prefix.SealLN.forkTile at hp
    split_ifs at hp <;> cases hp

end Tile.Construction.Prefix.EvenStitchRoles

#print axioms Tile.Construction.Prefix.EvenStitchRoles.stitch_closed
#print axioms Tile.Construction.Prefix.EvenStitchRoles.frame_mem_star
#print axioms Tile.Construction.Prefix.EvenStitchRoles.cap14_recv
