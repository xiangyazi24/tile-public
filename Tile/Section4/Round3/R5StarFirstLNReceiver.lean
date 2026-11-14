/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.U4.R5PartialCatalog
import Tile.Section4.Round3.R5FamilyAlphabetPresenter
import Tile.Section4.U4.R5LabelOwnershipR1Z10B
import Tile.Section4.U4.Q6ESourceLabels
import Tile.Section4.Round3.OwnedFamGroupA
import Tile.Section4.Round3.OwnedFamGroupB
import Tile.Section4.Round3.OwnedFamRet
import Tile.Section4.Round3.OwnedFamCbp
import Tile.Section4.Round3.P5TOwnForeign
import Tile.Section4.Round3.R5StarFReceivingCompat
import Tile.Section4.Round3.R5StarTdmComponentOrient
import Tile.Section4.Round3.R5StarLftCopyGrammar
import Tile.Section4.U4.DelayDepositRepairInternal
import Tile.Section4.U4.DelayDepositCatalogForeign
import Tile.Section4.U4.P5SeamCatalogR5

set_option autoImplicit false

open Tile.Checker.FiniteSingletonTrace Tile.Section4.U4 in
attribute [local irreducible] Inventory.stock Family.stock
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N

attribute [local irreducible] Tile.Section4.Round3.R5Lift1J.stockG

/- No new caller classification premise; default resource limits unchanged.
   Source pin: ba7fa9091ed7f2c849353e6e69dfb7651a9b6e9b. -/



namespace Tile.Section4.Round3.R5StarFirstLnFOwner

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (xm)
open Tile.Section4.U4
open R5StarTrvStationOrient (EndsBr)
open R5StarTrvLabelDir (NotBr Char7 char7_eq notBr_append)
open R5StarTrvComponentOrient (FrameSafe frame_eq fs_append)
open R5StarFOrientCore (OrientedBy Safe)
open FamilyF0TaggedCore (FGlue render)

abbrev Parity := DelayStructuralControl.Parity

def ln0 (p : Parity) : String :=
  LiftLft1R5Spelling.northPortSpell (.ln p LiftLft1R5Control.initial 0)

theorem ln0_br (p : Parity) : EndsBr (ln0 p) :=
  R5StarLft1LabelDir.north_endsBr _

theorem ln0_c7 (p : Parity) : Char7 'n' (ln0 p) :=
  R5StarLft1LabelDir.north_c7 _

theorem ln0_hasL (p : Parity) : 'L' ∈ (ln0 p).toList :=
  R5StarFReceivingCompat.lft_north_hasL _

/- The checked TRAVEL grammar retains output/launch labels. -/
theorem no_trv_ln0 (p : Parity) (d : Direction 3) :
    ¬ R5StarTrvLabelDir.RecvDir (ln0 p) d := by
  rintro (⟨g, hg, he, -⟩ | ⟨q, key, port, he, -⟩ | ⟨q, key, he, -⟩)
  · have hL := ln0_hasL p
    rw [← he] at hL
    exact R5StarFReceivingCompat.trv_station_noL g hg hL
  · have hL := ln0_hasL p
    rw [← he] at hL
    by_cases hp : port = .launch
    · subst port
      have hb : EndsBr (TravelTrvR5Route.nextLaunch q key) := by
        change EndsBr (R5TravelJ.portSpell q key .launch)
        rw [he]
        exact ln0_br p
      exact R5StarFReceivingCompat.trv_launch_Br_noL q key hb hL
    · exact R5StarFReceivingCompat.trv_port_noL q key port hp hL
  · have hL := ln0_hasL p
    rw [← he] at hL
    exact R5StarFReceivingCompat.trv_routeReset_noL q key hL

/- This includes all twelve passes and the original final Q6SER launch. -/
theorem no_tdn_ln0 (p : Parity) (d : Direction 3) :
    ¬ R5StarTdnComponentOrient.RecvTdn (ln0 p) d := by
  intro h
  exact (R5StarFReceivingCompat.recvTdn_avoids h).1 (ln0_hasL p)

/- Original TDM spellings retain their mode suffix and outer shear spelling. -/
theorem mode_notBr (mu : TdmStructuralCore.Mode) (s : String) :
    NotBr (TdmStructuralCore.modeSpell mu s) := by
  unfold TdmStructuralCore.modeSpell
  apply notBr_append
  · cases mu <;> unfold NotBr <;> decide
  · cases mu <;> decide

theorem modeStr_notBr (mu : TdmStructuralCore.Mode) (s : String) :
    NotBr (s ++ R5StarTdmSpellInj.modeStr mu) := by
  apply notBr_append
  · cases mu <;> unfold NotBr <;> decide
  · cases mu <;> decide

theorem tdm_shear_c7 (s : String) (k : Nat) :
    Char7 's' (FamilyF0TdmStructural.shearSpelling s k) := by
  dsimp only [Char7, FamilyF0TdmStructural.shearSpelling]
  simp

theorem tdm_station_class (j : TdmStructuralCore.Pass)
    (mu : TdmStructuralCore.Mode) (p b : Bool) (l : R5Lift1J.LL) :
    NotBr (R5StarTdmStationRef.spellM j mu p b l) ∨
      Char7 's' (R5StarTdmStationRef.spellM j mu p b l) := by
  cases l with
  | shear l k => exact Or.inr (tdm_shear_c7 _ k)
  | missing => left; change NotBr "<missing-crossing>"; unfold NotBr; decide
  | guide g => cases g <;> exact Or.inl (mode_notBr mu _)
  | _ => exact Or.inl (mode_notBr mu _)

theorem tdm_route_class (j : TdmStructuralCore.Pass)
    (mu : TdmStructuralCore.Mode) (p : Bool) (l : R5Lift1RouteJ.LR) :
    NotBr (R5StarTdmRouteRef.spellTM j mu p l) ∨
      Char7 's' (R5StarTdmRouteRef.spellTM j mu p l) := by
  cases l with
  | shear l k => exact Or.inr (tdm_shear_c7 _ k)
  | missing => left; change NotBr "<missing-crossing>"; unfold NotBr; decide
  | launch =>
    left
    by_cases hj : j.val < 2
    · change NotBr (TdmStructuralRouteFamily.nextLaunch j mu p)
      dsimp only [TdmStructuralRouteFamily.nextLaunch]
      rw [dif_pos hj]
      exact mode_notBr mu _
    · rw [R5StarTdmComponentOrient.final_launch j mu p hj]
      exact modeStr_notBr mu _
  | _ => exact Or.inl (mode_notBr mu _)

theorem class_ne_ln0 {s : String} (p : Parity)
    (h : NotBr s ∨ Char7 's' s) : s ≠ ln0 p := by
  intro he
  subst s
  rcases h with h | h
  · exact h (ln0_br p)
  · exact (by decide : ('s' : Char) ≠ 'n') (char7_eq h (ln0_c7 p))

theorem no_tdm_ln0 (p : Parity) (d : Direction 3) :
    ¬ R5StarTdmComponentOrient.RecvTdm (ln0 p) d := by
  rintro (⟨j, mu, g, hg, he, -⟩ | ⟨j, mu, q, en, hen, he, -⟩)
  · cases g with
    | rdr j0 q l =>
      exact class_ne_ln0 p (tdm_station_class j mu q false l) he
    | prv j0 q b l =>
      exact class_ne_ln0 p (tdm_station_class j mu q b l) he
  · exact class_ne_ln0 p (tdm_route_class j mu q _) he

/- Classify the face of this supplied actual tile, for a source exclusion. -/
theorem framed_no_face {R : String → Direction 3 → Prop}
    (safe : Safe R) {t : PhysicalTile 3 String} {i : Direction 3}
    (oriented : OrientedBy R t i) (p : Parity)
    (absent : ∀ d, ¬ R (ln0 p) d)
    (frame j : Fin 4) (e : Direction 3) :
    FrozenFrames.tile frame t e ≠ some (FrozenFrames.label j (ln0 p)) := by
  intro h
  rw [FrozenFrames.tile_apply] at h
  obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp h
  have receiver : ∃ d, R a d := by
    by_cases hi : (FrameAction.dirPerm (QT.rhoPow frame.val)).symm e = i
    · rw [hi] at ha
      exact ⟨i, oriented.1 a ha⟩
    · exact ⟨_, oriented.2 _ a ha hi⟩
  obtain ⟨d, hd⟩ := receiver
  have base : a = ln0 p :=
    (frame_eq (safe a d hd) (Or.inl (ln0_br p)) he).2
  exact absent d (base ▸ hd)

theorem trv_no_face (frame j : Fin 4) (p : Parity)
    (t : PhysicalTile 3 String) (ht : t ∈ TravelTrvR5Family.trvFamily.stock)
    (e : Direction 3) :
    FrozenFrames.tile frame t e ≠ some (FrozenFrames.label j (ln0 p)) := by
  obtain ⟨i, hi, _⟩ := R5StarTrvComponentOrient.trv_oriented t ht
  exact framed_no_face R5StarFOrientCore.trv_safe
    (R5StarFOrientCore.of_trv hi) p (no_trv_ln0 p) frame j e

theorem tdn_no_face (frame j : Fin 4) (p : Parity)
    (t : PhysicalTile 3 String) (ht : t ∈ FamilyF0TdnStructural.componentFamily.stock)
    (e : Direction 3) :
    FrozenFrames.tile frame t e ≠ some (FrozenFrames.label j (ln0 p)) := by
  obtain ⟨i, hi, _⟩ := R5StarTdnComponentOrient.tdn_oriented t ht
  exact framed_no_face R5StarTdnComponentOrient.recvTdn_safe
    hi p (no_tdn_ln0 p) frame j e

theorem tdm_no_face (frame j : Fin 4) (p : Parity)
    (t : PhysicalTile 3 String) (ht : t ∈ TdmStructuralPassFamily.componentFamily.stock)
    (e : Direction 3) :
    FrozenFrames.tile frame t e ≠ some (FrozenFrames.label j (ln0 p)) := by
  obtain ⟨i, hi, _⟩ := R5StarTdmComponentOrient.tdm_oriented t ht
  exact framed_no_face R5StarTdmComponentOrient.recvTdm_safe
    hi p (no_tdm_ln0 p) frame j e

/- Factor the actual DELAY taggedSpell, including the embedded gate tag. -/
theorem delay_suffix (mu : DelayStructuralControl.Mode) (s : String) :
    FrameSafe (s ++ "~" ++ DelayStructuralWestSpelling.modeSpell mu) ∧
      NotBr (s ++ "~" ++ DelayStructuralWestSpelling.modeSpell mu) := by
  rw [String.append_assoc]
  constructor
  · apply fs_append
    · cases mu <;> decide
    · cases mu <;> decide
  · apply notBr_append
    · cases mu <;> unfold NotBr <;> decide
    · cases mu <;> decide

theorem delay_close_suffix (mu : DelayStructuralControl.Mode) (s : String) :
    FrameSafe (s ++ "]~" ++ DelayStructuralWestSpelling.modeSpell mu) ∧
      NotBr (s ++ "]~" ++ DelayStructuralWestSpelling.modeSpell mu) := by
  have h := delay_suffix mu (s ++ "]")
  cases mu <;>
    simpa [DelayStructuralWestSpelling.modeSpell, String.append_assoc] using h

theorem delay_base_class (a : DelayStructuralCore.Label) :
    (FrameSafe (FamilyF0DelayTagged.taggedSpell a).1 ∧
      NotBr (FamilyF0DelayTagged.taggedSpell a).1) ∨
    ∃ mu q, (FamilyF0DelayTagged.taggedSpell a).1 =
      FamilyF0DelayTagged.gateBase mu q := by
  cases a with
  | north mu port => exact Or.inl (delay_suffix mu _)
  | guide mu q s port =>
    cases port <;> exact Or.inl (delay_close_suffix mu _)
  | excursion mu q key port =>
    left
    change FrameSafe "UNUSED-EXCURSION-LABEL" ∧ NotBr "UNUSED-EXCURSION-LABEL"
    constructor
    · right; decide
    · unfold NotBr; decide
  | resetStart mu q key => exact Or.inl (delay_close_suffix mu _)
  | west w => exact Or.inl (delay_suffix w.mode _)
  | route mu q key port => exact Or.inl (delay_suffix mu _)
  | gate mu q => exact Or.inr ⟨mu, q, rfl⟩

theorem delay_gate_fs (mu : DelayStructuralControl.Mode) (q : Parity) :
    FrameSafe (FamilyF0DelayTagged.gateBase mu q) := by
  left
  cases mu <;> cases q <;> rfl

theorem delay_gate_noL (mu : DelayStructuralControl.Mode) (q : Parity) :
    'L' ∉ (FamilyF0DelayTagged.gateBase mu q).toList := by
  cases mu <;> cases q <;> decide

theorem delay_base_fs (a : DelayStructuralCore.Label) :
    FrameSafe (FamilyF0DelayTagged.taggedSpell a).1 := by
  rcases delay_base_class a with ⟨h, _⟩ | ⟨mu, q, he⟩
  · exact h
  · rw [he]
    exact delay_gate_fs mu q

theorem delay_base_ne_ln0 (a : DelayStructuralCore.Label) (p : Parity) :
    (FamilyF0DelayTagged.taggedSpell a).1 ≠ ln0 p := by
  intro he
  rcases delay_base_class a with ⟨_, hb⟩ | ⟨mu, q, hg⟩
  · exact hb (he.symm ▸ ln0_br p)
  · have hL := ln0_hasL p
    rw [← he, hg] at hL
    exact delay_gate_noL mu q hL

theorem render_label (g : FGlue) :
    render g = FrozenFrames.label g.2 g.1 := by
  rcases g with ⟨s, j⟩
  fin_cases j <;> simp [render, FrozenFrames.label, FrozenFrames.suffix, String.append_assoc]

theorem delay_tagged_ne_ln0 (frame j : Fin 4)
    (a : DelayStructuralCore.Label) (p : Parity) :
    render ((FrameAction.standard String).rotLabel frame
      (FamilyF0DelayTagged.taggedSpell a)) ≠ FrozenFrames.label j (ln0 p) := by
  intro h
  rw [render_label] at h
  have base : (FamilyF0DelayTagged.taggedSpell a).1 = ln0 p :=
    (frame_eq (delay_base_fs a) (Or.inl (ln0_br p)) h).2
  exact delay_base_ne_ln0 a p base

private theorem encoded_face {alpha : Type}
    (u : PhysicalTile 3 alpha) (encode : alpha → FGlue)
    (frame : Fin 4) (e : Direction 3) (label : String)
    (face : GlueLift.liftTile render
      ((FrameAction.standard String).rotateTile frame
        (GlueLift.liftTile encode u)) e = some label) :
    ∃ a, u (((FrameAction.standard String).rotDir frame).symm e) = some a ∧
      render ((FrameAction.standard String).rotLabel frame (encode a)) = label := by
  change (((u (((FrameAction.standard String).rotDir frame).symm e)).map
    encode).map ((FrameAction.standard String).rotLabel frame)).map render =
      some label at face
  obtain ⟨v, hv, hlabel⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨v0, hv0, rfl⟩ := Option.map_eq_some_iff.mp hv
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hv0
  exact ⟨a, ha, hlabel⟩

/- Actual F0/Four generator fold. The conclusion keeps the same t. -/
theorem f_ln0_owner (frame j : Fin 4) (p : Parity)
    (t : PhysicalTile 3 String)
    (ht : t ∈ (R5Inventory.r5Inventory.family (.f frame)).stock)
    (e : Direction 3)
    (hf : t e = some (FrozenFrames.label j (ln0 p))) :
    ∃ j' v, v ∈ LiftCopyR5Family.lftFamily.stock ∧
      t = FrozenFrames.tile j' v := by
  change t ∈ (FamilyF0Structural.baseFamily frame).stock at ht
  obtain ⟨u, hu, rfl⟩ :=
    (FamilyF0Structural.mem_stock_baseFamily_iff frame t).mp ht
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp hu
  rcases i with (((i | i) | i) | i) | i
  · exfalso
    change (GlueLift.liftTile render
      ((FrameAction.standard String).rotateTile frame
        (GlueLift.liftTile (FrameAction.tag0 String)
          (TravelTrvR5Family.trvFamily.gen i)))) e = _ at hf
    rw [DelayDepositTravelBoundary.plain_frame_tile] at hf
    exact trv_no_face frame j p _
      (Family.gen_mem_stock TravelTrvR5Family.trvFamily i) e hf
  · exfalso
    obtain ⟨a, ha, hlabel⟩ := encoded_face
      (DelayStructuralInventory.delayFamily.gen i) FamilyF0DelayTagged.taggedSpell
      frame e _ hf
    exact delay_tagged_ne_ln0 frame j a p hlabel
  · refine ⟨frame, LiftCopyR5Family.lftFamily.gen i,
      Family.gen_mem_stock LiftCopyR5Family.lftFamily i, ?_⟩
    change GlueLift.liftTile render
      ((FrameAction.standard String).rotateTile frame
        (GlueLift.liftTile (FrameAction.tag0 String)
          (LiftCopyR5Family.lftFamily.gen i))) =
      FrozenFrames.tile frame (LiftCopyR5Family.lftFamily.gen i)
    exact DelayDepositTravelBoundary.plain_frame_tile frame _
  · exfalso
    change (GlueLift.liftTile render
      ((FrameAction.standard String).rotateTile frame
        (GlueLift.liftTile (FrameAction.tag0 String)
          (TdmStructuralPassFamily.componentFamily.gen i)))) e = _ at hf
    rw [DelayDepositTravelBoundary.plain_frame_tile] at hf
    exact tdm_no_face frame j p _
      (Family.gen_mem_stock TdmStructuralPassFamily.componentFamily i) e hf
  · exfalso
    change (GlueLift.liftTile render
      ((FrameAction.standard String).rotateTile frame
        (GlueLift.liftTile (FrameAction.tag0 String)
          (FamilyF0TdnStructural.componentFamily.gen i)))) e = _ at hf
    rw [DelayDepositTravelBoundary.plain_frame_tile] at hf
    exact tdn_no_face frame j p _
      (Family.gen_mem_stock FamilyF0TdnStructural.componentFamily i) e hf

end Tile.Section4.Round3.R5StarFirstLnFOwner



namespace Tile.Section4.Round3.R5StarInitialLnZ10B

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (xm xp ym yp zm zp)
open Tile.Section4.U4 Tile.Section4.U4.R5Inventory
open OwnedCore

abbrev LN0Heads : List String :=
  ["c43-r1-north[north17[base,ln[e,e:kLFT1.H,0]]]",
   "c43-r1-north[north17[base,ln[o,o:kLFT1.H,0]]]"]

def LNStem (l : String) : Prop :=
  ∃ p rest, Sep p LN0Heads ∧ l = p ++ rest

theorem LNStem.lit {l : String} (h : Sep l LN0Heads) : LNStem l :=
  ⟨l, "", h, by simp⟩

theorem LNStem.append {l : String} (h : LNStem l) (x : String) :
    LNStem (l ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc⟩

theorem LNStem.outside {l : String} (h : LNStem l) :
    ¬ HeadIn LN0Heads l := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact not_headIn_of_sep hp

macro "ln0_z10b_stem_tac" : tactic =>
  `(tactic| repeat
    (first | exact LNStem.lit (by decide) | apply LNStem.append))

abbrev FaceLN (F : Family String) : Prop :=
  F.FaceLabelsIn (fun _ l => LNStem l)

theorem faceLN_union {F G : Family String} (hF : FaceLN F) (hG : FaceLN G) :
    FaceLN (F.union G) := by
  intro i e l h
  cases i with
  | inl i => exact hF i e l h
  | inr i => exact hG i e l h

theorem faceLN_of_stock {F : Family String}
    (h : ∀ t ∈ F.stock, ∀ (e : Direction 3) (l : String),
      t e = some l → LNStem l) : FaceLN F := by
  intro i e l hl
  exact h _ (Family.gen_mem_stock F i) e l hl

theorem free_of_fli {Ns : String → Prop} {F : Family String}
    (h : F.FaceLabelsIn (fun _ l => ¬ Ns l)) : Free Ns F := by
  intro t ht e l hl
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  exact h i e l hl

namespace Z10B

theorem leg_t (l : LegStructuralSource.Label) :
    LNStem (LegStructuralSource.spell l) := by
  cases l <;> (try (rename_i b; cases b)) <;>
    simp only [LegStructuralSource.spell] <;> ln0_z10b_stem_tac

theorem root_t : LNStem Z10BStructuralSeed.privateRootGlue := by
  (dsimp only [Z10BStructuralSeed.privateRootGlue]; try simp only [])
  ln0_z10b_stem_tac

theorem seed_t : FaceLN Z10BStructuralSeed.family := by
  apply faceLN_of_stock
  intro τ ht e l hl
  have hleg (r : LegStructuralSource.Role)
      (h : LegStructuralSource.tile r e = some l) : LNStem l := by
    obtain ⟨m, rfl⟩ := LegStructuralSource.tile_face r e _ h
    exact leg_t m
  rw [Z10BStructuralSeed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r, _, _, rfl⟩ :=
      (Z10BStructuralSeed.mem_support_stock τ).mp hs
    exact hleg r hl
  · rw [Z10BStructuralSeed.controllerFamily, Family.stock_ofList] at hc
    simp only [List.mem_toFinset, List.mem_map] at hc
    obtain ⟨r, _, rfl⟩ := hc
    exact hleg r hl
  · rw [Z10BStructuralSeed.mem_predecessor_stock] at hp
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Z10BStructuralSeed.predecessorTile, FamiliesSmall.mk,
        xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact leg_t .predecessor)
  · rw [Z10BStructuralSeed.mem_root_stock] at hr
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Z10BStructuralSeed.rootTile, FamiliesSmall.mk,
        xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact root_t)

section Drop

open Q6StructuralDropSource

theorem prefix_t (g : String) :
    LNStem (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs
  · ln0_z10b_stem_tac
  · ln0_z10b_stem_tac

theorem bridge_t (g : String) (k : Nat) :
    LNStem (bridgeLabel g k) := by
  simp only [bridgeLabel]
  ln0_z10b_stem_tac

theorem oldLaunch_t : LNStem (DRPString.oldLaunch false) := by
  simp only [DRPString.oldLaunch, Bool.false_eq_true, ↓reduceIte]
  exact LNStem.lit (by decide)

/-- The actual Q6SER LO3 launch separates from both initial LFT1 LN0 heads. -/
theorem portLabel_t : LNStem DRPString.portLabel := by
  simp only [DRPString.portLabel]
  exact LNStem.lit (by decide)

theorem private_prefix_t (g : String) :
    LNStem ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  ln0_z10b_stem_tac

theorem old_t : FaceLN Z10BStructuralDrop.oldFamily := by
  apply faceLN_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Z10BStructuralDrop.oldFamily.fibre e (some l) :=
    Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Z10BStructuralReaderDrop.old_fibre_empty_of_disjoint l e
    (fun g hg => hn (hg ▸ prefix_t g))
    (fun g k hg => hn (hg ▸ bridge_t g k))
    (fun hg => hn (hg ▸ oldLaunch_t))] at hm
  exact Finset.notMem_empty _ hm

theorem private_t : FaceLN Z10BStructuralDrop.privateFamily := by
  apply faceLN_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Z10BStructuralDrop.privateFamily.fibre e (some l) :=
    Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Z10BStructuralReaderDrop.private_fibre_empty_of_disjoint l e
    (fun hg => hn (hg ▸ portLabel_t))
    (fun g hg => hn (hg ▸ private_prefix_t g))] at hm
  exact Finset.notMem_empty _ hm

theorem drop_t : FaceLN Z10BStructuralDrop.family :=
  faceLN_union old_t private_t

end Drop

open R5FamilyAlphabetPresenter.Z10BT
  (probe_sourceName_pre)

/-- The LN case separates at Q6SER.; other ports separate at their tag. -/
theorem q6_north_t (g : Q6StructuralReader.NorthPort) :
    LNStem (Q6StructuralSpelling.northPortSpell g) := by
  cases g with
  | ln p s n =>
    obtain ⟨r, hr⟩ := Q6ESourceLabels.q6ser_name_stem s
    cases p <;>
      (dsimp only [Q6StructuralSpelling.northPortSpell,
        Q6StructuralSpelling.northBase, Q6StructuralSpelling.stateSpell,
        Q6StructuralSpelling.paritySpell];
       try simp only [hr, Bool.false_eq_true, ↓reduceIte,
         ← String.append_assoc]) <;> ln0_z10b_stem_tac
  | _ =>
    (dsimp only [Q6StructuralSpelling.northPortSpell,
      Q6StructuralSpelling.northBase];
     try simp only [← String.append_assoc])
    ln0_z10b_stem_tac

theorem probe_north_t (g : Q6StructuralProbeReader.NorthPort) :
    LNStem (Q6StructuralProbeReader.northPortSpell g) := by
  cases g with
  | ln p s n =>
    obtain ⟨r, hr⟩ := probe_sourceName_pre s
    cases p <;>
      (dsimp only [Q6StructuralProbeReader.northPortSpell,
        Q6StructuralProbeReader.northBase,
        Q6StructuralProbeReader.stateSpell,
        Q6StructuralProbeReader.paritySpell];
       try simp only [hr, Bool.false_eq_true, ↓reduceIte,
         ← String.append_assoc]) <;> ln0_z10b_stem_tac
  | _ =>
    (dsimp only [Q6StructuralProbeReader.northPortSpell,
      Q6StructuralProbeReader.northBase];
     try simp only [← String.append_assoc])
    ln0_z10b_stem_tac

theorem q6_label_t (l : Q6StructuralReader.Label) :
    LNStem (Q6StructuralSpelling.labelSpell l) := by
  cases l with
  | north port => exact q6_north_t port
  | downDown l =>
    (dsimp only [Q6StructuralSpelling.labelSpell]; try simp only [])
    ln0_z10b_stem_tac
  | guide a b port =>
    cases port <;>
      (dsimp only [Q6StructuralSpelling.labelSpell,
        Q6StructuralSpelling.guidePortSpell]; try simp only []) <;> ln0_z10b_stem_tac
  | _ =>
    (dsimp only [Q6StructuralSpelling.labelSpell]; try simp only [])
    ln0_z10b_stem_tac

theorem probe_label_t (l : Q6StructuralProbeReader.Label) :
    LNStem (Q6StructuralProbeReader.labelSpell l) := by
  cases l with
  | north port => exact probe_north_t port
  | guide a b port =>
    cases port <;>
      (dsimp only [Q6StructuralProbeReader.labelSpell,
        Q6StructuralProbeReader.guidePortSpell]; try simp only []) <;> ln0_z10b_stem_tac
  | _ =>
    (dsimp only [Q6StructuralProbeReader.labelSpell]; try simp only [])
    ln0_z10b_stem_tac

theorem reset_namespace_t (l : String) :
    LNStem (Q6StructuralWorkingReset.namespaceReset l) := by
  (dsimp only [Q6StructuralWorkingReset.namespaceReset]; try simp only [])
  ln0_z10b_stem_tac

theorem reset_first_t (a : Q6StructuralStitch.ResetPhase) :
    LNStem (Q6StructuralWorkingReset.firstLabel a) := by
  cases a <;>
    (dsimp only [Q6StructuralWorkingReset.firstLabel,
      Q6StructuralWorkingReset.resetEntry,
      Q6StructuralWorkingReset.namespaceReset]; try simp only []) <;> ln0_z10b_stem_tac

theorem reset_final_t (a : Q6StructuralStitch.ResetPhase) :
    LNStem (Q6StructuralWorkingReset.finalLabel a) := by
  cases a <;>
    (dsimp only [Q6StructuralWorkingReset.finalLabel,
      Q6StructuralWorkingReset.returnEntry,
      Q6StructuralWorkingReset.namespaceReset]; try simp only []) <;> ln0_z10b_stem_tac

theorem reset_edge_t (a : Q6StructuralStitch.ResetPhase) (k : Nat) :
    LNStem (Q6StructuralWorkingReset.edge a k) := by
  (dsimp only [Q6StructuralWorkingReset.edge,
    Q6StructuralWorkingReset.namespaceReset]; try simp only [])
  ln0_z10b_stem_tac

theorem reset_role_t (r : Q6StructuralWorkingReset.ResetRole)
    (e : Direction 3) (l : String)
    (h : Q6StructuralWorkingReset.faces r e = some l) : LNStem l := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    simp only [Q6StructuralWorkingReset.faces,
      Q6StructuralWorkingReset.resetTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_t _
      | with_reducible exact reset_final_t _
      | with_reducible exact reset_edge_t _ _
  | inr b =>
    cases b <;>
      simp only [Q6StructuralWorkingReset.faces,
        Q6StructuralWorkingReset.resetFork,
        Bool.false_eq_true, ↓reduceIte] at h <;>
      split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_t _
      | with_reducible exact reset_namespace_t _

theorem return_port_t (a : Q6StructuralReturn.Port) :
    LNStem (Q6StructuralReturn.spell a) := by
  cases a <;>
    (dsimp only [Q6StructuralReturn.spell,
      Q6StructuralReturn.lab]; try simp only []) <;> ln0_z10b_stem_tac

theorem probe_reset_port_t (a : Q6StructuralProbeResetLN.Port) :
    LNStem (Q6StructuralProbeResetLN.spell a) := by
  cases a with
  | launch b => exact probe_label_t (.north (.lo (!b) .head 3))
  | _ =>
    (dsimp only [Q6StructuralProbeResetLN.spell]; try simp only [])
    ln0_z10b_stem_tac

theorem seal_port_t (a : Q6StructuralSealLN.Port) :
    LNStem (Q6StructuralSealLN.spell a) := by
  cases a with
  | launch => exact probe_label_t (.north (.lo false .head 3))
  | _ =>
    (dsimp only [Q6StructuralSealLN.spell,
      Q6StructuralSealLN.oddNamespace,
      Q6StructuralWorkingReset.resetEntry,
      Q6StructuralWorkingReset.returnExit]; try simp only [])
    ln0_z10b_stem_tac

theorem core_t : FaceLN Z10BStructuralCore.coreFamily := by
  intro i e l h
  rcases i with i | i | i | i | i | i
  · change (Q6StructuralOddFamily.stationTile i e).map
      Q6StructuralSpelling.labelSpell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact q6_label_t m
  · obtain ⟨r, hr⟩ := Q6StructuralWorkingReset.recipe.gen_surjective i
    change Q6StructuralWorkingReset.recipe.gen i e = some l at h
    rw [← hr] at h
    exact reset_role_t r e l h
  · obtain ⟨r, hr⟩ := Q6StructuralReturn.recipe.gen_surjective i
    change Q6StructuralReturn.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Q6StructuralReturn.typedFaces r e).map
      Q6StructuralReturn.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact return_port_t m
  · obtain ⟨r, hr⟩ := Q6StructuralSealLN.recipe.gen_surjective i
    change Q6StructuralSealLN.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Q6StructuralSealLN.typedFaces r e).map
      Q6StructuralSealLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact seal_port_t m
  · change Z10BStructuralProbe.repair
      (Q6StructuralProbeFamily.stringFamily.gen i) e = some l at h
    have hbase :
        ∀ f m, (Q6StructuralProbeFamily.stringFamily.gen i) f = some m →
          LNStem m := by
      intro f m hm
      obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp hm
      exact probe_label_t a
    unfold Z10BStructuralProbe.repair at h
    split at h
    · simp only [Q6InventoryRepair.sideZeroFork] at h
      split_ifs at h
      · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
        exact (hbase _ m hm).append _
      · exact hbase e l h
    · exact hbase e l h
  · change (Q6StructuralProbeResetLN.typedFaces i.val e).map
      Q6StructuralProbeResetLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact probe_reset_port_t m

theorem base_t : FaceLN Z10BStructural.base :=
  faceLN_union seed_t (faceLN_union drop_t core_t)

end Z10B

theorem z10b_ln0_free (j : Fin 4) :
    Free (HeadIn LN0Heads) (r5Inventory.family (.z10b j)) := by
  apply free_of_fli
  intro i e l h
  obtain ⟨a, ha, rfl⟩ :=
    R5LabelOwnershipR1Z10B.installed_sound j i e l h
  have hs : LNStem a := by
    rcases ha with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
    · exact Z10B.seed_t i _ a hi
    · exact Z10B.drop_t i _ a hi
    · exact Z10B.core_t i _ a hi
  exact (hs.append (FrozenFrames.suffix j)).outside

theorem initial_ln0_literal (p : DelayStructuralControl.Parity) :
    LiftLft1R5Spelling.northPortSpell
      (.ln p LiftLft1R5Control.initial 0) =
    match p with
    | .even => "c43-r1-north[north17[base,ln[e,e:kLFT1.H,0]]]"
    | .odd => "c43-r1-north[north17[base,ln[o,o:kLFT1.H,0]]]" := by
  cases p with
  | even =>
    change LiftLft1R5Spelling.northBase
      ("ln[" ++ LiftLft1R5Spelling.paritySpell .even ++ "," ++
        LiftLft1R5Spelling.sourceStateName .even LiftLft1R5Control.initial ++
        "," ++ toString ((0 : Fin 2).val) ++ "]") = _
    calc
      _ = LiftLft1R5Spelling.northBase
          ("ln[" ++ LiftLft1R5Spelling.paritySpell .even ++ "," ++
            "e:kLFT1.H" ++ "," ++ toString ((0 : Fin 2).val) ++ "]") :=
        congrArg (fun stateToken : String =>
          LiftLft1R5Spelling.northBase
            ("ln[" ++ LiftLft1R5Spelling.paritySpell .even ++ "," ++
              stateToken ++ "," ++ toString ((0 : Fin 2).val) ++ "]"))
          LiftLft1R5Spelling.sourceStateName_initial_even
      _ = _ := rfl
  | odd =>
    change LiftLft1R5Spelling.northBase
      ("ln[" ++ LiftLft1R5Spelling.paritySpell .odd ++ "," ++
        LiftLft1R5Spelling.sourceStateName .odd LiftLft1R5Control.initial ++
        "," ++ toString ((0 : Fin 2).val) ++ "]") = _
    calc
      _ = LiftLft1R5Spelling.northBase
          ("ln[" ++ LiftLft1R5Spelling.paritySpell .odd ++ "," ++
            "o:kLFT1.H" ++ "," ++ toString ((0 : Fin 2).val) ++ "]") :=
        congrArg (fun stateToken : String =>
          LiftLft1R5Spelling.northBase
            ("ln[" ++ LiftLft1R5Spelling.paritySpell .odd ++ "," ++
              stateToken ++ "," ++ toString ((0 : Fin 2).val) ++ "]"))
          LiftLft1R5Spelling.sourceStateName_initial_odd
      _ = _ := rfl

theorem initial_ln0_mem (p : DelayStructuralControl.Parity) :
    LiftLft1R5Spelling.northPortSpell
      (.ln p LiftLft1R5Control.initial 0) ∈ LN0Heads := by
  rw [initial_ln0_literal p]
  cases p <;> decide

theorem initial_ln0_head (j : Fin 4) (p : DelayStructuralControl.Parity) :
    HeadIn LN0Heads (FrozenFrames.label j
      (LiftLft1R5Spelling.northPortSpell
        (.ln p LiftLft1R5Control.initial 0))) := by
  change HeadIn LN0Heads
    (LiftLft1R5Spelling.northPortSpell
      (.ln p LiftLft1R5Control.initial 0) ++ FrozenFrames.suffix j)
  exact (HeadIn.of_stemIn (StemIn.lit (initial_ln0_mem p))).append _

/-- Retains the actual u, its original generator and queried face. -/
theorem z10b_initial_ln0_no_face
    (jf j : Fin 4) (p : DelayStructuralControl.Parity)
    (u : PhysicalTile 3 String)
    (hu : u ∈ (r5Inventory.family (.z10b jf)).stock)
    (e : Direction 3) :
    u e ≠ some (FrozenFrames.label j
      (LiftLft1R5Spelling.northPortSpell
        (.ln p LiftLft1R5Control.initial 0))) := by
  intro face
  exact z10b_ln0_free jf u hu e _ face (initial_ln0_head j p)

end Tile.Section4.Round3.R5StarInitialLnZ10B



namespace Tile.Section4.Round3.R5StarLn0Q6E

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open R5StarInitialLnZ10B (LNStem)
open R5StarInitialLnZ10B.Z10B (q6_label_t probe_label_t probe_reset_port_t)

abbrev Away := LNStem

theorem even_spell_away (l : Q6StructuralReader.Label) :
    Away (Q6StructuralEvenStation.evenSpell l) := by
  cases l
  case backwriteIn =>
    show Away "c43-r1-Q6SER[backwrite,e,in]"
    ln0_z10b_stem_tac
  case backwriteResume =>
    show Away "c43-r1-Q6SER[backwrite,e,resume]"
    ln0_z10b_stem_tac
  all_goals exact q6_label_t _

theorem backwrite_edge_away (i : Nat) :
    Away (Q6StructuralEvenStation.backwriteEdge i) := by
  show Away ("c43-r1-edge[Q6SER,backwrite,e," ++ toString i ++ "]")
  ln0_z10b_stem_tac

theorem spellTile_away (t : PhysicalTile 3 Q6StructuralReader.Label)
    (d : Direction 3) (l : String)
    (face : Q6StructuralEvenStation.spellTile t d = some l) : Away l := by
  obtain ⟨port, _, rfl⟩ := Option.map_eq_some_iff.mp face
  exact even_spell_away port

/-- Every element of the actual original station list is retained. -/
theorem stationPiece_away (s : Q6StructuralState.State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String)
    (member : (q, t) ∈ Q6StructuralEvenStation.stationPiece s b)
    (d : Direction 3) (l : String) (face : t d = some l) : Away l := by
  simp only [Q6StructuralEvenStation.stationPiece, List.mem_append] at member
  rcases member with (member | member) | member
  · obtain ⟨⟨q0, t0⟩, _, he⟩ := List.mem_map.mp member
    cases he
    exact spellTile_away _ d l face
  · obtain ⟨i, _, he⟩ :=
      List.mem_map.mp (Q6eTypedEven.mem_ite_nil member)
    cases he
    exact Q6eTypedEven.detour_cases Away
      (even_spell_away .backwriteIn) (even_spell_away .backwriteResume)
      backwrite_edge_away i d l face
  · obtain ⟨⟨q0, t0⟩, _, he⟩ := List.mem_map.mp member
    cases he
    exact spellTile_away _ d l face

theorem station_away (t : PhysicalTile 3 String)
    (member : t ∈ Q6StructuralEvenStation.family.stock)
    (d : Direction 3) (l : String) (face : t d = some l) : Away l := by
  change t ∈ Q6StructuralEvenStation.recipe.family.stock at member
  rw [Q6StructuralIndex.Recipe.family_stock,
    Q6StructuralIndex.Recipe.mem_stock_iff] at member
  obtain ⟨i, rfl⟩ := member
  let cell := (Q6StructuralEvenStation.stationPiece i.1.1 i.1.2)[i.2.val]
  have hm : cell ∈ Q6StructuralEvenStation.stationPiece i.1.1 i.1.2 :=
    List.getElem_mem i.2.isLt
  exact stationPiece_away i.1.1 i.1.2 cell.1 cell.2 hm d l face

theorem probe_station_away (t : PhysicalTile 3 String)
    (member : t ∈ Z10BStructuralProbe.stationFamily.stock)
    (d : Direction 3) (l : String) (face : t d = some l) : Away l := by
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp member
  change Z10BStructuralProbe.repair
    (Q6StructuralProbeReader.physicalSpell (Q6StructuralProbeFamily.stationFamily.gen i))
      d = some l at face
  rcases Q6eTypedProbe.repair_face _ _ _ face with
    original | ⟨base, original, rfl⟩
  · obtain ⟨port, _, rfl⟩ := Option.map_eq_some_iff.mp original
    exact probe_label_t port
  · obtain ⟨port, _, rfl⟩ := Option.map_eq_some_iff.mp original
    exact (probe_label_t port).append "#side0"

theorem reset_away (t : PhysicalTile 3 String)
    (member : t ∈ Z10BStructuralProbe.resetFamily.stock)
    (d : Direction 3) (l : String) (face : t d = some l) : Away l := by
  obtain ⟨role, _, rfl⟩ := (Z10BStructuralProbe.mem_reset_stock t).mp member
  change (Q6StructuralProbeResetLN.typedFaces role d).map
    Q6StructuralProbeResetLN.spell = some l at face
  obtain ⟨port, _, rfl⟩ := Option.map_eq_some_iff.mp face
  exact probe_reset_port_t port

/-- Q6E's retained even seal has its own actual spell, including odd PROBE Lo3. -/
theorem seal_port_away (port : Q6StructuralSealLN.Port) :
    Away (R5Q6Lo3Q6EStructural.sealSpell port) := by
  cases port with
  | edge ph i =>
    show Away ("c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," ++
      Q6StructuralSealLN.phaseName ph ++ "," ++ toString i ++ "]]")
    ln0_z10b_stem_tac
  | forkIn =>
    show Away "c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[fork-in]]"
    ln0_z10b_stem_tac
  | continuePort =>
    show Away "c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[continue]]"
    ln0_z10b_stem_tac
  | stopPort =>
    show Away "c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[stop]]"
    ln0_z10b_stem_tac
  | originalReset =>
    show Away "c43-r1-reset-start[e,Q6SER-complete]"
    ln0_z10b_stem_tac
  | directReturn =>
    show Away "c43-r1-Q6SER-direct-return-even[to-q0]"
    ln0_z10b_stem_tac
  | launch =>
    exact probe_label_t (.north (.lo true .head 3))

theorem seal_away (t : PhysicalTile 3 String)
    (member : t ∈ R5Q6Lo3Q6EStructural.sealFamily.stock)
    (d : Direction 3) (l : String) (face : t d = some l) : Away l := by
  obtain ⟨role, rfl⟩ := Family.mem_stock.mp member
  change (R5Q6Lo3Q6EStructural.sealTypedFaces role d).map
    R5Q6Lo3Q6EStructural.sealSpell = some l at face
  obtain ⟨port, _, rfl⟩ := Option.map_eq_some_iff.mp face
  exact seal_port_away port

theorem base_away (t : PhysicalTile 3 String)
    (member : t ∈ R5Q6Lo3Q6EStructural.sourceBase.stock)
    (d : Direction 3) (l : String) (face : t d = some l) : Away l := by
  rcases (Q6eTypedFamily.mem_base_stock t).mp member with
    station | hseal | probe | reset
  · exact station_away t station d l face
  · exact seal_away t hseal d l face
  · exact probe_station_away t probe d l face
  · exact reset_away t reset d l face

theorem family_away (j : Fin 4)
    (i : (R5Q6Lo3Q6EStructural.sourceFamily j).Index)
    (d : Direction 3) (l : String)
    (face : (R5Q6Lo3Q6EStructural.sourceFamily j).gen i d = some l) :
    Away l := by
  obtain ⟨t, member, e, base, original, rfl⟩ :=
    Q6ESourceLabels.family_face j i d l face
  exact (base_away t member e base original).append (FrozenFrames.suffix j)

/-- Pure source exclusion of the same actual complete tile u. -/
theorem family_no_ln0 (sourceFrame queryFrame : Fin 4)
    (p : DelayStructuralControl.Parity) (u : PhysicalTile 3 String)
    (member : u ∈ (R5Q6Lo3Q6EStructural.sourceFamily sourceFrame).stock)
    (d : Direction 3) :
    u d ≠ some (FrozenFrames.label queryFrame
      (LiftLft1R5Spelling.northPortSpell (.ln p LiftLft1R5Control.initial 0))) := by
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp member
  intro face
  exact (family_away sourceFrame i d _ face).outside
    (R5StarInitialLnZ10B.initial_ln0_head queryFrame p)

end Tile.Section4.Round3.R5StarLn0Q6E



namespace Tile.Section4.Round3.R5StarFirstLNOwner

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (xm)
open Tile.Section4.U4 Tile.Section4.U4.R5Inventory
open OwnedCore OwnedFamHeads OwnedFamGroupA
  OwnedFamGroupB OwnedFamRet OwnedFamCbp
open P5TOwnForeign (drp_grammar q6d_grammar)

abbrev Parity := DelayStructuralControl.Parity

def ln0 (p : Parity) : String :=
  LiftLft1R5Spelling.northPortSpell
    (.ln p LiftLft1R5Control.initial 0)

def query (j : Fin 4) (p : Parity) : String :=
  FrozenFrames.label j (ln0 p)

def LN0Heads : List String :=
  ["c43-r1-north[north17[base,ln[e,e:kLFT1.H,0]]]",
   "c43-r1-north[north17[base,ln[o,o:kLFT1.H,0]]]"]

theorem ln0_literal (p : Parity) : ln0 p =
    match p with
    | .even => "c43-r1-north[north17[base,ln[e,e:kLFT1.H,0]]]"
    | .odd => "c43-r1-north[north17[base,ln[o,o:kLFT1.H,0]]]" := by
  exact R5StarInitialLnZ10B.initial_ln0_literal p

theorem query_head (j : Fin 4) (p : Parity) :
    HeadIn LN0Heads (query j p) := by
  apply HeadIn.append
  apply HeadIn.of_stemIn
  apply StemIn.lit
  rw [ln0_literal]
  cases p <;> simp [LN0Heads]

/-- This is a consequence of each actual catalogue generator. It takes no
family-classification premise and preserves the very same physical u. -/
theorem u0_ln0_owner_at
    (j : Fin 4) (p : Parity) (u : PhysicalTile 3 String)
    (hu : u ∈ r5Inventory.stock) (d : Direction 3)
    (face : u d = some (query j p)) :
    ∃ j' v, v ∈ LiftCopyR5Family.lftFamily.stock ∧
      u = FrozenFrames.tile j' v := by
  obtain ⟨fam, member⟩ := Inventory.mem_stock.mp hu
  have head := query_head j p
  cases fam with
  | f frame =>
    exact R5StarFirstLnFOwner.f_ln0_owner frame j p u member d face
  | q6e frame =>
    exact False.elim
      (R5StarLn0Q6E.family_no_ln0 frame j p u member d face)
  | z10b frame =>
    exact False.elim
      (R5StarInitialLnZ10B.z10b_initial_ln0_no_face frame j p u member d face)
  | bgate frame =>
    exact False.elim
      (free_of_stemGrammar (H := LN0Heads) (bgate_grammar frame) (by decide) u member d _ face head)
  | bgateSide side frame =>
    exact False.elim
      (free_of_stemGrammar (H := LN0Heads) (bgateSide_grammar side frame) (by decide) u member d _ face head)
  | cbp side =>
    exact False.elim
      (free_of_stemGrammar (H := LN0Heads) (cbp_grammar side) (by decide) u member d _ face head)
  | cdprime frame =>
    exact False.elim
      (free_of_stemGrammar (H := LN0Heads) (cdprime_grammar frame) (by decide) u member d _ face head)
  | drp frame =>
    exact False.elim
      (free_of_stemGrammar (H := LN0Heads) (drp_grammar frame) (by decide) u member d _ face head)
  | fan side =>
    exact False.elim
      (free_of_stemGrammar (H := LN0Heads) (fan_grammar side) (by decide) u member d _ face head)
  | fup side =>
    exact False.elim
      (free_of_stemGrammar (H := LN0Heads) (fup_grammar side) (by decide) u member d _ face head)
  | leg frame =>
    exact False.elim
      (free_of_stemGrammar (H := LN0Heads) (leg_grammar frame) (by decide) u member d _ face head)
  | originGate frame =>
    exact False.elim
      (free_of_stemGrammar (H := LN0Heads) (originGate_grammar frame) (by decide) u member d _ face head)
  | originProbeRace frame =>
    exact False.elim
      (free_of_stemGrammar (H := LN0Heads) (originProbeRace_grammar frame) (by decide) u member d _ face head)
  | originRetCd frame =>
    exact False.elim
      (free_of_stemGrammar (H := LN0Heads) (originRetCd_grammar frame) (by decide) u member d _ face head)
  | originSeal frame =>
    exact False.elim
      (free_of_stemGrammar (H := LN0Heads) (originSeal_grammar frame) (by decide) u member d _ face head)
  | q6d frame =>
    exact False.elim
      (free_of_stemGrammar (H := LN0Heads) (q6d_grammar frame) (by decide) u member d _ face head)
  | q6eStitch frame =>
    exact False.elim
      (free_of_stemGrammar (H := LN0Heads) (q6eStitch_grammar frame) (by decide) u member d _ face head)
  | race55 frame =>
    exact False.elim
      (free_of_stemGrammar (H := LN0Heads) (race55_grammar frame) (by decide) u member d _ face head)
  | ret frame =>
    exact False.elim
      (free_of_stemGrammar (H := LN0Heads) (ret_grammar frame) (by decide) u member d _ face head)
  | retSide side frame =>
    exact False.elim
      (free_of_stemGrammar (H := LN0Heads) (retSide_grammar side frame) (by decide) u member d _ face head)
  | seed =>
    exact False.elim
      (free_of_stemGrammar (H := LN0Heads) seed_grammar (by decide) u member d _ face head)

/-- Exactly the pure U0 owner requested in the source analysis. -/
theorem original_ln0_owner
    (j : Fin 4) (p : DelayStructuralControl.Parity)
    (u : PhysicalTile 3 String)
    (hu : u ∈ R5Inventory.r5Inventory.stock)
    (face : u (R5StarTrvStationOrient.rot j Tile.Checker.TreeStock.xm) =
      some (FrozenFrames.label j
        (LiftLft1R5Spelling.northPortSpell
          (.ln p LiftLft1R5Control.initial 0)))) :
    ∃ j' v, v ∈ LiftCopyR5Family.lftFamily.stock ∧
      u = FrozenFrames.tile j' v :=
  u0_ln0_owner_at j p u hu _ face

end Tile.Section4.Round3.R5StarFirstLNOwner



namespace Tile.Section4.Round3.R5StarFirstLNTransfer

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open R5StarFirstLNOwner (Parity ln0 query LN0Heads query_head ln0_literal)
open OwnedCore OwnedFamHeads

theorem query_first (j : Fin 4) (p : Parity) :
    (query j p).toList[0]? = some 'c' := by
  change (ln0 p ++ FrozenFrames.suffix j).toList[0]? = some 'c'
  apply DelayDepositCatalogForeign.char_append
  rw [ln0_literal]
  cases p <;> rfl

/-- The boundary label is kept as the actual original DELAY constructor.
This includes the genuine gate whose embedded source tag is one. -/
theorem boundary_ne_query
    (frame j : Fin 4) (a : DelayStructuralCore.Label) (p : Parity) :
    DelayDepositRepairLabels.boundaryRendered a frame ≠ query j p := by
  exact R5StarFirstLnFOwner.delay_tagged_ne_ln0 frame j a p

theorem newTile_no_query
    (a : DelayDepositRepairStock.Params) (frame j : Fin 4) (p : Parity)
    (i : Fin (DelayDepositRepairStock.newPoints a).length)
    (e : Direction 3) :
    DelayDepositRepairStock.newTile a frame i e ≠ some (query j p) := by
  intro face
  rcases DelayDepositRepairInternal.newTile_boundary_or_fresh
      a frame i e (query j p) face with
    ⟨_, _, boundary⟩ | ⟨n, fresh⟩ | ⟨d, l, sourceFinal, _, boundary⟩
  · exact boundary_ne_query frame j _ p boundary.symm
  · have hc := query_first j p
    rw [fresh, DelayDepositRepairInternal.freshRendered_first] at hc
    exact (by decide : (some '!' : Option Char) ≠ some 'c') hc
  · exact boundary_ne_query frame j l p boundary.symm

theorem N_no_query
    (j : Fin 4) (p : Parity) (u : PhysicalTile 3 String)
    (member : u ∈ DelayDepositRepairStock.N) (e : Direction 3) :
    u e ≠ some (query j p) := by
  obtain ⟨a, frame, i, rfl⟩ :=
    (DelayDepositRepairStock.mem_N_iff u).mp member
  exact newTile_no_query a frame j p i e

theorem seamFork_no_query
    (frame j : Fin 4) (b : Bool) (p : Parity) (e : Direction 3) :
    P5SeamRepair.seamFork frame b e ≠ some (query j p) := by
  intro face
  by_cases output : e = P5ForkReplacementDesign.outputDir frame
  · subst e
    rw [P5SeamRepair.seamFork_output] at face
    have eqLabel := Option.some.inj face
    have hs := seam_grammar (frame + 2) b
    rw [eqLabel] at hs
    exact (not_headIn_of_stemIn
      (H := LN0Heads) (P := seamStems) (by decide) hs) (query_head j p)
  · rw [P5SeamRepair.seamFork_off_output frame b e output] at face
    have member :
        P5ForkReplacementDesign.oldFork frame b ∈
          (R5Inventory.r5Inventory.family (.z10b frame)).stock :=
      P5SeamRepair.oldFork_mem_framed_base frame b
    exact R5StarInitialLnZ10B.z10b_initial_ln0_no_face
      frame j p _ member e face

/-- This is an original same-u stock transfer, at the actual queried face. -/
theorem star_mem_U0_ln0
    (j : Fin 4) (p : Parity) (u : PhysicalTile 3 String)
    (member : u ∈ DelayDepositRepairStock.starInventory.stock)
    (e : Direction 3) (face : u e = some (query j p)) :
    u ∈ R5Inventory.r5Inventory.stock := by
  rcases (DelayDepositRepairStock.mem_star_iff u).mp member with
    ⟨old, _⟩ | fresh
  · rcases (P5SeamRepair.mem_r5InventorySeam_stock_iff u).mp old with
      ⟨original, _⟩ | ⟨frame, b, _, rfl⟩
    · exact original
    · exact False.elim (seamFork_no_query frame j b p e face)
  · exact False.elim (N_no_query j p u fresh e face)

end Tile.Section4.Round3.R5StarFirstLNTransfer


namespace Tile.Section4.Round3.R5StarFirstLNContact

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open R5Lift1J
  (GLab LL Ent ents tag tag' relabel spellG spellC recvTile
    readerTileL allShapes mem_stockG_ctx)
open LiftLft1R5Control (initial)
open LiftLft1R5Spelling (northPortSpell)
open LiftCopyR5Family (identityState)
open R5StarLft1StationOrient (strTile strTile_eq)
open R5StarLftCopyGrammar
  (unpaint StationFace RecvCopy StationFace_canon StationFace_unpaint
    RouteFace RouteFace_shallow unpaint_route_nonlaunch unpaint_nextLaunch)

abbrev Parity := DelayStructuralControl.Parity

def ln0 (p : Parity) : String :=
  northPortSpell (.ln p initial 0)

def initialLN (p : Parity) : PhysicalTile 3 String :=
  LiftLft1R5Reader.readerTile p initial false .ln

theorem initialLN_bit (p : Parity) (b : Bool) :
    LiftLft1R5Reader.readerTile p initial b .ln = initialLN p := rfl

theorem ln0_unpaint (p : Parity) :
    unpaint (ln0 p) = ln0 p := by
  change unpaint (spellC p initial false (.ln 0)) =
    spellC p initial false (.ln 0)
  exact R5StarLftCopyGrammar.OldSource.unpaint_station
    p initial false (.ln 0)

theorem route_label_ne_ln0
    (p q : Parity) (key : LiftLft1R5Route.RouteKey)
    (l : R5Lift1RouteJ.LR) (hl : R5SpellFaithful.Shallow l) :
    R5Lift1RouteJ.spellR q key l ≠ ln0 p := by
  intro h
  have hn := R5StarLft1LabelDir.north_c7 (.ln p initial 0)
  have hb := R5StarLft1LabelDir.north_endsBr (.ln p initial 0)
  rcases R5StarLft1LabelDir.route_class q key l hl with
    hlast | ⟨hr, _⟩ | ⟨x, i, hx, _⟩
  · rw [h] at hlast
    exact R5StarTrvLabelDir.not_endsBr_notBr hb hlast
  · have hc := R5StarLft1LabelDir.rst_c7 q key
    rw [← hr, h] at hc
    exact absurd (R5StarTrvLabelDir.char7_eq hn hc) (by decide)
  · have hc := R5StarLft1LabelDir.shear_c7 x i
    rw [← hx, h] at hc
    exact absurd (R5StarTrvLabelDir.char7_eq hn hc) (by decide)

theorem identity_label_ne_ln0 (p q : Parity) :
    northPortSpell (.lo q identityState 3) ≠ ln0 p := by
  intro h
  have he : GLab.rdr q identityState (.lo false 3) =
      GLab.rdr p initial (.ln 0) :=
    R5SpellFaithful2.spellG_inj
      R5StarFStationCodebook.liftName R5StarFStationCodebook.liftFinal
      _ _ rfl rfl h
  have mismatch : LL.lo false 3 = LL.ln 0 := (GLab.rdr.inj he).2.2
  cases mismatch

theorem identity_tag_ne_ln0
    (p q : Parity) (b : Bool) (l : LL) :
    tag q identityState b l ≠ GLab.rdr p initial (.ln 0) := by
  have hs : identityState ≠ initial := by decide
  cases l <;> simp [tag, tag', LiftCopyR5Family.identity_step, hs]

theorem copy_station_label_ne_ln0
    (p q : Parity) (j : LiftCopyR5Family.Pass)
    (mu : LiftCopyR5Family.Mode) (b : Bool) (gamma : GLab)
    (hg : StationFace q b gamma) :
    R5Lift1J.spellG2 j mu gamma ≠ ln0 p := by
  intro h
  have hu := congrArg unpaint h
  rw [StationFace_unpaint j mu hg, ln0_unpaint] at hu
  have he : gamma = GLab.rdr p initial (.ln 0) :=
    R5SpellFaithful2.spellG_inj
      R5StarFStationCodebook.liftName R5StarFStationCodebook.liftFinal
      _ _ (StationFace_canon hg) rfl hu
  obtain ⟨en, hen, e, hface⟩ := hg
  change (en.t e).map (tag q identityState b) = some gamma at hface
  obtain ⟨l, _, htag⟩ := Option.map_eq_some_iff.mp hface
  exact identity_tag_ne_ln0 p q b l (htag.trans he)

theorem copy_route_label_ne_ln0
    (p q : Parity) (j : LiftCopyR5Family.Pass)
    (mu : LiftCopyR5Family.Mode) (l : R5Lift1RouteJ.LR)
    (hl : RouteFace l) :
    R5Lift1RouteJ.spellWR (G10PaintLiftCopy.copyBase q j mu) l ≠
      ln0 p := by
  intro h
  by_cases hlaunch : l = .launch
  · subst l
    have hu := congrArg unpaint h
    change unpaint (LiftCopyR5Family.nextLaunch q j mu) =
      unpaint (ln0 p) at hu
    rw [unpaint_nextLaunch, ln0_unpaint] at hu
    exact identity_label_ne_ln0 p q.flip hu
  · have hu := congrArg unpaint h
    rw [unpaint_route_nonlaunch q j mu l
      (RouteFace_shallow hl) hlaunch
      (fun i he =>
        R5StarLftCopyGrammar.RouteDomain.RouteFace_not_shear_launch i
          (he ▸ hl)), ln0_unpaint] at hu
    exact route_label_ne_ln0 p q .D l (RouteFace_shallow hl) hu

theorem not_recvCopy_ln0 (p : Parity) (d : Direction 3) :
    ¬ RecvCopy (ln0 p) d := by
  rintro (⟨q, j, mu, b, gamma, hg, hs, _⟩ |
    ⟨q, j, mu, l, hl, hs, _⟩)
  · exact copy_station_label_ne_ln0 p q j mu b gamma hg hs
  · exact copy_route_label_ne_ln0 p q j mu l hl hs

theorem copy_no_ln0_face
    (p : Parity) (t : PhysicalTile 3 String)
    (ht : t ∈ LiftCopyR5Family.copyFamily.stock)
    (d : Direction 3) :
    t d ≠ some (ln0 p) := by
  intro hf
  obtain ⟨i, hi, _⟩ := R5StarLftCopyGrammar.copyFamily_oriented t ht
  by_cases hd : d = i
  · subst d
    exact not_recvCopy_ln0 p i (hi.1 _ hf)
  · exact not_recvCopy_ln0 p d.opposite (hi.2 d _ hf hd)

theorem station_ln0_receiver
    (p : Parity) (t : PhysicalTile 3 String)
    (ht : t ∈ LiftLft1R5Shear.shearedStationFamily.stock)
    (hf : t xm = some (ln0 p)) :
    t = initialLN p := by
  obtain ⟨q, s, b, en, hen, rfl⟩ :=
    R5StarLft1StationOrient.mem_station_cases t ht
  rw [strTile_eq] at hf
  obtain ⟨gamma, hgamma, hspell⟩ := Option.map_eq_some_iff.mp hf
  have hc := R5StarLft1StationOrient.face_canon q s b en hen xm gamma hgamma
  have he : gamma = GLab.rdr p initial (.ln 0) :=
    R5SpellFaithful2.spellG_inj
      R5StarFStationCodebook.liftName R5StarFStationCodebook.liftFinal
      _ _ hc rfl hspell
  rw [he] at hgamma
  rcases R5Lift1J.face_spec allShapes (relabel (tag q s b) en.t)
      (mem_stockG_ctx q s b en hen) xm
      (GLab.rdr p initial (.ln 0)) hgamma with
    ⟨hrecv, _⟩ | hback
  · have htile :
        relabel (tag q s b) en.t =
          relabel (tag p initial false) (readerTileL false .ln) := by
      change some (relabel (tag p initial false) (readerTileL false .ln)) =
        some (relabel (tag q s b) en.t) at hrecv
      exact (Option.some.inj hrecv).symm
    rw [strTile_eq, htile, R5Lift1J.relabel_relabel,
      R5Lift1J.spellG_comp_tag]
    exact (R5Lift1J.readerTile_eq p initial false .ln).symm
  · change xm = xp at hback
    exact False.elim ((by decide : xm ≠ xp) hback)

theorem lft_ln0_receiver
    (p : Parity) (t : PhysicalTile 3 String)
    (ht : t ∈ LiftCopyR5Family.lftFamily.stock)
    (hf : t xm = some (ln0 p)) :
    t = initialLN p := by
  rw [LiftCopyR5Family.lftFamily, Family.stock_union, Finset.mem_union] at ht
  rcases ht with hlft | hcopy
  · rw [LiftLft1R5Shear.lift1Family, Family.stock_union, Finset.mem_union] at hlft
    rcases hlft with hstation | hroute
    · exact station_ln0_receiver p t hstation hf
    · obtain ⟨q, key, en, hen, rfl⟩ :=
        R5StarLft1RouteOrient.mem_route_cases t hroute
      change (en.t xm).map (R5Lift1RouteJ.spellR q key) =
        some (ln0 p) at hf
      obtain ⟨l, hl, hspell⟩ := Option.map_eq_some_iff.mp hf
      exact False.elim (route_label_ne_ln0 p q key l
        (R5SpellFaithful.allE_shallow en hen xm l hl) hspell)
  · exact False.elim (copy_no_ln0_face p t hcopy xm hf)

theorem framed_lft_ln0_receiver
    (j frame : Fin 4) (p : Parity) (t : PhysicalTile 3 String)
    (ht : t ∈ LiftCopyR5Family.lftFamily.stock)
    (hf : FrozenFrames.tile frame t (R5StarTrvStationOrient.rot j xm) =
      some (FrozenFrames.label j (ln0 p))) :
    frame = j ∧
      FrozenFrames.tile frame t = FrozenFrames.tile j (initialLN p) := by
  rw [FrozenFrames.tile_apply] at hf
  obtain ⟨a, ha, hlabel⟩ := Option.map_eq_some_iff.mp hf
  obtain ⟨i, hi, _⟩ := R5StarLftCopyGrammar.lftFamily_oriented t ht
  have hsafe := R5StarFOrientCore.oriented_fs
    R5StarLftCopyGrammar.recvLft_safe hi _ a ha
  obtain ⟨hframe, hbase⟩ := R5StarTrvComponentOrient.frame_eq
    hsafe (Or.inl (R5StarLft1LabelDir.north_endsBr (.ln p initial 0))) hlabel
  subst frame
  change t ((FrameAction.dirPerm (QT.rhoPow j.val)).symm
    ((FrameAction.dirPerm (QT.rhoPow j.val)) xm)) = some a at ha
  rw [Equiv.symm_apply_apply, hbase] at ha
  have whole := lft_ln0_receiver p t ht ha
  exact ⟨rfl, congrArg (FrozenFrames.tile j) whole⟩

/-- Only the first LN receiving boundary, with the original repaired stock. -/
theorem star_ln0_receiver
    (j : Fin 4) (p : Parity) (u : PhysicalTile 3 String)
    (member : u ∈ DelayDepositRepairStock.starInventory.stock)
    (face : u (R5StarTrvStationOrient.rot j xm) =
      some (FrozenFrames.label j (ln0 p))) :
    u = FrozenFrames.tile j (initialLN p) := by
  have hu0 := R5StarFirstLNTransfer.star_mem_U0_ln0 j p u member _ face
  obtain ⟨frame, t, ht, whole⟩ :=
    R5StarFirstLNOwner.original_ln0_owner j p u hu0 face
  rw [whole] at face ⊢
  exact (framed_lft_ln0_receiver j frame p t ht face).2

end Tile.Section4.Round3.R5StarFirstLNContact


-- Native intake diagnostics; candidate above is preserved byte for byte.
#check @Tile.Section4.Round3.R5StarFirstLNOwner.original_ln0_owner
#print axioms Tile.Section4.Round3.R5StarFirstLNOwner.original_ln0_owner
#check @Tile.Section4.Round3.R5StarFirstLNTransfer.star_mem_U0_ln0
#print axioms Tile.Section4.Round3.R5StarFirstLNTransfer.star_mem_U0_ln0
#check @Tile.Section4.Round3.R5StarFirstLNContact.star_ln0_receiver
#print axioms Tile.Section4.Round3.R5StarFirstLNContact.star_ln0_receiver
#check @Tile.Section4.Round3.R5StarFirstLnFOwner.f_ln0_owner
#print axioms Tile.Section4.Round3.R5StarFirstLnFOwner.f_ln0_owner
#check @Tile.Section4.Round3.R5StarInitialLnZ10B.z10b_initial_ln0_no_face
#print axioms Tile.Section4.Round3.R5StarInitialLnZ10B.z10b_initial_ln0_no_face
#check @Tile.Section4.Round3.R5StarLn0Q6E.family_no_ln0
#print axioms Tile.Section4.Round3.R5StarLn0Q6E.family_no_ln0
#check @Tile.Section4.Round3.R5StarFirstLNTransfer.N_no_query
#print axioms Tile.Section4.Round3.R5StarFirstLNTransfer.N_no_query
#check @Tile.Section4.Round3.R5StarFirstLNTransfer.seamFork_no_query
#print axioms Tile.Section4.Round3.R5StarFirstLNTransfer.seamFork_no_query
#check @Tile.Section4.Round3.R5StarFirstLNContact.copy_no_ln0_face
#print axioms Tile.Section4.Round3.R5StarFirstLNContact.copy_no_ln0_face
