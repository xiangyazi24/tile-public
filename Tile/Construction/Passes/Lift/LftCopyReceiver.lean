/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Lift.LftCopyGrammar
import Tile.Construction.Family.FStationCodebook
import Tile.Construction.Passes.Lift.PaintLiftStock
import Tile.Construction.Travel.TrvStationInverse
import Tile.Construction.Family.FReceivingCompat
import Tile.Construction.Passes.Tdm.CrossOrient
import Tile.Construction.Passes.Delay.DepositOldBoundary
import Tile.Construction.Family.FirstLNReceiver
import Tile.Construction.Passes.Delay.DepositRepairInternal
import Tile.Construction.Intake.DeliveryPrefixStock
import Tile.Construction.Passes.Delay.DepositRepairFibres
import Tile.Construction.Passes.Out.BtermLiftRegistration
import Tile.Construction.Passes.Delay.FaceSupport
import Tile.Construction.Passes.Delay.StemClash

/-! Directed receivers for the original LIFT1/COPY sources.
The first source unit retains the COPY colour and constructs membership in
its installed word-generated stock. Terminal TRV handoff is separate. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.LftCopyReceiver
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace StationFace_unpaint
  StationFace_canon copyStationTile copyRouteTile)
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver
namespace Tile.Construction.Passes.Lift.LftCopyReceiver.Colour
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace StationFace_unpaint
  StationFace_canon copyStationTile copyRouteTile)
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

private theorem state_prefix {j j' : Pass} {tail tail' : List Char}
    (h : (passName j).toList ++ tail = (passName j').toList ++ tail') : j = j' := by
  fin_cases j <;> fin_cases j' <;>
    simp [passName, Tile.Construction.Passes.Lift.CopyFamily.passNumber,
      show Nat.toDigits 10 2 = ['2'] from rfl,
      show Nat.toDigits 10 3 = ['3'] from rfl] at h ⊢

private theorem key_prefix {j j' : Pass} {tail tail' : List Char}
    (h : (passKey j).toList ++ tail = (passKey j').toList ++ tail') : j = j' := by
  fin_cases j <;> fin_cases j' <;>
    simp [passKey, Tile.Construction.Passes.Lift.CopyFamily.passNumber,
      show Nat.toDigits 10 2 = ['2'] from rfl,
      show Nat.toDigits 10 3 = ['3'] from rfl] at h ⊢

private theorem mode_inj {j : Pass} {mu mu' : Mode} {s : String}
    (h : Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu s =
        Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu' s) :
    mu = mu' := by
  have h := congrArg String.toList h
  dsimp only [Tile.Construction.Passes.Lift.CopyFamily.copySpell,
      Tile.Construction.Passes.Lift.CopyFamily.modeSpell] at h
  simp only [String.toList_append, List.append_assoc, List.append_cancel_left_eq] at h
  cases mu <;> cases mu' <;> simp [Tile.Construction.Passes.Lift.CopyFamily.modeName] at h ⊢

private theorem base_pass (p : Parity) (b : Bool) (l : LL)
    (notShear : ∀ a k, l ≠ .shear a k) (notMissing : l ≠ .missing)
    {j j' : Pass} {mu mu' : Mode}
    (h : Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu
        (Tile.Construction.Passes.Lift.Lift1J.baseL p identityState b l) =
      Tile.Construction.Passes.Lift.CopyFamily.copySpell j' mu'
          (Tile.Construction.Passes.Lift.Lift1J.baseL p identityState b l)) : j = j' := by
  simp only [Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.baseL_word] at h
  rw [Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.copySpell_word j mu _
    (Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.baseWord_good p b l),
    Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.copySpell_word j' mu' _
    (Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.baseWord_good p b l)] at h
  cases l <;> (try cases ‹Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort›)
  case shear a k => exact (notShear a k rfl).elim
  case missing => exact (notMissing rfl).elim
  all_goals
    dsimp only [Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.baseWord,
      Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.stateWord,
      Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.transitionWord,
      Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.renderW,
      Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.pieceStr, List.map,
      Tile.Construction.Labels.ReplaceChunks.concat_cons,
          Tile.Construction.Labels.ReplaceChunks.concat_nil] at h
    have h := congrArg String.toList h
    simp only [String.toList_append, List.append_assoc, String.toList_empty,
      List.append_nil, List.nil_append, List.append_cancel_left_eq] at h
    first | exact state_prefix h | exact key_prefix h

private theorem local_inj (p : Parity) (b : Bool) (l : LL)
    (canonical : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB (tag p identityState b l) =
        true)
    {j j' : Pass} {mu mu' : Mode}
    (h :
        Tile.Construction.Passes.Lift.Lift1J.spellW
        (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu ∘
        Tile.Construction.Passes.Lift.Lift1J.baseL p identityState b) l =
      Tile.Construction.Passes.Lift.Lift1J.spellW
          (Tile.Construction.Passes.Lift.CopyFamily.copySpell j' mu' ∘
        Tile.Construction.Passes.Lift.Lift1J.baseL p identityState b) l) : j = j' ∧ mu = mu' := by
  induction l
  case shear a k ih =>
    have ca : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB (tag p identityState b a) =
        true := by
      cases a <;> simp_all [tag, Tile.Construction.Passes.Lift.Lift1J.tag',
          Tile.Construction.Passes.Delay.SpellFaithful2.CanonB,
        Tile.Construction.Passes.Delay.SpellFaithful2.privBase,
            Tile.Construction.Passes.Lift.Lift1J.isCur]
    exact ih ca (Tile.Construction.Passes.Lift.Lft1LabelDir.shear_split h)
  case missing =>
    simp [tag, Tile.Construction.Passes.Lift.Lift1J.tag',
        Tile.Construction.Passes.Delay.SpellFaithful2.CanonB,
        Tile.Construction.Passes.Delay.SpellFaithful2.privBase] at canonical
  all_goals
    change Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu _ =
        Tile.Construction.Passes.Lift.CopyFamily.copySpell j' mu' _ at h
    have same := base_pass p b _ (by intros; intro h; cases h) (by intro h; cases h) h
    subst j'
    exact ⟨rfl, mode_inj h⟩

/-- Recover both actual COPY colour fields and the original normalized source
label. No arbitrary-string inverse or erased-colour conclusion is used. -/
theorem station_inj
    {p p' : Parity} {b b' : Bool} {g g' : GLab}
    (hg : StationFace p b g) (hg' : StationFace p' b' g')
    {j j' : Pass} {mu mu' : Mode}
    (h : spellG2 j mu g = spellG2 j' mu' g') :
    j = j' ∧ mu = mu' ∧ g = g' := by
  have old : spellG g = spellG g' := by
    have eq := congrArg Tile.Construction.Passes.Lift.LftCopyGrammar.unpaint h
    simpa only [StationFace_unpaint j mu hg, StationFace_unpaint j' mu' hg'] using eq
  have same : g = g' := Tile.Construction.Passes.Delay.SpellFaithful2.spellG_inj
    Tile.Construction.Family.FStationCodebook.liftName
        Tile.Construction.Family.FStationCodebook.liftFinal
    g g' (StationFace_canon hg) (StationFace_canon hg') old
  subst g'
  obtain ⟨en, hen, e, face⟩ := hg
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp face
  rw [Tile.Construction.Passes.Lift.Lift1J.spellG2_tag,
      Tile.Construction.Passes.Lift.Lift1J.spellG2_tag] at h
  have canonical := Tile.Construction.Passes.Lift.LftCopyGrammar.StationFace_canon
    (show StationFace p b (tag p identityState b l) from
      ⟨en, hen, e, by simp only [relabel, hl, Option.map_some]⟩)
  obtain ⟨hj, hm⟩ := local_inj p b l canonical h
  exact ⟨hj, hm, rfl⟩

private theorem route_base_pass (p : Parity) (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
    (notShear : ∀ a k, l ≠ .shear a k) (notMissing : l ≠ .missing)
    (notLaunch : l ≠ .launch) {j j' : Pass} {mu mu' : Mode}
    (h : Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu
        (Tile.Construction.Passes.Lift.Lift1RouteJ.baseR p .D l) =
      Tile.Construction.Passes.Lift.CopyFamily.copySpell j' mu'
          (Tile.Construction.Passes.Lift.Lift1RouteJ.baseR p .D l)) : j = j' := by
  simp only [Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.baseR_word p l notLaunch] at h
  rw [Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.copySpell_word j mu _
    (Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.routeBaseWord_good p l),
    Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.copySpell_word j' mu' _
    (Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.routeBaseWord_good p l)] at h
  cases l
  case shear a k => exact (notShear a k rfl).elim
  case missing => exact (notMissing rfl).elim
  case launch => exact (notLaunch rfl).elim
  all_goals
    dsimp only [Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.routeBaseWord,
      Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.keyedWord,
      Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.renderW,
      Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.pieceStr, List.map,
      Tile.Construction.Labels.ReplaceChunks.concat_cons,
          Tile.Construction.Labels.ReplaceChunks.concat_nil] at h
    have h := congrArg String.toList h
    simp only [String.toList_append, List.append_assoc, String.toList_empty,
      List.append_nil, List.append_cancel_left_eq] at h
    exact key_prefix h

private theorem route_local_inj (p : Parity) (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
    (shallow : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l)
    (noLaunch : Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.NoLaunch l)
    {j j' : Pass} {mu mu' : Mode}
    (h : Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
        (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu) l =
      Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
          (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j' mu') l) :
    j = j' ∧ mu = mu' := by
  induction l
  case shear a k ih =>
    have sa : Tile.Construction.Passes.Lift.SpellFaithful.Shallow a := by
      cases a <;> simp_all [Tile.Construction.Passes.Lift.SpellFaithful.Shallow,
          Tile.Construction.Passes.Lift.SpellFaithful.NotShear]
    exact ih sa noLaunch (Tile.Construction.Passes.Lift.Lft1LabelDir.shear_split h)
  case missing => exact shallow.elim
  case launch => exact noLaunch.elim
  all_goals
    change Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu _ =
        Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j' mu' _ at h
    rw [Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase_ne _ _ _ _ (by intro h; cases h),
      Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase_ne _ _ _ _ (by intro h; cases h)] at h
    have same := route_base_pass p _ (by intros; intro h; cases h)
      (by intro h; cases h) (by intro h; cases h) h
    subst j'
    exact ⟨rfl, mode_inj h⟩

/-- The original non-launch route labels retain their actual parity, pass,
mode and local port. Actual source support excludes shear-of-launch. -/
theorem route_inj {p p' : Parity} {l l' : Tile.Construction.Passes.Lift.Lift1RouteJ.LR}
    (hl : Tile.Construction.Passes.Lift.LftCopyGrammar.RouteFace l)
    (hl' : Tile.Construction.Passes.Lift.LftCopyGrammar.RouteFace l')
    (notLaunch : l ≠ .launch) (notLaunch' : l' ≠ .launch)
    {j j' : Pass} {mu mu' : Mode}
    (h : Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
        (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu) l =
      Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
          (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p' j' mu') l') :
    p = p' ∧ j = j' ∧ mu = mu' ∧ l = l' := by
  have sl := Tile.Construction.Passes.Lift.LftCopyGrammar.RouteFace_shallow hl
  have sl' := Tile.Construction.Passes.Lift.LftCopyGrammar.RouteFace_shallow hl'
  have bad : ∀ n, l ≠ .shear .launch n := by
    intro n eq
    exact Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain.RouteFace_not_shear_launch n
        (eq ▸ hl)
  have bad' : ∀ n, l' ≠ .shear .launch n := by
    intro n eq
    exact Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain.RouteFace_not_shear_launch n
        (eq ▸ hl')
  have old : Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p .D l =
      Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p' .D l' := by
    have eq := congrArg Tile.Construction.Passes.Lift.LftCopyGrammar.unpaint h
    simpa only [Tile.Construction.Passes.Lift.LftCopyGrammar.unpaint_route_nonlaunch p j mu l sl
        notLaunch bad,
      Tile.Construction.Passes.Lift.LftCopyGrammar.unpaint_route_nonlaunch p' j' mu' l' sl'
          notLaunch' bad'] using eq
  obtain ⟨sameP, _, sameL⟩ := Tile.Construction.Passes.Lift.SpellFaithful.spellR_inj p p' .D .D l l'
      sl sl' old
  subst p'
  subst l'
  have noLaunch := Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.noLaunch_of_shallow l sl
      notLaunch bad
  obtain ⟨sameJ, sameM⟩ := route_local_inj p l sl noLaunch h
  exact ⟨rfl, sameJ, sameM, rfl⟩

end Tile.Construction.Passes.Lift.LftCopyReceiver.Colour
namespace Tile.Construction.Passes.Lift.LftCopyReceiver
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace StationFace_unpaint
  StationFace_canon copyStationTile copyRouteTile)
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver
namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace StationFace_unpaint
  StationFace_canon copyStationTile copyRouteTile)
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)
open Tile.Construction.Passes.Lift.PaintLiftStock (copyRef copyStation_ref)

/-- Membership uses the original two-station WordIndex, not the auxiliary
standalone stationFamily or routeFamily. -/
private theorem reference_mem (p : Parity) (j : Pass) (mu : Mode)
    (m : Tile.Construction.Passes.Lift.Lift1J.SMove) (hm : m ∈ copyRef p j mu) :
    m.2 ∈ Tile.Construction.Passes.Lift.CopyFamily.copyFamily.stock := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
  apply Tile.Construction.Family.Family.mem_stock.mpr
  refine ⟨⟨(p, j, mu, ⟨1, by decide⟩, false, false), ⟨i, hi⟩⟩, ?_⟩
  change ((copyRef p j mu).getD i (pos 0 0 0, fun _ => none)).2 = _
  rw [List.getD_eq_getElem _ _ hi]

/-- Every original identity-state station entry occurs in the installed COPY
word [true,false]; the bit is retained in its full coloured tile. -/
theorem station_mem (p : Parity) (j : Pass) (mu : Mode) (b : Bool)
    (en : Ent) (hen : en ∈ ents p b b) :
    copyStationTile p j mu b en ∈ Tile.Construction.Passes.Lift.CopyFamily.copyFamily.stock := by
  let m : Tile.Construction.Passes.Lift.Lift1J.SMove :=
      (Tile.Construction.Passes.Out.BtermLiftJ.P en.c, copyStationTile p j mu b en)
  have hm : m ∈ Tile.Construction.Passes.Lift.CopyFamily.shearedStationPiece p j mu b := by
    rw [← Tile.Construction.Passes.Lift.PaintLiftCopy.copy_station_spelled]
    apply List.mem_map.mpr
    refine ⟨en, ?_, ?_⟩
    · simpa only [Tile.Construction.Passes.Lift.CopyFamily.identity_written] using hen
    · simp only [m, copyStationTile, Tile.Construction.Passes.Lift.Lift1J.relabel_relabel]
  obtain ⟨m', hm', same⟩ := copyStation_ref p j mu b m hm
  have member := reference_mem p j mu m' hm'
  simpa only [same] using member

/-- The actual route entries, excluding the prospective one-face LU. -/
def actualE : List Tile.Construction.Passes.Lift.Lift1RouteJ.EntR :=
  Tile.Construction.Passes.Lift.Lift1RouteJ.eT ++ Tile.Construction.Passes.Lift.Lift1RouteJ.eLo
      true ++ Tile.Construction.Passes.Lift.Lift1RouteJ.eLo false ++
    Tile.Construction.Passes.Lift.Lift1RouteJ.eW ++ Tile.Construction.Passes.Lift.Lift1RouteJ.eH

private theorem route_witness (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
    (hen : en ∈ actualE) :
    ∃ m ∈ Tile.Construction.Passes.Lift.Lift1RouteJ.routeR 2, m.2 = en.t := by
  have h2 : Tile.Construction.Passes.Lift.Lift1RouteJ.routeR 2 =
      Tile.Construction.Passes.Lift.Lift1RouteJ.TR.map
          (Tile.Construction.Passes.Lift.Lift1RouteJ.txR 32) ++
      ((Tile.Construction.Passes.Lift.Lift1RouteJ.LoR true ++
          Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
          (Tile.Construction.Passes.Lift.Lift1RouteJ.txR 32) ++
        (Tile.Construction.Passes.Lift.Lift1RouteJ.LoR false ++
            Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
            (Tile.Construction.Passes.Lift.Lift1RouteJ.txR 0)) ++
      Tile.Construction.Passes.Lift.Lift1RouteJ.HR := by
    simp only [Tile.Construction.Passes.Lift.Lift1RouteJ.routeR, List.range_succ, List.range_zero,
        List.nil_append,
      List.reverse_cons, List.reverse_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  simp only [actualE, List.mem_append] at hen
  rcases hen with (((h | h) | h) | h) | h
  · obtain ⟨m, hm, same⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en h
    refine ⟨Tile.Construction.Passes.Lift.Lift1RouteJ.txR 32 m, ?_, same.symm⟩
    rw [h2]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hm))
  · obtain ⟨m, hm, same⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en h
    refine ⟨Tile.Construction.Passes.Lift.Lift1RouteJ.txR 32 m, ?_, same.symm⟩
    rw [h2]
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_left _ hm))))
  · obtain ⟨m, hm, same⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en h
    refine ⟨Tile.Construction.Passes.Lift.Lift1RouteJ.txR 0 m, ?_, same.symm⟩
    rw [h2]
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_left _ hm))))
  · obtain ⟨m, hm, same⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en h
    refine ⟨Tile.Construction.Passes.Lift.Lift1RouteJ.txR 32 m, ?_, same.symm⟩
    rw [h2]
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_right _ hm))))
  · obtain ⟨m, hm, same⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en h
    exact ⟨m, by rw [h2]; exact List.mem_append_right _ hm, same.symm⟩

/-- Each actual coloured route entry is an original WordIndex generator.
The source head's launch output is retained; the prospective LU is absent. -/
theorem route_mem (p : Parity) (j : Pass) (mu : Mode)
    (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR) (hen : en ∈ actualE) :
    copyRouteTile p j mu en ∈ Tile.Construction.Passes.Lift.CopyFamily.copyFamily.stock := by
  obtain ⟨m, hm, same⟩ := route_witness en hen
  let m' := Tile.Construction.Passes.Lift.Lift1J.relabelMove
      (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
      (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu)) m
  have member : m' ∈ copyRef p j mu := by
    rw [Tile.Construction.Passes.Lift.PaintLiftStock.copyRef,
        Tile.Construction.Passes.Lift.PaintLiftStock.sourceBits_one,
      Tile.Construction.Passes.Lift.PaintLiftCopy.copy_pass_eq p j mu [true, false] (by simp)]
    exact List.mem_append_right _ (List.mem_map_of_mem hm)
  have result := reference_mem p j mu m' member
  simpa only [m', Tile.Construction.Passes.Lift.Lift1J.relabelMove, copyRouteTile, same] using
      result


/-- Source decomposition of the actual emitted route, without the prospective
one-face LU included in allE for checking outputs. -/
theorem routeR_actual (n : Nat) (m : Tile.Construction.Passes.Lift.Lift1RouteJ.MoveR)
    (hm : m ∈ Tile.Construction.Passes.Lift.Lift1RouteJ.routeR n) :
    ∃ en ∈ actualE, en.t = m.2 := by
  have sT : ∀ en ∈ Tile.Construction.Passes.Lift.Lift1RouteJ.eT, en ∈ actualE := by
    intros; simp only [actualE, List.mem_append]; tauto
  have sLt : ∀ en ∈ Tile.Construction.Passes.Lift.Lift1RouteJ.eLo true, en ∈ actualE := by
    intros; simp only [actualE, List.mem_append]; tauto
  have sLf : ∀ en ∈ Tile.Construction.Passes.Lift.Lift1RouteJ.eLo false, en ∈ actualE := by
    intros; simp only [actualE, List.mem_append]; tauto
  have sW : ∀ en ∈ Tile.Construction.Passes.Lift.Lift1RouteJ.eW, en ∈ actualE := by
    intros; simp only [actualE, List.mem_append]; tauto
  have sH : ∀ en ∈ Tile.Construction.Passes.Lift.Lift1RouteJ.eH, en ∈ actualE := by
    intros; simp only [actualE, List.mem_append]; tauto
  simp only [Tile.Construction.Passes.Lift.Lift1RouteJ.routeR, List.mem_append, List.mem_map,
      List.mem_flatMap] at hm
  rcases hm with (⟨m0, hm0, rfl⟩ | ⟨i, -, m0, hm0, rfl⟩) | hm
  · obtain ⟨en, hen, he⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_tiles _ _ m0 hm0
    exact ⟨en, sT en hen, he⟩
  · rw [Tile.Construction.Passes.Lift.Lft1RouteOrient.txR_snd]
    rcases hm0 with hm0 | hm0
    · cases hf : decide (i + 1 = n)
      · rw [hf] at hm0
        obtain ⟨en, hen, he⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_tiles _ _ m0
            hm0
        exact ⟨en, sLf en hen, he⟩
      · rw [hf] at hm0
        obtain ⟨en, hen, he⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_tiles _ _ m0
            hm0
        exact ⟨en, sLt en hen, he⟩
    · obtain ⟨en, hen, he⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_tiles _ _ m0
        hm0
      exact ⟨en, sW en hen, he⟩
  · obtain ⟨en, hen, he⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_tiles _ _ m hm
    exact ⟨en, sH en hen, he⟩

/-- The original LIFT1 route-family image has an emitted-block witness. -/
theorem lift_route_cases (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.Lft1Shear.shearedRouteFamily.stock) :
    ∃ p k en, en ∈ actualE ∧ t = Tile.Construction.Passes.Lift.Lft1RouteOrient.rTile p k en := by
  obtain ⟨⟨x,j⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  have key : ∀ m ∈ Tile.Construction.Passes.Lift.Lft1Shear.shearedRoutePiece x.1 x.2.1 x.2.2,
      ∃ en ∈ actualE, m.2 = Tile.Construction.Passes.Lift.Lft1RouteOrient.rTile x.1 x.2.1 en := by
    intro m hm
    have routeEq : Tile.Construction.Passes.Lift.Lft1Shear.shearedRoutePiece x.1 x.2.1 x.2.2 =
        (Tile.Construction.Passes.Lift.Lift1RouteJ.routeR (x.2.2.val + 1)).map
          (Tile.Construction.Passes.Lift.Lift1J.relabelMove
              (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR x.1 x.2.1)) :=
      Tile.Construction.Passes.Lift.Lift1RouteJ.shearedRoute_eq x.1 x.2.1 (x.2.2.val + 1) (by omega)
    rw [routeEq] at hm
    obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
    obtain ⟨en, hen, he⟩ := routeR_actual _ m0 hm0
    exact ⟨en, hen, by simp only [Tile.Construction.Passes.Lift.Lift1J.relabelMove,
        Tile.Construction.Passes.Lift.Lft1RouteOrient.rTile, he]⟩
  obtain ⟨en,hen,he⟩ := key _ (List.getElem_mem j.isLt)
  exact ⟨x.1,x.2.1,en,hen,he⟩

private theorem lift_route_move_mem (p : Parity) (k :
    Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (n : Fin 5) (m : Tile.Construction.Passes.Lift.Lift1J.SMove)
    (member : m ∈ Tile.Construction.Passes.Lift.Lft1Shear.shearedRoutePiece p k n) :
    m.2 ∈ Tile.Construction.Passes.Lift.Lft1Shear.shearedRouteFamily.stock := by
  obtain ⟨i, hi, eq⟩ := List.getElem_of_mem member
  apply Tile.Construction.Family.Family.mem_stock.mpr
  refine ⟨⟨(p,k,n),⟨i,hi⟩⟩, ?_⟩
  change ((Tile.Construction.Passes.Lift.Lft1Shear.shearedRoutePiece p k n)[i]'hi).2 = _
  exact congrArg Prod.snd eq

/-- Conversely, every emitted route entry is in the installed original LIFT1
route family, witnessed by the original two-column route. -/
theorem lift_route_mem (p : Parity) (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR) (hen : en ∈ actualE) :
    Tile.Construction.Passes.Lift.Lft1RouteOrient.rTile p k en ∈
        Tile.Construction.Passes.Lift.Lft1Shear.shearedRouteFamily.stock := by
  obtain ⟨m, hm, same⟩ := route_witness en hen
  have routeEq : Tile.Construction.Passes.Lift.Lft1Shear.shearedRoutePiece p k ⟨1, by decide⟩ =
      (Tile.Construction.Passes.Lift.Lift1RouteJ.routeR 2).map
          (Tile.Construction.Passes.Lift.Lift1J.relabelMove
          (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k)) :=
    Tile.Construction.Passes.Lift.Lift1RouteJ.shearedRoute_eq p k 2 (by decide)
  have member : Tile.Construction.Passes.Lift.Lift1J.relabelMove
      (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k) m ∈
      Tile.Construction.Passes.Lift.Lft1Shear.shearedRoutePiece p k ⟨1, by decide⟩ := by
    rw [routeEq]
    exact List.mem_map_of_mem hm
  have result := lift_route_move_mem p k _ _ member
  simpa only [Tile.Construction.Passes.Lift.Lift1J.relabelMove,
      Tile.Construction.Passes.Lift.Lft1RouteOrient.rTile, same] using result

/-- COPY source cases retain the actual WordIndex generator and its original
sourceBits word; no standalone station/route-family surrogate is used. -/
theorem copy_cases (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.CopyFamily.copyFamily.stock) :
    (∃ p j mu b en, en ∈ ents p b b ∧ t = copyStationTile p j mu b en) ∨
    (∃ p j mu en, en ∈ actualE ∧ t = copyRouteTile p j mu en) := by
  obtain ⟨⟨⟨p,j,mu,n,u,v⟩,i⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  have key : ∀ m ∈ Tile.Construction.Passes.Lift.CopyFamily.shearedPass p j mu
      (Tile.Construction.Passes.Lift.CopyFamily.sourceBits n u v),
      (∃ b en, en ∈ ents p b b ∧ m.2 = copyStationTile p j mu b en) ∨
      (∃ en ∈ actualE, m.2 = copyRouteTile p j mu en) := by
    intro m hm
    rw [Tile.Construction.Passes.Lift.PaintLiftCopy.copy_pass_eq p j mu _
      (Tile.Construction.Passes.Lift.LftCopyGrammar.sourceBits_ne_nil n u v)] at hm
    rcases List.mem_append.mp hm with hs | hr
    · exact Or.inl (Tile.Construction.Passes.Lift.LftCopyGrammar.station_word_cases p j mu _ 0 m hs)
    · obtain ⟨m0,hm0,rfl⟩ := List.mem_map.mp hr
      obtain ⟨en,hen,he⟩ := routeR_actual _ m0 hm0
      exact Or.inr ⟨en,hen,by simp only [Tile.Construction.Passes.Lift.Lift1J.relabelMove,
          copyRouteTile,he]⟩
  dsimp only [Tile.Construction.Passes.Lift.CopyFamily.copyFamily]
  rw [List.getD_eq_getElem _ _ i.isLt]
  rcases key _ (List.getElem_mem i.isLt) with ⟨b,en,hen,he⟩ | ⟨en,hen,he⟩
  · exact Or.inl ⟨p,j,mu,b,en,hen,he⟩
  · exact Or.inr ⟨p,j,mu,en,hen,he⟩

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership
namespace Tile.Construction.Passes.Lift.LftCopyReceiver
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace StationFace_unpaint
  StationFace_canon copyStationTile copyRouteTile)
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)


end Tile.Construction.Passes.Lift.LftCopyReceiver
namespace Tile.Construction.Passes.Lift.LftCopyReceiver.NativeReflection
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace StationFace_unpaint
  StationFace_canon copyStationTile copyRouteTile)
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)
open Tile.Construction.Family.FOrientCore (OrientedBy mono)
open Tile.Construction.Travel.TrvStationOrient (rot)
open Tile.Construction.Passes.Lift.LftCopyGrammar (RecvLft recvLft_functional recvLft_safe)

private theorem station_input (p : Parity) (b : Bool) (en : Ent)
    (hen : en ∈ ents p b b) : en.t en.ind = some (inLab en) :=
  Tile.Construction.Passes.Lift.Lift1J.inFace_some ((Tile.Construction.Passes.Lift.Lift1J.allShapes
      p b b).ent en hen).1

private theorem station_face (p : Parity) (b : Bool) (en : Ent)
    (hen : en ∈ ents p b b) : StationFace p b (tag p identityState b (inLab en)) :=
  ⟨en, hen, en.ind, by simp only [relabel, station_input p b en hen, Option.map_some]⟩

private theorem station_recv (p : Parity) (b : Bool) (en : Ent)
    (hen : en ∈ ents p b b) :
    Tile.Construction.Passes.Lift.Lift1J.recvTile (tag p identityState b (inLab en)) =
      some (relabel (tag p identityState b) en.t) ∧
      Tile.Construction.Passes.Lift.Lift1J.dirG (tag p identityState b (inLab en)) = en.ind := by
  apply Tile.Construction.Passes.Lift.Lift1J.recv_in p identityState b
      (Tile.Construction.Passes.Lift.Lift1J.allShapes p b _)
  simpa only [Tile.Construction.Passes.Lift.CopyFamily.identity_written] using hen

/-- Full coloured source-tile recovery between two actual COPY stations,
with independent frames. Equality of input spellings retains both colours. -/
theorem copy_station
    (p p' : Parity) (j j' : Pass) (mu mu' b b' : Bool)
    (en en' : Ent) (hen : en ∈ ents p b b) (hen' : en' ∈ ents p' b' b')
    (f f' : Fin 4)
    (face : Tile.Construction.Frames.Frozen.tile f' (copyStationTile p' j' mu' b' en')
        (rot f en.ind) =
      some (Tile.Construction.Frames.Frozen.label f (spellG2 j mu
          (tag p identityState b (inLab en))))) :
    f' = f ∧ j = j' ∧ mu = mu' ∧
      Tile.Construction.Frames.Frozen.tile f' (copyStationTile p' j' mu' b' en') =
        Tile.Construction.Frames.Frozen.tile f (copyStationTile p j mu b en) := by
  have query : RecvLft (spellG2 j mu (tag p identityState b (inLab en))) en.ind :=
    Or.inr (Or.inl ⟨p, j, mu, b, _, station_face p b en hen, rfl,
      (station_recv p b en hen).2⟩)
  have oriented : OrientedBy RecvLft (copyStationTile p' j' mu' b' en') en'.ind :=
    mono (fun _ _ h => Or.inr h) (Tile.Construction.Passes.Lift.LftCopyGrammar.station_oriented p'
        j' mu' b' en' hen')
  obtain ⟨sameF, _, incoming⟩ := Tile.Construction.Travel.TrvStationInverse.input_from_query
    recvLft_functional recvLft_safe oriented _ en.ind query f f' face
  have labelEq : spellG2 j mu (tag p identityState b (inLab en)) =
      spellG2 j' mu' (tag p' identityState b' (inLab en')) := by
    apply Option.some.inj
    simpa only [copyStationTile, relabel, station_input p' b' en' hen',
      Option.map_some] using incoming.symm
  obtain ⟨sameJ, sameM, sameG⟩ := Colour.station_inj
    (station_face p b en hen) (station_face p' b' en' hen') labelEq
  have tiles := congrArg Tile.Construction.Passes.Lift.Lift1J.recvTile sameG
  rw [(station_recv p b en hen).1, (station_recv p' b' en' hen').1] at tiles
  have native := Option.some.inj tiles
  refine ⟨sameF, sameJ, sameM, ?_⟩
  subst f'
  subst j'
  subst mu'
  apply congrArg (Tile.Construction.Frames.Frozen.tile f)
  exact congrArg (relabel (spellG2 j mu)) native.symm

private theorem actual_sub_all : ∀ en ∈ SourceMembership.actualE, en ∈
    Tile.Construction.Passes.Lift.Lift1RouteJ.allE := by
  intro en member
  have eq : Tile.Construction.Passes.Lift.Lift1RouteJ.allE = SourceMembership.actualE ++
      [Tile.Construction.Passes.Lift.Lift1RouteJ.luE] := by
    simp only [Tile.Construction.Passes.Lift.Lift1RouteJ.allE, SourceMembership.actualE,
        List.append_assoc]
  rw [eq]
  exact List.mem_append_left _ member

private theorem actual_no_launch (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
    (hen : en ∈ SourceMembership.actualE) : Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR
        en ≠ .launch := by
  have nd := Tile.Construction.Passes.Lift.Lift1RouteJ.nodup_all
  have eq : Tile.Construction.Passes.Lift.Lift1RouteJ.allE = SourceMembership.actualE ++
      [Tile.Construction.Passes.Lift.Lift1RouteJ.luE] := by
    simp only [Tile.Construction.Passes.Lift.Lift1RouteJ.allE, SourceMembership.actualE,
        List.append_assoc]
  rw [eq, List.map_append, List.map_singleton] at nd
  intro same
  have separate := (List.nodup_append.mp nd).2.2
  exact separate _ (List.mem_map_of_mem hen) _ (List.mem_singleton_self _)
    (by change Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en = .launch; exact same)

private theorem route_face (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
    (hen : en ∈ Tile.Construction.Passes.Lift.Lift1RouteJ.allE) :
    Tile.Construction.Passes.Lift.LftCopyGrammar.RouteFace
        (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en) :=
  ⟨en, hen, en.ind, Tile.Construction.Passes.Lift.Lift1RouteJ.inFaceR en
      (Tile.Construction.Passes.Lift.Lift1RouteJ.faces_all en hen).1⟩

/-- Full coloured recovery between original emitted route entries.
The original unique-input proof discharges launch exclusion internally. -/
theorem copy_route
    (p p' : Parity) (j j' : Pass) (mu mu' : Mode)
    (en en' : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
    (hen : en ∈ SourceMembership.actualE) (hen' : en' ∈ SourceMembership.actualE)
    (f f' : Fin 4)
    (face : Tile.Construction.Frames.Frozen.tile f' (copyRouteTile p' j' mu' en') (rot f en.ind) =
      some
          (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
          (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu)
        (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en)))) :
    f' = f ∧ p = p' ∧ j = j' ∧ mu = mu' ∧
      Tile.Construction.Frames.Frozen.tile f' (copyRouteTile p' j' mu' en') =
        Tile.Construction.Frames.Frozen.tile f (copyRouteTile p j mu en) := by
  have he := actual_sub_all en hen
  have he' := actual_sub_all en' hen'
  have query : RecvLft (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
      (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu)
      (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en)) en.ind :=
    Or.inr (Or.inr ⟨p, j, mu, _, route_face en he, rfl,
      (Tile.Construction.Passes.Lift.Lift1RouteJ.recvR_in p .D en he).2⟩)
  have oriented : OrientedBy RecvLft (copyRouteTile p' j' mu' en') en'.ind :=
    mono (fun _ _ h => Or.inr h) (Tile.Construction.Passes.Lift.LftCopyGrammar.route_oriented p' j'
        mu' en' he')
  obtain ⟨sameF, _, incoming⟩ := Tile.Construction.Travel.TrvStationInverse.input_from_query
    recvLft_functional recvLft_safe oriented _ en.ind query f f' face
  have labelEq : Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
      (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu)
      (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en) =
      Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
          (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p' j' mu')
          (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en') := by
    apply Option.some.inj
    simpa only [copyRouteTile, relabel,
      Tile.Construction.Passes.Lift.Lift1RouteJ.inFaceR en'
          (Tile.Construction.Passes.Lift.Lift1RouteJ.faces_all en' he').1,
          Option.map_some] using incoming.symm
  obtain ⟨sameP, sameJ, sameM, sameL⟩ := Colour.route_inj
    (route_face en he) (route_face en' he') (actual_no_launch en hen)
    (actual_no_launch en' hen') labelEq
  refine ⟨sameF, sameP, sameJ, sameM, ?_⟩
  subst f'
  subst p'
  subst j'
  subst mu'
  have tagged := congrArg (fun l => Tile.Construction.Passes.Lift.Lift1RouteJ.recvR
      (Tile.Construction.Passes.Lift.Lift1RouteJ.tagR p .D l)) sameL
  rw [(Tile.Construction.Passes.Lift.Lift1RouteJ.recvR_in p .D en he).1,
    (Tile.Construction.Passes.Lift.Lift1RouteJ.recvR_in p .D en' he').1] at tagged
  have native : en.t = en'.t := by
    apply GlueLift.liftTile_injective (Tile.Construction.Passes.Lift.Lift1RouteJ.tagR p .D)
        (fun a b h => ?_)
      (Option.some.inj tagged)
    exact congrArg (fun x => x.2.2) h
  apply congrArg (Tile.Construction.Frames.Frozen.tile f)
  exact congrArg (relabel (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
      (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu))) native.symm


/-- Original unpainted station recovery retains every original LIFT1 state
and transition context, while quotienting only labels normalized by tag. -/
theorem lift_station
    (p p' : Parity) (s s' : Tile.Construction.Passes.Lift.Lft1Control.State) (b b' : Bool)
    (en en' : Ent) (hen : en ∈ ents p b (Tile.Construction.Passes.Lift.Lft1Control.written s b))
    (hen' : en' ∈ ents p' b' (Tile.Construction.Passes.Lift.Lft1Control.written s' b'))
    (f f' : Fin 4)
    (face :
        Tile.Construction.Frames.Frozen.tile f'
        (Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p' s' b' en')
      (rot f en.ind) = some (Tile.Construction.Frames.Frozen.label f
          (spellG (tag p s b (inLab en))))) :
    f' = f ∧
        Tile.Construction.Frames.Frozen.tile f'
        (Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p' s' b' en') =
      Tile.Construction.Frames.Frozen.tile f
          (Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p s b en) := by
  have input : en.t en.ind = some (inLab en) :=
    Tile.Construction.Passes.Lift.Lift1J.inFace_some
        ((Tile.Construction.Passes.Lift.Lift1J.allShapes p b _).ent en hen).1
  have input' : en'.t en'.ind = some (inLab en') :=
    Tile.Construction.Passes.Lift.Lift1J.inFace_some
        ((Tile.Construction.Passes.Lift.Lift1J.allShapes p' b' _).ent en' hen').1
  have c := Tile.Construction.Passes.Lift.Lft1StationOrient.face_canon p s b en hen en.ind
      (tag p s b (inLab en))
    (by simp only [relabel, input, Option.map_some])
  have c' := Tile.Construction.Passes.Lift.Lft1StationOrient.face_canon p' s' b' en' hen' en'.ind
      (tag p' s' b' (inLab en'))
    (by simp only [relabel, input', Option.map_some])
  have queryRecv := Tile.Construction.Passes.Lift.Lift1J.recv_in p s b
      (Tile.Construction.Passes.Lift.Lift1J.allShapes p b _) en hen
  have candidateRecv := Tile.Construction.Passes.Lift.Lift1J.recv_in p' s' b'
      (Tile.Construction.Passes.Lift.Lift1J.allShapes p' b' _) en' hen'
  have query : Tile.Construction.Passes.Lift.Lft1LabelDir.RecvL (spellG (tag p s b (inLab en)))
      en.ind :=
    Or.inl ⟨_, c, rfl, queryRecv.2⟩
  obtain ⟨sameF, _, incoming⟩ := Tile.Construction.Travel.TrvStationInverse.input_from_query
    Tile.Construction.Passes.Lift.Lft1ComponentOrient.recvL_fun
        Tile.Construction.Passes.Lift.Lft1ComponentOrient.recvL_safe
    (Tile.Construction.Passes.Lift.Lft1ComponentOrient.station_oriented p' s' b' en' hen') _ en.ind
        query f f' face
  have labels : spellG (tag p s b (inLab en)) = spellG (tag p' s' b' (inLab en')) := by
    apply Option.some.inj
    simpa only [Tile.Construction.Passes.Lift.Lft1StationOrient.strTile_eq, relabel, input',
        Option.map_some] using incoming.symm
  have sameG := Tile.Construction.Passes.Delay.SpellFaithful2.spellG_inj
      Tile.Construction.Family.FStationCodebook.liftName
    Tile.Construction.Family.FStationCodebook.liftFinal _ _ c c' labels
  have tiles := congrArg Tile.Construction.Passes.Lift.Lift1J.recvTile sameG
  rw [queryRecv.1, candidateRecv.1] at tiles
  refine ⟨sameF, ?_⟩
  subst f'
  apply congrArg (Tile.Construction.Frames.Frozen.tile f)
  rw [Tile.Construction.Passes.Lift.Lft1StationOrient.strTile_eq,
      Tile.Construction.Passes.Lift.Lft1StationOrient.strTile_eq]
  exact congrArg (relabel spellG) (Option.some.inj tiles).symm

/-- Full original route recovery in independent frames, retaining the two
actual productive keys. The one-face prospective LU is outside actualE. -/
theorem lift_route (p p' : Parity) (k k' : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (en en' : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
    (hen : en ∈ SourceMembership.actualE) (hen' : en' ∈ SourceMembership.actualE)
    (f f' : Fin 4)
    (face :
        Tile.Construction.Frames.Frozen.tile f' (Tile.Construction.Passes.Lift.Lft1RouteOrient.rTile
        p' k' en') (rot f en.ind) =
      some
          (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR
          p k (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en)))) :
    f' = f ∧ p = p' ∧ k = k' ∧
      Tile.Construction.Frames.Frozen.tile f' (Tile.Construction.Passes.Lift.Lft1RouteOrient.rTile
          p' k' en') =
        Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Lift.Lft1RouteOrient.rTile
            p k en) := by
  have he := actual_sub_all en hen
  have he' := actual_sub_all en' hen'
  have shallow := Tile.Construction.Passes.Lift.LftCopyGrammar.RouteFace_shallow (route_face en he)
  have shallow' := Tile.Construction.Passes.Lift.LftCopyGrammar.RouteFace_shallow
      (route_face en' he')
  have query : Tile.Construction.Passes.Lift.Lft1LabelDir.RecvL
      (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k
      (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en))
      en.ind := Or.inr ⟨p, k, _, shallow, rfl, (Tile.Construction.Passes.Lift.Lift1RouteJ.recvR_in p
          k en he).2⟩
  obtain ⟨sameF, _, incoming⟩ := Tile.Construction.Travel.TrvStationInverse.input_from_query
    Tile.Construction.Passes.Lift.Lft1ComponentOrient.recvL_fun
        Tile.Construction.Passes.Lift.Lft1ComponentOrient.recvL_safe
    (Tile.Construction.Passes.Lift.Lft1ComponentOrient.route_oriented p' k' en' he') _ en.ind query
        f f' face
  have labels : Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k
      (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en) =
      Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p' k'
          (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en') := by
    apply Option.some.inj
    simpa only [Tile.Construction.Passes.Lift.Lft1RouteOrient.rTile, relabel,
      Tile.Construction.Passes.Lift.Lift1RouteJ.inFaceR en'
          (Tile.Construction.Passes.Lift.Lift1RouteJ.faces_all en' he').1,
          Option.map_some] using incoming.symm
  obtain ⟨sameP, sameK, sameL⟩ := Tile.Construction.Passes.Lift.SpellFaithful.spellR_inj p p' k k' _
      _ shallow shallow' labels
  refine ⟨sameF, sameP, sameK, ?_⟩
  subst f'
  subst p'
  subst k'
  have tagged := congrArg (fun l => Tile.Construction.Passes.Lift.Lift1RouteJ.recvR
      (Tile.Construction.Passes.Lift.Lift1RouteJ.tagR p k l)) sameL
  rw [(Tile.Construction.Passes.Lift.Lift1RouteJ.recvR_in p k en he).1,
      (Tile.Construction.Passes.Lift.Lift1RouteJ.recvR_in p k en' he').1] at tagged
  have native : en.t = en'.t := by
    apply GlueLift.liftTile_injective (Tile.Construction.Passes.Lift.Lift1RouteJ.tagR p k)
        (fun a b h => ?_) (Option.some.inj tagged)
    exact congrArg (fun x => x.2.2) h
  apply congrArg (Tile.Construction.Frames.Frozen.tile f)
  exact congrArg (relabel (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k)) native.symm

end Tile.Construction.Passes.Lift.LftCopyReceiver.NativeReflection
namespace Tile.Construction.Passes.Lift.LftCopyReceiver
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace StationFace_unpaint
  StationFace_canon copyStationTile copyRouteTile)
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)


end Tile.Construction.Passes.Lift.LftCopyReceiver
namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace StationFace_unpaint
  StationFace_canon copyStationTile copyRouteTile)
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

private def NoTilde (s : String) : Prop := '~' ∉ s.toList
private instance (s : String) : Decidable (NoTilde s) :=
    inferInstanceAs (Decidable ('~' ∉ s.toList))
private theorem app {s t : String} (hs : NoTilde s) (ht : NoTilde t) : NoTilde (s ++ t) := by
  simpa only [NoTilde, String.toList_append, List.mem_append, not_or] using And.intro hs ht
private theorem nat_field (n : Nat) : NoTilde (toString n) := by
  intro member
  exact (Tile.Construction.Passes.Lift.LftCopyGrammar.noHot_nat n '~' member).2.2 rfl
private theorem par_field (p : Parity) :
    NoTilde (Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell p) := by
  cases p <;> decide
private theorem bit_field (b : Bool) : NoTilde (Tile.Construction.Passes.Lift.Lft1Spelling.bitSpell
    b) := by
  cases b <;> decide
private theorem edge_field (e : Tile.Construction.Passes.Lift.Lft1Spelling.StoreEdge) :
    NoTilde (Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e) := by cases e <;> decide
private theorem final_field (k : Tile.Construction.Passes.Lift.Lft1Control.FinalKey) :
    NoTilde (Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey k) := by cases k <;> decide
private theorem key_field (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) :
    NoTilde (Tile.Construction.Passes.Lift.Lft1Route.routeKeyName k) := by cases k <;> decide
private theorem state_field (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    NoTilde (Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s) := by
  change NoTilde (Tile.Construction.Passes.Lift.Lft1Control.renderStateName
      (Tile.Construction.Passes.Lift.Lft1Control.stateName s))
  generalize Tile.Construction.Passes.Lift.Lft1Control.stateName s = name
  cases name with
  | q n => exact app (by decide) (nat_field n)
  | header => decide
  | final k => exact app (by decide) (final_field k)
private theorem tagged_field (p : Parity) (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    NoTilde (Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName p s) :=
  app (app (par_field p) (by decide)) (state_field s)
attribute [local irreducible] Tile.Construction.Passes.Lift.Lft1Control.sourceStateName
  Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName
      Tile.Construction.Passes.Lift.Lft1Spelling.transitionTuple

private theorem conditional {c : Prop} [Decidable c] {s t : String}
    (hs : NoTilde s) (ht : NoTilde t) : NoTilde (if c then s else t) := by split <;> assumption

private theorem transition_field (tr : Tile.Construction.Passes.Lift.Lft1Spelling.Transition) :
    NoTilde (Tile.Construction.Passes.Lift.Lft1Spelling.transitionTuple tr) := by
  unfold Tile.Construction.Passes.Lift.Lft1Spelling.transitionTuple
  exact app (app (app (app (app (app (app (app (par_field tr.parity)
    (by decide)) (tagged_field tr.parity tr.current)) (by decide))
    (bit_field tr.readBit)) (by decide)) (bit_field tr.writtenBit)) (by decide))
    (tagged_field tr.parity tr.next)

open Lean Elab Tactic Meta in
/-- Dispatch only on the original syntactic string constructor. In particular
append is never guessed for an atomic field or a literal. Every leaf is an
existing structural field theorem or a checked literal-character decision. -/
elab "lft_no_tilde" : tactic => do
  let rec solve (fuel : Nat) (goal : Lean.MVarId) : Lean.Elab.Tactic.TacticM Unit := do
    match fuel with
    | 0 => throwError "source string syntax depth"
    | fuel + 1 =>
      try
        goal.assumption
        return
      catch _ => pure ()
      let ty := (← instantiateMVars (← goal.getType)).consumeMData
      unless ty.isAppOfArity ``NoTilde 1 do
        throwError "expected source NoTilde goal"
      let s := ty.getAppArgs[0]!.consumeMData
      let head := s.getAppFn.constName?.getD Lean.Name.anonymous
      let proof := if head == ``String.append || head == ``HAppend.hAppend then some ``app
        else if head == ``ite then some ``conditional
        else if head == ``ToString.toString then some ``nat_field
        else if head == ``Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell then
                some ``par_field
        else if head == ``Tile.Construction.Passes.Lift.Lft1Spelling.bitSpell then some ``bit_field
        else if head == ``Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell then
                some ``edge_field
        else if head == ``Tile.Construction.Passes.Lift.Lft1Control.sourceStateName then
                some ``state_field
        else if head == ``Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName then
                some ``tagged_field
        else if head == ``Tile.Construction.Passes.Lift.Lft1Route.routeKeyName then some ``key_field
        else if head == ``Tile.Construction.Passes.Lift.Lft1Spelling.transitionTuple then
                some ``transition_field
        else none
      match proof with
      | some name =>
        let goals ← goal.apply (Lean.mkConst name)
        for child in goals do solve fuel child
      | none =>
        let .lit (.strVal _) := s | throwError "unsupported source string field: {s}"
        goal.assign (← Lean.Meta.mkDecideProof ty)
  solve 128 (← Lean.Elab.Tactic.getMainGoal)
  Lean.Elab.Tactic.replaceMainGoal []

private theorem north_field (g : Tile.Construction.Passes.Lift.Lft1Spelling.NorthPort) :
    NoTilde (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell g) := by
  cases g <;>
    dsimp only [Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell,
        Tile.Construction.Passes.Lift.Lft1Spelling.northBase]
  all_goals lft_no_tilde
private theorem guide_field (p : Parity) (s : Tile.Construction.Passes.Lift.Lft1Control.State)
    (g : Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort) :
        NoTilde (Tile.Construction.Passes.Lift.Lft1Spelling.guidePortSpell p s g) := by
  cases g <;> dsimp only
                  [Tile.Construction.Passes.Lift.Lft1Spelling.guidePortSpell] <;> lft_no_tilde
private theorem reset_field (p : Parity) (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    NoTilde (Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p s) := by
  have token : NoTilde (Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell s) := by
    unfold Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell
    cases h : Tile.Construction.Passes.Lift.Lft1Control.finalKey s with
    | none =>
      have prefix_free : NoTilde "dormant-" := by decide
      exact app prefix_free (state_field s)
    | some k => cases k <;> simp only [] <;> decide
  dsimp only [Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell]
  lft_no_tilde
private theorem shear_field (s : String) (n : Nat) (hs : NoTilde s) :
    NoTilde (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel s n) := by
  dsimp only [Tile.Construction.Passes.Lift.Lft1Shear.shearLabel]
  lft_no_tilde

private theorem old_station_no_tilde (g : GLab) (hg :
    Tile.Construction.Passes.Delay.SpellFaithful2.CanonB g = true) :
    NoTilde (spellG g) := by
  rcases Tile.Construction.Passes.Lift.Lft1LabelDir.station_class g hg with
    ⟨port, eq⟩ | ⟨p,s,port,eq⟩ | ⟨_,p,s,eq⟩ | ⟨port,n,eq⟩
  · rw [eq]; exact north_field port
  · rw [eq]; exact guide_field p s port
  · rw [eq]; exact reset_field p s
  · rw [eq]; exact shear_field _ _ (north_field port)

private theorem old_route_base (p : Parity) (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR) (notLaunch : l ≠ .launch) :
        NoTilde (Tile.Construction.Passes.Lift.Lift1RouteJ.baseR p k l) := by
  cases l
  case launch => exact (notLaunch rfl).elim
  all_goals
    dsimp only [Tile.Construction.Passes.Lift.Lift1RouteJ.baseR,
        Tile.Construction.Passes.Lift.Lft1Route.resetStart,
        Tile.Construction.Passes.Lift.Lft1Route.tailEdge,
      Tile.Construction.Passes.Lift.Lft1Route.tailFork,
          Tile.Construction.Passes.Lift.Lft1Route.lowerStart,
          Tile.Construction.Passes.Lift.Lft1Route.lowerEdge,
      Tile.Construction.Passes.Lift.Lft1Route.westIn,
          Tile.Construction.Passes.Lift.Lft1Route.westEdge,
          Tile.Construction.Passes.Lift.Lft1Route.westArrive,
      Tile.Construction.Passes.Lift.Lft1Route.upperStart,
          Tile.Construction.Passes.Lift.Lft1Route.headEdge,
      Tile.Construction.Passes.Lift.Lft1Route.routeLabel,
          Tile.Construction.Passes.Lift.Lft1Route.keyed,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4]
    lft_no_tilde

private theorem old_route_no_tilde (p : Parity) (k :
    Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
        (noLaunch : Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.NoLaunch l) :
    NoTilde (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k l) := by
  induction l
  case shear l n ih => exact shear_field _ n (ih noLaunch)
  case launch => exact noLaunch.elim
  case missing =>
    change NoTilde "<missing-crossing>"
    decide
  all_goals
    dsimp only [Tile.Construction.Passes.Lift.Lift1RouteJ.spellR,
        Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR]
    apply old_route_base
    intro eq
    cases eq

private theorem copy_has_tilde (j : Pass) (mu : Mode) (s : String) :
    '~' ∈ (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu s).toList := by
  dsimp only [Tile.Construction.Passes.Lift.CopyFamily.copySpell,
      Tile.Construction.Passes.Lift.CopyFamily.modeSpell]
  simp only [String.toList_append, List.mem_append]
  exact Or.inl (Or.inr (by simp))
private theorem shear_has_tilde (s : String) (n : Nat) (hs : '~' ∈ s.toList) :
    '~' ∈ (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel s n).toList := by
  dsimp only [Tile.Construction.Passes.Lift.Lft1Shear.shearLabel]
  simp only [String.toList_append, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr hs)))
private theorem copy_station_has_tilde (j : Pass) (mu : Mode) (g : GLab)
    (hg : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB g = true) : '~' ∈
        (spellG2 j mu g).toList := by
  cases g with
  | rdr p s l => exact copy_has_tilde j mu _
  | prv p s b l =>
    cases l <;> try (simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonB,
                        Tile.Construction.Passes.Delay.SpellFaithful2.privBase] at hg)
    case shear a n =>
      cases a <;> try (simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonB,
                          Tile.Construction.Passes.Delay.SpellFaithful2.privBase] at hg)
      all_goals exact shear_has_tilde _ n (copy_has_tilde j mu _)
    all_goals exact copy_has_tilde j mu _

private theorem copy_route_has_tilde (p : Parity) (j : Pass) (mu : Mode)
    (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
        (shallow : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l)
    (noLaunch : Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.NoLaunch l) :
    '~' ∈ (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
        (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu) l).toList := by
  induction l
  case launch => exact noLaunch.elim
  case missing => exact shallow.elim
  case shear a n ih =>
    have sa : Tile.Construction.Passes.Lift.SpellFaithful.Shallow a := by
      cases a <;> simp_all [Tile.Construction.Passes.Lift.SpellFaithful.Shallow,
          Tile.Construction.Passes.Lift.SpellFaithful.NotShear]
    exact shear_has_tilde _ n (ih sa noLaunch)
  all_goals
    change '~' ∈ (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu _).toList
    rw [Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase_ne _ _ _ _ (by intro h; cases h)]
    exact copy_has_tilde _ _ _

/-- Old source station labels and actual COPY station labels are disjoint.
All original semantic fields remain symbolic. -/
theorem old_copy_station_ne (g : GLab) (hg : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB
    g = true)
    (j : Pass) (mu : Mode) (g' : GLab) (hg' : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB
        g' = true) :
    spellG g ≠ spellG2 j mu g' := by
  intro eq
  exact old_station_no_tilde g hg (eq ▸ copy_station_has_tilde j mu g' hg')

/-- Original emitted LIFT1 route-input spellings cannot be painted COPY
station inputs. The actual route launch is deliberately not covered here. -/
theorem old_route_copy_station_ne (p : Parity) (k :
    Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
        (noLaunch : Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.NoLaunch l)
    (j : Pass) (mu : Mode) (g : GLab) (hg : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB g =
        true) :
    Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k l ≠ spellG2 j mu g := by
  intro eq
  exact old_route_no_tilde p k l noLaunch (eq ▸ copy_station_has_tilde j mu g hg)

/-- The same field distinction for COPY route inputs, with source-derived
nonlaunch support kept explicit internally. -/
theorem old_station_copy_route_ne (g : GLab) (hg :
    Tile.Construction.Passes.Delay.SpellFaithful2.CanonB g = true)
    (p : Parity) (j : Pass) (mu : Mode) (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
    (shallow : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l)
    (noLaunch : Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.NoLaunch l) :
    spellG g ≠ Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
        (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu) l := by
  intro eq
  exact old_station_no_tilde g hg (eq ▸ copy_route_has_tilde p j mu l shallow noLaunch)

theorem old_route_copy_route_ne
    (p q : Parity) (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
        (l m : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
    (noL : Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.NoLaunch l)
    (sm : Tile.Construction.Passes.Lift.SpellFaithful.Shallow m)
        (noM : Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.NoLaunch m)
    (j : Pass) (mu : Mode) :
    Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k l ≠
        Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
        (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase q j mu) m := by
  intro eq
  exact old_route_no_tilde p k l noL (eq ▸ copy_route_has_tilde q j mu m sm noM)


private theorem tag_eq_reset {p q : Parity} {s t : Tile.Construction.Passes.Lift.Lft1Control.State}
    {b : Bool} {l : LL} (h : tag p s b l = GLab.rdr q t .reset) : l = .reset := by
  cases l <;> simp_all [tag, Tile.Construction.Passes.Lift.Lift1J.tag']

private theorem query_canonical (p : Parity) (s : Tile.Construction.Passes.Lift.Lft1Control.State)
    (b : Bool)
    (en : Ent) (hen : en ∈ ents p b (Tile.Construction.Passes.Lift.Lft1Control.written s b)) :
    Tile.Construction.Passes.Delay.SpellFaithful2.CanonB (tag p s b (inLab en)) = true := by
  have input := Tile.Construction.Passes.Lift.Lift1J.inFace_some
      ((Tile.Construction.Passes.Lift.Lift1J.allShapes p b _).ent en hen).1
  exact Tile.Construction.Passes.Lift.Lft1StationOrient.face_canon p s b en hen en.ind _
    (by simp only [relabel, input, Option.map_some])

private theorem input_not_reset_head (p : Parity) (s :
    Tile.Construction.Passes.Lift.Lft1Control.State) (b : Bool)
    (en : Ent) (hen : en ∈ ents p b (Tile.Construction.Passes.Lift.Lft1Control.written s b)) :
    ¬ Tile.Construction.Travel.TrvLabelDir.Char7 'r' (spellG (tag p s b (inLab en))) := by
  intro resetHead
  have canonical := query_canonical p s b en hen
  rcases Tile.Construction.Passes.Lift.Lft1LabelDir.station_class _ canonical with
    ⟨port,eq⟩ | ⟨q,t,port,eq⟩ | ⟨_,q,t,eq⟩ | ⟨port,n,eq⟩
  · rw [eq] at resetHead
    exact (by decide : ('n' : Char) ≠ 'r')
      (Tile.Construction.Travel.TrvLabelDir.char7_eq
          (Tile.Construction.Passes.Lift.Lft1LabelDir.north_c7 port) resetHead)
  · rw [eq] at resetHead
    rcases Tile.Construction.Passes.Lift.Lft1LabelDir.guide_c7 q t port with hg | he
    · exact (by decide : ('g' : Char) ≠ 'r') (Tile.Construction.Travel.TrvLabelDir.char7_eq hg
        resetHead)
    · exact (by decide : ('e' : Char) ≠ 'r') (Tile.Construction.Travel.TrvLabelDir.char7_eq he
        resetHead)
  · have same := Tile.Construction.Passes.Delay.SpellFaithful2.spellG_inj
      Tile.Construction.Family.FStationCodebook.liftName
      Tile.Construction.Family.FStationCodebook.liftFinal _ (GLab.rdr q t .reset) canonical rfl eq
    have localReset := tag_eq_reset same
    have inputOK := ((Tile.Construction.Passes.Lift.Lift1J.allShapes p b _).ent en hen).1
    simp [Tile.Construction.Passes.Lift.Lift1J.inOK, localReset,
        Tile.Construction.Passes.Lift.Lift1J.isPriv] at inputOK
  · rw [eq] at resetHead
    exact (by decide : ('s' : Char) ≠ 'r')
      (Tile.Construction.Travel.TrvLabelDir.char7_eq
          (Tile.Construction.Passes.Lift.Lft1LabelDir.shear_c7 _ n) resetHead)

/-- Every actual station input is distinct from every shallow original
keyed-route label. Productive/dormant reset aliases are rejected by inOK,
not by assuming source activity or equality of predecessor states. -/
theorem station_route_ne
    (p q : Parity) (s : Tile.Construction.Passes.Lift.Lft1Control.State) (b : Bool)
    (en : Ent) (hen : en ∈ ents p b (Tile.Construction.Passes.Lift.Lft1Control.written s b))
    (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
        (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
    (shallow : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l) :
    spellG (tag p s b (inLab en)) ≠ Tile.Construction.Passes.Lift.Lift1RouteJ.spellR q k l := by
  intro eq
  have canonical := query_canonical p s b en hen
  have ending := Tile.Construction.Passes.Lift.Lft1LabelDir.station_endsBr _ canonical
  rcases Tile.Construction.Passes.Lift.Lft1LabelDir.route_class q k l shallow with
    notBr | ⟨reset,_⟩ | ⟨x,n,shear,inner⟩
  · rw [← eq] at notBr
    exact Tile.Construction.Travel.TrvLabelDir.not_endsBr_notBr ending notBr
  · have head := Tile.Construction.Passes.Lift.Lft1LabelDir.rst_c7 q k
    rw [← reset, ← eq] at head
    exact input_not_reset_head p s b en hen head
  · have routeS := Tile.Construction.Passes.Lift.Lft1LabelDir.shear_c7 x n
    rw [← shear, ← eq] at routeS
    rcases Tile.Construction.Passes.Lift.Lft1LabelDir.station_class _ canonical with
      ⟨port,shape⟩ | ⟨p',s',port,shape⟩ | ⟨_,p',s',shape⟩ | ⟨port,m,shape⟩
    · rw [shape] at routeS
      exact (by decide : ('n' : Char) ≠ 's')
        (Tile.Construction.Travel.TrvLabelDir.char7_eq
            (Tile.Construction.Passes.Lift.Lft1LabelDir.north_c7 port) routeS)
    · rw [shape] at routeS
      rcases Tile.Construction.Passes.Lift.Lft1LabelDir.guide_c7 p' s' port with hg | he
      · exact (by decide : ('g' : Char) ≠ 's') (Tile.Construction.Travel.TrvLabelDir.char7_eq hg
          routeS)
      · exact (by decide : ('e' : Char) ≠ 's') (Tile.Construction.Travel.TrvLabelDir.char7_eq he
          routeS)
    · rw [shape] at routeS
      exact (by decide : ('r' : Char) ≠ 's')
        (Tile.Construction.Travel.TrvLabelDir.char7_eq
            (Tile.Construction.Passes.Lift.Lft1LabelDir.reset_c7 p' s') routeS)
    · have sameInner := Tile.Construction.Passes.Lift.Lft1LabelDir.shear_split
        (shape.symm.trans (eq.trans shear))
      rcases inner with notBr | reset
      · rw [← sameInner] at notBr
        exact Tile.Construction.Travel.TrvLabelDir.not_endsBr_notBr
            (Tile.Construction.Passes.Lift.Lft1LabelDir.north_endsBr port) notBr
      · have north := Tile.Construction.Passes.Lift.Lft1LabelDir.north_c7 port
        rw [sameInner, reset] at north
        exact (by decide : ('n' : Char) ≠ 'r')
          (Tile.Construction.Travel.TrvLabelDir.char7_eq north
              (Tile.Construction.Passes.Lift.Lft1LabelDir.rst_c7 q k))

/-- Actual COPY station inputs and emitted route inputs are disjoint after
retaining all colour fields. The source supplies launch exclusion internally. -/
theorem copy_station_route_ne
    (p q : Parity) (j j' : Pass) (mu mu' b : Bool)
    (en : Ent) (hen : en ∈ ents p b b)
    (route : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
        (hr : route ∈ SourceMembership.actualE) :
    spellG2 j mu (tag p identityState b (inLab en)) ≠
      Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
          (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase q j' mu')
          (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR route) := by
  intro eq
  have all := NativeReflection.actual_sub_all route hr
  have face := NativeReflection.route_face route all
  have shallow := Tile.Construction.Passes.Lift.LftCopyGrammar.RouteFace_shallow face
  have notLaunch := NativeReflection.actual_no_launch route hr
  have bad : ∀ n, Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR route ≠ .shear .launch n := by
    intro n same
    exact Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain.RouteFace_not_shear_launch n
        (same ▸ face)
  have source := NativeReflection.station_face p b en hen
  have old := congrArg Tile.Construction.Passes.Lift.LftCopyGrammar.unpaint eq
  simp only [StationFace_unpaint j mu source,
    Tile.Construction.Passes.Lift.LftCopyGrammar.unpaint_route_nonlaunch q j' mu' _ shallow
        notLaunch bad] at old
  apply station_route_ne p q identityState b en _ .D _ shallow old
  simpa only [Tile.Construction.Passes.Lift.CopyFamily.identity_written] using hen

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation
namespace Tile.Construction.Passes.Lift.LftCopyReceiver
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace StationFace_unpaint
  StationFace_canon copyStationTile copyRouteTile)
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver
namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMarks
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace StationFace_unpaint
  StationFace_canon copyStationTile copyRouteTile)
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)
open Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord
open Tile.Construction.Passes.Lift.LftCopyGrammar

private theorem char_mem_paintWord {c : Char} {a : Atom} {w : List Atom}
    (ha : a ∈ w) (hc : c ∈ (atomSpell a).toList) :
    c ∈ (paintWord w).toList := by
  revert ha
  induction w with
  | nil => intro ha; cases ha
  | cons b w ih =>
    intro ha
    change c ∈ (atomSpell b ++ paintWord w).toList
    rw [String.toList_append, List.mem_append]
    rcases List.mem_cons.mp ha with hab | haw
    · subst b
      exact Or.inl hc
    · exact Or.inr (ih haw)

private theorem copyAtoms_marks (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    (w : List Piece) (hslot : Piece.state ∈ w ∨ Piece.key ∈ w) :
    'L' ∈ (paintWord (copyAtoms j mu w)).toList := by
  rcases hslot with hs | hk
  · apply char_mem_paintWord (a := Atom.state j)
    · change Atom.state j ∈ w.map (toAtom j) ++ [Atom.mode mu]
      exact List.mem_append.mpr (Or.inl (List.mem_map_of_mem hs))
    · simp [atomSpell, Tile.Construction.Passes.Lift.CopyFamily.passName, String.toList_append]
  · apply char_mem_paintWord (a := Atom.key j)
    · change Atom.key j ∈ w.map (toAtom j) ++ [Atom.mode mu]
      exact List.mem_append.mpr (Or.inl (List.mem_map_of_mem hk))
    · simp [atomSpell, Tile.Construction.Passes.Lift.CopyFamily.passKey, String.toList_append]

private theorem baseWord_slot (p : Tile.Construction.Passes.Delay.Control.Parity) (b : Bool)
    (l : Tile.Construction.Passes.Lift.Lift1J.LL) (hl :
        Tile.Construction.Passes.Delay.SpellFaithful2.okL l = true)
    (hs : ∀ a n, l ≠ .shear a n) :
    Piece.state ∈ baseWord p b l ∨ Piece.key ∈ baseWord p b l := by
  cases l with
  | shear a n => exact (hs a n rfl).elim
  | missing => simp [Tile.Construction.Passes.Delay.SpellFaithful2.okL] at hl
  | guide g => cases g <;> simp [baseWord]
  | _ => simp [baseWord, stateWord, transitionWord]

private theorem stationWord_marks (p : Tile.Construction.Passes.Delay.Control.Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
        (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (b : Bool)
    (l : Tile.Construction.Passes.Lift.Lift1J.LL) :
    Tile.Construction.Passes.Delay.SpellFaithful2.okL l = true →
      'L' ∈ (paintWord (stationWord p j mu b l)).toList := by
  induction l with
  | shear l n ih =>
    intro hl
    have hi : Tile.Construction.Passes.Delay.SpellFaithful2.okL l = true := by
      cases l <;>
        simp_all [Tile.Construction.Passes.Delay.SpellFaithful2.okL,
            Tile.Construction.Passes.Delay.SpellFaithful2.privBase]
    simpa only [stationWord, paint_shearWord] using
        Tile.Construction.Family.FReceivingCompat.lft_shear_hasL _ n (ih hi)
  | missing =>
    simp [Tile.Construction.Passes.Delay.SpellFaithful2.okL]
  | _ =>
    intro hl
    apply copyAtoms_marks
    apply baseWord_slot _ _ _ hl
    intro a n he
    cases he

private theorem StationFace_marks {p : Tile.Construction.Passes.Delay.Control.Parity} {b : Bool}
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
        (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    {gamma : Tile.Construction.Passes.Lift.Lift1J.GLab} (h : StationFace p b gamma) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lift1J.spellG2 j mu gamma).toList := by
  obtain ⟨en, hen, e, he⟩ := h
  change (en.t e).map (Tile.Construction.Passes.Lift.Lift1J.tag p
      Tile.Construction.Passes.Lift.CopyFamily.identityState b) =
    some gamma at he
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp he
  have h1 := List.all_eq_true.mp (Tile.Construction.Passes.Delay.SpellFaithful2.ents_okL p b b) en
      hen
  have h2 := List.all_eq_true.mp h1 e (Tile.Construction.Passes.Out.BtermLiftJ.mem_dirs e)
  rw [hl] at h2
  rw [Tile.Construction.Passes.Lift.Lift1J.spellG2_tag, ← paint_stationWord]
  exact stationWord_marks p j mu b l h2

private theorem routeBaseWord_slot (p : Tile.Construction.Passes.Delay.Control.Parity)
    (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
        (hl : Tile.Construction.Passes.Lift.SpellFaithful.NotShear l)
    (hne : l ≠ .launch) :
    Piece.state ∈ routeBaseWord p l ∨ Piece.key ∈ routeBaseWord p l := by
  cases l with
  | launch => exact (hne rfl).elim
  | shear a n => exact hl.elim
  | missing => exact hl.elim
  | _ => simp [routeBaseWord, keyedWord]

private theorem routeWord_marks (p : Tile.Construction.Passes.Delay.Control.Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
        (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR) :
    Tile.Construction.Passes.Lift.SpellFaithful.Shallow l → NoLaunch l →
      'L' ∈ (paintWord (routeWord p j mu l)).toList := by
  induction l with
  | launch =>
    intro _ hn
    exact hn.elim
  | missing =>
    intro hs _
    exact hs.elim
  | shear l n ih =>
    intro hs hn
    have hs' : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l :=
      Tile.Construction.Passes.Delay.SpellFaithful2.shallow_of_notShear hs
    simpa only [routeWord, paint_shearWord] using
        Tile.Construction.Family.FReceivingCompat.lft_shear_hasL _ n (ih hs' hn)
  | _ =>
    intro _ _
    apply copyAtoms_marks
    apply routeBaseWord_slot
    · trivial
    · intro he
      cases he

private theorem RouteFace_nonlaunch_marks (p : Tile.Construction.Passes.Delay.Control.Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
        (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR) (hl : RouteFace l) (hne : l ≠ .launch) :
    'L' ∈ (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
        (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu) l).toList := by
  rw [← paint_routeWord]
  apply routeWord_marks p j mu l (RouteFace_shallow hl)
  exact noLaunch_of_shallow l (RouteFace_shallow hl) hne
    (fun n he => RouteDomain.RouteFace_not_shear_launch n (he ▸ hl))

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMarks
namespace Tile.Construction.Passes.Lift.LftCopyReceiver
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace StationFace_unpaint
  StationFace_canon copyStationTile copyRouteTile)
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)


end Tile.Construction.Passes.Lift.LftCopyReceiver
namespace Tile.Construction.Passes.Lift.LftCopyReceiver.DlyMarks
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace StationFace_unpaint
  StationFace_canon copyStationTile copyRouteTile)
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

/-- Transport abstract character membership before substituting any source
state/token serializer. All four String arguments remain independent. -/
private theorem context_mem (c : Char) (pre mid post tail : String) (hm : c ∈ mid.toList) :
    c ∈ (pre ++ mid ++ post ++ tail).toList := by
  rw [String.toList_append,String.toList_append,String.toList_append]
  exact List.mem_append_left tail.toList (List.mem_append_left post.toList
    (List.mem_append_right pre.toList hm))

private theorem reset_mem (c : Char) (mu : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
        (token : Tile.Construction.Passes.Delay.Core.ResetToken)
    (hm : c ∈ (Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell token).toList) :
    c ∈ (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell mu p token).toList := by
  exact context_mem c
      ("c43-r1-reset-start[" ++ Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++ ",")
    (Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell token) "]~"
    (Tile.Construction.Passes.Delay.WestSpelling.modeSpell mu) hm


private theorem stateY (s : Tile.Construction.Passes.Delay.Control.DState) :
    'Y' ∈ (Tile.Construction.Passes.Delay.Control.stateName s).toList := by
  rcases s with ⟨s,hs⟩
  cases s <;> simp [Tile.Construction.Passes.Delay.Control.stateName,String.toList_append]

private theorem sourceY (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Passes.Delay.Control.DState) :
    'Y' ∈ (Tile.Construction.Passes.Delay.Control.sourceStateName p s).toList := by
  simp [Tile.Construction.Passes.Delay.Control.sourceStateName,String.toList_append,stateY]

private theorem transitionY (tr : Tile.Construction.Passes.Delay.Core.Transition) :
    'Y' ∈ (Tile.Construction.Passes.Delay.NorthSpelling.transitionTuple tr).toList := by
  simp [Tile.Construction.Passes.Delay.NorthSpelling.transitionTuple,String.toList_append,sourceY]

private theorem keyY (k : Tile.Construction.Passes.Delay.Control.DKey) :
    'Y' ∈ (Tile.Construction.Passes.Delay.WestSpelling.keySpell k).toList := by
  cases k <;> simp [Tile.Construction.Passes.Delay.WestSpelling.keySpell,String.toList_append]

private theorem northY (mu : Tile.Construction.Passes.Delay.Control.Mode)
    (port : Tile.Construction.Passes.Delay.Core.NorthPort) :
    'Y' ∈ (Tile.Construction.Passes.Delay.NorthSpelling.spell mu port).toList := by
  cases port <;> dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
    Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
        Tile.Construction.Passes.Delay.NorthSpelling.northBase]
  all_goals simp [String.toList_append,sourceY,transitionY]

private theorem guideY (mu : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Passes.Delay.Control.DState)
        (port : Tile.Construction.Passes.Delay.Core.GuidePort) :
    'Y' ∈ (Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell mu p s port).toList := by
  cases port <;> dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell]
  all_goals simp [String.toList_append,stateY]

private theorem resetMY (token : Tile.Construction.Passes.Delay.Core.ResetToken) :
    'M' ∈ (Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell token).toList ∨
      'Y' ∈ (Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell token).toList := by
  cases token with
  | live k => exact Or.inr (keyY k)
  | dormant s =>
    cases state : s.val with
    | idle phase =>
      simp [Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell,
          Tile.Construction.Passes.Delay.StateView.view,
        state,String.toList_append]
    | output phase first held seen =>
      cases seen <;> cases held <;>
        simp [Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell,
            Tile.Construction.Passes.Delay.StateView.view,
          state,String.toList_append]

/-- Every implemented non-gate original DELAY label carries its source
DLY field or the literal dormant fallback's M. No false all-label noM
or productive-reset restriction is used. -/
private theorem implementedMY (g : Tile.Construction.Passes.Delay.Core.Label)
    (implemented : Tile.Construction.Passes.Delay.FaceSupport.Implemented g)
    (notGate : ∀ mu p, g ≠ .gate mu p) :
    'M' ∈ (Tile.Construction.Passes.Delay.Spelling.spell g).toList ∨
      'Y' ∈ (Tile.Construction.Passes.Delay.Spelling.spell g).toList := by
  cases g with
  | north mu port => exact Or.inr (northY mu port)
  | guide mu p s port => exact Or.inr (guideY mu p s port)
  | excursion mu p k port => exact implemented.elim
  | resetStart mu p token =>
    exact (resetMY token).elim
      (fun hm => Or.inl (reset_mem 'M' mu p token hm))
      (fun hy => Or.inr (reset_mem 'Y' mu p token hy))

  | west g =>
    right
    simp [Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.WestSpelling.spell,
      String.toList_append,keyY]
  | route mu p k port =>
    right
    simp [Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.Spelling.routeSpell,
      String.toList_append,keyY]
  | gate mu p => exact (notGate mu p rfl).elim

private theorem frame_noMY (f : Fin 4) :
    'M' ∉ (Tile.Construction.Frames.Frozen.suffix f).toList ∧ 'Y' ∉
        (Tile.Construction.Frames.Frozen.suffix f).toList := by
  have digits (c : Char) (hc : c.isDigit ≠ true) : c ∉ (toString f.val).toList := by
    intro member
    exact hc (Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit f.val c
        (by simpa using member))
  unfold Tile.Construction.Frames.Frozen.suffix
  split
  · exact ⟨by decide,by decide⟩
  · constructor
    · simpa only [String.toList_append,List.mem_append,not_or] using
        And.intro (by decide : 'M' ∉ ("@F" : String).toList) (digits 'M' (by decide))
    · simpa only [String.toList_append,List.mem_append,not_or] using
        And.intro (by decide : 'Y' ∉ ("@F" : String).toList) (digits 'Y' (by decide))

private theorem frame_noL (f : Fin 4) : 'L' ∉ (Tile.Construction.Frames.Frozen.suffix
    f).toList := by
  have digits : 'L' ∉ (toString f.val).toList := by
    intro member
    have digit := Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit f.val 'L'
        (by simpa using member)
    contradiction
  unfold Tile.Construction.Frames.Frozen.suffix
  split
  · decide
  · simpa only [String.toList_append,List.mem_append,not_or] using
      And.intro (by decide : 'L' ∉ ("@F" : String).toList) digits

private theorem render_eq (s : String) (j : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render (s,j) =
        Tile.Construction.Frames.Frozen.label j s := by
  simp only [Tile.Construction.Family.F0DelayTagged.render,Tile.Construction.Frames.Frozen.label,
      Tile.Construction.Frames.Frozen.suffix]
  split <;> simp only [String.append_empty,String.append_assoc]

private theorem boundary_eq (g : Tile.Construction.Passes.Delay.Core.Label) (j : Fin 4)
    (notGate : ∀ mu p, g ≠ .gate mu p) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j =
      Tile.Construction.Frames.Frozen.label j (Tile.Construction.Passes.Delay.Spelling.spell
          g) := by
  cases g <;> (try exact (notGate _ _ rfl).elim)
  all_goals
    change Tile.Construction.Family.F0DelayTagged.render (_, (0 : Fin 4)+j) = _
    rw [zero_add,render_eq]
    rfl

private theorem gate_noL (mu : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (j : Fin 4) : 'L' ∉ (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
        (.gate mu p) j).toList := by
  rw [Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate,render_eq]
  have base : 'L' ∉ (Tile.Construction.Family.F0DelayTagged.gateBase mu p).toList := by
    rw [← Tile.Construction.Passes.Delay.DepositTravelBoundary.initial_lo3 mu p]
    exact Tile.Construction.Family.FReceivingCompat.trv_north_noL _
  simp only [Tile.Construction.Frames.Frozen.label,String.toList_append,List.mem_append,not_or]
  exact ⟨base,frame_noL _⟩

end Tile.Construction.Passes.Lift.LftCopyReceiver.DlyMarks
namespace Tile.Construction.Passes.Lift.LftCopyReceiver
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace StationFace_unpaint
  StationFace_canon copyStationTile copyRouteTile)
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver
namespace Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace StationFace_unpaint
  StationFace_canon copyStationTile copyRouteTile)
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
open Tile.Construction.Family.FOrientCore (OrientedBy)
open Tile.Construction.Travel.TrvStationOrient (rot)
open Tile.Construction.Passes.Lift.LftCopyGrammar (RecvLft recvLft_functional recvLft_safe)

/-- Internal witnesses are original source entries, not an additional field of
an occurrence or a proposed classification of arbitrary inventory tiles. -/
private inductive SourceInput where
  | liftStation (p : Parity) (s : Tile.Construction.Passes.Lift.Lft1Control.State) (b : Bool)
      (en : Ent) (hen : en ∈ ents p b (Tile.Construction.Passes.Lift.Lft1Control.written s b))
  | liftRoute (p : Parity) (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
      (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR) (hen : en ∈ SourceMembership.actualE)
  | copyStation (p : Parity) (j : Pass) (mu : Mode) (b : Bool)
      (en : Ent) (hen : en ∈ ents p b b)
  | copyRoute (p : Parity) (j : Pass) (mu : Mode)
      (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR) (hen : en ∈ SourceMembership.actualE)

private def SourceInput.tile : SourceInput → PhysicalTile 3 String
  | .liftStation p s b en _ => Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p s b en
  | .liftRoute p k en _ => Tile.Construction.Passes.Lift.Lft1RouteOrient.rTile p k en
  | .copyStation p j mu b en _ => copyStationTile p j mu b en
  | .copyRoute p j mu en _ => copyRouteTile p j mu en
private def SourceInput.label : SourceInput → String
  | .liftStation p s b en _ => spellG (tag p s b (inLab en))
  | .liftRoute p k en _ => Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k
                              (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en)
  | .copyStation p j mu b en _ => spellG2 j mu (tag p identityState b (inLab en))
  | .copyRoute p j mu en _ => Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
                                  (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu)
      (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en)
private def SourceInput.dir : SourceInput → Direction 3
  | .liftStation _ _ _ en _ => en.ind
  | .liftRoute _ _ en _ => en.ind
  | .copyStation _ _ _ _ en _ => en.ind
  | .copyRoute _ _ _ en _ => en.ind

private theorem SourceInput.input (a : SourceInput) : a.tile a.dir = some a.label := by
  cases a with
  | liftStation p s b en hen =>
    have hin := Tile.Construction.Passes.Lift.Lift1J.inFace_some
        ((Tile.Construction.Passes.Lift.Lift1J.allShapes p b _).ent en hen).1
    simp only [tile,dir,label,Tile.Construction.Passes.Lift.Lft1StationOrient.strTile_eq,relabel,
        hin,Option.map_some]
  | liftRoute p k en hen =>
    have hin := Tile.Construction.Passes.Lift.Lift1RouteJ.inFaceR en
      (Tile.Construction.Passes.Lift.Lift1RouteJ.faces_all en
          (NativeReflection.actual_sub_all en hen)).1
    simp only [tile,dir,label,Tile.Construction.Passes.Lift.Lft1RouteOrient.rTile,relabel,hin,
        Option.map_some]
  | copyStation p j mu b en hen =>
    simp only [tile,dir,label,copyStationTile,relabel,
      NativeReflection.station_input p b en hen,Option.map_some]
  | copyRoute p j mu en hen =>
    have hin := Tile.Construction.Passes.Lift.Lift1RouteJ.inFaceR en
      (Tile.Construction.Passes.Lift.Lift1RouteJ.faces_all en
          (NativeReflection.actual_sub_all en hen)).1
    simp only [tile,dir,label,copyRouteTile,relabel,hin,Option.map_some]

private theorem SourceInput.receiving (a : SourceInput) : RecvLft a.label a.dir := by
  cases a with
  | liftStation p s b en hen =>
    have hin := Tile.Construction.Passes.Lift.Lift1J.inFace_some
        ((Tile.Construction.Passes.Lift.Lift1J.allShapes p b _).ent en hen).1
    refine Or.inl (Or.inl ⟨_,⟨p,s,b,en,hen,en.ind,?_⟩,rfl,?_⟩)
    · simp only [relabel,hin,Option.map_some]
    · exact (Tile.Construction.Passes.Lift.Lift1J.recv_in p s b
        (Tile.Construction.Passes.Lift.Lift1J.allShapes p b _) en hen).2
  | liftRoute p k en hen =>
    have all := NativeReflection.actual_sub_all en hen
    exact Or.inl (Or.inr ⟨p,k,_,NativeReflection.route_face en all,rfl,
      (Tile.Construction.Passes.Lift.Lift1RouteJ.recvR_in p k en all).2⟩)
  | copyStation p j mu b en hen =>
    exact Or.inr (Or.inl ⟨p,j,mu,b,_,NativeReflection.station_face p b en hen,rfl,
      (NativeReflection.station_recv p b en hen).2⟩)
  | copyRoute p j mu en hen =>
    have all := NativeReflection.actual_sub_all en hen
    exact Or.inr (Or.inr ⟨p,j,mu,_,NativeReflection.route_face en all,rfl,
      (Tile.Construction.Passes.Lift.Lift1RouteJ.recvR_in p .D en all).2⟩)

private theorem SourceInput.member (a : SourceInput) :
    a.tile ∈ Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock := by
  cases a with
  | liftStation p s b en hen =>
    rw [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,
        Tile.Construction.Family.Family.stock_union]
    apply Finset.mem_union_left
    rw [Tile.Construction.Passes.Lift.Lft1Shear.lift1Family,
        Tile.Construction.Family.Family.stock_union]
    exact Finset.mem_union_left _
        (Tile.Construction.Passes.Lift.Lft1StationOrient.strTile_mem_station p s b en hen)
  | liftRoute p k en hen =>
    rw [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,
        Tile.Construction.Family.Family.stock_union]
    apply Finset.mem_union_left
    rw [Tile.Construction.Passes.Lift.Lft1Shear.lift1Family,
        Tile.Construction.Family.Family.stock_union]
    exact Finset.mem_union_right _ (SourceMembership.lift_route_mem p k en hen)
  | copyStation p j mu b en hen =>
    exact Tile.Construction.Passes.Lift.LftCopyGrammar.copy_mem_lft _
        (SourceMembership.station_mem p j mu b en hen)
  | copyRoute p j mu en hen =>
    exact Tile.Construction.Passes.Lift.LftCopyGrammar.copy_mem_lft _
        (SourceMembership.route_mem p j mu en hen)

private theorem SourceInput.of_member (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock) : ∃ a : SourceInput, t =
        a.tile := by
  rw [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,
      Tile.Construction.Family.Family.stock_union,Finset.mem_union] at ht
  rcases ht with hl | hc
  · rw [Tile.Construction.Passes.Lift.Lft1Shear.lift1Family,
      Tile.Construction.Family.Family.stock_union,Finset.mem_union] at hl
    rcases hl with hs | hr
    · obtain ⟨p,s,b,en,hen,he⟩ := Tile.Construction.Passes.Lift.Lft1StationOrient.mem_station_cases
        t hs
      exact ⟨.liftStation p s b en hen,he⟩
    · obtain ⟨p,k,en,hen,he⟩ := SourceMembership.lift_route_cases t hr
      exact ⟨.liftRoute p k en hen,he⟩
  · rcases SourceMembership.copy_cases t hc with ⟨p,j,mu,b,en,hen,he⟩ | ⟨p,j,mu,en,hen,he⟩
    · exact ⟨.copyStation p j mu b en hen,he⟩
    · exact ⟨.copyRoute p j mu en hen,he⟩

private theorem SourceInput.oriented (a : SourceInput) :
    OrientedBy RecvLft a.tile a.dir := by
  obtain ⟨i,oriented,_⟩ := Tile.Construction.Passes.Lift.LftCopyGrammar.lftFamily_oriented a.tile
      a.member
  by_cases same : a.dir = i
  · simpa only [same] using oriented
  · have outgoing := oriented.2 a.dir a.label a.input same
    have absurd := recvLft_functional a.label a.dir a.dir.opposite a.receiving outgoing
    exact (Direction.opposite_ne_self a.dir absurd.symm).elim

private theorem actual_shallow (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
    (hen : en ∈ SourceMembership.actualE) : Tile.Construction.Passes.Lift.SpellFaithful.Shallow
        (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en) :=
  Tile.Construction.Passes.Lift.LftCopyGrammar.RouteFace_shallow
    (NativeReflection.route_face en (NativeReflection.actual_sub_all en hen))

private theorem actual_noLaunch (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
    (hen : en ∈ SourceMembership.actualE) :
    Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.NoLaunch
        (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en) := by
  have face := NativeReflection.route_face en (NativeReflection.actual_sub_all en hen)
  exact Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.noLaunch_of_shallow _
      (actual_shallow en hen)
    (NativeReflection.actual_no_launch en hen)
    (fun n eq => Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain.RouteFace_not_shear_launch
        n (eq ▸ face))

private theorem copy_canonical (p : Parity) (b : Bool) (en : Ent)
    (hen : en ∈ ents p b b) :
    Tile.Construction.Passes.Delay.SpellFaithful2.CanonB (tag p identityState b (inLab en)) =
        true := by
  apply SourceSeparation.query_canonical p identityState b en
  simpa only [Tile.Construction.Passes.Lift.CopyFamily.identity_written] using hen

private theorem SourceInput.recover (q c : SourceInput) (f f' : Fin 4)
    (face : Tile.Construction.Frames.Frozen.tile f' c.tile (rot f q.dir) =
        some (Tile.Construction.Frames.Frozen.label f q.label)) :
    f' = f ∧ Tile.Construction.Frames.Frozen.tile f' c.tile =
        Tile.Construction.Frames.Frozen.tile f q.tile := by
  obtain ⟨sameFrame,_,incoming⟩ := Tile.Construction.Travel.TrvStationInverse.input_from_query
    recvLft_functional recvLft_safe c.oriented q.label q.dir q.receiving f f' face
  have labels : q.label = c.label := Option.some.inj (incoming.symm.trans c.input)
  cases q with
  | liftStation p s b en hen =>
    cases c with
    | liftStation pc sc bc ec hc =>
      exact NativeReflection.lift_station p pc s sc b bc en ec hen hc f f' face
    | liftRoute pc kc ec hc =>
      exact (SourceSeparation.station_route_ne p pc s b en hen kc
          (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR ec) (actual_shallow ec hc) labels).elim
    | copyStation pc jc mc bc ec hc =>
      exact (SourceSeparation.old_copy_station_ne (tag p s b (inLab en))
          (SourceSeparation.query_canonical p s b en hen) jc mc (tag pc identityState bc (inLab ec))
          (copy_canonical pc bc ec hc) labels).elim
    | copyRoute pc jc mc ec hc =>
      exact (SourceSeparation.old_station_copy_route_ne (tag p s b (inLab en))
          (SourceSeparation.query_canonical p s b en hen) pc jc mc
          (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR ec) (actual_shallow ec hc)
          (actual_noLaunch ec hc) labels).elim
  | liftRoute p k en hen =>
    cases c with
    | liftStation pc sc bc ec hc =>
      exact (SourceSeparation.station_route_ne pc p sc bc ec hc k
          (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en) (actual_shallow en hen)
          labels.symm).elim
    | liftRoute pc kc ec hc =>
      have h := NativeReflection.lift_route p pc k kc en ec hen hc f f' face
      exact ⟨h.1,h.2.2.2⟩
    | copyStation pc jc mc bc ec hc =>
      exact (SourceSeparation.old_route_copy_station_ne p k
          (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en) (actual_noLaunch en hen) jc mc
          (tag pc identityState bc (inLab ec)) (copy_canonical pc bc ec hc) labels).elim
    | copyRoute pc jc mc ec hc =>
      exact (SourceSeparation.old_route_copy_route_ne p pc k
          (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en)
          (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR ec) (actual_noLaunch en hen)
          (actual_shallow ec hc) (actual_noLaunch ec hc) jc mc labels).elim
  | copyStation p j mu b en hen =>
    cases c with
    | liftStation pc sc bc ec hc =>
      exact (SourceSeparation.old_copy_station_ne (tag pc sc bc (inLab ec))
          (SourceSeparation.query_canonical pc sc bc ec hc) j mu (tag p identityState b (inLab en))
          (copy_canonical p b en hen) labels.symm).elim
    | liftRoute pc kc ec hc =>
      exact (SourceSeparation.old_route_copy_station_ne pc kc
          (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR ec) (actual_noLaunch ec hc) j mu
          (tag p identityState b (inLab en)) (copy_canonical p b en hen) labels.symm).elim
    | copyStation pc jc mc bc ec hc =>
      have h := NativeReflection.copy_station p pc j jc mu mc b bc en ec hen hc f f' face
      exact ⟨h.1,h.2.2.2⟩
    | copyRoute pc jc mc ec hc =>
      exact (SourceSeparation.copy_station_route_ne p pc j jc mu mc b en hen ec hc labels).elim
  | copyRoute p j mu en hen =>
    cases c with
    | liftStation pc sc bc ec hc =>
      exact (SourceSeparation.old_station_copy_route_ne (tag pc sc bc (inLab ec))
          (SourceSeparation.query_canonical pc sc bc ec hc) p j mu
          (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en) (actual_shallow en hen)
          (actual_noLaunch en hen) labels.symm).elim
    | liftRoute pc kc ec hc =>
      exact (SourceSeparation.old_route_copy_route_ne pc p kc
          (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR ec)
          (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en) (actual_noLaunch ec hc)
          (actual_shallow en hen) (actual_noLaunch en hen) j mu labels.symm).elim
    | copyStation pc jc mc bc ec hc =>
      exact (SourceSeparation.copy_station_route_ne pc p jc j mc mu bc ec hc en hen
          labels.symm).elim
    | copyRoute pc jc mc ec hc =>
      have h := NativeReflection.copy_route p pc j jc mu mc en ec hen hc f f' face
      exact ⟨h.1,h.2.2.2.2⟩

private theorem native_fibre (q : SourceInput) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock) (f f' : Fin 4)
    (face : Tile.Construction.Frames.Frozen.tile f' t (rot f q.dir) =
        some (Tile.Construction.Frames.Frozen.label f q.label)) :
    f' = f ∧ Tile.Construction.Frames.Frozen.tile f' t =
        Tile.Construction.Frames.Frozen.tile f q.tile := by
  obtain ⟨c,rfl⟩ := SourceInput.of_member t ht
  exact SourceInput.recover q c f f' face

/-- The actual designated inputs carry their original LIFT state/key field.
The genuine produced reset and terminal launch aliases are not asserted to
have this property on all faces. -/
private theorem SourceInput.hasL (q : SourceInput) : 'L' ∈ q.label.toList := by
  cases q with
  | liftStation p s b en hen =>
    rcases Tile.Construction.Family.FReceivingCompat.lft_station_marker _
      (SourceSeparation.query_canonical p s b en hen) with marker | ⟨_,q,t,reset⟩
    · exact marker
    · have hr := Tile.Construction.Passes.Lift.Lft1LabelDir.reset_c7 q t
      rw [← reset] at hr
      exact (SourceSeparation.input_not_reset_head p s b en hen hr).elim
  | liftRoute p k en hen =>
    exact Tile.Construction.Family.FReceivingCompat.lft_route_hasL p k _ (actual_shallow en hen)
  | copyStation p j mu b en hen =>
    exact SourceMarks.StationFace_marks j mu (NativeReflection.station_face p b en hen)
  | copyRoute p j mu en hen =>
    exact SourceMarks.RouteFace_nonlaunch_marks p j mu _
      (NativeReflection.route_face en (NativeReflection.actual_sub_all en hen))
      (NativeReflection.actual_no_launch en hen)

private theorem SourceInput.noMY (q : SourceInput) :
    'M' ∉ q.label.toList ∧ 'Y' ∉ q.label.toList := by
  constructor
  · exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.receiving 'M' (Or.inl rfl) q.receiving
  · exact Tile.Construction.Passes.Tdm.CrossOrient.LftClean.receiving 'Y' (Or.inr rfl) q.receiving

private theorem SourceInput.not_tdm (q : SourceInput) (d : Direction 3)
    (h : Tile.Construction.Passes.Tdm.ComponentOrient.RecvTdm q.label d) : False := by
  rcases h with ⟨j,mu,g,hg,eq,_⟩ | ⟨j,mu,p,en,hen,eq,_⟩
  · exact q.noMY.1 (eq ▸ Tile.Construction.Passes.Tdm.CrossOrient.tdm_station_M j mu g hg)
  · rcases Tile.Construction.Passes.Tdm.CrossOrient.tdm_route_hit j mu p _
      (Tile.Construction.Passes.Tdn.RouteOrient.inLab_shallow en hen) with hm | hy
    · exact q.noMY.1 (eq ▸ hm)
    · exact q.noMY.2 (eq ▸ hy)

/-- The four genuine TRAVEL→TDM/DELAY launches are kept in the alternative,
not incorrectly classified as labels omitting L. -/
private theorem trv_noL_or_tdm {L : String} {d : Direction 3}
    (h : Tile.Construction.Travel.TrvLabelDir.RecvDir L d) :
    'L' ∉ L.toList ∨ ∃ e, Tile.Construction.Passes.Tdm.ComponentOrient.RecvTdm L e := by
  rcases h with ⟨g,hg,rfl,_⟩ | ⟨p,k,port,rfl,_⟩ | ⟨p,k,rfl,_⟩
  · exact Or.inl (Tile.Construction.Family.FReceivingCompat.trv_station_noL g hg)
  · by_cases launch : port = .launch
    · subst port
      change 'L' ∉ (Tile.Construction.Travel.TrvRoute.nextLaunch p k).toList ∨ _
      cases k with
      | contD | nextD =>
        exact Or.inl (Tile.Construction.Family.FReceivingCompat.trv_north_noL
          (.lo p.flip (Tile.Construction.Travel.TrvControl.initial .D) 3))
      | contT | nextT =>
        exact Or.inl (Tile.Construction.Family.FReceivingCompat.trv_north_noL
          (.lo p.flip (Tile.Construction.Travel.TrvControl.initial .T) 3))
      | delayD => exact Or.inr ⟨zm,Tile.Construction.Passes.Tdm.CrossOrient.trv_delay_launch
          p.flip .D⟩
      | delayT => exact Or.inr ⟨zm,Tile.Construction.Passes.Tdm.CrossOrient.trv_delay_launch
          p.flip .T⟩
      | tdmD => exact Or.inr ⟨zm,Tile.Construction.Passes.Tdm.CrossOrient.trv_tdm_launch p.flip .D⟩
      | tdmT => exact Or.inr ⟨zm,Tile.Construction.Passes.Tdm.CrossOrient.trv_tdm_launch p.flip .T⟩
      | tdn0 => exact Or.inl (Tile.Construction.Family.FReceivingCompat.trv_tdnLaunch_noL p.flip 1)
      | tdn1 => exact Or.inl (Tile.Construction.Family.FReceivingCompat.trv_tdnLaunch_noL p.flip 4)
      | tdn3 => exact Or.inl (Tile.Construction.Family.FReceivingCompat.trv_tdnLaunch_noL p.flip 10)
    · exact Or.inl (Tile.Construction.Family.FReceivingCompat.trv_port_noL p k port launch)
  · exact Or.inl (Tile.Construction.Family.FReceivingCompat.trv_routeReset_noL p k)

private theorem SourceInput.not_trv (q : SourceInput) (d : Direction 3)
    (h : Tile.Construction.Travel.TrvLabelDir.RecvDir q.label d) : False := by
  rcases trv_noL_or_tdm h with noL | ⟨e,hm⟩
  · exact noL q.hasL
  · exact q.not_tdm e hm

private theorem SourceInput.not_tdn (q : SourceInput) (d : Direction 3)
    (h : Tile.Construction.Passes.Tdn.ComponentOrient.RecvTdn q.label d) : False :=
  (Tile.Construction.Family.FReceivingCompat.recvTdn_avoids h).1 q.hasL

/-- Recover the native label of the *actual physical face*. No output face
is silently replaced by a designated input or by an existential direction. -/
private theorem SourceInput.label_from_face (q : SourceInput)
    {R : String → Direction 3 → Prop} (safe : Tile.Construction.Family.FOrientCore.Safe R)
    {t : PhysicalTile 3 String} {i : Direction 3} (oriented : OrientedBy R t i)
    (f f' : Fin 4)
    (face : Tile.Construction.Frames.Frozen.tile f' t (rot f q.dir) =
        some (Tile.Construction.Frames.Frozen.label f q.label)) :
    ∃ d, R q.label d := by
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  obtain ⟨a,ha,labels⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨_,same⟩ := Tile.Construction.Travel.TrvComponentOrient.frame_eq
    (Tile.Construction.Family.FOrientCore.oriented_fs safe oriented _ a ha)
    (recvLft_safe _ _ q.receiving) labels
  by_cases atInput : (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow f'.val)).symm (rot f q.dir) = i
  · rw [atInput,same] at ha
    exact ⟨i,oriented.1 q.label ha⟩
  · rw [same] at ha
    exact ⟨_,oriented.2 _ q.label ha atInput⟩

private theorem SourceInput.trv_ne (q : SourceInput)
    (t : PhysicalTile 3 String) (ht : t ∈ Tile.Construction.Travel.TrvFamily.trvFamily.stock)
        (f f' : Fin 4) :
    Tile.Construction.Frames.Frozen.tile f' t (rot f q.dir) ≠
        some (Tile.Construction.Frames.Frozen.label f q.label) := by
  intro face
  obtain ⟨i,oriented,_⟩ := Tile.Construction.Travel.TrvComponentOrient.trv_oriented t ht
  obtain ⟨d,hd⟩ := q.label_from_face Tile.Construction.Family.FOrientCore.trv_safe
    (Tile.Construction.Family.FOrientCore.of_trv oriented) f f' face
  exact q.not_trv d hd

private theorem SourceInput.tdn_ne (q : SourceInput)
    (t : PhysicalTile 3 String) (ht : t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock)
        (f f' : Fin 4) :
    Tile.Construction.Frames.Frozen.tile f' t (rot f q.dir) ≠
        some (Tile.Construction.Frames.Frozen.label f q.label) := by
  intro face
  obtain ⟨i,oriented,_⟩ := Tile.Construction.Passes.Tdn.ComponentOrient.tdn_oriented t ht
  obtain ⟨d,hd⟩ := q.label_from_face Tile.Construction.Passes.Tdn.ComponentOrient.recvTdn_safe
      oriented f f' face
  exact q.not_tdn d hd

private theorem SourceInput.tdm_ne (q : SourceInput)
    (t : PhysicalTile 3 String)
        (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock) (f f' : Fin 4) :
    Tile.Construction.Frames.Frozen.tile f' t (rot f q.dir) ≠
        some (Tile.Construction.Frames.Frozen.label f q.label) := by
  intro face
  obtain ⟨i,oriented,_⟩ := Tile.Construction.Passes.Tdm.ComponentOrient.tdm_oriented t ht
  obtain ⟨d,hd⟩ := q.label_from_face Tile.Construction.Passes.Tdm.ComponentOrient.recvTdm_safe
      oriented f f' face
  exact q.not_tdm d hd

private theorem SourceInput.framed_noMY (q : SourceInput) (f : Fin 4) :
    'M' ∉ (Tile.Construction.Frames.Frozen.label f q.label).toList ∧
      'Y' ∉ (Tile.Construction.Frames.Frozen.label f q.label).toList := by
  simp only [Tile.Construction.Frames.Frozen.label,String.toList_append,List.mem_append,not_or]
  exact ⟨⟨q.noMY.1,(DlyMarks.frame_noMY f).1⟩,
    ⟨q.noMY.2,(DlyMarks.frame_noMY f).2⟩⟩

private theorem SourceInput.dly_ne (q : SourceInput) (j : Fin 4)
    (t : PhysicalTile 3 String)
        (ht : t ∈ (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent j).stock)
    (f : Fin 4) : t (rot f q.dir) ≠ some (Tile.Construction.Frames.Frozen.label f q.label) := by
  obtain ⟨u,hu,rfl⟩ := (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent_mem j t).mp ht
  rw [Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face]
  intro face
  obtain ⟨g,hg,equal⟩ := Option.map_eq_some_iff.mp face
  have implemented := Tile.Construction.Passes.Delay.FaceSupport.source_implemented u hu _ g hg
  by_cases gate : ∃ mu p, g = .gate mu p
  · obtain ⟨mu,p,rfl⟩ := gate
    have noL := DlyMarks.gate_noL mu p j
    apply noL
    rw [equal,Tile.Construction.Frames.Frozen.label,String.toList_append]
    exact List.mem_append_left _ q.hasL
  · have notGate : ∀ mu p, g ≠ .gate mu p := by
      intro mu p same
      exact gate ⟨mu,p,same⟩
    have raw := DlyMarks.implementedMY g implemented notGate
    rw [DlyMarks.boundary_eq g j notGate] at equal
    have hit : 'M' ∈ (Tile.Construction.Frames.Frozen.label j
        (Tile.Construction.Passes.Delay.Spelling.spell g)).toList ∨
        'Y' ∈
            (Tile.Construction.Frames.Frozen.label j (Tile.Construction.Passes.Delay.Spelling.spell
            g)).toList := by
      simp only [Tile.Construction.Frames.Frozen.label,String.toList_append,List.mem_append]
      tauto
    rw [equal] at hit
    exact hit.elim (q.framed_noMY f).1 (q.framed_noMY f).2

private theorem plain_component_stock (F : Tile.Construction.Family.Family String) (j : Fin 4) :
    (((F.lift (Tile.Construction.Family.FrameAction.tag0 String)).frame
        (Tile.Construction.Family.FrameAction.standard String) j).lift
      Tile.Construction.Family.F0TaggedCore.render).stock =
          F.stock.image (Tile.Construction.Frames.Frozen.tile j) := by
  rw [Tile.Construction.Family.Family.stock_lift,Tile.Construction.Family.Family.stock_frame,
      Tile.Construction.Family.Family.stock_lift,Finset.image_image,Finset.image_image]
  apply Finset.image_congr
  intro t _
  exact Tile.Construction.Passes.Delay.DepositTravelBoundary.plain_frame_tile j t

/-- Complete actual F-family receiver projection. All five installed source
components are consumed. Actual DELAY gates keep their intrinsic frame tag;
actual TDM/DELAY and terminal COPY/TRV launch outputs are not deleted. -/
private theorem f_input_fibre (q : SourceInput) (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (Tile.Construction.Family.F0.family j).stock) (f : Fin 4)
    (face : t (rot f q.dir) = some (Tile.Construction.Frames.Frozen.label f q.label)) :
    t = Tile.Construction.Frames.Frozen.tile f q.tile := by
  rw [Tile.Construction.Passes.Delay.DepositOldBoundary.F_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with (((ht | ht) | ht) | ht) | ht
  · rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.component_stock] at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact (q.trv_ne u hu f j face).elim
  · exact (q.dly_ne j t ht f face).elim
  · change t ∈ (((Tile.Construction.Passes.Lift.CopyFamily.lftFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) j).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [plain_component_stock] at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact (native_fibre q u hu f j face).2
  · change t ∈ (((Tile.Construction.Passes.Tdm.PassFamily.componentFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) j).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [plain_component_stock] at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact (q.tdm_ne u hu f j face).elim
  · change t ∈ (((Tile.Construction.Family.F0Tdn.componentFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) j).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [plain_component_stock] at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact (q.tdn_ne u hu f j face).elim

/-- The framed input equation of an actual source entry. -/
private theorem SourceInput.framed_input (q : SourceInput) (f : Fin 4) :
    Tile.Construction.Frames.Frozen.tile f q.tile (rot f q.dir) =
        some (Tile.Construction.Frames.Frozen.label f q.label) := by
  rw [Tile.Construction.Frames.Frozen.tile_apply]
  simp only [rot,Equiv.symm_apply_apply,q.input,Option.map_some]

/-- The framed original query tile lies in the old stock, through the literal
`Fam.f` component injection and the lft arm of `F_stock`. -/
private theorem SourceInput.oldStock_framed (q : SourceInput) (f : Fin 4) :
    Tile.Construction.Frames.Frozen.tile f q.tile ∈
        Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock := by
  rw [Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock]
  apply Finset.mem_union_left
  apply (Tile.Construction.Family.Inventory.mem_stock
      (I := Tile.Construction.Labels.Inventory.r5Inventory)).mpr
  refine ⟨Tile.Construction.Labels.Inventory.Fam.f f,?_⟩
  change Tile.Construction.Frames.Frozen.tile f q.tile ∈
      (Tile.Construction.Family.F0.family f).stock
  rw [Tile.Construction.Passes.Delay.DepositOldBoundary.F_stock]
  apply Finset.mem_union_left
  apply Finset.mem_union_left
  apply Finset.mem_union_right
  change Tile.Construction.Frames.Frozen.tile f q.tile ∈
    (((Tile.Construction.Passes.Lift.CopyFamily.lftFamily.lift
        (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) f).lift
          Tile.Construction.Family.F0TaggedCore.render).stock
  rw [plain_component_stock]
  exact Finset.mem_image_of_mem _ q.member

/-- A non-gate boundary label carries the DELAY `M`/`Y` marker, contradicting the
actual LIFT1/COPY label's marker freeness. -/
private theorem SourceInput.boundary_ne (q : SourceInput) (j f : Fin 4)
    (g : Tile.Construction.Passes.Delay.Core.Label) (notGate : ∀ mu p, g ≠ .gate mu p)
    (implemented : Tile.Construction.Passes.Delay.FaceSupport.Implemented g)
    (h : Tile.Construction.Frames.Frozen.label f q.label =
        Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j) :
    False := by
  have raw := DlyMarks.implementedMY g implemented notGate
  have eq := DlyMarks.boundary_eq g j notGate
  have key := h.trans eq
  rcases raw with hm | hy
  · have hmem : 'M' ∈ (Tile.Construction.Frames.Frozen.label j
      (Tile.Construction.Passes.Delay.Spelling.spell g)).toList := by
      rw [Tile.Construction.Frames.Frozen.label,String.toList_append]
      exact List.mem_append_left _ hm
    rw [← key] at hmem
    exact (q.framed_noMY f).1 hmem
  · have hmem : 'Y' ∈ (Tile.Construction.Frames.Frozen.label j
      (Tile.Construction.Passes.Delay.Spelling.spell g)).toList := by
      rw [Tile.Construction.Frames.Frozen.label,String.toList_append]
      exact List.mem_append_left _ hy
    rw [← key] at hmem
    exact (q.framed_noMY f).2 hmem

/-- Fresh replacement tiles never carry an actual LIFT1/COPY receiving label. -/
private theorem SourceInput.new_ne (q : SourceInput)
    (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params) (j f : Fin 4)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a).length)
        (e : Direction 3) :
    Tile.Construction.Passes.Delay.DepositRepairStock.newTile a j i e ≠
        some (Tile.Construction.Frames.Frozen.label f q.label) := by
  intro face
  obtain ⟨ph, bit, first, final, hk⟩ :=
      Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  rcases Tile.Construction.Passes.Delay.DepositRepairInternal.newTile_boundary_or_fresh a j i e _
      face with
    ⟨-, -, reset⟩ | ⟨n, fresh⟩ | ⟨d, l, hfinal, -, boundary⟩
  · exact q.boundary_ne j f (.resetStart a.1 a.2.1 (.live
      (Tile.Construction.Passes.Delay.DepositRepairStock.key a)))
      (by intro mu p same; cases same) (by trivial) reset
  · have hold := q.oldStock_framed f
    have framed := q.framed_input f
    have hne := Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered_ne_old_face
      (Tile.Construction.Passes.Delay.DepositRepairStock.fields a n) j
          (Tile.Construction.Frames.Frozen.tile f q.tile) hold
      (rot f q.dir) (Tile.Construction.Frames.Frozen.label f q.label) framed
    exact hne (fresh.symm)
  · rw [hk] at hfinal
    cases final with
    | true =>
      simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hfinal
      obtain ⟨-, rfl⟩ := hfinal
      have noL := DlyMarks.gate_noL a.1 (Tile.Construction.Passes.Delay.Control.uniformLaunch a.2.1
          ph) j
      apply noL
      rw [← boundary]
      rw [Tile.Construction.Frames.Frozen.label, String.toList_append]
      exact List.mem_append_left _ q.hasL
    | false =>
      simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hfinal
      obtain ⟨-, rfl⟩ := hfinal
      exact q.boundary_ne j f (.route a.1 a.2.1 (.deposit ph bit first false) .tailFork)
        (by intro mu p same; cases same) (by trivial) boundary

#check @SourceInput.new_ne
#print axioms SourceInput.new_ne

end Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily
namespace Tile.Construction.Passes.Lift.LftCopyReceiver
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace StationFace_unpaint
  StationFace_canon copyStationTile copyRouteTile)
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver
namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceNamespace
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace StationFace_unpaint
  StationFace_canon copyStationTile copyRouteTile)
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads
open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB
  Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp
open Tile.Construction.Family.ProbeTailOwnForeign (drp_grammar q6d_grammar)

/-- Literal constructor heads of the four actual input domains. Only the
original LIFT state/key field is inspected; numeric fields and all source
contexts remain symbolic. The genuine CBP launch is treated separately. -/
def heads : List String :=
  ["c43-r1-north[north17[base,lo[e,e:kLFT",
   "c43-r1-north[north17[base,lo[o,o:kLFT",
   "c43-r1-north[north17[base,ln[e,e:kLFT",
   "c43-r1-north[north17[base,ln[o,o:kLFT",
   "c43-r1-north[north17[base,bi[e,e:kLFT",
   "c43-r1-north[north17[base,bi[o,o:kLFT",
   "c43-r1-north[north17[base,cp[e,e:kLFT",
   "c43-r1-north[north17[base,cp[o,o:kLFT",
   "c43-r1-north[north17[base,branch[e,e:kLFT",
   "c43-r1-north[north17[base,branch[o,o:kLFT",
   "c43-r1-north[north17[base,q[e,e:kLFT",
   "c43-r1-north[north17[base,q[o,o:kLFT",
   "c43-r1-north[north17[base,d[e,e:kLFT",
   "c43-r1-north[north17[base,d[o,o:kLFT",
   "c43-r1-north[north17[base,sa[e,e:kLFT",
   "c43-r1-north[north17[base,sa[o,o:kLFT",
   "c43-r1-north[north17[base,store[e,e:kLFT",
   "c43-r1-north[north17[base,store[o,o:kLFT",
   "c43-r1-north[north17[base,np[e,e:kLFT",
   "c43-r1-north[north17[base,np[o,o:kLFT",
   "c43-r1-north[north17[base,even-jog[e,e:kLFT",
   "c43-r1-north[north17[base,even-jog[o,o:kLFT",
   "c43-r1-north[north17[base,even-drop[e,e:kLFT",
   "c43-r1-north[north17[base,even-drop[o,o:kLFT",
   "c43-r1-north[north17[base,odd-repair[e,e:kLFT",
   "c43-r1-north[north17[base,odd-repair[o,o:kLFT",
   "c43-r1-north[north17[base,return[e,e:kLFT",
   "c43-r1-north[north17[base,return[o,o:kLFT",
   "c43-r1-north[north17[bridge,e,e:kLFT",
   "c43-r1-north[north17[bridge,o,o:kLFT",
   "c43-r1-guide-in[e,LFT",
   "c43-r1-guide-in[o,LFT",
   "c43-r1-edge[guide,e,LFT",
   "c43-r1-edge[guide,o,LFT",
   "c43-r1-guide-fork[e,LFT",
   "c43-r1-guide-fork[o,LFT",
   "c43-r1-reset-start[e,LFT",
   "c43-r1-reset-start[o,LFT",
   "c43-r1-edge[tail,",
   "c43-r1-reset-tail-fork[",
   "c43-r1-reset-lower[",
   "c43-r1-edge[lower,",
   "c43-r1-reset-west-in[",
   "c43-r1-edge[west,",
   "c43-r1-reset-arrive[",
   "c43-r1-reset-upper[",
   "c43-r1-edge[head,",
   "c43-r1-shear[lft,"]

/-- What follows `port[` in a base source head: parity and the root letter `L` of `LFT`. -/
def eL : List Char := ['e', ',', 'e', ':', 'k', 'L']
def oL : List Char := ['o', ',', 'o', ':', 'k', 'L']

/-- The source roles of the edge-head constructor. -/
private inductive EdgeHead where
  | guide | tail | lower | west | head

private def EdgeHead.word : EdgeHead → String
  | .guide => "guide"
  | .tail => "tail"
  | .lower => "lower"
  | .west => "west"
  | .head => "head"

/-- The constructor words of the nonbase input heads. -/
private inductive OtherTag where
  | north
  | guide
  | edge (port : EdgeHead)
  | reset
  | shear

private def OtherTag.word : OtherTag → String
  | .north => "north"
  | .guide => "guide"
  | .edge port => "edge[" ++ port.word
  | .reset => "reset"
  | .shear => "shear"

/-- Source constructor words and their original suffixes, in input order. -/
private def otherHeadSources : List (OtherTag × String) :=
  [(.north, "[north17[bridge,e,e:kLFT"),
   (.north, "[north17[bridge,o,o:kLFT"),
   (.guide, "-in[e,LFT"),
   (.guide, "-in[o,LFT"),
   (.edge .guide, ",e,LFT"),
   (.edge .guide, ",o,LFT"),
   (.guide, "-fork[e,LFT"),
   (.guide, "-fork[o,LFT"),
   (.reset, "-start[e,LFT"),
   (.reset, "-start[o,LFT"),
   (.edge .tail, ","),
   (.reset, "-tail-fork["),
   (.reset, "-lower["),
   (.edge .lower, ","),
   (.reset, "-west-in["),
   (.edge .west, ","),
   (.reset, "-arrive["),
   (.reset, "-upper["),
   (.edge .head, ","),
   (.shear, "[lft,")]

/-- Render a source head without restricting its suffix. -/
private def renderOtherHead (item : OtherTag × String) : String :=
  "c43-r1-" ++ item.1.word ++ item.2

def headsOther : List String :=
  ["c43-r1-north[north17[bridge,e,e:kLFT",
   "c43-r1-north[north17[bridge,o,o:kLFT",
   "c43-r1-guide-in[e,LFT",
   "c43-r1-guide-in[o,LFT",
   "c43-r1-edge[guide,e,LFT",
   "c43-r1-edge[guide,o,LFT",
   "c43-r1-guide-fork[e,LFT",
   "c43-r1-guide-fork[o,LFT",
   "c43-r1-reset-start[e,LFT",
   "c43-r1-reset-start[o,LFT",
   "c43-r1-edge[tail,",
   "c43-r1-reset-tail-fork[",
   "c43-r1-reset-lower[",
   "c43-r1-edge[lower,",
   "c43-r1-reset-west-in[",
   "c43-r1-edge[west,",
   "c43-r1-reset-arrive[",
   "c43-r1-reset-upper[",
   "c43-r1-edge[head,",
   "c43-r1-shear[lft,"]


/-- The installed heads are the rendering of the source descriptors. -/
private theorem headsOther_eq_source :
    headsOther = otherHeadSources.map renderOtherHead := by
  rfl

/-- The input grammar fixes its first, fifth and eighth characters. -/
private def HeadShape (h : String) : Prop :=
  h.toList[0]? = some 'c' ∧
  h.toList[4]? = some 'r' ∧
    (h.toList[7]? = some 'n' ∨
     h.toList[7]? = some 'g' ∨
     h.toList[7]? = some 'e' ∨
     h.toList[7]? = some 'r' ∨
     h.toList[7]? = some 's') ∧
  (h.toList[7]? = some 'e' →
    ∃ c, h.toList[12]? = some c ∧ c ≠ 'Q')

private theorem render_other_head_shape (k : OtherTag) (suffix : String) :
    HeadShape (renderOtherHead (k, suffix)) := by
  cases k with
  | edge port =>
    cases port <;>
      simp [HeadShape, renderOtherHead, OtherTag.word, EdgeHead.word, String.toList_append]
  | _ => simp [HeadShape, renderOtherHead, OtherTag.word, String.toList_append]

private theorem other_head_shape (h : String) (hh : h ∈ headsOther) :
    HeadShape h := by
  rw [headsOther_eq_source] at hh
  obtain ⟨⟨tag, suffix⟩, _, rfl⟩ := List.mem_map.mp hh
  exact render_other_head_shape tag suffix


/-- Every source head is a base label `northBase ++ port ++ "[" ++ par ++ "," ++ par ++ ":kL"
++ …` or a head of `headsOther` (which clashes with `northBase`): one certificate per head. A
stem then separates from `heads` by `Tile.Construction.Passes.Delay.StemClash.stem_sep_cover
heads_cover`: a base stem by its port and its root letter, any other by its clashes with `northBase`
and `headsOther`. -/
theorem heads_cover : Tile.Construction.Passes.Delay.StemClash.NorthCover [eL, oL] headsOther
    heads := by
  intro h hh
  simp only [heads, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨"lo".toList, by decide +kernel, eL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"lo".toList, by decide +kernel, oL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"ln".toList, by decide +kernel, eL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"ln".toList, by decide +kernel, oL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"bi".toList, by decide +kernel, eL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"bi".toList, by decide +kernel, oL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"cp".toList, by decide +kernel, eL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"cp".toList, by decide +kernel, oL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"branch".toList, by decide +kernel, eL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"branch".toList, by decide +kernel, oL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"q".toList, by decide +kernel, eL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"q".toList, by decide +kernel, oL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"d".toList, by decide +kernel, eL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"d".toList, by decide +kernel, oL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"sa".toList, by decide +kernel, eL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"sa".toList, by decide +kernel, oL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"store".toList, by decide +kernel, eL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"store".toList, by decide +kernel, oL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"np".toList, by decide +kernel, eL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"np".toList, by decide +kernel, oL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"even-jog".toList, by decide +kernel, eL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"even-jog".toList, by decide +kernel, oL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"even-drop".toList, by decide +kernel, eL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"even-drop".toList, by decide +kernel, oL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"odd-repair".toList, by decide +kernel, eL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"odd-repair".toList, by decide +kernel, oL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"return".toList, by decide +kernel, eL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inl ⟨"return".toList, by decide +kernel, oL, by decide +kernel, "FT".toList,
      by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩
  · exact Or.inr ⟨by decide +kernel, by decide +kernel⟩

/-- Every input head inherits its early characters from its constructor. -/
private theorem source_head_shape (h : String) (hh : h ∈ heads) :
    HeadShape h := by
  rcases heads_cover h hh with
    ⟨w, hw, q, hq, rest, heq⟩ | ⟨ho, _⟩
  · unfold HeadShape
    rw [heq]
    refine ⟨?_, ?_, Or.inl ?_, ?_⟩
    all_goals simp [Tile.Construction.Passes.Delay.StemClash.northBase]
  · exact other_head_shape h ho


abbrev Ns (s : String) : Prop := HeadIn heads s

private theorem source_prefix (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    ∃ rest, Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s = "LFT" ++ rest := by
  obtain ⟨rest, hr⟩ := Tile.Construction.Passes.Delay.SpellFaithful2.name_head s
  refine ⟨"1." ++ String.ofList rest, ?_⟩
  apply String.toList_injective
  simpa only [String.toList_append, String.toList_ofList,
    show "LFT".toList = ['L','F','T'] from rfl,
    show "1.".toList = ['1','.'] from rfl, List.cons_append,
    List.nil_append] using hr

private theorem state_head (pre : String) (s : Tile.Construction.Passes.Lift.Lft1Control.State)
    (hp : StemIn heads (pre ++ "LFT")) :
    StemIn heads (pre ++ Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s) := by
  obtain ⟨rest, hr⟩ := source_prefix s
  rw [hr, ← String.append_assoc]
  exact StemIn.append hp rest

attribute [local irreducible] Tile.Construction.Passes.Lift.Lft1Control.sourceStateName

private def LiteralHead (value : String) : Prop := value ∈ heads
private instance (value : String) : Decidable (LiteralHead value) :=
  inferInstanceAs (Decidable (value ∈ heads))
private theorem literal_prefix (value rest : String) (h : LiteralHead value) :
    StemIn heads (value ++ rest) := StemIn.append (StemIn.lit h) rest

open Lean Elab Tactic Meta in
/-- Follow only syntactic append and semantic state-name nodes. Literal
membership is decided only after the expression is an actual String literal. -/
elab "lft_input_stem" : tactic => do
  let rec solve (fuel : Nat) (goal : Lean.MVarId) : Lean.Elab.Tactic.TacticM Unit := do
    match fuel with
    | 0 => throwError "source head syntax depth"
    | fuel + 1 =>
      let ty := (← instantiateMVars (← goal.getType)).consumeMData
      unless ty.isAppOfArity ``StemIn 2 do throwError "expected source StemIn"
      let value := ty.getAppArgs[1]!.consumeMData
      let rec literal : Nat → Expr → Option String
        | 0, _ => none
        | fuel+1, value => do
          if let .lit (.strVal text) := value then return text
          let head := value.getAppFn.constName?.getD Lean.Name.anonymous
          if head == ``String.append || head == ``HAppend.hAppend then
            let args := value.getAppArgs
            return (← literal fuel args[args.size-2]!) ++ (← literal fuel args[args.size-1]!)
          none
      if let some text := literal 128 value then
        let rec findHead : Nat → Expr → MetaM (String × String)
          | 0, _ => throwError "literal source-head bound"
          | fuel+1, list => do
            let list ← whnf list
            if list.isAppOf ``List.nil then throwError "no original source head for {text}"
            unless list.isAppOfArity ``List.cons 3 do throwError "expected source head list"
            let args := list.getAppArgs
            let some stemLiteral := getStringValue? args[1]!
              | throwError "nonliteral source head"
            if text.startsWith stemLiteral then
              return (stemLiteral, String.ofList (text.toList.drop stemLiteral.length))
            findHead fuel args[2]!
        let (stemLiteral, rest) ← findHead 128 (mkConst ``heads)
        let stemLiteral := mkStrLit stemLiteral
        let rest := mkStrLit rest
        let expression ← mkAppM ``String.append #[stemLiteral, rest]
        let goal ← goal.change (← mkAppM ``StemIn #[mkConst ``heads, expression])
        let member ← mkAppM ``LiteralHead #[stemLiteral]
        goal.assign (← mkAppM ``literal_prefix #[stemLiteral, rest, ← mkDecideProof member])
      else
        let head := value.getAppFn.constName?.getD Lean.Name.anonymous
        unless head == ``String.append || head == ``HAppend.hAppend do
          throwError "unsupported source head expression {value}"
        let args := value.getAppArgs
        let right := args[args.size-1]!.consumeMData
        let name := if right.isAppOf ``Tile.Construction.Passes.Lift.Lft1Control.sourceStateName
            then
          ``state_head else ``StemIn.append
        for child in (← goal.apply (mkConst name)) do solve fuel child
  solve 128 (← getMainGoal)
  replaceMainGoal []

private theorem north_head (g : Tile.Construction.Passes.Lift.Lft1Spelling.NorthPort) :
    StemIn heads (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell g) := by
  cases g <;> (try cases ‹Tile.Construction.Passes.Lift.Lft1Spelling.Transition›) <;> cases ‹Parity› <;>
    dsimp only [Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell,
        Tile.Construction.Passes.Lift.Lft1Spelling.northBase,
      Tile.Construction.Passes.Lift.Lft1Spelling.transitionTuple,
          Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName,
      Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell] <;>
    simp only [← String.append_assoc, String.reduceAppend] <;> lft_input_stem

private theorem guide_head (p : Parity) (s : Tile.Construction.Passes.Lift.Lft1Control.State)
    (g : Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort) :
    StemIn heads (Tile.Construction.Passes.Lift.Lft1Spelling.guidePortSpell p s g) := by
  cases g <;> cases p <;>
    dsimp only [Tile.Construction.Passes.Lift.Lft1Spelling.guidePortSpell,
        Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell] <;>
    simp only [← String.append_assoc, String.reduceAppend] <;> lft_input_stem

private theorem shear_head (s : String) (n : Nat) :
    StemIn heads (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel s n) := by
  dsimp only [Tile.Construction.Passes.Lift.Lft1Shear.shearLabel]
  lft_input_stem

/-- The reset-start spelling class is excluded by the original station input
check; no activity or equality of transition contexts is assumed. -/
theorem lift_station_head (p : Parity) (s : Tile.Construction.Passes.Lift.Lft1Control.State)
    (b : Bool)
    (en : Ent) (hen : en ∈ ents p b (Tile.Construction.Passes.Lift.Lft1Control.written s b)) :
    Ns (spellG (tag p s b (inLab en))) := by
  rcases Tile.Construction.Passes.Lift.Lft1LabelDir.station_class _
      (SourceSeparation.query_canonical p s b en hen) with
    ⟨port,eq⟩ | ⟨q,t,port,eq⟩ | ⟨_,q,t,eq⟩ | ⟨port,n,eq⟩
  · rw [eq]; exact HeadIn.of_stemIn (north_head port)
  · rw [eq]; exact HeadIn.of_stemIn (guide_head q t port)
  · have hr := Tile.Construction.Passes.Lift.Lft1LabelDir.reset_c7 q t
    rw [← eq] at hr
    exact (SourceSeparation.input_not_reset_head p s b en hen hr).elim
  · rw [eq]; exact HeadIn.of_stemIn (shear_head _ n)

private theorem route_base_head (p : Parity) (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
        (ns : Tile.Construction.Passes.Lift.SpellFaithful.NotShear l)
    (nl : l ≠ .launch) : StemIn heads (Tile.Construction.Passes.Lift.Lift1RouteJ.baseR p k l) := by
  cases l
  case launch => exact (nl rfl).elim
  case shear l n => exact ns.elim
  case missing => exact ns.elim
  all_goals
    cases p <;> cases k <;>
      dsimp only [Tile.Construction.Passes.Lift.Lift1RouteJ.baseR,
          Tile.Construction.Passes.Lift.Lft1Route.resetStart,
        Tile.Construction.Passes.Lift.Lft1Route.tailEdge,
            Tile.Construction.Passes.Lift.Lft1Route.tailFork,
        Tile.Construction.Passes.Lift.Lft1Route.lowerStart,
            Tile.Construction.Passes.Lift.Lft1Route.lowerEdge,
        Tile.Construction.Passes.Lift.Lft1Route.westIn,
            Tile.Construction.Passes.Lift.Lft1Route.westEdge,
        Tile.Construction.Passes.Lift.Lft1Route.westArrive,
            Tile.Construction.Passes.Lift.Lft1Route.upperStart,
        Tile.Construction.Passes.Lift.Lft1Route.headEdge,
            Tile.Construction.Passes.Lift.Lft1Route.routeLabel,
        Tile.Construction.Passes.Lift.Lft1Route.keyed,
            Tile.Construction.Passes.Lift.Lft1Route.routeKeyName,
        Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate4] <;>
      simp only [← String.append_assoc, String.reduceAppend] <;> lft_input_stem

private theorem lift_route_word_head (p : Parity) (k :
    Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
        (sh : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l)
    (nl : Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.NoLaunch l) :
    StemIn heads (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k l) := by
  cases l
  case shear l n => exact shear_head _ n
  case missing => exact sh.elim
  case launch => exact nl.elim
  all_goals
    dsimp only [Tile.Construction.Passes.Lift.Lift1RouteJ.spellR,
        Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR]
    apply route_base_head p k
    · trivial
    · intro h; cases h

/-- The emitted route domain retains all original keyed branches and shear
labels, while excluding only the prospective one-face launch internally. -/
theorem lift_route_head (p : Parity) (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR) (hen : en ∈ SourceMembership.actualE) :
    Ns (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k
        (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en)) := by
  apply HeadIn.of_stemIn
  exact lift_route_word_head p k _
    (NativeFamily.actual_shallow en hen)
    (NativeFamily.actual_noLaunch en hen)

private theorem copy_base_head (p : Parity) (j : Pass) (mu : Mode) (b : Bool)
    (l : LL) (ns : ∀ a n, l ≠ .shear a n) (nm : l ≠ .missing) :
    StemIn heads (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu
        (Tile.Construction.Passes.Lift.Lift1J.baseL p identityState b l)) := by
  rw [Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.baseL_word,
    Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.copySpell_word j mu _
      (Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.baseWord_good p b l)]
  cases l
  case shear a n => exact (ns a n rfl).elim
  case missing => exact (nm rfl).elim
  all_goals
    (try cases ‹Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort›) <;> cases p <;>
      dsimp only [Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.baseWord,
        Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.stateWord,
        Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.transitionWord,
        Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.renderW,
        Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.pieceStr, List.map,
        Tile.Construction.Labels.ReplaceChunks.concat_cons,
            Tile.Construction.Labels.ReplaceChunks.concat_nil,
        Tile.Construction.Passes.Lift.CopyFamily.passName,
            Tile.Construction.Passes.Lift.CopyFamily.passKey,
        Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell] <;>
      simp only [String.append_empty, String.empty_append,
        ← String.append_assoc, String.reduceAppend] <;> lft_input_stem

private theorem copy_local_head (p : Parity) (j : Pass) (mu : Mode) (b : Bool)
    (l : LL) (nm : l ≠ .missing) :
    StemIn heads (Tile.Construction.Passes.Lift.Lift1J.spellW
      (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu ∘
          Tile.Construction.Passes.Lift.Lift1J.baseL p identityState b) l) := by
  cases l
  case shear a n => exact shear_head _ n
  case missing => exact (nm rfl).elim
  all_goals exact copy_base_head p j mu b _ (by intros; intro h; cases h) nm

theorem copy_station_head (p : Parity) (j : Pass) (mu : Mode) (b : Bool)
    (en : Ent) (hen : en ∈ ents p b b) :
    Ns (spellG2 j mu (tag p identityState b (inLab en))) := by
  rw [Tile.Construction.Passes.Lift.Lift1J.spellG2_tag]
  apply HeadIn.of_stemIn
  apply copy_local_head
  intro missing
  have hc := SourceSeparation.query_canonical p identityState b en
    (by simpa only [Tile.Construction.Passes.Lift.CopyFamily.identity_written] using hen)
  simp [missing, tag, Tile.Construction.Passes.Lift.Lift1J.tag',
      Tile.Construction.Passes.Delay.SpellFaithful2.CanonB,
      Tile.Construction.Passes.Lift.Lift1J.isCur,
    Tile.Construction.Passes.Delay.SpellFaithful2.privBase] at hc

private theorem copy_route_base_head (p : Parity) (j : Pass) (mu : Mode)
    (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
        (ns : Tile.Construction.Passes.Lift.SpellFaithful.NotShear l)
    (nl : l ≠ .launch) :
    StemIn heads (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu l) := by
  rw [Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase_ne p j mu l nl,
    Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.baseR_word p l nl,
    Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.copySpell_word j mu _
      (Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.routeBaseWord_good p l)]
  cases l
  case launch => exact (nl rfl).elim
  case shear a n => exact ns.elim
  case missing => exact ns.elim
  all_goals
    cases p <;>
      dsimp only [Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.routeBaseWord,
        Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.keyedWord,
        Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.renderW,
        Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord.pieceStr, List.map,
        Tile.Construction.Labels.ReplaceChunks.concat_cons,
            Tile.Construction.Labels.ReplaceChunks.concat_nil,
        Tile.Construction.Passes.Lift.CopyFamily.passName,
            Tile.Construction.Passes.Lift.CopyFamily.passKey,
        Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate4] <;>
      simp only [String.append_empty, String.empty_append,
        ← String.append_assoc, String.reduceAppend] <;> lft_input_stem

theorem copy_route_head (p : Parity) (j : Pass) (mu : Mode)
    (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR) (hen : en ∈ SourceMembership.actualE) :
    Ns (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
        (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu)
      (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en)) := by
  apply HeadIn.of_stemIn
  have hs := NativeFamily.actual_shallow en hen
  have hn := NativeReflection.actual_no_launch en hen
  generalize Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en = l at hs hn ⊢
  cases l
  case shear l n => exact shear_head _ n
  case missing => exact hs.elim
  case launch => exact (hn rfl).elim
  all_goals
    dsimp only [Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR]
    apply copy_route_base_head p j mu
    · trivial
    · intro h; cases h

theorem regular_free (fam : Tile.Construction.Labels.Inventory.Fam)
    (nonF : ∀ j, fam ≠ .f j)
    (notEven : ∀ j, fam ≠ .q6e j)
    (notZ : ∀ j, fam ≠ .z10b j)
    (notCbp : ∀ side, fam ≠ .cbp side) :
    Free Ns (Tile.Construction.Labels.Inventory.r5Inventory.family fam) := by
  cases fam with
  | f j => exact (nonF j rfl).elim
  | q6e j => exact (notEven j rfl).elim
  | z10b j => exact (notZ j rfl).elim
  | bgate j => exact free_of_stemGrammar (bgate_grammar j) (by stem_sep_cover heads_cover)
  | bgateSide side j =>
    exact free_of_stemGrammar (bgateSide_grammar side j) (by stem_sep_cover heads_cover)
  | cbp side => exact (notCbp side rfl).elim
  | cdprime j => exact free_of_stemGrammar (cdprime_grammar j) (by stem_sep_cover heads_cover)
  | drp j => exact free_of_stemGrammar (drp_grammar j) (by stem_sep_cover heads_cover)
  | fan side => exact free_of_stemGrammar (fan_grammar side) (by stem_sep_cover heads_cover)
  | fup side => exact free_of_stemGrammar (fup_grammar side) (by stem_sep_cover heads_cover)
  | leg j => exact free_of_stemGrammar (leg_grammar j) (by stem_sep_cover heads_cover)
  | originGate j => exact free_of_stemGrammar (originGate_grammar j) (by stem_sep_cover heads_cover)
  | originProbeRace j =>
    exact free_of_stemGrammar (originProbeRace_grammar j) (by stem_sep_cover heads_cover)
  | originRetCd j =>
    exact free_of_stemGrammar (originRetCd_grammar j) (by stem_sep_cover heads_cover)
  | originSeal j => exact free_of_stemGrammar (originSeal_grammar j) (by stem_sep_cover heads_cover)
  | q6d j => exact free_of_stemGrammar (q6d_grammar j) (by stem_sep_cover heads_cover)
  | q6eStitch j => exact free_of_stemGrammar (q6eStitch_grammar j) (by stem_sep_cover heads_cover)
  | race55 j => exact free_of_stemGrammar (race55_grammar j) (by stem_sep_cover heads_cover)
  | ret j => exact free_of_stemGrammar (ret_grammar j) (by stem_sep_cover heads_cover)
  | retSide side j =>
    exact free_of_stemGrammar (retSide_grammar side j) (by stem_sep_cover heads_cover)
  | seed => exact free_of_stemGrammar seed_grammar (by stem_sep_cover heads_cover)

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceNamespace
namespace Tile.Construction.Passes.Lift.LftCopyReceiver
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace StationFace_unpaint
  StationFace_canon copyStationTile copyRouteTile)
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver
namespace Tile.Construction.Passes.Lift.LftCopyReceiver.StructuralForeign
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace StationFace_unpaint
  StationFace_canon copyStationTile copyRouteTile)
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Family.OwnedCore

/-- Some original Q6 reset-route ports share a constructor prefix with LIFT.
Their source words omit L; the Q6SEAL marker constructors instead separate
at their literal source tag. Neither alternative changes their source faces. -/
private def NoL (s : String) : Prop := 'L' ∉ s.toList
private instance (s : String) : Decidable (NoL s) :=
  inferInstanceAs (Decidable ('L' ∉ s.toList))
private theorem noL_append (s t : String) : NoL (s ++ t) ↔ NoL s ∧ NoL t := by
  simp only [NoL, String.toList_append, List.mem_append, not_or]
private theorem noL_nat (n : Nat) : NoL (toString n) :=
  Tile.Construction.Family.FReceivingCompat.trv_nat_noL n
private theorem noL_bit (b : Bool) : NoL (if b then "1" else "0") := by
  cases b <;> decide
private theorem noL_out (b : Bool) : NoL (if b then "out" else "in") := by
  cases b <;> decide
private theorem noL_par (p : Bool) : NoL (if p then "o" else "e") := by
  cases p <;> decide
/-- The retained reset entry is rendered from its constructor and parity. -/
private theorem reset_entry_noL (p : Bool) :
    NoL ("c43-r1-reset-start[" ++ (if p then "o" else "e") ++ ",Q6SER-complete]") := by
  simp only [noL_append, noL_par, and_true]
  decide

private theorem noL_bits (bits : List Bool) : NoL (Tile.Construction.Prefix.State.bitsCode
    bits) := by
  induction bits with
  | nil => decide
  | cons b bits ih =>
    cases b <;> simpa only [Tile.Construction.Prefix.State.bitsCode, noL_append] using
      And.intro (by decide) ih

private theorem q6_name_noL (s : Tile.Construction.Prefix.State.State) :
    NoL (Tile.Construction.Prefix.State.sourceName s) := by
  cases s <;>
    simp only [Tile.Construction.Prefix.State.sourceName, noL_append, noL_nat, noL_bits,
      noL_bit, and_true, true_and] <;> decide

private theorem q6_north_noL (g : Tile.Construction.Prefix.PrefixStructuralReader.NorthPort) :
    NoL (Tile.Construction.Prefix.Spelling.northPortSpell g) := by
  cases g <;>
    dsimp only [Tile.Construction.Prefix.Spelling.northPortSpell,
        Tile.Construction.Prefix.Spelling.northBase,
      Tile.Construction.Prefix.Spelling.transitionSpell,
          Tile.Construction.Prefix.Spelling.stateSpell,
      Tile.Construction.Prefix.Spelling.paritySpell, Tile.Construction.Prefix.Spelling.bitSpell] <;>
    simp only [noL_append, q6_name_noL, noL_nat, noL_par, noL_bit, noL_out,
      true_and, and_true]
  all_goals try cases ‹Tile.Construction.Prefix.PrefixStructuralReader.StoreEdge›
  all_goals try cases ‹Bool›
  all_goals decide

private def Away (s : String) : Prop :=
  ∃ prefixValue rest, Sep prefixValue SourceNamespace.heads ∧ s = prefixValue ++ rest
private theorem Away.literal {s : String} (h : Sep s SourceNamespace.heads) : Away s :=
  ⟨s,"",h,(String.append_empty).symm⟩
private theorem Away.append {s : String} (h : Away s) (tail : String) : Away (s ++ tail) := by
  obtain ⟨head,rest,sep,rfl⟩ := h
  exact ⟨head,rest ++ tail,sep,String.append_assoc⟩
private theorem Away.outside {s : String} (h : Away s) : ¬ SourceNamespace.Ns s := by
  obtain ⟨head,rest,sep,rfl⟩ := h
  exact not_headIn_of_sep sep

private def Foreign (s : String) : Prop := NoL s ∨ Away s
private theorem Foreign.append {s : String} (h : Foreign s) (tail : String)
    (ht : NoL tail) : Foreign (s ++ tail) := by
  rcases h with noL | away
  · exact Or.inl ((noL_append _ _).mpr ⟨noL,ht⟩)
  · exact Or.inr (away.append tail)

/-- Unequal characters at a common index witness a prefix clash. -/
private theorem clash_at :
    ∀ (xs ys : List Char) (i : Nat) (a b : Char),
      xs[i]? = some a → ys[i]? = some b → a ≠ b →
        Tile.Construction.Passes.Delay.StemClash.Clash xs ys = true
  | [], _, _, _, _, hx, _, _ => by cases hx
  | _, [], _, _, _, _, hy, _ => by cases hy
  | x :: xs, y :: ys, 0, a, b, hx, hy, hne => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
      subst x
      subst y
      simp [Tile.Construction.Passes.Delay.StemClash.Clash, hne]
  | x :: xs, y :: ys, i + 1, a, b, hx, hy, hne => by
      have ht : Tile.Construction.Passes.Delay.StemClash.Clash xs ys = true :=
        clash_at xs ys i a b
          (by simpa using hx) (by simpa using hy) hne
      simpa only [Tile.Construction.Passes.Delay.StemClash.Clash, Bool.or_eq_true] using Or.inr ht

private theorem clash_at_of_neq (xs ys : List Char) (i : Nat)
    (c : Char) (hp : xs[i]? ≠ none)
    (hq : ys[i]? = some c) (hne : xs[i]? ≠ some c) :
    Tile.Construction.Passes.Delay.StemClash.Clash xs ys = true := by
  cases hx : xs[i]? with
  | none =>
      exact (hp hx).elim
  | some d =>
      have hd : d ≠ c := by
        intro he
        subst d
        exact hne hx
      exact clash_at xs ys i d c hx hq hd

/-- A tag differs at a position fixed by every input head. -/
private abbrev HeadMismatch (tag : String) : Prop :=
  (tag.toList[0]? ≠ none ∧ tag.toList[0]? ≠ some 'c') ∨
  (tag.toList[4]? ≠ none ∧ tag.toList[4]? ≠ some 'r') ∨
  (tag.toList[7]? ≠ none ∧
    tag.toList[7]? ≠ some 'n' ∧
    tag.toList[7]? ≠ some 'g' ∧
    tag.toList[7]? ≠ some 'e' ∧
    tag.toList[7]? ≠ some 'r' ∧
    tag.toList[7]? ≠ some 's') ∨
  (tag.toList[7]? = some 'e' ∧ tag.toList[12]? = some 'Q')

/-- One constructor mismatch separates a tag from the full input grammar. -/
private theorem head_mismatch_sep (tag : String)
    (ht : HeadMismatch tag) : Sep tag SourceNamespace.heads := by
  apply Tile.Construction.Passes.Delay.StemClash.sep_of_clash
  intro h hh
  obtain ⟨hc, hr, hs, hedge⟩ := SourceNamespace.source_head_shape h hh
  rcases ht with hfirst | hmiddle | hlast | hq
  · exact clash_at_of_neq tag.toList h.toList 0 'c'
      hfirst.1 hc hfirst.2
  · exact clash_at_of_neq tag.toList h.toList 4 'r'
      hmiddle.1 hr hmiddle.2
  · rcases hlast with ⟨hthere, hn, hg, he, hh', hs'⟩
    rcases hs with hnchar | hgchar | hechar | hrchar | hschar
    · exact clash_at_of_neq tag.toList h.toList 7 'n'
        hthere hnchar hn
    · exact clash_at_of_neq tag.toList h.toList 7 'g'
        hthere hgchar hg
    · exact clash_at_of_neq tag.toList h.toList 7 'e'
        hthere hechar he
    · exact clash_at_of_neq tag.toList h.toList 7 'r'
        hthere hrchar hh'
    · exact clash_at_of_neq tag.toList h.toList 7 's'
        hthere hschar hs'
  · rcases hs with hn | hg | he | hr | hs
    · exact clash_at tag.toList h.toList 7 'e' 'n' hq.1 hn (by decide)
    · exact clash_at tag.toList h.toList 7 'e' 'g' hq.1 hg (by decide)
    · obtain ⟨c, hc, hne⟩ := hedge he
      exact clash_at tag.toList h.toList 12 'Q' c hq.2 hc (Ne.symm hne)
    · exact clash_at tag.toList h.toList 7 'e' 'r' hq.1 hr (by decide)
    · exact clash_at tag.toList h.toList 7 'e' 's' hq.1 hs (by decide)

private theorem Away.short (tag : String)
    (h : HeadMismatch tag) : Away tag :=
  Away.literal (head_mismatch_sep tag h)

/-- Source namespace constructors that are disjoint from the LIFT input grammar. -/
private inductive ForeignTag where
  | word | down | drop | framedBlock | framedDrop | q6 | q6Edge

private def ForeignTag.spell : ForeignTag → String
  | .word => "c43-w"
  | .down => "z"
  | .drop => "D"
  | .framedBlock => "c43-r1-B"
  | .framedDrop => "c43-r1-D"
  | .q6 => "c43-r1-Q"
  | .q6Edge => "c43-r1-edge[Q"

/-- Each source constructor has a bounded differing-character witness. -/
private theorem foreign_tag_mismatch (tag : ForeignTag) :
    HeadMismatch tag.spell := by
  cases tag <;> decide

private theorem away_tag (tag : ForeignTag) : Away tag.spell :=
  Away.short _ (foreign_tag_mismatch tag)


macro "lft_q6_foreign" : tactic =>
  `(tactic| (apply Or.inr; repeat (first
    | (closed_goal; exact Away.literal (by decide))
    | apply Away.append)))

private theorem probe_label (l : Tile.Construction.Prefix.ProbeReader.Label) :
    Foreign (Tile.Construction.Prefix.ProbeReader.labelSpell l) := by
  apply Or.inr
  obtain ⟨head,member,pre⟩ := Tile.Construction.FrameZero.ProbeTailOwnClass.probe_label_headIn l
  obtain ⟨rest,eq⟩ := pre
  refine ⟨head,String.ofList rest,?_,?_⟩
  · have sep : ∀ p ∈ Tile.Construction.FrameZero.ProbeTailOwnClass.HProbe,
      Sep p SourceNamespace.heads := by
      stem_sep_cover SourceNamespace.heads_cover
    exact sep head member
  · apply String.toList_injective
    simpa only [String.toList_append, String.toList_ofList] using eq.symm

private theorem q6_label (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    Foreign (Tile.Construction.Prefix.Spelling.labelSpell l) := by
  cases l with
  | north port => exact Or.inl (q6_north_noL port)
  | downDown l =>
    exact Or.inr ((((away_tag .down).append "9-down[z9-down[").append
      (Tile.Construction.Prefix.Spelling.labelSpell l)).append "]]")
  | markIn p s =>
    exact Or.inr ((((away_tag .q6).append "6SEAL-mark[").append
      (Tile.Construction.Prefix.Spelling.guidePortSpell p s .entrance)).append "]")
  | markEdge p s i =>
    exact Or.inr ((((((away_tag .q6Edge).append "6SEAL,mark,").append
      (Tile.Construction.Prefix.Spelling.guidePortSpell p s .entrance)).append ",").append
      (toString i)).append "]")
  | guide p s port =>
    apply Or.inl
    cases port <;>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
          Tile.Construction.Prefix.Spelling.guidePortSpell,
        Tile.Construction.Prefix.Spelling.paritySpell] <;>
      simp only [noL_append, noL_par, q6_name_noL, noL_nat, true_and, and_true] <;> decide
  | resetStart p key =>
    apply Or.inl
    cases key <;>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
          Tile.Construction.Prefix.Spelling.resetKeySpell,
        Tile.Construction.Prefix.Spelling.paritySpell] <;>
      simp only [noL_append, noL_par, q6_name_noL, true_and, and_true] <;> decide
  | _ =>
    apply Or.inl
    dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
        Tile.Construction.Prefix.Spelling.paritySpell,
      Tile.Construction.Prefix.Spelling.bitSpell]
    try simp only [noL_append, noL_par, q6_name_noL, noL_bit, noL_nat, true_and, and_true]
    decide

private theorem even_spell (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    Foreign (Tile.Construction.Prefix.EvenStation.evenSpell l) := by
  cases l
  case backwriteIn => exact Or.inl (by decide)
  case backwriteResume => exact Or.inl (by decide)
  all_goals exact q6_label _

private theorem backwrite_edge (i : Nat) :
    Foreign (Tile.Construction.Prefix.EvenStation.backwriteEdge i) := by
  apply Or.inl
  change NoL ("c43-r1-edge[Q6SER,backwrite,e," ++ toString i ++ "]")
  simp only [noL_append, noL_nat, true_and, and_true]
  decide

private theorem spellTile_away (t : PhysicalTile 3
    Tile.Construction.Prefix.PrefixStructuralReader.Label)
    (d : Direction 3) (l : String)
    (face : Tile.Construction.Prefix.EvenStation.spellTile t d = some l) : Foreign l := by
  obtain ⟨port, _, rfl⟩ := Option.map_eq_some_iff.mp face
  exact even_spell port

/-- Every element of the actual original station list is retained. -/
private theorem stationPiece_away (s : Tile.Construction.Prefix.State.State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String)
    (member : (q, t) ∈ Tile.Construction.Prefix.EvenStation.stationPiece s b)
    (d : Direction 3) (l : String) (face : t d = some l) : Foreign l := by
  simp only [Tile.Construction.Prefix.EvenStation.stationPiece, List.mem_append] at member
  rcases member with (member | member) | member
  · obtain ⟨⟨q0, t0⟩, _, he⟩ := List.mem_map.mp member
    cases he
    exact spellTile_away _ d l face
  · obtain ⟨i, _, he⟩ :=
      List.mem_map.mp (Tile.Construction.Prefix.PrefixeTypedEven.mem_ite_nil member)
    cases he
    exact Tile.Construction.Prefix.PrefixeTypedEven.detour_cases Foreign
      (even_spell .backwriteIn) (even_spell .backwriteResume)
      backwrite_edge i d l face
  · obtain ⟨⟨q0, t0⟩, _, he⟩ := List.mem_map.mp member
    cases he
    exact spellTile_away _ d l face

private theorem station_away (t : PhysicalTile 3 String)
    (member : t ∈ Tile.Construction.Prefix.EvenStation.family.stock)
    (d : Direction 3) (l : String) (face : t d = some l) : Foreign l := by
  change t ∈ Tile.Construction.Prefix.EvenStation.recipe.family.stock at member
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
    Tile.Construction.Prefix.Index.Recipe.mem_stock_iff] at member
  obtain ⟨i, rfl⟩ := member
  let cell := (Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2)[i.2.val]
  have hm : cell ∈ Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2 :=
    List.getElem_mem i.2.isLt
  exact stationPiece_away i.1.1 i.1.2 cell.1 cell.2 hm d l face

private theorem probe_station_away (t : PhysicalTile 3 String)
    (member : t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock)
    (d : Direction 3) (l : String) (face : t d = some l) : Foreign l := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp member
  change Tile.Construction.FrameZero.Probe.repair
    (Tile.Construction.Prefix.ProbeReader.physicalSpell
        (Tile.Construction.Prefix.ProbeFamily.stationFamily.gen i))
      d = some l at face
  rcases Tile.Construction.Prefix.PrefixeTypedProbe.repair_face _ _ _ face with
    original | ⟨base, original, rfl⟩
  · obtain ⟨port, _, rfl⟩ := Option.map_eq_some_iff.mp original
    exact probe_label port
  · obtain ⟨port, _, rfl⟩ := Option.map_eq_some_iff.mp original
    exact Foreign.append (probe_label port) "#side0" (by decide)

private theorem probe_reset_port (port : Tile.Construction.Prefix.ProbeResetLN.Port) :
    Foreign (Tile.Construction.Prefix.ProbeResetLN.spell port) := by
  cases port with
  | launch p => exact probe_label (.north (.lo (!p) .head 3))
  | edge p phase i =>
    apply Or.inl
    cases phase <;>
      dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
          Tile.Construction.Prefix.ProbeResetLN.phaseStem,
        Tile.Construction.Prefix.ProbeReader.paritySpell] <;>
      simp only [noL_append, noL_par, noL_nat, true_and, and_true] <;> decide
  | lower p first =>
    apply Or.inl
    cases first <;>
      dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
          Tile.Construction.Prefix.ProbeReader.paritySpell] <;>
      simp only [noL_append, noL_par, true_and, and_true] <;> decide
  | _ =>
    apply Or.inl
    dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
        Tile.Construction.Prefix.ProbeReader.paritySpell]
    try simp only [noL_append, noL_par, true_and, and_true]
    decide

private theorem reset_away (t : PhysicalTile 3 String)
    (member : t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock)
    (d : Direction 3) (l : String) (face : t d = some l) : Foreign l := by
  obtain ⟨role, _, rfl⟩ := (Tile.Construction.FrameZero.Probe.mem_reset_stock t).mp member
  change (Tile.Construction.Prefix.ProbeResetLN.typedFaces role d).map
    Tile.Construction.Prefix.ProbeResetLN.spell = some l at face
  obtain ⟨port, _, rfl⟩ := Option.map_eq_some_iff.mp face
  exact probe_reset_port port

/-- Q6E's retained even seal has its own actual spell, including odd PROBE Lo3. -/
private theorem seal_port_away (port : Tile.Construction.Prefix.SealLN.Port) :
    Foreign (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell port) := by
  cases port with
  | edge ph i =>
    show Foreign ("c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," ++
      Tile.Construction.Prefix.SealLN.phaseName ph ++ "," ++ toString i ++ "]]")
    exact Or.inr ((((((away_tag .q6).append "6SEAL-even[c43-r1-edge[Q6SEAL,").append
      (Tile.Construction.Prefix.SealLN.phaseName ph)).append ",").append (toString i)).append "]]")
  | forkIn =>
    exact Or.inr ((away_tag .q6).append "6SEAL-even[c43-r1-Q6SEAL[fork-in]]")
  | continuePort =>
    exact Or.inr ((away_tag .q6).append "6SEAL-even[c43-r1-Q6SEAL[continue]]")
  | stopPort =>
    exact Or.inr ((away_tag .q6).append "6SEAL-even[c43-r1-Q6SEAL[stop]]")
  | originalReset => exact Or.inl (reset_entry_noL false)
  | directReturn =>
    exact Or.inr ((away_tag .q6).append "6SER-direct-return-even[to-q0]")
  | launch =>
    exact probe_label (.north (.lo true .head 3))

private theorem seal_away (t : PhysicalTile 3 String)
    (member : t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.stock)
    (d : Direction 3) (l : String) (face : t d = some l) : Foreign l := by
  obtain ⟨role, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp member
  change (Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces role d).map
    Tile.Construction.Prefix.Lo3PrefixEven.sealSpell = some l at face
  obtain ⟨port, _, rfl⟩ := Option.map_eq_some_iff.mp face
  exact seal_port_away port

private theorem base_away (t : PhysicalTile 3 String)
    (member : t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock)
    (d : Direction 3) (l : String) (face : t d = some l) : Foreign l := by
  rcases (Tile.Construction.Prefix.PrefixeTypedFamily.mem_base_stock t).mp member with
    station | hseal | probe | reset
  · exact station_away t station d l face
  · exact seal_away t hseal d l face
  · exact probe_station_away t probe d l face
  · exact reset_away t reset d l face

private theorem family_away (j : Fin 4)
    (i : (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).Index)
    (d : Direction 3) (l : String)
    (face : (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).gen i d = some l) :
    Foreign l := by
  obtain ⟨t, member, e, base, original, rfl⟩ :=
    Tile.Construction.Prefix.EvenSourceLabels.family_face j i d l face
  exact Foreign.append (base_away t member e base original)
      (Tile.Construction.Frames.Frozen.suffix j)
    (by fin_cases j <;> decide)

/-- All original Q6E source faces, including reset and seal supplements,
either omit the required L field or have a disjoint original constructor tag. -/
theorem q6e_source (j : Fin 4) (t : PhysicalTile 3 String)
    (member : t ∈ (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).stock)
    (d : Direction 3) (label : String) (face : t d = some label) :
    'L' ∉ label.toList ∨ ¬ SourceNamespace.Ns label := by
  obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp member
  rcases family_away j i d label face with noL | away
  · exact Or.inl noL
  · exact Or.inr away.outside

private abbrev FaceForeign (F : Tile.Construction.Family.Family String) : Prop :=
  F.FaceLabelsIn (fun _ label => Foreign label)
private theorem faceForeign_union {F G : Tile.Construction.Family.Family String}
    (hf : FaceForeign F) (hg : FaceForeign G) : FaceForeign (F.union G) := by
  intro i e label face
  cases i with
  | inl i => exact hf i e label face
  | inr i => exact hg i e label face
private theorem faceForeign_of_stock {F : Tile.Construction.Family.Family String}
    (h : ∀ t ∈ F.stock, ∀ e label, t e = some label → Foreign label) :
    FaceForeign F := by
  intro i e label face
  exact h _ (Tile.Construction.Family.Family.gen_mem_stock F i) e label face

namespace Z10Source

private theorem leg_t (l : Tile.Construction.Labels.LegSource.Label) :
    Foreign (Tile.Construction.Labels.LegSource.spell l) := by
  cases l with
  | support => exact Or.inr ((away_tag .word).append "ord-seed-support")
  | flow b =>
    cases b
    · exact Or.inr ((away_tag .word).append "ord-flow[continue]")
    · exact Or.inr ((away_tag .word).append "ord-flow[final]")
  | branch b =>
    exact Or.inr ((((away_tag .word).append "ord-branch[").append
      (Tile.Construction.Labels.LegSource.bitText b)).append "]")
  | arm b =>
    exact Or.inr ((((away_tag .word).append "ord-arm[").append
      (Tile.Construction.Labels.LegSource.bitText b)).append "]")
  | join b =>
    exact Or.inr ((((away_tag .word).append "ord-join[").append
      (Tile.Construction.Labels.LegSource.bitText b)).append "]")
  | done b =>
    exact Or.inr ((((away_tag .word).append "ord-done[").append
      (Tile.Construction.Labels.LegSource.bitText b)).append "]")
  | predecessor => exact Or.inr ((away_tag .word).append "ord-gate[predecessor]")

private theorem root_t : Foreign Tile.Construction.FrameZero.Seed.privateRootGlue := by
  exact Or.inr (((away_tag .drop).append "RP7_Q6SER_PRIVATE:").append _)

private theorem seed_t : FaceForeign Tile.Construction.FrameZero.Seed.family := by
  apply faceForeign_of_stock
  intro τ ht e l hl
  have hleg (r : Tile.Construction.Labels.LegSource.Role)
      (h : Tile.Construction.Labels.LegSource.tile r e = some l) : Foreign l := by
    obtain ⟨m, rfl⟩ := Tile.Construction.Labels.LegSource.tile_face r e _ h
    exact leg_t m
  rw [Tile.Construction.FrameZero.Seed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r, _, _, rfl⟩ :=
      (Tile.Construction.FrameZero.Seed.mem_support_stock τ).mp hs
    exact hleg r hl
  · rw [Tile.Construction.FrameZero.Seed.controllerFamily,
      Tile.Construction.Family.Family.stock_ofList] at hc
    simp only [List.mem_toFinset, List.mem_map] at hc
    obtain ⟨r, _, rfl⟩ := hc
    exact hleg r hl
  · rw [Tile.Construction.FrameZero.Seed.mem_predecessor_stock] at hp
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.predecessorTile,
          Tile.Construction.Family.FamiliesSmall.mk,
        xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact leg_t .predecessor)
  · rw [Tile.Construction.FrameZero.Seed.mem_root_stock] at hr
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.rootTile, Tile.Construction.Family.FamiliesSmall.mk,
        xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact root_t)

section Drop

open Tile.Construction.Prefix.DropSource

private theorem prefix_t (g : String) :
    Foreign (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs
  · exact Or.inr (((away_tag .framedDrop).append "RP7:").append _)
  · exact Or.inr (((away_tag .drop).append "RP7:").append _)

private theorem bridge_t (g : String) (k : Nat) :
    Foreign (bridgeLabel g k) := by
  exact Or.inr ((((((away_tag .drop).append "RP7:dz[").append g).append ",").append
    (toString k)).append "]")

private theorem oldLaunch_t : Foreign (Tile.Construction.Labels.DRPString.oldLaunch false) := by
  exact Or.inr ((away_tag .framedBlock).append "0:north[north17[base,lo[o,o:kb372,3]]]")

/-- The actual Q6SER LO3 launch separates from both initial LFT1 LN0 heads. -/
private theorem portLabel_t : Foreign Tile.Construction.Labels.DRPString.portLabel := by
  exact Or.inl (q6_north_noL (.lo true .head 3))

private theorem private_prefix_t (g : String) :
    Foreign ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  exact Or.inr (((away_tag .drop).append "RP7_Q6SER_PRIVATE:").append g)

private theorem old_t : FaceForeign Tile.Construction.FrameZero.Drop.oldFamily := by
  apply faceForeign_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.oldFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.old_fibre_empty_of_disjoint l e
    (fun g hg => hn (hg ▸ prefix_t g))
    (fun g k hg => hn (hg ▸ bridge_t g k))
    (fun hg => hn (hg ▸ oldLaunch_t))] at hm
  exact Finset.notMem_empty _ hm

private theorem private_t : FaceForeign Tile.Construction.FrameZero.Drop.privateFamily := by
  apply faceForeign_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.privateFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.private_fibre_empty_of_disjoint l e
    (fun hg => hn (hg ▸ portLabel_t))
    (fun g hg => hn (hg ▸ private_prefix_t g))] at hm
  exact Finset.notMem_empty _ hm

private theorem drop_t : FaceForeign Tile.Construction.FrameZero.Drop.family :=
  faceForeign_union old_t private_t

end Drop

private theorem reset_namespace_t (l : String) :
    Foreign (Tile.Construction.Prefix.WorkingReset.namespaceReset l) := by
  exact Or.inr ((((away_tag .q6).append "6SER-working-reset[").append l).append "]")

private theorem reset_first_t (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    Foreign (Tile.Construction.Prefix.WorkingReset.firstLabel a) := by
  cases a with
  | tail => exact Or.inl (reset_entry_noL true)
  | _ => exact reset_namespace_t _

private theorem reset_final_t (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    Foreign (Tile.Construction.Prefix.WorkingReset.finalLabel a) := by
  cases a with
  | head => exact Or.inr ((away_tag .q6).append "6SER-direct-return[from-head]")
  | _ => exact reset_namespace_t _

private theorem reset_edge_t (a : Tile.Construction.Prefix.Stitch.ResetPhase) (k : Nat) :
    Foreign (Tile.Construction.Prefix.WorkingReset.edge a k) := by
  exact reset_namespace_t _

private theorem reset_role_t (r : Tile.Construction.Prefix.WorkingReset.ResetRole)
    (e : Direction 3) (l : String)
    (h : Tile.Construction.Prefix.WorkingReset.faces r e = some l) : Foreign l := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    simp only [Tile.Construction.Prefix.WorkingReset.faces,
      Tile.Construction.Prefix.WorkingReset.resetTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_t _
      | with_reducible exact reset_final_t _
      | with_reducible exact reset_edge_t _ _
  | inr b =>
    cases b <;>
      simp only [Tile.Construction.Prefix.WorkingReset.faces,
        Tile.Construction.Prefix.WorkingReset.resetFork,
        Bool.false_eq_true, ↓reduceIte] at h <;>
      split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_t _
      | with_reducible exact reset_namespace_t _

private theorem return_lab_t (phase : String) (i : Nat) :
    Foreign (Tile.Construction.Prefix.Return.lab phase i) := by
  exact Or.inr ((((((away_tag .q6).append "6SER-periodic-return[").append phase).append
    ",").append (toString i)).append "]")

private theorem return_port_t (a : Tile.Construction.Prefix.Return.Port) :
    Foreign (Tile.Construction.Prefix.Return.spell a) := by
  cases a with
  | entrance i | middle i | terminal i => exact return_lab_t _ _
  | forkIn => exact Or.inr ((away_tag .q6).append "6SER-periodic-return[fork-in]")
  | continuePort => exact Or.inr ((away_tag .q6).append "6SER-periodic-return[continue]")
  | stopPort => exact Or.inr ((away_tag .q6).append "6SER-periodic-return[stop]")
  | fromHead => exact Or.inr ((away_tag .q6).append "6SER-direct-return[from-head]")
  | toQ0 => exact Or.inr ((away_tag .q6).append "6SER-direct-return[to-q0]")

private theorem seal_namespace_t (l : String) :
    Foreign (Tile.Construction.Prefix.SealLN.oddNamespace l) := by
  exact Or.inr ((((away_tag .q6).append "6SEAL-odd[").append l).append "]")

private theorem seal_port_t (a : Tile.Construction.Prefix.SealLN.Port) :
    Foreign (Tile.Construction.Prefix.SealLN.spell a) := by
  cases a with
  | launch => exact probe_label (.north (.lo false .head 3))
  | originalReset => exact Or.inl (reset_entry_noL true)
  | directReturn => exact Or.inr ((away_tag .q6).append "6SER-direct-return[to-q0]")
  | _ => exact seal_namespace_t _

private theorem core_t : FaceForeign Tile.Construction.FrameZero.Core.coreFamily := by
  intro i e l h
  rcases i with i | i | i | i | i | i
  · change (Tile.Construction.Prefix.OddFamily.stationTile i e).map
      Tile.Construction.Prefix.Spelling.labelSpell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact q6_label m
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.WorkingReset.recipe.gen_surjective i
    change Tile.Construction.Prefix.WorkingReset.recipe.gen i e = some l at h
    rw [← hr] at h
    exact reset_role_t r e l h
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.Return.recipe.gen_surjective i
    change Tile.Construction.Prefix.Return.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Tile.Construction.Prefix.Return.typedFaces r e).map
      Tile.Construction.Prefix.Return.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact return_port_t m
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.SealLN.recipe.gen_surjective i
    change Tile.Construction.Prefix.SealLN.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Tile.Construction.Prefix.SealLN.typedFaces r e).map
      Tile.Construction.Prefix.SealLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact seal_port_t m
  · change Tile.Construction.FrameZero.Probe.repair
      (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) e = some l at h
    have hbase :
        ∀ f m, (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) f = some m →
          Foreign m := by
      intro f m hm
      obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp hm
      exact probe_label a
    unfold Tile.Construction.FrameZero.Probe.repair at h
    split at h
    · simp only [Tile.Construction.Prefix.InventoryRepair.sideZeroFork] at h
      split_ifs at h
      · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
        exact Foreign.append (hbase _ m hm) "#side0" (by decide)
      · exact hbase e l h
    · exact hbase e l h
  · change (Tile.Construction.Prefix.ProbeResetLN.typedFaces i.val e).map
      Tile.Construction.Prefix.ProbeResetLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact probe_reset_port m

end Z10Source

/-- Every actual installed Z10B source is separated on the queried physical
face. The source decomposition keeps all seed, DROP and six core summands. -/
theorem z10b_source (j : Fin 4) (t : PhysicalTile 3 String)
    (member : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b j)).stock)
    (d : Direction 3) (label : String) (face : t d = some label) :
    'L' ∉ label.toList ∨ ¬ SourceNamespace.Ns label := by
  obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp member
  obtain ⟨base,actual,rfl⟩ := Tile.Construction.Labels.LabelOwnershipR1FrameZero.installed_sound j i
      d label face
  have foreign : Foreign base := by
    rcases actual with ⟨i,face⟩ | ⟨i,face⟩ | ⟨i,face⟩
    · exact Z10Source.seed_t i _ base face
    · exact Z10Source.drop_t i _ base face
    · exact Z10Source.core_t i _ base face
  rcases Foreign.append foreign (Tile.Construction.Frames.Frozen.suffix j)
      (by fin_cases j <;> decide) with noL | away
  · exact Or.inl noL
  · exact Or.inr away.outside

/-- The P5 replacement keeps its real terminal output; its other faces are
those of an actual old Z10B fork. The queried full source tile is not changed. -/
theorem seam_source (j : Fin 4) (b : Bool) (d : Direction 3)
    (label : String) (face : Tile.Construction.FrameZero.ApexSeamRepair.seamFork j b d =
        some label) :
    'L' ∉ label.toList ∨ ¬ SourceNamespace.Ns label := by
  by_cases output : d = Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir j
  · subst d
    rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_output] at face
    have stem := Tile.Construction.Family.OwnedFamHeads.seam_grammar (j + 2) b
    rw [Option.some.inj face] at stem
    exact Or.inr (not_headIn_of_stemIn (H := SourceNamespace.heads)
      (P := Tile.Construction.Family.OwnedFamHeads.seamStems) (by decide) stem)
  · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output j b d output] at face
    exact z10b_source j _ (Tile.Construction.FrameZero.ApexSeamRepair.oldFork_mem_framed_base j b) d
        label face

end Tile.Construction.Passes.Lift.LftCopyReceiver.StructuralForeign
namespace Tile.Construction.Passes.Lift.LftCopyReceiver
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace StationFace_unpaint
  StationFace_canon copyStationTile copyRouteTile)
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver
namespace Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace StationFace_unpaint
  StationFace_canon copyStationTile copyRouteTile)
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
open Tile.Construction.Travel.TrvStationOrient (rot)
open Tile.Construction.Family.OwnedCore

private theorem SourceInput.source_ns (q : SourceInput) : SourceNamespace.Ns q.label := by
  cases q with
  | liftStation p s b en hen => exact SourceNamespace.lift_station_head p s b en hen
  | liftRoute p k en hen => exact SourceNamespace.lift_route_head p k en hen
  | copyStation p j mu b en hen => exact SourceNamespace.copy_station_head p j mu b en hen
  | copyRoute p j mu en hen => exact SourceNamespace.copy_route_head p j mu en hen

private theorem SourceInput.framed_ns (q : SourceInput) (f : Fin 4) :
    SourceNamespace.Ns (Tile.Construction.Frames.Frozen.label f q.label) :=
  HeadIn.append q.source_ns _

private theorem SourceInput.framed_hasL (q : SourceInput) (f : Fin 4) :
    'L' ∈ (Tile.Construction.Frames.Frozen.label f q.label).toList := by
  rw [Tile.Construction.Frames.Frozen.label,String.toList_append]
  exact List.mem_append_left _ q.hasL

private theorem SourceInput.foreign_false (q : SourceInput) (f : Fin 4)
    (h : 'L' ∉ (Tile.Construction.Frames.Frozen.label f q.label).toList ∨
      ¬ SourceNamespace.Ns (Tile.Construction.Frames.Frozen.label f q.label)) : False := by
  rcases h with noL | outside
  · exact noL (q.framed_hasL f)
  · exact outside (q.framed_ns f)

private theorem SourceInput.q6e_ne (q : SourceInput) (j : Fin 4)
    (t : PhysicalTile 3 String)
    (ht : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6e j)).stock) (f : Fin 4) :
    t (rot f q.dir) ≠ some (Tile.Construction.Frames.Frozen.label f q.label) := by
  intro face
  exact q.foreign_false f (StructuralForeign.q6e_source j t ht _ _ face)

private theorem SourceInput.z10b_ne (q : SourceInput) (j : Fin 4)
    (t : PhysicalTile 3 String)
    (ht : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b j)).stock) (f : Fin 4) :
    t (rot f q.dir) ≠ some (Tile.Construction.Frames.Frozen.label f q.label) := by
  intro face
  exact q.foreign_false f (StructuralForeign.z10b_source j t ht _ _ face)

private theorem SourceInput.seam_ne (q : SourceInput) (j : Fin 4) (b : Bool)
    (f : Fin 4) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamFork j b (rot f q.dir) ≠
        some (Tile.Construction.Frames.Frozen.label f q.label) := by
  intro face
  exact q.foreign_false f (StructuralForeign.seam_source j b _ _ face)

/-- Repair-stock transfer preserves the actual full candidate u. Fresh
replacement and P5 replacement forks cannot answer an original source query. -/
private theorem SourceInput.star_mem_U0 (q : SourceInput) (f : Fin 4)
    (u : PhysicalTile 3 String)
        (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : u (rot f q.dir) = some (Tile.Construction.Frames.Frozen.label f q.label)) :
    u ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock := by
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff u).mp hu with
      ⟨old,_⟩ | fresh
  · rcases (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff u).mp old with
      ⟨original,_⟩ | ⟨j,b,_,rfl⟩
    · exact original
    · exact (q.seam_ne j b f face).elim
  · obtain ⟨a,j,i,rfl⟩ := (Tile.Construction.Passes.Delay.DepositRepairStock.mem_N_iff u).mp fresh
    exact (q.new_ne a j f i _ face).elim

/-- Reverse membership consumes the checked original source stock producer,
which already establishes P5 and deposit-deletion survival for the same tile. -/
private theorem SourceInput.framed_mem_star (q : SourceInput) (f : Fin 4) :
    Tile.Construction.Frames.Frozen.tile f q.tile ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  rw [← Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq]
  exact Tile.Construction.Intake.DeliveryPrefixStock.lft_mem_star f q.tile q.member

#check @SourceInput.star_mem_U0
#print axioms SourceInput.star_mem_U0
#check @SourceInput.framed_mem_star
#print axioms SourceInput.framed_mem_star

end Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily
namespace Tile.Construction.Passes.Lift.LftCopyReceiver
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace StationFace_unpaint
  StationFace_canon copyStationTile copyRouteTile)
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver
namespace Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace StationFace_unpaint
  StationFace_canon copyStationTile copyRouteTile)
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Travel.TrvStationOrient (rot)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

/-- A genuine CBP station label is outside every literal source head, in any frame.
The original template/side spelling keeps its physical frame and candidate. -/
private theorem station_not_source_ns
    (side : Fin 4) (i : (Tile.Construction.Passes.Cbp.Elbow.cbp side).Index)
    (e : Direction 3) (l : Bool × Tile.Construction.Select.Select.Label)
    (h : (Tile.Construction.Passes.Cbp.Elbow.cbp side).gen i e = some l)
    (frame : Fin 4) :
    ¬ SourceNamespace.Ns
      (Tile.Construction.Frames.Frozen.label frame (Tile.Construction.Family.SelectSpelling.spell
          side l)) := by
  have hlt := Tile.Construction.Passes.Cbp.FupFace.station_class_lt side i e l h
  unfold Tile.Construction.Family.SelectSpelling.spell Tile.Construction.Frames.Frozen.label
  cases hs : Tile.Construction.Family.SelectSpelling.nativeSpell? l.1 l.2 with
  | none =>
    obtain ⟨rest, hr⟩ := Tile.Construction.Passes.Cbp.FupFace.sideSpell_invalid side l.2.1
    simp only [Option.getD_none]
    rw [hr, String.append_assoc]
    exact Tile.Construction.Family.OwnedCore.not_headIn_of_sep (by decide)
  | some x =>
    obtain ⟨tail, rfl⟩ := Tile.Construction.Passes.Cbp.FupFace.template_pre l.1 l.2 hlt x hs
    obtain ⟨rest, hr⟩ := Tile.Construction.Passes.Cbp.FupFace.sideSpell_bf side tail
    simp only [Option.getD_some]
    rw [hr, String.append_assoc]
    exact Tile.Construction.Family.OwnedCore.not_headIn_of_sep (by decide)

/-- The `bterm` launch spelling already is a bare-north label. -/
private theorem bterm_launch_head (side : Fin 4) (parity : Bool) :
    Tile.Construction.Family.OwnedCore.HeadIn Tile.Construction.Passes.Out.BtermLiftCbp.HNorth
      (Tile.Construction.Family.SelectKeyedRoute.launchSpell side parity .bterm) := by
  fin_cases side <;> cases parity <;> exact ⟨"c43-r1-north", by decide, by decide⟩

/-- A CBP keyed-route label in the source namespace is exactly the `bterm`
launch, which is bare north. All `BF`/`FUP` spellings are separated against the
literal source heads; no global claim about north labels is used. -/
private theorem route_source_ns_launch
    (side : Fin 4) (e : Direction 3) (s : String)
    (hroute : Tile.Construction.Family.SelectKeyedRoute.baseAllows side e s)
    (frame : Fin 4)
    (hL : SourceNamespace.Ns (Tile.Construction.Frames.Frozen.label frame s)) :
    (∃ parity, s = Tile.Construction.Family.SelectKeyedRoute.launchSpell side parity .bterm) ∧
      Tile.Construction.Family.OwnedCore.HeadIn Tile.Construction.Passes.Out.BtermLiftCbp.HNorth
          (Tile.Construction.Frames.Frozen.label frame s) := by
  have htoString : ∀ s : String, toString s = s := fun _ => rfl
  have hMergeBF : ("c43-r1-" : String) ++ "BF" = "c43-r1-BF" := by decide
  obtain ⟨parity, key, p, hpf, hl⟩ := hroute
  by_cases hp : p = Tile.Construction.Family.SelectKeyedRoute.Port.launch
  · subst hp
    cases key with
    | bterm =>
      have hs : s = Tile.Construction.Family.SelectKeyedRoute.launchSpell side parity .bterm :=
        hl.symm
      refine ⟨⟨parity, hs⟩, ?_⟩
      rw [hs, Tile.Construction.Frames.Frozen.label]
      exact Tile.Construction.Family.OwnedCore.HeadIn.append (bterm_launch_head side parity) _
    | align =>
      exfalso
      have hl' : s = "c43-r1-BF" ++
          (toString side.val ++ ":north[north17[base,lo[" ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ "," ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ ":kH.al,3]]]") := by
        rw [← hl]; unfold Tile.Construction.Family.SelectKeyedRoute.spell
          Tile.Construction.Family.SelectKeyedRoute.launchSpell
        simp only [htoString, ← String.append_assoc]
        rw [hMergeBF]
        simp [String.append_assoc]
      rw [hl', Tile.Construction.Frames.Frozen.label, String.append_assoc] at hL
      exact Tile.Construction.Family.OwnedCore.not_headIn_of_sep (by decide) hL
    | pace =>
      exfalso
      have hl' : s = "c43-r1-BF" ++
          (toString side.val ++ ":north[north17[base,lo[" ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ "," ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ ":kH.pa,3]]]") := by
        rw [← hl]; unfold Tile.Construction.Family.SelectKeyedRoute.spell
          Tile.Construction.Family.SelectKeyedRoute.launchSpell
        simp only [htoString, ← String.append_assoc]
        rw [hMergeBF]
        simp [String.append_assoc]
      rw [hl', Tile.Construction.Frames.Frozen.label, String.append_assoc] at hL
      exact Tile.Construction.Family.OwnedCore.not_headIn_of_sep (by decide) hL
    | fup =>
      exfalso
      have hl' : s = "c43-r1-FUP" ++
          (toString side.val ++ ":north[north17[base,lo[" ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ "," ++
            Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ ":kFUP.1,3]]]") := by
        rw [← hl]; unfold Tile.Construction.Family.SelectKeyedRoute.spell
          Tile.Construction.Family.SelectKeyedRoute.launchSpell
        simp only [htoString, ← String.append_assoc]
        rw [show ("c43-r1-" : String) ++ "FUP" = "c43-r1-FUP" by decide]
        simp [String.append_assoc]
      rw [hl', Tile.Construction.Frames.Frozen.label, String.append_assoc] at hL
      exact Tile.Construction.Family.OwnedCore.not_headIn_of_sep (by decide) hL
  · exfalso
    have hl' : s = "c43-r1-BF" ++
        (toString side.val ++ ":" ++ Tile.Construction.Family.SelectKeyedRoute.stem parity p ++
          "#" ++ Tile.Construction.Family.SelectKeyedRoute.keyName key) := by
      rw [← hl]
      cases p with
      | launch => exact absurd rfl hp
      | _ =>
        simp [Tile.Construction.Family.SelectKeyedRoute.spell, String.append_assoc, htoString]
    rw [hl', Tile.Construction.Frames.Frozen.label, String.append_assoc] at hL
    exact Tile.Construction.Family.OwnedCore.not_headIn_of_sep (by decide) hL

/-- The genuine `bterm` launch alias of a LIFT station label has the original
initial-LU receiving direction `zm`; the alias label is compared, not assumed. -/
private theorem liftStation_alias_dir
    (p : Parity) (s : Tile.Construction.Passes.Lift.Lft1Control.State) (b : Bool)
    (en : Ent) (hen : en ∈ Tile.Construction.Passes.Lift.Lift1J.ents p b
        (Tile.Construction.Passes.Lift.Lft1Control.written s b))
    (p' : Parity)
    (h : Tile.Construction.Passes.Lift.Lift1J.spellG (Tile.Construction.Passes.Lift.Lift1J.tag p s b
        (Tile.Construction.Passes.Lift.Lift1J.inLab en)) =
      Tile.Construction.Passes.Out.BtermLiftContact.initialLabel p') :
    en.ind = zm := by
  have hcanon :
      Tile.Construction.Passes.Delay.SpellFaithful2.CanonB
          (Tile.Construction.Passes.Lift.Lift1J.tag p s b
          (Tile.Construction.Passes.Lift.Lift1J.inLab en)) = true :=
    SourceSeparation.query_canonical p s b en hen
  have hcanon' : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB
      (Tile.Construction.Passes.Lift.Lift1J.GLab.rdr p'
          Tile.Construction.Passes.Lift.Lft1Control.initial (.lo false 3)) = true := by
    cases p' <;> decide
  have hspell : Tile.Construction.Passes.Lift.Lift1J.spellG
      (Tile.Construction.Passes.Lift.Lift1J.tag p s b (Tile.Construction.Passes.Lift.Lift1J.inLab
      en)) =
      Tile.Construction.Passes.Lift.Lift1J.spellG (Tile.Construction.Passes.Lift.Lift1J.GLab.rdr p'
          Tile.Construction.Passes.Lift.Lft1Control.initial (.lo false 3)) := by
    simpa only [Tile.Construction.Passes.Out.BtermLiftContact.initialLabel,
        Tile.Construction.Passes.Lift.Lift1J.spellG] using h
  have hgamma := Tile.Construction.Passes.Delay.SpellFaithful2.spellG_inj
      Tile.Construction.Family.FStationCodebook.liftName
    Tile.Construction.Family.FStationCodebook.liftFinal _ _ hcanon hcanon' hspell
  have hrecv := (Tile.Construction.Passes.Lift.Lift1J.recv_in p s b
    (Tile.Construction.Passes.Lift.Lift1J.allShapes p b
        (Tile.Construction.Passes.Lift.Lft1Control.written s b)) en hen).2
  calc en.ind = Tile.Construction.Passes.Lift.Lift1J.dirG
          (Tile.Construction.Passes.Lift.Lift1J.tag p s b
          (Tile.Construction.Passes.Lift.Lift1J.inLab en)) := hrecv.symm
    _ = Tile.Construction.Passes.Lift.Lift1J.dirG (Tile.Construction.Passes.Lift.Lift1J.GLab.rdr p'
        Tile.Construction.Passes.Lift.Lft1Control.initial (.lo false 3)) := by
      rw [hgamma]
    _ = zm := rfl

/-- No CBP tile of any side carries an actual LIFT1/COPY receiver label on the
source-framed receiving face. The stationary/route candidate is retained and
classified against the checked query heads; the genuine `bterm`-to-initial-LIFT
alias survives and is excluded by the physical producer `zp`/receiver `zm`
conflict. -/
private theorem SourceInput.cbp_ne (q : SourceInput) (side : Fin 4)
    (t : PhysicalTile 3 String)
    (ht : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.cbp side)).stock)
    (f : Fin 4) :
    t (rot f q.dir) ≠ some (Tile.Construction.Frames.Frozen.label f q.label) := by
  intro hface
  have hqsafe : Tile.Construction.Travel.TrvComponentOrient.FrameSafe q.label :=
    Tile.Construction.Passes.Lift.LftCopyGrammar.recvLft_safe q.label q.dir q.receiving
  have hLq : SourceNamespace.Ns (Tile.Construction.Frames.Frozen.label f q.label) := q.framed_ns f
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  obtain ⟨s, hnat, hlab⟩ :=
    Tile.Construction.Labels.LabelOwnershipCBP.installed_sound side i (rot f q.dir)
      (Tile.Construction.Frames.Frozen.label f q.label) hface
  have hL : SourceNamespace.Ns
      (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          s) := by
    rw [hlab]
    exact hLq
  rcases hnat with hstat | hroute
  · obtain ⟨i', l, hgen, hspell⟩ := hstat
    exact station_not_source_ns side i' _ l hgen _
      (by rwa [← hspell] at hL)
  · obtain ⟨hlaunch, hnorth⟩ :=
      route_source_ns_launch side _ s hroute (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          hL
    obtain ⟨parity, hs⟩ := hlaunch
    have hzp : (Tile.Construction.Family.FrameAction.dirPerm
        (Tile.Construction.Native.QT.rhoPow (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
            side).val)).symm
          (rot f q.dir) = zp :=
      Tile.Construction.Passes.Out.BtermLiftCbp.route_bare_north_face side _ s hroute
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) hnorth
    let p' : Parity := Tile.Construction.Passes.Delay.Control.Parity.ofBool (!parity)
    have hsInit : s = Tile.Construction.Passes.Out.BtermLiftContact.initialLabel p' := by
      rw [hs, ← Tile.Construction.Passes.Out.BtermLiftContact.initialLabel_launch side parity]
    have hsf : Tile.Construction.Travel.TrvComponentOrient.FrameSafe s := by
      rw [hsInit]
      exact Or.inl
        (Tile.Construction.Passes.Lift.Lft1StationOrient.northPort_endsBr
          (Tile.Construction.Passes.Lift.Lft1Spelling.NorthPort.lo p'
              Tile.Construction.Passes.Lift.Lft1Control.initial 3))
    obtain ⟨hframe, hbase⟩ :=
      Tile.Construction.Travel.TrvComponentOrient.frame_eq hsf hqsafe hlab
    have hqInit : q.label = Tile.Construction.Passes.Out.BtermLiftContact.initialLabel p' :=
      hbase.symm.trans hsInit
    have hqzp : q.dir = zp := by
      have hdir : (Tile.Construction.Family.FrameAction.dirPerm
          (Tile.Construction.Native.QT.rhoPow (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
              side).val)).symm
            (rot f q.dir) = q.dir := by
        rw [hframe]
        simpa only [Tile.Construction.Travel.TrvStationOrient.rot] using
          (Equiv.symm_apply_apply
            (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
                f.val)) q.dir)
      exact hdir.symm.trans hzp
    cases q with
    | liftStation p st b en hen =>
      have hgammaInit :
          Tile.Construction.Passes.Lift.Lift1J.spellG (Tile.Construction.Passes.Lift.Lift1J.tag p st
              b (Tile.Construction.Passes.Lift.Lift1J.inLab en)) =
            Tile.Construction.Passes.Out.BtermLiftContact.initialLabel p' := by
        calc Tile.Construction.Passes.Lift.Lift1J.spellG (Tile.Construction.Passes.Lift.Lift1J.tag p
            st b (Tile.Construction.Passes.Lift.Lift1J.inLab en))
            = SourceInput.label (.liftStation p st b en hen) := rfl
          _ = Tile.Construction.Passes.Out.BtermLiftContact.initialLabel p' := hqInit
      have hdirzm := liftStation_alias_dir p st b en hen p' hgammaInit
      exact (by decide : (zm : Direction 3) ≠ zp) (hdirzm.symm.trans hqzp)
    | liftRoute p key en hen =>
      have hshallow : Tile.Construction.Passes.Lift.SpellFaithful.Shallow
          (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en) := actual_shallow en hen
      have hne := Tile.Construction.Passes.Out.BtermLiftContact.route_label_ne_initial p' p key
        (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en) hshallow
      apply hne
      calc Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p key
              (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en)
          = SourceInput.label (.liftRoute p key en hen) := rfl
        _ = Tile.Construction.Passes.Out.BtermLiftContact.initialLabel p' := hqInit
    | copyStation p j mu b en hen =>
      have hrecv : Tile.Construction.Passes.Lift.LftCopyGrammar.RecvCopy
          (SourceInput.label (.copyStation p j mu b en hen)) en.ind :=
        Or.inl ⟨p, j, mu, b, _, NativeReflection.station_face p b en hen, rfl,
          (NativeReflection.station_recv p b en hen).2⟩
      have hbad := Tile.Construction.Passes.Out.BtermLiftContact.not_recvCopy_initial p' en.ind
      apply hbad
      rw [← hqInit]
      exact hrecv
    | copyRoute p j mu en hen =>
      have allE := NativeReflection.actual_sub_all en hen
      have hrecv : Tile.Construction.Passes.Lift.LftCopyGrammar.RecvCopy
          (SourceInput.label (.copyRoute p j mu en hen)) en.ind :=
        Or.inr ⟨p, j, mu, _, NativeReflection.route_face en allE, rfl,
          (Tile.Construction.Passes.Lift.Lift1RouteJ.recvR_in p .D en allE).2⟩
      have hbad := Tile.Construction.Passes.Out.BtermLiftContact.not_recvCopy_initial p' en.ind
      apply hbad
      rw [← hqInit]
      exact hrecv

#check @SourceInput.cbp_ne
#print axioms SourceInput.cbp_ne


/-- Every original inventory family is consumed at the exact queried face.
The only retained family is the actual mixed LIFT1/COPY source component. -/
private theorem u0_input_fibre (q : SourceInput) (u : PhysicalTile 3 String)
    (member : u ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock) (f : Fin 4)
    (face : u (rot f q.dir)=some (Tile.Construction.Frames.Frozen.label f q.label)) :
    u=Tile.Construction.Frames.Frozen.tile f q.tile := by
  obtain ⟨family,member⟩ := (Tile.Construction.Family.Inventory.mem_stock
      (I := Tile.Construction.Labels.Inventory.r5Inventory)).mp member
  by_cases isF : ∃ j, family=Tile.Construction.Labels.Inventory.Fam.f j
  · obtain ⟨j,rfl⟩ := isF
    exact f_input_fibre q j u member f face
  by_cases isCbp : ∃ side, family=Tile.Construction.Labels.Inventory.Fam.cbp side
  · obtain ⟨side,rfl⟩ := isCbp
    exact (q.cbp_ne side u member f face).elim
  by_cases isEven : ∃ j, family=Tile.Construction.Labels.Inventory.Fam.q6e j
  · obtain ⟨j,rfl⟩ := isEven
    exact (q.q6e_ne j u member f face).elim
  by_cases isCore : ∃ j, family=Tile.Construction.Labels.Inventory.Fam.z10b j
  · obtain ⟨j,rfl⟩ := isCore
    exact (q.z10b_ne j u member f face).elim
  have free := SourceNamespace.regular_free family
    (fun j h => isF ⟨j,h⟩) (fun j h => isEven ⟨j,h⟩)
    (fun j h => isCore ⟨j,h⟩) (fun side h => isCbp ⟨side,h⟩)
  exact (free u member _ _ face (q.framed_ns f)).elim

/-- Exact whole-star fibre for the same original full source tile. Forward
ownership and reverse repair survival are both produced internally. -/
private theorem SourceInput.star_fibre (q : SourceInput) (f : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre (rot f q.dir)
      (some (Tile.Construction.Frames.Frozen.label f q.label))={Tile.Construction.Frames.Frozen.tile
                                                      f q.tile} := by
  ext u
  rw [Tile.Construction.Family.Inventory.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨member,face⟩
    exact u0_input_fibre q u (q.star_mem_U0 f u member face) f face
  · rintro rfl
    exact ⟨q.framed_mem_star f,q.framed_input f⟩

/-- Complete original LIFT1 station receiving fibre, with every original
semantic state and full tile, in the installed star inventory. -/
theorem star_lift_station (p : Parity) (s : Tile.Construction.Passes.Lift.Lft1Control.State)
    (b : Bool)
    (en : Ent) (hen : en ∈ ents p b (Tile.Construction.Passes.Lift.Lft1Control.written s b))
        (f : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre (rot f en.ind)
      (some (Tile.Construction.Frames.Frozen.label f (spellG (tag p s b (inLab en))))) =
      {Tile.Construction.Frames.Frozen.tile f
          (Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p s b en)} :=
  SourceInput.star_fibre (.liftStation p s b en hen) f

/-- Complete receiving fibre of every actually emitted LIFT1 route entry.
The prospective terminal LU is treated by its literal handoff instead. -/
theorem star_lift_route (p : Parity) (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR) (hen : en ∈ SourceMembership.actualE)
        (f : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre (rot f en.ind)
      (some
          (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR
          p key (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en)))) =
      {Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Lift.Lft1RouteOrient.rTile p
          key en)} :=
  SourceInput.star_fibre (.liftRoute p key en hen) f

/-- Whole-star original COPY station fibre retains both pass and mode and
constructs membership in the original word-generated source stock. -/
theorem star_copy_station (p : Parity) (pass : Pass) (mu : Mode) (b : Bool)
    (en : Ent) (hen : en ∈ ents p b b) (f : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre (rot f en.ind)
      (some (Tile.Construction.Frames.Frozen.label f (spellG2 pass mu
          (tag p identityState b (inLab en))))) =
      {Tile.Construction.Frames.Frozen.tile f (copyStationTile p pass mu b en)} :=
  SourceInput.star_fibre (.copyStation p pass mu b en hen) f

/-- Whole-star original COPY emitted-route fibre, with its complete
coloured tile and actual pass/mode source fields preserved. -/
theorem star_copy_route (p : Parity) (pass : Pass) (mu : Mode)
    (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR) (hen : en ∈ SourceMembership.actualE)
        (f : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre (rot f en.ind)
      (some
          (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
        (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p pass mu)
            (Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en)))) =
      {Tile.Construction.Frames.Frozen.tile f (copyRouteTile p pass mu en)} :=
  SourceInput.star_fibre (.copyRoute p pass mu en hen) f

end Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily
namespace Tile.Construction.Passes.Lift.LftCopyReceiver
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace StationFace_unpaint
  StationFace_canon copyStationTile copyRouteTile)
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver
namespace Tile.Construction.Passes.Lift.LftCopyReceiver.SourceGeometry
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace StationFace_unpaint
  StationFace_canon copyStationTile copyRouteTile)
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

open Tile.Construction.Passes.Lift.Lift1RouteJ
open Tile.Construction.Passes.Out.BtermLiftJ (Pt P blk GoodRoute nbr_P mv_add mem_dirs blk_sub)
open SourceMembership (actualE)

variable {L' : Type} [DecidableEq L']

private theorem actual_all (en : EntR) (member : en ∈ actualE) : en ∈ allE := by
  simp only [actualE, allE, List.mem_append] at *
  tauto

/-- Original block checking needs receiving and blank-face laws only for
emitted producer entries. The final target may be the real complete LU;
no outgoing or blank-face law is imposed on that terminal tile. -/
theorem block_good (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
    (Bl : List Pt) (nx : EntR) (s : Pt)
    (hout : ∀ en ∈ actualE, ∀ n ∈ allE, n.ind.opposite ≠ en.ind →
      en.t n.ind.opposite = some (inLabR n) →
      incomingTiles S (M en.t) n.ind.opposite = {M n.t})
    (hblank : ∀ en ∈ actualE, ∀ e, e ≠ en.ind → en.t e = none → incomingTiles S (M en.t) e = ∅)
    (hnx : ∃ n ∈ allE, n.t = nx.t ∧ n.ind = nx.ind) :
    ∀ (pred : Pt) (L : List EntR), (∀ x ∈ L, x ∈ actualE) → blockCk Bl nx pred L = true →
      GoodRoute S (blk s Bl) (P (pred + s)) (L.map (mvS M s) ++ [mvS M s nx])
  | _, [], _, _ => trivial
  | pred, [en], hsub, h => by
    have hen := hsub en (by simp)
    obtain ⟨n, hn, hnt, hni⟩ := hnx
    simp only [blockCk, stepR, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
      List.all_eq_true] at h
    obtain ⟨⟨⟨hmv, hlab⟩, hne⟩, hall⟩ := h
    have hl : inLabR nx = inLabR n := by simp [inLabR, hnt, hni]
    refine ⟨⟨nx.ind.opposite, ?_, ?_, fun e he => ?_⟩, trivial⟩
    · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, mvS]
      rw [nbr_P, mv_add, hmv]
    · simp only [mvS]
      rw [← hni, ← hnt]
      exact hout en hen n hn (by rw [hni]; exact hne) (by rw [hni, hlab, hl])
    · have := hall e (mem_dirs e)
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq,
        Option.isNone_iff_eq_none, List.contains_iff_mem] at this
      rcases this with (((h1 | ⟨h2, h3⟩) | ⟨h4, h5⟩) | h6)
      · exact absurd h1 he
      · left; simp only [mvS]; rw [nbr_P, mv_add, h3]
      · right; right; exact hblank en hen e h4 h5
      · right; left
        simp only [mvS]
        rw [nbr_P, mv_add]
        exact List.mem_toFinset.mpr (List.mem_map_of_mem h6)
  | pred, en :: en' :: rest, hsub, h => by
    have hen := hsub en (by simp)
    have hen' := hsub en' (by simp)
    simp only [blockCk, stepR, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
      List.all_eq_true] at h
    obtain ⟨⟨⟨⟨hmv, hlab⟩, hne⟩, hall⟩, hrest⟩ := h
    refine ⟨⟨en'.ind.opposite, ?_, hout en hen en' (actual_all en' hen') hne hlab, fun e he => ?_⟩,
        ?_⟩
    · simp only [List.map_cons, List.cons_append, mvS]
      rw [nbr_P, mv_add, hmv]
    · have := hall e (mem_dirs e)
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq,
        Option.isNone_iff_eq_none, List.contains_iff_mem] at this
      rcases this with (((h1 | ⟨h2, h3⟩) | ⟨h4, h5⟩) | h6)
      · exact absurd h1 he
      · left; simp only [mvS]; rw [nbr_P, mv_add, h3]
      · right; right; exact hblank en hen e h4 h5
      · right; left
        simp only [mvS]
        rw [nbr_P, mv_add]
        exact List.mem_toFinset.mpr (List.mem_map_of_mem h6)
    · have := block_good S M Bl nx s hout hblank hnx en.c (en' :: rest)
        (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hrest
      simpa [mvS] using this


attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

/-- The five original blocks retain their checked cells and blockers. Only
the unused producer premise on the terminal LU has been removed. -/
theorem good_routeM (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
    (hout : ∀ en ∈ actualE, ∀ n ∈ allE, n.ind.opposite ≠ en.ind →
      en.t n.ind.opposite = some (inLabR n) →
      incomingTiles S (M en.t) n.ind.opposite = {M n.t})
    (hblank : ∀ en ∈ actualE, ∀ e, e ≠ en.ind → en.t e = none → incomingTiles S (M en.t) e = ∅)
    (n : ℕ) (hn : 1 ≤ n) :
    GoodRoute S (BR n) (P ((31, 1, 0) + sh32 ((n : ℤ) - 1))) (routeM M n) := by
  obtain ⟨hT, hLt, hLf, hWc, hWl, hH⟩ := block_facts
  obtain ⟨sT, sLt, sLf, sW, sH⟩ := sub_allE
  have aT : ∀ x ∈ eT, x ∈ actualE := by
    intro x hx; simp only [actualE, List.mem_append]; tauto
  have aLt : ∀ x ∈ eLo true, x ∈ actualE := by
    intro x hx; simp only [actualE, List.mem_append]; tauto
  have aLf : ∀ x ∈ eLo false, x ∈ actualE := by
    intro x hx; simp only [actualE, List.mem_append]; tauto
  have aW : ∀ x ∈ eW, x ∈ actualE := by
    intro x hx; simp only [actualE, List.mem_append]; tauto
  have aH : ∀ x ∈ eH, x ∈ actualE := by
    intro x hx; simp only [actualE, List.mem_append]; tauto
  obtain ⟨eTl, eLt, eLf, eWl, nW, nH, nLt, nLf⟩ := ends_facts
  have bg := fun Bl nx s (hnx : ∃ n ∈ allE, n.t = EntR.t nx ∧ n.ind = EntR.ind nx) =>
    block_good S M Bl nx s hout hblank hnx
  have hseg := good_segG S M eLo eW eH luE n
    (fun f s => GoodRoute.mono (blk_sub (by simp)) _ _
      (bg [] (headE eW) s ⟨_, headE_mem sW, rfl, rfl⟩ (31, 8, 5) (eLo f)
        (by cases f <;> assumption) (by cases f <;> assumption)))
    (fun m hm1 hmn => by
      have h := bg [(-1, 8, 6)] (shE (-32) (headE (eLo false))) (sh32 (m : ℤ))
        ⟨_, headE_mem sLf, rfl, rfl⟩ (30, 8, 5) eW aW hWc
      rw [mvS_shE] at h
      refine GoodRoute.mono (blk_sub ?_) _ _ h
      intro c hc; simp only [List.mem_singleton] at hc; subst hc
      rw [guide_shift m hm1]
      exact mem_BR (List.mem_append_left _ (List.mem_map.mpr
          ⟨m - 1, List.mem_range.mpr (by omega), rfl⟩)))
    (GoodRoute.mono (blk_sub (by
      intro c hc; simp only [List.mem_singleton] at hc; subst hc
      rw [sh32_zero, add_zero]
      exact mem_BR (by simp [blockersR]))) _ _
      (bg [(-1, 8, 4)] (headE eH) (sh32 0) ⟨_, headE_mem sH, rfl, rfl⟩ (30, 8, 5) eW aW hWl))
    (GoodRoute.mono (blk_sub (by simp)) _ _
      (bg [] luE (sh32 0) ⟨_, luE_mem, rfl, rfl⟩ (-1, 8, 5) eH aH hH))
    (fun f => by cases f <;> assumption) eWl nW nH (fun f => by cases f <;> assumption)
    n le_rfl
  have hTg := GoodRoute.mono (blk_sub (B := BR n) (by
    intro c hc; simp only [List.mem_singleton] at hc; subst hc
    rw [guide_shift' n hn]
    exact mem_BR (List.mem_append_left _ (List.mem_map.mpr
        ⟨n - 1, List.mem_range.mpr (by omega), rfl⟩)))) _ _
    (bg [(31, 8, 6)] (headE (eLo true)) (sh32 ((n : ℤ) - 1)) ⟨_, headE_mem sLt, rfl, rfl⟩
      (31, 1, 0) eT aT hT)
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hd : decide (n' + 1 = n' + 1) = true := by simp
  have hs : sh32 (((n' + 1 : ℕ) : ℤ) - 1) = sh32 (n' : ℤ) := by push_cast; ring_nf
  rw [routeM, segG_succ, hd, List.map_append, List.append_assoc, List.append_assoc,
    map_cons_head _ (eLo true) nLt]
  rw [hs] at hTg ⊢
  refine glue eT _ _ _ _ (31, 8, 5) eTl hTg ?_
  intro en _ hc
  have := hseg
  rw [segG_succ, hd, List.map_append, List.append_assoc, List.append_assoc,
    map_cons_head _ (eLo true) nLt] at this
  rw [show (mvS M (sh32 (n' : ℤ)) en).1 = P ((31, 8, 5) + sh32 (n' : ℤ)) by simp [mvS, hc]]
  rw [show (((n' + 1 : ℕ) : ℤ) - 1) = (n' : ℤ) by push_cast; ring] at this
  simpa only [headM, List.append_assoc] using this

open Tile.Construction.Passes.Out.BtermLiftJ (routeOK_of_good P_injective)

end Tile.Construction.Passes.Lift.LftCopyReceiver.SourceGeometry
namespace Tile.Construction.Passes.Lift.LftCopyReceiver
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace StationFace_unpaint
  StationFace_canon copyStationTile copyRouteTile)
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

end Tile.Construction.Passes.Lift.LftCopyReceiver
namespace Tile.Construction.Passes.Lift.LftCopyReceiver.Terminal
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)
open Tile.Construction.Passes.Lift.LftCopyGrammar (Pass Mode Parity StationFace StationFace_unpaint
  StationFace_canon copyStationTile copyRouteTile)
open Tile.Construction.Passes.Lift.CopyFamily (identityState passName passKey)

/-- The last original COPY pass answers its actual TRAVEL launch with the
complete first reader. The query carries the COPY source's outer frame;
there is no intrinsic DELAY gate rotation at this handoff. -/
theorem copy1_launch_fibre (f : Fin 4) (p : Parity) (mu : Mode) :
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.fibre zm
      (some
          (Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p 1 mu))) =
      {Tile.Construction.Passes.Delay.DepositTravelBoundary.renderedLU f (if mu then .T else .D)
          p.flip} := by
  have launch : Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p 1 mu =
      Tile.Construction.Family.F0DelayTagged.gateBase (if mu then .T else .D) p.flip := by
    change Tile.Construction.Travel.TrvRoute.trvLaunch p.flip (if mu then .T else .D) = _
    cases mu
    · exact Tile.Construction.Passes.Delay.DepositTravelBoundary.initial_lo3 .D p.flip
    · exact Tile.Construction.Passes.Delay.DepositTravelBoundary.initial_lo3 .T p.flip
  rw [launch, Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame,
    ← Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame]
  exact Tile.Construction.Passes.Delay.DepositRepairFibres.travel_gate_fibre f
      (if mu then .T else .D) p.flip

end Tile.Construction.Passes.Lift.LftCopyReceiver.Terminal


#check @Tile.Construction.Passes.Lift.LftCopyReceiver.Colour.station_inj
#print axioms Tile.Construction.Passes.Lift.LftCopyReceiver.Colour.station_inj
#check @Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.station_mem
#print axioms Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.station_mem

#check @Tile.Construction.Passes.Lift.LftCopyReceiver.Colour.route_inj
#print axioms Tile.Construction.Passes.Lift.LftCopyReceiver.Colour.route_inj
#check @Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.route_mem
#print axioms Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.route_mem

#check @Tile.Construction.Passes.Lift.LftCopyReceiver.NativeReflection.copy_station
#print axioms Tile.Construction.Passes.Lift.LftCopyReceiver.NativeReflection.copy_station
#check @Tile.Construction.Passes.Lift.LftCopyReceiver.NativeReflection.copy_route
#print axioms Tile.Construction.Passes.Lift.LftCopyReceiver.NativeReflection.copy_route

#check @Tile.Construction.Passes.Lift.LftCopyReceiver.NativeReflection.lift_station
#print axioms Tile.Construction.Passes.Lift.LftCopyReceiver.NativeReflection.lift_station
#check @Tile.Construction.Passes.Lift.LftCopyReceiver.NativeReflection.lift_route
#print axioms Tile.Construction.Passes.Lift.LftCopyReceiver.NativeReflection.lift_route

#check @Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.old_copy_station_ne
#print axioms Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.old_copy_station_ne
#check @Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.old_route_copy_station_ne
#print axioms
    Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.old_route_copy_station_ne
#check @Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.old_station_copy_route_ne
#print axioms
    Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.old_station_copy_route_ne
#check @Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.old_route_copy_route_ne
#print axioms Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.old_route_copy_route_ne

#check @Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.station_route_ne
#print axioms Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.station_route_ne
#check @Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.copy_station_route_ne
#print axioms Tile.Construction.Passes.Lift.LftCopyReceiver.SourceSeparation.copy_station_route_ne

#check @Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.routeR_actual
#print axioms Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.routeR_actual

#check @Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.lift_route_cases
#print axioms Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.lift_route_cases

#check @Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.lift_route_mem
#print axioms Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.lift_route_mem

#check @Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.copy_cases
#print axioms Tile.Construction.Passes.Lift.LftCopyReceiver.SourceMembership.copy_cases

#check @Tile.Construction.Passes.Lift.LftCopyReceiver.SourceNamespace.lift_station_head
#print axioms Tile.Construction.Passes.Lift.LftCopyReceiver.SourceNamespace.lift_station_head

#check @Tile.Construction.Passes.Lift.LftCopyReceiver.SourceNamespace.lift_route_head
#print axioms Tile.Construction.Passes.Lift.LftCopyReceiver.SourceNamespace.lift_route_head

#check @Tile.Construction.Passes.Lift.LftCopyReceiver.SourceNamespace.copy_station_head
#print axioms Tile.Construction.Passes.Lift.LftCopyReceiver.SourceNamespace.copy_station_head

#check @Tile.Construction.Passes.Lift.LftCopyReceiver.SourceNamespace.copy_route_head
#print axioms Tile.Construction.Passes.Lift.LftCopyReceiver.SourceNamespace.copy_route_head

#check @Tile.Construction.Passes.Lift.LftCopyReceiver.SourceNamespace.regular_free
#print axioms Tile.Construction.Passes.Lift.LftCopyReceiver.SourceNamespace.regular_free

#check @Tile.Construction.Passes.Lift.LftCopyReceiver.StructuralForeign.q6e_source
#print axioms Tile.Construction.Passes.Lift.LftCopyReceiver.StructuralForeign.q6e_source

#check @Tile.Construction.Passes.Lift.LftCopyReceiver.StructuralForeign.z10b_source
#print axioms Tile.Construction.Passes.Lift.LftCopyReceiver.StructuralForeign.z10b_source

#check @Tile.Construction.Passes.Lift.LftCopyReceiver.StructuralForeign.seam_source
#print axioms Tile.Construction.Passes.Lift.LftCopyReceiver.StructuralForeign.seam_source

#check @Tile.Construction.Passes.Lift.LftCopyReceiver.Terminal.copy1_launch_fibre
#print axioms Tile.Construction.Passes.Lift.LftCopyReceiver.Terminal.copy1_launch_fibre

#check @Tile.Construction.Passes.Lift.LftCopyReceiver.SourceGeometry.good_routeM
#print axioms Tile.Construction.Passes.Lift.LftCopyReceiver.SourceGeometry.good_routeM

#check @Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_lift_station
#print axioms Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_lift_station

#check @Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_lift_route
#print axioms Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_lift_route

#check @Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_copy_station
#print axioms Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_copy_station

#check @Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_copy_route
#print axioms Tile.Construction.Passes.Lift.LftCopyReceiver.NativeFamily.star_copy_route
