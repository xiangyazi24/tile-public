/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarLftCopyGrammar
import Tile.Section4.Round3.R5StarFStationCodebook
import Tile.Section4.Round3.G10PaintLiftStock
import Tile.Section4.Round3.R5StarTrvStationInverse
import Tile.Section4.Round3.R5StarFReceivingCompat
import Tile.Section4.Round3.R5StarTdmCrossOrient
import Tile.Section4.U4.DelayDepositOldBoundary
import Tile.Section4.Round3.R5StarFirstLNReceiver
import Tile.Section4.U4.DelayDepositRepairInternal
import Tile.Section4.Round3.R5StarDeliveryPrefixStock
import Tile.Section4.U4.DelayDepositRepairFibres
import Tile.Section4.Round3.R5StarBtermLiftRegistration
import Tile.Section4.U4.DelayStructuralFaceSupport

/-! Directed receivers for the original LIFT1/COPY sources.
The first source unit retains the COPY colour and constructs membership in
its installed word-generated stock. Terminal TRV handoff is separate. -/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarLftCopyReceiver
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open R5Lift1J (LL GLab Ent ents tag relabel spellG spellG2 inLab)
open R5StarLftCopyGrammar (Pass Mode Parity StationFace StationFace_unpaint
  StationFace_canon copyStationTile copyRouteTile)
open LiftCopyR5Family (identityState passName passKey)

namespace Colour

private theorem state_prefix {j j' : Pass} {tail tail' : List Char}
    (h : (passName j).toList ++ tail = (passName j').toList ++ tail') : j = j' := by
  fin_cases j <;> fin_cases j' <;>
    simp [passName, LiftCopyR5Family.passNumber,
      show Nat.toDigits 10 2 = ['2'] from rfl,
      show Nat.toDigits 10 3 = ['3'] from rfl] at h ⊢

private theorem key_prefix {j j' : Pass} {tail tail' : List Char}
    (h : (passKey j).toList ++ tail = (passKey j').toList ++ tail') : j = j' := by
  fin_cases j <;> fin_cases j' <;>
    simp [passKey, LiftCopyR5Family.passNumber,
      show Nat.toDigits 10 2 = ['2'] from rfl,
      show Nat.toDigits 10 3 = ['3'] from rfl] at h ⊢

private theorem mode_inj {j : Pass} {mu mu' : Mode} {s : String}
    (h : LiftCopyR5Family.copySpell j mu s = LiftCopyR5Family.copySpell j mu' s) :
    mu = mu' := by
  have h := congrArg String.toList h
  dsimp only [LiftCopyR5Family.copySpell, LiftCopyR5Family.modeSpell] at h
  simp only [String.toList_append, List.append_assoc, List.append_cancel_left_eq] at h
  cases mu <;> cases mu' <;> simp [LiftCopyR5Family.modeName] at h ⊢

private theorem base_pass (p : Parity) (b : Bool) (l : LL)
    (notShear : ∀ a k, l ≠ .shear a k) (notMissing : l ≠ .missing)
    {j j' : Pass} {mu mu' : Mode}
    (h : LiftCopyR5Family.copySpell j mu (R5Lift1J.baseL p identityState b l) =
      LiftCopyR5Family.copySpell j' mu' (R5Lift1J.baseL p identityState b l)) : j = j' := by
  simp only [R5StarLftCopyGrammar.SourceWord.baseL_word] at h
  rw [R5StarLftCopyGrammar.SourceWord.copySpell_word j mu _
    (R5StarLftCopyGrammar.SourceWord.baseWord_good p b l),
    R5StarLftCopyGrammar.SourceWord.copySpell_word j' mu' _
    (R5StarLftCopyGrammar.SourceWord.baseWord_good p b l)] at h
  cases l <;> (try cases ‹LiftLft1R5Spelling.GuidePort›)
  case shear a k => exact (notShear a k rfl).elim
  case missing => exact (notMissing rfl).elim
  all_goals
    dsimp only [R5StarLftCopyGrammar.SourceWord.baseWord,
      R5StarLftCopyGrammar.SourceWord.stateWord,
      R5StarLftCopyGrammar.SourceWord.transitionWord,
      R5StarLftCopyGrammar.SourceWord.renderW,
      R5StarLftCopyGrammar.SourceWord.pieceStr, List.map,
      R5StarReplaceChunks.concat_cons, R5StarReplaceChunks.concat_nil] at h
    have h := congrArg String.toList h
    simp only [String.toList_append, List.append_assoc, String.toList_empty,
      List.append_nil, List.nil_append, List.append_cancel_left_eq] at h
    first | exact state_prefix h | exact key_prefix h

private theorem local_inj (p : Parity) (b : Bool) (l : LL)
    (canonical : R5SpellFaithful2.CanonB (tag p identityState b l) = true)
    {j j' : Pass} {mu mu' : Mode}
    (h : R5Lift1J.spellW (LiftCopyR5Family.copySpell j mu ∘
        R5Lift1J.baseL p identityState b) l =
      R5Lift1J.spellW (LiftCopyR5Family.copySpell j' mu' ∘
        R5Lift1J.baseL p identityState b) l) : j = j' ∧ mu = mu' := by
  induction l
  case shear a k ih =>
    have ca : R5SpellFaithful2.CanonB (tag p identityState b a) = true := by
      cases a <;> simp_all [tag, R5Lift1J.tag', R5SpellFaithful2.CanonB,
        R5SpellFaithful2.privBase, R5Lift1J.isCur]
    exact ih ca (R5StarLft1LabelDir.shear_split h)
  case missing =>
    simp [tag, R5Lift1J.tag', R5SpellFaithful2.CanonB, R5SpellFaithful2.privBase] at canonical
  all_goals
    change LiftCopyR5Family.copySpell j mu _ = LiftCopyR5Family.copySpell j' mu' _ at h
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
    have eq := congrArg R5StarLftCopyGrammar.unpaint h
    simpa only [StationFace_unpaint j mu hg, StationFace_unpaint j' mu' hg'] using eq
  have same : g = g' := R5SpellFaithful2.spellG_inj
    R5StarFStationCodebook.liftName R5StarFStationCodebook.liftFinal
    g g' (StationFace_canon hg) (StationFace_canon hg') old
  subst g'
  obtain ⟨en, hen, e, face⟩ := hg
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp face
  rw [R5Lift1J.spellG2_tag, R5Lift1J.spellG2_tag] at h
  have canonical := R5StarLftCopyGrammar.StationFace_canon
    (show StationFace p b (tag p identityState b l) from
      ⟨en, hen, e, by simp only [relabel, hl, Option.map_some]⟩)
  obtain ⟨hj, hm⟩ := local_inj p b l canonical h
  exact ⟨hj, hm, rfl⟩

private theorem route_base_pass (p : Parity) (l : R5Lift1RouteJ.LR)
    (notShear : ∀ a k, l ≠ .shear a k) (notMissing : l ≠ .missing)
    (notLaunch : l ≠ .launch) {j j' : Pass} {mu mu' : Mode}
    (h : LiftCopyR5Family.copySpell j mu (R5Lift1RouteJ.baseR p .D l) =
      LiftCopyR5Family.copySpell j' mu' (R5Lift1RouteJ.baseR p .D l)) : j = j' := by
  simp only [R5StarLftCopyGrammar.SourceWord.baseR_word p l notLaunch] at h
  rw [R5StarLftCopyGrammar.SourceWord.copySpell_word j mu _
    (R5StarLftCopyGrammar.SourceWord.routeBaseWord_good p l),
    R5StarLftCopyGrammar.SourceWord.copySpell_word j' mu' _
    (R5StarLftCopyGrammar.SourceWord.routeBaseWord_good p l)] at h
  cases l
  case shear a k => exact (notShear a k rfl).elim
  case missing => exact (notMissing rfl).elim
  case launch => exact (notLaunch rfl).elim
  all_goals
    dsimp only [R5StarLftCopyGrammar.SourceWord.routeBaseWord,
      R5StarLftCopyGrammar.SourceWord.keyedWord,
      R5StarLftCopyGrammar.SourceWord.renderW,
      R5StarLftCopyGrammar.SourceWord.pieceStr, List.map,
      R5StarReplaceChunks.concat_cons, R5StarReplaceChunks.concat_nil] at h
    have h := congrArg String.toList h
    simp only [String.toList_append, List.append_assoc, String.toList_empty,
      List.append_nil, List.append_cancel_left_eq] at h
    exact key_prefix h

private theorem route_local_inj (p : Parity) (l : R5Lift1RouteJ.LR)
    (shallow : R5SpellFaithful.Shallow l)
    (noLaunch : R5StarLftCopyGrammar.SourceWord.NoLaunch l)
    {j j' : Pass} {mu mu' : Mode}
    (h : R5Lift1RouteJ.spellWR (G10PaintLiftCopy.copyBase p j mu) l =
      R5Lift1RouteJ.spellWR (G10PaintLiftCopy.copyBase p j' mu') l) :
    j = j' ∧ mu = mu' := by
  induction l
  case shear a k ih =>
    have sa : R5SpellFaithful.Shallow a := by
      cases a <;> simp_all [R5SpellFaithful.Shallow, R5SpellFaithful.NotShear]
    exact ih sa noLaunch (R5StarLft1LabelDir.shear_split h)
  case missing => exact shallow.elim
  case launch => exact noLaunch.elim
  all_goals
    change G10PaintLiftCopy.copyBase p j mu _ = G10PaintLiftCopy.copyBase p j' mu' _ at h
    rw [G10PaintLiftCopy.copyBase_ne _ _ _ _ (by intro h; cases h),
      G10PaintLiftCopy.copyBase_ne _ _ _ _ (by intro h; cases h)] at h
    have same := route_base_pass p _ (by intros; intro h; cases h)
      (by intro h; cases h) (by intro h; cases h) h
    subst j'
    exact ⟨rfl, mode_inj h⟩

/-- The original non-launch route labels retain their actual parity, pass,
mode and local port. Actual source support excludes shear-of-launch. -/
theorem route_inj {p p' : Parity} {l l' : R5Lift1RouteJ.LR}
    (hl : R5StarLftCopyGrammar.RouteFace l)
    (hl' : R5StarLftCopyGrammar.RouteFace l')
    (notLaunch : l ≠ .launch) (notLaunch' : l' ≠ .launch)
    {j j' : Pass} {mu mu' : Mode}
    (h : R5Lift1RouteJ.spellWR (G10PaintLiftCopy.copyBase p j mu) l =
      R5Lift1RouteJ.spellWR (G10PaintLiftCopy.copyBase p' j' mu') l') :
    p = p' ∧ j = j' ∧ mu = mu' ∧ l = l' := by
  have sl := R5StarLftCopyGrammar.RouteFace_shallow hl
  have sl' := R5StarLftCopyGrammar.RouteFace_shallow hl'
  have bad : ∀ n, l ≠ .shear .launch n := by
    intro n eq
    exact R5StarLftCopyGrammar.RouteDomain.RouteFace_not_shear_launch n (eq ▸ hl)
  have bad' : ∀ n, l' ≠ .shear .launch n := by
    intro n eq
    exact R5StarLftCopyGrammar.RouteDomain.RouteFace_not_shear_launch n (eq ▸ hl')
  have old : R5Lift1RouteJ.spellR p .D l = R5Lift1RouteJ.spellR p' .D l' := by
    have eq := congrArg R5StarLftCopyGrammar.unpaint h
    simpa only [R5StarLftCopyGrammar.unpaint_route_nonlaunch p j mu l sl notLaunch bad,
      R5StarLftCopyGrammar.unpaint_route_nonlaunch p' j' mu' l' sl' notLaunch' bad'] using eq
  obtain ⟨sameP, _, sameL⟩ := R5SpellFaithful.spellR_inj p p' .D .D l l' sl sl' old
  subst p'
  subst l'
  have noLaunch := R5StarLftCopyGrammar.SourceWord.noLaunch_of_shallow l sl notLaunch bad
  obtain ⟨sameJ, sameM⟩ := route_local_inj p l sl noLaunch h
  exact ⟨rfl, sameJ, sameM, rfl⟩

end Colour

namespace SourceMembership
open G10PaintLiftStock (copyRef copyStation_ref)

/-- Membership uses the original two-station WordIndex, not the auxiliary
standalone stationFamily or routeFamily. -/
private theorem reference_mem (p : Parity) (j : Pass) (mu : Mode)
    (m : R5Lift1J.SMove) (hm : m ∈ copyRef p j mu) :
    m.2 ∈ LiftCopyR5Family.copyFamily.stock := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
  apply Family.mem_stock.mpr
  refine ⟨⟨(p, j, mu, ⟨1, by decide⟩, false, false), ⟨i, hi⟩⟩, ?_⟩
  change ((copyRef p j mu).getD i (pos 0 0 0, fun _ => none)).2 = _
  rw [List.getD_eq_getElem _ _ hi]

/-- Every original identity-state station entry occurs in the installed COPY
word [true,false]; the bit is retained in its full coloured tile. -/
theorem station_mem (p : Parity) (j : Pass) (mu : Mode) (b : Bool)
    (en : Ent) (hen : en ∈ ents p b b) :
    copyStationTile p j mu b en ∈ LiftCopyR5Family.copyFamily.stock := by
  let m : R5Lift1J.SMove := (R5OutBtermLiftJ.P en.c, copyStationTile p j mu b en)
  have hm : m ∈ LiftCopyR5Family.shearedStationPiece p j mu b := by
    rw [← G10PaintLiftCopy.copy_station_spelled]
    apply List.mem_map.mpr
    refine ⟨en, ?_, ?_⟩
    · simpa only [LiftCopyR5Family.identity_written] using hen
    · simp only [m, copyStationTile, R5Lift1J.relabel_relabel]
  obtain ⟨m', hm', same⟩ := copyStation_ref p j mu b m hm
  have member := reference_mem p j mu m' hm'
  simpa only [same] using member

/-- Full arbitrary-word COPY source membership, via its checked original
WordIndex witness. This retains mode/pass and the complete physical tile. -/
theorem pass_mem (p : Parity) (j : Pass) (mu : Mode) (bits : List Bool)
    (nonempty : bits ≠ []) (m : R5Lift1J.SMove)
    (hm : m ∈ LiftCopyR5Family.shearedPass p j mu bits) :
    m.2 ∈ LiftCopyR5Family.lftFamily.stock := by
  obtain ⟨i, hi⟩ := G10PaintLiftStock.copy_pass_mem p j mu bits nonempty m hm
  exact Family.mem_stock.mpr ⟨i, hi⟩
/-- The actual route entries, excluding the prospective one-face LU. -/
def actualE : List R5Lift1RouteJ.EntR :=
  R5Lift1RouteJ.eT ++ R5Lift1RouteJ.eLo true ++ R5Lift1RouteJ.eLo false ++
    R5Lift1RouteJ.eW ++ R5Lift1RouteJ.eH

private theorem route_witness (en : R5Lift1RouteJ.EntR) (hen : en ∈ actualE) :
    ∃ m ∈ R5Lift1RouteJ.routeR 2, m.2 = en.t := by
  have h2 : R5Lift1RouteJ.routeR 2 =
      R5Lift1RouteJ.TR.map (R5Lift1RouteJ.txR 32) ++
      ((R5Lift1RouteJ.LoR true ++ R5Lift1RouteJ.WR).map (R5Lift1RouteJ.txR 32) ++
        (R5Lift1RouteJ.LoR false ++ R5Lift1RouteJ.WR).map (R5Lift1RouteJ.txR 0)) ++
      R5Lift1RouteJ.HR := by
    simp only [R5Lift1RouteJ.routeR, List.range_succ, List.range_zero, List.nil_append,
      List.reverse_cons, List.reverse_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  simp only [actualE, List.mem_append] at hen
  rcases hen with (((h | h) | h) | h) | h
  · obtain ⟨m, hm, same⟩ := R5StarLft1RouteOrient.annotateR_mem _ _ en h
    refine ⟨R5Lift1RouteJ.txR 32 m, ?_, same.symm⟩
    rw [h2]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hm))
  · obtain ⟨m, hm, same⟩ := R5StarLft1RouteOrient.annotateR_mem _ _ en h
    refine ⟨R5Lift1RouteJ.txR 32 m, ?_, same.symm⟩
    rw [h2]
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_left _ hm))))
  · obtain ⟨m, hm, same⟩ := R5StarLft1RouteOrient.annotateR_mem _ _ en h
    refine ⟨R5Lift1RouteJ.txR 0 m, ?_, same.symm⟩
    rw [h2]
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_left _ hm))))
  · obtain ⟨m, hm, same⟩ := R5StarLft1RouteOrient.annotateR_mem _ _ en h
    refine ⟨R5Lift1RouteJ.txR 32 m, ?_, same.symm⟩
    rw [h2]
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_right _ hm))))
  · obtain ⟨m, hm, same⟩ := R5StarLft1RouteOrient.annotateR_mem _ _ en h
    exact ⟨m, by rw [h2]; exact List.mem_append_right _ hm, same.symm⟩

/-- Each actual coloured route entry is an original WordIndex generator.
The source head's launch output is retained; the prospective LU is absent. -/
theorem route_mem (p : Parity) (j : Pass) (mu : Mode)
    (en : R5Lift1RouteJ.EntR) (hen : en ∈ actualE) :
    copyRouteTile p j mu en ∈ LiftCopyR5Family.copyFamily.stock := by
  obtain ⟨m, hm, same⟩ := route_witness en hen
  let m' := R5Lift1J.relabelMove (R5Lift1RouteJ.spellWR (G10PaintLiftCopy.copyBase p j mu)) m
  have member : m' ∈ copyRef p j mu := by
    rw [G10PaintLiftStock.copyRef, G10PaintLiftStock.sourceBits_one,
      G10PaintLiftCopy.copy_pass_eq p j mu [true, false] (by simp)]
    exact List.mem_append_right _ (List.mem_map_of_mem hm)
  have result := reference_mem p j mu m' member
  simpa only [m', R5Lift1J.relabelMove, copyRouteTile, same] using result


/-- Source decomposition of the actual emitted route, without the prospective
one-face LU included in allE for checking outputs. -/
theorem routeR_actual (n : Nat) (m : R5Lift1RouteJ.MoveR)
    (hm : m ∈ R5Lift1RouteJ.routeR n) :
    ∃ en ∈ actualE, en.t = m.2 := by
  have sT : ∀ en ∈ R5Lift1RouteJ.eT, en ∈ actualE := by
    intros; simp only [actualE, List.mem_append]; tauto
  have sLt : ∀ en ∈ R5Lift1RouteJ.eLo true, en ∈ actualE := by
    intros; simp only [actualE, List.mem_append]; tauto
  have sLf : ∀ en ∈ R5Lift1RouteJ.eLo false, en ∈ actualE := by
    intros; simp only [actualE, List.mem_append]; tauto
  have sW : ∀ en ∈ R5Lift1RouteJ.eW, en ∈ actualE := by
    intros; simp only [actualE, List.mem_append]; tauto
  have sH : ∀ en ∈ R5Lift1RouteJ.eH, en ∈ actualE := by
    intros; simp only [actualE, List.mem_append]; tauto
  simp only [R5Lift1RouteJ.routeR, List.mem_append, List.mem_map, List.mem_flatMap] at hm
  rcases hm with (⟨m0, hm0, rfl⟩ | ⟨i, -, m0, hm0, rfl⟩) | hm
  · obtain ⟨en, hen, he⟩ := R5StarLft1RouteOrient.annotateR_tiles _ _ m0 hm0
    exact ⟨en, sT en hen, he⟩
  · rw [R5StarLft1RouteOrient.txR_snd]
    rcases hm0 with hm0 | hm0
    · cases hf : decide (i + 1 = n)
      · rw [hf] at hm0
        obtain ⟨en, hen, he⟩ := R5StarLft1RouteOrient.annotateR_tiles _ _ m0 hm0
        exact ⟨en, sLf en hen, he⟩
      · rw [hf] at hm0
        obtain ⟨en, hen, he⟩ := R5StarLft1RouteOrient.annotateR_tiles _ _ m0 hm0
        exact ⟨en, sLt en hen, he⟩
    · obtain ⟨en, hen, he⟩ := R5StarLft1RouteOrient.annotateR_tiles _ _ m0 hm0
      exact ⟨en, sW en hen, he⟩
  · obtain ⟨en, hen, he⟩ := R5StarLft1RouteOrient.annotateR_tiles _ _ m hm
    exact ⟨en, sH en hen, he⟩

/-- The original LIFT1 route-family image has an emitted-block witness. -/
theorem lift_route_cases (t : PhysicalTile 3 String)
    (ht : t ∈ LiftLft1R5Shear.shearedRouteFamily.stock) :
    ∃ p k en, en ∈ actualE ∧ t = R5StarLft1RouteOrient.rTile p k en := by
  obtain ⟨⟨x,j⟩, rfl⟩ := Family.mem_stock.mp ht
  have key : ∀ m ∈ LiftLft1R5Shear.shearedRoutePiece x.1 x.2.1 x.2.2,
      ∃ en ∈ actualE, m.2 = R5StarLft1RouteOrient.rTile x.1 x.2.1 en := by
    intro m hm
    have routeEq : LiftLft1R5Shear.shearedRoutePiece x.1 x.2.1 x.2.2 =
        (R5Lift1RouteJ.routeR (x.2.2.val + 1)).map
          (R5Lift1J.relabelMove (R5Lift1RouteJ.spellR x.1 x.2.1)) :=
      R5Lift1RouteJ.shearedRoute_eq x.1 x.2.1 (x.2.2.val + 1) (by omega)
    rw [routeEq] at hm
    obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
    obtain ⟨en, hen, he⟩ := routeR_actual _ m0 hm0
    exact ⟨en, hen, by simp only [R5Lift1J.relabelMove, R5StarLft1RouteOrient.rTile, he]⟩
  obtain ⟨en,hen,he⟩ := key _ (List.getElem_mem j.isLt)
  exact ⟨x.1,x.2.1,en,hen,he⟩

private theorem lift_route_move_mem (p : Parity) (k : LiftLft1R5Route.RouteKey)
    (n : Fin 5) (m : R5Lift1J.SMove)
    (member : m ∈ LiftLft1R5Shear.shearedRoutePiece p k n) :
    m.2 ∈ LiftLft1R5Shear.shearedRouteFamily.stock := by
  obtain ⟨i, hi, eq⟩ := List.getElem_of_mem member
  apply Family.mem_stock.mpr
  refine ⟨⟨(p,k,n),⟨i,hi⟩⟩, ?_⟩
  change ((LiftLft1R5Shear.shearedRoutePiece p k n)[i]'hi).2 = _
  exact congrArg Prod.snd eq

/-- Conversely, every emitted route entry is in the installed original LIFT1
route family, witnessed by the original two-column route. -/
theorem lift_route_mem (p : Parity) (k : LiftLft1R5Route.RouteKey)
    (en : R5Lift1RouteJ.EntR) (hen : en ∈ actualE) :
    R5StarLft1RouteOrient.rTile p k en ∈ LiftLft1R5Shear.shearedRouteFamily.stock := by
  obtain ⟨m, hm, same⟩ := route_witness en hen
  have routeEq : LiftLft1R5Shear.shearedRoutePiece p k ⟨1, by decide⟩ =
      (R5Lift1RouteJ.routeR 2).map (R5Lift1J.relabelMove (R5Lift1RouteJ.spellR p k)) :=
    R5Lift1RouteJ.shearedRoute_eq p k 2 (by decide)
  have member : R5Lift1J.relabelMove (R5Lift1RouteJ.spellR p k) m ∈
      LiftLft1R5Shear.shearedRoutePiece p k ⟨1, by decide⟩ := by
    rw [routeEq]
    exact List.mem_map_of_mem hm
  have result := lift_route_move_mem p k _ _ member
  simpa only [R5Lift1J.relabelMove, R5StarLft1RouteOrient.rTile, same] using result

/-- COPY source cases retain the actual WordIndex generator and its original
sourceBits word; no standalone station/route-family surrogate is used. -/
theorem copy_cases (t : PhysicalTile 3 String)
    (ht : t ∈ LiftCopyR5Family.copyFamily.stock) :
    (∃ p j mu b en, en ∈ ents p b b ∧ t = copyStationTile p j mu b en) ∨
    (∃ p j mu en, en ∈ actualE ∧ t = copyRouteTile p j mu en) := by
  obtain ⟨⟨⟨p,j,mu,n,u,v⟩,i⟩, rfl⟩ := Family.mem_stock.mp ht
  have key : ∀ m ∈ LiftCopyR5Family.shearedPass p j mu (LiftCopyR5Family.sourceBits n u v),
      (∃ b en, en ∈ ents p b b ∧ m.2 = copyStationTile p j mu b en) ∨
      (∃ en ∈ actualE, m.2 = copyRouteTile p j mu en) := by
    intro m hm
    rw [G10PaintLiftCopy.copy_pass_eq p j mu _
      (R5StarLftCopyGrammar.sourceBits_ne_nil n u v)] at hm
    rcases List.mem_append.mp hm with hs | hr
    · exact Or.inl (R5StarLftCopyGrammar.station_word_cases p j mu _ 0 m hs)
    · obtain ⟨m0,hm0,rfl⟩ := List.mem_map.mp hr
      obtain ⟨en,hen,he⟩ := routeR_actual _ m0 hm0
      exact Or.inr ⟨en,hen,by simp only [R5Lift1J.relabelMove,copyRouteTile,he]⟩
  dsimp only [LiftCopyR5Family.copyFamily]
  rw [List.getD_eq_getElem _ _ i.isLt]
  rcases key _ (List.getElem_mem i.isLt) with ⟨b,en,hen,he⟩ | ⟨en,hen,he⟩
  · exact Or.inl ⟨p,j,mu,b,en,hen,he⟩
  · exact Or.inr ⟨p,j,mu,en,hen,he⟩

end SourceMembership


namespace NativeReflection
open R5StarFOrientCore (OrientedBy mono)
open R5StarTrvStationOrient (rot)
open R5StarLftCopyGrammar (RecvLft recvLft_functional recvLft_safe)

private theorem station_input (p : Parity) (b : Bool) (en : Ent)
    (hen : en ∈ ents p b b) : en.t en.ind = some (inLab en) :=
  R5Lift1J.inFace_some ((R5Lift1J.allShapes p b b).ent en hen).1

private theorem station_face (p : Parity) (b : Bool) (en : Ent)
    (hen : en ∈ ents p b b) : StationFace p b (tag p identityState b (inLab en)) :=
  ⟨en, hen, en.ind, by simp only [relabel, station_input p b en hen, Option.map_some]⟩

private theorem station_recv (p : Parity) (b : Bool) (en : Ent)
    (hen : en ∈ ents p b b) :
    R5Lift1J.recvTile (tag p identityState b (inLab en)) =
      some (relabel (tag p identityState b) en.t) ∧
      R5Lift1J.dirG (tag p identityState b (inLab en)) = en.ind := by
  apply R5Lift1J.recv_in p identityState b (R5Lift1J.allShapes p b _)
  simpa only [LiftCopyR5Family.identity_written] using hen

/-- Full coloured source-tile recovery between two actual COPY stations,
with independent frames. Equality of input spellings retains both colours. -/
theorem copy_station
    (p p' : Parity) (j j' : Pass) (mu mu' b b' : Bool)
    (en en' : Ent) (hen : en ∈ ents p b b) (hen' : en' ∈ ents p' b' b')
    (f f' : Fin 4)
    (face : FrozenFrames.tile f' (copyStationTile p' j' mu' b' en') (rot f en.ind) =
      some (FrozenFrames.label f (spellG2 j mu (tag p identityState b (inLab en))))) :
    f' = f ∧ j = j' ∧ mu = mu' ∧
      FrozenFrames.tile f' (copyStationTile p' j' mu' b' en') =
        FrozenFrames.tile f (copyStationTile p j mu b en) := by
  have query : RecvLft (spellG2 j mu (tag p identityState b (inLab en))) en.ind :=
    Or.inr (Or.inl ⟨p, j, mu, b, _, station_face p b en hen, rfl,
      (station_recv p b en hen).2⟩)
  have oriented : OrientedBy RecvLft (copyStationTile p' j' mu' b' en') en'.ind :=
    mono (fun _ _ h => Or.inr h) (R5StarLftCopyGrammar.station_oriented p' j' mu' b' en' hen')
  obtain ⟨sameF, _, incoming⟩ := R5StarTrvStationInverse.input_from_query
    recvLft_functional recvLft_safe oriented _ en.ind query f f' face
  have labelEq : spellG2 j mu (tag p identityState b (inLab en)) =
      spellG2 j' mu' (tag p' identityState b' (inLab en')) := by
    apply Option.some.inj
    simpa only [copyStationTile, relabel, station_input p' b' en' hen',
      Option.map_some] using incoming.symm
  obtain ⟨sameJ, sameM, sameG⟩ := Colour.station_inj
    (station_face p b en hen) (station_face p' b' en' hen') labelEq
  have tiles := congrArg R5Lift1J.recvTile sameG
  rw [(station_recv p b en hen).1, (station_recv p' b' en' hen').1] at tiles
  have native := Option.some.inj tiles
  refine ⟨sameF, sameJ, sameM, ?_⟩
  subst f'
  subst j'
  subst mu'
  apply congrArg (FrozenFrames.tile f)
  exact congrArg (relabel (spellG2 j mu)) native.symm

private theorem actual_sub_all : ∀ en ∈ SourceMembership.actualE, en ∈ R5Lift1RouteJ.allE := by
  intro en member
  have eq : R5Lift1RouteJ.allE = SourceMembership.actualE ++ [R5Lift1RouteJ.luE] := by
    simp only [R5Lift1RouteJ.allE, SourceMembership.actualE, List.append_assoc]
  rw [eq]
  exact List.mem_append_left _ member

private theorem actual_no_launch (en : R5Lift1RouteJ.EntR)
    (hen : en ∈ SourceMembership.actualE) : R5Lift1RouteJ.inLabR en ≠ .launch := by
  have nd := R5Lift1RouteJ.nodup_all
  have eq : R5Lift1RouteJ.allE = SourceMembership.actualE ++ [R5Lift1RouteJ.luE] := by
    simp only [R5Lift1RouteJ.allE, SourceMembership.actualE, List.append_assoc]
  rw [eq, List.map_append, List.map_singleton] at nd
  intro same
  have separate := (List.nodup_append.mp nd).2.2
  exact separate _ (List.mem_map_of_mem hen) _ (List.mem_singleton_self _)
    (by change R5Lift1RouteJ.inLabR en = .launch; exact same)

private theorem route_face (en : R5Lift1RouteJ.EntR)
    (hen : en ∈ R5Lift1RouteJ.allE) :
    R5StarLftCopyGrammar.RouteFace (R5Lift1RouteJ.inLabR en) :=
  ⟨en, hen, en.ind, R5Lift1RouteJ.inFaceR en (R5Lift1RouteJ.faces_all en hen).1⟩

/-- Full coloured recovery between original emitted route entries.
The original unique-input proof discharges launch exclusion internally. -/
theorem copy_route
    (p p' : Parity) (j j' : Pass) (mu mu' : Mode)
    (en en' : R5Lift1RouteJ.EntR)
    (hen : en ∈ SourceMembership.actualE) (hen' : en' ∈ SourceMembership.actualE)
    (f f' : Fin 4)
    (face : FrozenFrames.tile f' (copyRouteTile p' j' mu' en') (rot f en.ind) =
      some (FrozenFrames.label f (R5Lift1RouteJ.spellWR (G10PaintLiftCopy.copyBase p j mu)
        (R5Lift1RouteJ.inLabR en)))) :
    f' = f ∧ p = p' ∧ j = j' ∧ mu = mu' ∧
      FrozenFrames.tile f' (copyRouteTile p' j' mu' en') =
        FrozenFrames.tile f (copyRouteTile p j mu en) := by
  have he := actual_sub_all en hen
  have he' := actual_sub_all en' hen'
  have query : RecvLft (R5Lift1RouteJ.spellWR (G10PaintLiftCopy.copyBase p j mu)
      (R5Lift1RouteJ.inLabR en)) en.ind :=
    Or.inr (Or.inr ⟨p, j, mu, _, route_face en he, rfl,
      (R5Lift1RouteJ.recvR_in p .D en he).2⟩)
  have oriented : OrientedBy RecvLft (copyRouteTile p' j' mu' en') en'.ind :=
    mono (fun _ _ h => Or.inr h) (R5StarLftCopyGrammar.route_oriented p' j' mu' en' he')
  obtain ⟨sameF, _, incoming⟩ := R5StarTrvStationInverse.input_from_query
    recvLft_functional recvLft_safe oriented _ en.ind query f f' face
  have labelEq : R5Lift1RouteJ.spellWR (G10PaintLiftCopy.copyBase p j mu)
      (R5Lift1RouteJ.inLabR en) =
      R5Lift1RouteJ.spellWR (G10PaintLiftCopy.copyBase p' j' mu') (R5Lift1RouteJ.inLabR en') := by
    apply Option.some.inj
    simpa only [copyRouteTile, relabel,
      R5Lift1RouteJ.inFaceR en' (R5Lift1RouteJ.faces_all en' he').1, Option.map_some] using incoming.symm
  obtain ⟨sameP, sameJ, sameM, sameL⟩ := Colour.route_inj
    (route_face en he) (route_face en' he') (actual_no_launch en hen)
    (actual_no_launch en' hen') labelEq
  refine ⟨sameF, sameP, sameJ, sameM, ?_⟩
  subst f'
  subst p'
  subst j'
  subst mu'
  have tagged := congrArg (fun l => R5Lift1RouteJ.recvR (R5Lift1RouteJ.tagR p .D l)) sameL
  rw [(R5Lift1RouteJ.recvR_in p .D en he).1,
    (R5Lift1RouteJ.recvR_in p .D en' he').1] at tagged
  have native : en.t = en'.t := by
    apply GlueLift.liftTile_injective (R5Lift1RouteJ.tagR p .D) (fun a b h => ?_)
      (Option.some.inj tagged)
    exact congrArg (fun x => x.2.2) h
  apply congrArg (FrozenFrames.tile f)
  exact congrArg (relabel (R5Lift1RouteJ.spellWR (G10PaintLiftCopy.copyBase p j mu))) native.symm


/-- Original unpainted station recovery retains every original LIFT1 state
and transition context, while quotienting only labels normalized by tag. -/
theorem lift_station
    (p p' : Parity) (s s' : LiftLft1R5Control.State) (b b' : Bool)
    (en en' : Ent) (hen : en ∈ ents p b (LiftLft1R5Control.written s b))
    (hen' : en' ∈ ents p' b' (LiftLft1R5Control.written s' b'))
    (f f' : Fin 4)
    (face : FrozenFrames.tile f' (R5StarLft1StationOrient.strTile p' s' b' en')
      (rot f en.ind) = some (FrozenFrames.label f (spellG (tag p s b (inLab en))))) :
    f' = f ∧ FrozenFrames.tile f' (R5StarLft1StationOrient.strTile p' s' b' en') =
      FrozenFrames.tile f (R5StarLft1StationOrient.strTile p s b en) := by
  have input : en.t en.ind = some (inLab en) :=
    R5Lift1J.inFace_some ((R5Lift1J.allShapes p b _).ent en hen).1
  have input' : en'.t en'.ind = some (inLab en') :=
    R5Lift1J.inFace_some ((R5Lift1J.allShapes p' b' _).ent en' hen').1
  have c := R5StarLft1StationOrient.face_canon p s b en hen en.ind (tag p s b (inLab en))
    (by simp only [relabel, input, Option.map_some])
  have c' := R5StarLft1StationOrient.face_canon p' s' b' en' hen' en'.ind (tag p' s' b' (inLab en'))
    (by simp only [relabel, input', Option.map_some])
  have queryRecv := R5Lift1J.recv_in p s b (R5Lift1J.allShapes p b _) en hen
  have candidateRecv := R5Lift1J.recv_in p' s' b' (R5Lift1J.allShapes p' b' _) en' hen'
  have query : R5StarLft1LabelDir.RecvL (spellG (tag p s b (inLab en))) en.ind :=
    Or.inl ⟨_, c, rfl, queryRecv.2⟩
  obtain ⟨sameF, _, incoming⟩ := R5StarTrvStationInverse.input_from_query
    R5StarLft1ComponentOrient.recvL_fun R5StarLft1ComponentOrient.recvL_safe
    (R5StarLft1ComponentOrient.station_oriented p' s' b' en' hen') _ en.ind query f f' face
  have labels : spellG (tag p s b (inLab en)) = spellG (tag p' s' b' (inLab en')) := by
    apply Option.some.inj
    simpa only [R5StarLft1StationOrient.strTile_eq, relabel, input', Option.map_some] using incoming.symm
  have sameG := R5SpellFaithful2.spellG_inj R5StarFStationCodebook.liftName
    R5StarFStationCodebook.liftFinal _ _ c c' labels
  have tiles := congrArg R5Lift1J.recvTile sameG
  rw [queryRecv.1, candidateRecv.1] at tiles
  refine ⟨sameF, ?_⟩
  subst f'
  apply congrArg (FrozenFrames.tile f)
  rw [R5StarLft1StationOrient.strTile_eq, R5StarLft1StationOrient.strTile_eq]
  exact congrArg (relabel spellG) (Option.some.inj tiles).symm

/-- Full original route recovery in independent frames, retaining the two
actual productive keys. The one-face prospective LU is outside actualE. -/
theorem lift_route (p p' : Parity) (k k' : LiftLft1R5Route.RouteKey)
    (en en' : R5Lift1RouteJ.EntR)
    (hen : en ∈ SourceMembership.actualE) (hen' : en' ∈ SourceMembership.actualE)
    (f f' : Fin 4)
    (face : FrozenFrames.tile f' (R5StarLft1RouteOrient.rTile p' k' en') (rot f en.ind) =
      some (FrozenFrames.label f (R5Lift1RouteJ.spellR p k (R5Lift1RouteJ.inLabR en)))) :
    f' = f ∧ p = p' ∧ k = k' ∧
      FrozenFrames.tile f' (R5StarLft1RouteOrient.rTile p' k' en') =
        FrozenFrames.tile f (R5StarLft1RouteOrient.rTile p k en) := by
  have he := actual_sub_all en hen
  have he' := actual_sub_all en' hen'
  have shallow := R5StarLftCopyGrammar.RouteFace_shallow (route_face en he)
  have shallow' := R5StarLftCopyGrammar.RouteFace_shallow (route_face en' he')
  have query : R5StarLft1LabelDir.RecvL (R5Lift1RouteJ.spellR p k (R5Lift1RouteJ.inLabR en))
      en.ind := Or.inr ⟨p, k, _, shallow, rfl, (R5Lift1RouteJ.recvR_in p k en he).2⟩
  obtain ⟨sameF, _, incoming⟩ := R5StarTrvStationInverse.input_from_query
    R5StarLft1ComponentOrient.recvL_fun R5StarLft1ComponentOrient.recvL_safe
    (R5StarLft1ComponentOrient.route_oriented p' k' en' he') _ en.ind query f f' face
  have labels : R5Lift1RouteJ.spellR p k (R5Lift1RouteJ.inLabR en) =
      R5Lift1RouteJ.spellR p' k' (R5Lift1RouteJ.inLabR en') := by
    apply Option.some.inj
    simpa only [R5StarLft1RouteOrient.rTile, relabel,
      R5Lift1RouteJ.inFaceR en' (R5Lift1RouteJ.faces_all en' he').1, Option.map_some] using incoming.symm
  obtain ⟨sameP, sameK, sameL⟩ := R5SpellFaithful.spellR_inj p p' k k' _ _ shallow shallow' labels
  refine ⟨sameF, sameP, sameK, ?_⟩
  subst f'
  subst p'
  subst k'
  have tagged := congrArg (fun l => R5Lift1RouteJ.recvR (R5Lift1RouteJ.tagR p k l)) sameL
  rw [(R5Lift1RouteJ.recvR_in p k en he).1, (R5Lift1RouteJ.recvR_in p k en' he').1] at tagged
  have native : en.t = en'.t := by
    apply GlueLift.liftTile_injective (R5Lift1RouteJ.tagR p k) (fun a b h => ?_) (Option.some.inj tagged)
    exact congrArg (fun x => x.2.2) h
  apply congrArg (FrozenFrames.tile f)
  exact congrArg (relabel (R5Lift1RouteJ.spellR p k)) native.symm

end NativeReflection


namespace SourceSeparation

private def NoTilde (s : String) : Prop := '~' ∉ s.toList
private instance (s : String) : Decidable (NoTilde s) := inferInstanceAs (Decidable ('~' ∉ s.toList))
private theorem app {s t : String} (hs : NoTilde s) (ht : NoTilde t) : NoTilde (s ++ t) := by
  simpa only [NoTilde, String.toList_append, List.mem_append, not_or] using And.intro hs ht
private theorem nat_field (n : Nat) : NoTilde (toString n) := by
  intro member
  exact (R5StarLftCopyGrammar.noHot_nat n '~' member).2.2 rfl
private theorem par_field (p : Parity) : NoTilde (LiftLft1R5Spelling.paritySpell p) := by
  cases p <;> decide
private theorem bit_field (b : Bool) : NoTilde (LiftLft1R5Spelling.bitSpell b) := by
  cases b <;> decide
private theorem edge_field (e : LiftLft1R5Spelling.StoreEdge) :
    NoTilde (LiftLft1R5Spelling.storeEdgeSpell e) := by cases e <;> decide
private theorem final_field (k : LiftLft1R5Control.FinalKey) :
    NoTilde (LiftLft1R5Control.renderFinalKey k) := by cases k <;> decide
private theorem key_field (k : LiftLft1R5Route.RouteKey) :
    NoTilde (LiftLft1R5Route.routeKeyName k) := by cases k <;> decide
private theorem state_field (s : LiftLft1R5Control.State) :
    NoTilde (LiftLft1R5Control.sourceStateName s) := by
  change NoTilde (LiftLft1R5Control.renderStateName (LiftLft1R5Control.stateName s))
  generalize LiftLft1R5Control.stateName s = name
  cases name with
  | q n => exact app (by decide) (nat_field n)
  | header => decide
  | final k => exact app (by decide) (final_field k)
private theorem tagged_field (p : Parity) (s : LiftLft1R5Control.State) :
    NoTilde (LiftLft1R5Spelling.sourceStateName p s) :=
  app (app (par_field p) (by decide)) (state_field s)
attribute [local irreducible] LiftLft1R5Control.sourceStateName
  LiftLft1R5Spelling.sourceStateName LiftLft1R5Spelling.transitionTuple

private theorem conditional {c : Prop} [Decidable c] {s t : String}
    (hs : NoTilde s) (ht : NoTilde t) : NoTilde (if c then s else t) := by split <;> assumption

private theorem transition_field (tr : LiftLft1R5Spelling.Transition) :
    NoTilde (LiftLft1R5Spelling.transitionTuple tr) := by
  unfold LiftLft1R5Spelling.transitionTuple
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
        else if head == ``LiftLft1R5Spelling.paritySpell then some ``par_field
        else if head == ``LiftLft1R5Spelling.bitSpell then some ``bit_field
        else if head == ``LiftLft1R5Spelling.storeEdgeSpell then some ``edge_field
        else if head == ``LiftLft1R5Control.sourceStateName then some ``state_field
        else if head == ``LiftLft1R5Spelling.sourceStateName then some ``tagged_field
        else if head == ``LiftLft1R5Route.routeKeyName then some ``key_field
        else if head == ``LiftLft1R5Spelling.transitionTuple then some ``transition_field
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

private theorem north_field (g : LiftLft1R5Spelling.NorthPort) :
    NoTilde (LiftLft1R5Spelling.northPortSpell g) := by
  cases g <;>
    dsimp only [LiftLft1R5Spelling.northPortSpell, LiftLft1R5Spelling.northBase]
  all_goals lft_no_tilde
private theorem guide_field (p : Parity) (s : LiftLft1R5Control.State)
    (g : LiftLft1R5Spelling.GuidePort) : NoTilde (LiftLft1R5Spelling.guidePortSpell p s g) := by
  cases g <;> dsimp only [LiftLft1R5Spelling.guidePortSpell] <;> lft_no_tilde
private theorem reset_field (p : Parity) (s : LiftLft1R5Control.State) :
    NoTilde (LiftLft1R5Spelling.resetStartSpell p s) := by
  have token : NoTilde (LiftLft1R5Spelling.resetTokenSpell s) := by
    unfold LiftLft1R5Spelling.resetTokenSpell
    cases h : LiftLft1R5Control.finalKey s with
    | none => exact app (by decide) (state_field s)
    | some k => cases k <;> simp only [] <;> decide
  dsimp only [LiftLft1R5Spelling.resetStartSpell]
  lft_no_tilde
private theorem shear_field (s : String) (n : Nat) (hs : NoTilde s) :
    NoTilde (LiftLft1R5Shear.shearLabel s n) := by
  dsimp only [LiftLft1R5Shear.shearLabel]
  lft_no_tilde

private theorem old_station_no_tilde (g : GLab) (hg : R5SpellFaithful2.CanonB g = true) :
    NoTilde (spellG g) := by
  rcases R5StarLft1LabelDir.station_class g hg with
    ⟨port, eq⟩ | ⟨p,s,port,eq⟩ | ⟨_,p,s,eq⟩ | ⟨port,n,eq⟩
  · rw [eq]; exact north_field port
  · rw [eq]; exact guide_field p s port
  · rw [eq]; exact reset_field p s
  · rw [eq]; exact shear_field _ _ (north_field port)

private theorem old_route_base (p : Parity) (k : LiftLft1R5Route.RouteKey)
    (l : R5Lift1RouteJ.LR) (notLaunch : l ≠ .launch) : NoTilde (R5Lift1RouteJ.baseR p k l) := by
  cases l
  case launch => exact (notLaunch rfl).elim
  all_goals
    dsimp only [R5Lift1RouteJ.baseR, LiftLft1R5Route.resetStart, LiftLft1R5Route.tailEdge,
      LiftLft1R5Route.tailFork, LiftLft1R5Route.lowerStart, LiftLft1R5Route.lowerEdge,
      LiftLft1R5Route.westIn, LiftLft1R5Route.westEdge, LiftLft1R5Route.westArrive,
      LiftLft1R5Route.upperStart, LiftLft1R5Route.headEdge,
      LiftLft1R5Route.routeLabel, LiftLft1R5Route.keyed,
      R5SpellFaithful.intercalate1, R5SpellFaithful.intercalate2,
      R5SpellFaithful.intercalate3, R5SpellFaithful.intercalate4]
    lft_no_tilde

private theorem old_route_no_tilde (p : Parity) (k : LiftLft1R5Route.RouteKey)
    (l : R5Lift1RouteJ.LR) (noLaunch : R5StarLftCopyGrammar.SourceWord.NoLaunch l) :
    NoTilde (R5Lift1RouteJ.spellR p k l) := by
  induction l
  case shear l n ih => exact shear_field _ n (ih noLaunch)
  case launch => exact noLaunch.elim
  case missing =>
    change NoTilde "<missing-crossing>"
    decide
  all_goals
    dsimp only [R5Lift1RouteJ.spellR, R5Lift1RouteJ.spellWR]
    apply old_route_base
    intro eq
    cases eq

private theorem copy_has_tilde (j : Pass) (mu : Mode) (s : String) :
    '~' ∈ (LiftCopyR5Family.copySpell j mu s).toList := by
  dsimp only [LiftCopyR5Family.copySpell, LiftCopyR5Family.modeSpell]
  simp only [String.toList_append, List.mem_append]
  exact Or.inl (Or.inr (by simp))
private theorem shear_has_tilde (s : String) (n : Nat) (hs : '~' ∈ s.toList) :
    '~' ∈ (LiftLft1R5Shear.shearLabel s n).toList := by
  dsimp only [LiftLft1R5Shear.shearLabel]
  simp only [String.toList_append, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr hs)))
private theorem copy_station_has_tilde (j : Pass) (mu : Mode) (g : GLab)
    (hg : R5SpellFaithful2.CanonB g = true) : '~' ∈ (spellG2 j mu g).toList := by
  cases g with
  | rdr p s l => exact copy_has_tilde j mu _
  | prv p s b l =>
    cases l <;> try (simp [R5SpellFaithful2.CanonB, R5SpellFaithful2.privBase] at hg)
    case shear a n =>
      cases a <;> try (simp [R5SpellFaithful2.CanonB, R5SpellFaithful2.privBase] at hg)
      all_goals exact shear_has_tilde _ n (copy_has_tilde j mu _)
    all_goals exact copy_has_tilde j mu _

private theorem copy_route_has_tilde (p : Parity) (j : Pass) (mu : Mode)
    (l : R5Lift1RouteJ.LR) (shallow : R5SpellFaithful.Shallow l)
    (noLaunch : R5StarLftCopyGrammar.SourceWord.NoLaunch l) :
    '~' ∈ (R5Lift1RouteJ.spellWR (G10PaintLiftCopy.copyBase p j mu) l).toList := by
  induction l
  case launch => exact noLaunch.elim
  case missing => exact shallow.elim
  case shear a n ih =>
    have sa : R5SpellFaithful.Shallow a := by
      cases a <;> simp_all [R5SpellFaithful.Shallow, R5SpellFaithful.NotShear]
    exact shear_has_tilde _ n (ih sa noLaunch)
  all_goals
    change '~' ∈ (G10PaintLiftCopy.copyBase p j mu _).toList
    rw [G10PaintLiftCopy.copyBase_ne _ _ _ _ (by intro h; cases h)]
    exact copy_has_tilde _ _ _

/-- Old source station labels and actual COPY station labels are disjoint.
All original semantic fields remain symbolic. -/
theorem old_copy_station_ne (g : GLab) (hg : R5SpellFaithful2.CanonB g = true)
    (j : Pass) (mu : Mode) (g' : GLab) (hg' : R5SpellFaithful2.CanonB g' = true) :
    spellG g ≠ spellG2 j mu g' := by
  intro eq
  exact old_station_no_tilde g hg (eq ▸ copy_station_has_tilde j mu g' hg')

/-- Original emitted LIFT1 route-input spellings cannot be painted COPY
station inputs. The actual route launch is deliberately not covered here. -/
theorem old_route_copy_station_ne (p : Parity) (k : LiftLft1R5Route.RouteKey)
    (l : R5Lift1RouteJ.LR) (noLaunch : R5StarLftCopyGrammar.SourceWord.NoLaunch l)
    (j : Pass) (mu : Mode) (g : GLab) (hg : R5SpellFaithful2.CanonB g = true) :
    R5Lift1RouteJ.spellR p k l ≠ spellG2 j mu g := by
  intro eq
  exact old_route_no_tilde p k l noLaunch (eq ▸ copy_station_has_tilde j mu g hg)

/-- The same field distinction for COPY route inputs, with source-derived
nonlaunch support kept explicit internally. -/
theorem old_station_copy_route_ne (g : GLab) (hg : R5SpellFaithful2.CanonB g = true)
    (p : Parity) (j : Pass) (mu : Mode) (l : R5Lift1RouteJ.LR)
    (shallow : R5SpellFaithful.Shallow l)
    (noLaunch : R5StarLftCopyGrammar.SourceWord.NoLaunch l) :
    spellG g ≠ R5Lift1RouteJ.spellWR (G10PaintLiftCopy.copyBase p j mu) l := by
  intro eq
  exact old_station_no_tilde g hg (eq ▸ copy_route_has_tilde p j mu l shallow noLaunch)

theorem old_route_copy_route_ne
    (p q : Parity) (k : LiftLft1R5Route.RouteKey) (l m : R5Lift1RouteJ.LR)
    (noL : R5StarLftCopyGrammar.SourceWord.NoLaunch l)
    (sm : R5SpellFaithful.Shallow m) (noM : R5StarLftCopyGrammar.SourceWord.NoLaunch m)
    (j : Pass) (mu : Mode) :
    R5Lift1RouteJ.spellR p k l ≠ R5Lift1RouteJ.spellWR (G10PaintLiftCopy.copyBase q j mu) m := by
  intro eq
  exact old_route_no_tilde p k l noL (eq ▸ copy_route_has_tilde q j mu m sm noM)


private theorem tag_eq_reset {p q : Parity} {s t : LiftLft1R5Control.State}
    {b : Bool} {l : LL} (h : tag p s b l = GLab.rdr q t .reset) : l = .reset := by
  cases l <;> simp_all [tag, R5Lift1J.tag']

private theorem query_canonical (p : Parity) (s : LiftLft1R5Control.State) (b : Bool)
    (en : Ent) (hen : en ∈ ents p b (LiftLft1R5Control.written s b)) :
    R5SpellFaithful2.CanonB (tag p s b (inLab en)) = true := by
  have input := R5Lift1J.inFace_some ((R5Lift1J.allShapes p b _).ent en hen).1
  exact R5StarLft1StationOrient.face_canon p s b en hen en.ind _
    (by simp only [relabel, input, Option.map_some])

private theorem input_not_reset_head (p : Parity) (s : LiftLft1R5Control.State) (b : Bool)
    (en : Ent) (hen : en ∈ ents p b (LiftLft1R5Control.written s b)) :
    ¬ R5StarTrvLabelDir.Char7 'r' (spellG (tag p s b (inLab en))) := by
  intro resetHead
  have canonical := query_canonical p s b en hen
  rcases R5StarLft1LabelDir.station_class _ canonical with
    ⟨port,eq⟩ | ⟨q,t,port,eq⟩ | ⟨_,q,t,eq⟩ | ⟨port,n,eq⟩
  · rw [eq] at resetHead
    exact (by decide : ('n' : Char) ≠ 'r')
      (R5StarTrvLabelDir.char7_eq (R5StarLft1LabelDir.north_c7 port) resetHead)
  · rw [eq] at resetHead
    rcases R5StarLft1LabelDir.guide_c7 q t port with hg | he
    · exact (by decide : ('g' : Char) ≠ 'r') (R5StarTrvLabelDir.char7_eq hg resetHead)
    · exact (by decide : ('e' : Char) ≠ 'r') (R5StarTrvLabelDir.char7_eq he resetHead)
  · have same := R5SpellFaithful2.spellG_inj R5StarFStationCodebook.liftName
      R5StarFStationCodebook.liftFinal _ (GLab.rdr q t .reset) canonical rfl eq
    have localReset := tag_eq_reset same
    have inputOK := ((R5Lift1J.allShapes p b _).ent en hen).1
    simp [R5Lift1J.inOK, localReset, R5Lift1J.isPriv] at inputOK
  · rw [eq] at resetHead
    exact (by decide : ('s' : Char) ≠ 'r')
      (R5StarTrvLabelDir.char7_eq (R5StarLft1LabelDir.shear_c7 _ n) resetHead)

/-- Every actual station input is distinct from every shallow original
keyed-route label. Productive/dormant reset aliases are rejected by inOK,
not by assuming source activity or equality of predecessor states. -/
theorem station_route_ne
    (p q : Parity) (s : LiftLft1R5Control.State) (b : Bool)
    (en : Ent) (hen : en ∈ ents p b (LiftLft1R5Control.written s b))
    (k : LiftLft1R5Route.RouteKey) (l : R5Lift1RouteJ.LR)
    (shallow : R5SpellFaithful.Shallow l) :
    spellG (tag p s b (inLab en)) ≠ R5Lift1RouteJ.spellR q k l := by
  intro eq
  have canonical := query_canonical p s b en hen
  have ending := R5StarLft1LabelDir.station_endsBr _ canonical
  rcases R5StarLft1LabelDir.route_class q k l shallow with
    notBr | ⟨reset,_⟩ | ⟨x,n,shear,inner⟩
  · rw [← eq] at notBr
    exact R5StarTrvLabelDir.not_endsBr_notBr ending notBr
  · have head := R5StarLft1LabelDir.rst_c7 q k
    rw [← reset, ← eq] at head
    exact input_not_reset_head p s b en hen head
  · have routeS := R5StarLft1LabelDir.shear_c7 x n
    rw [← shear, ← eq] at routeS
    rcases R5StarLft1LabelDir.station_class _ canonical with
      ⟨port,shape⟩ | ⟨p',s',port,shape⟩ | ⟨_,p',s',shape⟩ | ⟨port,m,shape⟩
    · rw [shape] at routeS
      exact (by decide : ('n' : Char) ≠ 's')
        (R5StarTrvLabelDir.char7_eq (R5StarLft1LabelDir.north_c7 port) routeS)
    · rw [shape] at routeS
      rcases R5StarLft1LabelDir.guide_c7 p' s' port with hg | he
      · exact (by decide : ('g' : Char) ≠ 's') (R5StarTrvLabelDir.char7_eq hg routeS)
      · exact (by decide : ('e' : Char) ≠ 's') (R5StarTrvLabelDir.char7_eq he routeS)
    · rw [shape] at routeS
      exact (by decide : ('r' : Char) ≠ 's')
        (R5StarTrvLabelDir.char7_eq (R5StarLft1LabelDir.reset_c7 p' s') routeS)
    · have sameInner := R5StarLft1LabelDir.shear_split (shape.symm.trans (eq.trans shear))
      rcases inner with notBr | reset
      · rw [← sameInner] at notBr
        exact R5StarTrvLabelDir.not_endsBr_notBr (R5StarLft1LabelDir.north_endsBr port) notBr
      · have north := R5StarLft1LabelDir.north_c7 port
        rw [sameInner, reset] at north
        exact (by decide : ('n' : Char) ≠ 'r')
          (R5StarTrvLabelDir.char7_eq north (R5StarLft1LabelDir.rst_c7 q k))

/-- Actual COPY station inputs and emitted route inputs are disjoint after
retaining all colour fields. The source supplies launch exclusion internally. -/
theorem copy_station_route_ne
    (p q : Parity) (j j' : Pass) (mu mu' b : Bool)
    (en : Ent) (hen : en ∈ ents p b b)
    (route : R5Lift1RouteJ.EntR) (hr : route ∈ SourceMembership.actualE) :
    spellG2 j mu (tag p identityState b (inLab en)) ≠
      R5Lift1RouteJ.spellWR (G10PaintLiftCopy.copyBase q j' mu') (R5Lift1RouteJ.inLabR route) := by
  intro eq
  have all := NativeReflection.actual_sub_all route hr
  have face := NativeReflection.route_face route all
  have shallow := R5StarLftCopyGrammar.RouteFace_shallow face
  have notLaunch := NativeReflection.actual_no_launch route hr
  have bad : ∀ n, R5Lift1RouteJ.inLabR route ≠ .shear .launch n := by
    intro n same
    exact R5StarLftCopyGrammar.RouteDomain.RouteFace_not_shear_launch n (same ▸ face)
  have source := NativeReflection.station_face p b en hen
  have old := congrArg R5StarLftCopyGrammar.unpaint eq
  simp only [StationFace_unpaint j mu source,
    R5StarLftCopyGrammar.unpaint_route_nonlaunch q j' mu' _ shallow notLaunch bad] at old
  apply station_route_ne p q identityState b en _ .D _ shallow old
  simpa only [LiftCopyR5Family.identity_written] using hen

end SourceSeparation

namespace SourceMarks
open R5StarLftCopyGrammar.SourceWord
open R5StarLftCopyGrammar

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

private theorem copyAtoms_marks (j : LiftCopyR5Family.Pass) (mu : LiftCopyR5Family.Mode)
    (w : List Piece) (hslot : Piece.state ∈ w ∨ Piece.key ∈ w) :
    'L' ∈ (paintWord (copyAtoms j mu w)).toList := by
  rcases hslot with hs | hk
  · apply char_mem_paintWord (a := Atom.state j)
    · change Atom.state j ∈ w.map (toAtom j) ++ [Atom.mode mu]
      exact List.mem_append.mpr (Or.inl (List.mem_map_of_mem hs))
    · simp [atomSpell, LiftCopyR5Family.passName, String.toList_append]
  · apply char_mem_paintWord (a := Atom.key j)
    · change Atom.key j ∈ w.map (toAtom j) ++ [Atom.mode mu]
      exact List.mem_append.mpr (Or.inl (List.mem_map_of_mem hk))
    · simp [atomSpell, LiftCopyR5Family.passKey, String.toList_append]

private theorem baseWord_slot (p : DelayStructuralControl.Parity) (b : Bool)
    (l : R5Lift1J.LL) (hl : R5SpellFaithful2.okL l = true)
    (hs : ∀ a n, l ≠ .shear a n) :
    Piece.state ∈ baseWord p b l ∨ Piece.key ∈ baseWord p b l := by
  cases l with
  | shear a n => exact (hs a n rfl).elim
  | missing => simp [R5SpellFaithful2.okL] at hl
  | guide g => cases g <;> simp [baseWord]
  | _ => simp [baseWord, stateWord, transitionWord]

private theorem stationWord_marks (p : DelayStructuralControl.Parity)
    (j : LiftCopyR5Family.Pass) (mu : LiftCopyR5Family.Mode) (b : Bool)
    (l : R5Lift1J.LL) :
    R5SpellFaithful2.okL l = true →
      'L' ∈ (paintWord (stationWord p j mu b l)).toList := by
  induction l with
  | shear l n ih =>
    intro hl
    have hi : R5SpellFaithful2.okL l = true := by
      cases l <;>
        simp_all [R5SpellFaithful2.okL, R5SpellFaithful2.privBase]
    simpa only [stationWord, paint_shearWord] using R5StarFReceivingCompat.lft_shear_hasL _ n (ih hi)
  | missing =>
    simp [R5SpellFaithful2.okL]
  | _ =>
    intro hl
    apply copyAtoms_marks
    apply baseWord_slot _ _ _ hl
    intro a n he
    cases he

private theorem StationFace_marks {p : DelayStructuralControl.Parity} {b : Bool}
    (j : LiftCopyR5Family.Pass) (mu : LiftCopyR5Family.Mode)
    {gamma : R5Lift1J.GLab} (h : StationFace p b gamma) :
    'L' ∈ (R5Lift1J.spellG2 j mu gamma).toList := by
  obtain ⟨en, hen, e, he⟩ := h
  change (en.t e).map (R5Lift1J.tag p LiftCopyR5Family.identityState b) =
    some gamma at he
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp he
  have h1 := List.all_eq_true.mp (R5SpellFaithful2.ents_okL p b b) en hen
  have h2 := List.all_eq_true.mp h1 e (R5OutBtermLiftJ.mem_dirs e)
  rw [hl] at h2
  rw [R5Lift1J.spellG2_tag, ← paint_stationWord]
  exact stationWord_marks p j mu b l h2

private theorem routeBaseWord_slot (p : DelayStructuralControl.Parity)
    (l : R5Lift1RouteJ.LR) (hl : R5SpellFaithful.NotShear l)
    (hne : l ≠ .launch) :
    Piece.state ∈ routeBaseWord p l ∨ Piece.key ∈ routeBaseWord p l := by
  cases l with
  | launch => exact (hne rfl).elim
  | shear a n => exact hl.elim
  | missing => exact hl.elim
  | _ => simp [routeBaseWord, keyedWord]

private theorem routeWord_marks (p : DelayStructuralControl.Parity)
    (j : LiftCopyR5Family.Pass) (mu : LiftCopyR5Family.Mode)
    (l : R5Lift1RouteJ.LR) :
    R5SpellFaithful.Shallow l → NoLaunch l →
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
    have hs' : R5SpellFaithful.Shallow l :=
      R5SpellFaithful2.shallow_of_notShear hs
    simpa only [routeWord, paint_shearWord] using R5StarFReceivingCompat.lft_shear_hasL _ n (ih hs' hn)
  | _ =>
    intro _ _
    apply copyAtoms_marks
    apply routeBaseWord_slot
    · trivial
    · intro he
      cases he

private theorem RouteFace_nonlaunch_marks (p : DelayStructuralControl.Parity)
    (j : LiftCopyR5Family.Pass) (mu : LiftCopyR5Family.Mode)
    (l : R5Lift1RouteJ.LR) (hl : RouteFace l) (hne : l ≠ .launch) :
    'L' ∈ (R5Lift1RouteJ.spellWR (G10PaintLiftCopy.copyBase p j mu) l).toList := by
  rw [← paint_routeWord]
  apply routeWord_marks p j mu l (RouteFace_shallow hl)
  exact noLaunch_of_shallow l (RouteFace_shallow hl) hne
    (fun n he => RouteDomain.RouteFace_not_shear_launch n (he ▸ hl))

end SourceMarks


namespace DlyMarks

/-- Transport abstract character membership before substituting any source
state/token serializer. All four String arguments remain independent. -/
private theorem context_mem (c : Char) (pre mid post tail : String) (hm : c ∈ mid.toList) :
    c ∈ (pre ++ mid ++ post ++ tail).toList := by
  rw [String.toList_append,String.toList_append,String.toList_append]
  exact List.mem_append_left tail.toList (List.mem_append_left post.toList
    (List.mem_append_right pre.toList hm))

private theorem reset_mem (c : Char) (mu : DelayStructuralControl.Mode)
    (p : DelayStructuralControl.Parity) (token : DelayStructuralCore.ResetToken)
    (hm : c ∈ (DelayStructuralNorthSpelling.resetTokenSpell token).toList) :
    c ∈ (DelayStructuralNorthSpelling.resetStartSpell mu p token).toList := by
  exact context_mem c ("c43-r1-reset-start[" ++ DelayStructuralWestSpelling.paritySpell p ++ ",")
    (DelayStructuralNorthSpelling.resetTokenSpell token) "]~"
    (DelayStructuralWestSpelling.modeSpell mu) hm


private theorem stateY (s : DelayStructuralControl.DState) :
    'Y' ∈ (DelayStructuralControl.stateName s).toList := by
  rcases s with ⟨s,hs⟩
  cases s <;> simp [DelayStructuralControl.stateName,String.toList_append]

private theorem sourceY (p : DelayStructuralControl.Parity) (s : DelayStructuralControl.DState) :
    'Y' ∈ (DelayStructuralControl.sourceStateName p s).toList := by
  simp [DelayStructuralControl.sourceStateName,String.toList_append,stateY]

private theorem transitionY (tr : DelayStructuralCore.Transition) :
    'Y' ∈ (DelayStructuralNorthSpelling.transitionTuple tr).toList := by
  simp [DelayStructuralNorthSpelling.transitionTuple,String.toList_append,sourceY]

private theorem keyY (k : DelayStructuralControl.DKey) :
    'Y' ∈ (DelayStructuralWestSpelling.keySpell k).toList := by
  cases k <;> simp [DelayStructuralWestSpelling.keySpell,String.toList_append]

private theorem northY (mu : DelayStructuralControl.Mode) (port : DelayStructuralCore.NorthPort) :
    'Y' ∈ (DelayStructuralNorthSpelling.spell mu port).toList := by
  cases port <;> dsimp only [DelayStructuralNorthSpelling.spell,
    DelayStructuralNorthSpelling.portSpell,DelayStructuralNorthSpelling.northBase]
  all_goals simp [String.toList_append,sourceY,transitionY]

private theorem guideY (mu : DelayStructuralControl.Mode) (p : DelayStructuralControl.Parity)
    (s : DelayStructuralControl.DState) (port : DelayStructuralCore.GuidePort) :
    'Y' ∈ (DelayStructuralNorthSpelling.guidePortSpell mu p s port).toList := by
  cases port <;> dsimp only [DelayStructuralNorthSpelling.guidePortSpell]
  all_goals simp [String.toList_append,stateY]

private theorem resetMY (token : DelayStructuralCore.ResetToken) :
    'M' ∈ (DelayStructuralNorthSpelling.resetTokenSpell token).toList ∨
      'Y' ∈ (DelayStructuralNorthSpelling.resetTokenSpell token).toList := by
  cases token with
  | live k => exact Or.inr (keyY k)
  | dormant s =>
    cases state : s.val with
    | idle phase =>
      simp [DelayStructuralNorthSpelling.resetTokenSpell,DelayStructuralStateView.view,
        state,String.toList_append]
    | output phase first held seen =>
      cases seen <;> cases held <;>
        simp [DelayStructuralNorthSpelling.resetTokenSpell,DelayStructuralStateView.view,
          state,String.toList_append]

/-- Every implemented non-gate original DELAY label carries its source
DLY field or the literal dormant fallback's M. No false all-label noM
or productive-reset restriction is used. -/
private theorem implementedMY (g : DelayStructuralCore.Label)
    (implemented : DelayStructuralFaceSupport.Implemented g)
    (notGate : ∀ mu p, g ≠ .gate mu p) :
    'M' ∈ (DelayStructuralSpelling.spell g).toList ∨
      'Y' ∈ (DelayStructuralSpelling.spell g).toList := by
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
    simp [DelayStructuralSpelling.spell,DelayStructuralWestSpelling.spell,
      String.toList_append,keyY]
  | route mu p k port =>
    right
    simp [DelayStructuralSpelling.spell,DelayStructuralSpelling.routeSpell,
      String.toList_append,keyY]
  | gate mu p => exact (notGate mu p rfl).elim

private theorem frame_noMY (f : Fin 4) :
    'M' ∉ (FrozenFrames.suffix f).toList ∧ 'Y' ∉ (FrozenFrames.suffix f).toList := by
  have digits (c : Char) (hc : c.isDigit ≠ true) : c ∉ (toString f.val).toList := by
    intro member
    exact hc (R5SpellFaithful.digits_isDigit f.val c (by simpa using member))
  unfold FrozenFrames.suffix
  split
  · exact ⟨by decide,by decide⟩
  · constructor
    · simpa only [String.toList_append,List.mem_append,not_or] using
        And.intro (by decide : 'M' ∉ ("@F" : String).toList) (digits 'M' (by decide))
    · simpa only [String.toList_append,List.mem_append,not_or] using
        And.intro (by decide : 'Y' ∉ ("@F" : String).toList) (digits 'Y' (by decide))

private theorem frame_noL (f : Fin 4) : 'L' ∉ (FrozenFrames.suffix f).toList := by
  have digits : 'L' ∉ (toString f.val).toList := by
    intro member
    have digit := R5SpellFaithful.digits_isDigit f.val 'L' (by simpa using member)
    contradiction
  unfold FrozenFrames.suffix
  split
  · decide
  · simpa only [String.toList_append,List.mem_append,not_or] using
      And.intro (by decide : 'L' ∉ ("@F" : String).toList) digits

private theorem render_eq (s : String) (j : Fin 4) :
    FamilyF0DelayTagged.render (s,j) = FrozenFrames.label j s := by
  simp only [FamilyF0DelayTagged.render,FrozenFrames.label,FrozenFrames.suffix]
  split <;> simp only [String.append_empty,String.append_assoc]

private theorem boundary_eq (g : DelayStructuralCore.Label) (j : Fin 4)
    (notGate : ∀ mu p, g ≠ .gate mu p) :
    DelayDepositRepairLabels.boundaryRendered g j =
      FrozenFrames.label j (DelayStructuralSpelling.spell g) := by
  cases g <;> (try exact (notGate _ _ rfl).elim)
  all_goals
    change FamilyF0DelayTagged.render (_, (0 : Fin 4)+j) = _
    rw [zero_add,render_eq]
    rfl

private theorem gate_noL (mu : DelayStructuralControl.Mode) (p : DelayStructuralControl.Parity)
    (j : Fin 4) : 'L' ∉ (DelayDepositRepairLabels.boundaryRendered (.gate mu p) j).toList := by
  rw [DelayDepositRepairLabels.boundary_gate,render_eq]
  have base : 'L' ∉ (FamilyF0DelayTagged.gateBase mu p).toList := by
    rw [← DelayDepositTravelBoundary.initial_lo3 mu p]
    exact R5StarFReceivingCompat.trv_north_noL _
  simp only [FrozenFrames.label,String.toList_append,List.mem_append,not_or]
  exact ⟨base,frame_noL _⟩

end DlyMarks

namespace NativeFamily
attribute [local irreducible] Inventory.stock
open R5StarFOrientCore (OrientedBy)
open R5StarTrvStationOrient (rot)
open R5StarLftCopyGrammar (RecvLft recvLft_functional recvLft_safe)

/-- Internal witnesses are original source entries, not an additional field of
an occurrence or a proposed classification of arbitrary inventory tiles. -/
private inductive SourceInput where
  | liftStation (p : Parity) (s : LiftLft1R5Control.State) (b : Bool)
      (en : Ent) (hen : en ∈ ents p b (LiftLft1R5Control.written s b))
  | liftRoute (p : Parity) (k : LiftLft1R5Route.RouteKey)
      (en : R5Lift1RouteJ.EntR) (hen : en ∈ SourceMembership.actualE)
  | copyStation (p : Parity) (j : Pass) (mu : Mode) (b : Bool)
      (en : Ent) (hen : en ∈ ents p b b)
  | copyRoute (p : Parity) (j : Pass) (mu : Mode)
      (en : R5Lift1RouteJ.EntR) (hen : en ∈ SourceMembership.actualE)

private def SourceInput.tile : SourceInput → PhysicalTile 3 String
  | .liftStation p s b en _ => R5StarLft1StationOrient.strTile p s b en
  | .liftRoute p k en _ => R5StarLft1RouteOrient.rTile p k en
  | .copyStation p j mu b en _ => copyStationTile p j mu b en
  | .copyRoute p j mu en _ => copyRouteTile p j mu en
private def SourceInput.label : SourceInput → String
  | .liftStation p s b en _ => spellG (tag p s b (inLab en))
  | .liftRoute p k en _ => R5Lift1RouteJ.spellR p k (R5Lift1RouteJ.inLabR en)
  | .copyStation p j mu b en _ => spellG2 j mu (tag p identityState b (inLab en))
  | .copyRoute p j mu en _ => R5Lift1RouteJ.spellWR (G10PaintLiftCopy.copyBase p j mu)
      (R5Lift1RouteJ.inLabR en)
private def SourceInput.dir : SourceInput → Direction 3
  | .liftStation _ _ _ en _ => en.ind
  | .liftRoute _ _ en _ => en.ind
  | .copyStation _ _ _ _ en _ => en.ind
  | .copyRoute _ _ _ en _ => en.ind

private theorem SourceInput.input (a : SourceInput) : a.tile a.dir = some a.label := by
  cases a with
  | liftStation p s b en hen =>
    have hin := R5Lift1J.inFace_some ((R5Lift1J.allShapes p b _).ent en hen).1
    simp only [tile,dir,label,R5StarLft1StationOrient.strTile_eq,relabel,hin,Option.map_some]
  | liftRoute p k en hen =>
    have hin := R5Lift1RouteJ.inFaceR en
      (R5Lift1RouteJ.faces_all en (NativeReflection.actual_sub_all en hen)).1
    simp only [tile,dir,label,R5StarLft1RouteOrient.rTile,relabel,hin,Option.map_some]
  | copyStation p j mu b en hen =>
    simp only [tile,dir,label,copyStationTile,relabel,
      NativeReflection.station_input p b en hen,Option.map_some]
  | copyRoute p j mu en hen =>
    have hin := R5Lift1RouteJ.inFaceR en
      (R5Lift1RouteJ.faces_all en (NativeReflection.actual_sub_all en hen)).1
    simp only [tile,dir,label,copyRouteTile,relabel,hin,Option.map_some]

private theorem SourceInput.receiving (a : SourceInput) : RecvLft a.label a.dir := by
  cases a with
  | liftStation p s b en hen =>
    have hin := R5Lift1J.inFace_some ((R5Lift1J.allShapes p b _).ent en hen).1
    refine Or.inl (Or.inl ⟨_,⟨p,s,b,en,hen,en.ind,?_⟩,rfl,?_⟩)
    · simp only [relabel,hin,Option.map_some]
    · exact (R5Lift1J.recv_in p s b (R5Lift1J.allShapes p b _) en hen).2
  | liftRoute p k en hen =>
    have all := NativeReflection.actual_sub_all en hen
    exact Or.inl (Or.inr ⟨p,k,_,NativeReflection.route_face en all,rfl,
      (R5Lift1RouteJ.recvR_in p k en all).2⟩)
  | copyStation p j mu b en hen =>
    exact Or.inr (Or.inl ⟨p,j,mu,b,_,NativeReflection.station_face p b en hen,rfl,
      (NativeReflection.station_recv p b en hen).2⟩)
  | copyRoute p j mu en hen =>
    have all := NativeReflection.actual_sub_all en hen
    exact Or.inr (Or.inr ⟨p,j,mu,_,NativeReflection.route_face en all,rfl,
      (R5Lift1RouteJ.recvR_in p .D en all).2⟩)

private theorem SourceInput.member (a : SourceInput) :
    a.tile ∈ LiftCopyR5Family.lftFamily.stock := by
  cases a with
  | liftStation p s b en hen =>
    rw [LiftCopyR5Family.lftFamily,Family.stock_union]
    apply Finset.mem_union_left
    rw [LiftLft1R5Shear.lift1Family,Family.stock_union]
    exact Finset.mem_union_left _ (R5StarLft1StationOrient.strTile_mem_station p s b en hen)
  | liftRoute p k en hen =>
    rw [LiftCopyR5Family.lftFamily,Family.stock_union]
    apply Finset.mem_union_left
    rw [LiftLft1R5Shear.lift1Family,Family.stock_union]
    exact Finset.mem_union_right _ (SourceMembership.lift_route_mem p k en hen)
  | copyStation p j mu b en hen =>
    exact R5StarLftCopyGrammar.copy_mem_lft _ (SourceMembership.station_mem p j mu b en hen)
  | copyRoute p j mu en hen =>
    exact R5StarLftCopyGrammar.copy_mem_lft _ (SourceMembership.route_mem p j mu en hen)

private theorem SourceInput.of_member (t : PhysicalTile 3 String)
    (ht : t ∈ LiftCopyR5Family.lftFamily.stock) : ∃ a : SourceInput, t = a.tile := by
  rw [LiftCopyR5Family.lftFamily,Family.stock_union,Finset.mem_union] at ht
  rcases ht with hl | hc
  · rw [LiftLft1R5Shear.lift1Family,Family.stock_union,Finset.mem_union] at hl
    rcases hl with hs | hr
    · obtain ⟨p,s,b,en,hen,he⟩ := R5StarLft1StationOrient.mem_station_cases t hs
      exact ⟨.liftStation p s b en hen,he⟩
    · obtain ⟨p,k,en,hen,he⟩ := SourceMembership.lift_route_cases t hr
      exact ⟨.liftRoute p k en hen,he⟩
  · rcases SourceMembership.copy_cases t hc with ⟨p,j,mu,b,en,hen,he⟩ | ⟨p,j,mu,en,hen,he⟩
    · exact ⟨.copyStation p j mu b en hen,he⟩
    · exact ⟨.copyRoute p j mu en hen,he⟩

private theorem SourceInput.oriented (a : SourceInput) :
    OrientedBy RecvLft a.tile a.dir := by
  obtain ⟨i,oriented,_⟩ := R5StarLftCopyGrammar.lftFamily_oriented a.tile a.member
  by_cases same : a.dir = i
  · simpa only [same] using oriented
  · have outgoing := oriented.2 a.dir a.label a.input same
    have absurd := recvLft_functional a.label a.dir a.dir.opposite a.receiving outgoing
    exact (Direction.opposite_ne_self a.dir absurd.symm).elim

private theorem actual_shallow (en : R5Lift1RouteJ.EntR)
    (hen : en ∈ SourceMembership.actualE) : R5SpellFaithful.Shallow (R5Lift1RouteJ.inLabR en) :=
  R5StarLftCopyGrammar.RouteFace_shallow
    (NativeReflection.route_face en (NativeReflection.actual_sub_all en hen))

private theorem actual_noLaunch (en : R5Lift1RouteJ.EntR)
    (hen : en ∈ SourceMembership.actualE) :
    R5StarLftCopyGrammar.SourceWord.NoLaunch (R5Lift1RouteJ.inLabR en) := by
  have face := NativeReflection.route_face en (NativeReflection.actual_sub_all en hen)
  exact R5StarLftCopyGrammar.SourceWord.noLaunch_of_shallow _ (actual_shallow en hen)
    (NativeReflection.actual_no_launch en hen)
    (fun n eq => R5StarLftCopyGrammar.RouteDomain.RouteFace_not_shear_launch n (eq ▸ face))

private theorem copy_canonical (p : Parity) (b : Bool) (en : Ent)
    (hen : en ∈ ents p b b) :
    R5SpellFaithful2.CanonB (tag p identityState b (inLab en)) = true := by
  apply SourceSeparation.query_canonical p identityState b en
  simpa only [LiftCopyR5Family.identity_written] using hen

private theorem SourceInput.recover (q c : SourceInput) (f f' : Fin 4)
    (face : FrozenFrames.tile f' c.tile (rot f q.dir) = some (FrozenFrames.label f q.label)) :
    f' = f ∧ FrozenFrames.tile f' c.tile = FrozenFrames.tile f q.tile := by
  obtain ⟨sameFrame,_,incoming⟩ := R5StarTrvStationInverse.input_from_query
    recvLft_functional recvLft_safe c.oriented q.label q.dir q.receiving f f' face
  have labels : q.label = c.label := Option.some.inj (incoming.symm.trans c.input)
  cases q with
  | liftStation p s b en hen =>
    cases c with
    | liftStation pc sc bc ec hc =>
      exact NativeReflection.lift_station p pc s sc b bc en ec hen hc f f' face
    | liftRoute pc kc ec hc =>
      exact (SourceSeparation.station_route_ne p pc s b en hen kc (R5Lift1RouteJ.inLabR ec) (actual_shallow ec hc) labels).elim
    | copyStation pc jc mc bc ec hc =>
      exact (SourceSeparation.old_copy_station_ne (tag p s b (inLab en)) (SourceSeparation.query_canonical p s b en hen) jc mc (tag pc identityState bc (inLab ec)) (copy_canonical pc bc ec hc) labels).elim
    | copyRoute pc jc mc ec hc =>
      exact (SourceSeparation.old_station_copy_route_ne (tag p s b (inLab en)) (SourceSeparation.query_canonical p s b en hen) pc jc mc (R5Lift1RouteJ.inLabR ec) (actual_shallow ec hc) (actual_noLaunch ec hc) labels).elim
  | liftRoute p k en hen =>
    cases c with
    | liftStation pc sc bc ec hc =>
      exact (SourceSeparation.station_route_ne pc p sc bc ec hc k (R5Lift1RouteJ.inLabR en) (actual_shallow en hen) labels.symm).elim
    | liftRoute pc kc ec hc =>
      have h := NativeReflection.lift_route p pc k kc en ec hen hc f f' face
      exact ⟨h.1,h.2.2.2⟩
    | copyStation pc jc mc bc ec hc =>
      exact (SourceSeparation.old_route_copy_station_ne p k (R5Lift1RouteJ.inLabR en) (actual_noLaunch en hen) jc mc (tag pc identityState bc (inLab ec)) (copy_canonical pc bc ec hc) labels).elim
    | copyRoute pc jc mc ec hc =>
      exact (SourceSeparation.old_route_copy_route_ne p pc k (R5Lift1RouteJ.inLabR en) (R5Lift1RouteJ.inLabR ec) (actual_noLaunch en hen) (actual_shallow ec hc) (actual_noLaunch ec hc) jc mc labels).elim
  | copyStation p j mu b en hen =>
    cases c with
    | liftStation pc sc bc ec hc =>
      exact (SourceSeparation.old_copy_station_ne (tag pc sc bc (inLab ec)) (SourceSeparation.query_canonical pc sc bc ec hc) j mu (tag p identityState b (inLab en)) (copy_canonical p b en hen) labels.symm).elim
    | liftRoute pc kc ec hc =>
      exact (SourceSeparation.old_route_copy_station_ne pc kc (R5Lift1RouteJ.inLabR ec) (actual_noLaunch ec hc) j mu (tag p identityState b (inLab en)) (copy_canonical p b en hen) labels.symm).elim
    | copyStation pc jc mc bc ec hc =>
      have h := NativeReflection.copy_station p pc j jc mu mc b bc en ec hen hc f f' face
      exact ⟨h.1,h.2.2.2⟩
    | copyRoute pc jc mc ec hc =>
      exact (SourceSeparation.copy_station_route_ne p pc j jc mu mc b en hen ec hc labels).elim
  | copyRoute p j mu en hen =>
    cases c with
    | liftStation pc sc bc ec hc =>
      exact (SourceSeparation.old_station_copy_route_ne (tag pc sc bc (inLab ec)) (SourceSeparation.query_canonical pc sc bc ec hc) p j mu (R5Lift1RouteJ.inLabR en) (actual_shallow en hen) (actual_noLaunch en hen) labels.symm).elim
    | liftRoute pc kc ec hc =>
      exact (SourceSeparation.old_route_copy_route_ne pc p kc (R5Lift1RouteJ.inLabR ec) (R5Lift1RouteJ.inLabR en) (actual_noLaunch ec hc) (actual_shallow en hen) (actual_noLaunch en hen) j mu labels.symm).elim
    | copyStation pc jc mc bc ec hc =>
      exact (SourceSeparation.copy_station_route_ne pc p jc j mc mu bc ec hc en hen labels.symm).elim
    | copyRoute pc jc mc ec hc =>
      have h := NativeReflection.copy_route p pc j jc mu mc en ec hen hc f f' face
      exact ⟨h.1,h.2.2.2.2⟩

private theorem native_fibre (q : SourceInput) (t : PhysicalTile 3 String)
    (ht : t ∈ LiftCopyR5Family.lftFamily.stock) (f f' : Fin 4)
    (face : FrozenFrames.tile f' t (rot f q.dir) = some (FrozenFrames.label f q.label)) :
    f' = f ∧ FrozenFrames.tile f' t = FrozenFrames.tile f q.tile := by
  obtain ⟨c,rfl⟩ := SourceInput.of_member t ht
  exact SourceInput.recover q c f f' face

/-- Full original mixed LIFT1/COPY stock queried at an actual LIFT1 station
input. Original predecessor contexts may alias; the whole tile is unique. -/
theorem lift_station (p : Parity) (s : LiftLft1R5Control.State) (b : Bool)
    (en : Ent) (hen : en ∈ ents p b (LiftLft1R5Control.written s b))
    (t : PhysicalTile 3 String) (ht : t ∈ LiftCopyR5Family.lftFamily.stock) (f f' : Fin 4)
    (face : FrozenFrames.tile f' t (rot f en.ind) =
      some (FrozenFrames.label f (spellG (tag p s b (inLab en))))) :
    f' = f ∧ FrozenFrames.tile f' t =
      FrozenFrames.tile f (R5StarLft1StationOrient.strTile p s b en) :=
  native_fibre (.liftStation p s b en hen) t ht f f' face

/-- Every actual emitted LIFT1 route input has its full original tile as the
unique receiver in the mixed stock, independently of the candidate frame. -/
theorem lift_route (p : Parity) (k : LiftLft1R5Route.RouteKey)
    (en : R5Lift1RouteJ.EntR) (hen : en ∈ SourceMembership.actualE)
    (t : PhysicalTile 3 String) (ht : t ∈ LiftCopyR5Family.lftFamily.stock) (f f' : Fin 4)
    (face : FrozenFrames.tile f' t (rot f en.ind) =
      some (FrozenFrames.label f (R5Lift1RouteJ.spellR p k (R5Lift1RouteJ.inLabR en)))) :
    f' = f ∧ FrozenFrames.tile f' t =
      FrozenFrames.tile f (R5StarLft1RouteOrient.rTile p k en) :=
  native_fibre (.liftRoute p k en hen) t ht f f' face

/-- Actual COPY station receiving fibres in the whole mixed stock preserve
the full pass/mode-coloured tile, not merely its decoded spelling. -/
theorem copy_station (p : Parity) (j : Pass) (mu : Mode) (b : Bool)
    (en : Ent) (hen : en ∈ ents p b b)
    (t : PhysicalTile 3 String) (ht : t ∈ LiftCopyR5Family.lftFamily.stock) (f f' : Fin 4)
    (face : FrozenFrames.tile f' t (rot f en.ind) =
      some (FrozenFrames.label f (spellG2 j mu (tag p identityState b (inLab en))))) :
    f' = f ∧ FrozenFrames.tile f' t = FrozenFrames.tile f (copyStationTile p j mu b en) :=
  native_fibre (.copyStation p j mu b en hen) t ht f f' face

/-- Actual COPY route receiving fibres preserve the original coloured full
route tile. The terminal launch output remains in its original source. -/
theorem copy_route (p : Parity) (j : Pass) (mu : Mode)
    (en : R5Lift1RouteJ.EntR) (hen : en ∈ SourceMembership.actualE)
    (t : PhysicalTile 3 String) (ht : t ∈ LiftCopyR5Family.lftFamily.stock) (f f' : Fin 4)
    (face : FrozenFrames.tile f' t (rot f en.ind) =
      some (FrozenFrames.label f (R5Lift1RouteJ.spellWR (G10PaintLiftCopy.copyBase p j mu)
        (R5Lift1RouteJ.inLabR en)))) :
    f' = f ∧ FrozenFrames.tile f' t = FrozenFrames.tile f (copyRouteTile p j mu en) :=
  native_fibre (.copyRoute p j mu en hen) t ht f f' face

/-- The actual designated inputs carry their original LIFT state/key field.
The genuine produced reset and terminal launch aliases are not asserted to
have this property on all faces. -/
private theorem SourceInput.hasL (q : SourceInput) : 'L' ∈ q.label.toList := by
  cases q with
  | liftStation p s b en hen =>
    rcases R5StarFReceivingCompat.lft_station_marker _
      (SourceSeparation.query_canonical p s b en hen) with marker | ⟨_,q,t,reset⟩
    · exact marker
    · have hr := R5StarLft1LabelDir.reset_c7 q t
      rw [← reset] at hr
      exact (SourceSeparation.input_not_reset_head p s b en hen hr).elim
  | liftRoute p k en hen =>
    exact R5StarFReceivingCompat.lft_route_hasL p k _ (actual_shallow en hen)
  | copyStation p j mu b en hen =>
    exact SourceMarks.StationFace_marks j mu (NativeReflection.station_face p b en hen)
  | copyRoute p j mu en hen =>
    exact SourceMarks.RouteFace_nonlaunch_marks p j mu _
      (NativeReflection.route_face en (NativeReflection.actual_sub_all en hen))
      (NativeReflection.actual_no_launch en hen)

private theorem SourceInput.noMY (q : SourceInput) :
    'M' ∉ q.label.toList ∧ 'Y' ∉ q.label.toList := by
  constructor
  · exact R5StarTdmCrossOrient.LftClean.receiving 'M' (Or.inl rfl) q.receiving
  · exact R5StarTdmCrossOrient.LftClean.receiving 'Y' (Or.inr rfl) q.receiving

private theorem SourceInput.not_tdm (q : SourceInput) (d : Direction 3)
    (h : R5StarTdmComponentOrient.RecvTdm q.label d) : False := by
  rcases h with ⟨j,mu,g,hg,eq,_⟩ | ⟨j,mu,p,en,hen,eq,_⟩
  · exact q.noMY.1 (eq ▸ R5StarTdmCrossOrient.tdm_station_M j mu g hg)
  · rcases R5StarTdmCrossOrient.tdm_route_hit j mu p _
      (R5StarTdnRouteOrient.inLab_shallow en hen) with hm | hy
    · exact q.noMY.1 (eq ▸ hm)
    · exact q.noMY.2 (eq ▸ hy)

/-- The four genuine TRAVEL→TDM/DELAY launches are kept in the alternative,
not incorrectly classified as labels omitting L. -/
private theorem trv_noL_or_tdm {L : String} {d : Direction 3}
    (h : R5StarTrvLabelDir.RecvDir L d) :
    'L' ∉ L.toList ∨ ∃ e, R5StarTdmComponentOrient.RecvTdm L e := by
  rcases h with ⟨g,hg,rfl,_⟩ | ⟨p,k,port,rfl,_⟩ | ⟨p,k,rfl,_⟩
  · exact Or.inl (R5StarFReceivingCompat.trv_station_noL g hg)
  · by_cases launch : port = .launch
    · subst port
      change 'L' ∉ (TravelTrvR5Route.nextLaunch p k).toList ∨ _
      cases k with
      | contD | nextD =>
        exact Or.inl (R5StarFReceivingCompat.trv_north_noL
          (.lo p.flip (TravelTrvR5Control.initial .D) 3))
      | contT | nextT =>
        exact Or.inl (R5StarFReceivingCompat.trv_north_noL
          (.lo p.flip (TravelTrvR5Control.initial .T) 3))
      | delayD => exact Or.inr ⟨zm,R5StarTdmCrossOrient.trv_delay_launch p.flip .D⟩
      | delayT => exact Or.inr ⟨zm,R5StarTdmCrossOrient.trv_delay_launch p.flip .T⟩
      | tdmD => exact Or.inr ⟨zm,R5StarTdmCrossOrient.trv_tdm_launch p.flip .D⟩
      | tdmT => exact Or.inr ⟨zm,R5StarTdmCrossOrient.trv_tdm_launch p.flip .T⟩
      | tdn0 => exact Or.inl (R5StarFReceivingCompat.trv_tdnLaunch_noL p.flip 1)
      | tdn1 => exact Or.inl (R5StarFReceivingCompat.trv_tdnLaunch_noL p.flip 4)
      | tdn3 => exact Or.inl (R5StarFReceivingCompat.trv_tdnLaunch_noL p.flip 10)
    · exact Or.inl (R5StarFReceivingCompat.trv_port_noL p k port launch)
  · exact Or.inl (R5StarFReceivingCompat.trv_routeReset_noL p k)

private theorem SourceInput.not_trv (q : SourceInput) (d : Direction 3)
    (h : R5StarTrvLabelDir.RecvDir q.label d) : False := by
  rcases trv_noL_or_tdm h with noL | ⟨e,hm⟩
  · exact noL q.hasL
  · exact q.not_tdm e hm

private theorem SourceInput.not_tdn (q : SourceInput) (d : Direction 3)
    (h : R5StarTdnComponentOrient.RecvTdn q.label d) : False :=
  (R5StarFReceivingCompat.recvTdn_avoids h).1 q.hasL

/-- Recover the native label of the *actual physical face*. No output face
is silently replaced by a designated input or by an existential direction. -/
private theorem SourceInput.label_from_face (q : SourceInput)
    {R : String → Direction 3 → Prop} (safe : R5StarFOrientCore.Safe R)
    {t : PhysicalTile 3 String} {i : Direction 3} (oriented : OrientedBy R t i)
    (f f' : Fin 4)
    (face : FrozenFrames.tile f' t (rot f q.dir) = some (FrozenFrames.label f q.label)) :
    ∃ d, R q.label d := by
  rw [FrozenFrames.tile_apply] at face
  obtain ⟨a,ha,labels⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨_,same⟩ := R5StarTrvComponentOrient.frame_eq
    (R5StarFOrientCore.oriented_fs safe oriented _ a ha)
    (recvLft_safe _ _ q.receiving) labels
  by_cases atInput : (FrameAction.dirPerm (QT.rhoPow f'.val)).symm (rot f q.dir) = i
  · rw [atInput,same] at ha
    exact ⟨i,oriented.1 q.label ha⟩
  · rw [same] at ha
    exact ⟨_,oriented.2 _ q.label ha atInput⟩

private theorem SourceInput.trv_ne (q : SourceInput)
    (t : PhysicalTile 3 String) (ht : t ∈ TravelTrvR5Family.trvFamily.stock) (f f' : Fin 4) :
    FrozenFrames.tile f' t (rot f q.dir) ≠ some (FrozenFrames.label f q.label) := by
  intro face
  obtain ⟨i,oriented,_⟩ := R5StarTrvComponentOrient.trv_oriented t ht
  obtain ⟨d,hd⟩ := q.label_from_face R5StarFOrientCore.trv_safe
    (R5StarFOrientCore.of_trv oriented) f f' face
  exact q.not_trv d hd

private theorem SourceInput.tdn_ne (q : SourceInput)
    (t : PhysicalTile 3 String) (ht : t ∈ FamilyF0TdnStructural.componentFamily.stock) (f f' : Fin 4) :
    FrozenFrames.tile f' t (rot f q.dir) ≠ some (FrozenFrames.label f q.label) := by
  intro face
  obtain ⟨i,oriented,_⟩ := R5StarTdnComponentOrient.tdn_oriented t ht
  obtain ⟨d,hd⟩ := q.label_from_face R5StarTdnComponentOrient.recvTdn_safe oriented f f' face
  exact q.not_tdn d hd

private theorem SourceInput.tdm_ne (q : SourceInput)
    (t : PhysicalTile 3 String) (ht : t ∈ TdmStructuralPassFamily.componentFamily.stock) (f f' : Fin 4) :
    FrozenFrames.tile f' t (rot f q.dir) ≠ some (FrozenFrames.label f q.label) := by
  intro face
  obtain ⟨i,oriented,_⟩ := R5StarTdmComponentOrient.tdm_oriented t ht
  obtain ⟨d,hd⟩ := q.label_from_face R5StarTdmComponentOrient.recvTdm_safe oriented f f' face
  exact q.not_tdm d hd

private theorem SourceInput.framed_noMY (q : SourceInput) (f : Fin 4) :
    'M' ∉ (FrozenFrames.label f q.label).toList ∧
      'Y' ∉ (FrozenFrames.label f q.label).toList := by
  simp only [FrozenFrames.label,String.toList_append,List.mem_append,not_or]
  exact ⟨⟨q.noMY.1,(DlyMarks.frame_noMY f).1⟩,
    ⟨q.noMY.2,(DlyMarks.frame_noMY f).2⟩⟩

private theorem SourceInput.dly_ne (q : SourceInput) (j : Fin 4)
    (t : PhysicalTile 3 String) (ht : t ∈ (DelayDepositFBoundary.dlyComponent j).stock)
    (f : Fin 4) : t (rot f q.dir) ≠ some (FrozenFrames.label f q.label) := by
  obtain ⟨u,hu,rfl⟩ := (DelayDepositFBoundary.dlyComponent_mem j t).mp ht
  rw [DelayDepositFBoundary.dlyRenderedTile_face]
  intro face
  obtain ⟨g,hg,equal⟩ := Option.map_eq_some_iff.mp face
  have implemented := DelayStructuralFaceSupport.source_implemented u hu _ g hg
  by_cases gate : ∃ mu p, g = .gate mu p
  · obtain ⟨mu,p,rfl⟩ := gate
    have noL := DlyMarks.gate_noL mu p j
    apply noL
    rw [equal,FrozenFrames.label,String.toList_append]
    exact List.mem_append_left _ q.hasL
  · have notGate : ∀ mu p, g ≠ .gate mu p := by
      intro mu p same
      exact gate ⟨mu,p,same⟩
    have raw := DlyMarks.implementedMY g implemented notGate
    rw [DlyMarks.boundary_eq g j notGate] at equal
    have hit : 'M' ∈ (FrozenFrames.label j (DelayStructuralSpelling.spell g)).toList ∨
        'Y' ∈ (FrozenFrames.label j (DelayStructuralSpelling.spell g)).toList := by
      simp only [FrozenFrames.label,String.toList_append,List.mem_append]
      tauto
    rw [equal] at hit
    exact hit.elim (q.framed_noMY f).1 (q.framed_noMY f).2

private theorem plain_component_stock (F : Family String) (j : Fin 4) :
    (((F.lift (FrameAction.tag0 String)).frame (FrameAction.standard String) j).lift
      FamilyF0TaggedCore.render).stock = F.stock.image (FrozenFrames.tile j) := by
  rw [Family.stock_lift,Family.stock_frame,Family.stock_lift,Finset.image_image,Finset.image_image]
  apply Finset.image_congr
  intro t _
  exact DelayDepositTravelBoundary.plain_frame_tile j t

/-- Complete actual F-family receiver projection. All five installed source
components are consumed. Actual DELAY gates keep their intrinsic frame tag;
actual TDM/DELAY and terminal COPY/TRV launch outputs are not deleted. -/
private theorem f_input_fibre (q : SourceInput) (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (FamilyF0Structural.family j).stock) (f : Fin 4)
    (face : t (rot f q.dir) = some (FrozenFrames.label f q.label)) :
    t = FrozenFrames.tile f q.tile := by
  rw [DelayDepositOldBoundary.F_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with (((ht | ht) | ht) | ht) | ht
  · rw [DelayDepositTravelBoundary.component_stock] at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact (q.trv_ne u hu f j face).elim
  · exact (q.dly_ne j t ht f face).elim
  · change t ∈ (((LiftCopyR5Family.lftFamily.lift (FrameAction.tag0 String)).frame
      (FrameAction.standard String) j).lift FamilyF0TaggedCore.render).stock at ht
    rw [plain_component_stock] at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact (native_fibre q u hu f j face).2
  · change t ∈ (((TdmStructuralPassFamily.componentFamily.lift (FrameAction.tag0 String)).frame
      (FrameAction.standard String) j).lift FamilyF0TaggedCore.render).stock at ht
    rw [plain_component_stock] at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact (q.tdm_ne u hu f j face).elim
  · change t ∈ (((FamilyF0TdnStructural.componentFamily.lift (FrameAction.tag0 String)).frame
      (FrameAction.standard String) j).lift FamilyF0TaggedCore.render).stock at ht
    rw [plain_component_stock] at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact (q.tdn_ne u hu f j face).elim

/-- Original LIFT1 station inputs recover the full tile across all five
actual F components and all independent physical frames. -/
theorem f_lift_station (p : Parity) (s : LiftLft1R5Control.State) (b : Bool)
    (en : Ent) (hen : en ∈ ents p b (LiftLft1R5Control.written s b))
    (j : Fin 4) (t : PhysicalTile 3 String) (ht : t ∈ (FamilyF0Structural.family j).stock)
    (f : Fin 4) (face : t (rot f en.ind) =
      some (FrozenFrames.label f (spellG (tag p s b (inLab en))))) :
    t = FrozenFrames.tile f (R5StarLft1StationOrient.strTile p s b en) :=
  f_input_fibre (.liftStation p s b en hen) j t ht f face

/-- Actual emitted original LIFT1 route input, across the entire F family. -/
theorem f_lift_route (p : Parity) (k : LiftLft1R5Route.RouteKey)
    (en : R5Lift1RouteJ.EntR) (hen : en ∈ SourceMembership.actualE)
    (j : Fin 4) (t : PhysicalTile 3 String) (ht : t ∈ (FamilyF0Structural.family j).stock)
    (f : Fin 4) (face : t (rot f en.ind) =
      some (FrozenFrames.label f (R5Lift1RouteJ.spellR p k (R5Lift1RouteJ.inLabR en)))) :
    t = FrozenFrames.tile f (R5StarLft1RouteOrient.rTile p k en) :=
  f_input_fibre (.liftRoute p k en hen) j t ht f face

/-- Original pass/mode-coloured COPY station input, across the entire F family. -/
theorem f_copy_station (p : Parity) (pass : Pass) (mu : Mode) (b : Bool)
    (en : Ent) (hen : en ∈ ents p b b)
    (j : Fin 4) (t : PhysicalTile 3 String) (ht : t ∈ (FamilyF0Structural.family j).stock)
    (f : Fin 4) (face : t (rot f en.ind) =
      some (FrozenFrames.label f (spellG2 pass mu (tag p identityState b (inLab en))))) :
    t = FrozenFrames.tile f (copyStationTile p pass mu b en) :=
  f_input_fibre (.copyStation p pass mu b en hen) j t ht f face

/-- Original pass/mode-coloured COPY route input, across the entire F family. -/
theorem f_copy_route (p : Parity) (pass : Pass) (mu : Mode)
    (en : R5Lift1RouteJ.EntR) (hen : en ∈ SourceMembership.actualE)
    (j : Fin 4) (t : PhysicalTile 3 String) (ht : t ∈ (FamilyF0Structural.family j).stock)
    (f : Fin 4) (face : t (rot f en.ind) =
      some (FrozenFrames.label f (R5Lift1RouteJ.spellWR (G10PaintLiftCopy.copyBase p pass mu)
        (R5Lift1RouteJ.inLabR en)))) :
    t = FrozenFrames.tile f (copyRouteTile p pass mu en) :=
  f_input_fibre (.copyRoute p pass mu en hen) j t ht f face

/-- The framed input equation of an actual source entry. -/
private theorem SourceInput.framed_input (q : SourceInput) (f : Fin 4) :
    FrozenFrames.tile f q.tile (rot f q.dir) = some (FrozenFrames.label f q.label) := by
  rw [FrozenFrames.tile_apply]
  simp only [rot,Equiv.symm_apply_apply,q.input,Option.map_some]

/-- The framed original query tile lies in the old stock, through the literal
`Fam.f` component injection and the lft arm of `F_stock`. -/
private theorem SourceInput.oldStock_framed (q : SourceInput) (f : Fin 4) :
    FrozenFrames.tile f q.tile ∈ DelayDepositRepairLabels.oldStock := by
  rw [DelayDepositRepairLabels.oldStock]
  apply Finset.mem_union_left
  apply (Inventory.mem_stock (I := R5Inventory.r5Inventory)).mpr
  refine ⟨R5Inventory.Fam.f f,?_⟩
  change FrozenFrames.tile f q.tile ∈ (FamilyF0Structural.family f).stock
  rw [DelayDepositOldBoundary.F_stock]
  apply Finset.mem_union_left
  apply Finset.mem_union_left
  apply Finset.mem_union_right
  change FrozenFrames.tile f q.tile ∈
    (((LiftCopyR5Family.lftFamily.lift (FrameAction.tag0 String)).frame
      (FrameAction.standard String) f).lift FamilyF0TaggedCore.render).stock
  rw [plain_component_stock]
  exact Finset.mem_image_of_mem _ q.member

/-- A non-gate boundary label carries the DELAY `M`/`Y` marker, contradicting the
actual LIFT1/COPY label's marker freeness. -/
private theorem SourceInput.boundary_ne (q : SourceInput) (j f : Fin 4)
    (g : DelayStructuralCore.Label) (notGate : ∀ mu p, g ≠ .gate mu p)
    (implemented : DelayStructuralFaceSupport.Implemented g)
    (h : FrozenFrames.label f q.label = DelayDepositRepairLabels.boundaryRendered g j) :
    False := by
  have raw := DlyMarks.implementedMY g implemented notGate
  have eq := DlyMarks.boundary_eq g j notGate
  have key := h.trans eq
  rcases raw with hm | hy
  · have hmem : 'M' ∈ (FrozenFrames.label j (DelayStructuralSpelling.spell g)).toList := by
      rw [FrozenFrames.label,String.toList_append]
      exact List.mem_append_left _ hm
    rw [← key] at hmem
    exact (q.framed_noMY f).1 hmem
  · have hmem : 'Y' ∈ (FrozenFrames.label j (DelayStructuralSpelling.spell g)).toList := by
      rw [FrozenFrames.label,String.toList_append]
      exact List.mem_append_left _ hy
    rw [← key] at hmem
    exact (q.framed_noMY f).2 hmem

/-- Fresh replacement tiles never carry an actual LIFT1/COPY receiving label. -/
private theorem SourceInput.new_ne (q : SourceInput)
    (a : DelayDepositRepairStock.Params) (j f : Fin 4)
    (i : Fin (DelayDepositRepairStock.newPoints a).length) (e : Direction 3) :
    DelayDepositRepairStock.newTile a j i e ≠ some (FrozenFrames.label f q.label) := by
  intro face
  obtain ⟨ph, bit, first, final, hk⟩ := DelayDepositRepairStock.key_deposit a
  rcases Tile.Section4.U4.DelayDepositRepairInternal.newTile_boundary_or_fresh a j i e _ face with
    ⟨-, -, reset⟩ | ⟨n, fresh⟩ | ⟨d, l, hfinal, -, boundary⟩
  · exact q.boundary_ne j f (.resetStart a.1 a.2.1 (.live (DelayDepositRepairStock.key a)))
      (by intro mu p same; cases same) (by trivial) reset
  · have hold := q.oldStock_framed f
    have framed := q.framed_input f
    have hne := DelayDepositRepairLabels.freshRendered_ne_old_face
      (DelayDepositRepairStock.fields a n) j (FrozenFrames.tile f q.tile) hold
      (rot f q.dir) (FrozenFrames.label f q.label) framed
    exact hne (fresh.symm)
  · rw [hk] at hfinal
    cases final with
    | true =>
      simp only [DelayStructuralRoutePrefix.prefixFinal] at hfinal
      obtain ⟨-, rfl⟩ := hfinal
      have noL := DlyMarks.gate_noL a.1 (DelayStructuralControl.uniformLaunch a.2.1 ph) j
      apply noL
      rw [← boundary]
      rw [FrozenFrames.label, String.toList_append]
      exact List.mem_append_left _ q.hasL
    | false =>
      simp only [DelayStructuralRoutePrefix.prefixFinal] at hfinal
      obtain ⟨-, rfl⟩ := hfinal
      exact q.boundary_ne j f (.route a.1 a.2.1 (.deposit ph bit first false) .tailFork)
        (by intro mu p same; cases same) (by trivial) boundary

#check @SourceInput.new_ne
#print axioms SourceInput.new_ne

end NativeFamily

namespace SourceNamespace

open OwnedCore OwnedFamHeads OwnedFamGroupA OwnedFamGroupB
  OwnedFamRet OwnedFamCbp
open P5TOwnForeign (drp_grammar q6d_grammar)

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

abbrev Ns (s : String) : Prop := HeadIn heads s

private theorem source_prefix (s : LiftLft1R5Control.State) :
    ∃ rest, LiftLft1R5Control.sourceStateName s = "LFT" ++ rest := by
  obtain ⟨rest, hr⟩ := R5SpellFaithful2.name_head s
  refine ⟨"1." ++ String.ofList rest, ?_⟩
  apply String.toList_injective
  simpa only [String.toList_append, String.toList_ofList,
    show "LFT".toList = ['L','F','T'] from rfl,
    show "1.".toList = ['1','.'] from rfl, List.cons_append,
    List.nil_append] using hr

private theorem state_head (pre : String) (s : LiftLft1R5Control.State)
    (hp : StemIn heads (pre ++ "LFT")) :
    StemIn heads (pre ++ LiftLft1R5Control.sourceStateName s) := by
  obtain ⟨rest, hr⟩ := source_prefix s
  rw [hr, ← String.append_assoc]
  exact StemIn.append hp rest

attribute [local irreducible] LiftLft1R5Control.sourceStateName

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
        let name := if right.isAppOf ``LiftLft1R5Control.sourceStateName then
          ``state_head else ``StemIn.append
        for child in (← goal.apply (mkConst name)) do solve fuel child
  solve 128 (← getMainGoal)
  replaceMainGoal []

private theorem north_head (g : LiftLft1R5Spelling.NorthPort) :
    StemIn heads (LiftLft1R5Spelling.northPortSpell g) := by
  cases g <;> (try cases ‹LiftLft1R5Spelling.Transition›) <;> cases ‹Parity› <;>
    dsimp only [LiftLft1R5Spelling.northPortSpell, LiftLft1R5Spelling.northBase,
      LiftLft1R5Spelling.transitionTuple, LiftLft1R5Spelling.sourceStateName,
      LiftLft1R5Spelling.paritySpell] <;>
    simp only [← String.append_assoc, String.reduceAppend] <;> lft_input_stem

private theorem guide_head (p : Parity) (s : LiftLft1R5Control.State)
    (g : LiftLft1R5Spelling.GuidePort) :
    StemIn heads (LiftLft1R5Spelling.guidePortSpell p s g) := by
  cases g <;> cases p <;>
    dsimp only [LiftLft1R5Spelling.guidePortSpell, LiftLft1R5Spelling.paritySpell] <;>
    simp only [← String.append_assoc, String.reduceAppend] <;> lft_input_stem

private theorem shear_head (s : String) (n : Nat) :
    StemIn heads (LiftLft1R5Shear.shearLabel s n) := by
  dsimp only [LiftLft1R5Shear.shearLabel]
  lft_input_stem

/-- The reset-start spelling class is excluded by the original station input
check; no activity or equality of transition contexts is assumed. -/
theorem lift_station_head (p : Parity) (s : LiftLft1R5Control.State) (b : Bool)
    (en : Ent) (hen : en ∈ ents p b (LiftLft1R5Control.written s b)) :
    Ns (spellG (tag p s b (inLab en))) := by
  rcases R5StarLft1LabelDir.station_class _
      (SourceSeparation.query_canonical p s b en hen) with
    ⟨port,eq⟩ | ⟨q,t,port,eq⟩ | ⟨_,q,t,eq⟩ | ⟨port,n,eq⟩
  · rw [eq]; exact HeadIn.of_stemIn (north_head port)
  · rw [eq]; exact HeadIn.of_stemIn (guide_head q t port)
  · have hr := R5StarLft1LabelDir.reset_c7 q t
    rw [← eq] at hr
    exact (SourceSeparation.input_not_reset_head p s b en hen hr).elim
  · rw [eq]; exact HeadIn.of_stemIn (shear_head _ n)

private theorem route_base_head (p : Parity) (k : LiftLft1R5Route.RouteKey)
    (l : R5Lift1RouteJ.LR) (ns : R5SpellFaithful.NotShear l)
    (nl : l ≠ .launch) : StemIn heads (R5Lift1RouteJ.baseR p k l) := by
  cases l
  case launch => exact (nl rfl).elim
  case shear l n => exact ns.elim
  case missing => exact ns.elim
  all_goals
    cases p <;> cases k <;>
      dsimp only [R5Lift1RouteJ.baseR, LiftLft1R5Route.resetStart,
        LiftLft1R5Route.tailEdge, LiftLft1R5Route.tailFork,
        LiftLft1R5Route.lowerStart, LiftLft1R5Route.lowerEdge,
        LiftLft1R5Route.westIn, LiftLft1R5Route.westEdge,
        LiftLft1R5Route.westArrive, LiftLft1R5Route.upperStart,
        LiftLft1R5Route.headEdge, LiftLft1R5Route.routeLabel,
        LiftLft1R5Route.keyed, LiftLft1R5Route.routeKeyName,
        LiftLft1R5Spelling.paritySpell, R5SpellFaithful.intercalate1,
        R5SpellFaithful.intercalate2, R5SpellFaithful.intercalate3,
        R5SpellFaithful.intercalate4] <;>
      simp only [← String.append_assoc, String.reduceAppend] <;> lft_input_stem

private theorem lift_route_word_head (p : Parity) (k : LiftLft1R5Route.RouteKey)
    (l : R5Lift1RouteJ.LR) (sh : R5SpellFaithful.Shallow l)
    (nl : R5StarLftCopyGrammar.SourceWord.NoLaunch l) :
    StemIn heads (R5Lift1RouteJ.spellR p k l) := by
  cases l
  case shear l n => exact shear_head _ n
  case missing => exact sh.elim
  case launch => exact nl.elim
  all_goals
    dsimp only [R5Lift1RouteJ.spellR, R5Lift1RouteJ.spellWR]
    apply route_base_head p k
    · trivial
    · intro h; cases h

/-- The emitted route domain retains all original keyed branches and shear
labels, while excluding only the prospective one-face launch internally. -/
theorem lift_route_head (p : Parity) (k : LiftLft1R5Route.RouteKey)
    (en : R5Lift1RouteJ.EntR) (hen : en ∈ SourceMembership.actualE) :
    Ns (R5Lift1RouteJ.spellR p k (R5Lift1RouteJ.inLabR en)) := by
  apply HeadIn.of_stemIn
  exact lift_route_word_head p k _
    (NativeFamily.actual_shallow en hen)
    (NativeFamily.actual_noLaunch en hen)

private theorem copy_base_head (p : Parity) (j : Pass) (mu : Mode) (b : Bool)
    (l : LL) (ns : ∀ a n, l ≠ .shear a n) (nm : l ≠ .missing) :
    StemIn heads (LiftCopyR5Family.copySpell j mu (R5Lift1J.baseL p identityState b l)) := by
  rw [R5StarLftCopyGrammar.SourceWord.baseL_word,
    R5StarLftCopyGrammar.SourceWord.copySpell_word j mu _
      (R5StarLftCopyGrammar.SourceWord.baseWord_good p b l)]
  cases l
  case shear a n => exact (ns a n rfl).elim
  case missing => exact (nm rfl).elim
  all_goals
    (try cases ‹LiftLft1R5Spelling.GuidePort›) <;> cases p <;>
      dsimp only [R5StarLftCopyGrammar.SourceWord.baseWord,
        R5StarLftCopyGrammar.SourceWord.stateWord,
        R5StarLftCopyGrammar.SourceWord.transitionWord,
        R5StarLftCopyGrammar.SourceWord.renderW,
        R5StarLftCopyGrammar.SourceWord.pieceStr, List.map,
        R5StarReplaceChunks.concat_cons, R5StarReplaceChunks.concat_nil,
        LiftCopyR5Family.passName, LiftCopyR5Family.passKey,
        LiftLft1R5Spelling.paritySpell] <;>
      simp only [String.append_empty, String.empty_append,
        ← String.append_assoc, String.reduceAppend] <;> lft_input_stem

private theorem copy_local_head (p : Parity) (j : Pass) (mu : Mode) (b : Bool)
    (l : LL) (nm : l ≠ .missing) :
    StemIn heads (R5Lift1J.spellW
      (LiftCopyR5Family.copySpell j mu ∘ R5Lift1J.baseL p identityState b) l) := by
  cases l
  case shear a n => exact shear_head _ n
  case missing => exact (nm rfl).elim
  all_goals exact copy_base_head p j mu b _ (by intros; intro h; cases h) nm

theorem copy_station_head (p : Parity) (j : Pass) (mu : Mode) (b : Bool)
    (en : Ent) (hen : en ∈ ents p b b) :
    Ns (spellG2 j mu (tag p identityState b (inLab en))) := by
  rw [R5Lift1J.spellG2_tag]
  apply HeadIn.of_stemIn
  apply copy_local_head
  intro missing
  have hc := SourceSeparation.query_canonical p identityState b en
    (by simpa only [LiftCopyR5Family.identity_written] using hen)
  simp [missing, tag, R5Lift1J.tag', R5SpellFaithful2.CanonB, R5Lift1J.isCur,
    R5SpellFaithful2.privBase] at hc

private theorem copy_route_base_head (p : Parity) (j : Pass) (mu : Mode)
    (l : R5Lift1RouteJ.LR) (ns : R5SpellFaithful.NotShear l)
    (nl : l ≠ .launch) :
    StemIn heads (G10PaintLiftCopy.copyBase p j mu l) := by
  rw [G10PaintLiftCopy.copyBase_ne p j mu l nl,
    R5StarLftCopyGrammar.SourceWord.baseR_word p l nl,
    R5StarLftCopyGrammar.SourceWord.copySpell_word j mu _
      (R5StarLftCopyGrammar.SourceWord.routeBaseWord_good p l)]
  cases l
  case launch => exact (nl rfl).elim
  case shear a n => exact ns.elim
  case missing => exact ns.elim
  all_goals
    cases p <;>
      dsimp only [R5StarLftCopyGrammar.SourceWord.routeBaseWord,
        R5StarLftCopyGrammar.SourceWord.keyedWord,
        R5StarLftCopyGrammar.SourceWord.renderW,
        R5StarLftCopyGrammar.SourceWord.pieceStr, List.map,
        R5StarReplaceChunks.concat_cons, R5StarReplaceChunks.concat_nil,
        LiftCopyR5Family.passName, LiftCopyR5Family.passKey,
        LiftLft1R5Spelling.paritySpell, R5SpellFaithful.intercalate1,
        R5SpellFaithful.intercalate2, R5SpellFaithful.intercalate3,
        R5SpellFaithful.intercalate4] <;>
      simp only [String.append_empty, String.empty_append,
        ← String.append_assoc, String.reduceAppend] <;> lft_input_stem

theorem copy_route_head (p : Parity) (j : Pass) (mu : Mode)
    (en : R5Lift1RouteJ.EntR) (hen : en ∈ SourceMembership.actualE) :
    Ns (R5Lift1RouteJ.spellWR (G10PaintLiftCopy.copyBase p j mu)
      (R5Lift1RouteJ.inLabR en)) := by
  apply HeadIn.of_stemIn
  have hs := NativeFamily.actual_shallow en hen
  have hn := NativeReflection.actual_no_launch en hen
  generalize R5Lift1RouteJ.inLabR en = l at hs hn ⊢
  cases l
  case shear l n => exact shear_head _ n
  case missing => exact hs.elim
  case launch => exact (hn rfl).elim
  all_goals
    dsimp only [R5Lift1RouteJ.spellWR]
    apply copy_route_base_head p j mu
    · trivial
    · intro h; cases h

/-- The same literal prefix comparison on character lists. The two equalities
bind the evaluated characters to the installed String grammars. -/
private def SepChars (P H : List (List Char)) : Prop :=
  ∀ p ∈ P, ∀ h ∈ H, ¬ p <+: h ∧ ¬ h <+: p
private instance (P H : List (List Char)) : Decidable (SepChars P H) := by
  unfold SepChars
  infer_instance
private theorem sep_chars_sound {P H : List String} {PC HC : List (List Char)}
    (hp : P.map String.toList = PC) (hh : H.map String.toList = HC)
    (sep : SepChars PC HC) : ∀ p ∈ P, Sep p H := by
  intro p hpm h hhm
  apply sep p.toList _ h.toList _
  · rw [← hp]; exact List.mem_map_of_mem hpm
  · rw [← hh]; exact List.mem_map_of_mem hhm

/-- Evaluate only literal source heads, and emit ordinary checked Eq.refl
bindings plus a decidable character-prefix proposition. -/
elab "lft_sep_chars " p:term : tactic => do
  let ps ← Lean.Elab.Term.elabTerm p (some (Lean.mkApp (Lean.mkConst ``List [0])
    (Lean.mkConst ``String)))
  let hs := Lean.mkConst ``heads
  let rec chars (fuel : Nat) (xs : Lean.Expr) : Lean.Meta.MetaM (List (List Char)) := do
    match fuel with
    | 0 => throwError "literal source-head traversal bound"
    | fuel+1 =>
      let xs ← Lean.Meta.whnf xs
      if xs.isAppOf ``List.nil then return []
      unless xs.isAppOfArity ``List.cons 3 do throwError "expected literal head list"
      let args := xs.getAppArgs
      let lit ← Lean.Meta.whnf args[1]!
      let some value := Lean.Meta.getStringValue? lit
        | throwError "expected original literal head, got {lit}"
      return value.toList :: (← chars fuel args[2]!)
  let pc := Lean.toExpr (← chars 128 ps)
  let hc := Lean.toExpr (← chars 128 hs)
  let proof ← Lean.Meta.mkDecideProof (Lean.mkApp2 (Lean.mkConst ``SepChars) pc hc)
  let bound := Lean.mkApp7 (Lean.mkConst ``sep_chars_sound) ps hs pc hc
    (← Lean.Meta.mkEqRefl pc) (← Lean.Meta.mkEqRefl hc) proof
  let goal ← Lean.Elab.Tactic.getMainGoal
  goal.assign bound
  Lean.Elab.Tactic.replaceMainGoal []

theorem regular_free (fam : R5Inventory.Fam)
    (nonF : ∀ j, fam ≠ .f j)
    (notEven : ∀ j, fam ≠ .q6e j)
    (notZ : ∀ j, fam ≠ .z10b j)
    (notCbp : ∀ side, fam ≠ .cbp side) :
    Free Ns (R5Inventory.r5Inventory.family fam) := by
  cases fam with
  | f j => exact (nonF j rfl).elim
  | q6e j => exact (notEven j rfl).elim
  | z10b j => exact (notZ j rfl).elim
  | bgate j => exact free_of_stemGrammar (bgate_grammar j) (by decide)
  | bgateSide side j => exact free_of_stemGrammar (bgateSide_grammar side j) (by decide)
  | cbp side => exact (notCbp side rfl).elim
  | cdprime j => exact free_of_stemGrammar (cdprime_grammar j) (by decide)
  | drp j => exact free_of_stemGrammar (drp_grammar j) (by decide)
  | fan side => exact free_of_stemGrammar (fan_grammar side) (by decide)
  | fup side => exact free_of_stemGrammar (fup_grammar side) (by decide)
  | leg j => exact free_of_stemGrammar (leg_grammar j) (by decide)
  | originGate j => exact free_of_stemGrammar (originGate_grammar j) (by decide)
  | originProbeRace j => exact free_of_stemGrammar (originProbeRace_grammar j) (by decide)
  | originRetCd j => exact free_of_stemGrammar (originRetCd_grammar j) (by decide)
  | originSeal j => exact free_of_stemGrammar (originSeal_grammar j) (by decide)
  | q6d j => exact free_of_stemGrammar (q6d_grammar j) (by decide)
  | q6eStitch j => exact free_of_stemGrammar (q6eStitch_grammar j) (by decide)
  | race55 j => exact free_of_stemGrammar (race55_grammar j) (by decide)
  | ret j => exact free_of_stemGrammar (ret_grammar j) (by lft_sep_chars retStems)
  | retSide side j => exact free_of_stemGrammar (retSide_grammar side j) (by lft_sep_chars strippedStems)
  | seed => exact free_of_stemGrammar seed_grammar (by lft_sep_chars seedStems)

end SourceNamespace

namespace StructuralForeign

open OwnedCore

/-- Some original Q6 reset-route ports share a constructor prefix with LIFT.
Their source words omit L; the Q6SEAL marker constructors instead separate
at their literal source tag. Neither alternative changes their source faces. -/
private def NoL (s : String) : Prop := 'L' ∉ s.toList
private instance (s : String) : Decidable (NoL s) :=
  inferInstanceAs (Decidable ('L' ∉ s.toList))
private theorem noL_append (s t : String) : NoL (s ++ t) ↔ NoL s ∧ NoL t := by
  simp only [NoL, String.toList_append, List.mem_append, not_or]
private theorem noL_nat (n : Nat) : NoL (toString n) :=
  R5StarFReceivingCompat.trv_nat_noL n
private theorem noL_bit (b : Bool) : NoL (if b then "1" else "0") := by
  cases b <;> decide
private theorem noL_out (b : Bool) : NoL (if b then "out" else "in") := by
  cases b <;> decide
private theorem noL_par (p : Bool) : NoL (if p then "o" else "e") := by
  cases p <;> decide
private theorem noL_bits (bits : List Bool) : NoL (Q6StructuralState.bitsCode bits) := by
  induction bits with
  | nil => decide
  | cons b bits ih =>
    cases b <;> simpa only [Q6StructuralState.bitsCode, noL_append] using
      And.intro (by decide) ih

private theorem q6_name_noL (s : Q6StructuralState.State) :
    NoL (Q6StructuralState.sourceName s) := by
  cases s <;>
    simp only [Q6StructuralState.sourceName, noL_append, noL_nat, noL_bits,
      noL_bit, and_true, true_and] <;> decide

private theorem q6_north_noL (g : Q6StructuralReader.NorthPort) :
    NoL (Q6StructuralSpelling.northPortSpell g) := by
  cases g <;>
    dsimp only [Q6StructuralSpelling.northPortSpell, Q6StructuralSpelling.northBase,
      Q6StructuralSpelling.transitionSpell, Q6StructuralSpelling.stateSpell,
      Q6StructuralSpelling.paritySpell, Q6StructuralSpelling.bitSpell] <;>
    simp only [noL_append, q6_name_noL, noL_nat, noL_par, noL_bit, noL_out,
      true_and, and_true]
  all_goals try cases ‹Q6StructuralReader.StoreEdge›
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

macro "lft_q6_foreign" : tactic =>
  `(tactic| (apply Or.inr; repeat (first
    | (closed_goal; exact Away.literal (by decide))
    | apply Away.append)))

private theorem probe_label (l : Q6StructuralProbeReader.Label) :
    Foreign (Q6StructuralProbeReader.labelSpell l) := by
  apply Or.inr
  obtain ⟨head,member,pre⟩ := P5TOwnClass.probe_label_headIn l
  obtain ⟨rest,eq⟩ := pre
  refine ⟨head,String.ofList rest,?_,?_⟩
  · have sep : ∀ p ∈ P5TOwnClass.HProbe, Sep p SourceNamespace.heads := by
      lft_sep_chars P5TOwnClass.HProbe
    exact sep head member
  · apply String.toList_injective
    simpa only [String.toList_append, String.toList_ofList] using eq.symm

private theorem q6_label (l : Q6StructuralReader.Label) :
    Foreign (Q6StructuralSpelling.labelSpell l) := by
  cases l with
  | north port => exact Or.inl (q6_north_noL port)
  | downDown l => dsimp only [Q6StructuralSpelling.labelSpell]; lft_q6_foreign
  | markIn p s =>
    dsimp only [Q6StructuralSpelling.labelSpell]; lft_q6_foreign
  | markEdge p s i =>
    dsimp only [Q6StructuralSpelling.labelSpell]; lft_q6_foreign
  | guide p s port =>
    apply Or.inl
    cases port <;>
      dsimp only [Q6StructuralSpelling.labelSpell, Q6StructuralSpelling.guidePortSpell,
        Q6StructuralSpelling.paritySpell] <;>
      simp only [noL_append, noL_par, q6_name_noL, noL_nat, true_and, and_true] <;> decide
  | resetStart p key =>
    apply Or.inl
    cases key <;>
      dsimp only [Q6StructuralSpelling.labelSpell, Q6StructuralSpelling.resetKeySpell,
        Q6StructuralSpelling.paritySpell] <;>
      simp only [noL_append, noL_par, q6_name_noL, true_and, and_true] <;> decide
  | _ =>
    apply Or.inl
    dsimp only [Q6StructuralSpelling.labelSpell, Q6StructuralSpelling.paritySpell,
      Q6StructuralSpelling.bitSpell]
    try simp only [noL_append, noL_par, q6_name_noL, noL_bit, noL_nat, true_and, and_true]
    decide

private theorem even_spell (l : Q6StructuralReader.Label) :
    Foreign (Q6StructuralEvenStation.evenSpell l) := by
  cases l
  case backwriteIn => exact Or.inl (by decide)
  case backwriteResume => exact Or.inl (by decide)
  all_goals exact q6_label _

private theorem backwrite_edge (i : Nat) :
    Foreign (Q6StructuralEvenStation.backwriteEdge i) := by
  apply Or.inl
  change NoL ("c43-r1-edge[Q6SER,backwrite,e," ++ toString i ++ "]")
  simp only [noL_append, noL_nat, true_and, and_true]
  decide

private theorem spellTile_away (t : PhysicalTile 3 Q6StructuralReader.Label)
    (d : Direction 3) (l : String)
    (face : Q6StructuralEvenStation.spellTile t d = some l) : Foreign l := by
  obtain ⟨port, _, rfl⟩ := Option.map_eq_some_iff.mp face
  exact even_spell port

/-- Every element of the actual original station list is retained. -/
private theorem stationPiece_away (s : Q6StructuralState.State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String)
    (member : (q, t) ∈ Q6StructuralEvenStation.stationPiece s b)
    (d : Direction 3) (l : String) (face : t d = some l) : Foreign l := by
  simp only [Q6StructuralEvenStation.stationPiece, List.mem_append] at member
  rcases member with (member | member) | member
  · obtain ⟨⟨q0, t0⟩, _, he⟩ := List.mem_map.mp member
    cases he
    exact spellTile_away _ d l face
  · obtain ⟨i, _, he⟩ :=
      List.mem_map.mp (Q6eTypedEven.mem_ite_nil member)
    cases he
    exact Q6eTypedEven.detour_cases Foreign
      (even_spell .backwriteIn) (even_spell .backwriteResume)
      backwrite_edge i d l face
  · obtain ⟨⟨q0, t0⟩, _, he⟩ := List.mem_map.mp member
    cases he
    exact spellTile_away _ d l face

private theorem station_away (t : PhysicalTile 3 String)
    (member : t ∈ Q6StructuralEvenStation.family.stock)
    (d : Direction 3) (l : String) (face : t d = some l) : Foreign l := by
  change t ∈ Q6StructuralEvenStation.recipe.family.stock at member
  rw [Q6StructuralIndex.Recipe.family_stock,
    Q6StructuralIndex.Recipe.mem_stock_iff] at member
  obtain ⟨i, rfl⟩ := member
  let cell := (Q6StructuralEvenStation.stationPiece i.1.1 i.1.2)[i.2.val]
  have hm : cell ∈ Q6StructuralEvenStation.stationPiece i.1.1 i.1.2 :=
    List.getElem_mem i.2.isLt
  exact stationPiece_away i.1.1 i.1.2 cell.1 cell.2 hm d l face

private theorem probe_station_away (t : PhysicalTile 3 String)
    (member : t ∈ Z10BStructuralProbe.stationFamily.stock)
    (d : Direction 3) (l : String) (face : t d = some l) : Foreign l := by
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp member
  change Z10BStructuralProbe.repair
    (Q6StructuralProbeReader.physicalSpell (Q6StructuralProbeFamily.stationFamily.gen i))
      d = some l at face
  rcases Q6eTypedProbe.repair_face _ _ _ face with
    original | ⟨base, original, rfl⟩
  · obtain ⟨port, _, rfl⟩ := Option.map_eq_some_iff.mp original
    exact probe_label port
  · obtain ⟨port, _, rfl⟩ := Option.map_eq_some_iff.mp original
    exact Foreign.append (probe_label port) "#side0" (by decide)

private theorem probe_reset_port (port : Q6StructuralProbeResetLN.Port) :
    Foreign (Q6StructuralProbeResetLN.spell port) := by
  cases port with
  | launch p => exact probe_label (.north (.lo (!p) .head 3))
  | edge p phase i =>
    apply Or.inl
    cases phase <;>
      dsimp only [Q6StructuralProbeResetLN.spell, Q6StructuralProbeResetLN.phaseStem,
        Q6StructuralProbeReader.paritySpell] <;>
      simp only [noL_append, noL_par, noL_nat, true_and, and_true] <;> decide
  | lower p first =>
    apply Or.inl
    cases first <;>
      dsimp only [Q6StructuralProbeResetLN.spell, Q6StructuralProbeReader.paritySpell] <;>
      simp only [noL_append, noL_par, true_and, and_true] <;> decide
  | _ =>
    apply Or.inl
    dsimp only [Q6StructuralProbeResetLN.spell, Q6StructuralProbeReader.paritySpell]
    try simp only [noL_append, noL_par, true_and, and_true]
    decide

private theorem reset_away (t : PhysicalTile 3 String)
    (member : t ∈ Z10BStructuralProbe.resetFamily.stock)
    (d : Direction 3) (l : String) (face : t d = some l) : Foreign l := by
  obtain ⟨role, _, rfl⟩ := (Z10BStructuralProbe.mem_reset_stock t).mp member
  change (Q6StructuralProbeResetLN.typedFaces role d).map
    Q6StructuralProbeResetLN.spell = some l at face
  obtain ⟨port, _, rfl⟩ := Option.map_eq_some_iff.mp face
  exact probe_reset_port port

/-- Q6E's retained even seal has its own actual spell, including odd PROBE Lo3. -/
private theorem seal_port_away (port : Q6StructuralSealLN.Port) :
    Foreign (R5Q6Lo3Q6EStructural.sealSpell port) := by
  cases port with
  | edge ph i =>
    show Foreign ("c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," ++
      Q6StructuralSealLN.phaseName ph ++ "," ++ toString i ++ "]]")
    lft_q6_foreign
  | forkIn =>
    show Foreign "c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[fork-in]]"
    lft_q6_foreign
  | continuePort =>
    show Foreign "c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[continue]]"
    lft_q6_foreign
  | stopPort =>
    show Foreign "c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[stop]]"
    lft_q6_foreign
  | originalReset =>
    show Foreign "c43-r1-reset-start[e,Q6SER-complete]"
    lft_q6_foreign
  | directReturn =>
    show Foreign "c43-r1-Q6SER-direct-return-even[to-q0]"
    lft_q6_foreign
  | launch =>
    exact probe_label (.north (.lo true .head 3))

private theorem seal_away (t : PhysicalTile 3 String)
    (member : t ∈ R5Q6Lo3Q6EStructural.sealFamily.stock)
    (d : Direction 3) (l : String) (face : t d = some l) : Foreign l := by
  obtain ⟨role, rfl⟩ := Family.mem_stock.mp member
  change (R5Q6Lo3Q6EStructural.sealTypedFaces role d).map
    R5Q6Lo3Q6EStructural.sealSpell = some l at face
  obtain ⟨port, _, rfl⟩ := Option.map_eq_some_iff.mp face
  exact seal_port_away port

private theorem base_away (t : PhysicalTile 3 String)
    (member : t ∈ R5Q6Lo3Q6EStructural.sourceBase.stock)
    (d : Direction 3) (l : String) (face : t d = some l) : Foreign l := by
  rcases (Q6eTypedFamily.mem_base_stock t).mp member with
    station | hseal | probe | reset
  · exact station_away t station d l face
  · exact seal_away t hseal d l face
  · exact probe_station_away t probe d l face
  · exact reset_away t reset d l face

private theorem family_away (j : Fin 4)
    (i : (R5Q6Lo3Q6EStructural.sourceFamily j).Index)
    (d : Direction 3) (l : String)
    (face : (R5Q6Lo3Q6EStructural.sourceFamily j).gen i d = some l) :
    Foreign l := by
  obtain ⟨t, member, e, base, original, rfl⟩ :=
    Q6ESourceLabels.family_face j i d l face
  exact Foreign.append (base_away t member e base original) (FrozenFrames.suffix j)
    (by fin_cases j <;> decide)

/-- All original Q6E source faces, including reset and seal supplements,
either omit the required L field or have a disjoint original constructor tag. -/
theorem q6e_source (j : Fin 4) (t : PhysicalTile 3 String)
    (member : t ∈ (R5Q6Lo3Q6EStructural.sourceFamily j).stock)
    (d : Direction 3) (label : String) (face : t d = some label) :
    'L' ∉ label.toList ∨ ¬ SourceNamespace.Ns label := by
  obtain ⟨i,rfl⟩ := Family.mem_stock.mp member
  rcases family_away j i d label face with noL | away
  · exact Or.inl noL
  · exact Or.inr away.outside

private abbrev FaceForeign (F : Family String) : Prop :=
  F.FaceLabelsIn (fun _ label => Foreign label)
private theorem faceForeign_union {F G : Family String}
    (hf : FaceForeign F) (hg : FaceForeign G) : FaceForeign (F.union G) := by
  intro i e label face
  cases i with
  | inl i => exact hf i e label face
  | inr i => exact hg i e label face
private theorem faceForeign_of_stock {F : Family String}
    (h : ∀ t ∈ F.stock, ∀ e label, t e = some label → Foreign label) :
    FaceForeign F := by
  intro i e label face
  exact h _ (Family.gen_mem_stock F i) e label face

namespace Z10Source

private theorem leg_t (l : LegStructuralSource.Label) :
    Foreign (LegStructuralSource.spell l) := by
  cases l <;> (try (rename_i b; cases b)) <;>
    simp only [LegStructuralSource.spell] <;> lft_q6_foreign

private theorem root_t : Foreign Z10BStructuralSeed.privateRootGlue := by
  (dsimp only [Z10BStructuralSeed.privateRootGlue]; try simp only [])
  lft_q6_foreign

private theorem seed_t : FaceForeign Z10BStructuralSeed.family := by
  apply faceForeign_of_stock
  intro τ ht e l hl
  have hleg (r : LegStructuralSource.Role)
      (h : LegStructuralSource.tile r e = some l) : Foreign l := by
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

private theorem prefix_t (g : String) :
    Foreign (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs
  · lft_q6_foreign
  · lft_q6_foreign

private theorem bridge_t (g : String) (k : Nat) :
    Foreign (bridgeLabel g k) := by
  simp only [bridgeLabel]
  lft_q6_foreign

private theorem oldLaunch_t : Foreign (DRPString.oldLaunch false) := by
  simp only [DRPString.oldLaunch, Bool.false_eq_true, ↓reduceIte]
  lft_q6_foreign

/-- The actual Q6SER LO3 launch separates from both initial LFT1 LN0 heads. -/
private theorem portLabel_t : Foreign DRPString.portLabel := by
  simp only [DRPString.portLabel]
  lft_q6_foreign

private theorem private_prefix_t (g : String) :
    Foreign ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  lft_q6_foreign

private theorem old_t : FaceForeign Z10BStructuralDrop.oldFamily := by
  apply faceForeign_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Z10BStructuralDrop.oldFamily.fibre e (some l) :=
    Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Z10BStructuralReaderDrop.old_fibre_empty_of_disjoint l e
    (fun g hg => hn (hg ▸ prefix_t g))
    (fun g k hg => hn (hg ▸ bridge_t g k))
    (fun hg => hn (hg ▸ oldLaunch_t))] at hm
  exact Finset.notMem_empty _ hm

private theorem private_t : FaceForeign Z10BStructuralDrop.privateFamily := by
  apply faceForeign_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Z10BStructuralDrop.privateFamily.fibre e (some l) :=
    Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Z10BStructuralReaderDrop.private_fibre_empty_of_disjoint l e
    (fun hg => hn (hg ▸ portLabel_t))
    (fun g hg => hn (hg ▸ private_prefix_t g))] at hm
  exact Finset.notMem_empty _ hm

private theorem drop_t : FaceForeign Z10BStructuralDrop.family :=
  faceForeign_union old_t private_t

end Drop

private theorem reset_namespace_t (l : String) :
    Foreign (Q6StructuralWorkingReset.namespaceReset l) := by
  (dsimp only [Q6StructuralWorkingReset.namespaceReset]; try simp only [])
  lft_q6_foreign

private theorem reset_first_t (a : Q6StructuralStitch.ResetPhase) :
    Foreign (Q6StructuralWorkingReset.firstLabel a) := by
  cases a <;>
    (dsimp only [Q6StructuralWorkingReset.firstLabel,
      Q6StructuralWorkingReset.resetEntry,
      Q6StructuralWorkingReset.namespaceReset]; try simp only []) <;> lft_q6_foreign

private theorem reset_final_t (a : Q6StructuralStitch.ResetPhase) :
    Foreign (Q6StructuralWorkingReset.finalLabel a) := by
  cases a <;>
    (dsimp only [Q6StructuralWorkingReset.finalLabel,
      Q6StructuralWorkingReset.returnEntry,
      Q6StructuralWorkingReset.namespaceReset]; try simp only []) <;> lft_q6_foreign

private theorem reset_edge_t (a : Q6StructuralStitch.ResetPhase) (k : Nat) :
    Foreign (Q6StructuralWorkingReset.edge a k) := by
  (dsimp only [Q6StructuralWorkingReset.edge,
    Q6StructuralWorkingReset.namespaceReset]; try simp only [])
  lft_q6_foreign

private theorem reset_role_t (r : Q6StructuralWorkingReset.ResetRole)
    (e : Direction 3) (l : String)
    (h : Q6StructuralWorkingReset.faces r e = some l) : Foreign l := by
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

private theorem return_port_t (a : Q6StructuralReturn.Port) :
    Foreign (Q6StructuralReturn.spell a) := by
  cases a <;>
    (dsimp only [Q6StructuralReturn.spell,
      Q6StructuralReturn.lab]; try simp only []) <;> lft_q6_foreign

private theorem seal_port_t (a : Q6StructuralSealLN.Port) :
    Foreign (Q6StructuralSealLN.spell a) := by
  cases a with
  | launch => exact probe_label (.north (.lo false .head 3))
  | _ =>
    (dsimp only [Q6StructuralSealLN.spell,
      Q6StructuralSealLN.oddNamespace,
      Q6StructuralWorkingReset.resetEntry,
      Q6StructuralWorkingReset.returnExit]; try simp only [])
    lft_q6_foreign

private theorem core_t : FaceForeign Z10BStructuralCore.coreFamily := by
  intro i e l h
  rcases i with i | i | i | i | i | i
  · change (Q6StructuralOddFamily.stationTile i e).map
      Q6StructuralSpelling.labelSpell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact q6_label m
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
          Foreign m := by
      intro f m hm
      obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp hm
      exact probe_label a
    unfold Z10BStructuralProbe.repair at h
    split at h
    · simp only [Q6InventoryRepair.sideZeroFork] at h
      split_ifs at h
      · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
        exact Foreign.append (hbase _ m hm) "#side0" (by decide)
      · exact hbase e l h
    · exact hbase e l h
  · change (Q6StructuralProbeResetLN.typedFaces i.val e).map
      Q6StructuralProbeResetLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact probe_reset_port m

private theorem base_t : FaceForeign Z10BStructural.base :=
  faceForeign_union seed_t (faceForeign_union drop_t core_t)

end Z10Source

/-- Every actual installed Z10B source is separated on the queried physical
face. The source decomposition keeps all seed, DROP and six core summands. -/
theorem z10b_source (j : Fin 4) (t : PhysicalTile 3 String)
    (member : t ∈ (R5Inventory.r5Inventory.family (.z10b j)).stock)
    (d : Direction 3) (label : String) (face : t d = some label) :
    'L' ∉ label.toList ∨ ¬ SourceNamespace.Ns label := by
  obtain ⟨i,rfl⟩ := Family.mem_stock.mp member
  obtain ⟨base,actual,rfl⟩ := R5LabelOwnershipR1Z10B.installed_sound j i d label face
  have foreign : Foreign base := by
    rcases actual with ⟨i,face⟩ | ⟨i,face⟩ | ⟨i,face⟩
    · exact Z10Source.seed_t i _ base face
    · exact Z10Source.drop_t i _ base face
    · exact Z10Source.core_t i _ base face
  rcases Foreign.append foreign (FrozenFrames.suffix j)
      (by fin_cases j <;> decide) with noL | away
  · exact Or.inl noL
  · exact Or.inr away.outside

/-- The P5 replacement keeps its real terminal output; its other faces are
those of an actual old Z10B fork. The queried full source tile is not changed. -/
theorem seam_source (j : Fin 4) (b : Bool) (d : Direction 3)
    (label : String) (face : P5SeamRepair.seamFork j b d = some label) :
    'L' ∉ label.toList ∨ ¬ SourceNamespace.Ns label := by
  by_cases output : d = P5ForkReplacementDesign.outputDir j
  · subst d
    rw [P5SeamRepair.seamFork_output] at face
    have stem := OwnedFamHeads.seam_grammar (j + 2) b
    rw [Option.some.inj face] at stem
    exact Or.inr (not_headIn_of_stemIn (H := SourceNamespace.heads)
      (P := OwnedFamHeads.seamStems) (by decide) stem)
  · rw [P5SeamRepair.seamFork_off_output j b d output] at face
    exact z10b_source j _ (P5SeamRepair.oldFork_mem_framed_base j b) d label face

end StructuralForeign

namespace NativeFamily

attribute [local irreducible] Inventory.stock
open R5StarTrvStationOrient (rot)
open OwnedCore

private theorem SourceInput.source_ns (q : SourceInput) : SourceNamespace.Ns q.label := by
  cases q with
  | liftStation p s b en hen => exact SourceNamespace.lift_station_head p s b en hen
  | liftRoute p k en hen => exact SourceNamespace.lift_route_head p k en hen
  | copyStation p j mu b en hen => exact SourceNamespace.copy_station_head p j mu b en hen
  | copyRoute p j mu en hen => exact SourceNamespace.copy_route_head p j mu en hen

private theorem SourceInput.framed_ns (q : SourceInput) (f : Fin 4) :
    SourceNamespace.Ns (FrozenFrames.label f q.label) :=
  HeadIn.append q.source_ns _

private theorem SourceInput.framed_hasL (q : SourceInput) (f : Fin 4) :
    'L' ∈ (FrozenFrames.label f q.label).toList := by
  rw [FrozenFrames.label,String.toList_append]
  exact List.mem_append_left _ q.hasL

private theorem SourceInput.foreign_false (q : SourceInput) (f : Fin 4)
    (h : 'L' ∉ (FrozenFrames.label f q.label).toList ∨
      ¬ SourceNamespace.Ns (FrozenFrames.label f q.label)) : False := by
  rcases h with noL | outside
  · exact noL (q.framed_hasL f)
  · exact outside (q.framed_ns f)

private theorem SourceInput.q6e_ne (q : SourceInput) (j : Fin 4)
    (t : PhysicalTile 3 String)
    (ht : t ∈ (R5Inventory.r5Inventory.family (.q6e j)).stock) (f : Fin 4) :
    t (rot f q.dir) ≠ some (FrozenFrames.label f q.label) := by
  intro face
  exact q.foreign_false f (StructuralForeign.q6e_source j t ht _ _ face)

private theorem SourceInput.z10b_ne (q : SourceInput) (j : Fin 4)
    (t : PhysicalTile 3 String)
    (ht : t ∈ (R5Inventory.r5Inventory.family (.z10b j)).stock) (f : Fin 4) :
    t (rot f q.dir) ≠ some (FrozenFrames.label f q.label) := by
  intro face
  exact q.foreign_false f (StructuralForeign.z10b_source j t ht _ _ face)

private theorem SourceInput.seam_ne (q : SourceInput) (j : Fin 4) (b : Bool)
    (f : Fin 4) :
    P5SeamRepair.seamFork j b (rot f q.dir) ≠ some (FrozenFrames.label f q.label) := by
  intro face
  exact q.foreign_false f (StructuralForeign.seam_source j b _ _ face)

/-- Repair-stock transfer preserves the actual full candidate u. Fresh
replacement and P5 replacement forks cannot answer an original source query. -/
private theorem SourceInput.star_mem_U0 (q : SourceInput) (f : Fin 4)
    (u : PhysicalTile 3 String) (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (face : u (rot f q.dir) = some (FrozenFrames.label f q.label)) :
    u ∈ R5Inventory.r5Inventory.stock := by
  rcases (DelayDepositRepairStock.mem_star_iff u).mp hu with ⟨old,_⟩ | fresh
  · rcases (P5SeamRepair.mem_r5InventorySeam_stock_iff u).mp old with
      ⟨original,_⟩ | ⟨j,b,_,rfl⟩
    · exact original
    · exact (q.seam_ne j b f face).elim
  · obtain ⟨a,j,i,rfl⟩ := (DelayDepositRepairStock.mem_N_iff u).mp fresh
    exact (q.new_ne a j f i _ face).elim

/-- Reverse membership consumes the checked original source stock producer,
which already establishes P5 and deposit-deletion survival for the same tile. -/
private theorem SourceInput.framed_mem_star (q : SourceInput) (f : Fin 4) :
    FrozenFrames.tile f q.tile ∈ DelayDepositRepairStock.starInventory.stock := by
  rw [← R5StarOutgoingSource.plainTile_eq]
  exact R5StarDeliveryPrefixStock.lft_mem_star f q.tile q.member

#check @SourceInput.star_mem_U0
#print axioms SourceInput.star_mem_U0
#check @SourceInput.framed_mem_star
#print axioms SourceInput.framed_mem_star

end NativeFamily

namespace NativeFamily

open R5StarTrvStationOrient (rot)

attribute [local irreducible] Inventory.stock

/-- A genuine CBP station label is outside every literal source head, in any frame.
The original template/side spelling keeps its physical frame and candidate. -/
private theorem station_not_source_ns
    (side : Fin 4) (i : (CBPElbow.cbp side).Index)
    (e : Direction 3) (l : Bool × PassDriverSelect.Label)
    (h : (CBPElbow.cbp side).gen i e = some l)
    (frame : Fin 4) :
    ¬ SourceNamespace.Ns
      (FrozenFrames.label frame (FamilySelectSpelling.spell side l)) := by
  have hlt := R5StarCbpFupFace.station_class_lt side i e l h
  unfold FamilySelectSpelling.spell FrozenFrames.label
  cases hs : FamilySelectSpelling.nativeSpell? l.1 l.2 with
  | none =>
    obtain ⟨rest, hr⟩ := R5StarCbpFupFace.sideSpell_invalid side l.2.1
    simp only [Option.getD_none]
    rw [hr, String.append_assoc]
    exact OwnedCore.not_headIn_of_sep (by decide)
  | some x =>
    obtain ⟨tail, rfl⟩ := R5StarCbpFupFace.template_pre l.1 l.2 hlt x hs
    obtain ⟨rest, hr⟩ := R5StarCbpFupFace.sideSpell_bf side tail
    simp only [Option.getD_some]
    rw [hr, String.append_assoc]
    exact OwnedCore.not_headIn_of_sep (by decide)

/-- The `bterm` launch spelling already is a bare-north label. -/
private theorem bterm_launch_head (side : Fin 4) (parity : Bool) :
    OwnedCore.HeadIn R5StarBtermLiftCbp.HNorth
      (FamilySelectKeyedRouteStructural.launchSpell side parity .bterm) := by
  fin_cases side <;> cases parity <;> exact ⟨"c43-r1-north", by decide, by decide⟩

/-- A CBP keyed-route label in the source namespace is exactly the `bterm`
launch, which is bare north. All `BF`/`FUP` spellings are separated against the
literal source heads; no global claim about north labels is used. -/
private theorem route_source_ns_launch
    (side : Fin 4) (e : Direction 3) (s : String)
    (hroute : FamilySelectKeyedRouteStructural.baseAllows side e s)
    (frame : Fin 4)
    (hL : SourceNamespace.Ns (FrozenFrames.label frame s)) :
    (∃ parity, s = FamilySelectKeyedRouteStructural.launchSpell side parity .bterm) ∧
      OwnedCore.HeadIn R5StarBtermLiftCbp.HNorth (FrozenFrames.label frame s) := by
  have htoString : ∀ s : String, toString s = s := fun _ => rfl
  have hMergeBF : ("c43-r1-" : String) ++ "BF" = "c43-r1-BF" := by decide
  obtain ⟨parity, key, p, hpf, hl⟩ := hroute
  by_cases hp : p = FamilySelectKeyedRouteStructural.Port.launch
  · subst hp
    cases key with
    | bterm =>
      have hs : s = FamilySelectKeyedRouteStructural.launchSpell side parity .bterm :=
        hl.symm
      refine ⟨⟨parity, hs⟩, ?_⟩
      rw [hs, FrozenFrames.label]
      exact OwnedCore.HeadIn.append (bterm_launch_head side parity) _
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
      exact OwnedCore.not_headIn_of_sep (by decide) hL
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
      exact OwnedCore.not_headIn_of_sep (by decide) hL
    | fup =>
      exfalso
      have hl' : s = "c43-r1-FUP" ++
          (toString side.val ++ ":north[north17[base,lo[" ++
            FamilySelectKeyedRouteStructural.parityName (!parity) ++ "," ++
            FamilySelectKeyedRouteStructural.parityName (!parity) ++ ":kFUP.1,3]]]") := by
        rw [← hl]; unfold FamilySelectKeyedRouteStructural.spell
          FamilySelectKeyedRouteStructural.launchSpell
        simp only [htoString, ← String.append_assoc]
        rw [show ("c43-r1-" : String) ++ "FUP" = "c43-r1-FUP" by decide]
        simp [String.append_assoc]
      rw [hl', FrozenFrames.label, String.append_assoc] at hL
      exact OwnedCore.not_headIn_of_sep (by decide) hL
  · exfalso
    have hl' : s = "c43-r1-BF" ++
        (toString side.val ++ ":" ++ FamilySelectKeyedRouteStructural.stem parity p ++
          "#" ++ FamilySelectKeyedRouteStructural.keyName key) := by
      rw [← hl]
      cases p with
      | launch => exact absurd rfl hp
      | _ =>
        simp [FamilySelectKeyedRouteStructural.spell, String.append_assoc, htoString]
    rw [hl', FrozenFrames.label, String.append_assoc] at hL
    exact OwnedCore.not_headIn_of_sep (by decide) hL

/-- The genuine `bterm` launch alias of a LIFT station label has the original
initial-LU receiving direction `zm`; the alias label is compared, not assumed. -/
private theorem liftStation_alias_dir
    (p : Parity) (s : LiftLft1R5Control.State) (b : Bool)
    (en : Ent) (hen : en ∈ R5Lift1J.ents p b (LiftLft1R5Control.written s b))
    (p' : Parity)
    (h : R5Lift1J.spellG (R5Lift1J.tag p s b (R5Lift1J.inLab en)) =
      R5StarBtermLiftContact.initialLabel p') :
    en.ind = zm := by
  have hcanon :
      R5SpellFaithful2.CanonB (R5Lift1J.tag p s b (R5Lift1J.inLab en)) = true :=
    SourceSeparation.query_canonical p s b en hen
  have hcanon' : R5SpellFaithful2.CanonB
      (R5Lift1J.GLab.rdr p' LiftLft1R5Control.initial (.lo false 3)) = true := by
    cases p' <;> decide
  have hspell : R5Lift1J.spellG (R5Lift1J.tag p s b (R5Lift1J.inLab en)) =
      R5Lift1J.spellG (R5Lift1J.GLab.rdr p' LiftLft1R5Control.initial (.lo false 3)) := by
    simpa only [R5StarBtermLiftContact.initialLabel, R5Lift1J.spellG] using h
  have hgamma := R5SpellFaithful2.spellG_inj R5StarFStationCodebook.liftName
    R5StarFStationCodebook.liftFinal _ _ hcanon hcanon' hspell
  have hrecv := (R5Lift1J.recv_in p s b
    (R5Lift1J.allShapes p b (LiftLft1R5Control.written s b)) en hen).2
  calc en.ind = R5Lift1J.dirG (R5Lift1J.tag p s b (R5Lift1J.inLab en)) := hrecv.symm
    _ = R5Lift1J.dirG (R5Lift1J.GLab.rdr p' LiftLft1R5Control.initial (.lo false 3)) := by
      rw [hgamma]
    _ = zm := rfl

/-- No CBP tile of any side carries an actual LIFT1/COPY receiver label on the
source-framed receiving face. The stationary/route candidate is retained and
classified against the checked query heads; the genuine `bterm`-to-initial-LIFT
alias survives and is excluded by the physical producer `zp`/receiver `zm`
conflict. -/
private theorem SourceInput.cbp_ne (q : SourceInput) (side : Fin 4)
    (t : PhysicalTile 3 String)
    (ht : t ∈ (R5Inventory.r5Inventory.family (.cbp side)).stock)
    (f : Fin 4) :
    t (rot f q.dir) ≠ some (FrozenFrames.label f q.label) := by
  intro hface
  have hqsafe : R5StarTrvComponentOrient.FrameSafe q.label :=
    R5StarLftCopyGrammar.recvLft_safe q.label q.dir q.receiving
  have hLq : SourceNamespace.Ns (FrozenFrames.label f q.label) := q.framed_ns f
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  obtain ⟨s, hnat, hlab⟩ :=
    R5LabelOwnershipCBP.installed_sound side i (rot f q.dir)
      (FrozenFrames.label f q.label) hface
  have hL : SourceNamespace.Ns
      (FrozenFrames.label (CBPElbow.cbpFrameIndex side) s) := by
    rw [hlab]
    exact hLq
  rcases hnat with hstat | hroute
  · obtain ⟨i', l, hgen, hspell⟩ := hstat
    exact station_not_source_ns side i' _ l hgen _
      (by rwa [← hspell] at hL)
  · obtain ⟨hlaunch, hnorth⟩ :=
      route_source_ns_launch side _ s hroute (CBPElbow.cbpFrameIndex side) hL
    obtain ⟨parity, hs⟩ := hlaunch
    have hzp : (FrameAction.dirPerm
        (QT.rhoPow (CBPElbow.cbpFrameIndex side).val)).symm
          (rot f q.dir) = zp :=
      R5StarBtermLiftCbp.route_bare_north_face side _ s hroute
        (CBPElbow.cbpFrameIndex side) hnorth
    let p' : Parity := DelayStructuralControl.Parity.ofBool (!parity)
    have hsInit : s = R5StarBtermLiftContact.initialLabel p' := by
      rw [hs, ← R5StarBtermLiftContact.initialLabel_launch side parity]
    have hsf : R5StarTrvComponentOrient.FrameSafe s := by
      rw [hsInit]
      exact Or.inl
        (R5StarLft1StationOrient.northPort_endsBr
          (LiftLft1R5Spelling.NorthPort.lo p' LiftLft1R5Control.initial 3))
    obtain ⟨hframe, hbase⟩ :=
      R5StarTrvComponentOrient.frame_eq hsf hqsafe hlab
    have hqInit : q.label = R5StarBtermLiftContact.initialLabel p' :=
      hbase.symm.trans hsInit
    have hqzp : q.dir = zp := by
      have hdir : (FrameAction.dirPerm
          (QT.rhoPow (CBPElbow.cbpFrameIndex side).val)).symm
            (rot f q.dir) = q.dir := by
        rw [hframe]
        simpa only [R5StarTrvStationOrient.rot] using
          (Equiv.symm_apply_apply
            (FrameAction.dirPerm (QT.rhoPow f.val)) q.dir)
      exact hdir.symm.trans hzp
    cases q with
    | liftStation p st b en hen =>
      have hgammaInit :
          R5Lift1J.spellG (R5Lift1J.tag p st b (R5Lift1J.inLab en)) =
            R5StarBtermLiftContact.initialLabel p' := by
        calc R5Lift1J.spellG (R5Lift1J.tag p st b (R5Lift1J.inLab en))
            = SourceInput.label (.liftStation p st b en hen) := rfl
          _ = R5StarBtermLiftContact.initialLabel p' := hqInit
      have hdirzm := liftStation_alias_dir p st b en hen p' hgammaInit
      exact (by decide : (zm : Direction 3) ≠ zp) (hdirzm.symm.trans hqzp)
    | liftRoute p key en hen =>
      have hshallow : R5SpellFaithful.Shallow
          (R5Lift1RouteJ.inLabR en) := actual_shallow en hen
      have hne := R5StarBtermLiftContact.route_label_ne_initial p' p key
        (R5Lift1RouteJ.inLabR en) hshallow
      apply hne
      calc R5Lift1RouteJ.spellR p key (R5Lift1RouteJ.inLabR en)
          = SourceInput.label (.liftRoute p key en hen) := rfl
        _ = R5StarBtermLiftContact.initialLabel p' := hqInit
    | copyStation p j mu b en hen =>
      have hrecv : R5StarLftCopyGrammar.RecvCopy
          (SourceInput.label (.copyStation p j mu b en hen)) en.ind :=
        Or.inl ⟨p, j, mu, b, _, NativeReflection.station_face p b en hen, rfl,
          (NativeReflection.station_recv p b en hen).2⟩
      have hbad := R5StarBtermLiftContact.not_recvCopy_initial p' en.ind
      apply hbad
      rw [← hqInit]
      exact hrecv
    | copyRoute p j mu en hen =>
      have allE := NativeReflection.actual_sub_all en hen
      have hrecv : R5StarLftCopyGrammar.RecvCopy
          (SourceInput.label (.copyRoute p j mu en hen)) en.ind :=
        Or.inr ⟨p, j, mu, _, NativeReflection.route_face en allE, rfl,
          (R5Lift1RouteJ.recvR_in p .D en allE).2⟩
      have hbad := R5StarBtermLiftContact.not_recvCopy_initial p' en.ind
      apply hbad
      rw [← hqInit]
      exact hrecv

#check @SourceInput.cbp_ne
#print axioms SourceInput.cbp_ne


/-- Every original inventory family is consumed at the exact queried face.
The only retained family is the actual mixed LIFT1/COPY source component. -/
private theorem u0_input_fibre (q : SourceInput) (u : PhysicalTile 3 String)
    (member : u ∈ R5Inventory.r5Inventory.stock) (f : Fin 4)
    (face : u (rot f q.dir)=some (FrozenFrames.label f q.label)) :
    u=FrozenFrames.tile f q.tile := by
  obtain ⟨family,member⟩ := (Inventory.mem_stock (I := R5Inventory.r5Inventory)).mp member
  by_cases isF : ∃ j, family=R5Inventory.Fam.f j
  · obtain ⟨j,rfl⟩ := isF
    exact f_input_fibre q j u member f face
  by_cases isCbp : ∃ side, family=R5Inventory.Fam.cbp side
  · obtain ⟨side,rfl⟩ := isCbp
    exact (q.cbp_ne side u member f face).elim
  by_cases isEven : ∃ j, family=R5Inventory.Fam.q6e j
  · obtain ⟨j,rfl⟩ := isEven
    exact (q.q6e_ne j u member f face).elim
  by_cases isCore : ∃ j, family=R5Inventory.Fam.z10b j
  · obtain ⟨j,rfl⟩ := isCore
    exact (q.z10b_ne j u member f face).elim
  have free := SourceNamespace.regular_free family
    (fun j h => isF ⟨j,h⟩) (fun j h => isEven ⟨j,h⟩)
    (fun j h => isCore ⟨j,h⟩) (fun side h => isCbp ⟨side,h⟩)
  exact (free u member _ _ face (q.framed_ns f)).elim

/-- Exact whole-star fibre for the same original full source tile. Forward
ownership and reverse repair survival are both produced internally. -/
private theorem SourceInput.star_fibre (q : SourceInput) (f : Fin 4) :
    DelayDepositRepairStock.starInventory.fibre (rot f q.dir)
      (some (FrozenFrames.label f q.label))={FrozenFrames.tile f q.tile} := by
  ext u
  rw [Inventory.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨member,face⟩
    exact u0_input_fibre q u (q.star_mem_U0 f u member face) f face
  · rintro rfl
    exact ⟨q.framed_mem_star f,q.framed_input f⟩

/-- Complete original LIFT1 station receiving fibre, with every original
semantic state and full tile, in the installed star inventory. -/
theorem star_lift_station (p : Parity) (s : LiftLft1R5Control.State) (b : Bool)
    (en : Ent) (hen : en ∈ ents p b (LiftLft1R5Control.written s b)) (f : Fin 4) :
    DelayDepositRepairStock.starInventory.fibre (rot f en.ind)
      (some (FrozenFrames.label f (spellG (tag p s b (inLab en))))) =
      {FrozenFrames.tile f (R5StarLft1StationOrient.strTile p s b en)} :=
  SourceInput.star_fibre (.liftStation p s b en hen) f

/-- Complete receiving fibre of every actually emitted LIFT1 route entry.
The prospective terminal LU is treated by its literal handoff instead. -/
theorem star_lift_route (p : Parity) (key : LiftLft1R5Route.RouteKey)
    (en : R5Lift1RouteJ.EntR) (hen : en ∈ SourceMembership.actualE) (f : Fin 4) :
    DelayDepositRepairStock.starInventory.fibre (rot f en.ind)
      (some (FrozenFrames.label f (R5Lift1RouteJ.spellR p key (R5Lift1RouteJ.inLabR en)))) =
      {FrozenFrames.tile f (R5StarLft1RouteOrient.rTile p key en)} :=
  SourceInput.star_fibre (.liftRoute p key en hen) f

/-- Whole-star original COPY station fibre retains both pass and mode and
constructs membership in the original word-generated source stock. -/
theorem star_copy_station (p : Parity) (pass : Pass) (mu : Mode) (b : Bool)
    (en : Ent) (hen : en ∈ ents p b b) (f : Fin 4) :
    DelayDepositRepairStock.starInventory.fibre (rot f en.ind)
      (some (FrozenFrames.label f (spellG2 pass mu (tag p identityState b (inLab en))))) =
      {FrozenFrames.tile f (copyStationTile p pass mu b en)} :=
  SourceInput.star_fibre (.copyStation p pass mu b en hen) f

/-- Whole-star original COPY emitted-route fibre, with its complete
coloured tile and actual pass/mode source fields preserved. -/
theorem star_copy_route (p : Parity) (pass : Pass) (mu : Mode)
    (en : R5Lift1RouteJ.EntR) (hen : en ∈ SourceMembership.actualE) (f : Fin 4) :
    DelayDepositRepairStock.starInventory.fibre (rot f en.ind)
      (some (FrozenFrames.label f (R5Lift1RouteJ.spellWR
        (G10PaintLiftCopy.copyBase p pass mu) (R5Lift1RouteJ.inLabR en)))) =
      {FrozenFrames.tile f (copyRouteTile p pass mu en)} :=
  SourceInput.star_fibre (.copyRoute p pass mu en hen) f

end NativeFamily

namespace SourceGeometry

open R5Lift1RouteJ
open R5OutBtermLiftJ (Pt P blk GoodRoute nbr_P mv_add mem_dirs blk_sub)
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
    refine ⟨⟨en'.ind.opposite, ?_, hout en hen en' (actual_all en' hen') hne hlab, fun e he => ?_⟩, ?_⟩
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
      exact mem_BR (List.mem_append_left _ (List.mem_map.mpr ⟨m - 1, List.mem_range.mpr (by omega), rfl⟩)))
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
    exact mem_BR (List.mem_append_left _ (List.mem_map.mpr ⟨n - 1, List.mem_range.mpr (by omega), rfl⟩)))) _ _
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

open R5OutBtermLiftJ (routeOK_of_good P_injective)

/-- The original route geometry checks the source-only producer law; its
complete final LU still carries no outgoing-face obligation. -/
theorem routeOK_route (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
    (hout : ∀ en ∈ actualE, ∀ n ∈ allE, n.ind.opposite ≠ en.ind →
      en.t n.ind.opposite = some (inLabR n) →
      incomingTiles S (M en.t) n.ind.opposite = {M n.t})
    (hblank : ∀ en ∈ actualE, ∀ e, e ≠ en.ind → en.t e = none → incomingTiles S (M en.t) e = ∅)
    (n : ℕ) (hn : 1 ≤ n) :
    RouteOK S (canonicalIndex S.tileSet) (occR n) (routeM M n) := by
  refine routeOK_of_good _ _ _ (good_routeM S M hout hblank n hn)
    (Finset.mem_union_right _ (Finset.mem_singleton_self _)) Finset.subset_union_left ?_ ?_
  · rw [routeM_fst]; exact (cellsR_nodup n hn).map P_injective
  · intro m hm hocc
    have hm' : m.1 ∈ (routeM M n).map Prod.fst := List.mem_map_of_mem hm
    rw [routeM_fst] at hm'
    obtain ⟨c, hc, hce⟩ := List.mem_map.mp hm'
    rw [← hce] at hocc
    obtain ⟨h1, h2⟩ := cellsR_off n hn c hc
    rcases Finset.mem_union.mp hocc with h | h
    · obtain ⟨c', hc', he⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      exact h1 (P_injective he ▸ hc')
    · exact h2 (P_injective (Finset.mem_singleton.mp h))

end SourceGeometry

namespace Terminal

/-- The last original COPY pass answers its actual TRAVEL launch with the
complete first reader. The query carries the COPY source's outer frame;
there is no intrinsic DELAY gate rotation at this handoff. -/
theorem copy1_launch_fibre (f : Fin 4) (p : Parity) (mu : Mode) :
    DelayDepositRepairStock.starInventory.fibre zm
      (some (FrozenFrames.label f (LiftCopyR5Family.nextLaunch p 1 mu))) =
      {DelayDepositTravelBoundary.renderedLU f (if mu then .T else .D) p.flip} := by
  have launch : LiftCopyR5Family.nextLaunch p 1 mu =
      FamilyF0DelayTagged.gateBase (if mu then .T else .D) p.flip := by
    change TravelTrvR5Route.trvLaunch p.flip (if mu then .T else .D) = _
    cases mu
    · exact DelayDepositTravelBoundary.initial_lo3 .D p.flip
    · exact DelayDepositTravelBoundary.initial_lo3 .T p.flip
  rw [launch, DelayDepositP5Boundary.frozen_eq_frame,
    ← DelayDepositP5Boundary.render_eq_frame]
  exact DelayDepositRepairFibres.travel_gate_fibre f (if mu then .T else .D) p.flip

end Terminal

end Tile.Section4.Round3.R5StarLftCopyReceiver

#check @Tile.Section4.Round3.R5StarLftCopyReceiver.Colour.station_inj
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.Colour.station_inj
#check @Tile.Section4.Round3.R5StarLftCopyReceiver.SourceMembership.station_mem
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.SourceMembership.station_mem
#check @Tile.Section4.Round3.R5StarLftCopyReceiver.SourceMembership.pass_mem
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.SourceMembership.pass_mem

#check @Tile.Section4.Round3.R5StarLftCopyReceiver.Colour.route_inj
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.Colour.route_inj
#check @Tile.Section4.Round3.R5StarLftCopyReceiver.SourceMembership.route_mem
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.SourceMembership.route_mem

#check @Tile.Section4.Round3.R5StarLftCopyReceiver.NativeReflection.copy_station
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.NativeReflection.copy_station
#check @Tile.Section4.Round3.R5StarLftCopyReceiver.NativeReflection.copy_route
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.NativeReflection.copy_route

#check @Tile.Section4.Round3.R5StarLftCopyReceiver.NativeReflection.lift_station
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.NativeReflection.lift_station
#check @Tile.Section4.Round3.R5StarLftCopyReceiver.NativeReflection.lift_route
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.NativeReflection.lift_route

#check @Tile.Section4.Round3.R5StarLftCopyReceiver.SourceSeparation.old_copy_station_ne
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.SourceSeparation.old_copy_station_ne
#check @Tile.Section4.Round3.R5StarLftCopyReceiver.SourceSeparation.old_route_copy_station_ne
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.SourceSeparation.old_route_copy_station_ne
#check @Tile.Section4.Round3.R5StarLftCopyReceiver.SourceSeparation.old_station_copy_route_ne
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.SourceSeparation.old_station_copy_route_ne
#check @Tile.Section4.Round3.R5StarLftCopyReceiver.SourceSeparation.old_route_copy_route_ne
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.SourceSeparation.old_route_copy_route_ne

#check @Tile.Section4.Round3.R5StarLftCopyReceiver.SourceSeparation.station_route_ne
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.SourceSeparation.station_route_ne
#check @Tile.Section4.Round3.R5StarLftCopyReceiver.SourceSeparation.copy_station_route_ne
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.SourceSeparation.copy_station_route_ne

#check @Tile.Section4.Round3.R5StarLftCopyReceiver.SourceMembership.routeR_actual
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.SourceMembership.routeR_actual

#check @Tile.Section4.Round3.R5StarLftCopyReceiver.SourceMembership.lift_route_cases
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.SourceMembership.lift_route_cases

#check @Tile.Section4.Round3.R5StarLftCopyReceiver.SourceMembership.lift_route_mem
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.SourceMembership.lift_route_mem

#check @Tile.Section4.Round3.R5StarLftCopyReceiver.SourceMembership.copy_cases
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.SourceMembership.copy_cases

#check @Tile.Section4.Round3.R5StarLftCopyReceiver.NativeFamily.lift_station
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.NativeFamily.lift_station

#check @Tile.Section4.Round3.R5StarLftCopyReceiver.NativeFamily.lift_route
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.NativeFamily.lift_route

#check @Tile.Section4.Round3.R5StarLftCopyReceiver.NativeFamily.copy_station
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.NativeFamily.copy_station

#check @Tile.Section4.Round3.R5StarLftCopyReceiver.NativeFamily.copy_route
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.NativeFamily.copy_route

#check @Tile.Section4.Round3.R5StarLftCopyReceiver.NativeFamily.f_lift_station
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.NativeFamily.f_lift_station

#check @Tile.Section4.Round3.R5StarLftCopyReceiver.NativeFamily.f_lift_route
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.NativeFamily.f_lift_route

#check @Tile.Section4.Round3.R5StarLftCopyReceiver.NativeFamily.f_copy_station
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.NativeFamily.f_copy_station

#check @Tile.Section4.Round3.R5StarLftCopyReceiver.NativeFamily.f_copy_route
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.NativeFamily.f_copy_route

#check @Tile.Section4.Round3.R5StarLftCopyReceiver.SourceNamespace.lift_station_head
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.SourceNamespace.lift_station_head

#check @Tile.Section4.Round3.R5StarLftCopyReceiver.SourceNamespace.lift_route_head
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.SourceNamespace.lift_route_head

#check @Tile.Section4.Round3.R5StarLftCopyReceiver.SourceNamespace.copy_station_head
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.SourceNamespace.copy_station_head

#check @Tile.Section4.Round3.R5StarLftCopyReceiver.SourceNamespace.copy_route_head
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.SourceNamespace.copy_route_head

#check @Tile.Section4.Round3.R5StarLftCopyReceiver.SourceNamespace.regular_free
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.SourceNamespace.regular_free

#check @Tile.Section4.Round3.R5StarLftCopyReceiver.StructuralForeign.q6e_source
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.StructuralForeign.q6e_source

#check @Tile.Section4.Round3.R5StarLftCopyReceiver.StructuralForeign.z10b_source
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.StructuralForeign.z10b_source

#check @Tile.Section4.Round3.R5StarLftCopyReceiver.StructuralForeign.seam_source
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.StructuralForeign.seam_source

#check @Tile.Section4.Round3.R5StarLftCopyReceiver.Terminal.copy1_launch_fibre
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.Terminal.copy1_launch_fibre

#check @Tile.Section4.Round3.R5StarLftCopyReceiver.SourceGeometry.good_routeM
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.SourceGeometry.good_routeM

#check @Tile.Section4.Round3.R5StarLftCopyReceiver.SourceGeometry.routeOK_route
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.SourceGeometry.routeOK_route

#check @Tile.Section4.Round3.R5StarLftCopyReceiver.NativeFamily.star_lift_station
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.NativeFamily.star_lift_station

#check @Tile.Section4.Round3.R5StarLftCopyReceiver.NativeFamily.star_lift_route
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.NativeFamily.star_lift_route

#check @Tile.Section4.Round3.R5StarLftCopyReceiver.NativeFamily.star_copy_station
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.NativeFamily.star_copy_station

#check @Tile.Section4.Round3.R5StarLftCopyReceiver.NativeFamily.star_copy_route
#print axioms Tile.Section4.Round3.R5StarLftCopyReceiver.NativeFamily.star_copy_route
