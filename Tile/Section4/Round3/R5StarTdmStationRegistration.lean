/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarTdmDelaySeparation
import Tile.Section4.Round3.R5StarTdmCrossOrient
import Tile.Section4.Round3.R5StarTdmStationParents
import Tile.Section4.Round3.R5DelayFieldSeparation
import Tile.Section4.Round3.R5StarInteriorLift
import Tile.Section4.Round3.R5StarTowerOutputs
import Tile.Section4.Round3.R5StarDeliveryPrefixStock
import Tile.Section4.Round3.R5StarQ6EvenStationForeign
import Tile.Section4.Round3.R5StarMaterialStep
import Tile.Section4.Round3.R5StarSeamLifts
import Tile.Section4.Round3.R5StarArmParents
import Tile.Section4.Round3.R5StarKeyedReturnContact
import Tile.Section4.Round3.R5StarOrientationSelectInput

/-! Original TDM station registration.  The receiver fold retains the actual
station spelling and its whole physical receiver; component orientation alone
does not assert ownership in the installed stock. -/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarTdmStationRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4



namespace StationNamespace

open OwnedCore OwnedFamHeads OwnedFamGroupA OwnedFamGroupB
  OwnedFamRet OwnedFamCbp
open P5TOwnForeign (drpStems q6dStems drp_grammar q6d_grammar)

/-- The original station constructor heads, refined only through the
source TDM state/key field.  Indices, bits, modes and remaining fields
stay symbolic; this is a spelling grammar, not a stock enumeration. -/
def heads : List String :=
  ["c43-r1-north[north17[base,lo[e,e:kTDM.",
   "c43-r1-north[north17[base,lo[o,o:kTDM.",
   "c43-r1-north[north17[base,ln[e,e:kTDM.",
   "c43-r1-north[north17[base,ln[o,o:kTDM.",
   "c43-r1-north[north17[base,bi[e,e:kTDM.",
   "c43-r1-north[north17[base,bi[o,o:kTDM.",
   "c43-r1-north[north17[base,cp[e,e:kTDM.",
   "c43-r1-north[north17[base,cp[o,o:kTDM.",
   "c43-r1-north[north17[base,branch[e,e:kTDM.",
   "c43-r1-north[north17[base,branch[o,o:kTDM.",
   "c43-r1-north[north17[base,q[e,e:kTDM.",
   "c43-r1-north[north17[base,q[o,o:kTDM.",
   "c43-r1-north[north17[base,d[e,e:kTDM.",
   "c43-r1-north[north17[base,d[o,o:kTDM.",
   "c43-r1-north[north17[base,sa[e,e:kTDM.",
   "c43-r1-north[north17[base,sa[o,o:kTDM.",
   "c43-r1-north[north17[base,store[e,e:kTDM.",
   "c43-r1-north[north17[base,store[o,o:kTDM.",
   "c43-r1-north[north17[base,np[e,e:kTDM.",
   "c43-r1-north[north17[base,np[o,o:kTDM.",
   "c43-r1-north[north17[base,even-jog[e,e:kTDM.",
   "c43-r1-north[north17[base,even-jog[o,o:kTDM.",
   "c43-r1-north[north17[base,even-drop[e,e:kTDM.",
   "c43-r1-north[north17[base,even-drop[o,o:kTDM.",
   "c43-r1-north[north17[base,odd-repair[e,e:kTDM.",
   "c43-r1-north[north17[base,odd-repair[o,o:kTDM.",
   "c43-r1-north[north17[base,return[e,e:kTDM.",
   "c43-r1-north[north17[base,return[o,o:kTDM.",
   "c43-r1-north[north17[bridge,e,e:kTDM.",
   "c43-r1-north[north17[bridge,o,o:kTDM.",
   "c43-r1-guide-in[e,TDM.",
   "c43-r1-guide-in[o,TDM.",
   "c43-r1-edge[guide,e,TDM.",
   "c43-r1-edge[guide,o,TDM.",
   "c43-r1-guide-fork[e,TDM.",
   "c43-r1-guide-fork[o,TDM.",
   "c43-r1-reset-start[e,TDM",
   "c43-r1-reset-start[o,TDM",
   "c43-r1-shear[tdm,"]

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
elab "tdm_sep_chars " p:term : tactic => do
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

private theorem probe_sep : ∀ p ∈ P5TOwnClass.HP5, Sep p heads := by
  tdm_sep_chars P5TOwnClass.HP5

private abbrev Ns (s : String) : Prop := HeadIn heads s

macro "tdm_station_stem" : tactic =>
  `(tactic| repeat (first
    | exact StemIn.lit (by decide)
    | apply StemIn.append))

private theorem station_head (jm : TdmStructuralCore.Pass) (mu : Bool)
    (gamma : R5TdnStructJ.GLab) (canonical : R5SpellFaithful3.CanonN gamma = true) :
    StemIn heads (R5StarTdmLabelDir.spellGM jm mu gamma) := by
  cases gamma with
  | rdr j p l | prv j p b l =>
    cases l <;> (try cases ‹LiftLft1R5Spelling.GuidePort›)
    all_goals try contradiction
    all_goals try (simp only [R5SpellFaithful3.CanonN, R5SpellFaithful2.privBase,
      R5Lift1J.isCur] at canonical; contradiction)
    all_goals
      cases p <;>
        dsimp only [R5StarTdmLabelDir.spellGM,R5StarTdmStationRef.spellM,
          R5StarTdmStationRef.spellBaseM,TdmStructuralNorth.lo,TdmStructuralNorth.localLab,
          TdmStructuralNorth.transitionLab,TdmStructuralNorth.transitionFields,
          TdmStructuralNorth.baseLab,TdmStructuralNorth.rawLab,TdmStructuralNorth.stateName,
          TdmStructuralNorth.bridgeLab,TdmStructuralNorth.sa,TdmStructuralCore.modeSpell,
          TdmStructuralCore.parityName,TdmStructuralCore.passName,TdmStructuralCore.guidePortSpell,
          TdmStructuralForkFamily.resetStartForkSpelling,FamilyF0TdmStructural.shearSpelling]
      all_goals
        try simp only [List.cons_append,List.nil_append,R5SpellFaithful.intercalate1,
          R5SpellFaithful.intercalate2,R5SpellFaithful.intercalate3,R5SpellFaithful.intercalate4,
          R5SpellFaithful3.intercalate5,R5SpellFaithful3.intercalate6,R5SpellFaithful3.intercalate7]
        try simp only [← String.append_assoc,String.reduceAppend]
        tdm_station_stem

/-- Installed frame suffixes preserve the exact native source field. -/
private theorem framed_head (jm : TdmStructuralCore.Pass) (mu : Bool)
    (gamma : R5TdnStructJ.GLab) (canonical : R5SpellFaithful3.CanonN gamma = true)
    (j : Fin 4) : Ns (FrozenFrames.label j (R5StarTdmLabelDir.spellGM jm mu gamma)) :=
  HeadIn.append (HeadIn.of_stemIn (station_head jm mu gamma canonical)) _

/-- All catalogue schemas with an already checked separating grammar.
The two structural Q6 stock folds are handled from their actual sources. -/
theorem regular_free (fam : R5Inventory.Fam)
    (nonF : ∀ j, fam ≠ .f j)
    (notEven : ∀ j, fam ≠ .q6e j)
    (notZ : ∀ j, fam ≠ .z10b j) :
    Free Ns (R5Inventory.r5Inventory.family fam) := by
  cases fam with
  | f j => exact (nonF j rfl).elim
  | q6e j => exact (notEven j rfl).elim
  | z10b j => exact (notZ j rfl).elim
  | bgate j => exact free_of_stemGrammar (bgate_grammar j) (by decide)
  | bgateSide side j => exact free_of_stemGrammar (bgateSide_grammar side j) (by decide)
  | cbp side => exact free_of_stemGrammar (cbp_grammar side) (by decide)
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
  | ret j => exact free_of_stemGrammar (ret_grammar j) (by decide)
  | retSide side j => exact free_of_stemGrammar (retSide_grammar side j) (by decide)
  | seed => exact free_of_stemGrammar seed_grammar (by tdm_sep_chars seedStems)

/-- A checked separating literal stem, stable under the original renderer. -/
private def Away (l : String) : Prop := ∃ p rest, Sep p heads ∧ l = p ++ rest

private theorem Away.literal {l : String} (h : Sep l heads) : Away l :=
  ⟨l,"",h,(String.append_empty).symm⟩
private theorem Away.append {l : String} (h : Away l) (x : String) : Away (l ++ x) := by
  obtain ⟨p,rest,hp,rfl⟩ := h
  exact ⟨p,rest ++ x,hp,String.append_assoc⟩
private theorem Away.outside {l : String} (h : Away l) : ¬ Ns l := by
  obtain ⟨p,rest,hp,rfl⟩ := h
  exact not_headIn_of_sep hp
private theorem Away.of_head {H : List String} {l : String}
    (sep : ∀ p ∈ H, Sep p heads) (h : HeadIn H l) : Away l := by
  obtain ⟨p,hp,hpre⟩ := h
  obtain ⟨tail,htail⟩ := hpre
  exact ⟨p,String.ofList tail,sep p hp,
    by apply String.toList_injective; simpa using htail.symm⟩

macro "tdm_foreign_stem" : tactic =>
  `(tactic| repeat (first | exact Away.literal (by decide) | apply Away.append))
private abbrev FaceAway (F : Family String) : Prop := F.FaceLabelsIn (fun _ l => Away l)
private theorem faceAway_union {F G : Family String} (hF : FaceAway F) (hG : FaceAway G) :
    FaceAway (F.union G) := by
  intro i e l h
  cases i with
  | inl i => exact hF i e l h
  | inr i => exact hG i e l h
private theorem faceAway_of_stock {F : Family String}
    (h : ∀ t ∈ F.stock, ∀ e l, t e = some l → Away l) : FaceAway F := by
  intro i e l hl
  exact h _ (Family.gen_mem_stock F i) e l hl

namespace Z10B

private theorem leg (l : LegStructuralSource.Label) : Away (LegStructuralSource.spell l) := by
  cases l <;> (try (rename_i b; cases b)) <;>
    dsimp only [LegStructuralSource.spell] <;> tdm_foreign_stem
private theorem root : Away Z10BStructuralSeed.privateRootGlue := by
  dsimp only [Z10BStructuralSeed.privateRootGlue]
  tdm_foreign_stem
private theorem seed : FaceAway Z10BStructuralSeed.family := by
  apply faceAway_of_stock
  intro t ht e l hl
  have fromLeg (r : LegStructuralSource.Role) (h : LegStructuralSource.tile r e = some l) : Away l := by
    obtain ⟨m,rfl⟩ := LegStructuralSource.tile_face r e _ h
    exact leg m
  rw [Z10BStructuralSeed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r,_,_,rfl⟩ := (Z10BStructuralSeed.mem_support_stock t).mp hs
    exact fromLeg r hl
  · rw [Z10BStructuralSeed.controllerFamily,Family.stock_ofList] at hc
    simp only [List.mem_toFinset,List.mem_map] at hc
    obtain ⟨r,_,rfl⟩ := hc
    exact fromLeg r hl
  · rw [Z10BStructuralSeed.mem_predecessor_stock] at hp
    subst t
    rcases e with ⟨axis,sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Z10BStructuralSeed.predecessorTile,FamiliesSmall.mk,xm,xp,ym,yp,zm] at hl
    all_goals (subst hl; exact leg .predecessor)
  · rw [Z10BStructuralSeed.mem_root_stock] at hr
    subst t
    rcases e with ⟨axis,sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Z10BStructuralSeed.rootTile,FamiliesSmall.mk,xm,xp,ym,yp,zm] at hl
    all_goals (subst hl; exact root)

private theorem dropPrefix (g : String) : Away (Q6StructuralDropSource.prefixLabel "DRP7" g) := by
  unfold Q6StructuralDropSource.prefixLabel
  split_ifs <;> tdm_foreign_stem
private theorem dropBridge (g : String) (k : Nat) :
    Away (Q6StructuralDropSource.bridgeLabel g k) := by
  dsimp only [Q6StructuralDropSource.bridgeLabel]
  tdm_foreign_stem
private theorem oldLaunch : Away (DRPString.oldLaunch false) := by
  dsimp only [DRPString.oldLaunch]
  simp only [Bool.false_eq_true,↓reduceIte]
  exact Away.literal (by decide)
private theorem portLabel : Away DRPString.portLabel := by
  dsimp only [DRPString.portLabel]
  exact Away.literal (by decide)
private theorem dropPrivate (g : String) : Away ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  tdm_foreign_stem
private theorem dropOld : FaceAway Z10BStructuralDrop.oldFamily := by
  apply faceAway_of_stock
  intro t ht e l hl
  by_contra hn
  have hm := Family.mem_fibre.mpr ⟨ht,hl⟩
  rw [Z10BStructuralReaderDrop.old_fibre_empty_of_disjoint l e
    (fun g hg => hn (hg ▸ dropPrefix g))
    (fun g k hg => hn (hg ▸ dropBridge g k))
    (fun hg => hn (hg ▸ oldLaunch))] at hm
  exact Finset.notMem_empty _ hm
private theorem dropNew : FaceAway Z10BStructuralDrop.privateFamily := by
  apply faceAway_of_stock
  intro t ht e l hl
  by_contra hn
  have hm := Family.mem_fibre.mpr ⟨ht,hl⟩
  rw [Z10BStructuralReaderDrop.private_fibre_empty_of_disjoint l e
    (fun hg => hn (hg ▸ portLabel))
    (fun g hg => hn (hg ▸ dropPrivate g))] at hm
  exact Finset.notMem_empty _ hm
private theorem drop : FaceAway Z10BStructuralDrop.family := faceAway_union dropOld dropNew

private theorem working (r : Q6StructuralWorkingReset.ResetRole) (e : Direction 3)
    (l : String) (hl : Q6StructuralWorkingReset.faces r e = some l) : Away l := by
  rcases R5StarQ6PeriodicReturnContact.wr_label_cases r e l hl with ⟨m,rfl⟩ | rfl | rfl
  · dsimp only [Q6StructuralWorkingReset.namespaceReset]; tdm_foreign_stem
  · dsimp only [Q6StructuralWorkingReset.resetEntry]; tdm_foreign_stem
  · dsimp only [Q6StructuralWorkingReset.returnEntry]; tdm_foreign_stem
private theorem returning (p : Q6StructuralReturn.Port) : Away (Q6StructuralReturn.spell p) := by
  cases p <;> dsimp only [Q6StructuralReturn.spell,Q6StructuralReturn.lab] <;> tdm_foreign_stem
private theorem probe (l : Q6StructuralProbeReader.Label) :
    Away (Q6StructuralProbeReader.labelSpell l) :=
  Away.of_head probe_sep
    (P5TOwnClass.probe_headIn l)
private theorem seal_port (p : Q6StructuralSealLN.Port) : Away (Q6StructuralSealLN.spell p) := by
  cases p with
  | launch => exact probe (.north (.lo false .head 3))
  | _ =>
    dsimp only [Q6StructuralSealLN.spell,Q6StructuralSealLN.oddNamespace,
      Q6StructuralWorkingReset.resetEntry,Q6StructuralWorkingReset.returnExit]
    tdm_foreign_stem

private theorem core (t : PhysicalTile 3 String) (ht : t ∈ Z10BStructuralCore.coreFamily.stock)
    (e : Direction 3) (l : String) (hl : t e = some l) : Away l := by
  rw [Z10BStructuralCore.coreFamily] at ht
  simp only [Family.stock_union,Finset.mem_union] at ht
  rcases ht with ht | ht | ht | ht | ht | ht
  · obtain ⟨s,b,q,a,ha,rfl⟩ := (Q6StructuralOddFamily.mem_stringFamily_stock_iff t).mp ht
    obtain ⟨g,hg,rfl⟩ := Option.map_eq_some_iff.mp hl
    exact Away.of_head (by tdm_sep_chars OwnedZ10B.oddHeads : ∀ p ∈ OwnedZ10B.oddHeads, Sep p heads)
      (OwnedG2Present.oddPresents s b q a ha e g hg)
  · obtain ⟨r,rfl,_⟩ := (Q6StructuralWorkingReset.mem_fibre_iff e l t).mp
      (Family.mem_fibre.mpr ⟨ht,hl⟩)
    exact working r e l hl
  · change t ∈ Q6StructuralReturn.recipe.family.stock at ht
    rw [Q6StructuralIndex.Recipe.family_stock] at ht
    obtain ⟨r,rfl⟩ := (Q6StructuralReturn.mem_stock_iff t).mp ht
    change (Q6StructuralReturn.typedFaces r e).map Q6StructuralReturn.spell = some l at hl
    obtain ⟨p,_,rfl⟩ := Option.map_eq_some_iff.mp hl
    exact returning p
  · obtain ⟨r,rfl⟩ := (Q6StructuralSealLN.mem_stock_iff t).mp ht
    change (Q6StructuralSealLN.typedFaces r e).map Q6StructuralSealLN.spell = some l at hl
    obtain ⟨p,_,rfl⟩ := Option.map_eq_some_iff.mp hl
    exact seal_port p
  · exact Away.of_head probe_sep
      (P5TOwnClass.station_headIn t ht e l hl)
  · exact Away.of_head probe_sep
      (P5TOwnClass.reset_headIn t ht e l hl)

theorem installed (j : Fin 4) : Free Ns (R5Inventory.r5Inventory.family (R5Inventory.Fam.z10b j)) := by
  intro t ht e l hl hns
  obtain ⟨i,rfl⟩ := Family.mem_stock.mp ht
  obtain ⟨a,ha,rfl⟩ := R5LabelOwnershipR1Z10B.installed_sound j i e l hl
  have away : Away a := by
    rcases ha with ⟨i,hi⟩ | ⟨i,hi⟩ | ⟨i,hi⟩
    · exact seed i _ a hi
    · exact drop i _ a hi
    · exact core _ (Family.gen_mem_stock _ i) _ a hi
  exact (away.append (FrozenFrames.suffix j)).outside hns

end Z10B

/-- A non-shear station label retains its two-character original mode suffix. -/
private theorem base_mode (jm : TdmStructuralCore.Pass) (mu p b : Bool)
    (l : R5Lift1J.LL) (ordinary : R5StarTdmSpellInj.NS l) :
    ∃ base, R5StarTdmStationRef.spellM jm mu p b l = base ++ R5StarTdmSpellInj.modeStr mu := by
  cases l <;> (try cases ‹LiftLft1R5Spelling.GuidePort›)
  all_goals try exact ordinary.elim
  all_goals
    dsimp only [R5StarTdmStationRef.spellM,R5StarTdmStationRef.spellBaseM,
      TdmStructuralNorth.lo,TdmStructuralNorth.localLab,TdmStructuralNorth.transitionLab,
      TdmStructuralNorth.baseLab,TdmStructuralNorth.bridgeLab,TdmStructuralNorth.sa,
      TdmStructuralCore.modeSpell,TdmStructuralForkFamily.resetStartForkSpelling,
      R5StarTdmSpellInj.modeStr]
    exact ⟨_,rfl⟩

private theorem ordinary_mode (jm : TdmStructuralCore.Pass) (mu : Bool)
    (gamma : R5TdnStructJ.GLab) (canonical : R5SpellFaithful3.CanonN gamma = true)
    (ordinary : R5SpellFaithful3.NSN gamma = true) :
    ∃ base, R5StarTdmLabelDir.spellGM jm mu gamma = base ++ R5StarTdmSpellInj.modeStr mu := by
  obtain ⟨j,p,b,l,hl,rfl | rfl⟩ := R5StarTdmLabelDir.ns_of_canon gamma canonical ordinary
  · exact base_mode jm mu p false l hl
  · exact base_mode jm mu p b l hl

private theorem q6e_face_ne (j : Fin 4) (i : (R5Q6Lo3Q6EStructural.sourceFamily j).Index)
    (e : Direction 3) (jm : TdmStructuralCore.Pass) (mu : Bool)
    (gamma : R5TdnStructJ.GLab) (canonical : R5SpellFaithful3.CanonN gamma = true)
    (k : Fin 4) :
    (R5Q6Lo3Q6EStructural.sourceFamily j).gen i e ≠
      some (FrozenFrames.label k (R5StarTdmLabelDir.spellGM jm mu gamma)) := by
  intro equal
  cases normal : R5SpellFaithful3.NSN gamma with
  | false =>
    obtain ⟨jN,p,b,l,n,rfl⟩ := R5SpellFaithful3.shearN_form normal
    have incoming : HeadIn ["c43-r1-shear[tdm,"]
        (FrozenFrames.label k (R5StarTdmLabelDir.spellGM jm mu (.prv jN p b (.shear l n)))) := by
      apply HeadIn.append
      apply HeadIn.of_stemIn
      change StemIn ["c43-r1-shear[tdm,"]
        (FamilyF0TdmStructural.shearSpelling (R5StarTdmStationRef.spellM jm mu p b l) n)
      dsimp only [FamilyF0TdmStructural.shearSpelling]
      repeat (first | apply StemIn.append | exact StemIn.lit (by simp))
    obtain ⟨head,member,tail,shape⟩ := Q6ESourceLabels.family_stem j i e _ equal
    have sep : OwnedCore.Sep (String.ofList head) ["c43-r1-shear[tdm,"] := by
      have all : ∀ h ∈ Q6ESourceLabels.stemsC,
          OwnedCore.Sep (String.ofList h) ["c43-r1-shear[tdm,"] := by decide
      exact all head member
    exact not_headIn_of_sep sep (by rw [← shape]; exact incoming)
  | true =>
    obtain ⟨t,owned,d,l,face,render⟩ := Q6ESourceLabels.family_face j i e _ equal
    have closed := Q6ESourceLabels.base_closed t owned d l face
    have safe : R5StarTrvComponentOrient.FrameSafe l := by
      rcases closed with h | ⟨a,rfl⟩
      · exact Or.inl h
      · exact R5StarTrvComponentOrient.fs_append a "#side0" (by decide) (by decide)
    have frames := R5StarTrvComponentOrient.frame_eq safe
      (R5StarTdmComponentOrient.spellGM_fs jm mu gamma canonical) render.symm
    obtain ⟨base,modeEq⟩ := ordinary_mode jm mu gamma canonical normal
    have last := congrArg (fun x : String => x.toList.getLast?) (frames.2.trans modeEq)
    rcases closed with hc | ⟨a,rfl⟩
    · rw [hc,String.toList_append,List.getLast?_append] at last
      cases mu <;> simp [R5StarTdmSpellInj.modeStr] at last
    · cases mu <;> simp [String.toList_append,List.getLast?_append,
        R5StarTdmSpellInj.modeStr] at last

/-- The full non-F catalogue branch is excluded by its installed source
grammars; the Q6E branch uses its proved closing character, not an opaque
codebook or a coarse shared north-role head. -/
private theorem nonF_face_ne (fam : R5Inventory.Fam) (nonF : ∀ j, fam ≠ .f j)
    (t : PhysicalTile 3 String) (owned : t ∈ (R5Inventory.r5Inventory.family fam).stock)
    (e : Direction 3) (jm : TdmStructuralCore.Pass) (mu : Bool)
    (gamma : R5TdnStructJ.GLab) (canonical : R5SpellFaithful3.CanonN gamma = true)
    (k : Fin 4) :
    t e ≠ some (FrozenFrames.label k (R5StarTdmLabelDir.spellGM jm mu gamma)) := by
  intro equal
  by_cases even : ∃ j, fam = .q6e j
  · obtain ⟨j,rfl⟩ := even
    obtain ⟨i,rfl⟩ := Family.mem_stock.mp owned
    exact q6e_face_ne j i e jm mu gamma canonical k equal
  by_cases z : ∃ j, fam = .z10b j
  · obtain ⟨j,rfl⟩ := z
    exact Z10B.installed j t owned e _ equal (framed_head jm mu gamma canonical k)
  exact regular_free fam nonF
    (by intro j same; exact even ⟨j,same⟩)
    (by intro j same; exact z ⟨j,same⟩) t owned e _ equal (framed_head jm mu gamma canonical k)

end StationNamespace

namespace NativeReceiver

attribute [local irreducible] Inventory.stock
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairLabels.oldStock

open R5Lift1J (LL Ent relabel inLab inFace_some)
open R5TdnStructJ (GLab tag entsN allShapesN recv_in)
open R5StarTdmLabelDir (spellGM setP)
open R5StarTdmStationRef (strTileM)
open R5SpellFaithful3 (CanonN NSN shearN_form)
open R5StarTdmSpellInj (castP)

/-- Equal original station labels retain the full normalized source context,
not only its receiving direction. -/
private theorem normalized_eq {jm jm' : TdmStructuralCore.Pass} {mu mu' : Bool}
    {g g' : GLab} (hg : CanonN g = true) (hg' : CanonN g' = true)
    (equal : spellGM jm mu g = spellGM jm' mu' g') :
    setP (castP jm) g = setP (castP jm') g' ∧ mu = mu' := by
  have lists := congrArg String.toList equal
  cases normal : NSN g <;> cases normal' : NSN g'
  · obtain ⟨j,p,b,l,k,rfl⟩ := shearN_form normal
    obtain ⟨j',p',b',l',k',rfl⟩ := shearN_form normal'
    rw [R5StarTdmLabelDir.shearM_toList,R5StarTdmLabelDir.shearM_toList] at lists
    have inner := (List.append_cancel_left_eq _ _ _).mp lists
    obtain ⟨labels,rfl⟩ := R5SpellFaithful.rsplit_comma k k' inner
    have base (j : TdnStructuralCore.Pass) (p b : Bool) (l : LL) (k : Nat)
        (h : CanonN (.prv j p b (.shear l k)) = true) :
        CanonN (.prv j p b l) = true ∧ NSN (.prv j p b l) = true := by
      cases l <;> simp_all [CanonN,NSN,R5SpellFaithful2.privBase]
    obtain ⟨same,mode⟩ := R5StarTdmLabelDir.base_dir
      (base j p b l k hg).1 (base j' p' b' l' k hg').1
      (base j p b l k hg).2 (base j' p' b' l' k hg').2 labels
    simp only [setP,GLab.prv.injEq] at same
    obtain ⟨pass,parity,bit,label⟩ := same
    refine ⟨?_,mode⟩
    simp only [setP,GLab.prv.injEq,LL.shear.injEq]
    exact ⟨pass,parity,bit,label,trivial⟩
  · obtain ⟨j,p,b,l,k,rfl⟩ := shearN_form normal
    exact (R5StarTdmLabelDir.base_ne_shear hg' normal' j p b l k lists.symm).elim
  · obtain ⟨j,p,b,l,k,rfl⟩ := shearN_form normal'
    exact (R5StarTdmLabelDir.base_ne_shear hg normal j p b l k lists).elim
  · exact R5StarTdmLabelDir.base_dir hg hg' normal normal' lists

private def sourcePass : GLab → TdnStructuralCore.Pass
  | .rdr j _ _ | .prv j _ _ _ => j
private theorem sourcePass_set (j : TdnStructuralCore.Pass) (g : GLab) :
    sourcePass (setP j g) = j := by cases g <;> rfl
private theorem setP_tag (j j' : TdnStructuralCore.Pass) (p b : Bool) (l : LL) :
    setP j (tag j' p b l) = tag j p b l := by cases l <;> rfl

private theorem input_canon (p b : Bool) (en : Ent) (hen : en ∈ entsN p b) :
    CanonN (tag 0 p b (inLab en)) = true := by
  apply R5StarTdnStationOrient.face_canon 0 p b en hen en.ind
  simp only [relabel,inFace_some ((allShapesN p b).ent en hen).1,Option.map_some]

/-- Internal station inputs do not include the external reset stand-in.
This is a consequence of the original shape's inOK clause. -/
private theorem input_not_reset (p b : Bool) (en : Ent) (hen : en ∈ entsN p b) :
    inLab en ≠ .reset := by
  intro reset
  have admissible := ((allShapesN p b).ent en hen).1
  simp only [R5Lift1J.inOK,reset,R5Lift1J.isPriv,Bool.false_or,
    Bool.false_and,Bool.and_false] at admissible
  cases admissible

/-- The original scoped receiver theorem determines the entire String tile,
even when the two station contexts were initially independent. -/
private theorem station_same (jm jm' : TdmStructuralCore.Pass) (mu mu' p b p' b' : Bool)
    (en en' : Ent) (hen : en ∈ entsN p b) (hen' : en' ∈ entsN p' b')
    (labels : spellGM jm mu (tag 0 p b (inLab en)) =
      spellGM jm' mu' (tag 0 p' b' (inLab en'))) :
    strTileM jm mu p b en = strTileM jm' mu' p' b' en' := by
  obtain ⟨key,mode⟩ := normalized_eq (input_canon p b en hen)
    (input_canon p' b' en' hen') labels
  have pass : jm = jm' := by
    apply Fin.ext
    have same := congrArg sourcePass key
    simp only [sourcePass_set] at same
    exact congrArg (fun j : TdnStructuralCore.Pass => j.val) same
  subst jm'
  subst mu'
  have zero := congrArg (setP 0) key
  have input : tag 0 p b (inLab en) = tag 0 p' b' (inLab en') := by
    simpa only [setP_tag] using zero
  have full := (recv_in 0 p b (allShapesN p b) en hen).1.symm.trans
    ((congrArg R5TdnStructJ.recvTile input).trans
      (recv_in 0 p' b' (allShapesN p' b') en' hen').1)
  have spelled := congrArg (relabel (spellGM jm mu)) (Option.some.inj full)
  simpa only [← R5StarTdmLabelDir.strTileM_eq] using spelled

open R5TdnRouteJ (EntR eT eLo eW eH allE inLabR roleTileL luE)

/-- These are the original scheduled route blocks. The reference stock's
additional one-face LU witness is not a source role. -/
private def actualE : List EntR := eT ++ eLo true ++ eLo false ++ eW ++ eH

private theorem actual_all (en : EntR) (hen : en ∈ actualE) : en ∈ allE := by
  change en ∈ actualE ++ [luE]
  exact List.mem_append_left _ hen

private theorem actual_not_launch (en : EntR) (hen : en ∈ actualE) :
    inLabR en ≠ .launch := by
  have decomposition : allE = actualE ++ [luE] := rfl
  have lu_label : inLabR luE = R5Lift1RouteJ.LR.launch := rfl
  have labels : (actualE.map inLabR ++ [R5Lift1RouteJ.LR.launch]).Nodup := by
    have checked := R5TdnRouteJ.nodup_all
    rw [decomposition,List.map_append,List.map_cons,List.map_nil,lu_label] at checked
    exact checked
  exact (List.nodup_append.mp labels).2.2 _ (List.mem_map_of_mem hen) _ (by simp)

theorem role_actual (r : TdmStructuralRouteShear.ShearedRole) :
    ∃ en ∈ actualE, en.t = roleTileL r := by
  have role := TdmStructuralRouteOrder.shearedRole_mem_two r
  rw [R5TdnRouteJ.shearedRoleOrder_blocks 1] at role
  obtain ⟨hT,hLo,hW,hH⟩ := R5TdnRouteJ.blocks_roles
  have key (L : List TdmStructuralRouteShear.ShearedRole) (E : List EntR)
      (tiles : E.map EntR.t = L.map roleTileL)
      (sub : ∀ x ∈ E, x ∈ actualE) (member : r ∈ L) :
      ∃ en ∈ actualE, en.t = roleTileL r := by
    have mapped : roleTileL r ∈ E.map EntR.t := tiles ▸ List.mem_map_of_mem member
    obtain ⟨en,hen,equal⟩ := List.mem_map.mp mapped
    exact ⟨en,sub en hen,equal⟩
  have t : ∀ x ∈ eT, x ∈ actualE := by
    intro x hx; simp only [actualE,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
  have lt : ∀ x ∈ eLo true, x ∈ actualE := by
    intro x hx; simp only [actualE,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
  have lf : ∀ x ∈ eLo false, x ∈ actualE := by
    intro x hx; simp only [actualE,List.mem_append]
    exact Or.inl (Or.inl (Or.inr hx))
  have w : ∀ x ∈ eW, x ∈ actualE := by
    intro x hx; simp only [actualE,List.mem_append]
    exact Or.inl (Or.inr hx)
  have h : ∀ x ∈ eH, x ∈ actualE := by
    intro x hx; simp only [actualE,List.mem_append]
    exact Or.inr hx
  simp only [List.replicate_one,List.flatten_singleton,List.mem_append] at role
  rcases role with ((((hr | hr) | hr) | (hr | hr)) | hr)
  · exact key _ _ hT t hr
  · exact key _ _ (hLo true) lt hr
  · exact key _ _ hW w hr
  · exact key _ _ (hLo false) lf hr
  · exact key _ _ hW w hr
  · exact key _ _ hH h hr

theorem route_actual (t : PhysicalTile 3 String)
    (ht : t ∈ TdmStructuralRouteShear.shearedRouteFamily.stock) :
    ∃ j mu p en, en ∈ actualE ∧ t = R5StarTdmRouteRef.rTileM j mu p en := by
  obtain ⟨⟨⟨j,mu,p⟩,r⟩,rfl⟩ := Family.mem_stock.mp ht
  obtain ⟨en,hen,equal⟩ := role_actual r
  refine ⟨j,mu,p,en,hen,?_⟩
  change TdmStructuralRouteShear.shearedRoleTile j mu p r = _
  rw [← R5StarTdmRouteRef.roleTileL_spellM,R5StarTdmRouteRef.rTileM,equal]

/-- A query on its specified receiving direction cannot be an output of an
oriented candidate. Both the frame and the actual candidate input are
recovered from the original face equality. -/
theorem input_from_query {R : String → Direction 3 → Prop}
    (functional : R5StarFOrientCore.Functional R) (safe : R5StarFOrientCore.Safe R)
    {t : PhysicalTile 3 String} {i : Direction 3}
    (oriented : R5StarFOrientCore.OrientedBy R t i)
    (label : String) (d : Direction 3) (receiving : R label d)
    (f f' : Fin 4)
    (face : FrozenFrames.tile f' t (R5StarTrvStationOrient.rot f d) =
      some (FrozenFrames.label f label)) :
    f' = f ∧ d = i ∧ t i = some label := by
  rw [FrozenFrames.tile_apply] at face
  obtain ⟨a,ha,labels⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨rfl,rfl⟩ := R5StarTrvComponentOrient.frame_eq
    (R5StarFOrientCore.oriented_fs safe oriented _ a ha) (safe label d receiving) labels
  have actual : t d = some a := by
    simpa only [R5StarTrvStationOrient.rot,Equiv.symm_apply_apply] using ha
  by_cases same : d = i
  · exact ⟨rfl,same,same ▸ actual⟩
  · have output := oriented.2 d a actual same
    have impossible := functional a d d.opposite receiving output
    exact (Direction.opposite_ne_self d impossible.symm).elim

theorem received_face {R : String → Direction 3 → Prop}
    {t : PhysicalTile 3 String} {i : Direction 3}
    (oriented : R5StarFOrientCore.OrientedBy R t i)
    (e : Direction 3) (l : String) (face : t e = some l) : ∃ d, R l d := by
  by_cases input : e = i
  · exact ⟨i,oriented.1 l (input ▸ face)⟩
  · exact ⟨e.opposite,oriented.2 e l face input⟩

private def RecvMP (l : String) (d : Direction 3) : Prop :=
  R5StarTdmComponentOrient.RecvTdm l d ∨ R5StarTrvLabelDir.RecvDir l d
theorem recvMP_functional : R5StarFOrientCore.Functional RecvMP := by
  intro l d d' h h'
  rcases h with hm | hp <;> rcases h' with hm' | hp'
  · exact R5StarTdmComponentOrient.recvTdm_functional l d d' hm hm'
  · exact R5StarTdmCrossOrient.tdm_trv_agree hm hp'
  · exact (R5StarTdmCrossOrient.tdm_trv_agree hm' hp).symm
  · exact R5StarTrvLabelDir.recvDir_functional hp hp'
theorem recvMP_safe : R5StarFOrientCore.Safe RecvMP := by
  intro l d h
  exact h.elim (R5StarTdmComponentOrient.recvTdm_safe l d)
    R5StarTrvComponentOrient.recvDir_fs

/-- The input of every actual TRAVEL tile has no mode token. The four
genuine launches remain in the stock, but are outputs of the source roles. -/
theorem trv_input_clean (t : PhysicalTile 3 String)
    (ht : t ∈ TravelTrvR5Family.trvFamily.stock) :
    ∃ i, R5StarTrvComponentOrient.Oriented t i ∧
      ∀ l, t i = some l → '~' ∉ l.toList := by
  rcases R5StarTrvComponentOrient.mem_trv_cases t ht with
    ⟨p,s,b,en,hen,rfl⟩ | ⟨p,k,r,rfl⟩ | ⟨p,k,rfl⟩
  · refine ⟨en.ind,R5StarTrvComponentOrient.station_oriented p s b en hen,?_⟩
    intro l face
    rw [R5StarTrvStationOrient.strTile_eq] at face
    obtain ⟨g,hg,rfl⟩ := Option.map_eq_some_iff.mp face
    exact R5StarTdmCrossOrient.trv_station_avoids g
      (R5StarTrvStationOrient.face_canon p s b en hen en.ind g hg)
  · refine ⟨R5StarTrvComponentOrient.inR r,R5StarTrvComponentOrient.role_oriented p k r,?_⟩
    intro l face
    rw [R5StarTrvComponentOrient.role_in,Option.some.injEq] at face
    subst l
    apply R5StarTdmCrossOrient.trv_port_avoids
    intro launch
    have actual := R5StarTrvComponentOrient.recvR_of_inPort r
    rw [launch] at actual
    cases actual
  · refine ⟨ym,R5StarTrvComponentOrient.tail0_oriented p k,?_⟩
    intro l face
    rw [R5StarTrvComponentOrient.tail0_ym,Option.some.injEq] at face
    subst l
    exact R5StarTdmCrossOrient.trv_route_reset_avoids p k

private theorem trv_apart (t : PhysicalTile 3 String)
    (ht : t ∈ TravelTrvR5Family.trvFamily.stock)
    (jm : TdmStructuralCore.Pass) (mu : Bool) (g : GLab) (hg : CanonN g = true)
    (f f' : Fin 4) :
    FrozenFrames.tile f' t (R5StarTrvStationOrient.rot f (R5TdnStructJ.dirG g)) ≠
      some (FrozenFrames.label f (spellGM jm mu g)) := by
  intro face
  obtain ⟨i,oriented,clean⟩ := trv_input_clean t ht
  have source : R5StarTdmComponentOrient.RecvTdm (spellGM jm mu g) (R5TdnStructJ.dirG g) :=
    Or.inl ⟨jm,mu,g,hg,rfl,rfl⟩
  have forced := input_from_query recvMP_functional recvMP_safe
    (R5StarFOrientCore.mono (fun _ _ h => Or.inr h) oriented)
    (spellGM jm mu g) (R5TdnStructJ.dirG g) (Or.inl source) f f' face
  exact clean _ forced.2.2 (R5StarTdmCrossOrient.tdm_has_tilde source)

private theorem tdn_apart (t : PhysicalTile 3 String)
    (ht : t ∈ FamilyF0TdnStructural.componentFamily.stock)
    (jm : TdmStructuralCore.Pass) (mu : Bool) (g : GLab) (hg : CanonN g = true)
    (f f' : Fin 4) (e : Direction 3) :
    FrozenFrames.tile f' t e ≠ some (FrozenFrames.label f (spellGM jm mu g)) := by
  intro face
  rw [FrozenFrames.tile_apply] at face
  obtain ⟨a,ha,labels⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨i,oriented,_⟩ := R5StarTdnComponentOrient.tdn_oriented t ht
  obtain ⟨d,receiving⟩ := received_face oriented _ a ha
  obtain ⟨_,equal⟩ := R5StarTrvComponentOrient.frame_eq
    (R5StarTdnComponentOrient.recvTdn_safe a d receiving)
    (R5StarTdmComponentOrient.spellGM_fs jm mu g hg) labels
  subst a
  exact R5StarTdmCrossOrient.tdn_no_tilde receiving
    (R5StarTdmCrossOrient.tdm_has_tilde (Or.inl ⟨jm,mu,g,hg,rfl,rfl⟩))

private theorem lft_apart (t : PhysicalTile 3 String)
    (ht : t ∈ LiftCopyR5Family.lftFamily.stock)
    (jm : TdmStructuralCore.Pass) (mu : Bool) (g : GLab) (hg : CanonN g = true)
    (f f' : Fin 4) (e : Direction 3) :
    FrozenFrames.tile f' t e ≠ some (FrozenFrames.label f (spellGM jm mu g)) := by
  intro face
  rw [FrozenFrames.tile_apply] at face
  obtain ⟨a,ha,labels⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨i,oriented,_⟩ := R5StarLftCopyGrammar.lftFamily_oriented t ht
  obtain ⟨d,receiving⟩ := received_face oriented _ a ha
  obtain ⟨_,equal⟩ := R5StarTrvComponentOrient.frame_eq
    (R5StarLftCopyGrammar.recvLft_safe a d receiving)
    (R5StarTdmComponentOrient.spellGM_fs jm mu g hg) labels
  subst a
  exact R5StarTdmCrossOrient.LftClean.receiving 'M' (Or.inl rfl) receiving
    (R5StarTdmCrossOrient.tdm_station_M jm mu g hg)

open R5SpellFaithful3 (tagsN codeG codeG_lt spellG_head spellT_head codeT_ltR
  Shp shp_of_code code_ne_shear shearN_toList)
open R5SpellFaithful2 (codeT)
open R5StarTdnComponentOrient (route_head_cases code_of_head nsn_of_code not_incomp priv_code)

/-- The exact shared station/route heads, before discarding the constructor
information to retain only a direction. -/
theorem shared_input_shape (g : GLab) (hg : CanonN g = true)
    (j : TdnStructuralCore.Pass) (p : Bool) (l : R5Lift1RouteJ.LR)
    (shallow : R5SpellFaithful.Shallow l)
    (equal : R5TdnStructJ.spellG g = R5TdnRouteJ.spellT j p l) :
    (∃ j' p', g = .rdr j' p' .reset ∧ l = .resetStart) ∨
    (∃ j' p' n, g = .rdr j' p' (.lo false n) ∧ l = .launch) := by
  have lists := congrArg String.toList equal
  obtain ⟨tail,head⟩ := spellT_head j p l
  have notMissing : codeT l ≠ 12 := by
    cases l <;> first | exact (shallow : False).elim | (dsimp only [codeT]; decide)
  rcases route_head_cases (codeT l) (codeT_ltR l) notMissing with
    disjoint | ⟨code,headEq⟩ | ⟨code,headEq⟩ | ⟨code,headEq⟩
  · exact (not_incomp (codeT_ltR l) disjoint (lists.trans head)).elim
  · have gc := code_of_head (by decide) (headEq ▸ lists.trans head)
    have ordinary := nsn_of_code hg (by rw [gc]; decide)
    have shape : Shp 18 g := gc ▸ shp_of_code g hg ordinary
    obtain ⟨j',p',rfl⟩ := shape
    have port : l = .resetStart := by
      cases l <;> first | rfl | exact absurd code (by dsimp only [codeT]; decide)
    exact Or.inl ⟨j',p',rfl,port⟩
  · have gc := code_of_head (by decide) (headEq ▸ lists.trans head)
    have ordinary := nsn_of_code hg (by rw [gc]; decide)
    have shape : Shp 0 g := gc ▸ shp_of_code g hg ordinary
    obtain ⟨j',p',n,rfl⟩ := shape
    have port : l = .launch := by
      cases l <;> first | rfl | exact absurd code (by dsimp only [codeT]; decide)
    exact Or.inr ⟨j',p',n,rfl,port⟩
  · exfalso
    have gc := code_of_head (by decide) (headEq ▸ lists.trans head)
    have crossed : NSN g = false := by
      cases normal : NSN g
      · rfl
      · exact absurd gc (code_ne_shear g hg normal)
    obtain ⟨j',p',b',a,n,rfl⟩ := shearN_form crossed
    have privateBase : R5SpellFaithful2.privBase a = true := by simpa [CanonN] using hg
    obtain ⟨a',n',rfl⟩ : ∃ a' n', l = .shear a' n' := by
      cases l <;> first | exact ⟨_,_,rfl⟩ | exact absurd code (by dsimp only [codeT]; decide)
    rw [shearN_toList,R5StarTdnComponentOrient.shearT_toList] at lists
    have inner := (List.append_cancel_left_eq _ _ _).mp lists
    obtain ⟨labels,_⟩ := R5SpellFaithful.rsplit_comma n n' inner
    have noMissing : codeT a' ≠ 12 := by
      cases a' <;> first | exact (shallow : False).elim | (dsimp only [codeT]; decide)
    obtain ⟨tail',head'⟩ := spellT_head j p a'
    have parsed := labels.trans head'
    rcases route_head_cases (codeT a') (codeT_ltR a') noMissing with
      disjoint | ⟨_,headEq⟩ | ⟨_,headEq⟩ | ⟨code,_⟩
    · exact not_incomp (codeT_ltR a') disjoint parsed
    · have index : codeG (.prv j' p' b' a) = 18 :=
        code_of_head (by decide) (headEq ▸ parsed)
      exact (priv_code a privateBase).2 index
    · have index : codeG (.prv j' p' b' a) = 0 :=
        code_of_head (by decide) (headEq ▸ parsed)
      exact (priv_code a privateBase).1 index
    · cases a' <;> first | exact (shallow : False).elim |
        exact absurd code (by dsimp only [codeT]; decide)

theorem route_not_station_input (jm jr : TdmStructuralCore.Pass)
    (mu nu p b pr : Bool) (en : Ent) (hen : en ∈ entsN p b)
    (er : EntR) (her : er ∈ actualE) :
    spellGM jm mu (tag 0 p b (inLab en)) ≠ R5StarTdmRouteRef.spellTM jr nu pr (inLabR er) := by
  intro equal
  have transported := R5StarTdmComponentOrient.spellGM_TM_transport jm mu _
    (input_canon p b en hen) jr nu pr (inLabR er)
    (R5StarTdnRouteOrient.inLab_shallow er (actual_all er her)) equal
  have canon := (R5StarTdmLabelDir.canon_setP (castP jm) _).trans (input_canon p b en hen)
  rcases shared_input_shape _ canon (castP jr) pr (inLabR er)
      (R5StarTdnRouteOrient.inLab_shallow er (actual_all er her)) transported with
    ⟨j',p',reset,_⟩ | ⟨j',p',n,_,launch⟩
  · rw [setP_tag] at reset
    have notReset := input_not_reset p b en hen
    cases label : inLab en <;> simp_all [tag]
  · exact actual_not_launch er her launch

/-- Within the original complete TDM component, the directed fibre of an
actual station input contains exactly that entire station entry tile. -/
private theorem component_station (t : PhysicalTile 3 String)
    (ht : t ∈ TdmStructuralPassFamily.componentFamily.stock)
    (jm : TdmStructuralCore.Pass) (mu p b : Bool) (en : Ent) (hen : en ∈ entsN p b)
    (f f' : Fin 4)
    (face : FrozenFrames.tile f' t
        (R5StarTrvStationOrient.rot f (R5TdnStructJ.dirG (tag 0 p b (inLab en)))) =
      some (FrozenFrames.label f (spellGM jm mu (tag 0 p b (inLab en))))) :
    FrozenFrames.tile f' t = FrozenFrames.tile f (strTileM jm mu p b en) := by
  have source : R5StarTdmComponentOrient.RecvTdm
      (spellGM jm mu (tag 0 p b (inLab en))) (R5TdnStructJ.dirG (tag 0 p b (inLab en))) :=
    Or.inl ⟨jm,mu,_,input_canon p b en hen,rfl,rfl⟩
  have alternatives :
      (∃ j nu q beta e, e ∈ entsN q beta ∧ t = strTileM j nu q beta e) ∨
      (∃ j nu q e, e ∈ actualE ∧ t = R5StarTdmRouteRef.rTileM j nu q e) := by
    rw [TdmStructuralPassFamily.component_stock] at ht
    simp only [Finset.mem_union] at ht
    rcases ht with ((hs | hg) | hf) | hr
    · exact Or.inl (R5StarTdmStationRef.mem_station_cases t (Or.inl hs))
    · exact Or.inl (R5StarTdmStationRef.mem_station_cases t (Or.inr (Or.inl hg)))
    · exact Or.inl (R5StarTdmStationRef.mem_station_cases t (Or.inr (Or.inr hf)))
    · exact Or.inr (route_actual t hr)
  rcases alternatives with ⟨j,nu,q,beta,e,he,rfl⟩ | ⟨j,nu,q,e,he,rfl⟩
  · obtain ⟨frames,_,actual⟩ := input_from_query
      R5StarTdmComponentOrient.recvTdm_functional R5StarTdmComponentOrient.recvTdm_safe
      (R5StarFOrientCore.mono (fun _ _ h => Or.inl h)
        (R5StarTdmLabelDir.station_oriented j nu q beta e he))
      _ _ source f f' face
    subst f'
    change (e.t e.ind).map (R5StarTdmStationRef.spellM j nu q beta) = _ at actual
    rw [inFace_some ((allShapesN q beta).ent e he).1,Option.map_some,Option.some.injEq] at actual
    rw [← R5StarTdmLabelDir.spellGM_tag j nu 0 q beta (inLab e)] at actual
    exact congrArg (FrozenFrames.tile f) (station_same jm j mu nu p b q beta en e hen he actual.symm).symm
  · obtain ⟨_,_,actual⟩ := input_from_query
      R5StarTdmComponentOrient.recvTdm_functional R5StarTdmComponentOrient.recvTdm_safe
      (R5StarFOrientCore.mono (fun _ _ h => Or.inr h)
        (R5StarTdmRouteRef.route_oriented j nu q e (actual_all e he)))
      _ _ source f f' face
    change (e.t e.ind).map (R5StarTdmRouteRef.spellTM j nu q) = _ at actual
    rw [R5TdnRouteJ.inFaceR e (R5TdnRouteJ.faces_all e (actual_all e he)).1,
      Option.map_some,Option.some.injEq] at actual
    exact (route_not_station_input jm j mu nu p b q en hen e he actual.symm).elim

theorem plain_component_stock (F : Family String) (j : Fin 4) :
    (((F.lift (FrameAction.tag0 String)).frame (FrameAction.standard String) j).lift
      FamilyF0TaggedCore.render).stock = F.stock.image (FrozenFrames.tile j) := by
  rw [Family.stock_lift,Family.stock_frame,Family.stock_lift,Finset.image_image,Finset.image_image]
  apply Finset.image_congr
  intro t _
  exact DelayDepositTravelBoundary.plain_frame_tile j t

private theorem f_component (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (FamilyF0Structural.family j).stock)
    (jm : TdmStructuralCore.Pass) (mu : Bool) (g : GLab) (hg : CanonN g = true)
    (f : Fin 4)
    (face : t (R5StarTrvStationOrient.rot f (R5TdnStructJ.dirG g)) =
      some (FrozenFrames.label f (spellGM jm mu g))) :
    ∃ u ∈ TdmStructuralPassFamily.componentFamily.stock, t = FrozenFrames.tile j u := by
  rw [DelayDepositOldBoundary.F_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with (((ht | ht) | ht) | ht) | ht
  · rw [DelayDepositTravelBoundary.component_stock] at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact (trv_apart u hu jm mu _ hg f j face).elim
  · exact (DelayFields.component_ne j t ht _ jm mu _ hg f face).elim
  · change t ∈ (((LiftCopyR5Family.lftFamily.lift (FrameAction.tag0 String)).frame
      (FrameAction.standard String) j).lift FamilyF0TaggedCore.render).stock at ht
    rw [plain_component_stock] at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact (lft_apart u hu jm mu _ hg f j _ face).elim
  · change t ∈ (((TdmStructuralPassFamily.componentFamily.lift (FrameAction.tag0 String)).frame
      (FrameAction.standard String) j).lift FamilyF0TaggedCore.render).stock at ht
    rw [plain_component_stock] at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨u,hu,rfl⟩
  · change t ∈ (((FamilyF0TdnStructural.componentFamily.lift (FrameAction.tag0 String)).frame
      (FrameAction.standard String) j).lift FamilyF0TaggedCore.render).stock at ht
    rw [plain_component_stock] at ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    exact (tdn_apart u hu jm mu _ hg f j _ face).elim

private theorem u0_component (t : PhysicalTile 3 String)
    (ht : t ∈ R5Inventory.r5Inventory.stock)
    (jm : TdmStructuralCore.Pass) (mu : Bool) (g : GLab) (hg : CanonN g = true)
    (f : Fin 4)
    (face : t (R5StarTrvStationOrient.rot f (R5TdnStructJ.dirG g)) =
      some (FrozenFrames.label f (spellGM jm mu g))) :
    ∃ j u, u ∈ TdmStructuralPassFamily.componentFamily.stock ∧ t = FrozenFrames.tile j u := by
  obtain ⟨fam,owned⟩ := (Inventory.mem_stock (I := R5Inventory.r5Inventory) (t := t)).mp ht
  rcases DelayDepositOldBoundary.nonF_or_F fam with nonF | ⟨j,rfl⟩
  · exact (StationNamespace.nonF_face_ne fam (by intro j equal; cases equal; exact nonF)
      t owned _ jm mu g hg f face).elim
  · obtain ⟨u,hu,equal⟩ := f_component j t owned jm mu g hg f face
    exact ⟨j,u,hu,equal⟩

private theorem seam_station_ne (j : Fin 4) (q : Bool) (e : Direction 3)
    (jm : TdmStructuralCore.Pass) (mu : Bool) (g : GLab) (hg : CanonN g = true) (f : Fin 4) :
    P5SeamRepair.seamFork j q e ≠ some (FrozenFrames.label f (spellGM jm mu g)) := by
  intro face
  by_cases output : e = P5ForkReplacementDesign.outputDir j
  · subst e
    rw [P5SeamRepair.seamFork_output,Option.some.injEq] at face
    have separated := StationNamespace.Away.of_head StationNamespace.probe_sep
      (P5TOwnClass.seam_headIn (j+2) q)
    exact separated.outside (face.symm ▸ StationNamespace.framed_head jm mu g hg f)
  · rw [P5SeamRepair.seamFork_off_output j q e output] at face
    have old : P5ForkReplacementDesign.oldFork j q ∈
        (R5Inventory.r5Inventory.family (R5Inventory.Fam.z10b j)).stock := by
      change P5ForkReplacementDesign.oldFork j q ∈ (FrozenFrames.family j Z10BStructural.base).stock
      exact P5SeamRepair.oldFork_mem_framed_base j q
    exact StationNamespace.Z10B.installed j _ old e _ face
      (StationNamespace.framed_head jm mu g hg f)

private theorem u5_component (t : PhysicalTile 3 String)
    (ht : t ∈ P5SeamRepair.r5InventorySeam.stock)
    (jm : TdmStructuralCore.Pass) (mu : Bool) (g : GLab) (hg : CanonN g = true)
    (f : Fin 4)
    (face : t (R5StarTrvStationOrient.rot f (R5TdnStructJ.dirG g)) =
      some (FrozenFrames.label f (spellGM jm mu g))) :
    ∃ j u, u ∈ TdmStructuralPassFamily.componentFamily.stock ∧ t = FrozenFrames.tile j u := by
  rcases (P5SeamRepair.mem_r5InventorySeam_stock_iff t).mp ht with
    ⟨old,_⟩ | ⟨j,q,_,rfl⟩
  · exact u0_component t old jm mu g hg f face
  · exact (seam_station_ne j q _ jm mu g hg f face).elim

private theorem parent_spell (jm : TdmStructuralCore.Pass) (mu p b : Bool) :
    R5StarTdmStationParents.tdmSpell jm mu p b = R5StarTdmStationRef.spellM jm mu p b := by
  funext l
  induction l with
  | shear l n ih =>
    simp only [R5StarTdmStationParents.tdmSpell,R5StarTdmStationRef.spellM,ih]
  | _ => rfl

private theorem station_owned (jm : TdmStructuralCore.Pass) (mu p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b) :
    strTileM jm mu p b en ∈ TdmStructuralPassFamily.componentFamily.stock := by
  apply R5StarDeliveryPrefixStock.tdmStation_src_mem jm mu p b
    (R5OutBtermLiftJ.P en.c,strTileM jm mu p b en)
  rw [R5StarTdmStationParents.actual_tdmStation_eq,parent_spell]
  have entry : (R5OutBtermLiftJ.P en.c,en.t) ∈ R5TdnStructJ.stationN p b := by
    rw [← R5TdnStructJ.entsN_map]
    exact List.mem_map_of_mem hen
  exact List.mem_map_of_mem entry

theorem component_old (t : PhysicalTile 3 String)
    (ht : t ∈ TdmStructuralPassFamily.componentFamily.stock) (f : Fin 4) :
    FrozenFrames.tile f t ∈ DelayDepositRepairLabels.oldStock := by
  rw [DelayDepositRepairLabels.oldStock]
  apply Finset.mem_union_left
  apply (Inventory.mem_stock (I := R5Inventory.r5Inventory)).mpr
  refine ⟨R5Inventory.Fam.f f,?_⟩
  change FrozenFrames.tile f t ∈ (FamilyF0Structural.family f).stock
  rw [DelayDepositOldBoundary.F_stock]
  apply Finset.mem_union_left
  apply Finset.mem_union_right
  change FrozenFrames.tile f t ∈
    (((TdmStructuralPassFamily.componentFamily.lift (FrameAction.tag0 String)).frame
      (FrameAction.standard String) f).lift FamilyF0TaggedCore.render).stock
  rw [plain_component_stock]
  exact Finset.mem_image_of_mem _ ht

private theorem station_old (jm : TdmStructuralCore.Pass) (mu p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b) (f : Fin 4) :
    FrozenFrames.tile f (strTileM jm mu p b en) ∈ DelayDepositRepairLabels.oldStock :=
  component_old _ (station_owned jm mu p b en hen) f

private theorem station_input (jm : TdmStructuralCore.Pass) (mu p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b) (f : Fin 4) :
    FrozenFrames.tile f (strTileM jm mu p b en) (R5StarTrvStationOrient.rot f en.ind) =
      some (FrozenFrames.label f (spellGM jm mu (tag 0 p b (inLab en)))) := by
  rw [FrozenFrames.tile_apply]
  simp only [R5StarTrvStationOrient.rot,Equiv.symm_apply_apply,strTileM,relabel,
    inFace_some ((allShapesN p b).ent en hen).1,Option.map_some,
    R5StarTdmLabelDir.spellGM_tag]

/-- Endpoint queries preserve the original renderer; fresh queries use an
actual source face in the unchanged old stock. -/
private theorem new_port_ne (a : DelayDepositRepairStock.Params) (j : Fin 4)
    (i : Fin (DelayDepositRepairStock.newPoints a).length) (e : Direction 3)
    (jm : TdmStructuralCore.Pass) (mu : Bool) (g : GLab) (hg : CanonN g = true) (f : Fin 4)
    (old : PhysicalTile 3 String) (hold : old ∈ DelayDepositRepairLabels.oldStock)
    (d : Direction 3) (oldFace : old d = some (FrozenFrames.label f (spellGM jm mu g))) :
    DelayDepositRepairStock.newTile a j i e ≠
      some (FrozenFrames.label f (spellGM jm mu g)) := by
  intro face
  rcases DelayDepositRepairInternal.newTile_boundary_or_fresh a j i e _ face with
    reset | ⟨n,fresh⟩ | ⟨d,l,_,_,boundary⟩
  · exact DelayFields.boundary_ne _ jm mu g hg j f reset.2.2.symm
  · exact DelayDepositRepairLabels.freshRendered_ne_old_face
      (DelayDepositRepairStock.fields a n) j old hold d _ oldFace fresh.symm
  · exact DelayFields.boundary_ne l jm mu g hg j f boundary.symm

/-- Exact native ownership of a directed station-port query in the entire
installed stock. The source-face witness is consumed only for fresh-label
exclusion and is supplied internally by each actual station or fork. -/
private theorem star_component (t : PhysicalTile 3 String)
    (ht : t ∈ DelayDepositRepairStock.starInventory.stock)
    (jm : TdmStructuralCore.Pass) (mu : Bool) (g : GLab) (hg : CanonN g = true) (f : Fin 4)
    (old : PhysicalTile 3 String) (hold : old ∈ DelayDepositRepairLabels.oldStock)
    (d : Direction 3) (oldFace : old d = some (FrozenFrames.label f (spellGM jm mu g)))
    (face : t (R5StarTrvStationOrient.rot f (R5TdnStructJ.dirG g)) =
      some (FrozenFrames.label f (spellGM jm mu g))) :
    ∃ j u, u ∈ TdmStructuralPassFamily.componentFamily.stock ∧ t = FrozenFrames.tile j u := by
  rcases (DelayDepositRepairStock.mem_star_iff t).mp ht with ⟨prior,_⟩ | new
  · exact u5_component t prior jm mu g hg f face
  · obtain ⟨a,j,i,rfl⟩ := (DelayDepositRepairStock.mem_N_iff t).mp new
    exact (new_port_ne a j i _ jm mu g hg f old hold d oldFace face).elim

/-- The entire original installed stock, including both repairs, has the
same full tile at an actual TDM station receiving port. -/
theorem star_station (t : PhysicalTile 3 String)
    (ht : t ∈ DelayDepositRepairStock.starInventory.stock)
    (jm : TdmStructuralCore.Pass) (mu p b : Bool) (en : Ent) (hen : en ∈ entsN p b)
    (f : Fin 4)
    (face : t (R5StarTrvStationOrient.rot f en.ind) =
      some (FrozenFrames.label f (spellGM jm mu (tag 0 p b (inLab en))))) :
    t = FrozenFrames.tile f (strTileM jm mu p b en) := by
  have actual : t (R5StarTrvStationOrient.rot f (R5TdnStructJ.dirG (tag 0 p b (inLab en)))) =
      some (FrozenFrames.label f (spellGM jm mu (tag 0 p b (inLab en)))) := by
    rw [(recv_in 0 p b (allShapesN p b) en hen).2]
    exact face
  obtain ⟨j,u,hu,rfl⟩ := star_component t ht jm mu _ (input_canon p b en hen) f
    (FrozenFrames.tile f (strTileM jm mu p b en)) (station_old jm mu p b en hen f)
    (R5StarTrvStationOrient.rot f en.ind) (station_input jm mu p b en hen f) actual
  exact component_station u hu jm mu p b en hen f j actual

theorem route_reset_spell (jm : TdmStructuralCore.Pass) (mu p : Bool) :
    R5StarTdmRouteRef.spellTM jm mu p .resetStart = spellGM jm mu (.rdr 0 p .reset) := by
  have commaTdm (s : String) : s ++ "," ++ "TDM" = s ++ ",TDM" := by
    rw [String.append_assoc]
    rfl
  change TdmStructuralRouteFamily.resetStart jm mu p =
    TdmStructuralForkFamily.resetStartForkSpelling jm mu p
  simp only [TdmStructuralRouteFamily.resetStart,TdmStructuralForkFamily.resetStartForkSpelling,
    TdmStructuralRouteFamily.routeKey,TdmStructuralCore.modeSpell,← String.append_assoc,commaTdm]

private theorem first_route_input : inLabR (R5TdnRouteJ.headE eT) = R5Lift1RouteJ.LR.resetStart := by
  rfl

private theorem first_route_actual : R5TdnRouteJ.headE eT ∈ actualE := by
  have member := R5TdnRouteJ.headE_mem R5TdnRouteJ.sub_allE.1
  change R5TdnRouteJ.headE eT ∈ actualE ++ [luE] at member
  rcases List.mem_append.mp member with actual | witness
  · exact actual
  · have equal := List.mem_singleton.mp witness
    have input := first_route_input
    rw [equal] at input
    cases input

private theorem component_reset (t : PhysicalTile 3 String)
    (ht : t ∈ TdmStructuralPassFamily.componentFamily.stock)
    (jm : TdmStructuralCore.Pass) (mu p : Bool) (f f' : Fin 4)
    (face : FrozenFrames.tile f' t (R5StarTrvStationOrient.rot f ym) =
      some (FrozenFrames.label f (spellGM jm mu (.rdr 0 p .reset)))) :
    FrozenFrames.tile f' t =
      FrozenFrames.tile f (R5StarTdmRouteRef.rTileM jm mu p (R5TdnRouteJ.headE eT)) := by
  have source : R5StarTdmComponentOrient.RecvTdm (spellGM jm mu (.rdr 0 p .reset)) ym :=
    Or.inl ⟨jm,mu,.rdr 0 p .reset,rfl,rfl,rfl⟩
  rw [TdmStructuralPassFamily.component_stock] at ht
  simp only [Finset.mem_union] at ht
  have noStation (j : TdmStructuralCore.Pass) (nu q beta : Bool)
      (en : Ent) (hen : en ∈ entsN q beta)
      (contact : FrozenFrames.tile f' (strTileM j nu q beta en) (R5StarTrvStationOrient.rot f ym) =
        some (FrozenFrames.label f (spellGM jm mu (.rdr 0 p .reset)))) : False := by
    obtain ⟨_,_,actual⟩ := input_from_query
      R5StarTdmComponentOrient.recvTdm_functional R5StarTdmComponentOrient.recvTdm_safe
      (R5StarFOrientCore.mono (fun _ _ h => Or.inl h)
        (R5StarTdmLabelDir.station_oriented j nu q beta en hen)) _ _ source f f' contact
    change (en.t en.ind).map (R5StarTdmStationRef.spellM j nu q beta) = _ at actual
    rw [inFace_some ((allShapesN q beta).ent en hen).1,Option.map_some,Option.some.injEq] at actual
    rw [← R5StarTdmLabelDir.spellGM_tag j nu 0 q beta (inLab en)] at actual
    obtain ⟨key,_⟩ := normalized_eq (input_canon q beta en hen) (show CanonN (.rdr 0 p .reset) = true by rfl) actual
    rw [setP_tag] at key
    have notReset := input_not_reset q beta en hen
    cases label : inLab en <;> simp_all [tag,setP]
  rcases ht with ((hs | hg) | hf) | hr
  · obtain ⟨j,nu,q,beta,en,hen,rfl⟩ := R5StarTdmStationRef.mem_station_cases t (Or.inl hs)
    exact (noStation j nu q beta en hen face).elim
  · obtain ⟨j,nu,q,beta,en,hen,rfl⟩ := R5StarTdmStationRef.mem_station_cases t (Or.inr (Or.inl hg))
    exact (noStation j nu q beta en hen face).elim
  · obtain ⟨j,nu,q,beta,en,hen,rfl⟩ := R5StarTdmStationRef.mem_station_cases t (Or.inr (Or.inr hf))
    exact (noStation j nu q beta en hen face).elim
  · obtain ⟨jr,nu,q,en,hen,rfl⟩ := route_actual t hr
    obtain ⟨frames,_,actual⟩ := input_from_query
      R5StarTdmComponentOrient.recvTdm_functional R5StarTdmComponentOrient.recvTdm_safe
      (R5StarFOrientCore.mono (fun _ _ h => Or.inr h)
        (R5StarTdmRouteRef.route_oriented jr nu q en (actual_all en hen))) _ _ source f f' face
    subst f'
    change (en.t en.ind).map (R5StarTdmRouteRef.spellTM jr nu q) = _ at actual
    rw [R5TdnRouteJ.inFaceR en (R5TdnRouteJ.faces_all en (actual_all en hen)).1,
      Option.map_some,Option.some.injEq] at actual
    have labels := (route_reset_spell jm mu p).trans actual.symm
    have port := R5StarTdmRouteDir.spellTM_inj jm jr mu nu p q .resetStart (inLabR en)
      (by trivial) (R5StarTdnRouteOrient.inLab_shallow en (actual_all en hen)) labels
    rw [← port,route_reset_spell] at actual
    obtain ⟨key,mode⟩ := normalized_eq (show CanonN (.rdr 0 q .reset) = true by rfl)
      (show CanonN (.rdr 0 p .reset) = true by rfl) actual
    simp only [setP,GLab.rdr.injEq] at key
    have pass : jr = jm := Fin.ext (congrArg (fun j : TdnStructuralCore.Pass => j.val) key.1)
    have parity : q = p := key.2.1
    subst jr
    subst nu
    subst q
    have entry : en = R5TdnRouteJ.headE eT := R5StarTdnRouteOrient.inLabR_inj
      (actual_all en hen) (actual_all _ first_route_actual) (port.symm.trans first_route_input.symm)
    rw [entry]

private theorem fork_owned (jm : TdmStructuralCore.Pass) (mu p : Bool) :
    TdmStructuralForkFamily.forkTile jm mu p ∈ TdmStructuralPassFamily.componentFamily.stock :=
  TdmStructuralPassFamily.fork_mem_component (Family.mem_stock.mpr ⟨(jm,mu,p),rfl⟩)

/-- The final fork uses its actual full source tile and its original yp
face to exclude repair-fresh labels before recovering the real route head. -/
theorem star_reset (t : PhysicalTile 3 String)
    (ht : t ∈ DelayDepositRepairStock.starInventory.stock)
    (jm : TdmStructuralCore.Pass) (mu p : Bool) (f : Fin 4)
    (face : t (R5StarTrvStationOrient.rot f ym) =
      some (FrozenFrames.label f (spellGM jm mu (.rdr 0 p .reset)))) :
    t = FrozenFrames.tile f (R5StarTdmRouteRef.rTileM jm mu p (R5TdnRouteJ.headE eT)) := by
  have oldFace : FrozenFrames.tile f (TdmStructuralForkFamily.forkTile jm mu p)
      (R5StarTrvStationOrient.rot f yp) =
      some (FrozenFrames.label f (spellGM jm mu (.rdr 0 p .reset))) := by
    rw [FrozenFrames.tile_apply]
    simp only [R5StarTrvStationOrient.rot,Equiv.symm_apply_apply,
      TdmStructuralForkFamily.forkTile_reset,Option.map_some]
    rfl
  obtain ⟨j,u,hu,rfl⟩ := star_component t ht jm mu (.rdr 0 p .reset) rfl f
    (FrozenFrames.tile f (TdmStructuralForkFamily.forkTile jm mu p))
    (component_old _ (fork_owned jm mu p) f) (R5StarTrvStationOrient.rot f yp) oldFace face
  exact component_reset u hu jm mu p f j face

end NativeReceiver


namespace SourceRoute

open R5Lift1J (Ent LL inLab stepOK stationCk readGuardC exitGuardC exitDir exitCell exitLab)
open R5OutBtermLiftJ (Pt P mv dirs)
open Tile.Simulation
open R5TdnStructJ (entsN allShapesN)
open R5StarHistory R5StarSource R5StarBirthChain R5StarBirthStep R5StarSeamLifts
open R5StarAdm0 R5StarAdm0.SourceMaterial R5StarMaterialStep R5StarOutgoingSource

noncomputable section

attribute [local irreducible] Inventory.stock P5SeamRepair.r5InventorySeam
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E DelayDepositRepairStock.N

/-- The predecessor in the original checked list, including its original
producer at index zero. It is not an assumed earlier-prefix occupant. -/
private def previous (pred : Pt) (xs : List Ent) (i : Nat) : Pt :=
  match i with
  | 0 => pred
  | k+1 => ((xs[k]?).map Ent.c).getD pred

private theorem checked_at (p b final : Bool) (pred : Pt) (xs : List Ent)
    (checked : stationCk (R5TdnStructJ.par p) b final pred xs = true)
    (i : Nat) (en : Ent) (current : xs[i]? = some en) :
    (∃ next, xs[i+1]? = some next ∧
      stepOK [readGuardC b,exitGuardC final] (previous pred xs i) en
        next.ind.opposite next.c (inLab next) = true) ∨
    (xs[i+1]? = none ∧
      stepOK [readGuardC b,exitGuardC final] (previous pred xs i) en
        (exitDir final) (exitCell final) (exitLab final) = true) := by
  induction xs generalizing pred i with
  | nil => simp at current
  | cons first rest ih =>
    cases rest with
    | nil =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at current
        subst en
        simp only [stationCk,Bool.and_eq_true] at checked
        exact Or.inr ⟨rfl,checked.2⟩
      | succ i => simp at current
    | cons second rest =>
      simp only [stationCk,Bool.and_eq_true] at checked
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at current
        subst en
        exact Or.inl ⟨second,rfl,checked.1.2⟩
      | succ i =>
        have same : previous pred (first::second::rest) (i+1) =
            previous first.c (second::rest) i := by
          cases i with
          | zero => rfl
          | succ n =>
            have bound : n < (second::rest).length := by
              have h := (List.getElem?_eq_some_iff.mp current).1
              simp only [List.length_cons] at h ⊢
              omega
            simp only [previous,List.getElem?_cons_succ,List.getElem?_eq_getElem bound,
              Option.map_some,Option.getD_some]
        simpa only [List.getElem?_cons_succ,same] using
          ih first.c checked.2 i current

private def offset (c : Nat) : Position 3 := pos (32*(c : Int)) 0 0
private def renderEntry (f : NativeFrame) (word : WordVersion) (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (col : Fin word.bits.length) (en : Ent) : StringMove :=
  (Position.translate (offset col.val) (P en.c),
    FrozenFrames.tile f.turn
      (R5StarTdmStationRef.strTileM jm mu p (word.bits[col.val]'col.isLt) en))

private theorem station_moves (word : WordVersion) (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (col : Fin word.bits.length) (f : Fin 4) :
    (SourcePiece.tdmStation word jm mu p col).moves f =
      (entsN p (word.bits[col.val]'col.isLt)).map (fun en =>
        (Position.translate (offset col.val) (P en.c),
          FrozenFrames.tile f (R5StarTdmStationRef.strTileM jm mu p (word.bits[col.val]'col.isLt) en))) := by
  simp only [SourcePiece.moves,shiftMoves,List.map_map,plainTile_eq]
  rw [R5StarTdmStationParents.actual_tdmStation_eq,←R5TdnStructJ.entsN_map,
    NativeReceiver.parent_spell]
  simp only [List.map_map]
  rw [columnOrigin,R5StarFupLinks.stationOrigin_pos rfl col.isLt]
  rfl

private theorem station_length (word : WordVersion) (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .tdmStation word jm mu p col) :
    (r.source.moves r.frame.turn).length = (entsN p (word.bits[col.val]'col.isLt)).length := by
  rw [source,station_moves,List.length_map]

private theorem station_move (word : WordVersion) (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .tdmStation word jm mu p col) :
    r.localMove = renderEntry r.frame word jm mu p col
      ((entsN p (word.bits[col.val]'col.isLt))[r.index.val]'(lt_of_lt_of_eq r.index.isLt
        (station_length word jm mu p col r source))) := by
  unfold Occurrence.localMove
  simp only [source,station_moves,List.getElem_map]
  rfl

/-- Read the original previous tile with an independent natural index.
The explicit source bound avoids rewriting the type of a retained Fin. -/
private theorem previous_source (word : WordVersion) (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .tdmStation word jm mu p col)
    (k : Nat) (hk : k < (r.source.moves r.frame.turn).length) (nonzero : k ≠ 0) :
    ((r.source.moves r.frame.turn)[k-1]'(by omega)).1 = Position.translate (offset col.val)
      (P (previous R5Lift1J.parentC (entsN p (word.bits[col.val]'col.isLt)) k)) := by
  have bound : k-1 < (entsN p (word.bits[col.val]'col.isLt)).length := by
    have eq := station_length word jm mu p col r source
    omega
  have moves : r.source.moves r.frame.turn =
      (entsN p (word.bits[col.val]'col.isLt)).map (fun en =>
        (Position.translate (offset col.val) (P en.c),FrozenFrames.tile r.frame.turn
          (R5StarTdmStationRef.strTileM jm mu p (word.bits[col.val]'col.isLt) en))) :=
    source ▸ station_moves word jm mu p col r.frame.turn
  have oldBound : k-1 < (r.source.moves r.frame.turn).length := by omega
  have mapped := congrArg (fun ys : List StringMove => ys[k-1]?) moves
  simp only [List.getElem?_map,List.getElem?_eq_getElem oldBound,
    List.getElem?_eq_getElem bound,Option.map_some,Option.some.injEq] at mapped
  rw [mapped]
  cases k with
  | zero => exact (nonzero rfl).elim
  | succ k =>
    have kb : k < (entsN p (word.bits[col.val]'col.isLt)).length := by omega
    simp only [previous,Nat.add_sub_cancel]
    rw [List.getElem?_eq_getElem kb]
    rfl

private theorem predecessor (word : WordVersion) (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .tdmStation word jm mu p col) :
    r.predecessorLocal = Position.translate (offset col.val)
      (P (previous R5Lift1J.parentC (entsN p (word.bits[col.val]'col.isLt)) r.index.val)) := by
  unfold Occurrence.predecessorLocal
  split
  next zero =>
    simp only [zero,previous,source,SourcePiece.producer]
    rw [columnOrigin,R5StarFupLinks.stationOrigin_pos rfl col.isLt]
    rfl
  next nonzero =>
    exact previous_source word jm mu p col r source r.index.val r.index.isLt nonzero

private theorem choice_none (word : WordVersion) (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .tdmStation word jm mu p col) : r.choice = none := by
  have h := r.choice_eq
  have zero : r.source.choiceReached r.index.val = false := by
    generalize r.index.val = k
    rw [source]
    rfl
  rw [zero] at h
  cases chosen : r.choice with
  | none => rfl
  | some v => rw [chosen] at h; cases h

private theorem serial_target (word : WordVersion) (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .tdmStation word jm mu p col) (ref : EntryRef)
    (more : r.index.val+1 < (r.source.moves r.frame.turn).length) :
    ∃ after : Occurrence, SourceGraph r after ∧ after.ref = ref ∧
      after.parent = r.ref ∧ after.choice = none ∧ after.frame = r.frame ∧
      after.predecessorLocal = r.localMove.1 ∧
      after.localMove = (r.source.moves r.frame.turn)[r.index.val+1] := by
  let after : Occurrence := ⟨ref,r.ref,r.source,r.frame,r.frame_eq,r.nonemptyWord,⟨r.index.val+1,more⟩,none,
    by simp only [Option.isSome_none,source,SourcePiece.choiceReached]⟩
  refine ⟨after,SourceGraph.serial r after rfl rfl rfl ?_,rfl,rfl,rfl,rfl,?_,rfl⟩
  · unfold ChoiceStep
    rw [choice_none word jm mu p col r source]
    exact Or.inl rfl
  · change (if h : r.index.val+1 = 0 then r.source.producer else
        ((r.source.moves r.frame.turn)[r.index.val+1-1]'(by omega)).1) = _
    rw [dif_neg (by omega)]
    simp only [Nat.add_sub_cancel]
    rfl

private theorem head_entry (p b : Bool) :
    ∃ en, (entsN p b).head? = some en ∧ en.c = (-1,1,1) ∧
      en.t = R5Lift1J.readerTileL false .lu ∧ en.ind = zm := by
  obtain ⟨en,hh,hc,ht⟩ := (allShapesN p b).head
  refine ⟨en,hh,hc,ht,?_⟩
  cases station : R5TdnStructJ.stationN p b with
  | nil => simp [R5TdnStructJ.entsN,station,R5Lift1J.annotate] at hh
  | cons m rest =>
    simp only [R5TdnStructJ.entsN,station,R5Lift1J.annotate,List.head?_cons,
      Option.some.injEq] at hh
    subst en
    change R5Lift1J.dirTo (R5Lift1J.P3 m.1) R5Lift1J.parentC = zm
    change R5Lift1J.P3 m.1 = (-1,1,1) at hc
    rw [hc]
    rfl

private theorem station_head (f : NativeFrame) (word : WordVersion) (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (col : Fin word.bits.length) :
    ((SourcePiece.tdmStation word jm mu p col).moves f.turn).head? = some
      (Position.translate (offset col.val) (pos (-1) 1 1),FrozenFrames.tile f.turn
        (R5Lift1J.relabel (R5StarTdmStationRef.spellM jm mu p false)
          (R5Lift1J.readerTileL false .lu))) := by
  rw [station_moves,List.head?_map]
  obtain ⟨en,hh,hc,ht,hi⟩ := head_entry p (word.bits[col.val]'col.isLt)
  rw [hh]
  have reader : R5Lift1J.relabel (R5StarTdmStationRef.spellM jm mu p (word.bits[col.val]'col.isLt))
      (R5Lift1J.readerTileL false .lu) =
      R5Lift1J.relabel (R5StarTdmStationRef.spellM jm mu p false) (R5Lift1J.readerTileL false .lu) := by
    funext d
    rcases d with ⟨axis,sign⟩
    fin_cases axis <;> cases sign <;> rfl
  simp only [Option.map_some,hc,R5StarTdmStationRef.strTileM,ht,reader]
  rfl

private theorem station_last (word : WordVersion) (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .tdmStation word jm mu p col)
    (last : r.index.val+1 = (r.source.moves r.frame.turn).length) :
    r.localMove = (Position.translate (offset col.val) (pos 31 1 0),
      FrozenFrames.tile r.frame.turn (TdmStructuralForkFamily.forkTile jm mu p)) := by
  have endpoint : ((r.source.moves r.frame.turn)).getLast? = some
      (Position.translate (offset col.val) (pos 31 1 0),
        FrozenFrames.tile r.frame.turn (TdmStructuralForkFamily.forkTile jm mu p)) := by
    rw [source]
    simp only [SourcePiece.moves,shiftMoves,List.getLast?_map]
    rw [R5StarArmParents.tdm_station_last]
    simp only [plainTile_eq]
    rw [columnOrigin,R5StarFupLinks.stationOrigin_pos rfl col.isLt]
    rfl
  rw [List.getLast?_eq_getElem?,show (r.source.moves r.frame.turn).length-1=r.index.val by omega,
    List.getElem?_eq_getElem r.index.isLt,Option.some.injEq] at endpoint
  exact endpoint

private theorem next_target (word : WordVersion) (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .tdmStation word jm mu p col) (ref : EntryRef)
    (last : r.index.val+1 = (r.source.moves r.frame.turn).length)
    (more : col.val+1 < word.bits.length) :
    ∃ after : Occurrence, SourceGraph r after ∧ after.ref = ref ∧
      after.parent = r.ref ∧ after.choice = none ∧ after.frame = r.frame ∧
      after.predecessorLocal = r.localMove.1 ∧ after.localMove =
        (Position.translate (offset col.val) (pos 31 1 1),FrozenFrames.tile r.frame.turn
          (R5Lift1J.relabel (R5StarTdmStationRef.spellM jm mu p false)
            (R5Lift1J.readerTileL false .lu))) := by
  let next : Fin word.bits.length := ⟨col.val+1,more⟩
  have nonempty : 0 < ((SourcePiece.tdmStation word jm mu p next).moves r.frame.turn).length := by
    have h := station_head r.frame word jm mu p next
    cases xs : ((SourcePiece.tdmStation word jm mu p next).moves r.frame.turn) with
    | nil => simp [xs] at h
    | cons a rest => simp
  let after : Occurrence := ⟨ref,r.ref,.tdmStation word jm mu p next,r.frame,by trivial,
    by simpa only [source,SourcePiece.context] using r.nonemptyWord,⟨0,nonempty⟩,none,rfl⟩
  refine ⟨after,SourceGraph.join r after
    (source ▸ PieceJoin.tdmNext word jm mu p col next rfl) rfl last rfl
    (by unfold JoinChoice; rw [source]; exact (choice_none word jm mu p col r source).symm),rfl,rfl,rfl,
    rfl,?_,?_⟩
  · rw [station_last word jm mu p col r source last]
    change Position.translate (columnOrigin word.bits.length next.val) (pos (-1) 1 0) = _
    rw [columnOrigin,R5StarFupLinks.stationOrigin_pos rfl next.isLt]
    funext axis
    fin_cases axis <;> simp [offset,Position.translate,pos,next] <;> ring
  · have first := station_head r.frame word jm mu p next
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem nonempty,Option.some.injEq] at first
    change ((SourcePiece.tdmStation word jm mu p next).moves r.frame.turn)[0] = _
    rw [first]
    apply Prod.ext
    · funext axis
      fin_cases axis <;> simp [offset,Position.translate,pos,next] <;> ring
    · rfl

private theorem route_spell (jm : TdmStructuralCore.Pass) (mu p : Bool) :
    tdmRouteSpell jm mu p = R5StarTdmRouteRef.spellTM jm mu p := by
  funext l
  induction l with
  | shear l n ih => simp only [tdmRouteSpell,R5StarTdmRouteRef.spellTM,ih]
  | _ => rfl

private theorem reset_target (word : WordVersion) (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .tdmStation word jm mu p col) (ref : EntryRef)
    (last : r.index.val+1 = (r.source.moves r.frame.turn).length)
    (terminal : col.val+1 = word.bits.length) :
    ∃ after : Occurrence, SourceGraph r after ∧ after.ref = ref ∧
      after.parent = r.ref ∧ after.choice = none ∧ after.frame = r.frame ∧
      after.predecessorLocal = r.localMove.1 ∧ after.localMove =
        (Position.translate (offset col.val) (pos 31 2 0),FrozenFrames.tile r.frame.turn
          (R5StarTdmRouteRef.rTileM jm mu p (R5TdnRouteJ.headE R5TdnRouteJ.eT))) := by
  let piece := SourcePiece.tdmRoute word jm mu p
  have first : (piece.moves r.frame.turn).head? = some
      (Position.translate (offset col.val) (pos 31 2 0),FrozenFrames.tile r.frame.turn
        (R5StarTdmRouteRef.rTileM jm mu p (R5TdnRouteJ.headE R5TdnRouteJ.eT))) := by
    simp only [piece,SourcePiece.moves,List.head?_map]
    rw [R5StarTdmTdnParents.routeBody_head,route_spell]
    simp only [Option.map_some,R5StarTdmRouteRef.rTileM,plainTile_eq]
    apply congrArg some
    apply Prod.ext
    · funext axis
      fin_cases axis <;> simp [R5TdnRouteJ.sh32,R5OutBtermLiftJ.P,offset,Position.translate,pos] <;> omega
    · rfl
  have nonempty : 0 < (piece.moves r.frame.turn).length := by
    cases xs : piece.moves r.frame.turn with
    | nil => simp [xs] at first
    | cons a rest => simp
  let after : Occurrence := ⟨ref,r.ref,piece,r.frame,by trivial,
    by simpa only [source,SourcePiece.context,piece] using r.nonemptyWord,⟨0,nonempty⟩,none,rfl⟩
  refine ⟨after,SourceGraph.join r after
    (source ▸ PieceJoin.tdmReset word jm mu p col terminal) rfl last rfl
    (by unfold JoinChoice; rw [source]; exact (choice_none word jm mu p col r source).symm),rfl,rfl,rfl,
    rfl,?_,?_⟩
  · rw [station_last word jm mu p col r source last]
    change Position.translate (columnOrigin word.bits.length (word.bits.length-1)) (pos 31 1 0) = _
    have eq : word.bits.length-1=col.val := by omega
    rw [eq,columnOrigin,R5StarFupLinks.stationOrigin_pos rfl col.isLt]
    rfl
  · change (piece.moves r.frame.turn)[0] = _
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem nonempty,Option.some.injEq] at first
    exact first


variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

private theorem guard_blocked (word : WordVersion) (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (col : Fin word.bits.length) (r : Occurrence)
    (source : r.source = .tdmStation word jm mu p col) (q : Pt)
    (member : q ∈ [readGuardC (word.bits[col.val]'col.isLt),
      exitGuardC (decide (col.val+1 = word.bits.length))]) :
    r.frame.place (Position.translate (offset col.val) (P q)) ∈
      (AuthSource.outgoing r : AuthSource code hcode hseed).Blk := by
  unfold AuthSource.Blk
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  simp only [stage,source,SourcePiece.context,Option.elim_some,needs]
  have read : (⟨.read col.val (word.bits[col.val]'col.isLt),r.frame.place
      (Position.translate (columnOrigin word.bits.length col.val)
        (DelayStructuralPassDriver.readGuard (word.bits[col.val]'col.isLt)))⟩ : Need) ∈
      strip word r.frame := by
    unfold strip
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    exact ⟨col,List.mem_finRange _,by simp⟩
  have stop : (⟨.exit col.val (decide (col.val+1 = word.bits.length)),r.frame.place
      (Position.translate (columnOrigin word.bits.length col.val)
        (DelayStructuralPassDriver.exitGuard (decide (col.val+1 = word.bits.length))))⟩ : Need) ∈
      strip word r.frame := by
    unfold strip
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    exact ⟨col,List.mem_finRange _,by simp⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · refine List.mem_map.mpr ⟨_,read,?_⟩
    rw [columnOrigin,R5StarFupLinks.stationOrigin_pos rfl col.isLt]
    cases word.bits[col.val] <;> rfl
  · refine List.mem_map.mpr ⟨_,stop,?_⟩
    rw [columnOrigin,R5StarFupLinks.stationOrigin_pos rfl col.isLt]
    cases decide (col.val+1 = word.bits.length) <;> rfl

/-- The checked source step is used at the original index. Non-forward
faces are excluded by the actual predecessor or literal read/exit needs;
receiver ownership supplies the entire original next physical tile. -/
theorem raw_tdm_station_node (T : Tower raw N) (c : history.NonseedOccurrence)
    (hc : history.rank c = N) (a : history.NonseedOccurrence)
    (ha : history.rank a < history.rank c)
    (parent : (raw.parent c).atom.ref = .birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source = .outgoing r)
    (word : WordVersion) (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (col : Fin word.bits.length) (source : r.source = .tdmStation word jm mu p col) :
    ∃ after : Occurrence, SourceSuccessor r after ∧
      after.ref = .birth (history.rank c) ∧ after.parent = r.ref ∧ after.choice = none ∧
      ((history.placement c).position,(history.placement c).tile) = (after.position,after.tile) := by
  obtain ⟨position,stock,positive,fresh⟩ := R5StarInteriorLift.birth_contact T c hc a ha parent
  rw [registered] at position positive fresh
  let b := word.bits[col.val]'col.isLt
  let xs := entsN p b
  have bound : r.index.val < xs.length := lt_of_lt_of_eq r.index.isLt (station_length word jm mu p col r source)
  let en := xs[r.index.val]'bound
  have member : en ∈ entsN p b := List.getElem_mem bound
  have move : r.localMove = renderEntry r.frame word jm mu p col en := station_move word jm mu p col r source
  have tile : r.tile = FrozenFrames.tile r.frame.turn
      (R5StarTdmStationRef.strTileM jm mu p b en) := congrArg Prod.snd move
  let e := (raw.parent c).direction.opposite
  let d := (OwnedFrame.turnJ r.frame.turn).symm e
  have de : OwnedFrame.turnJ r.frame.turn d = e := Equiv.apply_symm_apply _ _
  have direction : r.frame.direction d = e := by exact de
  change (history.placement c).position = nbr r.position e at position
  change 0 < bondStrength R5Platform.glue.interactionLaw r.tile (history.placement c).tile e at positive
  have placed : (history.placement c).position = r.frame.place
      (Position.translate (offset col.val) (nbr (P en.c) d)) := by
    rw [position]
    change nbr (r.frame.place r.localMove.1) e = _
    rw [move,←direction]
    change nbr (r.frame.place (Position.translate (offset col.val) (P en.c)))
      (OwnedFrame.turnJ r.frame.turn d) = _
    rw [R5StarKeyedReturnContact.place_nbr,route_nbr_translate]
  have selected := checked_at p b (decide (col.val+1=word.bits.length)) R5Lift1J.parentC xs
    ((allShapesN p b).ck _) r.index.val en (List.getElem?_eq_getElem bound)
  have choose (out : Direction 3) (nextC : Pt) (lab : LL)
      (checked : stepOK [readGuardC b,exitGuardC (decide (col.val+1=word.bits.length))]
        (previous R5Lift1J.parentC xs r.index.val) en out nextC lab = true) :
      d = out ∧ mv en.c out = nextC ∧ en.t out = some lab := by
    simp only [stepOK,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,ne_eq,List.all_eq_true] at checked
    obtain ⟨⟨⟨nextCell,parentFace⟩,notInput⟩,all⟩ := checked
    have alternatives := all d (R5OutBtermLiftJ.mem_dirs d)
    simp only [Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,bne_iff_ne,ne_eq,
      Option.isNone_iff_eq_none,List.contains_cons,List.contains_nil,Bool.or_false] at alternatives
    refine ⟨?_,nextCell,parentFace⟩
    rcases alternatives with ((forward | ⟨input,back⟩) | ⟨notInput,blank⟩) | guarded
    · exact forward
    · apply False.elim
      apply fresh
      have same : (history.placement c).position = r.predecessorPosition := by
        rw [placed,R5OutBtermLiftJ.nbr_P,back]
        change _ = r.frame.place r.predecessorLocal
        rw [predecessor word jm mu p col r source]
      rw [same]
      exact List.mem_cons_self
    · obtain ⟨label,parentFace,_⟩ := R5StarOrientationProjection.positive_faces _ _ _ positive
      rw [tile,←de,FrozenFrames.tile_apply] at parentFace
      simp only [R5StarTdmStationRef.strTileM,R5Lift1J.relabel,
        Equiv.symm_apply_apply,blank,Option.map_none] at parentFace
      cases parentFace
    · apply False.elim
      apply fresh
      rw [placed,R5OutBtermLiftJ.nbr_P]
      apply guard_blocked word jm mu p col r source
      simpa only [b,List.mem_cons,List.not_mem_nil,or_false] using guarded
  have receiving (out : Direction 3) (lab : LL) (forward : d=out)
      (face : en.t out = some lab) :
      (history.placement c).tile (R5StarTrvStationOrient.rot r.frame.turn out.opposite) =
        some (FrozenFrames.label r.frame.turn (R5StarTdmStationRef.spellM jm mu p b lab)) := by
    obtain ⟨label,parentFace,childFace⟩ := R5StarOrientationProjection.positive_faces _ _ _ positive
    rw [tile,←de,forward,FrozenFrames.tile_apply] at parentFace
    simp only [R5StarTdmStationRef.strTileM,R5Lift1J.relabel,
      Equiv.symm_apply_apply,face,Option.map_some] at parentFace
    have labels := Option.some.inj parentFace
    rw [←labels] at childFace
    change (history.placement c).tile
      (OwnedFrame.turnJ r.frame.turn out.opposite) = _
    rw [OwnedFrame.turnJ_opp,←forward,de]
    exact childFace
  have moves : r.source.moves r.frame.turn = xs.map (fun x => renderEntry r.frame word jm mu p col x) := by
    rw [source,station_moves]
    rfl
  have target : ∃ after : Occurrence, SourceGraph r after ∧
      after.ref = .birth (history.rank c) ∧ after.parent = r.ref ∧ after.choice = none ∧
      after.frame = r.frame ∧ after.predecessorLocal = r.localMove.1 ∧
      after.localMove = (Position.translate (offset col.val) (nbr (P en.c) d),(history.placement c).tile) := by
    rcases selected with ⟨next,get,checked⟩ | ⟨get,checked⟩
    · obtain ⟨nextBound,nextEq⟩ := List.getElem?_eq_some_iff.mp get
      have nextMember : next ∈ entsN p b := List.mem_of_getElem? get
      obtain ⟨forward,cell,face⟩ := choose next.ind.opposite next.c (inLab next) checked
      have receives := receiving _ _ forward face
      rw [Direction.opposite_opposite,←R5StarTdmLabelDir.spellGM_tag jm mu 0 p b (inLab next)] at receives
      have whole := NativeReceiver.star_station _ stock jm mu p b next nextMember r.frame.turn receives
      have more : r.index.val+1 < (r.source.moves r.frame.turn).length :=
        lt_of_lt_of_eq nextBound (station_length word jm mu p col r source).symm
      obtain ⟨after,graph,href,hparent,hnone,afterFrame,pred,afterMove⟩ :=
        serial_target word jm mu p col r source (.birth (history.rank c)) more
      refine ⟨after,graph,href,hparent,hnone,afterFrame,pred,?_⟩
      have mapped := congrArg (fun ys : List StringMove => ys[r.index.val+1]?) moves
      simp only [List.getElem?_map,get,List.getElem?_eq_getElem more,
        Option.map_some,Option.some.injEq] at mapped
      rw [afterMove,mapped]
      change (Position.translate (offset col.val) (P next.c),
        FrozenFrames.tile r.frame.turn (R5StarTdmStationRef.strTileM jm mu p b next)) = _
      rw [whole,forward,R5OutBtermLiftJ.nbr_P,cell]
    · have noNext : xs.length ≤ r.index.val+1 := List.getElem?_eq_none_iff.mp get
      have last : r.index.val+1 = (r.source.moves r.frame.turn).length := by
        have eq : (r.source.moves r.frame.turn).length = xs.length :=
          station_length word jm mu p col r source
        have oldBound := r.index.isLt
        omega
      obtain ⟨forward,cell,face⟩ := choose _ _ _ checked
      by_cases terminal : col.val+1=word.bits.length
      · simp only [terminal,decide_true,exitDir,exitCell,exitLab,ite_true] at forward cell face
        have receives := receiving _ _ forward face
        rw [show yp.opposite = ym from rfl] at receives
        change (history.placement c).tile (R5StarTrvStationOrient.rot r.frame.turn ym) =
          some (FrozenFrames.label r.frame.turn
            (R5StarTdmLabelDir.spellGM jm mu (.rdr 0 p .reset))) at receives
        have whole := NativeReceiver.star_reset _ stock jm mu p r.frame.turn receives
        obtain ⟨after,graph,href,hparent,hnone,afterFrame,pred,afterMove⟩ :=
          reset_target word jm mu p col r source (.birth (history.rank c)) last terminal
        refine ⟨after,graph,href,hparent,hnone,afterFrame,pred,?_⟩
        rw [afterMove,whole,forward,R5OutBtermLiftJ.nbr_P,cell]
        rfl
      · simp only [terminal,decide_false,exitDir,exitCell,exitLab,ite_false] at forward cell face
        have more : col.val+1<word.bits.length := by have := col.isLt; omega
        obtain ⟨head,hh,hc,ht,hi⟩ := head_entry p false
        have headMember : head ∈ entsN p false := List.mem_of_head? hh
        have receives := receiving _ _ forward face
        have input : inLab head = .lo false 3 := by rw [inLab,hi,ht]; rfl
        have required : (history.placement c).tile (R5StarTrvStationOrient.rot r.frame.turn head.ind) =
            some (FrozenFrames.label r.frame.turn
              (R5StarTdmLabelDir.spellGM jm mu (R5TdnStructJ.tag 0 p false (inLab head)))) := by
          rw [hi,input,R5StarTdmLabelDir.spellGM_tag]
          exact receives
        have whole := NativeReceiver.star_station _ stock jm mu p false head headMember r.frame.turn required
        rw [R5StarTdmStationRef.strTileM,ht] at whole
        obtain ⟨after,graph,href,hparent,hnone,afterFrame,pred,afterMove⟩ :=
          next_target word jm mu p col r source (.birth (history.rank c)) last more
        refine ⟨after,graph,href,hparent,hnone,afterFrame,pred,?_⟩
        rw [afterMove,whole,forward,R5OutBtermLiftJ.nbr_P,cell]
        rfl
  obtain ⟨after,graph,href,hparent,hnone,afterFrame,pred,afterMove⟩ := target
  have childPosition : (history.placement c).position = after.position := by
    rw [placed]
    change _ = after.frame.place after.localMove.1
    rw [afterFrame,afterMove]
  have childTile : (history.placement c).tile = after.tile := (congrArg Prod.snd afterMove).symm
  have incoming : after.inputFace = e.opposite := by
    have reverse : nbr (Position.translate (offset col.val) (nbr (P en.c) d)) d.opposite =
        Position.translate (offset col.val) (P en.c) := by rw [route_nbr_translate,nbr_nbr_opposite]
    change after.frame.direction (PassDriverSelect.routeDirection after.localMove.1 after.predecessorLocal) = _
    rw [afterFrame,afterMove,pred,move]
    change r.frame.direction (PassDriverSelect.routeDirection
      (Position.translate (offset col.val) (nbr (P en.c) d))
      (Position.translate (offset col.val) (P en.c))) = _
    rw [R5StarOrientationSelectInput.routeDirection_eq_of_nbr _ _ _ reverse]
    change OwnedFrame.turnJ r.frame.turn d.opposite = _
    rw [OwnedFrame.turnJ_opp,de]
  have successor : SourceSuccessor r after := by
    refine ⟨graph,hparent,?_,?_,?_⟩
    · change r.frame.place r.localMove.1 = after.frame.place after.predecessorLocal
      rw [afterFrame,pred]
    · rw [incoming,←childPosition,position,nbr_nbr_opposite]
    · obtain ⟨label,parentFace,childFace⟩ := R5StarOrientationProjection.positive_faces _ _ _ positive
      refine ⟨label,?_,?_⟩
      · rw [incoming,←childTile]; exact childFace
      · rw [incoming,Direction.opposite_opposite]; exact parentFace
  exact ⟨after,successor,href,hparent,hnone,Prod.ext childPosition childTile⟩

/-- All original TDM station ordinals and columns, with the retained word,
pass, mode, parity, frame and source choice binding unchanged. -/
theorem raw_tdm_station_admitted (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c)
    (parent : (raw.parent c).atom.ref = .birth (history.rank a))
    (r : Occurrence) (registered : (prevOf T c hc a ha).source = .outgoing r)
    (word : WordVersion) (jm : TdmStructuralCore.Pass) (mu p : Bool)
    (col : Fin word.bits.length) (source : r.source = .tdmStation word jm mu p col) :
    Admitted raw c (prevOf T c hc) := by
  obtain ⟨after,successor,href,hparent,hnone,node⟩ :=
    raw_tdm_station_node T c hc a ha parent r registered word jm mu p col source
  have binding := (prevOf T c hc a ha).choice_bound
  rw [registered] at binding
  refine admit_birth raw c a ha (prevOf T c hc) parent (.outgoing after) node.symm
    (R5StarSeamLifts.outgoing_none_bound after c href hnone) trivial ?_ ?_ ?_
  · change after.parent = .birth (history.rank a)
    exact hparent.trans binding.1
  · rw [registered]
    exact AuthSourceEdge.outgoing r after successor
  · intro d hd
    cases hd

end
end SourceRoute

end Tile.Section4.Round3.R5StarTdmStationRegistration

#check @Tile.Section4.Round3.R5StarTdmStationRegistration.NativeReceiver.station_same
#check @Tile.Section4.Round3.R5StarTdmStationRegistration.NativeReceiver.trv_apart
#print axioms Tile.Section4.Round3.R5StarTdmStationRegistration.NativeReceiver.station_same
#print axioms Tile.Section4.Round3.R5StarTdmStationRegistration.NativeReceiver.trv_apart
#print axioms Tile.Section4.Round3.R5StarTdmStationRegistration.NativeReceiver.tdn_apart
#print axioms Tile.Section4.Round3.R5StarTdmStationRegistration.NativeReceiver.lft_apart
#check @Tile.Section4.Round3.R5StarTdmStationRegistration.NativeReceiver.star_station
#print axioms Tile.Section4.Round3.R5StarTdmStationRegistration.NativeReceiver.star_station
#check @Tile.Section4.Round3.R5StarTdmStationRegistration.NativeReceiver.star_reset
#print axioms Tile.Section4.Round3.R5StarTdmStationRegistration.NativeReceiver.star_component
#print axioms Tile.Section4.Round3.R5StarTdmStationRegistration.NativeReceiver.star_reset

#check @Tile.Section4.Round3.R5StarTdmStationRegistration.SourceRoute.raw_tdm_station_node
#check @Tile.Section4.Round3.R5StarTdmStationRegistration.SourceRoute.raw_tdm_station_admitted
#print axioms Tile.Section4.Round3.R5StarTdmStationRegistration.SourceRoute.raw_tdm_station_node
#print axioms Tile.Section4.Round3.R5StarTdmStationRegistration.SourceRoute.raw_tdm_station_admitted

#check @Tile.Section4.Round3.R5StarTdmStationRegistration.NativeReceiver.star_station
#print axioms Tile.Section4.Round3.R5StarTdmStationRegistration.NativeReceiver.star_station

#check @Tile.Section4.Round3.R5StarTdmStationRegistration.NativeReceiver.star_reset
#print axioms Tile.Section4.Round3.R5StarTdmStationRegistration.NativeReceiver.star_reset

#check @Tile.Section4.Round3.R5StarTdmStationRegistration.NativeReceiver.shared_input_shape
#print axioms Tile.Section4.Round3.R5StarTdmStationRegistration.NativeReceiver.shared_input_shape
