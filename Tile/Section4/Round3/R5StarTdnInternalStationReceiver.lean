/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarTdmStationRegistration
import Tile.Section4.Round3.R5StarFReceivingCompat
import Tile.Section4.Round3.R5InstalledTdn

/-!
CP61, TILE_RELATIVE_EXTENSION_LEAN_20261017.
Source pin 2e03d6067f6f31638651478071a1ea5a0f982d3c.
Natural-namespace helper candidate for integration into the
existing native TDN station registration module. Whole internal fibre candidate.
Uses the one visibility-only source export in VISIBILITY.diff. Integrate the
first seven shared helper declarations only once; do not import the separate
bounded subset alongside this standalone file. No native CHECK was run.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Section4.U4
open R5Lift1J (Ent LL inLab relabel inFace_some)
open R5TdnStructJ (GLab tag spellG spellN entsN allShapesN recv_in)
open R5StarTdnStationOrient (strTile strTile_eq)
open R5SpellFaithful3 (CanonN)

attribute [local irreducible] Inventory.stock Family.stock
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairLabels.oldStock

theorem input_canon (j : TdnStructuralCore.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b) :
    CanonN (tag j p b (inLab en)) = true := by
  apply R5StarTdnStationOrient.face_canon j p b en hen en.ind
  simp only [relabel, inFace_some ((allShapesN p b).ent en hen).1, Option.map_some]

theorem input_not_reset (p b : Bool) (en : Ent) (hen : en ∈ entsN p b) :
    inLab en ≠ .reset := by
  intro reset
  have admissible := ((allShapesN p b).ent en hen).1
  simp only [R5Lift1J.inOK, reset, R5Lift1J.isPriv, Bool.false_or,
    Bool.false_and, Bool.and_false] at admissible
  cases admissible

theorem station_same (j j' : TdnStructuralCore.Pass) (p b p' b' : Bool)
    (en en' : Ent) (hen : en ∈ entsN p b) (hen' : en' ∈ entsN p' b')
    (labels : spellN j p b (inLab en) = spellN j' p' b' (inLab en')) :
    strTile j p b en = strTile j' p' b' en' := by
  have tagged := R5SpellFaithful3.spellN_inj
    (tag j p b (inLab en)) (tag j' p' b' (inLab en'))
    (input_canon j p b en hen) (input_canon j' p' b' en' hen')
    (by simpa only [R5TdnStructJ.spellG_tag] using labels)
  have full := (recv_in j p b (allShapesN p b) en hen).1.symm.trans
    ((congrArg R5TdnStructJ.recvTile tagged).trans
      (recv_in j' p' b' (allShapesN p' b') en' hen').1)
  simpa only [← strTile_eq] using
    congrArg (relabel spellG) (Option.some.inj full)

theorem station_of_incoming_lo3 (j : TdnStructuralCore.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b)
    (incoming : spellN j p b (inLab en) = TdnStructuralCore.lo j p 3) :
    strTile j p b en =
      TdmStructuralNorth.tile2 zm (TdnStructuralCore.lo j p 3) xp
        (TdnStructuralStation.localLab j p "ln" [toString 0]) := by
  have tagged : tag j p b (inLab en) = .rdr j p (.lo false 3) :=
    R5SpellFaithful3.spellN_inj _ _ (input_canon j p b en hen) rfl
      (by rw [R5TdnStructJ.spellG_tag]; change spellN j p b (inLab en) = TdnStructuralCore.lo j p 3; exact incoming)
  have full := (recv_in j p b (allShapesN p b) en hen).1.symm.trans
    (congrArg R5TdnStructJ.recvTile tagged)
  have source : relabel (tag j p b) en.t =
      relabel (tag j p false) (R5Lift1J.readerTileL false .lu) := by
    apply Option.some.inj
    simpa only [R5TdnStructJ.recvTile, R5Lift1J.recvF, R5TdnStructJ.tagFor,
      if_true, Option.map_some] using full
  rw [strTile_eq, source, R5Lift1J.relabel_relabel, R5TdnStructJ.spellG_comp_tag]
  funext e
  simp only [relabel, R5Lift1J.readerTileL, TdmStructuralNorth.tile2]
  split_ifs <;> rfl

private def sourceContext : GLab → TdnStructuralCore.Pass × Bool
  | .rdr j p _ | .prv j p _ _ => (j,p)

private theorem sourceContext_tag (j : TdnStructuralCore.Pass) (p b : Bool) (l : LL) :
    sourceContext (tag j p b l) = (j,p) := by cases l <;> rfl

theorem internal_ne_lo3 (j : TdnStructuralCore.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b)
    (internal : spellN j p b (inLab en) ≠ TdnStructuralCore.lo j p 3)
    (j' : TdnStructuralCore.Pass) (p' : Bool) :
    spellN j p b (inLab en) ≠ TdnStructuralCore.lo j' p' 3 := by
  intro labels
  have tagged : tag j p b (inLab en) = .rdr j' p' (.lo false 3) :=
    R5SpellFaithful3.spellN_inj _ _ (input_canon j p b en hen) rfl
      (by rw [R5TdnStructJ.spellG_tag]; change spellN j p b (inLab en) = TdnStructuralCore.lo j' p' 3; exact labels)
  have contexts := congrArg sourceContext tagged
  rw [sourceContext_tag] at contexts
  change (j,p) = (j',p') at contexts
  obtain ⟨pass,parity⟩ := Prod.mk.inj contexts
  subst j'
  subst p'
  exact internal labels

theorem query_receives (j : TdnStructuralCore.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b) :
    R5StarTdnComponentOrient.RecvTdn (spellN j p b (inLab en)) en.ind := by
  exact Or.inl ⟨tag j p b (inLab en), input_canon j p b en hen,
    R5TdnStructJ.spellG_tag j p b (inLab en),
    (recv_in j p b (allShapesN p b) en hen).2⟩

theorem station_input (j : TdnStructuralCore.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b) (f : Fin 4) :
    FrozenFrames.tile f (strTile j p b en) (R5StarTrvStationOrient.rot f en.ind) =
      some (FrozenFrames.label f (spellN j p b (inLab en))) := by
  rw [FrozenFrames.tile_apply]
  simp only [R5StarTrvStationOrient.rot, Equiv.symm_apply_apply, strTile, relabel,
    inFace_some ((allShapesN p b).ent en hen).1, Option.map_some]

namespace StationNamespace

open OwnedCore OwnedFamHeads OwnedFamGroupA OwnedFamGroupB
  OwnedFamRet OwnedFamCbp
open P5TOwnForeign (drpStems q6dStems drp_grammar q6d_grammar)

/-- The original station constructor heads, refined only through the
source TDN state/key field.  Indices, bits, modes and remaining fields
stay symbolic; this is a spelling grammar, not a stock enumeration. -/
def heads : List String :=
  ["c43-r1-north[north17[base,lo[e,e:kTDN.",
   "c43-r1-north[north17[base,lo[o,o:kTDN.",
   "c43-r1-north[north17[base,ln[e,e:kTDN.",
   "c43-r1-north[north17[base,ln[o,o:kTDN.",
   "c43-r1-north[north17[base,bi[e,e:kTDN.",
   "c43-r1-north[north17[base,bi[o,o:kTDN.",
   "c43-r1-north[north17[base,cp[e,e:kTDN.",
   "c43-r1-north[north17[base,cp[o,o:kTDN.",
   "c43-r1-north[north17[base,branch[e,e:kTDN.",
   "c43-r1-north[north17[base,branch[o,o:kTDN.",
   "c43-r1-north[north17[base,q[e,e:kTDN.",
   "c43-r1-north[north17[base,q[o,o:kTDN.",
   "c43-r1-north[north17[base,d[e,e:kTDN.",
   "c43-r1-north[north17[base,d[o,o:kTDN.",
   "c43-r1-north[north17[base,sa[e,e:kTDN.",
   "c43-r1-north[north17[base,sa[o,o:kTDN.",
   "c43-r1-north[north17[base,store[e,e:kTDN.",
   "c43-r1-north[north17[base,store[o,o:kTDN.",
   "c43-r1-north[north17[base,np[e,e:kTDN.",
   "c43-r1-north[north17[base,np[o,o:kTDN.",
   "c43-r1-north[north17[base,even-jog[e,e:kTDN.",
   "c43-r1-north[north17[base,even-jog[o,o:kTDN.",
   "c43-r1-north[north17[base,even-drop[e,e:kTDN.",
   "c43-r1-north[north17[base,even-drop[o,o:kTDN.",
   "c43-r1-north[north17[base,odd-repair[e,e:kTDN.",
   "c43-r1-north[north17[base,odd-repair[o,o:kTDN.",
   "c43-r1-north[north17[base,return[e,e:kTDN.",
   "c43-r1-north[north17[base,return[o,o:kTDN.",
   "c43-r1-north[north17[bridge,e,e:kTDN.",
   "c43-r1-north[north17[bridge,o,o:kTDN.",
   "c43-r1-guide-in[e,TDN.",
   "c43-r1-guide-in[o,TDN.",
   "c43-r1-edge[guide,e,TDN.",
   "c43-r1-edge[guide,o,TDN.",
   "c43-r1-guide-fork[e,TDN.",
   "c43-r1-guide-fork[o,TDN.",
   "c43-r1-shear[tdn,"]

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
elab "tdn_sep_chars " p:term : tactic => do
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

theorem probe_sep : ∀ p ∈ P5TOwnClass.HP5, Sep p heads := by
  tdn_sep_chars P5TOwnClass.HP5

abbrev Ns (s : String) : Prop := HeadIn heads s

macro "tdn_station_stem" : tactic =>
  `(tactic| repeat (first
    | exact StemIn.lit (by decide)
    | apply StemIn.append))


theorem station_head (g : GLab) (canonical : CanonN g = true)
    (notReset : ∀ j p, g ≠ .rdr j p .reset) : StemIn heads (spellG g) := by
  cases g with
  | rdr j p l | prv j p b l =>
    cases l <;> (try cases ‹LiftLft1R5Spelling.GuidePort›)
    all_goals try exact (notReset _ _ rfl).elim
    all_goals try (simp only [CanonN, R5SpellFaithful2.privBase,
      R5Lift1J.isCur] at canonical; contradiction)
    all_goals
      cases p <;>
        dsimp only [spellG, spellN, R5TdnStructJ.spellBase,
          TdnStructuralCore.lo, TdnStructuralCore.northBase,
          TdnStructuralStation.localLab, TdnStructuralStation.transitionLab,
          TdnStructuralStation.transitionFields, TdnStructuralStation.baseLab,
          TdnStructuralStation.rawLab, TdnStructuralCore.stateName,
          TdnStructuralStation.bridgeLab, TdnStructuralStation.sa,
          TdnStructuralCore.parityName, TdnStructuralCore.passName,
          TdnStructuralCore.guideIn, TdnStructuralCore.guideEdge,
          TdnStructuralCore.guideFork, TdnStructuralCore.shearSpelling]
      all_goals
        try simp only [List.cons_append, List.nil_append, R5SpellFaithful.intercalate1,
          R5SpellFaithful.intercalate2, R5SpellFaithful.intercalate3,
          R5SpellFaithful.intercalate4, R5SpellFaithful3.intercalate5,
          R5SpellFaithful3.intercalate6, R5SpellFaithful3.intercalate7]
        try simp only [← String.append_assoc, String.reduceAppend]
        tdn_station_stem

theorem input_not_tagged_reset (j : TdnStructuralCore.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b) :
    ∀ j' p', tag j p b (inLab en) ≠ .rdr j' p' .reset := by
  intro j' p' equal
  have nr := input_not_reset p b en hen
  cases label : inLab en <;> simp_all [tag]

theorem query_head (j : TdnStructuralCore.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b) (f : Fin 4) :
    Ns (FrozenFrames.label f (spellN j p b (inLab en))) := by
  apply HeadIn.append
  apply HeadIn.of_stemIn
  simpa only [R5TdnStructJ.spellG_tag] using
    station_head _ (input_canon j p b en hen) (input_not_tagged_reset j p b en hen)

theorem query_ne_reset (j : TdnStructuralCore.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b) (rest : String) :
    spellN j p b (inLab en) ≠ "c43-r1-reset-start[" ++ rest := by
  intro equal
  have head : Ns (spellN j p b (inLab en)) := by
    simpa only [FrozenFrames.label_zero] using query_head j p b en hen 0
  exact not_headIn_of_sep (by decide : Sep "c43-r1-reset-start[" heads) (equal ▸ head)

/-- All catalogue schemas with an already checked separating grammar.
The two structural Q6 stock folds are handled from their actual sources. -/
theorem regular_free (fam : R5Inventory.Fam)
    (nonF : ∀ j, fam ≠ .f j)
    (notEven : ∀ j, fam ≠ .q6e j)
    (notZ : ∀ j, fam ≠ .z10b j) (notSeed : fam ≠ .seed) :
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
  | seed => exact (notSeed rfl).elim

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

macro "tdn_foreign_stem" : tactic =>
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
    dsimp only [LegStructuralSource.spell] <;> tdn_foreign_stem
private theorem root : Away Z10BStructuralSeed.privateRootGlue := by
  dsimp only [Z10BStructuralSeed.privateRootGlue]
  tdn_foreign_stem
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
  split_ifs <;> tdn_foreign_stem
private theorem dropBridge (g : String) (k : Nat) :
    Away (Q6StructuralDropSource.bridgeLabel g k) := by
  dsimp only [Q6StructuralDropSource.bridgeLabel]
  tdn_foreign_stem
private theorem oldLaunch : Away (DRPString.oldLaunch false) := by
  dsimp only [DRPString.oldLaunch]
  simp only [Bool.false_eq_true,↓reduceIte]
  exact Away.literal (by decide)
private theorem portLabel : Away DRPString.portLabel := by
  dsimp only [DRPString.portLabel]
  exact Away.literal (by decide)
private theorem dropPrivate (g : String) : Away ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  tdn_foreign_stem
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
  · dsimp only [Q6StructuralWorkingReset.namespaceReset]; tdn_foreign_stem
  · dsimp only [Q6StructuralWorkingReset.resetEntry]; tdn_foreign_stem
  · dsimp only [Q6StructuralWorkingReset.returnEntry]; tdn_foreign_stem
private theorem returning (p : Q6StructuralReturn.Port) : Away (Q6StructuralReturn.spell p) := by
  cases p <;> dsimp only [Q6StructuralReturn.spell,Q6StructuralReturn.lab] <;> tdn_foreign_stem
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
    tdn_foreign_stem

private theorem core (t : PhysicalTile 3 String) (ht : t ∈ Z10BStructuralCore.coreFamily.stock)
    (e : Direction 3) (l : String) (hl : t e = some l) : Away l := by
  rw [Z10BStructuralCore.coreFamily] at ht
  simp only [Family.stock_union,Finset.mem_union] at ht
  rcases ht with ht | ht | ht | ht | ht | ht
  · obtain ⟨s,b,q,a,ha,rfl⟩ := (Q6StructuralOddFamily.mem_stringFamily_stock_iff t).mp ht
    obtain ⟨g,hg,rfl⟩ := Option.map_eq_some_iff.mp hl
    exact Away.of_head (by tdn_sep_chars OwnedZ10B.oddHeads : ∀ p ∈ OwnedZ10B.oddHeads, Sep p heads)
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


end StationNamespace

/-! These are generic source-string arguments. Numeric and bit-list fields
remain arbitrary; no state/stock array is reduced. -/
namespace SourceAlphabet

def NoT (s : String) : Prop := 'T' ∉ s.toList
private instance (s : String) : Decidable (NoT s) :=
  inferInstanceAs (Decidable ('T' ∉ s.toList))

private theorem noT_append {a b : String} (ha : NoT a) (hb : NoT b) : NoT (a ++ b) := by
  simpa only [NoT, String.toList_append, List.mem_append, not_or] using And.intro ha hb

private theorem noT_ite (P : Prop) [Decidable P] {a b : String}
    (ha : NoT a) (hb : NoT b) : NoT (if P then a else b) := by
  split_ifs <;> assumption

theorem noT_nat (n : Nat) : NoT (toString n) := by
  intro h
  have digit := R5SpellFaithful.digits_isDigit n 'T' (by simpa using h)
  exact (by decide : ('T' : Char).isDigit ≠ true) digit

theorem noT_bits (bs : List Bool) : NoT (Q6StructuralState.bitsCode bs) := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    cases b <;> exact noT_append (by decide) ih

open Lean Elab Tactic Meta in
elab "tdn_noT_step" : tactic => do
  let target ← getMainTarget
  let source := target.consumeMData.appArg!
  let tac ←
    if source.isAppOfArity ``HAppend.hAppend 6 || source.isAppOf ``String.append then
      `(tactic| apply noT_append)
    else if source.isAppOf ``ToString.toString then `(tactic| exact noT_nat _)
    else if source.isAppOf ``ite then `(tactic| apply noT_ite)
    else if let .lit (.strVal _) := source.consumeMData then
      `(tactic| (unfold NoT; decide))
    else if source.isAppOf ``Q6StructuralState.bitsCode then `(tactic| exact $(mkIdent `Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.noT_bits) _)
    else if source.isAppOf ``Q6StructuralState.sourceName then `(tactic| exact $(mkIdent `Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.q6_name) _)
    else if source.isAppOf ``Q6StructuralProbeState.sourceName then `(tactic| exact $(mkIdent `Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.probe_name) _)
    else if source.isAppOf ``Q6StructuralSpelling.paritySpell then `(tactic| exact $(mkIdent `Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.q6_parity) _)
    else if source.isAppOf ``Q6StructuralSpelling.bitSpell then `(tactic| exact $(mkIdent `Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.q6_bit) _)
    else if source.isAppOf ``Q6StructuralSpelling.stateSpell then `(tactic| exact $(mkIdent `Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.q6_state) _ _)
    else if source.isAppOf ``Q6StructuralSpelling.transitionSpell then `(tactic| exact $(mkIdent `Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.q6_transition) _)
    else if source.isAppOf ``Q6StructuralSpelling.storeEdgeSpell then `(tactic| exact $(mkIdent `Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.q6_store) _)
    else if source.isAppOf ``Q6StructuralSpelling.northPortSpell then `(tactic| exact $(mkIdent `Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.q6_north) _)
    else if source.isAppOf ``Q6StructuralSpelling.guidePortSpell then `(tactic| exact $(mkIdent `Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.q6_guide) _ _ _)
    else if source.isAppOf ``Q6StructuralSpelling.resetKeySpell then `(tactic| exact $(mkIdent `Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.q6_reset) _)
    else if source.isAppOf ``Q6StructuralProbeReader.paritySpell then `(tactic| exact $(mkIdent `Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.probe_parity) _)
    else if source.isAppOf ``Q6StructuralProbeReader.bitSpell then `(tactic| exact $(mkIdent `Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.probe_bit) _)
    else if source.isAppOf ``Q6StructuralProbeReader.stateSpell then `(tactic| exact $(mkIdent `Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.probe_state) _ _)
    else if source.isAppOf ``Q6StructuralProbeReader.transitionSpell then `(tactic| exact $(mkIdent `Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.probe_transition) _)
    else if source.isAppOf ``Q6StructuralProbeReader.northPortSpell then `(tactic| exact $(mkIdent `Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.probe_north) _)
    else if source.isAppOf ``Q6StructuralProbeReader.guidePortSpell then `(tactic| exact $(mkIdent `Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.probe_guide) _ _ _)
    else if source.isAppOf ``Q6StructuralProbeReader.resetKeySpell then `(tactic| exact $(mkIdent `Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.probe_reset) _)
    else throwError "original symbolic field needs a NoT theorem: {source}"
  evalTactic tac

theorem q6_name (s : Q6StructuralState.State) : NoT (Q6StructuralState.sourceName s) := by
  cases s <;> dsimp only [Q6StructuralState.sourceName] <;> repeat tdn_noT_step

theorem probe_name (s : Q6StructuralProbeState.State) :
    NoT (Q6StructuralProbeState.sourceName s) := by
  cases s <;> dsimp only [Q6StructuralProbeState.sourceName,
    Q6StructuralProbeState.boolCode] <;> repeat tdn_noT_step

private theorem q6_parity (p : Bool) : NoT (Q6StructuralSpelling.paritySpell p) := by
  cases p <;> decide
private theorem q6_bit (p : Bool) : NoT (Q6StructuralSpelling.bitSpell p) := by
  cases p <;> decide
private theorem q6_state (p : Bool) (s : Q6StructuralState.State) :
    NoT (Q6StructuralSpelling.stateSpell p s) := by
  exact noT_append (noT_append (q6_parity p) (by decide)) (q6_name s)
private theorem q6_transition (tr : Q6StructuralReader.Transition) :
    NoT (Q6StructuralSpelling.transitionSpell tr) := by
  dsimp only [Q6StructuralSpelling.transitionSpell]
  repeat tdn_noT_step
private theorem q6_store (e : Q6StructuralReader.StoreEdge) :
    NoT (Q6StructuralSpelling.storeEdgeSpell e) := by cases e <;> decide

theorem q6_north (g : Q6StructuralReader.NorthPort) :
    NoT (Q6StructuralSpelling.northPortSpell g) := by
  cases g <;> dsimp only [Q6StructuralSpelling.northPortSpell,
    Q6StructuralSpelling.northBase]
  all_goals repeat tdn_noT_step

theorem q6_guide (p : Bool) (s : Q6StructuralState.State)
    (g : Q6StructuralReader.GuidePort) :
    NoT (Q6StructuralSpelling.guidePortSpell p s g) := by
  cases g <;> dsimp only [Q6StructuralSpelling.guidePortSpell]
  all_goals repeat tdn_noT_step

private theorem q6_reset (k : Q6StructuralReader.ResetKey) :
    NoT (Q6StructuralSpelling.resetKeySpell k) := by
  cases k <;> dsimp only [Q6StructuralSpelling.resetKeySpell]
  all_goals repeat tdn_noT_step

theorem q6_label (l : Q6StructuralReader.Label) : NoT (Q6StructuralSpelling.labelSpell l) := by
  induction l with
  | downDown l ih => exact noT_append (noT_append (by decide) ih) (by decide)
  | _ =>
    dsimp only [Q6StructuralSpelling.labelSpell]
    repeat tdn_noT_step

private theorem probe_parity (p : Bool) : NoT (Q6StructuralProbeReader.paritySpell p) := by
  cases p <;> decide
private theorem probe_bit (p : Bool) : NoT (Q6StructuralProbeReader.bitSpell p) := by
  cases p <;> decide
private theorem probe_state (p : Bool) (s : Q6StructuralProbeState.State) :
    NoT (Q6StructuralProbeReader.stateSpell p s) := by
  exact noT_append (noT_append (probe_parity p) (by decide)) (probe_name s)
private theorem probe_transition (tr : Q6StructuralProbeReader.Transition) :
    NoT (Q6StructuralProbeReader.transitionSpell tr) := by
  dsimp only [Q6StructuralProbeReader.transitionSpell]
  repeat tdn_noT_step

theorem probe_north (g : Q6StructuralProbeReader.NorthPort) :
    NoT (Q6StructuralProbeReader.northPortSpell g) := by
  cases g <;> dsimp only [Q6StructuralProbeReader.northPortSpell,
    Q6StructuralProbeReader.northBase]
  all_goals repeat tdn_noT_step
  all_goals cases ‹Q6StructuralProbeReader.StoreEdge› <;> decide

theorem probe_guide (p : Bool) (s : Q6StructuralProbeState.State)
    (g : Q6StructuralProbeReader.GuidePort) :
    NoT (Q6StructuralProbeReader.guidePortSpell p s g) := by
  cases g <;> dsimp only [Q6StructuralProbeReader.guidePortSpell]
  all_goals repeat tdn_noT_step

private theorem probe_reset (k : Q6StructuralProbeReader.ResetKey) :
    NoT (Q6StructuralProbeReader.resetKeySpell k) := by
  cases k <;> dsimp only [Q6StructuralProbeReader.resetKeySpell]
  all_goals repeat tdn_noT_step

theorem probe_label (l : Q6StructuralProbeReader.Label) :
    NoT (Q6StructuralProbeReader.labelSpell l) := by
  cases l <;> dsimp only [Q6StructuralProbeReader.labelSpell]
  all_goals repeat tdn_noT_step

theorem even_label (l : Q6StructuralReader.Label) :
    NoT (Q6StructuralEvenStation.evenSpell l) := by
  cases l
  case backwriteIn => decide
  case backwriteResume => decide
  all_goals exact q6_label _

theorem even_edge (n : Nat) : NoT (Q6StructuralEvenStation.backwriteEdge n) :=
  noT_append (noT_append (by decide) (noT_nat n)) (by decide)

theorem even_piece (s : Q6StructuralState.State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (hm : (q,t) ∈ Q6StructuralEvenStation.stationPiece s b)
    (e : Direction 3) (l : String) (hl : t e = some l) : NoT l := by
  simp only [Q6StructuralEvenStation.stationPiece, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨⟨q0,t0⟩,_,he⟩ := List.mem_map.mp hm
    cases he
    obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp hl
    exact even_label a
  · obtain ⟨i,_,he⟩ := List.mem_map.mp (Q6eTypedEven.mem_ite_nil hm)
    cases he
    exact Q6eTypedEven.detour_cases NoT
      (even_label .backwriteIn) (even_label .backwriteResume) even_edge i e l hl
  · obtain ⟨⟨q0,t0⟩,_,he⟩ := List.mem_map.mp hm
    cases he
    obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp hl
    exact even_label a

theorem even_family (t : PhysicalTile 3 String)
    (ht : t ∈ Q6StructuralEvenStation.family.stock)
    (e : Direction 3) (l : String) (hl : t e = some l) : NoT l := by
  change t ∈ Q6StructuralEvenStation.recipe.family.stock at ht
  rw [Q6StructuralIndex.Recipe.family_stock, Q6StructuralIndex.Recipe.mem_stock_iff] at ht
  obtain ⟨i,rfl⟩ := ht
  let cell := (Q6StructuralEvenStation.stationPiece i.1.1 i.1.2)[i.2.val]
  have member : cell ∈ Q6StructuralEvenStation.stationPiece i.1.1 i.1.2 :=
    List.getElem_mem i.2.isLt
  exact even_piece i.1.1 i.1.2 cell.1 cell.2 member e l hl

theorem probe_station (t : PhysicalTile 3 String)
    (ht : t ∈ Z10BStructuralProbe.stationFamily.stock)
    (e : Direction 3) (l : String) (hl : t e = some l) : NoT l := by
  obtain ⟨i,rfl⟩ := Family.mem_stock.mp ht
  change Z10BStructuralProbe.repair
    (Q6StructuralProbeReader.physicalSpell (Q6StructuralProbeFamily.stationFamily.gen i)) e =
      some l at hl
  rcases Q6eTypedProbe.repair_face _ _ _ hl with plain | ⟨a,plain,rfl⟩
  · obtain ⟨g,_,rfl⟩ := Option.map_eq_some_iff.mp plain
    exact probe_label g
  · obtain ⟨g,_,rfl⟩ := Option.map_eq_some_iff.mp plain
    exact noT_append (probe_label g) (by decide)

theorem probe_reset_port (g : Q6StructuralProbeResetLN.Port) :
    NoT (Q6StructuralProbeResetLN.spell g) := by
  cases g with
  | launch p => exact probe_label _
  | edge p ph n =>
    cases ph <;> dsimp only [Q6StructuralProbeResetLN.spell,
      Q6StructuralProbeResetLN.phaseStem]
    all_goals repeat tdn_noT_step
  | _ =>
    dsimp only [Q6StructuralProbeResetLN.spell]
    repeat tdn_noT_step

theorem probe_reset_family (t : PhysicalTile 3 String)
    (ht : t ∈ Z10BStructuralProbe.resetFamily.stock)
    (e : Direction 3) (l : String) (hl : t e = some l) : NoT l := by
  obtain ⟨r,_,rfl⟩ := (Z10BStructuralProbe.mem_reset_stock t).mp ht
  change (Q6StructuralProbeResetLN.typedFaces r e).map Q6StructuralProbeResetLN.spell =
    some l at hl
  obtain ⟨g,_,rfl⟩ := Option.map_eq_some_iff.mp hl
  exact probe_reset_port g

theorem seal_port (g : Q6StructuralSealLN.Port) :
    NoT (R5Q6Lo3Q6EStructural.sealSpell g) := by
  cases g with
  | launch => exact probe_label _
  | edge ph n =>
    change NoT ("c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," ++
      Q6StructuralSealLN.phaseName ph ++ "," ++ toString n ++ "]]")
    have phase : NoT (Q6StructuralSealLN.phaseName ph) := by cases ph <;> decide
    repeat (first | assumption | tdn_noT_step)
  | _ => decide

theorem seal_family (t : PhysicalTile 3 String)
    (ht : t ∈ R5Q6Lo3Q6EStructural.sealFamily.stock)
    (e : Direction 3) (l : String) (hl : t e = some l) : NoT l := by
  obtain ⟨r,rfl⟩ := Family.mem_stock.mp ht
  change (R5Q6Lo3Q6EStructural.sealTypedFaces r e).map R5Q6Lo3Q6EStructural.sealSpell =
    some l at hl
  obtain ⟨g,_,rfl⟩ := Option.map_eq_some_iff.mp hl
  exact seal_port g

theorem q6e_base (t : PhysicalTile 3 String)
    (ht : t ∈ R5Q6Lo3Q6EStructural.sourceBase.stock)
    (e : Direction 3) (l : String) (hl : t e = some l) : NoT l := by
  rcases (Q6eTypedFamily.mem_base_stock t).mp ht with ht | ht | ht | ht
  · exact even_family t ht e l hl
  · exact seal_family t ht e l hl
  · exact probe_station t ht e l hl
  · exact probe_reset_family t ht e l hl

theorem frame {s : String} (h : NoT s) (f : Fin 4) : NoT (FrozenFrames.label f s) := by
  apply noT_append h
  dsimp only [FrozenFrames.suffix]
  split_ifs
  · decide
  · exact noT_append (by decide) (noT_nat f.val)

theorem q6e_family (f : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (R5Q6Lo3Q6EStructural.sourceFamily f).stock)
    (e : Direction 3) (l : String) (hl : t e = some l) : NoT l := by
  obtain ⟨i,rfl⟩ := Family.mem_stock.mp ht
  obtain ⟨a,ha,d,x,hx,rfl⟩ := Q6ESourceLabels.family_face f i e l hl
  exact frame (q6e_base a ha d x hx) f

end SourceAlphabet

private theorem tdn_pass_hasT (j : TdnStructuralCore.Pass) :
    'T' ∈ (TdnStructuralCore.passName j).toList := by
  dsimp only [TdnStructuralCore.passName]
  rw [String.toList_append, List.mem_append]
  exact Or.inl (by decide)

private theorem tdn_state_hasT (j : TdnStructuralCore.Pass) (p : Bool) :
    'T' ∈ (TdnStructuralCore.stateName j p).toList := by
  dsimp only [TdnStructuralCore.stateName]
  simp only [String.toList_append, List.mem_append, tdn_pass_hasT, or_true]

private theorem ordinary_hasT (g : GLab) (canonical : CanonN g = true)
    (ordinary : R5SpellFaithful3.NSN g = true)
    (notReset : ∀ j p, g ≠ .rdr j p .reset) : 'T' ∈ (spellG g).toList := by
  cases g with
  | rdr j p l | prv j p b l =>
    cases l <;> (try cases ‹LiftLft1R5Spelling.GuidePort›)
    all_goals try exact (notReset _ _ rfl).elim
    all_goals try (simp only [R5SpellFaithful3.NSN] at ordinary; contradiction)
    all_goals try (simp only [CanonN, R5SpellFaithful2.privBase,
      R5Lift1J.isCur] at canonical; contradiction)
    all_goals
      dsimp only [spellG, spellN, R5TdnStructJ.spellBase,
        TdnStructuralCore.lo, TdnStructuralCore.northBase,
        TdnStructuralStation.localLab, TdnStructuralStation.transitionLab,
        TdnStructuralStation.transitionFields, TdnStructuralStation.baseLab,
        TdnStructuralStation.rawLab, TdnStructuralStation.bridgeLab,
        TdnStructuralStation.sa, TdnStructuralCore.guideIn,
        TdnStructuralCore.guideEdge, TdnStructuralCore.guideFork]
      simp only [List.cons_append, List.nil_append, R5SpellFaithful.intercalate1,
        R5SpellFaithful.intercalate2, R5SpellFaithful.intercalate3,
        R5SpellFaithful.intercalate4, R5SpellFaithful3.intercalate5,
        R5SpellFaithful3.intercalate6, R5SpellFaithful3.intercalate7,
        String.toList_append, List.mem_append, tdn_pass_hasT, tdn_state_hasT,
        or_true, true_or]

theorem canonical_hasT (g : GLab) (canonical : CanonN g = true)
    (notReset : ∀ j p, g ≠ .rdr j p .reset) : 'T' ∈ (spellG g).toList := by
  cases ordinary : R5SpellFaithful3.NSN g with
  | true => exact ordinary_hasT g canonical ordinary notReset
  | false =>
    obtain ⟨j,p,b,l,n,rfl⟩ := R5SpellFaithful3.shearN_form ordinary
    have base : CanonN (.prv j p b l) = true ∧
        R5SpellFaithful3.NSN (.prv j p b l) = true := by
      cases l <;> simp_all [CanonN, R5SpellFaithful2.privBase, R5SpellFaithful3.NSN]
    have ht := ordinary_hasT (.prv j p b l) base.1 base.2 (by intro j' p' h; cases h)
    change 'T' ∈ (TdnStructuralCore.shearSpelling (spellN j p b l) n).toList
    change 'T' ∈ (spellN j p b l).toList at ht
    dsimp only [TdnStructuralCore.shearSpelling]
    simp only [String.toList_append, List.mem_append, ht, or_true, true_or]

theorem query_hasT (j : TdnStructuralCore.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b) (f : Fin 4) :
    'T' ∈ (FrozenFrames.label f (spellN j p b (inLab en))).toList := by
  have ht := canonical_hasT _ (input_canon j p b en hen)
    (StationNamespace.input_not_tagged_reset j p b en hen)
  rw [R5TdnStructJ.spellG_tag] at ht
  rw [FrozenFrames.label, String.toList_append, List.mem_append]
  exact Or.inl ht

theorem seed_face_ne (t : PhysicalTile 3 String)
    (ht : t ∈ (R5Inventory.r5Inventory.family .seed).stock)
    (j : TdnStructuralCore.Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b)
    (internal : spellN j p b (inLab en) ≠ TdnStructuralCore.lo j p 3)
    (f : Fin 4) (e : Direction 3) :
    t e ≠ some (FrozenFrames.label f (spellN j p b (inLab en))) := by
  intro face
  obtain ⟨i,rfl⟩ := Family.mem_stock.mp ht
  have allowed := R5LabelOwnershipR1Seed.installed_sound i e _ face
  let P : String → Prop := fun l => l ≠ FrozenFrames.label f (spellN j p b (inLab en))
  have reject {head : String} (sep : OwnedCore.Sep head StationNamespace.heads)
      (rest : String) : P (head ++ rest) := by
    intro equal
    exact OwnedCore.not_headIn_of_sep sep
      (equal.symm ▸ StationNamespace.query_head j p b en hen f)
  have bond (k : Nat) (l : String) (h : FamilySeed.bond k = some l) : P l := by
    simp only [FamilySeed.bond, Option.some.injEq] at h
    subst l
    exact reject (by decide) _
  have drp (rest : String) : P (FamilySeed.launch ++ rest) := by
    exact reject (by decide) _
  have launch : P FamilySeed.launch := by simpa only [String.append_empty] using drp ""
  have normalized (a : String) (ha : P a) : P (FamilySeed.normalize a) := by
    unfold FamilySeed.normalize
    split_ifs <;> first | exact launch | exact drp _ | exact ha
  have tile (a : Fin 6 → GluePort String) (ha : ∀ k l, a k = some l → P l)
      (d : Direction 3) (l : String) (h : FamilySeed.tile a d = some l) : P l := by
    unfold FamilySeed.tile at h
    split_ifs at h <;> exact ha _ _ h
  have lifted (a : PhysicalTile 3 String) (ha : ∀ d l, a d = some l → P l)
      (d : Direction 3) (l : String)
      (h : GlueLift.liftTile FamilySeed.normalize a d = some l) : P l := by
    rw [GlueLift.liftTile_apply] at h
    obtain ⟨a',ha',rfl⟩ := Option.map_eq_some_iff.mp h
    exact normalized a' (ha d a' ha')
  have tdnLaunch (r : Fin 4) : P (FrozenFrames.label r FamilySeedV7g.tdnLaunch) := by
    intro equal
    have literal : FamilySeedV7g.tdnLaunch = TdnStructuralCore.lo 11 false 3 := by decide
    have frames := R5StarTrvComponentOrient.frame_eq
      (R5StarTdnComponentOrient.recvTdn_safe _ zm
        (Or.inl ⟨.rdr 11 false (.lo false 3),rfl,literal.symm,rfl⟩))
      (R5StarTdnComponentOrient.recvTdn_safe _ en.ind (query_receives j p b en hen)) equal
    exact internal_ne_lo3 j p b en hen internal 11 false (frames.2.symm.trans literal)
  have root (parent : Fin 5) (mask : Fin 16) (l : String) (hl : P l)
      (d : Direction 3) (a : String)
      (h : FamilySeedV7g.rootAtLaunch parent mask l d = some a) : P a := by
    apply tile _ ?_ d a h
    intro k a ha
    split_ifs at ha <;> first | exact bond _ _ ha | (cases ha; exact hl)
  have result : P (FrozenFrames.label f (spellN j p b (inLab en))) := by
    rcases allowed with ⟨parent,mask,h⟩ | ⟨parent,mask,tag0,h⟩ | ⟨mask,h⟩ |
      ⟨i,h⟩ | ⟨i,h⟩
    · refine lifted _ (tile _ ?_) e _ h
      intro k l hl
      split_ifs at hl <;> first | exact bond _ _ hl | cases hl
    · refine lifted _ (tile _ ?_) e _ h
      intro k l hl
      split_ifs at hl <;> first
        | exact bond _ _ hl
        | (cases hl; exact drp _)
    · refine lifted _ (tile _ ?_) e _ h
      intro k l hl
      split_ifs at hl <;> first | exact bond _ _ hl | cases hl
    · unfold FamilySeedV7g.tdnRoot at h
      split_ifs at h
      · exact root _ _ _ (by simpa only [FrozenFrames.label_zero] using tdnLaunch 0) e _ h
      · exact root _ _ _ (tdnLaunch 2) e _ h
    · unfold FamilySeedV7g.oddRoot at h
      split_ifs at h
      · exact root _ _ _ (tdnLaunch 3) e _ h
      · exact root _ _ _ (tdnLaunch 1) e _ h
  exact result rfl

theorem nonF_face_ne (fam : R5Inventory.Fam) (nonF : ∀ r, fam ≠ .f r)
    (t : PhysicalTile 3 String) (ht : t ∈ (R5Inventory.r5Inventory.family fam).stock)
    (j : TdnStructuralCore.Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b)
    (internal : spellN j p b (inLab en) ≠ TdnStructuralCore.lo j p 3)
    (f : Fin 4) (e : Direction 3) :
    t e ≠ some (FrozenFrames.label f (spellN j p b (inLab en))) := by
  intro face
  by_cases even : ∃ r, fam = .q6e r
  · obtain ⟨r,rfl⟩ := even
    exact SourceAlphabet.q6e_family r t ht e _ face (query_hasT j p b en hen f)
  by_cases z : ∃ r, fam = .z10b r
  · obtain ⟨r,rfl⟩ := z
    exact StationNamespace.Z10B.installed r t ht e _ face
      (StationNamespace.query_head j p b en hen f)
  by_cases seed : fam = .seed
  · subst fam
    exact seed_face_ne t ht j p b en hen internal f e face
  exact StationNamespace.regular_free fam nonF
    (by intro r h; exact even ⟨r,h⟩) (by intro r h; exact z ⟨r,h⟩) seed
    t ht e _ face (StationNamespace.query_head j p b en hen f)

/-! The following one call uses only the visibility change in VISIBILITY.diff;
the checked parser's body and type are unchanged. -/
theorem internal_ne_route (j : TdnStructuralCore.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b)
    (internal : spellN j p b (inLab en) ≠ TdnStructuralCore.lo j p 3)
    (jr : TdnStructuralCore.Pass) (pr : Bool) (er : R5TdnRouteJ.EntR)
    (her : er ∈ R5TdnRouteJ.allE) :
    spellN j p b (inLab en) ≠ R5TdnRouteJ.spellT jr pr (R5TdnRouteJ.inLabR er) := by
  intro labels
  have global : spellG (tag j p b (inLab en)) =
      R5TdnRouteJ.spellT jr pr (R5TdnRouteJ.inLabR er) := by
    simpa only [R5TdnStructJ.spellG_tag] using labels
  rcases R5StarTdmStationRegistration.NativeReceiver.shared_input_shape _
      (input_canon j p b en hen) jr pr _
      (R5StarTdnRouteOrient.inLab_shallow er her) global with
    ⟨j',p',reset,_⟩ | ⟨j',p',n,shape,launch⟩
  · exact StationNamespace.input_not_tagged_reset j p b en hen j' p' reset
  · rw [launch] at labels
    change spellN j p b (inLab en) = TdnStructuralCore.nextLaunch jr pr at labels
    dsimp only [TdnStructuralCore.nextLaunch] at labels
    split at labels
    · exact internal_ne_lo3 j p b en hen internal _ _ labels
    · rw [← R5TdnStructJ.spellG_tag j p b (inLab en), shape] at labels
      exact R5StarTdnComponentOrient.lo_ne_q6 j' p' n _ labels

theorem component_station_internal (t : PhysicalTile 3 String)
    (ht : t ∈ FamilyF0TdnStructural.componentFamily.stock)
    (j : TdnStructuralCore.Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b)
    (internal : spellN j p b (inLab en) ≠ TdnStructuralCore.lo j p 3)
    (f r : Fin 4)
    (face : FrozenFrames.tile r t (R5StarTrvStationOrient.rot f en.ind) =
      some (FrozenFrames.label f (spellN j p b (inLab en)))) :
    FrozenFrames.tile r t = FrozenFrames.tile f (strTile j p b en) := by
  have alternatives :
      (∃ j' p' b' e, e ∈ entsN p' b' ∧ t = strTile j' p' b' e) ∨
      (∃ jr pr e, e ∈ R5TdnRouteJ.allE ∧ t = R5StarTdnRouteOrient.rTile jr pr e) := by
    rw [FamilyF0TdnStructural.component_stock] at ht
    simp only [Finset.mem_union] at ht
    rcases ht with ((hs | hg) | hf) | hr
    · exact Or.inl (R5StarTdnStationOrient.mem_station_cases t (Or.inl hs))
    · exact Or.inl (R5StarTdnStationOrient.mem_station_cases t (Or.inr (Or.inl hg)))
    · exact Or.inl (R5StarTdnStationOrient.mem_station_cases t (Or.inr (Or.inr hf)))
    · exact Or.inr (R5StarTdnRouteOrient.mem_route_cases t hr)
  rcases alternatives with ⟨j',p',b',e,he,rfl⟩ | ⟨jr,pr,e,he,rfl⟩
  · obtain ⟨frames,_,actual⟩ := R5StarTdmStationRegistration.NativeReceiver.input_from_query
      R5StarTdnComponentOrient.recvTdn_functional R5StarTdnComponentOrient.recvTdn_safe
      (R5StarFOrientCore.mono (fun _ _ h => Or.inl h)
        (R5StarTdnStationOrient.station_oriented j' p' b' e he))
      _ _ (query_receives j p b en hen) f r face
    subst r
    change (e.t e.ind).map (spellN j' p' b') = _ at actual
    rw [inFace_some ((allShapesN p' b').ent e he).1,
      Option.map_some, Option.some.injEq] at actual
    exact congrArg (FrozenFrames.tile f)
      (station_same j' j p' b' p b e en he hen actual)
  · obtain ⟨_,_,actual⟩ := R5StarTdmStationRegistration.NativeReceiver.input_from_query
      R5StarTdnComponentOrient.recvTdn_functional R5StarTdnComponentOrient.recvTdn_safe
      (R5StarFOrientCore.mono (fun _ _ h => Or.inr h)
        (R5StarTdnRouteOrient.route_oriented jr pr e he))
      _ _ (query_receives j p b en hen) f r face
    change (e.t e.ind).map (R5TdnRouteJ.spellT jr pr) = _ at actual
    rw [R5TdnRouteJ.inFaceR e (R5TdnRouteJ.faces_all e he).1,
      Option.map_some, Option.some.injEq] at actual
    exact (internal_ne_route j p b en hen internal jr pr e he actual.symm).elim

/-! ## The actual foreign F receiving fibres -/

open R5StarTdmStationRegistration.NativeReceiver (received_face plain_component_stock)

private theorem unpaintChars_fixed (xs : List Char)
    (noL : 'L' ∉ xs) (noV : 'V' ∉ xs) (noMode : '~' ∉ xs) :
    R5StarLftCopyGrammar.unpaintChars xs = xs := by
  revert noL noV noMode
  induction xs with
  | nil => intro _ _ _; rw [R5StarLftCopyGrammar.unpaintChars.eq_def]
  | cons c cs ih =>
    intro noL noV noMode
    have cL : c ≠ 'L' := by intro h; subst c; exact noL (List.mem_cons_self ..)
    have cMode : c ≠ '~' := by intro h; subst c; exact noMode (List.mem_cons_self ..)
    have tailL : 'L' ∉ cs := fun h => noL (List.mem_cons_of_mem _ h)
    have tailV : 'V' ∉ cs := fun h => noV (List.mem_cons_of_mem _ h)
    have tailMode : '~' ∉ cs := fun h => noMode (List.mem_cons_of_mem _ h)
    have fixed := ih tailL tailV tailMode
    rw [R5StarLftCopyGrammar.unpaintChars.eq_def]
    simp only [if_neg cL]
    by_cases cT : c = 'T'
    · subst c
      simp only [show ('T' : Char) ≠ 'L' by decide, if_false, if_true]
      split
      · exact (tailV (List.mem_cons_of_mem _ (List.mem_cons_self ..))).elim
      · exact (tailV (List.mem_cons_of_mem _ (List.mem_cons_self ..))).elim
      · exact congrArg (List.cons 'T') fixed
    · simp only [if_neg cT, if_neg cMode, fixed]

private theorem query_unpaint (j : TdnStructuralCore.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b) :
    R5StarLftCopyGrammar.unpaint (spellN j p b (inLab en)) =
      spellN j p b (inLab en) := by
  have query := query_receives j p b en hen
  have clean := R5StarFReceivingCompat.recvTdn_avoids query
  unfold R5StarLftCopyGrammar.unpaint
  rw [unpaintChars_fixed _ clean.1 clean.2 (R5StarTdmCrossOrient.tdn_no_tilde query)]
  exact String.ofList_toList

private theorem reset_association (par token : String) :
    "c43-r1-reset-start[" ++ par ++ "," ++ token ++ "]" =
      "c43-r1-reset-start[" ++ (par ++ "," ++ token ++ "]") := by
  simp only [String.append_assoc]

private theorem lft_receiver_ne (j : TdnStructuralCore.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b) (d : Direction 3) :
    ¬ R5StarLftCopyGrammar.RecvLft (spellN j p b (inLab en)) d := by
  intro receiving
  have old := receiving.elim R5StarLftCopyGrammar.recvLift_unpaint
    R5StarLftCopyGrammar.recvCopy_unpaint
  rw [query_unpaint j p b en hen] at old
  have clean := (R5StarFReceivingCompat.recvTdn_avoids (query_receives j p b en hen)).1
  rcases old with ⟨g,hg,labels,_⟩ | ⟨q,k,l,hl,labels,_⟩
  · rcases R5StarFReceivingCompat.lft_station_marker g hg with marker | ⟨_,q,s,reset⟩
    · exact clean (labels ▸ marker)
    · apply StationNamespace.query_ne_reset j p b en hen
        (LiftLft1R5Spelling.paritySpell q ++ "," ++ LiftLft1R5Spelling.resetTokenSpell s ++ "]")
      exact labels.symm.trans (reset.trans
        (reset_association (LiftLft1R5Spelling.paritySpell q)
          (LiftLft1R5Spelling.resetTokenSpell s)))
  · exact clean (labels ▸ R5StarFReceivingCompat.lft_route_hasL q k l hl)

private theorem lft_apart (t : PhysicalTile 3 String)
    (ht : t ∈ LiftCopyR5Family.lftFamily.stock)
    (j : TdnStructuralCore.Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b)
    (f r : Fin 4) (e : Direction 3) :
    FrozenFrames.tile r t e ≠ some (FrozenFrames.label f (spellN j p b (inLab en))) := by
  intro face
  rw [FrozenFrames.tile_apply] at face
  obtain ⟨a,ha,labels⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨i,oriented,_⟩ := R5StarLftCopyGrammar.lftFamily_oriented t ht
  obtain ⟨d,receiving⟩ := received_face oriented _ a ha
  obtain ⟨_,equal⟩ := R5StarTrvComponentOrient.frame_eq
    (R5StarLftCopyGrammar.recvLft_safe a d receiving)
    (R5StarTdnComponentOrient.recvTdn_safe _ _ (query_receives j p b en hen)) labels
  subst a
  exact lft_receiver_ne j p b en hen d receiving

private theorem tdm_apart (t : PhysicalTile 3 String)
    (ht : t ∈ TdmStructuralPassFamily.componentFamily.stock)
    (j : TdnStructuralCore.Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b)
    (f r : Fin 4) (e : Direction 3) :
    FrozenFrames.tile r t e ≠ some (FrozenFrames.label f (spellN j p b (inLab en))) := by
  intro face
  rw [FrozenFrames.tile_apply] at face
  obtain ⟨a,ha,labels⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨i,oriented,_⟩ := R5StarTdmComponentOrient.tdm_oriented t ht
  obtain ⟨d,receiving⟩ := received_face oriented _ a ha
  obtain ⟨_,equal⟩ := R5StarTrvComponentOrient.frame_eq
    (R5StarTdmComponentOrient.recvTdm_safe a d receiving)
    (R5StarTdnComponentOrient.recvTdn_safe _ _ (query_receives j p b en hen)) labels
  subst a
  exact R5StarTdmCrossOrient.tdn_no_tilde (query_receives j p b en hen)
    (R5StarTdmCrossOrient.tdm_has_tilde receiving)

private theorem trv_launch_ne (j : TdnStructuralCore.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b)
    (internal : spellN j p b (inLab en) ≠ TdnStructuralCore.lo j p 3)
    (q : R5TravelJ.Parity) (k : TravelTrvR5Key.Key) :
    R5TravelJ.portSpell q k .launch ≠ spellN j p b (inLab en) := by
  intro labels
  have query := query_receives j p b en hen
  have receiving : R5StarTdnComponentOrient.RecvTdn (R5TravelJ.portSpell q k .launch) en.ind :=
    labels.symm ▸ query
  have clean := (R5StarFReceivingCompat.recvTdn_avoids receiving).2
  have ending := R5StarFReceivingCompat.tdn_north_endsBr receiving
    (R5StarTrvLabelDir.launch_c7 q k)
  cases k with
  | contD | nextD =>
    exact clean (R5StarFReceivingCompat.trv_north_hasV
      (.lo q.flip (TravelTrvR5Control.initial .D) 3))
  | contT | nextT =>
    exact clean (R5StarFReceivingCompat.trv_north_hasV
      (.lo q.flip (TravelTrvR5Control.initial .T) 3))
  | delayD => exact R5StarTrvLabelDir.delayLaunch_notBr q.flip .D ending
  | delayT => exact R5StarTrvLabelDir.delayLaunch_notBr q.flip .T ending
  | tdmD => exact R5StarTrvLabelDir.tdmLaunch_notBr q.flip .D ending
  | tdmT => exact R5StarTrvLabelDir.tdmLaunch_notBr q.flip .T ending
  | tdn0 =>
    apply internal_ne_lo3 j p b en hen internal 0 (R5TdnStructJ.parB q.flip)
    exact labels.symm.trans (R5TdnStructJ.trv_tdn_launch_struct q).1
  | tdn1 =>
    apply internal_ne_lo3 j p b en hen internal 3 (R5TdnStructJ.parB q.flip)
    exact labels.symm.trans (R5TdnStructJ.trv_tdn_launch_struct q).2.1
  | tdn3 =>
    apply internal_ne_lo3 j p b en hen internal 9 (R5TdnStructJ.parB q.flip)
    exact labels.symm.trans (R5TdnStructJ.trv_tdn_launch_struct q).2.2

private theorem trv_receiver_ne (j : TdnStructuralCore.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b)
    (internal : spellN j p b (inLab en) ≠ TdnStructuralCore.lo j p 3)
    (d : Direction 3) :
    ¬ R5StarTrvLabelDir.RecvDir (spellN j p b (inLab en)) d := by
  intro receiving
  have noV := (R5StarFReceivingCompat.recvTdn_avoids (query_receives j p b en hen)).2
  rcases receiving with ⟨g,hg,labels,_⟩ | ⟨q,k,port,labels,_⟩ | ⟨q,k,labels,_⟩
  · rcases R5StarTrvLabelDir.station_class g hg with
      ⟨north,equal⟩ | ⟨q,s,guide,equal⟩ | ⟨_,q,s,equal⟩
    · exact noV (labels ▸ equal.symm ▸ R5StarFReceivingCompat.trv_north_hasV north)
    · exact noV (labels ▸ equal.symm ▸ R5StarFReceivingCompat.trv_guide_hasV q s guide)
    · apply StationNamespace.query_ne_reset j p b en hen
        (TravelTrvR5Spelling.paritySpell q ++ "," ++ TravelTrvR5Spelling.resetTokenSpell s ++ "]")
      exact labels.symm.trans (equal.trans
        (reset_association (TravelTrvR5Spelling.paritySpell q)
          (TravelTrvR5Spelling.resetTokenSpell s)))
  · by_cases launch : port = .launch
    · subst port
      exact trv_launch_ne j p b en hen internal q k labels
    · obtain ⟨base,equal⟩ := R5StarTrvLabelDir.port_keyed q k port launch
      exact noV (labels ▸ equal.symm ▸ R5StarFReceivingCompat.trv_keyed_hasV k base)
  · apply noV
    rw [← labels]
    dsimp only [TravelTrvR5Route.resetStart]
    simp only [String.toList_append, List.mem_append,
      R5StarFReceivingCompat.trv_key_hasV, or_true, true_or]

private theorem trv_apart (t : PhysicalTile 3 String)
    (ht : t ∈ TravelTrvR5Family.trvFamily.stock)
    (j : TdnStructuralCore.Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b)
    (internal : spellN j p b (inLab en) ≠ TdnStructuralCore.lo j p 3)
    (f r : Fin 4) (e : Direction 3) :
    FrozenFrames.tile r t e ≠ some (FrozenFrames.label f (spellN j p b (inLab en))) := by
  intro face
  rw [FrozenFrames.tile_apply] at face
  obtain ⟨a,ha,labels⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨i,oriented,_⟩ := R5StarTrvComponentOrient.trv_oriented t ht
  obtain ⟨d,receiving⟩ := received_face oriented _ a ha
  obtain ⟨_,equal⟩ := R5StarTrvComponentOrient.frame_eq
    (R5StarTrvComponentOrient.recvDir_fs receiving)
    (R5StarTdnComponentOrient.recvTdn_safe _ _ (query_receives j p b en hen)) labels
  subst a
  exact trv_receiver_ne j p b en hen internal d receiving

namespace DelayFields

private theorem frame_no (c : Char) (hc : c ≠ '@' ∧ c ≠ 'F' ∧ c.isDigit ≠ true)
    (s : String) (hs : c ∉ s.toList) (f : Fin 4) :
    c ∉ (FrozenFrames.label f s).toList := by
  rw [FrozenFrames.label, String.toList_append]
  simp only [List.mem_append, not_or]
  refine ⟨hs,?_⟩
  dsimp only [FrozenFrames.suffix]
  split
  · simp
  · simp only [String.toList_append, List.mem_append, not_or]
    refine ⟨by simpa using And.intro hc.1 hc.2.1,?_⟩
    intro present
    exact hc.2.2 (R5SpellFaithful.digits_isDigit f.val c (by simpa using present))

private theorem boundary_frame (g : DelayStructuralCore.Label) (r : Fin 4) :
    DelayDepositRepairLabels.boundaryRendered g r =
      FrozenFrames.label ((FamilyF0DelayTagged.taggedSpell g).2 + r)
        (FamilyF0DelayTagged.taggedSpell g).1 := by
  dsimp only [DelayDepositRepairLabels.boundaryRendered,
    FrameAction.standard_rotLabel, FrameAction.tagAdd, Equiv.coe_fn_mk]
  dsimp only [FamilyF0DelayTagged.render, FrozenFrames.label, FrozenFrames.suffix]
  split_ifs <;> simp only [String.append_empty, String.append_assoc]

private theorem char_left {c : Char} {a : String} (h : c ∈ a.toList) (b : String) :
    c ∈ (a ++ b).toList := by
  rw [String.toList_append]
  exact List.mem_append_left _ h

private theorem char_right (a : String) {c : Char} {b : String} (h : c ∈ b.toList) :
    c ∈ (a ++ b).toList := by
  rw [String.toList_append]
  exact List.mem_append_right _ h

private theorem mode_marker (a b : String) : '~' ∈ (a ++ "]~" ++ b).toList :=
  char_left (char_right a (by decide)) b

private theorem keyed_marker (a b : String) : '~' ∈ (a ++ "~" ++ b).toList :=
  char_left (char_right a (by decide)) b

private theorem source_marker (g : DelayStructuralCore.Label) :
    '~' ∈ (FamilyF0DelayTagged.taggedSpell g).1.toList ∨
    'V' ∈ (FamilyF0DelayTagged.taggedSpell g).1.toList ∨
    (FamilyF0DelayTagged.taggedSpell g).1 = "UNUSED-EXCURSION-LABEL" := by
  cases g with
  | north mu port =>
    left
    simp [FamilyF0DelayTagged.taggedSpell, DelayStructuralSpelling.spell,
      DelayStructuralNorthSpelling.spell, String.toList_append]
  | guide mu p state port =>
    left
    cases port <;> dsimp only [FamilyF0DelayTagged.taggedSpell, DelayStructuralSpelling.spell,
      DelayStructuralNorthSpelling.guidePortSpell]
    all_goals exact mode_marker _ _
  | excursion => exact Or.inr (Or.inr rfl)
  | resetStart mu p token =>
    left
    dsimp only [FamilyF0DelayTagged.taggedSpell, DelayStructuralSpelling.spell,
      DelayStructuralNorthSpelling.resetStartSpell]
    exact mode_marker _ _
  | west g =>
    left
    dsimp only [FamilyF0DelayTagged.taggedSpell, DelayStructuralSpelling.spell,
      DelayStructuralWestSpelling.spell]
    exact keyed_marker _ _
  | route mu p k port =>
    left
    dsimp only [FamilyF0DelayTagged.taggedSpell, DelayStructuralSpelling.spell,
      DelayStructuralSpelling.routeSpell]
    exact keyed_marker _ _
  | gate mu p =>
    right; left
    dsimp only [FamilyF0DelayTagged.taggedSpell, FamilyF0DelayTagged.gateBase]
    apply char_left
    apply char_left
    exact char_right _ (by decide : 'V' ∈ (":kTRV.H" : String).toList)

/-- Exact renderer; the gate frame is one plus r, not a second rendering of @F1. -/
theorem boundary_ne (g : DelayStructuralCore.Label) (r : Fin 4)
    (j : TdnStructuralCore.Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b)
    (f : Fin 4) :
    DelayDepositRepairLabels.boundaryRendered g r ≠
      FrozenFrames.label f (spellN j p b (inLab en)) := by
  rw [boundary_frame]
  intro equal
  have query := query_receives j p b en hen
  rcases source_marker g with tilde | marker | unused
  · have absent := frame_no '~' (by decide) _ (R5StarTdmCrossOrient.tdn_no_tilde query) f
    apply absent
    rw [← equal, FrozenFrames.label, String.toList_append]
    exact List.mem_append_left _ tilde
  · have absent := frame_no 'V' (by decide) _ (R5StarFReceivingCompat.recvTdn_avoids query).2 f
    apply absent
    rw [← equal, FrozenFrames.label, String.toList_append]
    exact List.mem_append_left _ marker
  · rw [unused] at equal
    have head := StationNamespace.query_head j p b en hen f
    rw [← equal] at head
    apply OwnedCore.not_headIn_of_sep
      (by decide : OwnedCore.Sep "UNUSED-EXCURSION-LABEL" StationNamespace.heads)
    exact head

theorem component_ne (r : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (DelayDepositFBoundary.dlyComponent r).stock) (e : Direction 3)
    (j : TdnStructuralCore.Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b) (f : Fin 4) :
    t e ≠ some (FrozenFrames.label f (spellN j p b (inLab en))) := by
  obtain ⟨u,hu,rfl⟩ := (DelayDepositFBoundary.dlyComponent_mem r t).mp ht
  rw [DelayDepositFBoundary.dlyRenderedTile_face]
  intro equal
  obtain ⟨g,hg,hlabel⟩ := Option.map_eq_some_iff.mp equal
  exact boundary_ne g r j p b en hen f hlabel

end DelayFields

/-! ## Same-u inventory fold and the original internal full-tile endpoint -/

private theorem f_component (r : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ (FamilyF0Structural.family r).stock)
    (j : TdnStructuralCore.Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b)
    (internal : spellN j p b (inLab en) ≠ TdnStructuralCore.lo j p 3)
    (f : Fin 4)
    (face : u (R5StarTrvStationOrient.rot f en.ind) =
      some (FrozenFrames.label f (spellN j p b (inLab en)))) :
    ∃ t ∈ FamilyF0TdnStructural.componentFamily.stock, u = FrozenFrames.tile r t := by
  rw [DelayDepositOldBoundary.F_stock] at hu
  simp only [Finset.mem_union] at hu
  rcases hu with (((ht | ht) | ht) | ht) | ht
  · rw [DelayDepositTravelBoundary.component_stock] at ht
    obtain ⟨native,member,rfl⟩ := Finset.mem_image.mp ht
    exact (trv_apart native member j p b en hen internal f r _ face).elim
  · exact (DelayFields.component_ne r u ht _ j p b en hen f face).elim
  · change u ∈ (((LiftCopyR5Family.lftFamily.lift (FrameAction.tag0 String)).frame
      (FrameAction.standard String) r).lift FamilyF0TaggedCore.render).stock at ht
    rw [plain_component_stock] at ht
    obtain ⟨native,member,rfl⟩ := Finset.mem_image.mp ht
    exact (lft_apart native member j p b en hen f r _ face).elim
  · change u ∈ (((TdmStructuralPassFamily.componentFamily.lift (FrameAction.tag0 String)).frame
      (FrameAction.standard String) r).lift FamilyF0TaggedCore.render).stock at ht
    rw [plain_component_stock] at ht
    obtain ⟨native,member,rfl⟩ := Finset.mem_image.mp ht
    exact (tdm_apart native member j p b en hen f r _ face).elim
  · change u ∈ (((FamilyF0TdnStructural.componentFamily.lift (FrameAction.tag0 String)).frame
      (FrameAction.standard String) r).lift FamilyF0TaggedCore.render).stock at ht
    rw [plain_component_stock] at ht
    obtain ⟨native,member,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨native,member,rfl⟩

private theorem u0_component (u : PhysicalTile 3 String)
    (hu : u ∈ R5Inventory.r5Inventory.stock)
    (j : TdnStructuralCore.Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b)
    (internal : spellN j p b (inLab en) ≠ TdnStructuralCore.lo j p 3)
    (f : Fin 4)
    (face : u (R5StarTrvStationOrient.rot f en.ind) =
      some (FrozenFrames.label f (spellN j p b (inLab en)))) :
    ∃ r t, t ∈ FamilyF0TdnStructural.componentFamily.stock ∧ u = FrozenFrames.tile r t := by
  obtain ⟨fam,owned⟩ := (Inventory.mem_stock (I := R5Inventory.r5Inventory) (t := u)).mp hu
  rcases DelayDepositOldBoundary.nonF_or_F fam with nonF | ⟨r,rfl⟩
  · exact (nonF_face_ne fam (by intro r equal; cases equal; exact nonF)
      u owned j p b en hen internal f _ face).elim
  · obtain ⟨t,ht,equal⟩ := f_component r u owned j p b en hen internal f face
    exact ⟨r,t,ht,equal⟩

private theorem seam_station_ne (r : Fin 4) (q : Bool) (e : Direction 3)
    (j : TdnStructuralCore.Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b)
    (f : Fin 4) :
    P5SeamRepair.seamFork r q e ≠ some (FrozenFrames.label f (spellN j p b (inLab en))) := by
  intro face
  by_cases output : e = P5ForkReplacementDesign.outputDir r
  · subst e
    rw [P5SeamRepair.seamFork_output, Option.some.injEq] at face
    have separated := StationNamespace.Away.of_head StationNamespace.probe_sep
      (P5TOwnClass.seam_headIn (r+2) q)
    exact separated.outside (face.symm ▸ StationNamespace.query_head j p b en hen f)
  · rw [P5SeamRepair.seamFork_off_output r q e output] at face
    have old : P5ForkReplacementDesign.oldFork r q ∈
        (R5Inventory.r5Inventory.family (R5Inventory.Fam.z10b r)).stock := by
      change P5ForkReplacementDesign.oldFork r q ∈ (FrozenFrames.family r Z10BStructural.base).stock
      exact P5SeamRepair.oldFork_mem_framed_base r q
    exact StationNamespace.Z10B.installed r _ old e _ face
      (StationNamespace.query_head j p b en hen f)

private theorem u5_component (u : PhysicalTile 3 String)
    (hu : u ∈ P5SeamRepair.r5InventorySeam.stock)
    (j : TdnStructuralCore.Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b)
    (internal : spellN j p b (inLab en) ≠ TdnStructuralCore.lo j p 3)
    (f : Fin 4)
    (face : u (R5StarTrvStationOrient.rot f en.ind) =
      some (FrozenFrames.label f (spellN j p b (inLab en)))) :
    ∃ r t, t ∈ FamilyF0TdnStructural.componentFamily.stock ∧ u = FrozenFrames.tile r t := by
  rcases (P5SeamRepair.mem_r5InventorySeam_stock_iff u).mp hu with
    ⟨old,_⟩ | ⟨r,q,_,rfl⟩
  · exact u0_component u old j p b en hen internal f face
  · exact (seam_station_ne r q _ j p b en hen f face).elim

private theorem station_owned (j : TdnStructuralCore.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b) :
    strTile j p b en ∈ FamilyF0TdnStructural.componentFamily.stock := by
  apply R5InstalledTdn.tdn_srcStation_mem j p b (R5OutBtermLiftJ.P en.c,strTile j p b en)
  rw [R5TdnStructJ.srcStation_eq]
  have entry : (R5OutBtermLiftJ.P en.c,en.t) ∈ R5TdnStructJ.stationN p b := by
    rw [← R5TdnStructJ.entsN_map]
    exact List.mem_map_of_mem hen
  exact List.mem_map_of_mem entry

private theorem component_old (t : PhysicalTile 3 String)
    (ht : t ∈ FamilyF0TdnStructural.componentFamily.stock) (f : Fin 4) :
    FrozenFrames.tile f t ∈ DelayDepositRepairLabels.oldStock := by
  rw [DelayDepositRepairLabels.oldStock]
  apply Finset.mem_union_left
  apply (Inventory.mem_stock (I := R5Inventory.r5Inventory)).mpr
  refine ⟨R5Inventory.Fam.f f,?_⟩
  change FrozenFrames.tile f t ∈ (FamilyF0Structural.family f).stock
  rw [DelayDepositOldBoundary.F_stock]
  apply Finset.mem_union_right
  change FrozenFrames.tile f t ∈
    (((FamilyF0TdnStructural.componentFamily.lift (FrameAction.tag0 String)).frame
      (FrameAction.standard String) f).lift FamilyF0TaggedCore.render).stock
  rw [plain_component_stock]
  exact Finset.mem_image_of_mem _ ht

private theorem new_port_ne (a : DelayDepositRepairStock.Params) (r : Fin 4)
    (i : Fin (DelayDepositRepairStock.newPoints a).length) (e : Direction 3)
    (j : TdnStructuralCore.Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b)
    (f : Fin 4) :
    DelayDepositRepairStock.newTile a r i e ≠
      some (FrozenFrames.label f (spellN j p b (inLab en))) := by
  intro face
  rcases DelayDepositRepairInternal.newTile_boundary_or_fresh a r i e _ face with
    reset | ⟨n,fresh⟩ | ⟨d,l,_,_,boundary⟩
  · exact DelayFields.boundary_ne _ r j p b en hen f reset.2.2.symm
  · exact DelayDepositRepairLabels.freshRendered_ne_old_face
      (DelayDepositRepairStock.fields a n) r (FrozenFrames.tile f (strTile j p b en))
      (component_old _ (station_owned j p b en hen) f)
      (R5StarTrvStationOrient.rot f en.ind) _ (station_input j p b en hen f) fresh.symm
  · exact DelayFields.boundary_ne l r j p b en hen f boundary.symm

/-- The same complete physical tile at an original internal TDN receiving face.
All original parameters and source membership remain the exact public telescope. -/
theorem star_station_internal
    (j : TdnStructuralCore.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ R5TdnStructJ.entsN p b)
    (internal : R5TdnStructJ.spellN j p b (inLab en) ≠ TdnStructuralCore.lo j p 3)
    (f : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (face : u (R5StarTrvStationOrient.rot f en.ind) =
      some (FrozenFrames.label f (R5TdnStructJ.spellN j p b (inLab en)))) :
    u = FrozenFrames.tile f (R5StarTdnStationOrient.strTile j p b en) := by
  rcases (DelayDepositRepairStock.mem_star_iff u).mp hu with ⟨prior,_⟩ | new
  · obtain ⟨r,t,ht,rfl⟩ := u5_component u prior j p b en hen internal f face
    exact component_station_internal t ht j p b en hen internal f r face
  · obtain ⟨a,r,i,rfl⟩ := (DelayDepositRepairStock.mem_N_iff u).mp new
    exact (new_port_ne a r i _ j p b en hen f face).elim

end Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver

/-! Designated native validation requests; no output is claimed here. -/
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.input_canon
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.input_canon
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.input_not_reset
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.input_not_reset
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.station_same
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.station_same
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.station_of_incoming_lo3
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.station_of_incoming_lo3
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.internal_ne_lo3
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.internal_ne_lo3
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.query_receives
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.query_receives
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.station_input
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.station_input
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.StationNamespace.probe_sep
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.StationNamespace.probe_sep
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.StationNamespace.station_head
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.StationNamespace.station_head
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.StationNamespace.input_not_tagged_reset
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.StationNamespace.input_not_tagged_reset
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.StationNamespace.query_head
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.StationNamespace.query_head
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.StationNamespace.query_ne_reset
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.StationNamespace.query_ne_reset
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.StationNamespace.regular_free
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.StationNamespace.regular_free
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.StationNamespace.Z10B.installed
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.StationNamespace.Z10B.installed
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.noT_nat
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.noT_nat
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.noT_bits
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.noT_bits
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.q6_name
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.q6_name
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.probe_name
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.probe_name
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.q6_north
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.q6_north
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.q6_guide
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.q6_guide
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.q6_label
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.q6_label
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.probe_north
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.probe_north
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.probe_guide
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.probe_guide
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.probe_label
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.probe_label
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.even_label
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.even_label
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.even_edge
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.even_edge
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.even_piece
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.even_piece
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.even_family
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.even_family
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.probe_station
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.probe_station
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.probe_reset_port
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.probe_reset_port
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.probe_reset_family
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.probe_reset_family
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.seal_port
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.seal_port
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.seal_family
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.seal_family
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.q6e_base
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.q6e_base
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.frame
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.frame
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.q6e_family
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.SourceAlphabet.q6e_family
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.canonical_hasT
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.canonical_hasT
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.query_hasT
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.query_hasT
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.seed_face_ne
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.seed_face_ne
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.nonF_face_ne
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.nonF_face_ne
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.internal_ne_route
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.internal_ne_route
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.component_station_internal
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.component_station_internal
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.DelayFields.boundary_ne
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.DelayFields.boundary_ne
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.DelayFields.component_ne
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.DelayFields.component_ne
#check @Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.star_station_internal
#print axioms Tile.Section4.Round3.R5StarTdnStationRegistration.NativeReceiver.star_station_internal
