/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Tdm.StationRegistration
import Tile.Construction.Family.FReceivingCompat
import Tile.Construction.Family.InstalledTdn
import Tile.Construction.Passes.Delay.StemClash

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

namespace Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab relabel inFace_some)
open Tile.Construction.Passes.Tdn.StructJ (GLab tag spellG spellN entsN allShapesN recv_in)
open Tile.Construction.Passes.Tdn.StationOrient (strTile strTile_eq)
open Tile.Construction.Probe.SpellFaithful3 (CanonN)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

theorem input_canon (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b) :
    CanonN (tag j p b (inLab en)) = true := by
  apply Tile.Construction.Passes.Tdn.StationOrient.face_canon j p b en hen en.ind
  simp only [relabel, inFace_some ((allShapesN p b).ent en hen).1, Option.map_some]

theorem input_not_reset (p b : Bool) (en : Ent) (hen : en ∈ entsN p b) :
    inLab en ≠ .reset := by
  intro reset
  have admissible := ((allShapesN p b).ent en hen).1
  simp only [Tile.Construction.Passes.Lift.Lift1J.inOK, reset,
      Tile.Construction.Passes.Lift.Lift1J.isPriv, Bool.false_or,
    Bool.false_and, Bool.and_false] at admissible
  cases admissible

theorem station_same (j j' : Tile.Construction.Passes.Tdn.Core.Pass) (p b p' b' : Bool)
    (en en' : Ent) (hen : en ∈ entsN p b) (hen' : en' ∈ entsN p' b')
    (labels : spellN j p b (inLab en) = spellN j' p' b' (inLab en')) :
    strTile j p b en = strTile j' p' b' en' := by
  have tagged := Tile.Construction.Probe.SpellFaithful3.spellN_inj
    (tag j p b (inLab en)) (tag j' p' b' (inLab en'))
    (input_canon j p b en hen) (input_canon j' p' b' en' hen')
    (by simpa only [Tile.Construction.Passes.Tdn.StructJ.spellG_tag] using labels)
  have full := (recv_in j p b (allShapesN p b) en hen).1.symm.trans
    ((congrArg Tile.Construction.Passes.Tdn.StructJ.recvTile tagged).trans
      (recv_in j' p' b' (allShapesN p' b') en' hen').1)
  simpa only [← strTile_eq] using
    congrArg (relabel spellG) (Option.some.inj full)

theorem station_of_incoming_lo3 (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b)
    (incoming : spellN j p b (inLab en) = Tile.Construction.Passes.Tdn.Core.lo j p 3) :
    strTile j p b en =
      Tile.Construction.Passes.Tdm.North.tile2 zm (Tile.Construction.Passes.Tdn.Core.lo j p 3) xp
        (Tile.Construction.Passes.Tdn.Station.localLab j p "ln" [toString 0]) := by
  have tagged : tag j p b (inLab en) = .rdr j p (.lo false 3) :=
    Tile.Construction.Probe.SpellFaithful3.spellN_inj _ _ (input_canon j p b en hen) rfl
      (by rw [Tile.Construction.Passes.Tdn.StructJ.spellG_tag]; change spellN j p b (inLab en) =
              Tile.Construction.Passes.Tdn.Core.lo j p 3; exact incoming)
  have full := (recv_in j p b (allShapesN p b) en hen).1.symm.trans
    (congrArg Tile.Construction.Passes.Tdn.StructJ.recvTile tagged)
  have source : relabel (tag j p b) en.t =
      relabel (tag j p false) (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu) := by
    apply Option.some.inj
    simpa only [Tile.Construction.Passes.Tdn.StructJ.recvTile,
        Tile.Construction.Passes.Lift.Lift1J.recvF, Tile.Construction.Passes.Tdn.StructJ.tagFor,
      if_true, Option.map_some] using full
  rw [strTile_eq, source, Tile.Construction.Passes.Lift.Lift1J.relabel_relabel,
      Tile.Construction.Passes.Tdn.StructJ.spellG_comp_tag]
  funext e
  simp only [relabel, Tile.Construction.Passes.Lift.Lift1J.readerTileL,
      Tile.Construction.Passes.Tdm.North.tile2]
  split_ifs <;> rfl

private def sourceContext : GLab → Tile.Construction.Passes.Tdn.Core.Pass × Bool
  | .rdr j p _ | .prv j p _ _ => (j,p)

private theorem sourceContext_tag (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (l : LL) :
    sourceContext (tag j p b l) = (j,p) := by cases l <;> rfl

theorem internal_ne_lo3 (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b)
    (internal : spellN j p b (inLab en) ≠ Tile.Construction.Passes.Tdn.Core.lo j p 3)
    (j' : Tile.Construction.Passes.Tdn.Core.Pass) (p' : Bool) :
    spellN j p b (inLab en) ≠ Tile.Construction.Passes.Tdn.Core.lo j' p' 3 := by
  intro labels
  have tagged : tag j p b (inLab en) = .rdr j' p' (.lo false 3) :=
    Tile.Construction.Probe.SpellFaithful3.spellN_inj _ _ (input_canon j p b en hen) rfl
      (by rw [Tile.Construction.Passes.Tdn.StructJ.spellG_tag]; change spellN j p b (inLab en) =
              Tile.Construction.Passes.Tdn.Core.lo j' p' 3; exact labels)
  have contexts := congrArg sourceContext tagged
  rw [sourceContext_tag] at contexts
  change (j,p) = (j',p') at contexts
  obtain ⟨pass,parity⟩ := Prod.mk.inj contexts
  subst j'
  subst p'
  exact internal labels

theorem query_receives (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b) :
    Tile.Construction.Passes.Tdn.ComponentOrient.RecvTdn (spellN j p b (inLab en)) en.ind := by
  exact Or.inl ⟨tag j p b (inLab en), input_canon j p b en hen,
    Tile.Construction.Passes.Tdn.StructJ.spellG_tag j p b (inLab en),
    (recv_in j p b (allShapesN p b) en hen).2⟩

theorem station_input (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b) (f : Fin 4) :
    Tile.Construction.Frames.Frozen.tile f (strTile j p b en)
        (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) =
      some (Tile.Construction.Frames.Frozen.label f (spellN j p b (inLab en))) := by
  rw [Tile.Construction.Frames.Frozen.tile_apply]
  simp only [Tile.Construction.Travel.TrvStationOrient.rot, Equiv.symm_apply_apply, strTile,
      relabel,
    inFace_some ((allShapesN p b).ent en hen).1, Option.map_some]

namespace StationNamespace

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads
open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB
  Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp
open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems drp_grammar q6d_grammar)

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

/-- The heads by their grammar (`Tile.Construction.Passes.Tdm.StationHeadGrammar.heads`), as
character lists. -/
def headsL : List (List Char) := Tile.Construction.Passes.Tdm.StationHeadGrammar.heads "TDN" "tdn"
    false

theorem heads_toList : heads.map String.toList = headsL := by decide +kernel

open Tile.Construction.Passes.Tdm.StationHeadGrammar (SepL sep_of_sepL sepL_of_sep)

theorem probe_sep : ∀ p ∈ Tile.Construction.FrameZero.ProbeTailOwnClass.HP5, Sep p heads := by
  stem_sep

abbrev Ns (s : String) : Prop := HeadIn heads s

macro "tdn_station_stem" : tactic =>
  `(tactic| repeat (first
    | exact StemIn.lit (by decide)
    | apply StemIn.append))


theorem station_head (g : GLab) (canonical : CanonN g = true)
    (notReset : ∀ j p, g ≠ .rdr j p .reset) : StemIn heads (spellG g) := by
  cases g with
  | rdr j p l | prv j p b l =>
    cases l <;> (try cases ‹Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort›)
    all_goals try exact (notReset _ _ rfl).elim
    all_goals try (simp only [CanonN, Tile.Construction.Passes.Delay.SpellFaithful2.privBase,
      Tile.Construction.Passes.Lift.Lift1J.isCur] at canonical; contradiction)
    all_goals
      cases p <;>
        dsimp only [spellG, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase,
          Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
          Tile.Construction.Passes.Tdn.Station.localLab,
              Tile.Construction.Passes.Tdn.Station.transitionLab,
          Tile.Construction.Passes.Tdn.Station.transitionFields,
              Tile.Construction.Passes.Tdn.Station.baseLab,
          Tile.Construction.Passes.Tdn.Station.rawLab, Tile.Construction.Passes.Tdn.Core.stateName,
          Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
          Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.passName,
          Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
          Tile.Construction.Passes.Tdn.Core.guideFork,
              Tile.Construction.Passes.Tdn.Core.shearSpelling]
      all_goals
        try simp only
                [List.cons_append, List.nil_append,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
              Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
              Tile.Construction.Probe.SpellFaithful3.intercalate5,
          Tile.Construction.Probe.SpellFaithful3.intercalate6,
              Tile.Construction.Probe.SpellFaithful3.intercalate7]
        try simp only [← String.append_assoc, String.reduceAppend]
        tdn_station_stem

theorem input_not_tagged_reset (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b) :
    ∀ j' p', tag j p b (inLab en) ≠ .rdr j' p' .reset := by
  intro j' p' equal
  have nr := input_not_reset p b en hen
  cases label : inLab en <;> simp_all [tag]

theorem query_head (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b) (f : Fin 4) :
    Ns (Tile.Construction.Frames.Frozen.label f (spellN j p b (inLab en))) := by
  apply HeadIn.append
  apply HeadIn.of_stemIn
  simpa only [Tile.Construction.Passes.Tdn.StructJ.spellG_tag] using
    station_head _ (input_canon j p b en hen) (input_not_tagged_reset j p b en hen)

theorem query_ne_reset (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b) (rest : String) :
    spellN j p b (inLab en) ≠ "c43-r1-reset-start[" ++ rest := by
  intro equal
  have head : Ns (spellN j p b (inLab en)) := by
    simpa only [Tile.Construction.Frames.Frozen.label_zero] using query_head j p b en hen 0
  exact not_headIn_of_sep (by decide : Sep "c43-r1-reset-start[" heads) (equal ▸ head)

/-- All catalogue schemas with an already checked separating grammar.
The two structural Q6 stock folds are handled from their actual sources. -/
theorem regular_free (fam : Tile.Construction.Labels.Inventory.Fam)
    (nonF : ∀ j, fam ≠ .f j)
    (notEven : ∀ j, fam ≠ .q6e j)
    (notZ : ∀ j, fam ≠ .z10b j) (notSeed : fam ≠ .seed) :
    Free Ns (Tile.Construction.Labels.Inventory.r5Inventory.family fam) := by
  cases fam with
  | f j => exact (nonF j rfl).elim
  | q6e j => exact (notEven j rfl).elim
  | z10b j => exact (notZ j rfl).elim
  | bgate j => exact free_of_stemGrammar (bgate_grammar j) (by stem_sep)
  | bgateSide side j => exact free_of_stemGrammar (bgateSide_grammar side j) (by stem_sep)
  | cbp side => exact free_of_stemGrammar (cbp_grammar side) (by stem_sep)
  | cdprime j => exact free_of_stemGrammar (cdprime_grammar j) (by stem_sep)
  | drp j => exact free_of_stemGrammar (drp_grammar j) (by stem_sep)
  | fan side => exact free_of_stemGrammar (fan_grammar side) (by stem_sep)
  | fup side => exact free_of_stemGrammar (fup_grammar side) (by stem_sep)
  | leg j => exact free_of_stemGrammar (leg_grammar j) (by stem_sep)
  | originGate j => exact free_of_stemGrammar (originGate_grammar j) (by stem_sep)
  | originProbeRace j => exact free_of_stemGrammar (originProbeRace_grammar j) (by stem_sep)
  | originRetCd j => exact free_of_stemGrammar (originRetCd_grammar j) (by stem_sep)
  | originSeal j => exact free_of_stemGrammar (originSeal_grammar j) (by stem_sep)
  | q6d j => exact free_of_stemGrammar (q6d_grammar j) (by stem_sep)
  | q6eStitch j => exact free_of_stemGrammar (q6eStitch_grammar j) (by stem_sep)
  | race55 j => exact free_of_stemGrammar (race55_grammar j) (by stem_sep)
  | ret j => exact free_of_stemGrammar (ret_grammar j) (by stem_sep)
  | retSide side j => exact free_of_stemGrammar (retSide_grammar side j) (by stem_sep)
  | seed => exact (notSeed rfl).elim

/-- A checked separating literal stem, stable under the original renderer. -/
private def Away (l : String) : Prop := ∃ p rest, SepL headsL p ∧ l = p ++ rest

private theorem Away.literal {l : String} (h : SepL headsL l) : Away l :=
  ⟨l,"",h,(String.append_empty).symm⟩
private theorem Away.append {l : String} (h : Away l) (x : String) : Away (l ++ x) := by
  obtain ⟨p,rest,hp,rfl⟩ := h
  exact ⟨p,rest ++ x,hp,String.append_assoc⟩
private theorem Away.outside {l : String} (h : Away l) : ¬ Ns l := by
  obtain ⟨p,rest,hp,rfl⟩ := h
  exact not_headIn_of_sep (sep_of_sepL heads_toList hp)
private theorem Away.of_head {H : List String} {l : String}
    (sep : ∀ p ∈ H, Sep p heads) (h : HeadIn H l) : Away l := by
  obtain ⟨p,hp,hpre⟩ := h
  obtain ⟨tail,htail⟩ := hpre
  exact ⟨p,String.ofList tail,sepL_of_sep heads_toList (sep p hp),
    by apply String.toList_injective; simpa using htail.symm⟩

private abbrev FaceAway (F : Tile.Construction.Family.Family String) : Prop :=
    F.FaceLabelsIn (fun _ l => Away l)
private theorem faceAway_union {F G : Tile.Construction.Family.Family String} (hF : FaceAway F)
    (hG : FaceAway G) :
    FaceAway (F.union G) := by
  intro i e l h
  cases i with
  | inl i => exact hF i e l h
  | inr i => exact hG i e l h
private theorem faceAway_of_stock {F : Tile.Construction.Family.Family String}
    (h : ∀ t ∈ F.stock, ∀ e l, t e = some l → Away l) : FaceAway F := by
  intro i e l hl
  exact h _ (Tile.Construction.Family.Family.gen_mem_stock F i) e l hl

namespace Z10B

private theorem leg (l : Tile.Construction.Labels.LegSource.Label) :
    Away (Tile.Construction.Labels.LegSource.spell l) := by
  cases l <;> (try (rename_i b; cases b)) <;>
    dsimp only [Tile.Construction.Labels.LegSource.spell] <;>
    repeat (first | exact Away.literal (by decide) | apply Away.append)
private theorem root : Away Tile.Construction.FrameZero.Seed.privateRootGlue := by
  dsimp only [Tile.Construction.FrameZero.Seed.privateRootGlue]
  repeat (first | exact Away.literal (by decide) | apply Away.append)
private theorem seed : FaceAway Tile.Construction.FrameZero.Seed.family := by
  apply faceAway_of_stock
  intro t ht e l hl
  have fromLeg (r : Tile.Construction.Labels.LegSource.Role)
      (h : Tile.Construction.Labels.LegSource.tile r e = some l) : Away l := by
    obtain ⟨m,rfl⟩ := Tile.Construction.Labels.LegSource.tile_face r e _ h
    exact leg m
  rw [Tile.Construction.FrameZero.Seed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r,_,_,rfl⟩ := (Tile.Construction.FrameZero.Seed.mem_support_stock t).mp hs
    exact fromLeg r hl
  · rw [Tile.Construction.FrameZero.Seed.controllerFamily,
      Tile.Construction.Family.Family.stock_ofList] at hc
    simp only [List.mem_toFinset,List.mem_map] at hc
    obtain ⟨r,_,rfl⟩ := hc
    exact fromLeg r hl
  · rw [Tile.Construction.FrameZero.Seed.mem_predecessor_stock] at hp
    subst t
    rcases e with ⟨axis,sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.predecessorTile,
          Tile.Construction.Family.FamiliesSmall.mk,xm,xp,ym,yp,zm] at hl
    all_goals (subst hl; exact leg .predecessor)
  · rw [Tile.Construction.FrameZero.Seed.mem_root_stock] at hr
    subst t
    rcases e with ⟨axis,sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.rootTile,Tile.Construction.Family.FamiliesSmall.mk,xm,
          xp,ym,yp,zm] at hl
    all_goals (subst hl; exact root)

private theorem dropPrefix (g : String) : Away (Tile.Construction.Prefix.DropSource.prefixLabel
    "DRP7" g) := by
  unfold Tile.Construction.Prefix.DropSource.prefixLabel
  split_ifs <;> repeat (first | exact Away.literal (by decide) | apply Away.append)
private theorem dropBridge (g : String) (k : Nat) :
    Away (Tile.Construction.Prefix.DropSource.bridgeLabel g k) := by
  dsimp only [Tile.Construction.Prefix.DropSource.bridgeLabel]
  repeat (first | exact Away.literal (by decide) | apply Away.append)
private theorem oldLaunch : Away (Tile.Construction.Labels.DRPString.oldLaunch false) := by
  dsimp only [Tile.Construction.Labels.DRPString.oldLaunch]
  simp only [Bool.false_eq_true,↓reduceIte]
  exact Away.literal (by decide)
private theorem portLabel : Away Tile.Construction.Labels.DRPString.portLabel := by
  dsimp only [Tile.Construction.Labels.DRPString.portLabel]
  exact Away.literal (by decide)
private theorem dropPrivate (g : String) : Away ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  repeat (first | exact Away.literal (by decide) | apply Away.append)
private theorem dropOld : FaceAway Tile.Construction.FrameZero.Drop.oldFamily := by
  apply faceAway_of_stock
  intro t ht e l hl
  by_contra hn
  have hm := Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht,hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.old_fibre_empty_of_disjoint l e
    (fun g hg => hn (hg ▸ dropPrefix g))
    (fun g k hg => hn (hg ▸ dropBridge g k))
    (fun hg => hn (hg ▸ oldLaunch))] at hm
  exact Finset.notMem_empty _ hm
private theorem dropNew : FaceAway Tile.Construction.FrameZero.Drop.privateFamily := by
  apply faceAway_of_stock
  intro t ht e l hl
  by_contra hn
  have hm := Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht,hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.private_fibre_empty_of_disjoint l e
    (fun hg => hn (hg ▸ portLabel))
    (fun g hg => hn (hg ▸ dropPrivate g))] at hm
  exact Finset.notMem_empty _ hm
private theorem drop : FaceAway Tile.Construction.FrameZero.Drop.family :=
    faceAway_union dropOld dropNew

private theorem working (r : Tile.Construction.Prefix.WorkingReset.ResetRole) (e : Direction 3)
    (l : String) (hl : Tile.Construction.Prefix.WorkingReset.faces r e = some l) : Away l := by
  rcases Tile.Construction.Prefix.PeriodicReturnContact.wr_label_cases r e l hl with
      ⟨m,rfl⟩ | rfl | rfl
  · dsimp only [Tile.Construction.Prefix.WorkingReset.namespaceReset]
    repeat (first | exact Away.literal (by decide) | apply Away.append)
  · dsimp only [Tile.Construction.Prefix.WorkingReset.resetEntry]
    repeat (first | exact Away.literal (by decide) | apply Away.append)
  · dsimp only [Tile.Construction.Prefix.WorkingReset.returnEntry]
    repeat (first | exact Away.literal (by decide) | apply Away.append)
private theorem returning (p : Tile.Construction.Prefix.Return.Port) :
    Away (Tile.Construction.Prefix.Return.spell p) := by
  cases p <;> dsimp only [Tile.Construction.Prefix.Return.spell,
                  Tile.Construction.Prefix.Return.lab] <;>
    repeat (first | exact Away.literal (by decide) | apply Away.append)
private theorem probe (l : Tile.Construction.Prefix.ProbeReader.Label) :
    Away (Tile.Construction.Prefix.ProbeReader.labelSpell l) :=
  Away.of_head probe_sep
    (Tile.Construction.FrameZero.ProbeTailOwnClass.probe_headIn l)
private theorem seal_port (p : Tile.Construction.Prefix.SealLN.Port) :
    Away (Tile.Construction.Prefix.SealLN.spell p) := by
  cases p with
  | launch => exact probe (.north (.lo false .head 3))
  | _ =>
    dsimp only [Tile.Construction.Prefix.SealLN.spell,Tile.Construction.Prefix.SealLN.oddNamespace,
      Tile.Construction.Prefix.WorkingReset.resetEntry,
          Tile.Construction.Prefix.WorkingReset.returnExit]
    repeat (first | exact Away.literal (by decide) | apply Away.append)

private theorem core (t : PhysicalTile 3 String) (ht : t ∈
    Tile.Construction.FrameZero.Core.coreFamily.stock)
    (e : Direction 3) (l : String) (hl : t e = some l) : Away l := by
  rw [Tile.Construction.FrameZero.Core.coreFamily] at ht
  simp only [Tile.Construction.Family.Family.stock_union,Finset.mem_union] at ht
  rcases ht with ht | ht | ht | ht | ht | ht
  · obtain ⟨s,b,q,a,ha,rfl⟩ := (Tile.Construction.Prefix.OddFamily.mem_stringFamily_stock_iff t).mp
      ht
    obtain ⟨g,hg,rfl⟩ := Option.map_eq_some_iff.mp hl
    exact Away.of_head (by stem_sep : ∀ p ∈ Tile.Construction.Family.OwnedFrameZero.oddHeads,
        Sep p heads)
      (Tile.Construction.Family.OwnedPresent.oddPresents s b q a ha e g hg)
  · obtain ⟨r,rfl,_⟩ := (Tile.Construction.Prefix.WorkingReset.mem_fibre_iff e l t).mp
      (Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht,hl⟩)
    exact working r e l hl
  · change t ∈ Tile.Construction.Prefix.Return.recipe.family.stock at ht
    rw [Tile.Construction.Prefix.Index.Recipe.family_stock] at ht
    obtain ⟨r,rfl⟩ := (Tile.Construction.Prefix.Return.mem_stock_iff t).mp ht
    change (Tile.Construction.Prefix.Return.typedFaces r e).map
        Tile.Construction.Prefix.Return.spell = some l at hl
    obtain ⟨p,_,rfl⟩ := Option.map_eq_some_iff.mp hl
    exact returning p
  · obtain ⟨r,rfl⟩ := (Tile.Construction.Prefix.SealLN.mem_stock_iff t).mp ht
    change (Tile.Construction.Prefix.SealLN.typedFaces r e).map
        Tile.Construction.Prefix.SealLN.spell = some l at hl
    obtain ⟨p,_,rfl⟩ := Option.map_eq_some_iff.mp hl
    exact seal_port p
  · exact Away.of_head probe_sep
      (Tile.Construction.FrameZero.ProbeTailOwnClass.station_headIn t ht e l hl)
  · exact Away.of_head probe_sep
      (Tile.Construction.FrameZero.ProbeTailOwnClass.reset_headIn t ht e l hl)

theorem installed (j : Fin 4) : Free Ns (Tile.Construction.Labels.Inventory.r5Inventory.family
    (Tile.Construction.Labels.Inventory.Fam.z10b j)) := by
  intro t ht e l hl hns
  obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  obtain ⟨a,ha,rfl⟩ := Tile.Construction.Labels.LabelOwnershipR1FrameZero.installed_sound j i e l hl
  have away : Away a := by
    rcases ha with ⟨i,hi⟩ | ⟨i,hi⟩ | ⟨i,hi⟩
    · exact seed i _ a hi
    · exact drop i _ a hi
    · exact core _ (Tile.Construction.Family.Family.gen_mem_stock _ i) _ a hi
  exact (away.append (Tile.Construction.Frames.Frozen.suffix j)).outside hns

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
  have digit := Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n 'T' (by simpa using h)
  exact (by decide : ('T' : Char).isDigit ≠ true) digit

theorem noT_bits (bs : List Bool) : NoT (Tile.Construction.Prefix.State.bitsCode bs) := by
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
    else if source.isAppOf ``Tile.Construction.Prefix.State.bitsCode then
            `(tactic| exact
        $(mkIdent
        `Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_bits) _)
    else if source.isAppOf ``Tile.Construction.Prefix.State.sourceName then
            `(tactic| exact
        $(mkIdent
        `Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_name) _)
    else if source.isAppOf ``Tile.Construction.Prefix.ProbeState.sourceName then
            `(tactic| exact
        $(mkIdent
        `Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_name)
        _)
    else if source.isAppOf ``Tile.Construction.Prefix.Spelling.paritySpell then
            `(tactic| exact
        $(mkIdent
        `Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_parity)
        _)
    else if source.isAppOf ``Tile.Construction.Prefix.Spelling.bitSpell then
            `(tactic| exact
        $(mkIdent
        `Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_bit) _)
    else if source.isAppOf ``Tile.Construction.Prefix.Spelling.stateSpell then
            `(tactic| exact
        $(mkIdent
        `Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_state) _
        _)
    else if source.isAppOf ``Tile.Construction.Prefix.Spelling.transitionSpell then `(tactic| exact $(mkIdent `Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_transition) _)
    else if source.isAppOf ``Tile.Construction.Prefix.Spelling.storeEdgeSpell then
            `(tactic| exact
        $(mkIdent
        `Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_store) _)
    else if source.isAppOf ``Tile.Construction.Prefix.Spelling.northPortSpell then
            `(tactic| exact
        $(mkIdent
        `Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_north) _)
    else if source.isAppOf ``Tile.Construction.Prefix.Spelling.guidePortSpell then
            `(tactic| exact
        $(mkIdent
        `Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_guide) _
        _ _)
    else if source.isAppOf ``Tile.Construction.Prefix.Spelling.resetKeySpell then
            `(tactic| exact
        $(mkIdent
        `Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_reset) _)
    else if source.isAppOf ``Tile.Construction.Prefix.ProbeReader.paritySpell then `(tactic| exact $(mkIdent `Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_parity) _)
    else if source.isAppOf ``Tile.Construction.Prefix.ProbeReader.bitSpell then
            `(tactic| exact
        $(mkIdent
        `Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_bit)
        _)
    else if source.isAppOf ``Tile.Construction.Prefix.ProbeReader.stateSpell then
            `(tactic| exact
        $(mkIdent
        `Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_state)
        _ _)
    else if source.isAppOf ``Tile.Construction.Prefix.ProbeReader.transitionSpell then `(tactic| exact $(mkIdent `Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_transition) _)
    else if source.isAppOf ``Tile.Construction.Prefix.ProbeReader.northPortSpell then
            `(tactic| exact
        $(mkIdent
        `Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_north)
        _)
    else if source.isAppOf ``Tile.Construction.Prefix.ProbeReader.guidePortSpell then
            `(tactic| exact
        $(mkIdent
        `Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_guide)
        _ _ _)
    else if source.isAppOf ``Tile.Construction.Prefix.ProbeReader.resetKeySpell then
            `(tactic| exact
        $(mkIdent
        `Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_reset)
        _)
    else throwError "original symbolic field needs a NoT theorem: {source}"
  evalTactic tac

theorem q6_name (s : Tile.Construction.Prefix.State.State) :
    NoT (Tile.Construction.Prefix.State.sourceName s) := by
  cases s <;> dsimp only [Tile.Construction.Prefix.State.sourceName] <;> repeat tdn_noT_step

theorem probe_name (s : Tile.Construction.Prefix.ProbeState.State) :
    NoT (Tile.Construction.Prefix.ProbeState.sourceName s) := by
  cases s <;> dsimp only [Tile.Construction.Prefix.ProbeState.sourceName,
    Tile.Construction.Prefix.ProbeState.boolCode] <;> repeat tdn_noT_step

private theorem q6_parity (p : Bool) : NoT (Tile.Construction.Prefix.Spelling.paritySpell p) := by
  cases p <;> decide
private theorem q6_bit (p : Bool) : NoT (Tile.Construction.Prefix.Spelling.bitSpell p) := by
  cases p <;> decide
private theorem q6_state (p : Bool) (s : Tile.Construction.Prefix.State.State) :
    NoT (Tile.Construction.Prefix.Spelling.stateSpell p s) := by
  exact noT_append (noT_append (q6_parity p) (by decide)) (q6_name s)
private theorem q6_transition (tr : Tile.Construction.Prefix.PrefixStructuralReader.Transition) :
    NoT (Tile.Construction.Prefix.Spelling.transitionSpell tr) := by
  dsimp only [Tile.Construction.Prefix.Spelling.transitionSpell]
  repeat tdn_noT_step
private theorem q6_store (e : Tile.Construction.Prefix.PrefixStructuralReader.StoreEdge) :
    NoT (Tile.Construction.Prefix.Spelling.storeEdgeSpell e) := by cases e <;> decide

theorem q6_north (g : Tile.Construction.Prefix.PrefixStructuralReader.NorthPort) :
    NoT (Tile.Construction.Prefix.Spelling.northPortSpell g) := by
  cases g <;> dsimp only [Tile.Construction.Prefix.Spelling.northPortSpell,
    Tile.Construction.Prefix.Spelling.northBase]
  all_goals repeat tdn_noT_step

theorem q6_guide (p : Bool) (s : Tile.Construction.Prefix.State.State)
    (g : Tile.Construction.Prefix.PrefixStructuralReader.GuidePort) :
    NoT (Tile.Construction.Prefix.Spelling.guidePortSpell p s g) := by
  cases g <;> dsimp only [Tile.Construction.Prefix.Spelling.guidePortSpell]
  all_goals repeat tdn_noT_step

private theorem q6_reset (k : Tile.Construction.Prefix.PrefixStructuralReader.ResetKey) :
    NoT (Tile.Construction.Prefix.Spelling.resetKeySpell k) := by
  cases k <;> dsimp only [Tile.Construction.Prefix.Spelling.resetKeySpell]
  all_goals repeat tdn_noT_step

theorem q6_label (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    NoT (Tile.Construction.Prefix.Spelling.labelSpell l) := by
  induction l with
  | downDown l ih => exact noT_append (noT_append (by decide) ih) (by decide)
  | _ =>
    dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
    repeat tdn_noT_step

private theorem probe_parity (p : Bool) : NoT (Tile.Construction.Prefix.ProbeReader.paritySpell
    p) := by
  cases p <;> decide
private theorem probe_bit (p : Bool) : NoT (Tile.Construction.Prefix.ProbeReader.bitSpell p) := by
  cases p <;> decide
private theorem probe_state (p : Bool) (s : Tile.Construction.Prefix.ProbeState.State) :
    NoT (Tile.Construction.Prefix.ProbeReader.stateSpell p s) := by
  exact noT_append (noT_append (probe_parity p) (by decide)) (probe_name s)
private theorem probe_transition (tr : Tile.Construction.Prefix.ProbeReader.Transition) :
    NoT (Tile.Construction.Prefix.ProbeReader.transitionSpell tr) := by
  dsimp only [Tile.Construction.Prefix.ProbeReader.transitionSpell]
  repeat tdn_noT_step

theorem probe_north (g : Tile.Construction.Prefix.ProbeReader.NorthPort) :
    NoT (Tile.Construction.Prefix.ProbeReader.northPortSpell g) := by
  cases g <;> dsimp only [Tile.Construction.Prefix.ProbeReader.northPortSpell,
    Tile.Construction.Prefix.ProbeReader.northBase]
  all_goals repeat tdn_noT_step
  all_goals cases ‹Tile.Construction.Prefix.ProbeReader.StoreEdge› <;> decide

theorem probe_guide (p : Bool) (s : Tile.Construction.Prefix.ProbeState.State)
    (g : Tile.Construction.Prefix.ProbeReader.GuidePort) :
    NoT (Tile.Construction.Prefix.ProbeReader.guidePortSpell p s g) := by
  cases g <;> dsimp only [Tile.Construction.Prefix.ProbeReader.guidePortSpell]
  all_goals repeat tdn_noT_step

private theorem probe_reset (k : Tile.Construction.Prefix.ProbeReader.ResetKey) :
    NoT (Tile.Construction.Prefix.ProbeReader.resetKeySpell k) := by
  cases k <;> dsimp only [Tile.Construction.Prefix.ProbeReader.resetKeySpell]
  all_goals repeat tdn_noT_step

theorem probe_label (l : Tile.Construction.Prefix.ProbeReader.Label) :
    NoT (Tile.Construction.Prefix.ProbeReader.labelSpell l) := by
  cases l <;> dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell]
  all_goals repeat tdn_noT_step

theorem even_label (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    NoT (Tile.Construction.Prefix.EvenStation.evenSpell l) := by
  cases l
  case backwriteIn => decide
  case backwriteResume => decide
  all_goals exact q6_label _

theorem even_edge (n : Nat) : NoT (Tile.Construction.Prefix.EvenStation.backwriteEdge n) :=
  noT_append (noT_append (by decide) (noT_nat n)) (by decide)

theorem even_piece (s : Tile.Construction.Prefix.State.State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (hm : (q,t) ∈ Tile.Construction.Prefix.EvenStation.stationPiece s b)
    (e : Direction 3) (l : String) (hl : t e = some l) : NoT l := by
  simp only [Tile.Construction.Prefix.EvenStation.stationPiece, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨⟨q0,t0⟩,_,he⟩ := List.mem_map.mp hm
    cases he
    obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp hl
    exact even_label a
  · obtain ⟨i,_,he⟩ := List.mem_map.mp (Tile.Construction.Prefix.PrefixeTypedEven.mem_ite_nil hm)
    cases he
    exact Tile.Construction.Prefix.PrefixeTypedEven.detour_cases NoT
      (even_label .backwriteIn) (even_label .backwriteResume) even_edge i e l hl
  · obtain ⟨⟨q0,t0⟩,_,he⟩ := List.mem_map.mp hm
    cases he
    obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp hl
    exact even_label a

theorem even_family (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.EvenStation.family.stock)
    (e : Direction 3) (l : String) (hl : t e = some l) : NoT l := by
  change t ∈ Tile.Construction.Prefix.EvenStation.recipe.family.stock at ht
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
      Tile.Construction.Prefix.Index.Recipe.mem_stock_iff] at ht
  obtain ⟨i,rfl⟩ := ht
  let cell := (Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2)[i.2.val]
  have member : cell ∈ Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2 :=
    List.getElem_mem i.2.isLt
  exact even_piece i.1.1 i.1.2 cell.1 cell.2 member e l hl

theorem probe_station (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock)
    (e : Direction 3) (l : String) (hl : t e = some l) : NoT l := by
  obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change Tile.Construction.FrameZero.Probe.repair
    (Tile.Construction.Prefix.ProbeReader.physicalSpell
        (Tile.Construction.Prefix.ProbeFamily.stationFamily.gen i)) e =
      some l at hl
  rcases Tile.Construction.Prefix.PrefixeTypedProbe.repair_face _ _ _ hl with plain | ⟨a,plain,rfl⟩
  · obtain ⟨g,_,rfl⟩ := Option.map_eq_some_iff.mp plain
    exact probe_label g
  · obtain ⟨g,_,rfl⟩ := Option.map_eq_some_iff.mp plain
    exact noT_append (probe_label g) (by decide)

theorem probe_reset_port (g : Tile.Construction.Prefix.ProbeResetLN.Port) :
    NoT (Tile.Construction.Prefix.ProbeResetLN.spell g) := by
  cases g with
  | launch p => exact probe_label _
  | edge p ph n =>
    cases ph <;> dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
      Tile.Construction.Prefix.ProbeResetLN.phaseStem]
    all_goals repeat tdn_noT_step
  | _ =>
    dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
    repeat tdn_noT_step

theorem probe_reset_family (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock)
    (e : Direction 3) (l : String) (hl : t e = some l) : NoT l := by
  obtain ⟨r,_,rfl⟩ := (Tile.Construction.FrameZero.Probe.mem_reset_stock t).mp ht
  change (Tile.Construction.Prefix.ProbeResetLN.typedFaces r e).map
      Tile.Construction.Prefix.ProbeResetLN.spell =
    some l at hl
  obtain ⟨g,_,rfl⟩ := Option.map_eq_some_iff.mp hl
  exact probe_reset_port g

theorem seal_port (g : Tile.Construction.Prefix.SealLN.Port) :
    NoT (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell g) := by
  cases g with
  | launch => exact probe_label _
  | edge ph n =>
    change NoT ("c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," ++
      Tile.Construction.Prefix.SealLN.phaseName ph ++ "," ++ toString n ++ "]]")
    have phase : NoT (Tile.Construction.Prefix.SealLN.phaseName ph) := by cases ph <;> decide
    repeat (first | assumption | tdn_noT_step)
  | _ => decide

theorem seal_family (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.stock)
    (e : Direction 3) (l : String) (hl : t e = some l) : NoT l := by
  obtain ⟨r,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change (Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces r e).map
      Tile.Construction.Prefix.Lo3PrefixEven.sealSpell =
    some l at hl
  obtain ⟨g,_,rfl⟩ := Option.map_eq_some_iff.mp hl
  exact seal_port g

theorem q6e_base (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock)
    (e : Direction 3) (l : String) (hl : t e = some l) : NoT l := by
  rcases (Tile.Construction.Prefix.PrefixeTypedFamily.mem_base_stock t).mp ht with ht | ht | ht | ht
  · exact even_family t ht e l hl
  · exact seal_family t ht e l hl
  · exact probe_station t ht e l hl
  · exact probe_reset_family t ht e l hl

theorem frame {s : String} (h : NoT s) (f : Fin 4) :
    NoT (Tile.Construction.Frames.Frozen.label f s) := by
  apply noT_append h
  dsimp only [Tile.Construction.Frames.Frozen.suffix]
  split_ifs
  · decide
  · exact noT_append (by decide) (noT_nat f.val)

theorem q6e_family (f : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily f).stock)
    (e : Direction 3) (l : String) (hl : t e = some l) : NoT l := by
  obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  obtain ⟨a,ha,d,x,hx,rfl⟩ := Tile.Construction.Prefix.EvenSourceLabels.family_face f i e l hl
  exact frame (q6e_base a ha d x hx) f

end SourceAlphabet

private theorem tdn_pass_hasT (j : Tile.Construction.Passes.Tdn.Core.Pass) :
    'T' ∈ (Tile.Construction.Passes.Tdn.Core.passName j).toList := by
  dsimp only [Tile.Construction.Passes.Tdn.Core.passName]
  rw [String.toList_append, List.mem_append]
  exact Or.inl (by decide)

private theorem tdn_state_hasT (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) :
    'T' ∈ (Tile.Construction.Passes.Tdn.Core.stateName j p).toList := by
  dsimp only [Tile.Construction.Passes.Tdn.Core.stateName]
  simp only [String.toList_append, List.mem_append, tdn_pass_hasT, or_true]

private theorem ordinary_hasT (g : GLab) (canonical : CanonN g = true)
    (ordinary : Tile.Construction.Probe.SpellFaithful3.NSN g = true)
    (notReset : ∀ j p, g ≠ .rdr j p .reset) : 'T' ∈ (spellG g).toList := by
  cases g with
  | rdr j p l | prv j p b l =>
    cases l <;> (try cases ‹Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort›)
    all_goals try exact (notReset _ _ rfl).elim
    all_goals try (simp only [Tile.Construction.Probe.SpellFaithful3.NSN]
                    at ordinary; contradiction)
    all_goals try (simp only [CanonN, Tile.Construction.Passes.Delay.SpellFaithful2.privBase,
      Tile.Construction.Passes.Lift.Lift1J.isCur] at canonical; contradiction)
    all_goals
      dsimp only [spellG, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase,
        Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
        Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
        Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.baseLab,
        Tile.Construction.Passes.Tdn.Station.rawLab, Tile.Construction.Passes.Tdn.Station.bridgeLab,
        Tile.Construction.Passes.Tdn.Station.sa, Tile.Construction.Passes.Tdn.Core.guideIn,
        Tile.Construction.Passes.Tdn.Core.guideEdge, Tile.Construction.Passes.Tdn.Core.guideFork]
      simp only
          [List.cons_append, List.nil_append,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
        Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
            Tile.Construction.Probe.SpellFaithful3.intercalate5,
        Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7,
        String.toList_append, List.mem_append, tdn_pass_hasT, tdn_state_hasT,
        or_true, true_or]

theorem canonical_hasT (g : GLab) (canonical : CanonN g = true)
    (notReset : ∀ j p, g ≠ .rdr j p .reset) : 'T' ∈ (spellG g).toList := by
  cases ordinary : Tile.Construction.Probe.SpellFaithful3.NSN g with
  | true => exact ordinary_hasT g canonical ordinary notReset
  | false =>
    obtain ⟨j,p,b,l,n,rfl⟩ := Tile.Construction.Probe.SpellFaithful3.shearN_form ordinary
    have base : CanonN (.prv j p b l) = true ∧
        Tile.Construction.Probe.SpellFaithful3.NSN (.prv j p b l) = true := by
      cases l <;> simp_all [CanonN, Tile.Construction.Passes.Delay.SpellFaithful2.privBase,
          Tile.Construction.Probe.SpellFaithful3.NSN]
    have ht := ordinary_hasT (.prv j p b l) base.1 base.2 (by intro j' p' h; cases h)
    change 'T' ∈ (Tile.Construction.Passes.Tdn.Core.shearSpelling (spellN j p b l) n).toList
    change 'T' ∈ (spellN j p b l).toList at ht
    dsimp only [Tile.Construction.Passes.Tdn.Core.shearSpelling]
    simp only [String.toList_append, List.mem_append, ht, or_true, true_or]

theorem query_hasT (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b) (f : Fin 4) :
    'T' ∈ (Tile.Construction.Frames.Frozen.label f (spellN j p b (inLab en))).toList := by
  have ht := canonical_hasT _ (input_canon j p b en hen)
    (StationNamespace.input_not_tagged_reset j p b en hen)
  rw [Tile.Construction.Passes.Tdn.StructJ.spellG_tag] at ht
  rw [Tile.Construction.Frames.Frozen.label, String.toList_append, List.mem_append]
  exact Or.inl ht

theorem seed_face_ne (t : PhysicalTile 3 String)
    (ht : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family .seed).stock)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b)
    (internal : spellN j p b (inLab en) ≠ Tile.Construction.Passes.Tdn.Core.lo j p 3)
    (f : Fin 4) (e : Direction 3) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label f (spellN j p b (inLab en))) := by
  intro face
  obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  have allowed := Tile.Construction.Labels.LabelOwnershipR1Seed.installed_sound i e _ face
  let P : String → Prop := fun l => l ≠ Tile.Construction.Frames.Frozen.label f
      (spellN j p b (inLab en))
  have reject {head : String} (sep : Tile.Construction.Family.OwnedCore.Sep head
      StationNamespace.heads)
      (rest : String) : P (head ++ rest) := by
    intro equal
    exact Tile.Construction.Family.OwnedCore.not_headIn_of_sep sep
      (equal.symm ▸ StationNamespace.query_head j p b en hen f)
  have bond (k : Nat) (l : String) (h : Tile.Construction.Family.Seed.bond k = some l) : P l := by
    simp only [Tile.Construction.Family.Seed.bond, Option.some.injEq] at h
    subst l
    exact reject (by decide) _
  have drp (rest : String) : P (Tile.Construction.Family.Seed.launch ++ rest) := by
    exact reject (by decide) _
  have launch : P Tile.Construction.Family.Seed.launch := by
      simpa only [String.append_empty] using drp ""
  have normalized (a : String) (ha : P a) : P (Tile.Construction.Family.Seed.normalize a) := by
    unfold Tile.Construction.Family.Seed.normalize
    split_ifs <;> first | exact launch | exact drp _ | exact ha
  have tile (a : Fin 6 → GluePort String) (ha : ∀ k l, a k = some l → P l)
      (d : Direction 3) (l : String) (h : Tile.Construction.Family.Seed.tile a d = some l) :
          P l := by
    unfold Tile.Construction.Family.Seed.tile at h
    split_ifs at h <;> exact ha _ _ h
  have lifted (a : PhysicalTile 3 String) (ha : ∀ d l, a d = some l → P l)
      (d : Direction 3) (l : String)
      (h : GlueLift.liftTile Tile.Construction.Family.Seed.normalize a d = some l) : P l := by
    rw [GlueLift.liftTile_apply] at h
    obtain ⟨a',ha',rfl⟩ := Option.map_eq_some_iff.mp h
    exact normalized a' (ha d a' ha')
  have tdnLaunch (r : Fin 4) : P (Tile.Construction.Frames.Frozen.label r
      Tile.Construction.Family.SeedFrozenRoots.tdnLaunch) := by
    intro equal
    have literal : Tile.Construction.Family.SeedFrozenRoots.tdnLaunch =
        Tile.Construction.Passes.Tdn.Core.lo 11 false 3 := by decide
    have frames := Tile.Construction.Travel.TrvComponentOrient.frame_eq
      (Tile.Construction.Passes.Tdn.ComponentOrient.recvTdn_safe _ zm
        (Or.inl ⟨.rdr 11 false (.lo false 3),rfl,literal.symm,rfl⟩))
      (Tile.Construction.Passes.Tdn.ComponentOrient.recvTdn_safe _ en.ind
          (query_receives j p b en hen)) equal
    exact internal_ne_lo3 j p b en hen internal 11 false (frames.2.symm.trans literal)
  have root (parent : Fin 5) (mask : Fin 16) (l : String) (hl : P l)
      (d : Direction 3) (a : String)
      (h : Tile.Construction.Family.SeedFrozenRoots.rootAtLaunch parent mask l d = some a) :
          P a := by
    apply tile _ ?_ d a h
    intro k a ha
    split_ifs at ha <;> first | exact bond _ _ ha | (cases ha; exact hl)
  have result : P (Tile.Construction.Frames.Frozen.label f (spellN j p b (inLab en))) := by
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
    · unfold Tile.Construction.Family.SeedFrozenRoots.tdnRoot at h
      split_ifs at h
      · exact root _ _ _ (by simpa only [Tile.Construction.Frames.Frozen.label_zero] using tdnLaunch
                              0) e _ h
      · exact root _ _ _ (tdnLaunch 2) e _ h
    · unfold Tile.Construction.Family.SeedFrozenRoots.oddRoot at h
      split_ifs at h
      · exact root _ _ _ (tdnLaunch 3) e _ h
      · exact root _ _ _ (tdnLaunch 1) e _ h
  exact result rfl

theorem nonF_face_ne (fam : Tile.Construction.Labels.Inventory.Fam) (nonF : ∀ r, fam ≠ .f r)
    (t : PhysicalTile 3 String) (ht : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        fam).stock)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b)
    (internal : spellN j p b (inLab en) ≠ Tile.Construction.Passes.Tdn.Core.lo j p 3)
    (f : Fin 4) (e : Direction 3) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label f (spellN j p b (inLab en))) := by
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
theorem internal_ne_route (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b)
    (internal : spellN j p b (inLab en) ≠ Tile.Construction.Passes.Tdn.Core.lo j p 3)
    (jr : Tile.Construction.Passes.Tdn.Core.Pass) (pr : Bool)
        (er : Tile.Construction.Passes.Tdn.RouteJ.EntR)
    (her : er ∈ Tile.Construction.Passes.Tdn.RouteJ.allE) :
    spellN j p b (inLab en) ≠ Tile.Construction.Passes.Tdn.RouteJ.spellT jr pr
        (Tile.Construction.Passes.Tdn.RouteJ.inLabR er) := by
  intro labels
  have global : spellG (tag j p b (inLab en)) =
      Tile.Construction.Passes.Tdn.RouteJ.spellT jr pr (Tile.Construction.Passes.Tdn.RouteJ.inLabR
          er) := by
    simpa only [Tile.Construction.Passes.Tdn.StructJ.spellG_tag] using labels
  rcases Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.shared_input_shape _
      (input_canon j p b en hen) jr pr _
      (Tile.Construction.Passes.Tdn.RouteOrient.inLab_shallow er her) global with
    ⟨j',p',reset,_⟩ | ⟨j',p',n,shape,launch⟩
  · exact StationNamespace.input_not_tagged_reset j p b en hen j' p' reset
  · rw [launch] at labels
    change spellN j p b (inLab en) = Tile.Construction.Passes.Tdn.Core.nextLaunch jr pr at labels
    dsimp only [Tile.Construction.Passes.Tdn.Core.nextLaunch] at labels
    split at labels
    · exact internal_ne_lo3 j p b en hen internal _ _ labels
    · rw [← Tile.Construction.Passes.Tdn.StructJ.spellG_tag j p b (inLab en), shape] at labels
      exact Tile.Construction.Passes.Tdn.ComponentOrient.lo_ne_q6 j' p' n _ labels

theorem component_station_internal (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b)
    (internal : spellN j p b (inLab en) ≠ Tile.Construction.Passes.Tdn.Core.lo j p 3)
    (f r : Fin 4)
    (face : Tile.Construction.Frames.Frozen.tile r t (Tile.Construction.Travel.TrvStationOrient.rot
        f en.ind) =
      some (Tile.Construction.Frames.Frozen.label f (spellN j p b (inLab en)))) :
    Tile.Construction.Frames.Frozen.tile r t = Tile.Construction.Frames.Frozen.tile f
        (strTile j p b en) := by
  have alternatives :
      (∃ j' p' b' e, e ∈ entsN p' b' ∧ t = strTile j' p' b' e) ∨
      (∃ jr pr e, e ∈ Tile.Construction.Passes.Tdn.RouteJ.allE ∧ t =
          Tile.Construction.Passes.Tdn.RouteOrient.rTile jr pr e) := by
    rw [Tile.Construction.Family.F0Tdn.component_stock] at ht
    simp only [Finset.mem_union] at ht
    rcases ht with ((hs | hg) | hf) | hr
    · exact Or.inl (Tile.Construction.Passes.Tdn.StationOrient.mem_station_cases t (Or.inl hs))
    · exact Or.inl (Tile.Construction.Passes.Tdn.StationOrient.mem_station_cases t
        (Or.inr (Or.inl hg)))
    · exact Or.inl (Tile.Construction.Passes.Tdn.StationOrient.mem_station_cases t
        (Or.inr (Or.inr hf)))
    · exact Or.inr (Tile.Construction.Passes.Tdn.RouteOrient.mem_route_cases t hr)
  rcases alternatives with ⟨j',p',b',e,he,rfl⟩ | ⟨jr,pr,e,he,rfl⟩
  · obtain ⟨frames,_,actual⟩ :=
      Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.input_from_query
      Tile.Construction.Passes.Tdn.ComponentOrient.recvTdn_functional
          Tile.Construction.Passes.Tdn.ComponentOrient.recvTdn_safe
      (Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inl h)
        (Tile.Construction.Passes.Tdn.StationOrient.station_oriented j' p' b' e he))
      _ _ (query_receives j p b en hen) f r face
    subst r
    change (e.t e.ind).map (spellN j' p' b') = _ at actual
    rw [inFace_some ((allShapesN p' b').ent e he).1,
      Option.map_some, Option.some.injEq] at actual
    exact congrArg (Tile.Construction.Frames.Frozen.tile f)
      (station_same j' j p' b' p b e en he hen actual)
  · obtain ⟨_,_,actual⟩ :=
      Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.input_from_query
      Tile.Construction.Passes.Tdn.ComponentOrient.recvTdn_functional
          Tile.Construction.Passes.Tdn.ComponentOrient.recvTdn_safe
      (Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inr h)
        (Tile.Construction.Passes.Tdn.RouteOrient.route_oriented jr pr e he))
      _ _ (query_receives j p b en hen) f r face
    change (e.t e.ind).map (Tile.Construction.Passes.Tdn.RouteJ.spellT jr pr) = _ at actual
    rw [Tile.Construction.Passes.Tdn.RouteJ.inFaceR e (Tile.Construction.Passes.Tdn.RouteJ.faces_all
        e he).1,
      Option.map_some, Option.some.injEq] at actual
    exact (internal_ne_route j p b en hen internal jr pr e he actual.symm).elim

/-! ## The actual foreign F receiving fibres -/

open Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver
    (received_face plain_component_stock)

private theorem unpaintChars_fixed (xs : List Char)
    (noL : 'L' ∉ xs) (noV : 'V' ∉ xs) (noMode : '~' ∉ xs) :
    Tile.Construction.Passes.Lift.LftCopyGrammar.unpaintChars xs = xs := by
  revert noL noV noMode
  induction xs with
  | nil => intro _ _ _; rw [Tile.Construction.Passes.Lift.LftCopyGrammar.unpaintChars.eq_def]
  | cons c cs ih =>
    intro noL noV noMode
    have cL : c ≠ 'L' := by intro h; subst c; exact noL (List.mem_cons_self ..)
    have cMode : c ≠ '~' := by intro h; subst c; exact noMode (List.mem_cons_self ..)
    have tailL : 'L' ∉ cs := fun h => noL (List.mem_cons_of_mem _ h)
    have tailV : 'V' ∉ cs := fun h => noV (List.mem_cons_of_mem _ h)
    have tailMode : '~' ∉ cs := fun h => noMode (List.mem_cons_of_mem _ h)
    have fixed := ih tailL tailV tailMode
    rw [Tile.Construction.Passes.Lift.LftCopyGrammar.unpaintChars.eq_def]
    simp only [if_neg cL]
    by_cases cT : c = 'T'
    · subst c
      simp only [show ('T' : Char) ≠ 'L' by decide, if_false, if_true]
      split
      · exact (tailV (List.mem_cons_of_mem _ (List.mem_cons_self ..))).elim
      · exact (tailV (List.mem_cons_of_mem _ (List.mem_cons_self ..))).elim
      · exact congrArg (List.cons 'T') fixed
    · simp only [if_neg cT, if_neg cMode, fixed]

private theorem query_unpaint (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b) :
    Tile.Construction.Passes.Lift.LftCopyGrammar.unpaint (spellN j p b (inLab en)) =
      spellN j p b (inLab en) := by
  have query := query_receives j p b en hen
  have clean := Tile.Construction.Family.FReceivingCompat.recvTdn_avoids query
  unfold Tile.Construction.Passes.Lift.LftCopyGrammar.unpaint
  rw [unpaintChars_fixed _ clean.1 clean.2 (Tile.Construction.Passes.Tdm.CrossOrient.tdn_no_tilde
      query)]
  exact String.ofList_toList

private theorem reset_association (par token : String) :
    "c43-r1-reset-start[" ++ par ++ "," ++ token ++ "]" =
      "c43-r1-reset-start[" ++ (par ++ "," ++ token ++ "]") := by
  simp only [String.append_assoc]

private theorem lft_receiver_ne (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b) (d : Direction 3) :
    ¬ Tile.Construction.Passes.Lift.LftCopyGrammar.RecvLft (spellN j p b (inLab en)) d := by
  intro receiving
  have old := receiving.elim Tile.Construction.Passes.Lift.LftCopyGrammar.recvLift_unpaint
    Tile.Construction.Passes.Lift.LftCopyGrammar.recvCopy_unpaint
  rw [query_unpaint j p b en hen] at old
  have clean := (Tile.Construction.Family.FReceivingCompat.recvTdn_avoids
      (query_receives j p b en hen)).1
  rcases old with ⟨g,hg,labels,_⟩ | ⟨q,k,l,hl,labels,_⟩
  · rcases Tile.Construction.Family.FReceivingCompat.lft_station_marker g hg with marker | ⟨_,q,s,
      reset⟩
    · exact clean (labels ▸ marker)
    · apply StationNamespace.query_ne_reset j p b en hen
        (Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell q ++ "," ++
            Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell s ++ "]")
      exact labels.symm.trans (reset.trans
        (reset_association (Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell q)
          (Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell s)))
  · exact clean (labels ▸ Tile.Construction.Family.FReceivingCompat.lft_route_hasL q k l hl)

private theorem lft_apart (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b)
    (f r : Fin 4) (e : Direction 3) :
    Tile.Construction.Frames.Frozen.tile r t e ≠ some (Tile.Construction.Frames.Frozen.label f
        (spellN j p b (inLab en))) := by
  intro face
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  obtain ⟨a,ha,labels⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨i,oriented,_⟩ := Tile.Construction.Passes.Lift.LftCopyGrammar.lftFamily_oriented t ht
  obtain ⟨d,receiving⟩ := received_face oriented _ a ha
  obtain ⟨_,equal⟩ := Tile.Construction.Travel.TrvComponentOrient.frame_eq
    (Tile.Construction.Passes.Lift.LftCopyGrammar.recvLft_safe a d receiving)
    (Tile.Construction.Passes.Tdn.ComponentOrient.recvTdn_safe _ _ (query_receives j p b en hen))
        labels
  subst a
  exact lft_receiver_ne j p b en hen d receiving

private theorem tdm_apart (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b)
    (f r : Fin 4) (e : Direction 3) :
    Tile.Construction.Frames.Frozen.tile r t e ≠ some (Tile.Construction.Frames.Frozen.label f
        (spellN j p b (inLab en))) := by
  intro face
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  obtain ⟨a,ha,labels⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨i,oriented,_⟩ := Tile.Construction.Passes.Tdm.ComponentOrient.tdm_oriented t ht
  obtain ⟨d,receiving⟩ := received_face oriented _ a ha
  obtain ⟨_,equal⟩ := Tile.Construction.Travel.TrvComponentOrient.frame_eq
    (Tile.Construction.Passes.Tdm.ComponentOrient.recvTdm_safe a d receiving)
    (Tile.Construction.Passes.Tdn.ComponentOrient.recvTdn_safe _ _ (query_receives j p b en hen))
        labels
  subst a
  exact Tile.Construction.Passes.Tdm.CrossOrient.tdn_no_tilde (query_receives j p b en hen)
    (Tile.Construction.Passes.Tdm.CrossOrient.tdm_has_tilde receiving)

private theorem trv_launch_ne (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b)
    (internal : spellN j p b (inLab en) ≠ Tile.Construction.Passes.Tdn.Core.lo j p 3)
    (q : Tile.Construction.Travel.J.Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    Tile.Construction.Travel.J.portSpell q k .launch ≠ spellN j p b (inLab en) := by
  intro labels
  have query := query_receives j p b en hen
  have receiving : Tile.Construction.Passes.Tdn.ComponentOrient.RecvTdn
      (Tile.Construction.Travel.J.portSpell q k .launch) en.ind :=
    labels.symm ▸ query
  have clean := (Tile.Construction.Family.FReceivingCompat.recvTdn_avoids receiving).2
  have ending := Tile.Construction.Family.FReceivingCompat.tdn_north_endsBr receiving
    (Tile.Construction.Travel.TrvLabelDir.launch_c7 q k)
  cases k with
  | contD | nextD =>
    exact clean (Tile.Construction.Family.FReceivingCompat.trv_north_hasV
      (.lo q.flip (Tile.Construction.Travel.TrvControl.initial .D) 3))
  | contT | nextT =>
    exact clean (Tile.Construction.Family.FReceivingCompat.trv_north_hasV
      (.lo q.flip (Tile.Construction.Travel.TrvControl.initial .T) 3))
  | delayD => exact Tile.Construction.Travel.TrvLabelDir.delayLaunch_notBr q.flip .D ending
  | delayT => exact Tile.Construction.Travel.TrvLabelDir.delayLaunch_notBr q.flip .T ending
  | tdmD => exact Tile.Construction.Travel.TrvLabelDir.tdmLaunch_notBr q.flip .D ending
  | tdmT => exact Tile.Construction.Travel.TrvLabelDir.tdmLaunch_notBr q.flip .T ending
  | tdn0 =>
    apply internal_ne_lo3 j p b en hen internal 0 (Tile.Construction.Passes.Tdn.StructJ.parB q.flip)
    exact labels.symm.trans (Tile.Construction.Passes.Tdn.StructJ.trv_tdn_launch_struct q).1
  | tdn1 =>
    apply internal_ne_lo3 j p b en hen internal 3 (Tile.Construction.Passes.Tdn.StructJ.parB q.flip)
    exact labels.symm.trans (Tile.Construction.Passes.Tdn.StructJ.trv_tdn_launch_struct q).2.1
  | tdn3 =>
    apply internal_ne_lo3 j p b en hen internal 9 (Tile.Construction.Passes.Tdn.StructJ.parB q.flip)
    exact labels.symm.trans (Tile.Construction.Passes.Tdn.StructJ.trv_tdn_launch_struct q).2.2

private theorem trv_receiver_ne (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b)
    (internal : spellN j p b (inLab en) ≠ Tile.Construction.Passes.Tdn.Core.lo j p 3)
    (d : Direction 3) :
    ¬ Tile.Construction.Travel.TrvLabelDir.RecvDir (spellN j p b (inLab en)) d := by
  intro receiving
  have noV := (Tile.Construction.Family.FReceivingCompat.recvTdn_avoids
      (query_receives j p b en hen)).2
  rcases receiving with ⟨g,hg,labels,_⟩ | ⟨q,k,port,labels,_⟩ | ⟨q,k,labels,_⟩
  · rcases Tile.Construction.Travel.TrvLabelDir.station_class g hg with
      ⟨north,equal⟩ | ⟨q,s,guide,equal⟩ | ⟨_,q,s,equal⟩
    · exact noV (labels ▸ equal.symm ▸ Tile.Construction.Family.FReceivingCompat.trv_north_hasV
        north)
    · exact noV (labels ▸ equal.symm ▸ Tile.Construction.Family.FReceivingCompat.trv_guide_hasV q s
        guide)
    · apply StationNamespace.query_ne_reset j p b en hen
        (Tile.Construction.Travel.TrvSpelling.paritySpell q ++ "," ++
            Tile.Construction.Travel.TrvSpelling.resetTokenSpell s ++ "]")
      exact labels.symm.trans (equal.trans
        (reset_association (Tile.Construction.Travel.TrvSpelling.paritySpell q)
          (Tile.Construction.Travel.TrvSpelling.resetTokenSpell s)))
  · by_cases launch : port = .launch
    · subst port
      exact trv_launch_ne j p b en hen internal q k labels
    · obtain ⟨base,equal⟩ := Tile.Construction.Travel.TrvLabelDir.port_keyed q k port launch
      exact noV (labels ▸ equal.symm ▸ Tile.Construction.Family.FReceivingCompat.trv_keyed_hasV k
          base)
  · apply noV
    rw [← labels]
    dsimp only [Tile.Construction.Travel.TrvRoute.resetStart]
    simp only [String.toList_append, List.mem_append,
      Tile.Construction.Family.FReceivingCompat.trv_key_hasV, or_true, true_or]

private theorem trv_apart (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Travel.TrvFamily.trvFamily.stock)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b)
    (internal : spellN j p b (inLab en) ≠ Tile.Construction.Passes.Tdn.Core.lo j p 3)
    (f r : Fin 4) (e : Direction 3) :
    Tile.Construction.Frames.Frozen.tile r t e ≠ some (Tile.Construction.Frames.Frozen.label f
        (spellN j p b (inLab en))) := by
  intro face
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  obtain ⟨a,ha,labels⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨i,oriented,_⟩ := Tile.Construction.Travel.TrvComponentOrient.trv_oriented t ht
  obtain ⟨d,receiving⟩ := received_face oriented _ a ha
  obtain ⟨_,equal⟩ := Tile.Construction.Travel.TrvComponentOrient.frame_eq
    (Tile.Construction.Travel.TrvComponentOrient.recvDir_fs receiving)
    (Tile.Construction.Passes.Tdn.ComponentOrient.recvTdn_safe _ _ (query_receives j p b en hen))
        labels
  subst a
  exact trv_receiver_ne j p b en hen internal d receiving

namespace DelayFields

private theorem frame_no (c : Char) (hc : c ≠ '@' ∧ c ≠ 'F' ∧ c.isDigit ≠ true)
    (s : String) (hs : c ∉ s.toList) (f : Fin 4) :
    c ∉ (Tile.Construction.Frames.Frozen.label f s).toList := by
  rw [Tile.Construction.Frames.Frozen.label, String.toList_append]
  simp only [List.mem_append, not_or]
  refine ⟨hs,?_⟩
  dsimp only [Tile.Construction.Frames.Frozen.suffix]
  split
  · simp
  · simp only [String.toList_append, List.mem_append, not_or]
    refine ⟨by simpa using And.intro hc.1 hc.2.1,?_⟩
    intro present
    exact hc.2.2 (Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit f.val c
        (by simpa using present))

private theorem boundary_frame (g : Tile.Construction.Passes.Delay.Core.Label) (r : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r =
      Tile.Construction.Frames.Frozen.label ((Tile.Construction.Family.F0DelayTagged.taggedSpell
          g).2 + r)
        (Tile.Construction.Family.F0DelayTagged.taggedSpell g).1 := by
  dsimp only [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd, Equiv.coe_fn_mk]
  dsimp only [Tile.Construction.Family.F0DelayTagged.render, Tile.Construction.Frames.Frozen.label,
      Tile.Construction.Frames.Frozen.suffix]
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

private theorem source_marker (g : Tile.Construction.Passes.Delay.Core.Label) :
    '~' ∈ (Tile.Construction.Family.F0DelayTagged.taggedSpell g).1.toList ∨
    'V' ∈ (Tile.Construction.Family.F0DelayTagged.taggedSpell g).1.toList ∨
    (Tile.Construction.Family.F0DelayTagged.taggedSpell g).1 = "UNUSED-EXCURSION-LABEL" := by
  cases g with
  | north mu port =>
    left
    simp [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell,
      Tile.Construction.Passes.Delay.NorthSpelling.spell, String.toList_append]
  | guide mu p state port =>
    left
    cases port <;> dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell,
      Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell]
    all_goals exact mode_marker _ _
  | excursion => exact Or.inr (Or.inr rfl)
  | resetStart mu p token =>
    left
    dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell,
      Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell]
    exact mode_marker _ _
  | west g =>
    left
    dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell,
      Tile.Construction.Passes.Delay.WestSpelling.spell]
    exact keyed_marker _ _
  | route mu p k port =>
    left
    dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell,
      Tile.Construction.Passes.Delay.Spelling.routeSpell]
    exact keyed_marker _ _
  | gate mu p =>
    right; left
    dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Family.F0DelayTagged.gateBase]
    apply char_left
    apply char_left
    exact char_right _ (by decide : 'V' ∈ (":kTRV.H" : String).toList)

/-- Exact renderer; the gate frame is one plus r, not a second rendering of @F1. -/
theorem boundary_ne (g : Tile.Construction.Passes.Delay.Core.Label) (r : Fin 4)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b)
    (f : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r ≠
      Tile.Construction.Frames.Frozen.label f (spellN j p b (inLab en)) := by
  rw [boundary_frame]
  intro equal
  have query := query_receives j p b en hen
  rcases source_marker g with tilde | marker | unused
  · have absent := frame_no '~' (by decide) _ (Tile.Construction.Passes.Tdm.CrossOrient.tdn_no_tilde
      query) f
    apply absent
    rw [← equal, Tile.Construction.Frames.Frozen.label, String.toList_append]
    exact List.mem_append_left _ tilde
  · have absent :=
      frame_no 'V' (by decide) _ (Tile.Construction.Family.FReceivingCompat.recvTdn_avoids query).2
      f
    apply absent
    rw [← equal, Tile.Construction.Frames.Frozen.label, String.toList_append]
    exact List.mem_append_left _ marker
  · rw [unused] at equal
    have head := StationNamespace.query_head j p b en hen f
    rw [← equal] at head
    apply Tile.Construction.Family.OwnedCore.not_headIn_of_sep
      (by decide : Tile.Construction.Family.OwnedCore.Sep "UNUSED-EXCURSION-LABEL"
              StationNamespace.heads)
    exact head

theorem component_ne (r : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent r).stock)
        (e : Direction 3)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b)
        (f : Fin 4) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label f (spellN j p b (inLab en))) := by
  obtain ⟨u,hu,rfl⟩ := (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent_mem r t).mp ht
  rw [Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face]
  intro equal
  obtain ⟨g,hg,hlabel⟩ := Option.map_eq_some_iff.mp equal
  exact boundary_ne g r j p b en hen f hlabel

end DelayFields

/-! ## Same-u inventory fold and the original internal full-tile endpoint -/

private theorem f_component (r : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ (Tile.Construction.Family.F0.family r).stock)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b)
    (internal : spellN j p b (inLab en) ≠ Tile.Construction.Passes.Tdn.Core.lo j p 3)
    (f : Fin 4)
    (face : u (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) =
      some (Tile.Construction.Frames.Frozen.label f (spellN j p b (inLab en)))) :
    ∃ t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock, u =
        Tile.Construction.Frames.Frozen.tile r t := by
  rw [Tile.Construction.Passes.Delay.DepositOldBoundary.F_stock] at hu
  simp only [Finset.mem_union] at hu
  rcases hu with (((ht | ht) | ht) | ht) | ht
  · rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.component_stock] at ht
    obtain ⟨native,member,rfl⟩ := Finset.mem_image.mp ht
    exact (trv_apart native member j p b en hen internal f r _ face).elim
  · exact (DelayFields.component_ne r u ht _ j p b en hen f face).elim
  · change u ∈ (((Tile.Construction.Passes.Lift.CopyFamily.lftFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) r).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [plain_component_stock] at ht
    obtain ⟨native,member,rfl⟩ := Finset.mem_image.mp ht
    exact (lft_apart native member j p b en hen f r _ face).elim
  · change u ∈ (((Tile.Construction.Passes.Tdm.PassFamily.componentFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) r).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [plain_component_stock] at ht
    obtain ⟨native,member,rfl⟩ := Finset.mem_image.mp ht
    exact (tdm_apart native member j p b en hen f r _ face).elim
  · change u ∈ (((Tile.Construction.Family.F0Tdn.componentFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) r).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [plain_component_stock] at ht
    obtain ⟨native,member,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨native,member,rfl⟩

private theorem u0_component (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b)
    (internal : spellN j p b (inLab en) ≠ Tile.Construction.Passes.Tdn.Core.lo j p 3)
    (f : Fin 4)
    (face : u (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) =
      some (Tile.Construction.Frames.Frozen.label f (spellN j p b (inLab en)))) :
    ∃ r t, t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock ∧ u =
        Tile.Construction.Frames.Frozen.tile r t := by
  obtain ⟨fam,owned⟩ := (Tile.Construction.Family.Inventory.mem_stock
      (I := Tile.Construction.Labels.Inventory.r5Inventory) (t := u)).mp hu
  rcases Tile.Construction.Passes.Delay.DepositOldBoundary.nonF_or_F fam with nonF | ⟨r,rfl⟩
  · exact (nonF_face_ne fam (by intro r equal; cases equal; exact nonF)
      u owned j p b en hen internal f _ face).elim
  · obtain ⟨t,ht,equal⟩ := f_component r u owned j p b en hen internal f face
    exact ⟨r,t,ht,equal⟩

private theorem seam_station_ne (r : Fin 4) (q : Bool) (e : Direction 3)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b)
    (f : Fin 4) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamFork r q e ≠
        some (Tile.Construction.Frames.Frozen.label f (spellN j p b (inLab en))) := by
  intro face
  by_cases output : e = Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir r
  · subst e
    rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_output, Option.some.injEq] at face
    have separated := StationNamespace.Away.of_head StationNamespace.probe_sep
      (Tile.Construction.FrameZero.ProbeTailOwnClass.seam_headIn (r+2) q)
    exact separated.outside (face.symm ▸ StationNamespace.query_head j p b en hen f)
  · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output r q e output] at face
    have old : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork r q ∈
        (Tile.Construction.Labels.Inventory.r5Inventory.family
            (Tile.Construction.Labels.Inventory.Fam.z10b r)).stock := by
      change Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork r q ∈
          (Tile.Construction.Frames.Frozen.family r
          Tile.Construction.FrameZero.Z10BStructural.base).stock
      exact Tile.Construction.FrameZero.ApexSeamRepair.oldFork_mem_framed_base r q
    exact StationNamespace.Z10B.installed r _ old e _ face
      (StationNamespace.query_head j p b en hen f)

private theorem u5_component (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b)
    (internal : spellN j p b (inLab en) ≠ Tile.Construction.Passes.Tdn.Core.lo j p 3)
    (f : Fin 4)
    (face : u (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) =
      some (Tile.Construction.Frames.Frozen.label f (spellN j p b (inLab en)))) :
    ∃ r t, t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock ∧ u =
        Tile.Construction.Frames.Frozen.tile r t := by
  rcases (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff u).mp hu with
    ⟨old,_⟩ | ⟨r,q,_,rfl⟩
  · exact u0_component u old j p b en hen internal f face
  · exact (seam_station_ne r q _ j p b en hen f face).elim

private theorem station_owned (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ entsN p b) :
    strTile j p b en ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock := by
  apply Tile.Construction.Family.InstalledTdn.tdn_srcStation_mem j p b
      (Tile.Construction.Passes.Out.BtermLiftJ.P en.c,strTile j p b en)
  rw [Tile.Construction.Passes.Tdn.StructJ.srcStation_eq]
  have entry : (Tile.Construction.Passes.Out.BtermLiftJ.P en.c,en.t) ∈
      Tile.Construction.Passes.Tdn.StructJ.stationN p b := by
    rw [← Tile.Construction.Passes.Tdn.StructJ.entsN_map]
    exact List.mem_map_of_mem hen
  exact List.mem_map_of_mem entry

private theorem component_old (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock) (f : Fin 4) :
    Tile.Construction.Frames.Frozen.tile f t ∈
        Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock := by
  rw [Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock]
  apply Finset.mem_union_left
  apply (Tile.Construction.Family.Inventory.mem_stock
      (I := Tile.Construction.Labels.Inventory.r5Inventory)).mpr
  refine ⟨Tile.Construction.Labels.Inventory.Fam.f f,?_⟩
  change Tile.Construction.Frames.Frozen.tile f t ∈ (Tile.Construction.Family.F0.family f).stock
  rw [Tile.Construction.Passes.Delay.DepositOldBoundary.F_stock]
  apply Finset.mem_union_right
  change Tile.Construction.Frames.Frozen.tile f t ∈
    (((Tile.Construction.Family.F0Tdn.componentFamily.lift
        (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) f).lift
          Tile.Construction.Family.F0TaggedCore.render).stock
  rw [plain_component_stock]
  exact Finset.mem_image_of_mem _ ht

private theorem new_port_ne (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params)
    (r : Fin 4)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a).length)
        (e : Direction 3)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) (en : Ent) (hen : en ∈ entsN p b)
    (f : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairStock.newTile a r i e ≠
      some (Tile.Construction.Frames.Frozen.label f (spellN j p b (inLab en))) := by
  intro face
  rcases Tile.Construction.Passes.Delay.DepositRepairInternal.newTile_boundary_or_fresh a r i e _
      face with
    reset | ⟨n,fresh⟩ | ⟨d,l,_,_,boundary⟩
  · exact DelayFields.boundary_ne _ r j p b en hen f reset.2.2.symm
  · exact Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered_ne_old_face
      (Tile.Construction.Passes.Delay.DepositRepairStock.fields a n) r
          (Tile.Construction.Frames.Frozen.tile f (strTile j p b en))
      (component_old _ (station_owned j p b en hen) f)
      (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) _ (station_input j p b en hen f)
          fresh.symm
  · exact DelayFields.boundary_ne l r j p b en hen f boundary.symm

/-- The same complete physical tile at an original internal TDN receiving face.
All original parameters and source membership remain the exact public telescope. -/
theorem star_station_internal
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool)
    (en : Ent) (hen : en ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b)
    (internal : Tile.Construction.Passes.Tdn.StructJ.spellN j p b (inLab en) ≠
        Tile.Construction.Passes.Tdn.Core.lo j p 3)
    (f : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : u (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.StructJ.spellN j p
          b (inLab en)))) :
    u = Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdn.StationOrient.strTile j
        p b en) := by
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff u).mp hu with
      ⟨prior,_⟩ | new
  · obtain ⟨r,t,ht,rfl⟩ := u5_component u prior j p b en hen internal f face
    exact component_station_internal t ht j p b en hen internal f r face
  · obtain ⟨a,r,i,rfl⟩ := (Tile.Construction.Passes.Delay.DepositRepairStock.mem_N_iff u).mp new
    exact (new_port_ne a r i _ j p b en hen f face).elim

end Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver

/-! Designated native validation requests; no output is claimed here. -/
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.input_canon
#print axioms Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.input_canon
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.input_not_reset
#print axioms Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.input_not_reset
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.station_same
#print axioms Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.station_same
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.station_of_incoming_lo3
#print axioms
    Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.station_of_incoming_lo3
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.internal_ne_lo3
#print axioms Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.internal_ne_lo3
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.query_receives
#print axioms Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.query_receives
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.station_input
#print axioms Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.station_input
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.StationNamespace.probe_sep
#print axioms
    Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.StationNamespace.probe_sep
#check
    @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.StationNamespace.station_head
#print axioms
    Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.StationNamespace.station_head
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.StationNamespace.input_not_tagged_reset
#print axioms Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.StationNamespace.input_not_tagged_reset
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.StationNamespace.query_head
#print axioms
    Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.StationNamespace.query_head
#check
    @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.StationNamespace.query_ne_reset
#print axioms
    Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.StationNamespace.query_ne_reset
#check
    @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.StationNamespace.regular_free
#print axioms
    Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.StationNamespace.regular_free
#check
    @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.StationNamespace.Z10B.installed
#print axioms
    Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.StationNamespace.Z10B.installed
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_nat
#print axioms Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_nat
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_bits
#print axioms
    Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.noT_bits
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_name
#print axioms Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_name
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_name
#print axioms
    Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_name
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_north
#print axioms
    Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_north
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_guide
#print axioms
    Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_guide
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_label
#print axioms
    Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6_label
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_north
#print axioms
    Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_north
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_guide
#print axioms
    Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_guide
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_label
#print axioms
    Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_label
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.even_label
#print axioms
    Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.even_label
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.even_edge
#print axioms
    Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.even_edge
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.even_piece
#print axioms
    Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.even_piece
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.even_family
#print axioms
    Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.even_family
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_station
#print axioms
    Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_station
#check
    @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_reset_port
#print axioms
    Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_reset_port
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_reset_family
#print axioms Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.probe_reset_family
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.seal_port
#print axioms
    Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.seal_port
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.seal_family
#print axioms
    Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.seal_family
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6e_base
#print axioms
    Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6e_base
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.frame
#print axioms Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.frame
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6e_family
#print axioms
    Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.SourceAlphabet.q6e_family
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.canonical_hasT
#print axioms Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.canonical_hasT
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.query_hasT
#print axioms Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.query_hasT
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.seed_face_ne
#print axioms Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.seed_face_ne
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.nonF_face_ne
#print axioms Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.nonF_face_ne
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.internal_ne_route
#print axioms Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.internal_ne_route
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.component_station_internal
#print axioms
    Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.component_station_internal
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.DelayFields.boundary_ne
#print axioms
    Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.DelayFields.boundary_ne
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.DelayFields.component_ne
#print axioms
    Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.DelayFields.component_ne
#check @Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.star_station_internal
#print axioms Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.star_station_internal
