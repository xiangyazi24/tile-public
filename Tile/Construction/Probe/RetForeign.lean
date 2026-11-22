/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Labels.LabelHead
import Tile.Construction.Prefix.Source
import Tile.Construction.Seed.ForeignLabelCensus
import Tile.Construction.Return.DescriptorFacts
import Tile.Construction.Labels.LabelOwnershipR1Gates

/-!
# The receiver's PROBE, reset, RET and C′/D′ tiles are foreign

`docs/r5-m1m2-proof.md` §0.1: every tile of the receiver source lists
`ReceiverContext.probeMoves`, `resetMoves`, `retMoves` and `cdMoves` carries only foreign
labels (`Tile.Construction.Labels.LabelHead.Fg`): no SELECT store face and no SEED centre bond.
Each proof follows the actual label constructor of the list:

* PROBE stations: `Tile.Construction.Prefix.ProbeReader.labelSpell`, the terminal-fork repair, the
  lane frame and the P5 seam repair (`Tile.Construction.Prefix.ProbeTailDrivers.stationTileS`),
  through the generic `passSchedule_tiles` (a pass places only template tiles);
* reset: `Tile.Construction.Prefix.ProbeResetLN.spell` under
  `Tile.Construction.Prefix.ProbeTailDrivers.renderS`;
* RET: `Tile.Construction.Return.RetResidue.fS` (RACE55 `start`/`ain0` roles, else the repaired RET
  name with its side image), using the RET descriptor separation
  `Tile.Construction.Return.DescriptorFacts.retCodebookBF` and the retained prefix facts of
  `Tile.Construction.Seed.ForeignLabelCensus`;
* C′/D′: `Tile.Construction.Native.BoardS.nativeCd` (C′ input and KONN as RET, the side gate
  `Tile.Construction.Frames.FrozenBgateSides.key`, every other tile
  `Tile.Construction.Return.CdCoherence.spellCD`).

Only literal heads are decided; no stock, codebook or table is enumerated.
-/

set_option autoImplicit false

namespace Tile.Construction.Probe.RetForeign

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)
open Tile.Construction.Labels.LabelHead

/-! ## Literal heads -/

/-- A literal separating from the BF namespace and from the SEED/DRP labels. -/
def Lit (p : String) : Prop := Tile.Construction.Labels.SelExhaustion.BSep p ∧
    Tile.Construction.Seed.RootedNative.Sep p

instance (p : String) : Decidable (Lit p) := by unfold Lit; infer_instance

theorem fg_lit {p : String} (h : Lit p) : Fg p :=
  ⟨Or.inr (Or.inl ⟨p, "", h.1, by simp⟩), ⟨p, "", h.2, by simp⟩⟩

macro "fg_tac" : tactic =>
  `(tactic| repeat (first | apply Fg.append | exact fg_lit (by decide)))

/-- The four retained prefix facts give a SEED/DRP-separating stem. -/
theorem seedStem_of_safe {k : String} (hpos : 1 ≤ k.toList.length)
    (hS : k.toList.take 1 ≠ ['S']) (hn1 : 8 ≤ k.toList.length)
    (hD : k.toList.take 8 ≠ ("c43-r1-DRP:" : String).toList.take 8) :
    Tile.Construction.Seed.RootedNative.Stem k := by
  refine ⟨String.ofList (k.toList.take 8), String.ofList (k.toList.drop 8), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [String.toList_ofList]
    intro h
    rw [List.take_eq_nil_iff] at h
    rcases h with h | h
    · omega
    · rw [h] at hpos; simp at hpos
  · rw [String.toList_ofList]
    obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil (by
      intro h; rw [h] at hpos; simp at hpos : k.toList ≠ [])
    rw [hc] at hS ⊢
    simp only [List.take_succ_cons, List.head?_cons, ne_eq, Option.some.injEq]
    intro he
    apply hS
    simp [he]
  · rw [String.toList_ofList]
    intro h
    apply hD
    have hl : (k.toList.take 8).length = 8 := by simp; omega
    rw [List.prefix_iff_eq_take] at h
    rw [h, hl]
  · rw [String.toList_ofList]
    intro h
    have h1 := h.length_le
    rw [List.length_take] at h1
    have h2 : Tile.Construction.Seed.RootedNative.drpStem.length = 11 := by decide
    have h3 : min 8 k.toList.length ≤ 8 := Nat.min_le_left _ _
    omega
  · apply String.toList_injective
    simp [String.toList_append]

/-! ## RACE55 spellings -/

theorem fg_baseSpell (b : Tile.Construction.Race.Race55Source.BaseLabel) :
    Fg (Tile.Construction.Race.Race55Source.baseSpell b) := by
  rcases Tile.Construction.Seed.RootedNative.race55_base_prefix b with ⟨r, h⟩ | ⟨r, h⟩ | ⟨r, h⟩ | ⟨r, h⟩ |
      ⟨r, h⟩ | ⟨r, h⟩ | ⟨r, h⟩ <;> (rw [h]; exact (fg_lit (by decide)).append r)

theorem fg_race55Spell (g : Tile.Construction.Race.Race55Source.Label) :
    Fg (Tile.Construction.Race.Race55Source.spell g) := by
  unfold Tile.Construction.Race.Race55Source.spell Tile.Construction.Labels.SourceSpell.side
      Tile.Construction.Labels.SourceSpell.suffix
  exact (fg_baseSpell _).append _

theorem fgTile_race55 (i : Tile.Construction.Race.Race55Source.stringFamily.Index) :
    FgTile (Tile.Construction.Race.Race55Source.stringFamily.gen i) :=
  FgTile.lift _ fg_race55Spell (Tile.Construction.Race.Race55Source.typedFamily.gen i)

/-! ## RET -/

theorem fg_strip (k : Fin 290) :
    Fg (Tile.Construction.Return.SourceDecomposition.stripDriver
        (Tile.Construction.Return.RoleData.labelName k)) := by
  refine ⟨Or.inr (Or.inl ⟨_, "", (Tile.Construction.Return.DescriptorFacts.retCodebookBF k).2, by
      simp⟩), ?_⟩
  obtain ⟨hpos, hS, hn1, hD⟩ := Tile.Construction.Seed.RootedNative.stripDriver_prefix_safe k
  exact seedStem_of_safe hpos hS hn1 hD

theorem fg_repairName (k : Fin 290) : Fg (Tile.Construction.Return.SourceDecomposition.repairName
    k) :=
  (fg_strip k).append "#side0"

theorem fg_sideLabel_repair (s : Fin 4) (k : Fin 290) :
    Fg (Tile.Construction.Return.Side.sideLabel s
        (Tile.Construction.Return.SourceDecomposition.repairName k)) := by
  obtain ⟨tail', htail'⟩ :=
      Tile.Construction.Labels.ProbeTailStringReplacePrefix.replace_prefix_of_first_byte
      (Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k)) "#side0" "#side0"
      ("#side" ++ toString s.val) (by decide)
          (Tile.Construction.Seed.RootedNative.stripDriver_no_hash k)
  unfold Tile.Construction.Return.Side.sideLabel
  rw [show Tile.Construction.Return.SourceDecomposition.repairName k =
      Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k) ++ "#side0" from rfl, htail']
  exact (fg_strip k).append _

theorem fgTile_fN (frame s : Fin 4) (t : Tile.Construction.Return.Generated.PhysicalTile) :
    FgTile (Tile.Construction.Return.RetNativeJ.fN frame s t) := by
  unfold Tile.Construction.Return.RetNativeJ.fN
  apply FgTile.frame
  unfold Tile.Construction.Return.RetNativeJ.sideImg
  split_ifs with hs
  · exact FgTile.lift _ fg_repairName t
  · intro e l h
    unfold Tile.Construction.Return.Side.sideTile at h
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [GlueLift.liftTile_apply] at ha
    obtain ⟨k, _, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact fg_sideLabel_repair s k

theorem fgTile_fS (frame s : Fin 4) (t : Tile.Construction.Return.Generated.PhysicalTile) :
    FgTile (Tile.Construction.Return.RetResidue.fS frame s t) := by
  unfold Tile.Construction.Return.RetResidue.fS
  split
  · split_ifs
    · exact (fgTile_race55 _).frame frame
    · exact fgTile_fN frame s t
  · split_ifs
    · exact (fgTile_race55 _).frame frame
    · exact fgTile_fN frame s t

variable {code : CanonicalTargetCode 2} (hcode : code.Valid) (hseed : code.seed.length = 1)
  (context : Tile.Construction.Prefix.Source.ReceiverContext code)

theorem retMoves_fg : FgMoves (context.retMoves hcode hseed) := by
  unfold Tile.Construction.Prefix.Source.ReceiverContext.retMoves
      Tile.Construction.Return.RetNativeJ.schedR
  intro m hm
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hm
  dsimp only [Tile.Construction.Passes.Choice.mapMoveR]
  exact fgTile_fS 2 context.side x.2

/-! ## C′/D′ -/

theorem fg_portName (s : Fin 4) (p : Tile.Construction.Labels.CDprime.Port) :
    Fg (Tile.Construction.Return.CdCoherence.portName s p) := by
  cases p with
  | konn | dEntry | dCont | dStop | dGate =>
      exact (fg_lit (by decide)).append _
  | cEdge i | contEdge i =>
      exact (((fg_lit (by decide)).append _).append _).append _

theorem fgTile_spellCD (frame s : Fin 4) (t : PhysicalTile 3
    Tile.Construction.Labels.CDprime.Port) :
    FgTile (Tile.Construction.Return.CdCoherence.spellCD frame s t) := by
  unfold Tile.Construction.Return.CdCoherence.spellCD
  apply FgTile.frame
  intro e l h
  obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact fg_portName s a

/-- `c43-r1-BF<d>:north[north17[base,l` separates from every store head. -/
theorem storeSep_bfLow (d : Nat) (hd : d < 4) :
    StoreSep ("c43-r1-BF" ++ toString d ++ ":north[north17[base,l") := by
  intro i
  unfold Tile.Construction.Take.LastClosed.storeHead
  interval_cases d <;> fin_cases i <;> decide

theorem fg_bfLaunch (j : Fin 4) : Fg (Tile.Construction.Frames.FrozenBgate.bfLaunch j) := by
  have hd : Tile.Construction.Frames.FrozenBgate.bfIndex j < 4 := Nat.mod_lt _ (by decide)
  have he : Tile.Construction.Frames.FrozenBgate.bfLaunch j =
      ("c43-r1-BF" ++ toString (Tile.Construction.Frames.FrozenBgate.bfIndex j) ++
          ":north[north17[base,l") ++
        "o[e,e:kH.sel,3]]]" := by
    unfold Tile.Construction.Frames.FrozenBgate.bfLaunch
    simp only [String.append_assoc]
    rfl
  refine ⟨Or.inr (Or.inr ⟨_, _, storeSep_bfLow _ hd, he⟩), ?_⟩
  unfold Tile.Construction.Frames.FrozenBgate.bfLaunch
  simp only [String.append_assoc]
  exact ⟨"c43-r1-BF", _, by decide, rfl⟩

theorem fgTile_gateKey (s outer : Fin 4) : FgTile (Tile.Construction.Frames.FrozenBgateSides.key s
    outer) := by
  intro e l h
  unfold Tile.Construction.Frames.FrozenBgateSides.key at h
  split_ifs at h with he
  · have hl := (Option.some.inj h).symm
    subst hl
    unfold Tile.Construction.Frames.FrozenBgateSides.inputLabel
    apply Fg.label
    fg_tac
  · rcases Tile.Construction.Labels.LabelOwnershipR1Gates.frameKey_sound _ e l h with rfl | rfl
    · apply Fg.label; fg_tac
    · exact (fg_bfLaunch _).label _

theorem fgTile_nativeCd (s : Fin 4) (t : PhysicalTile 3 Tile.Construction.Labels.CDprime.Port) :
    FgTile (Tile.Construction.Native.BoardS.nativeCd s t) := by
  unfold Tile.Construction.Native.BoardS.nativeCd Tile.Construction.Native.BoardS.fCS'
      Tile.Construction.Family.GateFibre3.fCS
  split_ifs
  · exact fgTile_fS 2 s _
  · exact fgTile_gateKey s 2
  · unfold Tile.Construction.Native.BoardS.konnPatch
    split_ifs
    · exact fgTile_fS 2 s _
    · exact fgTile_spellCD 2 s t

theorem cdMoves_fg : FgMoves (context.cdMoves hcode hseed) := by
  unfold Tile.Construction.Prefix.Source.ReceiverContext.cdMoves
      Tile.Construction.Return.CdNativeJ.cdFullJ Tile.Construction.Return.CdNativeJ.cdSchedJ
    Tile.Construction.Return.CdNativeJ.routeJ Tile.Construction.Return.CdNativeJ.gateJ
  intro m hm
  simp only [List.map_append, List.map_map, List.mem_append, List.mem_map,
    List.mem_singleton, Function.comp_apply] at hm
  rcases hm with ⟨x, _, rfl⟩ | ⟨_, rfl, rfl⟩
  · exact fgTile_nativeCd context.side _
  · dsimp only [Tile.Construction.Return.CdNativeJ.mapM]
    exact fgTile_nativeCd context.side _

/-! ## The P5 rendering -/

theorem fgTile_sideZeroFork {t : PhysicalTile 3 String} (h : FgTile t) :
    FgTile (Tile.Construction.Prefix.InventoryRepair.sideZeroFork t) := by
  intro e l hl
  unfold Tile.Construction.Prefix.InventoryRepair.sideZeroFork at hl
  split_ifs at hl with he
  · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hl
    exact (h _ a ha).append _
  · exact h e l hl

theorem fgTile_oldFork (j : Fin 4) (p : Bool) : FgTile
    (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p) :=
  (fgTile_sideZeroFork (FgTile.lift _ fg_baseSpell _)).frame j

theorem fgTile_seamFork (j : Fin 4) (p : Bool) : FgTile
    (Tile.Construction.FrameZero.ApexSeamRepair.seamFork j p) := by
  intro e l hl
  unfold Tile.Construction.FrameZero.ApexSeamRepair.seamFork
      Tile.Construction.Prefix.ProbeTailForkReplacementDesign.newFork at hl
  split_ifs at hl
  · have := (Option.some.inj hl).symm
    subst this
    exact (fg_race55Spell _).label 2
  · exact fgTile_oldFork j p e l hl

theorem fgTile_seamRepair (j : Fin 4) {t : PhysicalTile 3 String} (h : FgTile t) :
    FgTile (Tile.Construction.FrameZero.ApexSeamRepair.seamRepair j t) := by
  unfold Tile.Construction.FrameZero.ApexSeamRepair.seamRepair
  split_ifs
  · exact fgTile_seamFork j true
  · exact fgTile_seamFork j false
  · exact h

theorem fgTile_renderS (s : Fin 4) {t : PhysicalTile 3 String} (h : FgTile t) :
    FgTile (Tile.Construction.Prefix.ProbeTailDrivers.renderS s t) := by
  unfold Tile.Construction.Prefix.ProbeTailDrivers.renderS
      Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
  exact fgTile_seamRepair 0 (fgTile_seamRepair 1 (fgTile_seamRepair 3 (h.frame _)))

/-! ## PROBE stations -/

theorem fg_probeLabel (l : Tile.Construction.Prefix.ProbeReader.Label) :
    Fg (Tile.Construction.Prefix.ProbeReader.labelSpell l) := by
  cases l with
  | north port =>
      cases port <;>
        (dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
            Tile.Construction.Prefix.ProbeReader.northPortSpell,
          Tile.Construction.Prefix.ProbeReader.northBase]; fg_tac)
  | guide p s port =>
      cases port <;>
        (dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
            Tile.Construction.Prefix.ProbeReader.guidePortSpell];
          fg_tac)
  | resetStart p key =>
      dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell]; fg_tac

theorem fgTile_stationTileS (s : Fin 4) (t : PhysicalTile 3
    Tile.Construction.Prefix.ProbeReader.Label) :
    FgTile (Tile.Construction.Prefix.ProbeTailDrivers.stationTileS s t) := by
  unfold Tile.Construction.Prefix.ProbeTailDrivers.stationTileS
  apply fgTile_renderS
  have hp : FgTile (Tile.Construction.Prefix.ProbeReader.physicalSpell t) := by
    intro e l h
    obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact fg_probeLabel a
  unfold Tile.Construction.FrameZero.Probe.repair
  split_ifs
  · exact fgTile_sideZeroFork hp
  · exact hp

/-- A pass places only (translated) template tiles. -/
theorem passSchedule_tiles {S : System 3 String}
    (D : Tile.Construction.Passes.Driver.Driver 3 String) (P : PhysicalTile 3 String → Prop)
    (h : ∀ s b, ∀ m ∈ D.template s b, P m.2) :
    ∀ (q : D.State) (w : List Bool), ∀ pl ∈ D.passSchedule S q w, P pl.tile := by
  intro q w
  induction w generalizing q with
  | nil => intro pl hpl; simp [Tile.Construction.Passes.Driver.Driver.passSchedule] at hpl
  | cons b w ih =>
      intro pl hpl
      rw [Tile.Construction.Passes.Driver.Driver.passSchedule_cons, List.mem_append] at hpl
      rcases hpl with hpl | hpl
      · unfold Tile.Construction.Passes.Driver.Driver.stationSchedule
          Tile.Construction.Passes.Driver.Driver.placed at hpl
        simp only [List.map_map, List.mem_map, Function.comp_apply] at hpl
        obtain ⟨m, hm, rfl⟩ := hpl
        exact h q b m hm
      · exact ih _ pl hpl

theorem probeMoves_fg (row : Fin (context.height+1)) :
    FgMoves (context.probeMoves hcode hseed row) := by
  unfold Tile.Construction.Prefix.Source.ReceiverContext.probeMoves
  intro m hm
  obtain ⟨pl, hpl, rfl⟩ := List.mem_map.mp hm
  refine passSchedule_tiles (S := Tile.Construction.Tower.History.simulator code hcode hseed) _
      FgTile ?_ _ _ pl hpl
  intro s b m hm
  unfold Tile.Construction.Prefix.ProbeTailDrivers.rowDriverS
      Tile.Construction.Passes.Driver.Driver.offset at hm
  simp only [List.mem_map] at hm
  obtain ⟨m0, hm0, rfl⟩ := hm
  unfold Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS at hm0
  simp only [List.mem_map] at hm0
  obtain ⟨m1, _, rfl⟩ := hm0
  exact fgTile_stationTileS _ _

/-! ## Reset -/

theorem fg_resetSpell (p : Tile.Construction.Prefix.ProbeResetLN.Port) :
    Fg (Tile.Construction.Prefix.ProbeResetLN.spell p) := by
  cases p with
  | launch p => exact fg_probeLabel (.north (.lo (!p) .head 3))
  | edge p ph i =>
      cases ph <;>
        (dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
            Tile.Construction.Prefix.ProbeResetLN.phaseStem]; fg_tac)
  | _ => dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]; fg_tac

theorem fgTile_resetFaces (r : Tile.Construction.Prefix.ProbeResetLN.Role) :
    FgTile (Tile.Construction.Prefix.ProbeResetLN.faces r) := by
  intro e l h
  obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact fg_resetSpell a

theorem resetMoves_fg (row : Fin context.height) :
    FgMoves (context.resetMoves hcode hseed row) := by
  unfold Tile.Construction.Prefix.Source.ReceiverContext.resetMoves
      Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleAtS
    Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleS
  intro m hm
  simp only [List.map_map, List.mem_map, Function.comp_apply] at hm
  obtain ⟨pl, hpl, rfl⟩ := hm
  rw [List.mem_append, List.mem_append] at hpl
  rcases hpl with (hpl | hpl) | hpl
  · unfold Tile.Construction.Prefix.ProbeTailDrivers.tailMovesS at hpl
    simp only [List.map_map, List.mem_map, List.map_append, List.mem_append,
      List.mem_singleton, Function.comp_apply] at hpl
    rcases hpl with ⟨i, _, rfl⟩ | ⟨_, rfl, rfl⟩
    · exact fgTile_renderS _ (fgTile_resetFaces _)
    · exact fgTile_renderS _ (fgTile_resetFaces _)
  · refine passSchedule_tiles (S := Tile.Construction.Tower.History.simulator code hcode hseed) _
      FgTile ?_ _ _ pl
      hpl
    intro q b x hx
    unfold Tile.Construction.Prefix.ProbeTailDrivers.resetDriverS
        Tile.Construction.Passes.Driver.Driver.offset at hx
    simp only [List.mem_map] at hx
    obtain ⟨x0, hx0, rfl⟩ := hx
    unfold Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS
        Tile.Construction.Prefix.ProbeTailDrivers.colS at hx0
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx0
    apply fgTile_renderS
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with (hy | hy) | rfl
    · split at hy <;> (obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy; exact fgTile_resetFaces _)
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy; exact fgTile_resetFaces _
    · exact fgTile_resetFaces _
  · unfold Tile.Construction.Prefix.ProbeTailDrivers.headMovesS at hpl
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hpl
    obtain ⟨i, _, rfl⟩ := hpl
    exact fgTile_renderS _ (fgTile_resetFaces _)

#print axioms seedStem_of_safe
#print axioms fgTile_fS
#print axioms retMoves_fg
#print axioms fgTile_nativeCd
#print axioms cdMoves_fg
#print axioms fgTile_renderS
#print axioms probeMoves_fg
#print axioms resetMoves_fg

end Tile.Construction.Probe.RetForeign
