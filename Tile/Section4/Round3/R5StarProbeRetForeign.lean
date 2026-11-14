/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarLabelHead
import Tile.Section4.Round3.R5StarSource
import Tile.Section4.Round3.R5ForeignLabelCensus
import Tile.Section4.U4.ReturnDescriptorFacts
import Tile.Section4.U4.R5LabelOwnershipR1Gates

/-!
# The receiver's PROBE, reset, RET and C′/D′ tiles are foreign

`docs/r5-m1m2-proof.md` §0.1: every tile of the receiver source lists
`ReceiverContext.probeMoves`, `resetMoves`, `retMoves` and `cdMoves` carries only foreign
labels (`R5StarLabelHead.Fg`): no SELECT store face and no SEED centre bond.  Each proof
follows the actual label constructor of the list:

* PROBE stations: `Q6StructuralProbeReader.labelSpell`, the terminal-fork repair, the lane
  frame and the P5 seam repair (`P5TDrivers.stationTileS`), through the generic
  `passSchedule_tiles` (a pass places only template tiles);
* reset: `Q6StructuralProbeResetLN.spell` under `P5TDrivers.renderS`;
* RET: `R5RetResidue.fS` (RACE55 `start`/`ain0` roles, else the repaired RET name with its
  side image), using the RET descriptor separation `ReturnDescriptorFacts.retCodebookBF`
  and the retained prefix facts of `R5ForeignLabelCensus`;
* C′/D′: `R5NativeBoardS.nativeCd` (C′ input and KONN as RET, the side gate
  `FrozenBgateSideFrames.key`, every other tile `R5CdCoherence.spellCD`).

Only literal heads are decided; no stock, codebook or table is enumerated.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarProbeRetForeign

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Section4.U4
open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)
open R5StarLabelHead

/-! ## Literal heads -/

/-- A literal separating from the BF namespace and from the SEED/DRP labels. -/
def Lit (p : String) : Prop := R5SelExhaustion.BSep p ∧ R5SeedRootedNative.Sep p

instance (p : String) : Decidable (Lit p) := by unfold Lit; infer_instance

theorem fg_lit {p : String} (h : Lit p) : Fg p :=
  ⟨Or.inr (Or.inl ⟨p, "", h.1, by simp⟩), ⟨p, "", h.2, by simp⟩⟩

macro "fg_tac" : tactic =>
  `(tactic| repeat (first | apply Fg.append | exact fg_lit (by decide)))

/-- The four retained prefix facts give a SEED/DRP-separating stem. -/
theorem seedStem_of_safe {k : String} (hpos : 1 ≤ k.toList.length)
    (hS : k.toList.take 1 ≠ ['S']) (hn1 : 8 ≤ k.toList.length)
    (hD : k.toList.take 8 ≠ ("c43-r1-DRP:" : String).toList.take 8) :
    R5SeedRootedNative.Stem k := by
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
    have h2 : R5SeedRootedNative.drpStem.length = 11 := by decide
    have h3 : min 8 k.toList.length ≤ 8 := Nat.min_le_left _ _
    omega
  · apply String.toList_injective
    simp [String.toList_append]

/-! ## RACE55 spellings -/

theorem fg_baseSpell (b : Race55Source.BaseLabel) : Fg (Race55Source.baseSpell b) := by
  rcases R5SeedRootedNative.race55_base_prefix b with ⟨r, h⟩ | ⟨r, h⟩ | ⟨r, h⟩ | ⟨r, h⟩ |
      ⟨r, h⟩ | ⟨r, h⟩ | ⟨r, h⟩ <;> (rw [h]; exact (fg_lit (by decide)).append r)

theorem fg_race55Spell (g : Race55Source.Label) : Fg (Race55Source.spell g) := by
  unfold Race55Source.spell SourceSpell.side SourceSpell.suffix
  exact (fg_baseSpell _).append _

theorem fgTile_race55 (i : Race55Source.stringFamily.Index) :
    FgTile (Race55Source.stringFamily.gen i) :=
  FgTile.lift _ fg_race55Spell (Race55Source.typedFamily.gen i)

/-! ## RET -/

theorem fg_strip (k : Fin 290) :
    Fg (ReturnStructural.stripDriver (ReturnRoleData.labelName k)) := by
  refine ⟨Or.inr (Or.inl ⟨_, "", (ReturnDescriptorFacts.retCodebookBF k).2, by simp⟩), ?_⟩
  obtain ⟨hpos, hS, hn1, hD⟩ := R5SeedRootedNative.stripDriver_prefix_safe k
  exact seedStem_of_safe hpos hS hn1 hD

theorem fg_repairName (k : Fin 290) : Fg (ReturnStructural.repairName k) :=
  (fg_strip k).append "#side0"

theorem fg_sideLabel_repair (s : Fin 4) (k : Fin 290) :
    Fg (ReturnSideStructural.sideLabel s (ReturnStructural.repairName k)) := by
  obtain ⟨tail', htail'⟩ := R5P5StringReplacePrefix.replace_prefix_of_first_byte
      (ReturnStructural.stripDriver (ReturnRoleData.labelName k)) "#side0" "#side0"
      ("#side" ++ toString s.val) (by decide) (R5SeedRootedNative.stripDriver_no_hash k)
  unfold ReturnSideStructural.sideLabel
  rw [show ReturnStructural.repairName k =
      ReturnStructural.stripDriver (ReturnRoleData.labelName k) ++ "#side0" from rfl, htail']
  exact (fg_strip k).append _

theorem fgTile_fN (frame s : Fin 4) (t : PassDriverReturnGenerated.PhysicalTile) :
    FgTile (R5RetNativeJ.fN frame s t) := by
  unfold R5RetNativeJ.fN
  apply FgTile.frame
  unfold R5RetNativeJ.sideImg
  split_ifs with hs
  · exact FgTile.lift _ fg_repairName t
  · intro e l h
    unfold ReturnSideStructural.sideTile at h
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [GlueLift.liftTile_apply] at ha
    obtain ⟨k, _, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact fg_sideLabel_repair s k

theorem fgTile_fS (frame s : Fin 4) (t : PassDriverReturnGenerated.PhysicalTile) :
    FgTile (R5RetResidue.fS frame s t) := by
  unfold R5RetResidue.fS
  split
  · split_ifs
    · exact (fgTile_race55 _).frame frame
    · exact fgTile_fN frame s t
  · split_ifs
    · exact (fgTile_race55 _).frame frame
    · exact fgTile_fN frame s t

variable {code : CanonicalTargetCode 2} (hcode : code.Valid) (hseed : code.seed.length = 1)
  (context : R5StarSource.ReceiverContext code)

theorem retMoves_fg : FgMoves (context.retMoves hcode hseed) := by
  unfold R5StarSource.ReceiverContext.retMoves R5RetNativeJ.schedR
  intro m hm
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hm
  dsimp only [PassDriverChoice.mapMoveR]
  exact fgTile_fS 2 context.side x.2

/-! ## C′/D′ -/

theorem fg_portName (s : Fin 4) (p : CDprimeStructural.Port) :
    Fg (R5CdCoherence.portName s p) := by
  cases p with
  | konn | dEntry | dCont | dStop | dGate =>
      exact (fg_lit (by decide)).append _
  | cEdge i | contEdge i =>
      exact (((fg_lit (by decide)).append _).append _).append _

theorem fgTile_spellCD (frame s : Fin 4) (t : PhysicalTile 3 CDprimeStructural.Port) :
    FgTile (R5CdCoherence.spellCD frame s t) := by
  unfold R5CdCoherence.spellCD
  apply FgTile.frame
  intro e l h
  obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact fg_portName s a

/-- `c43-r1-BF<d>:north[north17[base,l` separates from every store head. -/
theorem storeSep_bfLow (d : Nat) (hd : d < 4) :
    StoreSep ("c43-r1-BF" ++ toString d ++ ":north[north17[base,l") := by
  intro i
  unfold R5TakeLastClosed.storeHead
  interval_cases d <;> fin_cases i <;> decide

theorem fg_bfLaunch (j : Fin 4) : Fg (FrozenBgateFrames.bfLaunch j) := by
  have hd : FrozenBgateFrames.bfIndex j < 4 := Nat.mod_lt _ (by decide)
  have he : FrozenBgateFrames.bfLaunch j =
      ("c43-r1-BF" ++ toString (FrozenBgateFrames.bfIndex j) ++ ":north[north17[base,l") ++
        "o[e,e:kH.sel,3]]]" := by
    unfold FrozenBgateFrames.bfLaunch
    simp only [String.append_assoc]
    rfl
  refine ⟨Or.inr (Or.inr ⟨_, _, storeSep_bfLow _ hd, he⟩), ?_⟩
  unfold FrozenBgateFrames.bfLaunch
  simp only [String.append_assoc]
  exact ⟨"c43-r1-BF", _, by decide, rfl⟩

theorem fgTile_gateKey (s outer : Fin 4) : FgTile (FrozenBgateSideFrames.key s outer) := by
  intro e l h
  unfold FrozenBgateSideFrames.key at h
  split_ifs at h with he
  · have hl := (Option.some.inj h).symm
    subst hl
    unfold FrozenBgateSideFrames.inputLabel
    apply Fg.label
    fg_tac
  · rcases R5LabelOwnershipR1Gates.frameKey_sound _ e l h with rfl | rfl
    · apply Fg.label; fg_tac
    · exact (fg_bfLaunch _).label _

theorem fgTile_nativeCd (s : Fin 4) (t : PhysicalTile 3 CDprimeStructural.Port) :
    FgTile (R5NativeBoardS.nativeCd s t) := by
  unfold R5NativeBoardS.nativeCd R5NativeBoardS.fCS' R5GateFibre3.fCS
  split_ifs
  · exact fgTile_fS 2 s _
  · exact fgTile_gateKey s 2
  · unfold R5NativeBoardS.konnPatch
    split_ifs
    · exact fgTile_fS 2 s _
    · exact fgTile_spellCD 2 s t

theorem cdMoves_fg : FgMoves (context.cdMoves hcode hseed) := by
  unfold R5StarSource.ReceiverContext.cdMoves R5CdNativeJ.cdFullJ R5CdNativeJ.cdSchedJ
    R5CdNativeJ.routeJ R5CdNativeJ.gateJ
  intro m hm
  simp only [List.map_append, List.map_map, List.mem_append, List.mem_map,
    List.mem_singleton, Function.comp_apply] at hm
  rcases hm with ⟨x, _, rfl⟩ | ⟨_, rfl, rfl⟩
  · exact fgTile_nativeCd context.side _
  · dsimp only [R5CdNativeJ.mapM]
    exact fgTile_nativeCd context.side _

/-! ## The P5 rendering -/

theorem fgTile_sideZeroFork {t : PhysicalTile 3 String} (h : FgTile t) :
    FgTile (Q6InventoryRepair.sideZeroFork t) := by
  intro e l hl
  unfold Q6InventoryRepair.sideZeroFork at hl
  split_ifs at hl with he
  · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hl
    exact (h _ a ha).append _
  · exact h e l hl

theorem fgTile_oldFork (j : Fin 4) (p : Bool) : FgTile (P5ForkReplacementDesign.oldFork j p) :=
  (fgTile_sideZeroFork (FgTile.lift _ fg_baseSpell _)).frame j

theorem fgTile_seamFork (j : Fin 4) (p : Bool) : FgTile (P5SeamRepair.seamFork j p) := by
  intro e l hl
  unfold P5SeamRepair.seamFork P5ForkReplacementDesign.newFork at hl
  split_ifs at hl
  · have := (Option.some.inj hl).symm
    subst this
    exact (fg_race55Spell _).label 2
  · exact fgTile_oldFork j p e l hl

theorem fgTile_seamRepair (j : Fin 4) {t : PhysicalTile 3 String} (h : FgTile t) :
    FgTile (P5SeamRepair.seamRepair j t) := by
  unfold P5SeamRepair.seamRepair
  split_ifs
  · exact fgTile_seamFork j true
  · exact fgTile_seamFork j false
  · exact h

theorem fgTile_renderS (s : Fin 4) {t : PhysicalTile 3 String} (h : FgTile t) :
    FgTile (P5TDrivers.renderS s t) := by
  unfold P5TDrivers.renderS P5SeamRepair.seamRepairAll
  exact fgTile_seamRepair 0 (fgTile_seamRepair 1 (fgTile_seamRepair 3 (h.frame _)))

/-! ## PROBE stations -/

theorem fg_probeLabel (l : Q6StructuralProbeReader.Label) :
    Fg (Q6StructuralProbeReader.labelSpell l) := by
  cases l with
  | north port =>
      cases port <;>
        (dsimp only [Q6StructuralProbeReader.labelSpell, Q6StructuralProbeReader.northPortSpell,
          Q6StructuralProbeReader.northBase]; fg_tac)
  | guide p s port =>
      cases port <;>
        (dsimp only [Q6StructuralProbeReader.labelSpell, Q6StructuralProbeReader.guidePortSpell];
          fg_tac)
  | resetStart p key =>
      dsimp only [Q6StructuralProbeReader.labelSpell]; fg_tac

theorem fgTile_stationTileS (s : Fin 4) (t : PhysicalTile 3 Q6StructuralProbeReader.Label) :
    FgTile (P5TDrivers.stationTileS s t) := by
  unfold P5TDrivers.stationTileS
  apply fgTile_renderS
  have hp : FgTile (Q6StructuralProbeReader.physicalSpell t) := by
    intro e l h
    obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact fg_probeLabel a
  unfold Z10BStructuralProbe.repair
  split_ifs
  · exact fgTile_sideZeroFork hp
  · exact hp

/-- A pass places only (translated) template tiles. -/
theorem passSchedule_tiles {S : System 3 String}
    (D : PassDriver.Driver 3 String) (P : PhysicalTile 3 String → Prop)
    (h : ∀ s b, ∀ m ∈ D.template s b, P m.2) :
    ∀ (q : D.State) (w : List Bool), ∀ pl ∈ D.passSchedule S q w, P pl.tile := by
  intro q w
  induction w generalizing q with
  | nil => intro pl hpl; simp [PassDriver.Driver.passSchedule] at hpl
  | cons b w ih =>
      intro pl hpl
      rw [PassDriver.Driver.passSchedule_cons, List.mem_append] at hpl
      rcases hpl with hpl | hpl
      · unfold PassDriver.Driver.stationSchedule PassDriver.Driver.placed at hpl
        simp only [List.map_map, List.mem_map, Function.comp_apply] at hpl
        obtain ⟨m, hm, rfl⟩ := hpl
        exact h q b m hm
      · exact ih _ pl hpl

theorem probeMoves_fg (row : Fin (context.height+1)) :
    FgMoves (context.probeMoves hcode hseed row) := by
  unfold R5StarSource.ReceiverContext.probeMoves
  intro m hm
  obtain ⟨pl, hpl, rfl⟩ := List.mem_map.mp hm
  refine passSchedule_tiles (S := R5StarHistory.simulator code hcode hseed) _ FgTile ?_ _ _ pl hpl
  intro s b m hm
  unfold P5TDrivers.rowDriverS PassDriver.Driver.offset at hm
  simp only [List.mem_map] at hm
  obtain ⟨m0, hm0, rfl⟩ := hm
  unfold P5TDrivers.probeDriverS at hm0
  simp only [List.mem_map] at hm0
  obtain ⟨m1, _, rfl⟩ := hm0
  exact fgTile_stationTileS _ _

/-! ## Reset -/

theorem fg_resetSpell (p : Q6StructuralProbeResetLN.Port) :
    Fg (Q6StructuralProbeResetLN.spell p) := by
  cases p with
  | launch p => exact fg_probeLabel (.north (.lo (!p) .head 3))
  | edge p ph i =>
      cases ph <;>
        (dsimp only [Q6StructuralProbeResetLN.spell, Q6StructuralProbeResetLN.phaseStem]; fg_tac)
  | _ => dsimp only [Q6StructuralProbeResetLN.spell]; fg_tac

theorem fgTile_resetFaces (r : Q6StructuralProbeResetLN.Role) :
    FgTile (Q6StructuralProbeResetLN.faces r) := by
  intro e l h
  obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact fg_resetSpell a

theorem resetMoves_fg (row : Fin context.height) :
    FgMoves (context.resetMoves hcode hseed row) := by
  unfold R5StarSource.ReceiverContext.resetMoves P5TDrivers.resetScheduleAtS
    P5TDrivers.resetScheduleS
  intro m hm
  simp only [List.map_map, List.mem_map, Function.comp_apply] at hm
  obtain ⟨pl, hpl, rfl⟩ := hm
  rw [List.mem_append, List.mem_append] at hpl
  rcases hpl with (hpl | hpl) | hpl
  · unfold P5TDrivers.tailMovesS at hpl
    simp only [List.map_map, List.mem_map, List.map_append, List.mem_append,
      List.mem_singleton, Function.comp_apply] at hpl
    rcases hpl with ⟨i, _, rfl⟩ | ⟨_, rfl, rfl⟩
    · exact fgTile_renderS _ (fgTile_resetFaces _)
    · exact fgTile_renderS _ (fgTile_resetFaces _)
  · refine passSchedule_tiles (S := R5StarHistory.simulator code hcode hseed) _ FgTile ?_ _ _ pl
      hpl
    intro q b x hx
    unfold P5TDrivers.resetDriverS PassDriver.Driver.offset at hx
    simp only [List.mem_map] at hx
    obtain ⟨x0, hx0, rfl⟩ := hx
    unfold P5TDrivers.returnDriverS P5TDrivers.colS at hx0
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx0
    apply fgTile_renderS
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with (hy | hy) | rfl
    · split at hy <;> (obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy; exact fgTile_resetFaces _)
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy; exact fgTile_resetFaces _
    · exact fgTile_resetFaces _
  · unfold P5TDrivers.headMovesS at hpl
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

end Tile.Section4.Round3.R5StarProbeRetForeign
