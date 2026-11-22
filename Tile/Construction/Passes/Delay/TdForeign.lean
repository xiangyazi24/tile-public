/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Labels.LabelHead
public import Tile.Construction.Passes.Out.OutgoingSource
public import Tile.Construction.Labels.SelExhaustion
public import Tile.Construction.Seed.ForeignLabelCensusHard

@[expose] public section


/-!
# Outgoing DELAY, TDM and TDN source pieces carry only foreign labels

For every frame `j` and every source constructor argument, every tile placed by the actual
outgoing source pieces `delayStation`, `delayIdle`, `delayNew`, `delayTail`, `tdmStation`,
`tdmRoute`, `tdnStation`, `tdnRoute`
(`Tile.Construction.Passes.Out.OutgoingSource.SourcePiece.moves`) has only foreign labels
(`Tile.Construction.Labels.LabelHead.FgTile`): neither a SELECT store face nor the SEED centre bond.

* DELAY: every old label is `taggedSpell` of a DELAY label constructor (both existing stem
  walks, `delay_taggedSpell_stem`); the repaired deposit prefix's fresh labels begin with the
  literal `!` (`Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase`); the renderer only
  appends frame tags.
* TDM/TDN stations: the native station walk, the outer shear, the bridge chains, the guide
  and the fork are covered by the existing TDM/TDN tile walks of both censuses.
* TDM/TDN routes: uniform label maps `tdmRouteSpell` / `Tile.Construction.Passes.Tdn.RouteJ.spellT`,
  whose every value is a route label, a shear spelling or the literal `<missing-crossing>`.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.TdForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Labels.LabelHead

/-- Two stem walks give a foreign tile. -/
theorem fgTile_of {t : TileType 3 (GluePort String)}
    (h1 : ∀ e l, t e = some l → Tile.Construction.Labels.BFNamespaceCensus.Stem l)
    (h2 : ∀ e l, t e = some l → Tile.Construction.Seed.RootedNative.Stem l) : FgTile t :=
  fun e l h => Fg.of_stems (h1 e l h) (h2 e l h)

theorem fgMoves_map {α : Type} (xs : List α) (f : α → Position 3 × TileType 3 (GluePort String))
    (h : ∀ a ∈ xs, FgTile (f a).2) : FgMoves (xs.map f) := by
  intro m hm
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
  exact h a ha

/-! ## DELAY -/

theorem tagged_fg (a : Tile.Construction.Passes.Delay.Core.Label) :
    Fg (Tile.Construction.Family.F0DelayTagged.taggedSpell a).1 :=
  Fg.of_stems (Tile.Construction.Labels.BFNamespaceCensus.FLCTrv.delay_taggedSpell_stem a)
    (Tile.Construction.Seed.RootedNative.FLCTrv.delay_taggedSpell_stem a)

/-- The DELAY renderer appends at most a frame tag. -/
theorem renderTile_fg (j : Fin 4) (t : PhysicalTile 3 (String × Fin 4))
    (h : ∀ e g, t e = some g → Fg g.1) :
        FgTile (Tile.Construction.Passes.Delay.DepositRepairStock.renderTile j t) := by
  intro e l hl
  unfold Tile.Construction.Passes.Delay.DepositRepairStock.renderTile at hl
  rw [GlueLift.liftTile_apply, Tile.Construction.Family.FrameAction.rotateTile_apply,
      Option.map_map] at hl
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hl
  have hg1 := h _ g hg
  simp only [Function.comp_apply, Tile.Construction.Family.FrameAction.standard_rotLabel,
      Tile.Construction.Family.FrameAction.tagAdd,
    Equiv.coe_fn_mk, Tile.Construction.Family.F0DelayTagged.render]
  split
  · exact hg1
  · exact (hg1.append _).append _

theorem delayTile_fg (j : Fin 4) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :
    FgTile (delayTile j t) := by
  apply renderTile_fg
  intro e g hg
  rw [GlueLift.liftTile_apply] at hg
  obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp hg
  exact tagged_fg a

theorem bangs_eq : Tile.Construction.Passes.Delay.DepositRepairLabels.bangs =
    "!" ++ String.ofList (List.replicate Tile.Construction.Passes.Delay.DepositRepairLabels.M
        '!') := by
  apply String.toList_injective
  simp [Tile.Construction.Passes.Delay.DepositRepairLabels.bangs, String.toList_append,
      List.replicate_succ]

/-- The repaired deposit prefix's fresh labels begin with `!`. -/
theorem fresh_fg (x : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields) :
    Fg (Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase x) := by
  unfold Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase
  rw [bangs_eq, String.append_assoc, String.append_assoc]
  exact Fg.append (Fg.of_stems (Tile.Construction.Labels.BFNamespaceCensus.Stem.lit (by decide))
    (Tile.Construction.Seed.RootedNative.Stem.lit (by decide))) _

theorem newTagged_fg (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a).length) :
    ∀ e g, Tile.Construction.Passes.Delay.DepositRepairStock.newTaggedTile a i e = some g →
        Fg g.1 := by
  intro e g hg
  unfold Tile.Construction.Passes.Delay.DepositRepairStock.newTaggedTile
      Tile.Construction.Passes.Delay.DepositRepairStock.serialPort at hg
  split_ifs at hg
  · cases hg
    unfold Tile.Construction.Passes.Delay.DepositRepairStock.newInput
    split
    · exact tagged_fg _
    · exact fresh_fg _
  · have hout : ∀ d g', Tile.Construction.Passes.Delay.DepositRepairStock.newOutput a i =
      some (d, g') → Fg g'.1 := by
      intro d g' h
      unfold Tile.Construction.Passes.Delay.DepositRepairStock.newOutput at h
      split at h
      · cases h; exact fresh_fg _
      · obtain ⟨dg, -, hdg⟩ := Option.map_eq_some_iff.mp h
        cases hdg; exact tagged_fg _
    rcases ho : Tile.Construction.Passes.Delay.DepositRepairStock.newOutput a i with _ | ⟨d, g'⟩
    · rw [ho] at hg; cases hg
    · rw [ho] at hg
      simp only at hg
      split_ifs at hg
      cases hg
      exact hout d _ ho

theorem delayStation_fg (j : Fin 4) (run : DelayRun) (c : Fin run.word.bits.length) :
    FgMoves ((SourcePiece.delayStation run c).moves j) :=
  fgMoves_map _ _ fun _ _ => delayTile_fg j _

theorem delayIdle_fg (j : Fin 4) (run : DelayRun) (phase : Nat) (key : run.key = .idle phase) :
    FgMoves ((SourcePiece.delayIdle run phase key).moves j) :=
  fgMoves_map _ _ fun _ _ => delayTile_fg j _

theorem delayNew_fg (j : Fin 4) (run : DelayRun)
    (deposit : ∃ phase bit first final, run.key = .deposit phase bit first final) :
    FgMoves ((SourcePiece.delayNew run deposit).moves j) :=
  fgMoves_map _ _ fun i _ => renderTile_fg j _ (newTagged_fg _ i)

theorem delayTail_fg (j : Fin 4) (run : DelayRun)
    (deposit : ∃ phase bit first final, run.key = .deposit phase bit first final)
    (continuing : Tile.Construction.Passes.Delay.West.continuing run.key = true) :
    FgMoves ((SourcePiece.delayTail run deposit continuing).moves j) :=
  fgMoves_map _ _ fun _ _ => delayTile_fg j _

/-! ## TDM -/

section TdmBF
open Tile.Construction.Labels.BFNamespaceCensus.FLCTdm.TdmHard

theorem bf_tdmStation (pass : Tile.Construction.Passes.Tdm.Core.Pass) (mode p b : Bool) :
    ∀ m ∈ Tile.Construction.Passes.Out.OutgoingSource.tdmStation pass mode p b, TileStem m.2 := by
  intro m hm
  unfold Tile.Construction.Passes.Out.OutgoingSource.tdmStation at hm
  simp only [List.mem_append, List.mem_singleton] at hm
  have hbridge : ∀ dir k, TileStem (Tile.Construction.Passes.Tdm.StationShear.bridgeTile pass mode p
      b dir k) := by
    intro dir k
    unfold Tile.Construction.Passes.Tdm.StationShear.bridgeTile
    split <;> exact ite_stem (shearBridgeTile_stem _ _ _ _) (shearBridgeTile_stem _ _ _ _)
  have hmoved : ∀ x ∈ Tile.Construction.Passes.Tdm.North.nativeStation pass mode p b,
      TileStem (Tile.Construction.Passes.Tdm.StationShear.outerBaseMove pass mode p b x).2 :=
          fun x hx =>
    outerBaseMoves_stem pass mode p b _ (List.mem_map_of_mem hx)
  rcases hm with (hm | hm) | rfl
  · obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp hm
    try dsimp only at hm
    split_ifs at hm
    · rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hm
        dsimp only
        exact hbridge _ k
      · rw [List.mem_singleton.mp hm]; exact hmoved x hx
    · rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hm
        dsimp only
        exact hbridge _ k
      · rw [List.mem_singleton.mp hm]; exact hmoved x hx
    · rw [List.mem_singleton.mp hm]; exact hmoved x hx
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
    exact liftTile_stem _ (fun g => modeSpell_stem (guidePortSpell_stem _ _ _) _) _
  · unfold Tile.Construction.Passes.Tdm.ForkFamily.forkTile
    apply tile3_stem
    · exact modeSpell_stem (guidePortSpell_stem _ _ _) _
    · exact lo_stem _ _ _ _
    · unfold Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling
      apply modeSpell_stem
      bf_stem_tac

theorem bf_tdmRouteSpell (pass : Tile.Construction.Passes.Tdm.Core.Pass) (mode p : Bool) :
    ∀ l, Tile.Construction.Labels.BFNamespaceCensus.Stem (tdmRouteSpell pass mode p l) := by
  intro l
  cases l <;> simp only [tdmRouteSpell] <;>
    first
    | exact Tile.Construction.Labels.BFNamespaceCensus.Stem.lit (by decide)
    | bf_route_lab

end TdmBF

section TdmSD
open Tile.Construction.Seed.RootedNative.FLCTdm.TdmHard

theorem sd_tdmStation (pass : Tile.Construction.Passes.Tdm.Core.Pass) (mode p b : Bool) :
    ∀ m ∈ Tile.Construction.Passes.Out.OutgoingSource.tdmStation pass mode p b, TileStem m.2 := by
  intro m hm
  unfold Tile.Construction.Passes.Out.OutgoingSource.tdmStation at hm
  simp only [List.mem_append, List.mem_singleton] at hm
  have hbridge : ∀ dir k, TileStem (Tile.Construction.Passes.Tdm.StationShear.bridgeTile pass mode p
      b dir k) := by
    intro dir k
    unfold Tile.Construction.Passes.Tdm.StationShear.bridgeTile
    split <;> exact ite_stem (shearBridgeTile_stem _ _ _ _) (shearBridgeTile_stem _ _ _ _)
  have hmoved : ∀ x ∈ Tile.Construction.Passes.Tdm.North.nativeStation pass mode p b,
      TileStem (Tile.Construction.Passes.Tdm.StationShear.outerBaseMove pass mode p b x).2 :=
          fun x hx =>
    outerBaseMoves_stem pass mode p b _ (List.mem_map_of_mem hx)
  rcases hm with (hm | hm) | rfl
  · obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp hm
    try dsimp only at hm
    split_ifs at hm
    · rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hm
        dsimp only
        exact hbridge _ k
      · rw [List.mem_singleton.mp hm]; exact hmoved x hx
    · rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hm
        dsimp only
        exact hbridge _ k
      · rw [List.mem_singleton.mp hm]; exact hmoved x hx
    · rw [List.mem_singleton.mp hm]; exact hmoved x hx
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
    exact liftTile_stem _ (fun g => modeSpell_stem (guidePortSpell_stem _ _ _) _) _
  · unfold Tile.Construction.Passes.Tdm.ForkFamily.forkTile
    apply tile3_stem
    · exact modeSpell_stem (guidePortSpell_stem _ _ _) _
    · exact lo_stem _ _ _ _
    · unfold Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling
      apply modeSpell_stem
      stem_tac

theorem sd_tdmRouteSpell (pass : Tile.Construction.Passes.Tdm.Core.Pass) (mode p : Bool) :
    ∀ l, Tile.Construction.Seed.RootedNative.Stem (tdmRouteSpell pass mode p l) := by
  intro l
  cases l <;> simp only [tdmRouteSpell] <;>
    first
    | exact Tile.Construction.Seed.RootedNative.Stem.lit (by decide)
    | route_lab

end TdmSD

/-- Every tile of a TDN route body is the label map applied to a role tile. -/
theorem routeBody_tile {L' : Type} [DecidableEq L']
    (M : PhysicalTile 3 Tile.Construction.Passes.Lift.Lift1RouteJ.LR → PhysicalTile 3 L')
        (n : Nat) :
    ∀ m ∈ Tile.Construction.Passes.Tdn.RouteJ.routeBody M n, ∃ u, m.2 = M u := by
  intro m hm
  simp only [Tile.Construction.Passes.Tdn.RouteJ.routeBody,
      Tile.Construction.Passes.Tdn.RouteJ.segG, List.mem_append, List.mem_map,
    List.mem_flatMap] at hm
  rcases hm with ⟨e, -, rfl⟩ | ⟨_, -, e, -, rfl⟩ | ⟨e, -, rfl⟩ <;>
    exact ⟨_, rfl⟩

theorem plain_fg (j : Fin 4) (t : PhysicalTile 3 String) (h : FgTile t) :
    FgTile (plainTile j t) := by
  rw [plainTile_eq]; exact h.frame j

theorem tdmStation_fg (j : Fin 4) (word : WordVersion) (pass : Fin 3) (mode parity : Bool)
    (c : Fin word.bits.length) :
    FgMoves ((SourcePiece.tdmStation word pass mode parity c).moves j) := by
  apply fgMoves_map
  intro m hm
  apply plain_fg
  simp only [shiftMoves, List.mem_map] at hm
  obtain ⟨x, hx, rfl⟩ := hm
  exact fgTile_of (bf_tdmStation _ _ _ _ x hx) (sd_tdmStation _ _ _ _ x hx)

theorem tdmRoute_fg (j : Fin 4) (word : WordVersion) (pass : Fin 3) (mode parity : Bool) :
    FgMoves ((SourcePiece.tdmRoute word pass mode parity).moves j) := by
  apply fgMoves_map
  intro m hm
  apply plain_fg
  obtain ⟨u, hu⟩ := routeBody_tile _ _ m hm
  rw [hu]
  exact FgTile.lift _ (fun l => Fg.of_stems (bf_tdmRouteSpell _ _ _ l)
    (sd_tdmRouteSpell _ _ _ l)) u

/-! ## TDN -/

section TdnBF
open Tile.Construction.Labels.BFNamespaceCensus.FLCTdn.TdnStem

theorem bf_tdnStation (pass : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) :
    ∀ m ∈ Tile.Construction.Passes.Tdn.StructJ.srcStation pass p b, TS m.2 := by
  intro m hm
  unfold Tile.Construction.Passes.Tdn.StructJ.srcStation at hm
  simp only [List.mem_append, List.mem_singleton] at hm
  have hbridge : ∀ dir k, TS (Tile.Construction.Passes.Tdn.Station.bridgeTile pass p b dir k) := by
    intro dir k
    unfold Tile.Construction.Passes.Tdn.Station.bridgeTile
    split <;> split <;> simp only
                            [Tile.Construction.Passes.Tdn.Station.shearBridgeTile] <;> bf_ts_tac
  have hmoved : ∀ x ∈ Tile.Construction.Passes.Tdn.Station.nativeStation pass p b,
      TS (Tile.Construction.Passes.Tdn.Station.outerBaseMove pass p b x).2 := fun x hx =>
    outerBaseMove_TS pass p b x (nativeStation_TS pass p b x hx)
  rcases hm with (hm | hm) | rfl
  · unfold Tile.Construction.Passes.Tdn.StructJ.srcOrderedStation at hm
    obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp hm
    try dsimp only at hm
    split_ifs at hm
    · rcases List.mem_append.mp hm with hm | hm
      · unfold Tile.Construction.Passes.Tdn.StructJ.srcNorthBridgeMoves at hm
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hm
        dsimp only
        exact hbridge _ k
      · rw [List.mem_singleton.mp hm]; exact hmoved x hx
    · rcases List.mem_append.mp hm with hm | hm
      · unfold Tile.Construction.Passes.Tdn.StructJ.srcReturnBridgeMoves at hm
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hm
        dsimp only
        exact hbridge _ k
      · rw [List.mem_singleton.mp hm]; exact hmoved x hx
    · rw [List.mem_singleton.mp hm]; exact hmoved x hx
  · unfold Tile.Construction.Passes.Tdn.StructJ.srcGuide at hm
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
    exact guide_TS ((pass, p), i)
  · exact fork_TS (pass, p)

theorem bf_spellT (pass : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) :
    ∀ l, Tile.Construction.Labels.BFNamespaceCensus.Stem
        (Tile.Construction.Passes.Tdn.RouteJ.spellT pass p l) := by
  intro l
  cases l <;> simp only [Tile.Construction.Passes.Tdn.RouteJ.spellT] <;> bf_ts_tac <;>
    exact Tile.Construction.Labels.BFNamespaceCensus.Stem.lit (by decide)

end TdnBF

section TdnSD
open Tile.Construction.Seed.RootedNative.FLCTdn.TdnStem

theorem sd_tdnStation (pass : Tile.Construction.Passes.Tdn.Core.Pass) (p b : Bool) :
    ∀ m ∈ Tile.Construction.Passes.Tdn.StructJ.srcStation pass p b, TS m.2 := by
  intro m hm
  unfold Tile.Construction.Passes.Tdn.StructJ.srcStation at hm
  simp only [List.mem_append, List.mem_singleton] at hm
  have hbridge : ∀ dir k, TS (Tile.Construction.Passes.Tdn.Station.bridgeTile pass p b dir k) := by
    intro dir k
    unfold Tile.Construction.Passes.Tdn.Station.bridgeTile
    split <;> split <;> simp only [Tile.Construction.Passes.Tdn.Station.shearBridgeTile] <;> ts_tac
  have hmoved : ∀ x ∈ Tile.Construction.Passes.Tdn.Station.nativeStation pass p b,
      TS (Tile.Construction.Passes.Tdn.Station.outerBaseMove pass p b x).2 := fun x hx =>
    outerBaseMove_TS pass p b x (nativeStation_TS pass p b x hx)
  rcases hm with (hm | hm) | rfl
  · unfold Tile.Construction.Passes.Tdn.StructJ.srcOrderedStation at hm
    obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp hm
    try dsimp only at hm
    split_ifs at hm
    · rcases List.mem_append.mp hm with hm | hm
      · unfold Tile.Construction.Passes.Tdn.StructJ.srcNorthBridgeMoves at hm
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hm
        dsimp only
        exact hbridge _ k
      · rw [List.mem_singleton.mp hm]; exact hmoved x hx
    · rcases List.mem_append.mp hm with hm | hm
      · unfold Tile.Construction.Passes.Tdn.StructJ.srcReturnBridgeMoves at hm
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hm
        dsimp only
        exact hbridge _ k
      · rw [List.mem_singleton.mp hm]; exact hmoved x hx
    · rw [List.mem_singleton.mp hm]; exact hmoved x hx
  · unfold Tile.Construction.Passes.Tdn.StructJ.srcGuide at hm
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
    exact guide_TS ((pass, p), i)
  · exact fork_TS (pass, p)

theorem sd_spellT (pass : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) :
    ∀ l, Tile.Construction.Seed.RootedNative.Stem (Tile.Construction.Passes.Tdn.RouteJ.spellT pass p
        l) := by
  intro l
  cases l <;> simp only [Tile.Construction.Passes.Tdn.RouteJ.spellT] <;> ts_tac <;>
    exact Tile.Construction.Seed.RootedNative.Stem.lit (by decide)

end TdnSD

theorem tdnStation_fg (j : Fin 4) (word : WordVersion) (pass : Fin 12) (parity : Bool)
    (c : Fin word.bits.length) :
    FgMoves ((SourcePiece.tdnStation word pass parity c).moves j) := by
  apply fgMoves_map
  intro m hm
  apply plain_fg
  simp only [shiftMoves, List.mem_map] at hm
  obtain ⟨x, hx, rfl⟩ := hm
  exact fgTile_of (bf_tdnStation _ _ _ x hx) (sd_tdnStation _ _ _ x hx)

theorem tdnRoute_fg (j : Fin 4) (word : WordVersion) (pass : Fin 12) (parity : Bool) :
    FgMoves ((SourcePiece.tdnRoute word pass parity).moves j) := by
  apply fgMoves_map
  intro m hm
  apply plain_fg
  obtain ⟨u, hu⟩ := routeBody_tile _ _ m hm
  rw [hu]
  exact FgTile.lift _ (fun l => Fg.of_stems (bf_spellT _ _ l) (sd_spellT _ _ l)) u

#print axioms delayStation_fg
#print axioms delayIdle_fg
#print axioms delayNew_fg
#print axioms delayTail_fg
#print axioms tdmStation_fg
#print axioms tdmRoute_fg
#print axioms tdnStation_fg
#print axioms tdnRoute_fg

end Tile.Construction.Passes.Delay.TdForeign
