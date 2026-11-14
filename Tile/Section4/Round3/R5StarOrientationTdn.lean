/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarOrientationCone
import Tile.Section4.Round3.R5StarOrientationHead
import Tile.Section4.Round3.R5StarTdnRouteReceiving
import Tile.Section4.Round3.R5StarTdnInternalStationReceiver
import Tile.Section4.Round3.R5StarActualSeedAdmission
import Tile.Section4.Round3.R5StarOrientationResidueGate
import Tile.Section4.Round3.R5StarChainProbeRegistration
import Tile.Section4.Round3.R5StarEvenHeadStation
import Tile.Section4.Round3.Q6StructuralEvenRoute
import Tile.Section4.Round3.R5StarQ6EvenStationOwnership
import Tile.Section4.U4.Q6DStructural
import Tile.Section4.Round3.R5FamilyAlphabetPresenter
import Tile.Section4.Round3.P5TOwnLftSource
import Tile.Section4.Round3.P5TOwnForeign

/-!
# Orientation cone, TDN: the F0 TDN component of every frame

A block of the cone `Src` of `R5StarOrientationCone` (field `orientation`) for the frozen
row-24 family `FamilyF0TdnStructural.componentFamily`: the sheared copy stations with their
seven-tile bridge chains (`entsN`), the 63-cell guide, the decision fork, and the keyed return
route (`actualE`), each in every frame `f` present in the U* stock.

The sources are the entry tiles of the two source grammars:

* `.station`: `strTile j p b en` for an annotated station entry `en ∈ entsN p b`
  (`R5StarTdnStationOrient.mem_station_cases` covers the station, guide and fork summands);
* `.route`: `rTile j p en` for an actual route block entry `en ∈ actualE`
  (`R5StarTdnRouteReceiving.route_actual` covers the keyed route summand).

`input` is the framed receiving face `rot f en.ind` in both cases.  `hin`, `star_mem` and
`tile_mem` are the block's nonblank/membership clauses.

`Case` is the `ConeLaw` clause of the endpoint: every positive U* bond of a source is on its
input, or with a TDN source on its input, or with an ordinary HEAD source (`zm`).

**Proved here** (`route_case`, `station_case`, `case`): the clause of **every** source.  Route
children are read off the checked block face grammar `R5TdnRouteJ.FaceR`, which names the
*successor entry* of every producing face, and identified by the whole-star receiver
`R5StarTdnRouteReceiving.star_route`.  At the launch stand-in `R5TdnRouteJ.luE` the child is the
next pass's first station (`R5StarTdnRouteReceiving.star_lo3`, with `lu_entry` supplying its
`zm` input face), the ordinary odd HEAD on the last pass at parity `e`
(`R5StarSeedHeadTransfer.head_star_no_extra` with `R5StarOrientationResidueGate.readerTile_eq`),
or the ordinary even HEAD on the last pass at parity `o`, through the whole-star receiver
`even_head_launch_receiver` (the launch is `q6serLaunch false`; the older even-side receiver
`R5StarChainProbeRegistration.star_launch_receiver` is about the different string
`P5TRouteChainWire.launchS`, `q6serLaunch_ne_probe_launch`).

The station constructor is discharged by `station_case`: a private face names the next entry of
the same station (`station_child_src`), and a non-private label is fed to the receiver named by
its kind (`station_lu_child` for `lo … 3`, `station_mech_child` for the other `lo`, `ln`, `bi`,
`cp`, `branch`, `q`, `d`, `sa`, `station_guide_child` for `guide`, `station_reset_child` for
`reset`).  `FormulaEntry` records the general label → receiving-entry lookup and is retained
unused.

Proofs are complete (no incomplete-proof marker, no `axiom`, no kernel-bypassing
decision procedure); no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationTdn

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Tile.Section4.U4.TdnStructuralCore (Pass)
open DelayDepositRepairStock (starInventory)
open R5StarOutgoingSource.PaperStatic (nonblankStock nonblank)
open R5StarOrientationProjection (positive_faces)

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E DelayDepositRepairStock.N
  R5StarConstruction.simulator P5SeamRepair.r5InventorySeam

/-! ## 1. The sources -/

/-- The block sources: the annotated station/guide/fork entries of every pass and parity, and
the actual route block entries, each framed and retained in U*. -/
inductive Src where
  | station (f : Fin 4) (j : Pass) (p b : Bool) (en : R5Lift1J.Ent)
      (hen : en ∈ R5TdnStructJ.entsN p b)
      (hmem : FrozenFrames.tile f (R5StarTdnStationOrient.strTile j p b en) ∈ starInventory.stock)
  | route (f : Fin 4) (j : Pass) (p : Bool) (en : R5TdnRouteJ.EntR)
      (hen : en ∈ R5StarTdnRouteReceiving.actualE)
      (hmem : FrozenFrames.tile f (R5StarTdnRouteOrient.rTile j p en) ∈ starInventory.stock)

/-- The physical tile of a source. -/
def tileRaw : Src → PhysicalTile 3 String
  | .station f j p b en _ _ => FrozenFrames.tile f (R5StarTdnStationOrient.strTile j p b en)
  | .route f j p en _ _ => FrozenFrames.tile f (R5StarTdnRouteOrient.rTile j p en)

/-- The designated input face of a source: the framed receiving face of its entry. -/
def input : Src → Direction 3
  | .station f _ _ _ en _ _ => R5StarTrvStationOrient.rot f en.ind
  | .route f _ _ en _ _ => R5StarTrvStationOrient.rot f en.ind

theorem tileRaw_station (f : Fin 4) (j : Pass) (p b : Bool) (en : R5Lift1J.Ent)
    (hen : en ∈ R5TdnStructJ.entsN p b)
    (hmem : FrozenFrames.tile f (R5StarTdnStationOrient.strTile j p b en) ∈ starInventory.stock) :
    tileRaw (.station f j p b en hen hmem) =
      FrozenFrames.tile f (R5StarTdnStationOrient.strTile j p b en) := rfl

theorem tileRaw_route (f : Fin 4) (j : Pass) (p : Bool) (en : R5TdnRouteJ.EntR)
    (hen : en ∈ R5StarTdnRouteReceiving.actualE)
    (hmem : FrozenFrames.tile f (R5StarTdnRouteOrient.rTile j p en) ∈ starInventory.stock) :
    tileRaw (.route f j p en hen hmem) =
      FrozenFrames.tile f (R5StarTdnRouteOrient.rTile j p en) := rfl

theorem input_station (f : Fin 4) (j : Pass) (p b : Bool) (en : R5Lift1J.Ent)
    (hen : en ∈ R5TdnStructJ.entsN p b)
    (hmem : FrozenFrames.tile f (R5StarTdnStationOrient.strTile j p b en) ∈ starInventory.stock) :
    input (.station f j p b en hen hmem) = R5StarTrvStationOrient.rot f en.ind := rfl

theorem input_route (f : Fin 4) (j : Pass) (p : Bool) (en : R5TdnRouteJ.EntR)
    (hen : en ∈ R5StarTdnRouteReceiving.actualE)
    (hmem : FrozenFrames.tile f (R5StarTdnRouteOrient.rTile j p en) ∈ starInventory.stock) :
    input (.route f j p en hen hmem) = R5StarTrvStationOrient.rot f en.ind := rfl

/-! ## 2. Framed faces -/

/-- A frame sends the source face `d` to the framed face `rot f d`, with the framed label. -/
theorem frozen_face (f : Fin 4) (T : PhysicalTile 3 String) (d : Direction 3) :
    FrozenFrames.tile f T (R5StarTrvStationOrient.rot f d) =
      (T d).map (FrozenFrames.label f) := by
  change FrozenFrames.tile f T (FrameAction.dirPerm (QT.rhoPow f.val) d) = _
  rw [FrozenFrames.tile_apply, Equiv.symm_apply_apply]

/-- Framing preserves nonblankness of a face. -/
theorem frozen_isSome (f : Fin 4) (T : PhysicalTile 3 String) (d : Direction 3) :
    (FrozenFrames.tile f T (R5StarTrvStationOrient.rot f d)).isSome = (T d).isSome := by
  rw [frozen_face, Option.isSome_map]

/-- The frame rotation commutes with the opposite face. -/
theorem rot_opp (f : Fin 4) : ∀ x : Direction 3,
    (R5StarTrvStationOrient.rot f x).opposite = R5StarTrvStationOrient.rot f x.opposite := by
  fin_cases f <;> apply Tile.Checker.TreeStock.Stock.dir_cases <;> decide

/-- The frame rotation fixes the `z` faces. -/
theorem rot_zm (f : Fin 4) : R5StarTrvStationOrient.rot f zm = zm := by
  fin_cases f <;> rfl

theorem rot_zp (f : Fin 4) : R5StarTrvStationOrient.rot f zp = zp := by
  fin_cases f <;> rfl

/-! ## 3. Inputs are nonblank, sources are U* and nonblank -/

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .station f j p b en hen _ => by
      rw [tileRaw_station, input_station, frozen_isSome]
      exact R5StarTdnStationOrient.in_some j p b en hen
  | .route f j p en hen _ => by
      rw [tileRaw_route, input_route, frozen_isSome]
      exact R5StarTdnRouteOrient.in_some j p en (R5StarTdnRouteReceiving.actual_all en hen)

theorem star_mem : ∀ s : Src, tileRaw s ∈ starInventory.stock
  | .station _ _ _ _ _ _ hmem => hmem
  | .route _ _ _ _ _ hmem => hmem

theorem tile_mem (s : Src) : tileRaw s ∈ nonblankStock := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (hin s)
  rw [R5StarOrientationProjection.mem_nonblankStock_iff]
  exact ⟨star_mem s, R5StarOrientationProjection.nonblank_of_face _ _ _ hl⟩

/-- The certificate tile of a source. -/
def tile (s : Src) : R5StarOutgoingSource.PaperStatic.Tile := ⟨tileRaw s, tile_mem s⟩

theorem tile_val (s : Src) : (tile s).val = tileRaw s := rfl

/-! ## 4. The cone case -/

/- The row-25 Q6E LN0 boundary (a partner receiving the framed even `Q6SER` head launch
`q6serLaunch false` of the pass-12 odd-parity hand-off, stated without the receiving
direction) is not used: a TDN gate carries that label on `zp`, so the usable whole-star
form, which also fixes the receiving face to `zm`, is `even_head_launch_receiver`. -/

/-- The `ConeLaw` clause of one source: the input, a TDN source on its input, or an ordinary
HEAD source on its `zm` input (the pass-12 even hand-off). -/
def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength R5Platform.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨ (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨
      (∃ h : R5StarOrientationHead.Src, R5StarOrientationHead.tileRaw h = u ∧
        e.opposite = R5StarOrientationHead.input h)

/-! ## 5. The route children -/

/-- `allE` is the actual route stock plus the launch stand-in `luE`. -/
theorem mem_allE_iff (en : R5TdnRouteJ.EntR) :
    en ∈ R5TdnRouteJ.allE ↔
      en ∈ R5StarTdnRouteReceiving.actualE ∨ en = R5TdnRouteJ.luE := by
  simp only [R5TdnRouteJ.allE, R5StarTdnRouteReceiving.actualE, List.mem_append,
    List.mem_singleton]

/-- The route launch label is the pass hand-off label of the context. -/
theorem launch_label (j : Pass) (p : Bool) :
    R5TdnRouteJ.spellT j p R5Lift1RouteJ.LR.launch = TdnStructuralCore.nextLaunch j p := rfl

/-- The `Q6SER` head launch spells the framed odd HEAD reader label. -/
theorem q6serLaunch_label (p : Bool) :
    TdnStructuralCore.q6serLaunch p =
      Q6StructuralSpelling.labelSpell (.north (.lo p .head 3)) := by
  cases p <;> rfl

/-- The launch stand-in receives on `zm` and carries `.launch`. -/
theorem luE_faces :
    R5TdnRouteJ.luE.ind = zm ∧ R5TdnRouteJ.inLabR R5TdnRouteJ.luE = R5Lift1RouteJ.LR.launch :=
  ⟨rfl, rfl⟩

/-- The first reader cell of the LU on its receiving face. -/
theorem readerTileL_lu_zm :
    R5Lift1J.readerTileL false Tile.Section4.U4.LiftLft1R5Reader.Role.lu zm =
      some (R5Lift1J.LL.lo false 3) := rfl

theorem readerTileL_lu_xp :
    R5Lift1J.readerTileL false Tile.Section4.U4.LiftLft1R5Reader.Role.lu xp =
      some (R5Lift1J.LL.ln 0) := rfl

theorem readerTileL_lu_other (d : Direction 3) (h1 : d ≠ zm) (h2 : d ≠ xp) :
    R5Lift1J.readerTileL false Tile.Section4.U4.LiftLft1R5Reader.Role.lu d = none := by
  simp only [R5Lift1J.readerTileL]
  rw [if_neg h1, if_neg h2]

/-- **The first station entry**: the LU receives `lo … 3` on `zm`. -/
theorem lu_entry (j : Pass) (p b : Bool) (en : R5Lift1J.Ent)
    (hen : en ∈ R5TdnStructJ.entsN p b)
    (htile : en.t = R5Lift1J.readerTileL false Tile.Section4.U4.LiftLft1R5Reader.Role.lu) :
    en.ind = zm ∧ R5Lift1J.inLab en = R5Lift1J.LL.lo false 3 := by
  have hface := R5Lift1J.inFace_some ((R5TdnStructJ.allShapesN p b).ent en hen).1
  rw [htile] at hface
  have hdir := (R5TdnStructJ.recv_in j p b (R5TdnStructJ.allShapesN p b) en hen).2
  by_cases hz : en.ind = zm
  · refine ⟨hz, ?_⟩
    rw [hz, readerTileL_lu_zm] at hface
    exact (Option.some.inj hface).symm
  · exfalso
    have hxp : en.ind = xp := by
      by_contra hx
      rw [readerTileL_lu_other en.ind hz hx] at hface
      exact absurd hface (by simp)
    have hinl : R5Lift1J.inLab en = R5Lift1J.LL.ln 0 := by
      rw [hxp, readerTileL_lu_xp] at hface
      exact (Option.some.inj hface).symm
    rw [hinl, hxp] at hdir
    have hd : R5TdnStructJ.dirG (R5TdnStructJ.tag j p b (R5Lift1J.LL.ln 0)) = xm := rfl
    rw [hd] at hdir
    exact absurd hdir (by decide)




/-! ## 6b. The even HEAD launch receiver (source side) -/

section LaunchReceiver

open Q6StructuralState Q6StructuralTransition Q6StructuralReader
open Q6StructuralStore Q6StructuralNativeReturn Q6StructuralStationShift
open Q6StructuralStation Q6StructuralTail Q6StructuralGuide Q6StructuralSpelling
open Q6StructuralEvenStation

/-- The launch label of the restored even HEAD LU, as a typed label. -/
def launchLabel : Label := .north (.lo false .head 3)

/-- The launch label as a String (the literal spelling of `launchLabel`). -/
def launchQ : String := "c43-r1-north[north17[base,lo[e,e:kQ6SER.HEAD,3]]]"

theorem launchQ_eq_spell : launchQ = labelSpell launchLabel := by decide

/-- The restored even HEAD LU tile. -/
def launchLU : PhysicalTile 3 String :=
  Q6StructuralEvenStation.spellTile (Q6StructuralEvenStation.reader .head false .lu)

theorem evenSpell_launchLabel : Q6StructuralEvenStation.evenSpell launchLabel = launchQ := by
  decide

theorem reader_head_lu_bit (b : Bool) :
    Q6StructuralEvenStation.reader .head b .lu =
      Q6StructuralEvenStation.reader .head false .lu := rfl

theorem readerTile_lu_zm (s : State) (b : Bool) (hs : s ≠ .head) :
    Q6StructuralReader.readerTile false s b .lu zm = some (.north (.lo false s 3)) := by
  simp [Q6StructuralReader.readerTile, Q6StructuralReader.rawTile, hs, zm]

theorem reader_lu_zm (s : State) (b : Bool) :
    Q6StructuralEvenStation.reader s b .lu zm = some (.north (.lo false s 3)) := by
  by_cases hs : s = .head
  · subst hs
    rfl
  · unfold Q6StructuralEvenStation.reader
    rw [if_neg (by simp [hs])]
    exact readerTile_lu_zm s b hs


/-- No even-parity level-3 LO constructor ((`lo false _ 3`), the launch level) at the
downward face. -/
private def NoLaunch : Label → Prop
  | .north (.lo false _ n) => n ≠ 3
  | _ => True

/-- Constructor invariant on the downward face; other directions stay unrestricted. -/
private def NoLaunchZm (t : PhysicalTile 3 Label) : Prop :=
  ∀ l, t zm = some l → NoLaunch l

/-- The launch label itself is not `NoLaunch`. -/
theorem noLaunch_launchLabel : NoLaunch launchLabel ↔ False := by
  unfold NoLaunch launchLabel
  simp

private theorem wrap_noLaunch (s : State) (t : PhysicalTile 3 Label)
    (h : NoLaunchZm t) : NoLaunchZm (wrapNative s t) := by
  intro l hl
  unfold wrapNative at hl
  split_ifs at hl
  · cases ht : t zm <;> simp [ht] at hl
    cases hl
    dsimp only [NoLaunch]
    try simp
  · exact h l hl

private theorem northRun_noLaunch (s : State) (b : Bool)
    (i : Fin (northRunCount b (step s b).1)) :
    NoLaunchZm (northRunTile false s b i) := by
  intro l hl
  unfold northRunTile tile2 at hl
  split_ifs at hl <;> cases hl <;> (dsimp only [NoLaunch]; try simp)

private theorem rawStore_source_noLaunch (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hm : (q,t) ∈ rawStorePiece false s b) : NoLaunchZm t := by
  have hh : ∀ a ∈ rawStorePiece false s b, NoLaunchZm a.2 := by
    simp only [rawStorePiece, Bool.false_eq_true, ↓reduceIte, List.append_nil,
      evenTerminal, List.forall_mem_append, List.forall_mem_cons,
      List.forall_mem_nil, List.forall_mem_map, and_true]
    repeat' apply And.intro
    all_goals first
      | (intro i hi; exact northRun_noLaunch s b i)
      | (intro l hl
         try simp only [startTile, bridgeStartTile, northCornerTile, northRunTile,
           Bool.false_eq_true, ↓reduceIte, tile2] at hl
         try split_ifs at hl
         all_goals cases hl <;> (dsimp only [NoLaunch]; try simp))
  exact hh (q,t) hm

private theorem shiftedStoreTile_noLaunch (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoLaunchZm t) :
    NoLaunchZm (shiftedStoreTile false s b q t) := by
  intro l hl
  unfold shiftedStoreTile at hl
  split_ifs at hl
  · cases hl; (dsimp only [NoLaunch]; try simp)
  · cases hl; (dsimp only [NoLaunch]; try simp)
  · exact h l hl

private theorem nativeStoreTile_noLaunch (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoLaunchZm t) :
    NoLaunchZm (nativeStoreTile false s b q t) := by
  intro l hl
  unfold nativeStoreTile at hl
  split_ifs at hl
  · cases hl; (dsimp only [NoLaunch]; try simp)
  · exact wrap_noLaunch s t h l hl

private theorem nativeStore_source_noLaunch (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedStorePiece false s b) :
    NoLaunchZm (nativeStoreTile false s b q t) := by
  apply nativeStoreTile_noLaunch
  obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_flatMap.mp h
  have ht := rawStore_source_noLaunch s b q0 t0 hm
  dsimp only at he
  split_ifs at he <;> simp only [List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq] at he
  · rcases he with he | he
    · rcases he with ⟨rfl,rfl⟩
      intro l hl
      simp only [storeBridge, tile2] at hl
      split_ifs at hl <;> cases hl <;> (dsimp only [NoLaunch]; try simp)
    · rcases he with ⟨rfl,rfl⟩
      exact shiftedStoreTile_noLaunch s b q0 t0 ht
  · rcases he with ⟨rfl,rfl⟩
    exact shiftedStoreTile_noLaunch s b q0 t0 ht

private theorem double_noLaunch (s : State) (b : Bool) (i : Fin 28) :
    NoLaunchZm (Q6StructuralEvenStation.doubleTile s b i) := by
  intro l hl
  unfold Q6StructuralEvenStation.doubleTile at hl
  split_ifs at hl <;> cases hl <;> (dsimp only [NoLaunch]; try simp)

private theorem shiftedReturnTile_noLaunch (s : State) (b : Bool)
    (i : Fin (returnPoints false (step s b).1).length) :
    NoLaunchZm (shiftedReturnTile false s b i) := by
  intro l hl
  unfold shiftedReturnTile returnTile at hl
  split_ifs at hl <;> cases hl <;> (dsimp only [NoLaunch]; try simp)

private theorem nativeReturnTile_noLaunch (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (h : NoLaunchZm t) :
    NoLaunchZm (nativeReturnTile false s b q t) := by
  intro l hl
  unfold nativeReturnTile at hl
  split_ifs at hl
  · cases hl; (dsimp only [NoLaunch]; try simp)
  · exact wrap_noLaunch s t h l hl

private theorem nativeReturn_source_noLaunch (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedReturnPiece false s b) :
    NoLaunchZm (nativeReturnTile false s b q t) := by
  apply nativeReturnTile_noLaunch
  obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp h
  dsimp only at he
  split_ifs at he <;> simp only [List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq] at he
  · rcases he with he | he
    · rcases he with ⟨rfl,rfl⟩
      exact shiftedReturnTile_noLaunch s b i
    · rcases he with ⟨rfl,rfl⟩
      intro l hl
      simp only [returnBridge, tile2] at hl
      split_ifs at hl <;> cases hl <;> (dsimp only [NoLaunch]; try simp)
  · rcases he with ⟨rfl,rfl⟩
    exact shiftedReturnTile_noLaunch s b i

private theorem nativeLo_source_noLaunch (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ shiftedLoTail false s b) :
    NoLaunchZm (nativeLoTile false s b q t) := by
  have hn : NoLaunchZm t := by
    simp only [shiftedLoTail, Bool.false_eq_true, ↓reduceIte, evenLoTail,
      List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · intro l hl
      simp only [tile2] at hl
      split_ifs at hl <;> cases hl <;> (dsimp only [NoLaunch]; try simp)
    · intro l hl
      simp only [tile2] at hl
      split_ifs at hl <;> cases hl <;> (dsimp only [NoLaunch]; try simp)
    · intro l hl
      have h1 : (zm : Direction 3) ≠ xm := by decide
      have h2 : (zm : Direction 3) ≠ zp := by decide
      have hzm : tile2 xm (.north (.lo false (step s b).2 2))
          zp (.north (.lo false (step s b).2 3)) (zm : Direction 3) = none := by
        simp only [tile2]
        rw [if_neg h1, if_neg h2]
      rw [hzm] at hl
      cases hl
  intro l hl
  unfold nativeLoTile at hl
  split_ifs at hl <;> first
    | (cases hl; (dsimp only [NoLaunch]; try simp))
    | exact wrap_noLaunch s t hn l hl

private theorem marker_noLaunch (s : State) (i : Fin 90) :
    NoLaunchZm (markerTile false s i) := by
  intro l hl
  unfold markerTile markerIncoming markerOutgoing at hl
  split_ifs at hl <;> cases hl <;> (dsimp only [NoLaunch]; try simp)

private theorem guide_noLaunch (s : State) (b : Bool)
    (q : Position 3) (i : Fin 63) :
    NoLaunchZm (firstGuideTile false s b q
      (guideTile false (step s b).2 i)) := by
  intro l hl
  unfold firstGuideTile guideTile at hl
  split_ifs at hl <;> cases hl <;> (dsimp only [NoLaunch]; try simp)

private theorem fork_noLaunch (s : State) (b : Bool) :
    NoLaunchZm (forkTile false s b) := by
  intro l hl
  unfold forkTile at hl
  simp [zm, xm, yp, zp] at hl



private theorem raw_reader_noLaunch (s : State) (b : Bool)
    (r : Q6StructuralReader.Role) (hr : r ≠ .lu) : NoLaunchZm (rawTile false s b r) := by
  intro l hl
  cases r <;> first
    | exact absurd rfl hr
    | (cases b <;>
        (dsimp only [Q6StructuralReader.rawTile] at hl
         simp [zm, xp, xm, yp, ym, zp] at hl) <;>
        cases hl <;> (dsimp only [NoLaunch]; try simp))

private theorem patched_reader_noLaunch (s : State) (b : Bool)
    (r : Q6StructuralReader.Role) (hr : r ≠ .lu) : NoLaunchZm (readerTile false s b r) := by
  intro l hl
  unfold Q6StructuralReader.readerTile at hl
  split_ifs at hl
  · cases hl; (dsimp only [NoLaunch]; try simp)
  · obtain ⟨a,_,he⟩ := Option.map_eq_some_iff.mp hl
    cases he
    dsimp only [NoLaunch]
    try simp
  · exact raw_reader_noLaunch s b r hr l hl

private theorem reader_noLaunch (s : State) (b : Bool) (r : Q6StructuralReader.Role)
    (hr : r ≠ .lu) : NoLaunchZm (Q6StructuralEvenStation.reader s b r) := by
  unfold Q6StructuralEvenStation.reader
  split
  · exact raw_reader_noLaunch s b r hr
  · exact patched_reader_noLaunch s b r hr


private theorem guidePiece_noLaunch (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hm : (q,t) ∈ patchedGuidePiece false s b) : NoLaunchZm t := by
  obtain ⟨⟨q1,t1⟩, hm1, he1⟩ := List.mem_map.mp hm
  cases he1
  obtain ⟨i, hi, he0⟩ := List.mem_map.mp hm1
  cases he0
  exact guide_noLaunch s b _ i

private theorem detour_no_launch (i : Fin Q6StructuralEvenStation.detour.length) :
    Q6StructuralEvenStation.detourTile i zm ≠ some launchQ := by
  intro hf
  unfold Q6StructuralEvenStation.detourTile at hf
  beta_reduce at hf
  split_ifs at hf <;> simp only [Option.some.injEq, reduceCtorEq] at hf
  all_goals
    have hc := congrArg (fun a : String => a.toList[7]?) hf
    dsimp only [Q6StructuralEvenStation.backwriteIn, Q6StructuralEvenStation.backwriteEdge,
      Q6StructuralEvenStation.backwriteResume, launchQ, launchLabel, labelSpell,
      northPortSpell, northBase, stateSpell, paritySpell,
      Q6StructuralState.sourceName] at hc
    simp [String.toList_append] at hc

/-- **Every occurrence carrying the launch label in an even station is the restored HEAD LU.** -/
theorem station_piece_lu (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String)
    (hm : (q,t) ∈ Q6StructuralEvenStation.stationPiece s b)
    (hf : t zm = some launchQ) : t = launchLU := by
  simp only [Q6StructuralEvenStation.stationPiece, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨⟨q0,t0⟩, hsource, he⟩ := List.mem_map.mp hm
    cases he
    have htyped : t0 zm = some launchLabel := by
      rw [← Q6StructuralEvenRoute.spell_face_iff t0 zm launchLabel, evenSpell_launchLabel]
      exact hf
    rcases List.mem_append.mp hsource with hn | hn
    · simp only [Q6StructuralEvenStation.native, List.mem_append] at hn
      rcases hn with (((hn | hn) | hn) | hn) | hn
      · obtain ⟨r, hr, he2⟩ := List.mem_map.mp hn
        cases he2
        by_cases hlu : r = .lu
        · subst hlu
          rw [reader_lu_zm s b] at htyped
          have hlabel : Q6StructuralReader.Label.north (.lo false s 3) = launchLabel :=
            Option.some.inj htyped
          have hs : s = .head := by
            have h2 : NorthPort.lo false s 3 = NorthPort.lo false .head 3 :=
              Label.north.inj hlabel
            exact (NorthPort.lo.inj h2).2.1
          subst hs
          show Q6StructuralEvenStation.spellTile
            (Q6StructuralEvenStation.reader .head b .lu) = launchLU
          rw [reader_head_lu_bit b]
          rfl
        · exfalso
          exact noLaunch_launchLabel.mp (reader_noLaunch s b r hlu launchLabel htyped)
      · obtain ⟨⟨q1,t1⟩, hm1, he1⟩ := List.mem_map.mp hn
        cases he1
        exfalso
        exact noLaunch_launchLabel.mp (nativeStore_source_noLaunch s b q1 t1 hm1 launchLabel htyped)
      · split_ifs at hn
        · obtain ⟨i, hi, he1⟩ := List.mem_map.mp hn
          cases he1
          exfalso
          exact noLaunch_launchLabel.mp (double_noLaunch s b i launchLabel htyped)
        · simp at hn
      · obtain ⟨⟨q1,t1⟩, hm1, he1⟩ := List.mem_map.mp hn
        cases he1
        exfalso
        exact noLaunch_launchLabel.mp (nativeReturn_source_noLaunch s b q1 t1 hm1 launchLabel htyped)
      · obtain ⟨⟨q1,t1⟩, hm1, he1⟩ := List.mem_map.mp hn
        cases he1
        exfalso
        exact noLaunch_launchLabel.mp (nativeLo_source_noLaunch s b q1 t1 hm1 launchLabel htyped)
    · split_ifs at hn
      · obtain ⟨i, hi, he1⟩ := List.mem_map.mp hn
        cases he1
        exfalso
        exact noLaunch_launchLabel.mp (marker_noLaunch (step s b).2 i launchLabel htyped)
      · simp at hn
  · split_ifs at hm
    · obtain ⟨i, hi, he⟩ := List.mem_map.mp hm
      cases he
      exfalso
      exact detour_no_launch i hf
    · simp at hm
  · obtain ⟨⟨q0,t0⟩, hsource, he⟩ := List.mem_map.mp hm
    cases he
    have htyped : t0 zm = some launchLabel := by
      rw [← Q6StructuralEvenRoute.spell_face_iff t0 zm launchLabel, evenSpell_launchLabel]
      exact hf
    rcases List.mem_append.mp hsource with hg | hf2
    · exfalso
      exact noLaunch_launchLabel.mp (guidePiece_noLaunch s b q0 t0 hg launchLabel htyped)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf2
      cases hf2
      exfalso
      exact noLaunch_launchLabel.mp (fork_noLaunch s b launchLabel htyped)

theorem launchLU_zm : launchLU zm = some launchQ := by
  simpa only [launchQ_eq_spell, launchLabel, launchLU] using
    Q6StructuralEvenStation.initial_lu_input false

theorem launchLU_mem : launchLU ∈ Q6StructuralEvenStation.family.stock := by
  apply (R5StarEvenHeadStation.mem_station_iff launchLU).mpr
  refine ⟨.head, false, readerPos false .lu, ?_⟩
  have hr : (readerPos false .lu, Q6StructuralEvenStation.reader .head false .lu) ∈
      Q6StructuralEvenStation.native .head false := by
    simp only [Q6StructuralEvenStation.native, List.mem_append]
    apply Or.inl ∘ Or.inl ∘ Or.inl ∘ Or.inl
    exact List.mem_map.mpr ⟨.lu, by simp, rfl⟩
  have hn : (readerPos false .lu, Q6StructuralEvenStation.reader .head false .lu) ∈
      Q6StructuralEvenStation.native .head false ++
        (if hasTail .head then markerPiece false (step .head false).2 else []) :=
    List.mem_append_left _ hr
  have hs : (readerPos false .lu, launchLU) ∈
      (Q6StructuralEvenStation.native .head false ++
        (if hasTail .head then markerPiece false (step .head false).2 else [])).map
          (fun (q,t) => (q,Q6StructuralEvenStation.spellTile t)) :=
    List.mem_map.mpr ⟨_, hn, rfl⟩
  unfold Q6StructuralEvenStation.stationPiece
  exact List.mem_append_left _ (List.mem_append_left _ hs)

/-- **The launch fibre of the even station**: the only even-station tile whose downward face
carries the launch label is the restored HEAD LU. -/
theorem even_station_fibre :
    Q6StructuralEvenStation.family.fibre zm (some launchQ) = {launchLU} := by
  ext t
  simp only [Family.mem_fibre, Finset.mem_singleton]
  constructor
  · rintro ⟨ht, hf⟩
    obtain ⟨s, b, q, hm⟩ := (R5StarEvenHeadStation.mem_station_iff t).mp ht
    exact station_piece_lu s b q t hm hf
  · rintro rfl
    exact ⟨launchLU_mem, launchLU_zm⟩

end LaunchReceiver


/-! ## 6c. The other Q6E source summands carry no launch label -/

section LaunchExtras

open Q6StructuralState Q6StructuralTransition Q6StructuralReader
open Q6StructuralStore Q6StructuralNativeReturn Q6StructuralStationShift
open Q6StructuralStation Q6StructuralTail Q6StructuralGuide Q6StructuralSpelling
open Q6StructuralEvenStation

/-- The first half of a separation from the singleton launch head. -/
theorem sep_launch {p : String} (h : OwnedCore.Sep p [launchQ]) :
    ¬ p.toList <+: launchQ.toList :=
  (h launchQ (by simp)).1

/-- Every PROBE head is incomparable with the launch label. -/
theorem probeHead_sep_launch :
    ∀ h ∈ P5TOwnClass.HProbe, OwnedCore.Sep h [launchQ] := by decide

/-- Every P5 head (PROBE and reset) is incomparable with the launch label. -/
theorem hp5_sep_launch :
    ∀ h ∈ P5TOwnClass.HP5, OwnedCore.Sep h [launchQ] := by decide

/-- Every PROBE reset head is incomparable with the launch label. -/
theorem probeResetHead_sep_launch :
    ∀ h ∈ P5TOwnClass.HReset, OwnedCore.Sep h [launchQ] := by decide

theorem probe_label_append_ne_launch (l : Q6StructuralProbeReader.Label) (x : String) :
    Q6StructuralProbeReader.labelSpell l ++ x ≠ launchQ := by
  intro h
  obtain ⟨h0, hmem, hpre⟩ := P5TOwnClass.probe_label_headIn l
  have hpre2 : h0.toList <+: (Q6StructuralProbeReader.labelSpell l ++ x).toList := by
    rw [String.toList_append]
    exact hpre.trans (List.prefix_append _ _)
  exact sep_launch (probeHead_sep_launch h0 hmem) (h ▸ hpre2)

theorem probe_label_ne_launch (l : Q6StructuralProbeReader.Label) :
    Q6StructuralProbeReader.labelSpell l ≠ launchQ := by
  simpa using probe_label_append_ne_launch l ""

theorem probe_reset_spell_ne_launch (p : Q6StructuralProbeResetLN.Port) :
    Q6StructuralProbeResetLN.spell p ≠ launchQ := by
  intro he
  obtain ⟨h0, hmem, hpre⟩ := P5TOwnClass.reset_port_headIn p
  exact sep_launch (hp5_sep_launch h0 hmem) (he ▸ hpre)

private theorem probe_physical_no_launch
    (a : PhysicalTile 3 Q6StructuralProbeReader.Label) (e : Direction 3) :
    Q6StructuralProbeReader.physicalSpell a e ≠ some launchQ := by
  intro hf
  change (a e).map Q6StructuralProbeReader.labelSpell = some launchQ at hf
  obtain ⟨l, _, hl⟩ := Option.map_eq_some_iff.mp hf
  exact probe_label_ne_launch l hl

private theorem probe_physical_append_no_launch
    (a : PhysicalTile 3 Q6StructuralProbeReader.Label) (e : Direction 3) (tail : String) :
    (Q6StructuralProbeReader.physicalSpell a e).map (· ++ tail) ≠ some launchQ := by
  intro hf
  obtain ⟨s, hs, hq⟩ := Option.map_eq_some_iff.mp hf
  change (a e).map Q6StructuralProbeReader.labelSpell = some s at hs
  obtain ⟨l, _, hl⟩ := Option.map_eq_some_iff.mp hs
  exact probe_label_append_ne_launch l tail
    ((congrArg (fun text : String => text ++ tail) hl).trans hq)

private theorem probe_repair_no_launch
    (a : PhysicalTile 3 Q6StructuralProbeReader.Label) (e : Direction 3) :
    Z10BStructuralProbe.repair (Q6StructuralProbeReader.physicalSpell a) e ≠ some launchQ := by
  intro hf
  unfold Z10BStructuralProbe.repair at hf
  split_ifs at hf
  · unfold Q6InventoryRepair.sideZeroFork at hf
    split_ifs at hf
    · exact probe_physical_append_no_launch a yp "#side0" hf
    · exact probe_physical_no_launch a e hf
  · exact probe_physical_no_launch a e hf

theorem probe_station_no_launch (t : PhysicalTile 3 String)
    (ht : t ∈ Z10BStructuralProbe.stationFamily.stock) (e : Direction 3) :
    t e ≠ some launchQ := by
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  change Z10BStructuralProbe.repair
    (Q6StructuralProbeReader.physicalSpell
      (Q6StructuralProbeFamily.stationTile i)) e ≠ some launchQ
  exact probe_repair_no_launch (Q6StructuralProbeFamily.stationTile i) e

theorem probe_reset_no_launch (t : PhysicalTile 3 String)
    (ht : t ∈ Z10BStructuralProbe.resetFamily.stock) (e : Direction 3) :
    t e ≠ some launchQ := by
  obtain ⟨r, rfl⟩ := Family.mem_stock.mp ht
  intro hf
  change (Q6StructuralProbeResetLN.typedFaces r.1 e).map
    Q6StructuralProbeResetLN.spell = some launchQ at hf
  obtain ⟨p, _, hp⟩ := Option.map_eq_some_iff.mp hf
  exact probe_reset_spell_ne_launch p hp

theorem seal_spell_ne_launch (p : Q6StructuralSealLN.Port) :
    R5Q6Lo3Q6EStructural.sealSpell p ≠ launchQ := by
  cases p with
  | launch =>
      exact probe_label_ne_launch (.north (.lo true .head 3))
  | edge ph i =>
      intro he
      have hc := congrArg (fun a : String => a.toList[7]?) he
      dsimp only [R5Q6Lo3Q6EStructural.sealSpell, launchQ, launchLabel, labelSpell,
        northPortSpell, northBase, stateSpell, paritySpell,
        Q6StructuralState.sourceName] at hc
      simp [String.toList_append] at hc
  | forkIn =>
      intro he
      have hc := congrArg (fun a : String => a.toList[7]?) he
      dsimp only [R5Q6Lo3Q6EStructural.sealSpell, launchQ, launchLabel, labelSpell,
        northPortSpell, northBase] at hc
      simp at hc
  | continuePort =>
      intro he
      have hc := congrArg (fun a : String => a.toList[7]?) he
      dsimp only [R5Q6Lo3Q6EStructural.sealSpell, launchQ, launchLabel, labelSpell,
        northPortSpell, northBase] at hc
      simp at hc
  | stopPort =>
      intro he
      have hc := congrArg (fun a : String => a.toList[7]?) he
      dsimp only [R5Q6Lo3Q6EStructural.sealSpell, launchQ, launchLabel, labelSpell,
        northPortSpell, northBase] at hc
      simp at hc
  | originalReset =>
      intro he
      have hc := congrArg (fun a : String => a.toList[7]?) he
      dsimp only [R5Q6Lo3Q6EStructural.sealSpell, Q6StructuralStitch.resetEntry,
        launchQ, launchLabel, labelSpell, northPortSpell, northBase] at hc
      simp [String.toList_append] at hc
  | directReturn =>
      intro he
      have hc := congrArg (fun a : String => a.toList[7]?) he
      dsimp only [R5Q6Lo3Q6EStructural.sealSpell, Q6StructuralStitch.returnExit,
        launchQ, launchLabel, labelSpell, northPortSpell, northBase] at hc
      simp [String.toList_append] at hc

theorem seal_no_launch (t : PhysicalTile 3 String)
    (ht : t ∈ R5Q6Lo3Q6EStructural.sealFamily.stock) (e : Direction 3) :
    t e ≠ some launchQ := by
  obtain ⟨r, rfl⟩ := Family.mem_stock.mp ht
  intro hf
  change (R5Q6Lo3Q6EStructural.sealTypedFaces r e).map
    R5Q6Lo3Q6EStructural.sealSpell = some launchQ at hf
  obtain ⟨p, _, hp⟩ := Option.map_eq_some_iff.mp hf
  exact seal_spell_ne_launch p hp

private theorem fibre_empty_of_no_query (F : Family String)
    (h : ∀ (t : PhysicalTile 3 String), t ∈ F.stock → t zm ≠ some launchQ) :
    F.fibre zm (some launchQ) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hm, hf⟩ := Family.mem_fibre.mp ht
  exact h t hm hf

theorem seal_fibre_empty :
    R5Q6Lo3Q6EStructural.sealFamily.fibre zm (some launchQ) = ∅ :=
  fibre_empty_of_no_query _ (fun t ht => seal_no_launch t ht zm)

theorem probe_station_fibre_empty :
    Z10BStructuralProbe.stationFamily.fibre zm (some launchQ) = ∅ :=
  fibre_empty_of_no_query _ (fun t ht => probe_station_no_launch t ht zm)

theorem probe_reset_fibre_empty :
    Z10BStructuralProbe.resetFamily.fibre zm (some launchQ) = ∅ :=
  fibre_empty_of_no_query _ (fun t ht => probe_reset_no_launch t ht zm)

/-- **The exact source-level launch fibre of Q6E**: only the restored HEAD LU. -/
theorem sourceBase_fibre :
    R5Q6Lo3Q6EStructural.sourceBase.fibre zm (some launchQ) = {launchLU} := by
  simp only [R5Q6Lo3Q6EStructural.sourceBase, Family.fibre_union,
    even_station_fibre, seal_fibre_empty, probe_station_fibre_empty,
    probe_reset_fibre_empty, Finset.union_empty]

/-- The direct-even source station is the Q6E launch owner. -/
theorem launchLU_sourceBase_mem :
    launchLU ∈ R5Q6Lo3Q6EStructural.sourceBase.stock := by
  simp only [R5Q6Lo3Q6EStructural.sourceBase, Family.stock_union, Finset.mem_union]
  exact Or.inl launchLU_mem

end LaunchExtras


/-! ## 6d. The Q6E and Q6D installed receivers of the launch label -/

section LaunchInstalled

open Tile.Section4.Round3.Q6StructuralSpelling
open Q6StructuralReader Q6StructuralState
open Tile.Section4.U4.R5Inventory (Fam)

theorem launchQ_closed : Q6ESourceLabels.Closed launchQ := by
  show launchQ.toList.getLast? = some ']'
  decide

theorem turn_zm (turn : Fin 4) : P5TOwnFibre.turn turn zm = zm :=
  R5StarOrientationHeads.rotation_zm turn

/-- The seam repair fixes the launch LU tile: all its labels are closed. -/
theorem launchLU_seam_identity (turn : Fin 4) :
    P5SeamRepair.seamRepairAll (FrozenFrames.tile turn launchLU) =
      FrozenFrames.tile turn launchLU :=
  R5StarQ6EvenStationOwnership.seam_fixed turn launchLU
    (fun d m hm => (Q6ESourceLabels.station_shaped launchLU launchLU_mem d m hm).2)

/-- The LU tile is the ordinary even HEAD. -/
theorem launchLU_eq_ordinaryHead (turn : Fin 4) :
    FrozenFrames.tile turn launchLU =
      R5StarOutgoingSource.PaperStatic.ordinaryHead false turn := by
  change FrozenFrames.tile turn launchLU = FrozenFrames.tile turn
    (Q6StructuralSpelling.physicalSpell (Q6DStructural.reader false false))
  apply congrArg (FrozenFrames.tile turn)
  funext d
  rcases d with ⟨a, sign⟩
  fin_cases a <;> cases sign <;> rfl

/-- The source-level Q6E fibre through the frame map. -/
theorem q6e_sourceFamily_fibre (turn : Fin 4) :
    (R5Q6Lo3Q6EStructural.sourceFamily turn).fibre zm
      (some (FrozenFrames.label turn launchQ)) = {FrozenFrames.tile turn launchLU} := by
  change (FrozenFrames.family turn R5Q6Lo3Q6EStructural.sourceBase).fibre zm
    ((some launchQ).map (FrozenFrames.label turn)) = _
  rw [FrozenFrames.fibre_family, R5StarOrientationHeads.inverse_rotation_zm, sourceBase_fibre,
    Finset.image_singleton]

/-- **Exact installed Q6E fibre at the launch label.** -/
theorem q6e_installed_fibre (turn frame : Fin 4) :
    (P5TOwnFibre.installed
      (R5Inventory.r5Inventory.family (Fam.q6e frame))).fibre
      (P5TOwnFibre.turn turn zm) (some (FrozenFrames.label turn launchQ)) =
        if frame = turn then {FrozenFrames.tile turn launchLU} else ∅ := by
  have h := P5TOwnFibre.recv_frame R5Q6Lo3Q6EStructural.sourceBase
    (R5Inventory.r5Inventory.family (Fam.q6e frame)) frame
    (P5TOwnPlatform.q6e_stock frame)
    (fun _ => True) (fun _ _ _ => True.intro)
    (P5TOwnFibre.classShaped_q6e (fun _ => True)) (fun _ => True.intro)
    turn launchQ launchQ_closed True.intro zm
  rw [sourceBase_fibre, Finset.image_singleton] at h
  rw [launchLU_seam_identity] at h
  rw [turn_zm] at h ⊢
  exact h

/-- **Q6E receiver of the launch label.** -/
theorem q6e_receiver_unique (turn frame : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ (P5TOwnFibre.installed
      (R5Inventory.r5Inventory.family (Fam.q6e frame))).stock)
    (hf : tile zm = some (FrozenFrames.label turn launchQ)) :
    tile = R5StarOutgoingSource.PaperStatic.ordinaryHead false turn := by
  have hm : tile ∈ (P5TOwnFibre.installed
      (R5Inventory.r5Inventory.family (Fam.q6e frame))).fibre
      (P5TOwnFibre.turn turn zm) (some (FrozenFrames.label turn launchQ)) :=
    Family.mem_fibre.mpr ⟨ht, by rw [turn_zm]; exact hf⟩
  rw [q6e_installed_fibre] at hm
  by_cases hframe : frame = turn
  · rw [if_pos hframe] at hm
    rw [Finset.mem_singleton.mp hm, launchLU_eq_ordinaryHead]
  · rw [if_neg hframe] at hm
    exact absurd hm (Finset.notMem_empty _)

/-! ### Q6D -/

theorem q6d_classShaped :
    P5TOwnFibre.ClassShaped FamiliesSmall.q6dFamily (fun _ => True) := by
  intro y hy d m hm _
  obtain ⟨p, rfl⟩ := R5StarOrientationHeads.base_coverage y hy
  exact P5TOwnStrings.unframed_of_closed_or_side
    (Or.inl (R5StarOrientationHeads.base_closed p d m hm))

theorem q6d_base_fibre :
    FamiliesSmall.q6dFamily.fibre zm (some launchQ) = {R5StarOrientationHeads.base false} := by
  ext t
  simp only [Family.mem_fibre, Finset.mem_singleton]
  constructor
  · rintro ⟨ht, hf⟩
    obtain ⟨p, rfl⟩ := R5StarOrientationHeads.base_coverage t ht
    rw [R5StarOrientationHeads.base_input p] at hf
    have hlabel : R5StarOrientationHeads.inputLabel p = launchQ := Option.some.inj hf
    have hp : p = false := by
      have h2 : Q6StructuralReader.Label.north (.lo p Q6StructuralState.State.head 3) =
          Q6StructuralReader.Label.north (.lo false Q6StructuralState.State.head 3) := by
        apply OwnedSpellInj.labelSpell_injective
        exact hlabel
      exact (NorthPort.lo.inj (Q6StructuralReader.Label.north.inj h2)).1
    rw [hp]
  · rintro rfl
    exact ⟨R5StarOrientationHeads.base_member false,
      by rw [R5StarOrientationHeads.base_input]; rfl⟩

theorem q6d_tile_eq_head (turn : Fin 4) :
    FrozenFrames.tile turn (R5StarOrientationHeads.base false) =
      R5StarOutgoingSource.PaperStatic.ordinaryHead false turn := rfl

theorem q6d_seam_identity (turn : Fin 4) :
    P5SeamRepair.seamRepairAll
        (FrozenFrames.tile turn (R5StarOrientationHeads.base false)) =
      FrozenFrames.tile turn (R5StarOrientationHeads.base false) :=
  R5StarQ6EvenStationOwnership.seam_fixed turn (R5StarOrientationHeads.base false)
    (fun d m hm => R5StarOrientationHeads.base_closed false d m hm)

theorem q6d_stock (frame : Fin 4) :
    (R5Inventory.r5Inventory.family (Fam.q6d frame)).stock =
      FamiliesSmall.q6dFamily.stock.image (FrozenFrames.tile frame) := by
  rw [R5StarOrientationHeads.catalog_stock]
  exact FrozenFrames.stock_family frame FamiliesSmall.q6dFamily

/-- **Exact installed Q6D fibre at the launch label.** -/
theorem q6d_installed_fibre (turn frame : Fin 4) :
    (P5TOwnFibre.installed
      (R5Inventory.r5Inventory.family (Fam.q6d frame))).fibre
      (P5TOwnFibre.turn turn zm) (some (FrozenFrames.label turn launchQ)) =
        if frame = turn then
          {R5StarOutgoingSource.PaperStatic.ordinaryHead false turn} else ∅ := by
  have h := P5TOwnFibre.recv_frame FamiliesSmall.q6dFamily
    (R5Inventory.r5Inventory.family (Fam.q6d frame)) frame
    (q6d_stock frame)
    (fun _ => True) (fun _ _ _ => True.intro)
    q6d_classShaped (fun _ => True.intro)
    turn launchQ launchQ_closed True.intro zm
  rw [q6d_base_fibre, Finset.image_singleton] at h
  rw [q6d_seam_identity, q6d_tile_eq_head] at h
  rw [turn_zm] at h ⊢
  exact h

/-- **Q6D receiver of the launch label.** -/
theorem q6d_receiver_unique (turn frame : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ (P5TOwnFibre.installed
      (R5Inventory.r5Inventory.family (Fam.q6d frame))).stock)
    (hf : tile zm = some (FrozenFrames.label turn launchQ)) :
    tile = R5StarOutgoingSource.PaperStatic.ordinaryHead false turn := by
  have hm : tile ∈ (P5TOwnFibre.installed
      (R5Inventory.r5Inventory.family (Fam.q6d frame))).fibre
      (P5TOwnFibre.turn turn zm) (some (FrozenFrames.label turn launchQ)) :=
    Family.mem_fibre.mpr ⟨ht, by rw [turn_zm]; exact hf⟩
  rw [q6d_installed_fibre] at hm
  by_cases hframe : frame = turn
  · rw [if_pos hframe] at hm
    exact Finset.mem_singleton.mp hm
  · rw [if_neg hframe] at hm
    exact absurd hm (Finset.notMem_empty _)

end LaunchInstalled









/- Plain comments, not docstrings: namespaces follow. -/
-- The F `.f`, LIFT and Z10B source walks, re-targeted at the even launch.
namespace NP

theorem prefix_append_str (p r : String) : p.toList <+: (p ++ r).toList := by
  rw [String.toList_append]
  exact List.prefix_append _ _

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.U4.R5Inventory
open Tile.Section4.Round3.R5SeedRootedNative (NoStartIn replace_keep replace_hit)

/-! ## Stems separated from the Q6SER port -/

/-- A literal stem `p` separates from the Q6SER port: `p` and `portLabel` are
prefix-incomparable. -/
def Sep (p : String) : Prop :=
  ¬ p.toList <+: launchQ.toList ∧ ¬ launchQ.toList <+: p.toList

instance (p : String) : Decidable (Sep p) := by unfold Sep; infer_instance

/-- `ℓ` begins with a literal stem separated from `portLabel`. -/
def Stem (ℓ : String) : Prop := ∃ p rest, Sep p ∧ ℓ = p ++ rest

theorem Stem.lit {ℓ : String} (h : Sep ℓ) : Stem ℓ := ⟨ℓ, "", h, by simp⟩

theorem Stem.append {ℓ : String} (h : Stem ℓ) (x : String) : Stem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

/-- **A separated label is never a framed Q6SER port.** -/
theorem Stem.not_port {ℓ : String} (h : Stem ℓ) (k : Fin 4) :
    ℓ ≠ FrozenFrames.label k launchQ := by
  obtain ⟨p, rest, ⟨h1, h2⟩, rfl⟩ := h
  intro he
  have hp : p.toList <+: (p ++ rest).toList := prefix_append_str _ _
  have hq : launchQ.toList <+: (p ++ rest).toList := by
    rw [he]; exact prefix_append_str _ _
  rcases List.prefix_or_prefix_of_prefix hp hq with h' | h'
  · exact h1 h'
  · exact h2 h'

theorem str_toString (s : String) : toString s = s := rfl



/-- Peel a left-associated spelling down to a head literal that separates. -/
macro "np_stem_tac" : tactic =>
  `(tactic| repeat (first | exact Stem.lit (by decide) | apply Stem.append))

/-! ## The north17 `lo` ports of TRV, DELAY and TDM

A north17 port `…base,lo[<parity>,<parity>:k<state>…` agrees with `portLabel` up to the
state name when the parity is odd; the state name then separates at its first letter
(`TRV`, `DLY.`, `TDM.` against `Q6SER`). -/

section Lo

/-- Every TRAVEL source state name begins with `TRV`. -/
theorem trv_ssn (s : TravelTrvR5Control.State) :
    ∃ r, TravelTrvR5Control.sourceStateName s = "TRV" ++ r := by
  unfold TravelTrvR5Control.sourceStateName
  generalize TravelTrvR5Control.stateName s = n
  cases n with
  | q c =>
    refine ⟨".q" ++ toString c, ?_⟩
    show "TRV.q" ++ toString c = _
    rw [← String.append_assoc, show ("TRV" ++ ".q" : String) = "TRV.q" by decide]
  | header m =>
    cases m
    all_goals first | exact ⟨".HD", by decide⟩ | exact ⟨".HT", by decide⟩
  | final k =>
    refine ⟨".END." ++ TravelTrvR5Control.renderFinalKey k, ?_⟩
    show "TRV.END." ++ TravelTrvR5Control.renderFinalKey k = _
    rw [← String.append_assoc, show ("TRV" ++ ".END." : String) = "TRV.END." by decide]

theorem trv_lo_stem (p s) (n : Nat) :
    Stem (TravelTrvR5Spelling.northPortSpell (.lo p s n)) := by
  obtain ⟨r, hr⟩ := trv_ssn s
  cases p <;>
    (dsimp only [TravelTrvR5Spelling.northPortSpell, TravelTrvR5Spelling.northBase, TravelTrvR5Spelling.sourceStateName]; try simp only [hr, ← String.append_assoc]) <;> np_stem_tac

/-- Every DELAY state name begins with `DLY.`. -/
theorem dly_ssn (s : DelayStructuralControl.DState) :
    ∃ r, DelayStructuralControl.stateName s = "DLY." ++ r := by
  obtain ⟨v, hv⟩ := s
  cases v with
  | idle phase =>
    refine ⟨"I" ++ toString phase.val, ?_⟩
    show "DLY.I" ++ toString phase.val = _
    rw [← String.append_assoc, show ("DLY." ++ "I" : String) = "DLY.I" by decide]
  | output phase first held seen =>
    refine ⟨"O" ++ toString phase.val ++ (if first then "F" else "") ++ "p" ++
      DelayStructuralControl.bitName held ++ "s" ++ DelayStructuralControl.bitName seen, ?_⟩
    show "DLY.O" ++ toString phase.val ++ (if first then "F" else "") ++ "p" ++
      DelayStructuralControl.bitName held ++ "s" ++ DelayStructuralControl.bitName seen = _
    simp only [String.append_assoc]
    rw [show ("DLY.O" : String) = "DLY." ++ "O" by decide, String.append_assoc]

theorem dly_lo_stem (μ p s) (n : Nat) :
    Stem (DelayStructuralNorthSpelling.spell μ (.lo p s n)) := by
  obtain ⟨r, hr⟩ := dly_ssn s
  cases p <;>
    (dsimp only [DelayStructuralNorthSpelling.spell, DelayStructuralNorthSpelling.portSpell, DelayStructuralNorthSpelling.northBase, DelayStructuralControl.sourceStateName]; try simp only [hr, ← String.append_assoc]) <;> np_stem_tac

theorem tdm_lo_stem (j : TdmStructuralCore.Pass) (μ : TdmStructuralCore.Mode)
    (p : TdmStructuralCore.Parity) (k : Nat) : Stem (TdmStructuralNorth.lo j μ p k) := by
  unfold TdmStructuralNorth.lo TdmStructuralNorth.localLab TdmStructuralNorth.baseLab
    TdmStructuralNorth.rawLab TdmStructuralCore.modeSpell
  apply Stem.append
  cases p <;>
    simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      TdmStructuralNorth.stateName, TdmStructuralCore.passName, ← String.append_assoc] <;>
    np_stem_tac

end Lo

/-! ### Component `TRV` (separating stems on every face) -/
/-!
# Separating stems of the TRAVEL (TRV) and DELAY component labels

Every face label of the frame-zero TRAVEL family `trvFamily` and every
(tagged) face label of the DELAY family `delayFamily` begins with a
separating literal stem (`Stem`): here a literal prefix-incomparable with
`portLabel` (this file's `Sep`; the census proof structure is copied, the
north17 `lo` ports additionally split on parity and state name).

The proof is a structural walk over the source generators.  Every TRV
label is one of
* a north17 station port `northPortSpell g` (head `c43-r1-north[north17[`),
* a guide port `guidePortSpell` (heads `c43-r1-guide-in[`, `c43-r1-edge[`,
  `c43-r1-guide-fork[`),
* a reset start (`c43-r1-reset-start[`),
* a keyed route label `routeLabel k family fields` with a literal family
  (`c43-r1-edge`, `c43-r1-reset-…`),
* a receiver launch `nextLaunch p k` (a TRV, DELAY, TDM or TDN north17 `lo`
  port, all with head `c43-r1-north[north17[base,`).
Every DELAY label constructor is spelled with one of the analogous heads,
the unused excursion fallback `UNUSED-EXCURSION-LABEL`, or the gate base
`c43-r1-north[north17[base,lo[e,e:kTRV.H`.
-/

set_option linter.unusedSimpArgs false

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4

/-! ## Tiles and placed lists all of whose labels have a stem -/

/-- Every present face label of `t` begins with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → Stem l

/-- Every placed tile of `L` has only stemmed face labels. -/
def AllStem (L : List (Position 3 × PhysicalTile 3 String)) : Prop :=
  ∀ x ∈ L, TileStem x.2

theorem allStem_nil : AllStem [] := by intro x hx; simp at hx

theorem allStem_append {a b : List (Position 3 × PhysicalTile 3 String)}
    (ha : AllStem a) (hb : AllStem b) : AllStem (a ++ b) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact ha x h
  · exact hb x h

theorem allStem_cons {x : Position 3 × PhysicalTile 3 String}
    {l : List (Position 3 × PhysicalTile 3 String)}
    (hx : TileStem x.2) (hl : AllStem l) : AllStem (x :: l) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | h
  · exact hx
  · exact hl y h

theorem allStem_map {α : Type} (l : List α)
    (f : α → Position 3 × PhysicalTile 3 String)
    (h : ∀ a ∈ l, TileStem (f a).2) : AllStem (l.map f) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact h a ha

theorem allStem_flatMap {α : Type} (l : List α)
    (f : α → List (Position 3 × PhysicalTile 3 String))
    (h : ∀ a ∈ l, AllStem (f a)) : AllStem (l.flatMap f) := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  exact h a ha x hx

/-- A stem for `"c43-r1-" ++ family ++ …` from a separating literal
`"c43-r1-" ++ family`. -/
theorem stem_c43 {family : String} (h : Sep ("c43-r1-" ++ family)) (rest : String) :
    Stem ("c43-r1-" ++ family ++ rest) :=
  Stem.append (Stem.lit h) rest

/-! ## TRAVEL label spellings -/

section TRV

open TravelTrvR5Spelling TravelTrvR5Route

/-- Every north17 station port of TRAVEL begins with `c43-r1-north[north17[`. -/
theorem trv_northPort_stem (g : NorthPort) : Stem (northPortSpell g) := by
  cases g
  case lo p s n => exact trv_lo_stem p s n
  all_goals ((dsimp only [northPortSpell, northBase]; try simp only [← String.append_assoc]); np_stem_tac)

/-- Every TRAVEL guide port begins with a literal guide/edge head. -/
theorem trv_guidePort_stem (p : Parity) (next : TravelTrvR5Control.State)
    (g : GuidePort) : Stem (guidePortSpell p next g) := by
  cases g <;> (dsimp only [guidePortSpell]; try simp only [← String.append_assoc]) <;> np_stem_tac

theorem trv_resetStartSpell_stem (p : Parity) (s : TravelTrvR5Control.State) :
    Stem (resetStartSpell p s) := by
  (dsimp only [resetStartSpell]; try simp only [← String.append_assoc]); np_stem_tac

theorem trv_resetStart_stem (p : Parity) (k : TravelTrvR5Key.Key) :
    Stem (resetStart p k) := by
  (dsimp only [resetStart]; try simp only [← String.append_assoc]); np_stem_tac

/-- A keyed route label stems as soon as its `c43-r1-<family>` head separates. -/
theorem trv_routeLabel_stem (k : TravelTrvR5Key.Key) (family : String)
    (fields : List String) (h : Sep ("c43-r1-" ++ family)) :
    Stem (routeLabel k family fields) := by
  simp only [routeLabel, keyed, ← String.append_assoc]
  repeat (first | exact Stem.lit h | apply Stem.append)

theorem trv_tailEdge_stem (p : Parity) (k : TravelTrvR5Key.Key) (i : Nat) :
    Stem (tailEdge p k i) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_tailFork_stem (p : Parity) (k : TravelTrvR5Key.Key) :
    Stem (tailFork p k) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_lowerStart_stem (p : Parity) (k : TravelTrvR5Key.Key) (b : Bool) :
    Stem (lowerStart p k b) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_lowerEdge_stem (p : Parity) (k : TravelTrvR5Key.Key) (b : Bool) (i : Nat) :
    Stem (lowerEdge p k b i) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_westIn_stem (p : Parity) (k : TravelTrvR5Key.Key) :
    Stem (westIn p k) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_westEdge_stem (p : Parity) (k : TravelTrvR5Key.Key) (i : Nat) :
    Stem (westEdge p k i) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_westArrive_stem (p : Parity) (k : TravelTrvR5Key.Key) :
    Stem (westArrive p k) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_upperStart_stem (p : Parity) (k : TravelTrvR5Key.Key) :
    Stem (upperStart p k) := trv_routeLabel_stem _ _ _ (by decide)
theorem trv_headEdge_stem (p : Parity) (k : TravelTrvR5Key.Key) (i : Nat) :
    Stem (headEdge p k i) := trv_routeLabel_stem _ _ _ (by decide)

/-- Every receiver launch (TRV, DELAY, TDM, TDN) is a north17 `lo` port. -/
theorem trv_nextLaunch_stem (p : Parity) (k : TravelTrvR5Key.Key) :
    Stem (nextLaunch p k) := by
  cases k <;> (dsimp only [nextLaunch, trvLaunch, delayLaunch, tdmLaunch]; try simp only []) <;>
  first
    | with_reducible exact trv_lo_stem _ _ _
    | with_reducible exact dly_lo_stem _ _ _ _
    | with_reducible exact tdm_lo_stem _ _ _ _
    | (cases p <;> (dsimp only [tdnLaunch]; try simp only [← String.append_assoc]) <;> np_stem_tac)

end TRV

/-! ## TRAVEL station tiles -/

section TRVStation

open TravelTrvR5Spelling TravelTrvR5Control TravelTrvR5Reader TravelTrvR5Store
  TravelTrvR5Return TravelTrvR5Guide TravelTrvR5Station

theorem trv_tile2_stem (d₁ : Direction 3) (g₁ : String) (d₂ : Direction 3) (g₂ : String)
    (h₁ : Stem g₁) (h₂ : Stem g₂) : TileStem (tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem trv_readerTile_stem (p : Parity) (s : State) (b : Bool) (r : Role) :
    TileStem (readerTile p s b r) := by
  intro e l h
  cases r <;> simp only [readerTile] at h <;> split_ifs at h <;> cases h <;>
    exact trv_northPort_stem _

theorem trv_rawStorePiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (rawStorePiece p s b) := by
  have hn := trv_northPort_stem
  unfold rawStorePiece
  dsimp only
  refine allStem_append (allStem_append (allStem_append (allStem_append
    (allStem_cons ?_ allStem_nil) ?_) (allStem_cons ?_ (allStem_cons ?_ allStem_nil)))
    (allStem_map _ _ ?_)) ?_
  · dsimp only [startTile]; split_ifs <;> exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · split_ifs
    · exact allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) allStem_nil
    · exact allStem_nil
  · exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · intro i _; exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · split_ifs
    · simp only [oddTerminal]
      repeat (first | exact allStem_nil |
        exact allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ‹_› |
        refine allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ?_)
    · simp only [evenTerminal]
      repeat (first | exact allStem_nil |
        refine allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ?_)

theorem trv_changedStoreTile_stem (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : TileStem t) :
    TileStem (changedStoreTile p s b q t) := by
  intro e l h
  simp only [changedStoreTile] at h
  split_ifs at h
  · cases h; exact trv_northPort_stem _
  · cases h; exact trv_northPort_stem _
  · exact ht e l h

theorem trv_nativeStorePiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (nativeStorePiece p s b) := by
  unfold nativeStorePiece
  dsimp only
  apply allStem_flatMap
  intro x hx
  obtain ⟨q, t⟩ := x
  have ht : TileStem t := trv_rawStorePiece_stem p s b _ hx
  dsimp only
  split_ifs
  · exact allStem_cons (trv_tile2_stem _ _ _ _ (trv_northPort_stem _) (trv_northPort_stem _))
      (allStem_cons (trv_changedStoreTile_stem p s b q t ht) allStem_nil)
  · exact allStem_cons (trv_changedStoreTile_stem p s b q t ht) allStem_nil

theorem trv_returnTile_stem (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileStem (returnTile p s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> cases h <;> exact trv_northPort_stem _

theorem trv_changedReturnTile_stem (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileStem (changedReturnTile p s b i) := by
  intro e l h
  simp only [changedReturnTile] at h
  split_ifs at h
  · cases h; exact trv_northPort_stem _
  · cases h; exact trv_northPort_stem _
  · exact trv_returnTile_stem p s b i e l h

theorem trv_changedLoTile_stem (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : TileStem t) :
    TileStem (changedLoTile p s b q t) := by
  intro e l h
  simp only [changedLoTile] at h
  split_ifs at h
  all_goals first
    | (cases h; done)
    | (cases h; exact trv_guidePort_stem _ _ _)
    | exact ht e l h

theorem trv_nativeReturnPiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (nativeReturnPiece p s b) := by
  have hn := trv_northPort_stem
  unfold nativeReturnPiece
  refine allStem_append ?_ ?_
  · unfold nativeReturnPath
    dsimp only
    apply allStem_flatMap
    intro i _
    split_ifs
    · exact allStem_cons (trv_changedReturnTile_stem p s b i)
        (allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) allStem_nil)
    · exact allStem_cons (trv_changedReturnTile_stem p s b i) allStem_nil
  · apply allStem_map
    intro x hx
    obtain ⟨q, t⟩ := x
    apply trv_changedLoTile_stem
    have hl : AllStem (if p = .odd then oddLoTail p s b else evenLoTail p s b) := by
      split_ifs
      · simp only [oddLoTail]
        exact allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) allStem_nil
      · simp only [evenLoTail]
        repeat (first | exact allStem_nil |
          refine allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ?_)
    exact hl _ hx

theorem trv_guideTile_stem (p : Parity) (next : State) (i : Fin 63) :
    TileStem (guideTile p next i) := by
  intro e l h
  simp only [guideTile] at h
  split_ifs at h <;> cases h <;> exact trv_guidePort_stem _ _ _

theorem trv_forkTile_stem (p : Parity) (s : State) (b : Bool) :
    TileStem (forkTile p s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h <;> cases h
  · exact trv_guidePort_stem _ _ _
  · exact trv_northPort_stem _
  · exact trv_resetStartSpell_stem _ _

/-- Every placed tile of a TRAVEL station has only stemmed labels. -/
theorem trv_stationPiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (stationPiece p s b) := by
  unfold stationPiece nativeStationPiece
  refine allStem_append (allStem_append (allStem_append (allStem_append ?_ ?_) ?_) ?_)
    (allStem_cons (trv_forkTile_stem p s b) allStem_nil)
  · unfold readerPiece
    exact allStem_map _ _ (fun r _ => trv_readerTile_stem p s b r)
  · exact trv_nativeStorePiece_stem p s b
  · exact trv_nativeReturnPiece_stem p s b
  · unfold guidePiece
    exact allStem_map _ _ (fun i _ => trv_guideTile_stem p _ i)

end TRVStation

/-! ## TRAVEL keyed return routes -/

section TRVRoute

open TravelTrvR5Spelling TravelTrvR5Route

theorem trv_serialTile_stem (xs : List Pt) (producer : Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length)
    (hin : Stem incoming) (hedge : ∀ n, Stem (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → Stem g) :
    TileStem (serialTile xs producer incoming edge finalPort i) := by
  intro e l h
  simp only [serialTile] at h
  cases finalPort with
  | none =>
    split_ifs at h
    all_goals first
      | (cases h; exact hin)
      | (cases h; exact hedge _)
      | (simp only at h; split_ifs at h; cases h; exact hedge _)
  | some dg =>
    obtain ⟨d₀, g₀⟩ := dg
    split_ifs at h
    all_goals first
      | (cases h; exact hin)
      | (cases h; exact hedge _)
      | (simp only at h; split_ifs at h; cases h; exact hedge _)
      | (simp only at h; split_ifs at h; cases h; exact hfin d₀ _ rfl)

theorem trv_serialPiece_stem (xs : List Pt) (producer : Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (hin : Stem incoming) (hedge : ∀ n, Stem (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → Stem g) :
    AllStem (serialPiece xs producer incoming edge finalPort) := by
  unfold serialPiece
  exact allStem_map _ _ (fun i _ =>
    trv_serialTile_stem xs producer incoming edge finalPort i hin hedge hfin)

theorem trv_twoTile_stem (a b : String) (ha : Stem a) (hb : Stem b) :
    TileStem (fun e : Direction 3 =>
      if e = xp then some a else if e = xm then some b else none) := by
  intro e l h
  simp only at h
  split_ifs at h <;> cases h <;> assumption

theorem trv_westTile_stem (p : Parity) (k : TravelTrvR5Key.Key) (i : Fin 30) :
    TileStem (westTile p k i) := by
  unfold westTile
  apply trv_twoTile_stem
  · split
    · exact trv_westIn_stem _ _
    · exact trv_westEdge_stem _ _ _
  · split
    · exact trv_westEdge_stem _ _ _
    · exact trv_westArrive_stem _ _

theorem trv_threeTile_stem (a b c : String) (ha : Stem a) (hb : Stem b) (hc : Stem c) :
    TileStem (fun e : Direction 3 =>
      if e = xp then some a else if e = zm then some b
      else if e = zp then some c else none) := by
  intro e l h
  simp only at h
  split_ifs at h <;> cases h <;> assumption

/-- Every placed tile of a TRAVEL keyed return route has only stemmed labels. -/
theorem trv_routePiece_stem (p : Parity) (k : TravelTrvR5Key.Key) (n0 : Fin 5) :
    AllStem (routePiece p k n0) := by
  unfold routePiece
  dsimp only
  refine allStem_append (allStem_append (allStem_append ?_ ?_) ?_) ?_
  · unfold tailPiece
    exact trv_serialPiece_stem _ _ _ _ _ (trv_resetStart_stem p k)
      (trv_tailEdge_stem p k) (by intro d g h; cases h; exact trv_tailFork_stem p k)
  · exact allStem_cons (trv_threeTile_stem _ _ _ (trv_tailFork_stem p k)
      (trv_lowerStart_stem p k true) (trv_upperStart_stem p k)) allStem_nil
  · apply allStem_flatMap
    intro j _
    unfold segmentPiece
    dsimp only
    refine allStem_append (allStem_append ?_ ?_) ?_
    · unfold lowerPiece
      exact trv_serialPiece_stem _ _ _ _ _ (trv_lowerStart_stem p k _)
        (trv_lowerEdge_stem p k _) (by intro d g h; cases h; exact trv_westIn_stem p k)
    · unfold westPiece
      exact allStem_map _ _ (fun i _ => trv_westTile_stem p k i)
    · exact allStem_cons (trv_threeTile_stem _ _ _ (trv_westArrive_stem p k)
        (trv_lowerStart_stem p k false) (trv_upperStart_stem p k)) allStem_nil
  · unfold headPiece
    exact trv_serialPiece_stem _ _ _ _ _ (trv_upperStart_stem p k)
      (trv_headEdge_stem p k) (by intro d g h; cases h; exact trv_nextLaunch_stem p k)

end TRVRoute

/-- **TRAVEL face labels are stemmed.**  Every face label generated by the
frame-zero TRAVEL family (stations and the eleven keyed return routes)
begins with a separating literal stem.  Proof: a station or route index
names a placed tile of `stationPiece` / `routePiece`, and every placed tile
of those lists has only stemmed labels (`trv_stationPiece_stem`,
`trv_routePiece_stem`). -/
theorem trv_stem :
    Tile.Section4.U4.TravelTrvR5Family.trvFamily.FaceLabelsIn (fun _ ℓ => Stem ℓ) := by
  intro i e l h
  have ht : Tile.Section4.U4.TravelTrvR5Family.trvFamily.gen i ∈
      Tile.Section4.U4.TravelTrvR5Family.trvFamily.stock := Family.mem_stock.mpr ⟨i, rfl⟩
  generalize Tile.Section4.U4.TravelTrvR5Family.trvFamily.gen i = t at ht h
  rcases (TravelTrvR5Family.mem_trvFamily_stock_iff t).mp ht with hs | hr
  · obtain ⟨p, u, b, q, hm⟩ := (TravelTrvR5Station.mem_stationFamily_stock_iff t).mp hs
    exact trv_stationPiece_stem p u b (q, t) hm e l h
  · obtain ⟨i, rfl⟩ := Family.mem_stock.mp hr
    exact trv_routePiece_stem i.1.1 i.1.2.1 i.1.2.2 _ (List.getElem_mem i.2.isLt) e l h

/-! ## DELAY labels -/

section DLY

open DelayStructuralCore

/-- Every DELAY label is spelled (after frame tagging) with a separating
literal head: north17 station ports, guide ports, reset starts, west-chain
and route ports, the unused excursion fallback, and the TRV gate base. -/
theorem delay_taggedSpell_stem (a : DelayStructuralCore.Label) :
    Stem (FamilyF0DelayTagged.taggedSpell a).1 := by
  cases a with
  | north μ port =>
    cases port
    case lo p s n =>
      (dsimp only [FamilyF0DelayTagged.taggedSpell, DelayStructuralSpelling.spell]; try simp only [])
      exact dly_lo_stem _ _ _ _
    all_goals
      (dsimp only [FamilyF0DelayTagged.taggedSpell, DelayStructuralSpelling.spell, DelayStructuralNorthSpelling.spell, DelayStructuralNorthSpelling.portSpell, DelayStructuralNorthSpelling.northBase]; try simp only [← String.append_assoc])
      np_stem_tac
  | guide μ p next port =>
    cases port <;>
      (dsimp only [FamilyF0DelayTagged.taggedSpell, DelayStructuralSpelling.spell, DelayStructuralNorthSpelling.guidePortSpell]; try simp only [← String.append_assoc]) <;> np_stem_tac
  | excursion μ p k port =>
    (dsimp only [FamilyF0DelayTagged.taggedSpell, DelayStructuralSpelling.spell]; try simp only [])
    exact Stem.lit (by decide)
  | resetStart μ p token =>
    (dsimp only [FamilyF0DelayTagged.taggedSpell, DelayStructuralSpelling.spell, DelayStructuralNorthSpelling.resetStartSpell]; try simp only [← String.append_assoc])
    np_stem_tac
  | west g =>
    obtain ⟨μ, p, k, port⟩ := g
    cases port <;>
      (dsimp only [FamilyF0DelayTagged.taggedSpell, DelayStructuralSpelling.spell, DelayStructuralWestSpelling.spell, DelayStructuralWestSpelling.portSpell]; try simp only [← String.append_assoc]) <;> np_stem_tac
  | route μ p k port =>
    cases port <;>
      (dsimp only [FamilyF0DelayTagged.taggedSpell, DelayStructuralSpelling.spell, DelayStructuralSpelling.routeSpell, DelayStructuralSpelling.routePortSpell]; try simp only [← String.append_assoc]) <;> np_stem_tac
  | gate μ p =>
    cases p <;> (dsimp only [FamilyF0DelayTagged.taggedSpell, FamilyF0DelayTagged.gateBase, DelayStructuralWestSpelling.paritySpell]; try simp only [← String.append_assoc]) <;>
    np_stem_tac

end DLY

/-- **DELAY face labels are stemmed.**  Every face label of the native DELAY
family, spelled through the frame-tagged `taggedSpell`, begins with a
separating literal stem; in fact this holds for every DELAY label
constructor (`delay_taggedSpell_stem`). -/
theorem delay_stem :
    Tile.Section4.U4.DelayStructuralInventory.delayFamily.FaceLabelsIn
      (fun _ a => Stem (Tile.Section4.U4.FamilyF0DelayTagged.taggedSpell a).1) :=
  fun _ _ a _ => delay_taggedSpell_stem a


end FLCTrv


/-! ### Component `LFT` (separating stems on every face) -/
/-!
# Separating stems of every LFT face label

Every face label of the R5 LFT String family (`lftFamily`: the sheared LIFT_1
station and keyed-route families, and the LFT.2/3 copy passes) begins with a
separating literal stem (`Stem`).

Proof architecture.
* `Good p` strengthens `Sep p` by asking that neither LFT1 renaming pattern
  (`LFT1.END.LFT1D`, `LFT1D`) can start inside `p`; `LStem` is the matching
  stem predicate.  Every LIFT_1 source label (north17 ports, guide ports,
  reset start, keyed route labels, receiver launch, shear bridge labels) is an
  `LStem`, by its literal head.
* `TileIn P t` says every present face of `t` satisfies `P`; `AllIn P xs`
  lifts it to placed-tile lists.  The source constructors (`tile2`,
  `serialTile`, `setFace`, the station edits, the shear) preserve `AllIn P`
  whenever their new labels satisfy `P`.
* The copy spelling `copySpell` (two `String.replace`s, then a mode suffix)
  sends an `LStem` label to a `Stem` label: `replace_keep` keeps the good
  literal stem.
-/




/-! ### Component `TDM` (separating stems on every face) -/
/-!
# Separating stems on every face of the TDM component

Every nonblank face label of every physical tile of
`TdmStructuralPassFamily.componentFamily` (stations with their north17 and
outer-shear bridges, the 63-tile guide, the decision fork, and the sheared
keyed return route) begins with a separating literal stem in the sense of
`Stem`.  The proof is structural: each label constructor of the TDM source
grammar is shown to begin with one of the literals
`c43-r1-north[`, `c43-r1-guide-in[`, `c43-r1-edge[`, `c43-r1-guide-fork[`,
`c43-r1-shear[`, `c43-r1-reset-…`, and each tile constructor is shown to
place only such labels on its faces.  No stock or index type is enumerated.
-/

namespace FLCTdm

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Tile.Section4.U4.TdmStructuralCore

namespace TdmHard

/-! ## Label constructors -/

theorem modeSpell_stem {a : String} (h : Stem a) (μ : Mode) : Stem (modeSpell μ a) :=
  h.append _

/-- A station label stems as soon as its `north17[base,<family>` head separates (every
station family other than `lo` does at the family name). -/
theorem baseLab_stem (μ : Mode) (family : String) (fields : List String)
    (h : Sep ("c43-r1-north[north17[base," ++ family)) :
    Stem (TdmStructuralNorth.baseLab μ family fields) := by
  unfold TdmStructuralNorth.baseLab TdmStructuralNorth.rawLab
  apply modeSpell_stem
  simp only [← String.append_assoc]
  repeat (first | exact Stem.lit h | apply Stem.append)

theorem localLab_stem (j : TdmStructuralCore.Pass) (μ : Mode) (p : Parity) (family : String)
    (fields : List String) (h : Sep ("c43-r1-north[north17[base," ++ family)) :
    Stem (TdmStructuralNorth.localLab j μ p family fields) :=
  baseLab_stem _ _ _ h

theorem transitionLab_stem (j : TdmStructuralCore.Pass) (μ : Mode) (p : Parity) (b : Bool)
    (family : String) (fields : List String)
    (h : Sep ("c43-r1-north[north17[base," ++ family)) :
    Stem (TdmStructuralNorth.transitionLab j μ p b family fields) :=
  baseLab_stem _ _ _ h

theorem lo_stem (j : TdmStructuralCore.Pass) (μ : Mode) (p : Parity) (k : Nat) :
    Stem (TdmStructuralNorth.lo j μ p k) := tdm_lo_stem _ _ _ _

theorem sa_stem (j : TdmStructuralCore.Pass) (μ : Mode) (p : Parity) (b : Bool) :
    Stem (TdmStructuralNorth.sa j μ p b) := localLab_stem _ _ _ _ _ (by decide)

theorem bridgeLab_stem (j : TdmStructuralCore.Pass) (μ : Mode) (p : Parity) (b : Bool)
    (n : Fin 2) (o : Bool) : Stem (TdmStructuralNorth.bridgeLab j μ p b n o) := by
  unfold TdmStructuralNorth.bridgeLab
  apply modeSpell_stem
  np_stem_tac

theorem guidePortSpell_stem (j : TdmStructuralCore.Pass) (p : Parity) (g : GuidePort) :
    Stem (guidePortSpell j p g) := by
  cases g <;> (dsimp only [guidePortSpell]; try simp only []) <;> np_stem_tac

theorem shearSpelling_stem (c : String) (k : Nat) :
    Stem (FamilyF0TdmStructural.shearSpelling c k) := by
  unfold FamilyF0TdmStructural.shearSpelling
  np_stem_tac

/-- A keyed route label `c43-r1-<family>[…]#TDMj~μ` has a separating stem as
soon as `c43-r1-<family>` does. -/
theorem routeLabel_stem (j : TdmStructuralCore.Pass) (μ : Mode) (family : String)
    (fields : List String) (hf : Sep ("c43-r1-" ++ family)) :
    Stem (TdmStructuralRouteFamily.routeLabel j μ family fields) := by
  unfold TdmStructuralRouteFamily.routeLabel TdmStructuralRouteFamily.keyed
  apply modeSpell_stem
  exact ((((Stem.lit hf).append _).append _).append _).append _ |>.append _

theorem resetStart_stem (j : TdmStructuralCore.Pass) (μ : Mode) (p : Parity) :
    Stem (TdmStructuralRouteFamily.resetStart j μ p) := by
  unfold TdmStructuralRouteFamily.resetStart
  apply modeSpell_stem
  np_stem_tac

theorem nextLaunch_stem (j : TdmStructuralCore.Pass) (μ : Mode) (p : Parity) :
    Stem (TdmStructuralRouteFamily.nextLaunch j μ p) := by
  unfold TdmStructuralRouteFamily.nextLaunch
  split
  · exact lo_stem _ _ _ _
  · exact dly_lo_stem _ _ _ _

/-! ## Tiles whose every face carries a stem -/

/-- Every nonblank face of `t` carries a label with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → Stem l

theorem tile2_stem {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : Stem g₁) (h₂ : Stem g₂) :
    TileStem (TdmStructuralNorth.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [TdmStructuralNorth.tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tile3_stem {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : Stem g₁) (h₂ : Stem g₂) (h₃ : Stem g₃) :
    TileStem (TdmStructuralNorth.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [TdmStructuralNorth.tile3] at h
  split_ifs at h <;> cases h <;> assumption

theorem withFace_some_stem {t : PhysicalTile 3 String} {f : Direction 3} {g : String}
    (ht : TileStem t) (hg : Stem g) :
    TileStem (FamilyF0TdmStructural.withFace t f (some g)) := by
  intro e l h
  simp only [FamilyF0TdmStructural.withFace] at h
  split_ifs at h
  · cases h; exact hg
  · exact ht e l h

theorem withFace_none_stem {t : PhysicalTile 3 String} {f : Direction 3}
    (ht : TileStem t) : TileStem (FamilyF0TdmStructural.withFace t f none) := by
  intro e l h
  simp only [FamilyF0TdmStructural.withFace] at h
  split_ifs at h
  exact ht e l h

theorem ite_stem {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TileStem a) (hb : TileStem b) : TileStem (if c then a else b) := by
  split <;> assumption

theorem shearBridgeTile_stem (c : String) (k : Nat) (i o : Direction 3) :
    TileStem (FamilyF0TdmStructural.shearBridgeTile c k i o) := by
  intro e l h
  simp only [FamilyF0TdmStructural.shearBridgeTile] at h
  split_ifs at h <;> cases h <;> exact shearSpelling_stem _ _

theorem liftTile_stem {α : Type} (f : α → String) (hf : ∀ a, Stem (f a))
    (t : PhysicalTile 3 α) : TileStem (GlueLift.liftTile f t) := by
  intro e l h
  rw [GlueLift.liftTile_apply] at h
  cases ht : t e with
  | none => simp [ht] at h
  | some a =>
      simp only [ht, Option.map_some, Option.some.injEq] at h
      subst h
      exact hf a

theorem serialTile_stem (xs : List TdmStructuralRouteFamily.Pt)
    (producer : TdmStructuralRouteFamily.Pt) (incoming : String) (edge : Nat → String)
    (d : Direction 3) (g : String) (i : Fin xs.length)
    (hin : Stem incoming) (hedge : ∀ n, Stem (edge n)) (hg : Stem g) :
    TileStem (TdmStructuralRouteFamily.serialTile xs producer incoming edge
      (some (d, g)) i) := by
  intro e l h
  simp only [TdmStructuralRouteFamily.serialTile] at h
  split_ifs at h <;> simp_all <;>
    first
    | (subst h; exact hedge _)
    | (obtain ⟨-, rfl⟩ := h; exact hedge _)

/-! ## Lists of placed tiles -/

/-- Every placed tile of `L` has stems on all its faces. -/
def MovesStem (L : List TdmStructuralNorth.Move) : Prop := ∀ m ∈ L, TileStem m.2

theorem MovesStem.nil : MovesStem [] := by intro m hm; simp at hm

theorem MovesStem.cons {m : TdmStructuralNorth.Move} {L : List TdmStructuralNorth.Move}
    (hm : TileStem m.2) (hL : MovesStem L) : MovesStem (m :: L) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hm
  · exact hL x hx

theorem MovesStem.append {L M : List TdmStructuralNorth.Move}
    (hL : MovesStem L) (hM : MovesStem M) : MovesStem (L ++ M) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hL x hx
  · exact hM x hx

theorem MovesStem.map {α : Type} (L : List α) (f : α → TdmStructuralNorth.Move)
    (h : ∀ a ∈ L, TileStem (f a).2) : MovesStem (L.map f) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact h a ha

theorem MovesStem.flatMap {α : Type} (L : List α) (f : α → List TdmStructuralNorth.Move)
    (h : ∀ a ∈ L, MovesStem (f a)) : MovesStem (L.flatMap f) := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  exact h a ha x hx

/-- Discharge a label-stem goal produced by the station grammar. -/
macro "np_lab_tac" : tactic =>
  `(tactic| with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
    | exact localLab_stem _ _ _ _ _ (by decide)
    | exact transitionLab_stem _ _ _ _ _ _ (by decide)
    | exact bridgeLab_stem _ _ _ _ _ _
    | exact shearSpelling_stem _ _
    | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)

/-- Discharge a tile-stem goal built from `tile2`/`tile3`/`withFace`/`if`. -/
macro "np_tile_tac" : tactic =>
  `(tactic| repeat (with_reducible first
    | assumption
    | apply ite_stem
    | apply withFace_none_stem
    | apply withFace_some_stem
    | apply tile2_stem
    | apply tile3_stem
    | np_lab_tac))

/-- Peel a list of placed tiles. -/
macro "np_moves_tac" : tactic =>
  `(tactic| repeat (with_reducible first
    | exact MovesStem.nil
    | apply MovesStem.cons
    | apply MovesStem.append
    | (dsimp only; np_tile_tac)))

/-! ## Station -/

theorem reader_stem (j : TdmStructuralCore.Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (TdmStructuralNorth.reader j μ p b) := by
  unfold TdmStructuralNorth.reader
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> np_moves_tac

theorem store_stem (j : TdmStructuralCore.Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (TdmStructuralNorth.store j μ p b) := by
  unfold TdmStructuralNorth.store
  dsimp only
  refine MovesStem.append (MovesStem.append ?_ ?_) ?_
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> np_moves_tac
  · refine MovesStem.append ?_ (MovesStem.map _ _ fun k _ => ?_)
    · np_moves_tac
    · dsimp only; np_tile_tac
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> np_moves_tac

theorem returning_stem (j : TdmStructuralCore.Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (TdmStructuralNorth.returning j μ p b) := by
  unfold TdmStructuralNorth.returning
  refine MovesStem.map _ _ fun i _ => ?_
  dsimp only
  unfold TdmStructuralNorth.returnTile
  dsimp only
  apply tile2_stem
  · np_lab_tac
  · split <;> np_lab_tac

theorem loTail_stem (j : TdmStructuralCore.Pass) (μ : Mode) (p : Parity) :
    MovesStem (TdmStructuralNorth.loTail j μ p) := by
  unfold TdmStructuralNorth.loTail
  cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> np_moves_tac

theorem rawNative_stem (j : TdmStructuralCore.Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (TdmStructuralNorth.rawNative j μ p b) := by
  unfold TdmStructuralNorth.rawNative
  exact ((reader_stem j μ p b).append (store_stem j μ p b)).append
    (returning_stem j μ p b) |>.append (loTail_stem j μ p)

theorem patchLo3_stem (j : TdmStructuralCore.Pass) (μ : Mode) (p : Parity) (q : Position 3)
    {t : PhysicalTile 3 String} (ht : TileStem t) :
    TileStem (TdmStructuralNorth.patchLo3 j μ p q t) := by
  unfold TdmStructuralNorth.patchLo3
  np_tile_tac

theorem nativeStation_stem (j : TdmStructuralCore.Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (TdmStructuralNorth.nativeStation j μ p b) := by
  unfold TdmStructuralNorth.nativeStation
  refine MovesStem.flatMap _ _ fun ⟨q, t⟩ ha => ?_
  have ht : TileStem t := rawNative_stem j μ p b (q, t) ha
  dsimp only
  have hp : ∀ s : PhysicalTile 3 String, TileStem s →
      TileStem (TdmStructuralNorth.patchLo3 j μ p q s) :=
    fun s hs => patchLo3_stem j μ p q hs
  have hb0 : TileStem (TdmStructuralNorth.bridge0 j μ p b).2 :=
    tile2_stem (bridgeLab_stem _ _ _ _ _ _) (bridgeLab_stem _ _ _ _ _ _)
  have hb1 : TileStem (TdmStructuralNorth.bridge1 j μ p b).2 :=
    tile2_stem (bridgeLab_stem _ _ _ _ _ _) (bridgeLab_stem _ _ _ _ _ _)
  split_ifs <;>
    repeat (with_reducible first
      | exact MovesStem.nil
      | exact hb0
      | exact hb1
      | apply MovesStem.cons
      | (apply hp; np_tile_tac))

theorem outerBaseMoves_stem (j : TdmStructuralCore.Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (TdmStructuralStationShear.outerBaseMoves j μ p b) := by
  unfold TdmStructuralStationShear.outerBaseMoves
  refine MovesStem.map _ _ fun ⟨q, t⟩ ha => ?_
  have ht : TileStem t := nativeStation_stem j μ p b (q, t) ha
  simp only [TdmStructuralStationShear.outerBaseMove]
  np_tile_tac

theorem station_stem (t : PhysicalTile 3 String)
    (ht : t ∈ TdmStructuralStationShear.shearedStationFamily.stock) : TileStem t := by
  rw [TdmStructuralStationShear.shearedStationFamily, Family.stock_union,
    Finset.mem_union] at ht
  rcases ht with hb | hb
  · obtain ⟨i, rfl⟩ := Family.mem_stock.mp hb
    change TileStem ((TdmStructuralStationShear.outerBaseMoves
      i.1.1.1 i.1.1.2.1 i.1.1.2.2 i.1.2)[i.2.val]'i.2.isLt).2
    exact outerBaseMoves_stem _ _ _ _ _ (List.getElem_mem i.2.isLt)
  · obtain ⟨i, rfl⟩ := Family.mem_stock.mp hb
    change TileStem (TdmStructuralStationShear.bridgeTile
      i.1.1.1 i.1.1.2.1 i.1.1.2.2 i.1.2 i.2.1 i.2.2)
    unfold TdmStructuralStationShear.bridgeTile
    split <;> exact ite_stem (shearBridgeTile_stem _ _ _ _) (shearBridgeTile_stem _ _ _ _)

/-! ## Guide and fork -/

theorem guide_stem (t : PhysicalTile 3 String)
    (ht : t ∈ TdmStructuralPassFamily.Guide.family.stock) : TileStem t := by
  obtain ⟨⟨q, k⟩, rfl⟩ := Family.mem_stock.mp ht
  change TileStem (GlueLift.liftTile (TdmStructuralPassFamily.Guide.relabel q)
    (TdmStructuralGuideFamily.baseTile k))
  exact liftTile_stem _ (fun g => modeSpell_stem (guidePortSpell_stem _ _ _) _) _

theorem fork_stem (t : PhysicalTile 3 String)
    (ht : t ∈ TdmStructuralForkFamily.forkFamily.stock) : TileStem t := by
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  change TileStem (TdmStructuralForkFamily.forkTile i.1 i.2.1 i.2.2)
  unfold TdmStructuralForkFamily.forkTile
  apply tile3_stem
  · exact modeSpell_stem (guidePortSpell_stem _ _ _) _
  · exact lo_stem _ _ _ _
  · unfold TdmStructuralForkFamily.resetStartForkSpelling
    apply modeSpell_stem
    np_stem_tac

/-! ## Sheared keyed return route -/

/-- Discharge a keyed route label of a literal family. -/
macro "np_route_lab" : tactic =>
  `(tactic| first
    | with_reducible exact resetStart_stem _ _ _
    | with_reducible exact nextLaunch_stem _ _ _
    | with_reducible exact shearSpelling_stem _ _
    | (simp only [TdmStructuralRouteFamily.tailEdge, TdmStructuralRouteFamily.tailFork,
        TdmStructuralRouteFamily.lowerStart, TdmStructuralRouteFamily.lowerEdge,
        TdmStructuralRouteFamily.westIn, TdmStructuralRouteFamily.westEdge,
        TdmStructuralRouteFamily.westArrive, TdmStructuralRouteFamily.upperStart,
        TdmStructuralRouteFamily.headEdge, TdmStructuralRouteFamily.routeLabel,
        TdmStructuralRouteFamily.keyed, String.reduceAppend]
       apply modeSpell_stem
       np_stem_tac))

theorem role_stem (j : TdmStructuralCore.Pass) (μ : Mode) (p : Parity) (r : TdmStructuralRouteFamily.Role) :
    TileStem (TdmStructuralRouteFamily.roleTile j μ p r) := by
  cases r with
  | tail i =>
      simp only [TdmStructuralRouteFamily.roleTile, TdmStructuralRouteFamily.tailTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; np_route_lab | np_route_lab
  | tailFork =>
      intro e l h
      simp only [TdmStructuralRouteFamily.roleTile,
        TdmStructuralRouteFamily.tailForkTile] at h
      split_ifs at h <;> cases h <;> np_route_lab
  | lowerFirst i =>
      simp only [TdmStructuralRouteFamily.roleTile, TdmStructuralRouteFamily.lowerTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; np_route_lab | np_route_lab
  | lowerMiddle i =>
      simp only [TdmStructuralRouteFamily.roleTile, TdmStructuralRouteFamily.lowerTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; np_route_lab | np_route_lab
  | west i =>
      intro e l h
      simp only [TdmStructuralRouteFamily.roleTile,
        TdmStructuralRouteFamily.westTile] at h
      split_ifs at h <;> cases h <;> np_route_lab
  | middleFork =>
      intro e l h
      simp only [TdmStructuralRouteFamily.roleTile,
        TdmStructuralRouteFamily.middleForkTile] at h
      split_ifs at h <;> cases h <;> np_route_lab
  | head i =>
      simp only [TdmStructuralRouteFamily.roleTile, TdmStructuralRouteFamily.headTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; np_route_lab | np_route_lab

theorem routeBase_stem (j : TdmStructuralCore.Pass) (μ : Mode) (p : Parity)
    (r : TdmStructuralRouteFamily.Role) :
    TileStem (TdmStructuralRouteShear.baseTile j μ p r) := by
  have hr := role_stem j μ p
  have hLF : ∀ i, TileStem (TdmStructuralRouteFamily.lowerTile j μ p true i) :=
    fun i => hr (.lowerFirst i)
  have hLM : ∀ i, TileStem (TdmStructuralRouteFamily.lowerTile j μ p false i) :=
    fun i => hr (.lowerMiddle i)
  have hH : ∀ i, TileStem (TdmStructuralRouteFamily.headTile j μ p i) :=
    fun i => hr (.head i)
  cases r <;> simp only [TdmStructuralRouteShear.baseTile,
    TdmStructuralRouteShear.clearAndSet, TdmStructuralRouteShear.shearLabel] <;>
    repeat (with_reducible first
      | exact hLF _
      | exact hLM _
      | exact hH _
      | exact hr _
      | exact shearSpelling_stem _ _
      | apply ite_stem
      | apply withFace_none_stem
      | apply withFace_some_stem)

theorem route_stem (t : PhysicalTile 3 String)
    (ht : t ∈ TdmStructuralRouteShear.shearedRouteFamily.stock) : TileStem t := by
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  change TileStem (TdmStructuralRouteShear.shearedRoleTile i.1.1 i.1.2.1 i.1.2.2 i.2)
  cases i.2 with
  | base r => exact routeBase_stem _ _ _ r
  | bridge c k =>
      simp only [TdmStructuralRouteShear.shearedRoleTile]
      unfold TdmStructuralRouteShear.bridgeTile
      split <;> exact ite_stem (shearBridgeTile_stem _ _ _ _) (shearBridgeTile_stem _ _ _ _)

end TdmHard

open TdmHard in
/-- **TDM component stems.** Every nonblank face label of every generator of
the TDM component family (sheared stations and their bridges, guide, fork,
sheared keyed return route) begins with a separating literal stem.  Proof:
case on the four subfamilies of `component_stock` and on each tile
constructor; every label constructor begins with a `c43-r1-north[…`,
`c43-r1-guide-…`, `c43-r1-edge[…`, `c43-r1-shear[…` or `c43-r1-reset-…`
literal. -/
theorem tdm_stem :
    Tile.Section4.U4.TdmStructuralPassFamily.componentFamily.FaceLabelsIn
      (fun _ ℓ => Stem ℓ) := by
  intro i e l h
  have hs : TdmStructuralPassFamily.componentFamily.gen i ∈
      TdmStructuralPassFamily.componentFamily.stock := Family.mem_stock.mpr ⟨i, rfl⟩
  rw [TdmStructuralPassFamily.component_stock] at hs
  simp only [Finset.mem_union] at hs
  rcases hs with ((hs | hg) | hf) | hr
  · exact station_stem _ hs e l h
  · exact guide_stem _ hg e l h
  · exact fork_stem _ hf e l h
  · exact route_stem _ hr e l h


end FLCTdm


/-! ### Component `TDN` (separating stems on every face) -/
/-! # Separating stems for the R5 F0 TDN component

Every face label of every tile of the F0 TDN component
(`FamilyF0TdnStructural.componentFamily`: the sheared copy stations, the
63-cell guide, the decision fork and the keyed return route) begins with a
separating literal stem in the sense of `Sep`.

All TDN spellings are source formulas whose head is one of the literals
`c43-r1-north[north17[base,` (the `northBase` wrapping of every station
label, including `lo` launches and the pass-12 `Q6SER` launch),
`c43-r1-north[north17[bridge,` (cut bridges), `c43-r1-shear[tdn,` (outer
shear chains), `c43-r1-guide-in[`, `c43-r1-edge[guide,`, `c43-r1-guide-fork[`,
`c43-r1-reset-start[`, and `c43-r1-<family>` for the keyed route families
`edge`, `reset-tail-fork`, `reset-lower`, `reset-west-in`, `reset-arrive`,
`reset-upper`.  In this file `Sep` is incomparability with `portLabel`: the
`lo` ports separate at the parity or at the key `kTDN.` (against `kQ6SER`), and
the one non-separated label is the pass-twelve `+z` launch (`TSz` below).

The proof is structural: a tile predicate `TS` ("every present face is
`Stem`") is closed under the tile constructors (`tile2`, `tile3`, `withFace`,
`serialTile`, `if`), and each source generator is walked by its definition.
-/

namespace FLCTdn

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Tile.Section4.U4.TdnStructuralCore

namespace TdnStem

/-! ## Tile-level closure -/

/-- Every present face of the tile carries a label with a separating stem. -/
def TS (t : PhysicalTile 3 String) : Prop := ∀ e l, t e = some l → Stem l

/-- An optional face value is absent or a stemmed label. -/
def OS (v : Option String) : Prop := ∀ l, v = some l → Stem l

theorem OS_none : OS none := fun _ h => by cases h

theorem OS_some {g : String} (h : Stem g) : OS (some g) := fun _ hl => by
  cases hl; exact h

theorem tile2_TS {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : Stem g₁) (h₂ : Stem g₂) :
    TS (TdmStructuralNorth.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [TdmStructuralNorth.tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tile3_TS {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : Stem g₁) (h₂ : Stem g₂) (h₃ : Stem g₃) :
    TS (TdmStructuralNorth.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [TdmStructuralNorth.tile3] at h
  split_ifs at h <;> cases h <;> assumption

theorem withFace_TS {t : PhysicalTile 3 String} {f : Direction 3} {v : Option String}
    (ht : TS t) (hv : OS v) : TS (FamilyF0TdmStructural.withFace t f v) := by
  intro e l h
  simp only [FamilyF0TdmStructural.withFace] at h
  split_ifs at h
  · exact hv l h
  · exact ht e l h

theorem ite_TS {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TS a) (hb : TS b) : TS (if c then a else b) := by
  split <;> assumption

/-- The generic serial route tile: faces are the incoming label, an edge label,
or the final port label. -/
theorem serialTile_TS (xs : List TdmStructuralRouteFamily.Pt) (producer : TdmStructuralRouteFamily.Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length) (hin : Stem incoming) (hedge : ∀ n, Stem (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → Stem g) :
    TS (TdmStructuralRouteFamily.serialTile xs producer incoming edge finalPort i) := by
  intro e l h
  simp only [TdmStructuralRouteFamily.serialTile] at h
  split at h
  · cases h
    split
    · exact hin
    · exact hedge _
  · split at h
    · rename_i d g hdg
      split at h
      · cases h
        split at hdg
        · cases hdg; exact hedge _
        · exact hfin d l hdg
      · cases h
    · cases h

/-! ## Label stems -/

theorem lo_stem (j : Pass) (p : Parity) (k : Nat) : Stem (lo j p k) := by
  cases p <;>
    (dsimp only [TdnStructuralCore.lo, northBase, stateName, passName]; try simp only [← String.append_assoc]) <;> np_stem_tac

theorem shear_stem (crossed : String) (k : Nat) : Stem (shearSpelling crossed k) := by
  unfold shearSpelling; np_stem_tac

theorem guideIn_stem (j : Pass) (p : Parity) : Stem (guideIn j p) := by
  unfold guideIn; np_stem_tac

theorem guideEdge_stem (j : Pass) (p : Parity) (k : Fin 62) : Stem (guideEdge j p k) := by
  unfold guideEdge; np_stem_tac

theorem guideFork_stem (j : Pass) (p : Parity) : Stem (guideFork j p) := by
  unfold guideFork; np_stem_tac

theorem resetStart_stem (j : Pass) (p : Parity) : Stem (resetStart j p) := by
  unfold resetStart; np_stem_tac

/-- A station label stems as soon as its `north17[base,<family>` head separates (every
station family other than `lo` does at the family name). -/
theorem baseLab_stem (family : String) (fields : List String)
    (h : Sep ("c43-r1-north[north17[base," ++ family)) :
    Stem (TdnStructuralStation.baseLab family fields) := by
  (dsimp only [TdnStructuralStation.baseLab, northBase, TdnStructuralStation.rawLab]; try simp only [← String.append_assoc])
  repeat (first | exact Stem.lit h | apply Stem.append)

theorem localLab_stem (j : Pass) (p : Parity) (family : String) (fields : List String)
    (h : Sep ("c43-r1-north[north17[base," ++ family)) :
    Stem (TdnStructuralStation.localLab j p family fields) := by
  unfold TdnStructuralStation.localLab; exact baseLab_stem _ _ h

theorem transitionLab_stem (j : Pass) (p : Parity) (b : Bool) (family : String)
    (fields : List String) (h : Sep ("c43-r1-north[north17[base," ++ family)) :
    Stem (TdnStructuralStation.transitionLab j p b family fields) := by
  unfold TdnStructuralStation.transitionLab; exact baseLab_stem _ _ h

theorem sa_stem (j : Pass) (p : Parity) (b : Bool) :
    Stem (TdnStructuralStation.sa j p b) := by
  unfold TdnStructuralStation.sa; exact localLab_stem _ _ _ _ (by decide)

theorem bridgeLab_stem (j : Pass) (p : Parity) (b : Bool) (n : Fin 2) (o : Bool) :
    Stem (TdnStructuralStation.bridgeLab j p b n o) := by
  unfold TdnStructuralStation.bridgeLab; np_stem_tac

/-- A keyed route label stems as soon as `c43-r1-` followed by its family
separates. -/
theorem routeLabel_stem (j : Pass) (family : String) (fields : List String)
    (h : Sep ("c43-r1-" ++ family)) :
    Stem (TdnStructuralRoute.routeLabel j family fields) := by
  unfold TdnStructuralRoute.routeLabel TdnStructuralRoute.keyed
  exact (((((Stem.lit h).append _).append _).append _).append _).append _

theorem tailEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    Stem (TdnStructuralRoute.tailEdge j p i) :=
  routeLabel_stem _ _ _ (by decide)

theorem tailFork_stem (j : Pass) (p : Parity) :
    Stem (TdnStructuralRoute.tailFork j p) :=
  routeLabel_stem _ _ _ (by decide)

theorem lowerStart_stem (j : Pass) (p : Parity) (f : Bool) :
    Stem (TdnStructuralRoute.lowerStart j p f) :=
  routeLabel_stem _ _ _ (by decide)

theorem lowerEdge_stem (j : Pass) (p : Parity) (f : Bool) (i : Nat) :
    Stem (TdnStructuralRoute.lowerEdge j p f i) :=
  routeLabel_stem _ _ _ (by decide)

theorem westIn_stem (j : Pass) (p : Parity) :
    Stem (TdnStructuralRoute.westIn j p) :=
  routeLabel_stem _ _ _ (by decide)

theorem westEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    Stem (TdnStructuralRoute.westEdge j p i) :=
  routeLabel_stem _ _ _ (by decide)

theorem westArrive_stem (j : Pass) (p : Parity) :
    Stem (TdnStructuralRoute.westArrive j p) :=
  routeLabel_stem _ _ _ (by decide)

theorem upperStart_stem (j : Pass) (p : Parity) :
    Stem (TdnStructuralRoute.upperStart j p) :=
  routeLabel_stem _ _ _ (by decide)

theorem headEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    Stem (TdnStructuralRoute.headEdge j p i) :=
  routeLabel_stem _ _ _ (by decide)

/-- Close every `Stem`/`TS`/`OS` goal built from the TDN constructors. -/
macro "np_ts_tac" : tactic =>
  `(tactic| repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact localLab_stem _ _ _ _ (by decide)
      | exact transitionLab_stem _ _ _ _ _ (by decide)
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))

/-! ## Stations -/

open TdnStructuralStation in
theorem reader_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ reader j p b, TS m.2 := by
  intro m hm
  cases b <;> simp only [reader, Bool.false_eq_true, if_true, if_false, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm <;>
    rcases hm with h | h | h | h | h | h | h | h <;> subst h <;> (try dsimp only) <;> np_ts_tac

open TdnStructuralStation in
theorem store_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ store j p b, TS m.2 := by
  intro m hm
  unfold store at hm
  dsimp only at hm
  simp only [List.mem_append] at hm
  rcases hm with ((hstart | htwo | hrun) | hfinish)
  · cases p <;> simp only [Bool.false_eq_true, if_true, if_false, List.mem_cons,
      List.not_mem_nil, or_false] at hstart <;>
      (try rcases hstart with h | h) <;> (try subst h) <;>
      (try dsimp only) <;> np_ts_tac
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at htwo
    rcases htwo with h | h <;> subst h <;> (try dsimp only) <;> np_ts_tac
  · obtain ⟨k, _, hk⟩ := List.mem_map.mp hrun
    subst hk
    (try dsimp only)
    np_ts_tac
  · cases p <;> simp only [Bool.false_eq_true, if_true, if_false, List.mem_cons,
      List.not_mem_nil, or_false] at hfinish
    · rcases hfinish with h | h | h | h | h <;> subst h <;> (try dsimp only) <;> np_ts_tac
    · rcases hfinish with h | h | h | h | h | h <;> subst h <;> (try dsimp only) <;> np_ts_tac

open TdnStructuralStation in
theorem returning_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ returning j p b, TS m.2 := by
  intro m hm
  unfold returning at hm
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
  subst hi
  dsimp only
  unfold returnTile
  dsimp only
  apply tile2_TS
  · exact transitionLab_stem _ _ _ _ _ (by decide)
  · split
    · exact transitionLab_stem _ _ _ _ _ (by decide)
    · exact lo_stem _ _ _

open TdnStructuralStation in
theorem loTail_TS (j : Pass) (p : Parity) :
    ∀ m ∈ loTail j p, TS m.2 := by
  intro m hm
  cases p <;> simp only [loTail, Bool.false_eq_true, if_true, if_false, List.mem_cons,
    List.not_mem_nil, or_false] at hm
  · rcases hm with h | h | h <;> subst h <;> (try dsimp only) <;> np_ts_tac
  · subst hm; (try dsimp only); np_ts_tac

open TdnStructuralStation in
theorem rawNative_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ rawNative j p b, TS m.2 := by
  intro m hm
  unfold rawNative at hm
  simp only [List.mem_append] at hm
  rcases hm with ((h | h) | h) | h
  · exact reader_TS j p b m h
  · exact store_TS j p b m h
  · exact returning_TS j p b m h
  · exact loTail_TS j p m h

open TdnStructuralStation in
theorem patchLo3_TS (j : Pass) (p : Parity) (q : Position 3) {t : PhysicalTile 3 String}
    (ht : TS t) : TS (patchLo3 j p q t) := by
  unfold patchLo3
  np_ts_tac

open TdnStructuralStation in
theorem bridge0_TS (j : Pass) (p : Parity) (b : Bool) : TS (bridge0 j p b).2 := by
  unfold bridge0; dsimp only; np_ts_tac

open TdnStructuralStation in
theorem bridge1_TS (j : Pass) (p : Parity) (b : Bool) : TS (bridge1 j p b).2 := by
  unfold bridge1; dsimp only; np_ts_tac

open TdnStructuralStation in
theorem nativeStation_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ nativeStation j p b, TS m.2 := by
  intro m hm
  unfold nativeStation at hm
  obtain ⟨⟨q, t⟩, ha, hm⟩ := List.mem_flatMap.mp hm
  have ht : TS t := rawNative_TS j p b (q, t) ha
  dsimp only at hm
  split_ifs at hm <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;>
    (try rcases hm with h | h) <;> (try subst h) <;>
    first
      | exact bridge0_TS j p b
      | exact bridge1_TS j p b
      | (apply patchLo3_TS; np_ts_tac)

open TdnStructuralStation in
theorem outerBaseMove_TS (j : Pass) (p : Parity) (b : Bool) (m : TdmStructuralNorth.Move)
    (h : TS m.2) : TS (outerBaseMove j p b m).2 := by
  unfold outerBaseMove
  dsimp only
  np_ts_tac

theorem stationBase_TS (i : TdnStructuralStation.stationBaseFamily.Index) :
    TS (TdnStructuralStation.stationBaseFamily.gen i) := by
  change TS ((TdnStructuralStation.outerBaseMoves
      i.1.1.1 i.1.1.2 i.1.2)[i.2.val]'i.2.isLt).2
  have hm := List.getElem_mem (l := TdnStructuralStation.outerBaseMoves
      i.1.1.1 i.1.1.2 i.1.2) i.2.isLt
  unfold TdnStructuralStation.outerBaseMoves at hm ⊢
  obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
  rw [← he]
  exact outerBaseMove_TS _ _ _ a (nativeStation_TS _ _ _ a ha)

theorem stationBridge_TS (i : TdnStructuralStation.stationBridgeFamily.Index) :
    TS (TdnStructuralStation.stationBridgeFamily.gen i) := by
  change TS (TdnStructuralStation.bridgeTile i.1.1.1 i.1.1.2 i.1.2 i.2.1 i.2.2)
  unfold TdnStructuralStation.bridgeTile
  split <;> split <;> simp only [TdnStructuralStation.shearBridgeTile] <;> np_ts_tac

/-! ## Guide and fork -/

theorem guide_TS (i : TdnStructuralGuideFork.guideFamily.Index) :
    TS (TdnStructuralGuideFork.guideFamily.gen i) := by
  rcases i with ⟨q, k⟩
  change TS (GlueLift.liftTile (TdnStructuralGuideFork.guideRelabel q)
      (TdmStructuralGuideFamily.baseTile k))
  intro e l h
  rw [GlueLift.liftTile_apply] at h
  cases hg : TdmStructuralGuideFamily.baseTile k e with
  | none => rw [hg] at h; cases h
  | some g =>
      rw [hg] at h
      cases h
      cases g <;> simp only [TdnStructuralGuideFork.guideRelabel] <;> np_ts_tac

theorem fork_TS (i : TdnStructuralGuideFork.forkFamily.Index) :
    TS (TdnStructuralGuideFork.forkFamily.gen i) := by
  change TS (TdnStructuralGuideFork.forkTile i.1 i.2)
  unfold TdnStructuralGuideFork.forkTile
  np_ts_tac

/-! ## Keyed return route -/

/-- Every present face **other than `+z`** carries a separated label: the route head's
final `+z` launch is `nextLaunch j p`, which is `q6serLaunch (!p)` on pass twelve. -/
def TSz (t : PhysicalTile 3 String) : Prop := ∀ e l, t e = some l → e ≠ zp → Stem l

theorem TS.tsz {t : PhysicalTile 3 String} (h : TS t) : TSz t := fun e l hl _ => h e l hl

theorem withFace_TSz {t : PhysicalTile 3 String} {f : Direction 3} {v : Option String}
    (ht : TSz t) (hv : OS v) : TSz (FamilyF0TdmStructural.withFace t f v) := by
  intro e l h hz
  simp only [FamilyF0TdmStructural.withFace] at h
  split_ifs at h
  · exact hv l h
  · exact ht e l h hz

theorem ite_TSz {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TSz a) (hb : TSz b) : TSz (if c then a else b) := by
  split <;> assumption

/-- The serial route tile off `+z`: the final port counts only if it is not on `+z`. -/
theorem serialTile_TSz (xs : List TdmStructuralRouteFamily.Pt)
    (producer : TdmStructuralRouteFamily.Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length) (hin : Stem incoming) (hedge : ∀ n, Stem (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → d ≠ zp → Stem g) :
    TSz (TdmStructuralRouteFamily.serialTile xs producer incoming edge finalPort i) := by
  intro e l h hz
  simp only [TdmStructuralRouteFamily.serialTile] at h
  split at h
  · cases h
    split
    · exact hin
    · exact hedge _
  · split at h
    · rename_i d g hdg
      split at h
      · rename_i hed
        cases h
        split at hdg
        · cases hdg; exact hedge _
        · exact hfin d l hdg (by rw [← hed]; exact hz)
      · cases h
    · cases h

open TdnStructuralRoute in
theorem roleTile_TSz (j : Pass) (p : Parity) (r : Role) : TSz (roleTile j p r) := by
  cases r with
  | tail i =>
      exact (serialTile_TS _ _ _ _ _ i (resetStart_stem _ _) (tailEdge_stem _ _)
        (fun d g h => by cases h; exact tailFork_stem _ _)).tsz
  | tailFork =>
      apply TS.tsz
      intro e l h
      simp only [roleTile, tailForkTile] at h
      split_ifs at h <;> cases h <;> np_ts_tac
  | lowerFirst i =>
      exact (serialTile_TS _ _ _ _ _ i (lowerStart_stem _ _ _) (lowerEdge_stem _ _ _)
        (fun d g h => by cases h; exact westIn_stem _ _)).tsz
  | lowerMiddle i =>
      exact (serialTile_TS _ _ _ _ _ i (lowerStart_stem _ _ _) (lowerEdge_stem _ _ _)
        (fun d g h => by cases h; exact westIn_stem _ _)).tsz
  | west i =>
      apply TS.tsz
      intro e l h
      simp only [roleTile, westTile] at h
      split_ifs at h <;> cases h <;> np_ts_tac
  | middleFork =>
      apply TS.tsz
      intro e l h
      simp only [roleTile, middleForkTile] at h
      split_ifs at h <;> cases h <;> np_ts_tac
  | head i =>
      exact serialTile_TSz _ _ _ _ _ i (upperStart_stem _ _) (headEdge_stem _ _)
        (fun d g h hd => by cases h; exact absurd rfl hd)

open TdnStructuralRoute in
theorem routeBase_TSz (j : Pass) (p : Parity) (r : Role) : TSz (baseTile j p r) := by
  have hl : ∀ f i, TSz (lowerTile j p f i) := fun f i => by
    cases f
    · exact roleTile_TSz j p (.lowerMiddle i)
    · exact roleTile_TSz j p (.lowerFirst i)
  have hh : ∀ i, TSz (headTile j p i) := fun i => roleTile_TSz j p (.head i)
  cases r <;> simp only [baseTile, clearAndSet, shearLabel] <;>
    first
      | exact roleTile_TSz j p _
      | (repeat (with_reducible first
          | apply ite_TSz
          | apply withFace_TSz
          | exact OS_none
          | apply OS_some
          | exact shear_stem _ _
          | exact hl _ _
          | exact hh _))

open TdnStructuralRoute in
theorem route_TSz (i : shearedRouteFamily.Index) : TSz (shearedRouteFamily.gen i) := by
  change TSz (shearedRoleTile i.1.1 i.1.2 i.2)
  cases i.2 with
  | base r => exact routeBase_TSz _ _ r
  | bridge c k =>
      apply TS.tsz
      simp only [shearedRoleTile, bridgeTile]
      cases c <;> dsimp only <;> split <;>
        simp only [TdnStructuralStation.shearBridgeTile] <;> np_ts_tac

/-! ## Assembly -/

theorem stock_TSz_of_gen {F : Family String} (h : ∀ i, TSz (F.gen i)) :
    ∀ t ∈ F.stock, TSz t := by
  intro t ht
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  exact h i

theorem component_stock_TSz :
    ∀ t ∈ FamilyF0TdnStructural.componentFamily.stock, TSz t := by
  intro t ht
  rw [FamilyF0TdnStructural.component_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hg) | hf) | hr
  · rw [TdnStructuralStation.shearedStationFamily, Family.stock_union,
      Finset.mem_union] at hs
    rcases hs with hb | hb
    · exact stock_TSz_of_gen (fun i => (stationBase_TS i).tsz) t hb
    · exact stock_TSz_of_gen (fun i => (stationBridge_TS i).tsz) t hb
  · exact stock_TSz_of_gen (fun i => (guide_TS i).tsz) t hg
  · exact stock_TSz_of_gen (fun i => (fork_TS i).tsz) t hf
  · exact stock_TSz_of_gen route_TSz t hr

end TdnStem

/-- **TDN stems off `+z`.** Every face label other than a `+z` face of every tile of the
R5 F0 TDN component (stations with their bridges and outer shear, guide, fork, keyed
return route) begins with a literal separated from `portLabel`.  The `+z` exception is
genuine: the pass-twelve route head launches `q6serLaunch (!p)` there. -/
theorem tdn_stem :
    Tile.Section4.U4.FamilyF0TdnStructural.componentFamily.FaceLabelsIn
      (fun e ℓ => e ≠ Tile.Checker.TreeStock.zp → Stem ℓ) := by
  intro i e l h
  exact TdnStem.component_stock_TSz _ (Family.gen_mem_stock _ i) e l h

end FLCTdn

end NP


namespace LftWalk

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Tile.Section4.Round3.OwnedCore
open Tile.Section4.U4.LiftLft1R5Control
open Tile.Section4.U4.LiftLft1R5Spelling
open Tile.Section4.U4.LiftLft1R5Reader
open Tile.Section4.U4.LiftLft1R5Store
open Tile.Section4.U4.LiftLft1R5Return
open Tile.Section4.U4.LiftLft1R5Guide
open Tile.Section4.U4.LiftLft1R5Station
open Tile.Section4.U4.LiftLft1R5Route
open Tile.Section4.U4.LiftLft1R5Shear

private abbrev H : List String := [launchQ]

private abbrev PStem (s : String) : Prop :=
  P5TFSourceTransport.SepStem H s

private abbrev Mixed (s : String) : Prop :=
  P5TFSourceExclusion.SourceOK H s

private theorem stem_lit {s : String}
    (h : OwnedCore.Sep s H) : PStem s :=
  ⟨s, "", h, String.append_empty.symm⟩

private theorem stem_append {s : String} (h : PStem s) (x : String) :
    PStem (s ++ x) := by
  obtain ⟨pre, rest, hp, rfl⟩ := h
  exact ⟨pre, rest ++ x, hp, String.append_assoc ..⟩

private theorem stem_mixed {s : String} (h : PStem s) : Mixed s :=
  Or.inl h

open Lean Elab Tactic in
/-- Guard literal `decide` calls: no state, route, role, or table variable may remain. -/
elab "lft_closed_goal" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  if t.hasFVar || t.hasExprMVar then
    throwError "lft_closed_goal: the goal is not closed"

/-- Peel a left-associated spelling to a closed literal prefix and compare only that prefix
with the finite list `HProbe`. -/
macro "lft_stem_tac" : tactic =>
  `(tactic| repeat (first
      | (lft_closed_goal; exact stem_lit (by decide +kernel))
      | apply stem_append))



/-- The source-name root is structural; this is not an enumeration of the 161 states. -/
theorem lft_stateName_head (s : LiftLft1R5Control.State) :
    ∃ r, LiftLft1R5Control.sourceStateName s = "LFT1." ++ r := by
  unfold LiftLft1R5Control.sourceStateName
  cases LiftLft1R5Control.stateName s with
  | q c =>
      exact ⟨"q" ++ toString c, by
        rw [← String.append_assoc]
        exact congrArg (· ++ toString c) (by decide)⟩
  | header => exact ⟨"H", by decide⟩
  | final k =>
      exact ⟨"END." ++ LiftLft1R5Control.renderFinalKey k, by
        rw [← String.append_assoc]
        exact congrArg (· ++ LiftLft1R5Control.renderFinalKey k) (by decide)⟩

/-! ## LIFT_1 source spellings -/

/-- Every north17 label separates from `HProbe`: at the shared role/parity prefix the source
state root is `LFT1.`, whereas every matching PROBE head has root `PROBE6.`. -/
private theorem northPort_stem (g : NorthPort) : PStem (northPortSpell g) := by
  cases g with
  | lo p s n | ln p s n | bi p s | cp p s | branch p s b | q p s b | d p s b | sa p s b =>
      obtain ⟨r, hr⟩ := lft_stateName_head s
      cases p <;>
        (dsimp only [northPortSpell, northBase,
          LiftLft1R5Spelling.sourceStateName, paritySpell]
         simp only [hr, ← String.append_assoc, String.reduceAppend]
         lft_stem_tac)
  | store tr e | northPath tr e | evenJog tr e | evenDrop tr e | oddRepair tr e
      | returnPath tr e | bridge tr e o =>
      obtain ⟨p, current, readBit, writtenBit, next⟩ := tr
      obtain ⟨r, hr⟩ := lft_stateName_head current
      cases p <;>
        (dsimp only [northPortSpell, northBase, transitionTuple,
          LiftLft1R5Spelling.sourceStateName, paritySpell]
         simp only [hr, ← String.append_assoc, String.reduceAppend]
         lft_stem_tac)

private theorem guidePort_stem (p : Parity) (q : State) (g : GuidePort) :
    PStem (guidePortSpell p q g) := by
  obtain ⟨r, hr⟩ := lft_stateName_head q
  cases g <;> cases p <;>
    (dsimp only [guidePortSpell, paritySpell]
     simp only [hr, ← String.append_assoc, String.reduceAppend]
     lft_stem_tac)

/-- The four reset-token forms are `LFT1D`, `LFT1T`, `dormant-bad`, or
`dormant-LFT1.…`; all separate from the corresponding PROBE reset heads. -/
private theorem resetStartSpell_stem (p : Parity) (q : State) :
    PStem (resetStartSpell p q) := by
  obtain ⟨r, hr⟩ := lft_stateName_head q
  cases p <;>
    (dsimp only [resetStartSpell, paritySpell]
     simp only [← String.append_assoc, String.reduceAppend]
     apply stem_append
     dsimp only [resetTokenSpell]
     split <;> (try rw [hr]) <;>
       simp only [← String.append_assoc, String.reduceAppend] <;>
       lft_stem_tac)

private theorem resetStart_stem (p : Parity) (k : RouteKey) :
    PStem (resetStart p k) := by
  cases p <;> cases k <;>
    (dsimp only [resetStart, routeKeyName, paritySpell]
     simp only [← String.append_assoc, String.reduceAppend]
     lft_stem_tac)

/-- The complete source key is a nonclosed, unframed suffix, regardless
    of the possibly colliding reset/edge prefix or the parameter fields. -/
private theorem keyed_source (k : RouteKey) (base : String) :
    Mixed (keyed k base) := by
  cases k with
  | D =>
      simpa only [keyed, routeKeyName, String.append_assoc,
        String.reduceAppend] using
        (P5TFSourceLeaves.suffix_sourceOK H base "#LFT1D"
          (by decide) (by decide) (by decide))
  | T =>
      simpa only [keyed, routeKeyName, String.append_assoc,
        String.reduceAppend] using
        (P5TFSourceLeaves.suffix_sourceOK H base "#LFT1T"
          (by decide) (by decide) (by decide))

/-- No unfolding of fields or intercalation is required. -/
private theorem routeLabel_source (k : RouteKey)
    (family : String) (fields : List String) :
    Mixed (routeLabel k family fields) := by
  unfold routeLabel
  exact keyed_source k _

private theorem tailEdge_source (p : Parity) (k : RouteKey) (i : Nat) :
    Mixed (tailEdge p k i) := routeLabel_source k _ _

private theorem tailFork_source (p : Parity) (k : RouteKey) :
    Mixed (tailFork p k) := routeLabel_source k _ _

private theorem lowerStart_source (p : Parity) (k : RouteKey) (first : Bool) :
    Mixed (lowerStart p k first) := routeLabel_source k _ _

private theorem lowerEdge_source (p : Parity) (k : RouteKey) (first : Bool) (i : Nat) :
    Mixed (lowerEdge p k first i) := routeLabel_source k _ _

private theorem westIn_source (p : Parity) (k : RouteKey) :
    Mixed (westIn p k) := routeLabel_source k _ _

private theorem westEdge_source (p : Parity) (k : RouteKey) (i : Nat) :
    Mixed (westEdge p k i) := routeLabel_source k _ _

private theorem westArrive_source (p : Parity) (k : RouteKey) :
    Mixed (westArrive p k) := routeLabel_source k _ _

private theorem upperStart_source (p : Parity) (k : RouteKey) :
    Mixed (upperStart p k) := routeLabel_source k _ _

private theorem headEdge_source (p : Parity) (k : RouteKey) (i : Nat) :
    Mixed (headEdge p k i) := routeLabel_source k _ _

/-- The LIFT_1 route launch is an LFT.2 native root and therefore uses the prefix branch. -/
private theorem route_nextLaunch_stem (p : Parity) (k : RouteKey) :
    PStem (LiftLft1R5Route.nextLaunch p k) := by
  dsimp only [LiftLft1R5Route.nextLaunch]
  generalize p.flip = q
  cases q <;>
    (dsimp only [paritySpell]
     simp only [← String.append_assoc, String.reduceAppend]
     lft_stem_tac)

private theorem shearLabel_stem (g : String) (k : Nat) :
    PStem (shearLabel g k) := by
  dsimp only [shearLabel]
  try simp only [← String.append_assoc, String.reduceAppend]
  lft_stem_tac

/-! ## Generic tile/list/shear traversal -/

private def TileIn (P : String → Prop) (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → P l

private def AllIn (P : String → Prop) (xs : List Move) : Prop :=
  ∀ x ∈ xs, TileIn P x.2

section Generic

variable {P : String → Prop}

private theorem allIn_nil : AllIn P [] := by simp [AllIn]

private theorem allIn_cons {x : Move} {xs : List Move} :
    AllIn P (x :: xs) ↔ TileIn P x.2 ∧ AllIn P xs := by
  simp [AllIn]

private theorem allIn_append {xs ys : List Move} :
    AllIn P (xs ++ ys) ↔ AllIn P xs ∧ AllIn P ys := by
  simp only [AllIn, List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

private theorem allIn_map {α : Type} (f : α → Move) (xs : List α) :
    AllIn P (xs.map f) ↔ ∀ a ∈ xs, TileIn P (f a).2 := by
  simp [AllIn]

private theorem allIn_flatMap {α : Type} (f : α → List Move) (xs : List α) :
    AllIn P (xs.flatMap f) ↔ ∀ a ∈ xs, AllIn P (f a) := by
  simp only [AllIn, List.mem_flatMap]
  exact ⟨fun h a ha x hx => h x ⟨a, ha, hx⟩,
    fun h x ⟨a, ha, hx⟩ => h a ha x hx⟩

private theorem tileIn_tile2 (d₁ : Direction 3) (g₁ : String)
    (d₂ : Direction 3) (g₂ : String) (h₁ : P g₁) (h₂ : P g₂) :
    TileIn P (tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [tile2] at h
  split_ifs at h <;> cases h <;> assumption

private theorem tileIn_setFace (t : PhysicalTile 3 String) (d : Direction 3)
    (g : Option String) (ht : TileIn P t)
    (hg : ∀ l, g = some l → P l) : TileIn P (setFace t d g) := by
  intro e l h
  simp only [setFace] at h
  split_ifs at h
  · exact hg l h
  · exact ht e l h

variable (hsh : ∀ g k, P (shearLabel g k))
include hsh

private theorem tileIn_bridgeTile (g : String) (up : Bool) (k : Fin 7) :
    TileIn P (bridgeTile g up k) := by
  intro e l h
  simp only [bridgeTile] at h
  split_ifs at h <;> cases h <;> exact hsh _ _

private theorem allIn_bridgeMoves (a b : Move) (g : String) (up : Bool) :
    AllIn P (bridgeMoves a b g up) := by
  simp only [bridgeMoves, allIn_map]
  intro k _
  exact tileIn_bridgeTile hsh g up k

private theorem tileIn_beforeBridge (a : Move) (g : String) (up : Bool)
    (ha : TileIn P a.2) : TileIn P (beforeBridge a g up).2 :=
  tileIn_setFace _ _ _ ha (by rintro l ⟨⟩; exact hsh _ _)

private theorem tileIn_afterBridge (b : Move) (g : String) (up : Bool)
    (hb : TileIn P b.2) : TileIn P (afterBridge b g up).2 :=
  tileIn_setFace _ _ _ (tileIn_setFace _ _ _ hb (by rintro l ⟨⟩))
    (by rintro l ⟨⟩; exact hsh _ _)

private theorem allIn_shearGo (oldPrev shiftedPrev : Move) (xs : List Move)
    (hprev : TileIn P shiftedPrev.2) (hxs : AllIn P xs) :
    AllIn P (shearGo oldPrev shiftedPrev xs) := by
  induction xs generalizing oldPrev shiftedPrev with
  | nil => simpa [shearGo, AllIn] using hprev
  | cons cur rest ih =>
      rw [allIn_cons] at hxs
      have hnext : TileIn P (shifted cur).2 := hxs.1
      simp only [shearGo]
      split
      · rw [allIn_append, allIn_cons]
        exact ⟨⟨tileIn_beforeBridge hsh _ _ _ hprev,
          allIn_bridgeMoves hsh _ _ _ _⟩,
          ih _ _ (tileIn_afterBridge hsh _ _ _ hnext) hxs.2⟩
      · split
        · rw [allIn_append, allIn_cons]
          exact ⟨⟨tileIn_beforeBridge hsh _ _ _ hprev,
            allIn_bridgeMoves hsh _ _ _ _⟩,
            ih _ _ (tileIn_afterBridge hsh _ _ _ hnext) hxs.2⟩
        · rw [allIn_cons]
          exact ⟨hprev, ih _ _ hnext hxs.2⟩

private theorem allIn_shearMoves (xs : List Move) (hxs : AllIn P xs) :
    AllIn P (shearMoves xs) := by
  cases xs with
  | nil => exact allIn_nil
  | cons first rest =>
      rw [allIn_cons] at hxs
      exact allIn_shearGo hsh _ _ _ hxs.1 hxs.2

end Generic

/-! ## LIFT_1 station traversal -/

macro "lft_north2_tac" : tactic =>
  `(tactic| exact tileIn_tile2 _ _ _ _ (northPort_stem _) (northPort_stem _))

private theorem tileIn_readerTile (p : Parity) (s : State) (b : Bool) (role : Role) :
    TileIn PStem (readerTile p s b role) := by
  intro e l h
  cases role <;> simp only [readerTile] at h <;> split_ifs at h <;> cases h <;>
    exact northPort_stem _

private theorem allIn_readerPiece (p : Parity) (s : State) (b : Bool) :
    AllIn PStem (readerPiece p s b) := by
  simp only [readerPiece, allIn_map]
  intro role _
  exact tileIn_readerTile p s b role

private theorem allIn_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    AllIn PStem (rawStorePiece p s b) := by
  cases p <;>
    simp only [rawStorePiece, oddTerminal, evenTerminal, startTile, startSecondTile,
      bridgeStartTile, northCornerTile, northRunTile, reduceCtorEq, ↓reduceIte,
      allIn_append, allIn_cons, allIn_nil, allIn_map, and_true] <;>
    and_intros <;>
    first
      | lft_north2_tac
      | (intro i _; lft_north2_tac)

private theorem tileIn_changedStoreTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : TileIn PStem t) :
    TileIn PStem (changedStoreTile p s b q t) := by
  intro e l h
  simp only [changedStoreTile] at h
  split_ifs at h
  · cases h; exact northPort_stem _
  · cases h; exact northPort_stem _
  · exact ht e l h

private theorem allIn_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    AllIn PStem (nativeStorePiece p s b) := by
  simp only [nativeStorePiece, allIn_flatMap]
  rintro ⟨q, t⟩ hmem
  have ht : TileIn PStem t := allIn_rawStorePiece p s b _ hmem
  have htr := tileIn_changedStoreTile p s b q t ht
  dsimp only
  split
  · exact allIn_cons.mpr ⟨by simp only [storeBridge]; lft_north2_tac,
      allIn_cons.mpr ⟨htr, allIn_nil⟩⟩
  · exact allIn_cons.mpr ⟨htr, allIn_nil⟩

private theorem tileIn_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileIn PStem (returnTile p s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> cases h <;> exact northPort_stem _

private theorem tileIn_changedReturnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileIn PStem (changedReturnTile p s b i) := by
  intro e l h
  simp only [changedReturnTile] at h
  split_ifs at h
  · cases h; exact northPort_stem _
  · cases h; exact northPort_stem _
  · exact tileIn_returnTile p s b i e l h

private theorem tileIn_changedLoTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : TileIn PStem t) :
    TileIn PStem (changedLoTile p s b q t) := by
  intro e l h
  simp only [changedLoTile] at h
  split_ifs at h <;>
    first | (cases h; exact guidePort_stem _ _ _) | exact ht e l h

private theorem allIn_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    AllIn PStem (nativeReturnPiece p s b) := by
  simp only [nativeReturnPiece, allIn_append]
  constructor
  · simp only [nativeReturnPath, allIn_flatMap]
    intro i _
    try dsimp only
    split
    · exact allIn_cons.mpr ⟨tileIn_changedReturnTile p s b i,
        allIn_cons.mpr ⟨by simp only [returnBridge]; lft_north2_tac, allIn_nil⟩⟩
    · exact allIn_cons.mpr ⟨tileIn_changedReturnTile p s b i, allIn_nil⟩
  · cases p <;>
      simp only [oddLoTail, evenLoTail, reduceCtorEq, ↓reduceIte, allIn_map,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] <;>
      and_intros <;>
      exact tileIn_changedLoTile _ _ _ _ _ (by lft_north2_tac)

private theorem tileIn_guideTile (p : Parity) (q : State) (i : Fin 63) :
    TileIn PStem (guideTile p q i) := by
  intro e l h
  simp only [guideTile] at h
  split_ifs at h <;> cases h <;> exact guidePort_stem _ _ _

private theorem tileIn_forkTile (p : Parity) (s : State) (b : Bool) :
    TileIn PStem (forkTile p s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h
  · cases h; exact guidePort_stem _ _ _
  · cases h; exact northPort_stem _
  · cases h; exact resetStartSpell_stem _ _

private theorem allIn_stationPiece (p : Parity) (s : State) (b : Bool) :
    AllIn PStem (stationPiece p s b) := by
  simp only [stationPiece, nativeStationPiece, allIn_append, allIn_cons, allIn_nil,
    and_true]
  refine ⟨⟨⟨⟨allIn_readerPiece p s b, allIn_nativeStorePiece p s b⟩,
    allIn_nativeReturnPiece p s b⟩, ?_⟩, tileIn_forkTile p s b⟩
  simp only [guidePiece, allIn_map]
  intro i _
  exact tileIn_guideTile p _ i

/-! ## LIFT_1 keyed-route traversal -/

private theorem tileIn_serialTile {P : String → Prop}
    (xs : List FanStructuralGuide.Pt) (producer : FanStructuralGuide.Pt)
    (incoming : String) (edge : Nat → String)
    (finalPort : Option (Direction 3 × String)) (i : Fin xs.length)
    (hin : P incoming) (hedge : ∀ n, P (edge n))
    (hfinal : ∀ d g, finalPort = some (d, g) → P g) :
    TileIn P (serialTile xs producer incoming edge finalPort i) := by
  intro e l h
  simp only [serialTile] at h
  split at h
  · cases h
    split
    · exact hin
    · exact hedge _
  · split at h
    · rename_i d g hof
      split at h
      · cases h
        split at hof
        · cases hof; exact hedge _
        · exact hfinal _ _ hof
      · cases h
    · cases h

private theorem allIn_serialPiece {P : String → Prop}
    (xs : List FanStructuralGuide.Pt) (producer : FanStructuralGuide.Pt)
    (incoming : String) (edge : Nat → String)
    (finalPort : Option (Direction 3 × String))
    (hin : P incoming) (hedge : ∀ n, P (edge n))
    (hfinal : ∀ d g, finalPort = some (d, g) → P g) :
    AllIn P (serialPiece xs producer incoming edge finalPort) := by
  simp only [serialPiece, allIn_map]
  intro i _
  exact tileIn_serialTile xs producer incoming edge finalPort i hin hedge hfinal

private theorem allIn_routePieceN (p : Parity) (k : RouteKey) (n : Nat) :
    AllIn Mixed (routePieceN p k n) := by
  simp only [routePieceN, allIn_append, allIn_cons, allIn_nil, and_true,
    allIn_flatMap]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · apply allIn_serialPiece
    · exact stem_mixed (resetStart_stem p k)
    · exact tailEdge_source p k
    · intro d g hdg; cases hdg; exact tailFork_source p k
  · intro e l h
    simp only [tailForkTile] at h
    split_ifs at h <;> cases h
    · exact tailFork_source p k
    · exact lowerStart_source p k true
    · exact upperStart_source p k
  · intro i _
    simp only [segmentPiece, allIn_append, allIn_cons, allIn_nil, and_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · apply allIn_serialPiece
      · exact lowerStart_source p k _
      · exact lowerEdge_source p k _
      · intro d g hdg; cases hdg; exact westIn_source p k
    · simp only [westPiece, allIn_map]
      intro w _ e l h
      have hin : Mixed
          (if w.val = 0 then westIn p k else westEdge p k (w.val - 1)) := by
        split
        · exact westIn_source p k
        · exact westEdge_source p k _
      have hout : Mixed
          (if _h : w.val + 1 < 30 then westEdge p k w.val else westArrive p k) := by
        split
        · exact westEdge_source p k _
        · exact westArrive_source p k
      unfold westTile at h
      dsimp only at h
      split at h
      · cases h; exact hin
      · split at h
        · cases h; exact hout
        · cases h
    · intro e l h
      simp only [middleForkTile] at h
      split_ifs at h <;> cases h
      · exact westArrive_source p k
      · exact lowerStart_source p k false
      · exact upperStart_source p k
  · apply allIn_serialPiece
    · exact upperStart_source p k
    · exact headEdge_source p k
    · intro d g hdg; cases hdg; exact stem_mixed (route_nextLaunch_stem p k)

/-! ## Copy passes: use only the whole-word mode suffix, except the restored launch -/

private theorem mode_last (x : String) (mu : LiftCopyR5Family.Mode) :
    P5TOwnStrings.lastChar (LiftCopyR5Family.modeSpell mu x) =
      some (if mu then 'T' else 'D') := by
  unfold LiftCopyR5Family.modeSpell LiftCopyR5Family.modeName
  rw [P5TOwnStrings.lastChar_append _ (by cases mu <;> decide)]
  cases mu <;> decide

private theorem mode_mixed (x : String) (mu : LiftCopyR5Family.Mode) :
    Mixed (LiftCopyR5Family.modeSpell mu x) := by
  apply P5TFSourceLeaves.mode_sourceOK H _
  cases mu with
  | false => exact Or.inl (by simpa using mode_last x false)
  | true => exact Or.inr (by simpa using mode_last x true)

private theorem copySpell_mixed (j : LiftCopyR5Family.Pass)
    (mu : LiftCopyR5Family.Mode) (l : String) :
    Mixed (LiftCopyR5Family.copySpell j mu l) := by
  unfold LiftCopyR5Family.copySpell
  exact mode_mixed _ mu

private theorem tileIn_copyTile (j : LiftCopyR5Family.Pass)
    (mu : LiftCopyR5Family.Mode) (t : PhysicalTile 3 String) :
    TileIn Mixed (LiftCopyR5Family.copyTile j mu t) := by
  intro e l h
  unfold LiftCopyR5Family.copyTile at h
  obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact copySpell_mixed j mu a

private theorem allIn_copyMap (j : LiftCopyR5Family.Pass)
    (mu : LiftCopyR5Family.Mode) (xs : List Move) :
    AllIn Mixed (xs.map fun (q, t) => (q, LiftCopyR5Family.copyTile j mu t)) := by
  rw [allIn_map]
  rintro ⟨q, t⟩ _
  exact tileIn_copyTile j mu t

private theorem allIn_setLastLaunch {P : String → Prop} (xs : List Move)
    (launch : String) (hxs : AllIn P xs) (hl : P launch) :
    AllIn P (LiftCopyR5Family.setLastLaunch xs launch) := by
  induction xs with
  | nil => exact allIn_nil
  | cons a rest ih =>
      rw [allIn_cons] at hxs
      cases rest with
      | nil =>
          simp only [LiftCopyR5Family.setLastLaunch]
          exact allIn_cons.mpr
            ⟨tileIn_setFace _ _ _ hxs.1 (by rintro l ⟨⟩; exact hl), allIn_nil⟩
      | cons b tail =>
          simp only [LiftCopyR5Family.setLastLaunch]
          exact allIn_cons.mpr ⟨hxs.1, ih hxs.2⟩

/-- The restored LFT.3 launch is a native TRV north17 label. Only this one launch uses the
prefix branch; no TRV family traversal is assumed. -/
private theorem trvLaunch_stem (p : Parity)
    (mu : TravelTrvR5Key.Mode) :
    PStem (TravelTrvR5Route.trvLaunch p mu) := by
  obtain ⟨r, hr⟩ :=
    Tile.Section4.U4.P5SeamF0GuideFree.trv_stateName_head
      (TravelTrvR5Control.initial mu)
  cases p <;>
    (dsimp only [TravelTrvR5Route.trvLaunch,
      TravelTrvR5Spelling.northPortSpell, TravelTrvR5Spelling.northBase,
      TravelTrvR5Spelling.sourceStateName, TravelTrvR5Spelling.paritySpell]
     simp only [hr, ← String.append_assoc, String.reduceAppend]
     lft_stem_tac)

private theorem copy_nextLaunch_mixed (p : Parity) (j : LiftCopyR5Family.Pass)
    (mu : LiftCopyR5Family.Mode) : Mixed (LiftCopyR5Family.nextLaunch p j mu) := by
  unfold LiftCopyR5Family.nextLaunch
  split
  · exact mode_mixed _ mu
  · exact Or.inl (trvLaunch_stem p.flip (if mu then .T else .D))

private theorem allIn_copyOrderedPass (p : Parity) (j : LiftCopyR5Family.Pass)
    (mu : LiftCopyR5Family.Mode) (bits : List Bool) :
    AllIn Mixed (LiftCopyR5Family.orderedPass p j mu bits) := by
  simp only [LiftCopyR5Family.orderedPass, allIn_append, allIn_flatMap]
  refine ⟨?_, ?_⟩
  · rintro ⟨b, i⟩ _
    have hc : AllIn Mixed (LiftCopyR5Family.copyStationPiece p j mu b) :=
      allIn_copyMap j mu _
    rw [allIn_map]
    rintro ⟨q, t⟩ hmem
    exact hc (q, t) hmem
  · exact allIn_setLastLaunch _ _ (allIn_copyMap j mu _)
      (copy_nextLaunch_mixed p j mu)

/-! ## Exact producer interface -/

/-- **LIFT source exclusion for the P5 WorldShape bridge.** Every present face of the actual
R5 LFT source family meets the exact combined PROBE/reset/CHAIN source grammar.
Native keyed route faces and copied faces use the mixed nonclosed branch; the
LFT1 station and restored TRV launch use separated literal prefixes. -/
theorem lft_source_exclusion :
    Tile.Section4.U4.LiftCopyR5Family.lftFamily.FaceLabelsIn
      (fun _ s => P5TFSourceExclusion.SourceOK
        H s) := by
  rintro ((⟨⟨p, s, b⟩, i⟩ | ⟨⟨p, k, n0⟩, i⟩) |
      ⟨⟨p, j, mu, n0, u, v⟩, i⟩) e l h
  · simp only [LiftCopyR5Family.lftFamily, lift1Family, Family.union, Sum.elim_inl,
      shearedStationFamily] at h
    exact Or.inl (allIn_shearMoves shearLabel_stem _ (allIn_stationPiece p s b) _
      (List.getElem_mem i.isLt) e l h)
  · simp only [LiftCopyR5Family.lftFamily, lift1Family, Family.union, Sum.elim_inl,
      Sum.elim_inr, shearedRouteFamily] at h
    exact allIn_shearMoves
      (fun g k => stem_mixed (shearLabel_stem g k)) _ (allIn_routePieceN p k _) _
      (List.getElem_mem i.isLt) e l h
  · simp only [LiftCopyR5Family.lftFamily, Family.union, Sum.elim_inr,
      LiftCopyR5Family.copyFamily] at h
    rw [List.getD_eq_getElem _ _ i.isLt] at h
    exact allIn_shearMoves
      (fun g k => show Mixed (shearLabel g k) from stem_mixed (shearLabel_stem g k)) _
      (allIn_copyOrderedPass p j mu _) _ (List.getElem_mem i.isLt) e l h

end LftWalk



namespace Z10BWalk

theorem prefix_append_str (p r : String) : p.toList <+: (p ++ r).toList := by
  rw [String.toList_append]
  exact List.prefix_append _ _

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.U4
open Tile.Section4.U4.R5Inventory (r5Inventory)
open Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.R5SeedRootedNative
  (seedClosure presenter seedLabel drpLabel XLabel)
open Tile.Section4.Round3.R5SeedClosureZLabels (ZLabel)

/-! ## 1. Stems separated from `tdnLaunch` -/

/-- A literal stem **separates from `tdnLaunch`**: the two are prefix-incomparable. -/
def TSep (p : String) : Prop :=
  ¬ launchQ.toList <+: p.toList ∧ ¬ p.toList <+: launchQ.toList

instance (p : String) : Decidable (TSep p) := by unfold TSep; infer_instance

/-- `ℓ` begins with a literal stem that separates from `tdnLaunch`. -/
def TStem (ℓ : String) : Prop := ∃ p rest, TSep p ∧ ℓ = p ++ rest

theorem TStem.lit {ℓ : String} (h : TSep ℓ) : TStem ℓ := ⟨ℓ, "", h, by simp⟩

theorem TStem.append {ℓ : String} (h : TStem ℓ) (x : String) : TStem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

/-- **A `TStem` label is not a framed `tdnLaunch`**: both the stem and `tdnLaunch`
would be prefixes of the same label. -/
theorem TStem.ne_tdn {ℓ : String} (h : TStem ℓ) (k : Fin 4) :
    ℓ ≠ FrozenFrames.label k launchQ := by
  obtain ⟨p, rest, ⟨h1, h2⟩, rfl⟩ := h
  intro he
  have hp : p.toList <+: (p ++ rest).toList := prefix_append_str _ _
  have ht : launchQ.toList <+: (p ++ rest).toList := by
    rw [he]; exact prefix_append_str _ _
  rcases List.prefix_or_prefix_of_prefix hp ht with h' | h'
  · exact h2 h'
  · exact h1 h'

/-- Peel a left-associated spelling down to a head literal that separates from
`tdnLaunch`. -/
macro "tstem_tac" : tactic =>
  `(tactic| repeat (first | exact TStem.lit (by decide) | apply TStem.append))

/-- `ℓ` literally begins with `P` (local copy of the census `Pre`). -/
def Pre (P ℓ : String) : Prop := ∃ rest, ℓ = P ++ rest

theorem Pre.lit {P ℓ : String} (h : P.toList <+: ℓ.toList) : Pre P ℓ := by
  obtain ⟨t, ht⟩ := h
  refine ⟨String.ofList t, ?_⟩
  apply String.toList_injective
  simpa only [String.toList_append, String.toList_ofList] using ht.symm

theorem Pre.append {P ℓ : String} (h : Pre P ℓ) (x : String) : Pre P (ℓ ++ x) := by
  obtain ⟨rest, rfl⟩ := h
  exact ⟨rest ++ x, String.append_assoc ..⟩

macro "pre_tac'" : tactic =>
  `(tactic| repeat (first | apply Pre.append | exact Pre.lit (by decide)))

/-- Face labels of a family all separate from `tdnLaunch`. -/
abbrev FaceT (F : Family String) : Prop := F.FaceLabelsIn (fun _ ℓ => TStem ℓ)

theorem faceT_union {F G : Family String} (hF : FaceT F) (hG : FaceT G) :
    FaceT (F.union G) := by
  intro i e l h
  cases i with
  | inl i => exact hF i e l h
  | inr i => exact hG i e l h

theorem faceT_of_stock {F : Family String}
    (h : ∀ t ∈ F.stock, ∀ (e : Direction 3) (l : String), t e = some l → TStem l) :
    FaceT F := by
  intro i e l hl
  exact h _ (Family.gen_mem_stock F i) e l hl

/-! ## 2. `.z10b`: every source-base face separates from `tdnLaunch` -/

namespace Z10BT

open Tile.Checker.TreeStock (xm xp ym yp zm zp)
open Tile.Section4.Round3

/-! ### Seed block -/

theorem leg_t (l : LegStructuralSource.Label) : TStem (LegStructuralSource.spell l) := by
  cases l <;> (try (rename_i b; cases b)) <;> simp only [LegStructuralSource.spell] <;>
    tstem_tac

theorem root_t : TStem Z10BStructuralSeed.privateRootGlue := by
  (dsimp only [Z10BStructuralSeed.privateRootGlue]; try simp only [])
  tstem_tac

theorem seed_t : FaceT Z10BStructuralSeed.family := by
  apply faceT_of_stock
  intro τ ht e l hl
  have hleg (r : LegStructuralSource.Role) (h : LegStructuralSource.tile r e = some l) :
      TStem l := by
    obtain ⟨m, rfl⟩ := LegStructuralSource.tile_face r e _ h
    exact leg_t m
  rw [Z10BStructuralSeed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r, _, _, rfl⟩ := (Z10BStructuralSeed.mem_support_stock τ).mp hs
    exact hleg r hl
  · rw [Z10BStructuralSeed.controllerFamily, Family.stock_ofList] at hc
    simp only [List.mem_toFinset, List.mem_map] at hc
    obtain ⟨r, _, rfl⟩ := hc
    exact hleg r hl
  · rw [Z10BStructuralSeed.mem_predecessor_stock] at hp
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Z10BStructuralSeed.predecessorTile, FamiliesSmall.mk, xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact leg_t .predecessor)
  · rw [Z10BStructuralSeed.mem_root_stock] at hr
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Z10BStructuralSeed.rootTile, FamiliesSmall.mk, xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact root_t)

/-! ### DROP block -/

section Drop

open Q6StructuralDropSource

theorem prefix_t (g : String) : TStem (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs
  · tstem_tac
  · tstem_tac

theorem bridge_t (g : String) (k : Nat) : TStem (bridgeLabel g k) := by
  simp only [bridgeLabel]
  tstem_tac

theorem oldLaunch_t : TStem (DRPString.oldLaunch false) := by
  simp only [DRPString.oldLaunch, Bool.false_eq_true, ↓reduceIte]
  exact TStem.lit (by decide)

/-- `portLabel` itself separates from `tdnLaunch` (parity `o` against `e`). -/
theorem portLabel_t : TStem DRPString.portLabel := by
  simp only [DRPString.portLabel]
  exact TStem.lit (by decide)

theorem private_prefix_t (g : String) : TStem ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  tstem_tac

theorem old_t : FaceT Z10BStructuralDrop.oldFamily := by
  apply faceT_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Z10BStructuralDrop.oldFamily.fibre e (some l) :=
    Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Z10BStructuralReaderDrop.old_fibre_empty_of_disjoint l e
    (fun g hg => hn (hg ▸ prefix_t g))
    (fun g k hg => hn (hg ▸ bridge_t g k))
    (fun hg => hn (hg ▸ oldLaunch_t))] at hm
  exact Finset.notMem_empty _ hm

theorem private_t : FaceT Z10BStructuralDrop.privateFamily := by
  apply faceT_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Z10BStructuralDrop.privateFamily.fibre e (some l) :=
    Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Z10BStructuralReaderDrop.private_fibre_empty_of_disjoint l e
    (fun hg => hn (hg ▸ portLabel_t))
    (fun g hg => hn (hg ▸ private_prefix_t g))] at hm
  exact Finset.notMem_empty _ hm

theorem drop_t : FaceT Z10BStructuralDrop.family :=
  faceT_union old_t private_t

end Drop

/-! ### Core -/

theorem probe_sourceName_pre (s : Q6StructuralProbeState.State) :
    Pre "PROBE6." (Q6StructuralProbeState.sourceName s) := by
  cases s <;> (dsimp only [Q6StructuralProbeState.sourceName]; try simp only []) <;> pre_tac'

/-- Q6 north ports: separated at the port tag, the parity, or the `kQ6SER.` key. -/
theorem probe_north_t (g : Q6StructuralProbeReader.NorthPort) :
    TStem (Q6StructuralProbeReader.northPortSpell g) := by
  cases g with
  | lo p s n =>
    obtain ⟨r, hr⟩ := probe_sourceName_pre s
    cases p <;>
      (dsimp only [Q6StructuralProbeReader.northPortSpell, Q6StructuralProbeReader.northBase, Q6StructuralProbeReader.stateSpell, Q6StructuralProbeReader.paritySpell]; try simp only [hr, Bool.false_eq_true, ↓reduceIte, ← String.append_assoc]) <;>
      tstem_tac
  | _ =>
    (dsimp only [Q6StructuralProbeReader.northPortSpell, Q6StructuralProbeReader.northBase]; try simp only [← String.append_assoc])
    tstem_tac

theorem probe_label_t (l : Q6StructuralProbeReader.Label) :
    TStem (Q6StructuralProbeReader.labelSpell l) := by
  cases l with
  | north port => exact probe_north_t port
  | guide a b port =>
    cases port <;> (dsimp only [Q6StructuralProbeReader.labelSpell, Q6StructuralProbeReader.guidePortSpell]; try simp only []) <;> tstem_tac
  | _ =>
    (dsimp only [Q6StructuralProbeReader.labelSpell]; try simp only [])
    tstem_tac

theorem reset_namespace_t (l : String) :
    TStem (Q6StructuralWorkingReset.namespaceReset l) := by
  (dsimp only [Q6StructuralWorkingReset.namespaceReset]; try simp only [])
  tstem_tac

theorem reset_first_t (a : Q6StructuralStitch.ResetPhase) :
    TStem (Q6StructuralWorkingReset.firstLabel a) := by
  cases a <;> (dsimp only [Q6StructuralWorkingReset.firstLabel, Q6StructuralWorkingReset.resetEntry, Q6StructuralWorkingReset.namespaceReset]; try simp only []) <;> tstem_tac

theorem reset_final_t (a : Q6StructuralStitch.ResetPhase) :
    TStem (Q6StructuralWorkingReset.finalLabel a) := by
  cases a <;> (dsimp only [Q6StructuralWorkingReset.finalLabel, Q6StructuralWorkingReset.returnEntry, Q6StructuralWorkingReset.namespaceReset]; try simp only []) <;> tstem_tac

theorem reset_edge_t (a : Q6StructuralStitch.ResetPhase) (k : Nat) :
    TStem (Q6StructuralWorkingReset.edge a k) := by
  (dsimp only [Q6StructuralWorkingReset.edge, Q6StructuralWorkingReset.namespaceReset]; try simp only [])
  tstem_tac

theorem reset_role_t (r : Q6StructuralWorkingReset.ResetRole) (e : Direction 3)
    (l : String) (h : Q6StructuralWorkingReset.faces r e = some l) : TStem l := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    simp only [Q6StructuralWorkingReset.faces, Q6StructuralWorkingReset.resetTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_t _
      | with_reducible exact reset_final_t _
      | with_reducible exact reset_edge_t _ _
  | inr b =>
    cases b <;>
      simp only [Q6StructuralWorkingReset.faces, Q6StructuralWorkingReset.resetFork,
        Bool.false_eq_true, ↓reduceIte] at h <;>
      split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_t _
      | with_reducible exact reset_namespace_t _

theorem return_port_t (a : Q6StructuralReturn.Port) :
    TStem (Q6StructuralReturn.spell a) := by
  cases a <;> (dsimp only [Q6StructuralReturn.spell, Q6StructuralReturn.lab]; try simp only []) <;> tstem_tac

theorem probe_reset_port_t (a : Q6StructuralProbeResetLN.Port) :
    TStem (Q6StructuralProbeResetLN.spell a) := by
  cases a with
  | launch b => exact probe_label_t (.north (.lo (!b) .head 3))
  | _ => (dsimp only [Q6StructuralProbeResetLN.spell]; try simp only []); tstem_tac

theorem seal_port_t (a : Q6StructuralSealLN.Port) :
    TStem (Q6StructuralSealLN.spell a) := by
  cases a with
  | launch => exact probe_label_t (.north (.lo false .head 3))
  | _ => (dsimp only [Q6StructuralSealLN.spell, Q6StructuralSealLN.oddNamespace, Q6StructuralWorkingReset.resetEntry, Q6StructuralWorkingReset.returnExit]; try simp only []); tstem_tac

theorem oddHeads_tsep : ∀ h ∈ OwnedZ10B.oddHeads, TSep h := by decide

theorem tstem_of_headIn {ℓ : String}
    (h : OwnedCore.HeadIn OwnedZ10B.oddHeads ℓ) : TStem ℓ := by
  obtain ⟨h0, hmem, hpre⟩ := h
  obtain ⟨rest, hrest⟩ := hpre
  refine ⟨h0, String.ofList rest, oddHeads_tsep h0 hmem, ?_⟩
  apply String.toList_injective
  simpa only [String.toList_append, String.toList_ofList] using hrest.symm

theorem core_t : FaceT Z10BStructuralCore.coreFamily := by
  intro i e l h
  rcases i with i | i | i | i | i | i
  · obtain ⟨s, b, q, a, ha, he⟩ :=
      (Q6StructuralOddFamily.mem_stringFamily_stock_iff
        (Q6StructuralOddFamily.stringFamily.gen i)).mp
        (Family.gen_mem_stock _ i)
    change (Q6StructuralOddFamily.stringFamily.gen i e) = some l at h
    rw [← he] at h
    obtain ⟨m, hm, hml⟩ := Option.map_eq_some_iff.mp h
    rw [← hml]
    exact tstem_of_headIn (OwnedG2Present.oddPresents s b q a ha e m hm)
  · obtain ⟨r, hr⟩ := Q6StructuralWorkingReset.recipe.gen_surjective i
    change Q6StructuralWorkingReset.recipe.gen i e = some l at h
    rw [← hr] at h
    exact reset_role_t r e l h
  · obtain ⟨r, hr⟩ := Q6StructuralReturn.recipe.gen_surjective i
    change Q6StructuralReturn.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Q6StructuralReturn.typedFaces r e).map Q6StructuralReturn.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact return_port_t m
  · obtain ⟨r, hr⟩ := Q6StructuralSealLN.recipe.gen_surjective i
    change Q6StructuralSealLN.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Q6StructuralSealLN.typedFaces r e).map Q6StructuralSealLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact seal_port_t m
  · change Z10BStructuralProbe.repair (Q6StructuralProbeFamily.stringFamily.gen i) e = some l at h
    have hbase : ∀ f m, (Q6StructuralProbeFamily.stringFamily.gen i) f = some m → TStem m := by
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

/-- **Every face of the Z10B source base separates from `tdnLaunch`.** -/
theorem base_t : FaceT Z10BStructural.base :=
  faceT_union seed_t (faceT_union drop_t core_t)

end Z10BT

end Z10BWalk


/-! ## 6f. The launch head, the `.f` and `.z10b` downward faces, and the foreign grammars -/

section LaunchAway

open Tile.Section4.Round3.OwnedCore
open Tile.Section4.Round3.P5TFSourceExclusion
open Tile.Section4.Round3.P5TFSourceTransport
open Tile.Section4.U4.FamilyF0TaggedCore

/-- The F alphabet is checked against the singleton launch head. -/
abbrev launchH : List String := [launchQ]

/-- The `SourceOK` class of the launch head. -/
abbrev LaunchOK (l : String) : Prop := SourceOK launchH l

theorem sep_launchH_iff (p : String) : OwnedCore.Sep p launchH ↔ NP.Sep p := by
  constructor
  · intro h
    exact ⟨(h launchQ (by simp [launchH])).1, (h launchQ (by simp [launchH])).2⟩
  · intro h h' hh
    rcases List.mem_singleton.mp hh with rfl
    exact h

theorem NP.stem_launchOK {l : String} (h : NP.Stem l) : LaunchOK l := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact Or.inl ⟨p, rest, (sep_launchH_iff p).mpr hp, rfl⟩

theorem rotDir_zm (j : Fin 4) :
    ((FrameAction.standard String).rotDir j).symm zm = zm := by
  fin_cases j <;> rfl

/-- The odd-frame runtime image reads the source `−z` face on its `−z` face. -/
theorem runtime_zm (j : Fin 4) :
    (Tile.Section4.Round3.QT.rhoPow j.val).inverse.rotateDirection zm = zm := by
  fin_cases j <;> rfl

theorem launchH_headIn : OwnedCore.HeadIn launchH launchQ :=
  ⟨launchQ, by simp [launchH], List.prefix_refl _⟩

/-- Rendering a stemmed tagged label only appends a suffix. -/
theorem NP.stem_render {g : FGlue} (h : NP.Stem g.1) :
    NP.Stem (FamilyF0TaggedCore.render g) := by
  unfold FamilyF0TaggedCore.render
  split_ifs
  · exact h
  · exact (h.append "@F").append (toString g.2.val)

/-- Every source label of the `.f` family at the downward face is launch-OK. -/
theorem f_source_ok {g : FGlue} (h : R5LabelOwnershipR1F.sourceAllows zm g) :
    LaunchOK g.1 := by
  rcases h with ((((⟨k, s, hs, rfl⟩ | ⟨k, a, ha, rfl⟩) | ⟨k, s, hs, rfl⟩) |
    ⟨k, s, hs, rfl⟩) | ⟨k, s, hs, rfl⟩)
  · exact NP.stem_launchOK (NP.FLCTrv.trv_stem k zm s hs)
  · exact NP.stem_launchOK (NP.FLCTrv.delay_stem k zm a ha)
  · exact LftWalk.lft_source_exclusion k zm s hs
  · exact NP.stem_launchOK (NP.FLCTdm.tdm_stem k zm s hs)
  · exact NP.stem_launchOK (NP.FLCTdn.tdn_stem k zm s hs (by decide))

/-- **No `.f j` tile carries the framed even launch on its downward face.** -/
theorem f_zm_no_launch (j : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ (R5Inventory.r5Inventory.family (Tile.Section4.U4.R5Inventory.Fam.f j)).stock)
    (turn : Fin 4) :
    u zm ≠ some (FrozenFrames.label turn launchQ) := by
  intro face
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp hu
  rcases R5LabelOwnershipR1F.installed_sound j i zm _ face with
    ⟨g, hsrc, hl⟩ | ⟨hj, r, hr⟩
  · have hsrc' : R5LabelOwnershipR1F.sourceAllows zm g := by
      rwa [rotDir_zm] at hsrc
    exact (render_ne g (f_source_ok hsrc') j turn launchQ launchQ_closed launchH_headIn) hl
  · simp only [FamilyF0Structural.seedRuntimeImage, Tile.ATAM.GlueLift.liftTile_apply,
      Tile.ATAM.rotateTile] at hr
    rw [runtime_zm] at hr
    obtain ⟨a, ha, hla⟩ := Option.map_eq_some_iff.mp hr
    obtain ⟨i', hi'⟩ := Family.mem_stock.mp
      (FamilySeedTdn12Runtime.sourceTile_mem_component r)
    have hstem : NP.Stem a :=
      NP.FLCTdn.tdn_stem i' _ a (by rw [hi']; exact ha) (by decide)
    exact (NP.stem_render hstem).not_port turn hla

/-- **No `.z10b j` tile carries the framed even launch on its downward face.** -/
theorem z10b_zm_no_launch (j : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ (R5Inventory.r5Inventory.family (Tile.Section4.U4.R5Inventory.Fam.z10b j)).stock)
    (turn : Fin 4) :
    u zm ≠ some (FrozenFrames.label turn launchQ) := by
  intro face
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp hu
  obtain ⟨a, ha, hl⟩ := R5LabelOwnershipR1Z10B.installed_sound j i zm _ face
  have hT : Z10BWalk.TStem a := by
    rcases ha with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Z10BWalk.Z10BT.seed_t k _ a hk
    · exact Z10BWalk.Z10BT.drop_t k _ a hk
    · exact Z10BWalk.Z10BT.core_t k _ a hk
  exact (Z10BWalk.TStem.append hT (FrozenFrames.suffix j)).ne_tdn turn hl

/-- The seam forks never carry the launch label. -/
theorem seamFork_ne_label_launch (j : Fin 4) (p : Bool) (turn : Fin 4) :
    P5SeamRepair.seamFork j p zm ≠ some (FrozenFrames.label turn launchQ) := by
  fin_cases j <;> cases p <;> fin_cases turn <;> decide +kernel

theorem seamStems_sep_launch :
    ∀ p ∈ OwnedFamHeads.seamStems, OwnedCore.Sep p launchH := by decide

/-- **Source freeness** of any catalogue family with a stem grammar separating from the
launch head.  The seam repair is handled separately by `mem_installed_cases` and
`seamFork_ne_label_launch`. -/
theorem free_source {P : List String} {k : R5Inventory.Fam}
    (hG : StemGrammar P (R5Inventory.r5Inventory.family k))
    (hsep : ∀ p ∈ P, OwnedCore.Sep p launchH) :
    Free (OwnedCore.HeadIn launchH) (R5Inventory.r5Inventory.family k) :=
  OwnedCore.free_of_stemGrammar hG hsep

end LaunchAway


/-! ## 6g. The whole-star even HEAD launch receiver -/

section LaunchReceiverFinal

open Tile.Section4.Round3.OwnedCore
open Tile.Section4.Round3.OwnedFamGroupA
open Tile.Section4.Round3.OwnedFamGroupB
open Tile.Section4.Round3.OwnedFamRet
open Tile.Section4.Round3.OwnedFamCbp

/-- A family with a launch-separating stem grammar excludes the installed launch label; the
seam forks are excluded by the finite face check. -/
theorem installed_launch_excluded {P : List String} {k : R5Inventory.Fam}
    (hG : StemGrammar P (R5Inventory.r5Inventory.family k))
    (hsep : ∀ p ∈ P, OwnedCore.Sep p launchH)
    (u : PhysicalTile 3 String)
    (hu : u ∈ (P5TOwnFibre.installed (R5Inventory.r5Inventory.family k)).stock)
    (turn : Fin 4) :
    u zm ≠ some (FrozenFrames.label turn launchQ) := by
  intro face
  rcases P5TOwnFibre.mem_installed_cases hu with ⟨hold, -⟩ | ⟨j, p, -, rfl, hold⟩
  · exact (free_source hG hsep) u hold zm (FrozenFrames.label turn launchQ) face
      (launchH_headIn.append (FrozenFrames.suffix turn))
  · exact seamFork_ne_label_launch j p turn face

/-- **The whole-star even HEAD launch receiver**: every U* tile with the framed launch label on
its downward face is the ordinary even HEAD of that frame. -/
theorem even_head_launch_receiver (turn : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ DelayDepositRepairStock.starInventory.stock)
    (face : u zm = some (FrozenFrames.label turn launchQ)) :
    u = R5StarOutgoingSource.PaperStatic.ordinaryHead false turn := by
  rcases (DelayDepositRepairStock.mem_star_iff u).mp hu with ⟨h5, -⟩ | hN
  · rcases (P5SeamRepair.mem_r5InventorySeam_stock_iff u).mp h5 with
      ⟨hraw, hnd⟩ | ⟨j, p, -, rfl⟩
    · obtain ⟨fam, hfam⟩ := Inventory.mem_stock.mp hraw
      have huinst : u ∈ (P5TOwnFibre.installed
          (R5Inventory.r5Inventory.family fam)).stock :=
        (P5TOwnFibre.mem_installed_iff _ _).mpr
          ⟨u, hfam, P5SeamRepair.seamRepairAll_of_not_delete6 u hnd⟩
      cases fam with
      | q6e frame => exact q6e_receiver_unique turn frame u huinst face
      | q6d frame => exact q6d_receiver_unique turn frame u huinst face
      | f frame => exact absurd face (f_zm_no_launch frame u hfam turn)
      | z10b frame => exact absurd face (z10b_zm_no_launch frame u hfam turn)
      | bgate frame =>
          exact absurd face (installed_launch_excluded (bgate_grammar frame) (by decide)
            u huinst turn)
      | bgateSide s frame =>
          exact absurd face (installed_launch_excluded (bgateSide_grammar s frame) (by decide)
            u huinst turn)
      | cbp s =>
          exact absurd face (installed_launch_excluded (cbp_grammar s) (by decide)
            u huinst turn)
      | cdprime frame =>
          exact absurd face (installed_launch_excluded (cdprime_grammar frame) (by decide)
            u huinst turn)
      | drp frame =>
          exact absurd face (installed_launch_excluded
            (P5TOwnForeign.drp_grammar frame) (by decide) u huinst turn)
      | fan s =>
          exact absurd face (installed_launch_excluded (fan_grammar s) (by decide)
            u huinst turn)
      | fup s =>
          exact absurd face (installed_launch_excluded (fup_grammar s) (by decide)
            u huinst turn)
      | leg frame =>
          exact absurd face (installed_launch_excluded (leg_grammar frame) (by decide)
            u huinst turn)
      | originGate frame =>
          exact absurd face (installed_launch_excluded (originGate_grammar frame) (by decide)
            u huinst turn)
      | originProbeRace frame =>
          exact absurd face (installed_launch_excluded
            (originProbeRace_grammar frame) (by decide) u huinst turn)
      | originRetCd frame =>
          exact absurd face (installed_launch_excluded
            (originRetCd_grammar frame) (by decide) u huinst turn)
      | originSeal frame =>
          exact absurd face (installed_launch_excluded
            (originSeal_grammar frame) (by decide) u huinst turn)
      | q6eStitch frame =>
          exact absurd face (installed_launch_excluded
            (q6eStitch_grammar frame) (by decide) u huinst turn)
      | race55 frame =>
          exact absurd face (installed_launch_excluded (race55_grammar frame) (by decide)
            u huinst turn)
      | ret frame =>
          exact absurd face (installed_launch_excluded (ret_grammar frame) (by decide)
            u huinst turn)
      | retSide s frame =>
          exact absurd face (installed_launch_excluded (retSide_grammar s frame) (by decide)
            u huinst turn)
      | seed =>
          exact absurd face (installed_launch_excluded seed_grammar (by decide)
            u huinst turn)
    · exact absurd face (seamFork_ne_label_launch j p turn)
  · have hface : R5StarOutgoingSource.PaperStatic.ordinaryHead false turn zm =
        some (FrozenFrames.label turn (Q6StructuralSpelling.labelSpell launchLabel)) := by
      rw [R5StarOrientationHeads.input_face]
      rfl
    exact absurd (by rw [← launchQ_eq_spell]; exact face)
      (R5StarQ6StationContact.N_no_label launchLabel turn
        (R5StarOutgoingSource.PaperStatic.ordinaryHead false turn)
        (R5StarOrientationHeads.member_U5 false turn) zm hface u hN zm)

end LaunchReceiverFinal

/-! ## 6. The route case -/


/-- **The `ConeLaw` clause of every route source**: either a route successor on its input,
or the next pass's first station (`lo … 3`), or the ordinary odd HEAD of the final hand-off.

The child is read off the checked block face grammar `R5TdnRouteJ.FaceR`; the identifying
theorem is the whole-star receiver `star_route`, with `star_lo3` / `head_star_no_extra` at the
launch stand-in.  The last pass at odd parity launches the even `Q6SER` head reader; its
whole-star receiver `even_head_launch_receiver` fixes the receiving face to `zm` and returns the
ordinary even HEAD. -/
theorem route_case (f : Fin 4) (j : Pass) (p : Bool) (en : R5TdnRouteJ.EntR)
    (hen : en ∈ R5StarTdnRouteReceiving.actualE)
    (hmem : FrozenFrames.tile f (R5StarTdnRouteOrient.rTile j p en) ∈ starInventory.stock) :
    Case (.route f j p en hen hmem) := by
  intro u e hu hpos
  obtain ⟨d, rfl⟩ : ∃ d, e = R5StarTrvStationOrient.rot f d :=
    ⟨(FrameAction.dirPerm (QT.rhoPow f.val)).symm e, by
      change e = FrameAction.dirPerm (QT.rhoPow f.val)
        ((Equiv.symm (FrameAction.dirPerm (QT.rhoPow f.val))) e)
      exact (Equiv.apply_symm_apply _ e).symm⟩
  by_cases hdi : d = en.ind
  · exact Or.inl (by rw [hdi]; rfl)
  obtain ⟨L, hX, hY⟩ :=
    positive_faces (FrozenFrames.tile f (R5StarTdnRouteOrient.rTile j p en)) u
      (R5StarTrvStationOrient.rot f d) hpos
  rw [frozen_face] at hX
  obtain ⟨a, ha, hLa⟩ := Option.map_eq_some_iff.mp hX
  rw [rot_opp, ← hLa] at hY
  have ha' : (en.t d).map (R5TdnRouteJ.spellT j p) = some a := ha
  rcases (R5TdnRouteJ.faces_all en (R5StarTdnRouteReceiving.actual_all en hen)).2 d with
    hnone | hdind | ⟨n, hn, hdir, hlab⟩
  · rw [hnone] at ha'
    cases ha'
  · exact absurd hdind hdi
  · have han : a = R5TdnRouteJ.spellT j p (R5TdnRouteJ.inLabR n) := by
      rw [hlab] at ha'
      exact (Option.some.inj ha').symm
    rw [hdir, Direction.opposite_opposite, han] at hY
    rcases (mem_allE_iff n).mp hn with hnA | hnL
    · -- an actual route successor on its input
      have htile := R5StarTdnRouteReceiving.star_route j p n hnA f u hu hY
      have hmemA : FrozenFrames.tile f (R5StarTdnRouteOrient.rTile j p n) ∈ starInventory.stock := by
        rw [← htile]
        exact hu
      refine Or.inr (Or.inl ⟨.route f j p n hnA hmemA, ?_, ?_⟩)
      · show FrozenFrames.tile f (R5StarTdnRouteOrient.rTile j p n) = u
        exact htile.symm
      · show (R5StarTrvStationOrient.rot f d).opposite =
          R5StarTrvStationOrient.rot f n.ind
        rw [rot_opp, hdir, Direction.opposite_opposite]
    · -- the launch stand-in: the pass hand-off or the final HEAD hand-off
      have hind : n.ind = zm := by rw [hnL]; rfl
      have hinl : R5TdnRouteJ.inLabR n = R5Lift1RouteJ.LR.launch := by rw [hnL]; rfl
      rw [hind, rot_zm, hinl, launch_label] at hY
      by_cases hj : j.val < 11
      · -- passes 1-11: the next pass's first station receives `lo … 3` on `zm`
        rw [TdnStructuralCore.nextLaunch, dif_pos hj] at hY
        obtain ⟨enLU, hheadLU, -, htileLU⟩ := (R5TdnStructJ.allShapesN (!p) false).head
        have henLU : enLU ∈ R5TdnStructJ.entsN (!p) false := List.mem_of_mem_head? hheadLU
        obtain ⟨hindLU, hinLabLU⟩ := lu_entry j (!p) false enLU henLU htileLU
        have hstr : R5StarTdnStationOrient.strTile (⟨j.val + 1, by omega⟩) (!p) false enLU =
            R5StarTdnRouteReceiving.firstLO3 (⟨j.val + 1, by omega⟩) (!p) := by
          refine R5StarTdnStationRegistration.NativeReceiver.station_of_incoming_lo3
            (⟨j.val + 1, by omega⟩) (!p) false enLU henLU ?_
          rw [hinLabLU]
          rfl
        have hu' : u = FrozenFrames.tile f
            (R5StarTdnRouteReceiving.firstLO3 (⟨j.val + 1, by omega⟩) (!p)) :=
          R5StarTdnRouteReceiving.star_lo3 (⟨j.val + 1, by omega⟩) (!p) f u hu hY
        have hmemLU : FrozenFrames.tile f
            (R5StarTdnStationOrient.strTile (⟨j.val + 1, by omega⟩) (!p) false enLU) ∈
              starInventory.stock := by
          rw [hstr, ← hu']
          exact hu
        refine Or.inr (Or.inl ⟨.station f (⟨j.val + 1, by omega⟩) (!p) false enLU henLU hmemLU,
          ?_, ?_⟩)
        · show FrozenFrames.tile f
            (R5StarTdnStationOrient.strTile (⟨j.val + 1, by omega⟩) (!p) false enLU) = u
          rw [hstr]
          exact hu'.symm
        · show (R5StarTrvStationOrient.rot f d).opposite =
            R5StarTrvStationOrient.rot f enLU.ind
          rw [rot_opp, hdir, Direction.opposite_opposite, hind, hindLU]
      · -- the final pass: parity `e` hands off to the ordinary odd HEAD, parity `o` to the
        -- ordinary even HEAD (row-25 receiver `even_head_launch_receiver`)
        rw [TdnStructuralCore.nextLaunch, dif_neg hj] at hY
        by_cases hp : p = false
        · rw [show (!p) = true by rw [hp]; rfl] at hY
          have hlabel : FrozenFrames.label f (TdnStructuralCore.q6serLaunch true) =
              FamilyF0TaggedCore.render (R5Q6NativeSpell.loHead, f) := by
            rw [q6serLaunch_label true]
            exact R5StarSeedHeadTransfer.head_label_eq f
          have hu' : u = R5Q6NativeSpell.readerTile f := by
            refine R5StarSeedHeadTransfer.head_star_no_extra f u hu ?_
            rw [← hlabel]
            exact hY
          refine Or.inr (Or.inr ⟨(true, f), ?_, ?_⟩)
          · rw [hu', R5StarOrientationResidueGate.readerTile_eq f]
            rfl
          · show (R5StarTrvStationOrient.rot f d).opposite = R5StarOrientationHead.input (true, f)
            rw [R5StarOrientationHead.input, rot_opp, hdir, Direction.opposite_opposite, hind, rot_zm]
        · -- the final odd pass hands off to the ordinary even HEAD
          have hpt : p = true := by cases p <;> simp_all
          rw [show (!p) = false by rw [hpt]; rfl] at hY
          have hface : u zm = some (FrozenFrames.label f launchQ) := hY
          have hu' : u = R5StarOutgoingSource.PaperStatic.ordinaryHead false f :=
            even_head_launch_receiver f u hu hface
          refine Or.inr (Or.inr ⟨(false, f), ?_, ?_⟩)
          · show R5StarOrientationHead.tileRaw (false, f) = u
            rw [hu']
            rfl
          · show (R5StarTrvStationOrient.rot f d).opposite =
              R5StarOrientationHead.input (false, f)
            rw [R5StarOrientationHead.input, rot_opp, hdir,
              Direction.opposite_opposite, hind, rot_zm]

/-- The even `Q6SER` head launch is not the PROBE launch label: the even-side whole-star
receiver `R5StarChainProbeRegistration.star_launch_receiver` does not apply to it. -/
theorem q6serLaunch_ne_probe_launch :
    TdnStructuralCore.q6serLaunch false ≠ P5TRouteChainWire.launchS := by decide


/-! ## 7. The station: the private half and the formula-entry reduction -/

/-- The formula-entry lookup for one shape: every non-private label carried on a non-input face
of an entry has a receiving entry (possibly in the other bit-shape) whose input spells it. -/
def FormulaEntry (j : Pass) (p b : Bool) : Prop :=
  ∀ (en : R5Lift1J.Ent) (_hen : en ∈ R5TdnStructJ.entsN p b) (d : Direction 3)
      (l : R5Lift1J.LL),
    en.t d = some l → d ≠ en.ind → R5Lift1J.isPriv l = false →
    ∃ (b' : Bool) (n : R5Lift1J.Ent), n ∈ R5TdnStructJ.entsN p b' ∧
      R5TdnStructJ.spellN j p b' (R5Lift1J.inLab n) = R5TdnStructJ.spellN j p b l

/-- A private station label is canonical in its context (its tag is the entry's own tag). -/
theorem tag_canon_priv {j : Pass} {p : Bool} {b : Bool} (en : R5Lift1J.Ent)
    (hen : en ∈ R5TdnStructJ.entsN p b) :
    R5SpellFaithful3.CanonN (R5TdnStructJ.tag j p b (R5Lift1J.inLab en)) = true :=
  R5StarTdnStationRegistration.NativeReceiver.input_canon j p b en hen

/-- A non-private label's tag is canonical (the tag normalises the LO level bit). -/
theorem tag_canon_nonpriv {j : Pass} {p b : Bool} {l : R5Lift1J.LL}
    (h : R5Lift1J.isPriv l = false) :
    R5SpellFaithful3.CanonN (R5TdnStructJ.tag j p b l) = true := by
  cases l <;> simp_all [R5Lift1J.isPriv, R5TdnStructJ.tag, R5SpellFaithful3.CanonN,
    R5Lift1J.isCur]

/-- The LO-level-zero label is canonical. -/
theorem tag_canon_lo3 {j : Pass} {p b : Bool} :
    R5SpellFaithful3.CanonN (R5TdnStructJ.tag j p b (R5Lift1J.LL.lo false 3)) = true := rfl

/-- **A private station label never spells the `lo … 3` launch.** -/
theorem priv_spell_ne_lo3 {j : Pass} {p b : Bool} (en : R5Lift1J.Ent)
    (hen : en ∈ R5TdnStructJ.entsN p b) (h : R5Lift1J.isPriv (R5Lift1J.inLab en) = true) :
    R5TdnStructJ.spellN j p b (R5Lift1J.inLab en) ≠ TdnStructuralCore.lo j p 3 := by
  intro he
  have hsp : R5TdnStructJ.spellG (R5TdnStructJ.tag j p b (R5Lift1J.inLab en)) =
      R5TdnStructJ.spellG (R5TdnStructJ.tag j p b (R5Lift1J.LL.lo false 3)) := by
    rw [R5TdnStructJ.spellG_tag, R5TdnStructJ.spellG_tag]
    exact he
  have heq := R5SpellFaithful3.spellN_inj _ _ (tag_canon_priv en hen) tag_canon_lo3 hsp
  rw [R5TdnStructJ.tag, R5TdnStructJ.tag_priv j p b (R5Lift1J.inLab en) h] at heq
  cases heq


/-- The LO-level check of a station move list: every `lo` label has level ≤ 3. -/
def loLevelOK (L : List R5Lift1J.MoveL) : Bool :=
  L.all fun m => R5OutBtermLiftJ.dirs.all fun e =>
    match m.2 e with
    | some (.lo _ n) => decide (n ≤ 3)
    | _ => true

/-- The four fixed TDN station shapes carry only `lo` levels 0-3. -/
theorem loLevelOK_stationN (p b : Bool) :
    loLevelOK (R5TdnStructJ.stationN p b) = true := by
  cases p <;> cases b <;> decide +kernel

/-- Annotating a move list preserves the tiles, in order. -/
theorem annotate_t_map (pr : R5Lift1J.Pt) (L : List R5Lift1J.MoveL) :
    (R5Lift1J.annotate pr L).map R5Lift1J.Ent.t = L.map Prod.snd := by
  induction L generalizing pr with
  | nil => rfl
  | cons m rest ih =>
      obtain ⟨q, t⟩ := m
      simp only [R5Lift1J.annotate, List.map_cons, ih]

/-- **The LO-level bound**: every `lo` label on a face of a station entry has level ≤ 3. -/
theorem lo_level_bound (p b : Bool) (en : R5Lift1J.Ent) (hen : en ∈ R5TdnStructJ.entsN p b)
    (e : Direction 3) (nxt : Bool) (n : Nat) (h : en.t e = some (R5Lift1J.LL.lo nxt n)) :
    n ≤ 3 := by
  have hmem : en.t ∈ (R5TdnStructJ.stationN p b).map Prod.snd := by
    have h1 : en.t ∈ (R5TdnStructJ.entsN p b).map R5Lift1J.Ent.t := List.mem_map_of_mem hen
    rwa [R5TdnStructJ.entsN, annotate_t_map] at h1
  obtain ⟨m, hm, hmt⟩ := List.mem_map.mp hmem
  have hall := List.all_eq_true.mp (loLevelOK_stationN p b) m hm
  have h6 := List.all_eq_true.mp hall e (R5OutBtermLiftJ.mem_dirs e)
  rw [hmt, h] at h6
  simpa using h6

/-! ## 8. Formula entries: the mechanical label kinds

For every non-private station label except the guide ports and the reset, the receiving entry is
found by one kernel-checked search over the four fixed station shapes: the key of the label (the
`lo` bit is not part of a station spelling) is the receiving label of some entry of one of the two
bit-shapes.  The guide ports are §9 (uniform in `i`), the reset is the route's `.reset` case.
-/

/-- A search key for station labels: the `lo` bit is not spelled. -/
def key : R5Lift1J.LL → R5Lift1J.LL
  | .lo _ n => .lo false n
  | l => l

/-- Is the label a guide port? -/
def isGuide : R5Lift1J.LL → Bool
  | .guide _ => true
  | _ => false

theorem isPriv_key (l : R5Lift1J.LL) : R5Lift1J.isPriv (key l) = R5Lift1J.isPriv l := by
  cases l <;> rfl

theorem spellN_key {j : Pass} {p b : Bool} (l : R5Lift1J.LL) :
    R5TdnStructJ.spellN j p b (key l) = R5TdnStructJ.spellN j p b l := by
  cases l <;> rfl

/-- A non-private station label is spelled without the bit. -/
theorem spellN_bit {j : Pass} {p : Bool} {b b' : Bool} {l : R5Lift1J.LL}
    (h : R5Lift1J.isPriv l = false) :
    R5TdnStructJ.spellN j p b' l = R5TdnStructJ.spellN j p b l := by
  match l with
  | .guide g => cases g <;> rfl
  | .lo nxt n => rfl
  | .ln e => rfl
  | .bi => rfl
  | .cp => rfl
  | .branch v => rfl
  | .q v => rfl
  | .d v => rfl
  | .sa v => rfl
  | .reset => rfl
  | .store e => simp [R5Lift1J.isPriv] at h
  | .northPath k => simp [R5Lift1J.isPriv] at h
  | .evenJog e => simp [R5Lift1J.isPriv] at h
  | .evenDrop e => simp [R5Lift1J.isPriv] at h
  | .oddRepair k => simp [R5Lift1J.isPriv] at h
  | .returnPath k => simp [R5Lift1J.isPriv] at h
  | .bridge k o => simp [R5Lift1J.isPriv] at h
  | .shear l k => simp [R5Lift1J.isPriv] at h
  | .missing => simp [R5Lift1J.isPriv] at h

/-- Some station entry of parity `p` receives a label with the key of `l`. -/
def present (p : Bool) (l : R5Lift1J.LL) : Bool :=
  (R5TdnStructJ.entsN p false).any (fun n => key (R5Lift1J.inLab n) == key l) ||
  (R5TdnStructJ.entsN p true).any (fun n => key (R5Lift1J.inLab n) == key l)

theorem present_spec {p : Bool} {l : R5Lift1J.LL} (h : present p l = true) :
    ∃ (b' : Bool) (n : R5Lift1J.Ent), n ∈ R5TdnStructJ.entsN p b' ∧
      key (R5Lift1J.inLab n) = key l := by
  unfold present at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨n, hn, hb⟩ := List.any_eq_true.mp h
    exact ⟨false, n, hn, by simpa using hb⟩
  · obtain ⟨n, hn, hb⟩ := List.any_eq_true.mp h
    exact ⟨true, n, hn, by simpa using hb⟩

/-- The face search: every non-private, non-guide, non-reset face label of a station entry of
shape `(p, b)` is the receiving label (up to the `lo` bit) of some entry of shape `(p, _)`. -/
def stationFacesOK (p b : Bool) : Bool :=
  (R5TdnStructJ.entsN p b).all fun en =>
    R5OutBtermLiftJ.dirs.all fun e =>
      match en.t e with
      | none => true
      | some l =>
          R5Lift1J.isPriv l || decide (e = en.ind) ||
            (match l with
              | .guide _ => true
              | .reset => true
              | .lo _ n => decide (n ≤ 3) && present p l
              | l => present p l)

theorem stationFacesOK_true (p b : Bool) : stationFacesOK p b = true := by
  cases p <;> cases b <;> decide +kernel

/-- Strip the face prefix of the search: a non-private, non-input, non-guide, non-reset label
is present. -/
theorem present_of_face {p : Bool} {l : R5Lift1J.LL} {d : Direction 3} {ind : Direction 3}
    (h : (R5Lift1J.isPriv l || decide (d = ind) ||
            (match l with
              | .guide _ => true
              | .reset => true
              | .lo _ n => decide (n ≤ 3) && present p l
              | l => present p l)) = true)
    (hp : R5Lift1J.isPriv l = false) (hd : d ≠ ind) (hg : isGuide l = false)
    (hr : l ≠ R5Lift1J.LL.reset) : present p l = true := by
  rw [hp, Bool.false_or, show decide (d = ind) = false from by simp [hd],
    Bool.false_or] at h
  match l with
  | .guide g => simp [isGuide] at hg
  | .reset => exact absurd rfl hr
  | .lo nxt n =>
      rw [Bool.and_eq_true] at h
      exact h.2
  | .ln e => simpa using h
  | .bi => simpa using h
  | .cp => simpa using h
  | .branch v => simpa using h
  | .q v => simpa using h
  | .d v => simpa using h
  | .sa v => simpa using h
  | .store e => simpa using h
  | .northPath k => simpa using h
  | .evenJog e => simpa using h
  | .evenDrop e => simpa using h
  | .oddRepair k => simpa using h
  | .returnPath k => simpa using h
  | .bridge k o => simpa using h
  | .shear l k => simpa using h
  | .missing => simpa using h

/-- **The mechanical formula entries**: a non-private, non-guide, non-reset face label of a
station entry is the spelled receiving label of an entry of one of the two bit-shapes. -/
theorem entry_mech (j : Pass) (p b : Bool) (en : R5Lift1J.Ent) (hen : en ∈ R5TdnStructJ.entsN p b)
    (d : Direction 3) (l : R5Lift1J.LL) (ht : en.t d = some l) (hd : d ≠ en.ind)
    (hp : R5Lift1J.isPriv l = false) (hg : isGuide l = false) (hr : l ≠ R5Lift1J.LL.reset) :
    ∃ (b' : Bool) (n : R5Lift1J.Ent), n ∈ R5TdnStructJ.entsN p b' ∧
      key (R5Lift1J.inLab n) = key l ∧
      R5TdnStructJ.spellN j p b' (R5Lift1J.inLab n) = R5TdnStructJ.spellN j p b l := by
  have h := List.all_eq_true.mp (stationFacesOK_true p b) en hen
  have h2 := List.all_eq_true.mp h d (R5OutBtermLiftJ.mem_dirs d)
  rw [ht] at h2
  dsimp only at h2
  have hpres : present p l = true := present_of_face h2 hp hd hg hr
  obtain ⟨b', n, hn, hkey⟩ := present_spec hpres
  refine ⟨b', n, hn, hkey, ?_⟩
  rw [← spellN_key (j := j) (p := p) (b := b') (R5Lift1J.inLab n), hkey,
    spellN_key (j := j) (p := p) (b := b') l, spellN_bit (b' := b') hp]

/-! ## 9. Formula entries: the guide ports, uniformly in the guide index

The 63 guide pieces are the direct `guidePieceL` elements of the station.  The entry of piece `i`
receives `.guide (incoming i)` on its incoming path face; the other labelled face of the piece
(the outgoing port) is ruled out because an entry's receiving face is the formula face of its label
and consecutive guide points do not reverse (`guide_adjacent_opposite`).
-/

open Tile.Section4.U4.FanStructuralGuide (thisPoint prevPoint nextPoint toward
  guide_next_is_successor guide_adjacent_opposite)

/-- The last guide piece does not face the fork tile's `xm` input. -/
theorem guide_last_toward :
    toward (thisPoint (⟨62, by decide⟩ : Fin 63)) (nextPoint (⟨62, by decide⟩ : Fin 63)) ≠
      Tile.Checker.TreeStock.xm := by
  decide +kernel

/-- The receiving face of a guide edge port is the face looking along the previous step. -/
theorem guideInDir_outgoing (i : Fin 63) (hi : i.val + 1 < 63) :
    R5Lift1J.guideInDir (Tile.Section4.U4.LiftLft1R5Guide.outgoing i) =
      toward (nextPoint i) (thisPoint i) := by
  have hout : Tile.Section4.U4.LiftLft1R5Guide.outgoing i =
      Tile.Section4.U4.LiftLft1R5Spelling.GuidePort.edge ⟨i.val, by omega⟩ := by
    simp [Tile.Section4.U4.LiftLft1R5Guide.outgoing, hi]
  rw [hout]
  obtain ⟨hnext, hprev⟩ := guide_next_is_successor i hi
  simp only [R5Lift1J.guideInDir, ← hnext, ← hprev]

/-- A station label whose tag is a guide-port reader label is that guide port. -/
theorem tag_guide {j : Pass} {p b : Bool} {l : R5Lift1J.LL}
    {g : Tile.Section4.U4.LiftLft1R5Spelling.GuidePort}
    (h : R5TdnStructJ.tag j p b l = R5TdnStructJ.GLab.rdr j p (.guide g)) :
    l = .guide g := by
  match l with
  | .guide g' =>
      simp only [R5TdnStructJ.tag] at h
      cases h
      rfl
  | .lo nxt n => simp [R5TdnStructJ.tag] at h
  | .ln e => simp [R5TdnStructJ.tag] at h
  | .bi => simp [R5TdnStructJ.tag] at h
  | .cp => simp [R5TdnStructJ.tag] at h
  | .branch v => simp [R5TdnStructJ.tag] at h
  | .q v => simp [R5TdnStructJ.tag] at h
  | .d v => simp [R5TdnStructJ.tag] at h
  | .sa v => simp [R5TdnStructJ.tag] at h
  | .store e => simp [R5TdnStructJ.tag] at h
  | .northPath k => simp [R5TdnStructJ.tag] at h
  | .evenJog e => simp [R5TdnStructJ.tag] at h
  | .evenDrop e => simp [R5TdnStructJ.tag] at h
  | .oddRepair k => simp [R5TdnStructJ.tag] at h
  | .returnPath k => simp [R5TdnStructJ.tag] at h
  | .bridge k o => simp [R5TdnStructJ.tag] at h
  | .reset => simp [R5TdnStructJ.tag] at h
  | .shear l k => simp [R5TdnStructJ.tag] at h
  | .missing => simp [R5TdnStructJ.tag] at h

/-- The receiving face of an entry is the formula face of its label. -/
theorem entry_ind (j : Pass) (p b : Bool) (en : R5Lift1J.Ent) (hen : en ∈ R5TdnStructJ.entsN p b)
    (hp : R5Lift1J.isPriv (R5Lift1J.inLab en) = false) :
    en.ind = R5Lift1J.dirF (R5Lift1J.inLab en) := by
  rw [← (R5TdnStructJ.recv_in j p b (R5TdnStructJ.allShapesN p b) en hen).2,
    R5TdnStructJ.dirG_tag_nonpriv j p b _ hp]

/-- A guide-port spelling identifies the entry's receiving label. -/
theorem inLab_of_spell_guide {j : Pass} {p b : Bool} (en : R5Lift1J.Ent)
    (hen : en ∈ R5TdnStructJ.entsN p b) (g : Tile.Section4.U4.LiftLft1R5Spelling.GuidePort)
    (h : R5TdnStructJ.spellN j p b (R5Lift1J.LL.guide g) =
      R5TdnStructJ.spellN j p b (R5Lift1J.inLab en)) :
    R5Lift1J.inLab en = R5Lift1J.LL.guide g := by
  have htag : R5TdnStructJ.tag j p b (R5Lift1J.LL.guide g) =
      R5TdnStructJ.tag j p b (R5Lift1J.inLab en) := by
    refine R5SpellFaithful3.spellN_inj _ _ rfl (tag_canon_priv en hen) ?_
    rw [R5TdnStructJ.spellG_tag, R5TdnStructJ.spellG_tag]
    exact h
  exact tag_guide htag.symm

/-- **The guide entry of index `i`**: the piece `i` of `guidePieceL` receives its incoming port.
Uniform in `i`; no guide piece is enumerated. -/
theorem guide_entry (j : Pass) (p b : Bool) (i : Fin 63) :
    ∃ n ∈ R5TdnStructJ.entsN p b,
      R5Lift1J.inLab n = R5Lift1J.LL.guide (Tile.Section4.U4.LiftLft1R5Guide.incoming i) := by
  have hm : ((pos (thisPoint i).1 (thisPoint i).2.1 (thisPoint i).2.2 : Position 3),
      R5Lift1J.guideTileL i) ∈ R5TdnStructJ.stationN p b := by
    unfold R5TdnStructJ.stationN
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
  obtain ⟨en, hen, hen'⟩ := R5StarTdnStationOrient.stationN_ent j p b _ hm
  refine ⟨en, hen, ?_⟩
  have hface := R5Lift1J.inFace_some ((R5TdnStructJ.allShapesN p b).ent en hen).1
  have hpt : (R5Lift1J.guideTileL i en.ind).map (R5TdnStructJ.spellN j p b) =
      some (R5TdnStructJ.spellN j p b (R5Lift1J.inLab en)) := by
    have h1 := congrFun hen' en.ind
    simp only [R5StarTdnStationOrient.strTile, R5Lift1J.relabel] at h1
    rw [h1, hface]
    rfl
  by_cases hin : en.ind = toward (thisPoint i) (prevPoint i)
  · have hval : R5Lift1J.guideTileL i en.ind =
        some (R5Lift1J.LL.guide (Tile.Section4.U4.LiftLft1R5Guide.incoming i)) := by
      simp [R5Lift1J.guideTileL, hin]
    rw [hval, Option.map_some, Option.some.injEq] at hpt
    exact inLab_of_spell_guide en hen _ hpt
  · by_cases hout : en.ind = toward (thisPoint i) (nextPoint i)
    · have hne : toward (thisPoint i) (nextPoint i) ≠ toward (thisPoint i) (prevPoint i) := by
        intro h
        exact hin (hout.trans h)
      have hval : R5Lift1J.guideTileL i en.ind =
          some (R5Lift1J.LL.guide (Tile.Section4.U4.LiftLft1R5Guide.outgoing i)) := by
        simp [R5Lift1J.guideTileL, hout, hne]
      rw [hval, Option.map_some, Option.some.injEq] at hpt
      have hinl : R5Lift1J.inLab en =
          R5Lift1J.LL.guide (Tile.Section4.U4.LiftLft1R5Guide.outgoing i) :=
        inLab_of_spell_guide en hen _ hpt
      have hind := entry_ind j p b en hen (by rw [hinl]; rfl)
      rw [hinl, hout] at hind
      simp only [R5Lift1J.dirF] at hind
      by_cases hi : i.val + 1 < 63
      · rw [guideInDir_outgoing i hi] at hind
        have hopp := guide_adjacent_opposite i hi
        rw [hind] at hopp
        exact absurd hopp (Direction.opposite_ne_self _)
      · have hout' : Tile.Section4.U4.LiftLft1R5Guide.outgoing i =
            Tile.Section4.U4.LiftLft1R5Spelling.GuidePort.fork := by
          simp [Tile.Section4.U4.LiftLft1R5Guide.outgoing, hi]
        rw [hout'] at hind
        simp only [R5Lift1J.guideInDir] at hind
        have hval : i.val = 62 := by omega
        have h62 : i = (⟨62, by decide⟩ : Fin 63) := Fin.ext (by simpa using hval)
        rw [h62] at hind
        exact absurd hind guide_last_toward
    · rw [show R5Lift1J.guideTileL i en.ind = none from by
        simp [R5Lift1J.guideTileL, hin, hout]] at hpt
      cases hpt

/-! ## 10. Formula entries: the fork, the `lo … 3` shape, the reset
-/

theorem dirF_key (l : R5Lift1J.LL) : R5Lift1J.dirF (key l) = R5Lift1J.dirF l := by
  cases l <;> rfl

theorem isPriv_of_key_eq {a b : R5Lift1J.LL} (h : key a = key b) :
    R5Lift1J.isPriv a = R5Lift1J.isPriv b := by
  rw [← isPriv_key a, ← isPriv_key b, h]

/-- The `lo … 3` spelling forces level 3. -/
theorem spellN_eq_lo3 {j : Pass} {p b : Bool} {l : R5Lift1J.LL}
    (hp : R5Lift1J.isPriv l = false)
    (h : R5TdnStructJ.spellN j p b l = TdnStructuralCore.lo j p 3) :
    ∃ nxt, l = R5Lift1J.LL.lo nxt 3 := by
  have htag : R5TdnStructJ.tag j p b l = R5TdnStructJ.GLab.rdr j p (.lo false 3) := by
    have hsp : R5TdnStructJ.spellG (R5TdnStructJ.tag j p b l) =
        R5TdnStructJ.spellG (R5TdnStructJ.tag j p b (R5Lift1J.LL.lo false 3)) := by
      rw [R5TdnStructJ.spellG_tag j p b l,
        R5TdnStructJ.spellG_tag j p b (R5Lift1J.LL.lo false 3), h]
      rfl
    exact R5SpellFaithful3.spellN_inj _ _ (tag_canon_nonpriv hp) rfl hsp
  match l with
  | .lo nxt n =>
      refine ⟨nxt, ?_⟩
      have h' := htag
      simp only [R5TdnStructJ.tag] at h'
      injection h' with _ _ h2
      injection h2 with _ h3
      rw [h3]
  | .ln e => simp [R5TdnStructJ.tag] at htag
  | .bi => simp [R5TdnStructJ.tag] at htag
  | .cp => simp [R5TdnStructJ.tag] at htag
  | .branch v => simp [R5TdnStructJ.tag] at htag
  | .q v => simp [R5TdnStructJ.tag] at htag
  | .d v => simp [R5TdnStructJ.tag] at htag
  | .sa v => simp [R5TdnStructJ.tag] at htag
  | .store e => simp [R5TdnStructJ.tag] at htag
  | .northPath k => simp [R5TdnStructJ.tag] at htag
  | .evenJog e => simp [R5TdnStructJ.tag] at htag
  | .evenDrop e => simp [R5TdnStructJ.tag] at htag
  | .oddRepair k => simp [R5TdnStructJ.tag] at htag
  | .returnPath k => simp [R5TdnStructJ.tag] at htag
  | .bridge k o => simp [R5TdnStructJ.tag] at htag
  | .guide g => simp [R5TdnStructJ.tag] at htag
  | .reset => simp [R5TdnStructJ.tag] at htag
  | .shear l k => simp [R5TdnStructJ.tag] at htag
  | .missing => simp [R5TdnStructJ.tag] at htag

/-- A station label tagged as a reader `lo` label is a `lo` label of that level. -/
theorem tag_lo {j : Pass} {p b : Bool} {l : R5Lift1J.LL} {nxt : Bool} {n : Nat}
    (h : R5TdnStructJ.tag j p b l = R5TdnStructJ.GLab.rdr j p (.lo nxt n)) :
    ∃ nxt', l = R5Lift1J.LL.lo nxt' n := by
  match l with
  | .lo nxt' n' =>
      refine ⟨nxt', ?_⟩
      have h' := h
      simp only [R5TdnStructJ.tag] at h'
      injection h' with _ _ h2
      injection h2 with _ h3
      rw [h3]
  | .ln e => simp [R5TdnStructJ.tag] at h
  | .bi => simp [R5TdnStructJ.tag] at h
  | .cp => simp [R5TdnStructJ.tag] at h
  | .branch v => simp [R5TdnStructJ.tag] at h
  | .q v => simp [R5TdnStructJ.tag] at h
  | .d v => simp [R5TdnStructJ.tag] at h
  | .sa v => simp [R5TdnStructJ.tag] at h
  | .store e => simp [R5TdnStructJ.tag] at h
  | .northPath k => simp [R5TdnStructJ.tag] at h
  | .evenJog e => simp [R5TdnStructJ.tag] at h
  | .evenDrop e => simp [R5TdnStructJ.tag] at h
  | .oddRepair k => simp [R5TdnStructJ.tag] at h
  | .returnPath k => simp [R5TdnStructJ.tag] at h
  | .bridge k o => simp [R5TdnStructJ.tag] at h
  | .guide g => simp [R5TdnStructJ.tag] at h
  | .reset => simp [R5TdnStructJ.tag] at h
  | .shear l k => simp [R5TdnStructJ.tag] at h
  | .missing => simp [R5TdnStructJ.tag] at h

/-- A station label tagged as the reset is the reset. -/
theorem tag_reset {j : Pass} {p b : Bool} {l : R5Lift1J.LL}
    (h : R5TdnStructJ.tag j p b l = R5TdnStructJ.GLab.rdr j p .reset) : l = .reset := by
  match l with
  | .reset => rfl
  | .lo nxt n => simp [R5TdnStructJ.tag] at h
  | .ln e => simp [R5TdnStructJ.tag] at h
  | .bi => simp [R5TdnStructJ.tag] at h
  | .cp => simp [R5TdnStructJ.tag] at h
  | .branch v => simp [R5TdnStructJ.tag] at h
  | .q v => simp [R5TdnStructJ.tag] at h
  | .d v => simp [R5TdnStructJ.tag] at h
  | .sa v => simp [R5TdnStructJ.tag] at h
  | .store e => simp [R5TdnStructJ.tag] at h
  | .northPath k => simp [R5TdnStructJ.tag] at h
  | .evenJog e => simp [R5TdnStructJ.tag] at h
  | .evenDrop e => simp [R5TdnStructJ.tag] at h
  | .oddRepair k => simp [R5TdnStructJ.tag] at h
  | .returnPath k => simp [R5TdnStructJ.tag] at h
  | .bridge k o => simp [R5TdnStructJ.tag] at h
  | .guide g => simp [R5TdnStructJ.tag] at h
  | .shear l k => simp [R5TdnStructJ.tag] at h
  | .missing => simp [R5TdnStructJ.tag] at h

theorem forkTileL_xm :
    R5Lift1J.forkTileL Tile.Checker.TreeStock.xm =
      some (R5Lift1J.LL.guide Tile.Section4.U4.LiftLft1R5Spelling.GuidePort.fork) := rfl

theorem forkTileL_zp :
    R5Lift1J.forkTileL Tile.Checker.TreeStock.zp = some (R5Lift1J.LL.lo true 3) := rfl

theorem forkTileL_yp :
    R5Lift1J.forkTileL Tile.Checker.TreeStock.yp = some R5Lift1J.LL.reset := rfl

/-- **The fork entry**: the fork tile receives its `.guide .fork` label on `xm`. -/
theorem fork_entry (j : Pass) (p b : Bool) :
    ∃ n ∈ R5TdnStructJ.entsN p b,
      R5Lift1J.inLab n = R5Lift1J.LL.guide Tile.Section4.U4.LiftLft1R5Spelling.GuidePort.fork := by
  have hm : ((pos 31 1 0 : Position 3), R5Lift1J.forkTileL) ∈ R5TdnStructJ.stationN p b := by
    unfold R5TdnStructJ.stationN
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  obtain ⟨en, hen, hen'⟩ := R5StarTdnStationOrient.stationN_ent j p b _ hm
  refine ⟨en, hen, ?_⟩
  have hface := R5Lift1J.inFace_some ((R5TdnStructJ.allShapesN p b).ent en hen).1
  have hpt : (R5Lift1J.forkTileL en.ind).map (R5TdnStructJ.spellN j p b) =
      some (R5TdnStructJ.spellN j p b (R5Lift1J.inLab en)) := by
    have h1 := congrFun hen' en.ind
    simp only [R5StarTdnStationOrient.strTile, R5Lift1J.relabel] at h1
    rw [h1, hface]
    rfl
  have htag_of {l₀ : R5Lift1J.LL} (hp₀ : R5Lift1J.isPriv l₀ = false)
      (h : R5TdnStructJ.spellN j p b l₀ = R5TdnStructJ.spellN j p b (R5Lift1J.inLab en)) :
      R5TdnStructJ.tag j p b l₀ = R5TdnStructJ.tag j p b (R5Lift1J.inLab en) := by
    have hsp : R5TdnStructJ.spellG (R5TdnStructJ.tag j p b l₀) =
        R5TdnStructJ.spellG (R5TdnStructJ.tag j p b (R5Lift1J.inLab en)) := by
      rw [R5TdnStructJ.spellG_tag j p b l₀,
        R5TdnStructJ.spellG_tag j p b (R5Lift1J.inLab en), h]
    exact R5SpellFaithful3.spellN_inj _ _ (tag_canon_nonpriv hp₀) (tag_canon_priv en hen) hsp
  by_cases hxm : en.ind = Tile.Checker.TreeStock.xm
  · have hval : R5Lift1J.forkTileL en.ind =
        some (R5Lift1J.LL.guide Tile.Section4.U4.LiftLft1R5Spelling.GuidePort.fork) := by
      rw [hxm]; exact forkTileL_xm
    rw [hval, Option.map_some, Option.some.injEq] at hpt
    exact inLab_of_spell_guide en hen _ hpt
  · by_cases hzp : en.ind = Tile.Checker.TreeStock.zp
    · have hval : R5Lift1J.forkTileL en.ind = some (R5Lift1J.LL.lo true 3) := by
        rw [hzp]; exact forkTileL_zp
      rw [hval, Option.map_some, Option.some.injEq] at hpt
      obtain ⟨nxt', hnlab⟩ := tag_lo (htag_of (l₀ := R5Lift1J.LL.lo true 3) rfl hpt).symm
      have hind := entry_ind j p b en hen (by rw [hnlab]; rfl)
      rw [hnlab, hzp,
        show R5Lift1J.dirF (R5Lift1J.LL.lo nxt' 3) = Tile.Checker.TreeStock.zm from rfl] at hind
      exact absurd hind (by decide : Tile.Checker.TreeStock.zp ≠ Tile.Checker.TreeStock.zm)
    · by_cases hyp : en.ind = Tile.Checker.TreeStock.yp
      · have hval : R5Lift1J.forkTileL en.ind = some R5Lift1J.LL.reset := by
          rw [hyp]; exact forkTileL_yp
        rw [hval, Option.map_some, Option.some.injEq] at hpt
        exact absurd (tag_reset (htag_of (l₀ := R5Lift1J.LL.reset) rfl hpt).symm)
          (R5StarTdnStationRegistration.NativeReceiver.input_not_reset p b en hen)
      · exfalso
        have hne : R5Lift1J.forkTileL en.ind ≠ none := by
          intro hnone
          rw [hnone] at hpt
          cases hpt
        simp only [R5Lift1J.forkTileL] at hne
        rw [if_neg hxm, if_neg hzp, if_neg hyp] at hne
        exact hne rfl

/-! ## 11. The route tail: the `.reset` child of the station fork
-/

/-- The search for the route's reset-tail entry. -/
def resetCk : R5TdnRouteJ.EntR → Bool
  | en => decide (en.ind = Tile.Checker.TreeStock.ym) &&
      (R5TdnRouteJ.inLabR en == R5Lift1RouteJ.LR.resetStart)

/-- **The route tail entry**: the first tail tile receives `.resetStart` on `ym`. -/
theorem reset_entry :
    ∃ n ∈ R5TdnRouteJ.eT, n.ind = Tile.Checker.TreeStock.ym ∧
      R5TdnRouteJ.inLabR n = R5Lift1RouteJ.LR.resetStart := by
  have h : (R5TdnRouteJ.eT.any resetCk) = true := by decide +kernel
  obtain ⟨n, hn, hb⟩ := List.any_eq_true.mp h
  simp only [resetCk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
  exact ⟨n, hn, hb.1, hb.2⟩

/-! ## 12. The station case -/

/-- The station entry of a non-private, internal receiving label is the partner, on its input. -/
theorem station_child_src {j : Pass} {p b : Bool} {f : Fin 4} (n : R5Lift1J.Ent)
    (hn : n ∈ R5TdnStructJ.entsN p b)
    (hint : R5TdnStructJ.spellN j p b (R5Lift1J.inLab n) ≠ TdnStructuralCore.lo j p 3)
    {u : PhysicalTile 3 String} (hu : u ∈ starInventory.stock)
    (hface : u (R5StarTrvStationOrient.rot f n.ind) =
      some (FrozenFrames.label f (R5TdnStructJ.spellN j p b (R5Lift1J.inLab n))))
    {d : Direction 3}
    (hd' : (R5StarTrvStationOrient.rot f d).opposite = R5StarTrvStationOrient.rot f n.ind) :
    ∃ s' : Src, tileRaw s' = u ∧ (R5StarTrvStationOrient.rot f d).opposite = input s' := by
  have hu' := R5StarTdnStationRegistration.NativeReceiver.star_station_internal j p b n hn hint
    f u hu hface
  have hmem' : FrozenFrames.tile f (R5StarTdnStationOrient.strTile j p b n) ∈
      starInventory.stock := by
    rw [← hu']; exact hu
  refine ⟨.station f j p b n hn hmem', hu'.symm, ?_⟩
  show (R5StarTrvStationOrient.rot f d).opposite = R5StarTrvStationOrient.rot f n.ind
  exact hd'

/-- **The mechanical non-private child**: the receiving entry named by `entry_mech` receives the
label, so `star_station_internal` identifies the partner as that station, on its input. -/
theorem station_mech_child (j : Pass) (p b : Bool) (f : Fin 4) (en : R5Lift1J.Ent)
    (hen : en ∈ R5TdnStructJ.entsN p b) (d : Direction 3) (l : R5Lift1J.LL)
    (hl : en.t d = some l) (hdi : d ≠ en.ind) (hdn : d = (R5Lift1J.dirF l).opposite)
    (hp : R5Lift1J.isPriv l = false) (hg : isGuide l = false) (hr : l ≠ R5Lift1J.LL.reset)
    (hnf : ¬ ∃ nxt, l = R5Lift1J.LL.lo nxt 3)
    {u : PhysicalTile 3 String} (hu : u ∈ starInventory.stock)
    (hY : u (R5StarTrvStationOrient.rot f d).opposite =
      some (FrozenFrames.label f (R5TdnStructJ.spellN j p b l))) :
    ∃ s' : Src, tileRaw s' = u ∧ (R5StarTrvStationOrient.rot f d).opposite = input s' := by
  obtain ⟨hb, n, hn, hkey, hspell⟩ := entry_mech j p b en hen d l hl hdi hp hg hr
  have hint : R5TdnStructJ.spellN j p hb (R5Lift1J.inLab n) ≠ TdnStructuralCore.lo j p 3 := by
    intro h
    exact hnf (spellN_eq_lo3 hp (hspell.symm.trans h))
  have hnp : R5Lift1J.isPriv (R5Lift1J.inLab n) = false := by
    rw [isPriv_of_key_eq hkey, hp]
  have hnd : n.ind = R5Lift1J.dirF (R5Lift1J.inLab n) := entry_ind j p hb n hn hnp
  have hdir : R5Lift1J.dirF (R5Lift1J.inLab n) = R5Lift1J.dirF l := by
    rw [← dirF_key (R5Lift1J.inLab n), ← dirF_key l, hkey]
  have hd' : (R5StarTrvStationOrient.rot f d).opposite =
      R5StarTrvStationOrient.rot f n.ind := by
    rw [rot_opp, hdn, Direction.opposite_opposite, ← hdir, ← hnd]
  have hface : u (R5StarTrvStationOrient.rot f n.ind) =
      some (FrozenFrames.label f (R5TdnStructJ.spellN j p hb (R5Lift1J.inLab n))) := by
    rw [← hd', hspell]
    exact hY
  exact station_child_src n hn hint hu hface hd'

/-- **The `lo … 3` child**: the launch `lo … 3` is received by the pass's first station (the LU),
identified by `star_lo3` on the fixed `zm` face. -/
theorem station_lu_child (j : Pass) (p b : Bool) (f : Fin 4) (d : Direction 3)
    (l : R5Lift1J.LL) (hdn : d = (R5Lift1J.dirF l).opposite)
    (hp : R5Lift1J.isPriv l = false)
    (hlo3 : R5TdnStructJ.spellN j p b l = TdnStructuralCore.lo j p 3)
    {u : PhysicalTile 3 String} (hu : u ∈ starInventory.stock)
    (hY : u (R5StarTrvStationOrient.rot f d).opposite =
      some (FrozenFrames.label f (R5TdnStructJ.spellN j p b l))) :
    ∃ s' : Src, tileRaw s' = u ∧ (R5StarTrvStationOrient.rot f d).opposite = input s' := by
  obtain ⟨enLU, hheadLU, -, htileLU⟩ := (R5TdnStructJ.allShapesN p false).head
  have henLU : enLU ∈ R5TdnStructJ.entsN p false := List.mem_of_mem_head? hheadLU
  obtain ⟨hindLU, hinLabLU⟩ := lu_entry j p false enLU henLU htileLU
  obtain ⟨nxt, hnlo⟩ := spellN_eq_lo3 hp hlo3
  have hdir : R5Lift1J.dirF l = Tile.Checker.TreeStock.zm := by
    rw [hnlo]
    rfl
  have hzm : (R5StarTrvStationOrient.rot f d).opposite = Tile.Checker.TreeStock.zm := by
    rw [rot_opp, hdn, Direction.opposite_opposite, hdir, rot_zm]
  have hface : u Tile.Checker.TreeStock.zm =
      some (FrozenFrames.label f (TdnStructuralCore.lo j p 3)) := by
    rw [← hzm, ← hlo3]
    exact hY
  have hu' := R5StarTdnRouteReceiving.star_lo3 j p f u hu hface
  have hstr : R5StarTdnStationOrient.strTile j p false enLU =
      R5StarTdnRouteReceiving.firstLO3 j p :=
    R5StarTdnStationRegistration.NativeReceiver.station_of_incoming_lo3 j p false enLU henLU
      (by rw [hinLabLU]; rfl)
  have hmemLU : FrozenFrames.tile f (R5StarTdnStationOrient.strTile j p false enLU) ∈
      starInventory.stock := by
    rw [hstr, ← hu']
    exact hu
  have hd' : (R5StarTrvStationOrient.rot f d).opposite =
      R5StarTrvStationOrient.rot f enLU.ind := by
    rw [hzm, hindLU, rot_zm]
  refine ⟨.station f j p false enLU henLU hmemLU, ?_, ?_⟩
  · show FrozenFrames.tile f (R5StarTdnStationOrient.strTile j p false enLU) = u
    rw [hstr]
    exact hu'.symm
  · show (R5StarTrvStationOrient.rot f d).opposite =
      R5StarTrvStationOrient.rot f enLU.ind
    exact hd'

/-- **The `.reset` child**: the station fork's reset label is the route tail's input, identified by
`star_route`. -/
theorem station_reset_child (j : Pass) (p b : Bool) (f : Fin 4) (d : Direction 3)
    (l : R5Lift1J.LL) (hdn : d = (R5Lift1J.dirF l).opposite)
    (hl : l = R5Lift1J.LL.reset)
    {u : PhysicalTile 3 String} (hu : u ∈ starInventory.stock)
    (hY : u (R5StarTrvStationOrient.rot f d).opposite =
      some (FrozenFrames.label f (R5TdnStructJ.spellN j p b l))) :
    ∃ s' : Src, tileRaw s' = u ∧ (R5StarTrvStationOrient.rot f d).opposite = input s' := by
  obtain ⟨n, hn, hind, hinlab⟩ := reset_entry
  have hnA : n ∈ R5StarTdnRouteReceiving.actualE :=
    List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ hn)))
  have hdir : R5Lift1J.dirF l = Tile.Checker.TreeStock.ym := by
    rw [hl]
    rfl
  have hsp : R5TdnRouteJ.spellT j p (R5TdnRouteJ.inLabR n) =
      R5TdnStructJ.spellN j p b l := by
    rw [hinlab, hl]
    rfl
  have hd' : (R5StarTrvStationOrient.rot f d).opposite =
      R5StarTrvStationOrient.rot f n.ind := by
    rw [rot_opp, hdn, Direction.opposite_opposite, hdir, hind]
  have hface : u (R5StarTrvStationOrient.rot f n.ind) =
      some (FrozenFrames.label f (R5TdnRouteJ.spellT j p (R5TdnRouteJ.inLabR n))) := by
    rw [← hd', hsp]
    exact hY
  have hu' := R5StarTdnRouteReceiving.star_route j p n hnA f u hu hface
  have hmemR : FrozenFrames.tile f (R5StarTdnRouteOrient.rTile j p n) ∈ starInventory.stock := by
    rw [← hu']; exact hu
  refine ⟨.route f j p n hnA hmemR, hu'.symm, ?_⟩
  show (R5StarTrvStationOrient.rot f d).opposite = R5StarTrvStationOrient.rot f n.ind
  exact hd'

/-- The station's non-private guide labels with a port `g ≠ .fork` are received by the guide
piece `i` with `incoming i = g`. -/
theorem guide_port_entry (j : Pass) (p b : Bool)
    (g : Tile.Section4.U4.LiftLft1R5Spelling.GuidePort)
    (hg : g ≠ Tile.Section4.U4.LiftLft1R5Spelling.GuidePort.fork) :
    ∃ n ∈ R5TdnStructJ.entsN p b, R5Lift1J.inLab n = R5Lift1J.LL.guide g := by
  cases g with
  | entrance =>
      simpa [Tile.Section4.U4.LiftLft1R5Guide.incoming] using guide_entry j p b 0
  | edge k =>
      obtain ⟨n, hn, h⟩ := guide_entry j p b ⟨k.val + 1, by omega⟩
      refine ⟨n, hn, ?_⟩
      rw [h]
      have hin : Tile.Section4.U4.LiftLft1R5Guide.incoming ⟨k.val + 1, by omega⟩ =
          Tile.Section4.U4.LiftLft1R5Spelling.GuidePort.edge k := by
        simp only [Tile.Section4.U4.LiftLft1R5Guide.incoming, Fin.val_mk]
        rw [if_neg (by omega : ¬ (k.val + 1 = 0))]
        exact congrArg _ (Fin.ext (by simp only [Fin.val_mk]; omega))
      rw [hin]
  | fork => exact absurd rfl hg

/-- **The guide child**: the guide piece (`forkTileL` for the fork port) is the partner, on its
input. -/
theorem station_guide_child (j : Pass) (p b : Bool) (f : Fin 4) (d : Direction 3)
    (l : R5Lift1J.LL) (hdn : d = (R5Lift1J.dirF l).opposite)
    (hp : R5Lift1J.isPriv l = false) (g : Tile.Section4.U4.LiftLft1R5Spelling.GuidePort)
    (hl : l = R5Lift1J.LL.guide g)
    {u : PhysicalTile 3 String} (hu : u ∈ starInventory.stock)
    (hY : u (R5StarTrvStationOrient.rot f d).opposite =
      some (FrozenFrames.label f (R5TdnStructJ.spellN j p b l))) :
    ∃ s' : Src, tileRaw s' = u ∧ (R5StarTrvStationOrient.rot f d).opposite = input s' := by
  obtain ⟨n, hn, hinl⟩ : ∃ n ∈ R5TdnStructJ.entsN p b,
      R5Lift1J.inLab n = R5Lift1J.LL.guide g := by
    by_cases hgf : g = Tile.Section4.U4.LiftLft1R5Spelling.GuidePort.fork
    · rw [hgf]; exact fork_entry j p b
    · exact guide_port_entry j p b g hgf
  have hspell : R5TdnStructJ.spellN j p b (R5Lift1J.inLab n) =
      R5TdnStructJ.spellN j p b l := by rw [hinl, hl]
  have hkey : key (R5Lift1J.inLab n) = key l := by rw [hinl, hl]
  have hnp : R5Lift1J.isPriv (R5Lift1J.inLab n) = false := by
    rw [isPriv_of_key_eq hkey, hp]
  have hnd : n.ind = R5Lift1J.dirF (R5Lift1J.inLab n) := entry_ind j p b n hn hnp
  have hdir : R5Lift1J.dirF (R5Lift1J.inLab n) = R5Lift1J.dirF l := by
    rw [← dirF_key (R5Lift1J.inLab n), ← dirF_key l, hkey]
  have hd' : (R5StarTrvStationOrient.rot f d).opposite =
      R5StarTrvStationOrient.rot f n.ind := by
    rw [rot_opp, hdn, Direction.opposite_opposite, ← hdir, ← hnd]
  have hface : u (R5StarTrvStationOrient.rot f n.ind) =
      some (FrozenFrames.label f (R5TdnStructJ.spellN j p b (R5Lift1J.inLab n))) := by
    rw [← hd', hspell]
    exact hY
  have hgne : R5TdnStructJ.spellN j p b (R5Lift1J.inLab n) ≠ TdnStructuralCore.lo j p 3 := by
    intro h
    have h2 : R5TdnStructJ.spellN j p b (R5Lift1J.LL.guide g) = TdnStructuralCore.lo j p 3 := by
      rw [← hl, ← hspell]
      exact h
    exact absurd (spellN_eq_lo3 (l := R5Lift1J.LL.guide g) rfl h2)
      (by rintro ⟨nxt, hlo⟩; cases hlo)
  exact station_child_src n hn hgne hu hface hd'

/-- **The `ConeLaw` clause of every station source.** -/
theorem station_case (f : Fin 4) (j : Pass) (p b : Bool) (en : R5Lift1J.Ent)
    (hen : en ∈ R5TdnStructJ.entsN p b)
    (hmem : FrozenFrames.tile f (R5StarTdnStationOrient.strTile j p b en) ∈ starInventory.stock) :
    Case (.station f j p b en hen hmem) := by
  intro u e hu hpos
  obtain ⟨d, rfl⟩ : ∃ d, e = R5StarTrvStationOrient.rot f d :=
    ⟨(FrameAction.dirPerm (QT.rhoPow f.val)).symm e, by
      change e = FrameAction.dirPerm (QT.rhoPow f.val)
        ((Equiv.symm (FrameAction.dirPerm (QT.rhoPow f.val))) e)
      exact (Equiv.apply_symm_apply _ e).symm⟩
  by_cases hdi : d = en.ind
  · exact Or.inl (by rw [hdi]; rfl)
  obtain ⟨L, hX, hY⟩ :=
    positive_faces (FrozenFrames.tile f (R5StarTdnStationOrient.strTile j p b en)) u
      (R5StarTrvStationOrient.rot f d) hpos
  rw [frozen_face] at hX
  obtain ⟨a, ha, hLa⟩ := Option.map_eq_some_iff.mp hX
  rw [← hLa] at hY
  have ha' : (en.t d).map (R5TdnStructJ.spellN j p b) = some a := ha
  rcases ((R5TdnStructJ.allShapesN p b).ent en hen).2 d with hnone | hind | ⟨l, hl, hcase⟩
  · rw [hnone] at ha'
    cases ha'
  · exact absurd hind hdi
  · have han : a = R5TdnStructJ.spellN j p b l := by
      rw [hl] at ha'
      exact (Option.some.inj ha').symm
    rw [han] at hY
    rcases hcase with ⟨hpv, n, hn, hdn, hln⟩ | ⟨hp, hdn⟩
    · -- a private successor label: the next entry of the same station
      have hface : u (R5StarTrvStationOrient.rot f n.ind) =
          some (FrozenFrames.label f (R5TdnStructJ.spellN j p b (R5Lift1J.inLab n))) := by
        have hd' : (R5StarTrvStationOrient.rot f d).opposite =
            R5StarTrvStationOrient.rot f n.ind := by
          rw [rot_opp, hdn, Direction.opposite_opposite]
        rw [← hd', ← hln]
        exact hY
      have hint : R5TdnStructJ.spellN j p b (R5Lift1J.inLab n) ≠ TdnStructuralCore.lo j p 3 :=
        priv_spell_ne_lo3 n hn (by rw [← hln]; exact hpv)
      have hd' : (R5StarTrvStationOrient.rot f d).opposite =
          R5StarTrvStationOrient.rot f n.ind := by
        rw [rot_opp, hdn, Direction.opposite_opposite]
      exact Or.inr (Or.inl (station_child_src n hn hint hu hface hd'))
    · -- a non-private label: the receiving formula entry
      match l with
      | .lo nxt m =>
          by_cases hm3 : m = 3
          · have hlo3 : R5TdnStructJ.spellN j p b (R5Lift1J.LL.lo nxt m) =
                TdnStructuralCore.lo j p 3 := by rw [hm3]; rfl
            exact Or.inr (Or.inl (station_lu_child j p b f d _ hdn hp hlo3 hu hY))
          · have hnf : ¬ ∃ nxt', R5Lift1J.LL.lo nxt m = R5Lift1J.LL.lo nxt' 3 := by
              rintro ⟨nxt', h⟩
              injection h with _ h2
              exact hm3 h2
            exact Or.inr (Or.inl (station_mech_child j p b f en hen d _ hl hdi hdn hp rfl
              (by intro h; cases h) hnf hu hY))
      | .guide g => exact Or.inr (Or.inl (station_guide_child j p b f d _ hdn hp g rfl hu hY))
      | .reset => exact Or.inr (Or.inl (station_reset_child j p b f d _ hdn rfl hu hY))
      | .ln e => exact Or.inr (Or.inl (station_mech_child j p b f en hen d _ hl hdi hdn hp rfl
          (by intro h; cases h) (by rintro ⟨_, h⟩; cases h) hu hY))
      | .bi => exact Or.inr (Or.inl (station_mech_child j p b f en hen d _ hl hdi hdn hp rfl
          (by intro h; cases h) (by rintro ⟨_, h⟩; cases h) hu hY))
      | .cp => exact Or.inr (Or.inl (station_mech_child j p b f en hen d _ hl hdi hdn hp rfl
          (by intro h; cases h) (by rintro ⟨_, h⟩; cases h) hu hY))
      | .branch v => exact Or.inr (Or.inl (station_mech_child j p b f en hen d _ hl hdi hdn hp rfl
          (by intro h; cases h) (by rintro ⟨_, h⟩; cases h) hu hY))
      | .q v => exact Or.inr (Or.inl (station_mech_child j p b f en hen d _ hl hdi hdn hp rfl
          (by intro h; cases h) (by rintro ⟨_, h⟩; cases h) hu hY))
      | .d v => exact Or.inr (Or.inl (station_mech_child j p b f en hen d _ hl hdi hdn hp rfl
          (by intro h; cases h) (by rintro ⟨_, h⟩; cases h) hu hY))
      | .sa v => exact Or.inr (Or.inl (station_mech_child j p b f en hen d _ hl hdi hdn hp rfl
          (by intro h; cases h) (by rintro ⟨_, h⟩; cases h) hu hY))
      | .store e => simp [R5Lift1J.isPriv] at hp
      | .northPath k => simp [R5Lift1J.isPriv] at hp
      | .evenJog e => simp [R5Lift1J.isPriv] at hp
      | .evenDrop e => simp [R5Lift1J.isPriv] at hp
      | .oddRepair k => simp [R5Lift1J.isPriv] at hp
      | .returnPath k => simp [R5Lift1J.isPriv] at hp
      | .bridge k o => simp [R5Lift1J.isPriv] at hp
      | .shear l k => simp [R5Lift1J.isPriv] at hp
      | .missing => simp [R5Lift1J.isPriv] at hp

/-- **Every source of the block satisfies its cone clause.** -/
theorem case : ∀ s : Src, Case s
  | .station f j p b en hen hmem => station_case f j p b en hen hmem
  | .route f j p en hen hmem => route_case f j p en hen hmem

/-! ## 13. No station or route input is a seed port face

The seed port label is the literal `DRPString.portLabel`.  A station or route input label that
could sit on a `zp` face is either `.bi`, a guide port, or a private transition label (the only
non-private labels whose formula face is `zp` are `.bi` and the guide edges); for the route every
receiving label is a reset/edge/shear label.  Each of those spellings carries a literal source stem
that the port label lacks (`bi`, the transition families, the guide, the reset, the shear), and the
stem is longer than the frame suffix, so the character at the separating position separates the
framed label from every framed port label.
-/

/-- A character at a position fixed inside a literal prefix. -/
theorem char_of_prefix {pfx x : String} (hp : pfx.toList <+: x.toList) {i : Nat} {c : Char}
    (hi : i < pfx.toList.length) (hc : pfx.toList[i]? = some c) : x.toList[i]? = some c := by
  obtain ⟨t, ht⟩ := hp
  rw [← ht, List.getElem?_append_left (by rwa [String.length_toList]), hc]

theorem portLabel_char0 : (DRPString.portLabel).toList[0]? = some 'c' := by decide
theorem portLabel_char7 : (DRPString.portLabel).toList[7]? = some 'n' := by decide
theorem portLabel_char26 : (DRPString.portLabel).toList[26]? = some 'l' := by decide

/-- `x` differs from the port label at a position that no frame suffix can reach. -/
theorem not_portP_of_char {x : String} {i : Nat} {c c' : Char} (hx : x.toList[i]? = some c)
    (hp : (DRPString.portLabel).toList[i]? = some c') (hc : c' ≠ c) :
    ∀ f : Fin 4, ¬ R5SeedRootedNative.portP (FrozenFrames.label f x) := by
  intro f hport
  obtain ⟨k, hk⟩ := hport
  rw [R5StarOrientationResidueGate.port_eq k] at hk
  have hxl : i < x.toList.length := by
    by_contra hlt
    rw [List.getElem?_eq_none (by omega)] at hx
    cases hx
  have hpl : i < DRPString.portLabel.toList.length := by
    by_contra hlt
    rw [List.getElem?_eq_none (by omega)] at hp
    cases hp
  have hl : (FrozenFrames.label f x).toList[i]? = some c := by
    rw [FrozenFrames.label, String.toList_append,
      List.getElem?_append_left (by rwa [String.length_toList]), hx]
  have hr : (FrozenFrames.label k DRPString.portLabel).toList[i]? = some c' := by
    rw [FrozenFrames.label, String.toList_append,
      List.getElem?_append_left (by rwa [String.length_toList]), hp]
  rw [hk] at hl
  rw [hr] at hl
  exact hc (Option.some.inj hl)

/-! ### Station stems -/

theorem pfx_bi (j : Pass) (p b : Bool) :
    ("c43-r1-north[north17[base,bi" : String).toList <+:
      (R5TdnStructJ.spellN j p b R5Lift1J.LL.bi).toList := by
  dsimp only [R5TdnStructJ.spellN, R5TdnStructJ.spellBase, TdnStructuralStation.localLab,
    TdnStructuralStation.baseLab, TdnStructuralStation.rawLab, TdnStructuralCore.northBase]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Q6ESourceLabels.prefix_append_str | (closed_goal; decide))

theorem pfx_store (j : Pass) (p b : Bool) (e : LiftLft1R5Spelling.StoreEdge) :
    ("c43-r1-north[north17[base,store" : String).toList <+:
      (R5TdnStructJ.spellN j p b (R5Lift1J.LL.store e)).toList := by
  dsimp only [R5TdnStructJ.spellN, R5TdnStructJ.spellBase, TdnStructuralStation.transitionLab,
    TdnStructuralStation.baseLab, TdnStructuralStation.rawLab, TdnStructuralCore.northBase]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Q6ESourceLabels.prefix_append_str | (closed_goal; decide))

theorem pfx_np (j : Pass) (p b : Bool) (k : Nat) :
    ("c43-r1-north[north17[base,np" : String).toList <+:
      (R5TdnStructJ.spellN j p b (R5Lift1J.LL.northPath k)).toList := by
  dsimp only [R5TdnStructJ.spellN, R5TdnStructJ.spellBase, TdnStructuralStation.transitionLab,
    TdnStructuralStation.baseLab, TdnStructuralStation.rawLab, TdnStructuralCore.northBase]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Q6ESourceLabels.prefix_append_str | (closed_goal; decide))

theorem pfx_jog (j : Pass) (p b : Bool) (e : Fin 2) :
    ("c43-r1-north[north17[base,even-jog" : String).toList <+:
      (R5TdnStructJ.spellN j p b (R5Lift1J.LL.evenJog e)).toList := by
  dsimp only [R5TdnStructJ.spellN, R5TdnStructJ.spellBase, TdnStructuralStation.transitionLab,
    TdnStructuralStation.baseLab, TdnStructuralStation.rawLab, TdnStructuralCore.northBase]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Q6ESourceLabels.prefix_append_str | (closed_goal; decide))

theorem pfx_drop (j : Pass) (p b : Bool) (e : Fin 2) :
    ("c43-r1-north[north17[base,even-drop" : String).toList <+:
      (R5TdnStructJ.spellN j p b (R5Lift1J.LL.evenDrop e)).toList := by
  dsimp only [R5TdnStructJ.spellN, R5TdnStructJ.spellBase, TdnStructuralStation.transitionLab,
    TdnStructuralStation.baseLab, TdnStructuralStation.rawLab, TdnStructuralCore.northBase]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Q6ESourceLabels.prefix_append_str | (closed_goal; decide))

theorem pfx_repair (j : Pass) (p b : Bool) (k : Nat) :
    ("c43-r1-north[north17[base,odd-repair" : String).toList <+:
      (R5TdnStructJ.spellN j p b (R5Lift1J.LL.oddRepair k)).toList := by
  dsimp only [R5TdnStructJ.spellN, R5TdnStructJ.spellBase, TdnStructuralStation.transitionLab,
    TdnStructuralStation.baseLab, TdnStructuralStation.rawLab, TdnStructuralCore.northBase]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Q6ESourceLabels.prefix_append_str | (closed_goal; decide))

theorem pfx_return (j : Pass) (p b : Bool) (k : Nat) :
    ("c43-r1-north[north17[base,return" : String).toList <+:
      (R5TdnStructJ.spellN j p b (R5Lift1J.LL.returnPath k)).toList := by
  dsimp only [R5TdnStructJ.spellN, R5TdnStructJ.spellBase, TdnStructuralStation.transitionLab,
    TdnStructuralStation.baseLab, TdnStructuralStation.rawLab, TdnStructuralCore.northBase]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Q6ESourceLabels.prefix_append_str | (closed_goal; decide))

theorem pfx_bridge (j : Pass) (p b : Bool) (k : Fin 2) (o : Bool) :
    ("c43-r1-north[north17[bridge" : String).toList <+:
      (R5TdnStructJ.spellN j p b (R5Lift1J.LL.bridge k o)).toList := by
  dsimp only [R5TdnStructJ.spellN, R5TdnStructJ.spellBase, TdnStructuralStation.bridgeLab]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Q6ESourceLabels.prefix_append_str | (closed_goal; decide))

theorem pfx_guide_in (j : Pass) (p b : Bool) :
    ("c43-r1-g" : String).toList <+:
      (R5TdnStructJ.spellN j p b
        (R5Lift1J.LL.guide Tile.Section4.U4.LiftLft1R5Spelling.GuidePort.entrance)).toList := by
  dsimp only [R5TdnStructJ.spellN, R5TdnStructJ.spellBase, TdnStructuralCore.guideIn]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Q6ESourceLabels.prefix_append_str | (closed_goal; decide))

theorem pfx_guide_edge (j : Pass) (p b : Bool) (i : Fin 62) :
    ("c43-r1-e" : String).toList <+:
      (R5TdnStructJ.spellN j p b
        (R5Lift1J.LL.guide (Tile.Section4.U4.LiftLft1R5Spelling.GuidePort.edge i))).toList := by
  dsimp only [R5TdnStructJ.spellN, R5TdnStructJ.spellBase, TdnStructuralCore.guideEdge]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Q6ESourceLabels.prefix_append_str | (closed_goal; decide))

theorem pfx_guide_fork (j : Pass) (p b : Bool) :
    ("c43-r1-g" : String).toList <+:
      (R5TdnStructJ.spellN j p b
        (R5Lift1J.LL.guide Tile.Section4.U4.LiftLft1R5Spelling.GuidePort.fork)).toList := by
  dsimp only [R5TdnStructJ.spellN, R5TdnStructJ.spellBase, TdnStructuralCore.guideFork]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Q6ESourceLabels.prefix_append_str | (closed_goal; decide))

theorem pfx_shearN (j : Pass) (p b : Bool) (l : R5Lift1J.LL) (k : Nat) :
    ("c43-r1-s" : String).toList <+:
      (R5TdnStructJ.spellN j p b (R5Lift1J.LL.shear l k)).toList := by
  dsimp only [R5TdnStructJ.spellN, TdnStructuralCore.shearSpelling]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Q6ESourceLabels.prefix_append_str | (closed_goal; decide))

/-! ### The separating character of each station label -/

theorem spellN_bi_sep (j : Pass) (p b : Bool) :
    ∀ f : Fin 4, ¬ R5SeedRootedNative.portP
      (FrozenFrames.label f (R5TdnStructJ.spellN j p b R5Lift1J.LL.bi)) :=
  not_portP_of_char (char_of_prefix (i := 26) (c := 'b') (pfx_bi j p b) (by decide) (by decide))
    portLabel_char26 (by decide)

theorem spellN_store_sep (j : Pass) (p b : Bool) (e : LiftLft1R5Spelling.StoreEdge) :
    ∀ f : Fin 4, ¬ R5SeedRootedNative.portP
      (FrozenFrames.label f (R5TdnStructJ.spellN j p b (R5Lift1J.LL.store e))) :=
  not_portP_of_char (char_of_prefix (i := 26) (c := 's') (pfx_store j p b e) (by decide) (by decide))
    portLabel_char26 (by decide)

theorem spellN_np_sep (j : Pass) (p b : Bool) (k : Nat) :
    ∀ f : Fin 4, ¬ R5SeedRootedNative.portP
      (FrozenFrames.label f (R5TdnStructJ.spellN j p b (R5Lift1J.LL.northPath k))) :=
  not_portP_of_char (char_of_prefix (i := 26) (c := 'n') (pfx_np j p b k) (by decide) (by decide))
    portLabel_char26 (by decide)

theorem spellN_jog_sep (j : Pass) (p b : Bool) (e : Fin 2) :
    ∀ f : Fin 4, ¬ R5SeedRootedNative.portP
      (FrozenFrames.label f (R5TdnStructJ.spellN j p b (R5Lift1J.LL.evenJog e))) :=
  not_portP_of_char (char_of_prefix (i := 26) (c := 'e') (pfx_jog j p b e) (by decide) (by decide))
    portLabel_char26 (by decide)

theorem spellN_drop_sep (j : Pass) (p b : Bool) (e : Fin 2) :
    ∀ f : Fin 4, ¬ R5SeedRootedNative.portP
      (FrozenFrames.label f (R5TdnStructJ.spellN j p b (R5Lift1J.LL.evenDrop e))) :=
  not_portP_of_char (char_of_prefix (i := 26) (c := 'e') (pfx_drop j p b e) (by decide) (by decide))
    portLabel_char26 (by decide)

theorem spellN_repair_sep (j : Pass) (p b : Bool) (k : Nat) :
    ∀ f : Fin 4, ¬ R5SeedRootedNative.portP
      (FrozenFrames.label f (R5TdnStructJ.spellN j p b (R5Lift1J.LL.oddRepair k))) :=
  not_portP_of_char (char_of_prefix (i := 26) (c := 'o') (pfx_repair j p b k) (by decide) (by decide))
    portLabel_char26 (by decide)

theorem spellN_return_sep (j : Pass) (p b : Bool) (k : Nat) :
    ∀ f : Fin 4, ¬ R5SeedRootedNative.portP
      (FrozenFrames.label f (R5TdnStructJ.spellN j p b (R5Lift1J.LL.returnPath k))) :=
  not_portP_of_char (char_of_prefix (i := 26) (c := 'r') (pfx_return j p b k) (by decide) (by decide))
    portLabel_char26 (by decide)

theorem spellN_bridge_sep (j : Pass) (p b : Bool) (k : Fin 2) (o : Bool) :
    ∀ f : Fin 4, ¬ R5SeedRootedNative.portP
      (FrozenFrames.label f (R5TdnStructJ.spellN j p b (R5Lift1J.LL.bridge k o))) :=
  not_portP_of_char (char_of_prefix (i := 26) (c := 'e') (pfx_bridge j p b k o) (by decide) (by decide))
    portLabel_char26 (by decide)

theorem spellN_guide_in_sep (j : Pass) (p b : Bool) :
    ∀ f : Fin 4, ¬ R5SeedRootedNative.portP
      (FrozenFrames.label f (R5TdnStructJ.spellN j p b
        (R5Lift1J.LL.guide Tile.Section4.U4.LiftLft1R5Spelling.GuidePort.entrance))) :=
  not_portP_of_char (char_of_prefix (i := 7) (c := 'g') (pfx_guide_in j p b) (by decide) (by decide))
    portLabel_char7 (by decide)

theorem spellN_guide_edge_sep (j : Pass) (p b : Bool) (i : Fin 62) :
    ∀ f : Fin 4, ¬ R5SeedRootedNative.portP
      (FrozenFrames.label f (R5TdnStructJ.spellN j p b
        (R5Lift1J.LL.guide (Tile.Section4.U4.LiftLft1R5Spelling.GuidePort.edge i)))) :=
  not_portP_of_char (char_of_prefix (i := 7) (c := 'e') (pfx_guide_edge j p b i) (by decide) (by decide))
    portLabel_char7 (by decide)

theorem spellN_guide_fork_sep (j : Pass) (p b : Bool) :
    ∀ f : Fin 4, ¬ R5SeedRootedNative.portP
      (FrozenFrames.label f (R5TdnStructJ.spellN j p b
        (R5Lift1J.LL.guide Tile.Section4.U4.LiftLft1R5Spelling.GuidePort.fork))) :=
  not_portP_of_char (char_of_prefix (i := 7) (c := 'g') (pfx_guide_fork j p b) (by decide) (by decide))
    portLabel_char7 (by decide)

theorem spellN_shear_sep (j : Pass) (p b : Bool) (l : R5Lift1J.LL) (k : Nat) :
    ∀ f : Fin 4, ¬ R5SeedRootedNative.portP
      (FrozenFrames.label f (R5TdnStructJ.spellN j p b (R5Lift1J.LL.shear l k))) :=
  not_portP_of_char (char_of_prefix (i := 7) (c := 's') (pfx_shearN j p b l k) (by decide) (by decide))
    portLabel_char7 (by decide)

/-- **No station input label is a seed port label.** -/
theorem spellN_sep (j : Pass) (p b : Bool) (en : R5Lift1J.Ent) (hen : en ∈ R5TdnStructJ.entsN p b)
    (hz : en.ind = Tile.Checker.TreeStock.zp) (f : Fin 4) :
    ¬ R5SeedRootedNative.portP
      (FrozenFrames.label f (R5TdnStructJ.spellN j p b (R5Lift1J.inLab en))) := by
  by_cases hp : R5Lift1J.isPriv (R5Lift1J.inLab en) = true
  · cases h : R5Lift1J.inLab en with
    | store e => exact spellN_store_sep j p b e f
    | northPath k => exact spellN_np_sep j p b k f
    | evenJog e => exact spellN_jog_sep j p b e f
    | evenDrop e => exact spellN_drop_sep j p b e f
    | oddRepair k => exact spellN_repair_sep j p b k f
    | returnPath k => exact spellN_return_sep j p b k f
    | bridge k o => exact spellN_bridge_sep j p b k o f
    | shear l k => exact spellN_shear_sep j p b l k f
    | missing =>
        exact not_portP_of_char (x := R5TdnStructJ.spellN j p b R5Lift1J.LL.missing)
          (i := 0) (c := '<') (by
            have hmiss : R5TdnStructJ.spellN j p b R5Lift1J.LL.missing = "<missing-crossing>" := rfl
            rw [hmiss]; decide) portLabel_char0 (by decide) f
    | lo nxt n => rw [h] at hp; exact absurd hp (by simp [R5Lift1J.isPriv])
    | ln e => rw [h] at hp; exact absurd hp (by simp [R5Lift1J.isPriv])
    | bi => rw [h] at hp; exact absurd hp (by simp [R5Lift1J.isPriv])
    | cp => rw [h] at hp; exact absurd hp (by simp [R5Lift1J.isPriv])
    | branch v => rw [h] at hp; exact absurd hp (by simp [R5Lift1J.isPriv])
    | q v => rw [h] at hp; exact absurd hp (by simp [R5Lift1J.isPriv])
    | d v => rw [h] at hp; exact absurd hp (by simp [R5Lift1J.isPriv])
    | sa v => rw [h] at hp; exact absurd hp (by simp [R5Lift1J.isPriv])
    | guide g => rw [h] at hp; exact absurd hp (by simp [R5Lift1J.isPriv])
    | reset => rw [h] at hp; exact absurd hp (by simp [R5Lift1J.isPriv])
  · have hnp : R5Lift1J.isPriv (R5Lift1J.inLab en) = false := by
      cases h : R5Lift1J.isPriv (R5Lift1J.inLab en) <;> simp_all
    have hind := entry_ind j p b en hen hnp
    rw [hz] at hind
    cases h : R5Lift1J.inLab en with
    | bi => exact spellN_bi_sep j p b f
    | guide g =>
        cases g with
        | entrance => exact spellN_guide_in_sep j p b f
        | edge i => exact spellN_guide_edge_sep j p b i f
        | fork => exact spellN_guide_fork_sep j p b f
    | lo nxt n => rw [h, R5Lift1J.dirF] at hind; split_ifs at hind <;> exact absurd hind (by decide)
    | ln e => rw [h, R5Lift1J.dirF] at hind; exact absurd hind (by decide)
    | cp => rw [h, R5Lift1J.dirF] at hind; exact absurd hind (by decide)
    | branch v => rw [h, R5Lift1J.dirF] at hind; split_ifs at hind <;> exact absurd hind (by decide)
    | q v => rw [h, R5Lift1J.dirF] at hind; exact absurd hind (by decide)
    | d v => rw [h, R5Lift1J.dirF] at hind; split_ifs at hind <;> exact absurd hind (by decide)
    | sa v => rw [h, R5Lift1J.dirF] at hind; exact absurd hind (by decide)
    | reset => rw [h, R5Lift1J.dirF] at hind; exact absurd hind (by decide)
    | store e => rw [h] at hnp; exact absurd hnp (by simp [R5Lift1J.isPriv])
    | northPath k => rw [h] at hnp; exact absurd hnp (by simp [R5Lift1J.isPriv])
    | evenJog e => rw [h] at hnp; exact absurd hnp (by simp [R5Lift1J.isPriv])
    | evenDrop e => rw [h] at hnp; exact absurd hnp (by simp [R5Lift1J.isPriv])
    | oddRepair k => rw [h] at hnp; exact absurd hnp (by simp [R5Lift1J.isPriv])
    | returnPath k => rw [h] at hnp; exact absurd hnp (by simp [R5Lift1J.isPriv])
    | bridge k o => rw [h] at hnp; exact absurd hnp (by simp [R5Lift1J.isPriv])
    | shear l k => rw [h] at hnp; exact absurd hnp (by simp [R5Lift1J.isPriv])
    | missing => rw [h] at hnp; exact absurd hnp (by simp [R5Lift1J.isPriv])

/-! ### Route stems -/

theorem pfx_edge (j : Pass) (p : Bool) (i : Nat) :
    ("c43-r1-e" : String).toList <+:
      (R5TdnRouteJ.spellT j p (R5Lift1RouteJ.LR.tailEdge i)).toList := by
  dsimp only [R5TdnRouteJ.spellT, TdnStructuralRoute.tailEdge, TdnStructuralRoute.routeLabel,
    TdnStructuralRoute.keyed]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Q6ESourceLabels.prefix_append_str | (closed_goal; decide))

theorem pfx_edgeL (j : Pass) (p : Bool) (f : Bool) (i : Nat) :
    ("c43-r1-e" : String).toList <+:
      (R5TdnRouteJ.spellT j p (R5Lift1RouteJ.LR.lowerEdge f i)).toList := by
  dsimp only [R5TdnRouteJ.spellT, TdnStructuralRoute.lowerEdge, TdnStructuralRoute.routeLabel,
    TdnStructuralRoute.keyed]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Q6ESourceLabels.prefix_append_str | (closed_goal; decide))

theorem pfx_edgeW (j : Pass) (p : Bool) (i : Nat) :
    ("c43-r1-e" : String).toList <+:
      (R5TdnRouteJ.spellT j p (R5Lift1RouteJ.LR.westEdge i)).toList := by
  dsimp only [R5TdnRouteJ.spellT, TdnStructuralRoute.westEdge, TdnStructuralRoute.routeLabel,
    TdnStructuralRoute.keyed]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Q6ESourceLabels.prefix_append_str | (closed_goal; decide))

theorem pfx_edgeH (j : Pass) (p : Bool) (i : Nat) :
    ("c43-r1-e" : String).toList <+:
      (R5TdnRouteJ.spellT j p (R5Lift1RouteJ.LR.headEdge i)).toList := by
  dsimp only [R5TdnRouteJ.spellT, TdnStructuralRoute.headEdge, TdnStructuralRoute.routeLabel,
    TdnStructuralRoute.keyed]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Q6ESourceLabels.prefix_append_str | (closed_goal; decide))

theorem pfx_tailFork (j : Pass) (p : Bool) :
    ("c43-r1-r" : String).toList <+:
      (R5TdnRouteJ.spellT j p R5Lift1RouteJ.LR.tailFork).toList := by
  dsimp only [R5TdnRouteJ.spellT, TdnStructuralRoute.tailFork, TdnStructuralRoute.routeLabel,
    TdnStructuralRoute.keyed]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Q6ESourceLabels.prefix_append_str | (closed_goal; decide))

theorem pfx_lowerStart (j : Pass) (p : Bool) (f : Bool) :
    ("c43-r1-r" : String).toList <+:
      (R5TdnRouteJ.spellT j p (R5Lift1RouteJ.LR.lowerStart f)).toList := by
  dsimp only [R5TdnRouteJ.spellT, TdnStructuralRoute.lowerStart, TdnStructuralRoute.routeLabel,
    TdnStructuralRoute.keyed]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Q6ESourceLabels.prefix_append_str | (closed_goal; decide))

theorem pfx_westIn (j : Pass) (p : Bool) :
    ("c43-r1-r" : String).toList <+:
      (R5TdnRouteJ.spellT j p R5Lift1RouteJ.LR.westIn).toList := by
  dsimp only [R5TdnRouteJ.spellT, TdnStructuralRoute.westIn, TdnStructuralRoute.routeLabel,
    TdnStructuralRoute.keyed]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Q6ESourceLabels.prefix_append_str | (closed_goal; decide))

theorem pfx_westArrive (j : Pass) (p : Bool) :
    ("c43-r1-r" : String).toList <+:
      (R5TdnRouteJ.spellT j p R5Lift1RouteJ.LR.westArrive).toList := by
  dsimp only [R5TdnRouteJ.spellT, TdnStructuralRoute.westArrive, TdnStructuralRoute.routeLabel,
    TdnStructuralRoute.keyed]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Q6ESourceLabels.prefix_append_str | (closed_goal; decide))

theorem pfx_upperStart (j : Pass) (p : Bool) :
    ("c43-r1-r" : String).toList <+:
      (R5TdnRouteJ.spellT j p R5Lift1RouteJ.LR.upperStart).toList := by
  dsimp only [R5TdnRouteJ.spellT, TdnStructuralRoute.upperStart, TdnStructuralRoute.routeLabel,
    TdnStructuralRoute.keyed]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Q6ESourceLabels.prefix_append_str | (closed_goal; decide))

theorem pfx_resetT (j : Pass) (p : Bool) :
    ("c43-r1-r" : String).toList <+:
      (R5TdnRouteJ.spellT j p R5Lift1RouteJ.LR.resetStart).toList := by
  dsimp only [R5TdnRouteJ.spellT, TdnStructuralCore.resetStart]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Q6ESourceLabels.prefix_append_str | (closed_goal; decide))

theorem pfx_shearT (j : Pass) (p : Bool) (l : R5Lift1RouteJ.LR) (k : Nat) :
    ("c43-r1-s" : String).toList <+:
      (R5TdnRouteJ.spellT j p (R5Lift1RouteJ.LR.shear l k)).toList := by
  dsimp only [R5TdnRouteJ.spellT, TdnStructuralCore.shearSpelling]
  try simp only [← String.append_assoc, String.reduceAppend]
  repeat (first | apply Q6ESourceLabels.prefix_append_str | (closed_goal; decide))

/-- No actual route entry sits at the launch stand-in's cell. -/
theorem actualE_cellOK :
    (R5StarTdnRouteReceiving.actualE.map R5TdnRouteJ.EntR.c).all
      (fun q => decide (q ≠ (-1, 18, -6))) = true := by
  decide +kernel

theorem actualE_cell_ne {en : R5TdnRouteJ.EntR}
    (hen : en ∈ R5StarTdnRouteReceiving.actualE) : en.c ≠ (-1, 18, -6) :=
  of_decide_eq_true (List.all_eq_true.mp actualE_cellOK en.c (List.mem_map_of_mem hen))

/-- **No actual route input label is a seed port label.** -/
theorem spellT_sep (j : Pass) (p : Bool) (en : R5TdnRouteJ.EntR)
    (hen : en ∈ R5StarTdnRouteReceiving.actualE) (f : Fin 4) :
    ¬ R5SeedRootedNative.portP
      (FrozenFrames.label f (R5TdnRouteJ.spellT j p (R5TdnRouteJ.inLabR en))) := by
  have hlaunch : R5TdnRouteJ.inLabR en ≠ R5Lift1RouteJ.LR.launch := by
    intro h
    have hlu : R5TdnRouteJ.inLabR R5TdnRouteJ.luE = R5Lift1RouteJ.LR.launch := rfl
    have hmem : en ∈ R5TdnRouteJ.allE := R5StarTdnRouteReceiving.actual_all en hen
    have := R5StarTdnRouteOrient.inLabR_inj hmem R5TdnRouteJ.luE_mem (h.trans hlu.symm)
    have hc := congrArg R5TdnRouteJ.EntR.c this
    have hcell : R5TdnRouteJ.luE.c = (-1, 18, -6) := rfl
    rw [hcell] at hc
    exact actualE_cell_ne (en := en) hen hc
  cases h : R5TdnRouteJ.inLabR en with
  | tailEdge i => exact not_portP_of_char (x := R5TdnRouteJ.spellT j p (R5Lift1RouteJ.LR.tailEdge i)) (char_of_prefix (i := 7) (c := 'e') (pfx_edge j p i) (by decide) (by decide)) portLabel_char7 (by decide) f
  | lowerEdge g i => exact not_portP_of_char (x := R5TdnRouteJ.spellT j p (R5Lift1RouteJ.LR.lowerEdge g i)) (char_of_prefix (i := 7) (c := 'e') (pfx_edgeL j p g i) (by decide) (by decide)) portLabel_char7 (by decide) f
  | westEdge i => exact not_portP_of_char (x := R5TdnRouteJ.spellT j p (R5Lift1RouteJ.LR.westEdge i)) (char_of_prefix (i := 7) (c := 'e') (pfx_edgeW j p i) (by decide) (by decide)) portLabel_char7 (by decide) f
  | headEdge i => exact not_portP_of_char (x := R5TdnRouteJ.spellT j p (R5Lift1RouteJ.LR.headEdge i)) (char_of_prefix (i := 7) (c := 'e') (pfx_edgeH j p i) (by decide) (by decide)) portLabel_char7 (by decide) f
  | tailFork => exact not_portP_of_char (x := R5TdnRouteJ.spellT j p R5Lift1RouteJ.LR.tailFork) (char_of_prefix (i := 7) (c := 'r') (pfx_tailFork j p) (by decide) (by decide)) portLabel_char7 (by decide) f
  | lowerStart g => exact not_portP_of_char (x := R5TdnRouteJ.spellT j p (R5Lift1RouteJ.LR.lowerStart g)) (char_of_prefix (i := 7) (c := 'r') (pfx_lowerStart j p g) (by decide) (by decide)) portLabel_char7 (by decide) f
  | westIn => exact not_portP_of_char (x := R5TdnRouteJ.spellT j p R5Lift1RouteJ.LR.westIn) (char_of_prefix (i := 7) (c := 'r') (pfx_westIn j p) (by decide) (by decide)) portLabel_char7 (by decide) f
  | westArrive => exact not_portP_of_char (x := R5TdnRouteJ.spellT j p R5Lift1RouteJ.LR.westArrive) (char_of_prefix (i := 7) (c := 'r') (pfx_westArrive j p) (by decide) (by decide)) portLabel_char7 (by decide) f
  | upperStart => exact not_portP_of_char (x := R5TdnRouteJ.spellT j p R5Lift1RouteJ.LR.upperStart) (char_of_prefix (i := 7) (c := 'r') (pfx_upperStart j p) (by decide) (by decide)) portLabel_char7 (by decide) f
  | resetStart => exact not_portP_of_char (x := R5TdnRouteJ.spellT j p R5Lift1RouteJ.LR.resetStart) (char_of_prefix (i := 7) (c := 'r') (pfx_resetT j p) (by decide) (by decide)) portLabel_char7 (by decide) f
  | shear l k => exact not_portP_of_char (x := R5TdnRouteJ.spellT j p (R5Lift1RouteJ.LR.shear l k)) (char_of_prefix (i := 7) (c := 's') (pfx_shearT j p l k) (by decide) (by decide)) portLabel_char7 (by decide) f
  | launch => exact absurd h hlaunch
  | missing =>
      have hs := R5StarTdnRouteOrient.inLab_shallow en (R5StarTdnRouteReceiving.actual_all en hen)
      rw [h] at hs
      exact absurd hs (by simp [R5SpellFaithful.Shallow])

/-! ### The `zp` fibre of a frame turn -/

theorem rot_symm_zp (f : Fin 4) :
    (FrameAction.dirPerm (QT.rhoPow f.val)).symm Tile.Checker.TreeStock.zp =
      Tile.Checker.TreeStock.zp := by
  conv_lhs => rw [← rot_zp f, R5StarTrvStationOrient.rot]
  exact Equiv.symm_apply_apply _ _

theorem rot_zp_fibre (f : Fin 4) {d : Direction 3}
    (h : R5StarTrvStationOrient.rot f d = Tile.Checker.TreeStock.zp) :
    d = Tile.Checker.TreeStock.zp := by
  have h' := congrArg (FrameAction.dirPerm (QT.rhoPow f.val)).symm h
  rwa [R5StarTrvStationOrient.rot, Equiv.symm_apply_apply, rot_symm_zp] at h'

/-- **No block source has a seed port label on its input face.** -/
theorem hinOK : ∀ s : Src, ¬ R5StarOrientationCone.PortFace (tileRaw s) (input s)
  | .station f j p b en hen hmem => by
      rintro ⟨hz, l, hl, hport⟩
      have hrot : R5StarTrvStationOrient.rot f en.ind = Tile.Checker.TreeStock.zp := by
        rw [← input_station f j p b en hen hmem]
        exact hz
      have hzp : en.ind = Tile.Checker.TreeStock.zp := rot_zp_fibre f hrot
      have hface : FrozenFrames.tile f (R5StarTdnStationOrient.strTile j p b en)
          (R5StarTrvStationOrient.rot f en.ind) =
          some (FrozenFrames.label f (R5TdnStructJ.spellN j p b (R5Lift1J.inLab en))) :=
        R5StarTdnStationRegistration.NativeReceiver.station_input j p b en hen f
      have hl' : FrozenFrames.tile f (R5StarTdnStationOrient.strTile j p b en)
          (R5StarTrvStationOrient.rot f en.ind) = some l := by
        rw [hrot]
        exact hl
      have hlab : l = FrozenFrames.label f (R5TdnStructJ.spellN j p b (R5Lift1J.inLab en)) :=
        (Option.some.inj (hface.symm.trans hl')).symm
      rw [hlab] at hport
      exact spellN_sep j p b en hen hzp f hport
  | .route f j p en hen hmem => by
      rintro ⟨hz, l, hl, hport⟩
      have hrot : R5StarTrvStationOrient.rot f en.ind = Tile.Checker.TreeStock.zp := by
        rw [← input_route f j p en hen hmem]
        exact hz
      have hin : (en.t en.ind).isSome = true :=
        (R5TdnRouteJ.faces_all en (R5StarTdnRouteReceiving.actual_all en hen)).1
      have hface : tileRaw (.route f j p en hen hmem) (R5StarTrvStationOrient.rot f en.ind) =
          some (FrozenFrames.label f (R5TdnRouteJ.spellT j p (R5TdnRouteJ.inLabR en))) := by
        rw [tileRaw_route, frozen_face]
        simp only [R5StarTdnRouteOrient.rTile, R5Lift1J.relabel, R5TdnRouteJ.inFaceR en hin]
        rfl
      have hl' : tileRaw (.route f j p en hen hmem) (R5StarTrvStationOrient.rot f en.ind) =
          some l := by
        rw [hrot]
        exact hl
      have hlab' : l = FrozenFrames.label f (R5TdnRouteJ.spellT j p (R5TdnRouteJ.inLabR en)) :=
        (Option.some.inj (hface.symm.trans hl')).symm
      rw [hlab'] at hport
      exact spellT_sep j p en hen f hport

end Tile.Section4.Round3.R5StarOrientationTdn

#check @Tile.Section4.Round3.R5StarOrientationTdn.tileRaw
#check @Tile.Section4.Round3.R5StarOrientationTdn.input
#check @Tile.Section4.Round3.R5StarOrientationTdn.frozen_face
#check @Tile.Section4.Round3.R5StarOrientationTdn.frozen_isSome
#check @Tile.Section4.Round3.R5StarOrientationTdn.rot_opp
#check @Tile.Section4.Round3.R5StarOrientationTdn.rot_zm
#check @Tile.Section4.Round3.R5StarOrientationTdn.rot_zp
#check @Tile.Section4.Round3.R5StarOrientationTdn.hin
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.hin
#check @Tile.Section4.Round3.R5StarOrientationTdn.star_mem
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.star_mem
#check @Tile.Section4.Round3.R5StarOrientationTdn.tile_mem
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.tile_mem
#check @Tile.Section4.Round3.R5StarOrientationTdn.tile
#check @Tile.Section4.Round3.R5StarOrientationTdn.FormulaEntry
#check @Tile.Section4.Round3.R5StarOrientationTdn.tag_canon_priv
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.tag_canon_priv
#check @Tile.Section4.Round3.R5StarOrientationTdn.tag_canon_nonpriv
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.tag_canon_nonpriv
#check @Tile.Section4.Round3.R5StarOrientationTdn.tag_canon_lo3
#check @Tile.Section4.Round3.R5StarOrientationTdn.priv_spell_ne_lo3
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.priv_spell_ne_lo3
#check @Tile.Section4.Round3.R5StarOrientationTdn.Case
#check @Tile.Section4.Round3.R5StarOrientationTdn.mem_allE_iff
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.mem_allE_iff
#check @Tile.Section4.Round3.R5StarOrientationTdn.launch_label
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.launch_label
#check @Tile.Section4.Round3.R5StarOrientationTdn.q6serLaunch_label
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.q6serLaunch_label
#check @Tile.Section4.Round3.R5StarOrientationTdn.readerTileL_lu_zm
#check @Tile.Section4.Round3.R5StarOrientationTdn.readerTileL_lu_xp
#check @Tile.Section4.Round3.R5StarOrientationTdn.readerTileL_lu_other
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.readerTileL_lu_other
#check @Tile.Section4.Round3.R5StarOrientationTdn.lu_entry
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.lu_entry
#check @Tile.Section4.Round3.R5StarOrientationTdn.q6serLaunch_ne_probe_launch
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.q6serLaunch_ne_probe_launch
#check @Tile.Section4.Round3.R5StarOrientationTdn.route_case
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.route_case
#check @Tile.Section4.Round3.R5StarOrientationTdn.lo_level_bound
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.lo_level_bound
#check @Tile.Section4.Round3.R5StarOrientationTdn.key
#check @Tile.Section4.Round3.R5StarOrientationTdn.isGuide
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.isPriv_key
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.spellN_key
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.spellN_bit
#check @Tile.Section4.Round3.R5StarOrientationTdn.present
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.present_spec
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.stationFacesOK_true
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.entry_mech
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.guideInDir_outgoing
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.tag_guide
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.entry_ind
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.inLab_of_spell_guide
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.guide_entry
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.dirF_key
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.isPriv_of_key_eq
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.spellN_eq_lo3
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.tag_lo
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.tag_reset
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.fork_entry
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.reset_entry
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.station_child_src
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.station_mech_child
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.station_lu_child
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.guide_port_entry
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.station_guide_child
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.station_reset_child
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.station_case
#check @Tile.Section4.Round3.R5StarOrientationTdn.case
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.case
#check @Tile.Section4.Round3.R5StarOrientationTdn.hinOK
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.hinOK
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.char_of_prefix
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.not_portP_of_char
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.portLabel_char26
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.pfx_bi
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.pfx_store
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.pfx_bridge
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.pfx_guide_in
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.pfx_shearN
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.pfx_edge
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.pfx_resetT
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.pfx_shearT
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.spellN_bi_sep
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.spellN_sep
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.spellT_sep
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.actualE_cell_ne
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.rot_zp_fibre

#check @Tile.Section4.Round3.R5StarOrientationTdn.even_head_launch_receiver
#print axioms Tile.Section4.Round3.R5StarOrientationTdn.even_head_launch_receiver
#check @Tile.Section4.Round3.R5StarOrientationTdn.case

-- Omit this namespace only from Lean 4.33's optional theorem-suggestion index;
-- its exporter exceeds the default recursion depth. All proof terms remain checked.
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "R5StarOrientationTdn"


