/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Orientation block, row 21: the F TRAVEL component
`Tile.Construction.Travel.TrvFamily.trvFamily` (stations + eleven keyed return routes + reset tail).

Sources are the three kinds of `trvFamily` tiles
(`Tile.Construction.Travel.TrvComponentOrient.mem_trv_cases`), each framed by
`Tile.Construction.Frames.Frozen.tile f` and retained in the installed stock U*:

* `.station`: the annotated station entries `strTile p s b en` of the context `(p, s, b)`;
* `.role`: the keyed-route role tiles `roleTile p k r`;
* `.tail`: the reset-tail heads `tail0Tile p k`.

`input` is the receiving face of the entry / role / head, framed.  `Case` is the `ConeLaw`
clause: the input, a TRV source child, or one of the named external children (the DELAY first
LU, the TDM first station, the TDN first LO3 reader).

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/
import Tile.Construction.Orientation.Cone
import Tile.Construction.Travel.TrvStationRegistration
import Tile.Construction.Travel.TrvRouteAdmitted
import Tile.Construction.Orientation.Tdn
import Tile.Construction.Orientation.Tdm
import Tile.Construction.Passes.Delay.StemClash

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

namespace Tile.Construction.Orientation.Trv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Travel.TrvControl (State written step finalKey initial)
open Tile.Construction.Travel.TrvKey (Key)
open Tile.Construction.Family.SelectKeyedRoute (Port Role)
open Tile.Construction.Passes.Lift.Lift1J (Ent)
open Tile.Construction.Travel.J (GLab entsT tag dirG spellG)
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)
open Tile.Construction.Orientation.Projection (positive_faces)

abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-! ## 1. The sources -/

/-- The annotated-entry hypothesis of a station source: `en` is an entry of the context `(p, s, b)`.

This is a `Prop`-valued structure (not a `def`) on purpose.  Lean 4.33's
`LibrarySuggestions.SymbolFrequency` module export folds the type of every theorem of the module
(`foldRelevantConstants`), and for a *partially applied inductive constructor* it `whnf`s the
remaining argument types; a raw `t ∈ starInventory.stock` hypothesis overflows `maxRecDepth` there,
so the module write panics even though elaboration succeeded.  `whnf` stops at an inductive type,
so the wrapper keeps that fold cheap; the field `out` recovers the raw hypothesis.  The same
toolchain finding is recorded for row 20 in `CX/ds/OrientationDelay.REPORT.md`. -/
structure EnOk (p : Parity) (s : State) (b : Bool) (en : Ent) : Prop where
  /-- `en` is an entry of the context. -/
  out : en ∈ entsT p b (written s b)

/-- The retained-tile hypothesis of a source: the framed tile is in the installed star stock
(a structure, for the reason spelled out at `EnOk`). -/
structure StarOk (t : PhysicalTile 3 String) : Prop where
  /-- the framed tile is retained in the installed star stock. -/
  out : t ∈ starInventory.stock

/-- The block sources: the annotated station entries of every context `(p, s, b)`, the keyed
route roles, and the reset-tail heads, each framed and retained in U*. -/
inductive Src where
  | station (f : Fin 4) (p : Parity) (s : State) (b : Bool) (en : Ent)
      (hen : EnOk p s b en)
      (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
          (Tile.Construction.Travel.TrvStationOrient.strTile p s b en)))
  | role (f : Fin 4) (p : Parity) (k : Key) (r : Role)
      (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
          (Tile.Construction.Travel.TrvComponentOrient.roleTile p k r)))
  | tail (f : Fin 4) (p : Parity) (k : Key)
      (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
          (Tile.Construction.Travel.TrvComponentOrient.tail0Tile p k)))

/-- The physical tile of a source. -/
def tileRaw : Src → PhysicalTile 3 String
  | .station f p s b en _ _ => Tile.Construction.Frames.Frozen.tile f
                                  (Tile.Construction.Travel.TrvStationOrient.strTile p s b en)
  | .role f p k r _ => Tile.Construction.Frames.Frozen.tile f
                          (Tile.Construction.Travel.TrvComponentOrient.roleTile p k r)
  | .tail f p k _ => Tile.Construction.Frames.Frozen.tile f
                      (Tile.Construction.Travel.TrvComponentOrient.tail0Tile p k)

/-- The designated input face of a source: the framed receiving face. -/
def input : Src → Direction 3
  | .station f _ _ _ en _ _ => Tile.Construction.Travel.TrvStationOrient.rot f en.ind
  | .role f _ _ r _ => Tile.Construction.Travel.TrvStationOrient.rot f
                          (Tile.Construction.Travel.TrvComponentOrient.inR r)
  | .tail f _ _ _ => Tile.Construction.Travel.TrvStationOrient.rot f ym

theorem tileRaw_station (f : Fin 4) (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : EnOk p s b en)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvStationOrient.strTile p s b en))) :
    tileRaw (.station f p s b en hen hmem) =
      Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Travel.TrvStationOrient.strTile p s
          b en) := rfl

theorem tileRaw_role (f : Fin 4) (p : Parity) (k : Key) (r : Role)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvComponentOrient.roleTile p k r))) :
    tileRaw (.role f p k r hmem) =
      Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Travel.TrvComponentOrient.roleTile p
          k r) := rfl

theorem tileRaw_tail (f : Fin 4) (p : Parity) (k : Key)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvComponentOrient.tail0Tile p k))) :
    tileRaw (.tail f p k hmem) =
      Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Travel.TrvComponentOrient.tail0Tile
          p k) := rfl

theorem input_station (f : Fin 4) (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : EnOk p s b en)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvStationOrient.strTile p s b en))) :
    input (.station f p s b en hen hmem) = Tile.Construction.Travel.TrvStationOrient.rot f en.ind :=
        rfl

theorem input_role (f : Fin 4) (p : Parity) (k : Key) (r : Role)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvComponentOrient.roleTile p k r))) :
    input (.role f p k r hmem) = Tile.Construction.Travel.TrvStationOrient.rot f
        (Tile.Construction.Travel.TrvComponentOrient.inR r) :=
  rfl

theorem input_tail (f : Fin 4) (p : Parity) (k : Key)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvComponentOrient.tail0Tile p k))) :
    input (.tail f p k hmem) = Tile.Construction.Travel.TrvStationOrient.rot f ym := rfl

/-! ## 2. Framed faces -/

/-- A frame sends the source face `d` to the framed face `rot f d`, with the framed label. -/
theorem frozen_face (f : Fin 4) (T : PhysicalTile 3 String) (d : Direction 3) :
    Tile.Construction.Frames.Frozen.tile f T (Tile.Construction.Travel.TrvStationOrient.rot f d) =
      (T d).map (Tile.Construction.Frames.Frozen.label f) := by
  change Tile.Construction.Frames.Frozen.tile f T (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow f.val) d) = _
  rw [Tile.Construction.Frames.Frozen.tile_apply, Equiv.symm_apply_apply]

/-- Framing preserves nonblankness of a face. -/
theorem frozen_isSome (f : Fin 4) (T : PhysicalTile 3 String) (d : Direction 3) :
    (Tile.Construction.Frames.Frozen.tile f T (Tile.Construction.Travel.TrvStationOrient.rot f
        d)).isSome = (T d).isSome := by
  rw [frozen_face, Option.isSome_map]

/-- The frame rotation commutes with the opposite face. -/
theorem rot_opp (f : Fin 4) : ∀ x : Direction 3,
    (Tile.Construction.Travel.TrvStationOrient.rot f x).opposite =
        Tile.Construction.Travel.TrvStationOrient.rot f x.opposite := by
  fin_cases f <;> apply Tile.Checker.TreeStock.Stock.dir_cases <;> decide

/-- The frame rotation fixes the `z` faces. -/
theorem rot_zm (f : Fin 4) : Tile.Construction.Travel.TrvStationOrient.rot f zm = zm := by
  fin_cases f <;> rfl

/-- Recover the source face of a framed face. -/
theorem exists_unrot (f : Fin 4) (e : Direction 3) :
    ∃ d : Direction 3, e = Tile.Construction.Travel.TrvStationOrient.rot f d :=
  ⟨(Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow f.val)).symm
      e, by
    change e = Tile.Construction.Family.FrameAction.dirPerm
        (Tile.Construction.Native.QT.rhoPow f.val)
      ((Equiv.symm (Tile.Construction.Family.FrameAction.dirPerm
          (Tile.Construction.Native.QT.rhoPow f.val))) e)
    exact (Equiv.apply_symm_apply _ e).symm⟩

/-! ## 3. Inputs are nonblank, sources are U* and nonblank -/

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .station f p s b en hen _ => by
      rw [tileRaw_station, input_station, frozen_isSome]
      exact Tile.Construction.Travel.TrvStationOrient.in_some p s b en hen.out
  | .role f p k r _ => by
      rw [tileRaw_role, input_role, frozen_isSome,
          Tile.Construction.Travel.TrvComponentOrient.role_in p k r]
      rfl
  | .tail f p k _ => by
      rw [tileRaw_tail, input_tail, frozen_isSome,
          Tile.Construction.Travel.TrvComponentOrient.tail0_ym]
      rfl

theorem star_mem : ∀ s : Src, tileRaw s ∈ starInventory.stock
  | .station _ _ _ _ _ _ hmem => hmem.out
  | .role _ _ _ _ hmem => hmem.out
  | .tail _ _ _ hmem => hmem.out

theorem tile_mem (s : Src) : tileRaw s ∈ nonblankStock := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (hin s)
  rw [Tile.Construction.Orientation.Projection.mem_nonblankStock_iff]
  exact ⟨star_mem s, Tile.Construction.Orientation.Projection.nonblank_of_face _ _ _ hl⟩

/-- The certificate tile of a source. -/
def tile (s : Src) : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile :=
    ⟨tileRaw s, tile_mem s⟩

theorem tile_val (s : Src) : (tile s).val = tileRaw s := rfl

/-! ## 4. No source input carries a seed port label

Every input label of every kind carries the letter `V` (station entries by
`Tile.Construction.Travel.TrvStationRegistration.incoming_hasV`, keyed roles by the key name, reset
tails by the reset start), while the seed port label and every frame suffix do not. -/

theorem portLabel_noV : 'V' ∉ (Tile.Construction.Labels.DRPString.portLabel).toList := by decide

theorem suffix_noV (j : Fin 4) : 'V' ∉ (Tile.Construction.Frames.Frozen.suffix j).toList := by
  fin_cases j <;> decide

theorem label_noV {x : String} (h : 'V' ∉ x.toList) (j : Fin 4) :
    'V' ∉ (Tile.Construction.Frames.Frozen.label j x).toList := by
  unfold Tile.Construction.Frames.Frozen.label
  rw [String.toList_append, List.mem_append, not_or]
  exact ⟨h, suffix_noV j⟩

theorem label_hasV {x : String} (h : 'V' ∈ x.toList) (j : Fin 4) :
    'V' ∈ (Tile.Construction.Frames.Frozen.label j x).toList := by
  unfold Tile.Construction.Frames.Frozen.label
  rw [String.toList_append]
  exact List.mem_append_left _ h

/-- A seed port label never carries `V`. -/
theorem portP_noV {l : String} (h : Tile.Construction.Seed.RootedNative.portP l) : 'V' ∉
    l.toList := by
  obtain ⟨k, rfl⟩ := h
  rw [Tile.Construction.Orientation.ResidueGate.port_eq k]
  exact label_noV portLabel_noV k

theorem reset_hasV (p : Parity) (k : Key) :
    'V' ∈ (Tile.Construction.Travel.TrvRoute.resetStart p k).toList := by
  unfold Tile.Construction.Travel.TrvRoute.resetStart
  simp [Tile.Construction.Family.FReceivingCompat.trv_key_hasV k]

theorem port_hasV (p : Parity) (k : Key) (π : Port) (hπ : π ≠ .launch) :
    'V' ∈ (Tile.Construction.Travel.J.portSpell p k π).toList := by
  obtain ⟨base, hb⟩ := Tile.Construction.Travel.TrvLabelDir.port_keyed p k π hπ
  rw [hb]
  exact Tile.Construction.Family.FReceivingCompat.trv_keyed_hasV k base

/-- **No source input is a seed port face.** -/
theorem hinOK : ∀ s : Src, ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw s) (input s)
  | .station f p s b en hen hmem => by
      rintro ⟨hz, l, hl, hport⟩
      rw [← hz, tileRaw_station, input_station,
        Tile.Construction.Travel.TrvStationRegistration.framed_incoming_face p s b en hen.out f]
            at hl
      have hlab : l = Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Travel.J.spellG (tag p s b (Tile.Construction.Passes.Lift.Lift1J.inLab
              en))) := (Option.some.inj hl).symm
      refine portP_noV hport ?_
      rw [hlab]
      exact label_hasV (Tile.Construction.Travel.TrvStationRegistration.incoming_hasV p s b en
          hen.out) f
  | .role f p k r hmem => by
      rintro ⟨hz, l, hl, hport⟩
      rw [← hz, tileRaw_role, input_role, frozen_face,
        Tile.Construction.Travel.TrvComponentOrient.role_in p k r] at hl
      have hlab : l = Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Travel.J.portSpell p k
              (Tile.Construction.Travel.TrvComponentOrient.inPort r)) :=
        (Option.some.inj hl).symm
      refine portP_noV hport ?_
      rw [hlab]
      exact label_hasV
        (port_hasV p k _ (Tile.Construction.Travel.TrvStationInverse.inPort_ne_launch r)) f
  | .tail f p k hmem => by
      rintro ⟨hz, l, hl, hport⟩
      rw [← hz, tileRaw_tail, input_tail, frozen_face,
        Tile.Construction.Travel.TrvComponentOrient.tail0_ym] at hl
      have hlab : l = Tile.Construction.Frames.Frozen.label f
          (Tile.Construction.Travel.TrvRoute.resetStart p k) :=
        (Option.some.inj hl).symm
      refine portP_noV hport ?_
      rw [hlab]
      exact label_hasV (reset_hasV p k) f

/-! ## 5. The cone case -/

/-- The DELAY first reader of the mode `μ`: the exact `dlyRenderedTile` of the DELAY LU at the
header state, named as the row-20 boundary (the row-20 block's sources are the idle terminals,
the continuing tail forks and the TRAVEL LU, not this LU). -/
def DlyChild (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∃ (f : Fin 4) (μ : Tile.Construction.Passes.Delay.Control.Mode) (p : Parity),
    u = Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile f
      (Tile.Construction.Passes.Delay.Driver.luTile μ p
          Tile.Construction.Passes.Delay.Control.initial) ∧ e.opposite = zm

/-- The `ConeLaw` clause of one source. -/
def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨ (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨ DlyChild u e ∨
      (∃ s' : Tile.Construction.Orientation.Tdm.Src, Tile.Construction.Orientation.Tdm.tileRaw s' =
          u ∧
        e.opposite = Tile.Construction.Orientation.Tdm.input s') ∨
      (∃ s' : Tile.Construction.Orientation.Tdn.Src, Tile.Construction.Orientation.Tdn.tileRaw s' =
          u ∧
        e.opposite = Tile.Construction.Orientation.Tdn.input s')

/-! ## 6. The keyed-route roles -/

/-- **The role of a nonlaunch port**: its receiving role, with that port for input. -/
theorem recvR_of_port (π : Port) (hπ : π ≠ .launch) :
    ∃ r : Role, Tile.Construction.Passes.Out.BtermLiftJ.recvR π = .role r ∧
      Tile.Construction.Travel.TrvComponentOrient.inPort r = π := by
  cases π with
  | launch => exact absurd rfl hπ
  | tailEdge i => exact ⟨.tailRest i, rfl, rfl⟩
  | tailFork => exact ⟨.tailFork, rfl, rfl⟩
  | resetLower ph => exact ⟨.lower ph 0, rfl, by decide +revert⟩
  | lowerEdge ph i =>
      refine ⟨.lower ph i.succ, rfl, ?_⟩
      simp only [Tile.Construction.Travel.TrvComponentOrient.inPort, Fin.val_succ,
          Nat.add_one_ne_zero,
        dite_false]
      exact congrArg (Port.lowerEdge ph) (Fin.ext (by simp only [Fin.val_succ]; omega))
  | resetWestIn => exact ⟨.west 0, rfl, by decide +revert⟩
  | westEdge i =>
      refine ⟨.west i.succ, rfl, ?_⟩
      simp only [Tile.Construction.Travel.TrvComponentOrient.inPort, Fin.val_succ,
          Nat.add_one_ne_zero,
        dite_false]
      exact congrArg Port.westEdge (Fin.ext (by simp only [Fin.val_succ]; omega))
  | resetArrive => exact ⟨.middleFork, rfl, rfl⟩
  | resetUpper => exact ⟨.head 0, rfl, by decide +revert⟩
  | headEdge i =>
      refine ⟨.head i.succ, rfl, ?_⟩
      simp only [Tile.Construction.Travel.TrvComponentOrient.inPort, Fin.val_succ,
          Nat.add_one_ne_zero,
        dite_false]
      exact congrArg Port.headEdge (Fin.ext (by simp only [Fin.val_succ]; omega))

/-! ## 7. The entry-level spelling lemmas -/

/-- The LU entry's String tile is the source reader LU. -/
theorem strTile_lu (p : Parity) (s : State) (b : Bool) (en : Ent)
    (ht : en.t = Tile.Construction.Passes.Lift.Lift1J.readerTileL false
        Tile.Construction.Passes.Lift.Lft1Reader.Role.lu) :
    Tile.Construction.Travel.TrvStationOrient.strTile p s b en =
      Tile.Construction.Travel.TrvReader.readerTile p s b .lu := by
  rw [Tile.Construction.Travel.TrvStationOrient.strTile, ht,
      Tile.Construction.Travel.J.readerTile_eqT p s b .lu]
  rfl

theorem readerTileL_lu_zm :
    Tile.Construction.Passes.Lift.Lift1J.readerTileL false
        Tile.Construction.Passes.Lift.Lft1Reader.Role.lu zm =
      some (Tile.Construction.Passes.Lift.Lift1J.LL.lo false 3) := rfl

theorem readerTileL_lu_xp :
    Tile.Construction.Passes.Lift.Lift1J.readerTileL false
        Tile.Construction.Passes.Lift.Lft1Reader.Role.lu xp =
      some (Tile.Construction.Passes.Lift.Lift1J.LL.ln 0) := rfl

theorem readerTileL_lu_other (d : Direction 3) (h1 : d ≠ zm) (h2 : d ≠ xp) :
    Tile.Construction.Passes.Lift.Lift1J.readerTileL false
        Tile.Construction.Passes.Lift.Lft1Reader.Role.lu d = none := by
  simp only [Tile.Construction.Passes.Lift.Lift1J.readerTileL]
  rw [if_neg h1, if_neg h2]

/-- **The first station entry**: the LU receives `lo … 3` on `zm`. -/
theorem lu_entry (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b))
    (htile : en.t = Tile.Construction.Passes.Lift.Lift1J.readerTileL false
        Tile.Construction.Passes.Lift.Lft1Reader.Role.lu) :
    en.ind = zm ∧ Tile.Construction.Passes.Lift.Lift1J.inLab en =
        Tile.Construction.Passes.Lift.Lift1J.LL.lo false 3 := by
  have hface := Tile.Construction.Passes.Lift.Lift1J.inFace_some
      ((Tile.Construction.Travel.J.allShapesT p b (written s b)).ent en hen).1
  rw [htile] at hface
  have hdir := (Tile.Construction.Travel.J.recv_in p s b
      (Tile.Construction.Travel.J.allShapesT p b (written s b)) en hen).2
  by_cases hz : en.ind = zm
  · refine ⟨hz, ?_⟩
    rw [hz, readerTileL_lu_zm] at hface
    exact (Option.some.inj hface).symm
  · exfalso
    have hxp : en.ind = xp := by
      by_contra hx
      rw [readerTileL_lu_other en.ind hz hx] at hface
      exact absurd hface (by simp)
    have hinl : Tile.Construction.Passes.Lift.Lift1J.inLab en =
        Tile.Construction.Passes.Lift.Lift1J.LL.ln 0 := by
      rw [hxp, readerTileL_lu_xp] at hface
      exact (Option.some.inj hface).symm
    rw [hinl, hxp] at hdir
    have hd : Tile.Construction.Travel.J.dirG (Tile.Construction.Travel.J.tag p s b
        (Tile.Construction.Passes.Lift.Lift1J.LL.ln 0)) = xm :=
      Tile.Construction.Travel.J.dirG_tag_nonpriv p s b (step s b) _ rfl
    rw [hd] at hdir
    exact absurd hdir (by decide)

/-! ## 8. The hand-off children of the route launches -/

/-- The literal TDN launch `1` is the `lo … 3` of TDN pass 0. -/
theorem tdnLaunch_one (p : Parity) :
    Tile.Construction.Travel.TrvRoute.tdnLaunch p 1 =
      Tile.Construction.Passes.Tdn.Core.lo ⟨0, by decide⟩
          (Tile.Construction.Travel.TrvRoute.boolParity p) 3 := by
  cases p <;> decide

theorem tdnLaunch_four (p : Parity) :
    Tile.Construction.Travel.TrvRoute.tdnLaunch p 4 =
      Tile.Construction.Passes.Tdn.Core.lo ⟨3, by decide⟩
          (Tile.Construction.Travel.TrvRoute.boolParity p) 3 := by
  cases p <;> decide

theorem tdnLaunch_ten (p : Parity) :
    Tile.Construction.Travel.TrvRoute.tdnLaunch p 10 =
      Tile.Construction.Passes.Tdn.Core.lo ⟨9, by decide⟩
          (Tile.Construction.Travel.TrvRoute.boolParity p) 3 := by
  cases p <;> decide

/-- **The TRV hand-off child**: the next pass's reader LU is a source of this block. -/
theorem trv_lu_child (f : Fin 4) (p : Parity) (mu : Tile.Construction.Travel.TrvKey.Mode)
    (u : PhysicalTile 3 String) (hu : u ∈ starInventory.stock)
    (face : u zm = some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Travel.TrvRoute.trvLaunch p mu))) :
    ∃ s' : Src, tileRaw s' = u ∧ input s' = zm := by
  have htile := Tile.Construction.Travel.TrvRouteAdmitted.star_first_trv f p mu u hu face
  obtain ⟨en, hhead, -, ht⟩ := (Tile.Construction.Travel.J.allShapesT p false
      (written (initial mu) false)).head
  have hen : en ∈ entsT p false (written (initial mu) false) := List.mem_of_mem_head? hhead
  obtain ⟨hind, -⟩ := lu_entry p (initial mu) false en hen ht
  have hstr := strTile_lu p (initial mu) false en ht
  have hmem : Tile.Construction.Frames.Frozen.tile f
      (Tile.Construction.Travel.TrvStationOrient.strTile p (initial mu) false en) ∈
          starInventory.stock := by
    rw [hstr, ← htile]
    exact hu
  refine ⟨.station f p (initial mu) false en ⟨hen⟩ ⟨hmem⟩, ?_, ?_⟩
  · show Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Travel.TrvStationOrient.strTile p
      (initial mu) false en) = u
    rw [hstr]
    exact htile.symm
  · show Tile.Construction.Travel.TrvStationOrient.rot f en.ind = zm
    rw [hind, rot_zm]

/-- **The TDM hand-off child**: the TDM first station of the pass. -/
theorem tdm_launch_child (f : Fin 4) (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu p b : Bool)
    (u : PhysicalTile 3 String) (hu : u ∈ starInventory.stock)
    (face : u zm = some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Passes.Tdm.North.lo j mu p 3))) :
    ∃ s' : Tile.Construction.Orientation.Tdm.Src, Tile.Construction.Orientation.Tdm.tileRaw s' = u ∧
      Tile.Construction.Orientation.Tdm.input s' = zm := by
  obtain ⟨en, hhead, -, ht⟩ := (Tile.Construction.Passes.Tdn.StructJ.allShapesN p b).head
  have hen : en ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b := List.mem_of_mem_head? hhead
  obtain ⟨hind, -⟩ := Tile.Construction.Orientation.Tdn.lu_entry ⟨0, by decide⟩ p b en hen ht
  have hstr : Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p b en zm =
      some (Tile.Construction.Passes.Tdm.North.lo j mu p 3) := by
    show (en.t zm).map (Tile.Construction.Passes.Tdm.StationRef.spellM j mu p b) = _
    rw [ht]
    rfl
  have htile := Tile.Construction.Travel.TrvRouteAdmitted.star_first_tdm j mu p b en hen hind hstr f
      u hu face
  have hmem : Tile.Construction.Frames.Frozen.tile f
      (Tile.Construction.Passes.Tdm.StationRef.strTileM j mu p b en) ∈
      starInventory.stock := by
    rw [← htile]
    exact hu
  refine ⟨.station f j mu p b en hen hmem, htile.symm, ?_⟩
  show Tile.Construction.Travel.TrvStationOrient.rot f en.ind = zm
  rw [hind, rot_zm]

/-- **The TDN hand-off child**: the TDN first LO3 reader of the pass. -/
theorem tdn_launch_child (f : Fin 4) (j : Tile.Construction.Passes.Tdn.Core.Pass) (q : Bool)
    (u : PhysicalTile 3 String) (hu : u ∈ starInventory.stock)
    (face : u zm = some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Passes.Tdn.Core.lo j q 3))) :
    ∃ s' : Tile.Construction.Orientation.Tdn.Src, Tile.Construction.Orientation.Tdn.tileRaw s' = u ∧
      Tile.Construction.Orientation.Tdn.input s' = zm := by
  have htile := Tile.Construction.Travel.TrvRouteAdmitted.star_first_tdn j q f u hu face
  obtain ⟨en, hhead, -, ht⟩ := (Tile.Construction.Passes.Tdn.StructJ.allShapesN q false).head
  have hen : en ∈ Tile.Construction.Passes.Tdn.StructJ.entsN q false := List.mem_of_mem_head? hhead
  obtain ⟨hind, hinl⟩ := Tile.Construction.Orientation.Tdn.lu_entry j q false en hen ht
  have hstr : Tile.Construction.Passes.Tdn.StationOrient.strTile j q false en =
      Tile.Construction.Passes.Tdn.RouteReceiving.firstLO3 j q :=
    Tile.Construction.Passes.Tdn.StationRegistration.NativeReceiver.station_of_incoming_lo3 j q
        false en hen
      (by rw [hinl]; rfl)
  have hmem : Tile.Construction.Frames.Frozen.tile f
      (Tile.Construction.Passes.Tdn.StationOrient.strTile j q false en) ∈
      starInventory.stock := by
    rw [hstr, ← htile]
    exact hu
  refine ⟨.station f j q false en hen hmem, ?_, ?_⟩
  · show Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdn.StationOrient.strTile
      j q false en) = u
    rw [hstr]
    exact htile.symm
  · show Tile.Construction.Travel.TrvStationOrient.rot f en.ind = zm
    rw [hind, rot_zm]

/-- **The DELAY hand-off child**: the DELAY first reader of the mode, named exactly. -/
theorem dly_launch_child (f : Fin 4) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (mu : Tile.Construction.Passes.Delay.Control.Mode) (u : PhysicalTile 3 String)
    (hu : u ∈ starInventory.stock)
    (face : u zm = some (Tile.Construction.Frames.Frozen.label f
      (Tile.Construction.Passes.Delay.NorthSpelling.spell mu
        (.lo p Tile.Construction.Passes.Delay.Control.initial 3)))) :
    u = Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile f
      (Tile.Construction.Passes.Delay.Driver.luTile mu p
          Tile.Construction.Passes.Delay.Control.initial) :=
  Tile.Construction.Travel.TrvRouteAdmitted.star_first_dly f p mu u hu face

/-! ## 9. The role case -/

/-- **The `ConeLaw` clause of every keyed-route role**, all eleven launch keys. -/
theorem role_case (f : Fin 4) (p : Parity) (k : Key) (r : Role)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvComponentOrient.roleTile p k r))) :
    Case (.role f p k r hmem) := by
  intro u e hu hpos
  obtain ⟨d, rfl⟩ := exists_unrot f e
  by_cases hdi : d = Tile.Construction.Travel.TrvComponentOrient.inR r
  · exact Or.inl (by rw [hdi]; rfl)
  obtain ⟨L, hX, hY⟩ := positive_faces (tileRaw (.role f p k r hmem)) u
    (Tile.Construction.Travel.TrvStationOrient.rot f d) hpos
  rw [tileRaw_role, frozen_face] at hX
  obtain ⟨a, ha, hLa⟩ := Option.map_eq_some_iff.mp hX
  rw [rot_opp, ← hLa] at hY
  obtain ⟨π, hface, hπa⟩ := Option.map_eq_some_iff.mp ha
  rw [← hπa] at hY
  rcases Tile.Construction.Passes.Out.BtermLiftJ.face_spec (.role r) d π hface with ⟨hr, hd⟩ | hd
  · have heq : Tile.Construction.Passes.Out.BtermLiftJ.inDir π =
      Tile.Construction.Travel.TrvComponentOrient.inR r := by
      rw [Tile.Construction.Travel.TrvComponentOrient.recvR_inPort π r hr.symm]
      rfl
    exact absurd (hd.trans heq) hdi
  · rw [hd, Direction.opposite_opposite] at hY
    by_cases hπ : π = .launch
    · have hzm : u zm = some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Travel.TrvRoute.nextLaunch p k)) := by
        have h2 : u (Tile.Construction.Travel.TrvStationOrient.rot f zm) =
            some
                (Tile.Construction.Frames.Frozen.label f
                (Tile.Construction.Travel.TrvRoute.nextLaunch p k)) := by
          rw [hπ] at hY
          exact hY
        rwa [rot_zm] at h2
      have hgoal : ∀ s' : Src, tileRaw s' = u → input s' = zm →
          (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite = input s' := by
        intro s' _ hi
        rw [hi, rot_opp, hd, Direction.opposite_opposite, hπ]
        exact rot_zm f
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
      · obtain ⟨s', ht, hi⟩ := trv_lu_child f p.flip .D u hu (by
          rw [show Tile.Construction.Travel.TrvRoute.nextLaunch p .contD =
            Tile.Construction.Travel.TrvRoute.trvLaunch p.flip .D from rfl] at hzm
          exact hzm)
        exact Or.inr (Or.inl ⟨s', ht, hgoal s' ht hi⟩)
      · obtain ⟨s', ht, hi⟩ := trv_lu_child f p.flip .T u hu (by
          rw [show Tile.Construction.Travel.TrvRoute.nextLaunch p .contT =
            Tile.Construction.Travel.TrvRoute.trvLaunch p.flip .T from rfl] at hzm
          exact hzm)
        exact Or.inr (Or.inl ⟨s', ht, hgoal s' ht hi⟩)
      · obtain ⟨s', ht, hi⟩ := trv_lu_child f p.flip .D u hu (by
          rw [show Tile.Construction.Travel.TrvRoute.nextLaunch p .nextD =
            Tile.Construction.Travel.TrvRoute.trvLaunch p.flip .D from rfl] at hzm
          exact hzm)
        exact Or.inr (Or.inl ⟨s', ht, hgoal s' ht hi⟩)
      · obtain ⟨s', ht, hi⟩ := trv_lu_child f p.flip .T u hu (by
          rw [show Tile.Construction.Travel.TrvRoute.nextLaunch p .nextT =
            Tile.Construction.Travel.TrvRoute.trvLaunch p.flip .T from rfl] at hzm
          exact hzm)
        exact Or.inr (Or.inl ⟨s', ht, hgoal s' ht hi⟩)
      · have hface' : u zm = some (Tile.Construction.Frames.Frozen.label f
            (Tile.Construction.Passes.Delay.NorthSpelling.spell
              (Tile.Construction.Travel.TrvRoute.delayMode Tile.Construction.Travel.TrvKey.Mode.D)
              (.lo p.flip Tile.Construction.Passes.Delay.Control.initial 3))) := by
          rw [show Tile.Construction.Travel.TrvRoute.nextLaunch p .delayD =
            Tile.Construction.Travel.TrvRoute.delayLaunch p.flip
                Tile.Construction.Travel.TrvKey.Mode.D from rfl] at hzm
          exact hzm
        have hdly := dly_launch_child f p.flip _ u hu hface'
        refine Or.inr (Or.inr (Or.inl ⟨f, _, p.flip, hdly, ?_⟩))
        rw [rot_opp, hd, Direction.opposite_opposite, hπ]
        exact rot_zm f
      · have hface' : u zm = some (Tile.Construction.Frames.Frozen.label f
            (Tile.Construction.Passes.Delay.NorthSpelling.spell
              (Tile.Construction.Travel.TrvRoute.delayMode Tile.Construction.Travel.TrvKey.Mode.T)
              (.lo p.flip Tile.Construction.Passes.Delay.Control.initial 3))) := by
          rw [show Tile.Construction.Travel.TrvRoute.nextLaunch p .delayT =
            Tile.Construction.Travel.TrvRoute.delayLaunch p.flip
                Tile.Construction.Travel.TrvKey.Mode.T from rfl] at hzm
          exact hzm
        have hdly := dly_launch_child f p.flip _ u hu hface'
        refine Or.inr (Or.inr (Or.inl ⟨f, _, p.flip, hdly, ?_⟩))
        rw [rot_opp, hd, Direction.opposite_opposite, hπ]
        exact rot_zm f
      · have hface' : u zm = some (Tile.Construction.Frames.Frozen.label f
            (Tile.Construction.Passes.Tdm.North.lo ⟨0, by decide⟩
              (Tile.Construction.Travel.TrvRoute.tdmMode Tile.Construction.Travel.TrvKey.Mode.D)
              (Tile.Construction.Travel.TrvRoute.boolParity p.flip) 3)) := by
          rw [show Tile.Construction.Travel.TrvRoute.nextLaunch p .tdmD =
            Tile.Construction.Travel.TrvRoute.tdmLaunch p.flip
                Tile.Construction.Travel.TrvKey.Mode.D from rfl] at hzm
          exact hzm
        obtain ⟨s', ht, hi⟩ := tdm_launch_child f ⟨0, by decide⟩ _ _ false u hu hface'
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨s', ht, ?_⟩)))
        rw [hi, rot_opp, hd, Direction.opposite_opposite, hπ]
        exact rot_zm f
      · have hface' : u zm = some (Tile.Construction.Frames.Frozen.label f
            (Tile.Construction.Passes.Tdm.North.lo ⟨0, by decide⟩
              (Tile.Construction.Travel.TrvRoute.tdmMode Tile.Construction.Travel.TrvKey.Mode.T)
              (Tile.Construction.Travel.TrvRoute.boolParity p.flip) 3)) := by
          rw [show Tile.Construction.Travel.TrvRoute.nextLaunch p .tdmT =
            Tile.Construction.Travel.TrvRoute.tdmLaunch p.flip
                Tile.Construction.Travel.TrvKey.Mode.T from rfl] at hzm
          exact hzm
        obtain ⟨s', ht, hi⟩ := tdm_launch_child f ⟨0, by decide⟩ _ _ false u hu hface'
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨s', ht, ?_⟩)))
        rw [hi, rot_opp, hd, Direction.opposite_opposite, hπ]
        exact rot_zm f
      · have hface' : u zm = some (Tile.Construction.Frames.Frozen.label f
            (Tile.Construction.Passes.Tdn.Core.lo ⟨0, by decide⟩
              (Tile.Construction.Travel.TrvRoute.boolParity p.flip) 3)) := by
          rw [show Tile.Construction.Travel.TrvRoute.nextLaunch p .tdn0 =
            Tile.Construction.Travel.TrvRoute.tdnLaunch p.flip 1 from rfl,
            tdnLaunch_one p.flip] at hzm
          exact hzm
        obtain ⟨s', ht, hi⟩ := tdn_launch_child f ⟨0, by decide⟩ _ u hu hface'
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨s', ht, ?_⟩)))
        rw [hi, rot_opp, hd, Direction.opposite_opposite, hπ]
        exact rot_zm f
      · have hface' : u zm = some (Tile.Construction.Frames.Frozen.label f
            (Tile.Construction.Passes.Tdn.Core.lo ⟨3, by decide⟩
              (Tile.Construction.Travel.TrvRoute.boolParity p.flip) 3)) := by
          rw [show Tile.Construction.Travel.TrvRoute.nextLaunch p .tdn1 =
            Tile.Construction.Travel.TrvRoute.tdnLaunch p.flip 4 from rfl,
            tdnLaunch_four p.flip] at hzm
          exact hzm
        obtain ⟨s', ht, hi⟩ := tdn_launch_child f ⟨3, by decide⟩ _ u hu hface'
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨s', ht, ?_⟩)))
        rw [hi, rot_opp, hd, Direction.opposite_opposite, hπ]
        exact rot_zm f
      · have hface' : u zm = some (Tile.Construction.Frames.Frozen.label f
            (Tile.Construction.Passes.Tdn.Core.lo ⟨9, by decide⟩
              (Tile.Construction.Travel.TrvRoute.boolParity p.flip) 3)) := by
          rw [show Tile.Construction.Travel.TrvRoute.nextLaunch p .tdn3 =
            Tile.Construction.Travel.TrvRoute.tdnLaunch p.flip 10 from rfl,
            tdnLaunch_ten p.flip] at hzm
          exact hzm
        obtain ⟨s', ht, hi⟩ := tdn_launch_child f ⟨9, by decide⟩ _ u hu hface'
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨s', ht, ?_⟩)))
        rw [hi, rot_opp, hd, Direction.opposite_opposite, hπ]
        exact rot_zm f
    · obtain ⟨r', hr, hπr⟩ := recvR_of_port π hπ
      have hinR : Tile.Construction.Travel.TrvComponentOrient.inR r' =
          Tile.Construction.Passes.Out.BtermLiftJ.inDir π := by
        simp only [Tile.Construction.Travel.TrvComponentOrient.inR, hπr]
      have hface' : u (Tile.Construction.Travel.TrvStationOrient.rot f
          (Tile.Construction.Travel.TrvComponentOrient.inR r')) =
          some (Tile.Construction.Frames.Frozen.label f
            (Tile.Construction.Travel.J.portSpell p k
                (Tile.Construction.Travel.TrvComponentOrient.inPort r'))) := by
        rw [hinR, hπr]
        exact hY
      have htile := Tile.Construction.Travel.TrvRouteAdmitted.star_role p k r' u hu f hface'
      have hmem' : Tile.Construction.Frames.Frozen.tile f
          (Tile.Construction.Travel.TrvComponentOrient.roleTile p k r') ∈
          starInventory.stock := by
        rw [← htile]
        exact hu
      refine Or.inr (Or.inl ⟨.role f p k r' ⟨hmem'⟩, ?_, ?_⟩)
      · show Tile.Construction.Frames.Frozen.tile f
          (Tile.Construction.Travel.TrvComponentOrient.roleTile p k r') = u
        exact htile.symm
      · show (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
          Tile.Construction.Travel.TrvStationOrient.rot f
              (Tile.Construction.Travel.TrvComponentOrient.inR r')
        rw [hinR, rot_opp, hd, Direction.opposite_opposite]

/-! ## 10. The reset-tail heads -/

/-- The reset-tail head's receiving face. -/
theorem tail0_ym (p : Parity) (k : Key) :
    Tile.Construction.Travel.TrvComponentOrient.tail0Tile p k ym =
        some (Tile.Construction.Travel.TrvRoute.resetStart p k) := rfl

/-- The reset-tail head's producing face. -/
theorem tail0_zp (p : Parity) (k : Key) :
    Tile.Construction.Travel.TrvComponentOrient.tail0Tile p k zp =
        some (Tile.Construction.Travel.TrvRoute.tailEdge p k 0) := by
  simp only [Tile.Construction.Travel.TrvComponentOrient.tail0Tile,
      Tile.Construction.Passes.Lift.Lift1J.relabel, Tile.Construction.Travel.J.tail0RL]
  rw [if_neg (by decide : ¬ (zp = ym)), if_true]
  rfl

/-- No other face of the reset-tail head carries a label. -/
theorem tail0_other (p : Parity) (k : Key) (d : Direction 3) (h1 : d ≠ ym) (h2 : d ≠ zp) :
    Tile.Construction.Travel.TrvComponentOrient.tail0Tile p k d = none := by
  simp only [Tile.Construction.Travel.TrvComponentOrient.tail0Tile,
      Tile.Construction.Passes.Lift.Lift1J.relabel, Tile.Construction.Travel.J.tail0RL]
  rw [if_neg h1, if_neg h2]
  rfl

/-- The opposite of `zp` is `zm`. -/
theorem zp_opp : (zp : Direction 3).opposite = zm := by decide

/-- The first tail role's input face. -/
theorem inR_tailRest_zero :
    Tile.Construction.Travel.TrvComponentOrient.inR (.tailRest 0) = zm := by decide

/-- **The `ConeLaw` clause of every reset-tail head**: the tail's first role. -/
theorem tail_case (f : Fin 4) (p : Parity) (k : Key)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvComponentOrient.tail0Tile p k))) :
    Case (.tail f p k hmem) := by
  intro u e hu hpos
  obtain ⟨d, rfl⟩ := exists_unrot f e
  by_cases hdi : d = ym
  · exact Or.inl (by rw [hdi]; rfl)
  obtain ⟨L, hX, hY⟩ := positive_faces (tileRaw (.tail f p k hmem)) u
    (Tile.Construction.Travel.TrvStationOrient.rot f d) hpos
  rw [tileRaw_tail, frozen_face] at hX
  have hd : d = zp := by
    by_contra hz
    rw [tail0_other p k d hdi hz] at hX
    exact absurd hX (by simp)
  have hL : L = Tile.Construction.Frames.Frozen.label f
      (Tile.Construction.Travel.TrvRoute.tailEdge p k 0) := by
    have hsp : Tile.Construction.Travel.TrvComponentOrient.tail0Tile p k d =
        some (Tile.Construction.Travel.TrvRoute.tailEdge p k 0) := by
      rw [hd]
      exact tail0_zp p k
    rw [hsp, Option.map_some, Option.some.injEq] at hX
    exact hX.symm
  have hface : u (Tile.Construction.Travel.TrvStationOrient.rot f
      (Tile.Construction.Travel.TrvComponentOrient.inR (.tailRest 0))) =
      some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Travel.J.portSpell p k
            (Tile.Construction.Travel.TrvComponentOrient.inPort (.tailRest 0)))) := by
    show u (Tile.Construction.Travel.TrvStationOrient.rot f zm) =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.TrvRoute.tailEdge p k
          0))
    rw [rot_opp, hd, zp_opp, hL] at hY
    rw [rot_zm] at hY ⊢
    exact hY
  have htile := Tile.Construction.Travel.TrvRouteAdmitted.star_role p k (.tailRest 0) u hu f hface
  have hmem' : Tile.Construction.Frames.Frozen.tile f
      (Tile.Construction.Travel.TrvComponentOrient.roleTile p k (.tailRest 0)) ∈
      starInventory.stock := by
    rw [← htile]
    exact hu
  refine Or.inr (Or.inl ⟨.role f p k (.tailRest 0) ⟨hmem'⟩, ?_, ?_⟩)
  · show Tile.Construction.Frames.Frozen.tile f
      (Tile.Construction.Travel.TrvComponentOrient.roleTile p k (.tailRest 0)) = u
    exact htile.symm
  · show (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
      Tile.Construction.Travel.TrvStationOrient.rot f
          (Tile.Construction.Travel.TrvComponentOrient.inR (.tailRest 0))
    rw [rot_opp, hd, zp_opp, inR_tailRest_zero]

/-! ## 11. Station entries: the receiving entries of the formula labels

Each receiving entry is found by one kernel check over the eight fixed local stations
`entsT p b w`; no stock is enumerated and no `s` occurs in a check. -/

/-- Some entry of the local station has tile `t` and receives `l`. -/
def hasEnt (p : Parity) (b w : Bool) (t : PhysicalTile 3 Tile.Construction.Passes.Lift.Lift1J.LL)
    (l : Tile.Construction.Passes.Lift.Lift1J.LL) : Bool :=
  (entsT p b w).any fun n => Tile.Construction.Passes.Lift.Lift1J.tileEqB n.t t &&
      (Tile.Construction.Passes.Lift.Lift1J.inLab n == l)

theorem hasEnt_spec {p : Parity} {b w : Bool} {t :
                                                PhysicalTile 3
                                                Tile.Construction.Passes.Lift.Lift1J.LL}
    {l : Tile.Construction.Passes.Lift.Lift1J.LL}
    (h : hasEnt p b w t l = true) :
    ∃ n ∈ entsT p b w, n.t = t ∧ Tile.Construction.Passes.Lift.Lift1J.inLab n = l := by
  obtain ⟨n, hn, hb⟩ := List.any_eq_true.mp h
  rw [Bool.and_eq_true, beq_iff_eq] at hb
  exact ⟨n, hn, Tile.Construction.Travel.J.tileEqB_sound hb.1, hb.2⟩

theorem hasEnt_lu (p : Parity) (b w : Bool) :
    hasEnt p b w (Tile.Construction.Passes.Lift.Lift1J.readerTileL false
        Tile.Construction.Passes.Lift.Lft1Reader.Role.lu)
      (Tile.Construction.Passes.Lift.Lift1J.LL.lo false 3) = true := by
  cases p <;> cases b <;> cases w <;> decide +kernel

theorem hasEnt_ln0 (p : Parity) (b w : Bool) :
    hasEnt p b w (Tile.Construction.Passes.Lift.Lift1J.readerTileL false
        Tile.Construction.Passes.Lift.Lft1Reader.Role.ln)
      (Tile.Construction.Passes.Lift.Lift1J.LL.ln 0) = true := by
  cases p <;> cases b <;> cases w <;> decide +kernel

theorem hasEnt_pb (p : Parity) (b w : Bool) :
    hasEnt p b w (Tile.Construction.Passes.Lift.Lift1J.readerTileL false
        Tile.Construction.Passes.Lift.Lft1Reader.Role.pb)
      (Tile.Construction.Passes.Lift.Lift1J.LL.ln 1) = true := by
  cases p <;> cases b <;> cases w <;> decide +kernel

theorem hasEnt_bl (p : Parity) (b w : Bool) :
    hasEnt p b w (Tile.Construction.Passes.Lift.Lift1J.readerTileL false
        Tile.Construction.Passes.Lift.Lft1Reader.Role.bl)
      Tile.Construction.Passes.Lift.Lift1J.LL.bi = true := by
  cases p <;> cases b <;> cases w <;> decide +kernel

theorem hasEnt_en (p : Parity) (b w : Bool) :
    hasEnt p b w (Tile.Construction.Passes.Lift.Lift1J.readerTileL false
        Tile.Construction.Passes.Lift.Lft1Reader.Role.en)
      Tile.Construction.Passes.Lift.Lift1J.LL.cp = true := by
  cases p <;> cases b <;> cases w <;> decide +kernel

theorem hasEnt_branch (p : Parity) (v w : Bool) :
    hasEnt p v w (Tile.Construction.Passes.Lift.Lift1J.readerTileL v
        Tile.Construction.Passes.Lift.Lft1Reader.Role.branch)
      (Tile.Construction.Passes.Lift.Lift1J.LL.branch v) = true := by
  cases p <;> cases v <;> cases w <;> decide +kernel

theorem hasEnt_q (p : Parity) (v w : Bool) :
    hasEnt p v w (Tile.Construction.Passes.Lift.Lift1J.readerTileL v
        Tile.Construction.Passes.Lift.Lft1Reader.Role.branchBack)
      (Tile.Construction.Passes.Lift.Lift1J.LL.q v) = true := by
  cases p <;> cases v <;> cases w <;> decide +kernel

theorem hasEnt_d (p : Parity) (v w : Bool) :
    hasEnt p v w (Tile.Construction.Passes.Lift.Lift1J.readerTileL v
        Tile.Construction.Passes.Lift.Lft1Reader.Role.branchLow)
      (Tile.Construction.Passes.Lift.Lift1J.LL.d v) = true := by
  cases p <;> cases v <;> cases w <;> decide +kernel

theorem hasEnt_sa (p : Parity) (v w : Bool) :
    hasEnt p v w (Tile.Construction.Passes.Lift.Lift1J.startTileL p v)
        (Tile.Construction.Passes.Lift.Lift1J.LL.sa v) = true := by
  cases p <;> cases v <;> cases w <;> decide +kernel

theorem hasEnt_fork (p : Parity) (b w : Bool) :
    hasEnt p b w Tile.Construction.Passes.Lift.Lift1J.forkTileL
      (Tile.Construction.Passes.Lift.Lift1J.LL.guide
          Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort.fork) = true := by
  cases p <;> cases b <;> cases w <;> decide +kernel

theorem hasEnt_lo (p : Parity) (b w : Bool) (n : Nat)
    (hn : n < (Tile.Construction.Passes.Lift.Lift1J.loPieceL p).length) :
    hasEnt p b w ((Tile.Construction.Passes.Lift.Lift1J.loPieceL p)[n]'hn).2
        (Tile.Construction.Passes.Lift.Lift1J.LL.lo true n) = true := by
  cases p
  · have h3 : n < 3 := by
      have h := hn
      rw [show (Tile.Construction.Passes.Lift.Lift1J.loPieceL .even).length = 3 from rfl] at h
      exact h
    interval_cases n <;> decide +revert
  · have h1 : n < 1 := by
      have h := hn
      rw [show (Tile.Construction.Passes.Lift.Lift1J.loPieceL .odd).length = 1 from rfl] at h
      exact h
    interval_cases n <;> decide +revert

/-! ## 12. Faces, levels, receiving directions -/

/-- The receiving face of a non-private station label is its formula face. -/
theorem entry_ind (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b))
    (hp : Tile.Construction.Passes.Lift.Lift1J.isPriv (Tile.Construction.Passes.Lift.Lift1J.inLab
        en) = false) :
    en.ind = Tile.Construction.Passes.Lift.Lift1J.dirF
        (Tile.Construction.Passes.Lift.Lift1J.inLab en) := by
  have h := (Tile.Construction.Travel.J.recv_in p s b
      (Tile.Construction.Travel.J.allShapesT p b (written s b)) en hen).2
  rw [Tile.Construction.Travel.J.tag, Tile.Construction.Travel.J.dirG_tag_nonpriv p s b (step s b) _
      hp] at h
  exact h.symm

/-- The level of a `lo` face label is either the LU hand-off `3` or a LO-tail index. -/
def loLevelOK (p : Parity) (b w : Bool) : Bool :=
  (entsT p b w).all fun en => Tile.Construction.Passes.Out.BtermLiftJ.dirs.all fun e =>
    match en.t e with
    | some (Tile.Construction.Passes.Lift.Lift1J.LL.lo _ n) =>
        decide (n = 3) || decide (n < (Tile.Construction.Passes.Lift.Lift1J.loPieceL p).length)
    | _ => true

theorem loLevelOK_true (p : Parity) (b w : Bool) : loLevelOK p b w = true := by
  cases p <;> cases b <;> cases w <;> decide +kernel

theorem lo_level_bound (p : Parity) (b w : Bool) (en : Ent) (hen : en ∈ entsT p b w)
    (e : Direction 3) (nxt : Bool) (n : Nat)
    (h : en.t e = some (Tile.Construction.Passes.Lift.Lift1J.LL.lo nxt n)) :
    n = 3 ∨ n < (Tile.Construction.Passes.Lift.Lift1J.loPieceL p).length := by
  have h1 := List.all_eq_true.mp (loLevelOK_true p b w) en hen
  have h2 := List.all_eq_true.mp h1 e (Tile.Construction.Passes.Out.BtermLiftJ.mem_dirs e)
  rw [h] at h2
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
  exact h2

/-! ## 13. The station child from an explicit receiving entry -/

/-- **The formula child**: an explicit receiving entry `n` of the context `(p, s₂, b₂)` whose
label spells the produced label determines the partner by the whole-star `star_station`.  The
receiving context may differ from the producing one in the state and in the stored bit (the
`.lo true 3` hand-off and the bit-flipped branch readers use that). -/
theorem station_child (f : Fin 4) (p : Parity) (s₁ s₂ : State) (b₁ b₂ : Bool) (en : Ent)
    (hen : en ∈ entsT p b₁ (written s₁ b₁)) (d : Direction 3)
        (l : Tile.Construction.Passes.Lift.Lift1J.LL)
    (hl : en.t d = some l) (hdn : d = (Tile.Construction.Passes.Lift.Lift1J.dirF l).opposite)
    (hp : Tile.Construction.Passes.Lift.Lift1J.isPriv l = false)
    (n : Ent) (hn : n ∈ entsT p b₂ (written s₂ b₂))
    (hnp : Tile.Construction.Passes.Lift.Lift1J.isPriv
        (Tile.Construction.Passes.Lift.Lift1J.inLab n) = false)
    (hdir : Tile.Construction.Passes.Lift.Lift1J.dirF (Tile.Construction.Passes.Lift.Lift1J.inLab
        n) = Tile.Construction.Passes.Lift.Lift1J.dirF l)
    (hspell : Tile.Construction.Travel.J.spellT p s₂ b₂
        (Tile.Construction.Passes.Lift.Lift1J.inLab n) = Tile.Construction.Travel.J.spellT p s₁ b₁
        l)
    {u : PhysicalTile 3 String} (hu : u ∈ starInventory.stock)
    (hY : u (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.J.spellT p s₁ b₁
          l))) :
    ∃ z : Src, tileRaw z = u ∧ (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
        input z := by
  have hnd : n.ind = Tile.Construction.Passes.Lift.Lift1J.dirF l := by
    rw [entry_ind p s₂ b₂ n hn hnp, hdir]
  have hd' : (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
      Tile.Construction.Travel.TrvStationOrient.rot f n.ind := by
    rw [rot_opp, hdn, Direction.opposite_opposite, hnd]
  have hface : u (Tile.Construction.Travel.TrvStationOrient.rot f n.ind) =
      Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Travel.TrvStationOrient.strTile p s₂
          b₂ n)
        (Tile.Construction.Travel.TrvStationOrient.rot f n.ind) := by
    rw [Tile.Construction.Travel.TrvStationRegistration.framed_incoming_face p s₂ b₂ n hn f,
      Tile.Construction.Travel.J.spellG_tag, hspell, ← hd']
    exact hY
  have htile := Tile.Construction.Travel.TrvStationRegistration.star_station p s₂ b₂ n hn u hu f
      hface
  have hmem' : Tile.Construction.Frames.Frozen.tile f
      (Tile.Construction.Travel.TrvStationOrient.strTile p s₂ b₂ n) ∈
      starInventory.stock := by
    rw [← htile]
    exact hu
  refine ⟨.station f p s₂ b₂ n ⟨hn⟩ ⟨hmem'⟩, ?_, ?_⟩
  · show Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Travel.TrvStationOrient.strTile p
      s₂ b₂ n) = u
    exact htile.symm
  · show (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
      Tile.Construction.Travel.TrvStationOrient.rot f n.ind
    exact hd'

/-! ## 14. Formula entries: the guide ports

The 63 guide pieces are direct `guidePieceL` elements of the station.  The entry of piece `i`
receives `.guide (incoming i)` on its incoming path face; the other labelled face of the piece
(the outgoing port) is ruled out because an entry's receiving face is the formula face of its
label and consecutive guide points do not reverse. -/

open Tile.Construction.Passes.Fan.StructuralGuide (thisPoint prevPoint nextPoint toward
  guide_next_is_successor guide_adjacent_opposite)
open Tile.Construction.Passes.Lift.Lft1Guide (incoming outgoing)

/-- The receiving face of a guide edge port is the face looking along the previous step. -/
theorem guideInDir_outgoing (i : Fin 63) (hi : i.val + 1 < 63) :
    Tile.Construction.Passes.Lift.Lift1J.guideInDir (outgoing i) =
        toward (nextPoint i) (thisPoint i) := by
  have hout : outgoing i =
      Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort.edge ⟨i.val, by omega⟩ := by
    simp [outgoing, hi]
  rw [hout]
  obtain ⟨hnext, hprev⟩ := guide_next_is_successor i hi
  simp only [Tile.Construction.Passes.Lift.Lift1J.guideInDir, ← hnext, ← hprev]

/-- The last guide piece does not face the fork tile's `xm` input. -/
theorem guide_last_toward :
    toward (thisPoint (⟨62, by decide⟩ : Fin 63)) (nextPoint (⟨62, by decide⟩ : Fin 63)) ≠
      Tile.Checker.TreeStock.xm := by
  decide +kernel

/-- **The guide entry of index `i`**: the piece `i` of `guidePieceL` receives its incoming port.
Uniform in `i`; no guide piece is enumerated. -/
theorem guide_entry (p : Parity) (s : State) (b : Bool) (i : Fin 63) :
    ∃ n ∈ entsT p b (written s b),
      Tile.Construction.Passes.Lift.Lift1J.inLab n = Tile.Construction.Passes.Lift.Lift1J.LL.guide
          (incoming i) := by
  have hm : (pos (thisPoint i).1 (thisPoint i).2.1 (thisPoint i).2.2,
      Tile.Construction.Passes.Lift.Lift1J.guideTileL i) ∈
          Tile.Construction.Passes.Lift.Lift1J.stationPieceL p b (written s b) :=
    List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
  rw [← Tile.Construction.Travel.J.entsT_map] at hm
  obtain ⟨en, hen, hmap⟩ := List.mem_map.mp hm
  have ht : en.t = Tile.Construction.Passes.Lift.Lift1J.guideTileL i := congrArg Prod.snd hmap
  refine ⟨en, hen, ?_⟩
  have hpt : Tile.Construction.Passes.Lift.Lift1J.guideTileL i en.ind =
      some (Tile.Construction.Passes.Lift.Lift1J.inLab en) := by
    have hface := Tile.Construction.Passes.Lift.Lift1J.inFace_some
        ((Tile.Construction.Travel.J.allShapesT p b (written s b)).ent en hen).1
    rwa [ht] at hface
  by_cases hin : en.ind = toward (thisPoint i) (prevPoint i)
  · have hval : Tile.Construction.Passes.Lift.Lift1J.guideTileL i en.ind =
      some (Tile.Construction.Passes.Lift.Lift1J.LL.guide (incoming i)) := by
      simp [Tile.Construction.Passes.Lift.Lift1J.guideTileL, hin]
    rw [hval] at hpt
    exact (Option.some.inj hpt).symm
  · by_cases hout : en.ind = toward (thisPoint i) (nextPoint i)
    · have hne : toward (thisPoint i) (nextPoint i) ≠ toward (thisPoint i) (prevPoint i) := by
        intro h
        exact hin (hout.trans h)
      have hval : Tile.Construction.Passes.Lift.Lift1J.guideTileL i en.ind =
          some (Tile.Construction.Passes.Lift.Lift1J.LL.guide (outgoing i)) := by
        simp [Tile.Construction.Passes.Lift.Lift1J.guideTileL, hout, hne]
      rw [hval, Option.some.injEq] at hpt
      have hind := entry_ind p s b en hen (by rw [← hpt]; rfl)
      rw [← hpt, hout] at hind
      simp only [Tile.Construction.Passes.Lift.Lift1J.dirF] at hind
      by_cases hi : i.val + 1 < 63
      · rw [guideInDir_outgoing i hi] at hind
        have hopp := guide_adjacent_opposite i hi
        rw [hind] at hopp
        exact absurd hopp (Direction.opposite_ne_self _)
      · have hout' : outgoing i = Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort.fork := by
          simp [outgoing, hi]
        rw [hout'] at hind
        simp only [Tile.Construction.Passes.Lift.Lift1J.guideInDir] at hind
        have hval2 : i.val = 62 := by omega
        have h62 : i = (⟨62, by decide⟩ : Fin 63) := Fin.ext (by simpa using hval2)
        rw [h62] at hind
        exact absurd hind guide_last_toward
    · rw [show Tile.Construction.Passes.Lift.Lift1J.guideTileL i en.ind = none from by
        simp [Tile.Construction.Passes.Lift.Lift1J.guideTileL, hin, hout]] at hpt
      cases hpt

/-- Every guide port except the fork is the incoming port of a guide piece. -/
theorem guide_port_entry (p : Parity) (s : State) (b : Bool)
    (g : Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort)
    (hg : g ≠ Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort.fork) :
    ∃ n ∈ entsT p b (written s b), Tile.Construction.Passes.Lift.Lift1J.inLab n =
        Tile.Construction.Passes.Lift.Lift1J.LL.guide g := by
  cases g with
  | entrance => simpa [incoming] using guide_entry p s b 0
  | edge k =>
      obtain ⟨n, hn, h⟩ := guide_entry p s b ⟨k.val + 1, by omega⟩
      refine ⟨n, hn, ?_⟩
      rw [h]
      have hin : incoming ⟨k.val + 1, by omega⟩ =
          Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort.edge k := by
        simp only [incoming, Fin.val_mk]
        rw [if_neg (by omega : ¬ (k.val + 1 = 0))]
        exact congrArg _ (Fin.ext (by simp only [Fin.val_mk]; omega))
      rw [hin]
  | fork => exact absurd rfl hg

/-! ## 15. The two reset hand-offs

The fork's `yp` face carries `resetStartSpell p (step s b)`.  If the successor state has a live
final key `k`, that spelling *is* the keyed route's reset start and the whole-star `star_reset`
identifies the route tail head.  Otherwise the token is dormant and no whole-stock tile receives
it on `ym` (`dormant_no_receiver`, §16). -/

open Tile.Construction.Travel.TrvSpelling (resetStartSpell resetTokenSpell paritySpell)

/-- The fork's reset spelling is the reset-start spelling of the successor state. -/
theorem spellT_reset (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.J.spellT p s b Tile.Construction.Passes.Lift.Lift1J.LL.reset =
        resetStartSpell p (step s b) := by
  rw [← Tile.Construction.Travel.J.spellG_tag p s b Tile.Construction.Passes.Lift.Lift1J.LL.reset]
  rfl

/-- The fork's reset label in a live successor state is the keyed route's reset start. -/
theorem reset_spell_live (p : Parity) (s : State) (b : Bool) (k : Key)
    (hk : finalKey (step s b) = some (.live k)) :
    Tile.Construction.Travel.J.spellT p s b Tile.Construction.Passes.Lift.Lift1J.LL.reset =
        Tile.Construction.Travel.TrvRoute.resetStart p k := by
  rw [spellT_reset]
  exact Tile.Construction.Travel.J.final_reset_spellT p (step s b) k
      (by simp [Tile.Construction.Travel.J.liveKey, hk])

/-- The live reset child: the keyed route's tail head. -/
theorem reset_child_live (f : Fin 4) (p : Parity) (s : State) (b : Bool) (k : Key)
    (hk : finalKey (step s b) = some (.live k)) (d : Direction 3)
    (hdn : d = (Tile.Construction.Passes.Lift.Lift1J.dirF
        Tile.Construction.Passes.Lift.Lift1J.LL.reset).opposite)
    {u : PhysicalTile 3 String} (hu : u ∈ starInventory.stock)
    (hY : u (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.J.spellT p s b
          Tile.Construction.Passes.Lift.Lift1J.LL.reset))) :
    ∃ z : Src, tileRaw z = u ∧ (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
        input z := by
  have hdym : (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
      Tile.Construction.Travel.TrvStationOrient.rot f ym := by
    rw [rot_opp, hdn, Direction.opposite_opposite]
    rfl
  have hface : u (Tile.Construction.Travel.TrvStationOrient.rot f ym) =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.TrvRoute.resetStart p
          k)) := by
    rw [← hdym, hY, reset_spell_live p s b k hk]
  have htile := Tile.Construction.Travel.TrvStationRegistration.ResetReceiver.star_reset p k u hu f
      hface
  have hmem' : Tile.Construction.Frames.Frozen.tile f
      (Tile.Construction.Travel.TrvComponentOrient.tail0Tile p k) ∈
      starInventory.stock := by
    rw [← htile]
    exact hu
  refine ⟨.tail f p k ⟨hmem'⟩, ?_, ?_⟩
  · show Tile.Construction.Frames.Frozen.tile f
      (Tile.Construction.Travel.TrvComponentOrient.tail0Tile p k) = u
    exact htile.symm
  · show (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
      Tile.Construction.Travel.TrvStationOrient.rot f ym
    exact hdym

/-- A face label that is a `.lo false m` at a level other than the hand-off `3` does not occur. -/
def loFalseOK (p : Parity) (b w : Bool) : Bool :=
  (entsT p b w).all fun en => Tile.Construction.Passes.Out.BtermLiftJ.dirs.all fun e =>
    match en.t e with
    | some (Tile.Construction.Passes.Lift.Lift1J.LL.lo false m) => decide (m = 3)
    | _ => true

theorem loFalseOK_true (p : Parity) (b w : Bool) : loFalseOK p b w = true := by
  cases p <;> cases b <;> cases w <;> decide +kernel

theorem lo_false_level (p : Parity) (b w : Bool) (en : Ent) (hen : en ∈ entsT p b w)
    (e : Direction 3) (m : Nat) (h : en.t e = some (Tile.Construction.Passes.Lift.Lift1J.LL.lo false
        m)) : m = 3 := by
  have h1 := List.all_eq_true.mp (loFalseOK_true p b w) en hen
  have h2 := List.all_eq_true.mp h1 e (Tile.Construction.Passes.Out.BtermLiftJ.mem_dirs e)
  rw [h] at h2
  simpa using h2

/-! ## 16. The station case -/

/-- The mechanical formula child: the receiving entry found by one kernel check. -/
theorem station_child_has (f : Fin 4) (p : Parity) (s₁ s₂ : State) (b₁ b₂ : Bool) (en : Ent)
    (hen : en ∈ entsT p b₁ (written s₁ b₁)) (d : Direction 3)
        (l : Tile.Construction.Passes.Lift.Lift1J.LL)
    (hl : en.t d = some l) (hdn : d = (Tile.Construction.Passes.Lift.Lift1J.dirF l).opposite)
    (hp : Tile.Construction.Passes.Lift.Lift1J.isPriv l = false)
        (tile : PhysicalTile 3 Tile.Construction.Passes.Lift.Lift1J.LL)
        (l₂ : Tile.Construction.Passes.Lift.Lift1J.LL)
    (hE : hasEnt p b₂ (written s₂ b₂) tile l₂ = true) (hp₂ :
        Tile.Construction.Passes.Lift.Lift1J.isPriv l₂ = false)
    (hd₂ : Tile.Construction.Passes.Lift.Lift1J.dirF l₂ =
        Tile.Construction.Passes.Lift.Lift1J.dirF l)
    (hspell : Tile.Construction.Travel.J.spellT p s₂ b₂ l₂ =
        Tile.Construction.Travel.J.spellT p s₁ b₁ l)
    {u : PhysicalTile 3 String} (hu : u ∈ starInventory.stock)
    (hY : u (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Travel.J.spellT p s₁ b₁
          l))) :
    ∃ z : Src, tileRaw z = u ∧ (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
        input z := by
  obtain ⟨n, hn, -, hinl⟩ := hasEnt_spec hE
  refine station_child f p s₁ s₂ b₁ b₂ en hen d l hl hdn hp n hn ?_ ?_ ?_ hu hY
  · rw [hinl]; exact hp₂
  · rw [hinl]; exact hd₂
  · rw [hinl]; exact hspell

/-- **The station clause**, from the dormant-reset exclusion. -/
theorem station_case_aux
    (hdr : ∀ (f : Fin 4) (p : Parity) (q : State), (∀ k : Key, finalKey q ≠ some (.live k)) →
      ∀ u, u ∈ starInventory.stock →
        u (Tile.Construction.Travel.TrvStationOrient.rot f ym) ≠
          some (Tile.Construction.Frames.Frozen.label f (resetStartSpell p q)))
    (f : Fin 4) (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : EnOk p s b en)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvStationOrient.strTile p s b en))) :
    Case (.station f p s b en hen hmem) := by
  intro u e hu hpos
  obtain ⟨d, rfl⟩ := exists_unrot f e
  by_cases hdi : d = en.ind
  · exact Or.inl (by rw [hdi]; rfl)
  obtain ⟨L, hX, hY⟩ := positive_faces (tileRaw (.station f p s b en hen hmem)) u
    (Tile.Construction.Travel.TrvStationOrient.rot f d) hpos
  rw [tileRaw_station, frozen_face] at hX
  obtain ⟨a, ha, hLa⟩ := Option.map_eq_some_iff.mp hX
  have ha' : (en.t d).map (Tile.Construction.Travel.J.spellT p s b) = some a := ha
  obtain ⟨l, hl, hsp⟩ := Option.map_eq_some_iff.mp ha'
  rw [← hLa, ← hsp] at hY
  rcases ((Tile.Construction.Travel.J.allShapesT p b (written s b)).ent en hen.out).2 d with
      hnone | hind | ⟨l', hl', hcase⟩
  · rw [hnone] at hl
    cases hl
  · exact absurd hind hdi
  · obtain rfl : l = l' := by
      rw [hl] at hl'
      exact Option.some.inj hl'
    rcases hcase with ⟨hpv, n, hn, hdn, hln⟩ | ⟨hp, hdn⟩
    · -- a private successor label: the next entry of the same station
      have hd' : (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
          Tile.Construction.Travel.TrvStationOrient.rot f n.ind := by
        rw [rot_opp, hdn, Direction.opposite_opposite]
      have hface : u (Tile.Construction.Travel.TrvStationOrient.rot f n.ind) =
          Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Travel.TrvStationOrient.strTile
              p s b n)
            (Tile.Construction.Travel.TrvStationOrient.rot f n.ind) := by
        rw [Tile.Construction.Travel.TrvStationRegistration.framed_incoming_face p s b n hn f,
          Tile.Construction.Travel.J.spellG_tag, ← hln, ← hd']
        exact hY
      have htile := Tile.Construction.Travel.TrvStationRegistration.star_station p s b n hn u hu f
          hface
      have hmem' : Tile.Construction.Frames.Frozen.tile f
          (Tile.Construction.Travel.TrvStationOrient.strTile p s b n) ∈
          starInventory.stock := by
        rw [← htile]
        exact hu
      exact Or.inr (Or.inl ⟨.station f p s b n ⟨hn⟩ ⟨hmem'⟩, htile.symm, hd'⟩)
    · -- a non-private label: the receiving formula entry of a fixed context
      match l with
      | .lo nxt m =>
          cases nxt with
          | false =>
              have hm3 := lo_false_level p b (written s b) en hen.out d m hl
              subst hm3
              exact Or.inr (Or.inl (station_child_has f p s s b b en hen.out d _ hl hdn hp _ _
                (hasEnt_lu p b (written s b)) rfl rfl rfl hu hY))
          | true =>
              by_cases hm3 : m = 3
              · subst hm3
                exact Or.inr (Or.inl (station_child_has f p s (step s b) b b en hen.out d _ hl hdn
                    hp
                  _ _ (hasEnt_lu p b (written (step s b) b)) rfl rfl rfl hu hY))
              · have hm : m < (Tile.Construction.Passes.Lift.Lift1J.loPieceL p).length :=
                  (lo_level_bound p b (written s b) en hen.out d true m hl).resolve_left hm3
                exact Or.inr (Or.inl (station_child_has f p s s b b en hen.out d _ hl hdn hp _ _
                  (hasEnt_lo p b (written s b) m hm) rfl rfl rfl hu hY))
      | .ln e =>
          fin_cases e
          · exact Or.inr (Or.inl (station_child_has f p s s b b en hen.out d _ hl hdn hp _ _
              (hasEnt_ln0 p b (written s b)) rfl rfl rfl hu hY))
          · exact Or.inr (Or.inl (station_child_has f p s s b b en hen.out d _ hl hdn hp _ _
              (hasEnt_pb p b (written s b)) rfl rfl rfl hu hY))
      | .bi =>
          exact Or.inr (Or.inl (station_child_has f p s s b b en hen.out d _ hl hdn hp _ _
            (hasEnt_bl p b (written s b)) rfl rfl rfl hu hY))
      | .cp =>
          exact Or.inr (Or.inl (station_child_has f p s s b b en hen.out d _ hl hdn hp _ _
            (hasEnt_en p b (written s b)) rfl rfl rfl hu hY))
      | .branch v =>
          exact Or.inr (Or.inl (station_child_has f p s s b v en hen.out d _ hl hdn hp _ _
            (hasEnt_branch p v (written s v)) rfl rfl rfl hu hY))
      | .q v =>
          exact Or.inr (Or.inl (station_child_has f p s s b v en hen.out d _ hl hdn hp _ _
            (hasEnt_q p v (written s v)) rfl rfl rfl hu hY))
      | .d v =>
          exact Or.inr (Or.inl (station_child_has f p s s b v en hen.out d _ hl hdn hp _ _
            (hasEnt_d p v (written s v)) rfl rfl rfl hu hY))
      | .sa v =>
          exact Or.inr (Or.inl (station_child_has f p s s b v en hen.out d _ hl hdn hp _ _
            (hasEnt_sa p v (written s v)) rfl rfl rfl hu hY))
      | .guide g =>
          by_cases hgf : g = Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort.fork
          · subst hgf
            exact Or.inr (Or.inl (station_child_has f p s s b b en hen.out d _ hl hdn hp _ _
              (hasEnt_fork p b (written s b)) rfl rfl rfl hu hY))
          · obtain ⟨n, hn, hinl⟩ := guide_port_entry p s b g hgf
            refine Or.inr (Or.inl (station_child f p s s b b en hen.out d _ hl hdn hp n hn ?_
              ?_ ?_ hu hY))
            · rw [hinl]; rfl
            · rw [hinl]
            · rw [hinl]
      | .reset =>
          by_cases hlive : ∃ k : Key, finalKey (step s b) = some (.live k)
          · obtain ⟨k, hk⟩ := hlive
            exact Or.inr (Or.inl (reset_child_live f p s b k hk d hdn hu hY))
          · have hany : ∀ k : Key, finalKey (step s b) ≠ some (.live k) := by
              rintro k hk
              exact hlive ⟨k, hk⟩
            have hdym : (Tile.Construction.Travel.TrvStationOrient.rot f d).opposite =
                Tile.Construction.Travel.TrvStationOrient.rot f ym := by
              rw [rot_opp, hdn, Direction.opposite_opposite]
              rfl
            rw [hdym, spellT_reset] at hY
            exact absurd hY (hdr f p (step s b) hany u hu)
      | .store e => simp [Tile.Construction.Passes.Lift.Lift1J.isPriv] at hp
      | .northPath k => simp [Tile.Construction.Passes.Lift.Lift1J.isPriv] at hp
      | .evenJog e => simp [Tile.Construction.Passes.Lift.Lift1J.isPriv] at hp
      | .evenDrop e => simp [Tile.Construction.Passes.Lift.Lift1J.isPriv] at hp
      | .oddRepair k => simp [Tile.Construction.Passes.Lift.Lift1J.isPriv] at hp
      | .returnPath k => simp [Tile.Construction.Passes.Lift.Lift1J.isPriv] at hp
      | .bridge k o => simp [Tile.Construction.Passes.Lift.Lift1J.isPriv] at hp
      | .shear l k => simp [Tile.Construction.Passes.Lift.Lift1J.isPriv] at hp
      | .missing => simp [Tile.Construction.Passes.Lift.Lift1J.isPriv] at hp

/-! ## 17. The dormant reset label

A dormant successor state `q` (`finalKey q` is `none` or `some .dormantBad`) makes the fork's `yp`
label `c43-r1-reset-start[<parity>,dormant-…]`.  No tile of the installed star carries that label
on `ym`: the producers are the TRAVEL and LIFT/COPY forks, whose `.reset` label sits on `yp` only,
and every other catalogue family is disjoint from the literal `dormantHeads` namespace. -/

open Tile.Construction.Family.OwnedCore (Sep StemIn StemGrammar HeadIn Free
  free_of_stemGrammar not_headIn_of_stemIn not_headIn_of_sep)

/-- The literal heads of a dormant TRAVEL reset label: the `dormant-bad` token or a
`dormant-TRV.…` state name. -/
def dormantHeads : List String :=
  ["c43-r1-reset-start[e,dormant-bad]", "c43-r1-reset-start[o,dormant-bad]",
   "c43-r1-reset-start[e,dormant-TRV.", "c43-r1-reset-start[o,dormant-TRV."]

/-- A literal head of a head list is a prefix of the list's head followed by anything. -/
theorem headIn_append {hd : String} {H : List String} (hm : hd ∈ H) (rest : String) :
    HeadIn H (hd ++ rest) :=
  ⟨hd, hm, by rw [String.toList_append]; exact List.prefix_append _ _⟩

/-- **A dormant reset spelling lies in the `dormantHeads` namespace.** -/
theorem dormant_head (p : Parity) (q : State)
    (hq : ∀ k : Key, finalKey q ≠ some (.live k)) :
    HeadIn dormantHeads (resetStartSpell p q) := by
  have hbase : resetStartSpell p q = "c43-r1-reset-start[" ++ paritySpell p ++ "," ++
      resetTokenSpell q ++ "]" := rfl
  cases hf : finalKey q with
  | some k =>
      cases k with
      | live k => exact absurd hf (hq k)
      | dormantBad =>
          have htok : resetTokenSpell q = "dormant-bad" := by
            unfold resetTokenSpell
            rw [hf]
          cases p
          · have he : resetStartSpell .even q = "c43-r1-reset-start[e,dormant-bad]" ++ "" := by
              rw [hbase, htok]
              simp only [paritySpell, ← String.append_assoc, String.reduceAppend]
            rw [he]
            exact headIn_append (List.Mem.head _) ""
          · have he : resetStartSpell .odd q = "c43-r1-reset-start[o,dormant-bad]" ++ "" := by
              rw [hbase, htok]
              simp only [paritySpell, ← String.append_assoc, String.reduceAppend]
            rw [he]
            exact headIn_append (List.Mem.tail _ (List.Mem.head _)) ""
  | none =>
      obtain ⟨r, hr⟩ := Tile.Construction.Travel.TrvLabelDir.stateName_trv
          (Tile.Construction.Travel.TrvControl.stateName q)
      have htok : resetTokenSpell q = "dormant-TRV." ++ r := by
        unfold resetTokenSpell
        rw [hf]
        show "dormant-" ++ Tile.Construction.Travel.TrvControl.sourceStateName q = "dormant-TRV." ++
            r
        rw [show Tile.Construction.Travel.TrvControl.sourceStateName q =
          Tile.Construction.Travel.TrvControl.renderStateName
              (Tile.Construction.Travel.TrvControl.stateName q) from rfl, hr]
        simp only [← String.append_assoc, String.reduceAppend]
      cases p
      · have he : resetStartSpell .even q = "c43-r1-reset-start[e,dormant-TRV." ++ (r ++ "]") := by
          rw [hbase, htok]
          simp only [paritySpell, ← String.append_assoc, String.reduceAppend]
        rw [he]
        exact headIn_append (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (r ++ "]")
      · have he : resetStartSpell .odd q = "c43-r1-reset-start[o,dormant-TRV." ++ (r ++ "]") := by
          rw [hbase, htok]
          simp only [paritySpell, ← String.append_assoc, String.reduceAppend]
        rw [he]
        exact headIn_append (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
          (r ++ "]")

/-! ### The seventeen regular catalogue families -/

theorem free_bgate (j : Fin 4) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family (.bgate j)) :=
  free_of_stemGrammar (Tile.Construction.Family.OwnedFamGroupA.bgate_grammar j) (by stem_sep)

theorem free_bgateSide (s j : Fin 4) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family
        (.bgateSide s j)) :=
  free_of_stemGrammar (Tile.Construction.Family.OwnedFamGroupA.bgateSide_grammar s j)
    (by stem_sep)

theorem free_cbp (s : Fin 4) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family (.cbp s)) :=
  free_of_stemGrammar (Tile.Construction.Family.OwnedFamCbp.cbp_grammar s) (by stem_sep)

theorem free_cdprime (j : Fin 4) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family
        (.cdprime j)) :=
  free_of_stemGrammar (Tile.Construction.Family.OwnedFamGroupA.cdprime_grammar j) (by stem_sep)

theorem free_drp (j : Fin 4) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family (.drp j)) :=
  free_of_stemGrammar (Tile.Construction.Family.ProbeTailOwnForeign.drp_grammar j) (by stem_sep)

theorem free_fan (s : Fin 4) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family (.fan s)) :=
  free_of_stemGrammar (Tile.Construction.Family.OwnedFamGroupA.fan_grammar s) (by stem_sep)

theorem free_fup (s : Fin 4) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family (.fup s)) :=
  free_of_stemGrammar (Tile.Construction.Family.OwnedFamGroupA.fup_grammar s) (by stem_sep)

theorem free_leg (j : Fin 4) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family (.leg j)) :=
  free_of_stemGrammar (Tile.Construction.Family.OwnedFamGroupA.leg_grammar j) (by stem_sep)

theorem free_originGate (j : Fin 4) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family
        (.originGate j)) :=
  free_of_stemGrammar (Tile.Construction.Family.OwnedFamGroupA.originGate_grammar j) (by stem_sep)

theorem free_originProbeRace (j : Fin 4) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family
        (.originProbeRace j)) :=
  free_of_stemGrammar (Tile.Construction.Family.OwnedFamGroupA.originProbeRace_grammar j)
    (by stem_sep)

theorem free_originRetCd (j : Fin 4) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family
        (.originRetCd j)) :=
  free_of_stemGrammar (Tile.Construction.Family.OwnedFamGroupA.originRetCd_grammar j)
    (by stem_sep)

theorem free_originSeal (j : Fin 4) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family
        (.originSeal j)) :=
  free_of_stemGrammar (Tile.Construction.Family.OwnedFamGroupA.originSeal_grammar j) (by stem_sep)

theorem free_stitch (j : Fin 4) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family
        (.q6eStitch j)) :=
  free_of_stemGrammar (Tile.Construction.Family.OwnedFamGroupB.q6eStitch_grammar j) (by stem_sep)

theorem free_race55 (j : Fin 4) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family
        (.race55 j)) :=
  free_of_stemGrammar (Tile.Construction.Family.OwnedFamGroupB.race55_grammar j) (by stem_sep)

theorem free_ret (j : Fin 4) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family (.ret j)) :=
  free_of_stemGrammar (Tile.Construction.Family.OwnedFamRet.ret_grammar j) (by stem_sep)

theorem free_retSide (s : Fin 3) (j : Fin 4) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family
        (.retSide s j)) :=
  free_of_stemGrammar (Tile.Construction.Family.OwnedFamRet.retSide_grammar s j) (by stem_sep)

theorem free_seed :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family .seed) :=
  free_of_stemGrammar (Tile.Construction.Family.OwnedFamGroupB.seed_grammar) (by stem_sep)

/-- The local station carries a `.reset` label only on the fork tile's `yp` face. -/
def resetOnlyYp (p : Parity) (b w : Bool) : Bool :=
  (entsT p b w).all fun en => Tile.Construction.Passes.Out.BtermLiftJ.dirs.all fun e =>
    match en.t e with
    | some Tile.Construction.Passes.Lift.Lift1J.LL.reset => decide (e = yp)
    | _ => true

/-- Every regular catalogue family is free of the dormant namespace. -/
theorem regular_free (family : Tile.Construction.Labels.Inventory.Fam) (nonF : ∀ j, family ≠ .f j)
    (nonQ6D : ∀ j, family ≠ .q6d j) (nonQ6E : ∀ j, family ≠ .q6e j)
    (nonZ : ∀ j, family ≠ .z10b j) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family family) := by
  cases family with
  | bgate j => exact free_bgate j
  | bgateSide s j => exact free_bgateSide s j
  | cbp s => exact free_cbp s
  | cdprime j => exact free_cdprime j
  | drp j => exact free_drp j
  | f j => exact (nonF j rfl).elim
  | fan s => exact free_fan s
  | fup s => exact free_fup s
  | leg j => exact free_leg j
  | originGate j => exact free_originGate j
  | originProbeRace j => exact free_originProbeRace j
  | originRetCd j => exact free_originRetCd j
  | originSeal j => exact free_originSeal j
  | q6d j => exact (nonQ6D j rfl).elim
  | q6eStitch j => exact free_stitch j
  | q6e j => exact (nonQ6E j rfl).elim
  | race55 j => exact free_race55 j
  | ret j => exact free_ret j
  | retSide s j => exact free_retSide s j
  | seed => exact free_seed
  | z10b j => exact (nonZ j rfl).elim

/-! ## 18. The dormant reset label: namespace, receivers and local exclusions

The dormant successor of the TRAVEL station spelling makes the fork's `yp` label
`c43-r1-reset-start[<parity>,dormant-…]`.  Nothing of the installed star receives it on `ym`:
the TRAVEL and LIFT/COPY forks carry `.reset` on `yp` only, and every other catalogue family
either avoids the literal root `c43-r1-reset-start[` or carries a marker the label cannot have. -/

/-- The TRAVEL dormant reset label is a receiving label, at `ym`. -/
theorem recvDormant (p : Parity) (q : State) :
    Tile.Construction.Travel.TrvLabelDir.RecvDir (resetStartSpell p q) ym :=
  Or.inl ⟨GLab.rdr p q .reset, rfl, rfl, rfl⟩

/-- A reset label carries no mode marker. -/
theorem noTildeD (p : Parity) (q : State) : '~' ∉ (resetStartSpell p q).toList :=
  Tile.Construction.Passes.Tdm.CrossOrient.trv_station_avoids (GLab.rdr p q .reset) rfl

/-- The literal root of the dormant namespace. -/
def dormantRoot : String := "c43-r1-reset-start["

/-- `HeadIn` survives an appended suffix. -/
theorem headIn_append' {H : List String} {l : String} (h : HeadIn H l) (x : String) :
    HeadIn H (l ++ x) := by
  obtain ⟨hd, hm, hp⟩ := h
  refine ⟨hd, hm, ?_⟩
  rw [String.toList_append]
  exact hp.trans (List.prefix_append _ _)

/-- The Q6D head source is free of the dormant namespace. -/
theorem free_q6d (j : Fin 4) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6d j)) :=
  free_of_stemGrammar (Tile.Construction.Family.ProbeTailOwnForeign.q6d_grammar j) (by stem_sep)

/-! ### Reset-start tokens -/

theorem keyName_cons (k : Key) : ∃ t, (Tile.Construction.Travel.TrvKey.keyName k).toList = 'T' ::
    t := by
  obtain ⟨tail, h⟩ := Tile.Construction.Passes.Delay.SpellFaithful2.trv_keyName_head k
  exact ⟨'R' :: 'V' :: tail, h⟩

theorem resetTokenSpell_cons (q : State)
    (hq : ∀ k : Key, finalKey q ≠ some (.live k)) :
    ∃ t, (resetTokenSpell q).toList = 'd' :: t := by
  cases hf : finalKey q with
  | some k =>
      cases k with
      | live k => exact absurd hf (hq k)
      | dormantBad =>
          have htok : resetTokenSpell q = "dormant-bad" := by
            unfold resetTokenSpell
            rw [hf]
          exact ⟨['o', 'r', 'm', 'a', 'n', 't', '-', 'b', 'a', 'd'],
            by rw [htok, show ("dormant-bad").toList =
              ['d', 'o', 'r', 'm', 'a', 'n', 't', '-', 'b', 'a', 'd'] by decide]⟩
  | none =>
      have htok : resetTokenSpell q = "dormant-" ++
          Tile.Construction.Travel.TrvControl.sourceStateName q := by
        unfold resetTokenSpell
        rw [hf]
      exact
          ⟨['o', 'r', 'm', 'a', 'n', 't', '-'] ++
          (Tile.Construction.Travel.TrvControl.sourceStateName q).toList,
        by rw [htok, String.toList_append, show ("dormant-").toList =
          ['d', 'o', 'r', 'm', 'a', 'n', 't', '-'] by decide]; rfl⟩

/-- **The live route reset label is never the dormant station label.** -/
theorem resetStart_ne_dormant (p : Parity) (k : Key) (p' : Parity) (q : State)
    (hq : ∀ j : Key, finalKey q ≠ some (.live j)) :
    Tile.Construction.Travel.TrvRoute.resetStart p k ≠ resetStartSpell p' q := by
  intro h
  have hbase : Tile.Construction.Travel.TrvRoute.resetStart p k = "c43-r1-reset-start[" ++
      Tile.Construction.Travel.TrvSpelling.paritySpell p ++ "," ++
          Tile.Construction.Travel.TrvKey.keyName k ++ "]" := rfl
  rw [hbase] at h
  have outer : "c43-r1-reset-start[" ++ Tile.Construction.Travel.TrvSpelling.paritySpell p ++ "," ++
      Tile.Construction.Travel.TrvKey.keyName k = "c43-r1-reset-start[" ++
          Tile.Construction.Travel.TrvSpelling.paritySpell p' ++
      "," ++ resetTokenSpell q := (String.append_left_inj "]").mp h
  have inner : Tile.Construction.Travel.TrvSpelling.paritySpell p ++ "," ++
      Tile.Construction.Travel.TrvKey.keyName k =
      Tile.Construction.Travel.TrvSpelling.paritySpell p' ++ "," ++ resetTokenSpell q :=
    (String.append_right_inj "c43-r1-reset-start[").mp
      (by simpa only [String.append_assoc] using outer)
  have lists := congrArg String.toList inner
  simp only [String.toList_append, show (",").toList = [','] by decide] at lists
  obtain ⟨tk, hk⟩ := keyName_cons k
  obtain ⟨tq, hq'⟩ := resetTokenSpell_cons q hq
  rw [hk, hq'] at lists
  cases p <;> cases p' <;> simp [Tile.Construction.Travel.TrvSpelling.paritySpell] at lists

/-- A reset label always ends in `]`. -/
theorem endsBr_reset (p : Parity) (q : State) :
    Tile.Construction.Travel.TrvStationOrient.EndsBr (resetStartSpell p q) := by
  have h : resetStartSpell p q = ("c43-r1-reset-start[" ++
      Tile.Construction.Travel.TrvSpelling.paritySpell p ++
      "," ++ resetTokenSpell q) ++ "]" := rfl
  rw [h]
  exact Tile.Construction.Travel.TrvStationOrient.endsBr_append _ _
    (by unfold Tile.Construction.Travel.TrvStationOrient.EndsBr; decide)

/-- **No keyed-route port label is the dormant reset label.** -/
theorem port_ne_dormant (p : Parity) (k : Key) (r : Port) (p' : Parity) (q : State) :
    Tile.Construction.Travel.J.portSpell p k r ≠ resetStartSpell p' q := by
  by_cases hr : r = .launch
  · subst hr
    intro h
    have h1 : Tile.Construction.Travel.TrvLabelDir.Char7 'n' (resetStartSpell p' q) := by
      have H := Tile.Construction.Travel.TrvLabelDir.launch_c7 p k
      rw [← show Tile.Construction.Travel.J.portSpell p k .launch =
          Tile.Construction.Travel.TrvRoute.nextLaunch p k from rfl, h]
        at H
      exact H
    exact absurd (Tile.Construction.Travel.TrvLabelDir.char7_eq
        (Tile.Construction.Travel.TrvLabelDir.reset_c7 p' q) h1) (by decide)
  · exact fun h => Tile.Construction.Travel.TrvLabelDir.not_endsBr_notBr (h ▸ endsBr_reset p' q)
      (Tile.Construction.Travel.TrvLabelDir.port_notBr p k r hr)

/-- **The receiving label of an original station entry is never the dormant reset label.** -/
theorem spellG_tag_ne_dormant (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (p' : Parity) (q : State) :
    spellG (tag p s b (Tile.Construction.Passes.Lift.Lift1J.inLab en)) ≠ resetStartSpell p' q := by
  intro h
  have hF := Tile.Construction.Travel.J.allShapesT p b (written s b)
  have hin : Tile.Construction.Passes.Lift.Lift1J.inOK p b en = true := (hF.ent en hen).1
  have hlab : en.t en.ind = some (Tile.Construction.Passes.Lift.Lift1J.inLab en) :=
      Tile.Construction.Passes.Lift.Lift1J.inFace_some hin
  have hcanon : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT
      (tag p s b (Tile.Construction.Passes.Lift.Lift1J.inLab en)) = true :=
    Tile.Construction.Travel.TrvStationOrient.face_canon p s b en hen en.ind
        (tag p s b (Tile.Construction.Passes.Lift.Lift1J.inLab en))
      (by simp only [Tile.Construction.Passes.Lift.Lift1J.relabel, hlab, Option.map_some])
  rcases Tile.Construction.Travel.TrvLabelDir.station_class
      (tag p s b (Tile.Construction.Passes.Lift.Lift1J.inLab en)) hcanon with
    ⟨g, hg⟩ | ⟨p0, x0, g, hg⟩ | ⟨-, p0, x0, hg⟩
  · have hne : Tile.Construction.Travel.TrvSpelling.northPortSpell g = resetStartSpell p' q :=
      hg.symm.trans h
    exact absurd (Tile.Construction.Travel.TrvLabelDir.char7_eq
        (Tile.Construction.Travel.TrvLabelDir.northPort_c7 g)
      (hne ▸ Tile.Construction.Travel.TrvLabelDir.reset_c7 p' q)) (by decide)
  · have hne : Tile.Construction.Travel.TrvSpelling.guidePortSpell p0 x0 g = resetStartSpell p' q :=
      hg.symm.trans h
    rcases Tile.Construction.Travel.TrvLabelDir.guidePort_c7 p0 x0 g with hc | hc <;>
      exact absurd (Tile.Construction.Travel.TrvLabelDir.char7_eq hc
          (hne ▸ Tile.Construction.Travel.TrvLabelDir.reset_c7 p' q))
        (by decide)
  · have hge : tag p s b (Tile.Construction.Passes.Lift.Lift1J.inLab en) = GLab.rdr p0 x0 .reset :=
      Tile.Construction.Passes.Delay.SpellFaithful2.trv_spellG_inj
          Tile.Construction.Family.FStationCodebook.trvName
        Tile.Construction.Family.FStationCodebook.trvFinal
            (tag p s b (Tile.Construction.Passes.Lift.Lift1J.inLab en)) (GLab.rdr p0 x0 .reset)
        hcanon rfl (hg.trans (by rfl))
    have hreset : Tile.Construction.Passes.Lift.Lift1J.inLab en =
        Tile.Construction.Passes.Lift.Lift1J.LL.reset :=
      Tile.Construction.Travel.TrvStationInverse.eq_reset_of_tag hge
    simp [Tile.Construction.Passes.Lift.Lift1J.inOK, hreset,
        Tile.Construction.Passes.Lift.Lift1J.isPriv] at hin

/-! ### The TRAVEL component -/

/-- **No TRAVEL tile of any frame carries the dormant reset label on `rot f ym`.** -/
theorem trv_ne_dormant (p' : Parity) (q : State)
    (hq : ∀ k : Key, finalKey q ≠ some (.live k)) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Travel.TrvFamily.trvFamily.stock) (f j : Fin 4) :
    Tile.Construction.Frames.Frozen.tile j t (Tile.Construction.Travel.TrvStationOrient.rot f ym) ≠
      some (Tile.Construction.Frames.Frozen.label f (resetStartSpell p' q)) := by
  intro face
  rcases Tile.Construction.Travel.TrvComponentOrient.mem_trv_cases t ht with
    ⟨p, s, b, en, hen, rfl⟩ | ⟨p, k, r, rfl⟩ | ⟨p, k, rfl⟩
  · obtain ⟨-, hdir, input⟩ := Tile.Construction.Travel.TrvStationInverse.input_from_query
      Tile.Construction.Family.FOrientCore.trv_functional
          Tile.Construction.Family.FOrientCore.trv_safe
      (Tile.Construction.Family.FOrientCore.of_trv
          (Tile.Construction.Travel.TrvComponentOrient.station_oriented p s b en hen))
      _ ym (recvDormant p' q) f j face
    rw [Tile.Construction.Travel.TrvStationRegistration.incoming_face p s b en hen] at input
    exact spellG_tag_ne_dormant p s b en hen p' q (Option.some.inj input)
  · obtain ⟨-, hdir, input⟩ := Tile.Construction.Travel.TrvStationInverse.input_from_query
      Tile.Construction.Family.FOrientCore.trv_functional
          Tile.Construction.Family.FOrientCore.trv_safe
      (Tile.Construction.Family.FOrientCore.of_trv
          (Tile.Construction.Travel.TrvComponentOrient.role_oriented p k r))
      _ ym (recvDormant p' q) f j face
    rw [Tile.Construction.Travel.TrvComponentOrient.role_in] at input
    exact port_ne_dormant p k (Tile.Construction.Travel.TrvComponentOrient.inPort r) p' q
        (Option.some.inj input)
  · obtain ⟨-, hdir, input⟩ := Tile.Construction.Travel.TrvStationInverse.input_from_query
      Tile.Construction.Family.FOrientCore.trv_functional
          Tile.Construction.Family.FOrientCore.trv_safe
      (Tile.Construction.Family.FOrientCore.of_trv
          (Tile.Construction.Travel.TrvComponentOrient.tail0_oriented p k))
      _ ym (recvDormant p' q) f j face
    rw [Tile.Construction.Travel.TrvComponentOrient.tail0_ym] at input
    exact resetStart_ne_dormant p k p' q hq (Option.some.inj input)

/-! ### The root separator -/

/-- The reset label begins with the root. -/
theorem root_prefix_dormant (p : Parity) (q : State) :
    dormantRoot.toList <+: (resetStartSpell p q).toList := by
  unfold dormantRoot resetStartSpell
  simp only [String.toList_append]
  exact List.prefix_append _ _

/-- A label incomparable with the root is never a dormant reset label, in any frame. -/
theorem ne_dormant_of_sep {a : String}
    (h1 : ¬ dormantRoot.toList <+: a.toList) (h2 : ¬ a.toList <+: dormantRoot.toList)
    (j f : Fin 4) (p : Parity) (q : State) :
    a ++ Tile.Construction.Frames.Frozen.suffix j ≠ resetStartSpell p q ++
        Tile.Construction.Frames.Frozen.suffix f := by
  intro h
  have hD : dormantRoot.toList <+: (resetStartSpell p q).toList := root_prefix_dormant p q
  have ha : a.toList <+: (resetStartSpell p q ++ Tile.Construction.Frames.Frozen.suffix
      f).toList := by
    rw [← h, String.toList_append]
    exact List.prefix_append _ _
  have hD' : (resetStartSpell p q).toList <+:
      (resetStartSpell p q ++ Tile.Construction.Frames.Frozen.suffix f).toList := by
    rw [String.toList_append]
    exact List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix ha hD' with hc | hc
  · exact (List.prefix_or_prefix_of_prefix hc hD).elim h2 h1
  · exact h1 (hD.trans hc)

/-! ### The DELAY component -/

/-- The DELAY gate base is received at `zm`. -/
theorem gate_recv_base (mu : Tile.Construction.Passes.Delay.Control.Mode) (q : Parity) :
    Tile.Construction.Travel.TrvLabelDir.RecvDir (Tile.Construction.Family.F0DelayTagged.gateBase mu
        q) zm := by
  refine Or.inl ⟨GLab.rdr q
    (Tile.Construction.Travel.TrvControl.initial
        (Tile.Construction.Passes.Delay.DepositTravelBoundary.travelMode mu))
    (.lo false 3), rfl, ?_, rfl⟩
  exact Tile.Construction.Passes.Delay.DepositTravelBoundary.initial_lo3 mu q

theorem marker_bare (a b : String) : '~' ∈ (a ++ "~" ++ b).toList := by
  simp only [String.toList_append, List.mem_append]
  exact Or.inl (Or.inr (by decide))

theorem marker_close (a b : String) : '~' ∈ (a ++ "]~" ++ b).toList := by
  simp only [String.toList_append, List.mem_append]
  exact Or.inl (Or.inr (by decide))

/-- Every DELAY label except the literal gate and excursion cases carries the marker. -/
theorem mode_marker_dormant (g : Tile.Construction.Passes.Delay.Core.Label)
    (notGate : ∀ mu p, g ≠ .gate mu p)
    (notExcursion : ∀ mu p k i, g ≠ .excursion mu p k i) :
    '~' ∈ (Tile.Construction.Passes.Delay.Spelling.spell g).toList := by
  cases g with
  | north mu port => exact marker_bare _ _
  | guide mu p st port =>
    cases port <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.spell,
      Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell] <;> exact marker_close _ _
  | excursion mu p k i => exact (notExcursion mu p k i rfl).elim
  | resetStart mu p token => exact marker_close _ _
  | west g => exact marker_bare _ _
  | route mu p k port => exact marker_bare _ _
  | gate mu p => exact (notGate mu p rfl).elim

theorem tilde_frame_dormant (a : String) (h : '~' ∉ a.toList) (f : Fin 4) :
    '~' ∉ (Tile.Construction.Frames.Frozen.label f a).toList := by
  fin_cases f <;>
    simp [Tile.Construction.Frames.Frozen.label, Tile.Construction.Frames.Frozen.suffix,
        String.toList_append, h] <;> decide

/-- **No DELAY boundary label of any frame is the dormant reset label.** -/
theorem boundary_ne_dormant (g : Tile.Construction.Passes.Delay.Core.Label) (j : Fin 4)
    (p : Parity) (q : State) (f : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j ≠
      Tile.Construction.Frames.Frozen.label f (resetStartSpell p q) := by
  intro equal
  by_cases gate : ∃ mu x, g = .gate mu x
  · obtain ⟨mu, x, rfl⟩ := gate
    rw [Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate,
        Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame,
      ← Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame] at equal
    have bases := (Tile.Construction.Travel.TrvComponentOrient.frame_eq
      (Tile.Construction.Travel.TrvComponentOrient.recvDir_fs (gate_recv_base mu x))
      (Tile.Construction.Travel.TrvComponentOrient.recvDir_fs (recvDormant p q)) equal).2
    have hc := Tile.Construction.Travel.TrvLabelDir.northPort_c7
      (.lo x (Tile.Construction.Travel.TrvControl.initial
          (Tile.Construction.Passes.Delay.DepositTravelBoundary.travelMode mu)) 3)
    rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.initial_lo3, bases] at hc
    exact absurd (Tile.Construction.Travel.TrvLabelDir.char7_eq hc
        (Tile.Construction.Travel.TrvLabelDir.reset_c7 p q)) (by decide)
  have nongate : ∀ mu x, g ≠ .gate mu x := fun mu x h => gate ⟨mu, x, h⟩
  rw [Tile.Construction.Travel.TrvRouteAdmitted.boundary_non_gate g nongate j] at equal
  by_cases excursion : ∃ mu x k i, g = .excursion mu x k i
  · obtain ⟨mu, x, k, i, rfl⟩ := excursion
    have hl : Tile.Construction.Passes.Delay.Spelling.spell
        (Tile.Construction.Passes.Delay.Core.Label.excursion mu x k i) =
        "UNUSED-EXCURSION-LABEL" := rfl
    rw [hl] at equal
    exact ne_dormant_of_sep (a := "UNUSED-EXCURSION-LABEL") (by decide) (by decide) j f p q
      (by simpa only [Tile.Construction.Frames.Frozen.label] using equal)
  have nonexcursion : ∀ mu x k i, g ≠ .excursion mu x k i := fun mu x k i h =>
    excursion ⟨mu, x, k, i, h⟩
  have has : '~' ∈ (Tile.Construction.Frames.Frozen.label j
      (Tile.Construction.Passes.Delay.Spelling.spell g)).toList := by
    unfold Tile.Construction.Frames.Frozen.label
    rw [String.toList_append]
    exact List.mem_append_left _ (mode_marker_dormant g nongate nonexcursion)
  exact tilde_frame_dormant _ (noTildeD p q) f (equal ▸ has)

/-- **No DELAY component tile of any frame carries the dormant reset label.** -/
theorem dly_ne_dormant (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent j).stock) (p : Parity)
        (q : State)
    (f : Fin 4) :
    t (Tile.Construction.Travel.TrvStationOrient.rot f ym) ≠
        some (Tile.Construction.Frames.Frozen.label f (resetStartSpell p q)) := by
  intro equal
  obtain ⟨u, hu, rfl⟩ := (Tile.Construction.Passes.Delay.DepositFBoundary.dlyComponent_mem j t).mp
      ht
  rw [Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face] at equal
  obtain ⟨g, source, labels⟩ := Option.map_eq_some_iff.mp equal
  exact boundary_ne_dormant g j p q f labels

/-! ### The TDM component -/

/-- **No TDM component tile of any frame carries the dormant reset label.** -/
theorem tdm_ne_dormant (p : Parity) (q : State) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock) (f j : Fin 4) :
    Tile.Construction.Frames.Frozen.tile j t (Tile.Construction.Travel.TrvStationOrient.rot f ym) ≠
      some (Tile.Construction.Frames.Frozen.label f (resetStartSpell p q)) := by
  intro face
  obtain ⟨i, hi, occupied⟩ := Tile.Construction.Passes.Tdm.ComponentOrient.tdm_oriented t ht
  have ho : Tile.Construction.Family.FOrientCore.OrientedBy
      Tile.Construction.Travel.TrvRouteAdmitted.TdmTrv t i :=
    Tile.Construction.Family.FOrientCore.mono (fun _ _ h => Or.inl h) hi
  obtain ⟨-, -, input⟩ := Tile.Construction.Travel.TrvStationInverse.input_from_query
    Tile.Construction.Travel.TrvRouteAdmitted.tdmTrv_functional
        Tile.Construction.Travel.TrvRouteAdmitted.tdmTrv_safe ho _ ym
    (Or.inr (recvDormant p q)) f j face
  exact noTildeD p q (Tile.Construction.Passes.Tdm.CrossOrient.tdm_has_tilde (hi.1 _ input))

/-! ### The TDN component

TDN has its own reset spelling `c43-r1-reset-start[<parity>,<TDN key>]`, and a TDN label that
begins with the dormant root is that spelling (`tdn_station_of_head`/`tdn_route_of_head`, read off
the pairwise-separated head tables).  Its token starts with `T` or `Q`, never with the dormant
`d`. -/

/-- The four literal TDN reset prefixes. -/
def tdnTokens : List String :=
  ["c43-r1-reset-start[e,TDN", "c43-r1-reset-start[o,TDN",
   "c43-r1-reset-start[e,Q6SER", "c43-r1-reset-start[o,Q6SER"]

theorem tdnTokens_sep : ∀ p ∈ tdnTokens, Sep p dormantHeads := by
  intro p hp
  simp only [tdnTokens, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> decide

/-- Every TDN reset spelling begins with one of the four literal prefixes. -/
theorem tdn_reset_stem (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) :
    StemIn tdnTokens (Tile.Construction.Passes.Tdn.Core.resetStart j p) := by
  unfold Tile.Construction.Passes.Tdn.Core.resetStart Tile.Construction.Passes.Tdn.Core.keyName
  by_cases hj : j.val < 11
  · cases p
    · refine ⟨"c43-r1-reset-start[e,TDN", by decide, toString (j.val + 1) ++ "]", ?_⟩
      simp only [hj, Tile.Construction.Passes.Tdn.Core.parityName, Bool.false_eq_true, if_true,
          if_false,
        ← String.append_assoc, String.reduceAppend]
    · refine ⟨"c43-r1-reset-start[o,TDN", by decide, toString (j.val + 1) ++ "]", ?_⟩
      simp only [hj, Tile.Construction.Passes.Tdn.Core.parityName, if_true, if_false,
        ← String.append_assoc, String.reduceAppend]
  · cases p
    · refine ⟨"c43-r1-reset-start[e,Q6SER", by decide, "-land]", ?_⟩
      simp only [hj, Tile.Construction.Passes.Tdn.Core.parityName, Bool.false_eq_true, if_true,
          if_false,
        ← String.append_assoc, String.reduceAppend]
    · refine ⟨"c43-r1-reset-start[o,Q6SER", by decide, "-land]", ?_⟩
      simp only [hj, Tile.Construction.Passes.Tdn.Core.parityName, if_true, if_false,
        ← String.append_assoc, String.reduceAppend]

/-- **The TDN reset spelling is never the dormant TRAVEL label.** -/
theorem tdn_reset_ne_dormant (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) (p' : Parity)
    (q : State)
    (hq : ∀ k : Key, finalKey q ≠ some (.live k)) :
    Tile.Construction.Passes.Tdn.Core.resetStart j p ≠ resetStartSpell p' q :=
  fun h => not_headIn_of_stemIn tdnTokens_sep (tdn_reset_stem j p)
    (h.symm ▸ dormant_head p' q hq)

/-- A TDN station spelling that begins with the dormant root is the reset spelling. -/
theorem tdn_station_of_head {g : Tile.Construction.Passes.Tdn.StructJ.GLab}
    (hγ : Tile.Construction.Probe.SpellFaithful3.CanonN g = true) {rest : List Char}
    (h : (Tile.Construction.Passes.Tdn.StructJ.spellG g).toList = "c43-r1-reset-start[".toList ++
        rest) :
    ∃ (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool), g = .rdr j p .reset := by
  have hc : Tile.Construction.Probe.SpellFaithful3.codeG g = 18 :=
    Tile.Construction.Passes.Tdn.ComponentOrient.code_of_head (k := 18) (by decide) h
  have hs : Tile.Construction.Probe.SpellFaithful3.NSN g = true :=
    Tile.Construction.Passes.Tdn.ComponentOrient.nsn_of_code hγ (by omega)
  have hsh : Tile.Construction.Probe.SpellFaithful3.Shp 18 g := hc ▸
      Tile.Construction.Probe.SpellFaithful3.shp_of_code g hγ hs
  obtain ⟨j, p, rfl⟩ := hsh
  exact ⟨j, p, rfl⟩

/-- A TDN route spelling that begins with the dormant root is the reset spelling. -/
theorem tdn_route_of_head (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (en : Tile.Construction.Passes.Tdn.RouteJ.EntR)
    (hen : en ∈ Tile.Construction.Passes.Tdn.RouteJ.allE) {rest : List Char}
    (h : (Tile.Construction.Passes.Tdn.RouteJ.spellT j p
        (Tile.Construction.Passes.Tdn.RouteJ.inLabR en)).toList =
      "c43-r1-reset-start[".toList ++ rest) :
    Tile.Construction.Passes.Tdn.RouteJ.inLabR en = .resetStart := by
  have hs := Tile.Construction.Passes.Tdn.RouteOrient.inLab_shallow en hen
  obtain ⟨r, hr0⟩ := Tile.Construction.Passes.Delay.SpellFaithful2.spellT_tag j p
      (Tile.Construction.Passes.Tdn.RouteJ.inLabR en) hs
  have hc : Tile.Construction.Passes.Delay.SpellFaithful2.codeT
      (Tile.Construction.Passes.Tdn.RouteJ.inLabR en) = 0 :=
    Tile.Construction.Passes.Delay.SpellFaithful2.sep_of_pairwise
        Tile.Construction.Passes.Delay.SpellFaithful2.tagsT_pairwise
      (Tile.Construction.Passes.Delay.SpellFaithful2.codeT_lt hs) (j := 0) (by decide)
          (hr0.symm.trans h)
  cases hli : Tile.Construction.Passes.Tdn.RouteJ.inLabR en <;>
    simp only [hli, Tile.Construction.Passes.Delay.SpellFaithful2.codeT] at hc <;>
    first | rfl | omega

/-- No TDN station label of a canonical label is the dormant reset label. -/
theorem tdn_station_ne (g : Tile.Construction.Passes.Tdn.StructJ.GLab)
    (hγ : Tile.Construction.Probe.SpellFaithful3.CanonN g = true)
    (p' : Parity) (q : State) (hq : ∀ k : Key, finalKey q ≠ some (.live k)) :
    Tile.Construction.Passes.Tdn.StructJ.spellG g ≠ resetStartSpell p' q := by
  intro h
  obtain ⟨hd, hmem, hpre⟩ :=
    (show HeadIn [dormantRoot] (Tile.Construction.Passes.Tdn.StructJ.spellG g) from
      ⟨dormantRoot, List.mem_singleton.mpr rfl, h.symm ▸ root_prefix_dormant p' q⟩)
  obtain rfl : hd = dormantRoot := List.mem_singleton.mp hmem
  obtain ⟨rest, hrest⟩ := hpre
  obtain ⟨j, pp, rfl⟩ := tdn_station_of_head hγ hrest.symm
  exact tdn_reset_ne_dormant j pp p' q hq h

/-- No TDN route label is the dormant reset label. -/
theorem tdn_route_ne (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (en : Tile.Construction.Passes.Tdn.RouteJ.EntR)
    (hen : en ∈ Tile.Construction.Passes.Tdn.RouteJ.allE) (p' : Parity) (q : State)
    (hq : ∀ k : Key, finalKey q ≠ some (.live k)) :
    Tile.Construction.Passes.Tdn.RouteJ.spellT j p (Tile.Construction.Passes.Tdn.RouteJ.inLabR en) ≠
        resetStartSpell p' q := by
  intro h
  have hroot : HeadIn [dormantRoot] (Tile.Construction.Passes.Tdn.RouteJ.spellT j p
      (Tile.Construction.Passes.Tdn.RouteJ.inLabR en)) :=
    ⟨dormantRoot, List.mem_singleton.mpr rfl, h.symm ▸ root_prefix_dormant p' q⟩
  obtain ⟨hd, hmem, hpre⟩ := hroot
  obtain rfl : hd = dormantRoot := List.mem_singleton.mp hmem
  obtain ⟨rest, hrest⟩ := hpre
  rw [tdn_route_of_head j p en hen hrest.symm] at h
  exact tdn_reset_ne_dormant j p p' q hq h

/-- **No TDN component tile of any frame carries the dormant reset label.** -/
theorem tdn_ne_dormant (p' : Parity) (q : State)
    (hq : ∀ k : Key, finalKey q ≠ some (.live k)) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock) (f j : Fin 4) :
    Tile.Construction.Frames.Frozen.tile j t (Tile.Construction.Travel.TrvStationOrient.rot f ym) ≠
      some (Tile.Construction.Frames.Frozen.label f (resetStartSpell p' q)) := by
  intro face
  obtain ⟨i, hi, occupied⟩ := Tile.Construction.Passes.Tdn.ComponentOrient.tdn_oriented t ht
  obtain ⟨-, -, input⟩ := Tile.Construction.Travel.TrvStationInverse.input_from_query
    Tile.Construction.Family.FReceivingCompat.functional
        Tile.Construction.Family.FReceivingCompat.safe
    (Tile.Construction.Family.FReceivingCompat.tdn_mono hi) _ ym (Or.inl (recvDormant p' q)) f j
        face
  rcases hi.1 _ input with ⟨g, hg, he, hd⟩ | ⟨jj, pp, en, hen, he, hd⟩
  · exact tdn_station_ne g hg p' q hq he
  · exact tdn_route_ne jj pp en hen p' q hq he

/-! ### The fresh replacement tiles `N` -/

/-- Every fresh deposit spelling starts with a literal bang block. -/
theorem fresh_head_dormant (a : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields)
    (j : Fin 4) :
    StemIn ["!"] (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered a j) := by
  unfold Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered
  rw [Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame, ← Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame]
  apply StemIn.append
  unfold Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase
  apply StemIn.append
  apply StemIn.append
  have bangs : Tile.Construction.Passes.Delay.DepositRepairLabels.bangs = "!" ++
      String.ofList (List.replicate Tile.Construction.Passes.Delay.DepositRepairLabels.M '!') := by
    unfold Tile.Construction.Passes.Delay.DepositRepairLabels.bangs
    rw [List.replicate_succ]
    change String.ofList
        (['!'] ++ List.replicate Tile.Construction.Passes.Delay.DepositRepairLabels.M '!') = _
    rw [String.ofList_append]
  rw [bangs]
  exact (StemIn.lit (by simp)).append _

/-- **No fresh replacement tile of any frame carries the dormant reset label.** -/
theorem new_ne_dormant (t : PhysicalTile 3 String)
    (owned : t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.N)
    (p : Parity) (q : State) (hq : ∀ k : Key, finalKey q ≠ some (.live k)) (f : Fin 4) :
    t (Tile.Construction.Travel.TrvStationOrient.rot f ym) ≠
      some (Tile.Construction.Frames.Frozen.label f (resetStartSpell p q)) := by
  intro equal
  obtain ⟨a, j, i, rfl⟩ := (Tile.Construction.Passes.Delay.DepositRepairStock.mem_N_iff t).mp owned
  rcases Tile.Construction.Passes.Delay.DepositRepairInternal.newTile_boundary_or_fresh a j i _ _
      equal with
    res | fresh | fin
  · exact boundary_ne_dormant _ j p q f res.2.2.symm
  · obtain ⟨n, spelling⟩ := fresh
    have hhead : HeadIn dormantHeads (Tile.Construction.Frames.Frozen.label f
        (resetStartSpell p q)) :=
      headIn_append' (dormant_head p q hq) _
    rw [spelling] at hhead
    exact not_headIn_of_stemIn (H := dormantHeads) (P := ["!"]) (by stem_sep)
      (fresh_head_dormant (Tile.Construction.Passes.Delay.DepositRepairStock.fields a n) j) hhead
  · obtain ⟨d, l, hf, he, hg⟩ := fin
    exact boundary_ne_dormant l j p q f hg.symm

/-! ### The LIFT/COPY component

The LIFT_1 station fork carries its reset label on `yp` only, and the LIFT_1 route
labels all contain the letter `L` which the TRAVEL dormant spelling avoids.  COPY
labels either carry the mode marker `~`, a shear label (`s` eighth character) or the
launch overwrite at `zp`. -/

/-- The LIFT_1 local station carries `.reset` only at the fork's `yp` face. -/
def lftResetOnlyYp (p : Parity) (b w : Bool) : Bool :=
  (Tile.Construction.Passes.Lift.Lift1J.ents p b w).all fun en =>
      Tile.Construction.Passes.Out.BtermLiftJ.dirs.all fun e =>
    match en.t e with
    | some Tile.Construction.Passes.Lift.Lift1J.LL.reset => decide (e = yp)
    | _ => true

theorem lftResetOnlyYp_true (p : Parity) (b w : Bool) : lftResetOnlyYp p b w = true := by
  cases p <;> cases b <;> cases w <;> decide +kernel

/-- A LIFT_1 station entry carries `.reset` only at `yp`. -/
theorem lft_reset_face (p : Parity) (b w : Bool) (en : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (hen : en ∈ Tile.Construction.Passes.Lift.Lift1J.ents p b w) (e : Direction 3)
    (h : en.t e = some Tile.Construction.Passes.Lift.Lift1J.LL.reset) : e = yp := by
  have h1 := List.all_eq_true.mp (lftResetOnlyYp_true p b w) en hen
  have h2 := List.all_eq_true.mp h1 e (Tile.Construction.Passes.Out.BtermLiftJ.mem_dirs e)
  rw [h] at h2
  simpa using h2

/-- `tag` reaches the LIFT reset label only from the local `.reset` label. -/
theorem lift_tag_eq_reset {p : Parity} {s : Tile.Construction.Passes.Lift.Lft1Control.State}
    {b : Bool}
    {l : Tile.Construction.Passes.Lift.Lift1J.LL} {p0 : Parity}
        {x0 : Tile.Construction.Passes.Lift.Lft1Control.State}
    (h : Tile.Construction.Passes.Lift.Lift1J.tag p s b l =
        Tile.Construction.Passes.Lift.Lift1J.GLab.rdr p0 x0 .reset) : l = .reset := by
  cases l <;> simp_all [Tile.Construction.Passes.Lift.Lift1J.tag,
      Tile.Construction.Passes.Lift.Lift1J.tag']

/-- **A LIFT_1 station face label spelled as a reset start is the local `.reset`.** -/
theorem lift_base_reset {p : Parity} {s : Tile.Construction.Passes.Lift.Lft1Control.State}
    {b : Bool}
    {en : Tile.Construction.Passes.Lift.Lift1J.Ent} (hen : en ∈
        Tile.Construction.Passes.Lift.Lift1J.ents p b
        (Tile.Construction.Passes.Lift.Lft1Control.written s b))
    {e : Direction 3} {l : Tile.Construction.Passes.Lift.Lift1J.LL} (hl : en.t e = some l)
        {p' : Parity} {q : State}
    (h : Tile.Construction.Passes.Lift.Lift1J.spellG (Tile.Construction.Passes.Lift.Lift1J.tag p s b
        l) = resetStartSpell p' q) :
    l = Tile.Construction.Passes.Lift.Lift1J.LL.reset := by
  have hcanon : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB
      (Tile.Construction.Passes.Lift.Lift1J.tag p s b l) = true :=
    Tile.Construction.Passes.Lift.Lft1StationOrient.face_canon p s b en hen e _
      (by simp only [Tile.Construction.Passes.Lift.Lift1J.relabel, hl, Option.map_some])
  rcases Tile.Construction.Passes.Lift.Lft1LabelDir.station_class
      (Tile.Construction.Passes.Lift.Lift1J.tag p s b l) hcanon with
    ⟨g, hg⟩ | ⟨p0, x0, g, hg⟩ | ⟨hd, p0, x0, hg⟩ | ⟨g, k, hg⟩
  · have hne : Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell g = resetStartSpell p' q :=
      hg.symm.trans h
    exact absurd (Tile.Construction.Travel.TrvLabelDir.char7_eq
        (Tile.Construction.Passes.Lift.Lft1LabelDir.north_c7 g)
      (hne ▸ Tile.Construction.Travel.TrvLabelDir.reset_c7 p' q)) (by decide)
  · have hne : Tile.Construction.Passes.Lift.Lft1Spelling.guidePortSpell p0 x0 g =
      resetStartSpell p' q :=
      hg.symm.trans h
    rcases Tile.Construction.Passes.Lift.Lft1LabelDir.guide_c7 p0 x0 g with hc | hc <;>
      exact absurd (Tile.Construction.Travel.TrvLabelDir.char7_eq hc
        (hne ▸ Tile.Construction.Travel.TrvLabelDir.reset_c7 p' q)) (by decide)
  · have h1 : Tile.Construction.Passes.Lift.Lift1J.spellG
      (Tile.Construction.Passes.Lift.Lift1J.GLab.rdr p0 x0 .reset) =
        Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p0 x0 := rfl
    have hinj : Tile.Construction.Passes.Lift.Lift1J.tag p s b l =
        Tile.Construction.Passes.Lift.Lift1J.GLab.rdr p0 x0 .reset :=
      Tile.Construction.Passes.Delay.SpellFaithful2.spellG_inj
          Tile.Construction.Family.FStationCodebook.liftName
        Tile.Construction.Family.FStationCodebook.liftFinal _ _ hcanon rfl (hg.trans h1.symm)
    exact lift_tag_eq_reset hinj
  · have hne : Tile.Construction.Passes.Lift.Lft1Shear.shearLabel
      (Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell g) k =
        resetStartSpell p' q := hg.symm.trans h
    exact absurd (Tile.Construction.Travel.TrvLabelDir.char7_eq
        (Tile.Construction.Passes.Lift.Lft1LabelDir.shear_c7 _ k)
      (hne ▸ Tile.Construction.Travel.TrvLabelDir.reset_c7 p' q)) (by decide)

/-- The first character of a `Char7`-spelled string. -/
theorem head_of_char7 {c : Char} {L : String} (h : Tile.Construction.Travel.TrvLabelDir.Char7 c L) :
    L.toList[0]? = some 'c' := by
  obtain ⟨rest, hr⟩ := h
  rw [hr]
  rfl

/-- The unused missing-label spelling is never a reset start. -/
theorem missing_ne_reset (p' : Parity) (q : State) :
    ("<missing-crossing>" : String) ≠ resetStartSpell p' q := by
  intro h
  have h1 : ("<missing-crossing>" : String).toList[0]? = some 'c' := by
    rw [h]
    exact head_of_char7 (Tile.Construction.Travel.TrvLabelDir.reset_c7 p' q)
  exact absurd h1 (by decide)

/-- A base LIFT_1 station label at `ym` is never the TRAVEL reset start. -/
theorem lift1_station_base_ne {p : Parity} {s : Tile.Construction.Passes.Lift.Lft1Control.State}
    {b : Bool}
    {en : Tile.Construction.Passes.Lift.Lift1J.Ent} (hen : en ∈
        Tile.Construction.Passes.Lift.Lift1J.ents p b
        (Tile.Construction.Passes.Lift.Lft1Control.written s b))
    {l : Tile.Construction.Passes.Lift.Lift1J.LL} (hl : en.t ym = some l) {p' : Parity} {q : State}
    (hsl : Tile.Construction.Passes.Lift.Lift1J.spellC p s b l = resetStartSpell p' q) : False := by
  have hreset : l = Tile.Construction.Passes.Lift.Lift1J.LL.reset :=
    lift_base_reset hen hl (by rw [Tile.Construction.Passes.Lift.Lift1J.spellG_tag]; exact hsl)
  exact absurd (lft_reset_face p b (Tile.Construction.Passes.Lift.Lft1Control.written s b) en hen ym
    (hl.trans (by rw [hreset]))) (by decide)

/-- **A LIFT_1 station label at `ym` is never the TRAVEL reset start.** -/
theorem lift1_station_ym_ne (p : Parity) (s : Tile.Construction.Passes.Lift.Lft1Control.State)
    (b : Bool)
    (en : Tile.Construction.Passes.Lift.Lift1J.Ent) (hen : en ∈
        Tile.Construction.Passes.Lift.Lift1J.ents p b
        (Tile.Construction.Passes.Lift.Lft1Control.written s b))
    (p' : Parity) (q : State) :
    Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p s b en ym ≠
        some (resetStartSpell p' q) := by
  intro h
  simp only [Tile.Construction.Passes.Lift.Lft1StationOrient.strTile,
      Tile.Construction.Passes.Lift.Lift1J.relabel] at h
  obtain ⟨l, hl, hsl⟩ := Option.map_eq_some_iff.mp h
  cases l with
  | reset =>
      exact absurd (lft_reset_face p b (Tile.Construction.Passes.Lift.Lft1Control.written s b) en
          hen ym hl)
        (by decide)
  | missing =>
      have hok := List.all_eq_true.mp
        (Tile.Construction.Passes.Delay.SpellFaithful2.ents_okL p b
            (Tile.Construction.Passes.Lift.Lft1Control.written s b)) en hen
      have h2 := List.all_eq_true.mp hok ym (Tile.Construction.Passes.Out.BtermLiftJ.mem_dirs ym)
      rw [hl] at h2
      exact absurd h2 (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.okL])
  | shear l0 k =>
      simp only [Tile.Construction.Passes.Lift.Lift1J.spellC,
          Tile.Construction.Passes.Lift.Lift1J.spellW] at hsl
      exact absurd (Tile.Construction.Travel.TrvLabelDir.char7_eq
        (Tile.Construction.Passes.Lift.Lft1LabelDir.shear_c7
            (Tile.Construction.Passes.Lift.Lift1J.spellW (Tile.Construction.Passes.Lift.Lift1J.baseL
            p s b) l0) k)
        (hsl ▸ Tile.Construction.Travel.TrvLabelDir.reset_c7 p' q)) (by decide)
  | lo nxt n => exact lift1_station_base_ne hen hl hsl
  | ln e0 => exact lift1_station_base_ne hen hl hsl
  | bi => exact lift1_station_base_ne hen hl hsl
  | cp => exact lift1_station_base_ne hen hl hsl
  | branch b0 => exact lift1_station_base_ne hen hl hsl
  | q b0 => exact lift1_station_base_ne hen hl hsl
  | d b0 => exact lift1_station_base_ne hen hl hsl
  | sa b0 => exact lift1_station_base_ne hen hl hsl
  | store e0 => exact lift1_station_base_ne hen hl hsl
  | northPath n => exact lift1_station_base_ne hen hl hsl
  | evenJog e0 => exact lift1_station_base_ne hen hl hsl
  | evenDrop e0 => exact lift1_station_base_ne hen hl hsl
  | oddRepair n => exact lift1_station_base_ne hen hl hsl
  | returnPath n => exact lift1_station_base_ne hen hl hsl
  | bridge k0 o => exact lift1_station_base_ne hen hl hsl
  | guide g => exact lift1_station_base_ne hen hl hsl

/-- **A LIFT_1 route label is never the TRAVEL reset start.** -/
theorem lift1_route_ym_ne (p : Parity) (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR)
    (hen : en ∈ Tile.Construction.Passes.Lift.Lift1RouteJ.allE) (p' : Parity) (q : State) :
    Tile.Construction.Passes.Lift.Lft1RouteOrient.rTile p k en ym ≠
        some (resetStartSpell p' q) := by
  intro h
  simp only [Tile.Construction.Passes.Lift.Lft1RouteOrient.rTile,
      Tile.Construction.Passes.Lift.Lift1J.relabel] at h
  obtain ⟨l, hl, hsl⟩ := Option.map_eq_some_iff.mp h
  have key : ∀ (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
      (hsl : Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k l = resetStartSpell p' q),
      False := by
    intro l
    cases l with
    | shear l0 n =>
        intro hsl
        simp only [Tile.Construction.Passes.Lift.Lift1RouteJ.spellR,
            Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR] at hsl
        exact absurd (Tile.Construction.Travel.TrvLabelDir.char7_eq
          (Tile.Construction.Passes.Lift.Lft1LabelDir.shear_c7
            (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
                (Tile.Construction.Passes.Lift.Lift1RouteJ.baseR p k) l0) n)
          (hsl ▸ Tile.Construction.Travel.TrvLabelDir.reset_c7 p' q)) (by decide)
    | missing => intro hsl; exact missing_ne_reset p' q hsl
    | resetStart =>
        intro hsl
        exact Tile.Construction.Family.FReceivingCompat.trv_reset_noL p' q
          (hsl ▸ Tile.Construction.Family.FReceivingCompat.lft_base_hasL p k .resetStart
              (by trivial))
    | tailEdge i =>
        intro hsl
        exact Tile.Construction.Family.FReceivingCompat.trv_reset_noL p' q
          (hsl ▸ Tile.Construction.Family.FReceivingCompat.lft_base_hasL p k (.tailEdge i)
              (by trivial))
    | tailFork =>
        intro hsl
        exact Tile.Construction.Family.FReceivingCompat.trv_reset_noL p' q
          (hsl ▸ Tile.Construction.Family.FReceivingCompat.lft_base_hasL p k .tailFork (by trivial))
    | lowerStart f =>
        intro hsl
        exact Tile.Construction.Family.FReceivingCompat.trv_reset_noL p' q
          (hsl ▸ Tile.Construction.Family.FReceivingCompat.lft_base_hasL p k (.lowerStart f)
              (by trivial))
    | lowerEdge f i =>
        intro hsl
        exact Tile.Construction.Family.FReceivingCompat.trv_reset_noL p' q
          (hsl ▸ Tile.Construction.Family.FReceivingCompat.lft_base_hasL p k (.lowerEdge f i)
              (by trivial))
    | westIn =>
        intro hsl
        exact Tile.Construction.Family.FReceivingCompat.trv_reset_noL p' q
          (hsl ▸ Tile.Construction.Family.FReceivingCompat.lft_base_hasL p k .westIn (by trivial))
    | westEdge i =>
        intro hsl
        exact Tile.Construction.Family.FReceivingCompat.trv_reset_noL p' q
          (hsl ▸ Tile.Construction.Family.FReceivingCompat.lft_base_hasL p k (.westEdge i)
              (by trivial))
    | westArrive =>
        intro hsl
        exact Tile.Construction.Family.FReceivingCompat.trv_reset_noL p' q
          (hsl ▸ Tile.Construction.Family.FReceivingCompat.lft_base_hasL p k .westArrive
              (by trivial))
    | upperStart =>
        intro hsl
        exact Tile.Construction.Family.FReceivingCompat.trv_reset_noL p' q
          (hsl ▸ Tile.Construction.Family.FReceivingCompat.lft_base_hasL p k .upperStart
              (by trivial))
    | headEdge i =>
        intro hsl
        exact Tile.Construction.Family.FReceivingCompat.trv_reset_noL p' q
          (hsl ▸ Tile.Construction.Family.FReceivingCompat.lft_base_hasL p k (.headEdge i)
              (by trivial))
    | launch =>
        intro hsl
        exact Tile.Construction.Family.FReceivingCompat.trv_reset_noL p' q
          (hsl ▸ Tile.Construction.Family.FReceivingCompat.lft_base_hasL p k .launch (by trivial))
  exact key l hsl

/-- **No LIFT_1 tile carries the dormant TRAVEL reset label at `ym`.** -/
theorem lift1_ne_dormant (p' : Parity) (q : State) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.Lft1Shear.lift1Family.stock) :
    t ym ≠ some (resetStartSpell p' q) := by
  rw [Tile.Construction.Passes.Lift.Lft1Shear.lift1Family,
      Tile.Construction.Family.Family.stock_union, Finset.mem_union] at ht
  rcases ht with hst | hrt
  · obtain ⟨p, s, b, en, hen, rfl⟩ :=
      Tile.Construction.Passes.Lift.Lft1StationOrient.mem_station_cases t hst
    exact lift1_station_ym_ne p s b en hen p' q
  · obtain ⟨p, k, en, hen, rfl⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.mem_route_cases t
      hrt
    exact lift1_route_ym_ne p k en hen p' q

/-- **No COPY tile carries the dormant TRAVEL reset label at `ym`.** -/
theorem copy_ne_dormant (p' : Parity) (q : State) (p0 : Parity)
    (j0 : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (bits : List Bool)
    (m : Position 3 × PhysicalTile 3 String)
    (hm : m ∈ Tile.Construction.Passes.Lift.CopyFamily.shearedPass p0 j0 mu bits) :
    m.2 ym ≠ some (resetStartSpell p' q) := by
  intro hface
  have hgood := Tile.Construction.Passes.Lift.LftTravelReceiver.shearMoves_faceGood
    (Tile.Construction.Passes.Lift.CopyFamily.orderedPass p0 j0 mu bits) m hm
  rcases hgood ym (resetStartSpell p' q) hface with
    ⟨c, n, hshear⟩ | ⟨T0, ⟨x, hx, hTx⟩, hface0⟩
  · have hs : Tile.Construction.Travel.TrvLabelDir.Char7 's' (resetStartSpell p' q) := by
      rw [hshear]
      exact Tile.Construction.Passes.Lift.LftTravelReceiver.shearLabel_char7 c n
    exact absurd (Tile.Construction.Travel.TrvLabelDir.char7_eq hs
        (Tile.Construction.Travel.TrvLabelDir.reset_c7 p' q))
      (by decide)
  · rw [← hTx] at hface0
    rcases Tile.Construction.Passes.Lift.LftTravelReceiver.orderedPass_labels p0 j0 mu bits x.1 x.2
        hx ym
      (resetStartSpell p' q) hface0 with htilde | ⟨hezp, -⟩
    · exact noTildeD p' q htilde
    · exact absurd hezp (by decide)

/-- **No LIFT/COPY tile of any frame carries the dormant reset label at `rot f ym`.** -/
theorem lft_ne_dormant (p' : Parity) (q : State) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock) (f j : Fin 4) :
    Tile.Construction.Frames.Frozen.tile j t (Tile.Construction.Travel.TrvStationOrient.rot f ym) ≠
      some (Tile.Construction.Frames.Frozen.label f (resetStartSpell p' q)) := by
  intro face
  have hRecv : Tile.Construction.Travel.TrvLabelDir.RecvDir (resetStartSpell p' q) ym :=
      recvDormant p' q
  have hFS : Tile.Construction.Travel.TrvComponentOrient.FrameSafe (resetStartSpell p' q) :=
    Tile.Construction.Travel.TrvComponentOrient.recvDir_fs hRecv
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  obtain ⟨a, ha, hlabel⟩ := Option.map_eq_some_iff.mp face
  obtain ⟨i, hOrt, -⟩ := Tile.Construction.Passes.Lift.LftCopyGrammar.lftFamily_oriented t ht
  obtain ⟨hframe, hlab⟩ := Tile.Construction.Travel.TrvComponentOrient.frame_eq
    (Tile.Construction.Family.FOrientCore.oriented_fs (R :=
        Tile.Construction.Passes.Lift.LftCopyGrammar.RecvLft)
      Tile.Construction.Passes.Lift.LftCopyGrammar.recvLft_safe hOrt _ a ha) hFS hlabel
  rw [hlab, hframe] at ha
  simp only [Tile.Construction.Travel.TrvStationOrient.rot, Equiv.symm_apply_apply] at ha
  rw [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,
      Tile.Construction.Family.Family.stock_union, Finset.mem_union] at ht
  rcases ht with ht | ht
  · exact lift1_ne_dormant p' q t ht ha
  · obtain ⟨ix, hix⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    obtain ⟨⟨p0, j0, mu, n, u, v⟩, idx⟩ := ix
    have hi : idx.val < (Tile.Construction.Passes.Lift.CopyFamily.shearedPass p0 j0 mu
        (Tile.Construction.Passes.Lift.CopyFamily.sourceBits n u v)).length := idx.isLt
    have hm : ((Tile.Construction.Passes.Lift.CopyFamily.shearedPass p0 j0 mu
        (Tile.Construction.Passes.Lift.CopyFamily.sourceBits n u v))[idx.val]'hi) ∈
        Tile.Construction.Passes.Lift.CopyFamily.shearedPass p0 j0 mu
            (Tile.Construction.Passes.Lift.CopyFamily.sourceBits n u v) :=
      List.getElem_mem hi
    have htile : (((Tile.Construction.Passes.Lift.CopyFamily.shearedPass p0 j0 mu
        (Tile.Construction.Passes.Lift.CopyFamily.sourceBits n u v))[idx.val]'hi).2) = t := by
      have hget := hix
      change ((Tile.Construction.Passes.Lift.CopyFamily.shearedPass p0 j0 mu
            (Tile.Construction.Passes.Lift.CopyFamily.sourceBits n u v)).getD idx.val
            (Tile.Checker.TreeStock.pos 0 0 0, fun _ => none)).2 = t at hget
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hget
      exact hget
    exact copy_ne_dormant p' q p0 j0 mu (Tile.Construction.Passes.Lift.CopyFamily.sourceBits n u v)
        _ hm
      ((congrArg (fun T : PhysicalTile 3 String => T ym) htile).trans ha)

/-! ### The Q6E core

The Q6E source union (even bit stations, retained seal, PROBE stations with the side-zero
fork repair, retained PROBE reset roles) spells every label with a stem that is
prefix-incomparable with the dormant namespace: the north17, guide, edge, `z9-down`, Q6SER and
Q6SEAL roots, the `Q6SER-complete` / `continue` / `terminal` / `dormant-Q6SER.` / `dormant-P`
reset tokens, and the PROBE reset edge phases. -/

/-- A label with a separating stem is outside the dormant namespace, after any suffix. -/
def DPre (ℓ : String) : Prop := ∃ p : String, Sep p dormantHeads ∧ p.toList <+: ℓ.toList

theorem DPre.not_headIn {ℓ : String} (h : DPre ℓ) : ¬ HeadIn dormantHeads ℓ := by
  obtain ⟨p, hs, hp⟩ := h
  rintro ⟨hd, hmem, hpre⟩
  obtain ⟨h1, h2⟩ := hs hd hmem
  rcases List.prefix_or_prefix_of_prefix hp hpre with h' | h'
  · exact h1 h'
  · exact h2 h'

/-- A separating stem survives an appended suffix. -/
theorem DPre.append {a : String} (h : DPre a) (x : String) : DPre (a ++ x) := by
  obtain ⟨p, hs, hp⟩ := h
  exact ⟨p, hs, by rw [String.toList_append]; exact hp.trans (List.prefix_append _ _)⟩

theorem dpre_lit {ℓ : String} (h : Sep ℓ dormantHeads) : DPre ℓ :=
  ⟨ℓ, h, by simp⟩

theorem dpre_append {p : String} (h : Sep p dormantHeads) (x : String) : DPre (p ++ x) :=
  ⟨p, h, by rw [String.toList_append]; exact List.prefix_append _ _⟩

/-- Close a spelled label: fold the leading literal, right-associate, and take the literal
itself when it separates from the dormant heads. -/
macro "dpre_tac" : tactic =>
  `(tactic| (try (simp only [← String.append_assoc, String.reduceAppend])
             try (simp only [String.append_assoc])
             first
             | exact dpre_lit (by decide)
             | exact dpre_append (by decide) _))

/-! #### The even station grammar -/

/-- Every spelling of the even label grammar is outside the dormant namespace. -/
theorem labelSpell_dpre (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    DPre (Tile.Construction.Prefix.Spelling.labelSpell l) := by
  cases l with
  | north g =>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
      cases g <;>
        (first
         | (dsimp only [Tile.Construction.Prefix.Spelling.northPortSpell,
             Tile.Construction.Prefix.Spelling.northBase]
            dpre_tac)
         | (dsimp only [Tile.Construction.Prefix.Spelling.northPortSpell]
            dpre_tac))
  | downDown g =>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
      dpre_tac
  | entryRoute =>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
      dpre_tac
  | guide p s port =>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
      cases port <;>
        (dsimp only [Tile.Construction.Prefix.Spelling.guidePortSpell]
         dpre_tac)
  | resetStart p key =>
      cases key with
      | complete =>
          dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
              Tile.Construction.Prefix.Spelling.resetKeySpell]
          cases p
          · simp only [Tile.Construction.Prefix.Spelling.paritySpell, Bool.false_eq_true, if_false]
            dpre_tac
          · simp only [Tile.Construction.Prefix.Spelling.paritySpell, if_true]
            dpre_tac
      | dormant s =>
          obtain ⟨r, hr⟩ := Tile.Construction.Prefix.EvenSourceLabels.q6ser_name_stem s
          cases p
          · dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
              Tile.Construction.Prefix.Spelling.resetKeySpell]
            rw [hr]
            simp only [Tile.Construction.Prefix.Spelling.paritySpell, Bool.false_eq_true, if_false]
            dpre_tac
          · dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
              Tile.Construction.Prefix.Spelling.resetKeySpell]
            rw [hr]
            simp only [Tile.Construction.Prefix.Spelling.paritySpell, if_true]
            dpre_tac
  | doubleIn p s b =>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
      dpre_tac
  | doubleOut p s b =>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
      dpre_tac
  | doubleEdge p s b i =>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
      dpre_tac
  | markIn p s =>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
      dpre_tac
  | markEdge p s i =>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
      dpre_tac
  | backwriteIn =>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
      dpre_tac
  | backwriteEdge i =>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
      dpre_tac
  | backwriteResume =>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
      dpre_tac

/-- The even spelling agrees with the plain one except at the two private BACKWRITE ports. -/
theorem evenSpell_dpre (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    DPre (Tile.Construction.Prefix.EvenStation.evenSpell l) := by
  cases l with
  | backwriteIn =>
      dsimp only [Tile.Construction.Prefix.EvenStation.evenSpell,
          Tile.Construction.Prefix.EvenStation.backwriteIn]
      dpre_tac
  | backwriteResume =>
      dsimp only [Tile.Construction.Prefix.EvenStation.evenSpell,
          Tile.Construction.Prefix.EvenStation.backwriteResume]
      dpre_tac
  | north g => exact labelSpell_dpre (.north g)
  | downDown g => exact labelSpell_dpre (.downDown g)
  | entryRoute => exact labelSpell_dpre .entryRoute
  | guide p s port => exact labelSpell_dpre (.guide p s port)
  | resetStart p key => exact labelSpell_dpre (.resetStart p key)
  | doubleIn p s b => exact labelSpell_dpre (.doubleIn p s b)
  | doubleOut p s b => exact labelSpell_dpre (.doubleOut p s b)
  | doubleEdge p s b i => exact labelSpell_dpre (.doubleEdge p s b i)
  | markIn p s => exact labelSpell_dpre (.markIn p s)
  | markEdge p s i => exact labelSpell_dpre (.markEdge p s i)
  | backwriteEdge i => exact labelSpell_dpre (.backwriteEdge i)

theorem backwriteEdge_dpre (i : Nat) :
    DPre (Tile.Construction.Prefix.EvenStation.backwriteEdge i) := by
  dsimp only [Tile.Construction.Prefix.EvenStation.backwriteEdge]
  dpre_tac

/-- A spelled even tile face is outside the dormant namespace. -/
theorem spellTile_dpre {t : PhysicalTile 3 Tile.Construction.Prefix.PrefixStructuralReader.Label}
    (e : Direction 3) (ℓ : String) (h : Tile.Construction.Prefix.EvenStation.spellTile t e =
        some ℓ) :
    DPre ℓ := by
  obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact evenSpell_dpre l

/-- Every face label of an even station piece is outside the dormant namespace. -/
theorem stationPiece_dpre (s : Tile.Construction.Prefix.State.State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (hm : (q, t) ∈ Tile.Construction.Prefix.EvenStation.stationPiece s
        b)
    (e : Direction 3) (ℓ : String) (h : t e = some ℓ) : DPre ℓ := by
  simp only [Tile.Construction.Prefix.EvenStation.stationPiece, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨⟨q0, t0⟩, -, he⟩ := List.mem_map.mp hm
    cases he
    exact spellTile_dpre e ℓ h
  · obtain ⟨i, -, he⟩ := List.mem_map.mp (Tile.Construction.Prefix.PrefixeTypedEven.mem_ite_nil hm)
    cases he
    exact Tile.Construction.Prefix.PrefixeTypedEven.detour_cases DPre
      (by
        dsimp only [Tile.Construction.Prefix.EvenStation.backwriteIn]
        dpre_tac)
      (by
        dsimp only [Tile.Construction.Prefix.EvenStation.backwriteResume]
        dpre_tac)
      (fun k => backwriteEdge_dpre k) i e ℓ h
  · obtain ⟨⟨q0, t0⟩, -, he⟩ := List.mem_map.mp hm
    cases he
    exact spellTile_dpre e ℓ h

/-- Every face label of the even station family is outside the dormant namespace. -/
theorem station_dpre (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.EvenStation.family.stock) (e : Direction 3) (ℓ : String)
    (h : t e = some ℓ) : DPre ℓ := by
  change t ∈ Tile.Construction.Prefix.EvenStation.recipe.family.stock at ht
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
    Tile.Construction.Prefix.Index.Recipe.mem_stock_iff] at ht
  obtain ⟨i, rfl⟩ := ht
  exact stationPiece_dpre i.1.1 i.1.2 _ _ (List.getElem_mem i.2.isLt) e ℓ h

/-! #### The PROBE station grammar -/

/-- Every spelling of the PROBE label grammar is outside the dormant namespace. -/
theorem probeLabel_dpre (l : Tile.Construction.Prefix.ProbeReader.Label) :
    DPre (Tile.Construction.Prefix.ProbeReader.labelSpell l) := by
  cases l with
  | north g =>
      dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell]
      cases g <;>
        (first
         | (dsimp only [Tile.Construction.Prefix.ProbeReader.northPortSpell,
              Tile.Construction.Prefix.ProbeReader.northBase]
            dpre_tac)
         | (dsimp only [Tile.Construction.Prefix.ProbeReader.northPortSpell]
            dpre_tac))
  | guide p s port =>
      dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell]
      cases port <;>
        (dsimp only [Tile.Construction.Prefix.ProbeReader.guidePortSpell]
         dpre_tac)
  | resetStart p key =>
      cases key with
      | continueKey =>
          dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
              Tile.Construction.Prefix.ProbeReader.resetKeySpell]
          cases p
          · simp only [Tile.Construction.Prefix.ProbeReader.paritySpell, Bool.false_eq_true,
              if_false]
            dpre_tac
          · simp only [Tile.Construction.Prefix.ProbeReader.paritySpell, if_true]
            dpre_tac
      | terminalKey =>
          dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
              Tile.Construction.Prefix.ProbeReader.resetKeySpell]
          cases p
          · simp only [Tile.Construction.Prefix.ProbeReader.paritySpell, Bool.false_eq_true,
              if_false]
            dpre_tac
          · simp only [Tile.Construction.Prefix.ProbeReader.paritySpell, if_true]
            dpre_tac
      | dormant s =>
          obtain ⟨r, hr⟩ := Tile.Construction.Prefix.PrefixeTypedProbe.probe_name_stem s
          cases p
          · dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
              Tile.Construction.Prefix.ProbeReader.resetKeySpell]
            rw [hr]
            simp only [Tile.Construction.Prefix.ProbeReader.paritySpell, Bool.false_eq_true,
                if_false]
            dpre_tac
          · dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
              Tile.Construction.Prefix.ProbeReader.resetKeySpell]
            rw [hr]
            simp only [Tile.Construction.Prefix.ProbeReader.paritySpell, if_true]
            dpre_tac

/-! #### The retained seal -/

theorem sealSpell_dpre (p : Tile.Construction.Prefix.SealLN.Port) :
    DPre (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p) := by
  cases p with
  | edge ph i =>
      dsimp only [Tile.Construction.Prefix.Lo3PrefixEven.sealSpell]
      dpre_tac
  | forkIn =>
      dsimp only [Tile.Construction.Prefix.Lo3PrefixEven.sealSpell]
      dpre_tac
  | continuePort =>
      dsimp only [Tile.Construction.Prefix.Lo3PrefixEven.sealSpell]
      dpre_tac
  | stopPort =>
      dsimp only [Tile.Construction.Prefix.Lo3PrefixEven.sealSpell]
      dpre_tac
  | originalReset =>
      dsimp only [Tile.Construction.Prefix.Lo3PrefixEven.sealSpell,
          Tile.Construction.Prefix.Stitch.resetEntry]
      dpre_tac
  | directReturn =>
      dsimp only [Tile.Construction.Prefix.Lo3PrefixEven.sealSpell,
          Tile.Construction.Prefix.Stitch.returnExit]
      dpre_tac
  | launch => exact probeLabel_dpre (.north (.lo true .head 3))

/-- Every face label of the retained seal is outside the dormant namespace. -/
theorem seal_dpre (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.stock) (d : Direction 3)
        (ℓ : String)
    (h : t d = some ℓ) : DPre ℓ := by
  obtain ⟨r, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact sealSpell_dpre p

/-! #### The PROBE stations and the retained PROBE reset roles -/

/-- Every face label of a repaired PROBE station tile is outside the dormant namespace. -/
theorem probeStation_dpre (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock) (d : Direction 3) (ℓ : String)
    (h : t d = some ℓ) : DPre ℓ := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change Tile.Construction.FrameZero.Probe.repair
    (Tile.Construction.Prefix.ProbeReader.physicalSpell
        (Tile.Construction.Prefix.ProbeFamily.stationFamily.gen i)) d =
      some ℓ at h
  generalize Tile.Construction.Prefix.ProbeFamily.stationFamily.gen i = a at h
  rcases Tile.Construction.Prefix.PrefixeTypedProbe.repair_face _ _ _ h with h' | ⟨ℓ0, h'', heq⟩
  · obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp h'
    exact probeLabel_dpre l
  · obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp h''
    exact heq ▸ (probeLabel_dpre l).append "#side0"

/-- Every retained PROBE reset spelling is outside the dormant namespace. -/
theorem resetPort_dpre (p : Tile.Construction.Prefix.ProbeResetLN.Port) :
    DPre (Tile.Construction.Prefix.ProbeResetLN.spell p) := by
  cases p with
  | edge ph i =>
      dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
          Tile.Construction.Prefix.ProbeResetLN.phaseStem]
      dpre_tac
  | continueIn q =>
      dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
      cases q <;>
        (simp only [Tile.Construction.Prefix.ProbeReader.paritySpell, if_true, Bool.false_eq_true,
            if_false]
         dpre_tac)
  | terminalIn q =>
      dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
      cases q <;>
        (simp only [Tile.Construction.Prefix.ProbeReader.paritySpell, if_true, Bool.false_eq_true,
            if_false]
         dpre_tac)
  | tailFork q =>
      dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
      dpre_tac
  | lower q first =>
      dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
      dpre_tac
  | westIn q =>
      dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
      dpre_tac
  | arrive q =>
      dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
      dpre_tac
  | upper q =>
      dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
      dpre_tac
  | launch q => exact probeLabel_dpre (.north (.lo (!q) .head 3))
  | r2 =>
      dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
      dpre_tac

/-- Every face label of the retained PROBE reset roles is outside the dormant namespace. -/
theorem resetFamily_dpre (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock) (d : Direction 3) (ℓ : String)
    (h : t d = some ℓ) : DPre ℓ := by
  obtain ⟨r, -, rfl⟩ := (Tile.Construction.FrameZero.Probe.mem_reset_stock t).mp ht
  change (Tile.Construction.Prefix.ProbeResetLN.typedFaces r d).map
      Tile.Construction.Prefix.ProbeResetLN.spell =
    some ℓ at h
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact resetPort_dpre p

/-! #### The whole Q6E source -/

/-- **No Q6E source face label lies in the dormant namespace.** -/
theorem q6e_sourceBase_dpre (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock) (d : Direction 3)
        (ℓ : String)
    (h : t d = some ℓ) : DPre ℓ := by
  rcases (Tile.Construction.Prefix.PrefixeTypedFamily.mem_base_stock t).mp ht with ht | ht | ht | ht
  · exact station_dpre t ht d ℓ h
  · exact seal_dpre t ht d ℓ h
  · exact probeStation_dpre t ht d ℓ h
  · exact resetFamily_dpre t ht d ℓ h

/-- **The Q6E family carries no dormant reset label on any face, in any frame.** -/
theorem free_q6e (j : Fin 4) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family
        (.q6e j)) := by
  intro x hx d ℓ hℓ
  change x ∈ (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).stock at hx
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hx
  change (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).gen i d = some ℓ at hℓ
  obtain ⟨t, hmem, d0, ℓ0, hℓ0, rfl⟩ := Tile.Construction.Prefix.EvenSourceLabels.family_face j i d
      ℓ hℓ
  exact ((q6e_sourceBase_dpre t hmem d0 ℓ0 hℓ0).append
      (Tile.Construction.Frames.Frozen.suffix j)).not_headIn

/-! ### The Z10B component

The seed and DROP blocks already carry a `zheads` stem, and `zheads` separates from the
dormant namespace.  The core block (odd stations, working reset, periodic return, odd seal,
PROBE stations, PROBE reset) is walked with the same separating-stem predicate re-aimed at
`dormantHeads`. -/

/-- A label with a `dormantHeads`-separating stem. -/
def ZStem (l : String) : Prop := ∃ p rest, Sep p dormantHeads ∧ l = p ++ rest

theorem ZStem.lit {l : String} (h : Sep l dormantHeads) : ZStem l := ⟨l, "", h, by simp⟩

theorem ZStem.append {l : String} (h : ZStem l) (x : String) : ZStem (l ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc⟩

theorem ZStem.outside {l : String} (h : ZStem l) : ¬ HeadIn dormantHeads l := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact not_headIn_of_sep hp

theorem DPre.to_zstem {l : String} (h : DPre l) : ZStem l := by
  obtain ⟨p, hs, hp⟩ := h
  obtain ⟨t, ht⟩ := hp
  refine ⟨p, String.ofList t, hs, ?_⟩
  apply String.toList_injective
  rw [String.toList_append, String.toList_ofList]
  exact ht.symm

macro "zstem_tac" : tactic =>
  `(tactic| repeat (first | exact ZStem.lit (by decide) | apply ZStem.append))

abbrev FaceZ (F : Tile.Construction.Family.Family String) : Prop :=
    F.FaceLabelsIn (fun _ l => ZStem l)

open Tile.Construction.Family.AlphabetPresenter.Z10BT (q6_sourceName_pre probe_sourceName_pre)

/-- Every typed even station label has a separating stem. -/
theorem q6_label_t (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    ZStem (Tile.Construction.Prefix.Spelling.labelSpell l) :=
  (labelSpell_dpre l).to_zstem

/-- Every typed PROBE station label has a separating stem. -/
theorem probe_label_t (l : Tile.Construction.Prefix.ProbeReader.Label) :
    ZStem (Tile.Construction.Prefix.ProbeReader.labelSpell l) :=
  (probeLabel_dpre l).to_zstem

theorem reset_namespace_t (l : String) :
    ZStem (Tile.Construction.Prefix.WorkingReset.namespaceReset l) := by
  dsimp only [Tile.Construction.Prefix.WorkingReset.namespaceReset]
  zstem_tac

theorem reset_first_t (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    ZStem (Tile.Construction.Prefix.WorkingReset.firstLabel a) := by
  cases a <;>
    (dsimp only [Tile.Construction.Prefix.WorkingReset.firstLabel,
      Tile.Construction.Prefix.WorkingReset.resetEntry,
      Tile.Construction.Prefix.WorkingReset.namespaceReset]; try simp only []) <;> zstem_tac

theorem reset_final_t (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    ZStem (Tile.Construction.Prefix.WorkingReset.finalLabel a) := by
  cases a <;>
    (dsimp only [Tile.Construction.Prefix.WorkingReset.finalLabel,
      Tile.Construction.Prefix.WorkingReset.returnEntry,
      Tile.Construction.Prefix.WorkingReset.namespaceReset]; try simp only []) <;> zstem_tac

theorem reset_edge_t (a : Tile.Construction.Prefix.Stitch.ResetPhase) (k : Nat) :
    ZStem (Tile.Construction.Prefix.WorkingReset.edge a k) := by
  dsimp only [Tile.Construction.Prefix.WorkingReset.edge,
      Tile.Construction.Prefix.WorkingReset.namespaceReset]
  zstem_tac

theorem reset_role_t (r : Tile.Construction.Prefix.WorkingReset.ResetRole)
    (e : Direction 3) (l : String)
    (h : Tile.Construction.Prefix.WorkingReset.faces r e = some l) : ZStem l := by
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

theorem return_port_t (a : Tile.Construction.Prefix.Return.Port) :
    ZStem (Tile.Construction.Prefix.Return.spell a) := by
  cases a <;>
    (dsimp only [Tile.Construction.Prefix.Return.spell,
      Tile.Construction.Prefix.Return.lab]; try simp only []) <;> zstem_tac

theorem probe_reset_port_t (a : Tile.Construction.Prefix.ProbeResetLN.Port) :
    ZStem (Tile.Construction.Prefix.ProbeResetLN.spell a) :=
  (resetPort_dpre a).to_zstem

theorem seal_port_t (a : Tile.Construction.Prefix.SealLN.Port) :
    ZStem (Tile.Construction.Prefix.SealLN.spell a) := by
  cases a with
  | launch => exact probe_label_t (.north (.lo false .head 3))
  | _ =>
    (dsimp only [Tile.Construction.Prefix.SealLN.spell,
      Tile.Construction.Prefix.SealLN.oddNamespace,
      Tile.Construction.Prefix.WorkingReset.resetEntry,
      Tile.Construction.Prefix.WorkingReset.returnExit]; try simp only [])
    zstem_tac

theorem core_t : FaceZ Tile.Construction.FrameZero.Core.coreFamily := by
  intro i e l h
  rcases i with i | i | i | i | i | i
  · change (Tile.Construction.Prefix.OddFamily.stationTile i e).map
      Tile.Construction.Prefix.Spelling.labelSpell = some l at h
    obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact q6_label_t m
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.WorkingReset.recipe.gen_surjective i
    change Tile.Construction.Prefix.WorkingReset.recipe.gen i e = some l at h
    rw [← hr] at h
    exact reset_role_t r e l h
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.Return.recipe.gen_surjective i
    change Tile.Construction.Prefix.Return.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Tile.Construction.Prefix.Return.typedFaces r e).map
      Tile.Construction.Prefix.Return.spell = some l at h
    obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact return_port_t m
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.SealLN.recipe.gen_surjective i
    change Tile.Construction.Prefix.SealLN.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Tile.Construction.Prefix.SealLN.typedFaces r e).map
      Tile.Construction.Prefix.SealLN.spell = some l at h
    obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact seal_port_t m
  · change Tile.Construction.FrameZero.Probe.repair
      (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) e = some l at h
    have hbase : ∀ f m, (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) f = some m →
        ZStem m := by
      intro f m hm
      obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.mp hm
      exact probe_label_t a
    unfold Tile.Construction.FrameZero.Probe.repair at h
    split at h
    · simp only [Tile.Construction.Prefix.InventoryRepair.sideZeroFork] at h
      split_ifs at h
      · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
        exact (hbase _ m hm).append _
      · exact hbase e l h
    · exact hbase e l h
  · change (Tile.Construction.Prefix.ProbeResetLN.typedFaces i.val e).map
      Tile.Construction.Prefix.ProbeResetLN.spell = some l at h
    obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact probe_reset_port_t m

/-- **The Z10B family carries no dormant reset label on any face, in any frame.** -/
theorem free_z10b (j : Fin 4) :
    Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family
        (.z10b j)) := by
  intro x hx e ℓ hℓ
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hx
  obtain ⟨a, source, render⟩ := Tile.Construction.Labels.LabelOwnershipR1FrameZero.installed_sound j
      i e ℓ hℓ
  rw [← render]
  intro hd
  rcases source with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
  · exact not_headIn_of_stemIn
      (P := Tile.Construction.Travel.TrvStationRegistration.QueryHeads.Z10Source.zheads)
      (by stem_sep)
      ((Tile.Construction.Travel.TrvStationRegistration.QueryHeads.Z10Source.seed_stem _
        (Tile.Construction.Family.Family.gen_mem_stock Tile.Construction.FrameZero.Seed.family k) _
            a hk).append
        (Tile.Construction.Frames.Frozen.suffix j)) hd
  · exact not_headIn_of_stemIn
      (P := Tile.Construction.Travel.TrvStationRegistration.QueryHeads.Z10Source.zheads)
      (by stem_sep)
      ((Tile.Construction.Travel.TrvStationRegistration.QueryHeads.Z10Source.drop_stem _
        (Tile.Construction.Family.Family.gen_mem_stock Tile.Construction.FrameZero.Drop.family k) _
            a hk).append
        (Tile.Construction.Frames.Frozen.suffix j)) hd
  · exact ((core_t k _ a hk).append (Tile.Construction.Frames.Frozen.suffix j)).outside hd

/-! ### The seam forks and the whole star stock

The P5 seam forks replace exactly one face (the terminal seam) and retain the old Z10B fork
elsewhere; the retained side is a `.z10b` tile.  Fresh replacement tiles carry a bang stem.
Hence no tile of `starInventory.stock` answers a dormant reset label on `rot f ym`. -/

/-- **No P5 seam fork answers the dormant reset label.** -/
theorem seam_ne_dormant (j : Fin 4) (b : Bool) (p : Parity) (s : State)
    (hs : ∀ k : Key, finalKey s ≠ some (.live k)) (f : Fin 4) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamFork j b
        (Tile.Construction.Travel.TrvStationOrient.rot f ym) ≠
      some (Tile.Construction.Frames.Frozen.label f (resetStartSpell p s)) := by
  intro face
  have hhead : HeadIn dormantHeads (Tile.Construction.Frames.Frozen.label f
      (resetStartSpell p s)) :=
    headIn_append' (dormant_head p s hs) _
  by_cases output : Tile.Construction.Travel.TrvStationOrient.rot f ym =
      Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir j
  · rw [output, Tile.Construction.FrameZero.ApexSeamRepair.seamFork_output] at face
    have same := Option.some.inj face
    rw [← same] at hhead
    exact not_headIn_of_stemIn (P := Tile.Construction.Family.OwnedFamHeads.seamStems)
      (by stem_sep) (Tile.Construction.Family.OwnedFamHeads.seam_grammar (j + 2) b) hhead
  · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output j b _ output] at face
    have old : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j b ∈
        (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b j)).stock := by
      change Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j b ∈
        (Tile.Construction.Frames.Frozen.family j
            Tile.Construction.FrameZero.Z10BStructural.base).stock
      exact Tile.Construction.FrameZero.ApexSeamRepair.oldFork_mem_framed_base j b
    have hz := free_z10b j (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j b) old
      (Tile.Construction.Travel.TrvStationOrient.rot f ym)
          (Tile.Construction.Frames.Frozen.label f (resetStartSpell p s)) face
    exact hz hhead

/-- **No non-`F` catalogue family answers the dormant reset label.** -/
theorem nonF_ne_dormant (family : Tile.Construction.Labels.Inventory.Fam)
    (nonF : ∀ j, family ≠ .f j)
    (t : PhysicalTile 3 String) (owned : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        family).stock)
    (e : Direction 3) (p : Parity) (s : State)
    (hs : ∀ k : Key, finalKey s ≠ some (.live k)) (f : Fin 4) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label f (resetStartSpell p s)) := by
  have hfree : Free (HeadIn dormantHeads) (Tile.Construction.Labels.Inventory.r5Inventory.family
      family) := by
    by_cases hd : ∃ j, family = .q6d j
    · obtain ⟨j, rfl⟩ := hd
      exact free_q6d j
    by_cases he : ∃ j, family = .q6e j
    · obtain ⟨j, rfl⟩ := he
      exact free_q6e j
    by_cases hz : ∃ j, family = .z10b j
    · obtain ⟨j, rfl⟩ := hz
      exact free_z10b j
    · exact regular_free family nonF (fun j h => hd ⟨j, h⟩) (fun j h => he ⟨j, h⟩)
        (fun j h => hz ⟨j, h⟩)
  intro equal
  exact hfree t owned e _ equal (headIn_append' (dormant_head p s hs) _)

/-- **No `F` component tile answers the dormant reset label**, in any frame pair. -/
theorem f_ne_dormant (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (Tile.Construction.Family.F0.family j).stock) (p : Parity) (s : State)
    (hs : ∀ k : Key, finalKey s ≠ some (.live k)) (f : Fin 4) :
    t (Tile.Construction.Travel.TrvStationOrient.rot f ym) ≠
      some (Tile.Construction.Frames.Frozen.label f (resetStartSpell p s)) := by
  rw [Tile.Construction.Passes.Delay.DepositOldBoundary.F_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with (((ht | ht) | ht) | ht) | ht
  · rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.component_stock] at ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    exact trv_ne_dormant p s hs u hu f j
  · exact dly_ne_dormant j t ht p s f
  · change t ∈ (((Tile.Construction.Passes.Lift.CopyFamily.lftFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) j).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.plain_component_stock] at ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    exact lft_ne_dormant p s u hu f j
  · change t ∈ (((Tile.Construction.Passes.Tdm.PassFamily.componentFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) j).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.plain_component_stock] at ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    exact tdm_ne_dormant p s u hu f j
  · change t ∈ (((Tile.Construction.Family.F0Tdn.componentFamily.lift
      (Tile.Construction.Family.FrameAction.tag0 String)).frame
      (Tile.Construction.Family.FrameAction.standard String) j).lift
          Tile.Construction.Family.F0TaggedCore.render).stock at ht
    rw [Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.plain_component_stock] at ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    exact tdn_ne_dormant p s hs u hu f j

/-- **No tile of the installed star stock carries the dormant reset label on `rot f ym`.** -/
theorem dormant_no_receiver (f : Fin 4) (p : Parity) (s : State)
    (hs : ∀ k : Key, finalKey s ≠ some (.live k)) :
    ∀ u, u ∈ starInventory.stock → u (Tile.Construction.Travel.TrvStationOrient.rot f ym) ≠
      some (Tile.Construction.Frames.Frozen.label f (resetStartSpell p s)) := by
  intro u hu
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff u).mp hu with
      ⟨old, -⟩ | fresh
  · rcases (Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff u).mp old with
      ⟨original, -⟩ | ⟨j, b, -, rfl⟩
    · obtain ⟨family, source⟩ := Tile.Construction.Family.Inventory.mem_stock.mp original
      by_cases isF : ∃ j, family = .f j
      · obtain ⟨j, rfl⟩ := isF
        exact f_ne_dormant j u source p s hs f
      · exact nonF_ne_dormant family (fun j eq => isF ⟨j, eq⟩) u source
          (Tile.Construction.Travel.TrvStationOrient.rot f ym) p s hs f
    · exact seam_ne_dormant j b p s hs f
  · exact new_ne_dormant u fresh p s hs f

/-! ### The case -/

theorem station_case (f : Fin 4) (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : EnOk p s b en)
    (hmem : StarOk (Tile.Construction.Frames.Frozen.tile f
        (Tile.Construction.Travel.TrvStationOrient.strTile p s b en))) :
    Case (.station f p s b en hen hmem) :=
  station_case_aux dormant_no_receiver f p s b en hen hmem

/-- **The whole cone law of the row-21 block.** -/
theorem case : ∀ s : Src, Case s
  | .station f p s b en hen hmem => station_case f p s b en hen hmem
  | .role f p k r hmem => role_case f p k r hmem
  | .tail f p k hmem => tail_case f p k hmem

end Tile.Construction.Orientation.Trv

#print axioms Tile.Construction.Orientation.Trv.case
#print axioms Tile.Construction.Orientation.Trv.regular_free
#print axioms Tile.Construction.Orientation.Trv.free_q6d
#print axioms Tile.Construction.Orientation.Trv.lft_ne_dormant
#print axioms Tile.Construction.Orientation.Trv.seam_ne_dormant
#print axioms Tile.Construction.Orientation.Trv.nonF_ne_dormant
#print axioms Tile.Construction.Orientation.Trv.f_ne_dormant
#print axioms Tile.Construction.Orientation.Trv.dormant_no_receiver
#print axioms Tile.Construction.Orientation.Trv.station_case
#print axioms Tile.Construction.Orientation.Trv.hin
#print axioms Tile.Construction.Orientation.Trv.tile_mem
#print axioms Tile.Construction.Orientation.Trv.hinOK
#print axioms Tile.Construction.Orientation.Trv.tail_case
#print axioms Tile.Construction.Orientation.Trv.role_case
#print axioms Tile.Construction.Orientation.Trv.trv_lu_child
#print axioms Tile.Construction.Orientation.Trv.tdm_launch_child
#print axioms Tile.Construction.Orientation.Trv.tdn_launch_child
#print axioms Tile.Construction.Orientation.Trv.hasEnt_spec
#print axioms Tile.Construction.Orientation.Trv.lo_level_bound
#print axioms Tile.Construction.Orientation.Trv.station_child
#print axioms Tile.Construction.Orientation.Trv.recvR_of_port
#print axioms Tile.Construction.Orientation.Trv.guide_entry
#print axioms Tile.Construction.Orientation.Trv.guide_port_entry
#print axioms Tile.Construction.Orientation.Trv.spellT_reset
#print axioms Tile.Construction.Orientation.Trv.reset_spell_live
#print axioms Tile.Construction.Orientation.Trv.reset_child_live
#print axioms Tile.Construction.Orientation.Trv.lo_false_level
#print axioms Tile.Construction.Orientation.Trv.station_child_has
#print axioms Tile.Construction.Orientation.Trv.station_case_aux
#print axioms Tile.Construction.Orientation.Trv.dormant_head
#print axioms Tile.Construction.Orientation.Trv.recvDormant
#print axioms Tile.Construction.Orientation.Trv.noTildeD
#print axioms Tile.Construction.Orientation.Trv.keyName_cons
#print axioms Tile.Construction.Orientation.Trv.resetTokenSpell_cons
#print axioms Tile.Construction.Orientation.Trv.resetStart_ne_dormant
#print axioms Tile.Construction.Orientation.Trv.endsBr_reset
#print axioms Tile.Construction.Orientation.Trv.port_ne_dormant
#print axioms Tile.Construction.Orientation.Trv.spellG_tag_ne_dormant
#print axioms Tile.Construction.Orientation.Trv.trv_ne_dormant
#print axioms Tile.Construction.Orientation.Trv.root_prefix_dormant
#print axioms Tile.Construction.Orientation.Trv.ne_dormant_of_sep
#print axioms Tile.Construction.Orientation.Trv.gate_recv_base
#print axioms Tile.Construction.Orientation.Trv.mode_marker_dormant
#print axioms Tile.Construction.Orientation.Trv.tilde_frame_dormant
#print axioms Tile.Construction.Orientation.Trv.boundary_ne_dormant
#print axioms Tile.Construction.Orientation.Trv.dly_ne_dormant
#print axioms Tile.Construction.Orientation.Trv.tdm_ne_dormant
#print axioms Tile.Construction.Orientation.Trv.tdnTokens_sep
#print axioms Tile.Construction.Orientation.Trv.tdn_reset_stem
#print axioms Tile.Construction.Orientation.Trv.tdn_reset_ne_dormant
#print axioms Tile.Construction.Orientation.Trv.tdn_station_of_head
#print axioms Tile.Construction.Orientation.Trv.tdn_route_of_head
#print axioms Tile.Construction.Orientation.Trv.tdn_station_ne
#print axioms Tile.Construction.Orientation.Trv.tdn_route_ne
#print axioms Tile.Construction.Orientation.Trv.tdn_ne_dormant
#print axioms Tile.Construction.Orientation.Trv.fresh_head_dormant
#print axioms Tile.Construction.Orientation.Trv.new_ne_dormant
#print axioms Tile.Construction.Orientation.Trv.lftResetOnlyYp_true
#print axioms Tile.Construction.Orientation.Trv.lft_reset_face
#print axioms Tile.Construction.Orientation.Trv.lift_tag_eq_reset
#print axioms Tile.Construction.Orientation.Trv.lift_base_reset
#print axioms Tile.Construction.Orientation.Trv.head_of_char7
#print axioms Tile.Construction.Orientation.Trv.missing_ne_reset
#print axioms Tile.Construction.Orientation.Trv.lift1_station_base_ne
#print axioms Tile.Construction.Orientation.Trv.lift1_station_ym_ne
#print axioms Tile.Construction.Orientation.Trv.lift1_route_ym_ne
#print axioms Tile.Construction.Orientation.Trv.lift1_ne_dormant
#print axioms Tile.Construction.Orientation.Trv.copy_ne_dormant

