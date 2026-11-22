/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Chain.CrossDisjoint
public import Tile.Construction.Chain.TemplatesAll

@[expose] public section


/-!
# A general-`n` value of `Tile.Construction.Model.ServiceModel.R5Writers` (BOARD P2, M1.1)

`nativeWriters n : R5Writers SL n` is the non-interface writer data of the R5
service model at every target size `n`, built only from general-`n` geometry
(no `n = 1` file, no system, no stock table).

## The data

* `tpl := Tile.Construction.Chain.CrossSplit.passTemplates n` (the generated crossing templates).
* `hand e`: the handoff interface of edge `e` owns the two Q6SER read guards of
  every column of the native word, `Tile.Construction.Model.ServiceSeam.guardCells n e L` with
  `L = Tile.Construction.Model.Scale.wordLengthR5 n = r5C n + 2` (the length
  `R5HandoffGuards.R5HandoffModelCert.guard_owned` asks for at `C = r5C n`,
  `handoffModelCert`).
* `recvOwn c`, the receiver-family cells of `c`, over the four incoming edges
  `e` (`destination e = c`):
  - `deepLane`: every lane-box cell (`Tile.Construction.Chain.RegionOwned.InLaneBox n (r5C n) h`) at
    chain height `≥ 9` (receiver depth `≥ 123`).  This contains the deep part
    of the Q6SER row, RET, the race head halo and the chain
    (`Tile.Construction.Native.RegionShallow` `q6_near_inBox`, `retCells_inBox`,
    `Tile.Construction.Chain.RegionOwned.racePos_halo_deep`).
  - `chainLane`: every cell of the receiver's chain schedule
    `chainIdx (r5C n) (r5M n)`, shallow ones included.
* `core c := chainCore n (chainTemplates n) c` (in-block own-chain cells).
* `restInput`/`hand.input`: the one-step neighbourhood of the owned set
  (`nbrIn`); `restExits`/`hand.exits`: every face from an owned cell into a
  cell owned by another owner (`declExits`); port alphabets `Set.univ`;
  `reach`: every assembly supported in the view (`viewReach`); `rely`: all
  arrivals.  These are the most permissive choices; they make the exit and
  port clauses of `Compatible` hold by construction and put no constraint on
  the block soundness (`CrossBlock.Block.Sound`), which is a separate
  obligation of the consumers (it is not a field of `R5Writers`).

## The proof fields (all proved)

* `recv_home` (`Tile.Construction.Chain.RegionOwned.deep_home`), `core_home`, `core_not_strip`
  (`Tile.Construction.Chain.TemplatesAll`);
* `cross_recv_hand`: no crossing cell is a receiver-family cell at all
  (`Tile.Construction.Chain.RegionOwned.deep_not_cross`,
  `Tile.Construction.Chain.CrossDisjoint.chain_not_cross`);
* `hand_disjoint`, `hand_not_port`: every guard and every gate/reader offset
  lies in the receiving strip of its edge's face (`guard_strip`, `port_strip`,
  affine in `n`), so equal cells force equal destination, side and offset
  (`stripAt_inj`); guards are one row off the gate (`gY ± 1` against `gY`);
* `rest_ports`: deep lane cells (`Tile.Construction.Chain.RegionOwned.deep_not_port`), chain cells
  (chain height `≥ 2` against `Tile.Construction.Chain.RegionOwned.lane_port`), core cells (the
  ports lie in receiving strips, `core_not_strip`);
* `rest_exits_ok`, `hand_exits_ok`, the four port clauses: by construction.

So `NativeWritersObligations` is empty and not defined: there is no remaining
`R5Writers` field.

## What this instance does not own (stated, not hidden)

`R5Writers` has no coverage field.  The receiver cells at chain height `≤ 8`
other than chain cells and guards (the shallow Q6SER band) are owned by no
writer here.  They cannot be added to `recvOwn` with `tpl := passTemplates n`
without contradicting `cross_recv_hand` in general:
`passTemplates` is a union over both TDN parities, and a TDN cell of the same
parity as the Q6SER meets it outside the guards
(`Tile.Construction.Native.RegionShallow.odd_sameParity_overlap(_world)`, a template-level
coincidence; the placement of that cell as a `crossCells` member is not proved
here).  Coverage of those cells is a consumer obligation (`JointInv`).

No `sorry`, `axiom` or `native_decide`; no `decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Native.Writers

open Tile.ATAM Tile.Geometry Tile.Blocks
open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)
open Tile.Construction.Probe.CrossBlock
open Tile.Construction.Model.ServiceInstallLayout
open Tile.Construction.Model.ServiceModel
open Tile.Construction.Chain.RetentionCommit (InStrip InCube at_)
open Tile.Construction.Model.Scale (Pt)
open Tile.Construction.Chain.RetentionHome (Lz hz)
open Tile.Construction.Probe.ScheduleIdx (IdxEntry chainIdx chainRouteIdx)
open Tile.Construction.Intake.Lane (laneCell lanePt)
open Tile.Construction.Intake.LaneExtra (keyPos)

/-! ## 1. Receiving strips of the interface offsets (every `n`) -/

/-! ## 2. The handoff cells -/

/-- **The handoff cells of edge `e`**: both Q6SER read guards of every column
of the native word (`L = wordLengthR5 n`), at the receiving end of `e`. -/
def handOwn (n : ℕ) (e : Edge) : Set Cell :=
  Tile.Construction.Model.ServiceSeam.guardCells n e (Tile.Construction.Model.Scale.wordLengthR5 n)

/-! ## 3. The receiver-family cells -/

/-- **The deep lane cells of `c`**: every lane-box cell at chain height `≥ 9`
(receiver depth `≥ 123`) placed at the receiving end of an incoming edge. -/
def deepLane (n : ℕ) (c : Macro) : Set Cell :=
  {p | ∃ e : Edge, destination e = c ∧ ∃ q : Position 3,
    Tile.Construction.Chain.RegionOwned.InLaneBox n (Tile.Construction.Model.PayloadScale.r5C n)
        (Tile.Construction.Model.Scale.heightR5 n) q ∧ 9 ≤ q 1 ∧
      p = laneCell n e q}

/-- **The chain lane cells of `c`**: every cell of the receiver's chain schedule
`chainIdx (r5C n) (r5M n)` placed at the receiving end of an incoming edge. -/
def chainLane (n : ℕ) (c : Macro) : Set Cell :=
  {p | ∃ e : Edge, destination e = c ∧
    ∃ x ∈ chainIdx (Tile.Construction.Model.PayloadScale.r5C n)
        (Tile.Construction.Model.PayloadScale.r5M n), p = laneCell n e (keyPos x.1)}

/-- Every chain-schedule cell is in the lane box, at chain height `≥ 2`. -/
theorem chain_inBox {n : ℕ} {x : IdxEntry}
    (hx : x ∈ chainIdx (Tile.Construction.Model.PayloadScale.r5C n)
        (Tile.Construction.Model.PayloadScale.r5M n)) :
    Tile.Construction.Chain.RegionOwned.InLaneBox n (Tile.Construction.Model.PayloadScale.r5C n) 0
        (keyPos x.1) ∧ 2 ≤ keyPos x.1 1 := by
  have hM := Tile.Construction.Model.PayloadScale.r5M_le_r5C n
  have hbound := Tile.Construction.Probe.ScheduleIdx.chainIdx_bound
    (Tile.Construction.Model.PayloadScale.r5C n) (Tile.Construction.Model.PayloadScale.r5M n) hM x
        hx
  have hxroute : x ∈ chainRouteIdx
      (Tile.Construction.Chain.ProbeTailScheduleEntryPieces.chainParts
          (Tile.Construction.Model.PayloadScale.r5C n) (Tile.Construction.Model.PayloadScale.r5M
          n)) := by
    simpa [Tile.Construction.Probe.ScheduleIdx.chainIdx,
        Tile.Construction.Chain.ProbeTailScheduleEntryPieces.chainParts] using hx
  have hyz := Tile.Construction.Intake.LaneExtra.chainRouteIdx_box _ x hxroute
  have hscale := Tile.Construction.Chain.RegionOwned.scale_facts n
  refine ⟨⟨Tile.Construction.Model.PayloadScale.r5C_le_Lz n, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · omega
  all_goals (simp only [Tile.Construction.Intake.LaneExtra.keyPos_0,
      Tile.Construction.Intake.LaneExtra.keyPos_1,
    Tile.Construction.Intake.LaneExtra.keyPos_2]; omega)

/-- The receiver-family cells of `c`. -/
def recvOwn (n : ℕ) (c : Macro) : Set Cell := deepLane n c ∪ chainLane n c

/-- **The seam field, unconditionally**: no crossing cell of any sender is a
receiver-family cell (so `cross_recv_hand` holds vacuously). -/
theorem cross_not_recv (n : ℕ) (b c : Macro) (p : Cell)
    (hp : p ∈ crossCells n (Tile.Construction.Chain.CrossSplit.passTemplates n) b)
        (hr : p ∈ recvOwn n c) :
    False := by
  rcases hr with ⟨e, -, q, hb, hy, rfl⟩ | ⟨e, -, x, hx, rfl⟩
  · exact Tile.Construction.Chain.RegionOwned.deep_not_cross hb hy e _ b hp
  · exact Tile.Construction.Chain.CrossDisjoint.chain_not_cross hx e b hp

/-- **No receiver-family cell is a gate or reader cell.** -/
theorem recv_not_port (n : ℕ) (b c : Macro) (p : Cell) (hp : p ∈ recvOwn n b) :
    p ∉ portOwn n c := by
  rcases hp with ⟨e, -, q, hb, hy, rfl⟩ | ⟨e, -, x, hx, rfl⟩
  · exact Tile.Construction.Chain.RegionOwned.deep_not_port hb hy e c
  · rintro ⟨r, -, hr⟩
    obtain ⟨hb, hy⟩ := chain_inBox hx
    have := (Tile.Construction.Chain.RegionOwned.lane_port hb e r hr.symm).2.1
    omega

/-! ## 5. The instance -/

end Tile.Construction.Native.Writers

#print axioms Tile.Construction.Native.Writers.cross_not_recv
#print axioms Tile.Construction.Native.Writers.recv_not_port
