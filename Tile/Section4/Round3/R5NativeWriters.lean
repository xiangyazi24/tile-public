/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5ChainCrossDisjoint
public import Tile.Section4.Round3.R5ChainTemplatesAll

@[expose] public section


/-!
# A general-`n` value of `R5ServiceModel.R5Writers` (BOARD P2, M1.1)

`nativeWriters n : R5Writers SL n` is the non-interface writer data of the R5
service model at every target size `n`, built only from general-`n` geometry
(no `n = 1` file, no system, no stock table).

## The data

* `tpl := R5ChainCrossSplit.passTemplates n` (the generated crossing templates).
* `hand e`: the handoff interface of edge `e` owns the two Q6SER read guards of
  every column of the native word, `R5ServiceSeam.guardCells n e L` with
  `L = ScaleR5.wordLengthR5 n = r5C n + 2` (the length
  `R5HandoffGuards.R5HandoffModelCert.guard_owned` asks for at `C = r5C n`,
  `handoffModelCert`).
* `recvOwn c`, the receiver-family cells of `c`, over the four incoming edges
  `e` (`destination e = c`):
  - `deepLane`: every lane-box cell (`P7RegionOwned.InLaneBox n (r5C n) h`) at
    chain height `≥ 9` (receiver depth `≥ 123`).  This contains the deep part
    of the Q6SER row, RET, the race head halo and the chain (`P7RegionShallow`
    `q6_near_inBox`, `retCells_inBox`, `P7RegionOwned.racePos_halo_deep`).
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

* `recv_home` (`P7RegionOwned.deep_home`), `core_home`, `core_not_strip`
  (`R5ChainTemplatesAll`);
* `cross_recv_hand`: no crossing cell is a receiver-family cell at all
  (`P7RegionOwned.deep_not_cross`, `R5ChainCrossDisjoint.chain_not_cross`);
* `hand_disjoint`, `hand_not_port`: every guard and every gate/reader offset
  lies in the receiving strip of its edge's face (`guard_strip`, `port_strip`,
  affine in `n`), so equal cells force equal destination, side and offset
  (`stripAt_inj`); guards are one row off the gate (`gY ± 1` against `gY`);
* `rest_ports`: deep lane cells (`P7RegionOwned.deep_not_port`), chain cells
  (chain height `≥ 2` against `P7RegionOwned.lane_port`), core cells (the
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
(`P7RegionShallow.odd_sameParity_overlap(_world)`, a template-level
coincidence; the placement of that cell as a `crossCells` member is not proved
here).  Coverage of those cells is a consumer obligation (`JointInv`).

No `sorry`, `axiom` or `native_decide`; no `decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5NativeWriters

open Tile.ATAM Tile.Geometry Tile.Blocks
open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)
open Tile.Section4.Round3.CrossBlock
open Tile.Section4.Round3.R5ServiceInstallLayout
open Tile.Section4.Round3.R5ServiceModel
open Tile.Section4.Round3.RetentionR5Commit (InStrip InCube at_)
open Tile.Section4.Round3.ScaleR5 (Pt)
open Tile.Section4.Round3.RetentionR5Home (Lz hz)
open Tile.Section4.Round3.ProbeScheduleIdx (IdxEntry chainIdx chainRouteIdx)
open Tile.Section4.Round3.R5LaneR5 (laneCell lanePt)
open Tile.Section4.Round3.R5LaneExtra (keyPos)

/-! ## 1. Receiving strips of the interface offsets (every `n`) -/

/-- An offset `(X, Y, Z)` near the entered face (`-H < X ≤ -1`,
`-H + 1 ≤ Y ≤ -H + 123`, `|Z| < H`), turned to side `s`, lies in the receiving
strip of face `s`. -/
theorem strip_rotSide (n : ℕ) (s : Side) {X Y Z : ℤ}
    (hX1 : -ReprR5.halfScale n < X) (hX2 : X ≤ -1)
    (hY1 : -ReprR5.halfScale n + 1 ≤ Y) (hY2 : Y ≤ -ReprR5.halfScale n + 123)
    (hZ1 : -ReprR5.halfScale n < Z) (hZ2 : Z < ReprR5.halfScale n) :
    InStrip (ReprR5.halfScale n) s (rotSide s (X, Y, Z)) := by
  fin_cases s <;> simp only [rotSide, InStrip] <;> omega

/-- **The guard offsets lie in the receiving strip**: column `j < L`, guard row
`t ∈ {0, 2}` sits at `(gX + 32 j + 3, gY + t - 1, 0)`, depth `114` or `116`. -/
theorem guard_strip (n : ℕ) (s : Side) {j : ℕ} (hj : j < ScaleR5.wordLengthR5 n) {t : ℤ}
    (ht : t = 0 ∨ t = 2) :
    InStrip (ReprR5.halfScale n) s (rotSide s (gX n + 32 * (j : ℤ) + 3, gY n + t - 1, 0)) := by
  have hH := RetentionR5Home.halfScale_eq n
  have hW := RetentionR5SeedLayout.half_ge_width n
  have hj' : (j : ℤ) < Lz n := by unfold Lz; exact_mod_cast hj
  have hh := hz_nonneg n
  rcases ht with rfl | rfl <;>
    apply strip_rotSide <;> (try simp only [gX, gY]) <;> omega

/-- **The gate and reader offsets lie in the receiving strip** (depth `115`). -/
theorem port_strip (n : ℕ) (s : Side) {z : ℤ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    InStrip (ReprR5.halfScale n) s (rotSide s (gX n, gY n, z)) := by
  have hH := RetentionR5Home.halfScale_eq n
  have hW := RetentionR5SeedLayout.half_ge_width n
  have hL := Lz_nonneg n
  have hh := hz_nonneg n
  apply strip_rotSide <;> (try simp only [gX, gY]) <;> omega

/-- **Strip offsets determine block, side and offset**: two cube offsets in
receiving strips that give the same cell have the same block, the same face and
the same unrotated offset. -/
theorem stripAt_inj (n : ℕ) {D D' : Position 3} {s s' : Side} {w w' : Pt}
    (hs : InStrip (ReprR5.halfScale n) s (rotSide s w))
    (hs' : InStrip (ReprR5.halfScale n) s' (rotSide s' w'))
    (h : at_ n D (rotSide s w) = at_ n D' (rotSide s' w')) : D = D' ∧ s = s' ∧ w = w' := by
  obtain ⟨hD, hr⟩ := RetentionR5Commit.at_injective n
    (RetentionR5Commit.inCube_of_inStrip (RetentionR5Commit.half_ge' n) hs)
    (RetentionR5Commit.inCube_of_inStrip (RetentionR5Commit.half_ge' n) hs') h
  have hs'' : InStrip (ReprR5.halfScale n) s' (rotSide s w) := by rw [hr]; exact hs'
  have hss : s = s' := RetentionR5Commit.strip_face_unique (RetentionR5Commit.half_ge' n) hs hs''
  subst hss
  exact ⟨hD, rfl, R5ServiceSeam.rotSide_injective s hr⟩

/-- An edge is determined by its destination and its side. -/
theorem edge_eq_of_dest {e e' : Edge} (hd : destination e = destination e') (hs : e.2 = e'.2) :
    e = e' := by
  obtain ⟨b, s⟩ := e
  obtain ⟨b', s'⟩ := e'
  simp only at hs
  subst s'
  simp only [destination, Position.translate] at hd
  have hb : b = b' := add_left_cancel hd
  subst b'
  rfl

/-! ## 2. The handoff cells -/

/-- **The handoff cells of edge `e`**: both Q6SER read guards of every column
of the native word (`L = wordLengthR5 n`), at the receiving end of `e`. -/
def handOwn (n : ℕ) (e : Edge) : Set Cell :=
  R5ServiceSeam.guardCells n e (ScaleR5.wordLengthR5 n)

/-- A handoff cell, as a cube offset of the destination. -/
theorem handOwn_mem {n : ℕ} {e : Edge} {y : Cell} (hy : y ∈ handOwn n e) :
    ∃ j : ℕ, j < ScaleR5.wordLengthR5 n ∧ ∃ t : ℤ, (t = 0 ∨ t = 2) ∧
      y = at_ n (slice.embed (destination e))
        (rotSide e.2 (gX n + 32 * (j : ℤ) + 3, gY n + t - 1, 0)) := by
  simp only [handOwn, R5ServiceSeam.guardCells, Set.mem_setOf_eq] at hy
  obtain ⟨j, hj, q, hq, rfl⟩ := hy
  obtain ⟨hx, hy1, hz2⟩ := R5ServiceSeam.cp_coords (j : ℤ) q
  have hgv : q = ((2 : ℤ), (0 : ℤ), (0 : ℤ)) ∨ q = ((2 : ℤ), (2 : ℤ), (0 : ℤ)) := by
    unfold R5ServiceSeam.isGuard at hq
    simpa using hq
  have hq1 : q.1 = 2 ∧ q.2.2 = 0 := by rcases hgv with rfl | rfl <;> simp
  refine ⟨j, hj, q.2.1, by rcases hgv with rfl | rfl <;> simp, ?_⟩
  unfold R5ServiceSeam.recvCell
  rw [hx, hy1, hz2, hq1.1, hq1.2]
  have e1 : gX n + (32 * (j : ℤ) + 2) + 1 = gX n + 32 * (j : ℤ) + 3 := by ring
  rw [e1]

/-- **Handoff cells of different edges differ** (every `n`). -/
theorem handOwn_disjoint {n : ℕ} {e e' : Edge} (hne : e ≠ e') {p : Cell}
    (hp : p ∈ handOwn n e) (hp' : p ∈ handOwn n e') : False := by
  obtain ⟨j, hj, t, ht, rfl⟩ := handOwn_mem hp
  obtain ⟨j', hj', t', ht', heq⟩ := handOwn_mem hp'
  obtain ⟨hD, hs, -⟩ := stripAt_inj n (guard_strip n e.2 hj ht) (guard_strip n e'.2 hj' ht') heq
  exact hne (edge_eq_of_dest (embed_injective hD) hs)

/-- **No handoff cell is a gate or reader cell** (every `n`): a guard is one row
off the gate, `gY ± 1` against `gY`. -/
theorem handOwn_not_port {n : ℕ} (e : Edge) (c : Macro) {p : Cell} (hp : p ∈ handOwn n e) :
    p ∉ portOwn n c := by
  obtain ⟨j, hj, t, ht, rfl⟩ := handOwn_mem hp
  rintro ⟨r, -, hr⟩
  have key : ∀ (D : Position 3) (s : Side) (z : ℤ), 0 ≤ z → z ≤ 1 →
      at_ n D (rotSide s (gX n, gY n, z)) =
        at_ n (slice.embed (destination e))
          (rotSide e.2 (gX n + 32 * (j : ℤ) + 3, gY n + t - 1, 0)) → False := by
    intro D s z hz0 hz1 h
    obtain ⟨-, -, hw⟩ := stripAt_inj n (port_strip n s hz0 hz1) (guard_strip n e.2 hj ht) h
    have hy := congrArg (fun w : Pt => w.2.1) hw
    simp only at hy
    rcases ht with rfl | rfl <;> omega
  cases r with
  | gate e' =>
    simp only [Port.cell, gateCell_eq_at] at hr
    exact key _ _ 0 le_rfl zero_le_one hr
  | reader e' =>
    simp only [Port.cell, readerCell_eq_at] at hr
    exact key _ _ 1 zero_le_one le_rfl hr

/-! ## 3. The receiver-family cells -/

/-- **The deep lane cells of `c`**: every lane-box cell at chain height `≥ 9`
(receiver depth `≥ 123`) placed at the receiving end of an incoming edge. -/
def deepLane (n : ℕ) (c : Macro) : Set Cell :=
  {p | ∃ e : Edge, destination e = c ∧ ∃ q : Position 3,
    P7RegionOwned.InLaneBox n (R5PayloadScale.r5C n) (ScaleR5.heightR5 n) q ∧ 9 ≤ q 1 ∧
      p = laneCell n e q}

/-- **The chain lane cells of `c`**: every cell of the receiver's chain schedule
`chainIdx (r5C n) (r5M n)` placed at the receiving end of an incoming edge. -/
def chainLane (n : ℕ) (c : Macro) : Set Cell :=
  {p | ∃ e : Edge, destination e = c ∧
    ∃ x ∈ chainIdx (R5PayloadScale.r5C n) (R5PayloadScale.r5M n), p = laneCell n e (keyPos x.1)}

/-- Every chain-schedule cell is in the lane box, at chain height `≥ 2`. -/
theorem chain_inBox {n : ℕ} {x : IdxEntry}
    (hx : x ∈ chainIdx (R5PayloadScale.r5C n) (R5PayloadScale.r5M n)) :
    P7RegionOwned.InLaneBox n (R5PayloadScale.r5C n) 0 (keyPos x.1) ∧ 2 ≤ keyPos x.1 1 := by
  have hM := R5PayloadScale.r5M_le_r5C n
  have hbound := ProbeScheduleIdx.chainIdx_bound
    (R5PayloadScale.r5C n) (R5PayloadScale.r5M n) hM x hx
  have hxroute : x ∈ chainRouteIdx
      (P5ScheduleEntryPieces.chainParts (R5PayloadScale.r5C n) (R5PayloadScale.r5M n)) := by
    simpa [ProbeScheduleIdx.chainIdx, P5ScheduleEntryPieces.chainParts] using hx
  have hyz := R5LaneExtra.chainRouteIdx_box _ x hxroute
  have hscale := P7RegionOwned.scale_facts n
  refine ⟨⟨R5PayloadScale.r5C_le_Lz n, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · omega
  all_goals (simp only [R5LaneExtra.keyPos_0, R5LaneExtra.keyPos_1,
    R5LaneExtra.keyPos_2]; omega)

/-- The receiver-family cells of `c`. -/
def recvOwn (n : ℕ) (c : Macro) : Set Cell := deepLane n c ∪ chainLane n c

/-- The core cells of `c`: its in-block own-chain cells. -/
def core (n : ℕ) (c : Macro) : Set Cell :=
  R5ChainTemplatesGen.chainCore n (R5ChainTemplatesAll.chainTemplates n) c

/-- **`recv_home`**: receiver-family cells lie in their block. -/
theorem recv_home (n : ℕ) :
    ∀ c p, p ∈ recvOwn n c → blockIndex (ReprR5.blockScale n) p = slice.embed c := by
  rintro c p (⟨e, rfl, q, hb, -, rfl⟩ | ⟨e, rfl, x, hx, rfl⟩)
  · exact P7RegionOwned.deep_home hb e
  · exact P7RegionOwned.deep_home (chain_inBox hx).1 e

/-- **The seam field, unconditionally**: no crossing cell of any sender is a
receiver-family cell (so `cross_recv_hand` holds vacuously). -/
theorem cross_not_recv (n : ℕ) (b c : Macro) (p : Cell)
    (hp : p ∈ crossCells n (R5ChainCrossSplit.passTemplates n) b) (hr : p ∈ recvOwn n c) :
    False := by
  rcases hr with ⟨e, -, q, hb, hy, rfl⟩ | ⟨e, -, x, hx, rfl⟩
  · exact P7RegionOwned.deep_not_cross hb hy e _ b hp
  · exact R5ChainCrossDisjoint.chain_not_cross hx e b hp

/-- **No receiver-family cell is a gate or reader cell.** -/
theorem recv_not_port (n : ℕ) (b c : Macro) (p : Cell) (hp : p ∈ recvOwn n b) :
    p ∉ portOwn n c := by
  rcases hp with ⟨e, -, q, hb, hy, rfl⟩ | ⟨e, -, x, hx, rfl⟩
  · exact P7RegionOwned.deep_not_port hb hy e c
  · rintro ⟨r, -, hr⟩
    obtain ⟨hb, hy⟩ := chain_inBox hx
    have := (P7RegionOwned.lane_port hb e r hr.symm).2.1
    omega

/-- The non-interface owned cells of `b` (the `carved` set of the instance, with
the handoff cells given directly). -/
def ownRest (n : ℕ) (b : Macro) : Set Cell :=
  (crossCells n (R5ChainCrossSplit.passTemplates n) b ∪ recvOwn n b ∪ core n b) \
    {p | ∃ e, p ∈ handOwn n e}

/-- All cells writer `b` owns. -/
def wOwn (n : ℕ) (b : Macro) : Set Cell := portOwn n b ∪ ownRest n b

/-- **The input cells of an owned set**: its one-step neighbours outside it. -/
def nbrIn (O : Set Cell) : Set Cell :=
  {p | p ∉ O ∧ ∃ q ∈ O, ∃ d : Direction 3, p = Position.translate d.step q}

/-- **The declared exits of an owned set `O`**: every face `(p, f)` whose
source `p + f` is in `O` and whose target `p` is owned by another writer or
another handoff interface (and the source is outside that owner). -/
def declExits (n : ℕ) (O : Set Cell) : Set (Cell × Direction 3) :=
  {x | Position.translate x.2.step x.1 ∈ O ∧
    ((∃ b, x.1 ∈ wOwn n b ∧ Position.translate x.2.step x.1 ∉ wOwn n b) ∨
      (∃ e, x.1 ∈ handOwn n e ∧ Position.translate x.2.step x.1 ∉ handOwn n e))}

/-- Every assembly supported in a view. -/
def viewReach {SL : Type} (V : Set Cell) : Set (RawAssembly 3 (GluePort SL)) :=
  {y | ∀ q, q ∉ V → y q = none}

/-- **The handoff interface of edge `e`**: owns the read guards, reads their
neighbourhood. -/
def handBlock {SL : Type} (n : ℕ) (e : Edge) : Block 3 SL where
  own := handOwn n e
  input := nbrIn (handOwn n e)
  exits := declExits n (handOwn n e)
  port := fun _ => Set.univ
  reach := viewReach (handOwn n e ∪ nbrIn (handOwn n e))

/-! ## 5. The instance -/

end Tile.Section4.Round3.R5NativeWriters

#print axioms Tile.Section4.Round3.R5NativeWriters.guard_strip
#print axioms Tile.Section4.Round3.R5NativeWriters.port_strip
#print axioms Tile.Section4.Round3.R5NativeWriters.handOwn_disjoint
#print axioms Tile.Section4.Round3.R5NativeWriters.handOwn_not_port
#print axioms Tile.Section4.Round3.R5NativeWriters.cross_not_recv
#print axioms Tile.Section4.Round3.R5NativeWriters.recv_not_port
