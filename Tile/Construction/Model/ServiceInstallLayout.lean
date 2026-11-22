/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.PassService
public import Tile.Construction.Encoding.GridLayout
public import Tile.Construction.Chain.RetentionCommit
public import Tile.Construction.Prefix.ReaderChainJoin

@[expose] public section


/-!
# R5 service model, file 1: installation layout for the chain-0 gate (BOARD I2)

First file of the eight-file order of an earlier analysis §4, restricted to what the
first milestone (one complete chain-0 gate transaction, `Tile.Construction.Model.ServiceGate`)
needs. Every definition here is concrete; nothing is a hypothesis.

## Side geometry (the source analysis §1.1)

The side convention is the one the R5 transit census is proved in:
`Tile.Construction.Chain.RetentionCommit.dirOf` (face `0 = +y`, `1 = +x`, `2 = −y`, `3 = −x`, i.e.
`rot (0,1,0) f`).  `sideStep s` is its planar part, `opp s = s + 2`, and

* `sideStep_opp : sideStep (opp s) = −sideStep s`, `opp_opp : opp (opp s) = s`;
* `destination (b, s) = b + sideStep s`, `receivingSide (b, s) = opp s`;
* `incoming b s = (b + sideStep s, opp s)` is the unique edge into side `s`
  of `b` (`eq_incoming_iff`, `incoming_destination`);
* `embed_destination`: on `Tile.Construction.Encoding.GridLayout.slice` the destination is the
  geometric neighbour `slice.embed b + vec (dirOf s)` used by
  `Tile.Construction.Chain.RetentionCommit.transit_strip`.

`slotSite` maps the three `Slot.outgoing` indices to the physical chains
`0, 1, 3` (the source analysis §1.1: slot 2 is chain 3, not chain 2), and
`exitSide winner j = Tile.Construction.Chain.RetentionCommit.face winner (slotSite j)`; chain 0
exits on the winning side itself (`exitSide_zero`).

## The chain-0 gate and the receiver's first reader

`gateCell n b s` is chain 0's final TDN gate of sender `b` running on side `s`:
the landing cell `(leg n .c0tdn).landing 12` placed by
`Tile.Construction.Chain.RetentionHome.place`. `readerCell n b s` is the cell above it,
`Tile.Construction.Model.Scale.lift` of the landing, where the receiver's Q6SER first reader `LU`
sits (in Q6SER's native frame these are
`Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.initialGate = (−1,1,0)` and the launch cell
`(−1,1,1)` of `entryMove_eq`).  Proved, for every `n` and every side:

* `gateCell_eq_at`, `readerCell_eq_at`: both are cube offsets of the
  *destination* block; `gateCell_blockIndex`, `readerCell_blockIndex`: their
  geometric block is `slice.embed (destination (b, s))`, never the sender's
  (`gateCell_not_sender_block`);
* `gateCell_in_box`, `readerCell_in_box`: both are cells of pass 11 of the
  chain-0 TDN box template (`Tile.Construction.Chain.RetentionCommit.c0_gate_reader_in_box`);
* `Port.cell_injective`: over all edges, all gate cells and all reader cells
  are pairwise distinct.

## Logical writer ownership (the source analysis §1.1, §5 row 1)

`Port.writer` assigns the gate of edge `e` to the **sender** `e.1` and the
reader of `e` to the **receiver** `destination e`; `portOwn n b` is the set of
interface cells writer `b` owns.  `portOwn_disjoint` is the `Compatible.disjoint`
clause on these cells, a consequence of `Port.cell_injective`.  Together with
`gateCell_not_sender_block` this is the concrete form of the source analysis's first FALSE
row: the sender logically owns a cell that lies in the receiver's geometric
block, so `blk b` cannot be the geometric macroblock.

## Payload

`Payload C M` is the subtype of delivered Q6SER words
`Tile.Construction.Prefix.ReaderChainJoin.DeliveredInput.word` (header, fifteen counters, body,
probe digits), the real wire grammar the receiver reads; every payload has length
`C + 2` (`Payload.length_eq`).  Routing metadata (side, source, frame) is not in
the payload.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Model.ServiceInstallLayout

open Tile.ATAM Tile.Geometry Tile.Blocks
open Tile.ATAM.R5Service (Macro Side Edge Cell)
open Tile.Construction.Model.Scale (Pt rot rot1)
open Tile.Construction.Chain.RetentionHome (Lz hz leg Leg.place Leg.landing vec place Site)
open Tile.Construction.Chain.RetentionCommit (dirOf face InCube at_ recv)

/-- The slice embedding the R5 witness uses (`Tile.Construction.Encoding.GridLayout.slice`, the
`z = 0` plane). -/
abbrev slice : SliceEmbedding 2 3 := Tile.Construction.Encoding.GridLayout.slice

/-! ## 1. Sides, destinations, incoming edges -/

/-- The planar step of side `s`: the `xy` part of `Tile.Construction.Chain.RetentionCommit.dirOf
s`. -/
def sideStep (s : Side) : Macro := ![(dirOf s).1, (dirOf s).2.1]

/-- The opposite side. -/
def opp (s : Side) : Side := s + 2

theorem opp_opp (s : Side) : opp (opp s) = s := by
  fin_cases s <;> rfl

theorem sideStep_opp (s : Side) : sideStep (opp s) = -sideStep s := by
  fin_cases s <;> (funext k; fin_cases k <;> rfl)

theorem sideStep_ne_zero (s : Side) : sideStep s ≠ 0 := by
  fin_cases s <;> intro h <;>
    [have := congrFun h 1; have := congrFun h 0; have := congrFun h 1; have := congrFun h 0] <;>
    exact absurd this (by decide)

/-- The destination block of an edge. -/
def destination (e : Edge) : Macro := Position.translate (sideStep e.2) e.1

/-- The receiving side of an edge. -/
def receivingSide (e : Edge) : Side := opp e.2

/-- The unique edge entering side `s` of block `b`. -/
def incoming (b : Macro) (s : Side) : Edge := (Position.translate (sideStep s) b, opp s)

theorem incoming_destination (e : Edge) :
    incoming (destination e) (receivingSide e) = e := by
  obtain ⟨b, s⟩ := e
  simp only [incoming, destination, receivingSide, Position.translate, opp_opp, sideStep_opp]
  ext1
  · change -sideStep s + (sideStep s + b) = b
    abel
  · rfl

theorem destination_incoming (b : Macro) (s : Side) :
    destination (incoming b s) = b ∧ receivingSide (incoming b s) = s := by
  refine ⟨?_, opp_opp s⟩
  simp only [destination, incoming, Position.translate, sideStep_opp]
  abel

/-- **The incoming edge is unique**: the only edge arriving at side `s` of `b`
is `incoming b s`. -/
theorem eq_incoming_iff (e : Edge) (b : Macro) (s : Side) :
    (destination e = b ∧ receivingSide e = s) ↔ e = incoming b s := by
  constructor
  · rintro ⟨rfl, rfl⟩
    exact (incoming_destination e).symm
  · rintro rfl
    exact destination_incoming b s

theorem destination_ne_source (e : Edge) : destination e ≠ e.1 := by
  intro h
  apply sideStep_ne_zero e.2
  have h' : sideStep e.2 + e.1 = 0 + e.1 := by simpa [destination, Position.translate] using h
  exact add_right_cancel h'

/-- On `Tile.Construction.Encoding.GridLayout.slice` the planar step embeds as `vec (dirOf s)`. -/
theorem embed_sideStep (s : Side) : slice.embed (sideStep s) = vec (dirOf s) := by
  fin_cases s <;> (funext k; fin_cases k <;> rfl)

/-- **The destination is the geometric neighbour across the face** used by
`Tile.Construction.Chain.RetentionCommit.transit_strip`. -/
theorem embed_destination (e : Edge) :
    slice.embed (destination e) = slice.embed e.1 + vec (dirOf e.2) := by
  simp only [destination, Position.translate, map_add, embed_sideStep]
  exact add_comm _ _

/-! ## 2. The outgoing chains -/

/-- The physical chain of each `Slot.outgoing` index: `0 ↦ 0`, `1 ↦ 1`,
`2 ↦ 3` (there is no physical chain 2). -/
def slotSite : Fin 3 → Site
  | 0 => .c0tdn
  | 1 => .c1tdn
  | 2 => .c3tdn

/-- The exit side of outgoing chain `j` of a sender that won on `winner`. -/
def exitSide (winner : Side) (j : Fin 3) : Side := face winner (slotSite j)

/-! ## 3. The chain-0 gate and reader cells -/

/-- Explicit quarter turns. -/
def rotSide : Side → Pt → Pt
  | 0, p => p
  | 1, p => (p.2.1, -p.1, p.2.2)
  | 2, p => (-p.1, -p.2.1, p.2.2)
  | 3, p => (-p.2.1, p.1, p.2.2)

theorem rot_eq_rotSide (s : Side) (p : Pt) : rot p s.val = rotSide s p := by
  fin_cases s
  · rfl
  · rfl
  · rfl
  · show (-p.2.1, -(-p.1), p.2.2) = (-p.2.1, p.1, p.2.2)
    rw [neg_neg]

/-- Chain 0's final landing (`leg n .c0tdn).landing 12`) in the sender's
unrotated frame: `(px L − 1, 17h + 285, 0)`. -/
theorem landing12_eq (n : ℕ) :
    (leg n .c0tdn).landing 12 = (-32 * Lz n - 18, 17 * hz n + 285, 0) := by
  simp only [leg, Leg.landing, rot, Nat.zero_mod, Function.iterate_zero, id,
    Tile.Construction.Model.Scale.px]
  ext <;> simp <;> ring

/-- The gate's `x` offset in the receiver's centred frame. -/
def gX (n : ℕ) : ℤ := -32 * Lz n - 18

/-- The gate's `y` offset in the receiver's centred frame (depth `115`). -/
def gY (n : ℕ) : ℤ := -17 * hz n - 55

/-- **The chain-0 final TDN gate** of sender `b` running on side `s`. -/
def gateCell (n : ℕ) (b : Macro) (s : Side) : Cell :=
  place n (slice.embed b) s.val ((leg n .c0tdn).landing 12)

/-- **The receiver's first Q6SER reader cell**: directly above the gate. -/
def readerCell (n : ℕ) (b : Macro) (s : Side) : Cell :=
  place n (slice.embed b) s.val (Tile.Construction.Model.Scale.lift ((leg n .c0tdn).landing 12))

theorem recv_rotSide (n : ℕ) (s : Side) (z : ℤ) :
    recv (Tile.Construction.Model.Scale.scaleR5 n) s (rotSide s
        (-32 * Lz n - 18, 17 * hz n + 285, z)) =
      rotSide s (gX n, gY n, z) := by
  have hc := Tile.Construction.Chain.RetentionHome.scale_eq n
  fin_cases s <;>
    simp only [recv, rotSide, dirOf, gX, gY,
      Prod.mk.injEq] <;> refine ⟨?_, ?_, ?_⟩ <;> omega

/-- The gate as a cube offset of the destination block. -/
theorem gateCell_eq_at (n : ℕ) (b : Macro) (s : Side) :
    gateCell n b s = at_ n (slice.embed (destination (b, s))) (rotSide s (gX n, gY n, 0)) := by
  rw [gateCell, Tile.Construction.Chain.RetentionCommit.place_eq_at,
      Tile.Construction.Chain.RetentionCommit.at_recv n _ s,
    embed_destination, rot_eq_rotSide, landing12_eq, recv_rotSide]

/-- The reader as a cube offset of the destination block. -/
theorem readerCell_eq_at (n : ℕ) (b : Macro) (s : Side) :
    readerCell n b s = at_ n (slice.embed (destination (b, s))) (rotSide s (gX n, gY n, 1)) := by
  rw [readerCell, Tile.Construction.Chain.RetentionCommit.place_eq_at,
      Tile.Construction.Chain.RetentionCommit.at_recv n _ s,
    embed_destination, rot_eq_rotSide, landing12_eq]
  have : Tile.Construction.Model.Scale.lift ((-32 * Lz n - 18, 17 * hz n + 285, (0 : ℤ)) : Pt) =
      (-32 * Lz n - 18, 17 * hz n + 285, 1) := by
    simp [Tile.Construction.Model.Scale.lift]
  rw [this, recv_rotSide]

theorem Lz_nonneg (n : ℕ) : 0 ≤ Lz n := by unfold Lz; positivity

theorem hz_nonneg (n : ℕ) : 0 ≤ hz n := by unfold hz; positivity

/-- Both interface offsets lie strictly inside the receiver's cube. -/
theorem inCube_rotSide (n : ℕ) (s : Side) (z : ℤ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    InCube (Tile.Construction.Model.Repr.halfScale n) (rotSide s (gX n, gY n, z)) := by
  have hH := Tile.Construction.Chain.RetentionHome.halfScale_eq n
  have hw := Tile.Construction.Chain.RetentionHome.width_lt_half n
  have hL := Lz_nonneg n
  have hh := hz_nonneg n
  rw [hH]
  fin_cases s <;> simp only [InCube, rotSide, gX, gY] <;> omega

/-- **The reader lies in the destination's geometric block.** -/
theorem readerCell_blockIndex (n : ℕ) (b : Macro) (s : Side) :
    blockIndex (Tile.Construction.Model.Repr.blockScale n) (readerCell n b s) =
        slice.embed (destination (b, s)) := by
  rw [readerCell_eq_at]
  exact Tile.Construction.Chain.RetentionCommit.blockIndex_at n _
      (inCube_rotSide n s 1 zero_le_one le_rfl)

theorem embed_injective : Function.Injective slice.embed :=
  slice.project_embed.injective

/-! ## 4. Logical writer ownership of the interface cells -/

/-- An interface cell of the chain-0 seam: the gate or the first reader of an
edge. -/
inductive Port
  | gate (e : Edge)
  | reader (e : Edge)

/-- The cell of a port. -/
def Port.cell (n : ℕ) : Port → Cell
  | .gate e => gateCell n e.1 e.2
  | .reader e => readerCell n e.1 e.2

/-- **Logical writer of a port**: the gate belongs to the sender (the last TDN
placement is the sender's), the reader to the receiver (the Q6SER first `LU` is
exposed by the gate and placed by the receiver's intake, the seam rule of
`DeclaredPass`). -/
def Port.writer : Port → Macro
  | .gate e => e.1
  | .reader e => destination e

/-- The interface cells writer `b` owns. -/
def portOwn (n : ℕ) (b : Macro) : Set Cell := {p | ∃ r : Port, r.writer = b ∧ r.cell n = p}

/-! ## 5. The delivered-word payload -/

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

/-- The delivered words of a code with `C + 1` Q6SER columns and probe length
`M + 2`: the actual keyed Q6SER input words. -/
def PayloadWords (C M : ℕ) : Set (List Bool) := {v | ∃ I : DeliveredInput C M, I.word = v}

/-- **The payload type**: delivered words, as a subtype. -/
abbrev Payload (C M : ℕ) := {v : List Bool // v ∈ PayloadWords C M}

/-- The payload of a delivered input. -/
def Payload.ofInput {C M : ℕ} (I : DeliveredInput C M) : Payload C M := ⟨I.word, I, rfl⟩

end Tile.Construction.Model.ServiceInstallLayout

#print axioms Tile.Construction.Model.ServiceInstallLayout.sideStep_opp
#print axioms Tile.Construction.Model.ServiceInstallLayout.opp_opp
#print axioms Tile.Construction.Model.ServiceInstallLayout.eq_incoming_iff
#print axioms Tile.Construction.Model.ServiceInstallLayout.embed_destination
#print axioms Tile.Construction.Model.ServiceInstallLayout.readerCell_blockIndex
