/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5ServiceInstallLayout
public import Tile.Section4.Round3.RetentionR5Notch
public import Tile.Section4.Round3.R5ServiceGate

@[expose] public section


/-!
# The R5 service model `r5Model` (BOARD I2, milestone 2)

the source analysis §1.3–§1.4: the concrete `R5Service.Model` of the R5 machine, as far as
it can be defined before the platform label type exists.  The wiring fields of
milestone 1's `GateSeam` become theorems here, and `gate_transaction_r5` is the
gate transaction on `r5Model` with those fields discharged.

## What `r5Model` fixes

* `auxCount = 4`; with the four intake sides, `centre`, `selected`,
  `dispatch` and the three outgoing chains this is the fourteen-slot layout of
  the source analysis §1 (`Slot 4`).
* `destination`, `receivingSide`: the layout's (`R5ServiceInstallLayout`).
* `Payload = Payload C M`, the delivered Q6SER words.
* `publishedAt e v x`: the **keyed word receipt** of `v` at the edge's key cells
  (`wordReceipt`, one keyed tile per column `j < C + 2`, placed in the sender's
  chain-0 frame by `RetentionR5Home.place`) **plus the `TDN_12` head marker**
  `markerTile e.2 p` at `markerCell e` (`markedWord`) **plus the placed gate tile**
  `gateTile e.2 p` at `gateCell n e.1 e.2` (`pubReceipt`), all at one `TDN_12`
  generation parity `p`, for either `p` (`PubHolds`; the receiver does not know
  which chain, hence which parity, published).  Positive, finite, monotone.
  Every tile is indexed by the edge's sender side `e.2` (the installed `TDN_12`
  tiles are frame-tagged; `R5NativeKeysClaims.pubReceipt_gate_tile` refutes a
  side-independent gate) and by the writer parity `p` (the literal final-pass
  key `DST_ST` and head-marker role 33 differ between the `e` and `o` writers,
  an earlier analysis §A.4/§B; `R5NativeKeyParams.keyTile_parity_ne`).  One existential
  parity governs keys, marker and gate together.
* `seedInput b s v`: the seed receipt holds in the seed state
  (`seedInputOf`); `inputAt b s v x`: the publication of the unique incoming
  edge **or** a seed input (`r5InputAt`, the the source analysis/the source analysis reconciliation).
* `blk = writerBlock`: owned cells `portOwn n b ∪ rest b` (the sender owns its
  gates, the receiver its first readers), input cells `portInput n b ∪ restInput
  b` (a receiver reads the gates of its incoming edges), exits `portExits n b ∪
  restExits b` (the sender's gate bonds down into the reader cell, `down`).
  `rest b` has the handoff cells of every edge carved out.
* `handoffBlk = W.hand` (the source analysis, option 2'): one static interface block per
  edge, owning the Q6SER read guards of that delivery
  (`R5ServiceSeam.guardCells`); the delivered bit chooses the actor there
  (`R5Params.handoffActor`), never the owner.  `r5Region_compatible` proves
  `Compatible` of the full static partition; the port part is proved
  (`portOwn_disjoint`, `reader_exit_ok`), the `rest`/handoff part comes from
  the writer data.
* families: every `Slot.outgoing j` is `outFamily` (post-commit throughout,
  `post := True`, arguments backed by the **launch receipt** at the source and
  a pure payload specification, `OutData.sourceReceipt`, `OutData.payloadSpec`;
  I2-WORLD-PRODUCER.md §5: the LIFT/TRAVEL/TDN work runs before the delivered
  key row exists, so the key row can not back the arguments; it is the
  gate-phase fact `R5GateCerts.destination_word_before_gate`); every
  `Slot.intake s` is `intakeFamily` (pre-commit, `post := False`, arguments
  backed by `inputAt b s`).  `idle` is the unmet prerequisite
  (`OutData.idle_unmet`: no launch receipt; `R5Params.intake_idle_unmet`: no
  input).

## Parameters (one bundle `R5Params`, every component named)

* `keys : WordKeys`: key cells and tiles of the delivered word, the marker and
  the gate tiles (per side and `TDN_12` writer parity);
* `fam : R5Families`: the programs (control graph, soundness, service,
  retirement receipts) of the outgoing and intake strands, and the whole
  `Family` records of `centre`, `selected`, `dispatch` and the four seed-root
  slots, not yet definable (SELECT, FUP/FAN, race arbiter, seed manifest);
* `writers : R5Writers`: the non-interface part of the logical writer
  partition (`rest`, `restInput`, `restExits`, port alphabets, reachable
  contents) and its compatibility with the interface cells;
* `records : R5Records`: centre cell, claim tiles, seed position, seed
  receipts, SELECT evidence, delivery corridors;
* `protocol`: the product grammar.

## Ownership near the reader (I2-WRITER-PARTITION.md, the source analysis)

The gate is sender-owned and read by the receiver (`portInput`), and the reader
is receiver-owned.  Disjointness of the rest across writers is proved
(`R5Writers.rest_disjoint`): crossing against crossing by
`RetentionR5Commit.r5Transit_functional`; crossing against core cells by the
receiving strips (`cross_strip`, `R5Writers.core_not_strip`); home cells of
different blocks by the block index; crossing against receiver-family cells by
the carved seam field `R5Writers.cross_recv_hand` (the overlap is carved out
into the handoff interfaces).

**The earlier static field `static_cross_recv` (no crossing cell is a
receiver-family cell) is false for the real layout** and was dropped (the source analysis
§3.1) when `recvOwn` holds the
Q6SER writes and `crossCells` the TDN_12 writes.  In the consumer frame
(`PassDriverTdnKPass.cAt_consumer`, Q6SER first LU `(-1,1,1)` = gate
`+ (0,0,1)`) the Q6SER row occupies receiver depths 113 to 139 (odd) / 113 to
140 (even), inside the sender's TDN_12 band (113 to 122); the audit's `tasks`
minimum 130 came from the `probe6_serializer_prefix.setup()` frame, placed 17
rows too deep.  The TDN_12 station copying bit `1` writes the Q6SER read guard
`(2,0,0)` of its column, and the Q6SER station reading bit `0` writes that same
cell (`R5ServiceSeam.static_seam_fails`, both parity pairings, every `n`).  So
no static split of the candidate cells of all words between sender and
receiver exists, per chain or per parity; `CrossBlock.Compatible.disjoint` has
no state in it, so no runtime premise repairs it.  What
holds is per delivery: a delivery and an intake at the same edge with the same
stamp (origin, writer parity, word) and opposite parities are disjoint
(`R5ServiceSeam.seam_paired`, every word length and word;
`R5ServiceSeam.tdn_e_odd_q6ser_disjoint` on the real schedules), packaged as
`R5DeliverySeam.CrossRecvCert` with the historical invariant
`R5DeliverySeam.PairingAt` (the source analysis §4).  The static partition that does
exist (the source analysis): landing and intake footprints of any two words of the same
length meet only at the read guards (`R5ServiceSeam.land_intake_guard`, from
`seam_static_guards`), so the guards are carved out of both macroblocks and
owned by the edge's handoff interface (`R5Writers.hand`,
`cross_recv_hand`).  (The earlier
count "0 of 169,793 on the real n = 1 word (565 bits)" was for the pinned
fixture word `C = 563`, not the real `n = 1` word, `C = 2783`.)  For families
deeper than 122 from every face, `cross_not_recv_of_deep` discharges the
static field from `transit_depth_le`.

## Discharged `GateSeam` fields (for `r5GateSeam`)

`destination_eq`, `receivingSide_eq`, `publishedAt_of_receipt`,
`receipt_of_publishedAt` (the job's gate is `gTile`, the side's gate at the
chain's `TDN_12` parity `chainTdnParity`; a publication whose gate cell carries
it has that parity, `pubReceipt_parity_eq`, since the two parity gates differ,
`KeyExclusive.gate_parity_ne`), `gate_of_publishedAt`,
`inputAt_iff` (from `R5GateCerts.no_seed`), `word_functional` (from the finite
per-column certificate `KeyExclusive`),
`gate_owned`, `reader_owned` (`portOwn`), `gate_post`, `in_pre`, `in_backed`
(definitional).  The remaining certificates are the fields of `R5GateCerts`,
among them `destination_word_before_gate` (the delivered key row at the gate
control).  `r5InputAt_functional`: the input receipt is functional given key
exclusivity and agreement of publications with seed inputs (`pub_input`).
`gate_next` and `gate_completes` are discharged on the `TDN_12` driver in
`R5ServiceTdnGate` (`tdn12Program_gate_next`, `r5_gate_completes_tdn12`).

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5ServiceModel

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.ATAM.R5Service
open Tile.Section4.Round3.CrossBlock
open Tile.Section4.Round3.R5ServiceInstallLayout
open Tile.Section4.Round3.R5ServiceGate
open Tile.Section4.Round3.ScaleR5 (Pt)
open Tile.Section4.Round3.RetentionR5Home (place)

variable {SL : Type} [DecidableEq SL] {TT : Type}

/-! ## 1. Keyed word receipts -/

/-- Key cells and tiles of the delivered word, in the sender's chain-0 frame:
on an edge leaving side `s`, written by a `TDN_12` pass of writer parity `p`
(`true` = `o`), column `j` carrying bit `β` is certified by tile
`keyTile s p j β` at `keyCell j β` (placed by `place n _ s`); `markerTile s p` is
the head marker and `gateTile s p` the final TDN gate of that pass.

The tiles are indexed by the sender side `s` because the installed tiles are
frame-tagged (`FamilyF0Structural.family j` turns faces by `ρʲ` and tags glues
`@Fj`), and by the writer parity because the three outgoing chains land
`TDN_12` at different parities (`R5TdnParity.c1_c3_opposite`) on the same side
and the literal `TDN_12` key, marker and gate tiles of the two parities differ.
The key cell is parity-independent (the `DST_ST` cell depends only on column and
bit).  A side- or parity-independent key datum is the constant function. -/
structure WordKeys (SL : Type) where
  /-- The key cell of column `j` carrying bit `β` (sender frame). -/
  keyCell : ℕ → Bool → Pt
  /-- The key tile of column `j` carrying bit `β` on an edge leaving side `s`,
  written at `TDN_12` parity `p` (`keyTile s p j β`). -/
  keyTile : Side → Bool → ℕ → Bool → Tile3 SL
  /-- The chain-0-frame gate tile on side `s` at `TDN_12` parity `p`. -/
  gateTile : Side → Bool → Tile3 SL
  /-- The `TDN_12` head marker cell of edge `e` (the inherited DRP/head stop
  `Q6serChainMaterial.drpStop` in the receiver frame, `recvCell n e drpStop`). -/
  markerCell : Edge → Cell
  /-- The `TDN_12` head marker tile on an edge leaving side `s` at parity `p`. -/
  markerTile : Side → Bool → Tile3 SL

/-- Bit `j` of a word (`false` beyond its end). -/
def bit (v : List Bool) (j : ℕ) : Bool := v.getD j false

/-- **The keyed word receipt** of `v` on edge `e`, written at `TDN_12` parity `p`. -/
def wordReceipt (n C M : ℕ) (K : WordKeys SL) (p : Bool) (e : Edge) (v : Payload C M) :
    Receipt SL :=
  ⟨(Finset.range (C + 2)).image fun j =>
    (place n (slice.embed e.1) e.2.val (K.keyCell j (bit v.1 j)), K.keyTile e.2 p j (bit v.1 j))⟩

/-- **The marked word** at parity `p`: the keyed word plus the `TDN_12` head
marker of the same parity. -/
def markedWord (n C M : ℕ) (K : WordKeys SL) (p : Bool) (e : Edge) (v : Payload C M) :
    Receipt SL :=
  (wordReceipt n C M K p e v).withGate (K.markerCell e) (K.markerTile e.2 p)

/-- **The publication receipt** at `TDN_12` parity `p`: the marked word at parity
`p` plus the placed gate tile of the edge's side and parity `p` (one parity for
keys, marker and gate: they are written by one pass). -/
def pubReceipt (n C M : ℕ) (K : WordKeys SL) (p : Bool) (e : Edge) (v : Payload C M) :
    Receipt SL :=
  (markedWord n C M K p e v).withGate (gateCell n e.1 e.2) (K.gateTile e.2 p)

/-- **Key exclusivity** (finite per-column physical certificate), in the
gate-based parity-unique form of an earlier analysis §B: the two parity gates of one side
differ (so a complete publication's gate fixes its writer parity,
`pubReceipt_parity_eq`), and the two key placements of one column at one writer
parity are never both present at a producible state.  Cross-parity key
exclusivity is not needed: two publications on one edge at one assembly have the
same gate tile, hence the same parity. -/
structure KeyExclusive (S : System 3 SL) (n : ℕ) (K : WordKeys SL) : Prop where
  /-- The gates of the two `TDN_12` parities differ on every side. -/
  gate_parity_ne : ∀ s : Side, K.gateTile s false ≠ K.gateTile s true
  /-- Same-parity key exclusivity. -/
  keys : ∀ (b : Macro) (s : Side) (p : Bool) (j : ℕ) (x : S.State), S.Producible x →
    x.1 (place n (slice.embed b) s.val (K.keyCell j false)) = some (K.keyTile s p j false) →
    x.1 (place n (slice.embed b) s.val (K.keyCell j true)) = some (K.keyTile s p j true) → False

omit [DecidableEq SL] in
/-- Distinct parity gates determine the parity. -/
theorem gateTile_parity_eq {K : WordKeys SL} (hsep : ∀ s : Side, K.gateTile s false ≠ K.gateTile s true)
    {s : Side} {p p' : Bool} (h : K.gateTile s p = K.gateTile s p') : p = p' := by
  cases p <;> cases p'
  · rfl
  · exact absurd h (hsep s)
  · exact absurd h.symm (hsep s)
  · rfl

theorem bit_eq_getElem {v : List Bool} {j : ℕ} (hj : j < v.length) : bit v j = v[j] := by
  simp [bit, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

/-! ## 2. Families -/


/-! ## 3. Logical writer blocks -/

/-- The gate cells a block reads: those of its incoming edges. -/
def portInput (n : ℕ) (b : Macro) : Set Cell :=
  {p | ∃ e : Edge, destination e = b ∧ gateCell n e.1 e.2 = p}

/-- The downward face. -/
def down : Direction 3 := ⟨2, .negative⟩

/-- The sender's declared exits: its gate tile bonds down into the reader cell. -/
def portExits (n : ℕ) (b : Macro) : Set (Cell × Direction 3) :=
  {x | ∃ e : Edge, e.1 = b ∧ x = (readerCell n e.1 e.2, down)}

/-- **The reader sits directly above the gate.** -/
theorem translate_down_reader (n : ℕ) (e : Edge) :
    Position.translate down.step (readerCell n e.1 e.2) = gateCell n e.1 e.2 := by
  obtain ⟨b, s⟩ := e
  rw [readerCell_eq_at, gateCell_eq_at]
  funext k
  fin_cases k <;> fin_cases s <;>
    simp [Position.translate, down, Direction.step, AxisSign.coefficient,
      RetentionR5Commit.at_, RetentionR5Home.vec, rotSide]

/-- **The port exits are declared handoffs** (`Compatible.exits_ok` on the
interface): the reader cell is the receiver's, and the gate is its input. -/
theorem reader_exit_ok (n : ℕ) (e : Edge) :
    readerCell n e.1 e.2 ∈ portOwn n (destination e) ∧
      Position.translate down.step (readerCell n e.1 e.2) ∈ portInput n (destination e) :=
  ⟨readerCell_mem_portOwn n e, by rw [translate_down_reader]; exact ⟨e, rfl, rfl⟩⟩

/-! ### Depth separation at the seam (I2-WRITER-PARTITION.md, final verdict)

The one place a sender's footprint enters another writer's block is the
crossing of its transit legs into the neighbour across the crossed face.  The
certificate separating them is affine in receiver depth: every sender crossing
cell is at receiver depth `≤ 122` (`transit_depth_le`, from
`RetentionR5Notch.notch_is_tdn12`: depth `97 + u.y` with `u.y ≤ 25` in the
notch, `< 113` outside it), and every receiver-family writer cell is at depth
`≥ 127` from every face (`R5Writers.recv_deep`, the audit's finite table bound:
Q6SER `tasks` 130, SELECT 130, RET and C'/D' 127, FUP/FAN/OUT 181, RACE
interior; side 0 run, the other sides by rotation).  The reader cells are
interface cells (`portOwn`), not part of `recvOwn`. -/

/-- Centred coordinates of a cell in block `q` (inverse of `RetentionR5Commit.at_`). -/
def centred (n : ℕ) (q p : Position 3) : Pt :=
  (p 0 - (scaleInt (ReprR5.blockScale n) * q 0 + ReprR5.halfScale n),
    p 1 - (scaleInt (ReprR5.blockScale n) * q 1 + ReprR5.halfScale n),
    p 2 - (scaleInt (ReprR5.blockScale n) * q 2 + ReprR5.halfScale n))

theorem centred_at (n : ℕ) (q : Position 3) (w : Pt) :
    centred n q (RetentionR5Commit.at_ n q w) = w := by
  obtain ⟨w1, w2, w3⟩ := w
  simp [centred, RetentionR5Commit.at_, RetentionR5Home.vec]

/-- **Sender side of the seam** (affine, every `n`): a transit cell of sender
`q` lies in the neighbour across some face `f` at receiver depth at most 122. -/
theorem transit_depth_le {n : ℕ} {tpl : RetentionR5Home.PassTemplates n} {q p : Position 3}
    (h : RetentionR5Home.r5Transit n tpl q p) :
    ∃ f : Fin 4,
      blockIndex (ReprR5.blockScale n) p = q + RetentionR5Home.vec (RetentionR5Commit.dirOf f) ∧
      RetentionR5Notch.depthOf (ReprR5.halfScale n) f
        (centred n (q + RetentionR5Home.vec (RetentionR5Commit.dirOf f)) p) ≤ 122 := by
  obtain ⟨⟨side, s, i, hlo, hhi, u, hu, rfl⟩, hne⟩ := h
  have hout : ¬ RetentionR5Commit.InCube (ReprR5.halfScale n)
      (ScaleR5.rot ((RetentionR5Home.leg n s).place i u) side) := by
    intro hin
    exact hne (by rw [RetentionR5Commit.place_eq_at]; exact RetentionR5Commit.blockIndex_at n q hin)
  have hs := RetentionR5Commit.strip_of_outside n side s i u hlo hhi (tpl.box s i u hu) hout
  refine ⟨RetentionR5Commit.face side s, ?_, ?_⟩
  · rw [RetentionR5Commit.place_eq_at, RetentionR5Commit.at_recv n q (RetentionR5Commit.face side s)]
    exact RetentionR5Commit.blockIndex_at n _
      (RetentionR5Commit.inCube_of_inStrip (RetentionR5Commit.half_ge' n) hs)
  · rw [RetentionR5Commit.place_eq_at, RetentionR5Commit.at_recv n q (RetentionR5Commit.face side s),
      centred_at]
    have hy := (tpl.box s i u hu).2.2.2.1
    by_cases hd : 113 ≤ RetentionR5Notch.depthOf (ReprR5.halfScale n) (RetentionR5Commit.face side s)
        (RetentionR5Commit.recv (ScaleR5.scaleR5 n) (RetentionR5Commit.face side s)
          (ScaleR5.rot ((RetentionR5Home.leg n s).place i u) side))
    · obtain ⟨-, heq, -⟩ :=
        RetentionR5Notch.notch_is_tdn12 n side s i u hlo hhi (tpl.box s i u hu) hout hd
      rw [heq]; omega
    · omega

/-- The sender crossing footprint of `b`: its transit cells, less the interface cells. -/
def crossCells (n : ℕ) (tpl : RetentionR5Home.PassTemplates n) (b : Macro) : Set Cell :=
  {p | RetentionR5Home.r5Transit n tpl (slice.embed b) p ∧ ∀ c, p ∉ portOwn n c}

/-- **The carved non-interface cells** of `b`: crossing, receiver-family and
core cells, less the handoff cells of every edge. -/
def carved (n : ℕ) (tpl : RetentionR5Home.PassTemplates n) (recvOwn core : Macro → Set Cell)
    (hand : Edge → Block 3 SL) (b : Macro) : Set Cell :=
  (crossCells n tpl b ∪ recvOwn b ∪ core b) \ {p | ∃ e, p ∈ (hand e).own}

/-- **The non-interface writer data**, with the seam certificates and the
compatibility with the interface cells.

The owned non-interface cells of `b` are its crossing footprint (`crossCells`,
in the neighbours), its receiver-family cells `recvOwn b` and its other cells
`core b` (both in its own block).  Disjointness across writers is *proved*
(`R5Writers.rest_disjoint`) from four certificates:
* `recv_home`, `core_home`: receiver-family and core cells lie in their block;
* `core_not_strip`: core cells avoid the four receiving strips of their block
  (the strips hold the incoming transit, `RetentionR5Commit.transit_strip`);
* `cross_recv_hand`: a crossing cell that is a receiver-family cell is a
  handoff cell of some edge (carved out of both).  The unconditional form (no
  crossing cell is a receiver-family cell) follows from
  `cross_not_recv_of_deep` for families deeper than 122; with the Q6SER cells
  in `recvOwn` it is **false** (`R5ServiceSeam.static_seam_fails`), and the
  overlap is exactly the read guards (`R5ServiceSeam.land_intake_guard`). -/
structure R5Writers (SL : Type) (n : ℕ) where
  /-- The per-pass templates of the transit legs (sender crossing footprint). -/
  tpl : RetentionR5Home.PassTemplates n
  /-- The receiver-family footprint (intake Q6SER, SELECT, RET, C'/D', RACE, FUP/FAN/OUT). -/
  recvOwn : Macro → Set Cell
  /-- All other owned cells (the in-block legs, stock). -/
  core : Macro → Set Cell
  /-- The handoff interface of each edge (its owned cells: the read guards of
  the delivery along the edge, `R5ServiceSeam.guardCells`). -/
  hand : Edge → Block 3 SL
  /-- Other input cells. -/
  restInput : Macro → Set Cell
  /-- Other exits. -/
  restExits : Macro → Set (Cell × Direction 3)
  /-- Port alphabets. -/
  port : Macro → Cell → Set (Tile3 SL)
  /-- Reachable contents. -/
  reach : Macro → Set (RawAssembly 3 (GluePort SL))
  /-- The arrival rely of each writer block (the source analysis (a); the receiver's rely
  on the correlated read guards). -/
  rely : Macro → RawAssembly 3 (GluePort SL) → Cell → Tile3 SL → Prop
  /-- Receiver-family cells lie in their own block. -/
  recv_home : ∀ c p, p ∈ recvOwn c → blockIndex (ReprR5.blockScale n) p = slice.embed c
  /-- Core cells lie in their own block. -/
  core_home : ∀ c p, p ∈ core c → blockIndex (ReprR5.blockScale n) p = slice.embed c
  /-- Core cells avoid the receiving strips of their block. -/
  core_not_strip : ∀ c p, p ∈ core c → ∀ f : Fin 4,
    ¬ RetentionR5Commit.InStrip (ReprR5.halfScale n) f (centred n (slice.embed c) p)
  /-- **The carved seam field**: a crossing cell that is a receiver-family cell
  is a handoff cell (`R5ServiceSeam.land_intake_guard`; the unconditional
  static form is false, `R5ServiceSeam.static_seam_fails`). -/
  cross_recv_hand : ∀ b c p, p ∈ crossCells n tpl b → p ∈ recvOwn c → ∃ e, p ∈ (hand e).own
  /-- Handoff cells of different edges differ. -/
  hand_disjoint : ∀ e e', e ≠ e' → ∀ p ∈ (hand e).own, p ∉ (hand e').own
  /-- Handoff cells avoid every interface (gate/reader) cell. -/
  hand_not_port : ∀ e c p, p ∈ (hand e).own → p ∉ portOwn n c
  /-- Receiver-family and core cells avoid every interface cell. -/
  rest_ports : ∀ b c, ∀ p ∈ recvOwn b ∪ core b, p ∉ portOwn n c
  /-- Other exits are declared handoffs, into a macroblock or an interface. -/
  rest_exits_ok : ∀ c p f, (p, f) ∈ restExits c →
    (∃ b, p ∈ portOwn n b ∪ carved n tpl recvOwn core hand b ∧
      Position.translate f.step p ∈ portInput n b ∪ restInput b) ∨
    (∃ e, p ∈ (hand e).own ∧ Position.translate f.step p ∈ (hand e).input)
  /-- Interface exits are declared handoffs, into a macroblock or an interface. -/
  hand_exits_ok : ∀ e p f, (p, f) ∈ (hand e).exits →
    (∃ b, p ∈ portOwn n b ∪ carved n tpl recvOwn core hand b ∧
      Position.translate f.step p ∈ portInput n b ∪ restInput b) ∨
    (∃ e', p ∈ (hand e').own ∧ Position.translate f.step p ∈ (hand e').input)
  /-- Port alphabets match along inputs (macroblock to macroblock). -/
  port_ok : ∀ b c s, s ∈ portOwn n b ∪ carved n tpl recvOwn core hand b →
    s ∈ portInput n c ∪ restInput c → port b s ⊆ port c s
  /-- Port alphabets match along inputs (macroblock to interface). -/
  port_block_hand : ∀ b e s, s ∈ portOwn n b ∪ carved n tpl recvOwn core hand b →
    s ∈ (hand e).input → port b s ⊆ (hand e).port s
  /-- Port alphabets match along inputs (interface to macroblock). -/
  port_hand_block : ∀ e c s, s ∈ (hand e).own →
    s ∈ portInput n c ∪ restInput c → (hand e).port s ⊆ port c s
  /-- Port alphabets match along inputs (interface to interface). -/
  port_hand_hand : ∀ e e' s, s ∈ (hand e).own → s ∈ (hand e').input →
    (hand e).port s ⊆ (hand e').port s

/-- The non-interface owned cells of `b` (handoff cells carved out). -/
def R5Writers.rest {n : ℕ} (W : R5Writers SL n) (b : Macro) : Set Cell :=
  carved n W.tpl W.recvOwn W.core W.hand b

/-- **The depth discharge of the unconditional crossing/receiver separation** for any receiver family deeper than
122 from every face: sender crossing cells are at receiver depth `≤ 122`
(`transit_depth_le`). -/
theorem cross_not_recv_of_deep {n : ℕ} {tpl : RetentionR5Home.PassTemplates n}
    (A : Macro → Set Cell)
    (hhome : ∀ c p, p ∈ A c → blockIndex (ReprR5.blockScale n) p = slice.embed c)
    (hdeep : ∀ c (f : Fin 4) p, p ∈ A c →
      123 ≤ RetentionR5Notch.depthOf (ReprR5.halfScale n) f (centred n (slice.embed c) p))
    {b c : Macro} {p : Cell} (hb : p ∈ crossCells n tpl b) (hc : p ∈ A c) : False := by
  obtain ⟨f, hblk, hd⟩ := transit_depth_le hb.1
  have hq : slice.embed b + RetentionR5Home.vec (RetentionR5Commit.dirOf f) = slice.embed c := by
    rw [← hblk, hhome c p hc]
  rw [hq] at hd
  have := hdeep c f p hc
  omega

/-- A crossing cell sits in a receiving strip of its block. -/
theorem cross_strip {n : ℕ} {tpl : RetentionR5Home.PassTemplates n} {b : Macro} {p : Cell}
    (hb : p ∈ crossCells n tpl b) :
    ∃ f : Fin 4, RetentionR5Commit.InStrip (ReprR5.halfScale n) f
      (centred n (blockIndex (ReprR5.blockScale n) p) p) := by
  obtain ⟨f, r, hs, hp, hblk⟩ := RetentionR5Commit.transit_strip hb.1
  refine ⟨f, ?_⟩
  rw [hblk, hp, centred_at]
  exact hs

omit [DecidableEq SL] in
/-- **Non-interface cells of different writers are disjoint** (proved; the
only crossing/receiver overlap is carved out). -/
theorem R5Writers.rest_disjoint {n : ℕ} (W : R5Writers SL n) (b c : Macro) (hbc : b ≠ c) :
    ∀ p ∈ W.rest b, p ∉ W.rest c := by
  -- a crossing cell is not a core cell of any block
  have hcc : ∀ b c p, p ∈ crossCells n W.tpl b → p ∉ W.core c := by
    intro b c p hb hc
    obtain ⟨f, hs⟩ := cross_strip hb
    rw [W.core_home c p hc] at hs
    exact W.core_not_strip c p hc f hs
  -- two home cells of different blocks differ
  have hhome : ∀ p, (p ∈ W.recvOwn b ∨ p ∈ W.core b) → (p ∈ W.recvOwn c ∨ p ∈ W.core c) →
      False := by
    intro p hb hc
    have e1 : blockIndex (ReprR5.blockScale n) p = slice.embed b := by
      rcases hb with hb | hb
      · exact W.recv_home b p hb
      · exact W.core_home b p hb
    have e2 : blockIndex (ReprR5.blockScale n) p = slice.embed c := by
      rcases hc with hc | hc
      · exact W.recv_home c p hc
      · exact W.core_home c p hc
    exact hbc (embed_injective (e1.symm.trans e2))
  rintro p ⟨hb, hbh⟩ ⟨hc, -⟩
  rcases hb with (hb | hb) | hb <;> rcases hc with (hc | hc) | hc
  · exact hbc (embed_injective (RetentionR5Commit.r5Transit_functional hb.1 hc.1))
  · exact hbh (W.cross_recv_hand b c p hb hc)
  · exact hcc b c p hb hc
  · exact hbh (W.cross_recv_hand c b p hc hb)
  · exact hhome p (Or.inl hb) (Or.inl hc)
  · exact hhome p (Or.inl hb) (Or.inr hc)
  · exact hcc c b p hc hb
  · exact hhome p (Or.inr hb) (Or.inl hc)
  · exact hhome p (Or.inr hb) (Or.inr hc)

omit [DecidableEq SL] in
/-- Non-interface cells avoid the interface cells. -/
theorem R5Writers.rest_not_port {n : ℕ} (W : R5Writers SL n) (b c : Macro) :
    ∀ p ∈ W.rest b, p ∉ portOwn n c := by
  intro p hp
  rcases hp.1 with (hp | hp) | hp
  · exact hp.2 c
  · exact W.rest_ports b c p (Or.inl hp)
  · exact W.rest_ports b c p (Or.inr hp)

/-- **The logical writer block of `b`.** -/
def writerBlock {n : ℕ} (W : R5Writers SL n) (b : Macro) : Block 3 SL where
  own := portOwn n b ∪ W.rest b
  input := portInput n b ∪ W.restInput b
  exits := portExits n b ∪ W.restExits b
  port := W.port b
  reach := W.reach b
  arrivalRel := W.rely b

omit [DecidableEq SL] in
/-- A handoff cell is in no macroblock's owned set. -/
theorem R5Writers.hand_not_block {n : ℕ} (W : R5Writers SL n) {e : Edge} {b : Macro} {p : Cell}
    (he : p ∈ (W.hand e).own) : p ∉ (writerBlock W b).own := by
  rintro (hb | hb)
  · exact W.hand_not_port e b p he hb
  · exact hb.2 ⟨e, he⟩

omit [DecidableEq SL] in
/-- **The static partition is compatible**: macroblock writer blocks and one
handoff interface per edge (the source analysis, option 2'). -/
theorem r5Region_compatible {n : ℕ} (W : R5Writers SL n)
    (harr : ArrivalCompatible (regionOf (writerBlock W) W.hand)) :
    Compatible (regionOf (writerBlock W) W.hand) where
  disjoint o o' hne p hp hp' := by
    cases o with
    | block b =>
      cases o' with
      | block c =>
        have hbc : b ≠ c := fun h => hne (by rw [h])
        rcases hp with hb | hb <;> rcases hp' with hc | hc
        · exact portOwn_disjoint n hbc hb hc
        · exact W.rest_not_port c b p hc hb
        · exact W.rest_not_port b c p hb hc
        · exact W.rest_disjoint b c hbc p hb hc
      | handoff e => exact W.hand_not_block hp' hp
    | handoff e =>
      cases o' with
      | block c => exact W.hand_not_block hp hp'
      | handoff e' => exact W.hand_disjoint e e' (fun h => hne (by rw [h])) p hp hp'
  exits_ok o p f h := by
    cases o with
    | block c =>
      rcases h with ⟨e, -, he⟩ | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        obtain ⟨h1, h2⟩ := reader_exit_ok n e
        exact ⟨.block (destination e), Or.inl h1, Or.inl h2⟩
      · rcases W.rest_exits_ok c p f h with ⟨b, h1, h2⟩ | ⟨e, h1, h2⟩
        · exact ⟨.block b, h1, h2⟩
        · exact ⟨.handoff e, h1, h2⟩
    | handoff e =>
      rcases W.hand_exits_ok e p f h with ⟨b, h1, h2⟩ | ⟨e', h1, h2⟩
      · exact ⟨.block b, h1, h2⟩
      · exact ⟨.handoff e', h1, h2⟩
  port_ok o o' s hs hs' := by
    cases o with
    | block b =>
      cases o' with
      | block c => exact W.port_ok b c s hs hs'
      | handoff e => exact W.port_block_hand b e s hs hs'
    | handoff e =>
      cases o' with
      | block c => exact W.port_hand_block e c s hs hs'
      | handoff e' => exact W.port_hand_hand e e' s hs hs'
  arrivals := harr

omit [DecidableEq SL] in
/-- **Paired arrivals when every block relies on every arrival** (the legacy
uncorrelated closure; `Sound.arrive` then closes each guard independently). -/
theorem r5Region_arrivals_of_forall {n : ℕ} (W : R5Writers SL n)
    (hrely : ∀ b y p t, W.rely b y p t) (hhand : ∀ e y p t, (W.hand e).arrivalRel y p t) :
    ArrivalCompatible (regionOf (writerBlock W) W.hand) :=
  arrivalCompatible_of_forall fun o y p t => by
    cases o with
    | block b => exact hrely b y p t
    | handoff e => exact hhand e y p t

/-! ## 4. Records and the model -/

end Tile.Section4.Round3.R5ServiceModel

#print axioms Tile.Section4.Round3.R5ServiceModel.translate_down_reader
#print axioms Tile.Section4.Round3.R5ServiceModel.reader_exit_ok
#print axioms Tile.Section4.Round3.R5ServiceModel.transit_depth_le
#print axioms Tile.Section4.Round3.R5ServiceModel.cross_not_recv_of_deep
#print axioms Tile.Section4.Round3.R5ServiceModel.cross_strip
#print axioms Tile.Section4.Round3.R5ServiceModel.R5Writers.rest_disjoint
#print axioms Tile.Section4.Round3.R5ServiceModel.R5Writers.rest_not_port
#print axioms Tile.Section4.Round3.R5ServiceModel.r5Region_compatible
#print axioms Tile.Section4.Round3.R5ServiceModel.r5Region_arrivals_of_forall