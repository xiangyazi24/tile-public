/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Model.ServiceInstallLayout
public import Tile.Construction.Native.RetentionNotch
public import Tile.Construction.Model.ServiceGate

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
* `destination`, `receivingSide`: the layout's (`Tile.Construction.Model.ServiceInstallLayout`).
* `Payload = Payload C M`, the delivered Q6SER words.
* `publishedAt e v x`: the **keyed word receipt** of `v` at the edge's key cells
  (`wordReceipt`, one keyed tile per column `j < C + 2`, placed in the sender's
  chain-0 frame by `Tile.Construction.Chain.RetentionHome.place`) **plus the `TDN_12` head marker**
  `markerTile e.2 p` at `markerCell e` (`markedWord`) **plus the placed gate tile**
  `gateTile e.2 p` at `gateCell n e.1 e.2` (`pubReceipt`), all at one `TDN_12`
  generation parity `p`, for either `p` (`PubHolds`; the receiver does not know
  which chain, hence which parity, published).  Positive, finite, monotone.
  Every tile is indexed by the edge's sender side `e.2` (the installed `TDN_12`
  tiles are frame-tagged; `Tile.Construction.Native.KeysClaims.pubReceipt_gate_tile` refutes a
  side-independent gate) and by the writer parity `p` (the literal final-pass
  key `DST_ST` and head-marker role 33 differ between the `e` and `o` writers,
  an earlier analysis §A.4/§B; `Tile.Construction.Native.KeyParams.keyTile_parity_ne`).  One
  existential parity governs keys, marker and gate together.
* `seedInput b s v`: the seed receipt holds in the seed state
  (`seedInputOf`); `inputAt b s v x`: the publication of the unique incoming
  edge **or** a seed input (`r5InputAt`, the the source analysis/the source analysis
  reconciliation).
* `blk = writerBlock`: owned cells `portOwn n b ∪ rest b` (the sender owns its
  gates, the receiver its first readers), input cells `portInput n b ∪ restInput
  b` (a receiver reads the gates of its incoming edges), exits `portExits n b ∪
  restExits b` (the sender's gate bonds down into the reader cell, `down`).
  `rest b` has the handoff cells of every edge carved out.
* `handoffBlk = W.hand` (the source analysis, option 2'): one static interface block per
  edge, owning the Q6SER read guards of that delivery
  (`Tile.Construction.Model.ServiceSeam.guardCells`); the delivered bit chooses the actor there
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
`Tile.Construction.Chain.RetentionCommit.r5Transit_functional`; crossing against core cells by the
receiving strips (`cross_strip`, `R5Writers.core_not_strip`); home cells of
different blocks by the block index; crossing against receiver-family cells by
the carved seam field `R5Writers.cross_recv_hand` (the overlap is carved out
into the handoff interfaces).

**The earlier static field `static_cross_recv` (no crossing cell is a
receiver-family cell) is false for the real layout** and was dropped (the source analysis
§3.1) when `recvOwn` holds the
Q6SER writes and `crossCells` the TDN_12 writes.  In the consumer frame
(`Tile.Construction.Passes.Tdn.KPass.cAt_consumer`, Q6SER first LU `(-1,1,1)` = gate
`+ (0,0,1)`) the Q6SER row occupies receiver depths 113 to 139 (odd) / 113 to
140 (even), inside the sender's TDN_12 band (113 to 122); the audit's `tasks`
minimum 130 came from the `probe6_serializer_prefix.setup()` frame, placed 17
rows too deep.  The TDN_12 station copying bit `1` writes the Q6SER read guard
`(2,0,0)` of its column, and the Q6SER station reading bit `0` writes that same
cell (`Tile.Construction.Model.ServiceSeam.static_seam_fails`, both parity pairings, every `n`).  So
no static split of the candidate cells of all words between sender and
receiver exists, per chain or per parity; `CrossBlock.Compatible.disjoint` has
no state in it, so no runtime premise repairs it.  What
holds is per delivery: a delivery and an intake at the same edge with the same
stamp (origin, writer parity, word) and opposite parities are disjoint
(`Tile.Construction.Model.ServiceSeam.seam_paired`, every word length and word;
`Tile.Construction.Model.ServiceSeam.tdn_e_odd_q6ser_disjoint` on the real schedules), packaged as
`R5DeliverySeam.CrossRecvCert` with the historical invariant
`R5DeliverySeam.PairingAt` (the source analysis §4).  The static partition that does
exist (the source analysis): landing and intake footprints of any two words of the same
length meet only at the read guards (`Tile.Construction.Model.ServiceSeam.land_intake_guard`, from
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

namespace Tile.Construction.Model.ServiceModel

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.ATAM.R5Service
open Tile.Construction.Probe.CrossBlock
open Tile.Construction.Model.ServiceInstallLayout
open Tile.Construction.Model.ServiceGate
open Tile.Construction.Model.Scale (Pt)
open Tile.Construction.Chain.RetentionHome (place)

variable {SL : Type} [DecidableEq SL] {TT : Type}

/-! ## 1. Keyed word receipts -/

/-- Key cells and tiles of the delivered word, in the sender's chain-0 frame:
on an edge leaving side `s`, written by a `TDN_12` pass of writer parity `p`
(`true` = `o`), column `j` carrying bit `β` is certified by tile
`keyTile s p j β` at `keyCell j β` (placed by `place n _ s`); `markerTile s p` is
the head marker and `gateTile s p` the final TDN gate of that pass.

The tiles are indexed by the sender side `s` because the installed tiles are
frame-tagged (`Tile.Construction.Family.F0.family j` turns faces by `ρʲ` and tags glues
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
  `Tile.Construction.Prefix.ReaderChainMaterial.drpStop` in the receiver frame, `recvCell n e
  drpStop`). -/
  markerCell : Edge → Cell
  /-- The `TDN_12` head marker tile on an edge leaving side `s` at parity `p`. -/
  markerTile : Side → Bool → Tile3 SL

/-- Bit `j` of a word (`false` beyond its end). -/
def bit (v : List Bool) (j : ℕ) : Bool := v.getD j false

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

/-! ## 2. Families -/


/-! ## 3. Logical writer blocks -/

/-- The gate cells a block reads: those of its incoming edges. -/
def portInput (n : ℕ) (b : Macro) : Set Cell :=
  {p | ∃ e : Edge, destination e = b ∧ gateCell n e.1 e.2 = p}

/-- The downward face. -/
def down : Direction 3 := ⟨2, .negative⟩

/-! ### Depth separation at the seam (I2-WRITER-PARTITION.md, final verdict)

The one place a sender's footprint enters another writer's block is the
crossing of its transit legs into the neighbour across the crossed face.  The
certificate separating them is affine in receiver depth: every sender crossing
cell is at receiver depth `≤ 122` (`transit_depth_le`, from
`Tile.Construction.Native.RetentionNotch.notch_is_tdn12`: depth `97 + u.y` with `u.y ≤ 25` in the
notch, `< 113` outside it), and every receiver-family writer cell is at depth
`≥ 127` from every face (`R5Writers.recv_deep`, the audit's finite table bound:
Q6SER `tasks` 130, SELECT 130, RET and C'/D' 127, FUP/FAN/OUT 181, RACE
interior; side 0 run, the other sides by rotation).  The reader cells are
interface cells (`portOwn`), not part of `recvOwn`. -/

/-- Centred coordinates of a cell in block `q` (inverse of
`Tile.Construction.Chain.RetentionCommit.at_`). -/
def centred (n : ℕ) (q p : Position 3) : Pt :=
  (p 0 - (scaleInt (Tile.Construction.Model.Repr.blockScale n) * q 0 +
      Tile.Construction.Model.Repr.halfScale n),
    p 1 - (scaleInt (Tile.Construction.Model.Repr.blockScale n) * q 1 +
        Tile.Construction.Model.Repr.halfScale n),
    p 2 - (scaleInt (Tile.Construction.Model.Repr.blockScale n) * q 2 +
        Tile.Construction.Model.Repr.halfScale n))

theorem centred_at (n : ℕ) (q : Position 3) (w : Pt) :
    centred n q (Tile.Construction.Chain.RetentionCommit.at_ n q w) = w := by
  obtain ⟨w1, w2, w3⟩ := w
  simp [centred, Tile.Construction.Chain.RetentionCommit.at_,
      Tile.Construction.Chain.RetentionHome.vec]

/-- **Sender side of the seam** (affine, every `n`): a transit cell of sender
`q` lies in the neighbour across some face `f` at receiver depth at most 122. -/
theorem transit_depth_le {n : ℕ} {tpl : Tile.Construction.Chain.RetentionHome.PassTemplates n}
    {q p : Position 3}
    (h : Tile.Construction.Chain.RetentionHome.r5Transit n tpl q p) :
    ∃ f : Fin 4,
      blockIndex (Tile.Construction.Model.Repr.blockScale n) p = q +
          Tile.Construction.Chain.RetentionHome.vec (Tile.Construction.Chain.RetentionCommit.dirOf
          f) ∧
      Tile.Construction.Native.RetentionNotch.depthOf (Tile.Construction.Model.Repr.halfScale n) f
        (centred n (q + Tile.Construction.Chain.RetentionHome.vec
            (Tile.Construction.Chain.RetentionCommit.dirOf f)) p) ≤ 122 := by
  obtain ⟨⟨side, s, i, hlo, hhi, u, hu, rfl⟩, hne⟩ := h
  have hout : ¬ Tile.Construction.Chain.RetentionCommit.InCube
      (Tile.Construction.Model.Repr.halfScale n)
      (Tile.Construction.Model.Scale.rot ((Tile.Construction.Chain.RetentionHome.leg n s).place i u)
          side) := by
    intro hin
    exact hne (by rw [Tile.Construction.Chain.RetentionCommit.place_eq_at]; exact
                    Tile.Construction.Chain.RetentionCommit.blockIndex_at n q hin)
  have hs := Tile.Construction.Chain.RetentionCommit.strip_of_outside n side s i u hlo hhi
      (tpl.box s i u hu) hout
  refine ⟨Tile.Construction.Chain.RetentionCommit.face side s, ?_, ?_⟩
  · rw [Tile.Construction.Chain.RetentionCommit.place_eq_at,
      Tile.Construction.Chain.RetentionCommit.at_recv n q
      (Tile.Construction.Chain.RetentionCommit.face side s)]
    exact Tile.Construction.Chain.RetentionCommit.blockIndex_at n _
      (Tile.Construction.Chain.RetentionCommit.inCube_of_inStrip
          (Tile.Construction.Chain.RetentionCommit.half_ge' n) hs)
  · rw [Tile.Construction.Chain.RetentionCommit.place_eq_at,
      Tile.Construction.Chain.RetentionCommit.at_recv n q
      (Tile.Construction.Chain.RetentionCommit.face side s),
      centred_at]
    have hy := (tpl.box s i u hu).2.2.2.1
    by_cases hd : 113 ≤ Tile.Construction.Native.RetentionNotch.depthOf
        (Tile.Construction.Model.Repr.halfScale n) (Tile.Construction.Chain.RetentionCommit.face
        side s)
        (Tile.Construction.Chain.RetentionCommit.recv (Tile.Construction.Model.Scale.scaleR5 n)
            (Tile.Construction.Chain.RetentionCommit.face side s)
          (Tile.Construction.Model.Scale.rot ((Tile.Construction.Chain.RetentionHome.leg n s).place
              i u) side))
    · obtain ⟨-, heq, -⟩ :=
        Tile.Construction.Native.RetentionNotch.notch_is_tdn12 n side s i u hlo hhi
            (tpl.box s i u hu) hout hd
      rw [heq]; omega
    · omega

/-- The sender crossing footprint of `b`: its transit cells, less the interface cells. -/
def crossCells (n : ℕ) (tpl : Tile.Construction.Chain.RetentionHome.PassTemplates n) (b : Macro) :
    Set Cell :=
  {p | Tile.Construction.Chain.RetentionHome.r5Transit n tpl (slice.embed b) p ∧ ∀ c, p ∉
      portOwn n c}

/-- **The carved non-interface cells** of `b`: crossing, receiver-family and
core cells, less the handoff cells of every edge. -/
def carved (n : ℕ) (tpl : Tile.Construction.Chain.RetentionHome.PassTemplates n)
    (recvOwn core : Macro → Set Cell)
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
  (the strips hold the incoming transit, `Tile.Construction.Chain.RetentionCommit.transit_strip`);
* `cross_recv_hand`: a crossing cell that is a receiver-family cell is a
  handoff cell of some edge (carved out of both).  The unconditional form (no
  crossing cell is a receiver-family cell) follows from
  `cross_not_recv_of_deep` for families deeper than 122; with the Q6SER cells
  in `recvOwn` it is **false** (`Tile.Construction.Model.ServiceSeam.static_seam_fails`), and the
  overlap is exactly the read guards (`Tile.Construction.Model.ServiceSeam.land_intake_guard`). -/
structure R5Writers (SL : Type) (n : ℕ) where
  /-- The per-pass templates of the transit legs (sender crossing footprint). -/
  tpl : Tile.Construction.Chain.RetentionHome.PassTemplates n
  /-- The receiver-family footprint (intake Q6SER, SELECT, RET, C'/D', RACE, FUP/FAN/OUT). -/
  recvOwn : Macro → Set Cell
  /-- All other owned cells (the in-block legs, stock). -/
  core : Macro → Set Cell
  /-- The handoff interface of each edge (its owned cells: the read guards of
  the delivery along the edge, `Tile.Construction.Model.ServiceSeam.guardCells`). -/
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
  recv_home : ∀ c p, p ∈ recvOwn c → blockIndex (Tile.Construction.Model.Repr.blockScale n) p =
      slice.embed c
  /-- Core cells lie in their own block. -/
  core_home : ∀ c p, p ∈ core c → blockIndex (Tile.Construction.Model.Repr.blockScale n) p =
      slice.embed c
  /-- Core cells avoid the receiving strips of their block. -/
  core_not_strip : ∀ c p, p ∈ core c → ∀ f : Fin 4,
    ¬ Tile.Construction.Chain.RetentionCommit.InStrip (Tile.Construction.Model.Repr.halfScale n) f
        (centred n (slice.embed c) p)
  /-- **The carved seam field**: a crossing cell that is a receiver-family cell
  is a handoff cell (`Tile.Construction.Model.ServiceSeam.land_intake_guard`; the unconditional
  static form is false, `Tile.Construction.Model.ServiceSeam.static_seam_fails`). -/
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

/-! ## 4. Records and the model -/

end Tile.Construction.Model.ServiceModel

#print axioms Tile.Construction.Model.ServiceModel.transit_depth_le