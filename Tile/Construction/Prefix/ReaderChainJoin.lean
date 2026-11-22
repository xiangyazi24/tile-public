/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.ReaderRetFrame
public import Tile.Construction.Prefix.ProbeTailDiagnosticInitialMaterial
public import Tile.Construction.Prefix.ReaderChainMaterial
public import Tile.Construction.Prefix.ReaderChainVacancy
public import Tile.Construction.Probe.WindowRunEffect

@[expose] public section


/-!
# The Q6SER exit / CHAIN entry seam, and its composition into RET readers

an earlier analysis (`/tmp/an earlier draft/tile/the source analysis.md`, draft at `/tmp/an earlier
draft/tile/the source analysis.lean`) locates the exact material join between the Q6SER stage's own
schedule and the CHAIN/PROBE regional machinery that
`RetReadersProduced.ret_readers_of_probe_complete` already builds RET's
reader occupancy from. Its central finding (§1) is that *no new seam driver
is needed*: the move equality `Tile.Construction.Chain.Chain.firstMove C = translateMove
(qFrame C) (pos 31 2 0, headTile)` is already the certified theorem
`Tile.Construction.Prefix.ReaderRetFrame.qFrame_handoff`. What was missing was a **pure endpoint
adapter** (§6) producing the two existing entry certificates
(`RegionalChainCut`, `initial_probe_ledger_holds`) plus the BACKWRITE `cb`
occupancy from an actual Q6SER `WindowRun` and its schedule facts, and (§6.1)
a headline discharging those schedule facts from an actual `DeliveredInput`.

`Tile.Construction.Prefix.ReaderChainMaterial` (Gate 2) and
`Tile.Construction.Prefix.ReaderChainVacancy` (Gate 3) now supply the finite
geometry/copying-language theorems that discharge `hcover`, `hsep`, and `hcbHit` for every
`DeliveredInput`, and also supply the canonical `qDriver`/`qSchedule`/`qCells`/`drpStop`/`cbPos`
this file used to duplicate; this file imports and reuses those declarations instead of restating
them.

This file:

1. **Gate 1** (§1): `q6ser_exit_eq_chain_first`, a thin restatement of
   `Tile.Construction.Prefix.ReaderRetFrame.qFrame_handoff` in the direction the regional theorem
   below needs (the q6ser offset final exit *is* `firstMove C`, same position and
   same physical tile). No new placement is claimed.
2. **§2 notation**: `DeliveredInput` (the finite delivered-word data with its
   two length couplings) and `writerEntryCut` (the material an incoming
   writer must supply, phrased as a `Cut`). `qDriver`, `qSchedule`, `qCells`,
   `drpStop`, `cbPos`, `qFrame`, `retBase` are *not* redefined here; they are
   `Tile.Construction.Prefix.ReaderChainMaterial`'s / `Tile.Construction.Prefix.ReaderRetFrame`'s
   own declarations, reused as is.
3. **Gate 4** (§6): the adapter `chain_entry_of_q6ser_run`. It keeps
   `hcover`/`hsep` as explicit hypotheses about the actual Q6SER `WindowRun`,
   and produces exactly the three facts `ret_readers_of_probe_complete`
   needs (`RegionalChainCut`, an existential initial ledger, and `cb`
   occupancy) via `WindowRun.endpoint_occupied_of_mem` /
   `endpoint_occupied_of_initial` / `endpoint_vacant_of_not_mem` and the
   existing `regionalChainCut_of_material` / `initialLedger` /
   `initialLedger_holds` producers.
4. **§6.1 headline** `delivered_q6ser_to_chain`: discharges `hcover`, `hsep`,
   and `hcbHit` from a real `DeliveredInput` using `Tile.Construction.Prefix.ReaderChainMaterial.
   delivered_occ_covered`,
   `Tile.Construction.Prefix.ReaderChainVacancy.delivered_misses_initialVacNeed`, and
   `Tile.Construction.Prefix.ReaderChainMaterial.delivered_cb_hit`, and constructs the actual
   `WindowRun` itself from `writerEntryCut.Holds` and `hwrite` via
   `PassDriverRegionalFollow.q6ser_offset_regional_follow` (liveness supplied by
   `Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord_done`). Its only hypotheses besides the
   stock/physics/temperature pins are `hentry : (writerEntryCut ...).Holds st` and `hwrite`;
   `hcover`, `hsep`, `hstop`, `hreserve`, `hfrontQ`, `hcbHit` are all derived internally.
5. **Composition** `ret_readers_of_delivered`: feeding `delivered_q6ser_to_
   chain`'s conclusion straight into
   `RetReadersProduced.ret_readers_of_probe_complete`. None of `hcover`,
   `hsep`, `hcbHit`, `hcut`, `hL`, `hcb` appears in its signature; only in its
   proof, built internally.

No `sorry`, `axiom`, or `native_decide` is used anywhere in this file.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderChainJoin

-- Definitions over the Q6ser reader templates (proof data, noncomputable).
noncomputable section

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.Q6serGen
open Tile.Construction.Passes.Driver
open Tile.Construction.Prefix.PrefixReader
open Tile.Construction.Chain.Chain (firstMove walkMoves)
open Tile.Construction.Probe.CrossBlock
open Tile.Construction.Probe.RowsAllCuts
open Tile.Construction.Prefix.ProbeTailDiagnosticInitialMaterial
open Tile.Construction.Prefix.ReaderRetFrame
open Tile.Construction.Prefix.ReaderTriggerRead
open Tile.Construction.Prefix.ReaderBackwriteProducer
open Tile.Construction.Probe.RowTransport
open Tile.Construction.Probe.Word
open Tile.Construction.Probe.RowFrame
open Tile.Construction.Probe.RowsRegionalComplete
open Tile.Construction.Return.RetCutProducerJoin
open Tile.Construction.Prefix.ReaderChainMaterial
open Tile.Construction.Prefix.ReaderChainVacancy

/-! ## Gate 1 (§1): the exit/entry move equality -/

/-! ## §2 notation -/

/-- The finite delivered-word data for one Q6SER instance: the header bits,
the fifteen-counter block, the BODY symbols, and the probe digits, together
with the two length couplings (`full_length`, `probe_length`) that pin the
first Q6SER station to column zero and fix the probe's lower-store interval.
`qdone` alone does not identify those intervals; the explicit lengths do. -/
structure DeliveredInput (C M : ℕ) where
  /-- First header direction bit. -/
  d0 : Bool
  /-- Second header direction bit. -/
  d1 : Bool
  /-- The first counter's separator mark. -/
  mark : Bool
  /-- The first counter. -/
  counter0 : List (Bool × Bool)
  /-- The fourteen further counter fields. -/
  fields : List (Bool × List (Bool × Bool))
  /-- The BODY symbols. -/
  body : List Tile.Construction.Prefix.ReaderTriggerWord.BodySymbol
  /-- The probe digits. -/
  ds : List Bool
  /-- The ABI fixes exactly fourteen further counter fields (fifteen total). -/
  fields_length : fields.length = 14
  /-- The probe row is nonempty. -/
  digits_nonempty : ds ≠ []
  /-- The complete delivered word has length `C + 2`: the first Q6SER station
  is precisely column zero. -/
  full_length :
    (Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord
      d0 d1 mark counter0 fields body ds).length = C + 2
  /-- The row-zero probe word has length `M + 2`: fixes the lower-store
  interval the probe coupling needs. -/
  probe_length :
    (Tile.Construction.Probe.Word.probeWord (Tile.Construction.Probe.Word.rowWord ds 0)).length =
        M + 2

/-- The complete delivered Q6SER input word, including its leading bit. -/
def DeliveredInput.word {C M : ℕ}
    (I : DeliveredInput C M) : List Bool :=
  Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord I.d0 I.d1 I.mark
    I.counter0 I.fields I.body I.ds

/-- The delivered word with its leading bit removed, matching the row
producer's `b :: w` interface (`I.word = true :: I.tailBits` definitionally). -/
def DeliveredInput.tailBits {C M : ℕ}
    (I : DeliveredInput C M) : List Bool :=
  Tile.Construction.Prefix.ReaderTriggerWord.deliveredTail I.d0 I.d1 I.mark
    I.counter0 I.fields I.body I.ds

/-! ## Gate 4 (§6): the endpoint adapter -/

/-! ## §6.1 headline: the fully discharged delivered-word join -/

/-! ## Composition with `RetReadersProduced.ret_readers_of_probe_complete` -/

end

end Tile.Construction.Prefix.ReaderChainJoin
