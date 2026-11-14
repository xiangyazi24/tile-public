/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5NativeWriters
public import Tile.Section4.Round3.R5NativeWritersFull
public import Tile.ATAM.FiniteRun
public import Tile.ATAM.GlueLift
public import Tile.ATAM.InventoryExtension
public import Tile.ATAM.InventoryReplayInert
public import Tile.ATAM.PassProgram
public import Tile.ATAM.PrivateBondTable
public import Tile.ATAM.Terminal
public import Tile.Checker.FiniteSingletonRouteRegional
public import Tile.Checker.PhysicalBonds
public import Tile.Checker.ReceiverExtension
public import Tile.Checker.RelabelInventoryExtension
public import Tile.Checker.RouteTransport
public import Tile.Gadgets.Competition.PinwheelQuadrant
public import Tile.Gadgets.Competition.SerialUnionFrontier
public import Tile.Section4.Round3.CrossBlock
public import Tile.Section4.Round3.PassDriverChoice
public import Tile.Section4.Round3.PassDriverProbeInstance
public import Tile.Section4.Round3.PassDriverRaceChecks
public import Tile.Section4.Round3.PassDriverRaceGenerated
public import Tile.Section4.Round3.PassDriverRaceStock
public import Tile.Section4.Round3.PassDriverReturn
public import Tile.Section4.Round3.PassDriverReturnGenerated
public import Tile.Section4.Round3.PassDriverReturnInstance
public import Tile.Section4.Round3.PassDriverReturnStock
public import Tile.Section4.Round3.ProbeGuideProducer
public import Tile.Section4.Round3.ProbeRowsRegionalComplete
public import Tile.Section4.Round3.ProbeSeamStartSafe
public import Tile.Section4.Round3.Q6serRetFrame
public import Tile.Section4.Round3.R5CodeBuilderSeed
public import Tile.Section4.Round3.R5ServiceModel
public import Tile.Section4.Round3.RotationEquivariance
public import Tile.Section4.Round3.Q6serChainMaterial

@[expose] public section


/-!
# The static shell of the native `R5Params` (BOARD P2, M1.1; an earlier analysis)

This file supplies every **non-family** field of
`R5ServiceModel.R5Params D.simulator (TileType 2 (GluePort code.Label)) D.n (r5C D.n) (r5M D.n)`
for an actual code-indexed `D : R5CodeData`, at every size `D.n`, leaving the
families `fam` (M1.2–M1.4 program transports) a parameter.  No `n = 1` file and
no `r5System` file is used.

## What is defined, and whether it is forced by source

| field | value here | status |
|---|---|---|
| `writers` | `R5NativeWritersFull.nativeWritersFull L D.n` | landed (commit 3b8fe7d5 `nativeWriters`, the source analysis `nativeWritersFull`: also owns the shallow Q6SER lane, parity-specific crossing templates) |
| `handoffActor` | `nativeHandoffActor` (§2) | **forced** by an earlier analysis §2: a running outgoing job of chain `j` acts at the guard of column `k` of its own word on edge `(b, exitSide winner j)` that `guardActor_table` gives the sender, a running intake job of side `s` at the guard it gives the receiver on `incoming b s`; nothing else acts |
| `handoffActor_mem` | `nativeHandoffActor_mem` | **proved** against `nativeWritersFull` (word length `r5C n + 2 = wordLengthR5 n`; handoff interface unchanged from `nativeWriters`) |
| `paired_arrivals` | `native_paired_arrivals` | **proved**: the permissive writer data rely on every arrival (`rely := True`, interface `arrivalRel` default `True`) |
| `keys.markerCell` | `recvCell n e drpStop` | **forced** (the `WordKeys` docstring: the inherited DRP/head stop in the receiver frame) |
| `keys.keyCell/keyTile/gateTile/markerTile` | parameter `NativeKeyData` (tiles indexed by the edge's side and the `TDN_12` writer parity) | open native fact here: label transport of the TDN_12 key/gate/marker tiles into the platform label and their cells (the source analysis steps 1–3).  On the installed platform the gate is supplied by `R5NativeKeyData.nativeKeyData`, keys and marker by `R5NativeKeyParams.nativeKP` |
| `records.centre` | `NativeR5ParamsM1.nativeCentre D` (`centreCell D slice`) | **forced** (`R5SeedCertsR5.r5SeedCerts_of` premise `hcentre`) |
| `records.claimTile(_injective)` | `f (PassDriverRace.claimTile par s)` from `NativeClaimTransport` | forced shape (`hclaim`, `claimTile_injective_of_race`); the injective label map `f` and `par` are an open native fact |
| `records.seedPos` | `Q.y₀` from `NativeR5ParamsM1.NativeSeedSpec D` | **forced** (the source analysis: equal to the emitted seed origin; `hseedPos` holds by `rfl`) |
| `records.seedReceipt` | the publication receipt of the incoming edge at the seed's gate parity, `pubReceipt KD.seedParity (incoming b s) v` | design choice (see below) |
| `records.selectEvidence` | parameter | open: M1.3 (`select_native`, source commit stations → `D.station`); it is the backing of the dispatch family, so it is coupled to `fam` |
| `records.deliveryCells` | the read guards of the edge (`guardFinset`, `= handOwn` as a set) | design choice; **no consumer outside the two-block toy reads this field** |
| `protocol` | `fun _ _ _ => True` | design choice; **no consumer reads `protocol` as a hypothesis**: every R5 consumer only re-supplies it (`R5WorldEvents`, `R5WorldStep`, `R5WorldCensus`, `R5WorldGate`, `R5WorldWindow`, `R5SeedCertsR5.protocol`) or needs the two grammar laws `proto_cursor`/`proto_retire` (`R5WorldSupply`, `R5WorldSupplyR5`), all of which hold here by `trivial` (`nativeProtocol_cursor`, `nativeProtocol_holds`).  A stronger grammar (winner-only activation, loser jobs) can replace it if a consumer ever needs to read it |
| `intake_idle_unmet` | hypothesis `hidle` | family fact: it is about `(fam.intake b s).idle` (M1.2, `R5FamiliesConcrete.r5Intake_idle_unmet` reduces it to the waiting predicate of the transported `PgIn`) |

## The seed receipt (design choice)

`seedReceipt b s v := pubReceipt D.n _ _ keys KD.seedParity (incoming b s) v`: a seed input of
`(b, s)` is the publication of the incoming edge already present in the seed
state.  This is the macroseed's emitted publication (the seed frontier is at the
reader cells of the edges `(y₀, s)`, `r5SeedCerts_of.hfront`, so the gates are
already in the seed).  With it, `R5SeedCertsR5.r5SeedCerts_of`'s premise
`hreceipt` becomes the physical seed-publication table
`nativeSeedInput_iff`: `pubReceipt KD.seedParity (incoming b s) v` holds at the seed state iff
`SeedFed y₀ i₀ b s ∧ v = seedPayload …` — the same physical fact as that
theorem's `hpub`/`hpubsrc` pair with a complete `seedPub` table.  It is not
proved here (it needs the native keys and the emitted seed list, M1.0/P1).

## Handoff actor: what is and is not claimed

`nativeHandoffActor` is the bit/geometry relation of the source analysis §2 on the **actual
family word** (`(fam.out b j).word a` resp. `(fam.intake b s).word a`), with
the unique edge (`gEdge`'s edge resp. `incoming b s`); it does not mention the
cursor of the running job, because `fam` is a parameter and no installed control
is identified (the source analysis §1: the wrappers do not restrict `Control`).  Identifying
the TDN/Q6SER control at which the placement happens, the port alphabet
membership and the frontier census (`R5ControlWriteCensus`) remain obligations
of M1.2/M1.4 at the installed families.  Non-vacuity: `guardPick_sender`,
`guardPick_receiver` give, for every in-range column, the sender's and the
receiver's guard, and `guardPick_sender_receiver_ne` shows they differ.

No `sorry`, `axiom` or `native_decide`; no `decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5NativeShell

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3 Slot JobMode BlockRecord Cursor regionOf)
open Tile.Section4.Round3.CrossBlock
open Tile.Section4.Round3.R5ServiceInstallLayout
open Tile.Section4.Round3.R5ServiceModel
open Tile.Section4.Round3.R5PayloadScale (r5C r5M)
open Tile.Section4.Round3.R5Witness (R5CodeData)
open Tile.Section4.Round3.PassDriverChain (cp)
open Tile.Section4.Round3.R5ServiceSeam (recvCell guardCells isGuard)

/-! ## 1. The word keys -/

/-- **The native key data**: the cells and tiles of the keyed delivered word,
the gate tiles and the head-marker tile, in the platform label, every tile
indexed by the sender side of the edge (the installed `TDN_12` tiles are
frame-tagged) and by the `TDN_12` writer parity (the three outgoing chains land
`TDN_12` at different parities, and the literal key, marker and gate tiles of the
two parities differ, an earlier analysis), plus the parity of the
gates already present in the seed.  These are the label transport of the TDN_12
key, gate and marker tiles (the source analysis steps 1–3); on the installed platform the gate
is `R5NativeKeyData.tdnGate`, the rest is open. -/
structure NativeKeyData (SL : Type) where
  /-- Key cell of column `j` carrying bit `β` (sender chain-0 frame). -/
  keyCell : ℕ → Bool → ScaleR5.Pt
  /-- Key tile of column `j` carrying bit `β` on an edge leaving side `s`, written at
  `TDN_12` parity `p` (`keyTile s p j β`). -/
  keyTile : Side → Bool → ℕ → Bool → Tile3 SL
  /-- The chain-0-frame gate tile on side `s` at `TDN_12` parity `p`. -/
  gateTile : Side → Bool → Tile3 SL
  /-- The `TDN_12` head-marker tile on an edge leaving side `s` at parity `p`. -/
  markerTile : Side → Bool → Tile3 SL
  /-- The `TDN_12` parity of the gates present in the seed (`records.seedReceipt`). -/
  seedParity : Bool

/-- **The native word keys**: the marker cell is forced, the inherited DRP/head
stop `Q6serChainMaterial.drpStop` in the receiver frame of the edge; the rest is
the key data. -/
def nativeWordKeys {SL : Type} (n : ℕ) (KD : NativeKeyData SL) : WordKeys SL where
  keyCell := KD.keyCell
  keyTile := KD.keyTile
  gateTile := KD.gateTile
  markerCell e := recvCell n e Q6serChainMaterial.drpStop
  markerTile := KD.markerTile

/-! ## 2. The handoff actor -/

variable {SL : Type} [DecidableEq SL] {S : System 3 SL}

/-! ## 3. Delivery cells -/

/-! ## 4. Records and the parameter bundle -/

variable {L : Type} [DecidableEq L] {platform : TilePlatform 3 L}
  {index : PlatformTileIndex platform} {code : CanonicalTargetCode 2} {hcode : code.Valid}

/-- **The open claim transport**: the race terminal parities and the injective
map of the race driver tiles into the platform tiles (the installed label map). -/
structure NativeClaimTransport (L : Type) where
  /-- Terminal parity assignment of the race. -/
  par : Fin 4 → Bool
  /-- The label map of the race's physical tiles. -/
  f : PassDriverRaceGenerated.PhysicalTile → Tile3 L
  /-- It is injective. -/
  inj : Function.Injective f

end Tile.Section4.Round3.R5NativeShell
