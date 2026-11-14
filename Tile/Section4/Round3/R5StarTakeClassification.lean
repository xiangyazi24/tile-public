/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarCbpTakeExclusion
import Tile.Section4.Round3.R5StarDispatchForeign
import Tile.Section4.Round3.R5StarQ6ChainForeign
import Tile.Section4.Round3.R5StarProbeRetForeign
import Tile.Section4.Round3.R5StarLiftTravelForeign
import Tile.Section4.Round3.R5StarDelayTdForeign
import Tile.Section4.Round3.R5StarFirstDecodeChronology
import Tile.Section4.Round3.R5StarRootOwnership
import Tile.Section4.Round3.R5SelectSeedFree

/-!
# TAKE classification, no seed-centre birth, and a TAKE-free native seed

`docs/r5-m1m2-proof.md` §0.1 (TakePrime), §0.2 (C3, C5) and §1 consequence 3 (CP31
no-new-X).  Every nonseed occurrence of an authenticated history carries the tile of its
registered source (`AuthRegistration.node_eq`).  Over all source constructors:

* a receiver role, a FUP/FAN dispatch piece, and every non-CBP outgoing piece have only
  foreign labels (`R5StarLabelHead.FgTile`): neither a store face nor the SEED bond;
* a CBP head extra or keyed return has no store face, a CBP station of an actual ALIGN, PACE
  or OUT column cannot carry a semantic TAKE (C5);
* a SELECT station carrying the prime TAKE face of side `i` is even, on side `i`, at its
  choice slot, with a semantic TAKE row: `SelectStationRole.IsTake`.

Results, with the exact statements pinned by the consumers:

* `takeClassification : R5StarFirstDecodeLocal.TakeClassification code hcode hseed`;
* `noSeedCentreBirth : R5StarFirstDecodeLocal.NoSeedCentreBirth code hcode hseed`;
* `seedNoTakePrime : R5StarFirstDecodeChronology.SeedNoTakePrime code hcode hseed`
  (every native seed tile is a SEED or F tile, whose faces are outside the BF namespace);
* `noFreshSeedCentre_of : BirthAuthentication → R5StarRootOwnership.NoFreshSeedCentre`
  (the installed layout's `seedOf` is the prime decoder's, `R5StarConstruction.layout_eq_positional`).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarTakeClassification

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Section4.U4
open R5StarHistory R5StarSource R5StarOutgoingSource
open R5StarStaticContracts
open R5StarLabelHead R5StarCbpTakeExclusion

/-- A tile that is neither the SEED centre nor a prime TAKE tile. -/
def Excl (t : TileType 3 (GluePort String)) : Prop :=
  NSTile t ∧ ∀ (i : Fin 4) (k : Nat), ¬ R5TakePrime.TakePrime i k t

theorem excl_of_fg {t : TileType 3 (GluePort String)} (h : FgTile t) : Excl t :=
  ⟨R5StarCbpTakeExclusion.FgTile.nsTile h, R5StarLabelHead.FgTile.not_takePrime h⟩

theorem fgMoves_excl {xs : List StringMove} (h : FgMoves xs) {m : StringMove} (hm : m ∈ xs) :
    Excl m.2 := excl_of_fg (h m hm)

/-! ## Receiver roles -/

theorem receiver_excl {code : CanonicalTargetCode 2} (hcode : code.Valid)
    (hseed : code.seed.length = 1) (context : ReceiverContext code)
    (role : ReceiverRole hcode hseed context) : Excl role.move.2 := by
  cases role with
  | q6 column index =>
      exact fgMoves_excl (R5StarQ6ChainForeign.q6Moves_fg (context := context) column)
        (List.get_mem _ _)
  | chain index =>
      exact fgMoves_excl (R5StarQ6ChainForeign.chainMoves_fg (context := context))
        (List.get_mem _ _)
  | probe row index =>
      exact fgMoves_excl (R5StarProbeRetForeign.probeMoves_fg hcode hseed context row)
        (List.get_mem _ _)
  | reset row index =>
      exact fgMoves_excl (R5StarProbeRetForeign.resetMoves_fg hcode hseed context row)
        (List.get_mem _ _)
  | apex index => exact excl_of_fg (R5StarQ6ChainForeign.apexMove_fg hcode hseed context index)
  | claim => exact excl_of_fg (R5StarQ6ChainForeign.claimTile_fg (context := context))
  | ret index =>
      exact fgMoves_excl (R5StarProbeRetForeign.retMoves_fg hcode hseed context)
        (List.get_mem _ _)
  | cd index =>
      exact fgMoves_excl (R5StarProbeRetForeign.cdMoves_fg hcode hseed context)
        (List.get_mem _ _)

/-! ## CBP exits and columns -/

theorem exit_extra_excl {word : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}
    (exit : Dispatch.CbpExit word side odd start) {m : StringMove} (hm : m ∈ exit.extraMoves) :
    Excl m.2 := by
  simp only [Dispatch.CbpExit.extraMoves, List.mem_singleton] at hm
  subst hm
  exact ⟨nsTile_cbp _ _ _, fun i k => head_not_takePrime _ _ _ i k⟩

theorem exit_return_excl {word : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}
    (exit : Dispatch.CbpExit word side odd start) {m : StringMove} (hm : m ∈ exit.returnMoves) :
    Excl m.2 := by
  simp only [Dispatch.CbpExit.returnMoves, List.mem_map] at hm
  obtain ⟨x, -, rfl⟩ := hm
  exact ⟨nsTile_keyed _ _ _ _, fun i k => keyed_not_takePrime _ _ _ _ i k⟩

/-- A station tile of an actual CBP column from a non-SELECT header. -/
theorem column_excl (side : Fin 4) (odd : Bool) (start : Nat) (header : InstalledCbp.Header)
    (hne : header ≠ .select) (heq : start = header.index) (word : List Bool)
    (column : Fin word.length) (trace : CbpColumn side odd start word column)
    (offset : Position 3) (m : StringMove)
    (hm : m ∈ ((cbpData side odd).slots trace.row.b trace.row.bp).map fun slot =>
      (Position.translate offset slot.1,
        FrozenFrames.tile (CBPElbow.cbpFrameIndex side)
          (GlueLift.liftTile (fun l => FamilySelectSpelling.spell side (odd, l))
            ((cbpData side odd).tile slot.2.1 trace.row)))) :
    Excl m.2 := by
  refine ⟨station_moves_nsTile side odd trace.row offset m hm, fun i k h => ?_⟩
  obtain ⟨role, hs, ho, hr, hp⟩ :=
    station_moves_takePrime side odd trace.row trace.row_mem offset m hm i k h
  have hpath := R5StarCbpTakePrime.path_of_outputPath trace.path
  have hrs : trace.state = role.row.s := by rw [hr, trace.source_eq]
  rw [hrs] at hpath
  generalize trace.writtenPrefix = out at hpath
  generalize word.take column.val = inp at hpath
  rw [← hs, ← ho, heq] at hpath
  exact hne (R5StarCbpTakePrime.cbp_takePrime_header role i k hp header inp out hpath)

/-! ## Dispatch and outgoing pieces -/

theorem dispatch_excl (piece : Dispatch.SourcePiece) (m : StringMove) (hm : m ∈ piece.moves) :
    Excl m.2 := by
  cases piece with
  | cbpStation root phase c trace =>
      obtain ⟨header, hne, heq⟩ := phaseStart_header root phase.val
      dsimp only [Dispatch.SourcePiece.moves] at hm
      exact column_excl _ _ _ header hne heq _ c trace _ m hm
  | cbpExtra root phase exit key => exact exit_extra_excl exit hm
  | cbpReturn root phase exit key => exact exit_return_excl exit hm
  | fupStation root pass c =>
      exact fgMoves_excl (R5StarDispatchForeign.dispatch_fg _ (by intro _ _ _ _ h; cases h)
        (by intro _ _ _ _ h; cases h) (by intro _ _ _ _ h; cases h)) hm
  | fupPrefix root pass =>
      exact fgMoves_excl (R5StarDispatchForeign.dispatch_fg _ (by intro _ _ _ _ h; cases h)
        (by intro _ _ _ _ h; cases h) (by intro _ _ _ _ h; cases h)) hm
  | fupSegment root pass segment =>
      exact fgMoves_excl (R5StarDispatchForeign.dispatch_fg _ (by intro _ _ _ _ h; cases h)
        (by intro _ _ _ _ h; cases h) (by intro _ _ _ _ h; cases h)) hm
  | fupHead root pass =>
      exact fgMoves_excl (R5StarDispatchForeign.dispatch_fg _ (by intro _ _ _ _ h; cases h)
        (by intro _ _ _ _ h; cases h) (by intro _ _ _ _ h; cases h)) hm
  | fanStation root c =>
      exact fgMoves_excl (R5StarDispatchForeign.dispatch_fg _ (by intro _ _ _ _ h; cases h)
        (by intro _ _ _ _ h; cases h) (by intro _ _ _ _ h; cases h)) hm
  | fanReset root live =>
      exact fgMoves_excl (R5StarDispatchForeign.dispatch_fg _ (by intro _ _ _ _ h; cases h)
        (by intro _ _ _ _ h; cases h) (by intro _ _ _ _ h; cases h)) hm
  | fanHead root live =>
      exact fgMoves_excl (R5StarDispatchForeign.dispatch_fg _ (by intro _ _ _ _ h; cases h)
        (by intro _ _ _ _ h; cases h) (by intro _ _ _ _ h; cases h)) hm
  | fanGate root live bay =>
      exact fgMoves_excl (R5StarDispatchForeign.dispatch_fg _ (by intro _ _ _ _ h; cases h)
        (by intro _ _ _ _ h; cases h) (by intro _ _ _ _ h; cases h)) hm

theorem outgoing_excl (j : Fin 4) (piece : SourcePiece) (m : StringMove)
    (hm : m ∈ piece.moves j) : Excl m.2 := by
  cases piece with
  | outStation word side odd c trace =>
      dsimp only [SourcePiece.moves] at hm
      exact column_excl side odd 1 .out (fun h => nomatch h) rfl _ c trace _ m hm
  | outExtra word side odd exit =>
      simp only [SourcePiece.moves, List.mem_singleton] at hm
      subst hm
      exact ⟨nsTile_cbp _ _ _, fun i k => head_not_takePrime _ _ _ i k⟩
  | bterm word side odd exit =>
      simp only [SourcePiece.moves, List.mem_map] at hm
      obtain ⟨x, -, rfl⟩ := hm
      exact ⟨nsTile_keyed _ _ _ _, fun i k => keyed_not_takePrime _ _ _ _ i k⟩
  | lift1 word p key live => exact fgMoves_excl (R5StarLiftTravelForeign.lift1_fg j _ _ _ _) hm
  | copy word p pass mode => exact fgMoves_excl (R5StarLiftTravelForeign.copy_fg j _ _ _ _) hm
  | travelStation word p mode c =>
      exact fgMoves_excl (R5StarLiftTravelForeign.travelStation_fg j _ _ _ _) hm
  | travelRoute word p mode key live =>
      exact fgMoves_excl (R5StarLiftTravelForeign.travelRoute_fg j _ _ _ _ _) hm
  | delayStation run c => exact fgMoves_excl (R5StarDelayTdForeign.delayStation_fg j _ _) hm
  | delayIdle run phase key =>
      exact fgMoves_excl (R5StarDelayTdForeign.delayIdle_fg j _ _ _) hm
  | delayNew run deposit => exact fgMoves_excl (R5StarDelayTdForeign.delayNew_fg j _ _) hm
  | delayTail run deposit continuing =>
      exact fgMoves_excl (R5StarDelayTdForeign.delayTail_fg j _ _ _) hm
  | tdmStation word pass mode p c =>
      exact fgMoves_excl (R5StarDelayTdForeign.tdmStation_fg j _ _ _ _ _) hm
  | tdmRoute word pass mode p =>
      exact fgMoves_excl (R5StarDelayTdForeign.tdmRoute_fg j _ _ _ _) hm
  | tdnStation word pass p c =>
      exact fgMoves_excl (R5StarDelayTdForeign.tdnStation_fg j _ _ _ _) hm
  | tdnRoute word pass p =>
      exact fgMoves_excl (R5StarDelayTdForeign.tdnRoute_fg j _ _ _) hm

theorem selectReturn_excl (role : SelectReturnRole) : Excl role.tile := by
  have hm : role.localMove ∈ role.moves := List.get_mem _ _
  unfold SelectReturnRole.tile
  unfold SelectReturnRole.moves at hm
  split at hm
  · exact exit_extra_excl role.exit hm
  · exact exit_return_excl role.exit hm

/-! ## Every registered source -/

/-- **The source classification of a prime TAKE tile.** -/
theorem source_takePrime {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} (src : AuthSource code hcode hseed) (i : Fin 4) (k : Nat)
    (h : R5TakePrime.TakePrime i k src.move.2) :
    ∃ (role : SelectStationRole) (choice : Option EntryRef),
      src = .selectStation role choice ∧ role.IsTake ∧ role.odd = false ∧ role.side = i := by
  cases src with
  | receiver context role => exact absurd h ((receiver_excl hcode hseed context role).2 i k)
  | selectStation role choice =>
      obtain ⟨hs, ho, hm, -, hn⟩ := R5StarCbpTakePrime.cbp_takePrime role.station i k h
      exact ⟨role, choice, rfl, ⟨hm, hn⟩, ho, hs⟩
  | selectReturn role choice => exact absurd h ((selectReturn_excl role).2 i k)
  | dispatch role =>
      exact absurd h ((dispatch_excl role.source role.localMove (List.getElem_mem _)).2 i k)
  | outgoing role =>
      exact absurd h
        ((outgoing_excl role.frame.turn role.source role.localMove (List.getElem_mem _)).2 i k)

/-- **No registered source tile is the SEED centre.** -/
theorem source_nsTile {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} (src : AuthSource code hcode hseed) : NSTile src.move.2 := by
  cases src with
  | receiver context role => exact (receiver_excl hcode hseed context role).1
  | selectStation role choice => exact nsTile_cbp _ _ _
  | selectReturn role choice => exact (selectReturn_excl role).1
  | dispatch role => exact (dispatch_excl role.source role.localMove (List.getElem_mem _)).1
  | outgoing role =>
      exact (outgoing_excl role.frame.turn role.source role.localMove (List.getElem_mem _)).1

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)

/-- **(C) TAKE classification**, the exact statement consumed by first-decode legality. -/
theorem takeClassification : R5StarFirstDecodeLocal.TakeClassification code hcode hseed := by
  intro finish history raw ancestry child d k h
  have htile : (ancestry.registration child).source.move.2 = (history.placement child).tile :=
    congrArg Prod.snd (ancestry.registration child).node_eq
  rw [← htile] at h
  exact source_takePrime _ _ k h

/-- The tile of every nonseed occurrence of an authenticated history is not the SEED centre. -/
theorem occurrence_ne_sourceCentre {finish : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw) (child : history.NonseedOccurrence) :
    (history.placement child).tile ≠ R5CommonSeedSourceDecoder.sourceCentre := by
  have htile : (ancestry.registration child).source.move.2 = (history.placement child).tile :=
    congrArg Prod.snd (ancestry.registration child).node_eq
  rw [← htile]
  exact (source_nsTile _).ne_sourceCentre

/-- **(C) No seed-centre birth**, the exact statement consumed by first-decode legality. -/
theorem noSeedCentreBirth : R5StarFirstDecodeLocal.NoSeedCentreBirth code hcode hseed := by
  intro finish history raw ancestry child
  change R5CommonSeedSourceDecoder.sourceSeedOf code hseed (history.placement child).tile = none
  unfold R5CommonSeedSourceDecoder.sourceSeedOf
  rw [if_neg (occurrence_ne_sourceCentre code hcode hseed ancestry child)]

/-- **(C) The native seed has no prime TAKE tile.** -/
theorem seedNoTakePrime : R5StarFirstDecodeChronology.SeedNoTakePrime code hcode hseed := by
  intro p τ d k hτ hprime
  obtain ⟨s, u, -, hz⟩ := hprime
  rw [R5StarConstruction.simulator_seed_eq_native code hcode hseed 0 []] at hτ
  have hmem := R5SelectSeedFree.seed_tile_family code hcode hseed 0 [] hτ
  exact R5SelectSeedFree.seedF_no_bf hmem _ _ hz
    (storeLabel_BFNs (MacroSeedR5Lane.sideIdx d) .e true s u _)

/-- **No fresh seed centre** (an earlier draft B's residual) from birth authentication: the installed
layout's `seedOf` is the prime decoder's seed table (definitionally,
`R5StarConstruction.layout_eq_positional`), and no nonseed occurrence carries the SEED centre. -/
theorem noFreshSeedCentre_of (auth : R5StarAdm0.BirthAuthentication code hcode hseed) :
    R5StarRootOwnership.NoFreshSeedCentre code hcode hseed := by
  intro source history o block _
  obtain ⟨raw, ancestry, -⟩ := auth source history
  rw [R5StarConstruction.layout_eq_positional]
  exact noSeedCentreBirth code hcode hseed ancestry o

#print axioms receiver_excl
#print axioms column_excl
#print axioms dispatch_excl
#print axioms outgoing_excl
#print axioms selectReturn_excl
#print axioms source_takePrime
#print axioms source_nsTile
#print axioms takeClassification
#print axioms occurrence_ne_sourceCentre
#print axioms noSeedCentreBirth
#print axioms seedNoTakePrime
#print axioms noFreshSeedCentre_of

end Tile.Section4.Round3.R5StarTakeClassification
