/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Invariant.ReceiverInput
import Tile.Construction.Prefix.Encoding

/-!
# The word read by an authenticated SELECT occurrence

`docs/r5-m1m2-proof.md` §3.2 (O3 on the same raw receipt and normalized word): the SELECT
of a receiver reads the Q6-normalized word `N(v)` of that receiver's own actual input
`v`.  On the exact authenticated source graph of one history this file proves:

* `select_station_input`, `select_return_input`: every registered SELECT station or
  return occurrence has the word, side, parity and frame of `context.selectWord`,
  `context.selectSide`, even parity and `context.selectFrame` of an actual strictly
  earlier registered receiver CD occurrence (the `receiverSelect` entry);
* `select_station_word`: its word bits are `(q6Run .head context.original.bits).1`, and
  that receiver's original word is a seed-anchor word or the output of an actual
  strictly earlier registered TRAVEL route handing off to TDN (`receiver_input`);
* `select_station_encodes`: if that original word encodes the SELECT row with LIVE mark
  `(p, s)`, so does the word read by the SELECT occurrence (`q6Run_head_encodes`).

The proofs invert the closed `AuthSourceEdge`, `SelectStationEdge`,
`SelectStationToReturn` and `SelectReturnEdge` constructors, by strong induction on the
birth rank of the authenticated parent.  No encoding of the original word is assumed by
the first three theorems; the last one transfers a given encoding.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.Input

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Invariant.ReceiverInput

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- The SELECT stage data `(word, side, odd, frame)` were entered from an actual strictly
earlier registered receiver CD occurrence, through its `receiverSelect` edge. -/
def FromReceiver (ancestry : AuthenticatedAncestry raw) (child : history.NonseedOccurrence)
    (word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion) (side : Fin 4) (odd : Bool)
    (frame : Tile.Construction.Passes.Out.OutgoingSource.NativeFrame) : Prop :=
  ∃ (src : history.NonseedOccurrence) (context : ReceiverContext code)
    (index : Fin (context.cdMoves hcode hseed).length),
    history.rank src < history.rank child ∧
    (ancestry.registration src).source = .receiver context (.cd index) ∧
    word = context.selectWord ∧ side = context.selectSide ∧ odd = false ∧
    frame = context.selectFrame hcode hseed

private theorem parent_rank_lt (child parent : history.NonseedOccurrence)
    (href : (raw.parent child).atom.ref = .birth (history.rank parent)) :
    history.rank parent < history.rank child := by
  have h := (raw.parent child).atom.earlier
  rw [href] at h
  exact h

private theorem fromReceiver_transfer (ancestry : AuthenticatedAncestry raw)
    {parent child : history.NonseedOccurrence}
    {word word' : Tile.Construction.Passes.Out.OutgoingSource.WordVersion} {side side' : Fin 4}
        {odd odd' : Bool}
    {frame frame' : Tile.Construction.Passes.Out.OutgoingSource.NativeFrame}
    (hlt : history.rank parent < history.rank child)
    (h : FromReceiver (hcode := hcode) (hseed := hseed) ancestry parent word side odd frame)
    (hw : word = word') (hs : side = side') (ho : odd = odd') (hf : frame = frame') :
    FromReceiver (hcode := hcode) (hseed := hseed) ancestry child word' side' odd' frame' := by
  subst hw hs ho hf
  obtain ⟨src, context, index, hr, rest⟩ := h
  exact ⟨src, context, index, lt_trans hr hlt, rest⟩

/-- Every local SELECT station edge keeps the input word, side, parity and frame. -/
private theorem stationEdge_keeps {before after : SelectStationRole}
    (edge : SelectStationEdge before after) :
    before.word = after.word ∧ before.side = after.side ∧ before.odd = after.odd ∧
      before.frame = after.frame := by
  cases edge with
  | serial word side odd frame => exact ⟨word, side, odd, frame⟩
  | pending refinement => exact ⟨refinement.1, refinement.2.1, refinement.2.2.1,
      refinement.2.2.2.1⟩
  | nextColumn word side odd frame => exact ⟨word, side, odd, frame⟩

/-- **Every registered SELECT station reads its receiver's normalized word.** -/
theorem select_station_input (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectStationRole)
      (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectStation role choice →
      FromReceiver (hcode := hcode) (hseed := hseed) ancestry child
        role.word role.side role.odd role.frame := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc
  rcases ancestry.source_edge child with hinit | ⟨parent, href, hedge⟩
  · rw [hsrc] at hinit
    simp only [AuthSource.Initial] at hinit
  · have hlt := parent_rank_lt child parent href
    rw [hsrc] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | receiverSelect context index _ _ word side parity frame =>
        exact ⟨parent, context, index, hlt, hps, word, side, parity, frame⟩
    | selectStation before _ oldChoice _ edge =>
        rw [← hn] at ih
        obtain ⟨hw, hs, ho, hf⟩ := stationEdge_keeps edge
        exact fromReceiver_transfer ancestry hlt (ih _ hlt parent rfl before oldChoice hps)
          hw hs ho hf

/-- **Every registered SELECT return reads its receiver's normalized word.** -/
theorem select_return_input (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectReturnRole)
      (choice : Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectReturn role choice →
      FromReceiver (hcode := hcode) (hseed := hseed) ancestry child
        role.word role.side role.odd role.frame := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc
  rcases ancestry.source_edge child with hinit | ⟨parent, href, hedge⟩
  · rw [hsrc] at hinit
    simp only [AuthSource.Initial] at hinit
  · have hlt := parent_rank_lt child parent href
    rw [hsrc] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | selectReset before _ _ edge =>
        obtain ⟨hw, hs, ho, hf, -⟩ := edge
        exact fromReceiver_transfer ancestry hlt
          (select_station_input ancestry parent before (some choice) hps) hw hs ho hf
    | selectReturn before _ _ edge =>
        rw [← hn] at ih
        obtain ⟨hw, hs, ho, hf, -⟩ := edge
        exact fromReceiver_transfer ancestry hlt (ih _ hlt parent rfl before choice hps)
          hw hs ho hf

/-- **The bits read by a registered SELECT station** are the Q6 output of the actual
input of an actual strictly earlier registered receiver, and that input is a seed-anchor
word or the output of an actual still earlier registered TRAVEL route handing off to TDN. -/
theorem select_station_word (ancestry : AuthenticatedAncestry raw)
    {child : history.NonseedOccurrence} {role : SelectStationRole}
    {choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
    (hsrc : (ancestry.registration child).source = .selectStation role choice) :
    ∃ (src : history.NonseedOccurrence) (context : ReceiverContext code)
      (index : Fin (context.cdMoves hcode hseed).length),
      history.rank src < history.rank child ∧
      (ancestry.registration src).source = .receiver context (.cd index) ∧
      role.word.bits = (q6Run .head context.original.bits).1 ∧
      role.side = context.selectSide ∧ role.odd = false ∧
      role.frame = context.selectFrame hcode hseed ∧
      (SeedAnchored (hcode := hcode) (hseed := hseed) context ∨
        TravelOrigin ancestry src context.original.bits) := by
  obtain ⟨src, context, index, hr, hs, hw, hside, hodd, hframe⟩ :=
    select_station_input ancestry child role choice hsrc
  refine ⟨src, context, index, hr, hs, ?_, hside, hodd, hframe,
    receiver_input ancestry src context (.cd index) hs⟩
  rw [hw]
  rfl

/-- **Q6 normalization transfers an encoding of the receiver's input to the word read by
every registered SELECT station of that receiver** (same LIVE mark and counter width). -/
theorem select_station_encodes (ancestry : AuthenticatedAncestry raw)
    {child : history.NonseedOccurrence} {role : SelectStationRole}
    {choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
    (hsrc : (ancestry.registration child).source = .selectStation role choice) :
    ∃ (src : history.NonseedOccurrence) (context : ReceiverContext code)
      (index : Fin (context.cdMoves hcode hseed).length),
      history.rank src < history.rank child ∧
      (ancestry.registration src).source = .receiver context (.cd index) ∧
      ∀ (W : Nat) (p : Nat) (s : Fin 4),
        Tile.Construction.Select.Payload.Encodes code hcode W context.original.bits p s →
        Tile.Construction.Select.Payload.Encodes code hcode W role.word.bits p s := by
  obtain ⟨src, context, index, hr, hs, hbits, -⟩ := select_station_word ancestry hsrc
  refine ⟨src, context, index, hr, hs, fun W p s h => ?_⟩
  rw [hbits]
  exact Tile.Construction.Prefix.q6Run_head_encodes code hcode W context.original.bits p s h

end

#print axioms select_station_input
#print axioms select_return_input
#print axioms select_station_word
#print axioms select_station_encodes

end Tile.Construction.Select.Input
