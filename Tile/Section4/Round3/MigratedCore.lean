/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5DispEnvTail
import Tile.Section4.U4.StringReplaceCertificate
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Tile.Section4.Round3.R5NativeDispDataPB
import Tile.Section4.Round3.R5SelectTraceProved

set_option autoImplicit false

namespace Tile.Section4.Round3.MigratedCore

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.FiniteSingletonTrace
open Tile.ATAM.R5Service (Macro Family)
open Tile.Section4.U4
open R5NativeDispDataPB (CbpSourceTileS)
open R5DispatchPresenterChainA
  (fupRender fupRender_mem fanRenderS_mem DispatchStock ScheduleIn scheduleIn_append cbpSourceTile_mem dispatchStock_not_presenter)
open R5FanStructuralJ (fanRenderS placeAt)
open R5FupFanJForm (refFup)
open R5SeedRootedNative (CBPCodebookNamespaced presenter seedClosure)

noncomputable section

namespace FanHeaderSideZero

open FanStructuralCore FanStructuralSpelling
open StringReplaceCertificate
open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

/-- The two source header ports, still in the structural alphabet. -/
private def headerLabel (p lo : Bool) : Label :=
  if lo then .north (.lo p .header 3) else .north (.ln p .header 0)

/-- Four 51-byte literals, not an enumeration of a tile stock. -/
private def headerText (p lo : Bool) : String :=
  if lo then
    if p then
      "c43-r1-FAN0:north[north17[base,lo[o,o:kFAN0.14,3]]]"
    else
      "c43-r1-FAN0:north[north17[base,lo[e,e:kFAN0.14,3]]]"
  else if p then
    "c43-r1-FAN0:north[north17[base,ln[o,o:kFAN0.14,0]]]"
  else
    "c43-r1-FAN0:north[north17[base,ln[e,e:kFAN0.14,0]]]"

private theorem spell_header (p lo : Bool) :
    spell (headerLabel p lo) = headerText p lo := by
  cases p <;> cases lo <;> decide +kernel

/-- FAN0 occurs TWICE: once at the outer namespace, once in kFAN0.14.
The certificate records both occurrences and the three rejected intervals;
no reduction of String.replace, KMP, or the search iterator is needed. -/
private theorem fan0_replaces_itself (p lo : Bool) :
    (headerText p lo).replace "FAN0" "FAN0" = headerText p lo := by
  let s := headerText p lo
  let a : s.toSlice.Pos :=
    s.toSlice.pos ⟨7⟩ (by cases p <;> cases lo <;> decide)
  let b : s.toSlice.Pos :=
    s.toSlice.pos ⟨11⟩ (by cases p <;> cases lo <;> decide)
  let c : s.toSlice.Pos :=
    s.toSlice.pos ⟨39⟩ (by cases p <;> cases lo <;> decide)
  let d : s.toSlice.Pos :=
    s.toSlice.pos ⟨43⟩ (by cases p <;> cases lo <;> decide)

  have hpre : NoMatchRange s "FAN0" 0 a.offset.byteIdx := by
    cases p <;> cases lo <;> decide +kernel
  have hmid : NoMatchRange s "FAN0" b.offset.byteIdx c.offset.byteIdx := by
    cases p <;> cases lo <;> decide +kernel
  have hsuf : NoMatchRange s "FAN0" d.offset.byteIdx s.utf8ByteSize := by
    cases p <;> cases lo <;> decide +kernel
  have hm1 :
      s.toByteArray.extract a.offset.byteIdx b.offset.byteIdx =
        "FAN0".toByteArray := by
    cases p <;> cases lo <;> decide +kernel
  have hm2 :
      s.toByteArray.extract c.offset.byteIdx d.offset.byteIdx =
        "FAN0".toByteArray := by
    cases p <;> cases lo <;> decide +kernel

  have valid : IsValidSearchFrom "FAN0" s.toSlice.startPos
      [.rejected s.toSlice.startPos a, .matched a b,
       .rejected b c, .matched c d,
       .rejected d s.toSlice.endPos] := by
    apply IsValidSearchFrom.mismatched
      (by cases p <;> cases lo <;> decide)
    · intro x _ hx
      exact noMatchRange_sound s "FAN0" (by decide)
        0 a.offset.byteIdx hpre x (Nat.zero_le _)
        (by simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hx)
    · apply IsValidSearchFrom.matched
      · exact (ForwardStringSearcher.isLongestMatchAt_iff_extract
          (by decide)).mpr (by simpa using hm1)
      · apply IsValidSearchFrom.mismatched
          (by cases p <;> cases lo <;> decide)
        · intro x hx hy
          exact noMatchRange_sound s "FAN0" (by decide)
            b.offset.byteIdx c.offset.byteIdx hmid x
            (by simpa [Slice.Pos.le_iff, Pos.Raw.le_iff] using hx)
            (by simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hy)
        · apply IsValidSearchFrom.matched
          · exact (ForwardStringSearcher.isLongestMatchAt_iff_extract
              (by decide)).mpr (by simpa using hm2)
          · apply IsValidSearchFrom.mismatched
              (by cases p <;> cases lo <;> decide)
            · intro x hx hy
              exact noMatchRange_sound s "FAN0" (by decide)
                d.offset.byteIdx s.utf8ByteSize hsuf x
                (by simpa [Slice.Pos.le_iff, Pos.Raw.le_iff] using hx)
                (by simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hy)
            · exact .endPos

  change s.replace "FAN0" "FAN0" = s
  rw [replace_of_certificate s "FAN0" "FAN0" (by decide) _ valid]
  -- Only the five certified chunks are evaluated, never the KMP iterator.
  cases p <;> cases lo <;> decide +kernel

private theorem no_bf0 (p lo : Bool) :
    (headerText p lo).replace "BF0" "BF0" = headerText p lo := by
  apply replace_of_noMatch _ _ _ (by decide)
  · cases p <;> cases lo <;> decide
  · cases p <;> cases lo <;> decide +kernel

/-- The single side-zero semantic normalization used by both header ports. -/
theorem labelName_header (p lo : Bool) :
    FanString.labelName (0 : Fin 4) (headerLabel p lo) =
      spell (headerLabel p lo) := by
  have hF : "FAN" ++ toString (0 : Fin 4).val = "FAN0" := by decide
  have hB : "BF" ++ toString (0 : Fin 4).val = "BF0" := by decide
  simp only [FanString.labelName, FanString.sideSpell, hF, hB,
    spell_header, fan0_replaces_itself, no_bf0]

/-- All p: the true and false source LO header glue. -/
theorem labelName_lo_header (p : Bool) :
    FanString.labelName (0 : Fin 4) (.north (.lo p .header 3)) =
      spell (.north (.lo p .header 3)) :=
  labelName_header p true

/-- All p: the true and false source LN header glue. -/
theorem labelName_ln_header (p : Bool) :
    FanString.labelName (0 : Fin 4) (.north (.ln p .header 0)) =
      spell (.north (.ln p .header 0)) :=
  labelName_header p false

end FanHeaderSideZero


attribute [local irreducible] Inventory.stock
  R5Platform.platform R5FupFanJForm.refFup PassDriverFUPPieceGenerated.tileSet

/-- The bonus receiver row used only at the FUP-to-FAN boundary. The
argument is the outgoing FUP parity; FAN starts at its negation. -/
def fupLaunchTile (p : Bool) :=
  (PassDriverFUPPieceGenerated.decodeEntry (PassDriverFupFanTables.fanLU p)).2

private theorem inventoryTileAt_of_lookup (i : Nat)
    (r : PassDriverFUPPieceGenerated.TileRow)
    (h : PassDriverFUPPieceGenerated.tileRows[i]? = some r) :
    PassDriverFUPPieceGenerated.inventoryTileAt i = r.toPhysical := by
  unfold PassDriverFUPPieceGenerated.inventoryTileAt PassDriverFUPPieceGenerated.tileRowArray
  rw [List.getElem?_toArray, h]
  rfl

/-- Only the two boundary rows are evaluated; the array representation is
eliminated through the list lookup identity before taking physical faces. -/
theorem fupLaunchTile_row (p : Bool) :
    fupLaunchTile p =
      (if p then (⟨0, 4537, 0, 0, 4575, 0⟩ : PassDriverFUPPieceGenerated.TileRow)
        else ⟨0, 4556, 0, 0, 4612, 0⟩).toPhysical := by
  cases p
  · change PassDriverFUPPieceGenerated.inventoryTileAt 7885 = _
    apply inventoryTileAt_of_lookup
    decide +kernel
  · change PassDriverFUPPieceGenerated.inventoryTileAt 7884 = _
    apply inventoryTileAt_of_lookup
    decide +kernel

private theorem fupHeadTile_row (p : Bool) :
    (PassDriverFUPPieceGenerated.decodeEntry
      (PassDriverFupRouteTables.headLast 8 p)).2 =
      (if p then (⟨0, 0, 0, 0, 1944, 4575⟩ : PassDriverFUPPieceGenerated.TileRow)
        else ⟨0, 0, 0, 0, 1503, 4612⟩).toPhysical := by
  cases p
  · change PassDriverFUPPieceGenerated.inventoryTileAt 7440 = _
    apply inventoryTileAt_of_lookup
    decide +kernel
  · change PassDriverFUPPieceGenerated.inventoryTileAt 7883 = _
    apply inventoryTileAt_of_lookup
    decide +kernel

/-- Map the two reference-only receivers to the installed FAN reader. The
actual FUP schedule must separately be proved to avoid these two rows. -/
def handoffRender (side : Fin 4)
    (t : PassDriverFUPPieceGenerated.PhysicalTile) : PhysicalTile 3 String :=
  if t = fupLaunchTile false then
    fanRenderS side ((FanStructuralDriver.fanDriver true).first .header true).2
  else if t = fupLaunchTile true then
    fanRenderS side ((FanStructuralDriver.fanDriver false).first .header true).2
  else fupRender side t

/-- This adapter leaves every other physical FUP tile unchanged. -/
theorem handoffRender_unchanged (side : Fin 4)
    (t : PassDriverFUPPieceGenerated.PhysicalTile)
    (he : t ≠ fupLaunchTile false) (ho : t ≠ fupLaunchTile true) :
    handoffRender side t = fupRender side t := by
  simp only [handoffRender, if_neg he, if_neg ho]

/-- Both boundary placeholders are exactly the removed reference rows. -/
theorem fupLaunchTile_excluded (p : Bool) :
    fupLaunchTile p ∈ FupRestrict.excludedTiles := by
  cases p <;> decide +kernel

/-- Owned FUP tiles retain their installed rendering. This also rules out
masking a tile that the source-stock certificate actually schedules. -/
theorem handoffRender_owned (side : Fin 4)
    (t : PassDriverFUPPieceGenerated.PhysicalTile)
    (ht : t ∈ FupRestrict.fupFamily.stock) :
    handoffRender side t = fupRender side t := by
  rw [FupRestrict.fupFamily_eq, Family.stock_ofFinset] at ht
  have hn := (Finset.mem_sdiff.mp ht).2
  apply handoffRender_unchanged
  · intro he
    apply hn
    simpa only [he] using fupLaunchTile_excluded false
  · intro ho
    apply hn
    simpa only [ho] using fupLaunchTile_excluded true

/-- The adapter presents the installed FAN reader for either parity. -/
theorem handoffRender_launch (side : Fin 4) (p : Bool) :
    handoffRender side (fupLaunchTile p) =
      fanRenderS side ((FanStructuralDriver.fanDriver (!p)).first .header true).2 := by
  have hne : fupLaunchTile true ≠ fupLaunchTile false := by
    intro h
    have hx := congrFun h Tile.Checker.TreeStock.xp
    revert hx
    decide +kernel
  cases p <;> simp [handoffRender, hne] <;> rfl

/-- The first structural FAN reader is an owned station tile. -/
theorem fanFirst_owned (p : Bool) :
    ((FanStructuralDriver.fanDriver p).first .header true).2 ∈
      FanString.ownFamily.stock := by
  have hfirst := PassDriver.Driver.first_mem
    (D := FanStructuralDriver.fanDriver p) .header true
    (FanStructuralDriver.template_head p .header true)
  have hs : ((FanStructuralDriver.fanDriver p).first .header true).2 ∈
      FanStructuralStation.stationFamily.stock := by
    apply (FanStructuralStation.mem_stationFamily_stock_iff _).mpr
    exact ⟨p, .header, true, _, hfirst⟩
  change _ ∈ (FanStructuralStation.stationFamily.union
    FanStructuralRouteRoles.routeRoleFamily).stock
  rw [Family.stock_union]
  exact Finset.mem_union_left _ hs

private theorem fupLaunchTile_ne : fupLaunchTile false ≠ fupLaunchTile true := by
  rw [fupLaunchTile_row, fupLaunchTile_row]
  intro h
  have hx := congrFun h Tile.Checker.TreeStock.xp
  revert hx
  decide +kernel

/-- The existing cardinality theorem and the two literal memberships identify
all excluded receivers without scanning the inventory. -/
theorem excludedTiles_eq_launch : FupRestrict.excludedTiles =
    {fupLaunchTile false, fupLaunchTile true} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact fupLaunchTile_excluded false
    · have he := Finset.mem_singleton.mp ht
      subst t
      exact fupLaunchTile_excluded true
  · rw [FupRestrict.excludedTiles_card, Finset.card_pair fupLaunchTile_ne]

private theorem take_not_mem_drop {α : Type} {x : α}
    (xs : List α) (k : Nat) (hn : xs.Nodup) (hx : x ∈ xs.take k) :
    x ∉ xs.drop k := by
  induction k generalizing xs with
  | zero => simp at hx
  | succ k ih =>
      cases xs with
      | nil => simp at hx
      | cons y ys =>
          have hnd := List.nodup_cons.mp hn
          simp only [List.take_succ_cons, List.mem_cons] at hx
          simp only [List.drop_succ_cons]
          rcases hx with rfl | hx
          · intro hd
            exact hnd.1 (List.Sublist.mem hd (List.drop_sublist k ys))
          · exact ih ys hnd.2 hx

/-- A numeric row in the genuine source prefix is owned. The proof uses the
already checked physical-row nodup theorem, not a new stock comparison. -/
theorem inventoryTileAt_owned (i : Nat) (hi : i < 7884) :
    PassDriverFUPPieceGenerated.inventoryTileAt i ∈ FupRestrict.fupFamily.stock := by
  have hil : i < PassDriverFUPPieceGenerated.tileRows.length := by
    rw [PassDriverFUPPieceGenerated.tileRows_length]
    change i < 7886
    omega
  have htake : PassDriverFUPPieceGenerated.inventoryTileAt i ∈
      (PassDriverFUPPieceGenerated.tileRows.take 7884).map
        PassDriverFUPPieceGenerated.TileRow.toPhysical := by
    rw [PassDriverFUPPieceGenerated.inventoryTileAt_eq_get i hil]
    apply List.mem_map.mpr
    refine ⟨PassDriverFUPPieceGenerated.tileRows[i], ?_, rfl⟩
    have hk : i < (PassDriverFUPPieceGenerated.tileRows.take 7884).length := by
      simp only [List.length_take]
      omega
    have hm := List.getElem_mem hk
    simpa only [List.getElem_take] using hm
  rw [List.map_take] at htake
  have hn := FupRestrictPhysicalCore.physicalRows_nodup
    FupRestrictAnchorCert.generated_anchor_nodup
  rw [FupRestrict.fupFamily_eq, Family.stock_ofFinset]
  apply Finset.mem_sdiff.mpr
  constructor
  · exact PassDriverFUPPieceGenerated.inventoryTileAt_mem i (by
      change i < 7886
      omega)
  · intro he
    change _ ∈ ((PassDriverFUPPieceGenerated.tileRows.drop 7884).map
      PassDriverFUPPieceGenerated.TileRow.toPhysical).toFinset at he
    have hd := List.mem_toFinset.mp he
    rw [List.map_drop] at hd
    exact take_not_mem_drop _ 7884 hn htake hd

#print axioms inventoryTileAt_owned

/-- Every station starts in the genuine FUP prefix, independently of its
bit. This supplies the initial membership needed by the route induction. -/
theorem fupFirst_owned (p : Bool) (j : Fin 9) (b : Bool) :
    ((PassDriverFupAll.fupDriver p).first j b).2 ∈
      FupRestrict.fupFamily.stock := by
  change PassDriverFUPPieceGenerated.inventoryTileAt
    (PassDriverFupTables.launchRow j p) ∈ _
  apply inventoryTileAt_owned
  fin_cases j <;> cases p <;> decide

#print axioms fupFirst_owned

/-- An internal tile of a checked route has two distinct receiver directions.
The backward receiver is the already placed predecessor, so the forward
singleton cannot point back into that occupied cell. -/
theorem route_middle_two_receiver_directions
    {L : Type} [DecidableEq L] (S : System 3 L) (index : PortIndex 3 L)
    (hindex : index.checkB S.tileSet = true)
    (occupied : Finset (Position 3))
    (first middle last : Position 3 × PhysicalTile 3 L)
    (d e : Direction 3) (hfirst : first.2 ∈ S.tileSet)
    (hleft : LocalStepOK S index occupied ⟨first, d, middle⟩)
    (hright : LocalStepOK S index (insert first.1 occupied) ⟨middle, e, last⟩) :
    ∃ d' e', d' ≠ e' ∧ (incomingTiles S middle.2 d').Nonempty ∧
      (incomingTiles S middle.2 e').Nonempty := by
  have hmiddle : middle.2 ∈ incomingTiles S first.2 d := by
    rw [← indexedIncoming_eq_incomingTiles S index hindex, hleft.2.2.1]
    exact Finset.mem_singleton_self _
  have hback : first.2 ∈ incomingTiles S middle.2 d.opposite := by
    apply mem_incomingTiles.mpr
    refine ⟨hfirst, ?_⟩
    rw [Direction.opposite_opposite, S.glue.interactionLaw.symmetric]
    exact (mem_incomingTiles.mp hmiddle).2
  have hforward : last.2 ∈ incomingTiles S middle.2 e := by
    rw [← indexedIncoming_eq_incomingTiles S index hindex, hright.2.2.1]
    exact Finset.mem_singleton_self _
  refine ⟨d.opposite, e, ?_, ⟨first.2, hback⟩, ⟨last.2, hforward⟩⟩
  intro he
  have hpos : last.1 = first.1 := by
    rw [← hright.1, ← he, ← hleft.1, nbr_nbr_opposite]
  apply hright.2.1
  rw [hpos]
  exact Finset.mem_insert_self first.1 occupied

#print axioms route_middle_two_receiver_directions

/-- The differing continuation label does not alter the incoming FAN glue:
the actual installed FUP head and FAN reader match at the vertical seam. -/
theorem installed_handoff_input (p : Bool) :
    fupRender 0 (PassDriverFUPPieceGenerated.decodeEntry
      (PassDriverFupRouteTables.headLast 8 p)).2 Tile.Checker.TreeStock.zp =
    fanRenderS 0 ((FanStructuralDriver.fanDriver (!p)).first .header true).2
      Tile.Checker.TreeStock.zm := by
  change FrozenFrames.tile 0 _ _ = FrozenFrames.tile 0 _ _
  simp only [FrozenFrames.tile_zero]
  rw [fupHeadTile_row]
  cases p
  · change some (FupString.labelName 0 ⟨4611, by decide⟩) =
      some (FanString.labelName 0 (.north (.lo true .header 3)))
    rw [FanHeaderSideZero.labelName_lo_header]
    decide +kernel
  · change some (FupString.labelName 0 ⟨4574, by decide⟩) =
      some (FanString.labelName 0 (.north (.lo false .header 3)))
    rw [FanHeaderSideZero.labelName_lo_header]
    decide +kernel

#print axioms handoffRender_unchanged
#print axioms installed_handoff_input

namespace NativePieces

variable {U : System 3 String} {q : QuarterTurn} {c : Position 3}
 {V : Set (Position 3)} {n : Nat}
 {cbpSide fupSide fanSide : Fin 4}


end NativePieces


namespace ChainAInput

variable {U : System 3 String}

end ChainAInput

end
end Tile.Section4.Round3.MigratedCore
