/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Labels.LabelHead
public import Tile.Construction.Passes.Out.OutgoingSource
public import Tile.Construction.Seed.ForeignLabelCensus
import all Init.Data.Repr

@[expose] public section


/-!
# FUP and FAN dispatch tiles carry only foreign labels

`docs/r5-m1m2-proof.md` §0.2 (C1, C8): the dispatch FUP and FAN pieces of
`Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece` render every source label through
the uniform side maps `Tile.Construction.Passes.Fup.String.labelName` and
`Tile.Construction.Passes.Fan.String.labelName`.  Every FUP label begins `c43-r1-F`; every FAN label
begins `c43-r1-F` or is one of the four `H.out` BF handoffs
`c43-r1-BF<side>:north[north17[base,lo[…` / `…ln[…`, which separate from the store head at `store[`.
Hence no such tile is a prime TAKE tile or the SEED centre.
-/

set_option autoImplicit false

namespace Tile.Construction.Dispatch.Foreign

open Tile.ATAM Tile.Geometry
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Labels.LabelHead

theorem fup_label_fg (side : Fin 4) (k : Fin 7888) :
    Fg (Tile.Construction.Passes.Fup.String.labelName side k) := by
  obtain ⟨rest, h⟩ := Tile.Construction.Seed.RootedNative.fup_labelName_prefix side k
  rw [h]
  exact ⟨Or.inl ⟨"c43-r1-F", rest, by decide, rfl⟩, ⟨"c43-r1-F", rest, by decide, rfl⟩⟩

theorem bf_out_storeSep (side : Fin 4) (T : String)
    (hT : T ∈ Tile.Construction.Labels.BFNamespaceCensus.outTails) :
    StoreSep ("c43-r1-BF" ++ toString side.val ++ T) := by
  simp only [Tile.Construction.Labels.BFNamespaceCensus.outTails, List.mem_cons, List.not_mem_nil,
      or_false] at hT
  intro i
  rcases hT with rfl | rfl | rfl | rfl <;> fin_cases i <;> fin_cases side <;> decide

theorem fan_label_fg (side : Fin 4) (g : Tile.Construction.Passes.Fan.Core.Label) :
    Fg (Tile.Construction.Passes.Fan.String.labelName side g) := by
  refine ⟨?_, Tile.Construction.Seed.RootedNative.fan_labelName_stem side g⟩
  unfold Tile.Construction.Passes.Fan.String.labelName
  rcases Tile.Construction.Labels.BFNamespaceCensus.fan_spell_cases g with hpre | ⟨T, hT, hTe⟩
  · exact Or.inl (Tile.Construction.Labels.BFNamespaceCensus.fan_fan0_stem side _ hpre)
  · rw [hTe, Tile.Construction.Labels.BFNamespaceCensus.fan_side_bf side T
      (Tile.Construction.Labels.BFNamespaceCensus.outTails_spec T hT).1]
    exact Or.inr (Or.inr ⟨_, "", bf_out_storeSep side T hT, by simp⟩)

theorem fupTile_fg (side : Fin 4) (t : Tile.Construction.Passes.Fup.PieceGenerated.PhysicalTile) :
    FgTile (Dispatch.fupTile side t) :=
  (FgTile.lift _ (fup_label_fg side) t).frame _

theorem fanTile_fg (side : Fin 4) (t : TileType 3 (GluePort
    Tile.Construction.Passes.Fan.Core.Label)) :
    FgTile (Dispatch.fanTile side t) :=
  (FgTile.lift _ (fan_label_fg side) t).frame _

theorem fupMoves_fg (side : Fin 4) (offset : Position 3)
    (entries : List Tile.Construction.Passes.Fup.PieceGenerated.Entry) :
    FgMoves (Dispatch.fupMoves side offset entries) := by
  intro m hm
  obtain ⟨e, -, rfl⟩ := List.mem_map.mp hm
  exact fupTile_fg side _

theorem map_fan_fg {α : Type} (side : Fin 4) (xs : List α) (f : α → Position 3)
    (g : α → TileType 3 (GluePort Tile.Construction.Passes.Fan.Core.Label)) :
    FgMoves (xs.map fun m => (f m, Dispatch.fanTile side (g m))) := by
  intro m hm
  obtain ⟨e, -, rfl⟩ := List.mem_map.mp hm
  exact fanTile_fg side _

/-- **Every FUP/FAN dispatch piece is foreign.** -/
theorem dispatch_fg (piece : Dispatch.SourcePiece)
    (hs : ∀ root phase c trace, piece ≠ .cbpStation root phase c trace)
    (he : ∀ root phase exit key, piece ≠ .cbpExtra root phase exit key)
    (hr : ∀ root phase exit key, piece ≠ .cbpReturn root phase exit key) :
    FgMoves piece.moves := by
  cases piece with
  | cbpStation root phase c trace => exact absurd rfl (hs root phase c trace)
  | cbpExtra root phase exit key => exact absurd rfl (he root phase exit key)
  | cbpReturn root phase exit key => exact absurd rfl (hr root phase exit key)
  | fupStation root pass c => exact fupMoves_fg _ _ _
  | fupPrefix root pass => exact fupMoves_fg _ _ _
  | fupSegment root pass segment => exact fupMoves_fg _ _ _
  | fupHead root pass => exact fupMoves_fg _ _ _
  | fanStation root c =>
      show FgMoves ((Tile.Construction.Passes.Fan.Station.stationPiece root.fanParity
          (root.fanStateAt c.val)
        (root.fanWord.bits[c.val]'c.isLt)).map fun m =>
          (Position.translate (stationOrigin (Tile.Construction.Passes.Fan.Driver.fanDriver
              root.fanParity)
            root.fanWord.bits.length c.val) m.1, Dispatch.fanTile root.side m.2))
      exact map_fan_fg _ _ _ _
  | fanReset root live =>
      show FgMoves (Dispatch.fanReset root.side root.fanParity root.fanWord.bits.length)
      unfold Dispatch.fanReset
      dsimp only
      exact map_fan_fg _ _ _ _
  | fanHead root live =>
      show FgMoves (Dispatch.fanHead root.side root.fanParity)
      unfold Dispatch.fanHead
      exact map_fan_fg _ _ _ _
  | fanGate root live bay =>
      intro m hm
      simp only [Dispatch.SourcePiece.moves, List.mem_singleton] at hm
      subst hm
      exact fanTile_fg _ _

#print axioms fup_label_fg
#print axioms bf_out_storeSep
#print axioms fan_label_fg
#print axioms fupTile_fg
#print axioms fanTile_fg
#print axioms dispatch_fg

end Tile.Construction.Dispatch.Foreign
