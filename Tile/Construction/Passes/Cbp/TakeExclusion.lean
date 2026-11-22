/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Cbp.TakePrime
import Tile.Construction.Labels.LabelHead
import Tile.Construction.Prefix.Source

/-!
# CBP-rendered source tiles: which can carry a prime TAKE face

`docs/r5-m1m2-proof.md` §0.2 (C3, C5).  The CBP-rendered pieces of the source language are
the SELECT/ALIGN/PACE/OUT stations, the final extra head and the keyed return.

* `head_not_takePrime`: a CBP head tile (`Data.head`, one of the five installed extras) never
  carries a prime TAKE face (`Tile.Construction.Native.SelectClassifier.extras_store_filter`);
* `keyed_not_takePrime`: a keyed-return tile never does
  (`Tile.Construction.Native.SelectClassifier.keyed_spell_ne_store`);
* `station_moves_takePrime`: a tile of a CBP station shape that does is the full tile of an
  even choice-slot station role on side `i` whose row is a semantic TAKE; with an actual
  installed path from a non-SELECT header this is impossible (C5);
* `phaseStart_header`: every ALIGN/PACE dispatch phase starts at the `H.al` or `H.pa` index.

Every CBP-rendered label has a separating stem that does not begin with `S`
(`Tile.Construction.Seed.RootedNative.cbp_spell_stem`, `cbp_route_stem`), so none of these tiles is
the SEED centre (`NSTile.ne_sourceCentre`).
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.TakeExclusion

open Tile.ATAM Tile.Geometry
open Tile.Construction.Select.Select (Row Label Kind zp Mode PTile)
open Tile.Construction.Native.CommonSelectSourceDecoder (storeLabel StateName)
open Tile.Construction.Native.SelectClassifier
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Platform.StaticContracts
open Tile.Construction.Labels.LabelHead

/-! ## Seed separation of CBP-rendered tiles -/

/-- Every present face label of a tile is not a SEED bond. -/
def NSTile (t : TileType 3 (GluePort String)) : Prop := ∀ e l, t e = some l → NS l

theorem FgTile.nsTile {t : TileType 3 (GluePort String)} (h : FgTile t) : NSTile t :=
  fun e l hl => (h e l hl).2

theorem NSTile.ne_sourceCentre {t : TileType 3 (GluePort String)} (h : NSTile t) :
    t ≠ Tile.Construction.Native.CommonSeedSourceDecoder.sourceCentre := by
  intro he
  have hz : t Tile.Checker.TreeStock.zm = some "SEED:zm" := by
    rw [he]; exact sourceCentre_zm
  exact (h _ _ hz).ne_seed rfl

theorem nsTile_cbp (side : Fin 4) (odd : Bool) (t : PTile) :
    NSTile (Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
        side)
      (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd, l))
          t)) := by
  intro e l hl
  rw [Tile.Construction.Frames.Frozen.tile_apply, GlueLift.liftTile_apply, Option.map_map] at hl
  obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.mp hl
  exact (Tile.Construction.Seed.RootedNative.cbp_spell_stem
      Tile.Construction.Passes.Cbp.Static45.cbp side (odd, a)).append _

theorem nsTile_keyed (side : Fin 4) (odd : Bool) (key :
    Tile.Construction.Family.SelectKeyedRoute.Key)
    (t : TileType 3 (GluePort Tile.Construction.Family.SelectKeyedRoute.Port)) :
    NSTile (Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
        side)
      (GlueLift.liftTile (Tile.Construction.Family.SelectKeyedRoute.spell side odd key) t)) := by
  intro e l hl
  rw [Tile.Construction.Frames.Frozen.tile_apply, GlueLift.liftTile_apply, Option.map_map] at hl
  obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.mp hl
  exact (Tile.Construction.Seed.RootedNative.cbp_route_stem side odd key a).append _

/-! ## The side and store class of a CBP-rendered prime TAKE face -/

theorem cbp_store_class (side : Fin 4) (odd : Bool) (t : PTile) (i : Fin 4) (k : Nat)
    (h : Tile.Construction.Take.Prime.TakePrime i k (Tile.Construction.Frames.Frozen.tile
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd, l))
          t))) :
    side = i ∧ ∃ (l : Label) (bp : Bool), t zp = some l ∧ l.1 = storeClass odd bp := by
  obtain ⟨s, u, -, hz⟩ := h
  rw [Tile.Construction.Frames.Frozen.tile_apply, Tile.Construction.Passes.Cbp.TakePrime.zp_fixed,
      GlueLift.liftTile_apply,
    Option.map_map] at hz
  obtain ⟨l, hl, he⟩ := Option.map_eq_some_iff.mp hz
  simp only [Function.comp_apply] at he
  have hdig := Tile.Construction.Take.LastClosed.storeLabel_digit i .e true s u
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex i)
  have hside : side = i := by
    rcases Tile.Construction.Labels.SelExhaustion.spell_class
        Tile.Construction.Passes.Cbp.Static45.cbp side (odd, l) with h1 | h1
    · have h2 : Tile.Construction.Labels.SelExhaustion.DigitBF side
          (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
              side)
            (Tile.Construction.Family.SelectSpelling.spell side (odd, l))) := h1.append _
      rw [he] at h2
      exact Tile.Construction.Labels.SelExhaustion.DigitBF.inj h2 hdig
    · have h2 : Tile.Construction.Labels.SelExhaustion.BStem
          (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
              side)
            (Tile.Construction.Family.SelectSpelling.spell side (odd, l))) := h1.append _
      rw [he] at h2
      exact absurd hdig.BFNs h2.not_BFNs
  subst hside
  have hspell : Tile.Construction.Family.SelectSpelling.spell side (odd, l) =
      storeLabel side .e true s u :=
    Tile.Construction.Frames.Frozen.label_injective _ he
  obtain ⟨bp, hcls⟩ := Tile.Construction.Select.SpellStoreClassProved.spellStoreClass odd side l .e
      true s u hspell
  exact ⟨rfl, l, bp, hl, hcls⟩

/-! ## Heads and keyed returns -/

/-- Every CBP head is one of the installed extras. -/
theorem head_mem (side : Fin 4) (odd : Bool) (key : Nat) :
    (cbpData side odd).head key ∈ (cbpData side odd).extras := by
  fin_cases side <;> cases odd <;>
    simp only [cbpData, Tile.Construction.Family.Select.evenData,
        Tile.Construction.Family.Select.oddData, Tile.Construction.Select.Select.Data.elbow,
      Bool.false_eq_true, if_true, if_false, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Tile.Construction.Select.Select.BF.data, Tile.Construction.Select.Select.BF1e.data,
          Tile.Construction.Select.Select.BF2e.data,
      Tile.Construction.Select.Select.BF3e.data, Tile.Construction.Select.Select.BF0o.data,
          Tile.Construction.Select.Select.BF1o.data,
      Tile.Construction.Select.Select.BF2o.data, Tile.Construction.Select.Select.BF3o.data] <;>
    first
    | (unfold Tile.Construction.Select.Select.BF.head; split_ifs <;> simp [Tile.Construction.Select.Select.BF.extras])
    | (unfold Tile.Construction.Select.Select.BF1e.head; split_ifs <;> simp [Tile.Construction.Select.Select.BF1e.extras])
    | (unfold Tile.Construction.Select.Select.BF2e.head; split_ifs <;> simp [Tile.Construction.Select.Select.BF2e.extras])
    | (unfold Tile.Construction.Select.Select.BF3e.head; split_ifs <;> simp [Tile.Construction.Select.Select.BF3e.extras])
    | (unfold Tile.Construction.Select.Select.BF0o.head; split_ifs <;> simp [Tile.Construction.Select.Select.BF0o.extras])
    | (unfold Tile.Construction.Select.Select.BF1o.head; split_ifs <;> simp [Tile.Construction.Select.Select.BF1o.extras])
    | (unfold Tile.Construction.Select.Select.BF2o.head; split_ifs <;> simp [Tile.Construction.Select.Select.BF2o.extras])
    | (unfold Tile.Construction.Select.Select.BF3o.head; split_ifs <;> simp [Tile.Construction.Select.Select.BF3o.extras])

/-- **No CBP head tile carries a prime TAKE face.** -/
theorem head_not_takePrime (side : Fin 4) (odd : Bool) (key : Nat) (i : Fin 4) (k : Nat) :
    ¬ Tile.Construction.Take.Prime.TakePrime i k (Tile.Construction.Frames.Frozen.tile
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd, l))
        ((cbpData side odd).head key))) := by
  intro h
  obtain ⟨-, l, bp, hl, hc⟩ := cbp_store_class side odd _ i k h
  have hm : (cbpData side odd).head key ∈ ((installedData side odd).extras).filter
      (fun v => decide ((v zp).map Prod.fst = some (storeClass odd bp))) :=
    List.mem_filter.mpr ⟨head_mem side odd key, by simp [hl, hc]⟩
  rw [extras_store_filter] at hm
  exact List.not_mem_nil hm

/-- **No keyed-return tile carries a prime TAKE face.** -/
theorem keyed_not_takePrime (side : Fin 4) (odd : Bool)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key)
    (t : TileType 3 (GluePort Tile.Construction.Family.SelectKeyedRoute.Port)) (i : Fin 4)
        (k : Nat) :
    ¬ Tile.Construction.Take.Prime.TakePrime i k (Tile.Construction.Frames.Frozen.tile
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (GlueLift.liftTile (Tile.Construction.Family.SelectKeyedRoute.spell side odd key) t)) := by
  rintro ⟨s, u, -, hz⟩
  rw [Tile.Construction.Frames.Frozen.tile_apply, Tile.Construction.Passes.Cbp.TakePrime.zp_fixed,
      GlueLift.liftTile_apply,
    Option.map_map] at hz
  obtain ⟨port, -, he⟩ := Option.map_eq_some_iff.mp hz
  simp only [Function.comp_apply] at he
  have hdig := Tile.Construction.Take.LastClosed.storeLabel_digit i .e true s u
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex i)
  have hside : side = i := by
    rcases Tile.Construction.Labels.SelExhaustion.route_class side odd key port with h1 | h1
    · have h2 : Tile.Construction.Labels.SelExhaustion.DigitBF side
        (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
        side)
          (Tile.Construction.Family.SelectKeyedRoute.spell side odd key port)) := h1.append _
      rw [he] at h2
      exact Tile.Construction.Labels.SelExhaustion.DigitBF.inj h2 hdig
    · have h2 : Tile.Construction.Labels.SelExhaustion.BStem
        (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
        side)
          (Tile.Construction.Family.SelectKeyedRoute.spell side odd key port)) := h1.append _
      rw [he] at h2
      exact absurd hdig.BFNs h2.not_BFNs
  subst hside
  exact keyed_spell_ne_store side odd key port .e true s u
      (Tile.Construction.Frames.Frozen.label_injective _ he)

/-! ## Station shapes -/

/-- A tile of a CBP station shape carrying a prime TAKE face is the full tile of a station
role of that row. -/
theorem station_moves_takePrime (side : Fin 4) (odd : Bool) (row : Row)
    (row_mem : row ∈ (cbpData side odd).rows) (offset : Position 3)
    (m : StringMove)
    (hm : m ∈ ((cbpData side odd).slots row.b row.bp).map fun slot =>
      (Position.translate offset slot.1,
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd, l))
            ((cbpData side odd).tile slot.2.1 row))))
    (i : Fin 4) (k : Nat) (h : Tile.Construction.Take.Prime.TakePrime i k m.2) :
    ∃ role : CbpStationRole, role.side = side ∧ role.odd = odd ∧ role.row = row ∧
      Tile.Construction.Take.Prime.TakePrime i k role.fullTile := by
  obtain ⟨slot, hslot, rfl⟩ := List.mem_map.mp hm
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hslot
  exact ⟨⟨side, odd, row, row_mem, ⟨n, hn⟩⟩, rfl, rfl, rfl, h⟩

theorem station_moves_nsTile (side : Fin 4) (odd : Bool) (row : Row) (offset : Position 3)
    (m : StringMove)
    (hm : m ∈ ((cbpData side odd).slots row.b row.bp).map fun slot =>
      (Position.translate offset slot.1,
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd, l))
            ((cbpData side odd).tile slot.2.1 row)))) : NSTile m.2 := by
  obtain ⟨slot, -, rfl⟩ := List.mem_map.mp hm
  exact nsTile_cbp side odd _

/-! ## ALIGN/PACE dispatch phases start at a non-SELECT header -/

theorem sideTable_starts (side : Fin 4) (odd : Bool) :
    (Tile.Construction.Align.Chain.sideTable side odd).alignStart = 0 ∧
      (Tile.Construction.Align.Chain.sideTable side odd).paceStart = 2 := by
  fin_cases side <;> cases odd <;> exact ⟨rfl, rfl⟩

theorem phaseStart_header (root : Dispatch.Root) (phase : Nat) :
    ∃ header : InstalledCbp.Header, header ≠ .select ∧ root.phaseStart phase = header.index := by
  unfold Dispatch.Root.phaseStart Tile.Construction.Align.Chain.phaseT
      Tile.Construction.Select.Select.BFTable.phaseStart
  have hs := sideTable_starts root.side (Tile.Construction.Align.PaceJ.passParity root.parity phase)
  split_ifs
  · exact ⟨.align, (fun h => nomatch h), hs.1⟩
  · exact ⟨.pace, (fun h => nomatch h), hs.2⟩

#print axioms nsTile_cbp
#print axioms nsTile_keyed
#print axioms NSTile.ne_sourceCentre
#print axioms cbp_store_class
#print axioms head_mem
#print axioms head_not_takePrime
#print axioms keyed_not_takePrime
#print axioms station_moves_takePrime
#print axioms station_moves_nsTile
#print axioms phaseStart_header

end Tile.Construction.Passes.Cbp.TakeExclusion
