/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarCbpTakePrime
import Tile.Section4.Round3.R5StarLabelHead
import Tile.Section4.Round3.R5StarSource

/-!
# CBP-rendered source tiles: which can carry a prime TAKE face

`docs/r5-m1m2-proof.md` §0.2 (C3, C5).  The CBP-rendered pieces of the source language are
the SELECT/ALIGN/PACE/OUT stations, the final extra head and the keyed return.

* `head_not_takePrime`: a CBP head tile (`Data.head`, one of the five installed extras) never
  carries a prime TAKE face (`R5NativeSelectClassifier.extras_store_filter`);
* `keyed_not_takePrime`: a keyed-return tile never does
  (`R5NativeSelectClassifier.keyed_spell_ne_store`);
* `station_moves_takePrime`: a tile of a CBP station shape that does is the full tile of an
  even choice-slot station role on side `i` whose row is a semantic TAKE; with an actual
  installed path from a non-SELECT header this is impossible (C5);
* `phaseStart_header`: every ALIGN/PACE dispatch phase starts at the `H.al` or `H.pa` index.

Every CBP-rendered label has a separating stem that does not begin with `S`
(`R5SeedRootedNative.cbp_spell_stem`, `cbp_route_stem`), so none of these tiles is the
SEED centre (`NSTile.ne_sourceCentre`).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarCbpTakeExclusion

open Tile.ATAM Tile.Geometry Tile.Section4.U4
open Tile.Section4.Round3.PassDriverSelect (Row Label Kind zp Mode PTile)
open Tile.Section4.Round3.R5CommonSelectSourceDecoder (storeLabel StateName)
open Tile.Section4.Round3.R5NativeSelectClassifier
open R5StarOutgoingSource
open R5StarStaticContracts
open R5StarLabelHead

/-! ## Seed separation of CBP-rendered tiles -/

/-- Every present face label of a tile is not a SEED bond. -/
def NSTile (t : TileType 3 (GluePort String)) : Prop := ∀ e l, t e = some l → NS l

theorem FgTile.nsTile {t : TileType 3 (GluePort String)} (h : FgTile t) : NSTile t :=
  fun e l hl => (h e l hl).2

theorem NSTile.ne_sourceCentre {t : TileType 3 (GluePort String)} (h : NSTile t) :
    t ≠ R5CommonSeedSourceDecoder.sourceCentre := by
  intro he
  have hz : t Tile.Checker.TreeStock.zm = some "SEED:zm" := by
    rw [he]; exact sourceCentre_zm
  exact (h _ _ hz).ne_seed rfl

theorem nsTile_cbp (side : Fin 4) (odd : Bool) (t : PTile) :
    NSTile (FrozenFrames.tile (CBPElbow.cbpFrameIndex side)
      (GlueLift.liftTile (fun l => FamilySelectSpelling.spell side (odd, l)) t)) := by
  intro e l hl
  rw [FrozenFrames.tile_apply, GlueLift.liftTile_apply, Option.map_map] at hl
  obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.mp hl
  exact (R5SeedRootedNative.cbp_spell_stem Static45.cbp side (odd, a)).append _

theorem nsTile_keyed (side : Fin 4) (odd : Bool) (key : FamilySelectKeyedRouteStructural.Key)
    (t : TileType 3 (GluePort FamilySelectKeyedRouteStructural.Port)) :
    NSTile (FrozenFrames.tile (CBPElbow.cbpFrameIndex side)
      (GlueLift.liftTile (FamilySelectKeyedRouteStructural.spell side odd key) t)) := by
  intro e l hl
  rw [FrozenFrames.tile_apply, GlueLift.liftTile_apply, Option.map_map] at hl
  obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.mp hl
  exact (R5SeedRootedNative.cbp_route_stem side odd key a).append _

/-! ## The side and store class of a CBP-rendered prime TAKE face -/

theorem cbp_store_class (side : Fin 4) (odd : Bool) (t : PTile) (i : Fin 4) (k : Nat)
    (h : R5TakePrime.TakePrime i k (FrozenFrames.tile (CBPElbow.cbpFrameIndex side)
      (GlueLift.liftTile (fun l => FamilySelectSpelling.spell side (odd, l)) t))) :
    side = i ∧ ∃ (l : Label) (bp : Bool), t zp = some l ∧ l.1 = storeClass odd bp := by
  obtain ⟨s, u, -, hz⟩ := h
  rw [FrozenFrames.tile_apply, R5StarCbpTakePrime.zp_fixed, GlueLift.liftTile_apply,
    Option.map_map] at hz
  obtain ⟨l, hl, he⟩ := Option.map_eq_some_iff.mp hz
  simp only [Function.comp_apply] at he
  have hdig := R5TakeLastClosed.storeLabel_digit i .e true s u (CBPElbow.cbpFrameIndex i)
  have hside : side = i := by
    rcases R5SelExhaustion.spell_class Static45.cbp side (odd, l) with h1 | h1
    · have h2 : R5SelExhaustion.DigitBF side
          (FrozenFrames.label (CBPElbow.cbpFrameIndex side)
            (FamilySelectSpelling.spell side (odd, l))) := h1.append _
      rw [he] at h2
      exact R5SelExhaustion.DigitBF.inj h2 hdig
    · have h2 : R5SelExhaustion.BStem
          (FrozenFrames.label (CBPElbow.cbpFrameIndex side)
            (FamilySelectSpelling.spell side (odd, l))) := h1.append _
      rw [he] at h2
      exact absurd hdig.BFNs h2.not_BFNs
  subst hside
  have hspell : FamilySelectSpelling.spell side (odd, l) = storeLabel side .e true s u :=
    FrozenFrames.label_injective _ he
  obtain ⟨bp, hcls⟩ := R5SpellStoreClassProved.spellStoreClass odd side l .e true s u hspell
  exact ⟨rfl, l, bp, hl, hcls⟩

/-! ## Heads and keyed returns -/

/-- Every CBP head is one of the installed extras. -/
theorem head_mem (side : Fin 4) (odd : Bool) (key : Nat) :
    (cbpData side odd).head key ∈ (cbpData side odd).extras := by
  fin_cases side <;> cases odd <;>
    simp only [cbpData, FamilySelect.evenData, FamilySelect.oddData, PassDriverSelect.Data.elbow,
      Bool.false_eq_true, if_true, if_false, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      PassDriverSelect.BF.data, PassDriverSelect.BF1e.data, PassDriverSelect.BF2e.data,
      PassDriverSelect.BF3e.data, PassDriverSelect.BF0o.data, PassDriverSelect.BF1o.data,
      PassDriverSelect.BF2o.data, PassDriverSelect.BF3o.data] <;>
    first
    | (unfold PassDriverSelect.BF.head; split_ifs <;> simp [PassDriverSelect.BF.extras])
    | (unfold PassDriverSelect.BF1e.head; split_ifs <;> simp [PassDriverSelect.BF1e.extras])
    | (unfold PassDriverSelect.BF2e.head; split_ifs <;> simp [PassDriverSelect.BF2e.extras])
    | (unfold PassDriverSelect.BF3e.head; split_ifs <;> simp [PassDriverSelect.BF3e.extras])
    | (unfold PassDriverSelect.BF0o.head; split_ifs <;> simp [PassDriverSelect.BF0o.extras])
    | (unfold PassDriverSelect.BF1o.head; split_ifs <;> simp [PassDriverSelect.BF1o.extras])
    | (unfold PassDriverSelect.BF2o.head; split_ifs <;> simp [PassDriverSelect.BF2o.extras])
    | (unfold PassDriverSelect.BF3o.head; split_ifs <;> simp [PassDriverSelect.BF3o.extras])

/-- **No CBP head tile carries a prime TAKE face.** -/
theorem head_not_takePrime (side : Fin 4) (odd : Bool) (key : Nat) (i : Fin 4) (k : Nat) :
    ¬ R5TakePrime.TakePrime i k (FrozenFrames.tile (CBPElbow.cbpFrameIndex side)
      (GlueLift.liftTile (fun l => FamilySelectSpelling.spell side (odd, l))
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
    (key : FamilySelectKeyedRouteStructural.Key)
    (t : TileType 3 (GluePort FamilySelectKeyedRouteStructural.Port)) (i : Fin 4) (k : Nat) :
    ¬ R5TakePrime.TakePrime i k (FrozenFrames.tile (CBPElbow.cbpFrameIndex side)
      (GlueLift.liftTile (FamilySelectKeyedRouteStructural.spell side odd key) t)) := by
  rintro ⟨s, u, -, hz⟩
  rw [FrozenFrames.tile_apply, R5StarCbpTakePrime.zp_fixed, GlueLift.liftTile_apply,
    Option.map_map] at hz
  obtain ⟨port, -, he⟩ := Option.map_eq_some_iff.mp hz
  simp only [Function.comp_apply] at he
  have hdig := R5TakeLastClosed.storeLabel_digit i .e true s u (CBPElbow.cbpFrameIndex i)
  have hside : side = i := by
    rcases R5SelExhaustion.route_class side odd key port with h1 | h1
    · have h2 : R5SelExhaustion.DigitBF side (FrozenFrames.label (CBPElbow.cbpFrameIndex side)
          (FamilySelectKeyedRouteStructural.spell side odd key port)) := h1.append _
      rw [he] at h2
      exact R5SelExhaustion.DigitBF.inj h2 hdig
    · have h2 : R5SelExhaustion.BStem (FrozenFrames.label (CBPElbow.cbpFrameIndex side)
          (FamilySelectKeyedRouteStructural.spell side odd key port)) := h1.append _
      rw [he] at h2
      exact absurd hdig.BFNs h2.not_BFNs
  subst hside
  exact keyed_spell_ne_store side odd key port .e true s u (FrozenFrames.label_injective _ he)

/-! ## Station shapes -/

/-- A tile of a CBP station shape carrying a prime TAKE face is the full tile of a station
role of that row. -/
theorem station_moves_takePrime (side : Fin 4) (odd : Bool) (row : Row)
    (row_mem : row ∈ (cbpData side odd).rows) (offset : Position 3)
    (m : StringMove)
    (hm : m ∈ ((cbpData side odd).slots row.b row.bp).map fun slot =>
      (Position.translate offset slot.1,
        FrozenFrames.tile (CBPElbow.cbpFrameIndex side)
          (GlueLift.liftTile (fun l => FamilySelectSpelling.spell side (odd, l))
            ((cbpData side odd).tile slot.2.1 row))))
    (i : Fin 4) (k : Nat) (h : R5TakePrime.TakePrime i k m.2) :
    ∃ role : CbpStationRole, role.side = side ∧ role.odd = odd ∧ role.row = row ∧
      R5TakePrime.TakePrime i k role.fullTile := by
  obtain ⟨slot, hslot, rfl⟩ := List.mem_map.mp hm
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hslot
  exact ⟨⟨side, odd, row, row_mem, ⟨n, hn⟩⟩, rfl, rfl, rfl, h⟩

/-- **No prime TAKE at a station of an actual column from a non-SELECT header.** -/
theorem column_not_takePrime (side : Fin 4) (odd : Bool) (header : InstalledCbp.Header)
    (hh : header ≠ .select) (word : List Bool) (column : Fin word.length)
    (trace : CbpColumn side odd header.index word column) (offset : Position 3)
    (m : StringMove)
    (hm : m ∈ ((cbpData side odd).slots trace.row.b trace.row.bp).map fun slot =>
      (Position.translate offset slot.1,
        FrozenFrames.tile (CBPElbow.cbpFrameIndex side)
          (GlueLift.liftTile (fun l => FamilySelectSpelling.spell side (odd, l))
            ((cbpData side odd).tile slot.2.1 trace.row))))
    (i : Fin 4) (k : Nat) : ¬ R5TakePrime.TakePrime i k m.2 := by
  intro h
  obtain ⟨role, hs, ho, hr, hp⟩ :=
    station_moves_takePrime side odd trace.row trace.row_mem offset m hm i k h
  subst hs ho
  have hpath := R5StarCbpTakePrime.path_of_outputPath trace.path
  rw [← trace.source_eq, ← hr] at hpath
  exact hh (R5StarCbpTakePrime.cbp_takePrime_header role i k hp header _ _ hpath)

theorem station_moves_nsTile (side : Fin 4) (odd : Bool) (row : Row) (offset : Position 3)
    (m : StringMove)
    (hm : m ∈ ((cbpData side odd).slots row.b row.bp).map fun slot =>
      (Position.translate offset slot.1,
        FrozenFrames.tile (CBPElbow.cbpFrameIndex side)
          (GlueLift.liftTile (fun l => FamilySelectSpelling.spell side (odd, l))
            ((cbpData side odd).tile slot.2.1 row)))) : NSTile m.2 := by
  obtain ⟨slot, -, rfl⟩ := List.mem_map.mp hm
  exact nsTile_cbp side odd _

/-! ## ALIGN/PACE dispatch phases start at a non-SELECT header -/

theorem sideTable_starts (side : Fin 4) (odd : Bool) :
    (R5AlignChain.sideTable side odd).alignStart = 0 ∧
      (R5AlignChain.sideTable side odd).paceStart = 2 := by
  fin_cases side <;> cases odd <;> exact ⟨rfl, rfl⟩

theorem phaseStart_header (root : Dispatch.Root) (phase : Nat) :
    ∃ header : InstalledCbp.Header, header ≠ .select ∧ root.phaseStart phase = header.index := by
  unfold Dispatch.Root.phaseStart R5AlignChain.phaseT PassDriverSelect.BFTable.phaseStart
  have hs := sideTable_starts root.side (R5AlignPaceJ.passParity root.parity phase)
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
#print axioms column_not_takePrime
#print axioms station_moves_nsTile
#print axioms phaseStart_header

end Tile.Section4.Round3.R5StarCbpTakeExclusion
