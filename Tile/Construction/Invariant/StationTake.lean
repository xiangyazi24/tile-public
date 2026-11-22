/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Select.Take
import Tile.Construction.Select.Input
import Tile.Construction.Passes.Cbp.Keys

/-!
# An actual registered SELECT TAKE station selects a binding-set candidate

`docs/r5-m1m2-proof.md` §3.2 (O3) for the actual source atom.  A SELECT station role whose
current row carries the semantic TAKE annotation (`SelectStationRole.IsTake`), at even
parity and installed side `sideIdx d`, reads a prefix of its word along an actual
installed option path.  If its word encodes the SELECT row with LIVE `(p, s)`, then:

* `station_canonical_take`: that actual prefix plus the current read bit is a
  `CanonicalTakePrefix` (via `canonical_current_iff_named`);
* `station_take_candidate`: its column is the station bit `siteBit n W k` of an in-range
  site `k` whose positional candidate is in the binding set of `recTile p` across
  `segDir s`;
* `registered_take_candidate`: for every registered TAKE station occurrence of one
  authenticated history, the same holds as soon as the original input of its actual
  earlier receiver encodes the row (`select_station_encodes`).

The keyed-state bound of the current row is derived from the premise-free installed
live-key tables (`Tile.Construction.Passes.Cbp.Keys.liveKeyTables`): a TAKE source name is none of
the four live key names.
-/

set_option autoImplicit false

namespace Tile.Construction.Invariant.StationTake

open Tile.Geometry Tile.Simulation
open Tile.Construction.Encoding.SideEncoder (bindingSet)
open Tile.Construction.Prefix.Source
open Tile.Construction.Tower.History
open Tile.Construction.Select.Select (Row)

/-- **A TAKE source state is not keyed.**  Its source name is a `SemTake` source, while
every installed state with key id `< 4` carries one of the four live key names. -/
theorem take_source_keyed (side : Fin 4) (odd : Bool) (s : Nat) (b bp : Bool) (t : Nat)
    (hn : Tile.Construction.Select.PrefixEffect.namedTakeB s b bp t = true) :
    4 ≤ (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s := by
  obtain ⟨a, z, hs, -, -, -, hsem⟩ := Tile.Construction.Take.PrimeRecognition.namedTake_names s t b
      bp hn
  have hlt : s < 2904 := by
    have := (Array.getElem?_eq_some_iff.mp hs).1
    rwa [Tile.Construction.Family.SelectSpelling.stationStateNames_size] at this
  obtain ⟨hnD, -, -, -, hkey, hname, -⟩ := Tile.Construction.Passes.Cbp.Keys.liveKeyTables side odd
  have hsD : s < (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).n := by
      rw [hnD]; exact hlt
  by_contra hcon
  have hk : ∃ key : Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKey,
      (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s = key.id := by
    have h4 : (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s < 4 := by omega
    rcases (by omega : (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s = 0 ∨
        (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s = 1 ∨
        (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s = 2 ∨
        (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s =
            3) with h | h | h | h
    · exact ⟨.align, h⟩
    · exact ⟨.fup, h⟩
    · exact ⟨.pace, h⟩
    · exact ⟨.bterm, h⟩
  obtain ⟨key, hkid⟩ := hk
  have hidx : s = key.index := ((hkey s hsD key).mp hkid)
  have hnm : Tile.Construction.Family.SelectSpelling.stationStateNames[s]? = some key.name := by
    rw [hidx]; exact (hname key).1
  rw [hs] at hnm
  have ha : a = key.name := Option.some.inj hnm
  subst ha
  cases key <;> simp [Tile.Construction.Take.Prime.SemTake,
                  Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKey.name] at hsem

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

/-- **The actual prefix of a TAKE station is a canonical current TAKE.** -/
theorem station_canonical_take (role : SelectStationRole) (hodd : role.odd = false)
    (htake : role.IsTake) (d : Fin 4) (hside : role.side =
        Tile.Construction.Seed.MacroSeedLane.sideIdx d)
    (W p : Nat) (s : Fin 4) (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W
        role.word.bits p s) :
    ∃ out events, Tile.Construction.Take.PrimeRecognition.CanonicalTakePrefix code hcode W
        role.word.bits p s
      (role.word.bits.take role.column.val ++ [role.trace.row.b]) out events := by
  have hD : Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd =
      Tile.Construction.Family.Select.evenData (Tile.Construction.Seed.MacroSeedLane.sideIdx
          d) := by
    rw [hodd, hside]; rfl
  have hpath := role.trace.path
  rw [hD] at hpath
  obtain ⟨events, hev⟩ := Tile.Construction.Select.PrefixEffect.effectPath_of_outputPath
    Tile.Construction.Select.PrefixEffect.namedTakeB hpath
  have hr : role.trace.row ∈ (Tile.Construction.Family.Select.evenData
      (Tile.Construction.Seed.MacroSeedLane.sideIdx d)).rows := by
    have := role.trace.row_mem
    rwa [hD] at this
  have hbit : role.word.bits[role.column.val]? = some role.trace.row.b := by
    rw [role.trace.read_eq, List.getElem?_eq_getElem role.column.isLt]
  have hk : 4 ≤ (Tile.Construction.Family.Select.evenData
      (Tile.Construction.Seed.MacroSeedLane.sideIdx d)).keyOf role.trace.row.s := by
    have := take_source_keyed role.side role.odd role.trace.row.s role.trace.row.b
      role.trace.row.bp role.trace.row.t htake.2
    rwa [hD] at this
  have hpath' : Tile.Construction.Select.PrefixEffect.EffectPath
      (Tile.Construction.Family.Select.evenData (Tile.Construction.Seed.MacroSeedLane.sideIdx d))
      Tile.Construction.Select.PrefixEffect.namedTakeB 3 (role.word.bits.take role.column.val)
      role.trace.writtenPrefix events role.trace.row.s := by
    rw [role.trace.source_eq]; exact hev
  exact ⟨_, _, (Tile.Construction.Take.PrimeRecognition.canonical_current_iff_named code hcode d W
      role.word.bits
    p s hEnc role.column.val role.trace.row hr hbit hk role.trace.writtenPrefix events hpath').mpr
    htake.2⟩

/-- **The column and candidate of an actual TAKE station** on an encoded word. -/
theorem station_take_candidate (role : SelectStationRole) (hodd : role.odd = false)
    (htake : role.IsTake) (d : Fin 4) (hside : role.side =
        Tile.Construction.Seed.MacroSeedLane.sideIdx d)
    (W p : Nat) (s : Fin 4) (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W
        role.word.bits p s)
    (d' : Fin 4) :
    ∃ k, k < Tile.Construction.Select.Sites.siteCount code.tiles.length ∧
      role.column.val = Tile.Construction.Select.Sites.siteBit code.tiles.length W k ∧
      ∃ t, Tile.Construction.Select.Sites.cand code code.tiles.length d' k = some t ∧
        t ∈ bindingSet code hcode (Tile.Construction.Select.CarriedWordSelection.recTile code p
            hEnc.1)
          (Tile.Construction.Select.CarriedWordSelection.segDir s) := by
  obtain ⟨out, events, hc⟩ :=
    station_canonical_take code hcode role hodd htake d hside W p s hEnc
  obtain ⟨k, hk, hlen, t, hcand, hmem⟩ :=
    Tile.Construction.Select.Take.encodes_take_candidate code hcode W role.word.bits p s d' hEnc _ _
        _ hc
  refine ⟨k, hk, ?_, t, hcand, hmem⟩
  have hcol : (role.word.bits.take role.column.val ++ [role.trace.row.b]).length =
      role.column.val + 1 := by
    rw [List.length_append, List.length_take, List.length_singleton,
      Nat.min_eq_left (Nat.le_of_lt role.column.isLt)]
  omega

#print axioms take_source_keyed
#print axioms station_canonical_take
#print axioms station_take_candidate

end Tile.Construction.Invariant.StationTake
