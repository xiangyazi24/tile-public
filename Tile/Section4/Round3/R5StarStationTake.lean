/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarSelectTake
import Tile.Section4.Round3.R5StarSelectInput
import Tile.Section4.Round3.R5StarCbpKeys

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
live-key tables (`R5StarCbpKeys.liveKeyTables`): a TAKE source name is none of the four
live key names.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarStationTake

open Tile.Geometry Tile.Simulation
open Tile.Section4.U4
open Tile.Section4.Paper.SideEncoder (bindingSet)
open Tile.Section4.Round3.R5StarSource
open Tile.Section4.Round3.R5StarHistory
open Tile.Section4.Round3.PassDriverSelect (Row)

/-- **A TAKE source state is not keyed.**  Its source name is a `SemTake` source, while
every installed state with key id `< 4` carries one of the four live key names. -/
theorem take_source_keyed (side : Fin 4) (odd : Bool) (s : Nat) (b bp : Bool) (t : Nat)
    (hn : SelectPrefixEffect.namedTakeB s b bp t = true) :
    4 ≤ (R5StarOutgoingSource.cbpData side odd).keyOf s := by
  obtain ⟨a, z, hs, -, -, -, hsem⟩ := R5TakePrimeRecognition.namedTake_names s t b bp hn
  have hlt : s < 2904 := by
    have := (Array.getElem?_eq_some_iff.mp hs).1
    rwa [FamilySelectSpelling.stationStateNames_size] at this
  obtain ⟨hnD, -, -, -, hkey, hname, -⟩ := R5StarCbpKeys.liveKeyTables side odd
  have hsD : s < (R5StarOutgoingSource.cbpData side odd).n := by rw [hnD]; exact hlt
  by_contra hcon
  have hk : ∃ key : R5StarStaticContracts.InstalledCbp.LiveKey,
      (R5StarOutgoingSource.cbpData side odd).keyOf s = key.id := by
    have h4 : (R5StarOutgoingSource.cbpData side odd).keyOf s < 4 := by omega
    rcases (by omega : (R5StarOutgoingSource.cbpData side odd).keyOf s = 0 ∨
        (R5StarOutgoingSource.cbpData side odd).keyOf s = 1 ∨
        (R5StarOutgoingSource.cbpData side odd).keyOf s = 2 ∨
        (R5StarOutgoingSource.cbpData side odd).keyOf s = 3) with h | h | h | h
    · exact ⟨.align, h⟩
    · exact ⟨.fup, h⟩
    · exact ⟨.pace, h⟩
    · exact ⟨.bterm, h⟩
  obtain ⟨key, hkid⟩ := hk
  have hidx : s = key.index := ((hkey s hsD key).mp hkid)
  have hnm : FamilySelectSpelling.stationStateNames[s]? = some key.name := by
    rw [hidx]; exact (hname key).1
  rw [hs] at hnm
  have ha : a = key.name := Option.some.inj hnm
  subst ha
  cases key <;> simp [R5TakePrime.SemTake, R5StarStaticContracts.InstalledCbp.LiveKey.name] at hsem

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

/-- **The actual prefix of a TAKE station is a canonical current TAKE.** -/
theorem station_canonical_take (role : SelectStationRole) (hodd : role.odd = false)
    (htake : role.IsTake) (d : Fin 4) (hside : role.side = MacroSeedR5Lane.sideIdx d)
    (W p : Nat) (s : Fin 4) (hEnc : R5SelectPayload.Encodes code hcode W role.word.bits p s) :
    ∃ out events, R5TakePrimeRecognition.CanonicalTakePrefix code hcode W role.word.bits p s
      (role.word.bits.take role.column.val ++ [role.trace.row.b]) out events := by
  have hD : R5StarOutgoingSource.cbpData role.side role.odd =
      FamilySelect.evenData (MacroSeedR5Lane.sideIdx d) := by
    rw [hodd, hside]; rfl
  have hpath := role.trace.path
  rw [hD] at hpath
  obtain ⟨events, hev⟩ := SelectPrefixEffect.effectPath_of_outputPath
    SelectPrefixEffect.namedTakeB hpath
  have hr : role.trace.row ∈ (FamilySelect.evenData (MacroSeedR5Lane.sideIdx d)).rows := by
    have := role.trace.row_mem
    rwa [hD] at this
  have hbit : role.word.bits[role.column.val]? = some role.trace.row.b := by
    rw [role.trace.read_eq, List.getElem?_eq_getElem role.column.isLt]
  have hk : 4 ≤ (FamilySelect.evenData (MacroSeedR5Lane.sideIdx d)).keyOf role.trace.row.s := by
    have := take_source_keyed role.side role.odd role.trace.row.s role.trace.row.b
      role.trace.row.bp role.trace.row.t htake.2
    rwa [hD] at this
  have hpath' : SelectPrefixEffect.EffectPath (FamilySelect.evenData (MacroSeedR5Lane.sideIdx d))
      SelectPrefixEffect.namedTakeB 3 (role.word.bits.take role.column.val)
      role.trace.writtenPrefix events role.trace.row.s := by
    rw [role.trace.source_eq]; exact hev
  exact ⟨_, _, (R5TakePrimeRecognition.canonical_current_iff_named code hcode d W role.word.bits
    p s hEnc role.column.val role.trace.row hr hbit hk role.trace.writtenPrefix events hpath').mpr
    htake.2⟩

/-- **The column and candidate of an actual TAKE station** on an encoded word. -/
theorem station_take_candidate (role : SelectStationRole) (hodd : role.odd = false)
    (htake : role.IsTake) (d : Fin 4) (hside : role.side = MacroSeedR5Lane.sideIdx d)
    (W p : Nat) (s : Fin 4) (hEnc : R5SelectPayload.Encodes code hcode W role.word.bits p s)
    (d' : Fin 4) :
    ∃ k, k < R5SelectSites.siteCount code.tiles.length ∧
      role.column.val = R5SelectSites.siteBit code.tiles.length W k ∧
      ∃ t, R5SelectSites.cand code code.tiles.length d' k = some t ∧
        t ∈ bindingSet code hcode (CarriedWordSelection.recTile code p hEnc.1)
          (CarriedWordSelection.segDir s) := by
  obtain ⟨out, events, hc⟩ :=
    station_canonical_take code hcode role hodd htake d hside W p s hEnc
  obtain ⟨k, hk, hlen, t, hcand, hmem⟩ :=
    R5StarSelectTake.encodes_take_candidate code hcode W role.word.bits p s d' hEnc _ _ _ hc
  refine ⟨k, hk, ?_, t, hcand, hmem⟩
  have hcol : (role.word.bits.take role.column.val ++ [role.trace.row.b]).length =
      role.column.val + 1 := by
    rw [List.length_append, List.length_take, List.length_singleton,
      Nat.min_eq_left (Nat.le_of_lt role.column.isLt)]
  omega

/-- **O3 at every registered TAKE station of an authenticated history**, conditional only
on the encoding of the original input of its actual earlier receiver. -/
theorem registered_take_candidate {hseed : code.seed.length = 1}
    {finish : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw) {child : history.NonseedOccurrence}
    {role : SelectStationRole} {choice : Option R5StarOutgoingSource.EntryRef}
    (hsrc : (ancestry.registration child).source = .selectStation role choice)
    (htake : role.IsTake) (d' : Fin 4) :
    ∃ (src : history.NonseedOccurrence) (context : ReceiverContext code)
      (index : Fin (context.cdMoves hcode hseed).length),
      history.rank src < history.rank child ∧
      (ancestry.registration src).source = .receiver context (.cd index) ∧
      ∀ (W p : Nat) (s : Fin 4)
        (hEnc : R5SelectPayload.Encodes code hcode W context.original.bits p s),
        ∃ k, k < R5SelectSites.siteCount code.tiles.length ∧
          role.column.val = R5SelectSites.siteBit code.tiles.length W k ∧
          ∃ t, R5SelectSites.cand code code.tiles.length d' k = some t ∧
            t ∈ bindingSet code hcode (CarriedWordSelection.recTile code p hEnc.1)
              (CarriedWordSelection.segDir s) := by
  obtain ⟨src, context, index, hr, hs, hw, hside, hodd, -⟩ :=
    R5StarSelectInput.select_station_input ancestry child role choice hsrc
  refine ⟨src, context, index, hr, hs, fun W p s hEnc => ?_⟩
  have hEnc' : R5SelectPayload.Encodes code hcode W role.word.bits p s := by
    rw [hw]
    exact q6Run_head_encodes code hcode W context.original.bits p s hEnc
  exact station_take_candidate code hcode role hodd htake (2 + context.side)
    (by rw [hside]; rfl) W p s hEnc' d'

#print axioms take_source_keyed
#print axioms station_canonical_take
#print axioms station_take_candidate
#print axioms registered_take_candidate

end Tile.Section4.Round3.R5StarStationTake
