/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.Generated
public import Tile.Construction.Passes.Cbp.Residue
public import Tile.Construction.Passes.Cbp.RawBase
import all Tile.Construction.Select.Generated
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Race.Generated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Passes.Tdn.KCells
import Tile.Checker.FiniteSeedCertificate
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Tile.Construction.Seed.ColumnsTdnGenerated
import all Tile.Construction.Family.OriginEProbeData
import all Tile.Construction.Prefix.EvenLabelData

@[expose] public section


/-! The original CBP key table, expressed by its source-semantic intervals.
The eight interruptions are the eight terminal receipts of the source
controller; the installed literal and every existing definition are retained.
-/
set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Keys

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)
open Tile.Construction.Platform.StaticContracts
open Tile.Construction.Select.Select (Data)

/-- Paper C4 (`docs/r5-m1m2-proof.md:51`): the original base key table has
four dormant header entries, nine consecutive dormant-key intervals, and
the eight source terminal overrides. This is a source-data identity, with
no case enumeration over installed states or replacement table.
-/
theorem keyTable_source_shape :
    Tile.Construction.Select.Select.BF.keyTable =
      [5,6,7,8] ++
      List.range' 11 137 ++ [2] ++
      List.range' 149 297 ++ [9] ++
      List.range' 447 63 ++ [3] ++
      List.range' 511 1598 ++ [4] ++
      List.range' 2110 267 ++ [2911] ++
      List.range' 2378 192 ++ [10] ++
      List.range' 2571 263 ++ [1] ++
      List.range' 2835 24 ++ [0] ++
      List.range' 2860 51 := by
  decide +kernel

/-- Length follows from the source intervals, without reducing the original
literal list a second time. -/
theorem keyTable_length : Tile.Construction.Select.Select.BF.keyTable.length = 2904 := by
  rw [keyTable_source_shape]
  simp only [List.length_append,List.length_range',List.length_cons,List.length_nil]

/-- The dormant intervals are disjoint, the terminal replacements are
distinct, and none of those replacements lies in a retained interval. -/
theorem keyTable_nodup : Tile.Construction.Select.Select.BF.keyTable.Nodup := by
  rw [keyTable_source_shape]
  simp [List.nodup_append,List.nodup_range',List.mem_range']
  repeat' first | apply And.intro | intro
  all_goals omega

-- `installed_keyTable` is in `Tile.Construction.Passes.Cbp.RawBase`.

theorem installed_n (side : Fin 4) (odd : Bool) :
    (cbpData side odd).n = 2904 := by
  fin_cases side <;> cases odd <;> rfl

theorem installed_liveKeys (side : Fin 4) (odd : Bool) :
    (cbpData side odd).liveKeys = [0,1,2,3] := by
  fin_cases side <;> cases odd <;> rfl

/-- Four fixed source points, through the already certified balanced getter.
The reverse direction below uses structural injectivity, not a state scan. -/
theorem base_key_point (key : InstalledCbp.LiveKey) :
    Tile.Construction.Select.Select.BF.data.keyOf key.index = key.id := by
  have tree : Tile.Construction.Select.TraceTable.TreeOK
      Tile.Construction.Select.Select.BF.data := by
    simpa [cbpData,Tile.Construction.Family.Select.evenData] using
        Tile.Construction.Passes.Cbp.Residue.even_treeOK 0
  rw [← Tile.Construction.Select.TraceTable.keyT_eq Tile.Construction.Select.Select.BF.data tree]
  cases key <;> decide +kernel

/-- The four live key indices are states of the 2904-state table. -/
theorem liveIndex_lt (key : InstalledCbp.LiveKey) : key.index < 2904 := by
  cases key <;> decide

/-- The four live key fibres are singleton indices because the complete
source key list has no repetitions. -/
theorem base_key_inverse (state : Nat) (bound : state < 2904)
    (key : InstalledCbp.LiveKey) :
    Tile.Construction.Select.Select.BF.data.keyOf state = key.id ↔ state = key.index := by
  constructor
  · intro same
    have hs : state < Tile.Construction.Select.Select.BF.keyTable.length := by
      rw [keyTable_length]
      exact bound
    have hk : key.index < Tile.Construction.Select.Select.BF.keyTable.length := by
      rw [keyTable_length]
      exact liveIndex_lt key
    have getters := same.trans (base_key_point key).symm
    change Tile.Construction.Select.Select.BF.keyTable.getD state 0 =
      Tile.Construction.Select.Select.BF.keyTable.getD key.index 0 at getters
    apply (List.getElem?_inj hs keyTable_nodup).mp
    rw [List.getElem?_eq_getElem hs,List.getElem?_eq_getElem hk]
    apply congrArg some
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hs,
      List.getElem?_eq_getElem hk,Option.getD_some] using getters
  · intro same
    subst state
    exact base_key_point key

/-- The four station meanings are points of the original positive-q order,
transported by the existing source-name getter theorem. -/
theorem live_name_point (key : InstalledCbp.LiveKey) :
    InstalledCbp.name key.index = some key.name := by
  cases key
  all_goals rw [InstalledCbp.name,← Tile.Construction.Select.PrefixNames.fastName_eq]
  · exact Tile.Construction.Passes.Cbp.Residue.nameFromPositive_some
      Tile.Construction.Family.SelectSpelling.stationPositiveQOrder 2852 951 (by decide)
          (by decide +kernel)
  · exact Tile.Construction.Passes.Cbp.Residue.nameFromPositive_some
      Tile.Construction.Family.SelectSpelling.stationPositiveQOrder 2827 92 (by decide)
          (by decide +kernel)
  · exact Tile.Construction.Passes.Cbp.Residue.nameFromPositive_some
      Tile.Construction.Family.SelectSpelling.stationPositiveQOrder 141 1119 (by decide)
          (by decide +kernel)
  · exact Tile.Construction.Passes.Cbp.Residue.nameFromPositive_some
      Tile.Construction.Family.SelectSpelling.stationPositiveQOrder 503 1447 (by decide)
          (by decide +kernel)

/-- Existing source-name injectivity supplies every reverse name lookup. -/
theorem live_name_inverse (key : InstalledCbp.LiveKey) (state : Nat)
    (name_eq : InstalledCbp.name state = some key.name) : state = key.index :=
  Tile.Construction.Passes.Cbp.Residue.name_index_injective name_eq (live_name_point key)

/-- The physical key-name ABI starts with the four live strings. -/
theorem live_text_point (key : InstalledCbp.LiveKey) :
    Tile.Construction.Family.SelectSpelling.keyNames[key.id]? = some key.text := by
  cases key <;> decide +kernel

/-- Global key-name injectivity is already checked independently of the
numeric state key table. Only the four point names are specialized here. -/
theorem live_text_inverse (key : InstalledCbp.LiveKey) (index : Nat)
    (bound : index < Tile.Construction.Family.SelectSpelling.keyNames.size) :
    Tile.Construction.Family.SelectSpelling.keyNames[index]? = some key.text ↔ index = key.id := by
  constructor
  · intro name_eq
    have point := live_text_point key
    have hk := Tile.Construction.Passes.Cbp.Residue.array_some_lt
      Tile.Construction.Family.SelectSpelling.keyNames key.id key.text point
    rw [Array.getElem?_eq_getElem bound] at name_eq
    rw [Array.getElem?_eq_getElem hk] at point
    exact Tile.Construction.Select.SpellInj.key_inj index key.id bound hk
      (Option.some.inj (name_eq.trans point.symm))
  · intro same
    subst index
    exact live_text_point key

/-- Paper C4 on all eight actual installed station tables. The numeric
inverse comes from the source interval identity; names use the existing
independent source-spelling injectivity proofs. -/
theorem liveKeyTables : InstalledCbp.LiveKeyTables := by
  intro side odd
  refine ⟨installed_n side odd,?_,?_,installed_liveKeys side odd,?_,?_,?_⟩
  · rw [installed_keyTable,keyTable_length]
  · rw [installed_keyTable,installed_keyTable]
  · intro state bound key
    rw [installed_n side odd] at bound
    change (cbpData side odd).keyTable.getD state 0 = key.id ↔ state = key.index
    rw [installed_keyTable]
    exact base_key_inverse state bound key
  · intro key
    exact ⟨live_name_point key,fun state _ same => live_name_inverse key state same⟩
  · exact live_text_inverse

end Tile.Construction.Passes.Cbp.Keys

#check Tile.Construction.Passes.Cbp.Keys.keyTable_source_shape
#print axioms Tile.Construction.Passes.Cbp.Keys.keyTable_source_shape
#print axioms Tile.Construction.Passes.Cbp.Keys.keyTable_length
#print axioms Tile.Construction.Passes.Cbp.Keys.keyTable_nodup
#print axioms Tile.Construction.Passes.Cbp.Keys.installed_keyTable
#print axioms Tile.Construction.Passes.Cbp.Keys.installed_n
#print axioms Tile.Construction.Passes.Cbp.Keys.installed_liveKeys
#print axioms Tile.Construction.Passes.Cbp.Keys.base_key_point
#print axioms Tile.Construction.Passes.Cbp.Keys.base_key_inverse
#print axioms Tile.Construction.Passes.Cbp.Keys.live_name_point
#print axioms Tile.Construction.Passes.Cbp.Keys.live_name_inverse
#print axioms Tile.Construction.Passes.Cbp.Keys.live_text_point
#print axioms Tile.Construction.Passes.Cbp.Keys.live_text_inverse
#print axioms Tile.Construction.Passes.Cbp.Keys.liveKeyTables
#check Tile.Construction.Passes.Cbp.Keys.liveKeyTables
