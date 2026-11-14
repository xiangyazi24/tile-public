/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverBFGenerated
public import Tile.Section4.Round3.R5StarCbpResidue
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Tile.Section4.Round3.PassDriverRaceGenerated
import all Tile.Section4.Round3.PassDriverReturnGenerated
import all Tile.Section4.Round3.PassDriverTDNKGenerated
import all Tile.Section4.Round3.PassDriverTDNPieceGenerated
import all Tile.Section4.Round3.Q6serGenEven.Templates
import all Tile.Section4.Round3.SeedColumnsTdnGenerated
import all Tile.Section4.U4.FamilyOriginEProbeData
import all Tile.Section4.U4.FupSpellingData
import all Tile.Section4.U4.Q6EvenLabelData

@[expose] public section


/-! The original CBP key table, expressed by its source-semantic intervals.
The eight interruptions are the eight terminal receipts of the source
controller; the installed literal and every existing definition are retained.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarCbpKeys

open Tile.Section4.U4
open R5StarOutgoingSource (cbpData)
open R5StarStaticContracts
open PassDriverSelect (Data)

/-- Paper C4 (`docs/r5-m1m2-proof.md:51`): the original base key table has
four dormant header entries, nine consecutive dormant-key intervals, and
the eight source terminal overrides. This is a source-data identity, with
no case enumeration over installed states or replacement table.
-/
theorem keyTable_source_shape :
    PassDriverSelect.BF.keyTable =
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
theorem keyTable_length : PassDriverSelect.BF.keyTable.length = 2904 := by
  rw [keyTable_source_shape]
  simp only [List.length_append,List.length_range',List.length_cons,List.length_nil]

/-- The dormant intervals are disjoint, the terminal replacements are
distinct, and none of those replacements lies in a retained interval. -/
theorem keyTable_nodup : PassDriverSelect.BF.keyTable.Nodup := by
  rw [keyTable_source_shape]
  simp [List.nodup_append,List.nodup_range',List.mem_range']
  repeat' first | apply And.intro | intro
  all_goals omega

/-- Every installed parity retains the same numerical key table. The odd
elbow changes only station shapes and their geometric site index. -/
theorem installed_keyTable (side : Fin 4) (odd : Bool) :
    (cbpData side odd).keyTable = PassDriverSelect.BF.keyTable := by
  fin_cases side <;> cases odd <;> decide +kernel

theorem installed_n (side : Fin 4) (odd : Bool) :
    (cbpData side odd).n = 2904 := by
  fin_cases side <;> cases odd <;> rfl

theorem installed_liveKeys (side : Fin 4) (odd : Bool) :
    (cbpData side odd).liveKeys = [0,1,2,3] := by
  fin_cases side <;> cases odd <;> rfl

/-- Four fixed source points, through the already certified balanced getter.
The reverse direction below uses structural injectivity, not a state scan. -/
theorem base_key_point (key : InstalledCbp.LiveKey) :
    PassDriverSelect.BF.data.keyOf key.index = key.id := by
  have tree : SelectTraceTable.TreeOK PassDriverSelect.BF.data := by
    simpa [cbpData,FamilySelect.evenData] using R5StarCbpResidue.even_treeOK 0
  rw [← SelectTraceTable.keyT_eq PassDriverSelect.BF.data tree]
  cases key <;> decide +kernel

/-- The four live key fibres are singleton indices because the complete
source key list has no repetitions. -/
theorem base_key_inverse (state : Nat) (bound : state < 2904)
    (key : InstalledCbp.LiveKey) :
    PassDriverSelect.BF.data.keyOf state = key.id ↔ state = key.index := by
  constructor
  · intro same
    have hs : state < PassDriverSelect.BF.keyTable.length := by
      rw [keyTable_length]
      exact bound
    have hk : key.index < PassDriverSelect.BF.keyTable.length := by
      rw [keyTable_length]
      cases key <;> decide
    have getters := same.trans (base_key_point key).symm
    change PassDriverSelect.BF.keyTable.getD state 0 =
      PassDriverSelect.BF.keyTable.getD key.index 0 at getters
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
  all_goals rw [InstalledCbp.name,← SelectPrefixNames.fastName_eq]
  · exact R5StarCbpResidue.nameFromPositive_some
      FamilySelectSpelling.stationPositiveQOrder 2852 951 (by decide) (by decide +kernel)
  · exact R5StarCbpResidue.nameFromPositive_some
      FamilySelectSpelling.stationPositiveQOrder 2827 92 (by decide) (by decide +kernel)
  · exact R5StarCbpResidue.nameFromPositive_some
      FamilySelectSpelling.stationPositiveQOrder 141 1119 (by decide) (by decide +kernel)
  · exact R5StarCbpResidue.nameFromPositive_some
      FamilySelectSpelling.stationPositiveQOrder 503 1447 (by decide) (by decide +kernel)

/-- Existing source-name injectivity supplies every reverse name lookup. -/
theorem live_name_inverse (key : InstalledCbp.LiveKey) (state : Nat)
    (name_eq : InstalledCbp.name state = some key.name) : state = key.index :=
  R5StarCbpResidue.name_index_injective name_eq (live_name_point key)

/-- The physical key-name ABI starts with the four live strings. -/
theorem live_text_point (key : InstalledCbp.LiveKey) :
    FamilySelectSpelling.keyNames[key.id]? = some key.text := by
  cases key <;> decide +kernel

/-- Global key-name injectivity is already checked independently of the
numeric state key table. Only the four point names are specialized here. -/
theorem live_text_inverse (key : InstalledCbp.LiveKey) (index : Nat)
    (bound : index < FamilySelectSpelling.keyNames.size) :
    FamilySelectSpelling.keyNames[index]? = some key.text ↔ index = key.id := by
  constructor
  · intro name_eq
    have point := live_text_point key
    have hk := R5StarCbpResidue.array_some_lt
      FamilySelectSpelling.keyNames key.id key.text point
    rw [Array.getElem?_eq_getElem bound] at name_eq
    rw [Array.getElem?_eq_getElem hk] at point
    exact SelectSpellInj.key_inj index key.id bound hk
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

end Tile.Section4.Round3.R5StarCbpKeys

#check Tile.Section4.Round3.R5StarCbpKeys.keyTable_source_shape
#print axioms Tile.Section4.Round3.R5StarCbpKeys.keyTable_source_shape
#print axioms Tile.Section4.Round3.R5StarCbpKeys.keyTable_length
#print axioms Tile.Section4.Round3.R5StarCbpKeys.keyTable_nodup
#print axioms Tile.Section4.Round3.R5StarCbpKeys.installed_keyTable
#print axioms Tile.Section4.Round3.R5StarCbpKeys.installed_n
#print axioms Tile.Section4.Round3.R5StarCbpKeys.installed_liveKeys
#print axioms Tile.Section4.Round3.R5StarCbpKeys.base_key_point
#print axioms Tile.Section4.Round3.R5StarCbpKeys.base_key_inverse
#print axioms Tile.Section4.Round3.R5StarCbpKeys.live_name_point
#print axioms Tile.Section4.Round3.R5StarCbpKeys.live_name_inverse
#print axioms Tile.Section4.Round3.R5StarCbpKeys.live_text_point
#print axioms Tile.Section4.Round3.R5StarCbpKeys.live_text_inverse
#print axioms Tile.Section4.Round3.R5StarCbpKeys.liveKeyTables
#check Tile.Section4.Round3.R5StarCbpKeys.liveKeyTables
