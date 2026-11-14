/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5NativeSelectClassifierSourceWrite
public import Tile.Section4.Round3.PassDriverBFCertificate
public import Tile.Section4.Round3.PassDriverBF0oCertificate
public import Tile.Section4.Round3.PassDriverBF1eCertificate
public import Tile.Section4.Round3.PassDriverBF1oCertificate
public import Tile.Section4.Round3.PassDriverBF2eCertificate
public import Tile.Section4.Round3.PassDriverBF2oCertificate
public import Tile.Section4.Round3.PassDriverBF3eCertificate
public import Tile.Section4.Round3.PassDriverBF3oCertificate
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Init.Prelude
import all Init.Core

@[expose] public section


/-!
# Semantic state names for every source SELECT row

The generated station names are the image of semantic StateName constructors.
The data certificates bound both state indices of each actual row, so source
spelling succeeds without inspecting the generated row list.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5NativeSelectClassifier
open Tile.Section4.Round3.PassDriverSelect
open Tile.Section4.Round3.R5CommonSelectSourceDecoder (StateName)
open Tile.Section4.U4

/-- Both state lookups of a numeric row use source CBP state grammar. -/
def RowNames (r : Row) : Prop :=
  ∃ s t : StateName,
    FamilySelectSpelling.stationNames[r.s]? = some s.text ∧
    FamilySelectSpelling.stationNames[r.t]? = some t.text

/-- The semantic array and its String image have the same indexed entries. -/
theorem stationNames_get? (i : Nat) (hi : i < FamilySelectSpelling.stationStateNames.size) :
    FamilySelectSpelling.stationNames[i]? =
      some (FamilySelectSpelling.stationStateNames[i].text) := by
  simp [FamilySelectSpelling.stationNames, hi]

/-- Every SELECT data set has a well-formed transition table. -/
private theorem selectData_wf (d : Fin 4) (odd : Bool) : (selectData d odd).WF := by
  fin_cases d <;> cases odd
  · exact BF.data_wf
  · exact BF0o.data_wf
  · exact BF1e.data_wf
  · exact BF1o.data_wf
  · exact BF2e.data_wf
  · exact BF2o.data_wf
  · exact BF3e.data_wf
  · exact BF3o.data_wf

/-- The eight numeric machines index only the generated semantic state array. -/
private theorem selectData_n_le (d : Fin 4) (odd : Bool) :
    (selectData d odd).n ≤ FamilySelectSpelling.stationStateNames.size := by
  rw [FamilySelectSpelling.stationStateNames_size]
  fin_cases d <;> cases odd <;> decide +kernel

/-- Every actual SELECT transition row has grammar-valid source and target
state-name lookups. Only the generic table bounds and array map are used. -/
theorem selectData_rowNames (d : Fin 4) (odd : Bool) (r : Row)
    (hr : r ∈ (selectData d odd).rows) : RowNames r := by
  have hrow := (Data.mem_rows (selectData d odd) r).mp hr
  have ht : r.t < (selectData d odd).n :=
    ((selectData_wf d odd).opts_prop r.s hrow.1 r.b).2.2 _ hrow.2
  have hs' : r.s < FamilySelectSpelling.stationStateNames.size :=
    lt_of_lt_of_le hrow.1 (selectData_n_le d odd)
  have ht' : r.t < FamilySelectSpelling.stationStateNames.size :=
    lt_of_lt_of_le ht (selectData_n_le d odd)
  exact ⟨FamilySelectSpelling.stationStateNames[r.s],
    FamilySelectSpelling.stationStateNames[r.t],
    stationNames_get? r.s hs', stationNames_get? r.t ht'⟩

end Tile.Section4.Round3.R5NativeSelectClassifier

#print axioms Tile.Section4.Round3.R5NativeSelectClassifier.stationNames_get?
#print axioms Tile.Section4.Round3.R5NativeSelectClassifier.selectData_rowNames
