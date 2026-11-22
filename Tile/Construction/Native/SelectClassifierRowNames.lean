/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Native.SelectClassifierSourceWrite
public import Tile.Construction.Select.Certificate
public import Tile.Construction.Select.BF0oCertificate
public import Tile.Construction.Select.BF1eCertificate
public import Tile.Construction.Select.BF1oCertificate
public import Tile.Construction.Select.BF2eCertificate
public import Tile.Construction.Select.BF2oCertificate
public import Tile.Construction.Select.BF3eCertificate
public import Tile.Construction.Select.BF3oCertificate
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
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

namespace Tile.Construction.Native.SelectClassifier
open Tile.Construction.Select.Select
open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

/-- Both state lookups of a numeric row use source CBP state grammar. -/
def RowNames (r : Row) : Prop :=
  ∃ s t : StateName,
    Tile.Construction.Family.SelectSpelling.stationNames[r.s]? = some s.text ∧
    Tile.Construction.Family.SelectSpelling.stationNames[r.t]? = some t.text

/-- The semantic array and its String image have the same indexed entries. -/
theorem stationNames_get? (i : Nat)
    (hi : i < Tile.Construction.Family.SelectSpelling.stationStateNames.size) :
    Tile.Construction.Family.SelectSpelling.stationNames[i]? =
      some (Tile.Construction.Family.SelectSpelling.stationStateNames[i].text) := by
  simp [Tile.Construction.Family.SelectSpelling.stationNames, hi]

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
    (selectData d odd).n ≤ Tile.Construction.Family.SelectSpelling.stationStateNames.size := by
  rw [Tile.Construction.Family.SelectSpelling.stationStateNames_size]
  fin_cases d <;> cases odd
  · exact Nat.le_of_eq (show BF.data.n = 2904 from rfl)
  · exact Nat.le_of_eq (show BF0o.data.n = 2904 from rfl)
  · exact Nat.le_of_eq (show BF1e.data.n = 2904 from rfl)
  · exact Nat.le_of_eq (show BF1o.data.n = 2904 from rfl)
  · exact Nat.le_of_eq (show BF2e.data.n = 2904 from rfl)
  · exact Nat.le_of_eq (show BF2o.data.n = 2904 from rfl)
  · exact Nat.le_of_eq (show BF3e.data.n = 2904 from rfl)
  · exact Nat.le_of_eq (show BF3o.data.n = 2904 from rfl)

/-- Every actual SELECT transition row has grammar-valid source and target
state-name lookups. Only the generic table bounds and array map are used. -/
theorem selectData_rowNames (d : Fin 4) (odd : Bool) (r : Row)
    (hr : r ∈ (selectData d odd).rows) : RowNames r := by
  have hrow := (Data.mem_rows (selectData d odd) r).mp hr
  have ht : r.t < (selectData d odd).n :=
    ((selectData_wf d odd).opts_prop r.s hrow.1 r.b).2.2 _ hrow.2
  have hs' : r.s < Tile.Construction.Family.SelectSpelling.stationStateNames.size :=
    lt_of_lt_of_le hrow.1 (selectData_n_le d odd)
  have ht' : r.t < Tile.Construction.Family.SelectSpelling.stationStateNames.size :=
    lt_of_lt_of_le ht (selectData_n_le d odd)
  exact ⟨Tile.Construction.Family.SelectSpelling.stationStateNames[r.s],
    Tile.Construction.Family.SelectSpelling.stationStateNames[r.t],
    stationNames_get? r.s hs', stationNames_get? r.t ht'⟩

end Tile.Construction.Native.SelectClassifier

#print axioms Tile.Construction.Native.SelectClassifier.stationNames_get?
#print axioms Tile.Construction.Native.SelectClassifier.selectData_rowNames
