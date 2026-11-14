/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.P5ApexWriteSeparation
import Tile.Section4.Round3.NativeOutGenerators
import Tile.Section4.Round3.R5DispEnvTail
import Tile.Section4.Round3.R5OutHaltCensus
import Tile.Section4.Round3.R5NativeDispData
import Tile.Section4.Round3.R5NativeDispDataPB
import Tile.Section4.Round3.R5SelectTraceProved

set_option autoImplicit false

namespace Tile.Section4.Round3.OddPaintBoundary

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.ATAM.R5Service (Macro)
open Tile.Section4.U4
open Tile.Section4.Round3.PassDriverSelect
open Tile.Section4.Round3.R5ChainLiftOutBox
  (bfData outTables outTables_data)

noncomputable section

/-- The the source analysis choice-metadata repair of the elbowed source data. -/
def repairChoice (D : Data) : Data :=
  { D.elbow with
    choiceKind := fun b bp =>
      if b then D.choiceKind b bp
      else CBPElbow.saKind (D.choiceKind b bp) }

def correctedOddData (side : Fin 4) : Data :=
  repairChoice (FamilySelect.oddData side)

/-- The repair changes no tile of the elbowed stock. -/
theorem corrected_stock (side : Fin 4) :
    (correctedOddData side).stock =
      (FamilySelect.oddData side).elbow.stock := rfl

/-- Two scalar observations; this does not enumerate physical stock. -/
def choiceProbe (D : Data) : ℕ × Bool :=
  (D.nClasses, (D.choiceKind false false).fzp.isSome)

theorem corrected_probe (side : Fin 4) :
    choiceProbe (correctedOddData side) = (310, true) := by
  fin_cases side <;> rfl

/-- Every data record admitted by the current whitelist has a different probe. -/
theorem listed_probe (D : Data) (hD : D ∈ bfData) :
    (choiceProbe D).1 = 288 ∨ choiceProbe D = (310, false) := by
  simp only [bfData, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem corrected_not_listed (side : Fin 4) :
    correctedOddData side ∉ bfData := by
  intro h
  rcases listed_probe _ h with h | h
  · rw [corrected_probe] at h
    norm_num at h
  · rw [corrected_probe] at h
    have hb : true = false := congrArg Prod.snd h
    cases hb

/-- A currently admitted OUT table cannot carry the repaired odd data. -/
theorem table_data_ne_corrected
    (T : BFOutTable) (hT : T ∈ outTables) (side : Fin 4) :
    T.base.data ≠ correctedOddData side := by
  intro heq
  have hm := outTables_data T hT
  rw [heq] at hm
  exact corrected_not_listed side hm

end
end Tile.Section4.Round3.OddPaintBoundary

#print axioms Tile.Section4.Round3.OddPaintBoundary.corrected_stock
#print axioms Tile.Section4.Round3.OddPaintBoundary.corrected_probe
#print axioms Tile.Section4.Round3.OddPaintBoundary.listed_probe
#print axioms Tile.Section4.Round3.OddPaintBoundary.corrected_not_listed
#print axioms Tile.Section4.Round3.OddPaintBoundary.table_data_ne_corrected