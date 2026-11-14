/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.OwnedFamHeads
import Tile.Section4.Round3.P5CensusSeamTransfer
import Tile.Section4.Round3.R5RetReplacePrefix

/-!
# Stem grammars of RET and RET_SIDE (owned law, group A)

Every RET label is the spelling of a `ReturnSource.SourceLabel` (`ReturnRoleData.decode`): the
PRB climb literal, a `c43-r1-RET:ret[…]` wire, the seed link or the centre port; the repaired
half strips the driver tag (`ReturnStructural.stripDriver`) and appends `#side0`, and RET_SIDE
renames that tag.  The stems are read off the four semantic constructors
(`source_stem`); the 290-entry decoder is never enumerated.  This is the stem port of
`P5CensusRet.source_good`.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.OwnedFamRet

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.U4.R5Inventory
open Tile.Section4.Round3.R5SeedRootedNative
open Tile.Section4.Round3.OwnedCore
open Tile.Section4.Round3.OwnedFamHeads

/-- Stems of the stripped (driver-free) RET labels. -/
def strippedStems : List String :=
  ["c43-r1-win-climb[in]", "c43-r1-ret[", "c43-r1-seed-link", "c43-r1-R5-centre-port["]

/-- Stems of all RET labels: the two raw driver stems, then the stripped ones. -/
def retStems : List String :=
  "c43-r1-PRB:win-climb[in]" :: "c43-r1-RET:" :: strippedStems

theorem stripped_sub : ∀ p ∈ strippedStems, p ∈ retStems :=
  fun _ hp => List.Mem.tail _ (List.Mem.tail _ hp)

/-- No stripped stem contains a start of the side tag `#side0`. -/
theorem stripped_noStart : ∀ p ∈ strippedStems, NoStartIn p "#side0" := by decide +kernel

/-- The side rename keeps a stripped stem. -/
theorem stemIn_side {l : String} (h : StemIn strippedStems l) (side : Fin 4) :
    StemIn strippedStems (ReturnSideStructural.sideLabel side l) := by
  obtain ⟨a, ha, b, rfl⟩ := h
  obtain ⟨tail, ht⟩ := replace_keep a b "#side0" ("#side" ++ toString side.val)
    (by decide) (stripped_noStart a ha)
  exact ⟨a, ha, tail, ht⟩

theorem ret_ne_prb (tail : String) :
    "c43-r1-RET:" ++ tail ≠ "c43-r1-PRB:win-climb[in]" := by
  exact P5StringPrefix.append_ne_of_take_closed _ _ _ 9
    (by decide) (by decide) (by decide)

theorem strip_keep (head tail : String)
    (hn : R5RetReplacePrefix.NoStartIn head "c43-r1-RET:") :
    ∃ rest, ReturnStructural.stripDriver ("c43-r1-RET:" ++ (head ++ tail)) =
      ("c43-r1-" ++ head) ++ rest := by
  unfold ReturnStructural.stripDriver
  rw [if_neg (ret_ne_prb _)]
  obtain ⟨rest, hr⟩ := R5RetReplacePrefix.replace_hit_keep
    "c43-r1-RET:" head tail "c43-r1-" (by decide) hn
  exact ⟨rest, by simpa only [String.append_assoc] using hr⟩

theorem noStart_ret : R5RetReplacePrefix.NoStartIn "ret[" "c43-r1-RET:" := by
  intro q hq
  have hsize : "ret[".utf8ByteSize = 4 := by decide +kernel
  have hq' : q < 4 := by rw [← hsize]; exact hq
  interval_cases q <;> exact ⟨0, by decide, by decide, by decide⟩

theorem noStart_seed : R5RetReplacePrefix.NoStartIn "seed-link" "c43-r1-RET:" := by
  intro q hq
  have hsize : "seed-link".utf8ByteSize = 9 := by decide +kernel
  have hq' : q < 9 := by rw [← hsize]; exact hq
  interval_cases q <;> exact ⟨0, by decide, by decide, by decide⟩

theorem noStart_centre :
    R5RetReplacePrefix.NoStartIn "R5-centre-port[" "c43-r1-RET:" := by
  intro q hq
  have hsize : "R5-centre-port[".utf8ByteSize = 15 := by decide +kernel
  have hq' : q < 15 := by rw [← hsize]; exact hq
  interval_cases q <;>
    first | exact ⟨0, by decide, by decide, by decide⟩
          | exact ⟨1, by decide, by decide, by decide⟩

/-- **The RET source grammar**: the raw spelling and its stripped form, by semantic
constructor. -/
theorem source_stem (a : ReturnSource.SourceLabel) :
    StemIn retStems a.spell ∧ StemIn strippedStems (ReturnStructural.stripDriver a.spell) := by
  cases a with
  | prbClimb =>
    constructor
    · exact stemIn_head "" (String.append_empty).symm
    · change StemIn _ (ReturnStructural.stripDriver "c43-r1-PRB:win-climb[in]")
      simp only [ReturnStructural.stripDriver, if_true]
      exact stemIn_head "" (String.append_empty).symm
  | retWire body =>
    constructor
    · exact stemIn_tail (stemIn_head ("ret[" ++ (body ++ "]")) rfl)
    · obtain ⟨tail, ht⟩ := strip_keep "ret[" (body ++ "]") noStart_ret
      have e : ("c43-r1-" ++ "ret[" : String) = "c43-r1-ret[" := by decide +kernel
      rw [e] at ht
      exact stemIn_tail (stemIn_head tail ht)
  | seedLink =>
    have hlit : "c43-r1-RET:" ++ "seed-link" = "c43-r1-RET:seed-link" := by decide +kernel
    constructor
    · exact stemIn_tail (stemIn_head "seed-link" hlit.symm)
    · obtain ⟨tail, ht⟩ := strip_keep "seed-link" "" noStart_seed
      have e : ("c43-r1-" ++ "seed-link" : String) = "c43-r1-seed-link" := by decide +kernel
      rw [String.append_empty, hlit, e] at ht
      exact stemIn_tail (stemIn_tail (stemIn_head tail ht))
  | centre =>
    have hlit : "c43-r1-RET:" ++ "R5-centre-port[]" = "c43-r1-RET:R5-centre-port[]" := by
      decide +kernel
    have hlit2 : ("R5-centre-port[" ++ "]" : String) = "R5-centre-port[]" := by decide +kernel
    constructor
    · exact stemIn_tail (stemIn_head "R5-centre-port[]" hlit.symm)
    · obtain ⟨tail, ht⟩ := strip_keep "R5-centre-port[" "]" noStart_centre
      have e : ("c43-r1-" ++ "R5-centre-port[" : String) = "c43-r1-R5-centre-port[" := by
        decide +kernel
      rw [hlit2, hlit, e] at ht
      exact stemIn_tail (stemIn_tail (stemIn_tail (stemIn_head tail ht)))

theorem label_stem (k : Fin 290) :
    StemIn retStems (ReturnRoleData.labelName k) ∧
    StemIn strippedStems (ReturnStructural.stripDriver (ReturnRoleData.labelName k)) :=
  source_stem (ReturnRoleData.decode k)

theorem repair_stem (i : ReturnStructural.repair194.Index) (e : Direction 3)
    (l : String) (h : ReturnStructural.repair194.gen i e = some l) :
    StemIn strippedStems l := by
  obtain ⟨k, rfl⟩ := repair194_exists_k i e l h
  exact StemIn.append (label_stem k).2 "#side0"

theorem base_stem (i : ReturnStructural.base.Index) (e : Direction 3)
    (l : String) (h : ReturnStructural.base.gen i e = some l) : StemIn retStems l := by
  cases i with
  | inl i =>
    change (ReturnStructural.nativeTyped.gen i e).map ReturnStructural.sourceName = some l at h
    obtain ⟨k, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact (label_stem k).1
  | inr i => exact (repair_stem i e l h).mono stripped_sub

theorem side_stem (side : Fin 4) (i : (ReturnSideStructural.sideBase side).Index)
    (e : Direction 3) (l : String)
    (h : (ReturnSideStructural.sideBase side).gen i e = some l) :
    StemIn strippedStems l := by
  change (ReturnStructural.repair194.gen i _).map (ReturnSideStructural.sideLabel side) =
    some l at h
  obtain ⟨raw, hraw, rfl⟩ := Option.map_eq_some_iff.mp h
  exact stemIn_side (repair_stem i _ raw hraw) side

/-- **RET**: every face label has a stem of `retStems`. -/
theorem ret_grammar (j : Fin 4) : StemGrammar retStems (Inv.family (.ret j)) := by
  apply stemGrammar_of_gen
  intro i e l h
  change FrozenFrames.tile j (ReturnStructural.base.gen i) e = some l at h
  exact stemGrammar_frozen (F := ReturnStructural.base) j base_stem i e l h

/-- **RET_SIDE**: every face label has a stripped stem. -/
theorem retSide_grammar (s : Fin 3) (j : Fin 4) :
    StemGrammar strippedStems (Inv.family (.retSide s j)) := by
  apply stemGrammar_of_gen
  intro i e l h
  change FrozenFrames.tile j
    ((ReturnSideStructural.sideBase (ReturnSideStructural.sideOfId s)).gen i) e = some l at h
  exact stemGrammar_frozen (F := ReturnSideStructural.sideBase (ReturnSideStructural.sideOfId s))
    j (side_stem _) i e l h

theorem ret_sep_odd : ∀ p ∈ retStems, Sep p HOdd := by decide
theorem retSide_sep_odd : ∀ p ∈ strippedStems, Sep p HOdd :=
  fun p hp => ret_sep_odd p (stripped_sub p hp)

end Tile.Section4.Round3.OwnedFamRet

#print axioms Tile.Section4.Round3.OwnedFamRet.source_stem
#print axioms Tile.Section4.Round3.OwnedFamRet.ret_grammar
#print axioms Tile.Section4.Round3.OwnedFamRet.retSide_grammar
#print axioms Tile.Section4.Round3.OwnedFamRet.ret_sep_odd
