/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Return.SourceDecomposition
public import Tile.Construction.Return.SourceLabel
public import Tile.Construction.Return.RetReplacePrefix

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Return.RetStripGrammar

open Tile.Construction.Return.RetReplacePrefix
open Tile.Construction.Return.Source



def centreStem : String := "c43-r1-R5-centre-port["

def Safe9 (s : String) : Prop :=
  9 ≤ s.toList.length ∧ s.toList.take 9 ≠ centreStem.toList.take 9

private theorem ret_prefix_safe : Safe9 "c43-r1-RET:" := by
  unfold Safe9
  decide +kernel

private theorem prb_raw_safe : Safe9 "c43-r1-PRB:win-climb[in]" := by
  unfold Safe9
  decide +kernel

private theorem prb_stripped_safe : Safe9 "c43-r1-win-climb[in]" := by
  unfold Safe9
  decide +kernel

private theorem ret_stripped_prefix_safe : Safe9 ("c43-r1-" ++ "ret[") := by
  change Safe9 "c43-r1-ret["
  unfold Safe9
  decide +kernel

private theorem noStartIn_retBody : NoStartIn "ret[" "c43-r1-RET:" := by
  intro q hq
  have hsize : "ret[".utf8ByteSize = 4 := by decide +kernel
  have hq' : q < 4 := by rw [← hsize]; simpa [NoStartIn] using hq
  interval_cases q <;>
    exact ⟨0, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem noStartIn_seedLink : NoStartIn "seed-link" "c43-r1-RET:" := by
  intro q hq
  have hsize : "seed-link".utf8ByteSize = 9 := by decide +kernel
  have hq' : q < 9 := by rw [← hsize]; simpa [NoStartIn] using hq
  interval_cases q <;>
    exact ⟨0, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem seed_stripped_prefix_safe : Safe9 ("c43-r1-" ++ "seed-link") := by
  change Safe9 "c43-r1-seed-link"
  unfold Safe9
  decide +kernel

private theorem take9_append (p tail : String) (hp : 9 ≤ p.toList.length) :
    (p ++ tail).toList.take 9 = p.toList.take 9 := by
  rw [String.toList_append, List.take_append,
    show 9 - p.toList.length = 0 by omega, List.take_zero, List.append_nil]

private theorem safe9_append {p : String} (hp : Safe9 p) (tail : String) :
    Safe9 (p ++ tail) := by
  obtain ⟨hlen, hne⟩ := hp
  refine ⟨?_, ?_⟩
  · simp only [String.toList_append, List.length_append]
    omega
  · rw [take9_append p tail hlen]
    exact hne

private theorem ret_ne_prb (tail : String) :
    "c43-r1-RET:" ++ tail ≠ "c43-r1-PRB:win-climb[in]" := by
  intro he
  have hh := congrArg (fun s : String => s.toList.take 9) he
  rw [take9_append "c43-r1-RET:" tail (by decide +kernel)] at hh
  exact (by decide +kernel :
    ("c43-r1-RET:" : String).toList.take 9 ≠
      ("c43-r1-PRB:win-climb[in]" : String).toList.take 9) hh

private theorem strip_ret_keep (p tail : String)
    (hn : NoStartIn p "c43-r1-RET:") :
    ∃ rest, Tile.Construction.Return.SourceDecomposition.stripDriver
        ("c43-r1-RET:" ++ (p ++ tail)) =
      "c43-r1-" ++ (p ++ rest) := by
  unfold Tile.Construction.Return.SourceDecomposition.stripDriver
  rw [if_neg (ret_ne_prb (p ++ tail))]
  exact replace_hit_keep "c43-r1-RET:" p tail "c43-r1-" (by decide +kernel) hn

private theorem strip_ret_safe (p tail : String)
    (hn : NoStartIn p "c43-r1-RET:") (hs : Safe9 ("c43-r1-" ++ p)) :
    Safe9 (Tile.Construction.Return.SourceDecomposition.stripDriver
        ("c43-r1-RET:" ++ (p ++ tail))) := by
  obtain ⟨rest, hr⟩ := strip_ret_keep p tail hn
  rw [hr, ← String.append_assoc]
  exact safe9_append hs rest

/-- Every raw spelling is safe. Only the non-centre constructors are
claimed safe after the actual committed `stripDriver` operation. -/
theorem source_safe (a : Tile.Construction.Return.Source.SourceLabel) :
    Safe9 (Tile.Construction.Return.Source.SourceLabel.spell a) ∧
      (a ≠ .centre → Safe9 (Tile.Construction.Return.SourceDecomposition.stripDriver
        (Tile.Construction.Return.Source.SourceLabel.spell a))) := by
  cases a with
  | prbClimb =>
    refine ⟨prb_raw_safe, ?_⟩
    intro _
    change Safe9 (Tile.Construction.Return.SourceDecomposition.stripDriver
        "c43-r1-PRB:win-climb[in]")
    simp [Tile.Construction.Return.SourceDecomposition.stripDriver]
    exact prb_stripped_safe
  | retWire body =>
    refine ⟨?_, fun _ => ?_⟩
    · exact safe9_append ret_prefix_safe ("ret[" ++ (body ++ "]"))
    · exact strip_ret_safe "ret[" (body ++ "]") noStartIn_retBody ret_stripped_prefix_safe
  | seedLink =>
    refine ⟨?_, fun _ => ?_⟩
    · exact safe9_append ret_prefix_safe ("seed-link" ++ "")
    · exact strip_ret_safe "seed-link" "" noStartIn_seedLink seed_stripped_prefix_safe
  | centre =>
    refine ⟨?_, ?_⟩
    · exact safe9_append ret_prefix_safe
        ("R5-centre-port[" ++ "]")
    · intro h
      exact False.elim (h rfl)

/-- The generated index decoder is tied to the four-way grammar. Its sole
exception is exactly the centre index, whose stripped spelling has the
centre stem. -/
theorem labelName_safe (i : Fin 290) :
    Safe9 (Tile.Construction.Return.RoleData.labelName i) ∧
      (i.val ≠ 1 → Safe9
        (Tile.Construction.Return.SourceDecomposition.stripDriver
            (Tile.Construction.Return.RoleData.labelName i))) := by
  have hs := source_safe (Tile.Construction.Return.RoleData.decode i)
  refine ⟨?_, ?_⟩
  · simpa [Tile.Construction.Return.RoleData.labelName] using hs.1
  · intro hi
    have hnotCentre : Tile.Construction.Return.RoleData.decode i ≠ SourceLabel.centre := by
      intro hc
      have hindex := (Tile.Construction.Return.RoleData.decode_eq_centre_iff i).mp hc
      apply hi
      simpa [Tile.Construction.Return.RoleData.centreIndex] using congrArg Fin.val hindex
    simpa [Tile.Construction.Return.RoleData.labelName] using hs.2 hnotCentre

#print axioms source_safe

end Tile.Construction.Return.RetStripGrammar
