/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Orientation.SelectKeyedContact

/-!
# Actual odd SELECT extras exclude nonlaunch keyed outputs

The complete installed extra list is the blank guard and the four semantic
heads. Their input is the odd reset-start spelling; their output is the odd
keyed tail-zero spelling. Constructor-prefix separation handles the input,
and the accepted Port inverse plus source geometry handles the output.

All four semantic heads and four side projections are retained. No original
station slot, elbow-created station tile, stock, catalogue or path-index
scan is used. -/
set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectOddExtras

open Tile.ATAM Tile.Geometry
open Tile.Checker.CBPDescriptor (Template)
open Tile.Construction.Select.StoreSpelling (NoB NoByte pos_append_left replace_one
  noStartIn_of_noByte' h0P0 hbP0 h0FUP hbFUP)
open Tile.Construction.Select.Select (PTile Label xm xp ym yp zm zp)
open Tile.Construction.Family.SelectKeyedRoute (Key Port Index spell stem keyName)
open Tile.Construction.Orientation.SelectExtras (keyCode)
open Tile.Construction.Orientation.SelectKeyedRoles (inputPort)
open Tile.Construction.Passes.Out.BtermLiftJ (inDir)

attribute [local irreducible] Tile.Construction.Select.Select.Data.stock
    Tile.Construction.Select.Select.Data.rows

/-- The actual odd heads use reset class 42, with the same semantic key
numbering as the installed even heads. -/
def sourceHead (key : Key) : PTile :=
  Tile.Construction.Select.Select.mk none none (some (42, [keyCode key])) none none
    (some (keyCode key, []))

def sourceBlank : PTile := Tile.Construction.Select.Select.mk none none none none none none

/-- Exact projection of the installed extras. The elbow transformation
leaves this field unchanged by definition. -/
theorem extras_eq (k : Fin 4) :
    (Tile.Construction.Family.Select.oddData k).extras =
      [sourceBlank, sourceHead .align, sourceHead .pace,
        sourceHead .fup, sourceHead .bterm] := by
  fin_cases k <;> rfl

theorem sourceBlank_face (e : Direction 3) : sourceBlank e = none := by
  simp [sourceBlank, Tile.Construction.Select.Select.mk]

theorem source_input (key : Key) :
    sourceHead key ym = some (42, [keyCode key]) := rfl

theorem source_output (key : Key) :
    sourceHead key zp = some (keyCode key, []) := rfl

theorem source_support (key : Key) (e : Direction 3)
    (hne : sourceHead key e ≠ none) : e = ym ∨ e = zp := by
  rcases e with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;>
    simp_all [sourceHead, Tile.Construction.Select.Select.mk, xm, xp, ym, yp, zm, zp]

/-- A nonblank actual extra is one of the four semantic head constructors;
no extra or physical alias is discarded from the membership hypothesis. -/
theorem source_coverage (k : Fin 4) (v : PTile)
    (hv : v ∈ (Tile.Construction.Family.Select.oddData k).extras)
    (e : Direction 3) (hne : v e ≠ none) :
    ∃ key : Key, v = sourceHead key := by
  rw [extras_eq] at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hne (sourceBlank_face e))
  · exact ⟨.align, rfl⟩
  · exact ⟨.pace, rfl⟩
  · exact ⟨.fup, rfl⟩
  · exact ⟨.bterm, rfl⟩

/-- Four exact tree lookups; no array is materialized to reach an entry. -/
private theorem output_template (key : Key) :
    Tile.Construction.Family.SelectSpelling.oddTemplates[keyCode key]? =
      some (0, false, "c43-r1-BF0" ++ (":edge[tail,o,0]#" ++ keyName key)) := by
  change (Tile.Construction.Family.SelectSpelling.oddTemplatesDescTree.render
      Template.render).toList.toArray[keyCode key]? = _
  rw [Tile.Checker.LocatedTree.array_lookup_eq]
  cases key <;> rfl

private theorem keyCode_lt (key : Key) :
    keyCode key < Tile.Construction.Family.SelectSpelling.keyNames.size := by
  rw [Tile.Construction.Select.StoreSpelling.keyNames_size]
  cases key <;> simp [keyCode]

private theorem keyName_get (key : Key)
    (h : keyCode key < Tile.Construction.Family.SelectSpelling.keyNames.size) :
    Tile.Construction.Family.SelectSpelling.keyNames[keyCode key]'h = keyName key := by
  cases key <;> rfl

/-- Reuse the existing key-name certificate at the four actual key indices. -/
private theorem key_name_facts (key : Key) :
    Tile.Construction.Select.SpellInj.NameP true (keyName key) := by
  have h := Tile.Construction.Select.SpellInj.key_nameP (keyCode key) (keyCode_lt key)
  rwa [keyName_get] at h

private theorem output_prefix_noB : NoB ":edge[tail,o,0]#" :=
  ⟨Tile.Construction.Select.SpellInj.noByte_of_bytesN (by rfl),
    Tile.Construction.Select.SpellInj.noByte_of_bytesN (by rfl),
    Tile.Construction.Select.SpellInj.noByte_of_bytesN (by rfl)⟩

/-- A terminal FUP key is shorter than FUP0; the other three key constructors
contain no F. This only distinguishes the four semantic key strings. -/
private theorem key_noOcc (key : Key) : Tile.Construction.Select.SpellInj.NoOcc (keyName key)
    "FUP0" := by
  cases key with
  | fup =>
      intro q _ hlen
      change q + 4 ≤ 3 at hlen
      omega
  | align | pace | bterm =>
      apply Tile.Construction.Select.SpellInj.noOcc_of_noStartIn
      apply noStartIn_of_noByte' 70 h0FUP hbFUP
      exact Tile.Construction.Select.SpellInj.noByte_of_bytesN (by rfl)

/-- Associate the existing side theorem at its fixed BF prefix before any
symbolic key or decimal text is exposed. -/
private theorem side_tail_source (k : Fin 4) (tail : String)
    (hpos : 0 < tail.utf8ByteSize) (hB : NoByte 66 tail)
    (hF : Tile.Construction.Select.SpellInj.NoOcc tail "FUP0") :
    Tile.Construction.Family.SelectSpelling.sideSpell k ("c43-r1-BF0" ++ tail) =
      "c43-r1-BF" ++ toString k.val ++ tail := by
  have hs := Tile.Construction.Select.SpellInj.side_tail k tail hpos hB hF
  have hprefix : "c43-r1-" ++ "BF" = "c43-r1-BF" := rfl
  simpa only [← String.append_assoc, hprefix] using hs

/-- The four actual low-class templates spell the odd tail-zero labels.
The native equation uses only its point lookup; side transport is structural. -/
theorem output_spelling (k : Fin 4) (key : Key) :
    Tile.Construction.Family.SelectSpelling.spell k (true, (keyCode key, [])) =
      spell k true key (.tailEdge 0) := by
  have ht := output_template key
  have hn : Tile.Construction.Family.SelectSpelling.nativeSpell? true (keyCode key, []) =
      some ("c43-r1-BF0" ++ (":edge[tail,o,0]#" ++ keyName key)) := by
    have ht' : (if true = true then Tile.Construction.Family.SelectSpelling.oddTemplates
        else Tile.Construction.Family.SelectSpelling.evenTemplates)[keyCode key]? =
          some (0, false, "c43-r1-BF0" ++ (":edge[tail,o,0]#" ++ keyName key)) := ht
    unfold Tile.Construction.Family.SelectSpelling.nativeSpell?
    generalize (if true = true then Tile.Construction.Family.SelectSpelling.oddTemplates
      else Tile.Construction.Family.SelectSpelling.evenTemplates) = T at ht' ⊢
    generalize (if true = true then Tile.Construction.Family.SelectSpelling.oddPrivate
      else Tile.Construction.Family.SelectSpelling.evenPrivate) = P
    dsimp only
    rw [ht'] <;> rfl
  have hs := side_tail_source k (":edge[tail,o,0]#" ++ keyName key)
    (pos_append_left _ (by change 0 < 16; omega))
    (output_prefix_noB.2.1.append (key_name_facts key).b66)
    (Tile.Construction.Select.SpellInj.noOcc_append
      (noStartIn_of_noByte' 70 h0FUP hbFUP output_prefix_noB.2.2) (key_noOcc key))
  change Tile.Construction.Family.SelectSpelling.sideSpell k
    ((Tile.Construction.Family.SelectSpelling.nativeSpell? true (keyCode key, [])).getD _) = _
  rw [hn, Option.getD_some]
  have hzero : toString (0 : Nat) = "0" := rfl
  have hstr : ∀ s : String, toString s = s := fun _ => rfl
  have hspell : "c43-r1-BF" ++ toString k.val ++
      (":edge[tail,o,0]#" ++ keyName key) = spell k true key (.tailEdge 0) := by
    apply String.toList_injective
    simp only [spell, stem, Tile.Construction.Family.SelectKeyedRoute.parityName,
      hzero, hstr, ↓reduceIte, String.toList_append, List.append_assoc] <;> rfl
  exact hs.trans hspell

private theorem string_toString (s : String) : toString s = s := rfl

end Tile.Construction.Orientation.SelectOddExtras
