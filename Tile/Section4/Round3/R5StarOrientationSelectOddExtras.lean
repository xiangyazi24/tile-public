/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarOrientationSelectKeyedContact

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

namespace Tile.Section4.Round3.R5StarOrientationSelectOddExtras

open Tile.ATAM Tile.Geometry
open Tile.Section4.U4
open Tile.Checker.CBPDescriptor (Template)
open SelectStoreSpelling (NoB NoByte pos_append_left replace_one
  noStartIn_of_noByte' h0P0 hbP0 h0FUP hbFUP)
open PassDriverSelect (PTile Label xm xp ym yp zm zp)
open FamilySelectKeyedRouteStructural (Key Port Index spell stem keyName)
open R5StarOrientationSelectExtras (keyCode)
open R5StarOrientationSelectKeyedRoles (inputPort)
open R5OutBtermLiftJ (inDir)

attribute [local irreducible] PassDriverSelect.Data.stock PassDriverSelect.Data.rows

/-- The actual odd heads use reset class 42, with the same semantic key
numbering as the installed even heads. -/
def sourceHead (key : Key) : PTile :=
  PassDriverSelect.mk none none (some (42, [keyCode key])) none none
    (some (keyCode key, []))

def sourceBlank : PTile := PassDriverSelect.mk none none none none none none

/-- Exact projection of the installed extras. The elbow transformation
leaves this field unchanged by definition. -/
theorem extras_eq (k : Fin 4) :
    (FamilySelect.oddData k).extras =
      [sourceBlank, sourceHead .align, sourceHead .pace,
        sourceHead .fup, sourceHead .bterm] := by
  fin_cases k <;> rfl

theorem sourceBlank_face (e : Direction 3) : sourceBlank e = none := by
  simp [sourceBlank, PassDriverSelect.mk]

theorem source_input (key : Key) :
    sourceHead key ym = some (42, [keyCode key]) := rfl

theorem source_output (key : Key) :
    sourceHead key zp = some (keyCode key, []) := rfl

theorem source_support (key : Key) (e : Direction 3)
    (hne : sourceHead key e ≠ none) : e = ym ∨ e = zp := by
  rcases e with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;>
    simp_all [sourceHead, PassDriverSelect.mk, xm, xp, ym, yp, zm, zp]

/-- A nonblank actual extra is one of the four semantic head constructors;
no extra or physical alias is discarded from the membership hypothesis. -/
theorem source_coverage (k : Fin 4) (v : PTile)
    (hv : v ∈ (FamilySelect.oddData k).extras)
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

/-- One exact tree lookup at the actual head-input class. -/
private theorem input_template :
    FamilySelectSpelling.oddTemplates[42]? =
      some (1, true, ("c43-r1-BF0" ++ ":reset-start[o,") ++ ("{0}" ++ "]")) := by
  change (FamilySelectSpelling.oddTemplatesDescTree.render Template.render).toList.toArray[42]? = _
  rw [Tile.Checker.LocatedTree.array_lookup_eq] <;> rfl

/-- Four exact tree lookups; no array is materialized to reach an entry. -/
private theorem output_template (key : Key) :
    FamilySelectSpelling.oddTemplates[keyCode key]? =
      some (0, false, "c43-r1-BF0" ++ (":edge[tail,o,0]#" ++ keyName key)) := by
  change (FamilySelectSpelling.oddTemplatesDescTree.render Template.render).toList.toArray[keyCode key]? = _
  rw [Tile.Checker.LocatedTree.array_lookup_eq]
  cases key <;> rfl

private theorem keyCode_lt (key : Key) :
    keyCode key < FamilySelectSpelling.keyNames.size := by
  rw [SelectStoreSpelling.keyNames_size]
  cases key <;> simp [keyCode]

private theorem keyName_get (key : Key)
    (h : keyCode key < FamilySelectSpelling.keyNames.size) :
    FamilySelectSpelling.keyNames[keyCode key]'h = keyName key := by
  cases key <;> rfl

/-- Reuse the existing key-name certificate at the four actual key indices. -/
private theorem key_name_facts (key : Key) :
    SelectSpellInj.NameP true (keyName key) := by
  have h := SelectSpellInj.key_nameP (keyCode key) (keyCode_lt key)
  rwa [keyName_get] at h

/-- Literal grammar bytes only; no source collection is tested. -/
private theorem input_prefix_noB : NoB ":reset-start[o," :=
  ⟨SelectSpellInj.noByte_of_bytesN (by rfl),
    SelectSpellInj.noByte_of_bytesN (by rfl),
    SelectSpellInj.noByte_of_bytesN (by rfl)⟩

private theorem output_prefix_noB : NoB ":edge[tail,o,0]#" :=
  ⟨SelectSpellInj.noByte_of_bytesN (by rfl),
    SelectSpellInj.noByte_of_bytesN (by rfl),
    SelectSpellInj.noByte_of_bytesN (by rfl)⟩

private theorem close_noB : NoB "]" :=
  ⟨SelectSpellInj.noByte_of_bytesN (by rfl),
    SelectSpellInj.noByte_of_bytesN (by rfl),
    SelectSpellInj.noByte_of_bytesN (by rfl)⟩

/-- A terminal FUP key is shorter than FUP0; the other three key constructors
contain no F. This only distinguishes the four semantic key strings. -/
private theorem key_noOcc (key : Key) : SelectSpellInj.NoOcc (keyName key) "FUP0" := by
  cases key with
  | fup =>
      intro q _ hlen
      change q + 4 ≤ 3 at hlen
      omega
  | align | pace | bterm =>
      apply SelectSpellInj.noOcc_of_noStartIn
      apply noStartIn_of_noByte' 70 h0FUP hbFUP
      exact SelectSpellInj.noByte_of_bytesN (by rfl)

/-- Associate the existing side theorem at its fixed BF prefix before any
symbolic key or decimal text is exposed. -/
private theorem side_tail_source (k : Fin 4) (tail : String)
    (hpos : 0 < tail.utf8ByteSize) (hB : NoByte 66 tail)
    (hF : SelectSpellInj.NoOcc tail "FUP0") :
    FamilySelectSpelling.sideSpell k ("c43-r1-BF0" ++ tail) =
      "c43-r1-BF" ++ toString k.val ++ tail := by
  have hs := SelectSpellInj.side_tail k tail hpos hB hF
  have hprefix : "c43-r1-" ++ "BF" = "c43-r1-BF" := rfl
  simpa only [← String.append_assoc, hprefix] using hs

/-- The actual class-42 spelling, with template, parameter replacement and
side replacement separated. String.replace is never reduced directly. -/
theorem input_spelling (k : Fin 4) (key : Key) :
    FamilySelectSpelling.spell k (true, (42, [keyCode key])) =
      "c43-r1-BF" ++ toString k.val ++ ":reset-start[o," ++ keyName key ++ "]" := by
  have hn := SelectStoreSpelling.nativeSpell_one_key true 42 (keyCode key)
    (("c43-r1-BF0" ++ ":reset-start[o,") ++ ("{0}" ++ "]"))
    (by simpa only [↓reduceIte] using input_template) (keyCode_lt key)
  rw [keyName_get] at hn
  have hA : NoByte 123 ("c43-r1-BF0" ++ ":reset-start[o,") :=
    (SelectSpellInj.noByte_of_bytesN (b := 123) (x := "c43-r1-BF0")
      (by rfl)).append input_prefix_noB.1
  have hr := replace_one ("c43-r1-BF0" ++ ":reset-start[o,") "{0}" "]"
    (keyName key) (by intro h; have hc := congrArg String.toList h; cases hc)
    (pos_append_left _ (by change 0 < 10; omega)) (by change 0 < 1; omega)
    (noStartIn_of_noByte' 123 h0P0 hbP0 hA)
    (noStartIn_of_noByte' 123 h0P0 hbP0 close_noB.1)
  rw [hr] at hn
  have hkey := key_name_facts key
  have hs := side_tail_source k (":reset-start[o," ++ (keyName key ++ "]"))
    (pos_append_left _ (by change 0 < 15; omega))
    (input_prefix_noB.2.1.append (hkey.b66.append close_noB.2.1))
    (SelectSpellInj.noOcc_of_noStartIn
      (SelectSpellInj.noStartIn_append_both
        (noStartIn_of_noByte' 70 h0FUP hbFUP input_prefix_noB.2.2) (hkey.fup rfl)))
  change FamilySelectSpelling.sideSpell k
    ((FamilySelectSpelling.nativeSpell? true (42, [keyCode key])).getD _) = _
  rw [hn, Option.getD_some]
  simpa only [String.append_assoc] using hs

/-- The four actual low-class templates spell the odd tail-zero labels.
The native equation uses only its point lookup; side transport is structural. -/
theorem output_spelling (k : Fin 4) (key : Key) :
    FamilySelectSpelling.spell k (true, (keyCode key, [])) =
      spell k true key (.tailEdge 0) := by
  have ht := output_template key
  have hn : FamilySelectSpelling.nativeSpell? true (keyCode key, []) =
      some ("c43-r1-BF0" ++ (":edge[tail,o,0]#" ++ keyName key)) := by
    have ht' : (if true = true then FamilySelectSpelling.oddTemplates
        else FamilySelectSpelling.evenTemplates)[keyCode key]? =
          some (0, false, "c43-r1-BF0" ++ (":edge[tail,o,0]#" ++ keyName key)) := ht
    unfold FamilySelectSpelling.nativeSpell?
    generalize (if true = true then FamilySelectSpelling.oddTemplates
      else FamilySelectSpelling.evenTemplates) = T at ht' ⊢
    generalize (if true = true then FamilySelectSpelling.oddPrivate
      else FamilySelectSpelling.evenPrivate) = P
    dsimp only
    rw [ht'] <;> rfl
  have hs := side_tail_source k (":edge[tail,o,0]#" ++ keyName key)
    (pos_append_left _ (by change 0 < 16; omega))
    (output_prefix_noB.2.1.append (key_name_facts key).b66)
    (SelectSpellInj.noOcc_append
      (noStartIn_of_noByte' 70 h0FUP hbFUP output_prefix_noB.2.2) (key_noOcc key))
  change FamilySelectSpelling.sideSpell k
    ((FamilySelectSpelling.nativeSpell? true (keyCode key, [])).getD _) = _
  rw [hn, Option.getD_some]
  have hzero : toString (0 : Nat) = "0" := rfl
  have hstr : ∀ s : String, toString s = s := fun _ => rfl
  have hspell : "c43-r1-BF" ++ toString k.val ++
      (":edge[tail,o,0]#" ++ keyName key) = spell k true key (.tailEdge 0) := by
    apply String.toList_injective
    simp only [spell, stem, FamilySelectKeyedRouteStructural.parityName,
      hzero, hstr, ↓reduceIte, String.toList_append, List.append_assoc] <;> rfl
  exact hs.trans hspell

private theorem string_toString (s : String) : toString s = s := rfl

/-- The exact nonlaunch character equation already used by the accepted
Port inverse; its common prefix stays separate from the symbolic stem. -/
private theorem nonlaunch_chars (k : Fin 4) (parity : Bool) (key : Key)
    (p : Port) (hp : p ≠ .launch) :
    (spell k parity key p).toList =
      "c43-r1-BF".toList ++ (toString k.val).toList ++ ':' ::
        ((stem parity p).toList ++ '#' :: (keyName key).toList) := by
  cases p <;>
    simp_all [spell, string_toString, String.toList_append, List.append_assoc]

/-- Every nonlaunch keyed stem is either an edge or a reset with a fixed
constructor other than reset-start. All parity, phase and path indices stay
symbolic; the contradiction precedes every variable string field. -/
theorem nonlaunch_ne_input (k : Fin 4) (parity : Bool) (key headKey : Key)
    (p : Port) (hp : p ≠ .launch) :
    spell k parity key p ≠
      FamilySelectSpelling.spell k (true, (42, [keyCode headKey])) := by
  intro h
  rw [input_spelling] at h
  have hchars := congrArg String.toList h
  rw [nonlaunch_chars k parity key p hp] at hchars
  simp only [String.toList_append, List.append_assoc] at hchars
  have htail := List.append_cancel_left (List.append_cancel_left hchars)
  cases p with
  | launch => exact hp rfl
  | tailEdge i | lowerEdge phase i | westEdge i | headEdge i =>
      simp only [stem, string_toString, String.toList_append, List.append_assoc] at htail
      have hc := congrArg (fun xs : List Char => xs[1]?) htail
      change some 'e' = some 'r' at hc
      cases hc
  | tailFork =>
      simp only [stem, string_toString, String.toList_append, List.append_assoc] at htail
      have hc := congrArg (fun xs : List Char => xs[7]?) htail
      change some 't' = some 's' at hc
      cases hc
  | resetLower phase =>
      simp only [stem, string_toString, String.toList_append, List.append_assoc] at htail
      have hc := congrArg (fun xs : List Char => xs[7]?) htail
      change some 'l' = some 's' at hc
      cases hc
  | resetWestIn =>
      simp only [stem, string_toString, String.toList_append, List.append_assoc] at htail
      have hc := congrArg (fun xs : List Char => xs[7]?) htail
      change some 'w' = some 's' at hc
      cases hc
  | resetArrive =>
      simp only [stem, string_toString, String.toList_append, List.append_assoc] at htail
      have hc := congrArg (fun xs : List Char => xs[7]?) htail
      change some 'a' = some 's' at hc
      cases hc
  | resetUpper =>
      simp only [stem, string_toString, String.toList_append, List.append_assoc] at htail
      have hc := congrArg (fun xs : List Char => xs[7]?) htail
      change some 'u' = some 's' at hc
      cases hc

/-- An arbitrary nonlaunch keyed spelling matching an actual odd extra
must be on that head's upward low-class output. -/
theorem extra_keyed_match_output (k : Fin 4) (v : PTile)
    (hv : v ∈ (FamilySelect.oddData k).extras) (e : Direction 3) (l : Label)
    (hface : v e = some l) (parity : Bool) (key : Key) (p : Port)
    (hp : p ≠ .launch)
    (hspell : spell k parity key p = FamilySelectSpelling.spell k (true, l)) :
    ∃ headKey : Key, v = sourceHead headKey ∧ e = zp ∧
      l = (keyCode headKey, []) := by
  have hnonblank : v e ≠ none := by rw [hface]; exact Option.some_ne_none _
  obtain ⟨headKey, rfl⟩ := source_coverage k v hv e hnonblank
  rcases source_support headKey e hnonblank with he | he
  · subst e
    have hl : l = (42, [keyCode headKey]) :=
      Option.some.inj (hface.symm.trans (source_input headKey))
    exact False.elim (nonlaunch_ne_input k parity key headKey p hp
      (by simpa only [hl] using hspell))
  · subst e
    exact ⟨headKey, rfl, rfl,
      Option.some.inj (hface.symm.trans (source_output headKey))⟩

/-- No actual odd extra receives any non-input, nonlaunch keyed source
face. This keeps the exact installed extra-membership and opposite-face
premises used by the full odd-receiver source decomposition. -/
theorem nonlaunch_odd_extra_receiver_excluded (k : Fin 4) (sender : Index)
    (d : Direction 3) (p : Port)
    (hface : FamilySelectKeyedRouteStructural.sourceFaces sender.role d = some p)
    (hne : d ≠ inDir (inputPort sender.role)) (hp : p ≠ .launch)
    (v : PTile) (hv : v ∈ (FamilySelect.oddData k).extras)
    (l : Label) (hrecv : v d.opposite = some l) :
    spell k sender.parity sender.key p ≠ FamilySelectSpelling.spell k (true, l) := by
  intro hspell
  obtain ⟨key, _, _, hl⟩ := extra_keyed_match_output
    k v hv d.opposite l hrecv sender.parity sender.key p hp hspell
  have heq : spell k sender.parity sender.key p = spell k true key (.tailEdge 0) :=
    hspell.trans ((congrArg (fun x => FamilySelectSpelling.spell k (true, x)) hl).trans
      (output_spelling k key))
  have hport : p = .tailEdge 0 :=
    R5StarOrientationSelectKeyedPortInverse.spelled_port_inv
      k sender.parity true sender.key key p (.tailEdge 0) heq
  exact R5StarOrientationSelectKeyedContact.outgoing_ne_tail_zero
    sender.role d p hface hne hport

end Tile.Section4.Round3.R5StarOrientationSelectOddExtras

#print axioms Tile.Section4.Round3.R5StarOrientationSelectOddExtras.nonlaunch_odd_extra_receiver_excluded
