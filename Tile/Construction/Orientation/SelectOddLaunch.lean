/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.StaticProved
public import Tile.Construction.Select.OddSpell
public import Tile.Construction.Select.LaunchHeadSep

@[expose] public section


/-!
# Actual odd SELECT stock excludes every even launch

The actual stock-validity theorem supplies public-template lookup as well
as spelling success. Retaining that lookup removes the private exceptions
from the more general odd-spelling grammar. The existing public-template
heads certificate then excludes the even-launch prefix, including the
ALIGN/PACE values omitted by the general launch_noOdd theorem.

This is a statement about every actual odd elbow-stock face. It supplies no
odd guide/tail classification and no whole-U* contact or coverage premise.
No new template, stock, row, or path-index enumeration is performed.
-/
set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectOddLaunch

open Tile.ATAM Tile.Geometry
open Tile.Construction.Select.Select (Label PTile)
open Tile.Construction.Family.SelectSpelling (spell nativeSpell? oddTemplates)
open Tile.Construction.Select.StoreSpelling
open Tile.Construction.Prefix.Q6ECodebook (asciiDecode_toList)

attribute [local irreducible] Tile.Construction.Select.Select.Data.stock
    Tile.Construction.Select.Select.Data.rows

/-- Public-template provenance removes every private-spelling alternative.
The existing head certificate is projected at the actual template; no new
head predicate is evaluated over the descriptor array. -/
theorem stock_head5 (k : Fin 4) (v : PTile)
    (hv : v ∈ (Tile.Construction.Family.Select.oddData k).elbow.stock)
    (e : Direction 3) (l : Label) (hface : v e = some l) :
    ∃ hd ∈ heads5, ∃ rest : String,
      spell k (true, l) = "c43-r1-" ++ ("BF" ++ toString k.val) ++
        String.ofList hd ++ rest := by
  obtain ⟨hlookup, value, hvalue⟩ := stock_validP true _
    (Tile.Construction.Select.StaticProved.oddData_stockCheck k) l ⟨v, hv, e, hface⟩
  obtain ⟨⟨ar, km, template⟩, htemplate⟩ := hlookup
  have hheads := tmplHeads5
  unfold tmplHeadsOK at hheads
  have hmem : (ar, km, template) ∈ oddTemplates.toList :=
    Array.mem_toList_iff.mpr (Array.mem_of_getElem? htemplate)
  have hentry := List.all_eq_true.mp hheads _ hmem
  dsimp only at hentry
  split at hentry
  · cases hentry
  · rename_i cs hcs
    obtain ⟨hd, hhd, rest, hrest⟩ :=
      headListOK_spec (asciiDecode_toList template cs hcs) hentry
    rw [hrest] at htemplate
    obtain ⟨suffix, hsuffix⟩ := spell_head_some true k l (String.ofList hd)
      rest ar km htemplate (heads5_noB hd hhd) value hvalue
    exact ⟨hd, hhd, suffix, hsuffix⟩

/-- The actual installed odd stock has no even-launch prefix at any face.
In particular the two private ALIGN/PACE exceptions cannot arise here. -/
theorem stock_no_even_launch_prefix (k : Fin 4) (v : PTile)
    (hv : v ∈ (Tile.Construction.Family.Select.oddData k).elbow.stock)
    (e : Direction 3) (l : Label) (hface : v e = some l) (suffix : String) :
    spell k (true, l) ≠
      "c43-r1-" ++ ("BF" ++ toString k.val) ++ P5 ++ suffix := by
  intro h
  obtain ⟨hd, hhd, rest, hrest⟩ := stock_head5 k v hv e l hface
  have hchars := congrArg String.toList (hrest.symm.trans h)
  simp only [String.toList_append, String.toList_ofList, List.append_assoc] at hchars
  obtain ⟨h1, h2⟩ := sep5 hd hhd
  exact prefix_contra (List.append_cancel_left (List.append_cancel_left
    (List.append_cancel_left hchars))) h1 h2

/-- Odd keyed ALIGN/PACE launches are the concrete even-launch interfaces.
No actual odd elbow-stock face can receive either of these spellings. -/
theorem stock_ne_keyed_odd_launch (k : Fin 4) (v : PTile)
    (hv : v ∈ (Tile.Construction.Family.Select.oddData k).elbow.stock)
    (e : Direction 3) (l : Label) (hface : v e = some l)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key) (hkey : key = .align ∨ key = .pace) :
    spell k (true, l) ≠ Tile.Construction.Family.SelectKeyedRoute.spell k true key .launch := by
  intro h
  rcases hkey with rfl | rfl
  · have heq := h.trans (keyed_align k)
    apply stock_no_even_launch_prefix k v hv e l hface ("H.al" ++ ",3]]]")
    simpa only [String.append_assoc] using heq
  · have heq := h.trans (keyed_pace k)
    apply stock_no_even_launch_prefix k v hv e l hface ("H.pa" ++ ",3]]]")
    simpa only [String.append_assoc] using heq

end Tile.Construction.Orientation.SelectOddLaunch

#print axioms Tile.Construction.Orientation.SelectOddLaunch.stock_ne_keyed_odd_launch
