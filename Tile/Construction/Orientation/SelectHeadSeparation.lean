/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Orientation.CertSelNativeProved

/-!
# Even-station and foreign exclusions at the four SELECT head outputs

The installed source Complete certificate is reused. Only its four empty
sites entries and four singleton extra-direction entries are projected;
no shape, stock, option, or codebook check is introduced here.
The four literal character entries are constructor projections. Their native
templates are read from the installed Tile.Construction.Select.SpellInj.tbl_ok certificate;
side replacement uses its existing tail certificate and structural theorem.
This module does not discharge the odd-station or keyed alternatives.
-/
set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectHeadSeparation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Select.Select Tile.Construction.Labels.SelExhaustion
open Tile.Construction.Select.Fibres

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows

/-- The exact key text in the four arity-zero even templates. -/
def outputKey (c : Fin 4) : String :=
  match c with
  | 0 => "ALIGN"
  | 1 => "FUP"
  | 2 => "PACE"
  | 3 => "bterm"

/-- Exact character fields of entries 0 through 3 of Tile.Construction.Select.SpellInj.injTbl. -/
private def outputChars (c : Fin 4) : List Char :=
  match c with
  | 0 => [':', 'e', 'd', 'g', 'e', '[', 't', 'a', 'i', 'l', ',', 'e', ',', '0', ']', '#', 'A', 'L',
      'I', 'G', 'N']
  | 1 => [':', 'e', 'd', 'g', 'e', '[', 't', 'a', 'i', 'l', ',', 'e', ',', '0', ']', '#', 'F', 'U',
      'P']
  | 2 => [':', 'e', 'd', 'g', 'e', '[', 't', 'a', 'i', 'l', ',', 'e', ',', '0', ']', '#', 'P', 'A',
      'C', 'E']
  | 3 => [':', 'e', 'd', 'g', 'e', '[', 't', 'a', 'i', 'l', ',', 'e', ',', '0', ']', '#', 'b', 't',
      'e', 'r', 'm']

/-- Four literal-entry projections, followed by the already certified template
lookup and the structural side-replacement theorem. -/
theorem output_spell (k c : Fin 4) :
    Tile.Construction.Family.SelectSpelling.spell k (false, (c.val, [])) =
      "c43-r1-" ++ ("BF" ++ toString k.val) ++ ":edge" ++
        ("[tail,e,0]#" ++ outputKey c) := by
  let tail : String := ":edge" ++ ("[tail,e,0]#" ++ outputKey c)
  let entry : Tile.Construction.Select.SpellInj.TEntry := ⟨0, false, outputChars c, [], []⟩
  have hentry : Tile.Construction.Select.SpellInj.injTbl[c.val]? = some entry := by
    fin_cases c <;> rfl
  have hok := Tile.Construction.Select.SpellInj.entries_ok entry (List.mem_of_getElem? hentry)
  have hf := Tile.Construction.Select.SpellInj.tail_facts entry hok "" ""
    (Tile.Construction.Select.SpellInj.nameP_empty _) (Tile.Construction.Select.SpellInj.nameP_empty
        _)
  have htail : Tile.Construction.Select.SpellInj.tailS entry "" "" = tail := by
    change String.ofList (outputChars c) = tail
    apply String.toList_injective
    simp only [String.toList_ofList, tail, String.toList_append]
    fin_cases c <;> simp [outputChars, outputKey]
  have ht : Tile.Construction.Family.SelectSpelling.evenTemplates[c.val]? =
      some (0, false, "c43-r1-BF0" ++ tail) := by
    have ht' : Tile.Construction.Family.SelectSpelling.evenTemplates[c.val]? =
        some (entry.ar, entry.km, entry.tmpl) := by
      simpa only [Nat.zero_add, decide_eq_true_eq] using
        (Tile.Construction.Select.StoreSpelling.allIdx_get _ 0
            Tile.Construction.Select.SpellInj.injTbl c.val entry
          Tile.Construction.Select.SpellInj.tbl_ok.2.2 hentry)
    change Tile.Construction.Family.SelectSpelling.evenTemplates[c.val]? =
      some (0, false, "c43-r1-BF0" ++ Tile.Construction.Select.SpellInj.tailS entry "" "") at ht'
    rwa [htail] at ht'
  have hn : Tile.Construction.Family.SelectSpelling.nativeSpell? false (c.val, []) =
      some ("c43-r1-BF0" ++ tail) := by
    have ht' : (if false = true then Tile.Construction.Family.SelectSpelling.oddTemplates
        else Tile.Construction.Family.SelectSpelling.evenTemplates)[c.val]? =
          some (0, false, "c43-r1-BF0" ++ tail) := ht
    unfold Tile.Construction.Family.SelectSpelling.nativeSpell?
    generalize (if false = true then Tile.Construction.Family.SelectSpelling.oddTemplates
      else Tile.Construction.Family.SelectSpelling.evenTemplates) = T at ht' ⊢
    generalize (if false = true then Tile.Construction.Family.SelectSpelling.oddPrivate
      else Tile.Construction.Family.SelectSpelling.evenPrivate) = P
    dsimp only
    rw [ht'] <;> rfl
  change Tile.Construction.Family.SelectSpelling.sideSpell k
    ((Tile.Construction.Family.SelectSpelling.nativeSpell? false (c.val, [])).getD _) = _
  rw [hn, Option.getD_some]
  have hs := Tile.Construction.Select.SpellInj.side_tail k _ hf.1 hf.2.1 hf.2.2
  rw [htail] at hs
  simpa only [tail, String.append_assoc] using hs

end Tile.Construction.Orientation.SelectHeadSeparation
