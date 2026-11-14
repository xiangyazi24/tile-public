/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5CertSelNativeProved

/-!
# Even-station and foreign exclusions at the four SELECT head outputs

The installed source Complete certificate is reused. Only its four empty
sites entries and four singleton extra-direction entries are projected;
no shape, stock, option, or codebook check is introduced here.
The four literal character entries are constructor projections. Their native
templates are read from the installed SelectSpellInj.tbl_ok certificate;
side replacement uses its existing tail certificate and structural theorem.
This module does not discharge the odd-station or keyed alternatives.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationSelectHeadSeparation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open PassDriverSelect R5SelExhaustion R5SelectFibres

attribute [local irreducible] Inventory.stock Family.stock Data.stock Data.rows

/-- The four head-output classes have no station-shape sites. -/
theorem sites_low (k c : Fin 4) : (tab k).base.data.sitesOf c.val = [] := by
  fin_cases k <;> fin_cases c <;> rfl

/-- Those classes occur on extras only at their upward output. -/
theorem extraDirs_low (k c : Fin 4) :
    (tab k).base.data.extraDirs c.val = [zp] := by
  fin_cases k <;> fin_cases c <;> rfl

/-- Every actual even-stock occurrence of a class below four points upward.
No row or physical-alias uniqueness is used. -/
theorem even_low_direction (k : Fin 4) (v : PTile)
    (hv : v ∈ (tab k).base.data.stock) (e : Direction 3)
    (c : Fin 4) (values : List Nat) (hface : v e = some (c.val, values)) :
    e = zp := by
  have hC := (tab k).base.data.complete_of_completeB (tab k).base.wf.complete
  rcases ((tab k).base.data.mem_stock v).mp hv with
    ⟨r, hr, x, hx, rfl⟩ | hext
  · change (x.2.1.face e).map _ = some (c.val, values) at hface
    obtain ⟨g, hg, he⟩ := Option.map_eq_some_iff.mp hface
    have hc : g.1 = c.val := congrArg Prod.fst he
    have hclass : x.2.1.classAt e = some c.val := by
      change (x.2.1.face e).map Prod.fst = some c.val
      rw [hg]
      exact congrArg some hc
    have hsite := (hC.slots r.b r.bp x hx e c.val hclass).2
    rw [sites_low k c] at hsite
    cases hsite
  · have hdir := (hC.extras v hext e (c.val, values) hface).2
    rw [extraDirs_low k c] at hdir
    exact List.mem_singleton.mp hdir

/-- Canonical-class collisions cannot involve one of the four output classes. -/
theorem canon_low_reflect (c : Fin 4) (a : Nat)
    (h : R5SelectFibres.canon a = R5SelectFibres.canon c.val) : a = c.val := by
  by_contra hne
  have hcross := R5CertSelNativeProved.canon_cross h hne
  have hc := c.isLt
  rcases hcross with h | h | h | h | h | h <;> omega

/-- The entire even alternative of receiver_fibre is impossible at a head's
upward output: the queried receiving face is downward. -/
theorem even_receiver_excluded (k c : Fin 4) (v : PTile)
    (hv : v ∈ (FamilySelect.evenData k).stock) (l : Label)
    (hface : v zm = some l) (hcanon : R5SelectFibres.canon l.1 = R5SelectFibres.canon c.val) : False := by
  have hv' : v ∈ (tab k).base.data.stock := by
    rw [R5CertSelNativeProved.tab_data k]
    exact hv
  have hc : l.1 = c.val := canon_low_reflect c l.1 hcanon
  have hface' : v zm = some (c.val, l.2) := by
    rw [hface, ← hc] <;> rfl
  have he := even_low_direction k v hv' zm c l.2 hface'
  cases he

/-- The exact key text in the four arity-zero even templates. -/
def outputKey (c : Fin 4) : String :=
  match c with
  | 0 => "ALIGN"
  | 1 => "FUP"
  | 2 => "PACE"
  | 3 => "bterm"

/-- Exact character fields of entries 0 through 3 of SelectSpellInj.injTbl. -/
private def outputChars (c : Fin 4) : List Char :=
  match c with
  | 0 => [':', 'e', 'd', 'g', 'e', '[', 't', 'a', 'i', 'l', ',', 'e', ',', '0', ']', '#', 'A', 'L', 'I', 'G', 'N']
  | 1 => [':', 'e', 'd', 'g', 'e', '[', 't', 'a', 'i', 'l', ',', 'e', ',', '0', ']', '#', 'F', 'U', 'P']
  | 2 => [':', 'e', 'd', 'g', 'e', '[', 't', 'a', 'i', 'l', ',', 'e', ',', '0', ']', '#', 'P', 'A', 'C', 'E']
  | 3 => [':', 'e', 'd', 'g', 'e', '[', 't', 'a', 'i', 'l', ',', 'e', ',', '0', ']', '#', 'b', 't', 'e', 'r', 'm']

/-- Four literal-entry projections, followed by the already certified template
lookup and the structural side-replacement theorem. -/
theorem output_spell (k c : Fin 4) :
    FamilySelectSpelling.spell k (false, (c.val, [])) =
      "c43-r1-" ++ ("BF" ++ toString k.val) ++ ":edge" ++
        ("[tail,e,0]#" ++ outputKey c) := by
  let tail : String := ":edge" ++ ("[tail,e,0]#" ++ outputKey c)
  let entry : SelectSpellInj.TEntry := ⟨0, false, outputChars c, [], []⟩
  have hentry : SelectSpellInj.injTbl[c.val]? = some entry := by
    fin_cases c <;> rfl
  have hok := SelectSpellInj.entries_ok entry (List.mem_of_getElem? hentry)
  have hf := SelectSpellInj.tail_facts entry hok "" ""
    (SelectSpellInj.nameP_empty _) (SelectSpellInj.nameP_empty _)
  have htail : SelectSpellInj.tailS entry "" "" = tail := by
    change String.ofList (outputChars c) = tail
    apply String.toList_injective
    simp only [String.toList_ofList, tail, String.toList_append]
    fin_cases c <;> simp [outputChars, outputKey]
  have ht : FamilySelectSpelling.evenTemplates[c.val]? =
      some (0, false, "c43-r1-BF0" ++ tail) := by
    have ht' : FamilySelectSpelling.evenTemplates[c.val]? =
        some (entry.ar, entry.km, entry.tmpl) := by
      simpa only [Nat.zero_add, decide_eq_true_eq] using
        (SelectStoreSpelling.allIdx_get _ 0 SelectSpellInj.injTbl c.val entry
          SelectSpellInj.tbl_ok.2.2 hentry)
    change FamilySelectSpelling.evenTemplates[c.val]? =
      some (0, false, "c43-r1-BF0" ++ SelectSpellInj.tailS entry "" "") at ht'
    rwa [htail] at ht'
  have hn : FamilySelectSpelling.nativeSpell? false (c.val, []) =
      some ("c43-r1-BF0" ++ tail) := by
    have ht' : (if false = true then FamilySelectSpelling.oddTemplates
        else FamilySelectSpelling.evenTemplates)[c.val]? =
          some (0, false, "c43-r1-BF0" ++ tail) := ht
    unfold FamilySelectSpelling.nativeSpell?
    generalize (if false = true then FamilySelectSpelling.oddTemplates
      else FamilySelectSpelling.evenTemplates) = T at ht' ⊢
    generalize (if false = true then FamilySelectSpelling.oddPrivate
      else FamilySelectSpelling.evenPrivate) = P
    dsimp only
    rw [ht'] <;> rfl
  change FamilySelectSpelling.sideSpell k
    ((FamilySelectSpelling.nativeSpell? false (c.val, [])).getD _) = _
  rw [hn, Option.getD_some]
  have hs := SelectSpellInj.side_tail k _ hf.1 hf.2.1 hf.2.2
  rw [htail] at hs
  simpa only [tail, String.append_assoc] using hs

/-- No non-CBP BF census port spells a head output, on any receiving face.
The frame suffix is untouched; separation occurs at the second tail character. -/
theorem output_not_foreign (k c : Fin 4) (e : Direction 3) :
    ¬ R5BFNamespaceCensus.ForeignBF e (rlab k (c.val, [])) := by
  rintro ⟨d, frame, tail, htail, he, _⟩
  have ht := R5CertSelNativeProved.tail_eq_of k d (CBPElbow.cbpFrameIndex k)
    frame (c.val, []) ":edge" ("[tail,e,0]#" ++ outputKey c) tail
    (output_spell k c) he
  have hc := congrArg (fun xs : List Char => xs[1]?) ht
  rcases R5CertSelNativeProved.bfTails_cases tail htail with
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    change some 'e' = some 'n' at hc
    cases hc

end Tile.Section4.Round3.R5StarOrientationSelectHeadSeparation

#check Tile.Section4.Round3.R5StarOrientationSelectHeadSeparation.even_receiver_excluded
#check Tile.Section4.Round3.R5StarOrientationSelectHeadSeparation.output_not_foreign
#print axioms Tile.Section4.Round3.R5StarOrientationSelectHeadSeparation.even_receiver_excluded
#print axioms Tile.Section4.Round3.R5StarOrientationSelectHeadSeparation.output_not_foreign
