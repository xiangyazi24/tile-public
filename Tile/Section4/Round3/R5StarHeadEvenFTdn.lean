/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5StarHeadEvenFTrvDelay

@[expose] public section


/-! -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Tile.Section4.Round3.R5StarHeadEvenFExclusion

namespace FTdn

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Tile.Section4.U4.TdnStructuralCore

namespace TdnStem

/-! ## Tile-level closure -/

/-- Every present face of the tile carries a label with a separating stem. -/
def TS (t : PhysicalTile 3 String) : Prop := ∀ e l, t e = some l → Stem l

/-- An optional face value is absent or a stemmed label. -/
def OS (v : Option String) : Prop := ∀ l, v = some l → Stem l

theorem OS_none : OS none := fun _ h => by cases h

theorem OS_some {g : String} (h : Stem g) : OS (some g) := fun _ hl => by
  cases hl; exact h

theorem tile2_TS {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : Stem g₁) (h₂ : Stem g₂) :
    TS (TdmStructuralNorth.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [TdmStructuralNorth.tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tile3_TS {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : Stem g₁) (h₂ : Stem g₂) (h₃ : Stem g₃) :
    TS (TdmStructuralNorth.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [TdmStructuralNorth.tile3] at h
  split_ifs at h <;> cases h <;> assumption

theorem withFace_TS {t : PhysicalTile 3 String} {f : Direction 3} {v : Option String}
    (ht : TS t) (hv : OS v) : TS (FamilyF0TdmStructural.withFace t f v) := by
  intro e l h
  simp only [FamilyF0TdmStructural.withFace] at h
  split_ifs at h
  · exact hv l h
  · exact ht e l h

theorem ite_TS {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TS a) (hb : TS b) : TS (if c then a else b) := by
  split <;> assumption

/-- The generic serial route tile: faces are the incoming label, an edge label,
or the final port label. -/
theorem serialTile_TS (xs : List TdmStructuralRouteFamily.Pt) (producer : TdmStructuralRouteFamily.Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length) (hin : Stem incoming) (hedge : ∀ n, Stem (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → Stem g) :
    TS (TdmStructuralRouteFamily.serialTile xs producer incoming edge finalPort i) := by
  intro e l h
  simp only [TdmStructuralRouteFamily.serialTile] at h
  split at h
  · cases h
    split
    · exact hin
    · exact hedge _
  · split at h
    · rename_i d g hdg
      split at h
      · cases h
        split at hdg
        · cases hdg; exact hedge _
        · exact hfin d l hdg
      · cases h
    · cases h

/-! ## Label stems -/

theorem passName_root (j : Pass) : ∃ r, passName j = "T" ++ r :=
  ⟨"DN." ++ toString (j.val + 1), by
    unfold passName
    rw [← String.append_assoc, show ("T" ++ "DN." : String) = "TDN." by simp only [String.reduceAppend]]⟩

/-- Unfolded TDN spelling with a decided parity: substitute the pass-name root, fold, peel. -/
macro "eh_tdn_fold" ht:ident : tactic =>
  `(tactic| (simp only [TdnStructuralCore.parityName, $ht:ident, Bool.false_eq_true,
      Bool.not_true, Bool.not_false, ↓reduceIte, ← String.append_assoc,
      String.reduceAppend]; eh_np_stem_tac))

theorem lo_stem (j : Pass) (p : Parity) (k : Nat) : Stem (lo j p k) := by
  obtain ⟨t, ht⟩ := passName_root j
  cases p <;> (dsimp only [TdnStructuralCore.lo, northBase, stateName]; eh_tdn_fold ht)

theorem shear_stem (crossed : String) (k : Nat) : Stem (shearSpelling crossed k) := by
  unfold shearSpelling; eh_np_stem_tac

theorem guideIn_stem (j : Pass) (p : Parity) : Stem (guideIn j p) := by
  obtain ⟨t, ht⟩ := passName_root j
  cases p <;> (dsimp only [guideIn]; eh_tdn_fold ht)

theorem guideEdge_stem (j : Pass) (p : Parity) (k : Fin 62) : Stem (guideEdge j p k) := by
  obtain ⟨t, ht⟩ := passName_root j
  cases p <;> (dsimp only [guideEdge]; eh_tdn_fold ht)

theorem guideFork_stem (j : Pass) (p : Parity) : Stem (guideFork j p) := by
  obtain ⟨t, ht⟩ := passName_root j
  cases p <;> (dsimp only [guideFork]; eh_tdn_fold ht)

/-- The reset start: the key is `TDN<n>`, or `Q6SER-land` on pass twelve. -/
theorem resetStart_stem (j : Pass) (p : Parity) : Stem (resetStart j p) := by
  cases p
  · dsimp only [resetStart]
    simp only [TdnStructuralCore.parityName, Bool.false_eq_true, ↓reduceIte,
      ← String.append_assoc, String.reduceAppend]
    eh_np_stem_tac
  · dsimp only [resetStart, keyName]
    split <;>
      (simp only [TdnStructuralCore.parityName, ↓reduceIte, ← String.append_assoc,
        String.reduceAppend]
       eh_np_stem_tac)

/-- The gate launch after a pass.  Pass twelve launches the Q6SER HEAD station: at parity `o`
this is the launch literal, which begins with `loH`. -/
theorem nextLaunch_stem (j : Pass) (p : Parity) : Stem (nextLaunch j p) := by
  unfold nextLaunch
  split
  · exact lo_stem _ _ _
  · cases p <;>
      (dsimp only [q6serLaunch, northBase]
       simp only [TdnStructuralCore.parityName, Bool.false_eq_true, Bool.not_true,
         Bool.not_false, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
       eh_np_stem_tac)

/-- A TDN station label: `north17[base,<family>[<parity>,<parity>:kTDN.…`. -/
theorem baseLab_stem (family : String) (j : Pass) (p : Parity) (fields : List String)
    (he : Pre ("c43-r1-north[north17[base," ++ family ++ "[e,e:kT"))
    (ho : Pre ("c43-r1-north[north17[base," ++ family ++ "[o,o:kT")) :
    Stem (TdnStructuralStation.baseLab family (parityName p :: stateName j p :: fields)) := by
  obtain ⟨r, hr⟩ := intercalate_head2 (parityName p) (stateName j p) fields
  obtain ⟨t, ht⟩ := passName_root j
  unfold TdnStructuralStation.baseLab northBase TdnStructuralStation.rawLab
  rw [hr]
  cases p
  · have h := (Stem.lit he).append (t ++ r ++ "]" ++ "]]")
    have e : ("[e,e:kT" : String) = "[" ++ ("e" ++ ("," ++ ("e" ++ (":k" ++ "T")))) := by
      simp only [String.reduceAppend]
    simpa only [TdnStructuralCore.parityName, TdnStructuralCore.stateName, ht,
      Bool.false_eq_true, ↓reduceIte, e, String.append_assoc] using h
  · have h := (Stem.lit ho).append (t ++ r ++ "]" ++ "]]")
    have e : ("[o,o:kT" : String) = "[" ++ ("o" ++ ("," ++ ("o" ++ (":k" ++ "T")))) := by simp only [String.reduceAppend]
    simpa only [TdnStructuralCore.parityName, TdnStructuralCore.stateName, ht, ↓reduceIte, e,
      String.append_assoc] using h

theorem localLab_stem (j : Pass) (p : Parity) (family : String) (fields : List String)
    (he : Pre ("c43-r1-north[north17[base," ++ family ++ "[e,e:kT"))
    (ho : Pre ("c43-r1-north[north17[base," ++ family ++ "[o,o:kT")) :
    Stem (TdnStructuralStation.localLab j p family fields) :=
  baseLab_stem family j p fields he ho

theorem transitionLab_stem (j : Pass) (p : Parity) (b : Bool) (family : String)
    (fields : List String)
    (he : Pre ("c43-r1-north[north17[base," ++ family ++ "[e,e:kT"))
    (ho : Pre ("c43-r1-north[north17[base," ++ family ++ "[o,o:kT")) :
    Stem (TdnStructuralStation.transitionLab j p b family fields) :=
  baseLab_stem family j p _ he ho

theorem sa_stem (j : Pass) (p : Parity) (b : Bool) :
    Stem (TdnStructuralStation.sa j p b) :=
  localLab_stem _ _ _ _ (by eh_pre_tac) (by eh_pre_tac)

theorem bridgeLab_stem (j : Pass) (p : Parity) (b : Bool) (n : Fin 2) (o : Bool) :
    Stem (TdnStructuralStation.bridgeLab j p b n o) := by
  obtain ⟨t, ht⟩ := passName_root j
  unfold TdnStructuralStation.bridgeLab
  cases p <;>
    (simp only [TdnStructuralStation.transitionFields, String.intercalate_cons_cons,
      String.intercalate_singleton, TdnStructuralCore.stateName]
     eh_tdn_fold ht)

/-- A keyed route label stems as soon as `c43-r1-` followed by its family does. -/
theorem routeLabel_stem (j : Pass) (family : String) (fields : List String)
    (h : Pre ("c43-r1-" ++ family)) :
    Stem (TdnStructuralRoute.routeLabel j family fields) := by
  unfold TdnStructuralRoute.routeLabel TdnStructuralRoute.keyed
  exact (((((Stem.lit h).append _).append _).append _).append _).append _

/-- A keyed route label of the family `edge` stems at its first field. -/
theorem routeLabel_stem1 (j : Pass) (family f0 : String) (fields : List String)
    (h : Pre ("c43-r1-" ++ family ++ "[" ++ f0)) :
    Stem (TdnStructuralRoute.routeLabel j family (f0 :: fields)) := by
  obtain ⟨r, hr⟩ := intercalate_head f0 fields
  unfold TdnStructuralRoute.routeLabel TdnStructuralRoute.keyed
  rw [hr]
  simp only [← String.append_assoc]
  repeat (first | exact Stem.lit h | apply Stem.append)

theorem tailEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    Stem (TdnStructuralRoute.tailEdge j p i) :=
  routeLabel_stem1 _ _ _ _ (by eh_pre_tac)

theorem tailFork_stem (j : Pass) (p : Parity) :
    Stem (TdnStructuralRoute.tailFork j p) :=
  routeLabel_stem _ _ _ (by eh_pre_tac)

theorem lowerStart_stem (j : Pass) (p : Parity) (f : Bool) :
    Stem (TdnStructuralRoute.lowerStart j p f) :=
  routeLabel_stem _ _ _ (by eh_pre_tac)

theorem lowerEdge_stem (j : Pass) (p : Parity) (f : Bool) (i : Nat) :
    Stem (TdnStructuralRoute.lowerEdge j p f i) :=
  routeLabel_stem1 _ _ _ _ (by eh_pre_tac)

theorem westIn_stem (j : Pass) (p : Parity) :
    Stem (TdnStructuralRoute.westIn j p) :=
  routeLabel_stem _ _ _ (by eh_pre_tac)

theorem westEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    Stem (TdnStructuralRoute.westEdge j p i) :=
  routeLabel_stem1 _ _ _ _ (by eh_pre_tac)

theorem westArrive_stem (j : Pass) (p : Parity) :
    Stem (TdnStructuralRoute.westArrive j p) :=
  routeLabel_stem _ _ _ (by eh_pre_tac)

theorem upperStart_stem (j : Pass) (p : Parity) :
    Stem (TdnStructuralRoute.upperStart j p) :=
  routeLabel_stem _ _ _ (by eh_pre_tac)

theorem headEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    Stem (TdnStructuralRoute.headEdge j p i) :=
  routeLabel_stem1 _ _ _ _ (by eh_pre_tac)

/-! ## Fixed source-constructor prefix certificates

These proofs are elaborated outside the traversal's `with_reducible` scope.
The restricted traversal uses only their theorem constants: it does not
normalize String/list character projections or infer a source family there.
The strings are constructor tags, not a physical stock or generated catalog.
-/

private theorem prefix_lo_e :
    Pre ("c43-r1-north[north17[base," ++ "lo" ++ "[e,e:kT") := by
  change Pre "c43-r1-north[north17[base,lo[e,e:kT"
  eh_stem_lit

private theorem prefix_lo_o :
    Pre ("c43-r1-north[north17[base," ++ "lo" ++ "[o,o:kT") := by
  change Pre "c43-r1-north[north17[base,lo[o,o:kT"
  eh_stem_lit

private theorem prefix_ln_e :
    Pre ("c43-r1-north[north17[base," ++ "ln" ++ "[e,e:kT") := by
  change Pre "c43-r1-north[north17[base,ln[e,e:kT"
  eh_stem_lit

private theorem prefix_ln_o :
    Pre ("c43-r1-north[north17[base," ++ "ln" ++ "[o,o:kT") := by
  change Pre "c43-r1-north[north17[base,ln[o,o:kT"
  eh_stem_lit

private theorem prefix_bi_e :
    Pre ("c43-r1-north[north17[base," ++ "bi" ++ "[e,e:kT") := by
  change Pre "c43-r1-north[north17[base,bi[e,e:kT"
  eh_stem_lit

private theorem prefix_bi_o :
    Pre ("c43-r1-north[north17[base," ++ "bi" ++ "[o,o:kT") := by
  change Pre "c43-r1-north[north17[base,bi[o,o:kT"
  eh_stem_lit

private theorem prefix_cp_e :
    Pre ("c43-r1-north[north17[base," ++ "cp" ++ "[e,e:kT") := by
  change Pre "c43-r1-north[north17[base,cp[e,e:kT"
  eh_stem_lit

private theorem prefix_cp_o :
    Pre ("c43-r1-north[north17[base," ++ "cp" ++ "[o,o:kT") := by
  change Pre "c43-r1-north[north17[base,cp[o,o:kT"
  eh_stem_lit

private theorem prefix_branch_e :
    Pre ("c43-r1-north[north17[base," ++ "branch" ++ "[e,e:kT") := by
  change Pre "c43-r1-north[north17[base,branch[e,e:kT"
  eh_stem_lit

private theorem prefix_branch_o :
    Pre ("c43-r1-north[north17[base," ++ "branch" ++ "[o,o:kT") := by
  change Pre "c43-r1-north[north17[base,branch[o,o:kT"
  eh_stem_lit

private theorem prefix_q_e :
    Pre ("c43-r1-north[north17[base," ++ "q" ++ "[e,e:kT") := by
  change Pre "c43-r1-north[north17[base,q[e,e:kT"
  eh_stem_lit

private theorem prefix_q_o :
    Pre ("c43-r1-north[north17[base," ++ "q" ++ "[o,o:kT") := by
  change Pre "c43-r1-north[north17[base,q[o,o:kT"
  eh_stem_lit

private theorem prefix_d_e :
    Pre ("c43-r1-north[north17[base," ++ "d" ++ "[e,e:kT") := by
  change Pre "c43-r1-north[north17[base,d[e,e:kT"
  eh_stem_lit

private theorem prefix_d_o :
    Pre ("c43-r1-north[north17[base," ++ "d" ++ "[o,o:kT") := by
  change Pre "c43-r1-north[north17[base,d[o,o:kT"
  eh_stem_lit

private theorem prefix_sa_e :
    Pre ("c43-r1-north[north17[base," ++ "sa" ++ "[e,e:kT") := by
  change Pre "c43-r1-north[north17[base,sa[e,e:kT"
  eh_stem_lit

private theorem prefix_sa_o :
    Pre ("c43-r1-north[north17[base," ++ "sa" ++ "[o,o:kT") := by
  change Pre "c43-r1-north[north17[base,sa[o,o:kT"
  eh_stem_lit

private theorem prefix_store_e :
    Pre ("c43-r1-north[north17[base," ++ "store" ++ "[e,e:kT") := by
  change Pre "c43-r1-north[north17[base,store[e,e:kT"
  eh_stem_lit

private theorem prefix_store_o :
    Pre ("c43-r1-north[north17[base," ++ "store" ++ "[o,o:kT") := by
  change Pre "c43-r1-north[north17[base,store[o,o:kT"
  eh_stem_lit

private theorem prefix_np_e :
    Pre ("c43-r1-north[north17[base," ++ "np" ++ "[e,e:kT") := by
  change Pre "c43-r1-north[north17[base,np[e,e:kT"
  eh_stem_lit

private theorem prefix_np_o :
    Pre ("c43-r1-north[north17[base," ++ "np" ++ "[o,o:kT") := by
  change Pre "c43-r1-north[north17[base,np[o,o:kT"
  eh_stem_lit

private theorem prefix_even_jog_e :
    Pre ("c43-r1-north[north17[base," ++ "even-jog" ++ "[e,e:kT") := by
  change Pre "c43-r1-north[north17[base,even-jog[e,e:kT"
  eh_stem_lit

private theorem prefix_even_jog_o :
    Pre ("c43-r1-north[north17[base," ++ "even-jog" ++ "[o,o:kT") := by
  change Pre "c43-r1-north[north17[base,even-jog[o,o:kT"
  eh_stem_lit

private theorem prefix_even_drop_e :
    Pre ("c43-r1-north[north17[base," ++ "even-drop" ++ "[e,e:kT") := by
  change Pre "c43-r1-north[north17[base,even-drop[e,e:kT"
  eh_stem_lit

private theorem prefix_even_drop_o :
    Pre ("c43-r1-north[north17[base," ++ "even-drop" ++ "[o,o:kT") := by
  change Pre "c43-r1-north[north17[base,even-drop[o,o:kT"
  eh_stem_lit

private theorem prefix_odd_repair_e :
    Pre ("c43-r1-north[north17[base," ++ "odd-repair" ++ "[e,e:kT") := by
  change Pre "c43-r1-north[north17[base,odd-repair[e,e:kT"
  eh_stem_lit

private theorem prefix_odd_repair_o :
    Pre ("c43-r1-north[north17[base," ++ "odd-repair" ++ "[o,o:kT") := by
  change Pre "c43-r1-north[north17[base,odd-repair[o,o:kT"
  eh_stem_lit

private theorem prefix_return_e :
    Pre ("c43-r1-north[north17[base," ++ "return" ++ "[e,e:kT") := by
  change Pre "c43-r1-north[north17[base,return[e,e:kT"
  eh_stem_lit

private theorem prefix_return_o :
    Pre ("c43-r1-north[north17[base," ++ "return" ++ "[o,o:kT") := by
  change Pre "c43-r1-north[north17[base,return[o,o:kT"
  eh_stem_lit

macro "eh_tdn_prefix_cert" : tactic =>
  `(tactic| first
    | exact prefix_lo_e
    | exact prefix_lo_o
    | exact prefix_ln_e
    | exact prefix_ln_o
    | exact prefix_bi_e
    | exact prefix_bi_o
    | exact prefix_cp_e
    | exact prefix_cp_o
    | exact prefix_branch_e
    | exact prefix_branch_o
    | exact prefix_q_e
    | exact prefix_q_o
    | exact prefix_d_e
    | exact prefix_d_o
    | exact prefix_sa_e
    | exact prefix_sa_o
    | exact prefix_store_e
    | exact prefix_store_o
    | exact prefix_np_e
    | exact prefix_np_o
    | exact prefix_even_jog_e
    | exact prefix_even_jog_o
    | exact prefix_even_drop_e
    | exact prefix_even_drop_o
    | exact prefix_odd_repair_e
    | exact prefix_odd_repair_o
    | exact prefix_return_e
    | exact prefix_return_o)

/-- Close every `Stem`/`TS`/`OS` goal built from the TDN constructors. -/
macro "eh_np_ts_tac" : tactic =>
  `(tactic| repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact nextLaunch_stem _ _
      | (apply localLab_stem <;> eh_tdn_prefix_cert)
      | (apply transitionLab_stem <;> eh_tdn_prefix_cert)
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))

/-! ## Stations -/

open TdnStructuralStation in
theorem reader_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ reader j p b, TS m.2 := by
  intro m hm
  cases b <;> simp only [reader, Bool.false_eq_true, if_true, if_false, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm <;>
    rcases hm with h | h | h | h | h | h | h | h <;> subst h <;> (try dsimp only) <;> eh_np_ts_tac

open TdnStructuralStation in
theorem store_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ store j p b, TS m.2 := by
  intro m hm
  unfold store at hm
  dsimp only at hm
  simp only [List.mem_append] at hm
  rcases hm with ((hstart | htwo | hrun) | hfinish)
  · cases p <;> simp only [Bool.false_eq_true, if_true, if_false, List.mem_cons,
      List.not_mem_nil, or_false] at hstart <;>
      (try rcases hstart with h | h) <;> (try subst h) <;>
      (try dsimp only) <;> eh_np_ts_tac
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at htwo
    rcases htwo with h | h <;> subst h <;> (try dsimp only) <;> eh_np_ts_tac
  · obtain ⟨k, _, hk⟩ := List.mem_map.mp hrun
    subst hk
    (try dsimp only)
    eh_np_ts_tac
  · cases p <;> simp only [Bool.false_eq_true, if_true, if_false, List.mem_cons,
      List.not_mem_nil, or_false] at hfinish
    · rcases hfinish with h | h | h | h | h <;> subst h <;> (try dsimp only) <;> eh_np_ts_tac
    · rcases hfinish with h | h | h | h | h | h <;> subst h <;> (try dsimp only) <;> eh_np_ts_tac

open TdnStructuralStation in
theorem returning_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ returning j p b, TS m.2 := by
  intro m hm
  unfold returning at hm
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
  subst hi
  dsimp only
  unfold returnTile
  dsimp only
  apply tile2_TS
  · exact transitionLab_stem _ _ _ _ _ (by eh_pre_tac) (by eh_pre_tac)
  · split
    · exact transitionLab_stem _ _ _ _ _ (by eh_pre_tac) (by eh_pre_tac)
    · exact lo_stem _ _ _

open TdnStructuralStation in
theorem loTail_TS (j : Pass) (p : Parity) :
    ∀ m ∈ loTail j p, TS m.2 := by
  intro m hm
  cases p <;> simp only [loTail, Bool.false_eq_true, if_true, if_false, List.mem_cons,
    List.not_mem_nil, or_false] at hm
  · rcases hm with h | h | h <;> subst h <;> (try dsimp only) <;> eh_np_ts_tac
  · subst hm; (try dsimp only); eh_np_ts_tac

open TdnStructuralStation in
theorem rawNative_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ rawNative j p b, TS m.2 := by
  intro m hm
  unfold rawNative at hm
  simp only [List.mem_append] at hm
  rcases hm with ((h | h) | h) | h
  · exact reader_TS j p b m h
  · exact store_TS j p b m h
  · exact returning_TS j p b m h
  · exact loTail_TS j p m h

open TdnStructuralStation in
theorem patchLo3_TS (j : Pass) (p : Parity) (q : Position 3) {t : PhysicalTile 3 String}
    (ht : TS t) : TS (patchLo3 j p q t) := by
  unfold patchLo3
  eh_np_ts_tac

open TdnStructuralStation in
theorem bridge0_TS (j : Pass) (p : Parity) (b : Bool) : TS (bridge0 j p b).2 := by
  unfold bridge0; dsimp only; eh_np_ts_tac

open TdnStructuralStation in
theorem bridge1_TS (j : Pass) (p : Parity) (b : Bool) : TS (bridge1 j p b).2 := by
  unfold bridge1; dsimp only; eh_np_ts_tac

open TdnStructuralStation in
theorem nativeStation_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ nativeStation j p b, TS m.2 := by
  intro m hm
  unfold nativeStation at hm
  obtain ⟨⟨q, t⟩, ha, hm⟩ := List.mem_flatMap.mp hm
  have ht : TS t := rawNative_TS j p b (q, t) ha
  dsimp only at hm
  split_ifs at hm <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;>
    (try rcases hm with h | h) <;> (try subst h) <;>
    first
      | exact bridge0_TS j p b
      | exact bridge1_TS j p b
      | (apply patchLo3_TS; eh_np_ts_tac)

open TdnStructuralStation in
theorem outerBaseMove_TS (j : Pass) (p : Parity) (b : Bool) (m : TdmStructuralNorth.Move)
    (h : TS m.2) : TS (outerBaseMove j p b m).2 := by
  unfold outerBaseMove
  dsimp only
  eh_np_ts_tac

theorem stationBase_TS (i : TdnStructuralStation.stationBaseFamily.Index) :
    TS (TdnStructuralStation.stationBaseFamily.gen i) := by
  change TS ((TdnStructuralStation.outerBaseMoves
      i.1.1.1 i.1.1.2 i.1.2)[i.2.val]'i.2.isLt).2
  have hm := List.getElem_mem (l := TdnStructuralStation.outerBaseMoves
      i.1.1.1 i.1.1.2 i.1.2) i.2.isLt
  unfold TdnStructuralStation.outerBaseMoves at hm ⊢
  obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
  rw [← he]
  exact outerBaseMove_TS _ _ _ a (nativeStation_TS _ _ _ a ha)

theorem stationBridge_TS (i : TdnStructuralStation.stationBridgeFamily.Index) :
    TS (TdnStructuralStation.stationBridgeFamily.gen i) := by
  change TS (TdnStructuralStation.bridgeTile i.1.1.1 i.1.1.2 i.1.2 i.2.1 i.2.2)
  unfold TdnStructuralStation.bridgeTile
  split <;> split <;> simp only [TdnStructuralStation.shearBridgeTile] <;> eh_np_ts_tac

/-! ## Guide and fork -/

theorem guide_TS (i : TdnStructuralGuideFork.guideFamily.Index) :
    TS (TdnStructuralGuideFork.guideFamily.gen i) := by
  rcases i with ⟨q, k⟩
  change TS (GlueLift.liftTile (TdnStructuralGuideFork.guideRelabel q)
      (TdmStructuralGuideFamily.baseTile k))
  intro e l h
  rw [GlueLift.liftTile_apply] at h
  cases hg : TdmStructuralGuideFamily.baseTile k e with
  | none => rw [hg] at h; cases h
  | some g =>
      rw [hg] at h
      cases h
      cases g <;> simp only [TdnStructuralGuideFork.guideRelabel] <;> eh_np_ts_tac

theorem fork_TS (i : TdnStructuralGuideFork.forkFamily.Index) :
    TS (TdnStructuralGuideFork.forkFamily.gen i) := by
  change TS (TdnStructuralGuideFork.forkTile i.1 i.2)
  unfold TdnStructuralGuideFork.forkTile
  eh_np_ts_tac

/-! ## Keyed return route -/

open TdnStructuralRoute in
theorem roleTile_TS (j : Pass) (p : Parity) (r : Role) : TS (roleTile j p r) := by
  cases r with
  | tail i =>
      exact serialTile_TS _ _ _ _ _ i (resetStart_stem _ _) (tailEdge_stem _ _)
        (fun d g h => by cases h; exact tailFork_stem _ _)
  | tailFork =>
      intro e l h
      simp only [roleTile, tailForkTile] at h
      split_ifs at h <;> cases h <;> eh_np_ts_tac
  | lowerFirst i =>
      exact serialTile_TS _ _ _ _ _ i (lowerStart_stem _ _ _) (lowerEdge_stem _ _ _)
        (fun d g h => by cases h; exact westIn_stem _ _)
  | lowerMiddle i =>
      exact serialTile_TS _ _ _ _ _ i (lowerStart_stem _ _ _) (lowerEdge_stem _ _ _)
        (fun d g h => by cases h; exact westIn_stem _ _)
  | west i =>
      intro e l h
      simp only [roleTile, westTile] at h
      split_ifs at h <;> cases h <;> eh_np_ts_tac
  | middleFork =>
      intro e l h
      simp only [roleTile, middleForkTile] at h
      split_ifs at h <;> cases h <;> eh_np_ts_tac
  | head i =>
      exact serialTile_TS _ _ _ _ _ i (upperStart_stem _ _) (headEdge_stem _ _)
        (fun d g h => by cases h; exact nextLaunch_stem _ _)

open TdnStructuralRoute in
theorem routeBase_TS (j : Pass) (p : Parity) (r : Role) : TS (baseTile j p r) := by
  have hl : ∀ f i, TS (lowerTile j p f i) := fun f i => by
    cases f
    · exact roleTile_TS j p (.lowerMiddle i)
    · exact roleTile_TS j p (.lowerFirst i)
  have hh : ∀ i, TS (headTile j p i) := fun i => roleTile_TS j p (.head i)
  cases r <;> simp only [baseTile, clearAndSet, shearLabel] <;>
    first
      | exact roleTile_TS j p _
      | (repeat (with_reducible first
          | apply ite_TS
          | apply withFace_TS
          | exact OS_none
          | apply OS_some
          | exact shear_stem _ _
          | exact hl _ _
          | exact hh _))

open TdnStructuralRoute in
theorem route_TS (i : shearedRouteFamily.Index) : TS (shearedRouteFamily.gen i) := by
  change TS (shearedRoleTile i.1.1 i.1.2 i.2)
  cases i.2 with
  | base r => exact routeBase_TS _ _ r
  | bridge c k =>
      simp only [shearedRoleTile, bridgeTile]
      cases c <;> dsimp only <;> split <;>
        simp only [TdnStructuralStation.shearBridgeTile] <;> eh_np_ts_tac

/-! ## Assembly -/

theorem stock_TS_of_gen {F : Family String} (h : ∀ i, TS (F.gen i)) :
    ∀ t ∈ F.stock, TS t := by
  intro t ht
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  exact h i

theorem component_stock_TS :
    ∀ t ∈ FamilyF0TdnStructural.componentFamily.stock, TS t := by
  intro t ht
  rw [FamilyF0TdnStructural.component_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hg) | hf) | hr
  · rw [TdnStructuralStation.shearedStationFamily, Family.stock_union,
      Finset.mem_union] at hs
    rcases hs with hb | hb
    · exact stock_TS_of_gen stationBase_TS t hb
    · exact stock_TS_of_gen stationBridge_TS t hb
  · exact stock_TS_of_gen guide_TS t hg
  · exact stock_TS_of_gen fork_TS t hf
  · exact stock_TS_of_gen route_TS t hr

end TdnStem

/-- **TDN stems on every face.**  Every face label of every tile of the R5 F0 TDN component
(stations with their bridges and outer shear, guide, fork, keyed return route) begins with a
literal carrying a character distinct from the even ordinary HEAD output. -/
theorem tdn_stem :
    Tile.Section4.U4.FamilyF0TdnStructural.componentFamily.FaceLabelsIn
      (fun _ ℓ => Stem ℓ) := by
  intro i e l h
  exact TdnStem.component_stock_TS _ (Family.gen_mem_stock _ i) e l h

end FTdn

end Tile.Section4.Round3.R5StarHeadEvenFExclusion

#print axioms Tile.Section4.Round3.R5StarHeadEvenFExclusion.FTdn.tdn_stem

