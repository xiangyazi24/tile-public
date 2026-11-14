/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5ForeignLabelCensusZ10B
import Tile.Section4.Round3.OwnedFamOddHeads
import Tile.Section4.Round3.G1SpellChars

/-!
# The Z10B source base: a label under an odd-Q6SER head contains no `@`

For the literal head list `H` (a verbatim copy of `OwnedZ10B.oddHeads`; the two are
identified by `rfl` in `OwnedBaseAt`), `Ok ℓ` says: if `ℓ` begins with a head of `H`
then the frame delimiter `@` does not occur in `ℓ`. `base_ok` proves `Ok` for every face
label of the Z10B source base

  `Z10BStructuralSeed.family ∪ (Z10BStructuralDrop.family ∪ Z10BStructuralCore.coreFamily)`

by the structural walk of `R5ForeignLabelCensusZ10B` (same tile and family layer, one case per
generator constructor). Each leaf is closed in one of two ways:

* **stem**: the spelling begins with a literal stem of `P` and every stem of `P` is
  prefix-incomparable with every head of `H` (`P_sep`, a closed literal fact), so the label is
  not under `H` at all. This covers the LEG labels, the private root glue, both DROP7 relabel
  forms, the DROP7 bridge labels, the old launch, the private-prefixed labels, the working
  reset namespace, the periodic and direct return labels and the odd seal namespace. These
  spellings carry arbitrary string parameters, so "no `@`" is not available for them.
* **no `@`**: the spelling is an append tree of closed literals, decimal numerals and parity
  letters (the private port label, the reset entry, the PROBE reset ports), or a PROBE station
  label (character grammar `G1SpellChars.labelChars`, `probe_noat`), or an odd Q6SER
  station label (the hypothesis `hN`, the statement `OwnedZ10B.OddNoAt`).

The PROBE repair appends `#side0`, which keeps "no `@`". No stock or generated table is
inspected. No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.OwnedBaseAtWalk

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.U4.R5Inventory
open Tile.Checker.TreeStock (xm xp ym yp zm zp)
open Tile.Section4.Round3
open Tile.Section4.Round3.OwnedCore
open Tile.Section4.Round3.OwnedFamHeads
open Tile.Section4.Round3.OwnedFamOddHeads

/-! ## 1. Heads, stems, the predicate -/

/-- The fine odd-Q6SER heads: a verbatim copy of `OwnedZ10B.oddHeads`. -/
def H : List String :=
  ["c43-r1-north[north17[base,lo[o,o:kQ6SER.",
   "c43-r1-north[north17[base,ln[o,o:kQ6SER.",
   "c43-r1-north[north17[base,bi[o,o:kQ6SER.",
   "c43-r1-north[north17[base,cp[o,o:kQ6SER.",
   "c43-r1-north[north17[base,branch[o,o:kQ6SER.",
   "c43-r1-north[north17[base,q[o,o:kQ6SER.",
   "c43-r1-north[north17[base,d[o,o:kQ6SER.",
   "c43-r1-north[north17[base,sa[o,o:kQ6SER.",
   "c43-r1-north[north17[base,store[o,o:kQ6SER.",
   "c43-r1-north[north17[base,np[o,o:kQ6SER.",
   "c43-r1-north[north17[base,even-jog[o,o:kQ6SER.",
   "c43-r1-north[north17[base,even-drop[o,o:kQ6SER.",
   "c43-r1-north[north17[base,odd-repair[o,o:kQ6SER.",
   "c43-r1-north[north17[base,return[o,o:kQ6SER.",
   "c43-r1-north[north17[bridge,o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,lo[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,ln[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,bi[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,cp[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,branch[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,q[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,d[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,sa[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,store[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,np[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,even-jog[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,even-drop[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,odd-repair[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[base,return[o,o:kQ6SER.",
   "z9-down[z9-down[c43-r1-north[north17[bridge,o,o:kQ6SER.",
   "c43-r1-Q6SER[entry-route]",
   "c43-r1-guide-in[o,Q6SER.",
   "c43-r1-edge[guide,o,Q6SER.",
   "c43-r1-guide-fork[o,Q6SER.",
   "c43-r1-reset-start[o,Q6SER-complete]",
   "c43-r1-reset-start[o,dormant-Q6SER.",
   "c43-r1-Q6SER-double-in[o,Q6SER.",
   "c43-r1-Q6SER-double-out[o,Q6SER.",
   "c43-r1-edge[Q6SER,double-store,o,Q6SER.",
   "c43-r1-Q6SEAL-mark[c43-r1-guide-in[o,Q6SER.",
   "c43-r1-edge[Q6SEAL,mark,c43-r1-guide-in[o,Q6SER.",
   "c43-r1-Q6SER[backwrite,o,",
   "c43-r1-edge[Q6SER,backwrite,o,"]

/-- The literal stems of the base labels that are outside the namespace of `H`. -/
def P : List String :=
  ["c43-word-",
   "DRP7_Q6SER_PRIVATE:",
   "c43-r1-DRP7:",
   "DRP7:",
   "c43-r1-B0:",
   "c43-r1-Q6SER-working-reset[",
   "c43-r1-Q6SER-periodic-return[",
   "c43-r1-Q6SER-direct-return[",
   "c43-r1-Q6SEAL-odd["]

/-- Every stem of `P` is prefix-incomparable with every head of `H` (closed literals). -/
theorem P_sep : ∀ p ∈ P, Sep p H := by decide +kernel

/-- The string has no `@`. -/
def NoAt (x : String) : Prop := '@' ∉ x.toList

/-- **The weak base predicate**: a label under an odd-Q6SER head has no `@`. -/
def Ok (ℓ : String) : Prop := HeadIn H ℓ → NoAt ℓ

theorem ok_of_stem {ℓ : String} (h : StemIn P ℓ) : Ok ℓ :=
  fun hh => absurd hh (not_headIn_of_stemIn P_sep h)

theorem ok_of_noat {ℓ : String} (h : NoAt ℓ) : Ok ℓ := fun _ => h

theorem noAt_append {a b : String} (ha : NoAt a) (hb : NoAt b) : NoAt (a ++ b) := by
  unfold NoAt at *
  rw [String.toList_append]
  exact fun hm => (List.mem_append.mp hm).elim ha hb

theorem noAt_lit {a : String} (h : '@' ∉ a.toList) : NoAt a := h

theorem noAt_ite {c : Prop} [Decidable c] {a b : String} (ha : NoAt a) (hb : NoAt b) :
    NoAt (if c then a else b) := by
  split_ifs
  · exact ha
  · exact hb

/-- A decimal numeral has no `@`. -/
theorem noAt_nat (n : Nat) : NoAt (toString n) := by
  unfold NoAt
  rw [G1SpellChars.toString_eq, String.toList_ofList]
  intro h
  exact absurd (Nat.isDigit_of_mem_toDigits (by norm_num) (by norm_num) h) (by decide)

/-- A closed label one of whose stems is found by evaluation. -/
theorem stemIn_of_any {Q : List String} {ℓ : String}
    (h : (Q.any fun p => p.toList.isPrefixOf ℓ.toList) = true) : StemIn Q ℓ := by
  obtain ⟨p, hp, hpre⟩ := List.any_eq_true.mp h
  exact stemIn_of_prefix hp (List.isPrefixOf_iff_prefix.mp hpre)

open Lean Elab Tactic in
/-- Succeeds exactly when the last argument of the main goal is syntactically an append. -/
elab "is_append" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isApp && t.appArg!.isAppOf ``HAppend.hAppend do
    throwError "is_append: the argument is not an append"

/-- Peel trailing appends of a `StemIn` goal down to a closed literal prefix. -/
macro "stem_tac" : tactic =>
  `(tactic| repeat (first
      | (is_append; apply StemIn.append)
      | (closed_goal; exact stemIn_of_any (by decide))))

/-- Split a `NoAt` goal along its append tree: numerals, closed literals. -/
macro "noat_tac0" : tactic =>
  `(tactic| repeat (first
      | (with_reducible exact noAt_nat _)
      | (is_append; apply noAt_append)
      | (closed_goal; exact noAt_lit (by decide))))

/-! ## 2. The PROBE station labels have no `@` (character grammar) -/

section Probe

open Tile.Section4.Round3.Q6StructuralState (bitsCode)
open Tile.Section4.Round3.Q6StructuralProbeState
open Tile.Section4.Round3.Q6StructuralProbeReader
open Tile.Section4.Round3.G1SpellChars

/-- The character list has no `@`. -/
def NA (a : List Char) : Prop := '@' ∉ a

theorem na_append {a b : List Char} (ha : NA a) (hb : NA b) : NA (a ++ b) :=
  fun hm => (List.mem_append.mp hm).elim ha hb

theorem na_lit {a : List Char} (h : a.all (fun c => c != '@') = true) : NA a :=
  fun hm => absurd (List.all_eq_true.mp h '@' hm) (by decide)

theorem na_ite {c : Prop} [Decidable c] {a b : List Char} (ha : NA a) (hb : NA b) :
    NA (if c then a else b) := by
  split_ifs
  · exact ha
  · exact hb

theorem na_nat (n : Nat) : NA (natChars n) :=
  fun h => absurd (Nat.isDigit_of_mem_toDigits (by norm_num) (by norm_num) h) (by decide)

theorem na_bool (b : Bool) : NA (boolChars b) := by
  cases b <;> exact na_lit (by decide)

theorem na_parity (p : Parity) : NA (parityChars p) := by
  cases p <;> exact na_lit (by decide)

theorem na_bits : ∀ w : List Bool, NA (bitsChars w)
  | [] => na_lit (by decide)
  | false :: xs =>
      show NA (['0'] ++ bitsChars xs) from na_append (na_lit (by decide)) (na_bits xs)
  | true :: xs =>
      show NA (['1'] ++ bitsChars xs) from na_append (na_lit (by decide)) (na_bits xs)

theorem na_storeEdge (e : StoreEdge) : NA (storeEdgeChars e) := by
  cases e <;> exact na_lit (by decide)

/-- Split an `NA` goal along its append tree: atomic fields, closed literals. -/
macro "na_tac0" : tactic =>
  `(tactic| repeat (first
      | (with_reducible exact na_parity _)
      | (with_reducible exact na_bool _)
      | (with_reducible exact na_nat _)
      | (with_reducible exact na_bits _)
      | (with_reducible exact na_storeEdge _)
      | (is_append; apply na_append)
      | (closed_goal; exact na_lit (by decide))))

theorem na_name (s : State) : NA (nameChars s) := by
  cases s <;> dsimp only [nameChars] <;> na_tac0

theorem na_state (p : Parity) (s : State) : NA (stateChars p s) :=
  na_append (na_append (na_parity p) (na_lit (by decide))) (na_name s)

theorem na_transition (tr : Transition) : NA (transitionChars tr) := by
  unfold transitionChars
  repeat (first
    | (with_reducible exact na_state _ _)
    | (with_reducible exact na_parity _)
    | (with_reducible exact na_bool _)
    | (is_append; apply na_append)
    | (closed_goal; exact na_lit (by decide)))

/-- `na_tac0` with names, state keys and transition keys as units, and the bridge direction
word. -/
macro "na_tac" : tactic =>
  `(tactic| repeat (first
      | (with_reducible exact na_transition _)
      | (with_reducible exact na_state _ _)
      | (with_reducible exact na_name _)
      | (with_reducible exact na_parity _)
      | (with_reducible exact na_bool _)
      | (with_reducible exact na_nat _)
      | (with_reducible exact na_storeEdge _)
      | (is_append; apply na_append)
      | (with_reducible apply na_ite)
      | (closed_goal; exact na_lit (by decide))))

theorem na_north (g : NorthPort) : NA (northPortChars g) := by
  cases g <;> dsimp only [northPortChars, northBaseChars] <;> na_tac

theorem na_guide (p : Parity) (s : State) (port : GuidePort) :
    NA (guidePortChars p s port) := by
  cases port <;> dsimp only [guidePortChars] <;> na_tac

theorem na_resetKey (k : ResetKey) : NA (resetKeyChars k) := by
  cases k <;> dsimp only [resetKeyChars] <;> na_tac

theorem na_label (l : Label) : NA (labelChars l) := by
  cases l with
  | north g => exact na_north g
  | guide p s port => exact na_guide p s port
  | resetStart p key =>
    dsimp only [labelChars]
    repeat (first
      | (with_reducible exact na_resetKey _)
      | (with_reducible exact na_parity _)
      | (is_append; apply na_append)
      | (closed_goal; exact na_lit (by decide)))

/-- **No PROBE station label spelling contains `@`.** -/
theorem probe_noat (l : Label) : NoAt (labelSpell l) := by
  unfold NoAt
  rewrite [labelSpell_eq, String.toList_ofList]
  exact na_label l

theorem noAt_parity (p : Parity) : NoAt (paritySpell p) := by
  cases p
  · exact noAt_lit (by decide)
  · exact noAt_lit (by decide)

end Probe

/-- Split a `NoAt` goal along its append tree: PROBE labels, parity letters, numerals,
conditionals, closed literals. -/
macro "noat_tac" : tactic =>
  `(tactic| repeat (first
      | (with_reducible exact probe_noat _)
      | (with_reducible exact noAt_parity _)
      | (with_reducible exact noAt_nat _)
      | (is_append; apply noAt_append)
      | (with_reducible apply noAt_ite)
      | (closed_goal; exact noAt_lit (by decide))))

/-- Close an `Ok` goal whose label is unfolded to its spelling: a separated literal stem
(after folding the literal prefix), or no `@` along the append tree. -/
macro "ok_tac" : tactic =>
  `(tactic| first
      | (apply ok_of_stem
         (try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
           String.reduceAppend])
         stem_tac
         done)
      | (apply ok_of_noat
         noat_tac
         done))

/-! ## 3. The family layer -/

/-- Every face label of the family satisfies `Ok`. -/
abbrev FaceOk (F : Family String) : Prop := F.FaceLabelsIn (fun _ ℓ => Ok ℓ)

theorem faceOk_union {F G : Family String} (hF : FaceOk F) (hG : FaceOk G) :
    FaceOk (F.union G) := by
  intro i e l h
  cases i with
  | inl i => exact hF i e l h
  | inr i => exact hG i e l h

theorem faceOk_of_stock {F : Family String}
    (h : ∀ t ∈ F.stock, ∀ (e : Direction 3) (l : String), t e = some l → Ok l) :
    FaceOk F := by
  intro i e l hl
  exact h _ (Family.gen_mem_stock F i) e l hl

/-! ## 4. Seed block -/

/-- Every LEG source port spells in `c43-word-`. -/
theorem leg_ok (l : LegStructuralSource.Label) : Ok (LegStructuralSource.spell l) := by
  cases l <;> (try (rename_i b; cases b)) <;> dsimp only [LegStructuralSource.spell] <;> ok_tac

/-- The private root glue begins `DRP7_Q6SER_PRIVATE:`. -/
theorem root_ok : Ok Z10BStructuralSeed.privateRootGlue := by
  dsimp only [Z10BStructuralSeed.privateRootGlue]
  ok_tac

/-- **Seed block.** -/
theorem seed_ok : FaceOk Z10BStructuralSeed.family := by
  apply faceOk_of_stock
  intro τ ht e l hl
  have hleg (r : LegStructuralSource.Role) (h : LegStructuralSource.tile r e = some l) :
      Ok l := by
    obtain ⟨m, rfl⟩ := LegStructuralSource.tile_face r e _ h
    exact leg_ok m
  rw [Z10BStructuralSeed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r, _, _, rfl⟩ := (Z10BStructuralSeed.mem_support_stock τ).mp hs
    exact hleg r hl
  · rw [Z10BStructuralSeed.controllerFamily, Family.stock_ofList] at hc
    simp only [List.mem_toFinset, List.mem_map] at hc
    obtain ⟨r, _, rfl⟩ := hc
    exact hleg r hl
  · rw [Z10BStructuralSeed.mem_predecessor_stock] at hp
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Z10BStructuralSeed.predecessorTile, FamiliesSmall.mk, xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact leg_ok .predecessor)
  · rw [Z10BStructuralSeed.mem_root_stock] at hr
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Z10BStructuralSeed.rootTile, FamiliesSmall.mk, xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact root_ok)

/-! ## 5. DROP block -/

section Drop

open Q6StructuralDropSource

/-- The DROP7 relabel: `c43-r1-DRP7:…` or `DRP7:…`. -/
theorem prefix_ok (g : String) : Ok (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs
  · ok_tac
  · ok_tac

theorem bridge_ok (g : String) (k : Nat) : Ok (bridgeLabel g k) := by
  dsimp only [bridgeLabel]
  ok_tac

theorem oldLaunch_ok : Ok (DRPString.oldLaunch false) := by
  simp only [DRPString.oldLaunch, Bool.false_eq_true, ↓reduceIte]
  ok_tac

/-- The private port label is under `H`; it is a closed literal without `@`. -/
theorem portLabel_ok : Ok DRPString.portLabel := by
  dsimp only [DRPString.portLabel]
  exact ok_of_noat (noAt_lit (by decide))

theorem private_prefix_ok (g : String) : Ok ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  ok_tac

/-- **Old DROP7 writer**, read off the source fibre lemma. -/
theorem old_ok : FaceOk Z10BStructuralDrop.oldFamily := by
  apply faceOk_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Z10BStructuralDrop.oldFamily.fibre e (some l) :=
    Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Z10BStructuralReaderDrop.old_fibre_empty_of_disjoint l e
    (fun g hg => hn (hg ▸ prefix_ok g))
    (fun g k hg => hn (hg ▸ bridge_ok g k))
    (fun hg => hn (hg ▸ oldLaunch_ok))] at hm
  exact Finset.notMem_empty _ hm

/-- **Private DROP7 writer**, by the same fibre argument. -/
theorem private_ok : FaceOk Z10BStructuralDrop.privateFamily := by
  apply faceOk_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Z10BStructuralDrop.privateFamily.fibre e (some l) :=
    Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Z10BStructuralReaderDrop.private_fibre_empty_of_disjoint l e
    (fun hg => hn (hg ▸ portLabel_ok))
    (fun g hg => hn (hg ▸ private_prefix_ok g))] at hm
  exact Finset.notMem_empty _ hm

/-- **DROP block.** -/
theorem drop_ok : FaceOk Z10BStructuralDrop.family :=
  faceOk_union old_ok private_ok

end Drop

/-! ## 6. Core -/

theorem reset_namespace_ok (l : String) :
    Ok (Q6StructuralWorkingReset.namespaceReset l) := by
  dsimp only [Q6StructuralWorkingReset.namespaceReset]
  ok_tac

/-- The tail entry is the reset entry `c43-r1-reset-start[o,Q6SER-complete]`, under `H`: a
closed literal without `@`. The other first labels are in the working-reset namespace. -/
theorem reset_first_ok (a : Q6StructuralStitch.ResetPhase) :
    Ok (Q6StructuralWorkingReset.firstLabel a) := by
  cases a <;> dsimp only [Q6StructuralWorkingReset.firstLabel,
    Q6StructuralWorkingReset.resetEntry, Q6StructuralWorkingReset.namespaceReset] <;> ok_tac

theorem reset_final_ok (a : Q6StructuralStitch.ResetPhase) :
    Ok (Q6StructuralWorkingReset.finalLabel a) := by
  cases a <;> dsimp only [Q6StructuralWorkingReset.finalLabel,
    Q6StructuralWorkingReset.returnEntry, Q6StructuralWorkingReset.namespaceReset] <;> ok_tac

theorem reset_edge_ok (a : Q6StructuralStitch.ResetPhase) (k : Nat) :
    Ok (Q6StructuralWorkingReset.edge a k) := by
  dsimp only [Q6StructuralWorkingReset.edge, Q6StructuralWorkingReset.namespaceReset]
  ok_tac

/-- Every working-reset role face. -/
theorem reset_role_ok (r : Q6StructuralWorkingReset.ResetRole) (e : Direction 3)
    (l : String) (h : Q6StructuralWorkingReset.faces r e = some l) : Ok l := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    simp only [Q6StructuralWorkingReset.faces, Q6StructuralWorkingReset.resetTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_ok _
      | with_reducible exact reset_final_ok _
      | with_reducible exact reset_edge_ok _ _
  | inr b =>
    cases b <;>
      simp only [Q6StructuralWorkingReset.faces, Q6StructuralWorkingReset.resetFork,
        Bool.false_eq_true, ↓reduceIte] at h <;>
      split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_ok _
      | with_reducible exact reset_namespace_ok _

theorem return_port_ok (a : Q6StructuralReturn.Port) :
    Ok (Q6StructuralReturn.spell a) := by
  cases a <;> dsimp only [Q6StructuralReturn.spell, Q6StructuralReturn.lab] <;> ok_tac

theorem noAt_phaseStem (p : Bool) (ph : Q6StructuralProbeResetLN.Phase) :
    NoAt (Q6StructuralProbeResetLN.phaseStem p ph) := by
  cases ph <;> dsimp only [Q6StructuralProbeResetLN.phaseStem] <;> noat_tac

/-- The PROBE reset ports: append trees of closed literals, the parity letter and a decimal
numeral, or the PROBE launch label; none contains `@`. -/
theorem probe_reset_port_noat (a : Q6StructuralProbeResetLN.Port) :
    NoAt (Q6StructuralProbeResetLN.spell a) := by
  cases a with
  | launch b => exact probe_noat (.north (.lo (!b) .head 3))
  | edge p ph i =>
    dsimp only [Q6StructuralProbeResetLN.spell]
    exact noAt_append (noAt_append (noAt_append (noAt_append (noAt_lit (by decide))
      (noAt_phaseStem p ph)) (noAt_lit (by decide))) (noAt_nat i)) (noAt_lit (by decide))
  | _ => dsimp only [Q6StructuralProbeResetLN.spell]; noat_tac

theorem seal_port_ok (a : Q6StructuralSealLN.Port) :
    Ok (Q6StructuralSealLN.spell a) := by
  cases a with
  | launch => exact ok_of_noat (probe_noat (.north (.lo false .head 3)))
  | _ => dsimp only [Q6StructuralSealLN.spell, Q6StructuralSealLN.oddNamespace,
      Q6StructuralWorkingReset.resetEntry, Q6StructuralWorkingReset.returnExit]; ok_tac

theorem side0_noat : NoAt "#side0" := noAt_lit (by decide)

/-- **Core.** The odd Q6SER station labels by the hypothesis `hN`; the PROBE repair only
appends `#side0`. -/
theorem core_ok (hN : ∀ l : Q6StructuralReader.Label,
      '@' ∉ (Q6StructuralSpelling.labelSpell l).toList) :
    FaceOk Z10BStructuralCore.coreFamily := by
  intro i e l h
  rcases i with i | i | i | i | i | i
  · change (Q6StructuralOddFamily.stationTile i e).map
      Q6StructuralSpelling.labelSpell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ok_of_noat (hN m)
  · obtain ⟨r, hr⟩ := Q6StructuralWorkingReset.recipe.gen_surjective i
    change Q6StructuralWorkingReset.recipe.gen i e = some l at h
    rw [← hr] at h
    exact reset_role_ok r e l h
  · obtain ⟨r, hr⟩ := Q6StructuralReturn.recipe.gen_surjective i
    change Q6StructuralReturn.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Q6StructuralReturn.typedFaces r e).map Q6StructuralReturn.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact return_port_ok m
  · obtain ⟨r, hr⟩ := Q6StructuralSealLN.recipe.gen_surjective i
    change Q6StructuralSealLN.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Q6StructuralSealLN.typedFaces r e).map Q6StructuralSealLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact seal_port_ok m
  · change Z10BStructuralProbe.repair (Q6StructuralProbeFamily.stringFamily.gen i) e = some l at h
    have hbase : ∀ f m, (Q6StructuralProbeFamily.stringFamily.gen i) f = some m → NoAt m := by
      intro f m hm
      obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp hm
      exact probe_noat a
    unfold Z10BStructuralProbe.repair at h
    split at h
    · simp only [Q6InventoryRepair.sideZeroFork] at h
      split_ifs at h
      · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ok_of_noat (noAt_append (hbase _ m hm) side0_noat)
      · exact ok_of_noat (hbase e l h)
    · exact ok_of_noat (hbase e l h)
  · change (Q6StructuralProbeResetLN.typedFaces i.val e).map
      Q6StructuralProbeResetLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ok_of_noat (probe_reset_port_noat m)

/-! ## 7. The base -/

/-- **The complete Z10B source base**, generator form. -/
theorem base_ok (hN : ∀ l : Q6StructuralReader.Label,
      '@' ∉ (Q6StructuralSpelling.labelSpell l).toList) :
    FaceOk Z10BStructural.base :=
  faceOk_union seed_ok (faceOk_union drop_ok (core_ok hN))

/-- **The complete Z10B source base**, stock form: a face label of a source tile that begins
with a head of `H` contains no `@`. -/
theorem base_stock_ok (hN : ∀ l : Q6StructuralReader.Label,
      '@' ∉ (Q6StructuralSpelling.labelSpell l).toList) :
    ∀ y ∈ Z10BStructural.base.stock, ∀ (d : Direction 3) (ℓ : String),
      y d = some ℓ → HeadIn H ℓ → '@' ∉ ℓ.toList := by
  intro y hy d ℓ hℓ
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp hy
  exact base_ok hN i d ℓ hℓ

end Tile.Section4.Round3.OwnedBaseAtWalk

#print axioms Tile.Section4.Round3.OwnedBaseAtWalk.P_sep
#print axioms Tile.Section4.Round3.OwnedBaseAtWalk.probe_noat
#print axioms Tile.Section4.Round3.OwnedBaseAtWalk.seed_ok
#print axioms Tile.Section4.Round3.OwnedBaseAtWalk.drop_ok
#print axioms Tile.Section4.Round3.OwnedBaseAtWalk.core_ok
#print axioms Tile.Section4.Round3.OwnedBaseAtWalk.base_stock_ok
