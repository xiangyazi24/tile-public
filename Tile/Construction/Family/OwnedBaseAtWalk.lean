/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Seed.ForeignLabelCensusFrameZero
import Tile.Construction.Family.OwnedFamOddHeads
import Tile.Construction.Passes.Lift.SpellChars
import Tile.Construction.Prefix.NorthStationHeads

/-!
# The Z10B source base: a label under an odd-Q6SER head contains no `@`

For the head list `H` (the fine odd heads by their grammar,
`Tile.Construction.Prefix.NorthStationHeads.oddHeadsL`; it equals
`Tile.Construction.Family.OwnedFrameZero.oddHeads`,
`Tile.Construction.Family.OwnedBaseAt.walk_heads`), `Ok ℓ` says: if `ℓ` begins with a head of `H`
then the frame delimiter `@` does not occur in `ℓ`. `base_ok` proves `Ok` for every face label of
the Z10B source base

  `Tile.Construction.FrameZero.Seed.family ∪ (Tile.Construction.FrameZero.Drop.family ∪
  Tile.Construction.FrameZero.Core.coreFamily)`

by the structural walk of `Tile.Construction.Seed.ForeignLabelCensusFrameZero` (same tile and family
layer, one case per generator constructor). Each leaf is closed in one of two ways:

* **stem**: the spelling begins with a literal stem of `P` and every stem of `P` is
  prefix-incomparable with every head of `H` (`P_sep`, a closed literal fact), so the label is
  not under `H` at all. This covers the LEG labels, the private root glue, both DROP7 relabel
  forms, the DROP7 bridge labels, the old launch, the private-prefixed labels, the working
  reset namespace, the periodic and direct return labels and the odd seal namespace. These
  spellings carry arbitrary string parameters, so "no `@`" is not available for them.
* **no `@`**: the spelling is an append tree of closed literals, decimal numerals and parity
  letters (the private port label, the reset entry, the PROBE reset ports), or a PROBE station
  label (character grammar `Tile.Construction.Passes.Lift.SpellChars.labelChars`, `probe_noat`), or
  an odd Q6SER station label (the hypothesis `hN`, the statement
  `Tile.Construction.Family.OwnedFrameZero.OddNoAt`).

The PROBE repair appends `#side0`, which keeps "no `@`". No stock or generated table is
inspected. No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedBaseAtWalk

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Labels.Inventory
open Tile.Checker.TreeStock (xm xp ym yp zm zp)
open Tile.Construction.Family.OwnedCore
open Tile.Construction.Family.OwnedFamHeads
open Tile.Construction.Family.OwnedFamOddHeads

/-! ## 1. Heads, stems, the predicate -/

/-- The fine odd-Q6SER heads, as the strings of the grammar heads
`Tile.Construction.Prefix.NorthStationHeads.oddHeadsL` (the same list as
`Tile.Construction.Family.OwnedFrameZero.oddHeads`,
`Tile.Construction.Family.OwnedBaseAt.walk_heads`). -/
def H : List String := Tile.Construction.Prefix.NorthStationHeads.oddHeadsL.map String.ofList

/-- The character lists of `H` are the grammar heads. -/
theorem H_toList : H.map String.toList = Tile.Construction.Prefix.NorthStationHeads.oddHeadsL :=
  Tile.Construction.Prefix.NorthStationHeads.map_toList_ofList _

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

/-- Every stem of `P` is prefix-incomparable with every grammar head (closed literals). -/
theorem P_charSep : ∀ p ∈ P, ∀ c ∈ Tile.Construction.Prefix.NorthStationHeads.oddHeadsL,
    ¬ p.toList <+: c ∧ ¬ c <+: p.toList := by
  decide +kernel

/-- Every stem of `P` is prefix-incomparable with every head of `H`. -/
theorem P_sep : ∀ p ∈ P, Sep p H := fun p hp =>
  Tile.Construction.Prefix.NorthStationHeads.sep_of_charSep H_toList (P_charSep p hp)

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
  rw [Tile.Construction.Passes.Lift.SpellChars.toString_eq, String.toList_ofList]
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

open Tile.Construction.Prefix.State (bitsCode)
open Tile.Construction.Prefix.ProbeState
open Tile.Construction.Prefix.ProbeReader
open Tile.Construction.Passes.Lift.SpellChars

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
  exact h _ (Tile.Construction.Family.Family.gen_mem_stock F i) e l hl

/-! ## 4. Seed block -/

/-- Every LEG source port spells in `c43-word-`. -/
theorem leg_ok (l : Tile.Construction.Labels.LegSource.Label) :
    Ok (Tile.Construction.Labels.LegSource.spell l) := by
  cases
      l <;> (try (rename_i b; cases
              b)) <;> dsimp only [Tile.Construction.Labels.LegSource.spell] <;> ok_tac

/-- The private root glue begins `DRP7_Q6SER_PRIVATE:`. -/
theorem root_ok : Ok Tile.Construction.FrameZero.Seed.privateRootGlue := by
  dsimp only [Tile.Construction.FrameZero.Seed.privateRootGlue]
  ok_tac

/-- **Seed block.** -/
theorem seed_ok : FaceOk Tile.Construction.FrameZero.Seed.family := by
  apply faceOk_of_stock
  intro τ ht e l hl
  have hleg (r : Tile.Construction.Labels.LegSource.Role)
      (h : Tile.Construction.Labels.LegSource.tile r e = some l) :
      Ok l := by
    obtain ⟨m, rfl⟩ := Tile.Construction.Labels.LegSource.tile_face r e _ h
    exact leg_ok m
  rw [Tile.Construction.FrameZero.Seed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r, _, _, rfl⟩ := (Tile.Construction.FrameZero.Seed.mem_support_stock τ).mp hs
    exact hleg r hl
  · rw [Tile.Construction.FrameZero.Seed.controllerFamily,
      Tile.Construction.Family.Family.stock_ofList] at hc
    simp only [List.mem_toFinset, List.mem_map] at hc
    obtain ⟨r, _, rfl⟩ := hc
    exact hleg r hl
  · rw [Tile.Construction.FrameZero.Seed.mem_predecessor_stock] at hp
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.predecessorTile,
          Tile.Construction.Family.FamiliesSmall.mk, xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact leg_ok .predecessor)
  · rw [Tile.Construction.FrameZero.Seed.mem_root_stock] at hr
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.rootTile, Tile.Construction.Family.FamiliesSmall.mk,
          xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact root_ok)

/-! ## 5. DROP block -/

section Drop

open Tile.Construction.Prefix.DropSource

/-- The DROP7 relabel: `c43-r1-DRP7:…` or `DRP7:…`. -/
theorem prefix_ok (g : String) : Ok (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs
  · ok_tac
  · ok_tac

theorem bridge_ok (g : String) (k : Nat) : Ok (bridgeLabel g k) := by
  dsimp only [bridgeLabel]
  ok_tac

theorem oldLaunch_ok : Ok (Tile.Construction.Labels.DRPString.oldLaunch false) := by
  simp only [Tile.Construction.Labels.DRPString.oldLaunch, Bool.false_eq_true, ↓reduceIte]
  ok_tac

/-- The private port label is under `H`; it is a closed literal without `@`. -/
theorem portLabel_ok : Ok Tile.Construction.Labels.DRPString.portLabel := by
  dsimp only [Tile.Construction.Labels.DRPString.portLabel]
  exact ok_of_noat (noAt_lit (by decide))

theorem private_prefix_ok (g : String) : Ok ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  ok_tac

/-- **Old DROP7 writer**, read off the source fibre lemma. -/
theorem old_ok : FaceOk Tile.Construction.FrameZero.Drop.oldFamily := by
  apply faceOk_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.oldFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.old_fibre_empty_of_disjoint l e
    (fun g hg => hn (hg ▸ prefix_ok g))
    (fun g k hg => hn (hg ▸ bridge_ok g k))
    (fun hg => hn (hg ▸ oldLaunch_ok))] at hm
  exact Finset.notMem_empty _ hm

/-- **Private DROP7 writer**, by the same fibre argument. -/
theorem private_ok : FaceOk Tile.Construction.FrameZero.Drop.privateFamily := by
  apply faceOk_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.privateFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.private_fibre_empty_of_disjoint l e
    (fun hg => hn (hg ▸ portLabel_ok))
    (fun g hg => hn (hg ▸ private_prefix_ok g))] at hm
  exact Finset.notMem_empty _ hm

/-- **DROP block.** -/
theorem drop_ok : FaceOk Tile.Construction.FrameZero.Drop.family :=
  faceOk_union old_ok private_ok

end Drop

/-! ## 6. Core -/

theorem reset_namespace_ok (l : String) :
    Ok (Tile.Construction.Prefix.WorkingReset.namespaceReset l) := by
  dsimp only [Tile.Construction.Prefix.WorkingReset.namespaceReset]
  ok_tac

/-- The tail entry is the reset entry `c43-r1-reset-start[o,Q6SER-complete]`, under `H`: a
closed literal without `@`. The other first labels are in the working-reset namespace. -/
theorem reset_first_ok (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    Ok (Tile.Construction.Prefix.WorkingReset.firstLabel a) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.WorkingReset.firstLabel,
    Tile.Construction.Prefix.WorkingReset.resetEntry,
        Tile.Construction.Prefix.WorkingReset.namespaceReset] <;> ok_tac

theorem reset_final_ok (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    Ok (Tile.Construction.Prefix.WorkingReset.finalLabel a) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.WorkingReset.finalLabel,
    Tile.Construction.Prefix.WorkingReset.returnEntry,
        Tile.Construction.Prefix.WorkingReset.namespaceReset] <;> ok_tac

theorem reset_edge_ok (a : Tile.Construction.Prefix.Stitch.ResetPhase) (k : Nat) :
    Ok (Tile.Construction.Prefix.WorkingReset.edge a k) := by
  dsimp only [Tile.Construction.Prefix.WorkingReset.edge,
      Tile.Construction.Prefix.WorkingReset.namespaceReset]
  ok_tac

/-- Every working-reset role face. -/
theorem reset_role_ok (r : Tile.Construction.Prefix.WorkingReset.ResetRole) (e : Direction 3)
    (l : String) (h : Tile.Construction.Prefix.WorkingReset.faces r e = some l) : Ok l := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    simp only [Tile.Construction.Prefix.WorkingReset.faces,
        Tile.Construction.Prefix.WorkingReset.resetTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_ok _
      | with_reducible exact reset_final_ok _
      | with_reducible exact reset_edge_ok _ _
  | inr b =>
    cases b <;>
      simp only [Tile.Construction.Prefix.WorkingReset.faces,
          Tile.Construction.Prefix.WorkingReset.resetFork,
        Bool.false_eq_true, ↓reduceIte] at h <;>
      split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_ok _
      | with_reducible exact reset_namespace_ok _

theorem return_port_ok (a : Tile.Construction.Prefix.Return.Port) :
    Ok (Tile.Construction.Prefix.Return.spell a) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.Return.spell,
                  Tile.Construction.Prefix.Return.lab] <;> ok_tac

theorem noAt_phaseStem (p : Bool) (ph : Tile.Construction.Prefix.ProbeResetLN.Phase) :
    NoAt (Tile.Construction.Prefix.ProbeResetLN.phaseStem p ph) := by
  cases ph <;> dsimp only [Tile.Construction.Prefix.ProbeResetLN.phaseStem] <;> noat_tac

/-- The PROBE reset ports: append trees of closed literals, the parity letter and a decimal
numeral, or the PROBE launch label; none contains `@`. -/
theorem probe_reset_port_noat (a : Tile.Construction.Prefix.ProbeResetLN.Port) :
    NoAt (Tile.Construction.Prefix.ProbeResetLN.spell a) := by
  cases a with
  | launch b => exact probe_noat (.north (.lo (!b) .head 3))
  | edge p ph i =>
    dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
    exact noAt_append (noAt_append (noAt_append (noAt_append (noAt_lit (by decide))
      (noAt_phaseStem p ph)) (noAt_lit (by decide))) (noAt_nat i)) (noAt_lit (by decide))
  | _ => dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]; noat_tac

theorem seal_port_ok (a : Tile.Construction.Prefix.SealLN.Port) :
    Ok (Tile.Construction.Prefix.SealLN.spell a) := by
  cases a with
  | launch => exact ok_of_noat (probe_noat (.north (.lo false .head 3)))
  | _ => dsimp only [Tile.Construction.Prefix.SealLN.spell,
      Tile.Construction.Prefix.SealLN.oddNamespace,
      Tile.Construction.Prefix.WorkingReset.resetEntry,
          Tile.Construction.Prefix.WorkingReset.returnExit]; ok_tac

theorem side0_noat : NoAt "#side0" := noAt_lit (by decide)

/-- **Core.** The odd Q6SER station labels by the hypothesis `hN`; the PROBE repair only
appends `#side0`. -/
theorem core_ok (hN : ∀ l : Tile.Construction.Prefix.PrefixStructuralReader.Label,
      '@' ∉ (Tile.Construction.Prefix.Spelling.labelSpell l).toList) :
    FaceOk Tile.Construction.FrameZero.Core.coreFamily := by
  intro i e l h
  rcases i with i | i | i | i | i | i
  · change (Tile.Construction.Prefix.OddFamily.stationTile i e).map
      Tile.Construction.Prefix.Spelling.labelSpell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ok_of_noat (hN m)
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.WorkingReset.recipe.gen_surjective i
    change Tile.Construction.Prefix.WorkingReset.recipe.gen i e = some l at h
    rw [← hr] at h
    exact reset_role_ok r e l h
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.Return.recipe.gen_surjective i
    change Tile.Construction.Prefix.Return.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Tile.Construction.Prefix.Return.typedFaces r e).map
        Tile.Construction.Prefix.Return.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact return_port_ok m
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.SealLN.recipe.gen_surjective i
    change Tile.Construction.Prefix.SealLN.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Tile.Construction.Prefix.SealLN.typedFaces r e).map
        Tile.Construction.Prefix.SealLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact seal_port_ok m
  · change Tile.Construction.FrameZero.Probe.repair
      (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) e = some l at h
    have hbase : ∀ f m, (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) f = some m →
        NoAt m := by
      intro f m hm
      obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp hm
      exact probe_noat a
    unfold Tile.Construction.FrameZero.Probe.repair at h
    split at h
    · simp only [Tile.Construction.Prefix.InventoryRepair.sideZeroFork] at h
      split_ifs at h
      · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ok_of_noat (noAt_append (hbase _ m hm) side0_noat)
      · exact ok_of_noat (hbase e l h)
    · exact ok_of_noat (hbase e l h)
  · change (Tile.Construction.Prefix.ProbeResetLN.typedFaces i.val e).map
      Tile.Construction.Prefix.ProbeResetLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ok_of_noat (probe_reset_port_noat m)

/-! ## 7. The base -/

/-- **The complete Z10B source base**, generator form. -/
theorem base_ok (hN : ∀ l : Tile.Construction.Prefix.PrefixStructuralReader.Label,
      '@' ∉ (Tile.Construction.Prefix.Spelling.labelSpell l).toList) :
    FaceOk Tile.Construction.FrameZero.Z10BStructural.base :=
  faceOk_union seed_ok (faceOk_union drop_ok (core_ok hN))

/-- **The complete Z10B source base**, stock form: a face label of a source tile that begins
with a head of `H` contains no `@`. -/
theorem base_stock_ok (hN : ∀ l : Tile.Construction.Prefix.PrefixStructuralReader.Label,
      '@' ∉ (Tile.Construction.Prefix.Spelling.labelSpell l).toList) :
    ∀ y ∈ Tile.Construction.FrameZero.Z10BStructural.base.stock, ∀ (d : Direction 3) (ℓ : String),
      y d = some ℓ → HeadIn H ℓ → '@' ∉ ℓ.toList := by
  intro y hy d ℓ hℓ
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hy
  exact base_ok hN i d ℓ hℓ

end Tile.Construction.Family.OwnedBaseAtWalk

#print axioms Tile.Construction.Family.OwnedBaseAtWalk.P_sep
#print axioms Tile.Construction.Family.OwnedBaseAtWalk.probe_noat
#print axioms Tile.Construction.Family.OwnedBaseAtWalk.seed_ok
#print axioms Tile.Construction.Family.OwnedBaseAtWalk.drop_ok
#print axioms Tile.Construction.Family.OwnedBaseAtWalk.core_ok
#print axioms Tile.Construction.Family.OwnedBaseAtWalk.base_stock_ok
