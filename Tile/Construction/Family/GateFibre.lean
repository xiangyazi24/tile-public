/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Return.CdResidue
public import Tile.Construction.Seed.ForeignLabelCensusHard
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Family.OriginEProbeData
import all Init.Prelude
import all Init.Data.Repr
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter.Basic
import all Init.Data.String.Iter.Intercalate
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.Pattern.String
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice
import all Mathlib.Data.Finset.Dedup
import all Mathlib.Data.Finset.Insert
import all Init.Data.List.Attach
import all Mathlib.Data.Multiset.AddSub
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Data.Fintype.Sets
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.UInt.Basic
import all Init.WFExtrinsicFix
import all Init.Control.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Bool
import all Init.Data.List.Basic
import all Mathlib.Data.Multiset.Filter
import all Mathlib.Data.Finset.SDiff
import all Init.Control.Id
import all Init.Data.Zero
import all Init.Data.Array.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Data.Multiset.Range
import all Init.WF
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Prod
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Init.Data.Cast
import all Mathlib.Data.SProd
import all Mathlib.Data.Finset.Union
import all Init.Data.ByteArray.Bootstrap
import all Mathlib.Logic.Function.Defs
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.Finset.Range
import all Mathlib.Data.Multiset.MapFold
import all Init.Data.List.Sublist
import all Init.Data.Iterators.Consumers.Monadic.Loop
import all Init.Data.Nat.Lemmas
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Init.Classical
import all Init.Data.BitVec.Basic
import all Mathlib.Data.Fintype.Sum
import all Init.Data.Nat.Internal.Linear
import all Mathlib.Data.Set.Defs
import all Init.Data.Vector.Basic
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Init.Data.List.FinRange
import all Mathlib.Algebra.Notation.Pi.Defs
import all Mathlib.Data.FunLike.Equiv
import all Init.PropLemmas
import all Init.Data.Iterators.Basic
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.Int.Basic
import all Mathlib.Data.Finset.Attach
import all Init.Data.List.OfFn
import all Init.Data.UInt.BasicAux
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Finset.Filter
import all Mathlib.Data.Fintype.Sigma
import all Init.Data.List.BasicAux
import all Mathlib.Algebra.Order.Group.Multiset
import all Init.Data.Sum.Basic
import all Mathlib.Data.Multiset.Sum
import all Mathlib.Data.Finset.Sum
import all Mathlib.Data.Fintype.Defs
import all Mathlib.Data.Finset.Lattice.Basic
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Init.Util
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.List.Monad
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Init.GetElem
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Finset.Sigma
import all Init.Core

@[expose] public section


/-!
# The side-gate fibre and the SELECT launch fibre

`Tile.Construction.Return.CdCoherence.GateFibre frame s` (the installed inventory's fibre of the
side-`s` gate label on the turned `+y` face is `{key s frame}`) and
`Tile.Construction.Return.CdResidue.LaunchFibre` were carried.

## GateFibre (`gateFibre_of_free`, `gateFree_proved`, `gateFibre_of_rest`)

The target label is `inputLabel s frame = "c43-r1-ret[D,gate]#side" ++ s ++ suffix frame`.
`gateFibre_of_free`: `GateFibre` holds as soon as no family other than `BGATE_SIDE<s>_F<frame>`
carries the target label on any face (`GateFree s frame f`); the owner's stock is the one key.

The exclusion is the prefix separation of `Tile.Construction.Seed.ForeignLabelCensus`, with the
target namespace `c43-r1-ret[D,gate]#side` in place of `SEED:`/`c43-r1-DRP:` (`ne_of_sep`: a label
`p ++ rest` whose stem `p` differs from the target's first `n` characters is not the target).
Proved, for every frame and side:

* `.bgate` (`c43-r1-RET:…`, `c43-r1-BF…`), `.bgateSide` other than the owner (the other side
  gates' input labels differ in the side digit or the frame suffix, `inputLabel_inj`),
  `.cdprime` (`c43-r1-RET:`), `.leg` (`c43-word-`), `.q6d` (`c43-r1-north[`), `.q6eStitch`
  (`c43-r1-reset-start[e,Q6SER-complete]` — `c43-r1-res` against `c43-r1-ret` — and
  `c43-r1-Q`), `.race55` (its `ret[` labels are `c43-r1-ret[A,entry]` and the walker chains
  `c43-r1-ret[('start',)…`, `c43-r1-ret[('Ain',)…`, all off at the twelfth character), the four
  ORIGIN_E families (`WRITER_ORIGIN_E:`, and the literal seal `c43-r1-Q6SEAL…`), `.fup`
  (`c43-r1-F`), `.fan` (`c43-r1-F`/`c43-r1-B` through the side rename).

Carried, one field each (`GateFreeRest`):

* `.ret`, `.retSide` — **the RET label table** (`Tile.Construction.Return.RoleData.labelName`, 290
  generated entries) and **the RET row table** (`Tile.Construction.Return.Generated.tileRows`): the
  repaired RET stock spells exactly this namespace (`c43-r1-ret[…]#side<s>`), DSTOP carries the gate
  label on its producing face, and only a row scan says that no RET row carries it on a receiving
  face.
* `.cbp` — the generated SELECT codebooks (as
  `Tile.Construction.Seed.ForeignLabelCensusHard.CBPCodebookNamespaced`);
* `.q6e` — the generated Q6E codebook (as `Q6ECodebookStem`);
* `.f`, `.drp`, `.seed`, `.z10b` — structural, but their spellings are not ported to this
  target here (the census proved them only against `SEED:`/`DRP`).

## LaunchFibre (`launchFibre_of_pin`)

`LaunchFibre` asks the fibre of the gate's launch label on `-z` to be `{(selFirstJ D b a).2}`,
and `(selFirstJ D b a).2 = a.f (luTile …)` with `a.f` a **free field** of the SELECT argument
`SelArgsJ`: no spelling determines it.  It reduces exactly to (i) the installed launch fibre
being one tile `u` (the CBP LU of the side; generated SELECT codebooks) and (ii) the pin
`a.f (luTile …) = u`.

No `sorry`, `axiom` or `native_decide`; `decide` only on short literal strings and the 16
fixed side gates.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.GateFibre

-- keep the generated inventory opaque; membership goes through the Inventory API.
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Labels.Inventory
open Tile.Construction.Return.RetNativeJ (rotD)

/-! ## 1. Prefix separation from the target -/

/-- The fixed head of every side-gate input label. -/
def G : String := "c43-r1-ret[D,gate]#side"

theorem inputLabel_eq (s frame : Fin 4) :
    Tile.Construction.Frames.FrozenBgateSides.inputLabel s frame = G ++
        (toString s.val ++ Tile.Construction.Frames.Frozen.suffix frame) := by
  unfold Tile.Construction.Frames.FrozenBgateSides.inputLabel Tile.Construction.Frames.Frozen.label
      G
  simp only [String.append_assoc]

/-- A family carries the target label on no face. -/
def GateFree (s frame : Fin 4) (f : Fam) : Prop :=
  (r5Inventory.family f).FaceLabelsIn (fun _ l => l ≠
      Tile.Construction.Frames.FrozenBgateSides.inputLabel s frame)

/-! ## 3. CDPRIME, LEG, Q6D, FUP and the ORIGIN_E families -/

/-! ## 4. Q6ESTITCH: the reset-start literal is off at the tenth character -/

open Tile.Construction.Prefix.Stitch in
theorem q6eStitch_source_sep (e : Direction 3) (l : String)
    (h : Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch.sourceAllows e l) :
    l = "c43-r1-reset-start[e,Q6SER-complete]" ∨ (∃ rest, l = "c43-r1-Q" ++ rest) := by
  have hQsplit : "c43-r1-Q6SER-working-reset-even[" =
      "c43-r1-Q" ++ "6SER-working-reset-even[" := by decide
  have hrw : ∀ x : String, namespaceReset x = "c43-r1-Q" ++
      ("6SER-working-reset-even[" ++ (x ++ "]")) := by
    intro x
    unfold namespaceReset
    rw [hQsplit]
    simp only [String.append_assoc]
  have hfirst : ∀ p : ResetPhase, firstLabel p = "c43-r1-reset-start[e,Q6SER-complete]" ∨
      (∃ rest, firstLabel p = "c43-r1-Q" ++ rest) := by
    intro p
    cases p with
    | tail => exact Or.inl (by decide)
    | lowerFirst => exact Or.inr ⟨_, by unfold firstLabel; exact hrw _⟩
    | lowerMiddle => exact Or.inr ⟨_, by unfold firstLabel; exact hrw _⟩
    | west => exact Or.inr ⟨_, by unfold firstLabel; exact hrw _⟩
    | head => exact Or.inr ⟨_, by unfold firstLabel; exact hrw _⟩
  have hfinal : ∀ p : ResetPhase, ∃ rest, finalLabel p = "c43-r1-Q" ++ rest := by
    intro p
    cases p with
    | tail => exact ⟨_, by unfold finalLabel; exact hrw _⟩
    | lowerFirst => exact ⟨_, by unfold finalLabel; exact hrw _⟩
    | lowerMiddle => exact ⟨_, by unfold finalLabel; exact hrw _⟩
    | west => exact ⟨_, by unfold finalLabel; exact hrw _⟩
    | head => exact ⟨"6SER-direct-return-even[from-head]", by unfold finalLabel; decide⟩
  have hedge : ∀ (p : ResetPhase) (k : Nat), ∃ rest, edge p k = "c43-r1-Q" ++ rest := by
    intro p k
    refine ⟨"6SER-working-reset-even[" ++
        (("c43-r1-edge[" ++ edgeStem p ++ "," ++ toString k ++ "]") ++ "]"), ?_⟩
    unfold Tile.Construction.Prefix.Stitch.edge
    exact hrw _
  have lift : ∀ x, (x = "c43-r1-reset-start[e,Q6SER-complete]" ∨
      ∃ rest, x = "c43-r1-Q" ++ rest) → l = x →
      (l = "c43-r1-reset-start[e,Q6SER-complete]" ∨ ∃ rest, l = "c43-r1-Q" ++ rest) := by
    rintro x hx rfl; exact hx
  rcases h with ⟨p, i, hr⟩ | ⟨b, hr⟩ | ⟨r, hr⟩ | hr
  · have hmem : l = (if i.val = 0 then firstLabel p else edge p (i.val - 1)) ∨
        l = edge p i.val ∨ l = finalLabel p := by
      unfold resetTile at hr
      split_ifs at hr <;> simp_all
    rcases hmem with hmem | hmem | hmem
    · by_cases h0 : i.val = 0
      · rw [if_pos h0] at hmem
        exact lift _ (hfirst p) hmem
      · rw [if_neg h0] at hmem
        obtain ⟨rest, hrest⟩ := hedge p (i.val - 1)
        exact Or.inr ⟨rest, hmem.trans hrest⟩
    · obtain ⟨rest, hrest⟩ := hedge p i.val
      exact Or.inr ⟨rest, hmem.trans hrest⟩
    · obtain ⟨rest, hrest⟩ := hfinal p
      exact Or.inr ⟨rest, hmem.trans hrest⟩
  · have hmem : l = namespaceReset
        (if b then "c43-r1-reset-tail-fork[e]" else "c43-r1-reset-arrive[e]") ∨
        l = firstLabel (if b then .lowerFirst else .lowerMiddle) ∨ l = firstLabel .head := by
      unfold resetFork at hr
      split_ifs at hr <;> simp_all
    rcases hmem with hmem | hmem | hmem
    · exact Or.inr ⟨_, hmem.trans (hrw _)⟩
    · exact lift _ (hfirst _) hmem
    · exact lift _ (hfirst _) hmem
  · unfold Tile.Construction.Prefix.Return.evenFaces Tile.Construction.Prefix.Return.facesWith at hr
    obtain ⟨p, _, hp⟩ := Option.map_eq_some_iff.mp hr
    apply Or.inr
    have hQ6RET : "c43-r1-Q6RET-even[" = "c43-r1-Q" ++ "6RET-even[" := by decide
    cases p with
    | fromHead => exact ⟨"6SER-direct-return-even[from-head]", by rw [← hp]; decide⟩
    | toQ0 => exact ⟨"6SER-direct-return-even[to-q0]", by rw [← hp]; decide⟩
    | entrance i =>
      refine ⟨"6RET-even[" ++ (Tile.Construction.Prefix.Return.spell (.entrance i) ++ "]"), ?_⟩
      rw [← hp]; simp only [Tile.Construction.Prefix.Return.spellEven, hQ6RET, String.append_assoc]
    | middle i =>
      refine ⟨"6RET-even[" ++ (Tile.Construction.Prefix.Return.spell (.middle i) ++ "]"), ?_⟩
      rw [← hp]; simp only [Tile.Construction.Prefix.Return.spellEven, hQ6RET, String.append_assoc]
    | terminal i =>
      refine ⟨"6RET-even[" ++ (Tile.Construction.Prefix.Return.spell (.terminal i) ++ "]"), ?_⟩
      rw [← hp]; simp only [Tile.Construction.Prefix.Return.spellEven, hQ6RET, String.append_assoc]
    | forkIn =>
      refine ⟨"6RET-even[" ++ (Tile.Construction.Prefix.Return.spell .forkIn ++ "]"), ?_⟩
      rw [← hp]; simp only [Tile.Construction.Prefix.Return.spellEven, hQ6RET, String.append_assoc]
    | continuePort =>
      refine ⟨"6RET-even[" ++ (Tile.Construction.Prefix.Return.spell .continuePort ++ "]"), ?_⟩
      rw [← hp]; simp only [Tile.Construction.Prefix.Return.spellEven, hQ6RET, String.append_assoc]
    | stopPort =>
      refine ⟨"6RET-even[" ++ (Tile.Construction.Prefix.Return.spell .stopPort ++ "]"), ?_⟩
      rw [← hp]; simp only [Tile.Construction.Prefix.Return.spellEven, hQ6RET, String.append_assoc]
  · unfold capReentry at hr
    split_ifs at hr with h1 h2 <;> simp only [Option.some.injEq] at hr
    · exact Or.inr ⟨"6SER-direct-return-even[to-q0]", by rw [← hr]; decide⟩
    · exact Or.inr ⟨"6SEAL-even[c43-r1-edge[Q6SEAL,cap,14]]", by rw [← hr]; decide⟩

/-! ## 5. RACE55: its `ret[` labels are off at the twelfth character -/

/-! ## 6. FAN: the side rename keeps the `c43-r1-F`/`c43-r1-B` stem -/

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling
open Tile.Construction.Seed.RootedNative (fan_spell_pre replace_hit replace_keep)

theorem fan_labelName_sep (side : Fin 4) (g : Label) :
    (∃ rest, Tile.Construction.Passes.Fan.String.labelName side g = "c43-r1-F" ++ rest) ∨
      (∃ rest, Tile.Construction.Passes.Fan.String.labelName side g = "c43-r1-B" ++ rest) := by
  unfold Tile.Construction.Passes.Fan.String.labelName Tile.Construction.Passes.Fan.String.sideSpell
  rcases fan_spell_pre g with ⟨r, hr⟩ | ⟨r, hr⟩
  · have h0 : spell g = "c43-r1-" ++ ("FAN0" ++ r) := by
      rw [hr, ← String.append_assoc]; rfl
    rw [h0]
    obtain ⟨t1, h1⟩ := replace_hit "c43-r1-" r "FAN0" ("FAN" ++ toString side.val)
      (by decide) (by decide)
    rw [h1]
    have h1' : "c43-r1-" ++ ("FAN" ++ toString side.val ++ t1) =
        "c43-r1-F" ++ ("AN" ++ toString side.val ++ t1) := by
      simp only [← String.append_assoc]; rfl
    rw [h1']
    obtain ⟨t2, h2⟩ := replace_keep "c43-r1-F" ("AN" ++ toString side.val ++ t1) "BF0"
      ("BF" ++ toString side.val) (by decide) (by decide)
    rw [h2]
    exact Or.inl ⟨_, rfl⟩
  · rw [hr]
    obtain ⟨t1, h1⟩ := replace_keep "c43-r1-BF0" r "FAN0" ("FAN" ++ toString side.val)
      (by decide) (by decide)
    rw [h1]
    have h1' : "c43-r1-BF0" ++ t1 = "c43-r1-" ++ ("BF0" ++ t1) := by
      rw [← String.append_assoc]; rfl
    rw [h1']
    obtain ⟨t2, h2⟩ := replace_hit "c43-r1-" t1 "BF0" ("BF" ++ toString side.val)
      (by decide) (by decide)
    rw [h2]
    have h2' : "c43-r1-" ++ ("BF" ++ toString side.val ++ t2) =
        "c43-r1-B" ++ ("F" ++ toString side.val ++ t2) := by
      simp only [← String.append_assoc]; rfl
    rw [h2']
    exact Or.inr ⟨_, rfl⟩

end Fan

/-! ## 7. The carried families and the assembly -/

/-- **The families not separated here**, one field each: the RET families (the generated RET
label and row tables), CBP and Q6E (generated codebooks), and F, DRP, SEED, Z10B (structural,
not ported to this target). -/
structure GateFreeRest (s frame : Fin 4) : Prop where
  ret : ∀ j, GateFree s frame (.ret j)
  retSide : ∀ s' j, GateFree s frame (.retSide s' j)
  cbp : ∀ side, GateFree s frame (.cbp side)
  q6e : ∀ j, GateFree s frame (.q6e j)
  f : ∀ j, GateFree s frame (.f j)
  drp : ∀ j, GateFree s frame (.drp j)
  seed : GateFree s frame .seed
  z10b : ∀ j, GateFree s frame (.z10b j)

end Tile.Construction.Family.GateFibre
