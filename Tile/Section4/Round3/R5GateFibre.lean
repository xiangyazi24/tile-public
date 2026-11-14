/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5CdResidue
public import Tile.Section4.Round3.R5ForeignLabelCensusHard
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Tile.Section4.Round3.PassDriverReturnGenerated
import all Tile.Section4.U4.FamilyOriginEProbeData
import all Tile.Section4.U4.FupSpellingData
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

`R5CdCoherence.GateFibre frame s` (the installed inventory's fibre of the side-`s` gate label on
the turned `+y` face is `{key s frame}`) and `R5CdResidue.LaunchFibre` were carried.

## GateFibre (`gateFibre_of_free`, `gateFree_proved`, `gateFibre_of_rest`)

The target label is `inputLabel s frame = "c43-r1-ret[D,gate]#side" ++ s ++ suffix frame`.
`gateFibre_of_free`: `GateFibre` holds as soon as no family other than `BGATE_SIDE<s>_F<frame>`
carries the target label on any face (`GateFree s frame f`); the owner's stock is the one key.

The exclusion is the prefix separation of `R5ForeignLabelCensus`, with the target namespace
`c43-r1-ret[D,gate]#side` in place of `SEED:`/`c43-r1-DRP:` (`ne_of_sep`: a label `p ++ rest`
whose stem `p` differs from the target's first `n` characters is not the target).  Proved, for
every frame and side:

* `.bgate` (`c43-r1-RET:…`, `c43-r1-BF…`), `.bgateSide` other than the owner (the other side
  gates' input labels differ in the side digit or the frame suffix, `inputLabel_inj`),
  `.cdprime` (`c43-r1-RET:`), `.leg` (`c43-word-`), `.q6d` (`c43-r1-north[`), `.q6eStitch`
  (`c43-r1-reset-start[e,Q6SER-complete]` — `c43-r1-res` against `c43-r1-ret` — and
  `c43-r1-Q`), `.race55` (its `ret[` labels are `c43-r1-ret[A,entry]` and the walker chains
  `c43-r1-ret[('start',)…`, `c43-r1-ret[('Ain',)…`, all off at the twelfth character), the four
  ORIGIN_E families (`WRITER_ORIGIN_E:`, and the literal seal `c43-r1-Q6SEAL…`), `.fup`
  (`c43-r1-F`), `.fan` (`c43-r1-F`/`c43-r1-B` through the side rename).

Carried, one field each (`GateFreeRest`):

* `.ret`, `.retSide` — **the RET label table** (`ReturnRoleData.labelName`, 290 generated
  entries) and **the RET row table** (`PassDriverReturnGenerated.tileRows`): the repaired RET
  stock spells exactly this namespace (`c43-r1-ret[…]#side<s>`), DSTOP carries the gate label on
  its producing face, and only a row scan says that no RET row carries it on a receiving face.
* `.cbp` — the generated SELECT codebooks (as `R5ForeignLabelCensusHard.CBPCodebookNamespaced`);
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

namespace Tile.Section4.Round3.R5GateFibre

-- keep the generated inventory opaque; membership goes through the Inventory API.
attribute [local irreducible] Tile.Section4.U4.Inventory.stock Tile.Section4.U4.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.U4.R5Inventory
open Tile.Section4.Round3.R5RetNativeJ (rotD)
open Tile.Section4.Round3.R5CdCoherence (GateFibre)

/-! ## 1. Prefix separation from the target -/

/-- The fixed head of every side-gate input label. -/
def G : String := "c43-r1-ret[D,gate]#side"

theorem inputLabel_eq (s frame : Fin 4) :
    FrozenBgateSideFrames.inputLabel s frame = G ++ (toString s.val ++ FrozenFrames.suffix frame) := by
  unfold FrozenBgateSideFrames.inputLabel FrozenFrames.label G
  simp only [String.append_assoc]

/-- **Prefix separation.** A label `p ++ rest` whose stem differs from the target's head in
its first `n` characters is not the target. -/
theorem ne_of_sep {l p rest : String} (s frame : Fin 4) (hl : l = p ++ rest) (n : ℕ)
    (hn1 : n ≤ p.toList.length) (hn2 : n ≤ G.toList.length)
    (hd : p.toList.take n ≠ G.toList.take n) :
    l ≠ FrozenBgateSideFrames.inputLabel s frame := by
  intro h
  apply hd
  have h1 : l.toList.take n = p.toList.take n := by
    rw [hl, String.toList_append, List.take_append_of_le_length hn1]
  have h2 : l.toList.take n = G.toList.take n := by
    rw [h, inputLabel_eq, String.toList_append, List.take_append_of_le_length hn2]
  rw [← h1, h2]

/-- A family carries the target label on no face. -/
def GateFree (s frame : Fin 4) (f : Fam) : Prop :=
  (r5Inventory.family f).FaceLabelsIn (fun _ l => l ≠ FrozenBgateSideFrames.inputLabel s frame)

/-- Every gate-grammar label (the RET input `c43-r1-RET:ret[D,gate]` or a BF launch) is off. -/
theorem gates_allows_off (j : Fin 4) (e : Direction 3) (l : String) (s frame : Fin 4)
    (h : R5LabelOwnershipR1Gates.allows j e l) : l ≠ FrozenBgateSideFrames.inputLabel s frame := by
  rcases h with hl | hl
  · exact ne_of_sep s frame (p := "c43-r1-RET:ret[D,gate]") (rest := FrozenFrames.suffix j)
      (by rw [hl]; rfl) 8 (by decide) (by decide) (by decide)
  · have hl' : l = "c43-r1-BF" ++
        (toString (FrozenBgateFrames.bfIndex j) ++
          (":north[north17[base,lo[e,e:kH.sel,3]]]" ++ FrozenFrames.suffix j)) := by
      rw [hl]; simp [FrozenFrames.label, FrozenBgateFrames.bfLaunch, String.append_assoc]
    exact ne_of_sep s frame hl' 8 (by decide) (by decide) (by decide)

theorem bgate_free (s frame j : Fin 4) : GateFree s frame (.bgate j) := by
  intro i e l h
  exact gates_allows_off j e l s frame (R5LabelOwnershipR1Gates.installed_sound j i e l h)

/-- The side gates' input labels are pairwise distinct. -/
theorem inputLabel_inj (s' j' s j : Fin 4)
    (h : FrozenBgateSideFrames.inputLabel s' j' = FrozenBgateSideFrames.inputLabel s j) :
    s' = s ∧ j' = j := by
  revert h
  fin_cases s' <;> fin_cases j' <;> fin_cases s <;> fin_cases j <;> decide

theorem bgateSide_free (s frame s' j' : Fin 4) (hne : (Fam.bgateSide s' j') ≠ .bgateSide s frame) :
    GateFree s frame (.bgateSide s' j') := by
  intro i e l h
  rcases R5LabelOwnershipR1Gates.installed_side_sound s' j' i e l h with ⟨_, hl⟩ | ⟨_, hl⟩
  · intro he
    obtain ⟨h1, h2⟩ := inputLabel_inj s' j' s frame (hl ▸ he)
    exact hne (by rw [h1, h2])
  · exact gates_allows_off _ e l s frame hl

/-! ## 3. CDPRIME, LEG, Q6D, FUP and the ORIGIN_E families -/

theorem cdprime_free (s frame j : Fin 4) : GateFree s frame (.cdprime j) := by
  intro i e l h
  change FrozenFrames.tile j (CDprimeString.base.gen i) e = some l at h
  rw [FrozenFrames.tile_apply] at h
  cases hs : CDprimeString.base.gen i
      ((FrameAction.dirPerm (Tile.Section4.Round3.QT.rhoPow j.val)).symm e) with
  | none => simp [hs] at h
  | some x =>
    have hl : FrozenFrames.label j x = l := by simpa [hs] using h
    change CDprimeSourceSpell.stringFamily.gen i _ = some x at hs
    obtain ⟨p, _, hp⟩ := CDprimeSourceSpell.stringFamily_faceLabelsIn i _ x hs
    obtain ⟨rest, hrest⟩ := R5SeedRootedNative.cdprime_base_prefix p
    have hl' : l = "c43-r1-RET:" ++ (rest ++ FrozenFrames.suffix j) := by
      rw [← hl, FrozenFrames.label, ← hp, hrest, String.append_assoc]
    exact ne_of_sep s frame hl' 8 (by decide) (by decide) (by decide)

theorem leg_free (s frame j : Fin 4) : GateFree s frame (.leg j) := by
  unfold GateFree
  change (if j.val = 0 then FamiliesSmall.legFamily
    else FrozenFrameFamilies.frame .leg j).FaceLabelsIn _
  by_cases hj : j.val = 0
  · rw [if_pos hj]
    intro i e l h
    obtain ⟨rest, hrest⟩ := R5SeedRootedNative.legFamily_prefix i e l h
    exact ne_of_sep s frame hrest 5 (by decide) (by decide) (by decide)
  · rw [if_neg hj]
    intro i e l h
    change FrozenFrames.tile j (FamiliesSmall.legFamily.gen i) e = some l at h
    rw [FrozenFrames.tile_apply] at h
    cases hs : FamiliesSmall.legFamily.gen i
        ((FrameAction.dirPerm (Tile.Section4.Round3.QT.rhoPow j.val)).symm e) with
    | none => simp [hs] at h
    | some x =>
      have hl : FrozenFrames.label j x = l := by simpa [hs] using h
      obtain ⟨rest, hrest⟩ := R5SeedRootedNative.legFamily_prefix i _ x hs
      have hl' : l = "c43-word-" ++ (rest ++ FrozenFrames.suffix j) := by
        rw [← hl, FrozenFrames.label, hrest, String.append_assoc]
      exact ne_of_sep s frame hl' 5 (by decide) (by decide) (by decide)

theorem q6d_free (s frame j : Fin 4) : GateFree s frame (.q6d j) := by
  intro i e l h
  obtain ⟨x, hx, hl⟩ := R5LabelOwnershipR1Q6D.q6d_installed_sound j i e l h
  obtain ⟨p, hp⟩ := hx
  rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · have hl' : l = "c43-r1-north[north17[base," ++
          ("ln[" ++ Tile.Section4.Round3.Q6StructuralSpelling.paritySpell p ++ "," ++
            Tile.Section4.Round3.Q6StructuralSpelling.stateSpell p
              Tile.Section4.Round3.Q6StructuralState.State.head ++ "," ++ Nat.repr 0 ++
            "]" ++ "]]" ++ FrozenFrames.suffix j) := by
      rw [hl, FrozenFrames.label]
      dsimp only [Tile.Section4.Round3.Q6StructuralSpelling.labelSpell,
        Tile.Section4.Round3.Q6StructuralSpelling.northPortSpell,
        Tile.Section4.Round3.Q6StructuralSpelling.northBase]
      simp [String.append_assoc]
    exact ne_of_sep s frame hl' 8 (by decide) (by decide) (by decide)
  · have hl' : l = "c43-r1-north[north17[base," ++
          ("lo[" ++ Tile.Section4.Round3.Q6StructuralSpelling.paritySpell p ++ "," ++
            Tile.Section4.Round3.Q6StructuralSpelling.stateSpell p
              Tile.Section4.Round3.Q6StructuralState.State.head ++ "," ++ Nat.repr 3 ++
            "]" ++ "]]" ++ FrozenFrames.suffix j) := by
      rw [hl, FrozenFrames.label]
      dsimp only [Tile.Section4.Round3.Q6StructuralSpelling.labelSpell,
        Tile.Section4.Round3.Q6StructuralSpelling.northPortSpell,
        Tile.Section4.Round3.Q6StructuralSpelling.northBase]
      simp [String.append_assoc]
    exact ne_of_sep s frame hl' 8 (by decide) (by decide) (by decide)

set_option backward.isDefEq.respectTransparency false in
theorem fup_free (s frame side : Fin 4) : GateFree s frame (.fup side) := by
  unfold GateFree
  change (FupString.family side).FaceLabelsIn _
  rw [show FupString.family side =
      FrozenFrames.family (FupString.outerFrame side) (FupString.sourceFamily side) from rfl,
    show FupString.sourceFamily side =
      FupRestrict.fupFamily.map (GlueLift.liftTile (FupString.labelName side)) from rfl]
  intro i e l h
  simp only [FrozenFrames.family, Family.map, Function.comp_apply, FrozenFrames.tile_apply,
    GlueLift.liftTile_apply, Option.map_map, Option.map_eq_some_iff] at h
  obtain ⟨k, _, hk⟩ := h
  obtain ⟨rest, hrest⟩ := R5SeedRootedNative.fup_labelName_prefix side k
  have hl' : l = "c43-r1-F" ++ (rest ++ FrozenFrames.suffix (FupString.outerFrame side)) := by
    rw [← hk]
    unfold FrozenFrames.label
    rw [hrest, String.append_assoc]
  exact ne_of_sep s frame hl' 8 (by decide) (by decide) (by decide)

set_option backward.isDefEq.respectTransparency false in
theorem originProbeRace_free (s frame j : Fin 4) : GateFree s frame (.originProbeRace j) := by
  unfold GateFree
  change (FamilyOriginE.probeRace j).FaceLabelsIn _
  rw [FamilyOriginE.probeRace_eq]
  intro i e l h
  simp only [Family.map, Function.comp_apply] at h
  unfold FamilyOriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨x, hx, hl⟩ := h
  simp only [FamilyOriginE.taggedFamily, Family.map, Function.comp_apply,
    GlueLift.liftTile_apply, Option.map_eq_some_iff] at hx
  obtain ⟨s0, _, hs0⟩ := hx
  have hl' : l = "WRITER_ORIGIN_E:" ++
      (s0 ++ (if j.val = 0 then "" else "@F" ++ toString j.val)) := by
    rw [← hl, ← hs0]
    unfold FamilyOriginE.tag FamilyOriginE.frameLabel
    split_ifs <;> first | rfl | exact String.append_assoc | simp
  exact ne_of_sep s frame hl' 1 (by decide) (by decide) (by decide)

set_option backward.isDefEq.respectTransparency false in
theorem originRetCd_free (s frame j : Fin 4) : GateFree s frame (.originRetCd j) := by
  unfold GateFree
  change (FamilyOriginE.retCd j).FaceLabelsIn _
  rw [FamilyOriginE.retCd_eq]
  intro i e l h
  simp only [Family.map, Function.comp_apply] at h
  unfold FamilyOriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨x, hx, hl⟩ := h
  simp only [Family.map, Function.comp_apply, GlueLift.liftTile_apply,
    Option.map_eq_some_iff] at hx
  obtain ⟨s0, _, hs0⟩ := hx
  have hl' : l = "WRITER_ORIGIN_E:" ++
      (s0 ++ (if j.val = 0 then "" else "@F" ++ toString j.val)) := by
    rw [← hl, ← hs0]
    unfold FamilyOriginE.tag FamilyOriginE.frameLabel
    split_ifs <;> first | rfl | exact String.append_assoc | simp
  exact ne_of_sep s frame hl' 1 (by decide) (by decide) (by decide)

theorem originSeal_free (s frame j : Fin 4) : GateFree s frame (.originSeal j) := by
  unfold GateFree
  change (FamilyOriginE.sealFamily j).FaceLabelsIn _
  intro i e l h
  have hmem : (FamilyOriginE.sealFamily j).gen i ∈ (FamilyOriginE.sealFamily j).stock :=
    Family.gen_mem_stock _ i
  have heq : (FamilyOriginE.sealFamily j).gen i = FamilyOriginE.rotate j FamilyOriginE.seal0 := by
    simp only [FamilyOriginE.sealFamily, Family.stock_ofList, List.mem_toFinset,
      List.mem_singleton] at hmem
    exact hmem
  rw [heq] at h
  unfold FamilyOriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨x, hx, hl⟩ := h
  simp only [FamilyOriginE.seal0, FamilyOriginE.mk] at hx
  split_ifs at hx <;> simp only [reduceCtorEq, Option.some.injEq] at hx <;> subst hx
  · have hl' : l = "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL,head,5]]" ++
        (if j.val = 0 then "" else "@F" ++ toString j.val) := by
      rw [← hl]; unfold FamilyOriginE.frameLabel; split_ifs <;>
        first | rfl | exact String.append_assoc _ _ _
    exact ne_of_sep s frame hl' 8 (by decide) (by decide) (by decide)
  · have hl' : l = "WRITER_ORIGIN_E:c43-r1-north[north17[base,lo[o,o:kPROBE6.HEAD,3]]]" ++
        (if j.val = 0 then "" else "@F" ++ toString j.val) := by
      rw [← hl]; unfold FamilyOriginE.frameLabel; split_ifs <;>
        first | rfl | exact String.append_assoc _ _ _
    exact ne_of_sep s frame hl' 1 (by decide) (by decide) (by decide)

theorem originGate_free (s frame j : Fin 4) : GateFree s frame (.originGate j) := by
  unfold GateFree
  change (FamilyOriginE.gate j).FaceLabelsIn _
  intro i e l h
  have hmem : (FamilyOriginE.gate j).gen i ∈ (FamilyOriginE.gate j).stock :=
    Family.gen_mem_stock _ i
  have heq : (FamilyOriginE.gate j).gen i = FamilyOriginE.gateTile j := by
    simp only [FamilyOriginE.gate, Family.stock_ofList, List.mem_toFinset,
      List.mem_singleton] at hmem
    exact hmem
  rw [heq] at h
  fin_cases j <;>
    (simp only [FamilyOriginE.gateTile, FamilyOriginE.mk] at h
     split_ifs at h <;>
       simp only [reduceCtorEq, Option.some.injEq] at h <;>
       subst h <;>
       exact ne_of_sep s frame (rest := "") (by rw [String.append_empty]) 8 (by decide)
         (by decide) (by decide))

/-! ## 4. Q6ESTITCH: the reset-start literal is off at the tenth character -/

open Tile.Section4.Round3 Q6StructuralStitch in
theorem q6eStitch_source_sep (e : Direction 3) (l : String)
    (h : R5LabelOwnershipR1Q6EStitch.sourceAllows e l) :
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
    unfold Q6StructuralStitch.edge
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
  · unfold Q6StructuralReturn.evenFaces Q6StructuralReturn.facesWith at hr
    obtain ⟨p, _, hp⟩ := Option.map_eq_some_iff.mp hr
    apply Or.inr
    have hQ6RET : "c43-r1-Q6RET-even[" = "c43-r1-Q" ++ "6RET-even[" := by decide
    cases p with
    | fromHead => exact ⟨"6SER-direct-return-even[from-head]", by rw [← hp]; decide⟩
    | toQ0 => exact ⟨"6SER-direct-return-even[to-q0]", by rw [← hp]; decide⟩
    | entrance i =>
      refine ⟨"6RET-even[" ++ (Q6StructuralReturn.spell (.entrance i) ++ "]"), ?_⟩
      rw [← hp]; simp only [Q6StructuralReturn.spellEven, hQ6RET, String.append_assoc]
    | middle i =>
      refine ⟨"6RET-even[" ++ (Q6StructuralReturn.spell (.middle i) ++ "]"), ?_⟩
      rw [← hp]; simp only [Q6StructuralReturn.spellEven, hQ6RET, String.append_assoc]
    | terminal i =>
      refine ⟨"6RET-even[" ++ (Q6StructuralReturn.spell (.terminal i) ++ "]"), ?_⟩
      rw [← hp]; simp only [Q6StructuralReturn.spellEven, hQ6RET, String.append_assoc]
    | forkIn =>
      refine ⟨"6RET-even[" ++ (Q6StructuralReturn.spell .forkIn ++ "]"), ?_⟩
      rw [← hp]; simp only [Q6StructuralReturn.spellEven, hQ6RET, String.append_assoc]
    | continuePort =>
      refine ⟨"6RET-even[" ++ (Q6StructuralReturn.spell .continuePort ++ "]"), ?_⟩
      rw [← hp]; simp only [Q6StructuralReturn.spellEven, hQ6RET, String.append_assoc]
    | stopPort =>
      refine ⟨"6RET-even[" ++ (Q6StructuralReturn.spell .stopPort ++ "]"), ?_⟩
      rw [← hp]; simp only [Q6StructuralReturn.spellEven, hQ6RET, String.append_assoc]
  · unfold capReentry at hr
    split_ifs at hr with h1 h2 <;> simp only [Option.some.injEq] at hr
    · exact Or.inr ⟨"6SER-direct-return-even[to-q0]", by rw [← hr]; decide⟩
    · exact Or.inr ⟨"6SEAL-even[c43-r1-edge[Q6SEAL,cap,14]]", by rw [← hr]; decide⟩

theorem q6eStitch_free (s frame j : Fin 4) : GateFree s frame (.q6eStitch j) := by
  intro i e l h
  obtain ⟨x, hx, hl⟩ := R5LabelOwnershipR1Q6EStitch.installed_sound j i e l h
  rcases q6eStitch_source_sep _ x hx with rfl | ⟨rest, hrest⟩
  · have hl' : l = "c43-r1-reset-start[e,Q6SER-complete]" ++ FrozenFrames.suffix j := by
      rw [hl, FrozenFrames.label]
    exact ne_of_sep s frame hl' 10 (by decide) (by decide) (by decide)
  · have hl' : l = "c43-r1-Q" ++ (rest ++ FrozenFrames.suffix j) := by
      rw [hl, FrozenFrames.label, hrest, String.append_assoc]
    exact ne_of_sep s frame hl' 8 (by decide) (by decide) (by decide)

/-! ## 5. RACE55: its `ret[` labels are off at the twelfth character -/

theorem race55_base_sep (b : Race55Source.BaseLabel) :
    ∃ p rest, Race55Source.baseSpell b = p ++ rest ∧
      ∃ n, n ≤ p.toList.length ∧ n ≤ G.toList.length ∧ p.toList.take n ≠ G.toList.take n := by
  have hrlab : ∀ (fam : String) (args : List String),
      SourceSpell.rlab fam args =
        "c43-r1-" ++ fam ++ "[" ++ (String.intercalate "," args ++ "]") := by
    intro fam args
    simp [SourceSpell.rlab, SourceSpell.lab, String.append_assoc]
  have hch : ∀ (c : SourceSpell.ChainFamily) (k : Nat),
      SourceSpell.chain c k = "c43-r1-ret[" ++ (c.tupleText ++ "," ++ toString k ++ "]") := by
    intro c k
    unfold SourceSpell.chain
    rw [hrlab]
    show "c43-r1-" ++ "ret" ++ "[" ++ (c.tupleText ++ "," ++ toString k ++ "]") = _
    simp only [String.append_assoc]
    rfl
  cases b with
  | guideFork p =>
    exact ⟨"c43-r1-guide-fork[", _, (by simp only [Race55Source.baseSpell, hrlab, String.append_assoc]; rfl), 8, (by decide), (by decide), (by decide)⟩
  | resetTerminal p =>
    exact ⟨"c43-r1-reset-start[", _, (by simp only [Race55Source.baseSpell, hrlab, String.append_assoc]; rfl), 10, (by decide), (by decide), (by decide)⟩
  | launchNorth p =>
    exact ⟨"c43-r1-north[", _, (by simp only [Race55Source.baseSpell, hrlab, String.append_assoc]; rfl), 8, (by decide), (by decide), (by decide)⟩
  | apexEdge p k =>
    exact ⟨"c43-r1-edge[", _, (by simp only [Race55Source.baseSpell, hrlab, String.append_assoc]; rfl), 8, (by decide), (by decide), (by decide)⟩
  | centre =>
    exact ⟨"c43-r1-R5-centre-port[", _, (by simp only [Race55Source.baseSpell, hrlab, String.append_assoc]; rfl), 8, (by decide), (by decide), (by decide)⟩
  | climb =>
    exact ⟨"c43-r1-win-climb[", _, (by simp only [Race55Source.baseSpell, hrlab, String.append_assoc]; rfl), 8, (by decide), (by decide), (by decide)⟩
  | startEdge k =>
    refine ⟨"c43-r1-ret[('start',)", "," ++ toString k.val ++ "]", ?_, 12, (by decide),
      (by decide), (by decide)⟩
    simp only [Race55Source.baseSpell, hch, String.append_assoc]
    rfl
  | aEntry =>
    exact ⟨"c43-r1-ret[A,entry]", "", (by simp only [Race55Source.baseSpell]; decide),
      12, (by decide), (by decide), (by decide)⟩
  | ainEdge0 =>
    refine ⟨"c43-r1-ret[('Ain',)", "," ++ toString 0 ++ "]", ?_, 12, (by decide),
      (by decide), (by decide)⟩
    simp only [Race55Source.baseSpell, hch, String.append_assoc]
    rfl

theorem race55_free (s frame j : Fin 4) : GateFree s frame (.race55 j) := by
  intro i e l h
  obtain ⟨g, _, hl⟩ := R5LabelOwnershipRace55.installed_sound j i e l h
  have hl0 : l = Race55Source.baseSpell g.2 ++
      ("#side" ++ toString g.1.val ++ FrozenFrames.suffix j) := by
    rw [← hl, Race55Source.spell, SourceSpell.side, SourceSpell.suffix, FrozenFrames.label,
      String.append_assoc]
  obtain ⟨p, rest, hpr, n, hn1, hn2, hd⟩ := race55_base_sep g.2
  refine ne_of_sep s frame (p := p)
    (rest := rest ++ ("#side" ++ toString g.1.val ++ FrozenFrames.suffix j)) ?_ n hn1 hn2 hd
  rw [hl0, hpr, String.append_assoc]

/-! ## 6. FAN: the side rename keeps the `c43-r1-F`/`c43-r1-B` stem -/

section Fan

open Tile.Section4.U4.FanStructuralCore Tile.Section4.U4.FanStructuralSpelling
open Tile.Section4.Round3.R5SeedRootedNative (fan_spell_pre replace_hit replace_keep)

theorem fan_labelName_sep (side : Fin 4) (g : Label) :
    (∃ rest, FanString.labelName side g = "c43-r1-F" ++ rest) ∨
      (∃ rest, FanString.labelName side g = "c43-r1-B" ++ rest) := by
  unfold FanString.labelName FanString.sideSpell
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

theorem fan_free (s frame side : Fin 4) : GateFree s frame (.fan side) := by
  intro i e l h
  change FrozenFrames.tile (FanString.outerFrame side)
    ((FanString.sourceFamily side).gen i) e = some l at h
  rw [FrozenFrames.tile_apply] at h
  obtain ⟨x, hx, hl⟩ := Option.map_eq_some_iff.mp h
  change (FanString.ownFamily.gen i _).map (FanString.labelName side) = some x at hx
  obtain ⟨g, _, hg⟩ := Option.map_eq_some_iff.mp hx
  subst hl hg
  rcases fan_labelName_sep side g with ⟨rest, hrest⟩ | ⟨rest, hrest⟩
  · exact ne_of_sep s frame (p := "c43-r1-F") (rest := rest ++
      FrozenFrames.suffix (FanString.outerFrame side))
      (by rw [FrozenFrames.label, hrest, String.append_assoc]) 8 (by decide) (by decide)
      (by decide)
  · exact ne_of_sep s frame (p := "c43-r1-B") (rest := rest ++
      FrozenFrames.suffix (FanString.outerFrame side))
      (by rw [FrozenFrames.label, hrest, String.append_assoc]) 8 (by decide) (by decide)
      (by decide)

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

#print axioms ne_of_sep
#print axioms inputLabel_inj
#print axioms bgate_free
#print axioms bgateSide_free
#print axioms cdprime_free
#print axioms leg_free
#print axioms q6d_free
#print axioms fup_free
#print axioms originProbeRace_free
#print axioms originRetCd_free
#print axioms originSeal_free
#print axioms originGate_free
#print axioms q6eStitch_free
#print axioms race55_free
#print axioms fan_free
end Tile.Section4.Round3.R5GateFibre
