/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5FamilyAlphabetPresenter
public import Tile.Section4.Round3.R5PresenterParentSafe
public import Tile.Section4.U4.Z10BStructuralLo3
public import Tile.Section4.U4.R5Q6Lo3Q6DAbsorption
public import Tile.Section4.U4.R5Q6Lo3ForeignBoundary
public import Tile.Section4.Round3.R5RetStripGrammar
public import Tile.Section4.U4.R5SeedFirstAttach
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Tile.Section4.Round3.PassDriverRaceGenerated
import all Tile.Section4.Round3.PassDriverReturnGenerated
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT007
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT000
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT001
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT002
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT003
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT004
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT005
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT006
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT007
import all Tile.Section4.Round3.Q6serGen.Templates
import all Tile.Section4.Round3.Q6serGenEven.Templates
import all Tile.Section4.Round3.SeedColumnsTdnGenerated
import all Tile.Section4.U4.FamilyOriginEProbeData
import all Tile.Section4.U4.FupSpellingData
import all Tile.Section4.U4.Q6EvenLabelData
import all Init.Prelude
import all Init.Core
import all Init.Data.Option.Basic
import all Init.Data.Option.Lemmas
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
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Data.Fintype.Sets
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.UInt.Basic
import all Init.WFExtrinsicFix
import all Init.Control.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Omega.IntList
import all Init.Data.Bool
import all Init.Data.List.Basic
import all Mathlib.Data.Multiset.Filter
import all Mathlib.Data.Finset.SDiff
import all Init.Control.Id
import all Init.Data.Zero
import all Mathlib.Algebra.Ring.Defs
import all Init.Data.Array.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Data.Multiset.Range
import all Init.WF
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Prod
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Mathlib.Data.ZMod.Defs
import all Mathlib.Algebra.Group.Fin.Basic
import all Init.Omega.LinearCombo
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
import all Init.Omega.Constraint
import all Init.Data.List.Perm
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
import all Init.Omega.Coeffs
import all Mathlib.Algebra.Order.Group.Multiset
import all Init.Data.Sum.Basic
import all Mathlib.Data.Multiset.Sum
import all Mathlib.Data.Finset.Sum
import all Mathlib.Data.Nat.Cast.Defs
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

@[expose] public section


/-!
# The reader fibre census: the odd Q6SER HEAD launch on `−z`

Target (`R5Q6NativeSpell.ReaderFibreCensus`): in every frame `j`, the only installed tile whose
`−z` face carries the frame-`j` odd Q6SER HEAD launch `label j portLabel`
(`portLabel = "c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,3]]]"`) is the frame-`j` image of the
literal Q6D reader `R5SeedFirstAttach.firstReaderTile`.

## Method

The census is per family (`Owns j F`), by three arguments.

* **Stems** (`NP.Stem`, `R5FamilyAlphabetPresenter`): a label beginning with a literal stem
  prefix-incomparable with `portLabel` is never a framed `portLabel`.  Every face label of
  CDPRIME (`c43-r1-RET:`), LEG (`c43-word-`), the ORIGIN_E probe-race and RET-C/D writers
  (`WRITER_ORIGIN_E:`), RACE55 on `−z` (every base port but the fork's `+z` launch), RET and
  RET_SIDE (through the four-way source grammar `ReturnSource.SourceLabel`, the `stripDriver`
  rename and the side rename), and every `−z` label of F (`NP.f_zDown_stem`) is a stem.
* **ZLabel** (`R5SeedClosureZLabels`): the target is a `ZLabel`; FUP, FAN, Q6ESTITCH, CBP and
  Q6E carry no `ZLabel` on any face (`*_noZFace`, CBP and Q6E under their codebook facts).
  SEED and DRP (`seedClosure`) carry no north-namespace label on `−z`
  (`not_seedClosure_of_zDown`).  The gates and the ORIGIN_E gate and seal have a blank `−z`.
* **Owners**: Q6D (two literal keys) and Z10B.  Frames turn about the `z` axis
  (`rot_zm`).  A frame-`k` label `label k a` with `a` ending in `]` equals `label j portLabel`
  only if `k = j` and `a = portLabel` (`cross`: the last character of a frame suffix is the
  frame digit).  Every `−z` label of the Z10B source base is a stem or ends in `]`
  (`baseZm_good`), so a Z10B frame-`k` tile with the target on `−z` is the frame-`j` image of a
  source tile receiving `portLabel` on `−z`; the source fibre is the odd HEAD LU singleton
  (`Z10BStructuralLo3.base_lo3_fibre`), which is the Q6D key (`q6d_head_duplicate`).

## Carried (one field per generated table, `ReaderTables`)

* `cbp`: `R5SeedRootedNative.CBPCodebookNamespaced` (the four generated SELECT codebooks);
* `q6e`: `R5FamilyAlphabetPresenter.Q6ECodebookZStem` (the generated Q6E codebook);
* `leg`: the 74-key literal LEG table `FamiliesSmall.legKeys` spells every face in `c43-word-`.

No `sorry`, `axiom` or `native_decide`; `decide` only on literal strings, one literal key, and
the fixed frame digits.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5Q6ReaderCensus

-- keep the generated inventory opaque; membership goes through the Inventory API.
attribute [local irreducible] Tile.Section4.U4.Inventory.stock Tile.Section4.U4.Family.stock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (xm xp ym yp zm zp)
open Tile.Section4.U4
open Tile.Section4.U4.R5Inventory (r5Inventory Fam)
open Tile.Section4.Round3.R5FamilyAlphabetPresenter (NoZFace)
open Tile.Section4.Round3.R5FamilyAlphabetPresenter.NP (Stem Sep)

/-! ## 1. The target and the frame calculus -/

/-- The target label of frame `j`: the framed odd Q6SER HEAD launch. -/
def tgt (j : Fin 4) : String := FrozenFrames.label j DRPString.portLabel

/-- The reader of frame `j`: the frame image of the literal Q6D odd HEAD LU. -/
def readerT (j : Fin 4) : PhysicalTile 3 String :=
  FrozenFrames.tile j R5SeedFirstAttach.firstReaderTile

/-- **The census of one family**: every stock tile with the target on `−z` is the reader. -/
def Owns (j : Fin 4) (F : Family String) : Prop :=
  ∀ t ∈ F.stock, t zm = some (tgt j) → t = readerT j

/-- No generator carries the target on `−z`. -/
def ZmFree (j : Fin 4) (F : Family String) : Prop :=
  ∀ (i : F.Index) (l : String), F.gen i zm = some l → l ≠ tgt j

theorem owns_of_free {j : Fin 4} {F : Family String} (h : ZmFree j F) : Owns j F := by
  intro t ht he
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  exact absurd rfl (h i _ he)

/-- A family whose `−z` labels are stems is free. -/
theorem free_of_stem {j : Fin 4} {F : Family String}
    (h : ∀ (i : F.Index) (l : String), F.gen i zm = some l → Stem l) : ZmFree j F :=
  fun i l hl => (h i l hl).not_port j

/-- A family with no `ZLabel` on any face is free: the target is a `ZLabel`. -/
theorem free_of_noZFace {j : Fin 4} {F : Family String} (h : NoZFace F) : ZmFree j F := by
  intro i l hl he
  exact h i zm l hl (he ▸ Or.inr ⟨j, Or.inr rfl⟩)

/-- Frames turn about the `z` axis. -/
theorem rot_zm (j : Fin 4) : (FrameAction.dirPerm (QT.rhoPow j.val)).symm zm = zm := by
  fin_cases j <;> rfl

/-- `ℓ` ends with a closing bracket. -/
def EndsBr (s : String) : Prop := s.toList.getLast? = some ']'

instance (s : String) : Decidable (EndsBr s) := inferInstanceAs (Decidable (_ = _))

theorem EndsBr.app {a b : String} (h : EndsBr b) : EndsBr (a ++ b) := by
  unfold EndsBr at *
  rw [String.toList_append, List.getLast?_append, h]
  rfl

/-- Peel a left-associated spelling to its last literal, which must end in `]`. -/
macro "endsbr_tac" : tactic =>
  `(tactic| repeat (first | decide | apply EndsBr.app | (split <;> decide)))

theorem portLabel_endsBr : EndsBr DRPString.portLabel := by decide

theorem label_last (k : Fin 4) (a : String) :
    (FrozenFrames.label k a).toList.getLast? =
      (FrozenFrames.suffix k).toList.getLast?.or a.toList.getLast? := by
  rw [FrozenFrames.label, String.toList_append, List.getLast?_append]

/-- **Frame separation.**  Two framed labels whose sources end in `]` agree only in one frame
and with one source: the last character of a framed label is the frame digit or `]`. -/
theorem cross {k j : Fin 4} {a b : String} (ha : EndsBr a) (hb : EndsBr b)
    (h : FrozenFrames.label k a = FrozenFrames.label j b) : k = j ∧ a = b := by
  by_cases hkj : k = j
  · subst hkj
    exact ⟨rfl, FrozenFrames.label_injective k h⟩
  · exfalso
    have hl := congrArg (fun s : String => s.toList.getLast?) h
    simp only [label_last] at hl
    unfold EndsBr at ha hb
    rw [ha, hb] at hl
    revert hl hkj
    fin_cases k <;> fin_cases j <;> decide

/-- The target has the north namespace byte. -/
theorem tgt_char7 (j : Fin 4) : (tgt j).toList[7]? = some 'n' := by
  fin_cases j <;> decide

/-- `portLabel` is the structural odd HEAD `lo3` spelling. -/
theorem port_spell : DRPString.portLabel =
    Q6StructuralSpelling.labelSpell (.north (.lo true .head 3)) := by
  decide

/-! ## 2. Blank `−z`: BGATE, BGATE_SIDE, ORIGIN_E gate and seal -/

theorem owns_of_blank {j : Fin 4} {F : Family String} (h : ∀ t ∈ F.stock, t zm = none) :
    Owns j F := by
  intro t ht he
  rw [h t ht] at he
  cases he

theorem bgate_owns (j k : Fin 4) : Owns j (r5Inventory.family (.bgate k)) := by
  apply owns_of_blank
  intro t ht
  by_cases hk : k.val = 0
  · have hk' : k = 0 := Fin.ext hk
    subst k
    change t ∈ FamiliesSmall.bgateFamily.stock at ht
    simp only [FamiliesSmall.bgateFamily, Family.stock_ofList, List.mem_toFinset,
      List.mem_cons, List.not_mem_nil, or_false] at ht
    subst t
    rfl
  · change t ∈ (if k.val = 0 then FamiliesSmall.bgateFamily
        else FrozenBgateFrames.family k).stock at ht
    rw [if_neg hk, FrozenBgateFrames.stock_family, Finset.mem_singleton] at ht
    subst t
    exact R5Q6Lo3ForeignBoundary.bgate_blank k

theorem bgateSide_owns (j side k : Fin 4) : Owns j (r5Inventory.family (.bgateSide side k)) := by
  apply owns_of_blank
  intro t ht
  change t ∈ (FrozenBgateSideFrames.family side k).stock at ht
  rw [FrozenBgateSideFrames.stock_family, Finset.mem_singleton] at ht
  subst t
  exact R5Q6Lo3ForeignBoundary.bgateSide_blank side k

theorem originGate_owns (j k : Fin 4) : Owns j (r5Inventory.family (.originGate k)) := by
  apply owns_of_blank
  intro t ht
  change t ∈ (FamilyOriginE.gate k).stock at ht
  simp only [FamilyOriginE.gate, Family.stock_ofList, List.mem_toFinset,
    List.mem_cons, List.not_mem_nil, or_false] at ht
  subst t
  exact R5Q6Lo3ForeignBoundary.originGate_blank k

theorem originSeal_owns (j k : Fin 4) : Owns j (r5Inventory.family (.originSeal k)) := by
  apply owns_of_blank
  intro t ht
  change t ∈ (FamilyOriginE.sealFamily k).stock at ht
  simp only [FamilyOriginE.sealFamily, Family.stock_ofList, List.mem_toFinset,
    List.mem_cons, List.not_mem_nil, or_false] at ht
  subst t
  exact R5Q6Lo3ForeignBoundary.originSeal_blank k

/-! ## 3. `seedClosure`: SEED and DRP -/

theorem seed_owns (j : Fin 4) : Owns j (r5Inventory.family .seed) := by
  intro t ht he
  exact (R5SeedRootedNative.not_seedClosure_of_zDown t _ he (tgt_char7 j) (Or.inl ht)).elim

theorem drp_owns (j k : Fin 4) : Owns j (r5Inventory.family (.drp k)) := by
  intro t ht he
  exact (R5SeedRootedNative.not_seedClosure_of_zDown t _ he (tgt_char7 j)
    (Or.inr ⟨k, ht⟩)).elim

/-! ## 4. No `ZLabel`: FUP, FAN, Q6ESTITCH, CBP, Q6E; F on `−z` -/

theorem fup_owns (j side : Fin 4) : Owns j (r5Inventory.family (.fup side)) :=
  owns_of_free (free_of_noZFace (R5FamilyAlphabetPresenter.fup_noZFace side))

theorem fan_owns (j side : Fin 4) : Owns j (r5Inventory.family (.fan side)) :=
  owns_of_free (free_of_noZFace (R5FamilyAlphabetPresenter.fan_noZFace side))

theorem q6eStitch_owns (j k : Fin 4) : Owns j (r5Inventory.family (.q6eStitch k)) :=
  owns_of_free (free_of_noZFace (R5FamilyAlphabetPresenter.q6eStitch_noZFace k))

theorem cbp_owns (hcb : R5SeedRootedNative.CBPCodebookNamespaced) (j side : Fin 4) :
    Owns j (r5Inventory.family (.cbp side)) :=
  owns_of_free (free_of_noZFace (R5FamilyAlphabetPresenter.cbp_noZFace hcb side))

theorem q6e_owns (hq : R5FamilyAlphabetPresenter.Q6ECodebookZStem) (j k : Fin 4) :
    Owns j (r5Inventory.family (.q6e k)) :=
  owns_of_free (free_of_noZFace (R5FamilyAlphabetPresenter.q6e_noZFace hq k))

theorem f_owns (j k : Fin 4) : Owns j (r5Inventory.family (.f k)) :=
  owns_of_free (free_of_stem fun i l hl => R5FamilyAlphabetPresenter.NP.f_zDown_stem k i l hl)

/-! ## 5. Stems: CDPRIME, LEG, ORIGIN_E writers -/

theorem stem_lit {p : String} (h : R5FamilyAlphabetPresenter.NP.Sep p) (rest : String) :
    Stem (p ++ rest) :=
  (R5FamilyAlphabetPresenter.NP.Stem.lit h).append rest

theorem cdprime_owns (j k : Fin 4) : Owns j (r5Inventory.family (.cdprime k)) := by
  apply owns_of_free
  apply free_of_stem
  intro i l h
  change FrozenFrames.tile k (CDprimeString.base.gen i) zm = some l at h
  rw [FrozenFrames.tile_apply] at h
  obtain ⟨x, hs, hl⟩ := Option.map_eq_some_iff.mp h
  change CDprimeSourceSpell.stringFamily.gen i _ = some x at hs
  obtain ⟨p, _, hp⟩ := CDprimeSourceSpell.stringFamily_faceLabelsIn i _ x hs
  obtain ⟨rest, hrest⟩ := R5SeedRootedNative.cdprime_base_prefix p
  have hl' : l = "c43-r1-RET:" ++ (rest ++ FrozenFrames.suffix k) := by
    rw [← hl, FrozenFrames.label, ← hp, hrest, String.append_assoc]
  rw [hl']
  exact stem_lit (by decide) _

/-- **The LEG table fact** (generated data, `FamiliesSmall.legKeys`, 74 literal keys): every
face of every key is spelled in the `c43-word-` namespace. -/
def LegKeysWord : Prop :=
  ∀ t ∈ FamiliesSmall.legKeys, ∀ (e : Direction 3) (l : String),
    t e = some l → l.toList.take 9 = ("c43-word-" : String).toList

theorem leg_prefix (hleg : LegKeysWord) (i : FamiliesSmall.legFamily.Index) (e : Direction 3)
    (l : String) (h : FamiliesSmall.legFamily.gen i e = some l) :
    ∃ rest, l = "c43-word-" ++ rest := by
  have hmem : FamiliesSmall.legFamily.gen i ∈ FamiliesSmall.legKeys := by
    have hm := Family.gen_mem_stock FamiliesSmall.legFamily i
    unfold FamiliesSmall.legFamily at hm
    rwa [Family.stock_ofList, List.mem_toFinset] at hm
  have htake := hleg _ hmem e l h
  refine ⟨String.ofList (l.toList.drop 9), ?_⟩
  calc l = String.ofList l.toList := (String.ofList_toList).symm
    _ = String.ofList (l.toList.take 9 ++ l.toList.drop 9) := by rw [List.take_append_drop]
    _ = String.ofList (l.toList.take 9) ++ String.ofList (l.toList.drop 9) :=
        String.ofList_append
    _ = "c43-word-" ++ String.ofList (l.toList.drop 9) := by rw [htake, String.ofList_toList]

theorem leg_owns (hleg : LegKeysWord) (j k : Fin 4) : Owns j (r5Inventory.family (.leg k)) := by
  change Owns j (if k.val = 0 then FamiliesSmall.legFamily
    else FrozenFrameFamilies.frame .leg k)
  by_cases hk : k.val = 0
  · rw [if_pos hk]
    apply owns_of_free
    apply free_of_stem
    intro i l h
    obtain ⟨rest, hrest⟩ := leg_prefix hleg i zm l h
    rw [hrest]
    exact stem_lit (by decide) _
  · rw [if_neg hk]
    apply owns_of_free
    apply free_of_stem
    intro i l h
    change FrozenFrames.tile k (FamiliesSmall.legFamily.gen i) zm = some l at h
    rw [FrozenFrames.tile_apply] at h
    obtain ⟨x, hs, hl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rest, hrest⟩ := leg_prefix hleg i _ x hs
    rw [← hl, FrozenFrames.label, hrest, String.append_assoc]
    exact stem_lit (by decide) _

set_option backward.isDefEq.respectTransparency false in
theorem originProbeRace_owns (j k : Fin 4) : Owns j (r5Inventory.family (.originProbeRace k)) := by
  change Owns j (FamilyOriginE.probeRace k)
  rw [FamilyOriginE.probeRace_eq]
  apply owns_of_free
  apply free_of_stem
  intro i l h
  simp only [Family.map, Function.comp_apply] at h
  unfold FamilyOriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨x, hx, hl⟩ := h
  simp only [FamilyOriginE.taggedFamily, Family.map, Function.comp_apply,
    GlueLift.liftTile_apply, Option.map_eq_some_iff] at hx
  obtain ⟨s0, _, hs0⟩ := hx
  have hl' : l = "WRITER_ORIGIN_E:" ++
      (s0 ++ (if k.val = 0 then "" else "@F" ++ toString k.val)) := by
    rw [← hl, ← hs0]
    unfold FamilyOriginE.tag FamilyOriginE.frameLabel
    split_ifs <;> simp [String.append_assoc]
  rw [hl']
  exact stem_lit (by decide) _

set_option backward.isDefEq.respectTransparency false in
theorem originRetCd_owns (j k : Fin 4) : Owns j (r5Inventory.family (.originRetCd k)) := by
  change Owns j (FamilyOriginE.retCd k)
  rw [FamilyOriginE.retCd_eq]
  apply owns_of_free
  apply free_of_stem
  intro i l h
  simp only [Family.map, Function.comp_apply] at h
  unfold FamilyOriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨x, hx, hl⟩ := h
  simp only [Family.map, Function.comp_apply, GlueLift.liftTile_apply,
    Option.map_eq_some_iff] at hx
  obtain ⟨s0, _, hs0⟩ := hx
  have hl' : l = "WRITER_ORIGIN_E:" ++
      (s0 ++ (if k.val = 0 then "" else "@F" ++ toString k.val)) := by
    rw [← hl, ← hs0]
    unfold FamilyOriginE.tag FamilyOriginE.frameLabel
    split_ifs <;> simp [String.append_assoc]
  rw [hl']
  exact stem_lit (by decide) _

/-! ## 6. RACE55: every `−z` base port is a stem (the fork launch sits on `+z`) -/

section Race

open Race55Source

theorem port_not_launch {r : Role} {d : Direction 3} {b : BaseLabel} (hp : Port r d b)
    (hd : d = Tile.Checker.TreeStock.zm) (p : Bool) : b ≠ .launchNorth p := by
  intro hb
  cases hp with
  | forkLaunch q => exact absurd hd (by decide)
  | apexIn q k => unfold aInLabel at hb; split at hb <;> cases hb
  | apexOut q k => unfold aOutLabel at hb; split at hb <;> cases hb
  | startIn k => unfold sInLabel at hb; split at hb <;> cases hb
  | startOut k => unfold sOutLabel at hb; split at hb <;> cases hb
  | _ => cases hb

theorem race_base_stem (b : BaseLabel) (hb : ∀ p, b ≠ .launchNorth p) :
    Stem (baseSpell b) := by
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
  | launchNorth p => exact absurd rfl (hb p)
  | guideFork p =>
    exact ⟨"c43-r1-guide-fork[", _, by decide,
      by simp only [baseSpell, hrlab, String.append_assoc]; rfl⟩
  | resetTerminal p =>
    exact ⟨"c43-r1-reset-start[", _, by decide,
      by simp only [baseSpell, hrlab, String.append_assoc]; rfl⟩
  | apexEdge p k =>
    exact ⟨"c43-r1-edge[", _, by decide,
      by simp only [baseSpell, hrlab, String.append_assoc]; rfl⟩
  | centre =>
    exact ⟨"c43-r1-R5-centre-port[", _, by decide,
      by simp only [baseSpell, hrlab, String.append_assoc]; rfl⟩
  | climb =>
    exact ⟨"c43-r1-win-climb[", _, by decide,
      by simp only [baseSpell, hrlab, String.append_assoc]; rfl⟩
  | startEdge k =>
    refine ⟨"c43-r1-ret[('start',)", "," ++ toString k.val ++ "]", by decide, ?_⟩
    simp only [baseSpell, hch, String.append_assoc]
    rfl
  | aEntry =>
    exact ⟨"c43-r1-ret[A,entry]", "", by decide, by simp only [baseSpell]; decide⟩
  | ainEdge0 =>
    refine ⟨"c43-r1-ret[('Ain',)", "," ++ toString 0 ++ "]", by decide, ?_⟩
    simp only [baseSpell, hch, String.append_assoc]
    rfl

end Race

theorem race55_owns (j k : Fin 4) : Owns j (r5Inventory.family (.race55 k)) := by
  apply owns_of_free
  apply free_of_stem
  intro i l h
  obtain ⟨g, ⟨r, hr⟩, hl⟩ := R5LabelOwnershipRace55.installed_sound k i zm l h
  have hz : (Race55Source.rot g.1).symm ((Race55Source.rot k).symm zm) = zm := by
    rw [rot_zm, rot_zm]
  rw [hz] at hr
  have hs : Stem (Race55Source.spell g) := by
    unfold Race55Source.spell SourceSpell.side SourceSpell.suffix
    exact (race_base_stem g.2 (port_not_launch hr rfl)).append _
  rw [← hl]
  exact hs.append _

/-! ## 7. RET and RET_SIDE: the four-way source grammar -/

section Ret

open Tile.Section4.U4.ReturnSource

/-- One-character stem that cannot start an occurrence of `c43-r1-RET:`. -/
theorem noStart1 (c : String) (hc : c.toByteArray.size = 1)
    (h0 : c.toByteArray[0]? ≠ ("c43-r1-RET:" : String).toByteArray[0]?) :
    R5RetReplacePrefix.NoStartIn c "c43-r1-RET:" := by
  intro q hq
  have hq0 : q = 0 := by omega
  subst hq0
  exact ⟨0, by decide, by omega, by simpa using h0⟩

/-- A stem that also carries no `#` byte (the side rename's needle start). -/
def HStem (s : String) : Prop :=
  ∃ p rest, R5FamilyAlphabetPresenter.NP.Sep p ∧
    (∀ i (hi : i < p.toByteArray.size), p.toByteArray[i] ≠ ("#side0" : String).toByteArray[0]) ∧
    s = p ++ rest

theorem HStem.stem {s : String} (h : HStem s) : Stem s := by
  obtain ⟨p, rest, hp, -, rfl⟩ := h
  exact stem_lit hp rest

theorem HStem.append {s : String} (h : HStem s) (x : String) : HStem (s ++ x) := by
  obtain ⟨p, rest, hp, hh, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, hh, String.append_assoc ..⟩

/-- The driver tag is renamed to `c43-r1-` followed by the untouched first payload byte. -/
theorem strip_ret (c tail : String) (hc : c.toByteArray.size = 1)
    (h0 : c.toByteArray[0]? ≠ ("c43-r1-RET:" : String).toByteArray[0]?)
    (hne : "c43-r1-RET:" ++ (c ++ tail) ≠ "c43-r1-PRB:win-climb[in]") :
    ∃ rest, ReturnStructural.stripDriver ("c43-r1-RET:" ++ (c ++ tail)) =
      ("c43-r1-" ++ c) ++ rest := by
  unfold ReturnStructural.stripDriver
  rw [if_neg hne]
  obtain ⟨rest, hr⟩ := R5RetReplacePrefix.replace_hit_keep "c43-r1-RET:" c tail "c43-r1-"
    (by decide) (noStart1 c hc h0)
  exact ⟨rest, by rw [hr, String.append_assoc]⟩

theorem ret_ne_prb (x : String) : "c43-r1-RET:" ++ x ≠ "c43-r1-PRB:win-climb[in]" := by
  intro he
  have hc := congrArg (fun s : String => s.toList[7]?) he
  simp only [String.toList_append] at hc
  rw [List.getElem?_append_left (by decide)] at hc
  exact absurd hc (by decide)

/-- **Every stripped RET source label is an `HStem`.** -/
theorem strip_hstem (a : SourceLabel) : HStem (ReturnStructural.stripDriver a.spell) := by
  cases a with
  | prbClimb =>
    refine ⟨"c43-r1-w", "in-climb[in]", by decide, by decide, ?_⟩
    simp only [SourceLabel.spell, ReturnStructural.stripDriver, if_pos]
    decide
  | retWire body =>
    have he : SourceLabel.spell (.retWire body) = "c43-r1-RET:" ++ ("r" ++ ("et[" ++ (body ++ "]"))) := by
      simp only [SourceLabel.spell, ← String.append_assoc]
      rfl
    rw [he]
    obtain ⟨rest, hr⟩ := strip_ret "r" _ (by decide) (by decide) (ret_ne_prb _)
    rw [hr]
    exact ⟨"c43-r1-r", rest, by decide, by decide, by rfl⟩
  | seedLink =>
    have he : SourceLabel.spell .seedLink = "c43-r1-RET:" ++ ("s" ++ "eed-link") := by decide
    rw [he]
    obtain ⟨rest, hr⟩ := strip_ret "s" _ (by decide) (by decide) (ret_ne_prb _)
    rw [hr]
    exact ⟨"c43-r1-s", rest, by decide, by decide, by rfl⟩
  | centre =>
    have he : SourceLabel.spell .centre = "c43-r1-RET:" ++ ("R" ++ "5-centre-port[]") := by
      decide
    rw [he]
    obtain ⟨rest, hr⟩ := strip_ret "R" _ (by decide) (by decide) (ret_ne_prb _)
    rw [hr]
    exact ⟨"c43-r1-R", rest, by decide, by decide, by rfl⟩

/-- Every raw RET source label is a stem (`c43-r1-PRB:`/`c43-r1-RET:`). -/
theorem spell_stem (a : SourceLabel) : Stem a.spell := by
  cases a with
  | prbClimb => exact R5FamilyAlphabetPresenter.NP.Stem.lit (by decide)
  | retWire body => exact stem_lit (by decide) _
  | seedLink => exact R5FamilyAlphabetPresenter.NP.Stem.lit (by decide)
  | centre => exact R5FamilyAlphabetPresenter.NP.Stem.lit (by decide)

theorem sourceName_stem (k : Fin 290) : Stem (ReturnStructural.sourceName k) :=
  spell_stem (ReturnRoleData.decode k)

theorem repairName_hstem (k : Fin 290) : HStem (ReturnStructural.repairName k) :=
  (strip_hstem (ReturnRoleData.decode k)).append "#side0"

set_option backward.isDefEq.respectTransparency false in
theorem ret_owns (j k : Fin 4) : Owns j (r5Inventory.family (.ret k)) := by
  apply owns_of_free
  apply free_of_stem
  intro i l h
  change (FrozenFrames.family k ReturnStructural.base).gen i zm = some l at h
  simp only [FrozenFrames.family, Family.map, Function.comp_apply, FrozenFrames.tile_apply,
    Option.map_eq_some_iff] at h
  obtain ⟨x, hx, hl⟩ := h
  rw [← hl, FrozenFrames.label]
  apply Stem.append
  cases i with
  | inl i =>
    change ReturnStructural.native255.gen i _ = some x at hx
    simp only [ReturnStructural.native255, Family.map, Function.comp_apply,
      GlueLift.liftTile_apply, Option.map_eq_some_iff] at hx
    obtain ⟨m, _, hm⟩ := hx
    rw [← hm]
    exact sourceName_stem m
  | inr i =>
    change ReturnStructural.repair194.gen i _ = some x at hx
    obtain ⟨m, hm⟩ := R5SeedRootedNative.repair194_exists_k i _ x hx
    rw [hm]
    exact (repairName_hstem m).stem

theorem sideLabel_stem (s : Fin 4) (k : Fin 290) :
    Stem (ReturnSideStructural.sideLabel s (ReturnStructural.repairName k)) := by
  obtain ⟨p, rest, hp, hh, he⟩ := strip_hstem (ReturnRoleData.decode k)
  have hsplit : ReturnStructural.repairName k = p ++ (rest ++ "#side0") := by
    change ReturnStructural.stripDriver (ReturnRoleData.decode k).spell ++ "#side0" = _
    rw [he, String.append_assoc]
  obtain ⟨tail', ht⟩ := R5P5StringReplacePrefix.replace_prefix_of_first_byte p
    (rest ++ "#side0") "#side0" ("#side" ++ toString s.val) (by decide) hh
  unfold ReturnSideStructural.sideLabel
  rw [hsplit, ht]
  exact stem_lit hp _

set_option backward.isDefEq.respectTransparency false in
theorem retSide_owns (j : Fin 4) (s : Fin 3) (k : Fin 4) :
    Owns j (r5Inventory.family (.retSide s k)) := by
  apply owns_of_free
  apply free_of_stem
  intro i l h
  change (FrozenFrames.family k
      (ReturnSideStructural.sideBase (ReturnSideStructural.sideOfId s))).gen i zm = some l at h
  simp only [FrozenFrames.family, Family.map, Function.comp_apply, FrozenFrames.tile_apply,
    Option.map_eq_some_iff] at h
  obtain ⟨x, hx, hl⟩ := h
  rw [← hl, FrozenFrames.label]
  apply Stem.append
  simp only [ReturnSideStructural.sideBase, Family.map, Function.comp_apply,
    ReturnSideStructural.sideTile, Option.map_eq_some_iff] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  obtain ⟨m, hm⟩ := R5SeedRootedNative.repair194_exists_k i _ y hy
  rw [← hxy, hm]
  exact sideLabel_stem _ m

end Ret

/-! ## 8. The owner Q6D: two literal keys -/

theorem q6d_stock (k : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (r5Inventory.family (.q6d k)).stock) :
    ∃ u ∈ FamiliesSmall.q6dFamily.stock, t = FrozenFrames.tile k u := by
  change t ∈ (if k.val = 0 then FamiliesSmall.q6dFamily
    else FrozenFrameFamilies.frame .q6d k).stock at ht
  by_cases hk : k.val = 0
  · rw [if_pos hk] at ht
    have hk0 : k = 0 := Fin.ext hk
    subst hk0
    exact ⟨t, ht, (FrozenFrames.tile_zero t).symm⟩
  · rw [if_neg hk, FrozenFrameFamilies.stock_frame] at ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨u, hu, rfl⟩

theorem mk_zm (a b c d e f : Option String) : FamiliesSmall.mk a b c d e f zm = e := by
  simp [FamiliesSmall.mk, xm, xp, ym, yp, zm]

/-- **Q6D**: the even key's `−z` label is the even launch (not the target in any frame); the odd
key is the reader, and only its own frame carries the target. -/
theorem q6d_owns (j k : Fin 4) : Owns j (r5Inventory.family (.q6d k)) := by
  intro t ht he
  obtain ⟨u, hu, rfl⟩ := q6d_stock k t ht
  rw [FrozenFrames.tile_apply, rot_zm] at he
  obtain ⟨a, ha, hla⟩ := Option.map_eq_some_iff.mp he
  simp only [FamiliesSmall.q6dFamily, Family.stock_ofList, List.mem_toFinset,
    FamiliesSmall.q6dKeys, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · rw [mk_zm] at ha
    cases ha
    obtain ⟨_, h2⟩ := cross (b := DRPString.portLabel) (by decide) portLabel_endsBr hla
    exact absurd h2 (by decide)
  · rw [mk_zm] at ha
    cases ha
    obtain ⟨rfl, -⟩ := cross (b := DRPString.portLabel) (by decide) portLabel_endsBr hla
    rfl

/-! ## 9. The owner Z10B: every source `−z` label is a stem or ends in `]` -/

/-- A label separated from every framed `portLabel` by its stem, or ending in `]`. -/
def Good (l : String) : Prop := Stem l ∨ EndsBr l

macro "stem_tac" : tactic =>
  `(tactic| repeat (first | exact R5FamilyAlphabetPresenter.NP.Stem.lit (by decide) |
    apply R5FamilyAlphabetPresenter.NP.Stem.append))

section Z10B

open Tile.Section4.Round3

theorem leg_stem (l : LegStructuralSource.Label) : Stem (LegStructuralSource.spell l) := by
  cases l <;> (try (rename_i b; cases b)) <;> simp only [LegStructuralSource.spell] <;> stem_tac

theorem root_stem : Stem Z10BStructuralSeed.privateRootGlue := by
  (dsimp only [Z10BStructuralSeed.privateRootGlue]; try simp only [])
  stem_tac

/-- The seed block: LEG word ports and the private DROP7 root glue, on every face. -/
theorem seed_stem (τ : PhysicalTile 3 String) (ht : τ ∈ Z10BStructuralSeed.family.stock)
    (e : Direction 3) (l : String) (hl : τ e = some l) : Stem l := by
  have hleg (r : LegStructuralSource.Role) (h : LegStructuralSource.tile r e = some l) :
      Stem l := by
    obtain ⟨m, rfl⟩ := LegStructuralSource.tile_face r e _ h
    exact leg_stem m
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
    all_goals (subst hl; exact leg_stem .predecessor)
  · rw [Z10BStructuralSeed.mem_root_stock] at hr
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Z10BStructuralSeed.rootTile, FamiliesSmall.mk, xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact root_stem)

theorem q6_label_e (l : Q6StructuralReader.Label) : EndsBr (Q6StructuralSpelling.labelSpell l) := by
  cases l with
  | north g =>
    cases g <;> (dsimp only [Q6StructuralSpelling.labelSpell, Q6StructuralSpelling.northPortSpell, Q6StructuralSpelling.northBase]; try simp only []) <;> endsbr_tac
  | guide a b port =>
    cases port <;> (dsimp only [Q6StructuralSpelling.labelSpell, Q6StructuralSpelling.guidePortSpell]; try simp only []) <;> endsbr_tac
  | _ => (dsimp only [Q6StructuralSpelling.labelSpell]; try simp only []) <;> endsbr_tac

theorem probe_label_e (l : Q6StructuralProbeReader.Label) :
    EndsBr (Q6StructuralProbeReader.labelSpell l) := by
  cases l with
  | north g =>
    cases g <;> (dsimp only [Q6StructuralProbeReader.labelSpell, Q6StructuralProbeReader.northPortSpell, Q6StructuralProbeReader.northBase]; try simp only []) <;> endsbr_tac
  | guide a b port =>
    cases port <;> (dsimp only [Q6StructuralProbeReader.labelSpell, Q6StructuralProbeReader.guidePortSpell]; try simp only []) <;> endsbr_tac
  | _ => (dsimp only [Q6StructuralProbeReader.labelSpell]; try simp only []) <;> endsbr_tac

theorem reset_namespace_e (l : String) : EndsBr (Q6StructuralWorkingReset.namespaceReset l) := by
  (dsimp only [Q6StructuralWorkingReset.namespaceReset]; try simp only [])
  endsbr_tac

theorem reset_first_e (a : Q6StructuralStitch.ResetPhase) :
    EndsBr (Q6StructuralWorkingReset.firstLabel a) := by
  cases a <;> (dsimp only [Q6StructuralWorkingReset.firstLabel, Q6StructuralWorkingReset.resetEntry, Q6StructuralWorkingReset.namespaceReset]; try simp only []) <;> endsbr_tac

theorem reset_final_e (a : Q6StructuralStitch.ResetPhase) :
    EndsBr (Q6StructuralWorkingReset.finalLabel a) := by
  cases a <;> (dsimp only [Q6StructuralWorkingReset.finalLabel, Q6StructuralWorkingReset.returnEntry, Q6StructuralWorkingReset.namespaceReset]; try simp only []) <;> endsbr_tac

theorem reset_edge_e (a : Q6StructuralStitch.ResetPhase) (k : Nat) :
    EndsBr (Q6StructuralWorkingReset.edge a k) := by
  (dsimp only [Q6StructuralWorkingReset.edge, Q6StructuralWorkingReset.namespaceReset]; try simp only [])
  endsbr_tac

theorem reset_role_e (r : Q6StructuralWorkingReset.ResetRole) (e : Direction 3)
    (l : String) (h : Q6StructuralWorkingReset.faces r e = some l) : EndsBr l := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    simp only [Q6StructuralWorkingReset.faces, Q6StructuralWorkingReset.resetTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_e _
      | with_reducible exact reset_final_e _
      | with_reducible exact reset_edge_e _ _
  | inr b =>
    cases b <;>
      simp only [Q6StructuralWorkingReset.faces, Q6StructuralWorkingReset.resetFork,
        Bool.false_eq_true, ↓reduceIte] at h <;>
      split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_e _
      | with_reducible exact reset_namespace_e _

theorem return_port_e (a : Q6StructuralReturn.Port) : EndsBr (Q6StructuralReturn.spell a) := by
  cases a <;> (dsimp only [Q6StructuralReturn.spell, Q6StructuralReturn.lab]; try simp only []) <;> endsbr_tac

theorem probe_reset_port_e (a : Q6StructuralProbeResetLN.Port) :
    EndsBr (Q6StructuralProbeResetLN.spell a) := by
  cases a with
  | launch b => exact probe_label_e (.north (.lo (!b) .head 3))
  | _ => (dsimp only [Q6StructuralProbeResetLN.spell]; try simp only []); endsbr_tac

theorem seal_port_e (a : Q6StructuralSealLN.Port) : EndsBr (Q6StructuralSealLN.spell a) := by
  cases a with
  | launch => exact probe_label_e (.north (.lo false .head 3))
  | _ => (dsimp only [Q6StructuralSealLN.spell, Q6StructuralSealLN.oddNamespace, Q6StructuralWorkingReset.resetEntry, Q6StructuralWorkingReset.returnExit]; try simp only []); endsbr_tac

/-- The six core components: every `−z` label ends in `]`.  The PROBE side-zero repair keeps
`−z`. -/
theorem core_e (i : Z10BStructuralCore.coreFamily.Index) (l : String)
    (h : Z10BStructuralCore.coreFamily.gen i zm = some l) : EndsBr l := by
  rcases i with i | i | i | i | i | i
  · change (Q6StructuralOddFamily.stationTile i zm).map
      Q6StructuralSpelling.labelSpell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact q6_label_e m
  · obtain ⟨r, hr⟩ := Q6StructuralWorkingReset.recipe.gen_surjective i
    change Q6StructuralWorkingReset.recipe.gen i zm = some l at h
    rw [← hr] at h
    exact reset_role_e r zm l h
  · obtain ⟨r, hr⟩ := Q6StructuralReturn.recipe.gen_surjective i
    change Q6StructuralReturn.recipe.gen i zm = some l at h
    rw [← hr] at h
    change (Q6StructuralReturn.typedFaces r zm).map Q6StructuralReturn.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact return_port_e m
  · obtain ⟨r, hr⟩ := Q6StructuralSealLN.recipe.gen_surjective i
    change Q6StructuralSealLN.recipe.gen i zm = some l at h
    rw [← hr] at h
    change (Q6StructuralSealLN.typedFaces r zm).map Q6StructuralSealLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact seal_port_e m
  · have he : (Z10BStructuralProbe.stationFamily.gen i) zm =
        (Q6StructuralProbeFamily.stringFamily.gen i) zm := by
      change Z10BStructuralProbe.repair _ zm = _
      unfold Z10BStructuralProbe.repair
      split <;> simp [Q6InventoryRepair.sideZeroFork, zm, yp]
    change (Z10BStructuralProbe.stationFamily.gen i) zm = some l at h
    rw [he] at h
    obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact probe_label_e a
  · change (Q6StructuralProbeResetLN.typedFaces i.val zm).map
      Q6StructuralProbeResetLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact probe_reset_port_e m

/-- **Every `−z` label of the Z10B source base is a stem or ends in `]`.** -/
theorem base_good (u : PhysicalTile 3 String) (hu : u ∈ Z10BStructural.base.stock)
    (a : String) (ha : u zm = some a) : Good a := by
  rcases (Z10BStructural.mem_base_stock u).mp hu with hs | hd | hc
  · exact Or.inl (seed_stem u hs zm a ha)
  · exact Or.inl (R5PresenterParentSafe.drop_zDown_stem u hd a ha)
  · obtain ⟨i, rfl⟩ := Family.mem_stock.mp hc
    exact Or.inr (core_e i a ha)

end Z10B

/-- **Z10B**: a frame-`k` tile with the target on `−z` comes from a source tile receiving
`portLabel` on `−z` in the same frame (`cross`), and that source fibre is the odd HEAD LU. -/
theorem z10b_owns (j k : Fin 4) : Owns j (r5Inventory.family (.z10b k)) := by
  intro t ht he
  change t ∈ (FrozenFrames.family k Z10BStructural.base).stock at ht
  rw [FrozenFrames.stock_family] at ht
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
  rw [FrozenFrames.tile_apply, rot_zm] at he
  obtain ⟨a, ha, hla⟩ := Option.map_eq_some_iff.mp he
  rcases base_good u hu a ha with hs | hb
  · exact absurd hla ((hs.append (FrozenFrames.suffix k)).not_port j)
  · obtain ⟨rfl, rfl⟩ := cross (b := DRPString.portLabel) hb portLabel_endsBr hla
    have hm : u ∈ Z10BStructural.base.fibre zm
        (some (Q6StructuralSpelling.labelSpell (.north (.lo true .head 3)))) :=
      Family.mem_fibre.mpr ⟨hu, by rw [ha, port_spell]⟩
    rw [Z10BStructuralLo3.base_lo3_fibre .head true, Finset.mem_singleton] at hm
    rw [hm, ← R5Q6Lo3Q6DAbsorption.q6d_head_duplicate true]
    rfl

/-! ## 10. The census -/

/-- **The carried generated-table facts**, one field per table. -/
structure ReaderTables : Prop where
  /-- The four generated SELECT codebooks (`FamilySelectSpelling.{even,odd}{Templates,Private}`)
  are namespaced (`R5SeedRootedNative.CBPCodebookNamespaced`). -/
  cbp : R5SeedRootedNative.CBPCodebookNamespaced
  /-- The generated Q6E codebook `Q6EvenLabelData.labelAt` has a `ZLabel`-separating stem on
  every entry (`R5FamilyAlphabetPresenter.Q6ECodebookZStem`). -/
  q6e : R5FamilyAlphabetPresenter.Q6ECodebookZStem
  /-- The 74-key literal LEG table spells every face in `c43-word-` (`LegKeysWord`). -/
  leg : LegKeysWord

theorem family_owns (h : ReaderTables) (j : Fin 4) (f : Fam) : Owns j (r5Inventory.family f) := by
  cases f with
  | bgate k => exact bgate_owns j k
  | bgateSide s k => exact bgateSide_owns j s k
  | cbp side => exact cbp_owns h.cbp j side
  | cdprime k => exact cdprime_owns j k
  | drp k => exact drp_owns j k
  | f k => exact f_owns j k
  | fan side => exact fan_owns j side
  | fup side => exact fup_owns j side
  | leg k => exact leg_owns h.leg j k
  | originGate k => exact originGate_owns j k
  | originProbeRace k => exact originProbeRace_owns j k
  | originRetCd k => exact originRetCd_owns j k
  | originSeal k => exact originSeal_owns j k
  | q6d k => exact q6d_owns j k
  | q6eStitch k => exact q6eStitch_owns j k
  | q6e k => exact q6e_owns h.q6e j k
  | race55 k => exact race55_owns j k
  | ret k => exact ret_owns j k
  | retSide s k => exact retSide_owns j s k
  | seed => exact seed_owns j
  | z10b k => exact z10b_owns j k

/-- **The reader fibre census** (unfolded form): every installed tile with the frame-`j` odd
Q6SER HEAD launch on `−z` is the frame-`j` reader. -/
theorem census (h : ReaderTables) (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ r5Inventory.stock) (he : t zm = some (tgt j)) : t = readerT j := by
  obtain ⟨f, hf⟩ := Inventory.mem_stock.mp ht
  exact family_owns h j f t hf he

/-- The frame-`j` launch spelled by `FamilyF0TaggedCore.render` is the target. -/
theorem render_tgt (j : Fin 4) :
    FamilyF0TaggedCore.render ("c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,3]]]", j) = tgt j := by
  fin_cases j <;> decide

/-- **`R5Q6NativeSpell.ReaderFibreCensus`, unfolded** (its `loHead` literal, its `readerTile j =
FrozenFrames.tile j R5SeedFirstAttach.firstReaderTile`), from the three table facts. -/
theorem readerFibreCensus_unfolded (h : ReaderTables) :
    ∀ (j : Fin 4) (t : PhysicalTile 3 String), t ∈ R5Inventory.r5Inventory.stock →
      t Tile.Checker.TreeStock.zm = some (FamilyF0TaggedCore.render
        ("c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,3]]]", j)) →
      t = FrozenFrames.tile j R5SeedFirstAttach.firstReaderTile := by
  intro j t ht he
  rw [render_tgt] at he
  exact census h j t ht he

#print axioms census
#print axioms readerFibreCensus_unfolded

end Tile.Section4.Round3.R5Q6ReaderCensus
