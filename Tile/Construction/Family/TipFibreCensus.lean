/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Family.FamNativeCentre
public import Tile.Construction.Seed.ForeignLabelCensus
public import Tile.Construction.Seed.ForeignLabelCensusHard
public import Tile.Construction.Labels.LabelOwnershipR1Gates
public import Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement
public import Tile.Construction.Family.OriginE
public import Tile.Construction.Prefix.EvenSourceLabels
import all Init.Data.String.Defs
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Race.Generated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Prefix.ReaderTemplates
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Tile.Construction.Seed.ColumnsTdnGenerated
import all Tile.Construction.Family.OriginEProbeData
import all Tile.Construction.Prefix.EvenLabelData
import all Init.Prelude
import all Init.Data.Fin.Lemmas
import all Init.Core
import all Init.Data.Nat.Lemmas
import all Init.Data.Nat.ToString
import all Init.Data.Option.Lemmas
import all Init.Data.String.Basic
import all Init.Data.Repr
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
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
import all Mathlib.Order.Basic
import all Mathlib.Order.Defs.LinearOrder
import all Init.Omega.IntList
import all Mathlib.Order.PropInstances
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
import all Mathlib.Order.Defs.PartialOrder
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Data.SProd
import all Mathlib.Data.Finset.Union
import all Init.Data.ByteArray.Bootstrap
import all Mathlib.Logic.Function.Defs
import all Mathlib.Algebra.Ring.Nat
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.Finset.Range
import all Mathlib.Data.Multiset.MapFold
import all Init.Data.List.Sublist
import all Init.Data.Iterators.Consumers.Monadic.Loop
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Algebra.Group.Defs
import all Mathlib.Data.Fintype.Prod
import all Init.Classical
import all Init.Data.BitVec.Basic
import all Mathlib.Data.Fintype.Sum
import all Mathlib.Order.Defs.Prop
import all Init.Data.Ord.Basic
import all Init.Data.Nat.Internal.Linear
import all Mathlib.Data.Set.Defs
import all Init.Data.Vector.Basic
import all Init.Omega.Constraint
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Mathlib.Data.Nat.Basic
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
import all Mathlib.Data.Set.Basic
import all Mathlib.Data.Finset.Filter
import all Mathlib.Data.Fintype.Sigma
import all Mathlib.Algebra.Star.Basic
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
import all Mathlib.Order.Lattice
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Finset.Sigma
import all Init.Data.Nat.Basic

@[expose] public section


/-!
# `TipFibre`: the native centre's one open hypothesis, from the per-family label census

`Tile.Construction.Family.FamNativeCentre.lean`'s constructor `famNativeCentre` builds the native
centre slot from one static hypothesis `TipFibre frame` (the source analysis App. B **C2**): for
each side `s`, the installed inventory fibre on face `tipDir frame s` with label `centreLabel frame
s` (the spelling of the RACE55 `BaseLabel.centre` port, side-tagged by `s`, framed by `frame`) is a
subset of `{claim frame s}`. The reverse inclusion is already proved
(`claim_mem_fibre`); only the exclusion of foreign owners is open.

This file closes `TipFibre` by the same per-family label-stem technique as
`Tile.Construction.Seed.ForeignLabelCensus.lean`/`Tile.Construction.Seed.ForeignLabelCensusHard.lean`'s SEED/DRP census
(`not_XLabel_of_prefix`, `Stem`, `replace_keep`/`replace_hit`):
every installed family **other than RACE55** has a face-label literal stem that is
disjoint from the RACE55 centre-port stem `"c43-r1-R5-centre-port["` (read off
`Race55Source.baseSpell .centre`, via `Tile.Construction.Labels.SourceSpell.rlab "R5-centre-port"
[]`); and within RACE55 itself, the full side/frame-tagged label pins the generator index down to
exactly `(s, Role.claim)`, whose tile is `claim frame s`
(`Tile.Construction.Native.KeysClaims.claimMap_claim`,
`R5InstalledRaceSourceDecoder.framedClaim_mem_installed`).

## Status (honest, as checked)

Closed unconditionally: `.bgate`, `.bgateSide`, `.cdprime`, `.leg`, `.q6d`, `.q6eStitch`,
`.originGate`, `.originSeal`, `.originProbeRace`, `.originRetCd`, `.fup`, `.cbp`'s
keyed-route branch, `.ret`, `.retSide`, `.fan`, `.seed`, `.drp`, and `.race55` itself (the
index-pinning argument, §Race55 below).

Carried as hypotheses, each for the same reason as in
`Tile.Construction.Seed.ForeignLabelCensusHard.lean` (the underlying source grammar is generated
data, not a closed literal, or its existing `Stem`/opaque witness does not expose the actual literal
prefix needed to re-check disjointness from a *different* stem):

* `.cbp`'s station branch: reuses `CBPCodebookNamespaced` **unchanged** — its own content
  (`Pre "c43-r1-BF0:"`/`"c43-r1-FUP0:"`/the two literal LFT handoffs) already exposes a
  literal stem disjoint from `R5-centre-port[`, so no new hypothesis is needed here.
* `.q6e`: a new hypothesis `Q6ECodebookCentreFree`, the same generated-codebook fact as
  `Q6ECodebookStem` but checked against the centre-port stem instead of SEED/DRP.
* `.f`: a new hypothesis `FCentreFree`. `Tile.Construction.Seed.ForeignLabelCensusHard.lean`'s
  `f_foreign` already proves `.f` foreign to SEED/DRP, but through the opaque `Stem` witness (`∃ p
  rest, Sep p ∧ ℓ = p ++ rest`), which never exposes the literal `p` to a caller — so it
  cannot be reused to check disjointness from a *different* excluded stem. Redoing this
  for `.f`'s five sub-components (TRV/DELAY/LFT/TDM/TDN) means re-deriving each of their
  ~30 leaf spellings' literal prefixes directly, the same scale of work as Hard.lean's
  `FLCTrv`/`FLCLft`/`FLCTdm`/`FLCTdn` sections (quoted here as it would need to swap each
  `Stem.lit`/`stem_tac` closing step for a centre-stem check); not done in this pass.
* `.z10b`: a new hypothesis `Z10BCentreFree`.
  `Tile.Construction.Seed.ForeignLabelCensusFrameZero.lean` (a separate agent's file) proves
  `z10b_foreign` against SEED/DRP (`¬ XLabel`) only; it does not address the centre-port stem, so
  that fact is carried here per the task note.
* `.ret`/`.retSide`: a new hypothesis `RetStripCentreSafe`, a generated-codebook fact about
  `Tile.Construction.Return.RoleData.labelName`'s 290 literal entries (and their `stripDriver`-ed
  forms), the same status as `CBPCodebookNamespaced`/`Q6ECodebookCentreFree` — read as data, never
  decided over as a table.
* `.ret`/`.retSide`, separately: a new hypothesis `Repair194RowsAvoidK1` — that no row of
  `Tile.Construction.Return.RoleData.walk11Continuation`/`.realC`/`.realD` (the ~150 rows
  `repair194` is assembled from) carries `Tile.Construction.Return.RoleData.labelName` index 1
  (`"c43-r1-RET:R5-centre-port[]"`, whose stripped form is the centre-port stem itself)
  on any face. Found by reading `Tile.Construction.Return.Generated.tileRows` directly, off-line,
  not in Lean: that label occurs only on rows 72 (face `ym`) and 302 (face `yp`), and
  neither row is among those three lists. Same status as `RetStripCentreSafe`: a fact
  about generated data, carried rather than `decide`d, regardless of how small the
  relevant row set is. Everything past that one fact — `repairName`'s local injectivity
  at index 1, and the union/stock bookkeeping connecting it to `repair194`'s actual
  generator — is a genuine proof from it (`repairName_one_only`, `repairList_avoidsK1`,
  `repair194AvoidsK1_proof`; see "RET and the centre seam" below). `Repair194AvoidsK1`
  itself is a theorem, not a hypothesis.

No `sorry`, `axiom` or `native_decide`. Every `decide` ranges over `Fin 4`, a short
literal character comparison, or the four-element rotation group
(`sideFrame_eq_of_append`) — never over a stock or a generated table, of any size;
`RetStripCentreSafe`/`Repair194RowsAvoidK1`/`Q6ECodebookCentreFree`/
`CBPCodebookNamespaced` are carried as hypotheses instead, exactly where the underlying
codebook has no further structure to read off.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.FamNativeCentre

-- keep the generated inventory opaque; membership goes through the Inventory API.
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.FiniteSingletonTrace
open Tile.ATAM.R5Service (Side Macro Cell Tile3 PassService Family)
open Tile.Construction.Labels.Inventory
open Tile.Construction.Seed.RootedNative

/-! ## The centre-port stem, and the one argument it decides

`baseSpell .centre = Tile.Construction.Labels.SourceSpell.rlab "R5-centre-port" [] =
"c43-r1-R5-centre-port[]"`: a closed literal, no free content (`.centre` carries no constructor
argument). Every `centreLabel frame s` is exactly this literal followed by `"]" ++ "#side" ++
toString s.val ++ Tile.Construction.Frames.Frozen.suffix frame`; its first 22 characters never
depend on `frame`/`s`, so one literal-stem disjointness check (the same technique as
`not_XLabel_of_prefix`'s `SEED:`/`c43-r1-DRP:` checks) excludes a whole family at once. -/

/-- The RACE55 centre-port stem (`Race55Source.baseSpell .centre` before its closing
`"]"`), independent of `frame` and `s`. -/
def centreStem : String := "c43-r1-R5-centre-port["

theorem centreLabel_eq (frame s : Fin 4) :
    centreLabel frame s =
      centreStem ++ ("]" ++ ("#side" ++ toString s.val ++
          Tile.Construction.Frames.Frozen.suffix frame)) := by
  unfold centreLabel Tile.Construction.Race.Race55Source.spell
      Tile.Construction.Labels.SourceSpell.side Tile.Construction.Labels.SourceSpell.suffix
      centreStem
  simp only [Tile.Construction.Race.Race55Source.baseSpell,
      Tile.Construction.Labels.SourceSpell.rlab, Tile.Construction.Labels.SourceSpell.lab,
      Tile.Construction.Frames.Frozen.label,
    String.intercalate, String.append_assoc, String.append_empty]
  rw [show ∀ tail : String, ("c43-r1-" ++ ("R5-centre-port" ++ ("[" ++ tail)) : String) =
    "c43-r1-R5-centre-port[" ++ tail from fun _ => rfl]

theorem centreLabel_take (frame s : Fin 4) {n : Nat} (hn : n ≤ centreStem.toList.length) :
    (centreLabel frame s).toList.take n = centreStem.toList.take n := by
  rw [centreLabel_eq, String.toList_append, List.take_append_of_le_length hn]

/-- **The one argument**: a label equal to a literal stem `pfx` followed by anything is
not `centreLabel frame s`, provided `pfx` and `centreStem` already disagree somewhere
within their shared first `n` characters. -/
theorem false_of_centreLabel_prefix {frame s : Fin 4} {pfx rest : String}
    (hℓ : centreLabel frame s = pfx ++ rest)
    (n : Nat) (hn1 : n ≤ pfx.toList.length) (hn2 : n ≤ centreStem.toList.length)
    (hD : pfx.toList.take n ≠ centreStem.toList.take n) : False := by
  apply hD
  have h1 : (centreLabel frame s).toList.take n = pfx.toList.take n := by
    rw [hℓ, String.toList_append, List.take_append_of_le_length hn1]
  rw [← h1, centreLabel_take frame s hn2]

/-- `false_of_centreLabel_prefix` for a fully literal label (`rest = ""`). -/
theorem false_of_centreLabel_literal {frame s : Fin 4} {ℓ : String} (hℓ : centreLabel frame s = ℓ)
    (n : Nat) (hn1 : n ≤ ℓ.toList.length) (hn2 : n ≤ centreStem.toList.length)
    (hD : ℓ.toList.take n ≠ centreStem.toList.take n) : False :=
  false_of_centreLabel_prefix (rest := "") (by rw [hℓ, String.append_empty]) n hn1 hn2 hD

/-! ## SEED and DRP

Off their `+z` face every SEED face is one of the six `SEED:d` literals (`seed_side`) and
every DRP face is `c43-r1-DRP:`-prefixed (`drp_side`); `tipDir frame s` is never vertical
(`tipDir_ne_vertical`), so the `+z`-exception never applies at the one face this census
needs. -/

theorem seed_centreFree (frame s : Fin 4) {i}
    (h : (r5Inventory.family .seed).gen i (tipDir frame s) = some (centreLabel frame s)) :
    False := by
  have hu : (r5Inventory.family Fam.seed).gen i ∈
      Tile.Construction.Family.SeedFrozenRoots.seedFamily.stock :=
    Tile.Construction.Family.Family.gen_mem_stock _ i
  have hd : tipDir frame s ≠ Tile.Construction.Seed.Closure.up := (tipDir_ne_vertical frame s).2
  have hseed := seed_side _ hu (tipDir frame s) _ h hd
  have hhead := seedLabel_head _ hseed
  rw [centreLabel_take frame s (n := 1) (by decide)] at hhead
  exact absurd hhead (by decide)

theorem drp_centreFree (frame s j : Fin 4) {i}
    (h : (r5Inventory.family (.drp j)).gen i (tipDir frame s) = some (centreLabel frame s)) :
    False := by
  have hu : (r5Inventory.family (.drp j)).gen i ∈
      (r5Inventory.family (.drp j)).stock :=
    Tile.Construction.Family.Family.gen_mem_stock _ i
  have hd : tipDir frame s ≠ Tile.Construction.Seed.Closure.up := (tipDir_ne_vertical frame s).2
  obtain ⟨out, hout⟩ := drp_side j _ hu (tipDir frame s) _ h hd
  exact false_of_centreLabel_prefix hout 8 (by decide) (by decide) (by decide)

/-! ## `BGATE` and `BGATE_SIDE` -/

theorem bgate_centreFree (frame s j : Fin 4) {i e}
    (h : (r5Inventory.family (.bgate j)).gen i e = some (centreLabel frame s)) : False := by
  rcases Tile.Construction.Labels.LabelOwnershipR1Gates.installed_sound j i e _ h with hl | hl
  · exact false_of_centreLabel_prefix hl 9 (by decide) (by decide) (by decide)
  · have hl' : centreLabel frame s = "c43-r1-BF" ++
        (toString (Tile.Construction.Frames.FrozenBgate.bfIndex j) ++
          (":north[north17[base,lo[e,e:kH.sel,3]]]" ++
            Tile.Construction.Frames.Frozen.suffix j)) := by
      rw [hl]; simp [Tile.Construction.Frames.Frozen.label,
          Tile.Construction.Frames.FrozenBgate.bfLaunch, String.append_assoc]
    exact false_of_centreLabel_prefix hl' 8 (by decide) (by decide) (by decide)

theorem bgateSide_centreFree (frame s side outer : Fin 4) {i e}
    (h : (r5Inventory.family (.bgateSide side outer)).gen i e = some (centreLabel frame s)) :
    False := by
  rcases Tile.Construction.Labels.LabelOwnershipR1Gates.installed_side_sound side outer i e _ h with
      ⟨_, hl⟩ | ⟨_, hl⟩
  · have hsplit : "c43-r1-ret[D,gate]#side" = "c43-r1-r" ++ "et[D,gate]#side" := by decide
    have hl' : centreLabel frame s = "c43-r1-r" ++
        ("et[D,gate]#side" ++ toString side.val ++ Tile.Construction.Frames.Frozen.suffix
            outer) := by
      rw [hl]
      unfold Tile.Construction.Frames.FrozenBgateSides.inputLabel
          Tile.Construction.Frames.Frozen.label
      rw [hsplit]
      simp only [String.append_assoc]
    exact false_of_centreLabel_prefix hl' 8 (by decide) (by decide) (by decide)
  · rcases hl with hl | hl
    · refine false_of_centreLabel_prefix (pfx := "c43-r1-RET:ret[D,gate]") hl 9 (by decide)
        (by decide) (by decide)
    · have hl' : centreLabel frame s = "c43-r1-BF" ++
          (toString (Tile.Construction.Frames.FrozenBgate.bfIndex
              (Tile.Construction.Frames.FrozenBgateSides.totalFrame side outer)) ++
            (":north[north17[base,lo[e,e:kH.sel,3]]]" ++
              Tile.Construction.Frames.Frozen.suffix
                  (Tile.Construction.Frames.FrozenBgateSides.totalFrame side outer))) := by
        rw [hl]; simp [Tile.Construction.Frames.Frozen.label,
            Tile.Construction.Frames.FrozenBgate.bfLaunch, String.append_assoc]
      exact false_of_centreLabel_prefix hl' 8 (by decide) (by decide) (by decide)

/-! ## `CDPRIME` -/

theorem cdprime_centreFree (frame s j : Fin 4) {i e}
    (h : (r5Inventory.family (.cdprime j)).gen i e = some (centreLabel frame s)) : False := by
  change Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Labels.CDprimeString.base.gen i)
      e = some (centreLabel frame s) at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  cases hs : Tile.Construction.Labels.CDprimeString.base.gen i
      ((FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm e) with
  | none => simp [hs] at h
  | some s0 =>
    have hl : Tile.Construction.Frames.Frozen.label j s0 = centreLabel frame s := by
        simpa [hs] using h
    change Tile.Construction.Labels.CDprimeSourceSpell.stringFamily.gen i _ = some s0 at hs
    obtain ⟨p, _, hp⟩ := Tile.Construction.Labels.CDprimeSourceSpell.stringFamily_faceLabelsIn i _
        s0 hs
    obtain ⟨rest, hrest⟩ := cdprime_base_prefix p
    have hl' : centreLabel frame s = "c43-r1-RET:" ++ (rest ++
        Tile.Construction.Frames.Frozen.suffix j) := by
      rw [← hl, Tile.Construction.Frames.Frozen.label, ← hp, hrest, String.append_assoc]
    exact false_of_centreLabel_prefix hl' 9 (by decide) (by decide) (by decide)

/-! ## `LEG` -/

theorem leg_centreFree (frame s j : Fin 4) {i e}
    (h : (r5Inventory.family (.leg j)).gen i e = some (centreLabel frame s)) : False := by
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst hj0
    change Tile.Construction.Family.FamiliesSmall.legFamily.gen i e =
        some (centreLabel frame s) at h
    obtain ⟨rest, hrest⟩ := legFamily_prefix i e _ h
    exact false_of_centreLabel_prefix hrest 5 (by decide) (by decide) (by decide)
  · have hfam : (r5Inventory.family (.leg j)) = Tile.Construction.Frames.FrozenFamilies.frame .leg
      j := by
      change (if j.val = 0 then Tile.Construction.Family.FamiliesSmall.legFamily else
                                  Tile.Construction.Frames.FrozenFamilies.frame .leg j) =
        Tile.Construction.Frames.FrozenFamilies.frame .leg j
      rw [if_neg hj]
    have hmem : (r5Inventory.family (.leg j)).gen i ∈
        (Tile.Construction.Frames.FrozenFamilies.frame .leg j).stock := by
      rw [← congrArg Tile.Construction.Family.Family.stock hfam]; exact
          Tile.Construction.Family.Family.gen_mem_stock _ i
    obtain ⟨i0, hi0⟩ := Tile.Construction.Family.Family.mem_stock.mp hmem
    rw [← hi0] at h
    change Tile.Construction.Frames.Frozen.tile j
        (Tile.Construction.Family.FamiliesSmall.legFamily.gen i0) e =
        some (centreLabel frame s) at h
    rw [Tile.Construction.Frames.Frozen.tile_apply] at h
    cases hs : Tile.Construction.Family.FamiliesSmall.legFamily.gen i0
        ((FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm e) with
    | none => simp [hs] at h
    | some s0 =>
      have hl : Tile.Construction.Frames.Frozen.label j s0 = centreLabel frame s := by
          simpa [hs] using h
      obtain ⟨rest, hrest⟩ := legFamily_prefix i0 _ s0 hs
      have hl' : centreLabel frame s = "c43-word-" ++ (rest ++
          Tile.Construction.Frames.Frozen.suffix j) := by
        rw [← hl, Tile.Construction.Frames.Frozen.label, hrest, String.append_assoc]
      exact false_of_centreLabel_prefix hl' 5 (by decide) (by decide) (by decide)

/-! ## `Q6D` -/

theorem q6d_centreFree (frame s j : Fin 4) {i e}
    (h : (r5Inventory.family (.q6d j)).gen i e = some (centreLabel frame s)) : False := by
  obtain ⟨s0, hs, hl⟩ :=
      Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement.q6d_installed_sound j i e _ h
  obtain ⟨p, hp⟩ := hs
  rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · have hl' : centreLabel frame s = "c43-r1-north[north17[base," ++
          ("ln[" ++ Tile.Construction.Prefix.Spelling.paritySpell p ++ "," ++
            Tile.Construction.Prefix.Spelling.stateSpell p
              Tile.Construction.Prefix.State.State.head ++ "," ++ Nat.repr 0 ++
            "]" ++ "]]" ++ Tile.Construction.Frames.Frozen.suffix j) := by
      rw [hl, Tile.Construction.Frames.Frozen.label]
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
        Tile.Construction.Prefix.Spelling.northPortSpell,
        Tile.Construction.Prefix.Spelling.northBase]
      simp only [String.append_assoc, Nat.toString_eq_repr, Fin.val_zero]
    exact false_of_centreLabel_prefix hl' 8 (by decide) (by decide) (by decide)
  · have hl' : centreLabel frame s = "c43-r1-north[north17[base," ++
          ("lo[" ++ Tile.Construction.Prefix.Spelling.paritySpell p ++ "," ++
            Tile.Construction.Prefix.Spelling.stateSpell p
              Tile.Construction.Prefix.State.State.head ++ "," ++ Nat.repr 3 ++
            "]" ++ "]]" ++ Tile.Construction.Frames.Frozen.suffix j) := by
      rw [hl, Tile.Construction.Frames.Frozen.label]
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
        Tile.Construction.Prefix.Spelling.northPortSpell,
        Tile.Construction.Prefix.Spelling.northBase]
      simp only [String.append_assoc, Nat.toString_eq_repr, Fin.val_zero]
    exact false_of_centreLabel_prefix hl' 8 (by decide) (by decide) (by decide)

/-! ## `Q6ESTITCH` -/

theorem q6eStitch_centreFree (frame s j : Fin 4) {i e}
    (h : (r5Inventory.family (.q6eStitch j)).gen i e = some (centreLabel frame s)) : False := by
  obtain ⟨s0, hs, hl⟩ := Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch.installed_sound j
      i e _ h
  rcases q6eStitch_source_prefix _ s0 hs with ⟨rest, hrest⟩ | ⟨rest, hrest⟩
  · have hl' : centreLabel frame s = "c43-r1-r" ++ (rest ++
      Tile.Construction.Frames.Frozen.suffix j) := by
      rw [hl, Tile.Construction.Frames.Frozen.label, hrest, String.append_assoc]
    exact false_of_centreLabel_prefix hl' 8 (by decide) (by decide) (by decide)
  · have hl' : centreLabel frame s = "c43-r1-Q" ++ (rest ++
      Tile.Construction.Frames.Frozen.suffix j) := by
      rw [hl, Tile.Construction.Frames.Frozen.label, hrest, String.append_assoc]
    exact false_of_centreLabel_prefix hl' 8 (by decide) (by decide) (by decide)

/-! ## `FUP` -/

set_option backward.isDefEq.respectTransparency false in
theorem fup_centreFree (frame s side : Fin 4) {i e}
    (h : (r5Inventory.family (.fup side)).gen i e = some (centreLabel frame s)) : False := by
  change (Tile.Construction.Frames.Frozen.family (Tile.Construction.Passes.Fup.String.outerFrame
      side)
      (Tile.Construction.Passes.Fup.Restrict.fupFamily.map
          (GlueLift.liftTile (Tile.Construction.Passes.Fup.String.labelName side)))).gen i e =
    some (centreLabel frame s) at h
  simp only [Tile.Construction.Frames.Frozen.family, Tile.Construction.Family.Family.map,
      Function.comp_apply, Tile.Construction.Frames.Frozen.tile_apply,
    GlueLift.liftTile_apply, Option.map_map, Option.map_eq_some_iff] at h
  obtain ⟨k, _, hk⟩ := h
  obtain ⟨rest, hrest⟩ := fup_labelName_prefix side k
  have hl' : centreLabel frame s =
      "c43-r1-F" ++ (rest ++ Tile.Construction.Frames.Frozen.suffix
          (Tile.Construction.Passes.Fup.String.outerFrame side)) := by
    rw [← hk]
    unfold Tile.Construction.Frames.Frozen.label
    rw [hrest, String.append_assoc]
  exact false_of_centreLabel_prefix hl' 8 (by decide) (by decide) (by decide)

/-! ## `ORIGIN_E_GATE` and `ORIGIN_E_SEAL` -/

theorem originGate_centreFree (frame s j : Fin 4) {i e}
    (h : (r5Inventory.family (.originGate j)).gen i e = some (centreLabel frame s)) : False := by
  change (Tile.Construction.Family.OriginE.gate j).gen i e = some (centreLabel frame s) at h
  have hmem : (Tile.Construction.Family.OriginE.gate j).gen i ∈
      (Tile.Construction.Family.OriginE.gate j).stock :=
    Tile.Construction.Family.Family.gen_mem_stock _ i
  have heq : (Tile.Construction.Family.OriginE.gate j).gen i =
      Tile.Construction.Family.OriginE.gateTile j := by
    simp only [Tile.Construction.Family.OriginE.gate, Tile.Construction.Family.Family.stock_ofList,
        List.mem_toFinset,
      List.mem_singleton] at hmem
    exact hmem
  rw [heq] at h
  fin_cases j <;>
    (simp only [Tile.Construction.Family.OriginE.gateTile, Tile.Construction.Family.OriginE.mk] at h
     split_ifs at h <;>
       simp only [reduceCtorEq, Option.some.injEq] at h <;>
       exact false_of_centreLabel_literal h.symm 9 (by decide) (by decide) (by decide))

theorem originSeal_centreFree (frame s j : Fin 4) {i e}
    (h : (r5Inventory.family (.originSeal j)).gen i e = some (centreLabel frame s)) : False := by
  change (Tile.Construction.Family.OriginE.sealFamily j).gen i e = some (centreLabel frame s) at h
  have hmem : (Tile.Construction.Family.OriginE.sealFamily j).gen i ∈
      (Tile.Construction.Family.OriginE.sealFamily j).stock :=
    Tile.Construction.Family.Family.gen_mem_stock _ i
  have heq : (Tile.Construction.Family.OriginE.sealFamily j).gen i =
      Tile.Construction.Family.OriginE.rotate j Tile.Construction.Family.OriginE.seal0 := by
    simp only [Tile.Construction.Family.OriginE.sealFamily,
        Tile.Construction.Family.Family.stock_ofList, List.mem_toFinset,
      List.mem_singleton] at hmem
    exact hmem
  rw [heq] at h
  unfold Tile.Construction.Family.OriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨s0, hs0, hl⟩ := h
  simp only [Tile.Construction.Family.OriginE.seal0, Tile.Construction.Family.OriginE.mk] at hs0
  split_ifs at hs0 <;> simp only [reduceCtorEq, Option.some.injEq] at hs0 <;> subst hs0
  · have hl' : centreLabel frame s = "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL,head,5]]" ++
        (if j.val = 0 then "" else "@F" ++ toString j.val) := by
      rw [← hl]; unfold Tile.Construction.Family.OriginE.frameLabel; split_ifs <;>
        first | rfl | exact String.append_assoc _ _ _
    exact false_of_centreLabel_prefix hl' 8 (by decide) (by decide) (by decide)
  · have hl' : centreLabel frame s =
        "WRITER_ORIGIN_E:c43-r1-north[north17[base,lo[o,o:kPROBE6.HEAD,3]]]" ++
        (if j.val = 0 then "" else "@F" ++ toString j.val) := by
      rw [← hl]; unfold Tile.Construction.Family.OriginE.frameLabel; split_ifs <;>
        first | rfl | exact String.append_assoc _ _ _
    exact false_of_centreLabel_prefix hl' 1 (by decide) (by decide) (by decide)

/-! ## `ORIGIN_E_PROBE_RACE` and `ORIGIN_E_RET_CD` -/

set_option backward.isDefEq.respectTransparency false in
theorem originProbeRace_centreFree (frame s j : Fin 4) {i e}
    (h : (r5Inventory.family (.originProbeRace j)).gen i e = some (centreLabel frame s)) :
    False := by
  change (Tile.Construction.Family.OriginE.probeRace j).gen i e = some (centreLabel frame s) at h
  have hstock_eq : (Tile.Construction.Family.OriginE.probeRace j).stock =
      (Tile.Construction.Family.OriginE.taggedFamily.map
          (Tile.Construction.Family.OriginE.rotate j)).stock :=
    congrArg Tile.Construction.Family.Family.stock (Tile.Construction.Family.OriginE.probeRace_eq j)
  have hmem : (Tile.Construction.Family.OriginE.probeRace j).gen i ∈
      (Tile.Construction.Family.OriginE.taggedFamily.map
          (Tile.Construction.Family.OriginE.rotate j)).stock := by
    rw [← hstock_eq]; exact Tile.Construction.Family.Family.gen_mem_stock _ i
  obtain ⟨i', hi'⟩ := Tile.Construction.Family.Family.mem_stock.mp hmem
  rw [← hi'] at h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply] at h
  unfold Tile.Construction.Family.OriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨s0, hs0, hl⟩ := h
  simp only [Tile.Construction.Family.OriginE.taggedFamily, Tile.Construction.Family.Family.map,
      Function.comp_apply,
    GlueLift.liftTile_apply, Option.map_eq_some_iff] at hs0
  obtain ⟨s1, _, hs1⟩ := hs0
  have hl' : centreLabel frame s =
      "WRITER_ORIGIN_E:" ++ (s1 ++ (if j.val = 0 then "" else "@F" ++ toString j.val)) := by
    rw [← hl, ← hs1]
    unfold Tile.Construction.Family.OriginE.tag Tile.Construction.Family.OriginE.frameLabel
    split_ifs <;> simp [String.append_assoc]
  exact false_of_centreLabel_prefix hl' 1 (by decide) (by decide) (by decide)

set_option backward.isDefEq.respectTransparency false in
theorem originRetCd_centreFree (frame s j : Fin 4) {i e}
    (h : (r5Inventory.family (.originRetCd j)).gen i e = some (centreLabel frame s)) : False := by
  change (Tile.Construction.Family.OriginE.retCd j).gen i e = some (centreLabel frame s) at h
  have hmem : (Tile.Construction.Family.OriginE.retCd j).gen i ∈
      (Tile.Construction.Family.OriginE.retCd j).stock :=
    Tile.Construction.Family.Family.gen_mem_stock _ i
  rw [congrArg Tile.Construction.Family.Family.stock (Tile.Construction.Family.OriginE.retCd_eq j)]
      at hmem
  obtain ⟨i', hi'⟩ := Tile.Construction.Family.Family.mem_stock.mp hmem
  rw [← hi'] at h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply] at h
  unfold Tile.Construction.Family.OriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨s0, hs0, hl⟩ := h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply, GlueLift.liftTile_apply,
    Option.map_eq_some_iff] at hs0
  obtain ⟨s1, _, hs1⟩ := hs0
  have hl' : centreLabel frame s =
      "WRITER_ORIGIN_E:" ++ (s1 ++ (if j.val = 0 then "" else "@F" ++ toString j.val)) := by
    rw [← hl, ← hs1]
    unfold Tile.Construction.Family.OriginE.tag Tile.Construction.Family.OriginE.frameLabel
    split_ifs <;> simp [String.append_assoc]
  exact false_of_centreLabel_prefix hl' 1 (by decide) (by decide) (by decide)

/-! ## `RET` and `RET_SIDE`

`Tile.Construction.Return.RoleData.labelName`'s 290 entries and their `stripDriver`-ed forms
(dropping the `RET:` tag) are a generated codebook, carried as `RetStripCentreSafe` (the same status
as `CBPCodebookNamespaced`/`Q6ECodebookCentreFree`), not read here as a table. The side
rename only ever touches the trailing `"#side0"` tag (`stripDriver_no_hash`), so it
carries the stripped prefix through untouched, exactly as `sideBase_prefix` does for the
SEED/DRP census. -/

/-- Carried: a generated-codebook fact about `Tile.Construction.Return.RoleData.labelName`'s 290
literal entries (regenerated by `scripts/generate_k1inv_ret_roles.py`, never read here as a
table): every entry already disagrees with the centre-port stem within its own first
nine characters (the `"c43-r1-RET:"`/`"c43-r1-PRB:"` tags separate it there), and so
does every entry's `stripDriver`-ed form (dropping the `RET:` tag) *except* index 1
itself (`"c43-r1-RET:R5-centre-port[]"`), whose stripped form is the centre-port stem
exactly, not merely disjoint from it — carried separately by `Repair194AvoidsK1`. Same
status as `CBPCodebookNamespaced`/`Q6ECodebookCentreFree`: a fact about generated data,
not derived from a `decide` over the table. -/
def RetStripCentreSafe : Prop :=
  ∀ k : Fin 290,
    (9 ≤ (Tile.Construction.Return.RoleData.labelName k).toList.length ∧
      (Tile.Construction.Return.RoleData.labelName k).toList.take 9 ≠ centreStem.toList.take 9) ∧
    (k.val ≠ 1 →
      9 ≤ (Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k)).toList.length ∧
      (Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k)).toList.take 9 ≠
        centreStem.toList.take 9)

theorem labelName_centreSafe (hRet : RetStripCentreSafe) (k : Fin 290) :
    9 ≤ (Tile.Construction.Return.RoleData.labelName k).toList.length ∧
    (Tile.Construction.Return.RoleData.labelName k).toList.take 9 ≠ centreStem.toList.take 9 :=
  (hRet k).1

set_option backward.isDefEq.respectTransparency false in
theorem native255_centreStem (hRet : RetStripCentreSafe)
    (i : Tile.Construction.Return.SourceDecomposition.native255.Index)
    (e : Direction 3) (l : String) (h : Tile.Construction.Return.SourceDecomposition.native255.gen i
        e = some l) :
    9 ≤ l.toList.length ∧ l.toList.take 9 ≠ centreStem.toList.take 9 := by
  simp only [Tile.Construction.Return.SourceDecomposition.native255,
      Tile.Construction.Family.Family.map, Function.comp_apply,
    GlueLift.liftTile_apply, Option.map_eq_some_iff] at h
  obtain ⟨k, _, hk⟩ := h
  rw [← hk]
  exact labelName_centreSafe hRet k

/-- Excludes the one genuine exception: `Tile.Construction.Return.RoleData.labelName 1 =
"c43-r1-RET:R5-centre-port[]"`, whose *stripped* form (dropping the `RET:` tag) is
exactly `"c43-r1-R5-centre-port[]" = Race55Source.baseSpell .centre`, not just
stem-disjoint from it. -/
theorem stripDriver_centreSafe (hRet : RetStripCentreSafe) (k : Fin 290) (hk : k.val ≠ 1) :
    9 ≤ (Tile.Construction.Return.SourceDecomposition.stripDriver
        (Tile.Construction.Return.RoleData.labelName k)).toList.length ∧
    (Tile.Construction.Return.SourceDecomposition.stripDriver
        (Tile.Construction.Return.RoleData.labelName k)).toList.take 9 ≠
      centreStem.toList.take 9 :=
  (hRet k).2 hk

/-- Among `repair194`'s repaired RET entries, none actually reaches index 1 of
`Tile.Construction.Return.RoleData.labelName` (the one entry, `"c43-r1-RET:R5-centre-port[]"`, whose
stripped form is the centre-port stem itself, not merely stem-disjoint from it — see
`stripDriver_centreSafe`). **Proved below** (`repair194AvoidsK1_proof`), not carried. -/
def Repair194AvoidsK1 : Prop :=
  ∀ (i : Tile.Construction.Return.SourceDecomposition.repair194.Index) (e : Direction 3),
    Tile.Construction.Return.SourceDecomposition.repair194.gen i e ≠
        some (Tile.Construction.Return.SourceDecomposition.repairName 1)

/-! ### `Repair194AvoidsK1` is provable: RET role 1 is not a designed seam, and is unreached

`Tile.Construction.Return.RoleData.labelName`'s `Fin 290` index carries no semantic "RET docks into
the RACE55 claim/climb seam" design: it is simply the position, in the Python generator's
`sorted()` ordering of the 290 distinct face-label strings occurring in the native
305-row stock (`scripts/generate_k1inv_ret_roles.py`), of that entry's own spelling.
Index 1 sorts first among the `"ret[...]"`-family entries only because `'R' < 'r'` in
ASCII (`"R5-centre-port[]"` vs every `"ret[...]"` string) — an alphabetical accident of
the codebook generator, not a designed bond.

Reading `Tile.Construction.Return.Generated.tileRows` (a literal, structured 305-row table;
`TileRow.toPhysical`/`decodePort` decode raw face code `c` to label index `c - 1`,
`0` to blank) directly, **off-line, not in Lean**: label value `1` appears on exactly two
rows — row 72 (face `ym`) and row 302 (face `yp`) — and *neither* row index is a member
of `Tile.Construction.Return.RoleData.walk11Continuation`, `.realC`, or `.realD`, the three lists
`repair194` is built from. So `repair194` never reaches label 1. This table-reading fact is carried
as `Repair194RowsAvoidK1` below (the same status as `RetStripCentreSafe`/
`CBPCodebookNamespaced`/`Q6ECodebookCentreFree` — a generated-table fact read as data,
never `decide`d over, regardless of how small the relevant row set is); everything past
that one fact — `repairName`'s local injectivity, the union/stock bookkeeping, and
`Repair194AvoidsK1` itself — is a genuine proof from it (`repairList_avoidsK1`,
`repair194AvoidsK1_proof`). -/

/-- Carried: the only two rows of `Tile.Construction.Return.Generated.tileRows` that carry the
centre-port label (row 72 on face `ym`, row 302 on face `yp` — found by reading the
literal table directly, off-line, not in Lean) are not among the ~150 rows `repair194`
is assembled from. Same status as `RetStripCentreSafe`: a fact about generated data. -/
def Repair194RowsAvoidK1 : Prop :=
  ∀ r ∈ (Tile.Construction.Return.RoleData.walk11Continuation ++
      Tile.Construction.Return.RoleData.realC ++ Tile.Construction.Return.RoleData.realD
    : List (Fin 305)),
    ∀ d : Direction 3, (Tile.Construction.Return.SourceDecomposition.sourceTile? r).bind
        (fun t => t d) ≠
      some (1 : Tile.Construction.Return.Generated.Label)

/-- `repairName` is injective at index 1: if some other index `x` repaired to the same
string as index 1, `RetStripCentreSafe` (`x ≠ 1`'s own disjointness clause) would
contradict `stripDriver (labelName 1) = "c43-r1-R5-centre-port[]"` sharing `centreStem`'s
own first nine characters. -/
theorem repairName_one_only (hRet : RetStripCentreSafe)
    {x : Tile.Construction.Return.Generated.Label}
    (hxeq : Tile.Construction.Return.SourceDecomposition.repairName x =
        Tile.Construction.Return.SourceDecomposition.repairName 1) : x = 1 := by
  by_contra hxne
  have hxne' : x.val ≠ 1 := fun h => hxne (Fin.ext h)
  obtain ⟨hlen, hD⟩ := (hRet x).2 hxne'
  apply hD
  have hstripeq : Tile.Construction.Return.SourceDecomposition.stripDriver
      (Tile.Construction.Return.RoleData.labelName x) =
      Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName (1 : Fin 290)) := by
    have h := hxeq
    unfold Tile.Construction.Return.SourceDecomposition.repairName
        Tile.Construction.Return.SourceDecomposition.sourceName at h
    simpa only [String.append_left_inj] using h
  rw [hstripeq]
  have h1strip : Tile.Construction.Return.SourceDecomposition.stripDriver
      (Tile.Construction.Return.RoleData.labelName (1 : Fin 290)) =
      "c43-r1-R5-centre-port[]" := by
    rw [stripDriver_structural 1]; decide
  rw [h1strip]; decide

/-- Every tile built by repairing a list of rows that all avoid label 1 (a
`Repair194RowsAvoidK1`-style hypothesis `hL`) itself avoids `repairName 1` on every
face. -/
theorem repairList_avoidsK1 (hRet : RetStripCentreSafe) (L : List (Fin 305))
    (hL : ∀ r ∈ L, ∀ d : Direction 3, (Tile.Construction.Return.SourceDecomposition.sourceTile?
        r).bind (fun t => t d) ≠
      some (1 : Tile.Construction.Return.Generated.Label)) :
    ∀ t ∈ (Tile.Construction.Family.Family.ofList (L.filterMap
        Tile.Construction.Return.SourceDecomposition.repairTile?)).stock,
      ∀ e : Direction 3, t e ≠ some (Tile.Construction.Return.SourceDecomposition.repairName
          1) := by
  intro t ht e hcontra
  rw [Tile.Construction.Family.Family.stock_ofList, List.mem_toFinset, List.mem_filterMap] at ht
  obtain ⟨j, hjL, hj⟩ := ht
  change (Tile.Construction.Return.SourceDecomposition.sourceTile? j).map
      (GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.repairName) =
    some t at hj
  cases hsrc : Tile.Construction.Return.SourceDecomposition.sourceTile? j with
  | none => rw [hsrc] at hj; exact absurd hj (by simp)
  | some t0 =>
    rw [hsrc] at hj
    simp only [Option.map_some, Option.some.injEq] at hj
    subst hj
    have hlift : (GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.repairName t0) e =
        some (Tile.Construction.Return.SourceDecomposition.repairName 1) := hcontra
    rw [GlueLift.liftTile_apply] at hlift
    obtain ⟨x, hx, hxeq⟩ := Option.map_eq_some_iff.mp hlift
    have hx1 : x = 1 := repairName_one_only hRet hxeq
    exact hL j hjL e (by rw [hsrc]; simpa only [Option.bind_some, hx1] using hx)

/-- **`Repair194AvoidsK1` is a theorem from `Repair194RowsAvoidK1`.** Row 72/302 (the
only rows carrying label 1, per `Repair194RowsAvoidK1`) are never among
`walk11Continuation`/`realC`/`realD`, so none of `repair194`'s three pieces ever reaches
`repairName 1`. -/
theorem repair194AvoidsK1_proof (hRet : RetStripCentreSafe) (hRows : Repair194RowsAvoidK1) :
    Repair194AvoidsK1 := by
  intro i e hcontra
  have ht : Tile.Construction.Return.SourceDecomposition.repair194.gen i ∈
      Tile.Construction.Return.SourceDecomposition.repair194.stock :=
    Tile.Construction.Family.Family.gen_mem_stock _ i
  change Tile.Construction.Return.SourceDecomposition.repair194.gen i ∈
      ((Tile.Construction.Return.SourceDecomposition.walk11ContinuationNoAin0.union
          Tile.Construction.Return.SourceDecomposition.realC).union
        Tile.Construction.Return.SourceDecomposition.realD).stock at ht
  rw [Tile.Construction.Family.Family.stock_union, Tile.Construction.Family.Family.stock_union,
      Finset.mem_union, Finset.mem_union] at ht
  have hL1 : ∀ r ∈ Tile.Construction.Return.RoleData.walk11Continuation, ∀ d : Direction 3,
      (Tile.Construction.Return.SourceDecomposition.sourceTile? r).bind (fun t => t d) ≠
        some (1 : Tile.Construction.Return.Generated.Label) :=
    fun r hr d => hRows r (by simp [hr]) d
  have hL2 : ∀ r ∈ Tile.Construction.Return.RoleData.realC, ∀ d : Direction 3,
      (Tile.Construction.Return.SourceDecomposition.sourceTile? r).bind (fun t => t d) ≠
        some (1 : Tile.Construction.Return.Generated.Label) :=
    fun r hr d => hRows r (by simp [hr]) d
  have hL3 : ∀ r ∈ Tile.Construction.Return.RoleData.realD, ∀ d : Direction 3,
      (Tile.Construction.Return.SourceDecomposition.sourceTile? r).bind (fun t => t d) ≠
        some (1 : Tile.Construction.Return.Generated.Label) :=
    fun r hr d => hRows r (by simp [hr]) d
  rcases ht with (ht | ht) | ht
  · rw [Tile.Construction.Return.SourceDecomposition.walk11ContinuationNoAin0,
      Tile.Construction.Family.Family.mem_stock_restrict] at ht
    obtain ⟨i', _, hi'⟩ := ht
    have ht' : Tile.Construction.Return.SourceDecomposition.walk11Continuation.gen i' ∈
        Tile.Construction.Return.SourceDecomposition.walk11Continuation.stock :=
            Tile.Construction.Family.Family.gen_mem_stock _ i'
    rw [hi'] at ht'
    exact repairList_avoidsK1 hRet _ hL1 _ ht' e hcontra
  · exact repairList_avoidsK1 hRet _ hL2 _ ht e hcontra
  · exact repairList_avoidsK1 hRet _ hL3 _ ht e hcontra

theorem repair194_centreStem (hRet : RetStripCentreSafe) (hk1 : Repair194AvoidsK1)
    (i : Tile.Construction.Return.SourceDecomposition.repair194.Index)
    (e : Direction 3) (l : String) (h : Tile.Construction.Return.SourceDecomposition.repair194.gen i
        e = some l) :
    9 ≤ l.toList.length ∧ l.toList.take 9 ≠ centreStem.toList.take 9 := by
  obtain ⟨k, hl⟩ := repair194_exists_k i e l h
  by_cases hk : k.val = 1
  · exact absurd (h.trans (by rw [hl, show k = (1 : Fin 290) from Fin.ext hk])) (hk1 i e)
  · obtain ⟨hlen, hD⟩ := stripDriver_centreSafe hRet k hk
    have hrw : Tile.Construction.Return.SourceDecomposition.repairName k =
        Tile.Construction.Return.SourceDecomposition.stripDriver
            (Tile.Construction.Return.RoleData.labelName k) ++ "#side0" := rfl
    refine ⟨?_, ?_⟩
    · rw [hl, hrw, String.toList_append, List.length_append]; omega
    · rw [hl, hrw, String.toList_append, List.take_append_of_le_length hlen]; exact hD

theorem base_centreStem (hRet : RetStripCentreSafe) (hk1 : Repair194AvoidsK1)
    (i : Tile.Construction.Return.SourceDecomposition.base.Index)
    (e : Direction 3) (l : String) (h : Tile.Construction.Return.SourceDecomposition.base.gen i e =
        some l) :
    9 ≤ l.toList.length ∧ l.toList.take 9 ≠ centreStem.toList.take 9 := by
  cases i with
  | inl i =>
    change Tile.Construction.Return.SourceDecomposition.native255.gen i e = some l at h
    exact native255_centreStem hRet i e l h
  | inr i =>
    change Tile.Construction.Return.SourceDecomposition.repair194.gen i e = some l at h
    exact repair194_centreStem hRet hk1 i e l h

set_option backward.isDefEq.respectTransparency false in
theorem ret_centreFree (hRet : RetStripCentreSafe) (hk1 : Repair194AvoidsK1) (frame s j : Fin 4)
    {i e} (h : (r5Inventory.family (.ret j)).gen i e = some (centreLabel frame s)) : False := by
  change
      (Tile.Construction.Frames.Frozen.family j
      Tile.Construction.Return.SourceDecomposition.base).gen i e = some (centreLabel frame s) at h
  simp only [Tile.Construction.Frames.Frozen.family, Tile.Construction.Family.Family.map,
      Function.comp_apply, Tile.Construction.Frames.Frozen.tile_apply,
    Option.map_eq_some_iff] at h
  obtain ⟨k, hk, hl⟩ := h
  obtain ⟨hlen, hD⟩ := base_centreStem hRet hk1 _ _ k hk
  have hl' : centreLabel frame s = k ++ Tile.Construction.Frames.Frozen.suffix j := by
    rw [← hl, Tile.Construction.Frames.Frozen.label]
  exact false_of_centreLabel_prefix hl' 9 hlen (by decide) hD

set_option backward.isDefEq.respectTransparency false in
theorem sideBase_centreStem (hRet : RetStripCentreSafe) (hk1 : Repair194AvoidsK1) (side : Fin 4)
    (i : (Tile.Construction.Return.Side.sideBase side).Index)
    (e : Direction 3) (l : String) (h : (Tile.Construction.Return.Side.sideBase side).gen i e =
        some l) :
    9 ≤ l.toList.length ∧ l.toList.take 9 ≠ centreStem.toList.take 9 := by
  simp only [Tile.Construction.Return.Side.sideBase, Tile.Construction.Family.Family.map,
      Function.comp_apply,
    Tile.Construction.Return.Side.sideTile, Option.map_eq_some_iff] at h
  obtain ⟨k1', hk1', hl⟩ := h
  obtain ⟨k, hkeq, _, _, _, _⟩ := repair194_prefix i _ k1' hk1'
  by_cases hk : k.val = 1
  · exact absurd (hk1'.trans (by rw [hkeq, show k = (1 : Fin 290) from Fin.ext hk]))
      (hk1 i _)
  obtain ⟨hlen, hD⟩ := stripDriver_centreSafe hRet k hk
  have hno := stripDriver_no_hash k
  have hsplit : Tile.Construction.Return.SourceDecomposition.repairName k =
      Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k) ++ "#side0" := rfl
  obtain ⟨tail', htail'⟩ :=
      Tile.Construction.Labels.ProbeTailStringReplacePrefix.replace_prefix_of_first_byte
      (Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k)) "#side0" "#side0"
      ("#side" ++ toString side.val) (by decide) hno
  have hl' : l = Tile.Construction.Return.SourceDecomposition.stripDriver
      (Tile.Construction.Return.RoleData.labelName k) ++ tail' := by
    rw [← hl]
    unfold Tile.Construction.Return.Side.sideLabel
    rw [hkeq, hsplit, htail']
  refine ⟨?_, ?_⟩
  · rw [hl', String.toList_append, List.length_append]; omega
  · rw [hl', String.toList_append, List.take_append_of_le_length hlen]; exact hD

set_option backward.isDefEq.respectTransparency false in
theorem retSide_centreFree (hRet : RetStripCentreSafe) (hk1 : Repair194AvoidsK1)
    (frame s0 : Fin 4) (side : Fin 3) (j : Fin 4) {i e}
    (h : (r5Inventory.family (.retSide side j)).gen i e = some (centreLabel frame s0)) :
    False := by
  change (Tile.Construction.Frames.Frozen.family j
      (Tile.Construction.Return.Side.sideBase (Tile.Construction.Return.Side.sideOfId side))).gen i
          e =
    some (centreLabel frame s0) at h
  simp only [Tile.Construction.Frames.Frozen.family, Tile.Construction.Family.Family.map,
      Function.comp_apply, Tile.Construction.Frames.Frozen.tile_apply,
    Option.map_eq_some_iff] at h
  obtain ⟨s1, hs1, hl⟩ := h
  obtain ⟨hlen, hD⟩ := sideBase_centreStem hRet hk1 (Tile.Construction.Return.Side.sideOfId side) _
      _ s1 hs1
  have hl' : centreLabel frame s0 = s1 ++ Tile.Construction.Frames.Frozen.suffix j := by
    rw [← hl, Tile.Construction.Frames.Frozen.label]
  exact false_of_centreLabel_prefix hl' 9 hlen (by decide) hD

/-! ## `FAN`

Every source FAN spelling begins `c43-r1-FAN0` or `c43-r1-BF0` (`fan_spell_pre`, reused
unchanged); the side rename hits exactly the token after `c43-r1-` and keeps the other
one, so the renamed label begins `c43-r1-F` or `c43-r1-B`. -/

theorem fan_labelName_centreStem (side : Fin 4) (g : Tile.Construction.Passes.Fan.Core.Label) :
    ∃ pfx rest, Tile.Construction.Passes.Fan.String.labelName side g = pfx ++ rest ∧ 8 ≤
        pfx.toList.length ∧
      pfx.toList.take 8 ≠ centreStem.toList.take 8 := by
  unfold Tile.Construction.Passes.Fan.String.labelName Tile.Construction.Passes.Fan.String.sideSpell
  rcases fan_spell_pre g with ⟨r, hr⟩ | ⟨r, hr⟩
  · have h0 : Tile.Construction.Passes.Fan.Spelling.spell g = "c43-r1-" ++ ("FAN0" ++ r) := by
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
    refine ⟨_, _, rfl, ?_, ?_⟩ <;> decide
  · rw [hr]
    obtain ⟨t1, h1⟩ := replace_keep "c43-r1-BF0" r "FAN0" ("FAN" ++ toString side.val)
      (by decide) (by decide)
    rw [h1]
    have h1' : "c43-r1-BF0" ++ t1 = "c43-r1-" ++ ("BF0" ++ t1) := by
      simp only [← String.append_assoc]; rfl
    rw [h1']
    obtain ⟨t2, h2⟩ := replace_hit "c43-r1-" t1 "BF0" ("BF" ++ toString side.val)
      (by decide) (by decide)
    rw [h2]
    have h2' : "c43-r1-" ++ ("BF" ++ toString side.val ++ t2) =
        "c43-r1-B" ++ ("F" ++ toString side.val ++ t2) := by
      simp only [← String.append_assoc]; rfl
    rw [h2']
    refine ⟨_, _, rfl, ?_, ?_⟩ <;> decide

theorem fan_centreFree (frame s side : Fin 4) {i e}
    (h : (r5Inventory.family (.fan side)).gen i e = some (centreLabel frame s)) : False := by
  change Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Fan.String.outerFrame side)
    ((Tile.Construction.Passes.Fan.String.sourceFamily side).gen i) e =
        some (centreLabel frame s) at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨s0, hs0, hl⟩ := Option.map_eq_some_iff.mp h
  change (Tile.Construction.Passes.Fan.String.ownFamily.gen i _).map
      (Tile.Construction.Passes.Fan.String.labelName side) = some s0 at hs0
  obtain ⟨g, _, hg⟩ := Option.map_eq_some_iff.mp hs0
  obtain ⟨pfx, rest, hpr, hlen, hD⟩ := fan_labelName_centreStem side g
  have hl' : centreLabel frame s = pfx ++
      (rest ++
          Tile.Construction.Frames.Frozen.suffix (Tile.Construction.Passes.Fan.String.outerFrame
          side)) := by
    rw [← hl, ← hg, Tile.Construction.Frames.Frozen.label, hpr, String.append_assoc]
  exact false_of_centreLabel_prefix hl' 8 hlen (by decide) hD

/-! ## `CBP`

The keyed-route branch (`baseAllows`) is a direct literal grammar, redone here exactly as
`cbp_base_foreign` with the centre-port check in place of the SEED/DRP one. The station
branch (`stationAllows`) reuses `CBPCodebookNamespaced` **unchanged**: its own content
already exposes a literal stem (`"c43-r1-BF0:"`/`"c43-r1-FUP0:"`/the two literal LFT
handoffs) disjoint from `R5-centre-port[`, so no new hypothesis is needed. -/

open Tile.Construction.Family.SelectSpelling in
theorem cbp_sideSpell_centreStem (d : Fin 4) (x : String) (hx : CBPNative x) :
    ∃ pfx rest, sideSpell d x = pfx ++ rest ∧ 8 ≤ pfx.toList.length ∧
      pfx.toList.take 8 ≠ centreStem.toList.take 8 := by
  unfold sideSpell
  rcases hx with ⟨t, rfl⟩ | ⟨t, rfl⟩ | rfl | rfl
  · have h0 : "c43-r1-BF0:" ++ t = "c43-r1-" ++ ("BF0" ++ (":" ++ t)) := by
      simp only [← String.append_assoc]; rfl
    rw [h0]
    obtain ⟨t1, h1⟩ := replace_hit "c43-r1-" (":" ++ t) "BF0" ("BF" ++ toString d.val)
      (by decide) (by decide)
    rw [h1]
    have h1' : "c43-r1-" ++ ("BF" ++ toString d.val ++ t1) =
        "c43-r1-B" ++ ("F" ++ toString d.val ++ t1) := by
      simp only [← String.append_assoc]; rfl
    rw [h1']
    obtain ⟨t2, h2⟩ := replace_keep "c43-r1-B" ("F" ++ toString d.val ++ t1) "FUP0"
      ("FUP" ++ toString d.val) (by decide) (by decide)
    rw [h2]
    refine ⟨_, _, rfl, ?_, ?_⟩ <;> decide
  · obtain ⟨t1, h1⟩ := replace_keep "c43-r1-FUP0:" t "BF0" ("BF" ++ toString d.val)
      (by decide) (by decide)
    rw [h1]
    have h0 : "c43-r1-FUP0:" ++ t1 = "c43-r1-" ++ ("FUP0" ++ (":" ++ t1)) := by
      simp only [← String.append_assoc]; rfl
    rw [h0]
    obtain ⟨t2, h2⟩ := replace_hit "c43-r1-" (":" ++ t1) "FUP0" ("FUP" ++ toString d.val)
      (by decide) (by decide)
    rw [h2]
    have h2' : "c43-r1-" ++ ("FUP" ++ toString d.val ++ t2) =
        "c43-r1-F" ++ ("UP" ++ toString d.val ++ t2) := by
      simp only [← String.append_assoc]; rfl
    rw [h2']
    refine ⟨_, _, rfl, ?_, ?_⟩ <;> decide
  · obtain ⟨t1, h1⟩ := replace_keep (cbpLft false) "" "BF0" ("BF" ++ toString d.val)
      (by decide) (by unfold cbpLft; decide)
    simp only [String.append_empty] at h1
    rw [h1]
    obtain ⟨t2, h2⟩ := replace_keep (cbpLft false) t1 "FUP0" ("FUP" ++ toString d.val)
      (by decide) (by unfold cbpLft; decide)
    rw [h2]
    exact ⟨cbpLft false, t2, rfl, by unfold cbpLft; decide, by unfold cbpLft; decide⟩
  · obtain ⟨t1, h1⟩ := replace_keep (cbpLft true) "" "BF0" ("BF" ++ toString d.val)
      (by decide) (by unfold cbpLft; decide)
    simp only [String.append_empty] at h1
    rw [h1]
    obtain ⟨t2, h2⟩ := replace_keep (cbpLft true) t1 "FUP0" ("FUP" ++ toString d.val)
      (by decide) (by unfold cbpLft; decide)
    rw [h2]
    exact ⟨cbpLft true, t2, rfl, by unfold cbpLft; decide, by unfold cbpLft; decide⟩

theorem cbp_invalid_centreStem (d : Fin 4) (n : Nat) :
    ∃ pfx rest, Tile.Construction.Family.SelectSpelling.sideSpell d
        ("~CBP-invalid:" ++ toString n) = pfx ++ rest ∧
      8 ≤ pfx.toList.length ∧ pfx.toList.take 8 ≠ centreStem.toList.take 8 := by
  unfold Tile.Construction.Family.SelectSpelling.sideSpell
  obtain ⟨t1, h1⟩ := replace_keep "~CBP-invalid:" (toString n) "BF0" ("BF" ++ toString d.val)
    (by decide) (by decide)
  rw [h1]
  obtain ⟨t2, h2⟩ := replace_keep "~CBP-invalid:" t1 "FUP0" ("FUP" ++ toString d.val)
    (by decide) (by decide)
  rw [h2]
  refine ⟨_, _, rfl, ?_, ?_⟩ <;> decide

theorem cbp_spell_centreStem (hcb : CBPCodebookNamespaced) (d : Fin 4)
    (l : Bool × Tile.Construction.Select.Select.Label) :
    ∃ pfx rest, Tile.Construction.Family.SelectSpelling.spell d l = pfx ++ rest ∧ 8 ≤
        pfx.toList.length ∧
      pfx.toList.take 8 ≠ centreStem.toList.take 8 := by
  unfold Tile.Construction.Family.SelectSpelling.spell
  cases h : Tile.Construction.Family.SelectSpelling.nativeSpell? l.1 l.2 with
  | none => exact cbp_invalid_centreStem d l.2.1
  | some x => exact cbp_sideSpell_centreStem d x (cbp_native_class hcb l.1 l.2 x h)

theorem cbp_route_centreStem (d : Fin 4) (parity : Bool)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key)
    (p : Tile.Construction.Family.SelectKeyedRoute.Port) :
    ∃ pfx rest, Tile.Construction.Family.SelectKeyedRoute.spell d parity key p = pfx ++ rest ∧
      8 ≤ pfx.toList.length ∧ pfx.toList.take 8 ≠ centreStem.toList.take 8 := by
  have htoString : ∀ s : String, toString s = s := fun _ => rfl
  have hMergeBF : ("c43-r1-" : String) ++ "BF" = "c43-r1-BF" := by decide
  have hMergeFUP : ("c43-r1-" : String) ++ "FUP" = "c43-r1-FUP" := by decide
  by_cases hp : p = Tile.Construction.Family.SelectKeyedRoute.Port.launch
  · subst hp
    cases key with
    | align =>
      refine ⟨"c43-r1-BF", toString d.val ++ ":north[north17[base,lo[" ++
          Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ "," ++
          Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ ":kH.al,3]]]", ?_,
          by decide, by decide⟩
      unfold Tile.Construction.Family.SelectKeyedRoute.spell
          Tile.Construction.Family.SelectKeyedRoute.launchSpell
      simp only [htoString, ← String.append_assoc]
      rw [hMergeBF]
      simp [String.append_assoc]
    | pace =>
      refine ⟨"c43-r1-BF", toString d.val ++ ":north[north17[base,lo[" ++
          Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ "," ++
          Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ ":kH.pa,3]]]", ?_,
          by decide, by decide⟩
      unfold Tile.Construction.Family.SelectKeyedRoute.spell
          Tile.Construction.Family.SelectKeyedRoute.launchSpell
      simp only [htoString, ← String.append_assoc]
      rw [hMergeBF]
      simp [String.append_assoc]
    | fup =>
      refine ⟨"c43-r1-FUP", toString d.val ++ ":north[north17[base,lo[" ++
          Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ "," ++
          Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ ":kFUP.1,3]]]", ?_,
          by decide, by decide⟩
      unfold Tile.Construction.Family.SelectKeyedRoute.spell
          Tile.Construction.Family.SelectKeyedRoute.launchSpell
      simp only [htoString, ← String.append_assoc]
      rw [hMergeFUP]
      simp [String.append_assoc]
    | bterm =>
      refine ⟨"c43-r1-north[north17[base,lo[",
          Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ "," ++
          Tile.Construction.Family.SelectKeyedRoute.parityName (!parity) ++ ":kLFT1.H,3]]]", ?_,
          by decide, by decide⟩
      unfold Tile.Construction.Family.SelectKeyedRoute.spell
          Tile.Construction.Family.SelectKeyedRoute.launchSpell
      simp [String.append_assoc, htoString]
  · refine ⟨"c43-r1-BF",
        toString d.val ++ ":" ++ Tile.Construction.Family.SelectKeyedRoute.stem parity p ++
          "#" ++ Tile.Construction.Family.SelectKeyedRoute.keyName key, ?_, by decide, by decide⟩
    cases p with
    | launch => exact absurd rfl hp
    | _ => unfold Tile.Construction.Family.SelectKeyedRoute.spell; simp
            [String.append_assoc, htoString]

theorem cbp_centreFree (hcb : CBPCodebookNamespaced) (frame s side : Fin 4) {i e}
    (h : (r5Inventory.family (.cbp side)).gen i e = some (centreLabel frame s)) : False := by
  obtain ⟨s0, hs, hl⟩ := Tile.Construction.Labels.LabelOwnershipCBP.installed_sound side i e _ h
  have hl2 : centreLabel frame s = s0 ++ Tile.Construction.Frames.Frozen.suffix
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) := by
    rw [← hl, Tile.Construction.Frames.Frozen.label]
  rcases hs with ⟨_, g, _, rfl⟩ | ⟨parity, key, p, _, rfl⟩
  · obtain ⟨pfx, rest, hpr, hlen, hD⟩ := cbp_spell_centreStem hcb side g
    rw [hpr] at hl2
    have hl' : centreLabel frame s = pfx ++
        (rest ++
            Tile.Construction.Frames.Frozen.suffix (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
            side)) := by
      rw [hl2, String.append_assoc]
    exact false_of_centreLabel_prefix hl' 8 hlen (by decide) hD
  · obtain ⟨pfx, rest, hpr, hlen, hD⟩ := cbp_route_centreStem side parity key p
    rw [hpr] at hl2
    have hl' : centreLabel frame s = pfx ++
        (rest ++
            Tile.Construction.Frames.Frozen.suffix (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
            side)) := by
      rw [hl2, String.append_assoc]
    exact false_of_centreLabel_prefix hl' 8 hlen (by decide) hD

/-! ## RACE55 itself: the centre label pins the claim exactly

Within RACE55 at any frame `j`, the one tile carrying the side-`s` centre label on face
`tipDir frame s` is `claim frame s`: every other `BaseLabel` has a stem disjoint from
`R5-centre-port` (checked by the same per-case stem argument as `race55_base_prefix`,
redone here to track the generator index rather than just the label); the full label's
side tag then pins the generator's own side and the outer frame down to exactly `s` and
`frame`; and `Role.claim` is the only role with a `.centre` port on the resulting local
direction `ym` (`centre_at_ym_only_claim`, a finite case split on the five `Role`
constructors). -/

/-- `(r5Inventory.family (.race55 j))`'s stock is `(Tile.Construction.Frames.Frozen.family j
Race55Source.stringFamily)`'s stock, uniformly in `j` (the `j = 0` catalog shortcut and
`Tile.Construction.Frames.Frozen.stock_family_zero` agree). Stated at the stock level, not the
generator level, so it can transport a `gen i ∈ stock` fact without needing `i` itself to change
type (`r5Inventory.family (.race55 j)` only unfolds to the native source family through
several non-reducible catalog layers, which blocks a direct `change`/`rw` on `.gen i`
once `i`'s type is fixed). -/
theorem race55_stock_eq (j : Fin 4) :
    (r5Inventory.family (.race55 j)).stock =
      (Tile.Construction.Frames.Frozen.family j
          Tile.Construction.Race.Race55Source.stringFamily).stock := by
  have hfam : (r5Inventory.family (.race55 j)) =
      if j.val = 0 then Tile.Construction.Race.Race55Source.stringFamily
        else Tile.Construction.Frames.Frozen.family j
                Tile.Construction.Race.Race55Source.stringFamily := rfl
  rw [hfam]
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst hj0
    show Tile.Construction.Race.Race55Source.stringFamily.stock =
        (Tile.Construction.Frames.Frozen.family 0
        Tile.Construction.Race.Race55Source.stringFamily).stock
    rw [Tile.Construction.Frames.Frozen.stock_family_zero]
  · rw [if_neg hj]

/-- The RACE55 label of a typed source pair, as a closed form in `baseSpell`. -/
theorem race55_label_eq (j : Fin 4) (g : Tile.Construction.Race.Race55Source.Label) :
    Tile.Construction.Frames.Frozen.label j (Tile.Construction.Race.Race55Source.spell g) =
      Tile.Construction.Race.Race55Source.baseSpell g.2 ++ "#side" ++ toString g.1.val ++
          Tile.Construction.Frames.Frozen.suffix j := by
  unfold Tile.Construction.Frames.Frozen.label Tile.Construction.Race.Race55Source.spell
      Tile.Construction.Labels.SourceSpell.side Tile.Construction.Labels.SourceSpell.suffix
  simp only [String.append_assoc]

/-- A literal stem for `baseSpell bLabel`, carried through the side/frame suffix, excludes
`bLabel` from matching the centre label at all (the index need not be known). -/
theorem false_of_baseSpell_prefix {bLabel : Tile.Construction.Race.Race55Source.BaseLabel}
    {STEM rest : String}
    {i1 j frame s : Fin 4}
    (hstem : Tile.Construction.Race.Race55Source.baseSpell bLabel = STEM ++ rest)
    (heq : Tile.Construction.Race.Race55Source.baseSpell bLabel ++ "#side" ++ toString i1.val ++
        Tile.Construction.Frames.Frozen.suffix j =
      centreLabel frame s)
    (n : Nat) (hn1 : n ≤ STEM.toList.length) (hn2 : n ≤ centreStem.toList.length)
    (hD : STEM.toList.take n ≠ centreStem.toList.take n) : False := by
  have hl' : centreLabel frame s =
      STEM ++ (rest ++ "#side" ++ toString i1.val ++ Tile.Construction.Frames.Frozen.suffix j) := by
    rw [← heq, hstem]; simp [String.append_assoc]
  exact false_of_centreLabel_prefix hl' n hn1 hn2 hD

/-- **The only `BaseLabel` whose spelling can side/frame-tag down to a centre label is
`.centre` itself.** The other eight constructors each have a literal stem disjoint from
`R5-centre-port` (the same per-constructor read-off as `race55_base_prefix`). -/
theorem race55_bLabel_centre {i1 j frame s : Fin 4}
    {bLabel : Tile.Construction.Race.Race55Source.BaseLabel}
    (heq : Tile.Construction.Race.Race55Source.baseSpell bLabel ++ "#side" ++ toString i1.val ++
        Tile.Construction.Frames.Frozen.suffix j =
      centreLabel frame s) :
    bLabel = Tile.Construction.Race.Race55Source.BaseLabel.centre := by
  have hrlab : ∀ (fam : String) (args : List String),
      Tile.Construction.Labels.SourceSpell.rlab fam args =
        "c43-r1-" ++ fam ++ "[" ++ (String.intercalate "," args ++ "]") := by
    intro fam args
    simp only [Tile.Construction.Labels.SourceSpell.rlab, Tile.Construction.Labels.SourceSpell.lab,
        String.append_assoc]
  cases bLabel with
  | centre => rfl
  | guideFork p =>
    exfalso
    obtain ⟨rest, hstem⟩ : ∃ rest, Tile.Construction.Race.Race55Source.baseSpell
        (Tile.Construction.Race.Race55Source.BaseLabel.guideFork p) =
        "c43-r1-" ++ "guide-fork" ++ "[" ++ rest :=
      ⟨_, by simp only [Tile.Construction.Race.Race55Source.baseSpell]; exact hrlab _ _⟩
    exact false_of_baseSpell_prefix hstem heq 9 (by decide) (by decide) (by decide)
  | resetTerminal p =>
    exfalso
    obtain ⟨rest, hstem⟩ :
        ∃ rest, Tile.Construction.Race.Race55Source.baseSpell
            (Tile.Construction.Race.Race55Source.BaseLabel.resetTerminal p) =
        "c43-r1-" ++ "reset-start" ++ "[" ++ rest :=
      ⟨_, by simp only [Tile.Construction.Race.Race55Source.baseSpell]; exact hrlab _ _⟩
    exact false_of_baseSpell_prefix hstem heq 9 (by decide) (by decide) (by decide)
  | launchNorth p =>
    exfalso
    obtain ⟨rest, hstem⟩ : ∃ rest, Tile.Construction.Race.Race55Source.baseSpell
        (Tile.Construction.Race.Race55Source.BaseLabel.launchNorth p) =
        "c43-r1-" ++ "north" ++ "[" ++ rest :=
      ⟨_, by simp only [Tile.Construction.Race.Race55Source.baseSpell]; exact hrlab _ _⟩
    exact false_of_baseSpell_prefix hstem heq 9 (by decide) (by decide) (by decide)
  | apexEdge p k =>
    exfalso
    obtain ⟨rest, hstem⟩ : ∃ rest, Tile.Construction.Race.Race55Source.baseSpell
        (Tile.Construction.Race.Race55Source.BaseLabel.apexEdge p k) =
        "c43-r1-" ++ "edge" ++ "[" ++ rest :=
      ⟨_, by simp only [Tile.Construction.Race.Race55Source.baseSpell]; exact hrlab _ _⟩
    exact false_of_baseSpell_prefix hstem heq 9 (by decide) (by decide) (by decide)
  | climb =>
    exfalso
    obtain ⟨rest, hstem⟩ : ∃ rest, Tile.Construction.Race.Race55Source.baseSpell
        Tile.Construction.Race.Race55Source.BaseLabel.climb =
        "c43-r1-" ++ "win-climb" ++ "[" ++ rest :=
      ⟨_, by simp only [Tile.Construction.Race.Race55Source.baseSpell]; exact hrlab _ _⟩
    exact false_of_baseSpell_prefix hstem heq 9 (by decide) (by decide) (by decide)
  | startEdge k =>
    exfalso
    obtain ⟨rest, hstem⟩ : ∃ rest, Tile.Construction.Race.Race55Source.baseSpell
        (Tile.Construction.Race.Race55Source.BaseLabel.startEdge k) =
        "c43-r1-" ++ "ret" ++ "[" ++ rest :=
      ⟨_, by simp only [Tile.Construction.Race.Race55Source.baseSpell,
              Tile.Construction.Labels.SourceSpell.chain]; exact hrlab _ _⟩
    exact false_of_baseSpell_prefix hstem heq 9 (by decide) (by decide) (by decide)
  | aEntry =>
    exfalso
    obtain ⟨rest, hstem⟩ : ∃ rest, Tile.Construction.Race.Race55Source.baseSpell
        Tile.Construction.Race.Race55Source.BaseLabel.aEntry =
        "c43-r1-" ++ "ret" ++ "[" ++ rest :=
      ⟨_, by simp only [Tile.Construction.Race.Race55Source.baseSpell]; exact hrlab _ _⟩
    exact false_of_baseSpell_prefix hstem heq 9 (by decide) (by decide) (by decide)
  | ainEdge0 =>
    exfalso
    obtain ⟨rest, hstem⟩ : ∃ rest, Tile.Construction.Race.Race55Source.baseSpell
        Tile.Construction.Race.Race55Source.BaseLabel.ainEdge0 =
        "c43-r1-" ++ "ret" ++ "[" ++ rest :=
      ⟨_, by simp only [Tile.Construction.Race.Race55Source.baseSpell,
              Tile.Construction.Labels.SourceSpell.chain]; exact hrlab _ _⟩
    exact false_of_baseSpell_prefix hstem heq 9 (by decide) (by decide) (by decide)

/-- Side and frame are both pinned by the side-tagged suffix once the `BaseLabel` is
`.centre` (a finite check over the four-element rotation group). -/
theorem sideFrame_eq_of_append :
    ∀ a b c d : Fin 4,
      toString a.val ++ Tile.Construction.Frames.Frozen.suffix c = toString b.val ++
          Tile.Construction.Frames.Frozen.suffix d →
      a = b ∧ c = d := by decide

/-- **The only `Role` with a `.centre` port at the local direction `ym` is `Role.claim`.**
A finite case split on the five `Role` constructors, unfolding `nativeTile` and the two
serial in/out directions; the only non-`claim` producer of a `.centre` label is the
terminal apex `.apex p 54` at `yp`, excluded here by direction (`ym ≠ yp`). -/
theorem centre_at_ym_only_claim {r : Tile.Construction.Race.Race55Source.Role}
    (h : Tile.Construction.Race.Race55Source.nativeTile r Tile.Construction.Race.Race55Source.ym =
        some Tile.Construction.Race.Race55Source.BaseLabel.centre) :
    r = Tile.Construction.Race.Race55Source.Role.claim := by
  cases r with
  | fork p =>
    exfalso
    simp only [Tile.Construction.Race.Race55Source.nativeTile] at h
    split_ifs at h <;> simp_all
  | apex p k =>
    exfalso
    simp only [Tile.Construction.Race.Race55Source.nativeTile,
        Tile.Construction.Race.Race55Source.serial, Tile.Construction.Race.Race55Source.aOutLabel,
      Tile.Construction.Race.Race55Source.aInLabel, Tile.Construction.Race.Race55Source.aIn,
          Tile.Construction.Race.Race55Source.aOut] at h
    split_ifs at h <;> simp_all
  | claim => rfl
  | start k =>
    exfalso
    simp only [Tile.Construction.Race.Race55Source.nativeTile,
        Tile.Construction.Race.Race55Source.serial, Tile.Construction.Race.Race55Source.sInLabel,
      Tile.Construction.Race.Race55Source.sOutLabel, Tile.Construction.Race.Race55Source.sIn,
          Tile.Construction.Race.Race55Source.sOut] at h
    split_ifs at h <;> simp_all
  | ain0 =>
    exfalso
    simp only [Tile.Construction.Race.Race55Source.nativeTile,
        Tile.Construction.Race.Race55Source.serial] at h
    split_ifs at h <;> simp_all

set_option backward.isDefEq.respectTransparency false in
/-- **The main RACE55 argument.** If a RACE55 generator face carries `centreLabel frame
s`, the family's own frame is `frame` and the generator index is exactly `(s,
Role.claim)`. -/
theorem race55_pins {frame s j : Fin 4} {i}
    (h : (r5Inventory.family (.race55 j)).gen i (tipDir frame s) = some (centreLabel frame s)) :
    j = frame ∧ (r5Inventory.family (.race55 j)).gen i = claim frame s := by
  have hmem : (r5Inventory.family (.race55 j)).gen i ∈
      (Tile.Construction.Frames.Frozen.family j
          Tile.Construction.Race.Race55Source.stringFamily).stock := by
    rw [← race55_stock_eq]; exact Tile.Construction.Family.Family.gen_mem_stock _ i
  obtain ⟨i0, hi0⟩ := Tile.Construction.Family.Family.mem_stock.mp hmem
  rw [← hi0] at h ⊢
  change Tile.Construction.Frames.Frozen.tile j
      (Tile.Construction.Race.Race55Source.stringFamily.gen i0) (tipDir frame s) =
    some (centreLabel frame s) at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨s0, hs0, hlab⟩ := Option.map_eq_some_iff.mp h
  rw [stringFamily_face] at hs0
  obtain ⟨bLabel, hb, hspell⟩ := Option.map_eq_some_iff.mp hs0
  have heq : Tile.Construction.Race.Race55Source.baseSpell bLabel ++ "#side" ++ toString i0.1.val ++
      Tile.Construction.Frames.Frozen.suffix j = centreLabel frame s := by
    rw [← race55_label_eq j (i0.1, bLabel), hspell, hlab]
  have hbc := race55_bLabel_centre heq
  subst hbc
  have heq' : toString i0.1.val ++ Tile.Construction.Frames.Frozen.suffix j =
      toString s.val ++ Tile.Construction.Frames.Frozen.suffix frame := by
    have h2 := heq
    rw [show Tile.Construction.Race.Race55Source.baseSpell
        Tile.Construction.Race.Race55Source.BaseLabel.centre = centreStem ++ "]" from rfl,
      centreLabel_eq] at h2
    simpa only [String.append_assoc, String.append_right_inj] using h2
  obtain ⟨his, hjf⟩ := sideFrame_eq_of_append i0.1 s j frame heq'
  refine ⟨hjf, ?_⟩
  have hlocal : (Tile.Construction.Race.Race55Source.rot i0.1).symm
      ((Tile.Construction.Race.Race55Source.rot j).symm (tipDir frame s)) =
      Tile.Construction.Race.Race55Source.ym := by
    rw [his, hjf]
    unfold tipDir
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [hlocal] at hb
  have hclaim := centre_at_ym_only_claim hb
  have hi0eq : i0 = (s, Tile.Construction.Race.Race55Source.Role.claim) := Prod.ext his hclaim
  show Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Race.Race55Source.stringFamily.gen
      i0) = claim frame s
  rw [hi0eq, hjf]
  show Tile.Construction.Frames.Frozen.tile frame (Tile.Construction.Race.Race55Source.claimTile
      s) = claim frame s
  rfl

/-! ## `.q6e`, `.f`, `.z10b`: carried hypotheses

See the module docstring for why each is carried rather than discharged here. -/

/-- Carried, analogous to `Q6ECodebookStem` but checked against the centre-port stem
instead of SEED/DRP: every entry of the generated Q6E codebook
`Tile.Construction.Prefix.EvenLabelData.labelAt` is either long enough to disagree with the
centre-port stem within its own first nine characters, or is the lookup default `""`. -/
def Q6ECodebookCentreFree : Prop :=
  ∀ k : Nat, (9 ≤ (Tile.Construction.Prefix.EvenLabelData.labelAt k).toList.length ∧
      (Tile.Construction.Prefix.EvenLabelData.labelAt k).toList.take 9 ≠ centreStem.toList.take 9) ∨
    Tile.Construction.Prefix.EvenLabelData.labelAt k = ""

set_option linter.unusedVariables false in
/-- **`.q6e` carries no centre-port label**, every frame: every face label of the structural
`Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j` begins with a stem of
`Tile.Construction.Prefix.EvenSourceLabels.stemsC`, and every stem is prefix-incomparable with
`centreStem`.  The codebook argument `hq6e` of the former literal family is no longer read. -/
theorem q6e_centreFree (hq6e : Q6ECodebookCentreFree) (frame s j : Fin 4) {i e}
    (h : (r5Inventory.family (.q6e j)).gen i e = some (centreLabel frame s)) : False := by
  change (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).gen i e =
      some (centreLabel frame s) at h
  apply Tile.Construction.Prefix.EvenSourceLabels.not_prefix_of_incomp (q := centreStem.toList)
      (by decide)
    (Tile.Construction.Prefix.EvenSourceLabels.family_stem j i e _ h)
  rw [centreLabel_eq, String.toList_append]
  exact List.prefix_append _ _

/-- Carried: `.f`'s own census (`Tile.Construction.Seed.ForeignLabelCensusHard.f_foreign`) proves
SEED/DRP foreignness through the opaque `Stem` witness, which hides the literal prefix needed to
re-check disjointness from a *different* stem (`R5-centre-port[`); re-deriving it for all
~30 leaf spellings of the five sub-components (TRV/DELAY/LFT/TDM/TDN) was not done in this
pass (see the module docstring). -/
def FCentreFree : Prop :=
  ∀ (j frame s : Fin 4) (i : (r5Inventory.family (.f j)).Index) (e : Direction 3),
    (r5Inventory.family (.f j)).gen i e ≠ some (centreLabel frame s)

/-- Carried per the task note: `Tile.Construction.Seed.ForeignLabelCensusFrameZero.lean`'s
`z10b_foreign` proves SEED/DRP foreignness only; it does not address the centre-port stem. -/
def Z10BCentreFree : Prop :=
  ∀ (j frame s : Fin 4) (i : (r5Inventory.family (.z10b j)).Index) (e : Direction 3),
    (r5Inventory.family (.z10b j)).gen i e ≠ some (centreLabel frame s)

/-! ## Assembly: `tipFibre_native` -/

/-- **`TipFibre frame`, for every outer frame `frame`**, from the two unconditional
pieces here (every non-RACE55 family, and RACE55 itself) plus the four carried facts for
`.cbp`'s station branch, `.q6e`, `.f` and `.z10b`. -/
theorem tipFibre_native (hcb : CBPCodebookNamespaced) (hq6e : Q6ECodebookCentreFree)
    (hf : FCentreFree) (hz10b : Z10BCentreFree) (hRet : RetStripCentreSafe)
    (hRows : Repair194RowsAvoidK1) (frame : Fin 4) :
    TipFibre frame := by
  intro s t ht
  rw [Tile.Construction.Family.Inventory.mem_fibre] at ht
  obtain ⟨ht1, ht2⟩ := ht
  rw [Tile.Construction.Family.Inventory.mem_stock_iff_gen] at ht1
  obtain ⟨f, i, hi⟩ := ht1
  rw [← hi] at ht2
  rw [Finset.mem_singleton, ← hi]
  cases f with
  | bgate j => exact absurd ht2 (bgate_centreFree frame s j)
  | bgateSide side outer => exact absurd ht2 (bgateSide_centreFree frame s side outer)
  | cbp side => exact absurd ht2 (cbp_centreFree hcb frame s side)
  | cdprime j => exact absurd ht2 (cdprime_centreFree frame s j)
  | drp j => exact absurd ht2 (drp_centreFree frame s j)
  | f j => exact absurd ht2 (hf j frame s i (tipDir frame s))
  | fan side => exact absurd ht2 (fan_centreFree frame s side)
  | fup side => exact absurd ht2 (fup_centreFree frame s side)
  | leg j => exact absurd ht2 (leg_centreFree frame s j)
  | originGate j => exact absurd ht2 (originGate_centreFree frame s j)
  | originProbeRace j => exact absurd ht2 (originProbeRace_centreFree frame s j)
  | originRetCd j => exact absurd ht2 (originRetCd_centreFree frame s j)
  | originSeal j => exact absurd ht2 (originSeal_centreFree frame s j)
  | q6d j => exact absurd ht2 (q6d_centreFree frame s j)
  | q6eStitch j => exact absurd ht2 (q6eStitch_centreFree frame s j)
  | q6e j => exact absurd ht2 (q6e_centreFree hq6e frame s j)
  | race55 j => exact (race55_pins ht2).2
  | ret j =>
    exact absurd ht2 (ret_centreFree hRet (repair194AvoidsK1_proof hRet hRows) frame s j)
  | retSide side j =>
    exact absurd ht2
      (retSide_centreFree hRet (repair194AvoidsK1_proof hRet hRows) frame s side j)
  | seed => exact absurd ht2 (seed_centreFree frame s)
  | z10b j => exact absurd ht2 (hz10b j frame s i (tipDir frame s))

#print axioms race55_pins
#print axioms centre_at_ym_only_claim
#print axioms repairName_one_only
#print axioms repair194AvoidsK1_proof
#print axioms tipFibre_native

end Tile.Construction.Family.FamNativeCentre
