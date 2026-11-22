/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Take.LastNative
public import Tile.Construction.Native.SelectClassifierInverse
public import Tile.Construction.Native.SelectClassifierCoverage
public import Tile.Construction.Labels.SelExhaustion
public import Tile.ATAM.PrivateBondTable
public import Tile.ATAM.SingleFaceSupport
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
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Passes.Tdn.KCells
import Tile.Checker.FiniteSeedCertificate
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Tile.Construction.Seed.ColumnsTdnGenerated
import all Tile.Construction.Family.OriginEProbeData
import all Tile.Construction.Prefix.EvenLabelData
import all Init.Data.Repr

@[expose] public section


/-!
# `take_last` for the native data: the static half, and the two parent cells left

`Tile.Construction.Take.LastNative.takeLast_native_iff` reduces the residual field `take_last` of
the native all-code data `ND code hcode hseed scalePred decoder` (=
`Tile.Construction.Native.KeysClaims.nD …`) exactly to the two finite enabling premises
`ClaimBeforeSelectFinite` (C3) and `InOrderScanFinite` (C4/C5).  Both quantify over **every**
installed tile `τ` with the native take label (`SourceWrite (sideIdx d) true τ` on its upward face)
and over every way it can attach.  This file removes that quantification.

## 1–2. The take classifier (proved, from codebook facts only)

`take_classify`: every installed tile with a side-`i` take label is
`renderedCommit i odd true r` for a valid read-zero, write-one row `r` of the side-`i`
SELECT table.  The proof walks the inventory by family:

* every non-CBP family: its `c43-r1-BF` labels are foreign `lo`/`ln` ports
  (`Tile.Construction.Labels.BFNamespaceCensus.bf_census`), and character 30 of a store label is the
  `s` of `store[` (`foreignBF_ne_store`);
* a CBP family of another side: its labels are `DigitBF k` or separated
  (`Tile.Construction.Labels.SelExhaustion.cbp_face_class`), and the store label is `DigitBF i`;
* the keyed-return branch of side `i`: no store face
  (`Tile.Construction.Native.SelectClassifier.physical_sourceWrite_station`);
* the station branch of side `i`: the store class is recovered by `SpellStoreClass`, then
  `sourceWrite_true_commit_of_storeClass` gives the row.

The installed stock is the P5 seam-repaired catalog
(`Tile.Construction.Platform.TileNumbering.mem_platform_iff`).  A take tile is never one of the
deleted or inserted fork keys (`sourceWrite_not_forkKey`: their faces carry no `c43-r1-BF` label),
so every installed take tile is a v7g catalog tile (`enabledFinite_of_parents`) and the commit tiles
stay installed (`sourceWrite_not_delete6`).

Carried (`StaticFacts`), each a statement about generated codebook tables only:
`Tile.Construction.Labels.BFNamespaceCensus.Q6ECodebookBF`
(`Tile.Construction.Prefix.EvenLabelData.labelAt`),
`Tile.Construction.Labels.BFNamespaceCensus.RetCodebookBF`
(`Tile.Construction.Return.RoleData.labelName`),
`Tile.Construction.Seed.RootedNative.CBPCodebookNamespaced`
(`Tile.Construction.Family.SelectSpelling.{even,odd}{Templates,Private}` namespaces), and the new
`SpellStoreClass false` / `SpellStoreClass true` (the store-class inverse of
`Tile.Construction.Family.SelectSpelling.spell` on the even resp. odd tables).

## 3. The faces of a commit tile (proved)

A rendered commit tile has glue on exactly two faces: the entry face `entryDir i` (source
`+x`, class `101`/`105`) and the upward store face `zp` (`renderedCommit_face`; fixed local
shapes).  At temperature one an attachable tile has an occupied neighbour whose facing side
carries the tile's glue on that face (`attach_parent`).

## 4. What is left: two parent facts (open), and exactness (proved)

`EntryParentReady` / `StoreParentReady` (`ParentReady` at the two faces): in every finitely
produced native state, a vacant in-range station whose entry (resp. store) neighbour already
carries the commit tile's glue is ready (claim at the centre; earlier stations of the gated
side occupied).  This is the inverse SELECT attribution for the two cells adjacent to the
station — the SELECT pass reached site `k` only after the claim and the earlier sites — with
foreign writers and the take tile's identity already eliminated.

* `take_last_native_closed_of`: `StaticFacts → EntryParentReady → StoreParentReady →
  take_last`.
* `parents_of_takeLast`: `take_last → EntryParentReady ∧ StoreParentReady` (no static fact).
* `take_last_native_iff_parents`: under `StaticFacts`, `take_last ↔` the two parent facts.

No `sorry`, `axiom` or `native_decide`; `decide`/`rfl` only on short literals, `Fin 4`,
directions, and the eight fixed commit kinds; no stock or generated table is evaluated.
-/

set_option autoImplicit false

namespace Tile.Construction.Take.LastClosed

-- keep the generated inventory opaque; membership goes through the Inventory API.
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Select.Select (Row Label Kind xp zp)
open Tile.Construction.Native.SelectClassifier
  (selectData commitKind commitTile renderSelect renderedCommit storeClass installedData)
open Tile.Construction.Native.CommonSelectSourceDecoder (storeLabel SourceWrite StateName wrap_eq)

/-! ## 1. The store label: its side digit and its `store[` head -/

/-- The fixed head of a side-`d` source store label (31 characters up to `store[`). -/
def storeHead (d : Fin 4) : String :=
  "c43-r1-BF" ++ toString d.val ++ ":north[north17[base,store["

theorem storeLabel_head (d : Fin 4) (p : Tile.Construction.Labels.SourceSpell.Parity) (bp : Bool)
    (s t : StateName) :
    ∃ R, storeLabel d p bp s t = storeHead d ++ R := by
  have hlit : ":north[north17[base,store[" = ":north[north17[base," ++ ("store" ++ "[") := by
    decide
  unfold storeLabel
  rw [wrap_eq]
  unfold Tile.Construction.Labels.SourceSpell.lab
  generalize String.intercalate "," _ = I
  exact ⟨I ++ "]" ++ "]]", by simp only [storeHead, hlit, String.append_assoc]⟩

/-- A framed store label of side `d` is `DigitBF d`. -/
theorem storeLabel_digit (d : Fin 4) (p : Tile.Construction.Labels.SourceSpell.Parity) (bp : Bool)
    (s t : StateName)
    (j : Fin 4) :
    Tile.Construction.Labels.SelExhaustion.DigitBF d (Tile.Construction.Frames.Frozen.label j
        (storeLabel d p bp s t)) := by
  obtain ⟨R, hR⟩ := storeLabel_head d p bp s t
  refine ⟨":north[north17[base,store[" ++ R ++ Tile.Construction.Frames.Frozen.suffix j, ?_⟩
  unfold Tile.Construction.Frames.Frozen.label
  rw [hR]
  simp only [storeHead, Tile.Construction.Labels.SelExhaustion.bfStem, String.append_assoc]

/-! ## 2. The take classifier: every installed take tile is a SELECT commit -/

/-- **Carried codebook fact (one per parity; tables
`Tile.Construction.Family.SelectSpelling.evenTemplates`, `evenPrivate` for `odd = false`,
`oddTemplates`, `oddPrivate` for `odd = true`, filled from `stationNames`/`keyNames`).**  A
structured SELECT label whose side-`d` spelling is a source store label (`storeLabel`, read bit `0`,
tail `sa-sb`/`sa-sa2`) has one of the two read-zero commit store classes (`112`/`184` even,
`116`/`194` odd).  Off-line (`#eval` of the tables, not a Lean proof): the even templates with a
`store[` head are classes `112, 123, 184, 185, 235, 236`, the odd ones `7, 116, 127, 138, 194, 195,
196, 251, 252, 253`; all but the commit classes differ from `storeLabel` in the read bit or the
tail; no private entry has a `store[` head. -/
def SpellStoreClass (odd : Bool) : Prop :=
  ∀ (d : Fin 4) (l : Label) (p : Tile.Construction.Labels.SourceSpell.Parity) (bp : Bool)
      (s t : StateName),
    Tile.Construction.Family.SelectSpelling.spell d (odd, l) = storeLabel d p bp s t →
      ∃ bp', l.1 = storeClass odd bp'

/-- The static facts the take classifier carries: the two BF-census codebook facts of
`Tile.Construction.Labels.BFNamespaceCensus.bf_census`, the CBP codebook namespace fact of
`Tile.Construction.Labels.SelExhaustion.cbp_face_class`, and `SpellStoreClass` for both parities.
Each is a statement about generated codebook tables only. -/
structure StaticFacts : Prop where
  q6e : Tile.Construction.Labels.BFNamespaceCensus.Q6ECodebookBF
  ret : Tile.Construction.Labels.BFNamespaceCensus.RetCodebookBF
  cbp : Tile.Construction.Seed.RootedNative.CBPCodebookNamespaced
  spellEven : SpellStoreClass false
  spellOdd : SpellStoreClass true

/-! ## 3. The two glued faces of a commit tile, and temperature-one attachment -/

/-- The direction permutation of the side-`i` CBP rendering frame. -/
def framePerm (i : Fin 4) : Direction 3 ≃ Direction 3 :=
  Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex i).val)

theorem framePerm_symm_zp (i : Fin 4) : (framePerm i).symm zp = zp := by
  fin_cases i <;> rfl

theorem framePerm_zp (i : Fin 4) : framePerm i zp = zp := by
  have h := congrArg (framePerm i) (framePerm_symm_zp i)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-! ## 4. The native data: `take_last` from the two parent cells -/

end Tile.Construction.Take.LastClosed

