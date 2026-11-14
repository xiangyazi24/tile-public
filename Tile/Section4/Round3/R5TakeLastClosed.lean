/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5TakeLastNative
public import Tile.Section4.Round3.R5NativeSelectClassifierInverse
public import Tile.Section4.Round3.R5NativeSelectClassifierCoverage
public import Tile.Section4.Round3.R5SelExhaustion
public import Tile.ATAM.PrivateBondTable
public import Tile.ATAM.SingleFaceSupport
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
import all Tile.Section4.Round3.PassDriverTDNKGenerated
import all Tile.Section4.Round3.PassDriverTDNPieceGenerated
import all Tile.Section4.Round3.Q6serGenEven.Templates
import all Tile.Section4.Round3.SeedColumnsTdnGenerated
import all Tile.Section4.U4.FamilyOriginEProbeData
import all Tile.Section4.U4.FupSpellingData
import all Tile.Section4.U4.Q6EvenLabelData
import all Init.Data.Repr

@[expose] public section


/-!
# `take_last` for the native data: the static half, and the two parent cells left

`R5TakeLastNative.takeLast_native_iff` reduces the residual field `take_last` of the native
all-code data `ND code hcode hseed scalePred decoder` (= `R5NativeKeysClaims.nD …`) exactly to
the two finite enabling premises `ClaimBeforeSelectFinite` (C3) and `InOrderScanFinite`
(C4/C5).  Both quantify over **every** installed tile `τ` with the native take label
(`SourceWrite (sideIdx d) true τ` on its upward face) and over every way it can attach.  This
file removes that quantification.

## 1–2. The take classifier (proved, from codebook facts only)

`take_classify`: every installed tile with a side-`i` take label is
`renderedCommit i odd true r` for a valid read-zero, write-one row `r` of the side-`i`
SELECT table.  The proof walks the inventory by family:

* every non-CBP family: its `c43-r1-BF` labels are foreign `lo`/`ln` ports
  (`R5BFNamespaceCensus.bf_census`), and character 30 of a store label is the `s` of
  `store[` (`foreignBF_ne_store`);
* a CBP family of another side: its labels are `DigitBF k` or separated
  (`R5SelExhaustion.cbp_face_class`), and the store label is `DigitBF i`;
* the keyed-return branch of side `i`: no store face
  (`R5NativeSelectClassifier.physical_sourceWrite_station`);
* the station branch of side `i`: the store class is recovered by `SpellStoreClass`, then
  `sourceWrite_true_commit_of_storeClass` gives the row.

The installed stock is the P5 seam-repaired catalog (`R5Platform.mem_platform_iff`).  A take
tile is never one of the deleted or inserted fork keys (`sourceWrite_not_forkKey`: their faces
carry no `c43-r1-BF` label), so every installed take tile is a v7g catalog tile
(`enabledFinite_of_parents`) and the commit tiles stay installed (`sourceWrite_not_delete6`).

Carried (`StaticFacts`), each a statement about generated codebook tables only:
`R5BFNamespaceCensus.Q6ECodebookBF` (`Q6EvenLabelData.labelAt`),
`R5BFNamespaceCensus.RetCodebookBF` (`ReturnRoleData.labelName`),
`R5SeedRootedNative.CBPCodebookNamespaced` (`FamilySelectSpelling.{even,odd}{Templates,Private}`
namespaces), and the new `SpellStoreClass false` / `SpellStoreClass true` (the store-class
inverse of `FamilySelectSpelling.spell` on the even resp. odd tables).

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

namespace Tile.Section4.Round3.R5TakeLastClosed

-- keep the generated inventory opaque; membership goes through the Inventory API.
attribute [local irreducible] Tile.Section4.U4.Inventory.stock Tile.Section4.U4.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Section4.U4
open Tile.Section4.Round3.PassDriverSelect (Row Label Kind xp zp)
open Tile.Section4.Round3.R5NativeSelectClassifier
  (selectData commitKind commitTile renderSelect renderedCommit storeClass installedData)
open Tile.Section4.Round3.R5CommonSelectSourceDecoder (storeLabel SourceWrite StateName wrap_eq)

/-! ## 1. The store label: its side digit and its `store[` head -/

/-- The fixed head of a side-`d` source store label (31 characters up to `store[`). -/
def storeHead (d : Fin 4) : String :=
  "c43-r1-BF" ++ toString d.val ++ ":north[north17[base,store["

theorem storeLabel_head (d : Fin 4) (p : SourceSpell.Parity) (bp : Bool) (s t : StateName) :
    ∃ R, storeLabel d p bp s t = storeHead d ++ R := by
  have hlit : ":north[north17[base,store[" = ":north[north17[base," ++ ("store" ++ "[") := by
    decide
  unfold storeLabel
  rw [wrap_eq]
  unfold SourceSpell.lab
  generalize String.intercalate "," _ = I
  exact ⟨I ++ "]" ++ "]]", by simp only [storeHead, hlit, String.append_assoc]⟩

theorem getElem?_append_of_some {l₁ l₂ : List Char} {i : ℕ} {c : Char}
    (h : l₁[i]? = some c) : (l₁ ++ l₂)[i]? = some c := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]
  exact h

/-- Character 30 of a framed store label is the `s` of `store[`. -/
theorem storeLabel_char30 (d : Fin 4) (p : SourceSpell.Parity) (bp : Bool) (s t : StateName)
    (j : Fin 4) :
    (FrozenFrames.label j (storeLabel d p bp s t)).toList[30]? = some 's' := by
  obtain ⟨R, hR⟩ := storeLabel_head d p bp s t
  unfold FrozenFrames.label
  rw [hR, String.toList_append, String.toList_append]
  apply getElem?_append_of_some
  apply getElem?_append_of_some
  fin_cases d <;> decide

/-- A framed store label of side `d` is `DigitBF d`. -/
theorem storeLabel_digit (d : Fin 4) (p : SourceSpell.Parity) (bp : Bool) (s t : StateName)
    (j : Fin 4) :
    R5SelExhaustion.DigitBF d (FrozenFrames.label j (storeLabel d p bp s t)) := by
  obtain ⟨R, hR⟩ := storeLabel_head d p bp s t
  refine ⟨":north[north17[base,store[" ++ R ++ FrozenFrames.suffix j, ?_⟩
  unfold FrozenFrames.label
  rw [hR]
  simp only [storeHead, R5SelExhaustion.bfStem, String.append_assoc]

/-- No foreign BF port (the six `lo`/`ln` north17 tails) is a framed store label. -/
theorem foreignBF_ne_store (e : Direction 3) (d : Fin 4) (p : SourceSpell.Parity) (bp : Bool)
    (s t : StateName) (j : Fin 4) :
    ¬ R5BFNamespaceCensus.ForeignBF e (FrozenFrames.label j (storeLabel d p bp s t)) := by
  rintro ⟨d', k, T, hT, hl, -⟩
  have h1 := storeLabel_char30 d p bp s t j
  rw [hl, String.toList_append] at h1
  have h2 : ("c43-r1-BF" ++ toString d'.val ++ T).toList[30]? = some 'l' := by
    simp only [R5BFNamespaceCensus.bfTails, List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases d' <;> decide
  rw [getElem?_append_of_some h2] at h1
  exact absurd (Option.some.inj h1) (by decide)

/-! ## 2. The take classifier: every installed take tile is a SELECT commit -/

/-- **Carried codebook fact (one per parity; tables `FamilySelectSpelling.evenTemplates`,
`evenPrivate` for `odd = false`, `oddTemplates`, `oddPrivate` for `odd = true`, filled from
`stationNames`/`keyNames`).**  A structured SELECT label whose side-`d` spelling is a source
store label (`storeLabel`, read bit `0`, tail `sa-sb`/`sa-sa2`) has one of the two read-zero
commit store classes (`112`/`184` even, `116`/`194` odd).  Off-line (`#eval` of the tables,
not a Lean proof): the even templates with a `store[` head are classes `112, 123, 184, 185,
235, 236`, the odd ones `7, 116, 127, 138, 194, 195, 196, 251, 252, 253`; all but the commit
classes differ from `storeLabel` in the read bit or the tail; no private entry has a
`store[` head. -/
def SpellStoreClass (odd : Bool) : Prop :=
  ∀ (d : Fin 4) (l : Label) (p : SourceSpell.Parity) (bp : Bool) (s t : StateName),
    FamilySelectSpelling.spell d (odd, l) = storeLabel d p bp s t →
      ∃ bp', l.1 = storeClass odd bp'

/-- The static facts the take classifier carries: the two BF-census codebook facts of
`R5BFNamespaceCensus.bf_census`, the CBP codebook namespace fact of
`R5SelExhaustion.cbp_face_class`, and `SpellStoreClass` for both parities.  Each is a
statement about generated codebook tables only. -/
structure StaticFacts : Prop where
  q6e : R5BFNamespaceCensus.Q6ECodebookBF
  ret : R5BFNamespaceCensus.RetCodebookBF
  cbp : R5SeedRootedNative.CBPCodebookNamespaced
  spellEven : SpellStoreClass false
  spellOdd : SpellStoreClass true

/-- **A source-store tile is no fork key.**  Its upward face is in the CBP namespace, which no
face of an old (`oldFork`) or repaired (`seamFork`) fork key enters. -/
theorem sourceWrite_not_forkKey {d : Fin 4} {bp : Bool} {τ : TileType 3 (GluePort String)}
    (hw : SourceWrite d bp τ) :
    (∀ j p, τ ≠ P5ForkReplacementDesign.oldFork j p) ∧
      (∀ j p, τ ≠ P5SeamRepair.seamFork j p) := by
  obtain ⟨p, s, t, hz⟩ := hw
  have hb : P5SeamRepair.bfChars <+:
      (FrozenFrames.label (CBPElbow.cbpFrameIndex d) (storeLabel d p bp s t)).toList := by
    have hs : R5SelExhaustion.bfStem.toList = P5SeamRepair.bfChars := by
      unfold R5SelExhaustion.bfStem; decide +kernel
    rw [← hs]
    exact (storeLabel_digit d p bp s t _).BFNs
  refine ⟨fun j q he => ?_, fun j q he => ?_⟩
  · subst he
    exact P5SeamRepair.oldFork_face_not_BF j q zp _ hz hb
  · subst he
    exact P5SeamRepair.seamFork_face_not_BF j q zp _ hz hb

/-- A source-store tile is not one of the six deleted keys. -/
theorem sourceWrite_not_delete6 {d : Fin 4} {bp : Bool} {τ : TileType 3 (GluePort String)}
    (hw : SourceWrite d bp τ) : ¬ P5ForkReplacementDesign.Delete6 τ := by
  rintro ⟨s, q, -, rfl⟩
  exact (sourceWrite_not_forkKey hw).1 (s + 2) q rfl

/-! ## 3. The two glued faces of a commit tile, and temperature-one attachment -/

/-- The direction permutation of the side-`i` CBP rendering frame. -/
def framePerm (i : Fin 4) : Direction 3 ≃ Direction 3 :=
  FrameAction.dirPerm (QT.rhoPow (CBPElbow.cbpFrameIndex i).val)

/-- The installed entry face of a side-`i` commit tile: the source `+x` face turned by the
frame. -/
def entryDir (i : Fin 4) : Direction 3 := framePerm i xp

theorem framePerm_symm_zp (i : Fin 4) : (framePerm i).symm zp = zp := by
  fin_cases i <;> rfl

theorem framePerm_zp (i : Fin 4) : framePerm i zp = zp := by
  have h := congrArg (framePerm i) (framePerm_symm_zp i)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- A read-zero commit kind has glue on exactly the source faces `+x` (entry) and `+z`
(store).  Fixed local shape: eight constructor kinds, read field by field. -/
theorem commitKind_face (i : Fin 4) (odd bp : Bool) (q : Direction 3)
    (h : (commitKind i odd bp).face q ≠ none) : q = xp ∨ q = zp := by
  unfold Kind.face at h
  split_ifs at h with h1 h2 h3 h4 h5
  · exact (h (by fin_cases i <;> cases odd <;> cases bp <;> rfl)).elim
  · exact Or.inl h2
  · exact (h (by fin_cases i <;> cases odd <;> cases bp <;> rfl)).elim
  · exact (h (by fin_cases i <;> cases odd <;> cases bp <;> rfl)).elim
  · exact (h (by fin_cases i <;> cases odd <;> cases bp <;> rfl)).elim
  · right
    revert h1 h2 h3 h4 h5
    obtain ⟨a, sg⟩ := q
    fin_cases a <;> cases sg <;> decide

theorem renderedCommit_apply (i : Fin 4) (odd bp : Bool) (r : Row) (q : Direction 3) :
    renderedCommit i odd bp r q =
      (commitTile i odd bp r ((framePerm i).symm q)).map
        (fun l => FrozenFrames.label (CBPElbow.cbpFrameIndex i)
          (FamilySelectSpelling.spell i (odd, l))) := by
  simp only [renderedCommit, renderSelect, FrozenFrames.tile_apply, GlueLift.liftTile_apply,
    Option.map_map]
  rfl

/-- **A rendered commit tile is glued only on its entry face and its upward store face.** -/
theorem renderedCommit_face (i : Fin 4) (odd bp : Bool) (r : Row) (q : Direction 3)
    (h : renderedCommit i odd bp r q ≠ none) : q = entryDir i ∨ q = zp := by
  rw [renderedCommit_apply] at h
  have h' : (commitKind i odd bp).face ((framePerm i).symm q) ≠ none := by
    intro h0
    apply h
    change Option.map _ (Option.map _ ((commitKind i odd bp).face _)) = none
    rw [h0]
    rfl
  rcases commitKind_face i odd bp _ h' with h1 | h1
  · left
    have h2 := congrArg (framePerm i) h1
    rw [Equiv.apply_symm_apply] at h2
    exact h2
  · right
    have h2 := congrArg (framePerm i) h1
    rw [Equiv.apply_symm_apply, framePerm_zp] at h2
    exact h2

theorem renderedCommit_entry_ne (i : Fin 4) (odd bp : Bool) (r : Row) :
    renderedCommit i odd bp r (entryDir i) ≠ none := by
  rw [renderedCommit_apply, entryDir, Equiv.symm_apply_apply,
    R5NativeSelectClassifier.commitTile_entry]
  simp

theorem renderedCommit_store_ne (i : Fin 4) (odd bp : Bool) (r : Row) :
    renderedCommit i odd bp r zp ≠ none := by
  rw [renderedCommit_apply, framePerm_symm_zp, R5NativeSelectClassifier.commitTile_up]
  simp

/-- **Temperature-one attachment exposes a parent**: an attachable tile sits at a vacant
cell next to an occupied cell whose opposite face carries the tile's own glue on that
face. -/
theorem attach_parent {S : System 3 String} (hT : S.temperature = 1) (x : S.State)
    (p : Position 3) (τ : TileType 3 (GluePort String)) (h : S.CanAttach x p τ) :
    x.1 p = none ∧ ∃ (e : Direction 3) (ρ : TileType 3 (GluePort String)),
      x.1 (Position.translate e.step p) = some ρ ∧ τ e ≠ none ∧ ρ e.opposite = τ e := by
  obtain ⟨-, hfree, e, ρ, hρ, -, hpos⟩ :=
    (PrivateBondTable.canAttach_one_iff_exists_positive_neighbor S hT x p τ).1 h
  have hpos' : 0 < S.glue.bond (τ e) (ρ e.opposite) := hpos
  obtain ⟨g, hg1, hg2, -⟩ := (GluePhysics.bond_pos_iff S.glue _ _).1 hpos'
  exact ⟨hfree, e, ρ, hρ, by rw [hg1]; simp, by rw [hg1, hg2]⟩

/-! ## 4. The native data: `take_last` from the two parent cells -/

section Native

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
  (scalePred : ℕ) (decoder : List (Option ℕ))

/-- The station cell of `(b, d, k)` of the native data. -/
def stationCell (b : Position 3) (d : Fin 4) (k : ℕ) : Position 3 :=
  Blocks.cellOf (ReprR5.blockScale code.tiles.length) b
    (R5SelectSites.station code.tiles.length d k)

/-- **The dynamic premise at one face `e` of the commit tile** (`e i` for the side-`i`
SELECT family, `i = sideIdx d`).  In every finitely produced state of the native
simulator: if the in-range station cell of `(b, d, k)` is vacant and its `e`-neighbour holds
a tile whose facing side carries the glue that the commit tile of a valid read-zero,
write-one row puts on face `e`, then `(b, d, k)` is ready (`R5TakeLast.Ready`: the centre
of `b` is occupied, and if it gates `d`, every earlier station of `(b, d)` is occupied). -/
def ParentReady (e : Fin 4 → Direction 3) : Prop :=
  ∀ x : (R5TakeLastNative.ND code hcode hseed scalePred decoder).simulator.State,
    (R5TakeLastNative.ND code hcode hseed scalePred decoder).simulator.FiniteProduces
      (R5TakeLastNative.ND code hcode hseed scalePred decoder).simulator.seedState x →
    ∀ (b : Position 3) (d : Fin 4) (k : ℕ) (odd : Bool) (r : Row)
      (ρ : TileType 3 (GluePort String)),
      k < R5SelectSites.siteCount code.tiles.length →
      r ∈ (selectData (MacroSeedR5Lane.sideIdx d) odd).rows → r.b = false → r.bp = true →
      x.1 (stationCell code b d k) = none →
      x.1 (Position.translate (e (MacroSeedR5Lane.sideIdx d)).step (stationCell code b d k)) =
        some ρ →
      ρ (e (MacroSeedR5Lane.sideIdx d)).opposite =
        renderedCommit (MacroSeedR5Lane.sideIdx d) odd true r (e (MacroSeedR5Lane.sideIdx d)) →
      R5TakeLast.Ready (R5TakeLastNative.ND code hcode hseed scalePred decoder).layout x.1 b d k

/-- **Open dynamic fact 1 (entry parent).**  `ParentReady` at the entry face. -/
abbrev EntryParentReady : Prop := ParentReady code hcode hseed scalePred decoder entryDir

/-- **Open dynamic fact 2 (store parent).**  `ParentReady` at the upward store face. -/
abbrev StoreParentReady : Prop := ParentReady code hcode hseed scalePred decoder (fun _ => zp)

end Native

end Tile.Section4.Round3.R5TakeLastClosed


#print axioms Tile.Section4.Round3.R5TakeLastClosed.foreignBF_ne_store
#print axioms Tile.Section4.Round3.R5TakeLastClosed.sourceWrite_not_forkKey
#print axioms Tile.Section4.Round3.R5TakeLastClosed.sourceWrite_not_delete6
#print axioms Tile.Section4.Round3.R5TakeLastClosed.renderedCommit_face
#print axioms Tile.Section4.Round3.R5TakeLastClosed.attach_parent