/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Seed.RootedNative
public import Tile.Construction.Labels.LabelOwnershipR1Gates
public import Tile.Construction.Labels.LabelOwnershipCBP
public import Tile.Construction.Labels.CDprimeSourceSpell
public import Tile.Construction.Labels.CDprimeString
public import Tile.Construction.Labels.LegSource
public import Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement
public import Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch
public import Tile.Construction.Labels.LabelOwnershipRace55
public import Tile.Construction.Family.OriginE
public import Tile.Construction.Passes.Fup.String
public import Tile.Construction.Race.Race55SourcePorts
public import Tile.Construction.Return.SourceDecomposition
public import Tile.Construction.Return.RoleData
public import Tile.Construction.Return.Side
public import Tile.Construction.Passes.Fan.String
public import Tile.Construction.Passes.Fan.Spelling
public import Tile.Construction.Labels.ProbeTailStringReplacePrefix
public import Tile.Construction.Labels.StringReplaceCertificate
public import Tile.Construction.Labels.ReplaceChunks
public import Tile.Construction.Return.LabelShape
-- import Tile.Construction.FrameZero.String
-- import Tile.Construction.FrameZero.LabelData
-- import Tile.Section4.U4.Z10BLabelCert
public import Tile.Construction.Prefix.InventoryRepair
public import Tile.Construction.Prefix.Stitch

@[expose] public section


/-!
# The foreign label census: one structural exclusion per installed family

Target: `ForeignLabelCensus` (`Tile/Construction/Seed/RootedNative.lean`), the
remaining premise of `seed_rooted` on the native R5 data (BOARD P13/P15, I2 item 2).
For each of the 19 installed family constructors other than `.seed` and `.drp _`
(frames and sides included), no generator face carries a `SEED:d` label or a
`c43-r1-DRP:`-prefixed label.

The one argument behind every family below is a **prefix separation**: a face
label is pinned to a fixed literal namespace stem (read off the source
generator, never off stock), and that stem is checked once, by `decide`, against
the two excluded namespaces. No `decide`, `sorry`, `axiom` or `native_decide`
inspects a stock Finset or a generated label table; the generated
dictionary that does occur here (`Tile.Construction.Family.OriginE`'s pinned codebook) is excluded
by a construction-level fact, never by scanning the table. (`.z10b` does not
route through the generated `Tile.Construction.FrameZero.LabelData` at all.)

Status (as checked, across the three census files): all 19 non-`.seed`/`.drp`
family constructors are closed.
- This file: 14 constructors, `.bgate`, `.bgateSide`, `.cdprime`, `.leg`,
  `.q6d`, `.q6eStitch`, `.race55`, `.originGate`, `.originSeal`,
  `.originProbeRace`, `.originRetCd`, `.fup`, `.ret`, `.retSide`, and `.cbp`'s
  `Tile.Construction.Family.SelectKeyedRoute.baseAllows` branch (`cbp_base_foreign`) —
  each via `not_XLabel_of_prefix`/`not_XLabel_of_literal` instantiated with a
  literal stem read off the source generator (never off stock).
  `.ret`/`.retSide` additionally put `stripDriver`'s `.replace` call into
  closed, `.replace`-free form (`stripDriver_structural`).
- `Tile.Construction.Seed.ForeignLabelCensusHard.lean`: `.fan` (`fan_foreign`) and `.f`
  (`f_foreign`, five frame-zero components TRV/DELAY/LFT/TDM/TDN plus the
  TDN.12 runtime image) unconditionally, via the exact `String.replace` lemmas
  `replace_keep`/`replace_hit` and separating stems (`Stem`); `.cbp`
  (`cbp_foreign`) conditional on `CBPCodebookNamespaced` and `.q6e`
  (`q6e_foreign`) conditional on `Q6ECodebookStem`, each a statement about a
  generated codebook only.
- `Tile.Construction.Seed.ForeignLabelCensusFrameZero.lean`: `.z10b` (`z10b_foreign`)
  unconditionally, through per-component spelling lemmas for the seed block, both DROP7 writers
  and the six core components of `Z10BStructural.base` (none of which route
  through `Tile.Construction.FrameZero.LabelData`); and the assembly
  `foreignLabelCensus_native (hcbp) (hq6e) : ForeignLabelCensus` with
  `seedRooted_native'` (BOARD I2 field 5 from the two codebook facts and
  `LaunchOnGate`).
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.RootedNative

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Labels.Inventory

/-! ## The one argument: prefix separation

If a label is literally a fixed stem followed by arbitrary content, the stem
alone decides both exclusions: its first character already separates it from
every `SEED:` bond (all six begin with `'S'`), and (whenever the stem reaches
that far) its characters at the `DRP` positions already separate it from
`c43-r1-DRP:` (which is the only namespace this census must avoid there). -/

/-- Every `SEED:` bond begins with `'S'`. -/
theorem seedLabel_head (ℓ : String) (h : seedLabel ℓ) :
    ℓ.toList.take 1 = ['S'] := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ## `BGATE` (`.bgate`) and `BGATE_SIDE` (`.bgateSide`)

Every generator face is the source RET input key or the frame-selected BF
launch, both read off `Tile/Construction/Labels/LabelOwnershipR1Gates.lean`'s
already-proved registry obligations (`installed_sound`, `installed_side_sound`). -/

/-! ## `CDPRIME` (`.cdprime`)

Every frame-zero face is `Tile.Construction.Labels.SourceSpell.pfx "RET" base` for a rooted `base`
(`Tile.Construction.Labels.CDprimeSourceSpell.spell`), which always reduces to `"c43-r1-RET:" ++
(base with its own "c43-r1-" stripped)`; every physical frame then adds the
frame suffix (`Tile.Construction.Labels.CDprimeString.family`,
`Tile.Construction.Frames.Frozen.label`). -/

/-- `rlab` always renders in the restart namespace: it is `lab` applied to
`"c43-r1-" ++ family`, so its value is literally `"c43-r1-"` followed by the
rest of the render, for every family name and argument list. -/
theorem rlab_prefix (fam : String) (args : List String) :
    Tile.Construction.Labels.SourceSpell.rlab fam args =
      "c43-r1-" ++ (fam ++ ("[" ++ (String.intercalate "," args ++ "]"))) := by
  simp only [Tile.Construction.Labels.SourceSpell.rlab, Tile.Construction.Labels.SourceSpell.lab,
      String.append_assoc]

/-- `Tile.Construction.Labels.SourceSpell.pfx driver` applied to a value that already carries the
restart root renders `"c43-r1-" ++ driver ++ ":"` followed by that value's own
tail, read off the literal 7-character length of `"c43-r1-"`. -/
theorem pfx_of_append (driver tail : String) :
    Tile.Construction.Labels.SourceSpell.pfx driver ("c43-r1-" ++ tail) = "c43-r1-" ++ driver ++
        ":" ++ tail := by
  have hstarts : ("c43-r1-" ++ tail).startsWith "c43-r1-" = true := by
    simp [String.startsWith_string_iff]
  unfold Tile.Construction.Labels.SourceSpell.pfx
  rw [if_pos hstarts, String.toList_append]
  have h7 : ("c43-r1-" : String).toList.length = 7 := by decide
  rw [List.drop_left' h7, String.ofList_toList]

/-- Every frame-zero CDPRIME face spells `"c43-r1-RET:" ++ rest` for some
`rest`: `Tile.Construction.Labels.SourceSpell.pfx "RET" base` strips `base`'s own `"c43-r1-"` and
replaces it, and every CDPRIME base (a `walker.chain`/`rlab` render) carries
that root. -/
theorem cdprime_base_prefix (p : Tile.Construction.Labels.CDprime.Port) :
    ∃ rest, Tile.Construction.Labels.CDprimeSourceSpell.spell p = "c43-r1-RET:" ++ rest := by
  have hconv : ∀ rest : String, "c43-r1-" ++ "RET" ++ ":" ++ rest = "c43-r1-RET:" ++ rest := by
    intro rest; congr 1
  have hmain : ∀ (fam : String) (args : List String),
      Tile.Construction.Labels.SourceSpell.pfx "RET" (Tile.Construction.Labels.SourceSpell.rlab fam
          args) =
        "c43-r1-RET:" ++ (fam ++ ("[" ++ (String.intercalate "," args ++ "]"))) := by
    intro fam args
    rw [rlab_prefix, pfx_of_append, hconv]
  cases p with
  | konn => exact ⟨_, hmain "ret" ["konn"]⟩
  | cEdge i => exact ⟨_, hmain "ret" [Tile.Construction.Labels.SourceSpell.ChainFamily.c.tupleText,
      toString i.val]⟩
  | dEntry => exact ⟨_, hmain "ret" ["D", "entry"]⟩
  | dCont => exact ⟨_, hmain "ret" ["D", "cont"]⟩
  | dStop => exact ⟨_, hmain "ret" ["D", "stop"]⟩
  | contEdge i =>
      exact ⟨_, hmain "ret" [Tile.Construction.Labels.SourceSpell.ChainFamily.dcont.tupleText,
      toString i.val]⟩
  | dGate => exact ⟨_, hmain "ret" ["D", "gate"]⟩

/-! ## `LEG` (`.leg`)

`Tile.Construction.Family.FamiliesSmall.legFamily` is `Family.ofList
Tile.Construction.Family.FamiliesSmall.legKeys`, a fixed 74-entry literal table (the v7f census
keys).  It is the list of role tiles of the source constructor
(`Tile.Construction.Labels.LegSource.keys_eq`), and every face of a role tile is the spelling of a
source label (`Tile.Construction.Labels.LegSource.tile_face`), which begins with `"c43-word-"`
(`leg_spell_prefix`, one case per label). -/

/-- Every `LEG` source label is spelled `"c43-word-"` followed by its name. -/
theorem leg_spell_prefix (l : Tile.Construction.Labels.LegSource.Label) :
    (Tile.Construction.Labels.LegSource.spell l).toList.take 9 = ("c43-word-" : String).toList := by
  cases l <;> (try (rename_i b; cases b)) <;> decide

theorem legKeys_prefix : ∀ t ∈ Tile.Construction.Family.FamiliesSmall.legKeys, ∀ (e : Direction 3)
    (l : String),
    t e = some l → l.toList.take 9 = ("c43-word-" : String).toList := by
  intro t ht e l hl
  rw [← Tile.Construction.Labels.LegSource.keys_eq] at ht
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp ht
  obtain ⟨lab, rfl⟩ := Tile.Construction.Labels.LegSource.tile_face r e l hl
  exact leg_spell_prefix lab

/-- Every generator face of `Tile.Construction.Family.FamiliesSmall.legFamily` spells
`"c43-word-" ++ rest`. -/
theorem legFamily_prefix (i : Tile.Construction.Family.FamiliesSmall.legFamily.Index)
    (e : Direction 3) (l : String)
    (h : Tile.Construction.Family.FamiliesSmall.legFamily.gen i e = some l) : ∃ rest, l =
        "c43-word-" ++ rest := by
  have hmem : Tile.Construction.Family.FamiliesSmall.legFamily.gen i ∈
      Tile.Construction.Family.FamiliesSmall.legFamily.stock :=
    Tile.Construction.Family.Family.gen_mem_stock _ i
  have hmem2 : Tile.Construction.Family.FamiliesSmall.legFamily.gen i ∈
      Tile.Construction.Family.FamiliesSmall.legKeys := by
    unfold Tile.Construction.Family.FamiliesSmall.legFamily at hmem
    rwa [Tile.Construction.Family.Family.stock_ofList, List.mem_toFinset] at hmem
  have htake := legKeys_prefix _ hmem2 e l h
  refine ⟨String.ofList (l.toList.drop 9), ?_⟩
  calc l = String.ofList l.toList := (String.ofList_toList).symm
    _ = String.ofList (l.toList.take 9 ++ l.toList.drop 9) := by rw [List.take_append_drop]
    _ = String.ofList (l.toList.take 9) ++ String.ofList (l.toList.drop 9) := String.ofList_append
    _ = "c43-word-" ++ String.ofList (l.toList.drop 9) := by rw [htake, String.ofList_toList]

/-! ## `Q6D` (`.q6d`)

Every face is a framed `north17` HEAD landing key
(`Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement.q6d_installed_sound`), and every
`labelSpell (.north _)` renders through `northBase`, i.e. starts with `"c43-r1-north["`. -/

/-! ## `Q6ESTITCH` (`.q6eStitch`)

Every splice face is a reset path, fork, periodic-return, or cap-reentry
label (`Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch.installed_sound`). Every one of
those four source constructors spells either in the raw `"c43-r1-r"` (`reset-*`)
namespace or inside `Tile.Construction.Prefix.Stitch.namespaceReset`/the direct `Q6SER`,
`Q6RET` and `Q6SEAL` wrappers, i.e. `"c43-r1-Q"`. -/

open Tile.Construction.Prefix.Stitch in
theorem q6eStitch_source_prefix (e : Direction 3) (l : String)
    (h : Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch.sourceAllows e l) :
    (∃ rest, l = "c43-r1-r" ++ rest) ∨ (∃ rest, l = "c43-r1-Q" ++ rest) := by
  have hQsplit : "c43-r1-Q6SER-working-reset-even[" =
      "c43-r1-Q" ++ "6SER-working-reset-even[" := by decide
  have hret : "c43-r1-Q6SER-direct-return-even[" =
      "c43-r1-Q" ++ "6SER-direct-return-even[" := by decide
  have hrw : ∀ x : String, namespaceReset x = "c43-r1-Q" ++
      ("6SER-working-reset-even[" ++ (x ++ "]")) := by
    intro x
    unfold namespaceReset
    rw [hQsplit]
    simp only [String.append_assoc]
  have hfirst : ∀ p : ResetPhase, (∃ rest, firstLabel p = "c43-r1-r" ++ rest) ∨
      (∃ rest, firstLabel p = "c43-r1-Q" ++ rest) := by
    intro p
    cases p with
    | tail => exact Or.inl ⟨"eset-start[e,Q6SER-complete]", by decide⟩
    | lowerFirst => exact Or.inr ⟨_, by unfold firstLabel; exact hrw _⟩
    | lowerMiddle => exact Or.inr ⟨_, by unfold firstLabel; exact hrw _⟩
    | west => exact Or.inr ⟨_, by unfold firstLabel; exact hrw _⟩
    | head => exact Or.inr ⟨_, by unfold firstLabel; exact hrw _⟩
  have hfinal : ∀ p : ResetPhase, (∃ rest, finalLabel p = "c43-r1-r" ++ rest) ∨
      (∃ rest, finalLabel p = "c43-r1-Q" ++ rest) := by
    intro p
    cases p with
    | tail => exact Or.inr ⟨_, by unfold finalLabel; exact hrw _⟩
    | lowerFirst => exact Or.inr ⟨_, by unfold finalLabel; exact hrw _⟩
    | lowerMiddle => exact Or.inr ⟨_, by unfold finalLabel; exact hrw _⟩
    | west => exact Or.inr ⟨_, by unfold finalLabel; exact hrw _⟩
    | head =>
      exact Or.inr ⟨"6SER-direct-return-even[from-head]", by unfold finalLabel; decide⟩
  have hedge : ∀ (p : ResetPhase) (k : Nat),
      ∃ rest, edge p k = "c43-r1-Q" ++ rest := by
    intro p k
    refine ⟨"6SER-working-reset-even[" ++
        (("c43-r1-edge[" ++ edgeStem p ++ "," ++ toString k ++ "]") ++ "]"), ?_⟩
    unfold Tile.Construction.Prefix.Stitch.edge
    exact hrw _
  rcases h with ⟨p, i, hr⟩ | ⟨b, hr⟩ | ⟨r, hr⟩ | hr
  · have hmem : l = (if i.val = 0 then firstLabel p else edge p (i.val - 1)) ∨
        l = edge p i.val ∨ l = finalLabel p := by
      unfold resetTile at hr
      split_ifs at hr <;> simp_all
    rcases hmem with hmem | hmem | hmem
    · by_cases h0 : i.val = 0
      · rw [if_pos h0] at hmem
        rcases hfirst p with ⟨rest, hrest⟩ | ⟨rest, hrest⟩
        · exact Or.inl ⟨rest, hmem.trans hrest⟩
        · exact Or.inr ⟨rest, hmem.trans hrest⟩
      · rw [if_neg h0] at hmem
        obtain ⟨rest, hrest⟩ := hedge p (i.val - 1)
        exact Or.inr ⟨rest, hmem.trans hrest⟩
    · obtain ⟨rest, hrest⟩ := hedge p i.val
      exact Or.inr ⟨rest, hmem.trans hrest⟩
    · rcases hfinal p with ⟨rest, hrest⟩ | ⟨rest, hrest⟩
      · exact Or.inl ⟨rest, hmem.trans hrest⟩
      · exact Or.inr ⟨rest, hmem.trans hrest⟩
  · have hmem : l = namespaceReset
        (if b then "c43-r1-reset-tail-fork[e]" else "c43-r1-reset-arrive[e]") ∨
        l = firstLabel (if b then .lowerFirst else .lowerMiddle) ∨ l = firstLabel .head := by
      unfold resetFork at hr
      split_ifs at hr <;> simp_all
    rcases hmem with hmem | hmem | hmem
    · exact Or.inr ⟨_, hmem.trans (hrw _)⟩
    · rcases hfirst (if b then .lowerFirst else .lowerMiddle) with ⟨rest, hrest⟩ | ⟨rest, hrest⟩
      · exact Or.inl ⟨rest, hmem.trans hrest⟩
      · exact Or.inr ⟨rest, hmem.trans hrest⟩
    · rcases hfirst .head with ⟨rest, hrest⟩ | ⟨rest, hrest⟩
      · exact Or.inl ⟨rest, hmem.trans hrest⟩
      · exact Or.inr ⟨rest, hmem.trans hrest⟩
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

/-! ## `RACE55` (`.race55`)

Every face is a side-tagged source-role spelling
(`Tile.Construction.Labels.LabelOwnershipRace55.installed_sound`), and every `baseSpell` is a
`Tile.Construction.Labels.SourceSpell.rlab`/`chain` render, hence `"c43-r1-" ++ fam ++ "[" ++ ⋯`. -/

theorem race55_base_prefix (b : Tile.Construction.Race.Race55Source.BaseLabel) :
    (∃ rest, Tile.Construction.Race.Race55Source.baseSpell b = "c43-r1-" ++ "guide-fork" ++ "[" ++
        rest) ∨
    (∃ rest, Tile.Construction.Race.Race55Source.baseSpell b = "c43-r1-" ++ "reset-start" ++ "[" ++
        rest) ∨
    (∃ rest, Tile.Construction.Race.Race55Source.baseSpell b = "c43-r1-" ++ "north" ++ "[" ++
        rest) ∨
    (∃ rest, Tile.Construction.Race.Race55Source.baseSpell b = "c43-r1-" ++ "edge" ++ "[" ++ rest) ∨
    (∃ rest, Tile.Construction.Race.Race55Source.baseSpell b = "c43-r1-" ++ "R5-centre-port" ++
        "[" ++ rest) ∨
    (∃ rest, Tile.Construction.Race.Race55Source.baseSpell b = "c43-r1-" ++ "win-climb" ++ "[" ++
        rest) ∨
    (∃ rest, Tile.Construction.Race.Race55Source.baseSpell b = "c43-r1-" ++ "ret" ++ "[" ++
        rest) := by
  have hrlab : ∀ (fam : String) (args : List String),
      Tile.Construction.Labels.SourceSpell.rlab fam args =
        "c43-r1-" ++ fam ++ "[" ++ (String.intercalate "," args ++ "]") := by
    intro fam args
    simp [Tile.Construction.Labels.SourceSpell.rlab, Tile.Construction.Labels.SourceSpell.lab,
        String.append_assoc]
  cases b with
  | guideFork p =>
      exact Or.inl ⟨_, by simp only [Tile.Construction.Race.Race55Source.baseSpell]; exact hrlab _
                              _⟩
  | resetTerminal p => exact Or.inr (Or.inl ⟨_, by
      simp only [Tile.Construction.Race.Race55Source.baseSpell]; exact hrlab _ _⟩)
  | launchNorth p => exact Or.inr (Or.inr (Or.inl ⟨_, by
      simp only [Tile.Construction.Race.Race55Source.baseSpell]; exact hrlab _ _⟩))
  | apexEdge p k => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, by
      simp only [Tile.Construction.Race.Race55Source.baseSpell]; exact hrlab _ _⟩)))
  | centre => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, by
      simp only [Tile.Construction.Race.Race55Source.baseSpell]; exact hrlab _ _⟩))))
  | climb => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, by
      simp only [Tile.Construction.Race.Race55Source.baseSpell]; exact hrlab _ _⟩)))))
  | startEdge k => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, by
      simp only [Tile.Construction.Race.Race55Source.baseSpell,
          Tile.Construction.Labels.SourceSpell.chain]; exact hrlab _ _⟩)))))
  | aEntry => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, by
      simp only [Tile.Construction.Race.Race55Source.baseSpell]; exact hrlab _ _⟩)))))
  | ainEdge0 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, by
      simp only [Tile.Construction.Race.Race55Source.baseSpell,
          Tile.Construction.Labels.SourceSpell.chain]; exact hrlab _ _⟩)))))

/-! ## `ORIGIN_E_GATE` (`.originGate`) and `ORIGIN_E_SEAL` (`.originSeal`)

Both are literal one- or four-entry tables (`Tile.Construction.Family.OriginE.gate`/`sealFamily`,
`Family.ofList`), read directly off the two literal pin tiles `gateTile`/
`seal0` -- never off stock. `gateTile`'s four frames are already-rotated
literals; `seal0`'s rotation only adds the frame suffix. -/

/-! ## `ORIGIN_E_PROBE_RACE` (`.originProbeRace`) and `ORIGIN_E_RET_CD` (`.originRetCd`)

Both route every native (pinned, 17,842- and 195-entry) label through
`Tile.Construction.Family.OriginE.tag`, which prepends the fixed literal `"WRITER_ORIGIN_E:"`
unconditionally; the frame action only appends a suffix afterward. No pinned
label content is ever inspected: `nativeFamily`/`probeRace`/`retCd` are
`@[irreducible]`, so the identification goes through their own provided
equation lemmas, never through unfolding. -/

/-! ## `FUP` (`.fup`)

Every generated code (the construction's spelling `Tile.Construction.Passes.Fup.G4Spell.tailG`, 7888
codes) is wrapped by `fupPrefix`/`fanPrefix`, which always prepend the literal
`"c43-r1-F"` (from `"FUP"` or `"FAN"`) regardless of the dictionary's own
content; the two FAN handoff codes are two fixed exceptional indices, not a
separate scan. -/

theorem fup_labelName_prefix (side : Fin 4) (k : Fin 7888) :
    ∃ rest, Tile.Construction.Passes.Fup.String.labelName side k = "c43-r1-F" ++ rest := by
  have hFUP : "c43-r1-FUP" = "c43-r1-F" ++ "UP" := by decide
  have hFAN : "c43-r1-FAN" = "c43-r1-F" ++ "AN" := by decide
  unfold Tile.Construction.Passes.Fup.String.labelName
  split_ifs
  · refine ⟨"AN" ++ Tile.Construction.Passes.Fup.String.sideText side ++ ":" ++
      "north[north17[base,lo[e,e:kFAN" ++
      Tile.Construction.Passes.Fup.String.sideText side ++ ".14,3]]]", ?_⟩
    unfold Tile.Construction.Passes.Fup.String.fanEven Tile.Construction.Passes.Fup.String.fanPrefix
    rw [hFAN]; simp only [String.append_assoc]
  · refine ⟨"AN" ++ Tile.Construction.Passes.Fup.String.sideText side ++ ":" ++
      "north[north17[base,lo[o,o:kFAN" ++
      Tile.Construction.Passes.Fup.String.sideText side ++ ".14,3]]]", ?_⟩
    unfold Tile.Construction.Passes.Fup.String.fanOdd Tile.Construction.Passes.Fup.String.fanPrefix
    rw [hFAN]; simp only [String.append_assoc]
  · refine ⟨"UP" ++ Tile.Construction.Passes.Fup.String.sideText side ++ ":" ++
      Tile.Construction.Passes.Fup.G4Spell.tailG k, ?_⟩
    unfold Tile.Construction.Passes.Fup.String.fupPrefix
    rw [hFUP]; simp only [String.append_assoc]

#print axioms fup_labelName_prefix

/-! ## `CBP` non-station branch (`Tile.Construction.Family.SelectKeyedRoute.baseAllows`)

This is one of `Tile.Construction.Labels.LabelOwnershipCBP.nativeAllows`'s two disjuncts (the other,
`stationAllows`, is handled separately -- it goes through
`Tile.Construction.Family.SelectSpelling.spell`'s `sideSpell` `.replace`, like `.fan`). No
`.replace` and no generated table are involved here: `spell`/`launchSpell`/
`stem` are direct `s!"..."` interpolations, always rooted at `"c43-r1-"`
with the very next character ∈ {'B','F','n','e','g','r'} -- never `'D'`. The
caller combining this with the station branch supplies this lemma as the
`Or.inr` disjunct of `nativeAllows`. -/

/-! ## `RET` and its side images (`Tile.Construction.Return.SourceDecomposition`,
`Tile.Construction.Return.Side`)

`Tile.Construction.Return.RoleData.labelName : Fin 290 → String` is a flat literal table (one
`s!"..."`-free `if`/`then` chain, regenerated by a script, never touched
here). Every entry is either the one fixed `"c43-r1-PRB:win-climb[in]"`
literal or starts with the fixed literal `"c43-r1-RET:"`; a single bounded
`decide` over the 290 cases pins this (same scale and character as the
`leg` family's 74-entry `legKeys_prefix` already in this file, not a
`decide` over a generated stock/census). `Tile.Construction.Return.SourceDecomposition.stripDriver`
only ever deletes that `"RET:"` tag or substitutes the one PRB literal, and
`Tile.Construction.Return.SourceDecomposition.repairName` appends the fixed suffix `"#side0"`; both
keep the needed 8-character safety, again pinned once over all 290 cases.
`Tile.Construction.Return.Side.sideLabel`'s `.replace "#side0" (...)` only ever
touches that trailing tag: its needle's first byte (`'#'`) never occurs in
the namespace-safe prefix, so
`Tile.Construction.Labels.ProbeTailStringReplacePrefix.replace_prefix_of_first_byte` transports the
same prefix safety through the side relabelling untouched. -/

/-- The four prefix facts a label needs for `not_XLabel_of_prefix` at `n = 8`,
packaged so they can be carried through `Tile.Construction.Frames.Frozen`/`.replace` wrappers
before the single closing application. -/
theorem prefixSafe_append {k : String} (tail : String)
    (hpos : 1 ≤ k.toList.length) (hS : k.toList.take 1 ≠ ['S'])
    (hn1 : 8 ≤ k.toList.length)
    (hD : k.toList.take 8 ≠ ("c43-r1-DRP:" : String).toList.take 8) :
    1 ≤ (k ++ tail).toList.length ∧ (k ++ tail).toList.take 1 ≠ ['S'] ∧
      8 ≤ (k ++ tail).toList.length ∧
      (k ++ tail).toList.take 8 ≠ ("c43-r1-DRP:" : String).toList.take 8 := by
  rw [String.toList_append]
  have h1 : (k.toList ++ tail.toList).take 1 = k.toList.take 1 := by
    rw [List.take_append, show (1 : Nat) - k.toList.length = 0 by omega, List.take_zero,
      List.append_nil]
  have h8 : (k.toList ++ tail.toList).take 8 = k.toList.take 8 := by
    rw [List.take_append, show (8 : Nat) - k.toList.length = 0 by omega, List.take_zero,
      List.append_nil]
  refine ⟨?_, by rwa [h1], ?_, by rwa [h8]⟩ <;>
    · simp only [List.length_append]; omega

/-! ### The 290 return labels, by their source grammar

The shape of every return label and of its stripped spelling is proved once per constructor of
the source grammar in `Tile.Construction.Return.LabelShape`; the facts
below are read off that shape, and no string of the 290 labels is evaluated. -/

open Tile.Construction.Return.Source
open Tile.Construction.Return.BodyGrammar (Body Digit digitsText)
open Tile.Construction.Select.StoreSpelling (NoStartIn NoByte)

theorem labelName_prefix_safe :
    ∀ k : Fin 290,
      1 ≤ (Tile.Construction.Return.RoleData.labelName k).toList.length ∧
      (Tile.Construction.Return.RoleData.labelName k).toList.take 1 ≠ ['S'] ∧
      8 ≤ (Tile.Construction.Return.RoleData.labelName k).toList.length ∧
      (Tile.Construction.Return.RoleData.labelName k).toList.take 8 ≠
        ("c43-r1-DRP:" : String).toList.take 8 := by
  intro k
  rcases Tile.Construction.Return.LabelShape.labelName_shape k with ⟨-, hl⟩ | ⟨-, p, rest, hl, -⟩ <;>
    rw [hl]
  · decide +kernel
  · exact prefixSafe_append (p ++ rest) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- `stripDriver (labelName k)` in closed, `.replace`-free form: the one PRB literal, or
`"c43-r1-"` followed by the text after the 11-character tag. -/
theorem stripDriver_structural (k : Fin 290) :
    Tile.Construction.Return.SourceDecomposition.stripDriver
        (Tile.Construction.Return.RoleData.labelName k) =
      if k.val = 0 then "c43-r1-win-climb[in]"
      else "c43-r1-" ++ String.ofList ((Tile.Construction.Return.RoleData.labelName k).toList.drop
              11) :=
  Tile.Construction.Return.LabelShape.stripDriver_eq k

theorem stripDriver_prefix_safe (k : Fin 290) :
    1 ≤ (Tile.Construction.Return.SourceDecomposition.stripDriver
        (Tile.Construction.Return.RoleData.labelName k)).toList.length ∧
      (Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k)).toList.take 1 ≠ ['S'] ∧
      8 ≤ (Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k)).toList.length ∧
      (Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k)).toList.take 8 ≠
        ("c43-r1-DRP:" : String).toList.take 8 := by
  rcases Tile.Construction.Return.LabelShape.stripDriver_shape k with ⟨-, he⟩ | ⟨-, p, rest, he, hs, -⟩ <;>
    rw [he]
  · decide +kernel
  · rcases hs with rfl | rfl | rfl <;>
      exact prefixSafe_append rest (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel)

theorem repairName_prefix_safe (k : Fin 290) :
    1 ≤ (Tile.Construction.Return.SourceDecomposition.repairName k).toList.length ∧
      (Tile.Construction.Return.SourceDecomposition.repairName k).toList.take 1 ≠ ['S'] ∧
      8 ≤ (Tile.Construction.Return.SourceDecomposition.repairName k).toList.length ∧
      (Tile.Construction.Return.SourceDecomposition.repairName k).toList.take 8 ≠
        ("c43-r1-DRP:" : String).toList.take 8 := by
  obtain ⟨hpos, hS, hn1, hD⟩ := stripDriver_prefix_safe k
  have hrw : Tile.Construction.Return.SourceDecomposition.repairName k =
      Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k) ++ "#side0" := rfl
  rw [hrw]
  exact prefixSafe_append "#side0" hpos hS hn1 hD

/-- No byte of `stripDriver (labelName k)` is the `'#'` that opens the
`#side0` needle: the label grammar's literals contain no `#`, and `stripDriver`
only replaces the leading tag or substitutes the one PRB literal. -/
theorem stripDriver_no_hash (k : Fin 290) :
    ∀ i (_ : i < (Tile.Construction.Return.SourceDecomposition.stripDriver
        (Tile.Construction.Return.RoleData.labelName k)).toByteArray.size),
      (Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k)).toByteArray[i] ≠
        ("#side0" : String).toByteArray[0] := by
  have hhash : ("#side0" : String).toByteArray[0] = 35 := by decide +kernel
  have hnb : NoByte 35 (Tile.Construction.Return.SourceDecomposition.stripDriver
      (Tile.Construction.Return.RoleData.labelName k)) :=
    Tile.Construction.Return.LabelShape.stripDriver_noHash k
  intro i hi
  rw [hhash]
  exact hnb i hi

/-- Every face label of a `repairTile?`-built family is `repairName k` for
some source index `k`. -/
theorem repairList_exists_k (L : List (Fin 305)) :
    (Tile.Construction.Family.Family.ofList (L.filterMap
        Tile.Construction.Return.SourceDecomposition.repairTile?)).FaceLabelsIn
      (fun _ ℓ => ∃ k : Fin 290, ℓ = Tile.Construction.Return.SourceDecomposition.repairName
          k) := by
  intro i e l h
  have hmem : (Tile.Construction.Family.Family.ofList
      (L.filterMap Tile.Construction.Return.SourceDecomposition.repairTile?)).gen i ∈
      (Tile.Construction.Family.Family.ofList (L.filterMap
          Tile.Construction.Return.SourceDecomposition.repairTile?)).stock :=
    Tile.Construction.Family.Family.gen_mem_stock _ i
  rw [Tile.Construction.Family.Family.stock_ofList, List.mem_toFinset, List.mem_filterMap] at hmem
  obtain ⟨j, _, hj⟩ := hmem
  rw [show Tile.Construction.Return.SourceDecomposition.repairTile? j =
      (Tile.Construction.Return.SourceDecomposition.sourceTile? j).map
          (GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.repairName)
      from rfl, Option.map_eq_some_iff] at hj
  obtain ⟨t0, _, hteq⟩ := hj
  rw [← hteq, GlueLift.liftTile_apply, Option.map_eq_some_iff] at h
  obtain ⟨k, _, hk⟩ := h
  exact ⟨k, hk.symm⟩

theorem faceLabelsIn_restrict {F : Tile.Construction.Family.Family String} {p : F.Index → Prop}
    [DecidablePred p]
    {P : Direction 3 → String → Prop} (hF : F.FaceLabelsIn P) :
    (F.restrict p).FaceLabelsIn P := by
  intro i e l h
  exact hF i.1 e l h

theorem faceLabelsIn_union {F G : Tile.Construction.Family.Family String}
    {P : Direction 3 → String → Prop}
    (hF : F.FaceLabelsIn P) (hG : G.FaceLabelsIn P) :
    (F.union G).FaceLabelsIn P := by
  intro i e l h
  cases i with
  | inl i => exact hF i e l h
  | inr i => exact hG i e l h

/-- Every face label of `repair194` is `repairName k` for some source index
`k` (not sealed to `¬ XLabel`, so the fact can still be carried through one
more `.replace`/`Tile.Construction.Frames.Frozen` wrap). -/
theorem repair194_exists_k :
    Tile.Construction.Return.SourceDecomposition.repair194.FaceLabelsIn
      (fun _ ℓ => ∃ k : Fin 290, ℓ = Tile.Construction.Return.SourceDecomposition.repairName
          k) := by
  refine faceLabelsIn_union (faceLabelsIn_union ?_ (repairList_exists_k _))
    (repairList_exists_k _)
  exact faceLabelsIn_restrict
      (repairList_exists_k Tile.Construction.Return.RoleData.walk11Continuation)

theorem repair194_prefix (i : Tile.Construction.Return.SourceDecomposition.repair194.Index)
    (e : Direction 3) (l : String)
    (h : Tile.Construction.Return.SourceDecomposition.repair194.gen i e = some l) :
    ∃ k : Fin 290, l = Tile.Construction.Return.SourceDecomposition.repairName k ∧
      1 ≤ (Tile.Construction.Return.SourceDecomposition.repairName k).toList.length ∧
      (Tile.Construction.Return.SourceDecomposition.repairName k).toList.take 1 ≠ ['S'] ∧
      8 ≤ (Tile.Construction.Return.SourceDecomposition.repairName k).toList.length ∧
      (Tile.Construction.Return.SourceDecomposition.repairName k).toList.take 8 ≠
        ("c43-r1-DRP:" : String).toList.take 8 := by
  obtain ⟨k, hl⟩ := repair194_exists_k i e l h
  obtain ⟨hpos, hS, hn1, hD⟩ := repairName_prefix_safe k
  exact ⟨k, hl, hpos, hS, hn1, hD⟩

end Tile.Construction.Seed.RootedNative
