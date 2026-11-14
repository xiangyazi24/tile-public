/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5SeedRootedNative
public import Tile.Section4.U4.R5LabelOwnershipR1Gates
public import Tile.Section4.U4.R5LabelOwnershipCBP
public import Tile.Section4.U4.CDprimeSourceSpell
public import Tile.Section4.U4.CDprimeString
public import Tile.Section4.U4.LegStructuralSource
public import Tile.Section4.U4.R5LabelOwnershipR1Q6D
public import Tile.Section4.U4.R5LabelOwnershipR1Q6EStitch
public import Tile.Section4.U4.R5LabelOwnershipRace55
public import Tile.Section4.U4.FamilyOriginE
public import Tile.Section4.U4.FupString
public import Tile.Section4.U4.Race55SourcePorts
public import Tile.Section4.U4.ReturnStructural
public import Tile.Section4.U4.ReturnRoleData
public import Tile.Section4.U4.ReturnSideStructural
public import Tile.Section4.U4.FanString
public import Tile.Section4.U4.FanStructuralSpelling
public import Tile.Section4.U4.R5P5StringReplacePrefix
public import Tile.Section4.U4.StringReplaceCertificate
public import Tile.Section4.Round3.R5StarReplaceChunks
public import Tile.Section4.U4.ReturnLabelShape
-- import Tile.Section4.U4.Z10BString
-- import Tile.Section4.U4.Z10BLabelData
-- import Tile.Section4.U4.Z10BLabelCert
public import Tile.Section4.U4.Q6InventoryRepair
public import Tile.Section4.Round3.Q6StructuralStitch

@[expose] public section


/-!
# The foreign label census: one structural exclusion per installed family

Target: `ForeignLabelCensus` (`Tile/Section4/Round3/R5SeedRootedNative.lean`), the
remaining premise of `seed_rooted` on the native R5 data (BOARD P13/P15, I2 item 2).
For each of the 19 installed family constructors other than `.seed` and `.drp _`
(frames and sides included), no generator face carries a `SEED:d` label or a
`c43-r1-DRP:`-prefixed label.

The one argument behind every family below is a **prefix separation**: a face
label is pinned to a fixed literal namespace stem (read off the source
generator, never off stock), and that stem is checked once, by `decide`, against
the two excluded namespaces. No `decide`, `sorry`, `axiom` or `native_decide`
inspects a stock Finset or a generated label table; the generated
dictionary that does occur here (`FamilyOriginE`'s pinned codebook) is excluded
by a construction-level fact, never by scanning the table. (`.z10b` does not
route through the generated `Z10BLabelData` at all.)

Status (as checked, across the three census files): all 19 non-`.seed`/`.drp`
family constructors are closed.
- This file: 14 constructors, `.bgate`, `.bgateSide`, `.cdprime`, `.leg`,
  `.q6d`, `.q6eStitch`, `.race55`, `.originGate`, `.originSeal`,
  `.originProbeRace`, `.originRetCd`, `.fup`, `.ret`, `.retSide`, and `.cbp`'s
  `FamilySelectKeyedRouteStructural.baseAllows` branch (`cbp_base_foreign`) —
  each via `not_XLabel_of_prefix`/`not_XLabel_of_literal` instantiated with a
  literal stem read off the source generator (never off stock).
  `.ret`/`.retSide` additionally put `stripDriver`'s `.replace` call into
  closed, `.replace`-free form (`stripDriver_structural`).
- `R5ForeignLabelCensusHard.lean`: `.fan` (`fan_foreign`) and `.f`
  (`f_foreign`, five frame-zero components TRV/DELAY/LFT/TDM/TDN plus the
  TDN.12 runtime image) unconditionally, via the exact `String.replace` lemmas
  `replace_keep`/`replace_hit` and separating stems (`Stem`); `.cbp`
  (`cbp_foreign`) conditional on `CBPCodebookNamespaced` and `.q6e`
  (`q6e_foreign`) conditional on `Q6ECodebookStem`, each a statement about a
  generated codebook only.
- `R5ForeignLabelCensusZ10B.lean`: `.z10b` (`z10b_foreign`) unconditionally,
  through per-component spelling lemmas for the seed block, both DROP7 writers
  and the six core components of `Z10BStructural.base` (none of which route
  through `Z10BLabelData`); and the assembly
  `foreignLabelCensus_native (hcbp) (hq6e) : ForeignLabelCensus` with
  `seedRooted_native'` (BOARD I2 field 5 from the two codebook facts and
  `LaunchOnGate`).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5SeedRootedNative

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.U4.R5Inventory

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

/-- A literal stem followed by arbitrary content is not a `SEED:` bond,
provided the stem's own first character is not `'S'`. -/
theorem not_seedLabel_of_prefix {ℓ pfx rest : String} (hℓ : ℓ = pfx ++ rest)
    (hpos : 1 ≤ pfx.toList.length) (hS : pfx.toList.take 1 ≠ ['S']) :
    ¬ seedLabel ℓ := by
  intro hs
  apply hS
  have h1 : ℓ.toList.take 1 = pfx.toList.take 1 := by
    rw [hℓ, String.toList_append, List.take_append_of_le_length hpos]
  rw [← h1]
  exact seedLabel_head ℓ hs

/-- A literal stem followed by arbitrary content is not `c43-r1-DRP:`-prefixed,
provided the stem's first `n` characters already differ from `c43-r1-DRP:`'s,
for some `n` within both lengths. -/
theorem not_drpLabel_of_prefix {ℓ pfx rest : String} (hℓ : ℓ = pfx ++ rest)
    (n : Nat) (hn1 : n ≤ pfx.toList.length)
    (hn2 : n ≤ ("c43-r1-DRP:" : String).toList.length)
    (hD : pfx.toList.take n ≠ ("c43-r1-DRP:" : String).toList.take n) :
    ¬ drpLabel ℓ := by
  rintro ⟨out, hout⟩
  apply hD
  have h1 : ℓ.toList.take n = pfx.toList.take n := by
    rw [hℓ, String.toList_append, List.take_append_of_le_length hn1]
  have h2 : ℓ.toList.take n = ("c43-r1-DRP:" : String).toList.take n := by
    rw [hout, String.toList_append, List.take_append_of_le_length hn2]
  rw [← h1, h2]

/-- **Prefix separation.** A label built from a fixed literal stem is foreign
(neither a `SEED:` bond nor `c43-r1-DRP:`-prefixed), given that the stem's
first character is not `'S'` and its first `n` characters differ from
`c43-r1-DRP:`'s, for some shared `n`. This is the one argument instantiated,
with a different literal stem and `n`, for every family below. -/
theorem not_XLabel_of_prefix {ℓ pfx rest : String} (hℓ : ℓ = pfx ++ rest)
    (hpos : 1 ≤ pfx.toList.length) (hS : pfx.toList.take 1 ≠ ['S'])
    (n : Nat) (hn1 : n ≤ pfx.toList.length)
    (hn2 : n ≤ ("c43-r1-DRP:" : String).toList.length)
    (hD : pfx.toList.take n ≠ ("c43-r1-DRP:" : String).toList.take n) :
    ¬ XLabel ℓ := by
  rintro (hs | hd)
  · exact not_seedLabel_of_prefix hℓ hpos hS hs
  · exact not_drpLabel_of_prefix hℓ n hn1 hn2 hD hd

/-- `not_XLabel_of_prefix` specialized to a fully literal label (`rest = ""`),
for families whose face values are concrete strings with no installed
variable content. -/
theorem not_XLabel_of_literal {ℓ : String}
    (hpos : 1 ≤ ℓ.toList.length) (hS : ℓ.toList.take 1 ≠ ['S'])
    (n : Nat) (hn1 : n ≤ ℓ.toList.length)
    (hn2 : n ≤ ("c43-r1-DRP:" : String).toList.length)
    (hD : ℓ.toList.take n ≠ ("c43-r1-DRP:" : String).toList.take n) :
    ¬ XLabel ℓ :=
  not_XLabel_of_prefix (ℓ := ℓ) (pfx := ℓ) (rest := "") (by rw [String.append_empty])
    hpos hS n hn1 hn2 hD

/-! ## `BGATE` (`.bgate`) and `BGATE_SIDE` (`.bgateSide`)

Every generator face is the source RET input key or the frame-selected BF
launch, both read off `Tile/Section4/U4/R5LabelOwnershipR1Gates.lean`'s
already-proved registry obligations (`installed_sound`, `installed_side_sound`). -/

theorem bgate_foreign (j : Fin 4) :
    (r5Inventory.family (.bgate j)).FaceLabelsIn (fun _ ℓ => ¬ XLabel ℓ) := by
  intro i e l h
  rcases R5LabelOwnershipR1Gates.installed_sound j i e l h with hl | hl
  · refine not_XLabel_of_prefix (pfx := "c43-r1-RET:ret[D,gate]") hl
      (by decide) (by decide) 8 (by decide) (by decide) (by decide)
  · have hl' : l = "c43-r1-BF" ++
        (toString (FrozenBgateFrames.bfIndex j) ++
          (":north[north17[base,lo[e,e:kH.sel,3]]]" ++
            FrozenFrames.suffix j)) := by
      rw [hl]; simp [FrozenFrames.label, FrozenBgateFrames.bfLaunch, String.append_assoc]
    exact not_XLabel_of_prefix hl' (by decide) (by decide) 8 (by decide) (by decide) (by decide)

theorem bgateSide_foreign (side outer : Fin 4) :
    (r5Inventory.family (.bgateSide side outer)).FaceLabelsIn (fun _ ℓ => ¬ XLabel ℓ) := by
  intro i e l h
  rcases R5LabelOwnershipR1Gates.installed_side_sound side outer i e l h with ⟨_, hl⟩ | ⟨_, hl⟩
  · have hsplit : "c43-r1-ret[D,gate]#side" = "c43-r1-r" ++ "et[D,gate]#side" := by decide
    have hl' : l = "c43-r1-r" ++
        ("et[D,gate]#side" ++ toString side.val ++ FrozenFrames.suffix outer) := by
      rw [hl]
      unfold FrozenBgateSideFrames.inputLabel FrozenFrames.label
      rw [hsplit]
      simp only [String.append_assoc]
    exact not_XLabel_of_prefix hl' (by decide) (by decide) 8 (by decide) (by decide) (by decide)
  · rcases hl with hl | hl
    · refine not_XLabel_of_prefix (pfx := "c43-r1-RET:ret[D,gate]") hl
        (by decide) (by decide) 8 (by decide) (by decide) (by decide)
    · have hl' : l = "c43-r1-BF" ++
          (toString (FrozenBgateFrames.bfIndex (FrozenBgateSideFrames.totalFrame side outer)) ++
            (":north[north17[base,lo[e,e:kH.sel,3]]]" ++
              FrozenFrames.suffix (FrozenBgateSideFrames.totalFrame side outer))) := by
        rw [hl]; simp [FrozenFrames.label, FrozenBgateFrames.bfLaunch, String.append_assoc]
      exact not_XLabel_of_prefix hl' (by decide) (by decide) 8 (by decide) (by decide) (by decide)

/-! ## `CDPRIME` (`.cdprime`)

Every frame-zero face is `SourceSpell.pfx "RET" base` for a rooted `base`
(`CDprimeSourceSpell.spell`), which always reduces to `"c43-r1-RET:" ++
(base with its own "c43-r1-" stripped)`; every physical frame then adds the
frame suffix (`CDprimeString.family`, `FrozenFrames.label`). -/

/-- `rlab` always renders in the restart namespace: it is `lab` applied to
`"c43-r1-" ++ family`, so its value is literally `"c43-r1-"` followed by the
rest of the render, for every family name and argument list. -/
theorem rlab_prefix (fam : String) (args : List String) :
    SourceSpell.rlab fam args =
      "c43-r1-" ++ (fam ++ ("[" ++ (String.intercalate "," args ++ "]"))) := by
  simp only [SourceSpell.rlab, SourceSpell.lab, String.append_assoc]

/-- `SourceSpell.pfx driver` applied to a value that already carries the
restart root renders `"c43-r1-" ++ driver ++ ":"` followed by that value's own
tail, read off the literal 7-character length of `"c43-r1-"`. -/
theorem pfx_of_append (driver tail : String) :
    SourceSpell.pfx driver ("c43-r1-" ++ tail) = "c43-r1-" ++ driver ++ ":" ++ tail := by
  have hstarts : ("c43-r1-" ++ tail).startsWith "c43-r1-" = true := by
    simp [String.startsWith_string_iff]
  unfold SourceSpell.pfx
  rw [if_pos hstarts, String.toList_append]
  have h7 : ("c43-r1-" : String).toList.length = 7 := by decide
  rw [List.drop_left' h7, String.ofList_toList]

/-- Every frame-zero CDPRIME face spells `"c43-r1-RET:" ++ rest` for some
`rest`: `SourceSpell.pfx "RET" base` strips `base`'s own `"c43-r1-"` and
replaces it, and every CDPRIME base (a `walker.chain`/`rlab` render) carries
that root. -/
theorem cdprime_base_prefix (p : CDprimeStructural.Port) :
    ∃ rest, CDprimeSourceSpell.spell p = "c43-r1-RET:" ++ rest := by
  have hconv : ∀ rest : String, "c43-r1-" ++ "RET" ++ ":" ++ rest = "c43-r1-RET:" ++ rest := by
    intro rest; congr 1
  have hmain : ∀ (fam : String) (args : List String),
      SourceSpell.pfx "RET" (SourceSpell.rlab fam args) =
        "c43-r1-RET:" ++ (fam ++ ("[" ++ (String.intercalate "," args ++ "]"))) := by
    intro fam args
    rw [rlab_prefix, pfx_of_append, hconv]
  cases p with
  | konn => exact ⟨_, hmain "ret" ["konn"]⟩
  | cEdge i => exact ⟨_, hmain "ret" [SourceSpell.ChainFamily.c.tupleText, toString i.val]⟩
  | dEntry => exact ⟨_, hmain "ret" ["D", "entry"]⟩
  | dCont => exact ⟨_, hmain "ret" ["D", "cont"]⟩
  | dStop => exact ⟨_, hmain "ret" ["D", "stop"]⟩
  | contEdge i => exact ⟨_, hmain "ret" [SourceSpell.ChainFamily.dcont.tupleText, toString i.val]⟩
  | dGate => exact ⟨_, hmain "ret" ["D", "gate"]⟩

theorem cdprime_foreign (j : Fin 4) :
    (r5Inventory.family (.cdprime j)).FaceLabelsIn (fun _ ℓ => ¬ XLabel ℓ) := by
  intro i e l h
  change FrozenFrames.tile j (CDprimeString.base.gen i) e = some l at h
  rw [FrozenFrames.tile_apply] at h
  cases hs : CDprimeString.base.gen i
      ((FrameAction.dirPerm (Tile.Section4.Round3.QT.rhoPow j.val)).symm e) with
  | none => simp [hs] at h
  | some s =>
    have hl : FrozenFrames.label j s = l := by simpa [hs] using h
    change CDprimeSourceSpell.stringFamily.gen i _ = some s at hs
    obtain ⟨p, _, hp⟩ := CDprimeSourceSpell.stringFamily_faceLabelsIn i _ s hs
    obtain ⟨rest, hrest⟩ := cdprime_base_prefix p
    have hl' : l = "c43-r1-RET:" ++ (rest ++ FrozenFrames.suffix j) := by
      rw [← hl, FrozenFrames.label, ← hp, hrest, String.append_assoc]
    exact not_XLabel_of_prefix hl' (by decide) (by decide) 8 (by decide) (by decide) (by decide)

/-! ## `LEG` (`.leg`)

`FamiliesSmall.legFamily` is `Family.ofList FamiliesSmall.legKeys`, a fixed
74-entry literal table (the v7f census keys); every entry's every face is
already a literal `"c43-word-..."` string, checked directly off that short
literal table (never off stock). -/

theorem legKeys_prefix : ∀ t ∈ FamiliesSmall.legKeys, ∀ (e : Direction 3) (l : String),
    t e = some l → l.toList.take 9 = ("c43-word-" : String).toList := by decide

/-- Every generator face of `FamiliesSmall.legFamily` spells `"c43-word-" ++ rest`. -/
theorem legFamily_prefix (i : FamiliesSmall.legFamily.Index) (e : Direction 3) (l : String)
    (h : FamiliesSmall.legFamily.gen i e = some l) : ∃ rest, l = "c43-word-" ++ rest := by
  have hmem : FamiliesSmall.legFamily.gen i ∈ FamiliesSmall.legFamily.stock :=
    Family.gen_mem_stock _ i
  have hmem2 : FamiliesSmall.legFamily.gen i ∈ FamiliesSmall.legKeys := by
    unfold FamiliesSmall.legFamily at hmem
    rwa [Family.stock_ofList, List.mem_toFinset] at hmem
  have htake := legKeys_prefix _ hmem2 e l h
  refine ⟨String.ofList (l.toList.drop 9), ?_⟩
  calc l = String.ofList l.toList := (String.ofList_toList).symm
    _ = String.ofList (l.toList.take 9 ++ l.toList.drop 9) := by rw [List.take_append_drop]
    _ = String.ofList (l.toList.take 9) ++ String.ofList (l.toList.drop 9) := String.ofList_append
    _ = "c43-word-" ++ String.ofList (l.toList.drop 9) := by rw [htake, String.ofList_toList]

theorem leg_foreign (j : Fin 4) :
    (r5Inventory.family (.leg j)).FaceLabelsIn (fun _ ℓ => ¬ XLabel ℓ) := by
  change (if j.val = 0 then FamiliesSmall.legFamily
    else FrozenFrameFamilies.frame .leg j).FaceLabelsIn (fun _ ℓ => ¬ XLabel ℓ)
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst j
    show FamiliesSmall.legFamily.FaceLabelsIn (fun _ ℓ => ¬ XLabel ℓ)
    intro i e l h
    obtain ⟨rest, hrest⟩ := legFamily_prefix i e l h
    exact not_XLabel_of_prefix hrest (by decide) (by decide) 5 (by decide) (by decide) (by decide)
  · rw [if_neg hj]
    intro i e l h
    change FrozenFrames.tile j (FamiliesSmall.legFamily.gen i) e = some l at h
    rw [FrozenFrames.tile_apply] at h
    cases hs : FamiliesSmall.legFamily.gen i
        ((FrameAction.dirPerm (Tile.Section4.Round3.QT.rhoPow j.val)).symm e) with
    | none => simp [hs] at h
    | some s =>
      have hl : FrozenFrames.label j s = l := by simpa [hs] using h
      obtain ⟨rest, hrest⟩ := legFamily_prefix i _ s hs
      have hl' : l = "c43-word-" ++ (rest ++ FrozenFrames.suffix j) := by
        rw [← hl, FrozenFrames.label, hrest, String.append_assoc]
      exact not_XLabel_of_prefix hl' (by decide) (by decide) 5 (by decide) (by decide) (by decide)

/-! ## `Q6D` (`.q6d`)

Every face is a framed `north17` HEAD landing key
(`R5LabelOwnershipR1Q6D.q6d_installed_sound`), and every `labelSpell (.north _)`
renders through `northBase`, i.e. starts with `"c43-r1-north["`. -/

theorem q6d_foreign (j : Fin 4) :
    (r5Inventory.family (.q6d j)).FaceLabelsIn (fun _ ℓ => ¬ XLabel ℓ) := by
  intro i e l h
  obtain ⟨s, hs, hl⟩ := R5LabelOwnershipR1Q6D.q6d_installed_sound j i e l h
  obtain ⟨p, hp⟩ := hs
  rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · let rawLn : String := "ln[" ++
        Tile.Section4.Round3.Q6StructuralSpelling.paritySpell p ++ "," ++
        Tile.Section4.Round3.Q6StructuralSpelling.stateSpell p
          Tile.Section4.Round3.Q6StructuralState.State.head ++ "," ++ Nat.repr 0 ++ "]"
    have hl' : l = "c43-r1-north[north17[base," ++
        (rawLn ++ "]]" ++ FrozenFrames.suffix j) := by
      rw [hl, FrozenFrames.label]
      dsimp only [Tile.Section4.Round3.Q6StructuralSpelling.labelSpell,
        Tile.Section4.Round3.Q6StructuralSpelling.northPortSpell,
        Tile.Section4.Round3.Q6StructuralSpelling.northBase, rawLn]
      simp only [String.append_assoc, Nat.toString_eq_repr, Fin.val_zero]
    exact not_XLabel_of_prefix hl' (by decide) (by decide) 8 (by decide) (by decide) (by decide)
  · let rawLo : String := "lo[" ++
        Tile.Section4.Round3.Q6StructuralSpelling.paritySpell p ++ "," ++
        Tile.Section4.Round3.Q6StructuralSpelling.stateSpell p
          Tile.Section4.Round3.Q6StructuralState.State.head ++ "," ++ Nat.repr 3 ++ "]"
    have hl' : l = "c43-r1-north[north17[base," ++
        (rawLo ++ "]]" ++ FrozenFrames.suffix j) := by
      rw [hl, FrozenFrames.label]
      dsimp only [Tile.Section4.Round3.Q6StructuralSpelling.labelSpell,
        Tile.Section4.Round3.Q6StructuralSpelling.northPortSpell,
        Tile.Section4.Round3.Q6StructuralSpelling.northBase, rawLo]
      simp only [String.append_assoc, Nat.toString_eq_repr]
    exact not_XLabel_of_prefix hl' (by decide) (by decide) 8 (by decide) (by decide) (by decide)

/-! ## `Q6ESTITCH` (`.q6eStitch`)

Every splice face is a reset path, fork, periodic-return, or cap-reentry
label (`R5LabelOwnershipR1Q6EStitch.installed_sound`). Every one of those
four source constructors spells either in the raw `"c43-r1-r"` (`reset-*`)
namespace or inside `Q6StructuralStitch.namespaceReset`/the direct `Q6SER`,
`Q6RET` and `Q6SEAL` wrappers, i.e. `"c43-r1-Q"`. -/

open Tile.Section4.Round3 Q6StructuralStitch in
theorem q6eStitch_source_prefix (e : Direction 3) (l : String)
    (h : R5LabelOwnershipR1Q6EStitch.sourceAllows e l) :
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
    unfold Q6StructuralStitch.edge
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

theorem q6eStitch_foreign (j : Fin 4) :
    (r5Inventory.family (.q6eStitch j)).FaceLabelsIn (fun _ ℓ => ¬ XLabel ℓ) := by
  intro i e l h
  obtain ⟨s, hs, hl⟩ := R5LabelOwnershipR1Q6EStitch.installed_sound j i e l h
  rcases q6eStitch_source_prefix _ s hs with ⟨rest, hrest⟩ | ⟨rest, hrest⟩
  · have hl' : l = "c43-r1-r" ++ (rest ++ FrozenFrames.suffix j) := by
      rw [hl, FrozenFrames.label, hrest, String.append_assoc]
    exact not_XLabel_of_prefix hl' (by decide) (by decide) 8 (by decide) (by decide) (by decide)
  · have hl' : l = "c43-r1-Q" ++ (rest ++ FrozenFrames.suffix j) := by
      rw [hl, FrozenFrames.label, hrest, String.append_assoc]
    exact not_XLabel_of_prefix hl' (by decide) (by decide) 8 (by decide) (by decide) (by decide)

/-! ## `RACE55` (`.race55`)

Every face is a side-tagged source-role spelling
(`R5LabelOwnershipRace55.installed_sound`), and every `baseSpell` is a
`SourceSpell.rlab`/`chain` render, hence `"c43-r1-" ++ fam ++ "[" ++ ⋯`. -/

theorem race55_base_prefix (b : Race55Source.BaseLabel) :
    (∃ rest, Race55Source.baseSpell b = "c43-r1-" ++ "guide-fork" ++ "[" ++ rest) ∨
    (∃ rest, Race55Source.baseSpell b = "c43-r1-" ++ "reset-start" ++ "[" ++ rest) ∨
    (∃ rest, Race55Source.baseSpell b = "c43-r1-" ++ "north" ++ "[" ++ rest) ∨
    (∃ rest, Race55Source.baseSpell b = "c43-r1-" ++ "edge" ++ "[" ++ rest) ∨
    (∃ rest, Race55Source.baseSpell b = "c43-r1-" ++ "R5-centre-port" ++ "[" ++ rest) ∨
    (∃ rest, Race55Source.baseSpell b = "c43-r1-" ++ "win-climb" ++ "[" ++ rest) ∨
    (∃ rest, Race55Source.baseSpell b = "c43-r1-" ++ "ret" ++ "[" ++ rest) := by
  have hrlab : ∀ (fam : String) (args : List String),
      SourceSpell.rlab fam args =
        "c43-r1-" ++ fam ++ "[" ++ (String.intercalate "," args ++ "]") := by
    intro fam args
    simp [SourceSpell.rlab, SourceSpell.lab, String.append_assoc]
  cases b with
  | guideFork p => exact Or.inl ⟨_, by simp only [Race55Source.baseSpell]; exact hrlab _ _⟩
  | resetTerminal p => exact Or.inr (Or.inl ⟨_, by simp only [Race55Source.baseSpell]; exact hrlab _ _⟩)
  | launchNorth p => exact Or.inr (Or.inr (Or.inl ⟨_, by simp only [Race55Source.baseSpell]; exact hrlab _ _⟩))
  | apexEdge p k => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, by
      simp only [Race55Source.baseSpell]; exact hrlab _ _⟩)))
  | centre => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, by
      simp only [Race55Source.baseSpell]; exact hrlab _ _⟩))))
  | climb => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, by
      simp only [Race55Source.baseSpell]; exact hrlab _ _⟩)))))
  | startEdge k => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, by
      simp only [Race55Source.baseSpell, SourceSpell.chain]; exact hrlab _ _⟩)))))
  | aEntry => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, by
      simp only [Race55Source.baseSpell]; exact hrlab _ _⟩)))))
  | ainEdge0 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, by
      simp only [Race55Source.baseSpell, SourceSpell.chain]; exact hrlab _ _⟩)))))

theorem race55_foreign (j : Fin 4) :
    (r5Inventory.family (.race55 j)).FaceLabelsIn (fun _ ℓ => ¬ XLabel ℓ) := by
  intro i e l h
  obtain ⟨g, _, hl⟩ := R5LabelOwnershipRace55.installed_sound j i e l h
  have hl0 : l = Race55Source.baseSpell g.2 ++
      ("#side" ++ toString g.1.val ++ FrozenFrames.suffix j) := by
    rw [← hl, Race55Source.spell, SourceSpell.side, SourceSpell.suffix, FrozenFrames.label,
      String.append_assoc]
  rcases race55_base_prefix g.2 with ⟨rest, hrest⟩ | ⟨rest, hrest⟩ | ⟨rest, hrest⟩ |
      ⟨rest, hrest⟩ | ⟨rest, hrest⟩ | ⟨rest, hrest⟩ | ⟨rest, hrest⟩
  · have hl' : l = "c43-r1-" ++ "guide-fork" ++ "[" ++
        (rest ++ ("#side" ++ toString g.1.val ++ FrozenFrames.suffix j)) := by
      rw [hl0, hrest, String.append_assoc]
    exact not_XLabel_of_prefix hl' (by decide) (by decide) 8 (by decide) (by decide) (by decide)
  · have hl' : l = "c43-r1-" ++ "reset-start" ++ "[" ++
        (rest ++ ("#side" ++ toString g.1.val ++ FrozenFrames.suffix j)) := by
      rw [hl0, hrest, String.append_assoc]
    exact not_XLabel_of_prefix hl' (by decide) (by decide) 8 (by decide) (by decide) (by decide)
  · have hl' : l = "c43-r1-" ++ "north" ++ "[" ++
        (rest ++ ("#side" ++ toString g.1.val ++ FrozenFrames.suffix j)) := by
      rw [hl0, hrest, String.append_assoc]
    exact not_XLabel_of_prefix hl' (by decide) (by decide) 8 (by decide) (by decide) (by decide)
  · have hl' : l = "c43-r1-" ++ "edge" ++ "[" ++
        (rest ++ ("#side" ++ toString g.1.val ++ FrozenFrames.suffix j)) := by
      rw [hl0, hrest, String.append_assoc]
    exact not_XLabel_of_prefix hl' (by decide) (by decide) 8 (by decide) (by decide) (by decide)
  · have hl' : l = "c43-r1-" ++ "R5-centre-port" ++ "[" ++
        (rest ++ ("#side" ++ toString g.1.val ++ FrozenFrames.suffix j)) := by
      rw [hl0, hrest, String.append_assoc]
    exact not_XLabel_of_prefix hl' (by decide) (by decide) 8 (by decide) (by decide) (by decide)
  · have hl' : l = "c43-r1-" ++ "win-climb" ++ "[" ++
        (rest ++ ("#side" ++ toString g.1.val ++ FrozenFrames.suffix j)) := by
      rw [hl0, hrest, String.append_assoc]
    exact not_XLabel_of_prefix hl' (by decide) (by decide) 8 (by decide) (by decide) (by decide)
  · have hl' : l = "c43-r1-" ++ "ret" ++ "[" ++
        (rest ++ ("#side" ++ toString g.1.val ++ FrozenFrames.suffix j)) := by
      rw [hl0, hrest, String.append_assoc]
    exact not_XLabel_of_prefix hl' (by decide) (by decide) 8 (by decide) (by decide) (by decide)

/-! ## `ORIGIN_E_GATE` (`.originGate`) and `ORIGIN_E_SEAL` (`.originSeal`)

Both are literal one- or four-entry tables (`FamilyOriginE.gate`/`sealFamily`,
`Family.ofList`), read directly off the two literal pin tiles `gateTile`/
`seal0` -- never off stock. `gateTile`'s four frames are already-rotated
literals; `seal0`'s rotation only adds the frame suffix. -/

theorem originGate_foreign (j : Fin 4) :
    (r5Inventory.family (.originGate j)).FaceLabelsIn (fun _ ℓ => ¬ XLabel ℓ) := by
  change (FamilyOriginE.gate j).FaceLabelsIn (fun _ ℓ => ¬ XLabel ℓ)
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
       exact not_XLabel_of_literal (by decide) (by decide) 11 (by decide) (by decide) (by decide))

theorem originSeal_foreign (j : Fin 4) :
    (r5Inventory.family (.originSeal j)).FaceLabelsIn (fun _ ℓ => ¬ XLabel ℓ) := by
  change (FamilyOriginE.sealFamily j).FaceLabelsIn (fun _ ℓ => ¬ XLabel ℓ)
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
  obtain ⟨s, hs, hl⟩ := h
  simp only [FamilyOriginE.seal0, FamilyOriginE.mk] at hs
  split_ifs at hs <;> simp only [reduceCtorEq, Option.some.injEq] at hs <;> subst hs
  · have hl' : l = "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL,head,5]]" ++
        (if j.val = 0 then "" else "@F" ++ toString j.val) := by
      rw [← hl]; unfold FamilyOriginE.frameLabel; split_ifs <;>
        first | rfl | exact String.append_assoc _ _ _
    exact not_XLabel_of_prefix hl' (by decide) (by decide) 10 (by decide) (by decide) (by decide)
  · have hl' : l = "WRITER_ORIGIN_E:c43-r1-north[north17[base,lo[o,o:kPROBE6.HEAD,3]]]" ++
        (if j.val = 0 then "" else "@F" ++ toString j.val) := by
      rw [← hl]; unfold FamilyOriginE.frameLabel; split_ifs <;>
        first | rfl | exact String.append_assoc _ _ _
    exact not_XLabel_of_prefix hl' (by decide) (by decide) 1 (by decide) (by decide) (by decide)

/-! ## `ORIGIN_E_PROBE_RACE` (`.originProbeRace`) and `ORIGIN_E_RET_CD` (`.originRetCd`)

Both route every native (pinned, 17,842- and 195-entry) label through
`FamilyOriginE.tag`, which prepends the fixed literal `"WRITER_ORIGIN_E:"`
unconditionally; the frame action only appends a suffix afterward. No pinned
label content is ever inspected: `nativeFamily`/`probeRace`/`retCd` are
`@[irreducible]`, so the identification goes through their own provided
equation lemmas, never through unfolding. -/

theorem originProbeRace_foreign (j : Fin 4) :
    (r5Inventory.family (.originProbeRace j)).FaceLabelsIn (fun _ ℓ => ¬ XLabel ℓ) := by
  change (FamilyOriginE.probeRace j).FaceLabelsIn (fun _ ℓ => ¬ XLabel ℓ)
  rw [FamilyOriginE.probeRace_eq]
  intro i e l h
  simp only [Family.map, Function.comp_apply] at h
  unfold FamilyOriginE.rotate at h
  change Option.map (FamilyOriginE.frameLabel j)
    ((FamilyOriginE.taggedFamily.gen i)
      ((FrameAction.dirPerm (Tile.Section4.Round3.QT.rhoPow j.val)).symm e)) = some l at h
  obtain ⟨s, hs, hl⟩ := Option.map_eq_some_iff.mp h
  change Option.map FamilyOriginE.tag
    (FamilyOriginE.nativeFamily.gen i
      ((FrameAction.dirPerm (Tile.Section4.Round3.QT.rhoPow j.val)).symm e)) = some s at hs
  obtain ⟨s0, _, hs0⟩ := Option.map_eq_some_iff.mp hs
  have hl' : l = "WRITER_ORIGIN_E:" ++ (s0 ++ (if j.val = 0 then "" else "@F" ++ toString j.val)) := by
    rw [← hl, ← hs0]
    unfold FamilyOriginE.tag FamilyOriginE.frameLabel
    split_ifs <;> first | rfl | exact String.append_assoc | simp
  exact not_XLabel_of_prefix hl' (by decide) (by decide) 1 (by decide) (by decide) (by decide)

theorem originRetCd_foreign (j : Fin 4) :
    (r5Inventory.family (.originRetCd j)).FaceLabelsIn (fun _ ℓ => ¬ XLabel ℓ) := by
  change (FamilyOriginE.retCd j).FaceLabelsIn (fun _ ℓ => ¬ XLabel ℓ)
  rw [FamilyOriginE.retCd_eq]
  intro i e l h
  simp only [Family.map, Function.comp_apply] at h
  unfold FamilyOriginE.rotate at h
  change Option.map (FamilyOriginE.frameLabel j)
    (((FamilyOriginERetCDData.nativeFamily.map (GlueLift.liftTile FamilyOriginE.tag)).gen i)
      ((FrameAction.dirPerm (Tile.Section4.Round3.QT.rhoPow j.val)).symm e)) = some l at h
  obtain ⟨s, hs, hl⟩ := Option.map_eq_some_iff.mp h
  change Option.map FamilyOriginE.tag
    (FamilyOriginERetCDData.nativeFamily.gen i
      ((FrameAction.dirPerm (Tile.Section4.Round3.QT.rhoPow j.val)).symm e)) = some s at hs
  obtain ⟨s0, _, hs0⟩ := Option.map_eq_some_iff.mp hs
  have hl' : l = "WRITER_ORIGIN_E:" ++ (s0 ++ (if j.val = 0 then "" else "@F" ++ toString j.val)) := by
    rw [← hl, ← hs0]
    unfold FamilyOriginE.tag FamilyOriginE.frameLabel
    split_ifs <;> first | rfl | exact String.append_assoc | simp
  exact not_XLabel_of_prefix hl' (by decide) (by decide) 1 (by decide) (by decide) (by decide)

#print axioms bgate_foreign
#print axioms bgateSide_foreign
#print axioms cdprime_foreign
#print axioms leg_foreign
#print axioms q6d_foreign
#print axioms q6eStitch_foreign
#print axioms race55_foreign
#print axioms originGate_foreign
#print axioms originSeal_foreign
#print axioms originProbeRace_foreign
#print axioms originRetCd_foreign

/-! ## `FUP` (`.fup`)

Every generated code (the dictionary `FupSpellingData.tailName`, 7888 entries)
is wrapped by `fupPrefix`/`fanPrefix`, which always prepend the literal
`"c43-r1-F"` (from `"FUP"` or `"FAN"`) regardless of the dictionary's own
content; the two FAN handoff codes are two fixed exceptional indices, not a
separate scan. -/

theorem fup_labelName_prefix (side : Fin 4) (k : Fin 7888) :
    ∃ rest, FupString.labelName side k = "c43-r1-F" ++ rest := by
  have hFUP : "c43-r1-FUP" = "c43-r1-F" ++ "UP" := by decide
  have hFAN : "c43-r1-FAN" = "c43-r1-F" ++ "AN" := by decide
  unfold FupString.labelName
  split_ifs
  · refine ⟨"AN" ++ FupString.sideText side ++ ":" ++ "north[north17[base,lo[e,e:kFAN" ++
      FupString.sideText side ++ ".14,3]]]", ?_⟩
    unfold FupString.fanEven FupString.fanPrefix
    rw [hFAN]; simp only [String.append_assoc]
  · refine ⟨"AN" ++ FupString.sideText side ++ ":" ++ "north[north17[base,lo[o,o:kFAN" ++
      FupString.sideText side ++ ".14,3]]]", ?_⟩
    unfold FupString.fanOdd FupString.fanPrefix
    rw [hFAN]; simp only [String.append_assoc]
  · refine ⟨"UP" ++ FupString.sideText side ++ ":" ++ FupSpellingData.tailName k, ?_⟩
    unfold FupString.fupPrefix
    rw [hFUP]; simp only [String.append_assoc]

theorem fup_foreign (side : Fin 4) :
    (r5Inventory.family (.fup side)).FaceLabelsIn (fun _ ℓ => ¬ XLabel ℓ) := by
  change (FupString.family side).FaceLabelsIn (fun _ ℓ => ¬ XLabel ℓ)
  rw [show FupString.family side =
      FrozenFrames.family (FupString.outerFrame side) (FupString.sourceFamily side) from rfl,
    show FupString.sourceFamily side =
      FupRestrict.fupFamily.map (GlueLift.liftTile (FupString.labelName side)) from rfl]
  intro i e l h
  change Option.map (FrozenFrames.label (FupString.outerFrame side))
    (Option.map (FupString.labelName side)
      (FupRestrict.fupFamily.gen i
        ((FrameAction.dirPerm (Tile.Section4.Round3.QT.rhoPow
          (FupString.outerFrame side).val)).symm e))) = some l at h
  obtain ⟨s, hs, hl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨k, _, hk⟩ := Option.map_eq_some_iff.mp hs
  obtain ⟨rest, hrest⟩ := fup_labelName_prefix side k
  have hl' : l = "c43-r1-F" ++ (rest ++ FrozenFrames.suffix (FupString.outerFrame side)) := by
    rw [← hl, ← hk]
    unfold FrozenFrames.label
    rw [hrest, String.append_assoc]
  exact not_XLabel_of_prefix hl' (by decide) (by decide) 8 (by decide) (by decide) (by decide)

#print axioms fup_labelName_prefix
#print axioms fup_foreign

/-! ## `CBP` non-station branch (`FamilySelectKeyedRouteStructural.baseAllows`)

This is one of `R5LabelOwnershipCBP.nativeAllows`'s two disjuncts (the other,
`stationAllows`, is handled separately -- it goes through
`FamilySelectSpelling.spell`'s `sideSpell` `.replace`, like `.fan`). No
`.replace` and no generated table are involved here: `spell`/`launchSpell`/
`stem` are direct `s!"..."` interpolations, always rooted at `"c43-r1-"`
with the very next character ∈ {'B','F','n','e','g','r'} -- never `'D'`. The
caller combining this with the station branch supplies this lemma as the
`Or.inr` disjunct of `nativeAllows`. -/

theorem cbp_base_foreign (side : Fin 4) (e : Direction 3) (l : String)
    (h : FamilySelectKeyedRouteStructural.baseAllows side e l) : ¬ XLabel l := by
  have htoString : ∀ s : String, toString s = s := fun _ => rfl
  have hMergeBF : ("c43-r1-" : String) ++ "BF" = "c43-r1-BF" := by decide
  have hMergeFUP : ("c43-r1-" : String) ++ "FUP" = "c43-r1-FUP" := by decide
  obtain ⟨parity, key, p, _, hl⟩ := h
  by_cases hp : p = FamilySelectKeyedRouteStructural.Port.launch
  · subst hp
    unfold FamilySelectKeyedRouteStructural.spell at hl
    cases key with
    | align =>
      have hl' : l = "c43-r1-BF" ++
          (toString side.val ++ ":north[north17[base,lo[" ++
            FamilySelectKeyedRouteStructural.parityName (!parity) ++ "," ++
            FamilySelectKeyedRouteStructural.parityName (!parity) ++ ":kH.al,3]]]") := by
        rw [← hl]; unfold FamilySelectKeyedRouteStructural.launchSpell
        simp only [htoString, ← String.append_assoc]
        rw [hMergeBF]
        simp [String.append_assoc]
      exact not_XLabel_of_prefix hl' (by decide) (by decide) 8 (by decide) (by decide) (by decide)
    | pace =>
      have hl' : l = "c43-r1-BF" ++
          (toString side.val ++ ":north[north17[base,lo[" ++
            FamilySelectKeyedRouteStructural.parityName (!parity) ++ "," ++
            FamilySelectKeyedRouteStructural.parityName (!parity) ++ ":kH.pa,3]]]") := by
        rw [← hl]; unfold FamilySelectKeyedRouteStructural.launchSpell
        simp only [htoString, ← String.append_assoc]
        rw [hMergeBF]
        simp [String.append_assoc]
      exact not_XLabel_of_prefix hl' (by decide) (by decide) 8 (by decide) (by decide) (by decide)
    | fup =>
      have hl' : l = "c43-r1-FUP" ++
          (toString side.val ++ ":north[north17[base,lo[" ++
            FamilySelectKeyedRouteStructural.parityName (!parity) ++ "," ++
            FamilySelectKeyedRouteStructural.parityName (!parity) ++ ":kFUP.1,3]]]") := by
        rw [← hl]; unfold FamilySelectKeyedRouteStructural.launchSpell
        simp only [htoString, ← String.append_assoc]
        rw [hMergeFUP]
        simp [String.append_assoc]
      exact not_XLabel_of_prefix hl' (by decide) (by decide) 8 (by decide) (by decide) (by decide)
    | bterm =>
      have hl' : l = "c43-r1-north[north17[base,lo[" ++
          (FamilySelectKeyedRouteStructural.parityName (!parity) ++ "," ++
            FamilySelectKeyedRouteStructural.parityName (!parity) ++ ":kLFT1.H,3]]]") := by
        rw [← hl]; unfold FamilySelectKeyedRouteStructural.launchSpell
        simp [String.append_assoc, htoString]
      exact not_XLabel_of_prefix hl' (by decide) (by decide) 8 (by decide) (by decide) (by decide)
  · have hl' : l = "c43-r1-BF" ++
        (toString side.val ++ ":" ++ FamilySelectKeyedRouteStructural.stem parity p ++
          "#" ++ FamilySelectKeyedRouteStructural.keyName key) := by
      rw [← hl]
      cases p with
      | launch => exact absurd rfl hp
      | _ => unfold FamilySelectKeyedRouteStructural.spell; simp [String.append_assoc, htoString]
    exact not_XLabel_of_prefix hl' (by decide) (by decide) 8 (by decide) (by decide) (by decide)

#print axioms cbp_base_foreign

/-! ## `RET` and its side images (`ReturnStructural`, `ReturnSideStructural`)

`ReturnRoleData.labelName : Fin 290 → String` is a flat literal table (one
`s!"..."`-free `if`/`then` chain, regenerated by a script, never touched
here). Every entry is either the one fixed `"c43-r1-PRB:win-climb[in]"`
literal or starts with the fixed literal `"c43-r1-RET:"`; a single bounded
`decide` over the 290 cases pins this (same scale and character as the
`leg` family's 74-entry `legKeys_prefix` already in this file, not a
`decide` over a generated stock/census). `ReturnStructural.stripDriver`
only ever deletes that `"RET:"` tag or substitutes the one PRB literal, and
`ReturnStructural.repairName` appends the fixed suffix `"#side0"`; both
keep the needed 8-character safety, again pinned once over all 290 cases.
`ReturnSideStructural.sideLabel`'s `.replace "#side0" (...)` only ever
touches that trailing tag: its needle's first byte (`'#'`) never occurs in
the namespace-safe prefix, so `R5P5StringReplacePrefix.replace_prefix_of_first_byte`
transports the same prefix safety through the side relabelling untouched. -/

/-- The four prefix facts a label needs for `not_XLabel_of_prefix` at `n = 8`,
packaged so they can be carried through `FrozenFrames`/`.replace` wrappers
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

theorem not_XLabel_of_prefix4 {k suffix : String}
    (hpos : 1 ≤ k.toList.length) (hS : k.toList.take 1 ≠ ['S'])
    (hn1 : 8 ≤ k.toList.length)
    (hD : k.toList.take 8 ≠ ("c43-r1-DRP:" : String).toList.take 8) :
    ¬ XLabel (k ++ suffix) :=
  not_XLabel_of_prefix rfl hpos hS 8 hn1 (by decide) hD

/-! ### The 290 return labels, by their source grammar

The shape of every return label and of its stripped spelling is proved once per constructor of
the source grammar in `Tile.Section4.U4.ReturnLabelShape`; the facts
below are read off that shape, and no string of the 290 labels is evaluated. -/

open Tile.Section4.U4.ReturnSource
open Tile.Section4.U4.ReturnBodyGrammar (Body Digit digitsText)
open Tile.Section4.U4.SelectStoreSpelling (NoStartIn NoByte)

theorem labelName_prefix_safe :
    ∀ k : Fin 290,
      1 ≤ (ReturnRoleData.labelName k).toList.length ∧
      (ReturnRoleData.labelName k).toList.take 1 ≠ ['S'] ∧
      8 ≤ (ReturnRoleData.labelName k).toList.length ∧
      (ReturnRoleData.labelName k).toList.take 8 ≠
        ("c43-r1-DRP:" : String).toList.take 8 := by
  intro k
  rcases Tile.Section4.U4.ReturnLabelShape.labelName_shape k with ⟨-, hl⟩ | ⟨-, p, rest, hl, -⟩ <;>
    rw [hl]
  · decide +kernel
  · exact prefixSafe_append (p ++ rest) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- `stripDriver (labelName k)` in closed, `.replace`-free form: the one PRB literal, or
`"c43-r1-"` followed by the text after the 11-character tag. -/
theorem stripDriver_structural (k : Fin 290) :
    ReturnStructural.stripDriver (ReturnRoleData.labelName k) =
      if k.val = 0 then "c43-r1-win-climb[in]"
      else "c43-r1-" ++ String.ofList ((ReturnRoleData.labelName k).toList.drop 11) :=
  Tile.Section4.U4.ReturnLabelShape.stripDriver_eq k

theorem stripDriver_prefix_safe (k : Fin 290) :
    1 ≤ (ReturnStructural.stripDriver (ReturnRoleData.labelName k)).toList.length ∧
      (ReturnStructural.stripDriver (ReturnRoleData.labelName k)).toList.take 1 ≠ ['S'] ∧
      8 ≤ (ReturnStructural.stripDriver (ReturnRoleData.labelName k)).toList.length ∧
      (ReturnStructural.stripDriver (ReturnRoleData.labelName k)).toList.take 8 ≠
        ("c43-r1-DRP:" : String).toList.take 8 := by
  rcases Tile.Section4.U4.ReturnLabelShape.stripDriver_shape k with ⟨-, he⟩ | ⟨-, p, rest, he, hs, -⟩ <;>
    rw [he]
  · decide +kernel
  · rcases hs with rfl | rfl | rfl <;>
      exact prefixSafe_append rest (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel)

theorem stripDriver_explicit_prefix_safe :
    ∀ k : Fin 290,
      1 ≤ (if k.val = 0 then ("c43-r1-win-climb[in]" : String)
           else "c43-r1-" ++ String.ofList ((ReturnRoleData.labelName k).toList.drop 11)
           ).toList.length ∧
      (if k.val = 0 then ("c43-r1-win-climb[in]" : String)
           else "c43-r1-" ++ String.ofList ((ReturnRoleData.labelName k).toList.drop 11)
           ).toList.take 1 ≠ ['S'] ∧
      8 ≤ (if k.val = 0 then ("c43-r1-win-climb[in]" : String)
           else "c43-r1-" ++ String.ofList ((ReturnRoleData.labelName k).toList.drop 11)
           ).toList.length ∧
      (if k.val = 0 then ("c43-r1-win-climb[in]" : String)
           else "c43-r1-" ++ String.ofList ((ReturnRoleData.labelName k).toList.drop 11)
           ).toList.take 8 ≠ ("c43-r1-DRP:" : String).toList.take 8 := by
  intro k
  rw [← stripDriver_structural k]
  exact stripDriver_prefix_safe k

theorem repairName_prefix_safe (k : Fin 290) :
    1 ≤ (ReturnStructural.repairName k).toList.length ∧
      (ReturnStructural.repairName k).toList.take 1 ≠ ['S'] ∧
      8 ≤ (ReturnStructural.repairName k).toList.length ∧
      (ReturnStructural.repairName k).toList.take 8 ≠
        ("c43-r1-DRP:" : String).toList.take 8 := by
  obtain ⟨hpos, hS, hn1, hD⟩ := stripDriver_prefix_safe k
  have hrw : ReturnStructural.repairName k =
      ReturnStructural.stripDriver (ReturnRoleData.labelName k) ++ "#side0" := rfl
  rw [hrw]
  exact prefixSafe_append "#side0" hpos hS hn1 hD

/-- No byte of `stripDriver (labelName k)` is the `'#'` that opens the
`#side0` needle: the label grammar's literals contain no `#`, and `stripDriver`
only replaces the leading tag or substitutes the one PRB literal. -/
theorem stripDriver_no_hash (k : Fin 290) :
    ∀ i (_ : i < (ReturnStructural.stripDriver
        (ReturnRoleData.labelName k)).toByteArray.size),
      (ReturnStructural.stripDriver (ReturnRoleData.labelName k)).toByteArray[i] ≠
        ("#side0" : String).toByteArray[0] := by
  have hhash : ("#side0" : String).toByteArray[0] = 35 := by decide +kernel
  have hnb : NoByte 35 (ReturnStructural.stripDriver (ReturnRoleData.labelName k)) :=
    Tile.Section4.U4.ReturnLabelShape.stripDriver_noHash k
  intro i hi
  rw [hhash]
  exact hnb i hi

theorem stripDriver_no_hash_explicit :
    ∀ k : Fin 290, ∀ i (_ : i < (if k.val = 0 then ("c43-r1-win-climb[in]" : String)
        else "c43-r1-" ++ String.ofList ((ReturnRoleData.labelName k).toList.drop 11)
        ).toByteArray.size),
      (if k.val = 0 then ("c43-r1-win-climb[in]" : String)
        else "c43-r1-" ++ String.ofList ((ReturnRoleData.labelName k).toList.drop 11)
        ).toByteArray[i] ≠ ("#side0" : String).toByteArray[0] := by
  intro k
  rw [← stripDriver_structural k]
  exact stripDriver_no_hash k

theorem sourceName_foreign (k : Fin 290) : ¬ XLabel (ReturnStructural.sourceName k) := by
  obtain ⟨hpos, hS, hn1, hD⟩ := labelName_prefix_safe k
  exact not_XLabel_of_literal hpos hS 8 hn1 (by decide) hD

theorem repairName_foreign (k : Fin 290) : ¬ XLabel (ReturnStructural.repairName k) := by
  obtain ⟨hpos, hS, hn1, hD⟩ := repairName_prefix_safe k
  exact not_XLabel_of_literal hpos hS 8 hn1 (by decide) hD

theorem native255_foreign :
    ReturnStructural.native255.FaceLabelsIn (fun _ ℓ => ¬ XLabel ℓ) := by
  intro i e l h
  change Option.map ReturnStructural.sourceName
    (ReturnStructural.nativeTyped.gen i e) = some l at h
  obtain ⟨k, _, hk⟩ := Option.map_eq_some_iff.mp h
  rw [← hk]
  exact sourceName_foreign k

/-- Every face label of a `repairTile?`-built family is `repairName k` for
some source index `k`. -/
theorem repairList_exists_k (L : List (Fin 305)) :
    (Family.ofList (L.filterMap ReturnStructural.repairTile?)).FaceLabelsIn
      (fun _ ℓ => ∃ k : Fin 290, ℓ = ReturnStructural.repairName k) := by
  intro i e l h
  have hmem : (Family.ofList (L.filterMap ReturnStructural.repairTile?)).gen i ∈
      (Family.ofList (L.filterMap ReturnStructural.repairTile?)).stock :=
    Family.gen_mem_stock _ i
  rw [Family.stock_ofList, List.mem_toFinset, List.mem_filterMap] at hmem
  obtain ⟨j, _, hj⟩ := hmem
  rw [show ReturnStructural.repairTile? j =
      (ReturnStructural.sourceTile? j).map (GlueLift.liftTile ReturnStructural.repairName)
      from rfl, Option.map_eq_some_iff] at hj
  obtain ⟨t0, _, hteq⟩ := hj
  rw [← hteq, GlueLift.liftTile_apply, Option.map_eq_some_iff] at h
  obtain ⟨k, _, hk⟩ := h
  exact ⟨k, hk.symm⟩

theorem faceLabelsIn_restrict {F : Family String} {p : F.Index → Prop} [DecidablePred p]
    {P : Direction 3 → String → Prop} (hF : F.FaceLabelsIn P) :
    (F.restrict p).FaceLabelsIn P := by
  intro i e l h
  exact hF i.1 e l h

theorem faceLabelsIn_union {F G : Family String} {P : Direction 3 → String → Prop}
    (hF : F.FaceLabelsIn P) (hG : G.FaceLabelsIn P) :
    (F.union G).FaceLabelsIn P := by
  intro i e l h
  cases i with
  | inl i => exact hF i e l h
  | inr i => exact hG i e l h

/-- Every face label of `repair194` is `repairName k` for some source index
`k` (not sealed to `¬ XLabel`, so the fact can still be carried through one
more `.replace`/`FrozenFrames` wrap). -/
theorem repair194_exists_k :
    ReturnStructural.repair194.FaceLabelsIn
      (fun _ ℓ => ∃ k : Fin 290, ℓ = ReturnStructural.repairName k) := by
  refine faceLabelsIn_union (faceLabelsIn_union ?_ (repairList_exists_k _))
    (repairList_exists_k _)
  exact faceLabelsIn_restrict (repairList_exists_k ReturnRoleData.walk11Continuation)

theorem repair194_prefix (i : ReturnStructural.repair194.Index) (e : Direction 3) (l : String)
    (h : ReturnStructural.repair194.gen i e = some l) :
    ∃ k : Fin 290, l = ReturnStructural.repairName k ∧
      1 ≤ (ReturnStructural.repairName k).toList.length ∧
      (ReturnStructural.repairName k).toList.take 1 ≠ ['S'] ∧
      8 ≤ (ReturnStructural.repairName k).toList.length ∧
      (ReturnStructural.repairName k).toList.take 8 ≠
        ("c43-r1-DRP:" : String).toList.take 8 := by
  obtain ⟨k, hl⟩ := repair194_exists_k i e l h
  obtain ⟨hpos, hS, hn1, hD⟩ := repairName_prefix_safe k
  exact ⟨k, hl, hpos, hS, hn1, hD⟩

theorem repair194_foreign :
    ReturnStructural.repair194.FaceLabelsIn (fun _ ℓ => ¬ XLabel ℓ) := by
  intro i e l h
  obtain ⟨k, hl⟩ := repair194_exists_k i e l h
  rw [hl]
  exact repairName_foreign k

theorem base_foreign : ReturnStructural.base.FaceLabelsIn (fun _ ℓ => ¬ XLabel ℓ) :=
  faceLabelsIn_union native255_foreign repair194_foreign

/-- Every face label of `base` carries the four prefix facts directly (not
sealed to `¬ XLabel`), so `ret_foreign` can still extend it through the one
outer `FrozenFrames` suffix. -/
theorem base_prefix (i : ReturnStructural.base.Index) (e : Direction 3) (l : String)
    (h : ReturnStructural.base.gen i e = some l) :
    1 ≤ l.toList.length ∧ l.toList.take 1 ≠ ['S'] ∧
      8 ≤ l.toList.length ∧ l.toList.take 8 ≠ ("c43-r1-DRP:" : String).toList.take 8 := by
  cases i with
  | inl i =>
    change ReturnStructural.native255.gen i e = some l at h
    change Option.map ReturnStructural.sourceName
      (ReturnStructural.nativeTyped.gen i e) = some l at h
    obtain ⟨k, _, hk⟩ := Option.map_eq_some_iff.mp h
    rw [← hk]
    exact labelName_prefix_safe k
  | inr i =>
    change ReturnStructural.repair194.gen i e = some l at h
    obtain ⟨k, hl, hpos, hS, hn1, hD⟩ := repair194_prefix i e l h
    rw [hl]
    exact ⟨hpos, hS, hn1, hD⟩

theorem ret_foreign (j : Fin 4) :
    (r5Inventory.family (.ret j)).FaceLabelsIn (fun _ ℓ => ¬ XLabel ℓ) := by
  change (ReturnSideStructural.retFamily j).FaceLabelsIn (fun _ ℓ => ¬ XLabel ℓ)
  rw [show ReturnSideStructural.retFamily j = FrozenFrames.family j ReturnStructural.base
    from rfl]
  intro i e l h
  change Option.map (FrozenFrames.label j)
    (ReturnStructural.base.gen i
      ((FrameAction.dirPerm (Tile.Section4.Round3.QT.rhoPow j.val)).symm e)) = some l at h
  obtain ⟨k, hk, hl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hpos, hS, hn1, hD⟩ := base_prefix i _ k hk
  rw [← hl, FrozenFrames.label]
  exact not_XLabel_of_prefix4 hpos hS hn1 hD

/-- Every face label of `sideBase s` carries the four prefix facts for
`stripDriver (labelName k)`, after `.replace "#side0" (...)` has consumed
exactly the trailing `"#side0"` tag that `repairName` appended and nothing
earlier (`stripDriver_no_hash`): the needle's first byte never occurs in the
preserved prefix, so `R5P5StringReplacePrefix.replace_prefix_of_first_byte`
applies with `p := stripDriver (labelName k)`, `tail := "#side0"`. -/
theorem sideBase_prefix (s : Fin 4) (i : (ReturnSideStructural.sideBase s).Index)
    (e : Direction 3) (l : String)
    (h : (ReturnSideStructural.sideBase s).gen i e = some l) :
    1 ≤ l.toList.length ∧ l.toList.take 1 ≠ ['S'] ∧
      8 ≤ l.toList.length ∧ l.toList.take 8 ≠ ("c43-r1-DRP:" : String).toList.take 8 := by
  change Option.map (ReturnSideStructural.sideLabel s)
    (ReturnStructural.repair194.gen i
      ((FrameAction.dirPerm (Tile.Section4.Round3.QT.rhoPow s.val)).symm e)) = some l at h
  obtain ⟨k0, hk0, hl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨k, hkeq, _, _, _, _⟩ := repair194_prefix i _ k0 hk0
  obtain ⟨hpos', hS', hn1', hD'⟩ := stripDriver_prefix_safe k
  have hno := stripDriver_no_hash k
  have hsplit : ReturnStructural.repairName k =
      ReturnStructural.stripDriver (ReturnRoleData.labelName k) ++ "#side0" := rfl
  obtain ⟨tail', htail'⟩ := R5P5StringReplacePrefix.replace_prefix_of_first_byte
      (ReturnStructural.stripDriver (ReturnRoleData.labelName k)) "#side0" "#side0"
      ("#side" ++ toString s.val) (by decide) hno
  rw [← hl]
  unfold ReturnSideStructural.sideLabel
  rw [hkeq, hsplit, htail']
  exact prefixSafe_append tail' hpos' hS' hn1' hD'

theorem retSide_foreign (s : Fin 3) (j : Fin 4) :
    (r5Inventory.family (.retSide s j)).FaceLabelsIn (fun _ ℓ => ¬ XLabel ℓ) := by
  change (ReturnSideStructural.sideFamily (ReturnSideStructural.sideOfId s) j).FaceLabelsIn
    (fun _ ℓ => ¬ XLabel ℓ)
  rw [show ReturnSideStructural.sideFamily (ReturnSideStructural.sideOfId s) j =
      FrozenFrames.family j (ReturnSideStructural.sideBase (ReturnSideStructural.sideOfId s))
      from rfl]
  intro i e l h
  change Option.map (FrozenFrames.label j)
    ((ReturnSideStructural.sideBase (ReturnSideStructural.sideOfId s)).gen i
      ((FrameAction.dirPerm (Tile.Section4.Round3.QT.rhoPow j.val)).symm e)) = some l at h
  obtain ⟨k, hk, hl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hpos, hS, hn1, hD⟩ := sideBase_prefix (ReturnSideStructural.sideOfId s) i _ k hk
  rw [← hl, FrozenFrames.label]
  exact not_XLabel_of_prefix4 hpos hS hn1 hD

#print axioms base_foreign
#print axioms ret_foreign
#print axioms retSide_foreign

end Tile.Section4.Round3.R5SeedRootedNative
