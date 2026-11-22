/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Family.FEdgeFree
public import Tile.Construction.Intake.TailRuns
public import Tile.Construction.Native.RotatedRef
public import Tile.Construction.Family.FCentreFree
public import Tile.Construction.Return.RetReplacePrefix
public import Tile.Construction.Return.RetStripGrammar
public import Tile.Construction.Prefix.EvenSourceLabels
public import Tile.Construction.Intake.TailLaws

@[expose] public section


/-!
# `ApexEdgeFibre`: the per-family stem census for the RACE55 bridge-edge labels

`Tile.Construction.Intake.TailLaws.ApexEdgeFibre s par`: the installed inventory fibre of each
bridge edge label `edgeLabel s par k` (`edge[R5-apex39,p,k]#side s@F2`) on the face that meets the
output of `apex k` is contained in `{apex (k+1)}`.  This file proves it (`apexEdgeFibre_native`) by
the per-family stem census of `Tile.Construction.Family.TipFibreCensus`, redone for the stem
`edgeStem = "c43-r1-edge[R5-apex39,"` (22 characters).

## §0 The separator lemma (`sep_inj`, `repr_bracket_inj`, `repr_bracket_inj_string`)

`Nat.toDigits 10 k` has only digit characters (`Nat.isDigit_of_mem_toDigits`), `']'` is not a
digit, and `Nat.toDigits 10` is injective (`Nat.ofDigitChars_ten_toDigits`); a character absent
from two lists separates them (`sep_inj`).  Hence
`a ++ toString k ++ "]" ++ r = a ++ toString k' ++ "]" ++ r'` gives `k = k'` and `r = r'`.
No case enumeration over `k`.

## §1 The other families (every one proved; one generated codebook carried)

Every installed family other than RACE55 has, on every face label, a literal head separating it
from `edgeStem`:

* `.f`, `.z10b`: `Tile.Construction.Family.FEdgeFree.fEdgeFree_proof`,
  `Tile.Construction.Family.EdgeFree.z10bEdgeFree_proof` (the structural traversals of
  `Tile.Construction.Family.FCentreFree`/`Tile.Construction.Family.CentreFree` re-run against
  `edgeStem`; the delay/F keyed routes `edge[tail|lower|west|head|bridge,…` are read to
  character 12);
* `.seed`, `.drp`, `.bgate`, `.bgateSide`, `.cdprime`, `.leg`, `.q6d`, `.q6eStitch`, `.fup`,
  the four origin families, `.fan`, `.cbp` (under the existing `CBPCodebookNamespaced`): the
  literal heads of `Tile.Construction.Family.TipFibreCensus` disagree with `edgeStem` at character 7
  already;
* `.ret`, `.retSide`: proved from the four-way RET source grammar (`ReturnSource.SourceLabel`):
  every raw and every stripped RET spelling has character 7 (or the stripped character 7) in
  `{R, P, w, r, s}`, never `e` — no exception at all, unlike the centre census's index 1;
* `.q6e`: **carried** `Q6ECodebookEdgeFree` (the generated Q6E codebook
  `Tile.Construction.Prefix.EvenLabelData.labelAt`, one clause per entry, as
  `Q6ECodebookCentreFree`).

## §2 RACE55 itself (`race55_edge_pins`)

A RACE55 face carrying `edgeLabel s par k` on the face meeting `apex k`'s output is `apex (k+1)`
of side `s`, frame `2`: the base label is an `apexEdge` (the other eight base labels' stems
disagree with `edgeStem`), the parity character, `toString k` (§0) and the side/frame tag
(`sideFrame_eq_of_append`) are pinned, and the only RACE55 port carrying `apexEdge par k` on
`(aOut k).opposite` is the input port of `apex (k+1)`.

No `sorry`, `axiom` or `native_decide`; `decide` only on short literals, `Fin 4` and
`Direction 3`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! ## §0 The separator lemma -/

namespace Tile.Construction.Race.ApexEdgeSep

-- keep the generated inventory opaque; membership goes through the Inventory API.
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

/-- A character absent from both prefixes separates them. -/
theorem sep_inj {c : Char} :
    ∀ {l₁ l₂ r₁ r₂ : List Char}, c ∉ l₁ → c ∉ l₂ → l₁ ++ c :: r₁ = l₂ ++ c :: r₂ →
      l₁ = l₂ ∧ r₁ = r₂
  | [], [], _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], b :: l₂, _, _, _, h₂, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) h₂
  | a :: l₁, [], _, _, h₁, _, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) h₁
  | a :: l₁, b :: l₂, r₁, r₂, h₁, h₂, h => by
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨hab, hrest⟩ := h
      obtain ⟨h3, h4⟩ := sep_inj (fun hm => h₁ (List.mem_cons_of_mem _ hm))
        (fun hm => h₂ (List.mem_cons_of_mem _ hm)) hrest
      exact ⟨by rw [hab, h3], h4⟩

/-- `']'` is not a decimal digit of any number. -/
theorem rbrack_not_mem (k : ℕ) : ']' ∉ Nat.toDigits 10 k := by
  intro h
  have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
  exact absurd this (by decide)

/-- Decimal digit lists determine the number. -/
theorem toDigits_inj {k k' : ℕ} (h : Nat.toDigits 10 k = Nat.toDigits 10 k') : k = k' := by
  have := congrArg (fun l => Nat.ofDigitChars 10 l 0) h
  simpa only [Nat.ofDigitChars_ten_toDigits] using this

/-- **The bracket separator, list form.** -/
theorem repr_bracket_inj {k k' : ℕ} {r r' : List Char}
    (h : (toString k).toList ++ ']' :: r = (toString k').toList ++ ']' :: r') :
    k = k' ∧ r = r' := by
  have e : ∀ n : ℕ, (toString n).toList = Nat.toDigits 10 n := fun n => Nat.toList_repr
  rw [e, e] at h
  obtain ⟨h1, h2⟩ := sep_inj (rbrack_not_mem k) (rbrack_not_mem k') h
  exact ⟨toDigits_inj h1, h2⟩

/-- **The bracket separator, string form**: `a ++ toString k ++ "]" ++ r = a ++ toString k' ++
"]" ++ r'` gives `k = k'` and `r = r'`. -/
theorem repr_bracket_inj_string {a r r' : String} {k k' : ℕ}
    (h : a ++ (toString k ++ ("]" ++ r)) = a ++ (toString k' ++ ("]" ++ r'))) :
    k = k' ∧ r = r' := by
  rw [String.append_right_inj] at h
  have hl := congrArg String.toList h
  simp only [String.toList_append] at hl
  have hb : ("]" : String).toList = [']'] := rfl
  rw [hb, List.singleton_append, List.singleton_append] at hl
  obtain ⟨h1, h2⟩ := repr_bracket_inj hl
  exact ⟨h1, String.toList_inj.mp h2⟩

end Tile.Construction.Race.ApexEdgeSep

namespace Tile.Construction.Family.FamNativeCentre

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.FiniteSingletonTrace
open Tile.ATAM.R5Service (Side Macro Cell Tile3 PassService Family)
open Tile.Construction.Labels.Inventory
open Tile.Construction.Seed.RootedNative
open Tile.Construction.Family.FamNativeCentre.Z10BEdgeProof (Head Head.append Head.not_edge head7)

/-! ## RET and RET_SIDE heads, from the four-way source grammar -/

private theorem noStartIn_retBody' :
    Tile.Construction.Return.RetReplacePrefix.NoStartIn "ret[" "c43-r1-RET:" := by
  intro q hq
  have hsize : "ret[".utf8ByteSize = 4 := by decide +kernel
  have hq' : q < 4 := by
    rw [← hsize]; simpa [Tile.Construction.Return.RetReplacePrefix.NoStartIn] using hq
  interval_cases q <;>
    exact ⟨0, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem noStartIn_seedLink' :
    Tile.Construction.Return.RetReplacePrefix.NoStartIn "seed-link" "c43-r1-RET:" := by
  intro q hq
  have hsize : "seed-link".utf8ByteSize = 9 := by decide +kernel
  have hq' : q < 9 := by
    rw [← hsize]; simpa [Tile.Construction.Return.RetReplacePrefix.NoStartIn] using hq
  interval_cases q <;>
    exact ⟨0, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem noStartIn_centreBody' :
    Tile.Construction.Return.RetReplacePrefix.NoStartIn "R5-centre-port[" "c43-r1-RET:" := by
  intro q hq
  have hsize : "R5-centre-port[".utf8ByteSize = 15 := by decide +kernel
  have hq' : q < 15 := by
    rw [← hsize]; simpa [Tile.Construction.Return.RetReplacePrefix.NoStartIn] using hq
  interval_cases q <;>
    first | exact ⟨0, by decide +kernel, by decide +kernel, by decide +kernel⟩
          | exact ⟨1, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem ret_ne_prb' (tail : String) :
    "c43-r1-RET:" ++ tail ≠ "c43-r1-PRB:win-climb[in]" := by
  intro he
  have hh := congrArg (fun s : String => s.toList.take 9) he
  simp only [String.toList_append] at hh
  rw [List.take_append_of_le_length (by decide)] at hh
  exact absurd hh (by decide +kernel)

private theorem strip_ret_keep' (p tail : String)
    (hn : Tile.Construction.Return.RetReplacePrefix.NoStartIn p "c43-r1-RET:") :
    ∃ rest, Tile.Construction.Return.SourceDecomposition.stripDriver
        ("c43-r1-RET:" ++ (p ++ tail)) =
      "c43-r1-" ++ (p ++ rest) := by
  unfold Tile.Construction.Return.SourceDecomposition.stripDriver
  rw [if_neg (ret_ne_prb' (p ++ tail))]
  exact Tile.Construction.Return.RetReplacePrefix.replace_hit_keep "c43-r1-RET:" p tail "c43-r1-"
    (by decide +kernel) hn

/-- Every raw RET spelling has a separating head (character 7 is `R` or `P`). -/
theorem labelName_head (k : Fin 290) : Head (Tile.Construction.Return.RoleData.labelName k) := by
  show Head (Tile.Construction.Return.Source.SourceLabel.spell
      (Tile.Construction.Return.RoleData.decode k))
  cases Tile.Construction.Return.RoleData.decode k with
  | prbClimb => simp only [Tile.Construction.Return.Source.SourceLabel.spell]; zedge_head_tac
  | retWire body => exact (show Head "c43-r1-RET:" by zedge_head_tac).append _
  | seedLink => simp only [Tile.Construction.Return.Source.SourceLabel.spell]; zedge_head_tac
  | centre => simp only [Tile.Construction.Return.Source.SourceLabel.spell]; zedge_head_tac

/-- Every stripped RET spelling has a separating head (stripped character 7 is `w`, `r`, `s`
or `R`). -/
theorem strip_head (k : Fin 290) :
    Head (Tile.Construction.Return.SourceDecomposition.stripDriver
        (Tile.Construction.Return.RoleData.labelName k)) := by
  show Head (Tile.Construction.Return.SourceDecomposition.stripDriver
      (Tile.Construction.Return.Source.SourceLabel.spell
      (Tile.Construction.Return.RoleData.decode k)))
  cases Tile.Construction.Return.RoleData.decode k with
  | prbClimb =>
    change Head (Tile.Construction.Return.SourceDecomposition.stripDriver
        "c43-r1-PRB:win-climb[in]")
    simp only [Tile.Construction.Return.SourceDecomposition.stripDriver, if_true]
    zedge_head_tac
  | retWire body =>
    change Head (Tile.Construction.Return.SourceDecomposition.stripDriver
        ("c43-r1-RET:" ++ ("ret[" ++ (body ++ "]"))))
    obtain ⟨rest, hr⟩ := strip_ret_keep' "ret[" (body ++ "]") noStartIn_retBody'
    rw [hr, ← String.append_assoc]
    exact (show Head ("c43-r1-" ++ "ret[") by zedge_head_tac).append rest
  | seedLink =>
    change Head (Tile.Construction.Return.SourceDecomposition.stripDriver
        ("c43-r1-RET:" ++ ("seed-link" ++ "")))
    obtain ⟨rest, hr⟩ := strip_ret_keep' "seed-link" "" noStartIn_seedLink'
    rw [hr, ← String.append_assoc]
    exact (show Head ("c43-r1-" ++ "seed-link") by zedge_head_tac).append rest
  | centre =>
    change Head (Tile.Construction.Return.SourceDecomposition.stripDriver
        ("c43-r1-RET:" ++ ("R5-centre-port[" ++ "]")))
    obtain ⟨rest, hr⟩ := strip_ret_keep' "R5-centre-port[" "]" noStartIn_centreBody'
    rw [hr, ← String.append_assoc]
    exact (show Head ("c43-r1-" ++ "R5-centre-port[") by zedge_head_tac).append rest

set_option backward.isDefEq.respectTransparency false in
theorem base_edgeHead (i : Tile.Construction.Return.SourceDecomposition.base.Index)
    (e : Direction 3) (l : String)
    (h : Tile.Construction.Return.SourceDecomposition.base.gen i e = some l) : Head l := by
  cases i with
  | inl i =>
    change Tile.Construction.Return.SourceDecomposition.native255.gen i e = some l at h
    simp only [Tile.Construction.Return.SourceDecomposition.native255,
        Tile.Construction.Family.Family.map, Function.comp_apply,
      GlueLift.liftTile_apply, Option.map_eq_some_iff] at h
    obtain ⟨k, _, hk⟩ := h
    rw [← hk]
    exact labelName_head k
  | inr i =>
    change Tile.Construction.Return.SourceDecomposition.repair194.gen i e = some l at h
    obtain ⟨k, hl⟩ := repair194_exists_k i e l h
    rw [hl]
    exact (strip_head k).append "#side0"

set_option backward.isDefEq.respectTransparency false in
theorem sideBase_edgeHead (side : Fin 4)
    (i : (Tile.Construction.Return.Side.sideBase side).Index)
    (e : Direction 3) (l : String) (h : (Tile.Construction.Return.Side.sideBase side).gen i e =
        some l) :
    Head l := by
  simp only [Tile.Construction.Return.Side.sideBase, Tile.Construction.Family.Family.map,
      Function.comp_apply,
    Tile.Construction.Return.Side.sideTile, Option.map_eq_some_iff] at h
  obtain ⟨k1', hk1', hl⟩ := h
  obtain ⟨k, hkeq, _, _, _, _⟩ := repair194_prefix i _ k1' hk1'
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
  rw [hl']
  exact (strip_head k).append tail'

/-! ## The edge stem as a prefix -/

section Stem

variable {L : String} (hL : ∃ tail, L = edgeStem ++ tail)
include hL

theorem edge_take (n : Nat) (hn : n ≤ edgeStem.toList.length) :
    L.toList.take n = edgeStem.toList.take n := by
  obtain ⟨tail, rfl⟩ := hL
  rw [String.toList_append, List.take_append_of_le_length hn]

/-- **The one argument**: a label equal to a literal stem followed by anything is not `L`,
provided the stem and `edgeStem` disagree within their shared first `n` characters. -/
theorem false_of_edge_prefix {pfx rest : String} (hℓ : L = pfx ++ rest)
    (n : Nat) (hn1 : n ≤ pfx.toList.length) (hn2 : n ≤ edgeStem.toList.length)
    (hD : pfx.toList.take n ≠ edgeStem.toList.take n) : False := by
  apply hD
  have h1 : L.toList.take n = pfx.toList.take n := by
    rw [hℓ, String.toList_append, List.take_append_of_le_length hn1]
  rw [← h1, edge_take hL n hn2]

theorem false_of_edge_literal {ℓ : String} (hℓ : L = ℓ)
    (n : Nat) (hn1 : n ≤ ℓ.toList.length) (hn2 : n ≤ edgeStem.toList.length)
    (hD : ℓ.toList.take n ≠ edgeStem.toList.take n) : False :=
  false_of_edge_prefix hL (rest := "") (by rw [hℓ, String.append_empty]) n hn1 hn2 hD

/-! ## SEED and DRP (off the vertical face) -/

theorem seed_edgeFree {i e} (hd : e ≠ Tile.Construction.Seed.Closure.up)
    (h : (r5Inventory.family .seed).gen i e = some L) : False := by
  have hu : (r5Inventory.family Fam.seed).gen i ∈
      Tile.Construction.Family.SeedFrozenRoots.seedFamily.stock :=
    Tile.Construction.Family.Family.gen_mem_stock _ i
  have hseed := seed_side _ hu e _ h hd
  have hhead := seedLabel_head _ hseed
  rw [edge_take hL 1 (by decide)] at hhead
  exact absurd hhead (by decide)

theorem drp_edgeFree (j : Fin 4) {i e} (hd : e ≠ Tile.Construction.Seed.Closure.up)
    (h : (r5Inventory.family (.drp j)).gen i e = some L) : False := by
  have hu : (r5Inventory.family (.drp j)).gen i ∈ (r5Inventory.family (.drp j)).stock :=
    Tile.Construction.Family.Family.gen_mem_stock _ i
  obtain ⟨out, hout⟩ := drp_side j _ hu e _ h hd
  exact false_of_edge_prefix hL hout 8 (by decide) (by decide) (by decide)

/-! ## `BGATE` and `BGATE_SIDE` -/

theorem bgate_edgeFree (j : Fin 4) {i e}
    (h : (r5Inventory.family (.bgate j)).gen i e = some (L)) : False := by
  rcases Tile.Construction.Labels.LabelOwnershipR1Gates.installed_sound j i e _ h with hl | hl
  · exact false_of_edge_prefix hL hl 9 (by decide) (by decide) (by decide)
  · have hl' : L = "c43-r1-BF" ++
        (toString (Tile.Construction.Frames.FrozenBgate.bfIndex j) ++
          (":north[north17[base,lo[e,e:kH.sel,3]]]" ++
            Tile.Construction.Frames.Frozen.suffix j)) := by
      rw [hl]; simp [Tile.Construction.Frames.Frozen.label,
          Tile.Construction.Frames.FrozenBgate.bfLaunch, String.append_assoc]
    exact false_of_edge_prefix hL hl' 8 (by decide) (by decide) (by decide)

theorem bgateSide_edgeFree (side outer : Fin 4) {i e}
    (h : (r5Inventory.family (.bgateSide side outer)).gen i e = some (L)) :
    False := by
  rcases Tile.Construction.Labels.LabelOwnershipR1Gates.installed_side_sound side outer i e _ h with
      ⟨_, hl⟩ | ⟨_, hl⟩
  · have hsplit : "c43-r1-ret[D,gate]#side" = "c43-r1-r" ++ "et[D,gate]#side" := by decide
    have hl' : L = "c43-r1-r" ++
        ("et[D,gate]#side" ++ toString side.val ++ Tile.Construction.Frames.Frozen.suffix
            outer) := by
      rw [hl]
      unfold Tile.Construction.Frames.FrozenBgateSides.inputLabel
          Tile.Construction.Frames.Frozen.label
      rw [hsplit]
      simp only [String.append_assoc]
    exact false_of_edge_prefix hL hl' 8 (by decide) (by decide) (by decide)
  · rcases hl with hl | hl
    · refine false_of_edge_prefix hL (pfx := "c43-r1-RET:ret[D,gate]") hl 9 (by decide)
        (by decide) (by decide)
    · have hl' : L = "c43-r1-BF" ++
          (toString (Tile.Construction.Frames.FrozenBgate.bfIndex
              (Tile.Construction.Frames.FrozenBgateSides.totalFrame side outer)) ++
            (":north[north17[base,lo[e,e:kH.sel,3]]]" ++
              Tile.Construction.Frames.Frozen.suffix
                  (Tile.Construction.Frames.FrozenBgateSides.totalFrame side outer))) := by
        rw [hl]; simp [Tile.Construction.Frames.Frozen.label,
            Tile.Construction.Frames.FrozenBgate.bfLaunch, String.append_assoc]
      exact false_of_edge_prefix hL hl' 8 (by decide) (by decide) (by decide)

/-! ## `CDPRIME` -/

theorem cdprime_edgeFree (j : Fin 4) {i e}
    (h : (r5Inventory.family (.cdprime j)).gen i e = some (L)) : False := by
  change Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Labels.CDprimeString.base.gen i)
      e = some (L) at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  cases hs : Tile.Construction.Labels.CDprimeString.base.gen i
      ((FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm e) with
  | none => simp [hs] at h
  | some s0 =>
    have hl : Tile.Construction.Frames.Frozen.label j s0 = L := by simpa [hs] using h
    change Tile.Construction.Labels.CDprimeSourceSpell.stringFamily.gen i _ = some s0 at hs
    obtain ⟨p, _, hp⟩ := Tile.Construction.Labels.CDprimeSourceSpell.stringFamily_faceLabelsIn i _
        s0 hs
    obtain ⟨rest, hrest⟩ := cdprime_base_prefix p
    have hl' : L = "c43-r1-RET:" ++ (rest ++ Tile.Construction.Frames.Frozen.suffix j) := by
      rw [← hl, Tile.Construction.Frames.Frozen.label, ← hp, hrest, String.append_assoc]
    exact false_of_edge_prefix hL hl' 9 (by decide) (by decide) (by decide)

/-! ## `LEG` -/

theorem leg_edgeFree (j : Fin 4) {i e}
    (h : (r5Inventory.family (.leg j)).gen i e = some (L)) : False := by
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst hj0
    change Tile.Construction.Family.FamiliesSmall.legFamily.gen i e = some (L) at h
    obtain ⟨rest, hrest⟩ := legFamily_prefix i e _ h
    exact false_of_edge_prefix hL hrest 5 (by decide) (by decide) (by decide)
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
        (Tile.Construction.Family.FamiliesSmall.legFamily.gen i0) e = some (L) at h
    rw [Tile.Construction.Frames.Frozen.tile_apply] at h
    cases hs : Tile.Construction.Family.FamiliesSmall.legFamily.gen i0
        ((FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm e) with
    | none => simp [hs] at h
    | some s0 =>
      have hl : Tile.Construction.Frames.Frozen.label j s0 = L := by simpa [hs] using h
      obtain ⟨rest, hrest⟩ := legFamily_prefix i0 _ s0 hs
      have hl' : L = "c43-word-" ++ (rest ++ Tile.Construction.Frames.Frozen.suffix j) := by
        rw [← hl, Tile.Construction.Frames.Frozen.label, hrest, String.append_assoc]
      exact false_of_edge_prefix hL hl' 5 (by decide) (by decide) (by decide)

/-! ## `Q6D` -/

theorem q6d_edgeFree (j : Fin 4) {i e}
    (h : (r5Inventory.family (.q6d j)).gen i e = some (L)) : False := by
  obtain ⟨s0, hs, hl⟩ :=
      Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement.q6d_installed_sound j i e _ h
  obtain ⟨p, hp⟩ := hs
  rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · have hl' : L = "c43-r1-north[north17[base," ++
          ("ln[" ++ Tile.Construction.Prefix.Spelling.paritySpell p ++ "," ++
            Tile.Construction.Prefix.Spelling.stateSpell p
              Tile.Construction.Prefix.State.State.head ++ "," ++ Nat.repr 0 ++
            "]" ++ "]]" ++ Tile.Construction.Frames.Frozen.suffix j) := by
      rw [hl, Tile.Construction.Frames.Frozen.label]
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
        Tile.Construction.Prefix.Spelling.northPortSpell,
        Tile.Construction.Prefix.Spelling.northBase]
      simp only [String.append_assoc]
      try rfl
    exact false_of_edge_prefix hL hl' 8 (by decide) (by decide) (by decide)
  · have hl' : L = "c43-r1-north[north17[base," ++
          ("lo[" ++ Tile.Construction.Prefix.Spelling.paritySpell p ++ "," ++
            Tile.Construction.Prefix.Spelling.stateSpell p
              Tile.Construction.Prefix.State.State.head ++ "," ++ Nat.repr 3 ++
            "]" ++ "]]" ++ Tile.Construction.Frames.Frozen.suffix j) := by
      rw [hl, Tile.Construction.Frames.Frozen.label]
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
        Tile.Construction.Prefix.Spelling.northPortSpell,
        Tile.Construction.Prefix.Spelling.northBase]
      simp only [String.append_assoc]
      try rfl
    exact false_of_edge_prefix hL hl' 8 (by decide) (by decide) (by decide)

/-! ## `Q6ESTITCH` -/

theorem q6eStitch_edgeFree (j : Fin 4) {i e}
    (h : (r5Inventory.family (.q6eStitch j)).gen i e = some (L)) : False := by
  obtain ⟨s0, hs, hl⟩ := Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch.installed_sound j
      i e _ h
  rcases q6eStitch_source_prefix _ s0 hs with ⟨rest, hrest⟩ | ⟨rest, hrest⟩
  · have hl' : L = "c43-r1-r" ++ (rest ++ Tile.Construction.Frames.Frozen.suffix j) := by
      rw [hl, Tile.Construction.Frames.Frozen.label, hrest, String.append_assoc]
    exact false_of_edge_prefix hL hl' 8 (by decide) (by decide) (by decide)
  · have hl' : L = "c43-r1-Q" ++ (rest ++ Tile.Construction.Frames.Frozen.suffix j) := by
      rw [hl, Tile.Construction.Frames.Frozen.label, hrest, String.append_assoc]
    exact false_of_edge_prefix hL hl' 8 (by decide) (by decide) (by decide)

/-! ## `FUP` -/

set_option backward.isDefEq.respectTransparency false in
theorem fup_edgeFree (side : Fin 4) {i e}
    (h : (r5Inventory.family (.fup side)).gen i e = some (L)) : False := by
  change (Tile.Construction.Frames.Frozen.family (Tile.Construction.Passes.Fup.String.outerFrame
      side)
      (Tile.Construction.Passes.Fup.Restrict.fupFamily.map
          (GlueLift.liftTile (Tile.Construction.Passes.Fup.String.labelName side)))).gen i e =
    some (L) at h
  simp only [Tile.Construction.Frames.Frozen.family, Tile.Construction.Family.Family.map,
      Function.comp_apply, Tile.Construction.Frames.Frozen.tile_apply,
    GlueLift.liftTile_apply, Option.map_map, Option.map_eq_some_iff] at h
  obtain ⟨k, _, hk⟩ := h
  obtain ⟨rest, hrest⟩ := fup_labelName_prefix side k
  have hl' : L =
      "c43-r1-F" ++ (rest ++ Tile.Construction.Frames.Frozen.suffix
          (Tile.Construction.Passes.Fup.String.outerFrame side)) := by
    rw [← hk]
    unfold Tile.Construction.Frames.Frozen.label
    rw [hrest, String.append_assoc]
  exact false_of_edge_prefix hL hl' 8 (by decide) (by decide) (by decide)

/-! ## `ORIGIN_E_GATE` and `ORIGIN_E_SEAL` -/

theorem originGate_edgeFree (j : Fin 4) {i e}
    (h : (r5Inventory.family (.originGate j)).gen i e = some (L)) : False := by
  change (Tile.Construction.Family.OriginE.gate j).gen i e = some (L) at h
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
       exact false_of_edge_literal hL h.symm 9 (by decide) (by decide) (by decide))

theorem originSeal_edgeFree (j : Fin 4) {i e}
    (h : (r5Inventory.family (.originSeal j)).gen i e = some (L)) : False := by
  change (Tile.Construction.Family.OriginE.sealFamily j).gen i e = some (L) at h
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
  · have hl' : L = "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL,head,5]]" ++
        (if j.val = 0 then "" else "@F" ++ toString j.val) := by
      rw [← hl]; unfold Tile.Construction.Family.OriginE.frameLabel; split_ifs <;>
        first | rfl | exact String.append_assoc _ _ _
    exact false_of_edge_prefix hL hl' 8 (by decide) (by decide) (by decide)
  · have hl' : L =
        "WRITER_ORIGIN_E:c43-r1-north[north17[base,lo[o,o:kPROBE6.HEAD,3]]]" ++
        (if j.val = 0 then "" else "@F" ++ toString j.val) := by
      rw [← hl]; unfold Tile.Construction.Family.OriginE.frameLabel; split_ifs <;>
        first | rfl | exact String.append_assoc _ _ _
    exact false_of_edge_prefix hL hl' 1 (by decide) (by decide) (by decide)

/-! ## `ORIGIN_E_PROBE_RACE` and `ORIGIN_E_RET_CD` -/

set_option backward.isDefEq.respectTransparency false in
theorem originProbeRace_edgeFree (j : Fin 4) {i e}
    (h : (r5Inventory.family (.originProbeRace j)).gen i e = some (L)) :
    False := by
  change (Tile.Construction.Family.OriginE.probeRace j).gen i e = some (L) at h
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
  have hl' : L =
      "WRITER_ORIGIN_E:" ++ (s1 ++ (if j.val = 0 then "" else "@F" ++ toString j.val)) := by
    rw [← hl, ← hs1]
    unfold Tile.Construction.Family.OriginE.tag Tile.Construction.Family.OriginE.frameLabel
    split_ifs <;> simp [String.append_assoc]
  exact false_of_edge_prefix hL hl' 1 (by decide) (by decide) (by decide)

set_option backward.isDefEq.respectTransparency false in
theorem originRetCd_edgeFree (j : Fin 4) {i e}
    (h : (r5Inventory.family (.originRetCd j)).gen i e = some (L)) : False := by
  change (Tile.Construction.Family.OriginE.retCd j).gen i e = some (L) at h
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
  have hl' : L =
      "WRITER_ORIGIN_E:" ++ (s1 ++ (if j.val = 0 then "" else "@F" ++ toString j.val)) := by
    rw [← hl, ← hs1]
    unfold Tile.Construction.Family.OriginE.tag Tile.Construction.Family.OriginE.frameLabel
    split_ifs <;> simp [String.append_assoc]
  exact false_of_edge_prefix hL hl' 1 (by decide) (by decide) (by decide)

/-! ## `FAN`

Every source FAN spelling begins `c43-r1-FAN0` or `c43-r1-BF0` (`fan_spell_pre`, reused
unchanged); the side rename hits exactly the token after `c43-r1-` and keeps the other
one, so the renamed label begins `c43-r1-F` or `c43-r1-B`. -/

omit hL in
theorem fan_labelName_edgeStem (side : Fin 4) (g : Tile.Construction.Passes.Fan.Core.Label) :
    ∃ pfx rest, Tile.Construction.Passes.Fan.String.labelName side g = pfx ++ rest ∧ 8 ≤
        pfx.toList.length ∧
      pfx.toList.take 8 ≠ edgeStem.toList.take 8 := by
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

theorem fan_edgeFree (side : Fin 4) {i e}
    (h : (r5Inventory.family (.fan side)).gen i e = some (L)) : False := by
  change Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Fan.String.outerFrame side)
    ((Tile.Construction.Passes.Fan.String.sourceFamily side).gen i) e = some (L) at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨s0, hs0, hl⟩ := Option.map_eq_some_iff.mp h
  change (Tile.Construction.Passes.Fan.String.ownFamily.gen i _).map
      (Tile.Construction.Passes.Fan.String.labelName side) = some s0 at hs0
  obtain ⟨g, _, hg⟩ := Option.map_eq_some_iff.mp hs0
  obtain ⟨pfx, rest, hpr, hlen, hD⟩ := fan_labelName_edgeStem side g
  have hl' : L = pfx ++
      (rest ++
          Tile.Construction.Frames.Frozen.suffix (Tile.Construction.Passes.Fan.String.outerFrame
          side)) := by
    rw [← hl, ← hg, Tile.Construction.Frames.Frozen.label, hpr, String.append_assoc]
  exact false_of_edge_prefix hL hl' 8 hlen (by decide) hD

/-! ## `CBP`

The keyed-route branch (`baseAllows`) is a direct literal grammar, redone here exactly as
`cbp_base_foreign` with the centre-port check in place of the SEED/DRP one. The station
branch (`stationAllows`) reuses `CBPCodebookNamespaced` **unchanged**: its own content
already exposes a literal stem (`"c43-r1-BF0:"`/`"c43-r1-FUP0:"`/the two literal LFT
handoffs) disjoint from `R5-centre-port[`, so no new hypothesis is needed. -/

omit hL in
open Tile.Construction.Family.SelectSpelling in
theorem cbp_sideSpell_edgeStem (d : Fin 4) (x : String) (hx : CBPNative x) :
    ∃ pfx rest, sideSpell d x = pfx ++ rest ∧ 8 ≤ pfx.toList.length ∧
      pfx.toList.take 8 ≠ edgeStem.toList.take 8 := by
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

omit hL in
theorem cbp_invalid_edgeStem (d : Fin 4) (n : Nat) :
    ∃ pfx rest, Tile.Construction.Family.SelectSpelling.sideSpell d
        ("~CBP-invalid:" ++ toString n) = pfx ++ rest ∧
      8 ≤ pfx.toList.length ∧ pfx.toList.take 8 ≠ edgeStem.toList.take 8 := by
  unfold Tile.Construction.Family.SelectSpelling.sideSpell
  obtain ⟨t1, h1⟩ := replace_keep "~CBP-invalid:" (toString n) "BF0" ("BF" ++ toString d.val)
    (by decide) (by decide)
  rw [h1]
  obtain ⟨t2, h2⟩ := replace_keep "~CBP-invalid:" t1 "FUP0" ("FUP" ++ toString d.val)
    (by decide) (by decide)
  rw [h2]
  refine ⟨_, _, rfl, ?_, ?_⟩ <;> decide

omit hL in
theorem cbp_spell_edgeStem (hcb : CBPCodebookNamespaced) (d : Fin 4)
    (l : Bool × Tile.Construction.Select.Select.Label) :
    ∃ pfx rest, Tile.Construction.Family.SelectSpelling.spell d l = pfx ++ rest ∧ 8 ≤
        pfx.toList.length ∧
      pfx.toList.take 8 ≠ edgeStem.toList.take 8 := by
  unfold Tile.Construction.Family.SelectSpelling.spell
  cases h : Tile.Construction.Family.SelectSpelling.nativeSpell? l.1 l.2 with
  | none => exact cbp_invalid_edgeStem d l.2.1
  | some x => exact cbp_sideSpell_edgeStem d x (cbp_native_class hcb l.1 l.2 x h)

omit hL in
theorem cbp_route_edgeStem (d : Fin 4) (parity : Bool)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key)
    (p : Tile.Construction.Family.SelectKeyedRoute.Port) :
    ∃ pfx rest, Tile.Construction.Family.SelectKeyedRoute.spell d parity key p = pfx ++ rest ∧
      8 ≤ pfx.toList.length ∧ pfx.toList.take 8 ≠ edgeStem.toList.take 8 := by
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

theorem cbp_edgeFree (hcb : CBPCodebookNamespaced) (side : Fin 4) {i e}
    (h : (r5Inventory.family (.cbp side)).gen i e = some (L)) : False := by
  obtain ⟨s0, hs, hl⟩ := Tile.Construction.Labels.LabelOwnershipCBP.installed_sound side i e _ h
  have hl2 : L = s0 ++ Tile.Construction.Frames.Frozen.suffix
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) := by
    rw [← hl, Tile.Construction.Frames.Frozen.label]
  rcases hs with ⟨_, g, _, rfl⟩ | ⟨parity, key, p, _, rfl⟩
  · obtain ⟨pfx, rest, hpr, hlen, hD⟩ := cbp_spell_edgeStem hcb side g
    rw [hpr] at hl2
    have hl' : L = pfx ++
        (rest ++
            Tile.Construction.Frames.Frozen.suffix (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
            side)) := by
      rw [hl2, String.append_assoc]
    exact false_of_edge_prefix hL hl' 8 hlen (by decide) hD
  · obtain ⟨pfx, rest, hpr, hlen, hD⟩ := cbp_route_edgeStem side parity key p
    rw [hpr] at hl2
    have hl' : L = pfx ++
        (rest ++
            Tile.Construction.Frames.Frozen.suffix (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
            side)) := by
      rw [hl2, String.append_assoc]
    exact false_of_edge_prefix hL hl' 8 hlen (by decide) hD

/-! ## RET and RET_SIDE, from the four-way source grammar -/

set_option backward.isDefEq.respectTransparency false in
theorem ret_edgeFree (j : Fin 4) {i e}
    (h : (r5Inventory.family (.ret j)).gen i e = some L) : False := by
  change
      (Tile.Construction.Frames.Frozen.family j
      Tile.Construction.Return.SourceDecomposition.base).gen i e = some L at h
  simp only [Tile.Construction.Frames.Frozen.family, Tile.Construction.Family.Family.map,
      Function.comp_apply, Tile.Construction.Frames.Frozen.tile_apply,
    Option.map_eq_some_iff] at h
  obtain ⟨k, hk, hl⟩ := h
  exact ((base_edgeHead _ _ k hk).append (Tile.Construction.Frames.Frozen.suffix j)).not_edge hL
    (by rw [← hl, Tile.Construction.Frames.Frozen.label])

set_option backward.isDefEq.respectTransparency false in
theorem retSide_edgeFree (side : Fin 3) (j : Fin 4) {i e}
    (h : (r5Inventory.family (.retSide side j)).gen i e = some L) : False := by
  change (Tile.Construction.Frames.Frozen.family j
      (Tile.Construction.Return.Side.sideBase (Tile.Construction.Return.Side.sideOfId side))).gen i
          e =
    some L at h
  simp only [Tile.Construction.Frames.Frozen.family, Tile.Construction.Family.Family.map,
      Function.comp_apply, Tile.Construction.Frames.Frozen.tile_apply,
    Option.map_eq_some_iff] at h
  obtain ⟨s1, hs1, hl⟩ := h
  exact ((sideBase_edgeHead (Tile.Construction.Return.Side.sideOfId side) _ _ s1 hs1).append
    (Tile.Construction.Frames.Frozen.suffix j)).not_edge hL
        (by rw [← hl, Tile.Construction.Frames.Frozen.label])

/-! ## Q6E (carried generated codebook) -/

end Stem

/-- **Carried (generated codebook)**: every entry of the Q6E codebook
`Tile.Construction.Prefix.EvenLabelData.labelAt` has a character separating it from the bridge-edge
stem, or is the lookup default `""`.  The same status as `Q6ECodebookCentreFree`. -/
def Q6ECodebookEdgeFree : Prop :=
  ∀ k : Nat, Head (Tile.Construction.Prefix.EvenLabelData.labelAt k) ∨
      Tile.Construction.Prefix.EvenLabelData.labelAt k = ""

section Q6E

variable {L : String} (hL : ∃ tail, L = edgeStem ++ tail)
include hL

set_option linter.unusedVariables false in
/-- **`.q6e` carries no bridge-edge label**, every frame.  The installed family is the
structural `Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j`, whose face labels begin with a
stem of `Tile.Construction.Prefix.EvenSourceLabels.stemsC`; every stem is prefix-incomparable with
`edgeStem`.  The codebook argument `hq6e` of the former literal family is no longer read. -/
theorem q6e_edgeFree (hq6e : Q6ECodebookEdgeFree) (j : Fin 4) {i e}
    (h : (r5Inventory.family (.q6e j)).gen i e = some L) : False := by
  change (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily j).gen i e = some L at h
  apply Tile.Construction.Prefix.EvenSourceLabels.not_prefix_of_incomp (q := edgeStem.toList)
      (by decide)
    (Tile.Construction.Prefix.EvenSourceLabels.family_stem j i e L h)
  obtain ⟨tail, rfl⟩ := hL
  rw [String.toList_append]
  exact List.prefix_append _ _

end Q6E

/-! ## §2 RACE55: the bridge-edge label pins `apex (k+1)` -/

section Race

open Tile.Construction.Intake.TailLaws (edgeLabel ApexEdgeFibre rotD_opposite)
open Tile.Construction.Intake.TailConcrete (apexTile)
open Tile.Construction.Return.RetNativeJ (rotD)
open Tile.Construction.Race.Race55Source (aIn aOut aInLabel aOutLabel nativeTile parityName)

theorem rlab_eq (fam : String) (args : List String) :
    Tile.Construction.Labels.SourceSpell.rlab fam args = "c43-r1-" ++ fam ++ "[" ++
        (String.intercalate "," args ++ "]") := by
  simp only [Tile.Construction.Labels.SourceSpell.rlab, Tile.Construction.Labels.SourceSpell.lab,
      String.append_assoc]

/-- The base spelling of a bridge edge, after the stem. -/
theorem baseSpell_apexEdge (p : Bool) (k : Fin 54) :
    Tile.Construction.Race.Race55Source.baseSpell (.apexEdge p k) =
      edgeStem ++ (parityName p ++ ("," ++ (toString k.val ++ "]"))) := by
  simp only [Tile.Construction.Race.Race55Source.baseSpell, rlab_eq, String.intercalate_cons_cons,
    String.intercalate_singleton, edgeStem]
  simp only [String.append_assoc]
  rfl

/-- **The bridge edge label, split at the stem.** -/
theorem edgeLabel_split (s : Fin 4) (par : Bool) (k : ℕ) (hk : k + 1 < 55) :
    edgeLabel s par ⟨k, by omega⟩ =
      edgeStem ++ (parityName par ++ ("," ++ (toString k ++ ("]" ++
        ("#side" ++ (toString s.val ++ Tile.Construction.Frames.Frozen.suffix 2)))))) := by
  unfold edgeLabel
  have ha : aOutLabel par ⟨k, by omega⟩ = .apexEdge par ⟨k, by omega⟩ := by
    unfold aOutLabel; rw [dif_neg (by simp; omega)]
  rw [race55_label_eq 2 (s, aOutLabel par ⟨k, by omega⟩), ha, baseSpell_apexEdge]
  simp only [String.append_assoc]

/-- A literal stem for `baseSpell bLabel`, carried through the side/frame suffix, excludes it. -/
theorem false_of_baseSpell_edge {bLabel : Tile.Construction.Race.Race55Source.BaseLabel}
    {STEM rest L : String}
    (hL : ∃ tail, L = edgeStem ++ tail) {i1 j : Fin 4}
    (hstem : Tile.Construction.Race.Race55Source.baseSpell bLabel = STEM ++ rest)
    (heq : Tile.Construction.Race.Race55Source.baseSpell bLabel ++ "#side" ++ toString i1.val ++
        Tile.Construction.Frames.Frozen.suffix j = L)
    (n : Nat) (hn1 : n ≤ STEM.toList.length) (hn2 : n ≤ edgeStem.toList.length)
    (hD : STEM.toList.take n ≠ edgeStem.toList.take n) : False := by
  have hl' : L = STEM ++ (rest ++ "#side" ++ toString i1.val ++
      Tile.Construction.Frames.Frozen.suffix j) := by
    rw [← heq, hstem]; simp [String.append_assoc]
  exact false_of_edge_prefix hL hl' n hn1 hn2 hD

/-- **Only an `apexEdge` base label can spell a bridge-edge label.** -/
theorem race55_bLabel_edge {L : String} (hL : ∃ tail, L = edgeStem ++ tail) {i1 j : Fin 4}
    {bLabel : Tile.Construction.Race.Race55Source.BaseLabel}
    (heq : Tile.Construction.Race.Race55Source.baseSpell bLabel ++ "#side" ++ toString i1.val ++
        Tile.Construction.Frames.Frozen.suffix j = L) :
    ∃ p k, bLabel = .apexEdge p k := by
  cases bLabel with
  | apexEdge p k => exact ⟨p, k, rfl⟩
  | guideFork p =>
    exfalso
    exact false_of_baseSpell_edge hL (rest := _) (STEM := "c43-r1-" ++ "guide-fork" ++ "[")
      (by simp only [Tile.Construction.Race.Race55Source.baseSpell]; exact rlab_eq _ _) heq 9
          (by decide) (by decide)
      (by decide)
  | resetTerminal p =>
    exfalso
    exact false_of_baseSpell_edge hL (rest := _) (STEM := "c43-r1-" ++ "reset-start" ++ "[")
      (by simp only [Tile.Construction.Race.Race55Source.baseSpell]; exact rlab_eq _ _) heq 9
          (by decide) (by decide)
      (by decide)
  | launchNorth p =>
    exfalso
    exact false_of_baseSpell_edge hL (rest := _) (STEM := "c43-r1-" ++ "north" ++ "[")
      (by simp only [Tile.Construction.Race.Race55Source.baseSpell]; exact rlab_eq _ _) heq 9
          (by decide) (by decide)
      (by decide)
  | centre =>
    exfalso
    exact false_of_baseSpell_edge hL (rest := _) (STEM := "c43-r1-" ++ "R5-centre-port" ++ "[")
      (by simp only [Tile.Construction.Race.Race55Source.baseSpell]; exact rlab_eq _ _) heq 9
          (by decide) (by decide)
      (by decide)
  | climb =>
    exfalso
    exact false_of_baseSpell_edge hL (rest := _) (STEM := "c43-r1-" ++ "win-climb" ++ "[")
      (by simp only [Tile.Construction.Race.Race55Source.baseSpell]; exact rlab_eq _ _) heq 9
          (by decide) (by decide)
      (by decide)
  | startEdge k =>
    exfalso
    exact false_of_baseSpell_edge hL (rest := _) (STEM := "c43-r1-" ++ "ret" ++ "[")
      (by simp only [Tile.Construction.Race.Race55Source.baseSpell,
              Tile.Construction.Labels.SourceSpell.chain]; exact rlab_eq _ _) heq 9
      (by decide) (by decide) (by decide)
  | aEntry =>
    exfalso
    exact false_of_baseSpell_edge hL (rest := _) (STEM := "c43-r1-" ++ "ret" ++ "[")
      (by simp only [Tile.Construction.Race.Race55Source.baseSpell]; exact rlab_eq _ _) heq 9
          (by decide) (by decide)
      (by decide)
  | ainEdge0 =>
    exfalso
    exact false_of_baseSpell_edge hL (rest := _) (STEM := "c43-r1-" ++ "ret" ++ "[")
      (by simp only [Tile.Construction.Race.Race55Source.baseSpell,
              Tile.Construction.Labels.SourceSpell.chain]; exact rlab_eq _ _) heq 9
      (by decide) (by decide) (by decide)

theorem aOut_ne_opposite (k : Fin 55) : (aOut k).opposite ≠ aOut k := by
  unfold aOut; split_ifs <;> decide

/-- **The only RACE55 port with `apexEdge par k` on `(aOut k).opposite` is `apex (k+1)`'s
input.** -/
theorem port_pin {r : Tile.Construction.Race.Race55Source.Role} {par : Bool} {k : ℕ}
    (hk : k + 1 < 55)
    (h : nativeTile r (aOut ⟨k, by omega⟩).opposite = some (.apexEdge par ⟨k, by omega⟩)) :
    r = .apex par ⟨k + 1, hk⟩ := by
  have hP := (Tile.Construction.Race.Race55Source.nativeTile_some_iff _ _ _).mp h
  generalize hd : (aOut ⟨k, by omega⟩).opposite = d at hP
  generalize hg : (Tile.Construction.Race.Race55Source.BaseLabel.apexEdge par ⟨k, by omega⟩) =
      g at hP
  cases hP with
  | forkGuide p => cases hg
  | forkReset p => cases hg
  | forkLaunch p => cases hg
  | claimIn => cases hg
  | claimOut => cases hg
  | ainIn => cases hg
  | ainOut => cases hg
  | startIn k'' =>
    exfalso; unfold Tile.Construction.Race.Race55Source.sInLabel at hg; split at hg <;> cases hg
  | startOut k'' =>
    exfalso; unfold Tile.Construction.Race.Race55Source.sOutLabel at hg; split at hg <;> cases hg
  | apexIn p k'' =>
    unfold aInLabel at hg
    split at hg
    · cases hg
    · injection hg with h1 h2
      have hv : k''.val = k + 1 := by
        have := congrArg Fin.val h2
        simp at this
        omega
      rw [← h1, show k'' = ⟨k + 1, hk⟩ from Fin.ext hv]
  | apexOut p k'' =>
    exfalso
    unfold aOutLabel at hg
    split at hg
    · cases hg
    · injection hg with h1 h2
      have hkk : k'' = ⟨k, by omega⟩ := Fin.ext (by have :=
                                                      congrArg Fin.val h2; simpa using this.symm)
      rw [hkk] at hd
      exact aOut_ne_opposite _ hd

end Race

/-! ## Assembly -/

/-- **`RetStripCentreSafe` from the RET source grammar**
(`Tile.Construction.Return.RetStripGrammar.labelName_safe`): every raw RET/PRB spelling, and every
stripped one except the centre index `1`, differs from the centre-port stem within its first nine
characters.  Proved through the four-way decoder `Tile.Construction.Return.RoleData.decode`, not by
reading the generated table. -/
theorem RetStripCentreSafe_sourceProof : RetStripCentreSafe :=
  fun k => Tile.Construction.Return.RetStripGrammar.labelName_safe k

end Tile.Construction.Family.FamNativeCentre

#print axioms Tile.Construction.Race.ApexEdgeSep.repr_bracket_inj_string
#print axioms Tile.Construction.Family.FamNativeCentre.RetStripCentreSafe_sourceProof