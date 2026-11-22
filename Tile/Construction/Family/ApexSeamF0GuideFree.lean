/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Family.F0
public import Tile.Construction.Prefix.ForkKeySeparation
import all Init.Prelude
import all Init.Data.Repr
import all Init.Data.ToString.Basic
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
import all Init.Data.Zero
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Cast
import all Init.Data.ByteArray.Bootstrap
import all Init.Data.ByteArray.Basic
import all Init.Data.Iterators.Consumers.Monadic.Loop
import all Init.Data.BitVec.Basic
import all Init.Data.Vector.Basic
import all Init.Data.Iterators.Basic
import all Init.GetElem

@[expose] public section


/-!
# P5 repair, R3: TRAVEL, LIFT and TDN carry no RACE55 guide label in any frame

The P5 key replacement deletes six physical tiles, `Delete6 t ↔ t = oldFork j p` with `j ≠ 2`.
Two consumers of the installed platform need every catalog frame image `frameTile s t` of a
TRAVEL, LIFT (LFT) or TDN stock tile to survive the deletion:
* `Tile.Construction.Native.KeyParams.frameTile_mem_platform` (TDN);
* `Tile.Construction.Family.InstalledTdn.frame_of_plain_tagged_mem` (TRAVEL and LFT).

They used `P5SeamRuntimePreservation.baseFamily_not_delete6`, a kernel decision over all
744,590 tagged F0 generator indices. This module replaces that decision with a structural
argument on one face.

* Every deleted key carries the RACE55 guide label `c43-r1-guide-fork[e|o,PROBE6.DONE.b1.seen1.p]`,
  framed by `j`, on its guide face (`oldFork_guide`). The frame image of `t` shows the source
  label framed by `s` on that face (`frameTile_apply`). So a source tile all of whose labels are
  `GuideFree` is never deleted (`frameTile_not_delete6`).
* A label whose literal head is prefix-incomparable with `c43-r1-guide-fork[e,P` and
  `c43-r1-guide-fork[o,P` is guide-free in every pair of frames (`GStem.guideFree`).
* A label ending in the LFT copy mode suffix `~D`/`~T` is guide-free by its last character
  (`endsMode_guideFree`).
* The structural traversals of every TRAVEL, LIFT_1 and TDN generator are copied from
  `Round3/Tile.Construction.Family.FEdgeFree` (`FLCTrv`, `FLCLft`, `FLCTdn`), with its edge stem
  replaced by the two guide heads. The components' own guide forks stem through their state names
  `TRV.`, `LFT1.` and `TDN.`, whose first character differs from `PROBE6`. The LFT.2/3 copy passes
  need no rename-stability argument: every copy label carries the mode suffix.

No stock, index type or generated table is enumerated.

Two Lean 4.33 notes:
* `simp only [d]` for these String-valued spelling definitions realizes equation lemmas under
  the default heartbeat budget, which times out. The traversals use `unfold d` and `dsimp only`
  instead.
* Literal leaves are decided by the kernel on UTF-8 bytes (`gsepB`). Kernel reduction of
  `String.toList` on a literal is quadratic in its length.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace Tile.Construction.Family.ApexSeamF0GuideFree

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-! ## The deleted keys' guide labels -/

/-- The RACE55 terminal-fork guide label carried by `oldFork j p` (frame `j`). -/
abbrev guideLabel (p : Bool) : String := Tile.Construction.Race.Race55Source.baseSpell
    (.guideFork p)

/-- The unchanged guide face of every old terminal fork (as in `P5SeamRuntimePreservation`). -/
theorem oldFork_guide (j : Fin 4) (p : Bool) :
    oldFork j p (Tile.Construction.Race.Race55Source.rot j Tile.Checker.TreeStock.xm) =
      some (Tile.Construction.Frames.Frozen.label j (guideLabel p)) := by
  fin_cases j <;> cases p <;> decide +kernel

/-- The 21-character heads `c43-r1-guide-fork[e,P` and `c43-r1-guide-fork[o,P`. -/
def guideHead (p : Bool) : String :=
  if p then "c43-r1-guide-fork[o,P" else "c43-r1-guide-fork[e,P"

theorem guideHead_prefix : ∀ p : Bool, (guideHead p).toList <+: (guideLabel p).toList := by
  decide +kernel

/-- `l` is prefix-incomparable with both guide heads. -/
def GSep (l : String) : Prop :=
  (¬ l.toList <+: (guideHead false).toList ∧ ¬ (guideHead false).toList <+: l.toList) ∧
  (¬ l.toList <+: (guideHead true).toList ∧ ¬ (guideHead true).toList <+: l.toList)

instance (l : String) : Decidable (GSep l) := by unfold GSep; infer_instance

/-- A guide-separating literal head followed by an arbitrary suffix. -/
def GStem (l : String) : Prop := ∃ h rest, GSep h ∧ l = h ++ rest

theorem GStem.lit {l : String} (h : GSep l) : GStem l := ⟨l, "", h, by simp⟩

theorem GStem.append {l : String} (h : GStem l) (x : String) : GStem (l ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩


/-! ## A linear byte-level check for `GSep`

Kernel reduction of `String.toList` on a literal is quadratic in its length, while the UTF-8
bytes are built in one linear pass. The ASCII decoder below is copied from
`Tile.Construction.Prefix.EvenCodebookAscii` (whose import closure carries the 102,405-entry Q6E
codebook). -/

/-- Decode a byte list in which every byte is ASCII; fail on any byte `≥ 128`. -/
def asciiDecode : List UInt8 → Option (List Char)
  | [] => some []
  | b :: bs => if b.toNat < 128 then (asciiDecode bs).map (Char.ofNat b.toNat :: ·) else none

theorem utf8Encode_data_toList (l : List Char) :
    l.utf8Encode.data.toList = l.flatMap String.utf8EncodeChar := by
  rw [List.utf8Encode, List.data_toByteArray, List.toList_toArray]

/-- **Transfer.** A successful ASCII decode of the UTF-8 bytes of `l` returns `l`. -/
theorem asciiDecode_flatMap :
    ∀ (l cs : List Char), asciiDecode (l.flatMap String.utf8EncodeChar) = some cs → l = cs
  | [], cs, h => by
      simp only [List.flatMap_nil, asciiDecode, Option.some.injEq] at h
      exact h
  | c :: l, cs, h => by
      rw [List.flatMap_cons] at h
      unfold String.utf8EncodeChar at h
      dsimp only at h
      split_ifs at h with h1 h2 h3
      · simp only [List.cons_append, List.nil_append, asciiDecode] at h
        have hlt : (UInt8.ofNat c.val.toNat).toNat < 128 := by
          rw [UInt8.toNat_ofNat']
          omega
        rw [if_pos hlt] at h
        obtain ⟨cs', hcs', rfl⟩ := Option.map_eq_some_iff.mp h
        rw [asciiDecode_flatMap l cs' hcs']
        have hn : (UInt8.ofNat c.val.toNat).toNat = c.toNat := by
          rw [UInt8.toNat_ofNat', Char.toNat_val]
          rw [← Char.toNat_val]
          omega
        rw [hn, Char.ofNat_toNat]
      all_goals
        simp only [List.cons_append, asciiDecode] at h
        rw [if_neg (by rw [UInt8.toNat_ofNat']; omega)] at h
        cases h

theorem asciiDecode_toList (s : String) (cs : List Char)
    (h : asciiDecode s.toByteArray.data.toList = some cs) : s.toList = cs := by
  rw [← String.utf8Encode_toList, utf8Encode_data_toList] at h
  exact asciiDecode_flatMap _ _ h

/-- Neither list is a prefix of the other. -/
def incomparable (q cs : List Char) : Bool := !(q.isPrefixOf cs) && !(cs.isPrefixOf q)

theorem guideHead_false_toList : (guideHead false).toList =
    ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r', 'k', '[',
      'e', ',', 'P'] := by decide +kernel

theorem guideHead_true_toList : (guideHead true).toList =
    ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r', 'k', '[',
      'o', ',', 'P'] := by decide +kernel

/-- The byte-level separation check run by the kernel at every literal leaf. -/
def gsepB (l : String) : Bool :=
  match asciiDecode l.toByteArray.data.toList with
  | some cs =>
    incomparable ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r',
      'k', '[', 'e', ',', 'P'] cs &&
    incomparable ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r',
      'k', '[', 'o', ',', 'P'] cs
  | none => false

theorem gsepB_spec (l : String) (h : gsepB l = true) : GSep l := by
  unfold gsepB at h
  split at h
  · rename_i cs hcs
    rw [← asciiDecode_toList l cs hcs] at h
    simp only [incomparable, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      List.isPrefixOf_iff_prefix, Bool.eq_false_iff, ne_eq] at h
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [guideHead_false_toList]; exact fun hp => h.1.2 (by simpa using hp)
    · rw [guideHead_false_toList]; exact fun hp => h.1.1 (by simpa using hp)
    · rw [guideHead_true_toList]; exact fun hp => h.2.2 (by simpa using hp)
    · rw [guideHead_true_toList]; exact fun hp => h.2.1 (by simpa using hp)
  · cases h

theorem GStem.litB {l : String} (h : gsepB l = true) : GStem l := GStem.lit (gsepB_spec l h)

/-- No frame image of `l` is a frame image of a RACE55 terminal-fork guide label. -/
def GuideFree (l : String) : Prop :=
  ∀ (s j : Fin 4) (p : Bool), Tile.Construction.Frames.Frozen.label s l ≠
      Tile.Construction.Frames.Frozen.label j (guideLabel p)

/-- **Stemmed labels are guide-free**, in every pair of frames. -/
theorem GStem.guideFree {l : String} (hl : GStem l) : GuideFree l := by
  obtain ⟨h, rest, hsep, rfl⟩ := hl
  intro s j p heq
  have hlist := congrArg String.toList heq
  simp only [Tile.Construction.Frames.Frozen.label, String.toList_append, List.append_assoc]
      at hlist
  have hh : h.toList <+: (guideLabel p).toList ++ (Tile.Construction.Frames.Frozen.suffix
      j).toList :=
    ⟨_, hlist⟩
  have hg : (guideHead p).toList <+: (guideLabel p).toList ++
      (Tile.Construction.Frames.Frozen.suffix j).toList :=
    (guideHead_prefix p).trans (List.prefix_append _ _)
  rcases List.prefix_or_prefix_of_prefix hh hg with h' | h'
  · cases p
    · exact hsep.1.1 h'
    · exact hsep.2.1 h'
  · cases p
    · exact hsep.1.2 h'
    · exact hsep.2.2 h'

/-- Both guide labels end in `]`. -/
theorem guideLabel_last : ∀ p : Bool, (guideLabel p).toList.getLast? = some ']' := by
  decide +kernel

private theorem getLast?_append_ne (l y : String) (hy : y.toList ≠ []) :
    (l ++ y).toList.getLast? = y.toList.getLast? := by
  rw [String.toList_append, List.getLast?_append_of_ne_nil _ hy]

private theorem getLast?_label (s : Fin 4) (l : String) :
    (Tile.Construction.Frames.Frozen.label s l).toList.getLast? =
      if s.val = 0 then l.toList.getLast? else (Tile.Construction.Frames.Frozen.suffix
                                                  s).toList.getLast? := by
  unfold Tile.Construction.Frames.Frozen.label
  split_ifs with h0
  · simp [Tile.Construction.Frames.Frozen.suffix, h0]
  · exact getLast?_append_ne _ _ (by simp [Tile.Construction.Frames.Frozen.suffix, h0])

/-- **Labels ending in the LFT copy mode suffix `~D`/`~T` are guide-free.** The last character
of a frame image is the mode letter (frame zero) or the frame digit; the guide image ends in `]`
or its own frame digit. Equal frames reduce to the source labels by injectivity. -/
theorem endsMode_guideFree (x : String) (mu : Bool) :
    GuideFree (x ++ "~" ++ (if mu then "T" else "D")) := by
  intro s j p heq
  have hm : (x ++ "~" ++ (if mu then "T" else "D")).toList.getLast? =
      some (if mu then 'T' else 'D') := by
    rw [getLast?_append_ne _ _ (by cases mu <;> decide)]
    cases mu <;> decide
  by_cases hsj : s = j
  · subst hsj
    have h := congrArg (fun z => z.toList.getLast?) (Tile.Construction.Frames.Frozen.label_injective
        s heq)
    rw [hm, guideLabel_last] at h
    cases mu <;> simp at h
  · have h := congrArg (fun z => z.toList.getLast?) heq
    rw [getLast?_label, getLast?_label, hm, guideLabel_last] at h
    fin_cases s <;> fin_cases j <;> cases mu
    all_goals first | exact absurd rfl hsj | (revert h; decide)

/-! ## The catalog frame action, face by face -/

/-- The catalog frame image of a frame-zero source tile
(`Tile.Construction.Native.KeyParams.frameTile`). -/
abbrev frameTile (s : Fin 4) (t : PhysicalTile 3 String) : PhysicalTile 3 String :=
  GlueLift.liftTile Tile.Construction.Family.F0TaggedCore.render
    ((FrameAction.standard String).rotateTile s
      (GlueLift.liftTile (FrameAction.tag0 String) t))

theorem frameTile_apply (s : Fin 4) (t : PhysicalTile 3 String) (d : Direction 3) :
    frameTile s t d =
      (t (((FrameAction.standard String).rotDir s).symm d)).map
          (Tile.Construction.Frames.Frozen.label s) := by
  simp only [frameTile, GlueLift.liftTile_apply, FrameAction.rotateTile_apply, Option.map_map]
  congr 1
  funext l
  simp only [Function.comp, FrameAction.tag0, FrameAction.standard_rotLabel, FrameAction.tagAdd,
    Equiv.coe_fn_mk, zero_add, Tile.Construction.Family.F0TaggedCore.render,
        Tile.Construction.Frames.Frozen.label, Tile.Construction.Frames.Frozen.suffix]
  split_ifs <;> simp [String.append_assoc]

/-- **No guide-free source tile is a deleted key in any frame.** -/
theorem frameTile_not_delete6 (s : Fin 4) (t : PhysicalTile 3 String)
    (ht : ∀ e l, t e = some l → GuideFree l) : ¬ Delete6 (frameTile s t) := by
  rintro ⟨side, p, _, he⟩
  have hf := congrFun he (Tile.Construction.Race.Race55Source.rot (side + 2)
      Tile.Checker.TreeStock.xm)
  rw [oldKey, oldFork_guide, frameTile_apply] at hf
  obtain ⟨l, hl, hlab⟩ := Option.map_eq_some_iff.mp hf
  exact ht _ l hl s (side + 2) p hlab


/-- Unfold each listed definition wherever it occurs, as often as it occurs. (`simp only` on
these String spellings would realize their equation lemmas, which times out in Lean 4.33.) -/
syntax "p5gf_unfold " "[" ident,* "]" (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| p5gf_unfold [$ids,*] $[$loc]?) => do
    let ids := ids.getElems
    let mut alt ← `(tactic| fail "p5gf_unfold: nothing to unfold")
    for id in ids.reverse do
      alt ← `(tactic| first | unfold $id:ident $[$loc]? | $alt:tactic)
    `(tactic| repeat $alt:tactic)

macro "p5gf_stem_tac" : tactic =>
  `(tactic| repeat (first | exact GStem.litB (by decide +kernel) | apply GStem.append))

/-- The guide-fork argument of a TRV guide port begins with `TRV.`. -/
theorem trv_stateName_head (s : Tile.Construction.Travel.TrvControl.State) :
    ∃ r, Tile.Construction.Travel.TrvControl.sourceStateName s = "TRV." ++ r := by
  unfold Tile.Construction.Travel.TrvControl.sourceStateName
  cases Tile.Construction.Travel.TrvControl.stateName s with
  | q c => exact ⟨"q" ++ toString c, by
      rw [← String.append_assoc]; exact congrArg (· ++ toString c) (by decide)⟩
  | header m => cases m
                · exact ⟨"HD", by decide⟩
                · exact ⟨"HT", by decide⟩
  | final k => exact ⟨"END." ++ Tile.Construction.Travel.TrvControl.renderFinalKey k, by
      rw [← String.append_assoc]
      exact congrArg (· ++ Tile.Construction.Travel.TrvControl.renderFinalKey k) (by decide)⟩

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

/-! ## Tiles and placed lists all of whose labels have a stem -/

/-- Every present face label of `t` begins with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → GStem l

/-- Every placed tile of `L` has only stemmed face labels. -/
private def AllStem (L : List (Position 3 × PhysicalTile 3 String)) : Prop :=
  ∀ x ∈ L, TileStem x.2

private theorem allStem_nil : AllStem [] := by intro x hx; simp at hx

private theorem allStem_append {a b : List (Position 3 × PhysicalTile 3 String)}
    (ha : AllStem a) (hb : AllStem b) : AllStem (a ++ b) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact ha x h
  · exact hb x h

private theorem allStem_cons {x : Position 3 × PhysicalTile 3 String}
    {l : List (Position 3 × PhysicalTile 3 String)}
    (hx : TileStem x.2) (hl : AllStem l) : AllStem (x :: l) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | h
  · exact hx
  · exact hl y h

private theorem allStem_map {α : Type} (l : List α)
    (f : α → Position 3 × PhysicalTile 3 String)
    (h : ∀ a ∈ l, TileStem (f a).2) : AllStem (l.map f) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact h a ha

private theorem allStem_flatMap {α : Type} (l : List α)
    (f : α → List (Position 3 × PhysicalTile 3 String))
    (h : ∀ a ∈ l, AllStem (f a)) : AllStem (l.flatMap f) := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  exact h a ha x hx

/-! ## TRAVEL label spellings -/

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

/-- Every north17 station port of TRAVEL begins with `c43-r1-north[north17[`. -/
private theorem trv_northPort_stem (g : NorthPort) : GStem (northPortSpell g) := by
  cases g <;> unfold northPortSpell <;> dsimp only <;> ((try simp only [← String.append_assoc]) <;>
      p5gf_unfold [northBase] <;> (try dsimp only) <;> (try simp only [← String.append_assoc])) <;>
    p5gf_stem_tac

/-- Every TRAVEL guide port begins with a literal guide/edge head. The guide-fork head runs
through the parity and the `TRV.` state-name head, so it differs from the RACE55 guide argument
`PROBE6…` at its first character. -/
private theorem trv_guidePort_stem (p : Parity) (next : Tile.Construction.Travel.TrvControl.State)
    (g : GuidePort) : GStem (guidePortSpell p next g) := by
  cases g with
  | fork =>
    obtain ⟨r, hr⟩ := trv_stateName_head next
    unfold guidePortSpell
    dsimp only
    rw [hr]
    cases p <;> unfold paritySpell <;> (try dsimp only) <;>
      (try simp only [← String.append_assoc]) <;> p5gf_stem_tac
  | _ =>
    unfold guidePortSpell
    (try dsimp only)
    (try simp only [← String.append_assoc])
    p5gf_stem_tac

private theorem trv_resetStartSpell_stem (p : Parity)
    (s : Tile.Construction.Travel.TrvControl.State) :
    GStem (resetStartSpell p s) := by
  ((try simp only [← String.append_assoc]) <;> p5gf_unfold [resetStartSpell] <;>
      (try dsimp only) <;> (try simp only [← String.append_assoc])); p5gf_stem_tac

private theorem trv_resetStart_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    GStem (resetStart p k) := by
  ((try simp only [← String.append_assoc]) <;> p5gf_unfold [resetStart] <;> (try dsimp only) <;>
      (try simp only [← String.append_assoc])); p5gf_stem_tac

/-- A keyed route label stems as soon as its `c43-r1-<family>` head separates. -/
private theorem trv_routeLabel_stem (k : Tile.Construction.Travel.TrvKey.Key) (family : String)
    (fields : List String) (h : GSep ("c43-r1-" ++ family)) :
    GStem (routeLabel k family fields) := by
  ((try simp only [← String.append_assoc]) <;> p5gf_unfold [routeLabel, keyed] <;>
      (try dsimp only) <;> (try simp only [← String.append_assoc]))
  repeat (first | exact GStem.lit h | apply GStem.append)

private theorem trv_tailEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Nat) :
    GStem (tailEdge p k i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc]) <;> p5gf_unfold [tailEdge, routeLabel, keyed] <;> (try dsimp only) <;>
      (try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc])); p5gf_stem_tac
private theorem trv_tailFork_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    GStem (tailFork p k) := trv_routeLabel_stem _ _ _ (by decide)
private theorem trv_lowerStart_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key)
    (b : Bool) :
    GStem (lowerStart p k b) := trv_routeLabel_stem _ _ _ (by decide)
private theorem trv_lowerEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (b : Bool)
    (i : Nat) :
    GStem (lowerEdge p k b i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc]) <;> p5gf_unfold [lowerEdge, routeLabel, keyed] <;>
      (try dsimp only) <;> (try simp only [String.intercalate_cons_cons,
      String.intercalate_singleton, ← String.append_assoc])); p5gf_stem_tac
private theorem trv_westIn_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    GStem (westIn p k) := trv_routeLabel_stem _ _ _ (by decide)
private theorem trv_westEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Nat) :
    GStem (westEdge p k i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc]) <;> p5gf_unfold [westEdge, routeLabel, keyed] <;> (try dsimp only) <;>
      (try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc])); p5gf_stem_tac
private theorem trv_westArrive_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    GStem (westArrive p k) := trv_routeLabel_stem _ _ _ (by decide)
private theorem trv_upperStart_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    GStem (upperStart p k) := trv_routeLabel_stem _ _ _ (by decide)
private theorem trv_headEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Nat) :
    GStem (headEdge p k i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc]) <;> p5gf_unfold [headEdge, routeLabel, keyed] <;> (try dsimp only) <;>
      (try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc])); p5gf_stem_tac

/-- Every receiver launch (TRV, DELAY, TDM, TDN) is a north17 `lo` port. -/
private theorem trv_nextLaunch_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    GStem (nextLaunch p k) := by
  cases k <;>
    ((try simp only [← String.append_assoc]) <;> p5gf_unfold [nextLaunch, trvLaunch, delayLaunch,
        tdmLaunch, tdnLaunch, northPortSpell, northBase,
            Tile.Construction.Passes.Delay.NorthSpelling.spell,
        Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
            Tile.Construction.Passes.Delay.NorthSpelling.northBase,
        Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
            Tile.Construction.Passes.Tdm.North.baseLab,
        Tile.Construction.Passes.Tdm.North.rawLab,
            Tile.Construction.Passes.Tdm.Core.modeSpell] <;> (try dsimp only) <;>
        (try simp only [← String.append_assoc])) <;> p5gf_stem_tac

end TRV

/-! ## TRAVEL station tiles -/

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl
open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore
  Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide
      Tile.Construction.Travel.TrvStation

private theorem trv_tile2_stem (d₁ : Direction 3) (g₁ : String) (d₂ : Direction 3) (g₂ : String)
    (h₁ : GStem g₁) (h₂ : GStem g₂) : TileStem (tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [tile2] at h
  split_ifs at h <;> cases h <;> assumption

private theorem trv_readerTile_stem (p : Parity) (s : State) (b : Bool) (r : Role) :
    TileStem (readerTile p s b r) := by
  intro e l h
  cases r <;> simp only [readerTile] at h <;> split_ifs at h <;> cases h <;>
    exact trv_northPort_stem _

private theorem trv_rawStorePiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (rawStorePiece p s b) := by
  have hn := trv_northPort_stem
  unfold rawStorePiece
  dsimp only
  refine allStem_append (allStem_append (allStem_append (allStem_append
    (allStem_cons ?_ allStem_nil) ?_) (allStem_cons ?_ (allStem_cons ?_ allStem_nil)))
    (allStem_map _ _ ?_)) ?_
  · dsimp only [startTile]; split_ifs <;> exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · split_ifs
    · exact allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) allStem_nil
    · exact allStem_nil
  · exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · intro i _; exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · split_ifs
    · simp only [oddTerminal]
      repeat (first | exact allStem_nil |
        exact allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ‹_› |
        refine allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ?_)
    · simp only [evenTerminal]
      repeat (first | exact allStem_nil |
        refine allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ?_)

private theorem trv_changedStoreTile_stem (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : TileStem t) :
    TileStem (changedStoreTile p s b q t) := by
  intro e l h
  simp only [changedStoreTile] at h
  split_ifs at h
  · cases h; exact trv_northPort_stem _
  · cases h; exact trv_northPort_stem _
  · exact ht e l h

private theorem trv_nativeStorePiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (nativeStorePiece p s b) := by
  unfold nativeStorePiece
  dsimp only
  apply allStem_flatMap
  intro x hx
  obtain ⟨q, t⟩ := x
  have ht : TileStem t := trv_rawStorePiece_stem p s b _ hx
  dsimp only
  split_ifs
  · exact allStem_cons (trv_tile2_stem _ _ _ _ (trv_northPort_stem _) (trv_northPort_stem _))
      (allStem_cons (trv_changedStoreTile_stem p s b q t ht) allStem_nil)
  · exact allStem_cons (trv_changedStoreTile_stem p s b q t ht) allStem_nil

private theorem trv_returnTile_stem (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileStem (returnTile p s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> cases h <;> exact trv_northPort_stem _

private theorem trv_changedReturnTile_stem (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileStem (changedReturnTile p s b i) := by
  intro e l h
  simp only [changedReturnTile] at h
  split_ifs at h
  · cases h; exact trv_northPort_stem _
  · cases h; exact trv_northPort_stem _
  · exact trv_returnTile_stem p s b i e l h

private theorem trv_changedLoTile_stem (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : TileStem t) :
    TileStem (changedLoTile p s b q t) := by
  intro e l h
  simp only [changedLoTile] at h
  split_ifs at h
  all_goals first
    | (cases h; done)
    | (cases h; exact trv_guidePort_stem _ _ _)
    | exact ht e l h

private theorem trv_nativeReturnPiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (nativeReturnPiece p s b) := by
  have hn := trv_northPort_stem
  unfold nativeReturnPiece
  refine allStem_append ?_ ?_
  · unfold nativeReturnPath
    dsimp only
    apply allStem_flatMap
    intro i _
    split_ifs
    · exact allStem_cons (trv_changedReturnTile_stem p s b i)
        (allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) allStem_nil)
    · exact allStem_cons (trv_changedReturnTile_stem p s b i) allStem_nil
  · apply allStem_map
    intro x hx
    obtain ⟨q, t⟩ := x
    apply trv_changedLoTile_stem
    have hl : AllStem (if p = .odd then oddLoTail p s b else evenLoTail p s b) := by
      split_ifs
      · simp only [oddLoTail]
        exact allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) allStem_nil
      · simp only [evenLoTail]
        repeat (first | exact allStem_nil |
          refine allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ?_)
    exact hl _ hx

private theorem trv_guideTile_stem (p : Parity) (next : State) (i : Fin 63) :
    TileStem (guideTile p next i) := by
  intro e l h
  simp only [guideTile] at h
  split_ifs at h <;> cases h <;> exact trv_guidePort_stem _ _ _

private theorem trv_forkTile_stem (p : Parity) (s : State) (b : Bool) :
    TileStem (forkTile p s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h <;> cases h
  · exact trv_guidePort_stem _ _ _
  · exact trv_northPort_stem _
  · exact trv_resetStartSpell_stem _ _

/-- Every placed tile of a TRAVEL station has only stemmed labels. -/
private theorem trv_stationPiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (stationPiece p s b) := by
  unfold stationPiece nativeStationPiece
  refine allStem_append (allStem_append (allStem_append (allStem_append ?_ ?_) ?_) ?_)
    (allStem_cons (trv_forkTile_stem p s b) allStem_nil)
  · unfold readerPiece
    exact allStem_map _ _ (fun r _ => trv_readerTile_stem p s b r)
  · exact trv_nativeStorePiece_stem p s b
  · exact trv_nativeReturnPiece_stem p s b
  · unfold guidePiece
    exact allStem_map _ _ (fun i _ => trv_guideTile_stem p _ i)

end TRVStation

/-! ## TRAVEL keyed return routes -/

section TRVRoute

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

private theorem trv_serialTile_stem (xs : List Pt) (producer : Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length)
    (hin : GStem incoming) (hedge : ∀ n, GStem (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → GStem g) :
    TileStem (serialTile xs producer incoming edge finalPort i) := by
  intro e l h
  simp only [serialTile] at h
  cases finalPort with
  | none =>
    split_ifs at h
    all_goals first
      | (cases h; exact hin)
      | (cases h; exact hedge _)
      | (simp only at h; split_ifs at h; cases h; exact hedge _)
  | some dg =>
    obtain ⟨d₀, g₀⟩ := dg
    split_ifs at h
    all_goals first
      | (cases h; exact hin)
      | (cases h; exact hedge _)
      | (simp only at h; split_ifs at h; cases h; exact hedge _)
      | (simp only at h; split_ifs at h; cases h; exact hfin d₀ _ rfl)

private theorem trv_serialPiece_stem (xs : List Pt) (producer : Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (hin : GStem incoming) (hedge : ∀ n, GStem (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → GStem g) :
    AllStem (serialPiece xs producer incoming edge finalPort) := by
  unfold serialPiece
  exact allStem_map _ _ (fun i _ =>
    trv_serialTile_stem xs producer incoming edge finalPort i hin hedge hfin)

private theorem trv_twoTile_stem (a b : String) (ha : GStem a) (hb : GStem b) :
    TileStem (fun e : Direction 3 =>
      if e = xp then some a else if e = xm then some b else none) := by
  intro e l h
  simp only at h
  split_ifs at h <;> cases h <;> assumption

private theorem trv_westTile_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key)
    (i : Fin 30) :
    TileStem (westTile p k i) := by
  unfold westTile
  apply trv_twoTile_stem
  · split
    · exact trv_westIn_stem _ _
    · exact trv_westEdge_stem _ _ _
  · split
    · exact trv_westEdge_stem _ _ _
    · exact trv_westArrive_stem _ _

private theorem trv_threeTile_stem (a b c : String) (ha : GStem a) (hb : GStem b) (hc : GStem c) :
    TileStem (fun e : Direction 3 =>
      if e = xp then some a else if e = zm then some b
      else if e = zp then some c else none) := by
  intro e l h
  simp only at h
  split_ifs at h <;> cases h <;> assumption

/-- Every placed tile of a TRAVEL keyed return route has only stemmed labels. -/
private theorem trv_routePiece_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key)
    (n0 : Fin 5) :
    AllStem (routePiece p k n0) := by
  unfold routePiece
  dsimp only
  refine allStem_append (allStem_append (allStem_append ?_ ?_) ?_) ?_
  · unfold tailPiece
    exact trv_serialPiece_stem _ _ _ _ _ (trv_resetStart_stem p k)
      (trv_tailEdge_stem p k) (by intro d g h; cases h; exact trv_tailFork_stem p k)
  · exact allStem_cons (trv_threeTile_stem _ _ _ (trv_tailFork_stem p k)
      (trv_lowerStart_stem p k true) (trv_upperStart_stem p k)) allStem_nil
  · apply allStem_flatMap
    intro j _
    unfold segmentPiece
    dsimp only
    refine allStem_append (allStem_append ?_ ?_) ?_
    · unfold lowerPiece
      exact trv_serialPiece_stem _ _ _ _ _ (trv_lowerStart_stem p k _)
        (trv_lowerEdge_stem p k _) (by intro d g h; cases h; exact trv_westIn_stem p k)
    · unfold westPiece
      exact allStem_map _ _ (fun i _ => trv_westTile_stem p k i)
    · exact allStem_cons (trv_threeTile_stem _ _ _ (trv_westArrive_stem p k)
        (trv_lowerStart_stem p k false) (trv_upperStart_stem p k)) allStem_nil
  · unfold headPiece
    exact trv_serialPiece_stem _ _ _ _ _ (trv_upperStart_stem p k)
      (trv_headEdge_stem p k) (by intro d g h; cases h; exact trv_nextLaunch_stem p k)

end TRVRoute

/-- **TRAVEL face labels are stemmed.** Every stock tile of the frame-zero TRAVEL family
(stations and the eleven keyed return routes) has only guide-separated stems. -/
theorem trv_stem :
    ∀ t ∈ Tile.Construction.Travel.TrvFamily.trvFamily.stock, TileStem t := by
  intro t ht
  rcases (Tile.Construction.Travel.TrvFamily.mem_trvFamily_stock_iff t).mp ht with hs | hr
  · obtain ⟨p, u, b, q, hm⟩ := (Tile.Construction.Travel.TrvStation.mem_stationFamily_stock_iff
      t).mp hs
    exact trv_stationPiece_stem p u b (q, t) hm
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hr
    exact trv_routePiece_stem i.1.1 i.1.2.1 i.1.2.2 _ (List.getElem_mem i.2.isLt)

end FLCTrv

namespace FLCLft

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lft1Control
open Tile.Construction.Passes.Lift.Lft1Spelling
open Tile.Construction.Passes.Lift.Lft1Reader
open Tile.Construction.Passes.Lift.Lft1Store
open Tile.Construction.Passes.Lift.Lft1Return
open Tile.Construction.Passes.Lift.Lft1Guide
open Tile.Construction.Passes.Lift.Lft1Station
open Tile.Construction.Passes.Lift.Lft1Route
open Tile.Construction.Passes.Lift.Lft1Shear

/-- The guide-fork argument of a LIFT_1 guide port begins with `LFT1.`. -/
theorem lft_stateName_head (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    ∃ r, Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s = "LFT1." ++ r := by
  unfold Tile.Construction.Passes.Lift.Lft1Control.sourceStateName
  cases Tile.Construction.Passes.Lift.Lft1Control.stateName s with
  | q c => exact ⟨"q" ++ toString c, by
      rw [← String.append_assoc]; exact congrArg (· ++ toString c) (by decide)⟩
  | header => exact ⟨"H", by decide⟩
  | final k => exact ⟨"END." ++ Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey k, by
      rw [← String.append_assoc]
      exact congrArg (· ++ Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey k) (by decide)⟩

/-! ## LIFT_1 source labels -/

private theorem northPort_lstem (g : NorthPort) : GStem (northPortSpell g) := by
  cases g <;>
    ((try simp only [← String.append_assoc]) <;> p5gf_unfold [northPortSpell, northBase] <;>
        (try dsimp only) <;> (try simp only [← String.append_assoc])) <;>
    p5gf_stem_tac

private theorem guidePort_lstem (p : Parity) (q : State) (g : GuidePort) :
    GStem (guidePortSpell p q g) := by
  cases g with
  | fork =>
    obtain ⟨r, hr⟩ := lft_stateName_head q
    unfold guidePortSpell
    (try dsimp only)
    rw [hr]
    cases p <;> unfold paritySpell <;> (try dsimp only) <;>
      (try simp only [← String.append_assoc]) <;> p5gf_stem_tac
  | _ =>
    unfold guidePortSpell
    (try dsimp only)
    (try simp only [← String.append_assoc])
    p5gf_stem_tac

private theorem resetStartSpell_lstem (p : Parity) (q : State) :
    GStem (resetStartSpell p q) := by
  (p5gf_unfold [resetStartSpell] <;> (try dsimp only)); p5gf_stem_tac

private theorem resetStart_lstem (p : Parity) (k : RouteKey) : GStem (resetStart p k) := by
  (p5gf_unfold [resetStart] <;> (try dsimp only)); p5gf_stem_tac

private theorem tailEdge_lstem (p : Parity) (k : RouteKey) (i : Nat) : GStem (tailEdge p k i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc]) <;> p5gf_unfold [tailEdge, routeLabel, keyed] <;> (try dsimp only) <;>
      (try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc])); p5gf_stem_tac

private theorem tailFork_lstem (p : Parity) (k : RouteKey) : GStem (tailFork p k) := by
  (p5gf_unfold [tailFork, routeLabel, keyed] <;> (try dsimp only)); p5gf_stem_tac

private theorem lowerStart_lstem (p : Parity) (k : RouteKey) (first : Bool) :
    GStem (lowerStart p k first) := by
  (p5gf_unfold [lowerStart, routeLabel, keyed] <;> (try dsimp only)); p5gf_stem_tac

private theorem lowerEdge_lstem (p : Parity) (k : RouteKey) (first : Bool) (i : Nat) :
    GStem (lowerEdge p k first i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc]) <;> p5gf_unfold [lowerEdge, routeLabel, keyed] <;>
      (try dsimp only) <;> (try simp only [String.intercalate_cons_cons,
      String.intercalate_singleton, ← String.append_assoc])); p5gf_stem_tac

private theorem westIn_lstem (p : Parity) (k : RouteKey) : GStem (westIn p k) := by
  (p5gf_unfold [westIn, routeLabel, keyed] <;> (try dsimp only)); p5gf_stem_tac

private theorem westEdge_lstem (p : Parity) (k : RouteKey) (i : Nat) : GStem (westEdge p k i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc]) <;> p5gf_unfold [westEdge, routeLabel, keyed] <;> (try dsimp only) <;>
      (try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc])); p5gf_stem_tac

private theorem westArrive_lstem (p : Parity) (k : RouteKey) : GStem (westArrive p k) := by
  (p5gf_unfold [westArrive, routeLabel, keyed] <;> (try dsimp only)); p5gf_stem_tac

private theorem upperStart_lstem (p : Parity) (k : RouteKey) : GStem (upperStart p k) := by
  (p5gf_unfold [upperStart, routeLabel, keyed] <;> (try dsimp only)); p5gf_stem_tac

private theorem headEdge_lstem (p : Parity) (k : RouteKey) (i : Nat) : GStem (headEdge p k i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc]) <;> p5gf_unfold [headEdge, routeLabel, keyed] <;> (try dsimp only) <;>
      (try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc])); p5gf_stem_tac

private theorem route_nextLaunch_lstem (p : Parity) (k : RouteKey) :
    GStem (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p k) := by
  (p5gf_unfold
      [Tile.Construction.Passes.Lift.Lft1Route.nextLaunch] <;> (try dsimp only)); p5gf_stem_tac

private theorem shearLabel_lstem (g : String) (k : Nat) : GStem (shearLabel g k) := by
  (p5gf_unfold [shearLabel] <;> (try dsimp only)); p5gf_stem_tac

/-! ## Face predicates on tiles and placed lists -/

/-- Every present face of `t` carries a label satisfying `P`. -/
def TileIn (P : String → Prop) (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → P l

/-- Every placed tile of `xs` satisfies `TileIn P`. -/
private def AllIn (P : String → Prop) (xs : List Move) : Prop := ∀ x ∈ xs, TileIn P x.2

section Generic
variable {P : String → Prop}

private theorem allIn_nil : AllIn P [] := by simp [AllIn]

private theorem allIn_cons {x : Move} {xs : List Move} :
    AllIn P (x :: xs) ↔ TileIn P x.2 ∧ AllIn P xs := by simp [AllIn]

private theorem allIn_append {xs ys : List Move} :
    AllIn P (xs ++ ys) ↔ AllIn P xs ∧ AllIn P ys := by
  simp only [AllIn, List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

private theorem allIn_map {α : Type} (f : α → Move) (xs : List α) :
    AllIn P (xs.map f) ↔ ∀ a ∈ xs, TileIn P (f a).2 := by simp [AllIn]

private theorem allIn_flatMap {α : Type} (f : α → List Move) (xs : List α) :
    AllIn P (xs.flatMap f) ↔ ∀ a ∈ xs, AllIn P (f a) := by
  simp only [AllIn, List.mem_flatMap]
  exact ⟨fun h a ha x hx => h x ⟨a, ha, hx⟩, fun h x ⟨a, ha, hx⟩ => h a ha x hx⟩

private theorem tileIn_tile2 (d₁ : Direction 3) (g₁ : String) (d₂ : Direction 3) (g₂ : String)
    (h₁ : P g₁) (h₂ : P g₂) : TileIn P (tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [tile2] at h
  split_ifs at h <;> cases h <;> assumption

private theorem tileIn_setFace (t : PhysicalTile 3 String) (d : Direction 3) (g : Option String)
    (ht : TileIn P t) (hg : ∀ l, g = some l → P l) : TileIn P (setFace t d g) := by
  intro e l h
  simp only [setFace] at h
  split_ifs at h
  · exact hg l h
  · exact ht e l h

/-! ### The +7 shear -/

variable (hsh : ∀ g k, P (shearLabel g k))
include hsh

private theorem tileIn_bridgeTile (g : String) (up : Bool) (k : Fin 7) :
    TileIn P (bridgeTile g up k) := by
  intro e l h
  simp only [bridgeTile] at h
  split_ifs at h <;> cases h <;> exact hsh _ _

private theorem allIn_bridgeMoves (a b : Move) (g : String) (up : Bool) :
    AllIn P (bridgeMoves a b g up) := by
  simp only [bridgeMoves, allIn_map]
  intro k _
  exact tileIn_bridgeTile hsh g up k

private theorem tileIn_beforeBridge (a : Move) (g : String) (up : Bool) (ha : TileIn P a.2) :
    TileIn P (beforeBridge a g up).2 :=
  tileIn_setFace _ _ _ ha (by rintro l ⟨⟩; exact hsh _ _)

private theorem tileIn_afterBridge (b : Move) (g : String) (up : Bool) (hb : TileIn P b.2) :
    TileIn P (afterBridge b g up).2 :=
  tileIn_setFace _ _ _ (tileIn_setFace _ _ _ hb (by rintro l ⟨⟩))
    (by rintro l ⟨⟩; exact hsh _ _)

private theorem allIn_shearGo (oldPrev shiftedPrev : Move) (xs : List Move)
    (hprev : TileIn P shiftedPrev.2) (hxs : AllIn P xs) :
    AllIn P (shearGo oldPrev shiftedPrev xs) := by
  induction xs generalizing oldPrev shiftedPrev with
  | nil => simpa [shearGo, AllIn] using hprev
  | cons cur rest ih =>
    rw [allIn_cons] at hxs
    have hnext : TileIn P (shifted cur).2 := hxs.1
    simp only [shearGo]
    split
    · rw [allIn_append, allIn_cons]
      exact ⟨⟨tileIn_beforeBridge hsh _ _ _ hprev, allIn_bridgeMoves hsh _ _ _ _⟩,
        ih _ _ (tileIn_afterBridge hsh _ _ _ hnext) hxs.2⟩
    · split
      · rw [allIn_append, allIn_cons]
        exact ⟨⟨tileIn_beforeBridge hsh _ _ _ hprev, allIn_bridgeMoves hsh _ _ _ _⟩,
          ih _ _ (tileIn_afterBridge hsh _ _ _ hnext) hxs.2⟩
      · rw [allIn_cons]
        exact ⟨hprev, ih _ _ hnext hxs.2⟩

/-- The source shear adds only its private bridge labels. -/
private theorem allIn_shearMoves (xs : List Move) (hxs : AllIn P xs) :
    AllIn P (shearMoves xs) := by
  cases xs with
  | nil => exact allIn_nil
  | cons first rest =>
    rw [allIn_cons] at hxs
    exact allIn_shearGo hsh _ _ _ hxs.1 hxs.2

end Generic

/-! ## LIFT_1 stations -/

/-- Close a `TileIn GStem` goal for a two-face tile of north17 ports. -/
macro "p5gf_north2_tac" : tactic =>
  `(tactic| exact tileIn_tile2 _ _ _ _ (northPort_lstem _) (northPort_lstem _))

private theorem tileIn_readerTile (p : Parity) (s : State) (b : Bool) (role : Role) :
    TileIn GStem (readerTile p s b role) := by
  intro e l h
  cases role <;> simp only [readerTile] at h <;> split_ifs at h <;> cases h <;>
    exact northPort_lstem _

private theorem allIn_readerPiece (p : Parity) (s : State) (b : Bool) :
    AllIn GStem (readerPiece p s b) := by
  simp only [readerPiece, allIn_map]
  intro role _
  exact tileIn_readerTile p s b role

private theorem allIn_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    AllIn GStem (rawStorePiece p s b) := by
  cases p <;>
    simp only [rawStorePiece, oddTerminal, evenTerminal, startTile, startSecondTile,
      bridgeStartTile, northCornerTile, northRunTile, reduceCtorEq, ↓reduceIte,
      allIn_append, allIn_cons, allIn_nil, allIn_map, and_true] <;>
    and_intros <;>
    first
      | exact tileIn_tile2 _ _ _ _ (northPort_lstem _) (northPort_lstem _)
      | (intro i _; exact tileIn_tile2 _ _ _ _ (northPort_lstem _) (northPort_lstem _))

private theorem tileIn_changedStoreTile (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (ht : TileIn GStem t) :
    TileIn GStem (changedStoreTile p s b q t) := by
  intro e l h
  simp only [changedStoreTile] at h
  split_ifs at h
  · cases h; exact northPort_lstem _
  · cases h; exact northPort_lstem _
  · exact ht e l h

private theorem allIn_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    AllIn GStem (nativeStorePiece p s b) := by
  simp only [nativeStorePiece, allIn_flatMap]
  rintro ⟨q, t⟩ hmem
  have ht : TileIn GStem t := allIn_rawStorePiece p s b _ hmem
  have htr := tileIn_changedStoreTile p s b q t ht
  dsimp only
  split
  · exact allIn_cons.mpr ⟨by simp only [storeBridge]; p5gf_north2_tac,
      allIn_cons.mpr ⟨htr, allIn_nil⟩⟩
  · exact allIn_cons.mpr ⟨htr, allIn_nil⟩

private theorem tileIn_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileIn GStem (returnTile p s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> cases h <;> exact northPort_lstem _

private theorem tileIn_changedReturnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileIn GStem (changedReturnTile p s b i) := by
  intro e l h
  simp only [changedReturnTile] at h
  split_ifs at h
  · cases h; exact northPort_lstem _
  · cases h; exact northPort_lstem _
  · exact tileIn_returnTile p s b i e l h

private theorem tileIn_changedLoTile (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (ht : TileIn GStem t) :
    TileIn GStem (changedLoTile p s b q t) := by
  intro e l h
  simp only [changedLoTile] at h
  split_ifs at h <;>
    first | (cases h; exact guidePort_lstem _ _ _) | exact ht e l h

private theorem allIn_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    AllIn GStem (nativeReturnPiece p s b) := by
  simp only [nativeReturnPiece, allIn_append]
  constructor
  · simp only [nativeReturnPath, allIn_flatMap]
    intro i _
    try dsimp only
    split
    · exact allIn_cons.mpr ⟨tileIn_changedReturnTile p s b i,
        allIn_cons.mpr ⟨by simp only [returnBridge]; p5gf_north2_tac, allIn_nil⟩⟩
    · exact allIn_cons.mpr ⟨tileIn_changedReturnTile p s b i, allIn_nil⟩
  · cases p <;>
      simp only [oddLoTail, evenLoTail, reduceCtorEq, ↓reduceIte, allIn_map,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] <;>
      and_intros <;>
      exact tileIn_changedLoTile _ _ _ _ _ (by p5gf_north2_tac)

private theorem tileIn_guideTile (p : Parity) (q : State) (i : Fin 63) :
    TileIn GStem (guideTile p q i) := by
  intro e l h
  simp only [guideTile] at h
  split_ifs at h <;> cases h <;> exact guidePort_lstem _ _ _

private theorem tileIn_forkTile (p : Parity) (s : State) (b : Bool) :
    TileIn GStem (forkTile p s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h
  · cases h; exact guidePort_lstem _ _ _
  · cases h; exact northPort_lstem _
  · cases h; exact resetStartSpell_lstem _ _

/-- Every face of a LIFT_1 source station carries a rename-stable stem. -/
private theorem allIn_stationPiece (p : Parity) (s : State) (b : Bool) :
    AllIn GStem (stationPiece p s b) := by
  simp only [stationPiece, nativeStationPiece, allIn_append, allIn_cons, allIn_nil,
    and_true]
  refine ⟨⟨⟨⟨allIn_readerPiece p s b, allIn_nativeStorePiece p s b⟩,
    allIn_nativeReturnPiece p s b⟩, ?_⟩, tileIn_forkTile p s b⟩
  simp only [guidePiece, allIn_map]
  intro i _
  exact tileIn_guideTile p _ i

/-! ## LIFT_1 keyed routes -/

/-- A serial route tile carries only its incoming label, an edge label, or
its final port label. -/
private theorem tileIn_serialTile {P : String → Prop}
    (xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (incoming : String) (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length) (hin : P incoming) (hedge : ∀ n, P (edge n))
    (hfinal : ∀ d g, finalPort = some (d, g) → P g) :
    TileIn P (serialTile xs producer incoming edge finalPort i) := by
  intro e l h
  simp only [serialTile] at h
  split at h
  · cases h
    split
    · exact hin
    · exact hedge _
  · split at h
    · rename_i d g hof
      split at h
      · cases h
        split at hof
        · cases hof; exact hedge _
        · exact hfinal _ _ hof
      · cases h
    · cases h

private theorem allIn_serialPiece {P : String → Prop}
    (xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (incoming : String) (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (hin : P incoming) (hedge : ∀ n, P (edge n))
    (hfinal : ∀ d g, finalPort = some (d, g) → P g) :
    AllIn P (serialPiece xs producer incoming edge finalPort) := by
  simp only [serialPiece, allIn_map]
  intro i _
  exact tileIn_serialTile xs producer incoming edge finalPort i hin hedge hfinal

/-- Every face of a LIFT_1 keyed route of any length carries a rename-stable
stem. -/
private theorem allIn_routePieceN (p : Parity) (k : RouteKey) (n : Nat) :
    AllIn GStem (routePieceN p k n) := by
  simp only [routePieceN, allIn_append, allIn_cons, allIn_nil, and_true, allIn_flatMap]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · apply allIn_serialPiece
    · exact resetStart_lstem p k
    · exact tailEdge_lstem p k
    · intro d g hdg; cases hdg; exact tailFork_lstem p k
  · intro e l h
    simp only [tailForkTile] at h
    split_ifs at h <;> cases h
    · exact tailFork_lstem p k
    · exact lowerStart_lstem p k true
    · exact upperStart_lstem p k
  · intro i _
    simp only [segmentPiece, allIn_append, allIn_cons, allIn_nil, and_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · apply allIn_serialPiece
      · exact lowerStart_lstem p k _
      · exact lowerEdge_lstem p k _
      · intro d g hdg; cases hdg; exact westIn_lstem p k
    · simp only [westPiece, allIn_map]
      intro w _ e l h
      have hin : GStem (if w.val = 0 then westIn p k else westEdge p k (w.val - 1)) := by
        split
        · exact westIn_lstem p k
        · exact westEdge_lstem p k _
      have hout : GStem (if _h : w.val + 1 < 30 then westEdge p k w.val
          else westArrive p k) := by
        split
        · exact westEdge_lstem p k _
        · exact westArrive_lstem p k
      unfold westTile at h
      dsimp only at h
      split at h
      · cases h; exact hin
      · split at h
        · cases h; exact hout
        · cases h
    · intro e l h
      simp only [middleForkTile] at h
      split_ifs at h <;> cases h
      · exact westArrive_lstem p k
      · exact lowerStart_lstem p k false
      · exact upperStart_lstem p k
  · apply allIn_serialPiece
    · exact upperStart_lstem p k
    · exact headEdge_lstem p k
    · intro d g hdg; cases hdg; exact route_nextLaunch_lstem p k

/-! ## LFT.2/3 copy passes

Every copy label is `copySpell j mu ℓ`, which ends in the mode suffix `~D`/`~T`
(`endsMode_guideFree`), whatever the renamed source `ℓ` is. The receiver launch is either
mode-suffixed (pass 2) or a TRAVEL north17 port (pass 3), and the shear adds only its
`c43-r1-shear[` bridge labels. No rename-stability argument is needed. -/

private theorem copySpell_guideFree (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    (l : String) : GuideFree (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu l) := by
  unfold Tile.Construction.Passes.Lift.CopyFamily.copySpell
      Tile.Construction.Passes.Lift.CopyFamily.modeSpell
      Tile.Construction.Passes.Lift.CopyFamily.modeName
  exact endsMode_guideFree _ mu

private theorem tileIn_copyTile (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    (t : PhysicalTile 3 String) :
        TileIn GuideFree (Tile.Construction.Passes.Lift.CopyFamily.copyTile j mu t) := by
  intro e l h
  unfold Tile.Construction.Passes.Lift.CopyFamily.copyTile at h
  obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact copySpell_guideFree j mu a

private theorem allIn_copyMap (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    (xs : List Move) :
    AllIn GuideFree (xs.map fun (q, t) => (q, Tile.Construction.Passes.Lift.CopyFamily.copyTile j mu
                                            t)) := by
  rw [allIn_map]
  rintro ⟨q, t⟩ _
  exact tileIn_copyTile j mu t

private theorem allIn_setLastLaunch {P : String → Prop} (xs : List Move) (launch : String)
    (hxs : AllIn P xs) (hl : P launch) :
    AllIn P (Tile.Construction.Passes.Lift.CopyFamily.setLastLaunch xs launch) := by
  induction xs with
  | nil => exact allIn_nil
  | cons a rest ih =>
    rw [allIn_cons] at hxs
    cases rest with
    | nil =>
      simp only [Tile.Construction.Passes.Lift.CopyFamily.setLastLaunch]
      exact allIn_cons.mpr ⟨tileIn_setFace _ _ _ hxs.1 (by rintro l ⟨⟩; exact hl), allIn_nil⟩
    | cons b tail =>
      simp only [Tile.Construction.Passes.Lift.CopyFamily.setLastLaunch]
      exact allIn_cons.mpr ⟨hxs.1, ih hxs.2⟩

private theorem copy_nextLaunch_guideFree (p : Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) :
        GuideFree (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p j mu) := by
  unfold Tile.Construction.Passes.Lift.CopyFamily.nextLaunch
  split
  · unfold Tile.Construction.Passes.Lift.CopyFamily.modeSpell
      Tile.Construction.Passes.Lift.CopyFamily.modeName
    exact endsMode_guideFree _ mu
  · unfold Tile.Construction.Travel.TrvRoute.trvLaunch
    exact (FLCTrv.trv_northPort_stem _).guideFree

private theorem allIn_copyOrderedPass (p : Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (bits : List Bool) :
    AllIn GuideFree (Tile.Construction.Passes.Lift.CopyFamily.orderedPass p j mu bits) := by
  simp only [Tile.Construction.Passes.Lift.CopyFamily.orderedPass, allIn_append, allIn_flatMap]
  refine ⟨?_, ?_⟩
  · rintro ⟨b, i⟩ _
    have hc : AllIn GuideFree (Tile.Construction.Passes.Lift.CopyFamily.copyStationPiece p j mu
        b) :=
      allIn_copyMap j mu _
    rw [allIn_map]
    rintro ⟨q, t⟩ hmem
    exact hc (q, t) hmem
  · exact allIn_setLastLaunch _ _ (allIn_copyMap j mu _) (copy_nextLaunch_guideFree p j mu)

/-! ## The headline -/

/-- **LFT labels are guide-free.** Every present face of every generator tile of the R5 LFT
String family carries a label no frame turns into a RACE55 terminal-fork guide label: the
sheared LIFT_1 stations and keyed routes by their literal stems, the sheared LFT.2/3 copy
passes by their mode suffix. -/
theorem lft_guideFree :
    ∀ t ∈ Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock, TileIn GuideFree t := by
  intro t ht
  have hu : Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock =
      lift1Family.stock ∪ Tile.Construction.Passes.Lift.CopyFamily.copyFamily.stock :=
    Tile.Construction.Family.Family.stock_union _ _
  have hu1 : lift1Family.stock = shearedStationFamily.stock ∪ shearedRouteFamily.stock :=
    Tile.Construction.Family.Family.stock_union _ _
  rw [hu, hu1, Finset.mem_union, Finset.mem_union] at ht
  rcases ht with (ht | ht) | ht
  · obtain ⟨⟨⟨p, s, b⟩, i⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    intro e l h
    exact (allIn_shearMoves shearLabel_lstem _ (allIn_stationPiece p s b) _
      (List.getElem_mem i.isLt) e l h).guideFree
  · obtain ⟨⟨⟨p, k, n0⟩, i⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    intro e l h
    exact (allIn_shearMoves shearLabel_lstem _ (allIn_routePieceN p k _) _
      (List.getElem_mem i.isLt) e l h).guideFree
  · obtain ⟨⟨⟨p, j, mu, n0, u, v⟩, i⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    intro e l h
    have hmem : ∀ (xs : List Move) (n : Nat) (hn : n < xs.length) (d : Move),
        xs.getD n d ∈ xs := fun xs n hn d => by
      rw [List.getD_eq_getElem _ _ hn]; exact List.getElem_mem hn
    exact allIn_shearMoves (fun g k => (shearLabel_lstem g k).guideFree) _
      (allIn_copyOrderedPass p j mu _) _ (hmem _ _ i.isLt _) e l h

end FLCLft

namespace FLCTdn

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

/-! ## Tile-level closure -/

/-- Every present face of the tile carries a label with a separating stem. -/
def TS (t : PhysicalTile 3 String) : Prop := ∀ e l, t e = some l → GStem l

/-- An optional face value is absent or a stemmed label. -/
private def OS (v : Option String) : Prop := ∀ l, v = some l → GStem l

private theorem OS_none : OS none := fun _ h => by cases h

private theorem OS_some {g : String} (h : GStem g) : OS (some g) := fun _ hl => by
  cases hl; exact h

private theorem tile2_TS {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : GStem g₁) (h₂ : GStem g₂) :
    TS (Tile.Construction.Passes.Tdm.North.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile2] at h
  split_ifs at h <;> cases h <;> assumption

private theorem tile3_TS {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : GStem g₁) (h₂ : GStem g₂) (h₃ : GStem g₃) :
    TS (Tile.Construction.Passes.Tdm.North.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile3] at h
  split_ifs at h <;> cases h <;> assumption

private theorem withFace_TS {t : PhysicalTile 3 String} {f : Direction 3} {v : Option String}
    (ht : TS t) (hv : OS v) : TS (Tile.Construction.Family.F0Tdm.withFace t f v) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  · exact hv l h
  · exact ht e l h

private theorem ite_TS {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TS a) (hb : TS b) : TS (if c then a else b) := by
  split <;> assumption

/-- The generic serial route tile: faces are the incoming label, an edge label,
or the final port label. -/
private theorem serialTile_TS (xs : List Tile.Construction.Passes.Tdm.RouteFamily.Pt)
    (producer : Tile.Construction.Passes.Tdm.RouteFamily.Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length) (hin : GStem incoming) (hedge : ∀ n, GStem (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → GStem g) :
    TS (Tile.Construction.Passes.Tdm.RouteFamily.serialTile xs producer incoming edge finalPort
        i) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.serialTile] at h
  split at h
  · cases h
    split
    · exact hin
    · exact hedge _
  · split at h
    · rename_i d g hdg
      split at h
      · cases h
        split at hdg
        · cases hdg; exact hedge _
        · exact hfin d l hdg
      · cases h
    · cases h

/-! ## Label stems -/

private theorem northBase_stem (raw : String) : GStem (northBase raw) := by
  unfold northBase; p5gf_stem_tac

private theorem lo_stem (j : Pass) (p : Parity) (k : Nat) : GStem (lo j p k) := by
  unfold Tile.Construction.Passes.Tdn.Core.lo; exact northBase_stem _

private theorem q6serLaunch_stem (p : Parity) : GStem (q6serLaunch p) := by
  unfold q6serLaunch; exact northBase_stem _

private theorem nextLaunch_stem (j : Pass) (p : Parity) : GStem (nextLaunch j p) := by
  unfold nextLaunch; split
  · exact lo_stem _ _ _
  · exact q6serLaunch_stem _

private theorem shear_stem (crossed : String) (k : Nat) : GStem (shearSpelling crossed k) := by
  unfold shearSpelling; p5gf_stem_tac

private theorem guideIn_stem (j : Pass) (p : Parity) : GStem (guideIn j p) := by
  unfold guideIn; p5gf_stem_tac

private theorem guideEdge_stem (j : Pass) (p : Parity) (k : Fin 62) : GStem (guideEdge j p k) := by
  unfold guideEdge; p5gf_stem_tac

/-- The TDN guide fork `c43-r1-guide-fork[p,TDN.k]`: its stem runs through `TDN.`, which
differs from the RACE55 guide argument `PROBE6…` at its first character. -/
private theorem guideFork_stem (j : Pass) (p : Parity) : GStem (guideFork j p) := by
  unfold guideFork passName
  cases p <;> unfold parityName <;>
    simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc] <;> p5gf_stem_tac

private theorem resetStart_stem (j : Pass) (p : Parity) : GStem (resetStart j p) := by
  unfold resetStart; p5gf_stem_tac

private theorem baseLab_stem (family : String) (fields : List String) :
    GStem (Tile.Construction.Passes.Tdn.Station.baseLab family fields) := by
  unfold Tile.Construction.Passes.Tdn.Station.baseLab; exact northBase_stem _

private theorem localLab_stem (j : Pass) (p : Parity) (family : String) (fields : List String) :
    GStem (Tile.Construction.Passes.Tdn.Station.localLab j p family fields) := by
  unfold Tile.Construction.Passes.Tdn.Station.localLab; exact baseLab_stem _ _

private theorem transitionLab_stem (j : Pass) (p : Parity) (b : Bool) (family : String)
    (fields : List String) :
    GStem (Tile.Construction.Passes.Tdn.Station.transitionLab j p b family fields) := by
  unfold Tile.Construction.Passes.Tdn.Station.transitionLab; exact baseLab_stem _ _

private theorem sa_stem (j : Pass) (p : Parity) (b : Bool) :
    GStem (Tile.Construction.Passes.Tdn.Station.sa j p b) := by
  unfold Tile.Construction.Passes.Tdn.Station.sa; exact localLab_stem _ _ _ _

private theorem bridgeLab_stem (j : Pass) (p : Parity) (b : Bool) (n : Fin 2) (o : Bool) :
    GStem (Tile.Construction.Passes.Tdn.Station.bridgeLab j p b n o) := by
  unfold Tile.Construction.Passes.Tdn.Station.bridgeLab; p5gf_stem_tac

/-- A keyed route label stems as soon as `c43-r1-` followed by its family
separates. -/
private theorem routeLabel_stem (j : Pass) (family : String) (fields : List String)
    (h : GSep ("c43-r1-" ++ family)) :
    GStem (Tile.Construction.Passes.Tdn.Route.routeLabel j family fields) := by
  unfold Tile.Construction.Passes.Tdn.Route.routeLabel Tile.Construction.Passes.Tdn.Route.keyed
  exact (((((GStem.lit h).append _).append _).append _).append _).append _

private theorem tailEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    GStem (Tile.Construction.Passes.Tdn.Route.tailEdge j p i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc]) <;> p5gf_unfold [Tile.Construction.Passes.Tdn.Route.tailEdge,
      Tile.Construction.Passes.Tdn.Route.routeLabel,
          Tile.Construction.Passes.Tdn.Route.keyed] <;> (try dsimp only) <;>
      (try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc])); p5gf_stem_tac

private theorem tailFork_stem (j : Pass) (p : Parity) :
    GStem (Tile.Construction.Passes.Tdn.Route.tailFork j p) :=
  routeLabel_stem _ _ _ (by decide)

private theorem lowerStart_stem (j : Pass) (p : Parity) (f : Bool) :
    GStem (Tile.Construction.Passes.Tdn.Route.lowerStart j p f) :=
  routeLabel_stem _ _ _ (by decide)

private theorem lowerEdge_stem (j : Pass) (p : Parity) (f : Bool) (i : Nat) :
    GStem (Tile.Construction.Passes.Tdn.Route.lowerEdge j p f i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc]) <;> p5gf_unfold [Tile.Construction.Passes.Tdn.Route.lowerEdge,
      Tile.Construction.Passes.Tdn.Route.routeLabel,
          Tile.Construction.Passes.Tdn.Route.keyed] <;> (try dsimp only) <;>
      (try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc])); p5gf_stem_tac

private theorem westIn_stem (j : Pass) (p : Parity) :
    GStem (Tile.Construction.Passes.Tdn.Route.westIn j p) :=
  routeLabel_stem _ _ _ (by decide)

private theorem westEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    GStem (Tile.Construction.Passes.Tdn.Route.westEdge j p i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc]) <;> p5gf_unfold [Tile.Construction.Passes.Tdn.Route.westEdge,
      Tile.Construction.Passes.Tdn.Route.routeLabel,
          Tile.Construction.Passes.Tdn.Route.keyed] <;> (try dsimp only) <;>
      (try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc])); p5gf_stem_tac

private theorem westArrive_stem (j : Pass) (p : Parity) :
    GStem (Tile.Construction.Passes.Tdn.Route.westArrive j p) :=
  routeLabel_stem _ _ _ (by decide)

private theorem upperStart_stem (j : Pass) (p : Parity) :
    GStem (Tile.Construction.Passes.Tdn.Route.upperStart j p) :=
  routeLabel_stem _ _ _ (by decide)

private theorem headEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    GStem (Tile.Construction.Passes.Tdn.Route.headEdge j p i) := by
  ((try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc]) <;> p5gf_unfold [Tile.Construction.Passes.Tdn.Route.headEdge,
      Tile.Construction.Passes.Tdn.Route.routeLabel,
          Tile.Construction.Passes.Tdn.Route.keyed] <;> (try dsimp only) <;>
      (try simp only [String.intercalate_cons_cons, String.intercalate_singleton,
      ← String.append_assoc])); p5gf_stem_tac

/-- Close every `GStem`/`TS`/`OS` goal built from the TDN constructors. -/
macro "p5gf_ts_tac" : tactic =>
  `(tactic| repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact lo_stem _ _ _
      | exact nextLaunch_stem _ _
      | exact shear_stem _ _
      | exact guideIn_stem _ _
      | exact guideEdge_stem _ _ _
      | exact guideFork_stem _ _
      | exact resetStart_stem _ _
      | exact localLab_stem _ _ _ _
      | exact transitionLab_stem _ _ _ _ _
      | exact sa_stem _ _ _
      | exact bridgeLab_stem _ _ _ _ _
      | exact tailEdge_stem _ _ _
      | exact tailFork_stem _ _
      | exact lowerStart_stem _ _ _
      | exact lowerEdge_stem _ _ _ _
      | exact westIn_stem _ _
      | exact westEdge_stem _ _ _
      | exact westArrive_stem _ _
      | exact upperStart_stem _ _
      | exact headEdge_stem _ _ _
      | assumption))

/-! ## Stations -/

open Tile.Construction.Passes.Tdn.Station in
private theorem reader_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ reader j p b, TS m.2 := by
  intro m hm
  cases b <;> simp only [reader, Bool.false_eq_true, if_true, if_false, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm <;>
    rcases hm with h | h | h | h | h | h | h | h <;> subst h <;> (try dsimp only) <;> p5gf_ts_tac

open Tile.Construction.Passes.Tdn.Station in
private theorem store_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ store j p b, TS m.2 := by
  intro m hm
  unfold store at hm
  dsimp only at hm
  simp only [List.mem_append] at hm
  rcases hm with ((hstart | htwo | hrun) | hfinish)
  · cases p <;> simp only [Bool.false_eq_true, if_true, if_false, List.mem_cons,
      List.not_mem_nil, or_false] at hstart <;>
      (try rcases hstart with h | h) <;> (try subst h) <;>
      (try dsimp only) <;> p5gf_ts_tac
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at htwo
    rcases htwo with h | h <;> subst h <;> (try dsimp only) <;> p5gf_ts_tac
  · obtain ⟨k, _, hk⟩ := List.mem_map.mp hrun
    subst hk
    (try dsimp only)
    p5gf_ts_tac
  · cases p <;> simp only [Bool.false_eq_true, if_true, if_false, List.mem_cons,
      List.not_mem_nil, or_false] at hfinish
    · rcases hfinish with h | h | h | h | h <;> subst h <;> (try dsimp only) <;> p5gf_ts_tac
    · rcases hfinish with h | h | h | h | h | h <;> subst h <;> (try dsimp only) <;> p5gf_ts_tac

open Tile.Construction.Passes.Tdn.Station in
private theorem returning_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ returning j p b, TS m.2 := by
  intro m hm
  unfold returning at hm
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
  subst hi
  dsimp only
  unfold returnTile
  dsimp only
  apply tile2_TS
  · exact transitionLab_stem _ _ _ _ _
  · split
    · exact transitionLab_stem _ _ _ _ _
    · exact lo_stem _ _ _

open Tile.Construction.Passes.Tdn.Station in
private theorem loTail_TS (j : Pass) (p : Parity) :
    ∀ m ∈ loTail j p, TS m.2 := by
  intro m hm
  cases p <;> simp only [loTail, Bool.false_eq_true, if_true, if_false, List.mem_cons,
    List.not_mem_nil, or_false] at hm
  · rcases hm with h | h | h <;> subst h <;> (try dsimp only) <;> p5gf_ts_tac
  · subst hm; (try dsimp only); p5gf_ts_tac

open Tile.Construction.Passes.Tdn.Station in
private theorem rawNative_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ rawNative j p b, TS m.2 := by
  intro m hm
  unfold rawNative at hm
  simp only [List.mem_append] at hm
  rcases hm with ((h | h) | h) | h
  · exact reader_TS j p b m h
  · exact store_TS j p b m h
  · exact returning_TS j p b m h
  · exact loTail_TS j p m h

open Tile.Construction.Passes.Tdn.Station in
private theorem patchLo3_TS (j : Pass) (p : Parity) (q : Position 3) {t : PhysicalTile 3 String}
    (ht : TS t) : TS (patchLo3 j p q t) := by
  unfold patchLo3
  p5gf_ts_tac

open Tile.Construction.Passes.Tdn.Station in
private theorem bridge0_TS (j : Pass) (p : Parity) (b : Bool) : TS (bridge0 j p b).2 := by
  unfold bridge0; dsimp only; p5gf_ts_tac

open Tile.Construction.Passes.Tdn.Station in
private theorem bridge1_TS (j : Pass) (p : Parity) (b : Bool) : TS (bridge1 j p b).2 := by
  unfold bridge1; dsimp only; p5gf_ts_tac

open Tile.Construction.Passes.Tdn.Station in
private theorem nativeStation_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ nativeStation j p b, TS m.2 := by
  intro m hm
  unfold nativeStation at hm
  obtain ⟨⟨q, t⟩, ha, hm⟩ := List.mem_flatMap.mp hm
  have ht : TS t := rawNative_TS j p b (q, t) ha
  dsimp only at hm
  split_ifs at hm <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;>
    (try rcases hm with h | h) <;> (try subst h) <;>
    first
      | exact bridge0_TS j p b
      | exact bridge1_TS j p b
      | (apply patchLo3_TS; p5gf_ts_tac)

open Tile.Construction.Passes.Tdn.Station in
private theorem outerBaseMove_TS (j : Pass) (p : Parity) (b : Bool)
    (m : Tile.Construction.Passes.Tdm.North.Move)
    (h : TS m.2) : TS (outerBaseMove j p b m).2 := by
  unfold outerBaseMove
  dsimp only
  p5gf_ts_tac

private theorem stationBase_TS (i : Tile.Construction.Passes.Tdn.Station.stationBaseFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.Station.stationBaseFamily.gen i) := by
  change TS ((Tile.Construction.Passes.Tdn.Station.outerBaseMoves
      i.1.1.1 i.1.1.2 i.1.2)[i.2.val]'i.2.isLt).2
  have hm := List.getElem_mem (l := Tile.Construction.Passes.Tdn.Station.outerBaseMoves
      i.1.1.1 i.1.1.2 i.1.2) i.2.isLt
  unfold Tile.Construction.Passes.Tdn.Station.outerBaseMoves at hm ⊢
  obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
  rw [← he]
  exact outerBaseMove_TS _ _ _ a (nativeStation_TS _ _ _ a ha)

private theorem stationBridge_TS
    (i : Tile.Construction.Passes.Tdn.Station.stationBridgeFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.Station.stationBridgeFamily.gen i) := by
  change TS (Tile.Construction.Passes.Tdn.Station.bridgeTile i.1.1.1 i.1.1.2 i.1.2 i.2.1 i.2.2)
  unfold Tile.Construction.Passes.Tdn.Station.bridgeTile
  split <;> split <;> simp only
                          [Tile.Construction.Passes.Tdn.Station.shearBridgeTile] <;> p5gf_ts_tac

/-! ## Guide and fork -/

private theorem guide_TS (i : Tile.Construction.Passes.Tdn.GuideFork.guideFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.GuideFork.guideFamily.gen i) := by
  rcases i with ⟨q, k⟩
  change TS (GlueLift.liftTile (Tile.Construction.Passes.Tdn.GuideFork.guideRelabel q)
      (Tile.Construction.Passes.Tdm.GuideFamily.baseTile k))
  intro e l h
  rw [GlueLift.liftTile_apply] at h
  cases hg : Tile.Construction.Passes.Tdm.GuideFamily.baseTile k e with
  | none => rw [hg] at h; cases h
  | some g =>
      rw [hg] at h
      cases h
      cases g <;> (p5gf_unfold [Tile.Construction.Passes.Tdn.GuideFork.guideRelabel] <;> (try dsimp only)) <;>
          p5gf_ts_tac

private theorem fork_TS (i : Tile.Construction.Passes.Tdn.GuideFork.forkFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.GuideFork.forkFamily.gen i) := by
  change TS (Tile.Construction.Passes.Tdn.GuideFork.forkTile i.1 i.2)
  unfold Tile.Construction.Passes.Tdn.GuideFork.forkTile
  p5gf_ts_tac

/-! ## Keyed return route -/

open Tile.Construction.Passes.Tdn.Route in
private theorem roleTile_TS (j : Pass) (p : Parity) (r : Role) : TS (roleTile j p r) := by
  cases r with
  | tail i =>
      exact serialTile_TS _ _ _ _ _ i (resetStart_stem _ _) (tailEdge_stem _ _)
        (fun d g h => by cases h; exact tailFork_stem _ _)
  | tailFork =>
      intro e l h
      simp only [roleTile, tailForkTile] at h
      split_ifs at h <;> cases h <;> p5gf_ts_tac
  | lowerFirst i =>
      exact serialTile_TS _ _ _ _ _ i (lowerStart_stem _ _ _) (lowerEdge_stem _ _ _)
        (fun d g h => by cases h; exact westIn_stem _ _)
  | lowerMiddle i =>
      exact serialTile_TS _ _ _ _ _ i (lowerStart_stem _ _ _) (lowerEdge_stem _ _ _)
        (fun d g h => by cases h; exact westIn_stem _ _)
  | west i =>
      intro e l h
      simp only [roleTile, westTile] at h
      split_ifs at h <;> cases h <;> p5gf_ts_tac
  | middleFork =>
      intro e l h
      simp only [roleTile, middleForkTile] at h
      split_ifs at h <;> cases h <;> p5gf_ts_tac
  | head i =>
      exact serialTile_TS _ _ _ _ _ i (upperStart_stem _ _) (headEdge_stem _ _)
        (fun d g h => by cases h; exact nextLaunch_stem _ _)

open Tile.Construction.Passes.Tdn.Route in
private theorem routeBase_TS (j : Pass) (p : Parity) (r : Role) : TS (baseTile j p r) := by
  have hl : ∀ f i, TS (lowerTile j p f i) := fun f i => by
    cases f
    · exact roleTile_TS j p (.lowerMiddle i)
    · exact roleTile_TS j p (.lowerFirst i)
  have hh : ∀ i, TS (headTile j p i) := fun i => roleTile_TS j p (.head i)
  cases r <;> ((try simp only [baseTile, clearAndSet]) <;> p5gf_unfold [shearLabel] <;>
      (try dsimp only) <;> (try simp only [baseTile, clearAndSet])) <;>
    first
      | exact roleTile_TS j p _
      | (repeat (with_reducible first
          | apply ite_TS
          | apply withFace_TS
          | exact OS_none
          | apply OS_some
          | exact shear_stem _ _
          | exact hl _ _
          | exact hh _))

open Tile.Construction.Passes.Tdn.Route in
private theorem route_TS (i : shearedRouteFamily.Index) : TS (shearedRouteFamily.gen i) := by
  change TS (shearedRoleTile i.1.1 i.1.2 i.2)
  cases i.2 with
  | base r => exact routeBase_TS _ _ r
  | bridge c k =>
      simp only [shearedRoleTile, bridgeTile]
      cases c <;> dsimp only <;> split <;>
        simp only [Tile.Construction.Passes.Tdn.Station.shearBridgeTile] <;> p5gf_ts_tac

/-! ## Assembly -/

private theorem stock_TS_of_gen {F : Family String} (h : ∀ i, TS (F.gen i)) :
    ∀ t ∈ F.stock, TS t := by
  intro t ht
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  exact h i

theorem component_stock_TS :
    ∀ t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock, TS t := by
  intro t ht
  rw [Tile.Construction.Family.F0Tdn.component_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hg) | hf) | hr
  · rw [Tile.Construction.Passes.Tdn.Station.shearedStationFamily,
      Tile.Construction.Family.Family.stock_union,
      Finset.mem_union] at hs
    rcases hs with hb | hb
    · exact stock_TS_of_gen stationBase_TS t hb
    · exact stock_TS_of_gen stationBridge_TS t hb
  · exact stock_TS_of_gen guide_TS t hg
  · exact stock_TS_of_gen fork_TS t hf
  · exact stock_TS_of_gen route_TS t hr

end TdnStem

end FLCTdn

/-! ## The three consumer components survive the six-key replacement -/

/-- **TRAVEL.** No catalog frame image of a TRAVEL stock tile is a deleted terminal-fork key. -/
theorem trv_frameTile_not_delete6 (s : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Travel.TrvFamily.trvFamily.stock) : ¬ Delete6 (frameTile s t) :=
  frameTile_not_delete6 s t (fun e l h => (FLCTrv.trv_stem t ht e l h).guideFree)

/-- **LIFT.** No catalog frame image of an LFT stock tile is a deleted terminal-fork key. -/
theorem lft_frameTile_not_delete6 (s : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock) : ¬ Delete6
        (frameTile s t) :=
  frameTile_not_delete6 s t (FLCLft.lft_guideFree t ht)

/-- **TDN.** No catalog frame image of a TDN component stock tile is a deleted terminal-fork
key. -/
theorem tdn_frameTile_not_delete6 (s : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock) : ¬ Delete6 (frameTile s t) :=
  frameTile_not_delete6 s t
    (fun e l h => (FLCTdn.TdnStem.component_stock_TS t ht e l h).guideFree)

end Tile.Construction.Family.ApexSeamF0GuideFree

#print axioms Tile.Construction.Family.ApexSeamF0GuideFree.frameTile_not_delete6
#print axioms Tile.Construction.Family.ApexSeamF0GuideFree.trv_frameTile_not_delete6
#print axioms Tile.Construction.Family.ApexSeamF0GuideFree.lft_frameTile_not_delete6
#print axioms Tile.Construction.Family.ApexSeamF0GuideFree.tdn_frameTile_not_delete6
