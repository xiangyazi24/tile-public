/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Native.GateFibre4
public import Tile.Construction.Return.CdCoherence
public import Tile.Construction.Family.AlphabetPresenter
public import Tile.Construction.Labels.StringReplaceCertificate
public import Mathlib.Tactic
import all Tile.Construction.Labels.StringReplaceCertificate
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


set_option autoImplicit false

namespace Tile.Construction.Return.CdInstalledRepair

-- keep the generated inventory opaque; membership goes through the Inventory API.
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Labels.CDprime
  (Port Role sourceFaces sourceFaces_portFace xp xm yp ym zp zm)
open Tile.Construction.Labels.Inventory (r5Inventory)
open Tile.Construction.Return.Generated
  (inventoryTileAt cprimeIn startT)
open Tile.Construction.Return.RetNativeJ
  (fN sideImg sideName rotD fN_face)
open Tile.Construction.Return.RetResidue (fS)
open Tile.Construction.Return.CdNativeJ
  (RT tileOf konnTile gateTile refSys refStock refSys_tileSet)
open Tile.Construction.Return.CdCoherence (portName spellCD spellCD_face)
open Tile.Construction.Native.GateFibre4 (CdInstalled CdSpellRel)
open Tile.Construction.Family.AlphabetPresenter (ZStem)

abbrev RawTile := Tile.Construction.Return.Generated.PhysicalTile

noncomputable section

/-! ## 1. The new override; the old definition is not changed. -/

def row299 : Fin 305 := 299

def konnCarrier (s : Fin 4) : PhysicalTile 3 String :=
  fN 2 s (inventoryTileAt row299.val)

open Classical in
def fCS' (s : Fin 4)
    (g : PhysicalTile 3 Port → PhysicalTile 3 String)
    (t : PhysicalTile 3 Port) : PhysicalTile 3 String :=
  if t = konnTile then konnCarrier s else Tile.Construction.Family.GateFibre3.fCS s g t

theorem fCS'_off (s : Fin 4)
    (g : PhysicalTile 3 Port → PhysicalTile 3 String)
    (t : PhysicalTile 3 Port) (h : t ≠ konnTile) :
    fCS' s g t = Tile.Construction.Family.GateFibre3.fCS s g t := by
  classical
  simp only [fCS', if_neg h]

theorem fCS'_konn (s : Fin 4)
    (g : PhysicalTile 3 Port → PhysicalTile 3 String) :
    fCS' s g konnTile = konnCarrier s := by
  classical
  simp [fCS']

/-! ## 2. C0 cannot enter either exceptional branch of fS. -/

theorem cprime_xp :
    inventoryTileAt cprimeIn.row xp = some (288 : Fin 290) := by decide +kernel

theorem cprime_xm : inventoryTileAt cprimeIn.row xm = none := by decide +kernel

/-- **Carried table fact (RET_START shapes).**  Every RET_START row has a blank `+x` face or
a nonblank `−x` face (C0 has the opposite combination).  Checking it means reading the 92 rows of
the generated `startT`, so it is a named table fact, not proved here. -/
def StartShape : Prop :=
  ∀ e ∈ startT, inventoryTileAt e.row xp = none ∨
    (inventoryTileAt e.row xm).isSome = true

theorem start_ne_cprime (hstart : StartShape)
    (e : Tile.Construction.Return.Generated.Entry) (he : e ∈ startT) :
    inventoryTileAt e.row ≠ inventoryTileAt cprimeIn.row := by
  intro h
  rcases hstart e he with hp | hm
  · rw [h, cprime_xp] at hp
    cases hp
  · rw [h, cprime_xm] at hm
    cases hm

theorem cprime_ne_ain0 :
    inventoryTileAt cprimeIn.row ≠
      inventoryTileAt Tile.Construction.Return.RoleData.ain0.val := by
  intro h
  have hshape := congrArg (fun t : RawTile => (t xm).isSome) h
  have hain : (inventoryTileAt Tile.Construction.Return.RoleData.ain0.val xm).isSome = true := by
      decide +kernel
  simp only [cprime_xm, hain] at hshape
  cases hshape

/-- A list theorem, proved before specialization to any source list. -/
private theorem findIdx_none_of_false {α : Type*} (p : α → Bool) :
    ∀ xs : List α, (∀ x ∈ xs, p x = false) → xs.findIdx? p = none
  | [], _ => rfl
  | x :: xs, h => by
      have hx : p x = false := h x List.mem_cons_self
      have ht : xs.findIdx? p = none :=
        findIdx_none_of_false p xs
          (fun y hy => h y (List.mem_cons_of_mem x hy))
      simp only [List.findIdx?_cons, hx, ht, Bool.false_eq_true,
        if_false, Option.map_none]

section StartSearch

-- The concrete search cannot unfold its table in this section.
attribute [local irreducible] Tile.Construction.Return.Generated.startT

open Classical in
theorem cprime_findIdx_none (hstart : StartShape) :
    startT.findIdx?
      (fun e => decide (inventoryTileAt e.row =
        inventoryTileAt cprimeIn.row)) = none := by
  apply findIdx_none_of_false
  intro e he
  simp only [start_ne_cprime hstart e he, decide_false]

/-- The requested bridge, with no reduction of the concrete findIdx?. -/
theorem fS_cprime_eq_fN (hstart : StartShape) (s : Fin 4) :
    fS 2 s (inventoryTileAt cprimeIn.row) =
      fN 2 s (inventoryTileAt cprimeIn.row) := by
  classical
  unfold fS
  rw [cprime_findIdx_none hstart]
  exact if_neg cprime_ne_ain0

end StartSearch

/-! ## 3. A source spelling algebra including KONN's extra BSTOP input.

The extra constructor is not a CD port. It makes the harmless extra face
explicit rather than pretending the installed carrier is a one-face tile.
-/

inductive Wire where
  | cd (p : Port)
  | bstop
  deriving DecidableEq, Fintype

def portBody : Port → String
  | .konn => "konn"
  | .cEdge i => "('C',)," ++ toString i.val
  | .dEntry => "D,entry"
  | .dCont => "D,cont"
  | .dStop => "D,stop"
  | .contEdge i => "('Dcont',)," ++ toString i.val
  | .dGate => "D,gate"

def wireBody : Wire → String
  | .cd p => portBody p
  | .bstop => "('Bstop',),27"

def rawName (w : Wire) : String :=
  Tile.Construction.Return.Source.SourceLabel.spell (.retWire (wireBody w))

def baseName (w : Wire) : String :=
  "c43-r1-ret[" ++ wireBody w ++ "]"

def zeroName (w : Wire) : String := baseName w ++ "#side0"

def wireName (s : Fin 4) (w : Wire) : String :=
  baseName w ++ "#side" ++ toString s.val

def repairText (a : String) : String :=
  Tile.Construction.Return.SourceDecomposition.stripDriver a ++ "#side0"

theorem wireName_cd (s : Fin 4) (p : Port) :
    wireName s (.cd p) = portName s p := by
  cases p <;> dsimp only [wireName, baseName, wireBody, portBody, portName]
  all_goals apply String.toList_injective
  all_goals simp only [String.toList_append, List.append_assoc]
  all_goals rfl

/-! ### Semantic certificates for the two literal substitutions.

Every fin_cases/decide in this section ranges over Wire's source strings.
No generated row, generated label dictionary, or stock occurs in its goals.
-/

section TextCertificates


open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model
open Tile.Construction.Labels.StringReplaceCertificate


/-!
The two generic replacement lemmas below are proved from the semantic
String search model. There is no evaluation of the KMP implementation
and no byte-range enumeration.


For an initial occurrence, a character occurring in the pattern but not
in the remaining tail excludes every later match.


For the terminal "#side0" occurrence, absence of '#' from the prefix
excludes every earlier match: any earlier match would start with '#',
hence would put '#' inside the prefix.
-/


/-- Replacing a nonempty string by itself. This is the empty-prefix /
empty-tail endpoint used by replace_side0. -/
private theorem replace_exact (pat replacement : String) (hp : pat ≠ "") :
    pat.replace pat replacement = replacement := by
  have hv : IsValidSearchFrom pat pat.toSlice.startPos
      [.matched pat.toSlice.startPos pat.toSlice.endPos] := by
    apply IsValidSearchFrom.matched
    · apply ForwardStringSearcher.isLongestMatchAt_iff_splits.mpr
      exact ⟨"", "",
        by simpa using pat.toSlice.splits_startPos,
        by simpa using pat.toSlice.splits_endPos⟩
    · exact .endPos
  rw [replace_of_certificate pat pat replacement hp _ hv]
  simp [output, chunk]


/-- One initial occurrence, with later occurrences excluded by a
character that the pattern has and the tail does not have. -/
private theorem replace_prefix_once
    (pat replacement tail : String) (hp : pat ≠ "")
    (c : Char) (hcpat : c ∈ pat.toList) (hctail : c ∉ tail.toList) :
    (pat ++ tail).replace pat replacement = replacement ++ tail := by
  by_cases ht : tail = ""
  · subst tail
    simpa using replace_exact pat replacement hp
  · have heq : (pat ++ tail).toSlice.copy = pat ++ tail := by
      simp
    let q : (pat ++ tail).toSlice.Pos :=
      Slice.Pos.ofEqAppend heq
    have hqsplit : q.Splits pat tail := by
      dsimp [q]
      exact Slice.Pos.splits_ofEqAppend heq
    have hqend : q < (pat ++ tail).toSlice.endPos := by
      have hend := (pat ++ tail).toSlice.splits_endPos
      apply (hqsplit.lt_iff_exists_eq_append hend).2
      exact ⟨tail, ht, by simpa using heq, by simp⟩
    have hmatch :
        IsLongestMatchAt pat (pat ++ tail).toSlice.startPos q := by
      apply ForwardStringSearcher.isLongestMatchAt_iff_splits.mpr
      exact ⟨"", tail,
        by simpa using (pat ++ tail).toSlice.splits_startPos,
        by simpa using hqsplit⟩
    have hno :
        ∀ x : (pat ++ tail).toSlice.Pos,
          q ≤ x → x < (pat ++ tail).toSlice.endPos →
          ¬ MatchesAt pat x := by
      intro x hx _ hm
      obtain ⟨pre, post, hxsplit⟩ :=
        ForwardStringSearcher.matchesAt_iff_splits.mp hm
      obtain ⟨middle, _hpre, htail⟩ :=
        (hqsplit.le_iff_exists_eq_append hxsplit).mp hx
      apply hctail
      rw [htail]
      simp only [String.toList_append, List.mem_append]
      exact Or.inr (Or.inl hcpat)
    have hv : IsValidSearchFrom pat (pat ++ tail).toSlice.startPos
        [.matched (pat ++ tail).toSlice.startPos q,
          .rejected q (pat ++ tail).toSlice.endPos] := by
      apply IsValidSearchFrom.matched
      · exact hmatch
      · apply IsValidSearchFrom.mismatched hqend
        · intro x hlo hhi
          exact hno x hlo hhi
        · exact .endPos
    have hsuffix :
        ((pat ++ tail).toSlice.slice! q
          (pat ++ tail).toSlice.endPos).copy = tail := by
      rw [← String.Slice.slice_eq_slice! (h := q.le_endPos),
        String.Slice.slice_endPos]
      exact hqsplit.copy_sliceFrom_eq
    rw [replace_of_certificate (pat ++ tail) pat replacement hp _ hv]
    simp only [output, List.map_cons, List.map_nil,
      List.foldr_cons, List.foldr_nil, chunk,
      String.append_empty, hsuffix]


/-- The exact terminal replacement needed by zeroName.
No byte-side condition is used: hx is the small syntactic condition
that the prefix contains no '#'. -/
private theorem replace_side0 (x replacement : String)
    (hx : '#' ∉ x.toList) :
    (x ++ "#side0").replace "#side0" replacement =
      x ++ replacement := by
  by_cases hx0 : x = ""
  · subst x
    simpa using replace_exact "#side0" replacement (by decide)
  · have heq : (x ++ "#side0").toSlice.copy =
        x ++ "#side0" := by
      simp
    let p : (x ++ "#side0").toSlice.Pos :=
      Slice.Pos.ofEqAppend heq
    have hpsplit : p.Splits x "#side0" := by
      dsimp [p]
      exact Slice.Pos.splits_ofEqAppend heq
    have hpre : (x ++ "#side0").toSlice.startPos < p := by
      have hstart := (x ++ "#side0").toSlice.splits_startPos
      apply (hstart.lt_iff_exists_eq_append hpsplit).2
      exact ⟨x, hx0, by simp, heq⟩
    have hmatch :
        IsLongestMatchAt "#side0" p
          (x ++ "#side0").toSlice.endPos := by
      apply ForwardStringSearcher.isLongestMatchAt_iff_splits.mpr
      exact ⟨x, "",
        by simpa using hpsplit,
        by simpa [heq] using (x ++ "#side0").toSlice.splits_endPos⟩
    have hno :
        ∀ q : (x ++ "#side0").toSlice.Pos,
          (x ++ "#side0").toSlice.startPos ≤ q → q < p →
          ¬ MatchesAt "#side0" q := by
      intro q _ hqp hm
      obtain ⟨pre, post, hqsplit⟩ :=
        ForwardStringSearcher.matchesAt_iff_splits.mp hm
      obtain ⟨middle, hmiddle, hxpre, hsuf⟩ :=
        (hqsplit.lt_iff_exists_eq_append hpsplit).mp hqp
      have hmiddleList : middle.toList ≠ [] := by
        intro hnil
        apply hmiddle
        apply String.toList_injective
        simpa using hnil
      cases hml : middle.toList with
      | nil =>
          exact (hmiddleList hml).elim
      | cons d ds =>
          have hh :=
            congrArg List.head? (congrArg String.toList hsuf)
          have hhead : ('#' : Char) = d := by
            simpa [String.toList_append, hml] using hh
          apply hx
          rw [hxpre, String.toList_append, List.mem_append]
          right
          rw [hml, ← hhead]
          simp
    have hv : IsValidSearchFrom "#side0"
        (x ++ "#side0").toSlice.startPos
        [.rejected (x ++ "#side0").toSlice.startPos p,
          .matched p (x ++ "#side0").toSlice.endPos] := by
      apply IsValidSearchFrom.mismatched hpre
      · intro q hlo hhi
        exact hno q hlo hhi
      · apply IsValidSearchFrom.matched
        · exact hmatch
        · exact .endPos
    have hprefix :
        ((x ++ "#side0").toSlice.slice!
          (x ++ "#side0").toSlice.startPos p).copy = x := by
      rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hpre),
        String.Slice.slice_startPos]
      exact hpsplit.copy_sliceTo_eq
    rw [replace_of_certificate
      (x ++ "#side0") "#side0" replacement (by decide) _ hv]
    simp only [output, List.map_cons, List.map_nil,
      List.foldr_cons, List.foldr_nil, chunk,
      String.append_empty, hprefix]


/-! The only dynamic fragments of a C/D wire name are decimal naturals.
Nat.isDigit_of_mem_toDigits proves this once for arbitrary n; hence
neither ':' nor '#' can occur in toString n. -/


private theorem nat_no_colon (n : Nat) :
    ':' ∉ (toString n).toList := by
  rw [Nat.toString_eq_repr, Nat.toList_repr]
  intro h
  simpa using
    (Nat.isDigit_of_mem_toDigits
      (b := 10) (n := n) (c := ':') (by omega) (by omega) h)


private theorem nat_no_hash (n : Nat) :
    '#' ∉ (toString n).toList := by
  rw [Nat.toString_eq_repr, Nat.toList_repr]
  intro h
  simpa using
    (Nat.isDigit_of_mem_toDigits
      (b := 10) (n := n) (c := '#') (by omega) (by omega) h)


private theorem noChar_append {c : Char} {a b : String}
    (ha : c ∉ a.toList) (hb : c ∉ b.toList) :
    c ∉ (a ++ b).toList := by
  simp only [String.toList_append, List.mem_append, not_or]
  exact ⟨ha, hb⟩


/-! Port has seven constructor forms. The indexed constructors retain
their Fin index symbolically; there is no fin_cases on i. -/


private theorem portBody_no_colon (p : Port) :
    ':' ∉ (portBody p).toList := by
  cases p with
  | konn =>
      decide
  | cEdge i =>
      simp only [portBody, String.toList_append,
        List.mem_append, not_or]
      exact ⟨by decide, nat_no_colon i.val⟩
  | dEntry =>
      decide
  | dCont =>
      decide
  | dStop =>
      decide
  | contEdge i =>
      simp only [portBody, String.toList_append,
        List.mem_append, not_or]
      exact ⟨by decide, nat_no_colon i.val⟩
  | dGate =>
      decide


private theorem portBody_no_hash (p : Port) :
    '#' ∉ (portBody p).toList := by
  cases p with
  | konn =>
      decide
  | cEdge i =>
      simp only [portBody, String.toList_append,
        List.mem_append, not_or]
      exact ⟨by decide, nat_no_hash i.val⟩
  | dEntry =>
      decide
  | dCont =>
      decide
  | dStop =>
      decide
  | contEdge i =>
      simp only [portBody, String.toList_append,
        List.mem_append, not_or]
      exact ⟨by decide, nat_no_hash i.val⟩
  | dGate =>
      decide


private theorem wireBody_no_colon (w : Wire) :
    ':' ∉ (wireBody w).toList := by
  cases w with
  | cd p =>
      simpa [wireBody] using portBody_no_colon p
  | bstop =>
      decide


private theorem wireBody_no_hash (w : Wire) :
    '#' ∉ (wireBody w).toList := by
  cases w with
  | cd p =>
      simpa [wireBody] using portBody_no_hash p
  | bstop =>
      decide


private theorem baseName_no_hash (w : Wire) :
    '#' ∉ (baseName w).toList := by
  unfold baseName
  exact noChar_append
    (noChar_append (by decide) (wireBody_no_hash w))
    (by decide)


/-- The fixed literal concatenation is discharged once, rather than once
per wire. -/
private theorem ret_prefix_join :
    ("c43-r1-" : String) ++ "ret[" = "c43-r1-ret[" := by
  decide


/-- Generic RET stripping. The sole body hypothesis is syntactic:
the body contains no colon. In particular it therefore cannot contain a
second occurrence of "c43-r1-RET:". -/
private theorem strip_ret (body : String)
    (hb : ':' ∉ body.toList) :
    Tile.Construction.Return.SourceDecomposition.stripDriver
        ("c43-r1-RET:" ++ ("ret[" ++ (body ++ "]"))) =
      "c43-r1-ret[" ++ body ++ "]" := by
  have hprb :
      "c43-r1-RET:" ++ ("ret[" ++ (body ++ "]")) ≠
        "c43-r1-PRB:win-climb[in]" := by
    intro h
    have h' := congrArg String.toList h
    simpa [String.toList_append] using h'
  have htail :
      ':' ∉ ("ret[" ++ (body ++ "]")).toList :=
    noChar_append (by decide)
      (noChar_append hb (by decide))
  unfold Tile.Construction.Return.SourceDecomposition.stripDriver
  rw [if_neg hprb]
  calc
    ("c43-r1-RET:" ++ ("ret[" ++ (body ++ "]"))).replace
        "c43-r1-RET:" "c43-r1-" =
      "c43-r1-" ++ ("ret[" ++ (body ++ "]")) :=
        replace_prefix_once
          "c43-r1-RET:" "c43-r1-"
          ("ret[" ++ (body ++ "]"))
          (by decide) ':' (by decide) htail
    _ = ("c43-r1-" ++ "ret[") ++ (body ++ "]") := by
      rw [← String.append_assoc]
    _ = "c43-r1-ret[" ++ (body ++ "]") := by
      rw [ret_prefix_join]
    _ = "c43-r1-ret[" ++ body ++ "]" := by
      rw [← String.append_assoc]


/-- No case split at all: rawName is a RET spelling by construction,
and wireBody_no_colon is structural. -/
theorem strip_rawName (w : Wire) :
    Tile.Construction.Return.SourceDecomposition.stripDriver (rawName w) = baseName w := by
  change Tile.Construction.Return.SourceDecomposition.stripDriver
      ("c43-r1-RET:" ++ ("ret[" ++ (wireBody w ++ "]"))) =
    baseName w
  rw [strip_ret (wireBody w) (wireBody_no_colon w)]
  rfl


/-- Again no wire enumeration. The generic terminal theorem is
instantiated with the structural fact that baseName w contains no '#'. -/
theorem replace_side_wire (w : Wire) (replacement : String) :
    (zeroName w).replace "#side0" replacement =
      baseName w ++ replacement := by
  change (baseName w ++ "#side0").replace "#side0" replacement =
    baseName w ++ replacement
  exact replace_side0 (baseName w) replacement (baseName_no_hash w)


end TextCertificates


theorem sideName_zeroName (s : Fin 4) (w : Wire) :
    sideName s (zeroName w) = wireName s w := by
  by_cases hs : s = 0
  · subst s
    simp only [sideName, zeroName, wireName, String.append_assoc]
    rfl
  · simp only [sideName, if_neg hs, Tile.Construction.Return.Side.sideLabel,
      replace_side_wire, wireName, String.append_assoc]

private theorem lift_comp {A B C : Type} (f : A → B) (g : B → C)
    (t : PhysicalTile 3 A) :
    GlueLift.liftTile g (GlueLift.liftTile f t) =
      GlueLift.liftTile (g ∘ f) t := by
  funext d
  simp only [GlueLift.liftTile_apply, Option.map_map]

/-- Transport a source-face identity through the repaired label spelling. -/
theorem repaired_of_source {t : RawTile} {v : PhysicalTile 3 Wire}
    (h : GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.sourceName t =
      GlueLift.liftTile rawName v) :
    GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.repairName t =
      GlueLift.liftTile zeroName v := by
  have hh := congrArg (GlueLift.liftTile repairText) h
  rw [lift_comp, lift_comp] at hh
  have hp : repairText ∘ rawName = zeroName := by
    funext w
    simp only [Function.comp_apply, repairText, strip_rawName, zeroName]
  change GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.repairName t =
    GlueLift.liftTile (repairText ∘ rawName) v at hh
  rw [hp] at hh
  exact hh

/-! ## 4. Face transport and explicit source-row registration. -/

theorem rotD_surjective (frame s : Fin 4) :
    Function.Surjective (rotD frame s) := by
  intro d
  refine ⟨(Tile.Construction.Native.QT.rhoPow s.val).inverse.rotateDirection
    ((Tile.Construction.Native.QT.rhoPow frame.val).inverse.rotateDirection d), ?_⟩
  simp only [rotD, QuarterTurn.rotateDirection_inverse_right]

def spellWire (frame s : Fin 4) (t : PhysicalTile 3 Wire) :
    PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile frame (fun d =>
    (t ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
        s.val)).symm d)).map (wireName s))

theorem spellWire_face (frame s : Fin 4) (t : PhysicalTile 3 Wire)
    (e : Direction 3) :
    spellWire frame s t (rotD frame s e) =
      (t e).map (fun w => Tile.Construction.Frames.Frozen.label frame (wireName s w)) := by
  simp only [spellWire, Tile.Construction.Frames.Frozen.tile, rotD]
  change Option.map _ (Option.map _
    (t ((Tile.Construction.Native.QT.rhoPow s.val).inverse.rotateDirection
      ((Tile.Construction.Native.QT.rhoPow frame.val).inverse.rotateDirection
        ((Tile.Construction.Native.QT.rhoPow frame.val).rotateDirection
          ((Tile.Construction.Native.QT.rhoPow s.val).rotateDirection e)))))) = _
  rw [QuarterTurn.rotateDirection_inverse, QuarterTurn.rotateDirection_inverse]
  cases t e <;> rfl

theorem spellWire_cd (frame s : Fin 4) (t : PhysicalTile 3 Port) :
    spellWire frame s (GlueLift.liftTile Wire.cd t) = spellCD frame s t := by
  funext d
  obtain ⟨e, rfl⟩ := rotD_surjective frame s d
  rw [spellWire_face, spellCD_face]
  simp only [GlueLift.liftTile_apply, Option.map_map, Function.comp_def, wireName_cd]

theorem fN_eq_spellWire_of_source (frame s : Fin 4)
    {t : RawTile} {v : PhysicalTile 3 Wire}
    (h : GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.sourceName t =
      GlueLift.liftTile rawName v) :
    fN frame s t = spellWire frame s v := by
  funext d
  obtain ⟨e, rfl⟩ := rotD_surjective frame s d
  rw [fN_face, spellWire_face]
  have hr := congrFun (repaired_of_source h) e
  simp only [GlueLift.liftTile_apply] at hr
  have hh := congrArg
    (Option.map (fun a => Tile.Construction.Frames.Frozen.label frame (sideName s a))) hr
  simpa only [Option.map_map, Function.comp_def, sideName_zeroName] using hh

/-- Source path order, not a search or enumeration of a physical stock. -/
def cRow : Fin 13 → Fin 305 :=
  ![164, 102, 103, 104, 105, 66, 106, 107, 67, 159, 213, 158, 212]

def dRow : Fin 35 → Fin 305 :=
  ![214, 225, 236, 239, 240, 241, 242, 243, 244, 245,
    215, 216, 217, 218, 219, 220, 221, 222, 223, 224,
    226, 227, 228, 229, 230, 231, 232, 233, 234, 235,
    237, 160, 108, 238, 161]

def roleRow : Role → Fin 305
  | .c i => cRow i
  | .fork => 143
  | .cont i => dRow i
  | .stop => 142

def roleWire (r : Role) : PhysicalTile 3 Wire :=
  GlueLift.liftTile Wire.cd (sourceFaces r)

def konnSource : PhysicalTile 3 Wire := fun d =>
  if d = xm then some (.cd .konn)
  else if d = zm then some .bstop else none

/-- Each role is registered by six explicit projections of its named row.
    No decision procedure is applied to a table or stock. -/
theorem row_source_role (r : Role) :
    GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.sourceName
        (inventoryTileAt (roleRow r).val) =
      GlueLift.liftTile rawName (roleWire r) := by
  cases r with
  | c i =>
      fin_cases i <;> funext d <;> rcases d with ⟨a, sign⟩ <;>
        fin_cases a <;> cases sign <;> decide +kernel
  | fork =>
      funext d
      rcases d with ⟨a, sign⟩
      fin_cases a <;> cases sign <;> decide +kernel
  | cont i =>
      fin_cases i <;> funext d <;> rcases d with ⟨a, sign⟩ <;>
        fin_cases a <;> cases sign <;> decide +kernel
  | stop =>
      funext d
      rcases d with ⟨a, sign⟩
      fin_cases a <;> cases sign <;> decide +kernel

theorem row_source_konn :
    GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.sourceName
        (inventoryTileAt row299.val) =
      GlueLift.liftTile rawName konnSource := by
  funext d
  rcases d with ⟨a, sign⟩
  fin_cases a <;> cases sign <;> decide +kernel

theorem fN_role (frame s : Fin 4) (r : Role) :
    fN frame s (inventoryTileAt (roleRow r).val) =
      spellCD frame s (sourceFaces r) := by
  rw [fN_eq_spellWire_of_source frame s (row_source_role r)]
  exact spellWire_cd frame s (sourceFaces r)

theorem fN_cprime (frame s : Fin 4) :
    fN frame s (inventoryTileAt cprimeIn.row) =
      spellCD frame s (sourceFaces (.c 0)) :=
  fN_role frame s (.c 0)

/-! ## 5. Actual membership in the repaired RET families. -/

theorem sourceTile?_some (i : Fin 305) :
    Tile.Construction.Return.SourceDecomposition.sourceTile? i = some (inventoryTileAt i.val) := by
  have hi : i.val < Tile.Construction.Return.Generated.tileRows.length := by
    rw [Tile.Construction.Return.Generated.tileRows_length]
    exact i.isLt
  unfold Tile.Construction.Return.SourceDecomposition.sourceTile?
  rw [List.getElem?_eq_getElem hi, Option.map_some,
    Tile.Construction.Return.Generated.inventoryTileAt_eq_get i.val hi]

theorem repairTile?_some (i : Fin 305) :
    Tile.Construction.Return.SourceDecomposition.repairTile? i =
      some (GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.repairName
          (inventoryTileAt i.val)) := by
  rw [Tile.Construction.Return.SourceDecomposition.repairTile?, sourceTile?_some, Option.map_some]

private theorem repaired_mem_list (xs : List (Fin 305)) (i : Fin 305) (hi : i ∈ xs) :
    GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.repairName
        (inventoryTileAt i.val) ∈
      (Tile.Construction.Family.Family.ofList (xs.filterMap
          Tile.Construction.Return.SourceDecomposition.repairTile?)).stock := by
  rw [Tile.Construction.Family.Family.stock_ofList, List.mem_toFinset, List.mem_filterMap]
  exact ⟨i, hi, repairTile?_some i⟩

theorem roleRow_registered (r : Role) :
    roleRow r ∈ Tile.Construction.Return.RoleData.realC ∨ roleRow r ∈
        Tile.Construction.Return.RoleData.realD := by
  cases r with
  | cont i =>
      right
      fin_cases i <;> decide +kernel
  | c i =>
      -- the thirteen `C` rows lie in the repaired `C` spans
      have hc : ∀ i : Fin 13, cRow i ∈ Tile.Construction.Return.RoleData.realC := by decide +kernel
      exact Or.inl (hc i)
  | fork =>
      have hf : (143 : Fin 305) ∈ Tile.Construction.Return.RoleData.realD := by decide +kernel
      exact Or.inr hf
  | stop =>
      have hs : (142 : Fin 305) ∈ Tile.Construction.Return.RoleData.realD := by decide +kernel
      exact Or.inr hs

theorem repaired_role_mem (r : Role) :
    GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.repairName
        (inventoryTileAt (roleRow r).val) ∈
      Tile.Construction.Return.SourceDecomposition.repair194.stock := by
  apply (Tile.Construction.Return.SourceDecomposition.repair_mem_iff _).mpr
  rcases roleRow_registered r with hC | hD
  · exact Or.inr (Or.inl (repaired_mem_list _ _ hC))
  · exact Or.inr (Or.inr (repaired_mem_list _ _ hD))

theorem repaired_konn_mem :
    GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.repairName
        (inventoryTileAt row299.val) ∈
      Tile.Construction.Return.SourceDecomposition.repair194.stock := by
  have hr : row299 ∈ Tile.Construction.Return.RoleData.walk11Continuation := by
    simp [row299, Tile.Construction.Return.RoleData.walk11Continuation,
        Tile.Construction.Return.RoleData.emitRepair,
      Tile.Construction.Return.RoleData.walkSpans,
          Tile.Construction.Return.RoleData.RepairSpan.rows]
  have hm := repaired_mem_list _ _ hr
  have hn :
      some (GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.repairName
          (inventoryTileAt row299.val)) ≠
        Tile.Construction.Return.SourceDecomposition.retAin0? := by
    rw [Tile.Construction.Return.SourceDecomposition.retAin0?, repairTile?_some]
    intro h
    have he := congrArg (fun t : PhysicalTile 3 String => (t zm).isSome)
      (Option.some.inj h)
    -- The two `zm` faces are closed facts checked by the kernel (the original `change true =
    -- false at he` made the elaborator evaluate both tiles).
    have h1 : ((GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.repairName
        (inventoryTileAt row299.val))
        zm).isSome = true := by decide +kernel
    have h2 : ((GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.repairName
        (inventoryTileAt Tile.Construction.Return.RoleData.ain0.val)) zm).isSome = false := by
            decide +kernel
    simp only [h1, h2] at he
    cases he
  exact (Tile.Construction.Return.SourceDecomposition.repair_mem_iff _).mpr (Or.inl ⟨hm, hn⟩)

theorem role_ne_konn (r : Role) : sourceFaces r ≠ konnTile := by
  intro h
  have hf : sourceFaces r xm = some .konn := by rw [h]; rfl
  have hd := sourceFaces_portFace r xm .konn hf
  change (xm : Direction 3) = xp at hd
  cases hd

theorem role_ne_gate (r : Role) : sourceFaces r ≠ gateTile := by
  intro h
  have hf : sourceFaces r yp = some .dGate := by rw [h]; rfl
  have hd := sourceFaces_portFace r yp .dGate hf
  change (yp : Direction 3) = ym at hd
  cases hd

theorem gate_ne_konn : gateTile ≠ konnTile := by
  intro h
  have hf := congrFun h xm
  change (none : Option Port) = some .konn at hf
  cases hf

theorem fCS'_role (hstart : StartShape) (s : Fin 4) (r : Role) :
    fCS' s (spellCD 2 s) (sourceFaces r) = spellCD 2 s (sourceFaces r) := by
  classical
  rw [fCS'_off s (spellCD 2 s) _ (role_ne_konn r)]
  unfold Tile.Construction.Family.GateFibre3.fCS
  by_cases h0 : sourceFaces r = sourceFaces (.c 0)
  · rw [if_pos h0, fS_cprime_eq_fN hstart, fN_cprime, ← h0]
  · rw [if_neg h0, if_neg (role_ne_gate r)]

theorem fCS'_gate (s : Fin 4)
    (g : PhysicalTile 3 Port → PhysicalTile 3 String) :
    fCS' s g gateTile = Tile.Construction.Frames.FrozenBgateSides.key s 2 := by
  classical
  rw [fCS'_off s g _ gate_ne_konn]
  simp only [Tile.Construction.Family.GateFibre3.fCS, if_neg (Ne.symm (role_ne_gate (.c 0))),
      if_true]

/-- The fifty typed C′/D′ roles cannot be any of the six removed P5
terminal-fork keys. This finite check reads only their literal physical faces,
not the installed catalog. -/
private theorem spellCD_role_not_delete6 (s : Fin 4) (r : Role) :
    ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
        (spellCD 2 s (sourceFaces r)) := by
  fin_cases s <;> revert r <;> decide +kernel

/-- The repaired RET row used for KONN survives the P5 key replacement. -/
private theorem konnCarrier_not_delete6 (s : Fin 4) :
    ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 (konnCarrier s) := by
  have hz : rotD 2 s zm = zm := by fin_cases s <;> rfl
  have hnon : konnCarrier s zm ≠ none := by
    rw [← hz, konnCarrier, fN_eq_spellWire_of_source 2 s row_source_konn,
      spellWire_face]
    change some _ ≠ none
    intro h
    cases h
  intro hd
  obtain ⟨j, p, _, he⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff _).mp hd
  have ho : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p zm = none := by
    fin_cases j <;> cases p <;> rfl
  exact hnon ((congrArg (fun t : PhysicalTile 3 String => t zm) he).trans ho)

/-- The side gate's concrete faces distinguish it from the removed forks. -/
private theorem sideGate_not_delete6 (s : Fin 4) :
    ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
        (Tile.Construction.Frames.FrozenBgateSides.key s 2) := by
  fin_cases s <;> decide +kernel

/-- The same reference-tile split as native_rt_installed supplies physical
key preservation without a new premise on the public installation theorem. -/
theorem native_rt_not_delete6 (hstart : StartShape) (s : Fin 4) (a : RT) :
    ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
        (fCS' s (spellCD 2 s) (tileOf a)) := by
  cases a with
  | role r =>
      rw [show tileOf (.role r) = sourceFaces r from rfl, fCS'_role hstart]
      exact spellCD_role_not_delete6 s r
  | konn =>
      rw [show tileOf .konn = konnTile from rfl, fCS'_konn]
      exact konnCarrier_not_delete6 s
  | gate =>
      rw [show tileOf .gate = gateTile from rfl, fCS'_gate]
      exact sideGate_not_delete6 s

def cdLabel (s : Fin 4) (p : Port) : String :=
  Tile.Construction.Frames.Frozen.label 2 (portName s p)

def wireLabel (s : Fin 4) (w : Wire) : String :=
  Tile.Construction.Frames.Frozen.label 2 (wireName s w)

theorem wireLabel_cd (s : Fin 4) (p : Port) :
    wireLabel s (.cd p) = cdLabel s p := by
  unfold wireLabel cdLabel
  rw [wireName_cd]

/-- Injectivity of the small, typed source-name grammar, not a generated dictionary. -/
theorem baseName_injective : Function.Injective baseName := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide

theorem wireLabel_injective (s : Fin 4) : Function.Injective (wireLabel s) := by
  intro a b h
  have ht := congrArg String.toList h
  simp only [wireLabel, Tile.Construction.Frames.Frozen.label, wireName, String.toList_append] at ht
  have hb := List.append_cancel_right
    (List.append_cancel_right (List.append_cancel_right ht))
  exact baseName_injective (String.toList_injective hb)

theorem cdLabel_injective (s : Fin 4) : Function.Injective (cdLabel s) := by
  intro p q h
  apply Wire.cd.inj
  apply wireLabel_injective s
  simpa only [wireLabel_cd] using h

private theorem map_hit {A B : Type} (f : A → B) (hf : Function.Injective f)
    (o : Option A) (x : A) :
    o.map f = some (f x) ↔ o = some x := by
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp h
    have hx : a = x := hf he
    simpa only [hx] using ha
  · intro h
    rw [h]
    rfl

def gateLaunch (s : Fin 4) : String :=
  Tile.Construction.Frames.Frozen.label (Tile.Construction.Frames.FrozenBgateSides.totalFrame s 2)
    (Tile.Construction.Frames.FrozenBgate.bfLaunch
        (Tile.Construction.Frames.FrozenBgateSides.totalFrame s 2))

/-- The source-shaped gate has exactly its RET input and its BF output. -/
theorem gate_face (s : Fin 4) (e : Direction 3) :
    Tile.Construction.Frames.FrozenBgateSides.key s 2 (rotD 2 s e) =
      if e = yp then some (cdLabel s .dGate)
      else if e = zp then some (gateLaunch s) else none := by
  fin_cases s <;> rcases e with ⟨a, sign⟩ <;>
    fin_cases a <;> cases sign <;> rfl

/-- Only source-grammar short strings are compared here. -/
theorem gateLaunch_ne_cdLabel (s : Fin 4) (p : Port) :
    gateLaunch s ≠ cdLabel s p := by
  fin_cases s <;> fin_cases p <;> decide

/-- The extra KONN BSTOP face and gate BF face cannot match a CD port. -/
theorem native_hit (hstart : StartShape) (s : Fin 4) (a : RT) (e : Direction 3) (p : Port) :
    fCS' s (spellCD 2 s) (tileOf a) (rotD 2 s e) = some (cdLabel s p) ↔
      tileOf a e = some p := by
  cases a with
  | role r =>
      change fCS' s (spellCD 2 s) (sourceFaces r) (rotD 2 s e) =
        some (cdLabel s p) ↔ sourceFaces r e = some p
      rw [fCS'_role hstart, spellCD_face]
      exact map_hit (cdLabel s) (cdLabel_injective s) (sourceFaces r e) p
  | konn =>
      change fCS' s (spellCD 2 s) konnTile (rotD 2 s e) =
        some (cdLabel s p) ↔ konnTile e = some p
      rw [fCS'_konn, konnCarrier,
        fN_eq_spellWire_of_source 2 s row_source_konn, spellWire_face]
      change (konnSource e).map (wireLabel s) = some (cdLabel s p) ↔
        konnTile e = some p
      rw [← wireLabel_cd s p,
        map_hit (wireLabel s) (wireLabel_injective s)]
      by_cases hx : e = xm
      · subst e
        simp [konnSource, konnTile]
      · by_cases hz : e = zm
        · subst e
          simp [konnSource, konnTile, hx]
        · simp [konnSource, konnTile, hx, hz]
  | gate =>
      change fCS' s (spellCD 2 s) gateTile (rotD 2 s e) =
        some (cdLabel s p) ↔ gateTile e = some p
      rw [fCS'_gate, gate_face]
      by_cases hy : e = yp
      · subst e
        simp only [if_true, gateTile, Option.some.injEq]
        exact ⟨fun h => cdLabel_injective s h, fun h => congrArg (cdLabel s) h⟩
      · by_cases hz : e = zp
        · subst e
          simp [hy, gateTile, gateLaunch_ne_cdLabel s p]
        · simp [hy, hz, gateTile]

theorem rotD_opposite (s : Fin 4) (e : Direction 3) :
    rotD 2 s e.opposite = (rotD 2 s e).opposite := by
  fin_cases s <;> rcases e with ⟨a, sign⟩ <;>
    fin_cases a <;> cases sign <;> rfl

/-- Requested relative spelling relation for the repaired installed map. -/
theorem cdSpellRel_native (hstart : StartShape) (s : Fin 4) :
    CdSpellRel s (fCS' s (spellCD 2 s)) := by
  intro u hu e t ht
  obtain ⟨r, rfl⟩ := hu
  rw [refSys_tileSet] at ht
  change t ∈ (Finset.univ : Finset RT).image tileOf at ht
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ht
  rw [← rotD_opposite s e, fCS'_role hstart, spellCD_face]
  cases h : sourceFaces r e with
  | none => simp
  | some p =>
      simpa only [h, Option.map_some, Option.isSome_some, and_true, cdLabel] using
        (native_hit hstart s a e.opposite p)

/-! ## 8. The free spelling is clean on every tile, not only source roles. -/

end

#print axioms fCS'_off
#print axioms fS_cprime_eq_fN
#print axioms cdSpellRel_native

end Tile.Construction.Return.CdInstalledRepair

#print axioms Tile.Construction.Return.CdInstalledRepair.native_rt_not_delete6
