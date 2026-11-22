/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Return.SourceDecomposition
public import Tile.Construction.Select.StoreSpelling
public import Tile.Construction.Labels.ReplaceChunks

@[expose] public section


/-!
# The 290 return labels, by their source grammar

Every return label `Tile.Construction.Return.RoleData.labelName k` is one of four source spellings
(`ReturnSource.SourceLabel.spell`): the PRB literal (index 0), or the tag `c43-r1-RET:` followed by
a stem (`ret[`, `seed-link`, `R5-centre-port[`) and a remainder. For a wire the remainder is a body
of the return body grammar (`Tile.Construction.Return.BodyGrammar.Body.spell`: a singleton-tuple
literal, a comma and decimal digits, or one of thirteen port literals) followed by `]`.

Each piece is a short literal in which no occurrence of the tag can start (`NoStartIn`) and which
has no `#` byte (`NoByte 35`); both properties are closed under `++`. So every fact below is proved
once per grammar constructor. No label is spelled and no closed `decide` ranges over the 290
labels; the only closed checks are on literals of at most 24 bytes.

Injectivity is proved the same way (`labelName_injective`, `stripDriver_labelName_injective`):
the spelling of a source label determines its constructor by literal heads, a body determines
its family or port and its digits, and an index is recovered from its body by `bodyIndex`, a
left inverse of `Tile.Construction.Return.BodyGrammar.bodyAt` on the wire range. The closed checks
there are on the grammar's literal tables (ten tuple literals, thirteen port literals, ten digits)
and on the nine short numeral lists, never on the 290 labels.

Main results: `labelName_shape`, `stripDriver_ret`, `stripDriver_shape`, `stripDriver_eq`,
`stripDriver_wire`, `stripDriver_noHashChar`, `labelName_injective`,
`stripDriver_labelName_injective`.
-/

set_option autoImplicit false

namespace Tile.Construction.Return.LabelShape

open Tile.Construction.Return.Source
open Tile.Construction.Return.BodyGrammar (Body Digit digitsText)
open Tile.Construction.Select.StoreSpelling (NoStartIn NoByte)

/-- `NoStartIn` is closed under concatenation: each mismatch witness stays inside its part. -/
theorem noStart_append {p q pat : String} (hp : NoStartIn p pat)
    (hq : NoStartIn q pat) : NoStartIn (p ++ q) pat := by
  intro i hi
  simp only [String.toByteArray_append, ByteArray.size_append] at hi ⊢
  by_cases h : i < p.toByteArray.size
  · obtain ⟨k, hk, hik, hne⟩ := hp i h
    refine ⟨k, hk, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_left hik]
    rwa [getElem?_pos p.toByteArray _ hik] at hne
  · obtain ⟨k, hk, hik, hne⟩ := hq (i - p.toByteArray.size) (by omega)
    refine ⟨k, hk, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_right (by omega)]
    rw [getElem?_pos q.toByteArray _ hik] at hne
    have he : i + k - p.toByteArray.size = i - p.toByteArray.size + k := by omega
    simpa only [he] using hne

/-- A text piece of a return label: no start of the tag, no `#` byte, no `'#'` character. -/
def RetPiece (t : String) : Prop :=
  NoStartIn t "c43-r1-RET:" ∧ NoByte 35 t ∧ '#' ∉ t.toList

theorem RetPiece.append {p q : String} (hp : RetPiece p) (hq : RetPiece q) :
    RetPiece (p ++ q) := by
  refine ⟨noStart_append hp.1 hq.1, NoByte.append hp.2.1 hq.2.1, ?_⟩
  rw [String.toList_append, List.mem_append, not_or]
  exact ⟨hp.2.2, hq.2.2⟩

theorem retPiece_empty : RetPiece "" := by
  refine ⟨fun q hq => ?_, fun i hi => ?_, by simp⟩
  · simp at hq
  · simp at hi

theorem retPiece_digits : ∀ ds : List Digit, RetPiece (digitsText ds)
  | [] => retPiece_empty
  | d :: ds => by
    refine RetPiece.append ?_ (retPiece_digits ds)
    unfold RetPiece
    cases d <;> decide +kernel

theorem retPiece_body (b : Body) : RetPiece b.spell := by
  cases b with
  | chain family digits =>
    refine RetPiece.append ?_ (RetPiece.append ?_ (retPiece_digits digits))
    · unfold RetPiece
      cases family <;> decide +kernel
    · unfold RetPiece; decide +kernel
  | port name =>
    unfold RetPiece
    cases name <;> decide +kernel

/-- The three stems that follow the tag. -/
def RetStem (p : String) : Prop :=
  p = "ret[" ∨ p = "seed-link" ∨ p = "R5-centre-port["

theorem retStem_size {p : String} (hp : RetStem p) : 0 < p.utf8ByteSize := by
  rcases hp with rfl | rfl | rfl <;> decide +kernel

theorem retStem_piece {p : String} (hp : RetStem p) : RetPiece p := by
  unfold RetPiece
  rcases hp with rfl | rfl | rfl <;> decide +kernel

/-- **The shape of every return label**, from `Tile.Construction.Return.RoleData.decode`'s
grammar. -/
theorem labelName_shape (k : Fin 290) :
    (k.val = 0 ∧ Tile.Construction.Return.RoleData.labelName k = "c43-r1-PRB:win-climb[in]") ∨
      (k.val ≠ 0 ∧ ∃ p rest, Tile.Construction.Return.RoleData.labelName k = "c43-r1-RET:" ++
          (p ++ rest) ∧
        RetStem p ∧ RetPiece rest) := by
  have hclose : RetPiece "]" := by unfold RetPiece; decide +kernel
  unfold Tile.Construction.Return.RoleData.labelName Tile.Construction.Return.RoleData.decode
      Tile.Construction.Return.Source.decodeWith
  by_cases hc : k = Tile.Construction.Return.RoleData.centreIndex
  · rw [if_pos hc]
    have hk1 : k.val = 1 := by rw [hc]; rfl
    exact Or.inr ⟨by omega, "R5-centre-port[", "]", by decide +kernel,
      Or.inr (Or.inr rfl), hclose⟩
  · rw [if_neg hc]
    have hk1 : k.val ≠ 1 := fun h => hc (Fin.ext (by rw [h]; rfl))
    unfold Tile.Construction.Return.RoleData.decodeNonCentre
    by_cases h2 : k.val < 2
    · rw [if_pos h2]
      exact Or.inl ⟨by omega, rfl⟩
    · rw [if_neg h2]
      by_cases h289 : k.val < 289
      · rw [if_pos h289]
        exact Or.inr ⟨by omega, "ret[", (Tile.Construction.Return.BodyGrammar.bodyAt k.val).spell ++
            "]", rfl,
          Or.inl rfl, RetPiece.append (retPiece_body _) hclose⟩
      · rw [if_neg h289]
        exact Or.inr ⟨by omega, "seed-link", "", by decide +kernel, Or.inr (Or.inl rfl),
          retPiece_empty⟩

theorem ret_take8 (tail : String) :
    ("c43-r1-RET:" ++ tail).toList.take 8 = ("c43-r1-RET:" : String).toList.take 8 := by
  rw [String.toList_append, List.take_append,
    show 8 - ("c43-r1-RET:" : String).toList.length = 0 by decide +kernel,
    List.take_zero, List.append_nil]

theorem ret_ne_prb (tail : String) : "c43-r1-RET:" ++ tail ≠ "c43-r1-PRB:win-climb[in]" := by
  intro he
  have hh := congrArg (fun s : String => s.toList.take 8) he
  simp only [ret_take8] at hh
  exact (by decide +kernel : ("c43-r1-RET:" : String).toList.take 8 ≠
    ("c43-r1-PRB:win-climb[in]" : String).toList.take 8) hh

/-- `stripDriver` on a tagged label: the one leading tag becomes `c43-r1-`, and the text after
it is kept, since no further tag can start in it
(`Tile.Construction.Labels.ReplaceChunks.replace_chunks`). -/
theorem stripDriver_ret (t : String) (ht : NoStartIn t "c43-r1-RET:") (ht0 : 0 < t.utf8ByteSize) :
    Tile.Construction.Return.SourceDecomposition.stripDriver ("c43-r1-RET:" ++ t) = "c43-r1-" ++
        t := by
  unfold Tile.Construction.Return.SourceDecomposition.stripDriver
  rw [if_neg (ret_ne_prb t)]
  have hpat : ("c43-r1-RET:" : String) ≠ "" := by decide +kernel
  have htne : t ≠ "c43-r1-RET:" := by
    rintro rfl
    obtain ⟨k, hk, -, hne⟩ := ht 0 (by decide +kernel)
    exact hne (by rw [Nat.zero_add])
  have hcat : "c43-r1-RET:" ++ t =
      Tile.Construction.Labels.ReplaceChunks.concat ["c43-r1-RET:", t] := by
    simp [Tile.Construction.Labels.ReplaceChunks.concat]
  rw [hcat, Tile.Construction.Labels.ReplaceChunks.replace_chunks _ _ hpat]
  · simp [Tile.Construction.Labels.ReplaceChunks.render,
      Tile.Construction.Labels.ReplaceChunks.concat, htne]
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact Tile.Construction.Labels.ReplaceChunks.chunk_pat _
    · exact Or.inr ⟨ht0, ht⟩

/-- The stripped spelling: the PRB substitute, or `c43-r1-`, a stem and a remainder. -/
theorem stripDriver_shape (k : Fin 290) :
    (k.val = 0 ∧ Tile.Construction.Return.SourceDecomposition.stripDriver
        (Tile.Construction.Return.RoleData.labelName k) =
        "c43-r1-win-climb[in]") ∨
      (k.val ≠ 0 ∧ ∃ p rest, Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k) =
        ("c43-r1-" ++ p) ++ rest ∧ RetStem p ∧ RetPiece rest) := by
  rcases labelName_shape k with ⟨h0, hl⟩ | ⟨h0, p, rest, hl, hs, hr⟩
  · left
    refine ⟨h0, ?_⟩
    rw [hl]
    simp [Tile.Construction.Return.SourceDecomposition.stripDriver]
  · right
    refine ⟨h0, p, rest, ?_, hs, hr⟩
    rw [hl, stripDriver_ret _ (noStart_append (retStem_piece hs).1 hr.1)
      (by rw [String.utf8ByteSize_append]; have := retStem_size hs; omega),
      String.append_assoc]

/-- `stripDriver (labelName k)` in closed, `.replace`-free form: the PRB literal, or `"c43-r1-"`
followed by the text after the 11-character tag. -/
theorem stripDriver_eq (k : Fin 290) :
    Tile.Construction.Return.SourceDecomposition.stripDriver
        (Tile.Construction.Return.RoleData.labelName k) =
      if k.val = 0 then "c43-r1-win-climb[in]"
      else "c43-r1-" ++ String.ofList ((Tile.Construction.Return.RoleData.labelName k).toList.drop
              11) := by
  rcases labelName_shape k with ⟨h0, hl⟩ | ⟨h0, p, rest, hl, hs, hr⟩
  · rw [if_pos h0, hl]
    simp [Tile.Construction.Return.SourceDecomposition.stripDriver]
  · rw [if_neg h0, hl, stripDriver_ret _ (noStart_append (retStem_piece hs).1 hr.1)
      (by rw [String.utf8ByteSize_append]; have := retStem_size hs; omega),
      String.toList_append,
      List.drop_left' (by decide +kernel : ("c43-r1-RET:" : String).toList.length = 11),
      String.ofList_toList]

/-- No byte of a stripped label is `#`. -/
theorem stripDriver_noHash (k : Fin 290) :
    NoByte 35 (Tile.Construction.Return.SourceDecomposition.stripDriver
        (Tile.Construction.Return.RoleData.labelName k)) := by
  rcases stripDriver_shape k with ⟨-, he⟩ | ⟨-, p, rest, he, hs, hr⟩ <;> rw [he]
  · decide +kernel
  · exact NoByte.append (NoByte.append (by decide +kernel) (retStem_piece hs).2.1) hr.2.1

/-- No `'#'` character in a stripped label. -/
theorem stripDriver_noHashChar (k : Fin 290) :
    '#' ∉ (Tile.Construction.Return.SourceDecomposition.stripDriver
        (Tile.Construction.Return.RoleData.labelName k)).toList := by
  rcases stripDriver_shape k with ⟨-, he⟩ | ⟨-, p, rest, he, hs, hr⟩ <;> rw [he]
  · decide +kernel
  · rw [String.toList_append, List.mem_append, not_or]
    exact ⟨by rcases hs with rfl | rfl | rfl <;> decide +kernel, hr.2.2⟩

theorem stripDriver_prb :
    Tile.Construction.Return.SourceDecomposition.stripDriver "c43-r1-PRB:win-climb[in]" =
        "c43-r1-win-climb[in]" := by
  simp [Tile.Construction.Return.SourceDecomposition.stripDriver]

/-- A wire label (`2 ≤ k < 289`) spelled from its body. -/
theorem labelName_wire (k : Fin 290) (h2 : 2 ≤ k.val) (h289 : k.val < 289) :
    Tile.Construction.Return.RoleData.labelName k =
      "c43-r1-RET:" ++ ("ret[" ++ ((Tile.Construction.Return.BodyGrammar.bodyAt k.val).spell ++
          "]")) := by
  have hc : k ≠ Tile.Construction.Return.RoleData.centreIndex := by
    intro h
    have h1 : k.val = 1 := by rw [h]; rfl
    omega
  unfold Tile.Construction.Return.RoleData.labelName Tile.Construction.Return.RoleData.decode
      Tile.Construction.Return.Source.decodeWith
  rw [if_neg hc]
  unfold Tile.Construction.Return.RoleData.decodeNonCentre
  rw [if_neg (by omega), if_pos h289]
  rfl

/-- A stripped wire label lies in the `c43-r1-ret[` namespace. -/
theorem stripDriver_wire (k : Fin 290) (h2 : 2 ≤ k.val) (h289 : k.val < 289) :
    Tile.Construction.Return.SourceDecomposition.stripDriver
        (Tile.Construction.Return.RoleData.labelName k) =
      "c43-r1-ret[" ++ ((Tile.Construction.Return.BodyGrammar.bodyAt k.val).spell ++ "]") := by
  have hclose : RetPiece "]" := by unfold RetPiece; decide +kernel
  have hstem : RetStem "ret[" := Or.inl rfl
  have ht := RetPiece.append (retStem_piece hstem)
    (RetPiece.append (retPiece_body (Tile.Construction.Return.BodyGrammar.bodyAt k.val)) hclose)
  rw [labelName_wire k h2 h289, stripDriver_ret _ ht.1
    (by rw [String.utf8ByteSize_append]; have := retStem_size hstem; omega),
    ← String.append_assoc,
    show ("c43-r1-" : String) ++ "ret[" = "c43-r1-ret[" by decide +kernel]

/-! ## Injectivity, by the grammar -/

section Injective

open Tile.Construction.Return.BodyGrammar
open Tile.Construction.Labels.SourceSpell (ChainFamily)

/-- Two strings that begin with literals neither of which is a prefix of the other differ. -/
theorem append_ne_of_heads {p q x y : String}
    (h : ¬ p.toList <+: q.toList ∧ ¬ q.toList <+: p.toList) : p ++ x ≠ q ++ y := by
  intro he
  have hl := congrArg String.toList he
  rw [String.toList_append, String.toList_append] at hl
  have h2 : q.toList <+: p.toList ++ x.toList := by
    rw [hl]
    exact List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix (List.prefix_append p.toList x.toList) h2 with h1 | h1
  exacts [h.1 h1, h.2 h1]

theorem digit_text_length (d : Digit) : d.text.toList.length = 1 := by
  cases d <;> decide +kernel

theorem digit_text_inj (d e : Digit) (h : d.text.toList = e.text.toList) : d = e := by
  revert h
  cases d <;> cases e <;> decide +kernel

theorem digitsText_inj : ∀ {ds es : List Digit}, digitsText ds = digitsText es → ds = es
  | [], [], _ => rfl
  | [], e :: es, h => by
    have hl := congrArg (fun s : String => s.toList.length) h
    simp [digitsText, String.toList_append, digit_text_length] at hl
    omega
  | d :: ds, [], h => by
    have hl := congrArg (fun s : String => s.toList.length) h
    simp [digitsText, String.toList_append, digit_text_length] at hl
  | d :: ds, e :: es, h => by
    have hl := congrArg String.toList h
    simp only [digitsText, String.toList_append] at hl
    obtain ⟨h1, h2⟩ := List.append_inj hl (by rw [digit_text_length, digit_text_length])
    rw [digit_text_inj d e h1, digitsText_inj (String.toList_injective h2)]

theorem tupleText_heads (f g : ChainFamily) (hfg : f ≠ g) :
    ¬ f.tupleText.toList <+: g.tupleText.toList ∧
      ¬ g.tupleText.toList <+: f.tupleText.toList := by
  revert hfg
  cases f <;> cases g <;> decide +kernel

theorem port_text_inj (p q : Port) (h : p.text = q.text) : p = q := by
  revert h
  cases p <;> cases q <;> decide +kernel

theorem port_tuple_heads (p : Port) (f : ChainFamily) :
    ¬ p.text.toList <+: f.tupleText.toList ∧ ¬ f.tupleText.toList <+: p.text.toList := by
  cases p <;> cases f <;> decide +kernel

theorem port_ne_chain (p : Port) (f : ChainFamily) (ds : List Digit) :
    p.text ≠ f.tupleText ++ ("," ++ digitsText ds) := by
  intro he
  refine append_ne_of_heads (x := "") (y := "," ++ digitsText ds) (port_tuple_heads p f) ?_
  rw [String.append_empty]
  exact he

/-- A body is determined by its spelling. -/
theorem Body.spell_inj : ∀ {a b : Body}, a.spell = b.spell → a = b
  | .chain f ds, .chain g es, h => by
    simp only [Body.spell] at h
    by_cases hfg : f = g
    · subst hfg
      have hl := congrArg String.toList h
      simp only [String.toList_append] at hl
      have h2 := List.append_cancel_left (List.append_cancel_left hl)
      rw [digitsText_inj (String.toList_injective h2)]
    · exact absurd h (append_ne_of_heads (tupleText_heads f g hfg))
  | .port p, .port q, h => by
    simp only [Body.spell] at h
    rw [port_text_inj p q h]
  | .chain f ds, .port q, h => by
    simp only [Body.spell] at h
    exact absurd h.symm (port_ne_chain q f ds)
  | .port p, .chain g es, h => by
    simp only [Body.spell] at h
    exact absurd h (port_ne_chain p g es)

theorem wire_ne (x lit : String)
    (hh : ¬ ("c43-r1-RET:ret[" : String).toList <+: lit.toList ∧
      ¬ lit.toList <+: ("c43-r1-RET:ret[" : String).toList) :
    (Tile.Construction.Return.Source.SourceLabel.retWire x).spell ≠ lit := by
  intro he
  refine append_ne_of_heads (x := x ++ "]") (y := "") hh ?_
  rw [String.append_empty, ← he]
  show "c43-r1-RET:ret[" ++ (x ++ "]") = "c43-r1-RET:" ++ ("ret[" ++ (x ++ "]"))
  rw [show ("c43-r1-RET:ret[" : String) = "c43-r1-RET:" ++ "ret[" by decide +kernel,
    String.append_assoc]

/-- A source label is determined by its spelling. -/
theorem spell_injective : Function.Injective Tile.Construction.Return.Source.SourceLabel.spell := by
  intro a b h
  cases a <;> cases b
  all_goals first
    | rfl
    | exact absurd h (by decide +kernel)
    | exact absurd h (wire_ne _ _ (by decide +kernel))
    | exact absurd h.symm (wire_ne _ _ (by decide +kernel))
    | skip
  rename_i x y
  have hl := congrArg String.toList h
  simp only [Tile.Construction.Return.Source.SourceLabel.spell, String.toList_append] at hl
  rw [String.toList_injective
    (List.append_cancel_right (List.append_cancel_left (List.append_cancel_left hl)))]

theorem toSource_injective :
    Function.Injective Tile.Construction.Return.Source.NonCentreLabel.toSource := by
  intro a b h
  cases a <;> cases b <;> simp_all [Tile.Construction.Return.Source.NonCentreLabel.toSource]

theorem decodeNonCentre_cases (i : Fin 290) :
    (i.val < 2 ∧ Tile.Construction.Return.RoleData.decodeNonCentre i = .prbClimb) ∨
    (2 ≤ i.val ∧ i.val < 289 ∧
      Tile.Construction.Return.RoleData.decodeNonCentre i = .retWire (bodyAt i.val).spell) ∨
    (i.val = 289 ∧ Tile.Construction.Return.RoleData.decodeNonCentre i = .seedLink) := by
  have hi := i.isLt
  unfold Tile.Construction.Return.RoleData.decodeNonCentre
  by_cases h2 : i.val < 2
  · exact Or.inl ⟨h2, if_pos h2⟩
  · by_cases h289 : i.val < 289
    · exact Or.inr (Or.inl ⟨by omega, h289, by rw [if_neg h2, if_pos h289]⟩)
    · exact Or.inr (Or.inr ⟨by omega, by rw [if_neg h2, if_neg h289]⟩)

/-- Offset and numeral limit of each chain family's index range in `bodyAt`. -/
def famSpan : ChainFamily → Nat × Nat
  | .acont => (2, 39)
  | .ain => (41, 8)
  | .astop => (49, 12)
  | .bcont => (61, 32)
  | .bin => (93, 18)
  | .bstop => (111, 28)
  | .c => (139, 12)
  | .dcont => (151, 34)
  | .start => (185, 91)
  | .dstop => (0, 0)

/-- Position of a port in `portAt`. -/
def portIndex : Port → Nat
  | .aEntry => 0
  | .ainCont => 1
  | .ainFork => 2
  | .ainStop => 3
  | .bEntry => 4
  | .binCont => 5
  | .binFork => 6
  | .binStop => 7
  | .dCont => 8
  | .dEntry => 9
  | .dGate => 10
  | .dStop => 11
  | .konn => 12

/-- The index of a wire body: a left inverse of `bodyAt` on `[2, 289)`. -/
def bodyIndex : Body → Nat
  | .chain f ds => (famSpan f).1 + List.idxOf ds (numeralsBelow (famSpan f).2)
  | .port p => 276 + portIndex p

/-- The nine numeral lists used by `bodyAt` have no repeat and the stated length
(lists of at most 91 digit lists; no strings). -/
theorem numerals_nodup : ∀ L ∈ [39, 8, 12, 32, 18, 28, 34, 91],
    (numeralsBelow L).Nodup ∧ (numeralsBelow L).length = L := by
  decide +kernel

theorem idx_numeralAt {L r : Nat}
    (hL : (numeralsBelow L).Nodup ∧ (numeralsBelow L).length = L) (hr : r < L) :
    List.idxOf (numeralAt L r) (numeralsBelow L) = r := by
  have h2 := hL.2
  unfold numeralAt
  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact hL.1.idxOf_getElem r (by omega)

theorem port_index_at : ∀ r : Fin 13, portIndex (portAt r.val) = r.val := by
  decide +kernel

theorem bodyIndex_bodyAt {i : Nat} (h2 : 2 ≤ i) (h289 : i < 289) :
    bodyIndex (bodyAt i) = i := by
  have hN := numerals_nodup
  unfold bodyAt
  split_ifs
  · simp only [bodyIndex, famSpan]
    rw [idx_numeralAt (hN 39 (by decide)) (by omega)]; omega
  · simp only [bodyIndex, famSpan]
    rw [idx_numeralAt (hN 8 (by decide)) (by omega)]; omega
  · simp only [bodyIndex, famSpan]
    rw [idx_numeralAt (hN 12 (by decide)) (by omega)]; omega
  · simp only [bodyIndex, famSpan]
    rw [idx_numeralAt (hN 32 (by decide)) (by omega)]; omega
  · simp only [bodyIndex, famSpan]
    rw [idx_numeralAt (hN 18 (by decide)) (by omega)]; omega
  · simp only [bodyIndex, famSpan]
    rw [idx_numeralAt (hN 28 (by decide)) (by omega)]; omega
  · simp only [bodyIndex, famSpan]
    rw [idx_numeralAt (hN 12 (by decide)) (by omega)]; omega
  · simp only [bodyIndex, famSpan]
    rw [idx_numeralAt (hN 34 (by decide)) (by omega)]; omega
  · simp only [bodyIndex, famSpan]
    rw [idx_numeralAt (hN 91 (by decide)) (by omega)]; omega
  · simp only [bodyIndex]
    have h := port_index_at ⟨i - 276, by omega⟩
    dsimp only at h
    omega

/-- **The 290 return labels are pairwise distinct**, by the grammar. -/
theorem labelName_injective : Function.Injective Tile.Construction.Return.RoleData.labelName := by
  intro a b h
  have hd : Tile.Construction.Return.RoleData.decode a =
      Tile.Construction.Return.RoleData.decode b := spell_injective h
  by_cases ha : a = Tile.Construction.Return.RoleData.centreIndex
  · have hb := (Tile.Construction.Return.RoleData.decode_eq_centre_iff b).mp
      (hd ▸ (Tile.Construction.Return.RoleData.decode_eq_centre_iff a).mpr ha)
    rw [ha, hb]
  have hb : b ≠ Tile.Construction.Return.RoleData.centreIndex := fun hb =>
    ha ((Tile.Construction.Return.RoleData.decode_eq_centre_iff a).mp
      (hd.trans ((Tile.Construction.Return.RoleData.decode_eq_centre_iff b).mpr hb)))
  have ha1 : a.val ≠ 1 := fun h1 => ha (Fin.ext (by rw [h1]; rfl))
  have hb1 : b.val ≠ 1 := fun h1 => hb (Fin.ext (by rw [h1]; rfl))
  have hdn : Tile.Construction.Return.RoleData.decodeNonCentre a =
      Tile.Construction.Return.RoleData.decodeNonCentre b := by
    have h' := hd
    unfold Tile.Construction.Return.RoleData.decode Tile.Construction.Return.Source.decodeWith at h'
    rw [if_neg ha, if_neg hb] at h'
    exact toSource_injective h'
  apply Fin.ext
  rcases decodeNonCentre_cases a with ⟨a2, ea⟩ | ⟨a2, a289, ea⟩ | ⟨a289, ea⟩ <;>
    rcases decodeNonCentre_cases b with ⟨b2, eb⟩ | ⟨b2, b289, eb⟩ | ⟨b289, eb⟩ <;>
    rw [ea, eb] at hdn
  · omega
  · exact absurd hdn (by simp)
  · exact absurd hdn (by simp)
  · exact absurd hdn (by simp)
  · have hbody := congrArg bodyIndex (Body.spell_inj
      (Tile.Construction.Return.Source.NonCentreLabel.retWire.inj hdn))
    rw [bodyIndex_bodyAt a2 a289, bodyIndex_bodyAt b2 b289] at hbody
    exact hbody
  · exact absurd hdn (by simp)
  · exact absurd hdn (by simp)
  · exact absurd hdn (by simp)
  · omega

end Injective

/-- **`stripDriver ∘ labelName` is injective**: stripping the tag loses no information. -/
theorem stripDriver_labelName_injective {a b : Fin 290}
    (h : Tile.Construction.Return.SourceDecomposition.stripDriver
        (Tile.Construction.Return.RoleData.labelName a) =
      Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName b)) : a = b := by
  have key : ∀ {k : Fin 290} {p rest : String}, RetStem p → RetPiece rest →
      Tile.Construction.Return.RoleData.labelName k = "c43-r1-RET:" ++ (p ++ rest) →
      Tile.Construction.Return.SourceDecomposition.stripDriver
          (Tile.Construction.Return.RoleData.labelName k) = "c43-r1-" ++ (p ++ rest) := by
    intro k p rest hp hr hl
    rw [hl, stripDriver_ret _ (noStart_append (retStem_piece hp).1 hr.1)
      (by rw [String.utf8ByteSize_append]; have := retStem_size hp; omega)]
  have prb : ∀ {p rest : String}, RetStem p →
      ("c43-r1-win-climb[in]" : String) ≠ "c43-r1-" ++ (p ++ rest) := by
    intro p rest hp he
    rw [← String.append_assoc] at he
    have he' : ("c43-r1-win-climb[in]" : String) ++ "" = _ := String.append_empty.trans he
    rcases hp with rfl | rfl | rfl <;>
      exact append_ne_of_heads (by decide +kernel) he'
  rcases labelName_shape a with ⟨a0, ha⟩ | ⟨a0, p, r, ha, hp, hr⟩ <;>
    rcases labelName_shape b with ⟨b0, hb⟩ | ⟨b0, q, s, hb, hq, hs⟩
  · exact Fin.ext (by omega)
  · rw [key hq hs hb, ha, stripDriver_prb] at h
    exact absurd h (prb hq)
  · rw [key hp hr ha, hb, stripDriver_prb] at h
    exact absurd h.symm (prb hp)
  · rw [key hp hr ha, key hq hs hb] at h
    have h' := congrArg String.toList h
    simp only [String.toList_append] at h'
    have h'' : p ++ r = q ++ s := String.toList_injective (by
      simp only [String.toList_append]
      exact List.append_cancel_left h')
    exact labelName_injective (by rw [ha, hb, h''])

end Tile.Construction.Return.LabelShape

#print axioms Tile.Construction.Return.LabelShape.stripDriver_eq
#print axioms Tile.Construction.Return.LabelShape.stripDriver_noHash
#print axioms Tile.Construction.Return.LabelShape.labelName_injective
#print axioms Tile.Construction.Return.LabelShape.stripDriver_labelName_injective
#print axioms Tile.Construction.Return.LabelShape.stripDriver_wire
#print axioms Tile.Construction.Return.LabelShape.stripDriver_noHashChar
