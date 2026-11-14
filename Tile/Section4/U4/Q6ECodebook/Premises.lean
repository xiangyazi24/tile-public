/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.Q6ECodebook.Ascii

@[expose] public section


/-!
# The Q6E codebook, part 3: the eight carried premises from the entry shape

Eight Round3 census modules carry one statement each about the generated Q6E codebook
`Q6EvenLabelData.labelAt`. This module restates each one verbatim (its predicate and the
literal head it separates from are copied, with the defining module named) and derives it from
`CodebookShape`: every entry is `""` or has `Shape`. `Q6ECodebook.Facts` proves
`CodebookShape` by the kernel check, so each premise there becomes a theorem.

| premise | defining module | what it reads |
|---|---|---|
| `Q6ECodebookStem` | `R5ForeignLabelCensusHard` (field 7) | head ≠ `S`, incomparable with `c43-r1-DRP:` |
| `Q6ECodebookBF` | `R5SelExhaustion` (field 8) | incomparable with `c43-r1-BF` |
| `Q6ECodebookGate` | `R5GateFibre2` | incomparable with `c43-r1-ret[D,gate]#side` |
| `Q6ECodebookGate` | `R5GateFibre3` | incomparable with `c43-r1-win-climb[in]#side` |
| `Q6ECodebookZStem` | `R5FamilyAlphabetPresenter` | incomparable with the four `zStems` |
| `Q6ECodebookNoModeEnd` | `R5DelayCensusC` | last character not `D`, `T` |
| `Q6ECodebookCentreFree` | `R5TipFibreCensus` | first nine characters differ from `c43-r1-R5` |
| `Q6ECodebookEdgeFree` | `R5ApexEdgeFibre` | one of the first 22 characters differs from `c43-r1-edge[R5-apex39,` |

In each case the Round3 premise and the copy here have the same body up to unfolding of
definitions, so the Round3 adapter is `exact`.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.Q6ECodebook

/-- The statement `Q6ECodebook.Facts` proves by the kernel check. -/
def CodebookShape : Prop :=
  ∀ k : Nat, Q6EvenLabelData.labelAt k = "" ∨ Shape (Q6EvenLabelData.labelAt k)

/-! ## Generic consequences of `Shape` -/

theorem prefixes16_length : ∀ p ∈ prefixes16, p.length = 16 := by decide

theorem shape_prefix {s : String} (h : Shape s) :
    ∃ p ∈ prefixes16, ∃ rest, s.toList = p ++ rest := h.1

theorem shape_getElem {s : String} (h : Shape s) :
    ∃ p ∈ prefixes16, ∀ k, k < 16 → s.toList[k]? = p[k]? := by
  obtain ⟨p, hp, rest, hs⟩ := h.1
  refine ⟨p, hp, fun k hk => ?_⟩
  rw [hs, List.getElem?_append_left (by rw [prefixes16_length p hp]; exact hk)]

theorem shape_length {s : String} (h : Shape s) : 16 ≤ s.toList.length := by
  obtain ⟨p, hp, rest, hs⟩ := h.1
  rw [hs, List.length_append, prefixes16_length p hp]
  omega

theorem shape_take {s : String} (h : Shape s) (n : Nat) (hn : n ≤ 16) :
    ∃ p ∈ prefixes16, s.toList.take n = p.take n := by
  obtain ⟨p, hp, rest, hs⟩ := h.1
  refine ⟨p, hp, ?_⟩
  rw [hs, List.take_append_of_le_length (by rw [prefixes16_length p hp]; exact hn)]

theorem shape_incomparable {s : String} (h : Shape s) {q : List Char} (hq : q ∈ premiseStems) :
    ¬ q <+: s.toList ∧ ¬ s.toList <+: q := h.2.2 q hq

theorem shape_last {s : String} (h : Shape s) :
    s.toList.getLast? = some ']' ∨ s.toList.getLast? = some 'k' := h.2.1

/-! ## The literal heads, as character lists -/

theorem drp_toList : ("c43-r1-DRP:" : String).toList =
    ['c', '4', '3', '-', 'r', '1', '-', 'D', 'R', 'P', ':'] := by decide +kernel

theorem seed_toList : ("SEED:" : String).toList = ['S', 'E', 'E', 'D', ':'] := by decide +kernel

theorem tdn_toList : ("c43-r1-north[north17[base,lo[e,e:kTDN.12,3]]]" : String).toList =
    ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h',
      '1', '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'e', ',', 'e', ':', 'k', 'T', 'D',
      'N', '.', '1', '2', ',', '3', ']', ']', ']'] := by decide +kernel

theorem port_toList : ("c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,3]]]" : String).toList =
    ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h',
      '1', '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'o', ',', 'o', ':', 'k', 'Q', '6',
      'S', 'E', 'R', '.', 'H', 'E', 'A', 'D', ',', '3', ']', ']', ']'] := by decide +kernel

theorem gate2_toList : ("c43-r1-ret[D,gate]#side" : String).toList =
    ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 't', '[', 'D', ',', 'g', 'a', 't', 'e', ']',
      '#', 's', 'i', 'd', 'e'] := by decide +kernel

theorem gate3_toList : ("c43-r1-win-climb[in]#side" : String).toList =
    ['c', '4', '3', '-', 'r', '1', '-', 'w', 'i', 'n', '-', 'c', 'l', 'i', 'm', 'b', '[', 'i',
      'n', ']', '#', 's', 'i', 'd', 'e'] := by decide +kernel

theorem bf_toList : ("c43-r1-BF" : String).toList = ['c', '4', '3', '-', 'r', '1', '-', 'B', 'F'] := by
  decide +kernel

theorem centre_toList : ("c43-r1-R5-centre-port[" : String).toList =
    ['c', '4', '3', '-', 'r', '1', '-', 'R', '5', '-', 'c', 'e', 'n', 't', 'r', 'e', '-', 'p',
      'o', 'r', 't', '['] := by decide +kernel

theorem edge_toList : ("c43-r1-edge[R5-apex39," : String).toList =
    ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'R', '5', '-', 'a', 'p', 'e',
      'x', '3', '9', ','] := by decide +kernel

/-- A codebook entry with `Shape` is prefix-incomparable with each of the nine literal heads. -/
theorem shape_incomparable_str {s : String} (h : Shape s) (q : String)
    (hq : q ∈ ["SEED:", "c43-r1-DRP:", "c43-r1-north[north17[base,lo[e,e:kTDN.12,3]]]",
      "c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,3]]]", "c43-r1-ret[D,gate]#side",
      "c43-r1-win-climb[in]#side", "c43-r1-BF", "c43-r1-R5-centre-port[",
      "c43-r1-edge[R5-apex39,"]) :
    ¬ q.toList <+: s.toList ∧ ¬ s.toList <+: q.toList := by
  apply shape_incomparable h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [seed_toList]; decide
  · rw [drp_toList]; decide
  · rw [tdn_toList]; decide
  · rw [port_toList]; decide
  · rw [gate2_toList]; decide
  · rw [gate3_toList]; decide
  · rw [bf_toList]; decide
  · rw [centre_toList]; decide
  · rw [edge_toList]; decide

/-! ## 1. `R5ForeignLabelCensusHard.Q6ECodebookStem` (field 7) -/

namespace Hard

abbrev drpStem : List Char := ("c43-r1-DRP:" : String).toList

def Sep (p : String) : Prop :=
  p.toList ≠ [] ∧ p.toList.head? ≠ some 'S' ∧ ¬ p.toList <+: drpStem ∧ ¬ drpStem <+: p.toList

def Stem (ℓ : String) : Prop := ∃ p rest, Sep p ∧ ℓ = p ++ rest

def Q6ECodebookStem : Prop :=
  ∀ k : Nat, Stem (Q6EvenLabelData.labelAt k) ∨ Q6EvenLabelData.labelAt k = ""

theorem prefixes16_head : ∀ p ∈ prefixes16, p ≠ [] ∧ p.head? ≠ some 'S' := by decide

theorem sep_of_shape {s : String} (h : Shape s) : Sep s := by
  obtain ⟨p, hp, rest, hs⟩ := h.1
  obtain ⟨hne, hS⟩ := prefixes16_head p hp
  have hd := shape_incomparable_str h "c43-r1-DRP:" (by simp)
  refine ⟨?_, ?_, hd.2, hd.1⟩
  · rw [hs]
    exact List.append_ne_nil_of_left_ne_nil hne rest
  · rw [hs, List.head?_append_of_ne_nil _ hne]
    exact hS

theorem q6eCodebookStem (H : CodebookShape) : Q6ECodebookStem := by
  intro k
  rcases H k with h | h
  · exact Or.inr h
  · exact Or.inl ⟨_, "", sep_of_shape h, String.append_empty.symm⟩

end Hard

/-! ## 2. `R5SelExhaustion.Q6ECodebookBF` (field 8) -/

namespace BF

def Sep (p : String) : Prop :=
  ¬ p.toList <+: ("c43-r1-BF" : String).toList ∧ ¬ ("c43-r1-BF" : String).toList <+: p.toList

def Stem (ℓ : String) : Prop := ∃ p rest, Sep p ∧ ℓ = p ++ rest

def Q6ECodebookBF : Prop :=
  ∀ k : Nat, Stem (Q6EvenLabelData.labelAt k) ∨ Q6EvenLabelData.labelAt k = ""

theorem q6eCodebookBF (H : CodebookShape) : Q6ECodebookBF := by
  intro k
  rcases H k with h | h
  · exact Or.inr h
  · have hd := shape_incomparable_str h "c43-r1-BF" (by simp)
    exact Or.inl ⟨_, "", ⟨hd.2, hd.1⟩, String.append_empty.symm⟩

end BF

/-! ## 3. `R5GateFibre2.Q6ECodebookGate` and `R5GateFibre3.Q6ECodebookGate` -/

namespace Gate

/-- `R5GateFibre.G`, the target of `R5GateFibre2`. -/
def G2 : String := "c43-r1-ret[D,gate]#side"

/-- `R5GateFibre3.G`. -/
def G3 : String := "c43-r1-win-climb[in]#side"

def Sep (G : String) (p : String) : Prop :=
  p.toList ≠ [] ∧ ¬ p.toList <+: G.toList ∧ ¬ G.toList <+: p.toList

def Stem (G : String) (ℓ : String) : Prop := ∃ p rest, Sep G p ∧ ℓ = p ++ rest

def Q6ECodebookGate (G : String) : Prop :=
  ∀ k : Nat, Stem G (Q6EvenLabelData.labelAt k) ∨ Q6EvenLabelData.labelAt k = ""

theorem q6eCodebookGate_of (G : String) (hG : G = G2 ∨ G = G3) (H : CodebookShape) :
    Q6ECodebookGate G := by
  intro k
  rcases H k with h | h
  · exact Or.inr h
  · have hd := shape_incomparable_str h G (by rcases hG with rfl | rfl <;> simp [G2, G3])
    have hne : (Q6EvenLabelData.labelAt k).toList ≠ [] := by
      intro he
      have := shape_length h
      rw [he] at this
      simp at this
    exact Or.inl ⟨_, "", ⟨hne, hd.2, hd.1⟩, String.append_empty.symm⟩

theorem q6eCodebookGate2 (H : CodebookShape) : Q6ECodebookGate G2 :=
  q6eCodebookGate_of G2 (Or.inl rfl) H

theorem q6eCodebookGate3 (H : CodebookShape) : Q6ECodebookGate G3 :=
  q6eCodebookGate_of G3 (Or.inr rfl) H

end Gate

/-! ## 4. `R5FamilyAlphabetPresenter.Q6ECodebookZStem` -/

namespace Z

/-- `[ "SEED:", "c43-r1-DRP:", FamilySeedV7g.tdnLaunch, DRPString.portLabel ]`, unfolded. -/
def zStems : List String :=
  ["SEED:", "c43-r1-DRP:", "c43-r1-north[north17[base,lo[e,e:kTDN.12,3]]]",
    "c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,3]]]"]

def ZSep (p : String) : Prop :=
  ∀ q ∈ zStems, ¬ q.toList <+: p.toList ∧ ¬ p.toList <+: q.toList

def ZStem (ℓ : String) : Prop := ∃ p rest, ZSep p ∧ ℓ = p ++ rest

def Q6ECodebookZStem : Prop :=
  ∀ k : Nat, ZStem (Q6EvenLabelData.labelAt k) ∨ Q6EvenLabelData.labelAt k = ""

theorem q6eCodebookZStem (H : CodebookShape) : Q6ECodebookZStem := by
  intro k
  rcases H k with h | h
  · exact Or.inr h
  · refine Or.inl ⟨_, "", fun q hq => ?_, String.append_empty.symm⟩
    apply shape_incomparable_str h q
    simp only [zStems, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> simp

end Z

/-! ## 5. `R5DelayCensusC.Q6ECodebookNoModeEnd` -/

namespace Delay

/-- `R5DelayNativeLaw.lastC`. -/
def lastC (x : String) : Option Char := x.toList.getLast?

def Q6ECodebookNoModeEnd : Prop :=
  ∀ k : Nat, lastC (Q6EvenLabelData.labelAt k) ≠ some 'D' ∧
    lastC (Q6EvenLabelData.labelAt k) ≠ some 'T'

theorem q6eCodebookNoModeEnd (H : CodebookShape) : Q6ECodebookNoModeEnd := by
  intro k
  unfold lastC
  rcases H k with h | h
  · rw [h]
    exact ⟨by decide, by decide⟩
  · rcases shape_last h with hl | hl <;> rw [hl] <;> exact ⟨by decide, by decide⟩

end Delay

/-! ## 6. `R5TipFibreCensus.Q6ECodebookCentreFree` -/

namespace Centre

def centreStem : String := "c43-r1-R5-centre-port["

def Q6ECodebookCentreFree : Prop :=
  ∀ k : Nat, (9 ≤ (Q6EvenLabelData.labelAt k).toList.length ∧
      (Q6EvenLabelData.labelAt k).toList.take 9 ≠ centreStem.toList.take 9) ∨
    Q6EvenLabelData.labelAt k = ""

theorem prefixes16_take9 :
    ∀ p ∈ prefixes16, p.take 9 ≠ ['c', '4', '3', '-', 'r', '1', '-', 'R', '5'] := by decide

theorem q6eCodebookCentreFree (H : CodebookShape) : Q6ECodebookCentreFree := by
  intro k
  rcases H k with h | h
  · exact Or.inr h
  · refine Or.inl ⟨le_trans (by decide) (shape_length h), ?_⟩
    obtain ⟨p, hp, ht⟩ := shape_take h 9 (by decide)
    rw [ht, centreStem, centre_toList]
    exact prefixes16_take9 p hp

end Centre

/-! ## 7. `R5ApexEdgeFibre.Q6ECodebookEdgeFree` -/

namespace Edge

/-- `R5Z10BEdgeFree.edgeStem`. -/
def edgeStem : String := "c43-r1-edge[R5-apex39,"

/-- `R5Z10BEdgeFree.Z10BEdgeProof.Head`. -/
def Head (ℓ : String) : Prop :=
  ∃ k c, k < edgeStem.toList.length ∧ ℓ.toList[k]? = some c ∧
    some c ≠ edgeStem.toList[k]?

def Q6ECodebookEdgeFree : Prop :=
  ∀ k : Nat, Head (Q6EvenLabelData.labelAt k) ∨ Q6EvenLabelData.labelAt k = ""

abbrev edgeChars : List Char :=
  ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'R', '5', '-', 'a', 'p', 'e',
    'x', '3', '9', ',']

theorem prefixes16_sep :
    ∀ p ∈ prefixes16, ∃ k, k < 16 ∧ ∃ c, p[k]? = some c ∧ some c ≠ edgeChars[k]? := by
  decide

theorem q6eCodebookEdgeFree (H : CodebookShape) : Q6ECodebookEdgeFree := by
  intro k
  rcases H k with h | h
  · exact Or.inr h
  · left
    obtain ⟨p, hp, hget⟩ := shape_getElem h
    obtain ⟨i, hi, c, hc, hne⟩ := prefixes16_sep p hp
    refine ⟨i, c, ?_, ?_, ?_⟩
    · rw [edgeStem, edge_toList]
      simp only [List.length_cons, List.length_nil]
      omega
    · rw [hget i hi, hc]
    · rw [edgeStem, edge_toList]
      exact hne

end Edge

end Tile.Section4.U4.Q6ECodebook

#print axioms Tile.Section4.U4.Q6ECodebook.Hard.q6eCodebookStem
#print axioms Tile.Section4.U4.Q6ECodebook.BF.q6eCodebookBF
#print axioms Tile.Section4.U4.Q6ECodebook.Gate.q6eCodebookGate2
#print axioms Tile.Section4.U4.Q6ECodebook.Gate.q6eCodebookGate3
#print axioms Tile.Section4.U4.Q6ECodebook.Z.q6eCodebookZStem
#print axioms Tile.Section4.U4.Q6ECodebook.Delay.q6eCodebookNoModeEnd
#print axioms Tile.Section4.U4.Q6ECodebook.Centre.q6eCodebookCentreFree
#print axioms Tile.Section4.U4.Q6ECodebook.Edge.q6eCodebookEdgeFree
