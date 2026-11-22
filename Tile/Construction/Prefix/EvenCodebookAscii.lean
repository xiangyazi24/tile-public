/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.EvenLabelData

@[expose] public section


/-!
# The Q6E codebook, part 1: an ASCII decoder the kernel can run

The installed Q6E family spells its faces through the generated codebook
`Tile.Construction.Prefix.EvenLabelData.labelAt`, a literal tree of 102,405 Strings. Eight census
modules carry a fact about this codebook as a named premise (`Q6ECodebookStem`, `Q6ECodebookBF`,
`Q6ECodebookGate` twice, `Q6ECodebookZStem`, `Q6ECodebookNoModeEnd`, `Q6ECodebookCentreFree`,
`Q6ECodebookEdgeFree`). Each one reads a fixed-length prefix of an entry, or its last character.

Kernel reduction of `String.toList` on a literal is quadratic in its length (about 2 s for 128
characters). The UTF-8 bytes, however, are built in one linear pass. So the check `labelCheck`
works on bytes:
* `asciiDecode` turns a byte list into characters, failing on any byte `≥ 128`;
* `charCheck` asks that the characters begin with one of the 26 prefixes `prefixes16`, end in
  `]` or `k`, and be prefix-incomparable with each of the nine literal heads `premiseStems` that
  the eight premises separate from.

`asciiDecode_utf8Encode` transfers a successful decode back to `String.toList`, so
`labelCheck_spec` states the check at character level. The kernel runs over the tree in
`Q6ECodebook.BlocksNN`; `Q6ECodebook.Facts` assembles it.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6ECodebook

open Tile.Checker.IndexTree

/-! ## Trees -/

/-- Every entry of the tree satisfies `p`. -/
def allB {α : Type} (p : α → Bool) : T α → Bool
  | .leaf => true
  | .node _ l v r => allB p l && p v && allB p r

theorem allB_node {α : Type} (p : α → Bool) (n : Nat) (l : T α) (v : α) (r : T α) :
    allB p (.node n l v r) = (allB p l && p v && allB p r) := rfl

/-! ## Bytes to characters -/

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

/-! ## The character check -/

/-- The 26 sixteen-character prefixes of the Q6E codebook entries. -/
def prefixes16 : List (List Char) :=
  [['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'R', 'E', 'T', '-', 'e', 'v', 'e'],
    ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'A', 'L', '-', 'e', 'v'],
    ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'A', 'L', '-', 'm', 'a'],
    ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'd', 'i', 'r'],
    ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'd', 'o', 'u'],
    ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'w', 'o', 'r'],
    ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '[', 'b', 'a', 'c'],
    ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E'],
    ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'b', 'r', 'i', 'd'],
    ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd'],
    ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'h', 'e', 'a', 'd'],
    ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'l', 'o', 'w', 'e'],
    ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 't', 'a', 'i', 'l'],
    ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'w', 'e', 's', 't'],
    ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r'],
    ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'i', 'n', '['],
    ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r'],
    ['c', '4', '3', '-', 'r', '1', '-', 'r', '2', '-', 'p', 'o', 'r', 't', '[', ']'],
    ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'a', 'r', 'r'],
    ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'l', 'o', 'w'],
    ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a'],
    ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 't', 'a', 'i'],
    ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'u', 'p', 'p'],
    ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'w', 'e', 's'],
    ['z', '9', '-', 'd', 'o', 'w', 'n', '[', 'z', '9', '-', 'd', 'o', 'w', 'n', '['],
    ['Q', '6', 'S', 'E', 'R', '-', 'i', 'n', 's', 't', 'a', 'n', 'c', 'e', ':', 's']]

/-- The literal heads that the eight carried codebook premises separate from, in this order:
`SEED:`, `c43-r1-DRP:`, `Tile.Construction.Family.SeedFrozenRoots.tdnLaunch`,
`Tile.Construction.Labels.DRPString.portLabel`, the two gate targets `c43-r1-ret[D,gate]#side` and
`c43-r1-win-climb[in]#side`, `c43-r1-BF`, the centre stem `c43-r1-R5-centre-port[` and the edge stem
`c43-r1-edge[R5-apex39,`. -/
def premiseStems : List (List Char) :=
  [['S', 'E', 'E', 'D', ':'],
    ['c', '4', '3', '-', 'r', '1', '-', 'D', 'R', 'P', ':'],
    ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
        '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'e', ',', 'e', ':', 'k', 'T', 'D', 'N',
        '.', '1', '2', ',', '3', ']', ']', ']'],
    ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
        '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'o', ',', 'o', ':', 'k', 'Q', '6', 'S',
        'E', 'R', '.', 'H', 'E', 'A', 'D', ',', '3', ']', ']', ']'],
    ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 't', '[', 'D', ',', 'g', 'a', 't', 'e', ']', '#',
        's', 'i', 'd', 'e'],
    ['c', '4', '3', '-', 'r', '1', '-', 'w', 'i', 'n', '-', 'c', 'l', 'i', 'm', 'b', '[', 'i', 'n',
        ']', '#', 's', 'i', 'd', 'e'],
    ['c', '4', '3', '-', 'r', '1', '-', 'B', 'F'],
    ['c', '4', '3', '-', 'r', '1', '-', 'R', '5', '-', 'c', 'e', 'n', 't', 'r', 'e', '-', 'p', 'o',
        'r', 't', '['],
    ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'R', '5', '-', 'a', 'p', 'e', 'x',
        '3', '9', ',']]

/-- Neither list is a prefix of the other. -/
def incomparable (q cs : List Char) : Bool := !(q.isPrefixOf cs) && !(cs.isPrefixOf q)

/-- The character-level content of `labelCheck`. -/
def Shape (s : String) : Prop :=
  (∃ p ∈ prefixes16, ∃ rest, s.toList = p ++ rest) ∧
    (s.toList.getLast? = some ']' ∨ s.toList.getLast? = some 'k') ∧
    (∀ q ∈ premiseStems, ¬ q <+: s.toList ∧ ¬ s.toList <+: q)

end Tile.Construction.Prefix.Q6ECodebook

#print axioms Tile.Construction.Prefix.Q6ECodebook.asciiDecode_toList
