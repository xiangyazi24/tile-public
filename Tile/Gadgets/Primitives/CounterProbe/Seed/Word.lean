/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Gadgets.Primitives.CounterProbe.Inventory

@[expose] public section


/-!
# The word the seed physically encodes

The launch layer of the counter probe encodes one fixed-width binary word by
occupancy. This module fixes *which* word, and proves the two facts every later
occupancy statement consumes: it has exactly `width` digits, and its digits are
readable one at a time.

The word is **not** a parameter. An earlier draft of the seed took an arbitrary
`bIn : ℕ → Bool`, which is not a fixed-width input at all: it is an oracle, it
has no length, and nothing tied it to `Layout.Data.initial`. Here the word is
`Binary.encode L.width L.initial`, so the layout's own admissibility field
`initial_lt` is what makes the encoding faithful, and `word_eq_rowWord` records
that this is literally row zero of the arithmetic layer's generated run.

**Certified reimplementation, not a transcription.** Meunier et al. §4.2.3 gives
no seed table; everything here stands on its own proofs.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Seed

/-! ## 1. The word -/

/-- **The word the seed encodes**: the fixed-width, leading-zero-padded binary
numeral of the layout's initial value. -/
def word (L : Layout.Data) : List Bool := Binary.encode L.width L.initial

/-- **The word has exactly `width` digits**, whatever the initial value is. This
is the physical statement that the launch layer has one package per logical bit
and never shrinks with the value. -/
@[simp] theorem length_word (L : Layout.Data) : (word L).length = L.width :=
  Binary.length_encode _ _

/-- **The seed word is row zero of the arithmetic run.** The launch layer and
the arithmetic layer are describing the same object, so a later row theorem may
be applied to the seed without a translation step. -/
theorem word_eq_rowWord (L : Layout.Data) :
    word L = Binary.rowWord L.width L.initial 0 := by
  simp [word, Binary.rowWord]

/-- **The encoding is faithful**, and this is exactly where the layout's
admissibility field `initial_lt` is consumed: a value that did not fit in
`width` bits would be encoded modulo `2 ^ width` and the seed would launch a
different counter. -/
theorem value_word (L : Layout.Data) : Binary.value (word L) = L.initial :=
  Binary.value_encode L.initial_lt

/-! ## 2. Digit lookup -/

/-- **The digit of logical bit `i`** of the seed word, with `false` outside the
word. Logical bit `0` is the least significant, as everywhere in this
development. -/
def bit (L : Layout.Data) (i : ℕ) : Bool := Binary.bitAt (word L) i

/-- The digit lookup agrees with list indexing inside the word's width, which is
the form the geometry layer consumes when it places one package per digit. -/
theorem bit_eq_getElem (L : Layout.Data) {i : ℕ} (hi : i < L.width) :
    bit L i = (word L)[i]'(by simpa using hi) :=
  Binary.bitAt_eq_getElem _ (by simpa using hi)

/-- **The seed's digits are the digits of row zero.** The bridge that lets a
row-zero reader theorem be stated about `bit` and consumed as a statement about
`Binary.rowWord`. -/
theorem bit_eq_bitAt_rowWord (L : Layout.Data) (i : ℕ) :
    bit L i = Binary.bitAt (Binary.rowWord L.width L.initial 0) i := by
  rw [bit, word_eq_rowWord]

end Seed
end CounterProbe
end Gadgets
end Tile
