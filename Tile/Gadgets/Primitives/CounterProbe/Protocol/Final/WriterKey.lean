/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.Arithmetic

/-!
# Shared writer key for the reader/writer seam

The writer key is the finite image of `PassCtl × Bool` under the triple
`(input, writtenBit, nextCtl)`.  Twelve logical rows collapse to nine
physical keys.  This file is imported by both `ReaderInventory` and
`WriterInventory` so the seam type is shared without duplication.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Protocol
namespace Final

/-! ## 1. Writer key data -/

structure WriterKeyData where
  input : Bool
  output : Bool
  next : PassCtl
  deriving DecidableEq, Fintype, Repr

def writerKeyData (c : PassCtl) (b : Bool) : WriterKeyData where
  input := b
  output := writtenBit c b
  next := nextCtl c b

def writerKeySet : Finset WriterKeyData :=
  Finset.univ.image fun x : PassCtl × Bool => writerKeyData x.1 x.2

abbrev WriterKey := { k : WriterKeyData // k ∈ writerKeySet }

def writerKey (c : PassCtl) (b : Bool) : WriterKey :=
  ⟨writerKeyData c b, Finset.mem_image.mpr ⟨(c, b), Finset.mem_univ _, rfl⟩⟩

theorem card_writerKeySet : writerKeySet.card = 9 := by decide

theorem card_writerKey : Fintype.card WriterKey = 9 := by decide

theorem writerKey_eq_iff (c c' : PassCtl) (b b' : Bool) :
    writerKey c b = writerKey c' b' ↔
      b = b' ∧ writtenBit c b = writtenBit c' b' ∧ nextCtl c b = nextCtl c' b' := by
  simp only [writerKey, Subtype.mk_eq_mk, WriterKeyData.mk.injEq, writerKeyData]

/-! ## 2. Canonical representative -/

/-- Pick a canonical `PassCtl` representative for a writer key.
The choice is: for identity writes use `next` directly; for nontrivial
subtraction cases use the appropriate borrow controller. -/
def writerKeyReprCtl : WriterKeyData → PassCtl
  | ⟨false, false, c⟩ => c
  | ⟨true, true, .scan _⟩ => .scan false
  | ⟨true, true, .dec false _⟩ => .dec false false
  | ⟨true, true, .dec true _⟩ => .scan false
  | ⟨false, true, _⟩ => .dec true false
  | ⟨true, false, .scan _⟩ => .dec true false
  | ⟨true, false, .dec true _⟩ => .dec true false
  | ⟨true, false, .dec false false⟩ => .dec true false
  | ⟨true, false, .dec false true⟩ => .dec true true

/-- The canonical representative recovers the key. -/
theorem writerKeyReprCtl_correct (k : WriterKey) :
    writerKey (writerKeyReprCtl k.1) k.1.input = k := by
  have hk := k.2
  simp only [writerKeySet, Finset.mem_image, Prod.exists, Finset.mem_univ,
    true_and] at hk
  obtain ⟨c, b, hcb⟩ := hk
  have : k = ⟨writerKeyData c b, Finset.mem_image.mpr ⟨(c, b), Finset.mem_univ _, rfl⟩⟩ :=
    Subtype.ext hcb.symm
  subst this
  cases c with
  | scan s => cases s <;> cases b <;> rfl
  | dec borrow seenOneOut =>
      cases borrow <;> cases seenOneOut <;> cases b <;> rfl

end Final
end Protocol
end CounterProbe
end Gadgets
end Tile
