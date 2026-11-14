/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.TreeStock
public import Init.Data.String.Lemmas.StringOrder

@[expose] public section


/-! A linear-pass certificate for strict order of the existing index-tree
codebook. Bounds are propagated down the tree; size annotations are checked
separately by `wfB`. No property of a particular generated codebook is assumed. -/

set_option autoImplicit false

namespace Tile.Section4.U4.FamilyOriginELabelTree

open Tile.Checker.IndexTree

/-- An absent lower bound imposes no restriction. -/
def lower (b : Option String) (v : String) : Prop :=
  match b with
  | none => True
  | some x => x < v

/-- An absent upper bound imposes no restriction. -/
def upper (b : Option String) (v : String) : Prop :=
  match b with
  | none => True
  | some x => v < x

instance (b : Option String) (v : String) : Decidable (lower b v) := by
  cases b <;> unfold lower <;> infer_instance
instance (b : Option String) (v : String) : Decidable (upper b v) := by
  cases b <;> unfold upper <;> infer_instance

/-- Check strict binary-search-tree order, carrying the ancestor bounds. -/
def orderedB : T String → Option String → Option String → Bool
  | .leaf, _, _ => true
  | .node _ l v r, lo, hi =>
      decide (lower lo v ∧ upper hi v) &&
        orderedB l lo (some v) && orderedB r (some v) hi

/-- Soundness of the one-pass checker: its in-order traversal is strictly
ordered and every entry lies between the supplied bounds. -/
theorem orderedB_sound (t : T String) (lo hi : Option String)
    (h : orderedB t lo hi = true) :
    t.toList.Pairwise (fun x y => x < y) ∧
      ∀ x ∈ t.toList, lower lo x ∧ upper hi x := by
  induction t generalizing lo hi with
  | leaf => simp [T.toList]
  | node n l v r ihl ihr =>
      simp only [orderedB, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hlp, hlb⟩ := ihl lo (some v) h.1.2
      obtain ⟨hrp, hrb⟩ := ihr (some v) hi h.2
      constructor
      · rw [T.toList, List.pairwise_append, List.pairwise_cons]
        refine ⟨hlp, ⟨?_, hrp⟩, ?_⟩
        · intro y hy
          exact (hrb y hy).1
        · intro x hx y hy
          have hxv : x < v := (hlb x hx).2
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hxv
          · exact String.lt_trans hxv (show v < y from (hrb y hy).1)
      · intro x hx
        simp only [T.toList, List.mem_append, List.mem_cons] at hx
        rcases hx with hx | rfl | hx
        · refine ⟨(hlb x hx).1, ?_⟩
          cases hi with
          | none => trivial
          | some b =>
              exact String.lt_trans (show x < v from (hlb x hx).2)
                (show v < b from h.1.1.2)
        · exact h.1.1
        · refine ⟨?_, (hrb x hx).2⟩
          cases lo with
          | none => trivial
          | some b =>
              exact String.lt_trans (show b < v from h.1.1.1)
                (show v < x from (hrb x hx).1)

/-- In-range lookup cannot return the fallback: exact sizes identify it with
an existing list entry. -/
theorem getD_eq (t : T String) (hw : t.wfB = true) (i : Fin t.size)
    (fallback : String) :
    (t.get? i.val).getD fallback =
      t.toList[i.val]'(by rw [← t.size_eq_length hw]; exact i.isLt) := by
  have hi : i.val < t.toList.length := by
    rw [← t.size_eq_length hw]
    exact i.isLt
  rw [t.get?_eq hw, List.getElem?_eq_getElem hi]
  rfl

/-- Strict positional order follows from the tree certificate for every valid
index, independently of the lookup fallback. -/
theorem getD_strict (t : T String) (hw : t.wfB = true)
    (ho : orderedB t none none = true) (fallback : String)
    (i j : Fin t.size) (hij : i < j) :
    (t.get? i.val).getD fallback < (t.get? j.val).getD fallback := by
  rw [getD_eq t hw i fallback, getD_eq t hw j fallback]
  exact (List.pairwise_iff_getElem.mp (orderedB_sound t none none ho).1)
    i.val j.val _ _ hij

/-- The finite codebook lookup is injective once order and exact sizes have
been checked. The domain excludes all out-of-range fallback collisions. -/
theorem getD_injective (t : T String) (hw : t.wfB = true)
    (ho : orderedB t none none = true) (fallback : String) :
    Function.Injective (fun i : Fin t.size => (t.get? i.val).getD fallback) := by
  intro i j heq
  change (t.get? i.val).getD fallback = (t.get? j.val).getD fallback at heq
  rcases lt_trichotomy i j with hij | hij | hij
  · have h := getD_strict t hw ho fallback i j hij
    rw [heq] at h
    exact False.elim ((String.lt_irrefl _) h)
  · exact hij
  · have h := getD_strict t hw ho fallback j i hij
    rw [heq] at h
    exact False.elim ((String.lt_irrefl _) h)

/-! ## Numeric keys

Character-by-character `String` order is expensive for the kernel. A codebook whose
names are stored as fixed-width big-endian base-128 integers is compared by
one literal `Nat` comparison per entry; the spellings are decoded only if a consumer
asks for one. Order is on the numbers, so trees are checked by `orderedNatB`, and
the decoder `decodeKey` is injective on the range of `width` base-128 digits. -/

/-- An absent lower bound imposes no restriction. -/
def lowerNat (b : Option Nat) (v : Nat) : Prop :=
  match b with
  | none => True
  | some x => x < v

/-- An absent upper bound imposes no restriction. -/
def upperNat (b : Option Nat) (v : Nat) : Prop :=
  match b with
  | none => True
  | some x => v < x

instance (b : Option Nat) (v : Nat) : Decidable (lowerNat b v) := by
  cases b <;> unfold lowerNat <;> infer_instance
instance (b : Option Nat) (v : Nat) : Decidable (upperNat b v) := by
  cases b <;> unfold upperNat <;> infer_instance

/-- Strict binary-search-tree order on numeric keys, carrying the ancestor bounds. -/
def orderedNatB : T Nat → Option Nat → Option Nat → Bool
  | .leaf, _, _ => true
  | .node _ l v r, lo, hi =>
      decide (lowerNat lo v ∧ upperNat hi v) &&
        orderedNatB l lo (some v) && orderedNatB r (some v) hi

/-- Soundness of `orderedNatB`: strictly increasing in-order traversal, every entry
inside the bounds. -/
theorem orderedNatB_sound (t : T Nat) (lo hi : Option Nat)
    (h : orderedNatB t lo hi = true) :
    t.toList.Pairwise (fun x y => x < y) ∧
      ∀ x ∈ t.toList, lowerNat lo x ∧ upperNat hi x := by
  induction t generalizing lo hi with
  | leaf => simp [T.toList]
  | node n l v r ihl ihr =>
      simp only [orderedNatB, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hlp, hlb⟩ := ihl lo (some v) h.1.2
      obtain ⟨hrp, hrb⟩ := ihr (some v) hi h.2
      constructor
      · rw [T.toList, List.pairwise_append, List.pairwise_cons]
        refine ⟨hlp, ⟨?_, hrp⟩, ?_⟩
        · intro y hy
          exact (hrb y hy).1
        · intro x hx y hy
          have hxv : x < v := (hlb x hx).2
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hxv
          · exact Nat.lt_trans hxv (show v < y from (hrb y hy).1)
      · intro x hx
        simp only [T.toList, List.mem_append, List.mem_cons] at hx
        rcases hx with hx | rfl | hx
        · refine ⟨(hlb x hx).1, ?_⟩
          cases hi with
          | none => trivial
          | some b => exact Nat.lt_trans (show x < v from (hlb x hx).2) (show v < b from h.1.1.2)
        · exact h.1.1
        · refine ⟨?_, (hrb x hx).2⟩
          cases lo with
          | none => trivial
          | some b => exact Nat.lt_trans (show b < v from h.1.1.1) (show v < x from (hrb x hx).1)

/-- In-range lookup in a well-formed tree is the list entry. -/
theorem getD_nat_eq (t : T Nat) (hw : t.wfB = true) (i : Fin t.size) (fallback : Nat) :
    (t.get? i.val).getD fallback =
      t.toList[i.val]'(by rw [← t.size_eq_length hw]; exact i.isLt) := by
  have hi : i.val < t.toList.length := by
    rw [← t.size_eq_length hw]
    exact i.isLt
  rw [t.get?_eq hw, List.getElem?_eq_getElem hi]
  rfl

/-- A `get?` lookup of a well-formed, numerically ordered tree is injective on the
valid range. -/
theorem getD_natInjective (t : T Nat) (hw : t.wfB = true) (lo hi : Option Nat)
    (ho : orderedNatB t lo hi = true) (fallback : Nat) :
    Function.Injective (fun i : Fin t.size => (t.get? i.val).getD fallback) := by
  have hs : ∀ i j : Fin t.size, i < j →
      (t.get? i.val).getD fallback < (t.get? j.val).getD fallback := by
    intro i j hij
    rw [getD_nat_eq t hw i fallback, getD_nat_eq t hw j fallback]
    exact (List.pairwise_iff_getElem.mp (orderedNatB_sound t lo hi ho).1)
      i.val j.val _ _ hij
  intro i j heq
  change (t.get? i.val).getD fallback = (t.get? j.val).getD fallback at heq
  rcases lt_trichotomy i j with hij | hij | hij
  · have := hs i j hij
    omega
  · exact hij
  · have := hs j i hij
    omega

/-- Every in-range value of a numerically ordered tree lies below its upper bound. -/
theorem get?_lt_upper (t : T Nat) (hw : t.wfB = true) (lo : Option Nat) (b : Nat)
    (ho : orderedNatB t lo (some b) = true) (i : Fin t.size) (fallback : Nat) :
    (t.get? i.val).getD fallback < b := by
  rw [getD_nat_eq t hw i fallback]
  have hi : i.val < t.toList.length := by
    rw [← t.size_eq_length hw]
    exact i.isLt
  exact ((orderedNatB_sound t lo (some b) ho).2 _ (List.getElem_mem hi)).2

/-- Big-endian base-128 digits of `n`, exactly `width` digits. -/
def keyDigits : Nat → Nat → List Nat
  | 0, _ => []
  | width + 1, n => (n / 128 ^ width % 128) :: keyDigits width (n % 128 ^ width)

/-- `keyDigits` has exactly `width` digits. -/
theorem keyDigits_length (width n : Nat) : (keyDigits width n).length = width := by
  induction width generalizing n with
  | zero => rfl
  | succ w ih => simp only [keyDigits, List.length_cons, ih]

/-- The digit list determines a number below `128 ^ width`. -/
theorem keyDigits_inj {width n m : Nat} (hn : n < 128 ^ width) (hm : m < 128 ^ width)
    (h : keyDigits width n = keyDigits width m) : n = m := by
  induction width generalizing n m with
  | zero =>
      simp only [Nat.pow_zero] at hn hm
      omega
  | succ w ih =>
      simp only [keyDigits, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have hpow : 0 < 128 ^ w := Nat.pow_pos (by decide)
      have hn' : n / 128 ^ w < 128 := by
        rw [Nat.div_lt_iff_lt_mul hpow, Nat.mul_comm]; simpa [Nat.pow_succ] using hn
      have hm' : m / 128 ^ w < 128 := by
        rw [Nat.div_lt_iff_lt_mul hpow, Nat.mul_comm]; simpa [Nat.pow_succ] using hm
      have hq : n / 128 ^ w = m / 128 ^ w := by
        have := Nat.mod_eq_of_lt hn'
        have := Nat.mod_eq_of_lt hm'
        omega
      have hr : n % 128 ^ w = m % 128 ^ w :=
        ih (Nat.mod_lt _ hpow) (Nat.mod_lt _ hpow) h2
      rw [← Nat.div_add_mod n (128 ^ w), ← Nat.div_add_mod m (128 ^ w), hq, hr]

/-- Drop trailing zero digits. -/
def stripZeros : List Nat → List Nat
  | [] => []
  | d :: l => if d = 0 ∧ stripZeros l = [] then [] else d :: stripZeros l

/-- The stripped list and the removed zeros reassemble the list. -/
theorem stripZeros_spec (l : List Nat) :
    l = stripZeros l ++ List.replicate (l.length - (stripZeros l).length) 0 := by
  induction l with
  | nil => rfl
  | cons d l ih =>
      unfold stripZeros
      split_ifs with h
      · obtain ⟨rfl, hs⟩ := h
        rw [hs] at ih
        simp only [List.length_nil, Nat.sub_zero, List.nil_append] at ih
        simp only [List.length_cons, List.length_nil, Nat.sub_zero, List.nil_append]
        rw [List.replicate_succ, ← ih]
      · have hle : (stripZeros l).length ≤ l.length := by
          have := congrArg List.length ih
          simp only [List.length_append, List.length_replicate] at this
          omega
        simp only [List.length_cons, List.cons_append]
        rw [show l.length + 1 - ((stripZeros l).length + 1) = l.length - (stripZeros l).length by omega, ← ih]

/-- Two lists of the same length with the same stripped form are equal. -/
theorem stripZeros_inj {a b : List Nat} (hlen : a.length = b.length)
    (h : stripZeros a = stripZeros b) : a = b := by
  rw [stripZeros_spec a, stripZeros_spec b, h, hlen]

/-- A digit below 128 is a valid character code and is recovered from the character. -/
theorem char_ofNat_toNat_of_lt {d : Nat} (h : d < 128) : (Char.ofNat d).toNat = d := by
  have hv : d.isValidChar := Or.inl (by omega)
  simp only [Char.ofNat, hv, ↓reduceDIte]
  rfl

/-- The decoded spelling of a numeric key: `width` big-endian base-128 digits read as
characters, with the padding zeros at the end removed. -/
def decodeKey (width key : Nat) : String :=
  String.ofList ((stripZeros (keyDigits width key)).map Char.ofNat)

/-- Every digit of `keyDigits` is a valid base-128 digit. -/
theorem keyDigits_lt {width n d : Nat} (h : d ∈ keyDigits width n) : d < 128 := by
  induction width generalizing n with
  | zero => cases h
  | succ w ih =>
      simp only [keyDigits, List.mem_cons] at h
      rcases h with rfl | h
      · exact Nat.mod_lt _ (by decide)
      · exact ih h

/-- Stripping zeros only removes entries. -/
theorem mem_of_mem_stripZeros {l : List Nat} {d : Nat} (h : d ∈ stripZeros l) : d ∈ l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
      unfold stripZeros at h
      split_ifs at h with hz
      · cases h
      · rcases List.mem_cons.mp h with rfl | h'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih h')

/-- **Injectivity of the decoder** on keys below `128 ^ width`. -/
theorem decodeKey_inj {width a b : Nat} (ha : a < 128 ^ width) (hb : b < 128 ^ width)
    (h : decodeKey width a = decodeKey width b) : a = b := by
  have hl : (stripZeros (keyDigits width a)).map Char.ofNat
      = (stripZeros (keyDigits width b)).map Char.ofNat := by
    have := congrArg String.toList h
    simpa only [decodeKey, String.toList_ofList] using this
  have hmap : stripZeros (keyDigits width a) = stripZeros (keyDigits width b) := by
    have hinj : ∀ (x y : List Nat), (∀ d ∈ x, d < 128) → (∀ d ∈ y, d < 128) →
        x.map Char.ofNat = y.map Char.ofNat → x = y := by
      intro x
      induction x with
      | nil =>
          intro y _ _ e
          cases y with
          | nil => rfl
          | cons _ _ => cases e
      | cons a x ih =>
          intro y hx hy e
          cases y with
          | nil => cases e
          | cons c y =>
              simp only [List.map_cons, List.cons.injEq] at e
              obtain ⟨e1, e2⟩ := e
              have ha128 := hx a List.mem_cons_self
              have hc128 := hy c List.mem_cons_self
              have : a = c := by
                have := congrArg Char.toNat e1
                rwa [char_ofNat_toNat_of_lt ha128, char_ofNat_toNat_of_lt hc128] at this
              rw [this, ih y (fun d hd => hx d (List.mem_cons_of_mem _ hd))
                (fun d hd => hy d (List.mem_cons_of_mem _ hd)) e2]
    exact hinj _ _ (fun d hd => keyDigits_lt (mem_of_mem_stripZeros hd))
      (fun d hd => keyDigits_lt (mem_of_mem_stripZeros hd)) hl
  exact keyDigits_inj ha hb (stripZeros_inj (by rw [keyDigits_length, keyDigits_length]) hmap)

#check orderedB_sound
#check getD_strict
#check getD_injective
#print axioms orderedB_sound
#print axioms getD_strict
#print axioms getD_injective

end Tile.Section4.U4.FamilyOriginELabelTree
