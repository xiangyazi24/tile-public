/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.State

@[expose] public section


/-! # Q6SER states as numbers

`encS`: a state's constructor kind (54 kinds) and the bijective base-2 code of its word; `decS`
inverts it. Used by the rule-generated Q6SER stock (`Tile.Construction.Prefix.StockStation`). -/

set_option autoImplicit false

namespace Tile.Construction.Prefix.StockStates

open Tile.Construction.Prefix.State
/-! ## Words and states as numbers -/

/-- Bijective base-2 code of a bit list. -/
def wcode : Word → Nat
  | [] => 0
  | b :: w => 2 * wcode w + (if b then 2 else 1)

/-- Inverse of `wcode` with fuel. -/
def wdec : Nat → Nat → Word
  | 0, _ => []
  | _ + 1, 0 => []
  | f + 1, c + 1 => (c % 2 == 1) :: wdec f (c / 2)

theorem wdec_wcode : ∀ (w : Word) (f : Nat), w.length ≤ f → wdec f (wcode w) = w
  | [], 0, _ => rfl
  | [], _ + 1, _ => rfl
  | b :: w, 0, h => by simp at h
  | b :: w, f + 1, h => by
      have hw : w.length ≤ f := by simpa using h
      cases b
      · show wdec (f + 1) (2 * wcode w + 1) = false :: w
        simp only [wdec]
        have h1 : 2 * wcode w % 2 = 0 := by omega
        have h2 : 2 * wcode w / 2 = wcode w := by omega
        rw [h1, h2, wdec_wcode w f hw]; rfl
      · show wdec (f + 1) (2 * wcode w + 1 + 1) = true :: w
        simp only [wdec]
        have h1 : (2 * wcode w + 1) % 2 = 1 := by omega
        have h2 : (2 * wcode w + 1) / 2 = wcode w := by omega
        rw [h1, h2, wdec_wcode w f hw]; rfl

theorem prefix_length {words : Finset Word} (p : Prefix words) : p.1.length ≤ 5 := by
  obtain ⟨w, hw⟩ := p
  simp only [prefixes, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at hw
  obtain ⟨v, -, k, hk, rfl⟩ := hw
  exact le_trans (List.length_take_le k v) (by omega)

theorem wcode_bound : ∀ (v : Word) (k : Nat), v.length ≤ k → wcode v + 1 < 2 ^ (k + 1)
  | [], k, _ => by
      show 0 + 1 < 2 ^ (k + 1)
      have := Nat.one_lt_two_pow (n := k + 1) (by omega)
      omega
  | a :: v, 0, hk => by simp at hk
  | a :: v, k + 1, hk => by
      have ih := wcode_bound v k (by simpa using hk)
      have e : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := Nat.pow_succ'
      cases a <;> simp only [wcode] <;> simp <;> omega

theorem wcode_lt {words : Finset Word} (p : Prefix words) : wcode p.1 < 63 := by
  have := wcode_bound p.1 5 (prefix_length p)
  simp at this
  omega

/-- The constructor of a state with its finite arguments. -/
inductive Kind where
  | head | bad | done | d0 | d1 | mark
  | a (i : Fin 15) (saved : Bool)
  | b (i : Fin 15)
  | body | probe | ending
  deriving DecidableEq, Fintype

def kindCode : Kind → Nat
  | .head => 0 | .bad => 1 | .done => 2 | .d0 => 3 | .d1 => 4 | .mark => 5
  | .a i saved => 6 + 2 * i.val + (if saved then 1 else 0)
  | .b i => 36 + i.val
  | .body => 51 | .probe => 52 | .ending => 53

def kindDec (n : Nat) : Option Kind :=
  if n = 0 then some .head else if n = 1 then some .bad else if n = 2 then some .done
  else if n = 3 then some .d0 else if n = 4 then some .d1 else if n = 5 then some .mark
  else if h : n < 36 then some (.a ⟨(n - 6) / 2, by omega⟩ ((n - 6) % 2 == 1))
  else if h : n < 51 then some (.b ⟨n - 36, by omega⟩)
  else if n = 51 then some .body else if n = 52 then some .probe
  else if n = 53 then some .ending else none

/-- Finite check over the 54 constructor kinds (not over the stock). -/
theorem kindDec_kindCode : ∀ k : Kind, kindDec (kindCode k) = some k := by decide

theorem kindCode_lt : ∀ k : Kind, kindCode k < 54 := by decide

def kind : State → Kind
  | .head => .head | .bad => .bad | .done => .done
  | .d0 _ => .d0 | .d1 _ => .d1 | .mark _ => .mark
  | .a i saved _ => .a i saved | .b i _ => .b i
  | .body _ => .body | .probe _ => .probe | .ending _ => .ending

/-- The word of a state (empty for the three constant states). -/
def word : State → Word
  | .head => [] | .bad => [] | .done => []
  | .d0 p => p.1 | .d1 p => p.1 | .mark p => p.1
  | .a _ _ p => p.1 | .b _ p => p.1
  | .body p => p.1 | .probe p => p.1 | .ending p => p.1

/-- Build a prefix-carrying state from its word. -/
def mkP (words : Finset Word) (w : Word) (k : Prefix words → State) : Option State :=
  if h : w ∈ prefixes words then some (k ⟨w, h⟩) else none

/-- The state of a kind and a word. -/
def mk : Kind → Word → Option State
  | .head, _ => some .head | .bad, _ => some .bad | .done, _ => some .done
  | .d0, w => mkP directionWords w .d0
  | .d1, w => mkP directionWords w .d1
  | .mark, w => mkP separatorWords w .mark
  | .a i saved, w => mkP bitWords w (.a i saved)
  | .b i, w => mkP (counterWords i) w (.b i)
  | .body, w => mkP bodyWords w .body
  | .probe, w => mkP bitOrZeroSeparator w .probe
  | .ending, w => mkP endWords w .ending

theorem mkP_some {words : Finset Word} (p : Prefix words) (k : Prefix words → State) :
    mkP words p.1 k = some (k p) := by
  simp [mkP, p.2]

theorem mk_kind_word (s : State) : mk (kind s) (word s) = some s := by
  cases s <;> simp only [mk, kind, word, mkP_some]

/-- **State code**: kind and word. -/
def encS (s : State) : Nat := kindCode (kind s) * 63 + wcode (word s)

/-- State decoding, kept only if it re-encodes to `n`. -/
def decS (n : Nat) : Option State :=
  match (kindDec (n / 63)).bind fun k => mk k (wdec 5 (n % 63)) with
  | some s => if encS s = n then some s else none
  | none => none

theorem encS_of_decS (n : Nat) (s : State) (h : decS n = some s) : encS s = n := by
  unfold decS at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

theorem word_lt (s : State) : wcode (word s) < 63 := by
  cases s <;> first | decide | exact wcode_lt _

theorem word_length (s : State) : (word s).length ≤ 5 := by
  cases s <;> simp only [word] <;> first | exact prefix_length _ | simp

theorem decS_encS (s : State) : decS (encS s) = some s := by
  have hl := word_lt s
  have hd : encS s / 63 = kindCode (kind s) := by unfold encS; omega
  have hm : encS s % 63 = wcode (word s) := by unfold encS; omega
  unfold decS
  rw [hd, hm, kindDec_kindCode]
  simp only [Option.bind_some, wdec_wcode _ 5 (word_length s), mk_kind_word, if_true]

/-! ## The guide family -/

theorem encS_lt (s : State) : encS s < 54 * 63 := by
  have h1 := kindCode_lt (kind s)
  have h2 := word_lt s
  unfold encS; omega

/-- All states, in code order. -/
def allStates : List State := (List.range (54 * 63)).filterMap decS

theorem mem_allStates (s : State) : s ∈ allStates := by
  unfold allStates
  exact List.mem_filterMap.mpr ⟨encS s, List.mem_range.mpr (encS_lt s), decS_encS s⟩

end Tile.Construction.Prefix.StockStates
