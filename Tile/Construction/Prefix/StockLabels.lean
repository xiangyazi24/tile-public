/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.PrefixStructuralReader
public import Tile.Construction.Prefix.StockStates

@[expose] public section


/-!
# Q6SER station labels as numbers

`enc` packs a typed label (`Tile.Construction.Prefix.PrefixStructuralReader.Label`) into a number: a
constructor tag below 64 and a mixed-radix payload of its fields (states by `encS`, natural-number
edge indices modulo `natRadix`). `dec` unpacks it. The stock uses a label code only when `dec (enc
l) = some l` (checked when the face is computed), so no inverse law is needed in the kernel; the
out-of-kernel audit checks that no face of the stock is dropped by this test.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.StockLabels

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader
open Tile.Construction.Prefix.StockStates

/-- Radix of a state field (`encS s < stateRadix`). -/
abbrev stateRadix : Nat := 54 * 63
/-- Radix of a natural-number edge field. -/
abbrev natRadix : Nat := 1024

def b2n (b : Bool) : Nat := if b then 1 else 0
def n2b (n : Nat) : Bool := n % 2 == 1

def encPS (p : Bool) (s : State) : Nat := b2n p * stateRadix + encS s
def decPS (c : Nat) : Option (Bool × State) :=
  (decS (c % stateRadix)).map fun s => (n2b (c / stateRadix), s)

def encTr (tr : Transition) : Nat :=
  ((encPS tr.parity tr.current * 2 + b2n tr.readBit) * 2 + b2n tr.writtenBit) * stateRadix +
    encS tr.next

def decTr (c : Nat) : Option Transition :=
  match decPS (c / stateRadix / 4), decS (c % stateRadix) with
  | some (p, s), some t => some ⟨p, s, n2b (c / stateRadix / 2), n2b (c / stateRadix), t⟩
  | _, _ => none

def fin2 (n : Nat) : Fin 2 := ⟨n % 2, Nat.mod_lt _ (by decide)⟩

def encStoreEdge : StoreEdge → Nat
  | .saSa2 => 0 | .saSb => 1 | .sbSc => 2

def decStoreEdge (n : Nat) : StoreEdge :=
  if n % 3 = 0 then .saSa2 else if n % 3 = 1 then .saSb else .sbSc

/-- Tag (below 16) and payload of a north port. -/
def encNorth : NorthPort → Nat × Nat
  | .lo p s n => (0, encPS p s * natRadix + n % natRadix)
  | .ln p s e => (1, encPS p s * 2 + e.val)
  | .bi p s => (2, encPS p s)
  | .cp p s => (3, encPS p s)
  | .branch p s b => (4, encPS p s * 2 + b2n b)
  | .q p s b => (5, encPS p s * 2 + b2n b)
  | .d p s b => (6, encPS p s * 2 + b2n b)
  | .sa p s b => (7, encPS p s * 2 + b2n b)
  | .store tr e => (8, encTr tr * 3 + encStoreEdge e)
  | .northPath tr n => (9, encTr tr * natRadix + n % natRadix)
  | .evenJog tr e => (10, encTr tr * 2 + e.val)
  | .evenDrop tr e => (11, encTr tr * 2 + e.val)
  | .oddRepair tr n => (12, encTr tr * natRadix + n % natRadix)
  | .returnPath tr n => (13, encTr tr * natRadix + n % natRadix)
  | .bridge tr k o => (14, (encTr tr * 2 + k.val) * 2 + b2n o)

def decNorth (tag c : Nat) : Option NorthPort :=
  let ps (k : Nat) := decPS (c / k)
  match tag with
  | 0 => (ps natRadix).map fun (p, s) => .lo p s (c % natRadix)
  | 1 => (ps 2).map fun (p, s) => .ln p s (fin2 c)
  | 2 => (ps 1).map fun (p, s) => .bi p s
  | 3 => (ps 1).map fun (p, s) => .cp p s
  | 4 => (ps 2).map fun (p, s) => .branch p s (n2b c)
  | 5 => (ps 2).map fun (p, s) => .q p s (n2b c)
  | 6 => (ps 2).map fun (p, s) => .d p s (n2b c)
  | 7 => (ps 2).map fun (p, s) => .sa p s (n2b c)
  | 8 => (decTr (c / 3)).map fun tr => .store tr (decStoreEdge c)
  | 9 => (decTr (c / natRadix)).map fun tr => .northPath tr (c % natRadix)
  | 10 => (decTr (c / 2)).map fun tr => .evenJog tr (fin2 c)
  | 11 => (decTr (c / 2)).map fun tr => .evenDrop tr (fin2 c)
  | 12 => (decTr (c / natRadix)).map fun tr => .oddRepair tr (c % natRadix)
  | 13 => (decTr (c / natRadix)).map fun tr => .returnPath tr (c % natRadix)
  | 14 => (decTr (c / 4)).map fun tr => .bridge tr (fin2 (c / 2)) (n2b c)
  | _ => none

def encPort : GuidePort → Nat
  | .entrance => 0 | .edge i => i.val + 1 | .fork => 63

def decPort (n : Nat) : GuidePort :=
  if n = 0 then .entrance
  else if h : n - 1 < 62 then .edge ⟨n - 1, h⟩ else .fork

def encKey : ResetKey → Nat
  | .complete => 0 | .dormant s => encS s + 1

def decKey (n : Nat) : Option ResetKey :=
  if n = 0 then some .complete else (decS (n - 1)).map .dormant

/-- **Label code**: tag `< 32` plus `32 *` payload. -/
def enc : Label → Nat
  | .north port => (encNorth port).1 + 32 * (encNorth port).2
  | .downDown l => 15 + 32 * enc l
  | .entryRoute => 16
  | .guide p t port => 17 + 32 * (encPS p t * 64 + encPort port)
  | .resetStart p key => 18 + 32 * (encKey key * 2 + b2n p)
  | .doubleIn p s b => 19 + 32 * (encPS p s * 2 + b2n b)
  | .doubleOut p s b => 20 + 32 * (encPS p s * 2 + b2n b)
  | .doubleEdge p s b i => 21 + 32 * ((encPS p s * 2 + b2n b) * 29 + i.val)
  | .markIn p t => 22 + 32 * encPS p t
  | .markEdge p t i => 23 + 32 * (encPS p t * natRadix + i % natRadix)
  | .backwriteIn => 24
  | .backwriteEdge i => 25 + 32 * i.val
  | .backwriteResume => 26

/-- Decoding with a nesting fuel (`downDown` is the only recursive constructor). -/
def decF : Nat → Nat → Option Label
  | fuel, c =>
    let tag := c % 32
    let x := c / 32
    if tag < 15 then (decNorth tag x).map .north
    else if tag = 15 then
      match fuel with
      | 0 => none
      | f + 1 => (decF f x).map .downDown
    else if tag = 16 then (if x = 0 then some .entryRoute else none)
    else if tag = 17 then (decPS (x / 64)).map fun (p, t) => .guide p t (decPort (x % 64))
    else if tag = 18 then (decKey (x / 2)).map fun k => .resetStart (n2b x) k
    else if tag = 19 then (decPS (x / 2)).map fun (p, s) => .doubleIn p s (n2b x)
    else if tag = 20 then (decPS (x / 2)).map fun (p, s) => .doubleOut p s (n2b x)
    else if tag = 21 then
      (decPS (x / 29 / 2)).map fun (p, s) =>
        .doubleEdge p s (n2b (x / 29)) ⟨x % 29, Nat.mod_lt _ (by decide)⟩
    else if tag = 22 then (decPS x).map fun (p, t) => .markIn p t
    else if tag = 23 then (decPS (x / natRadix)).map fun (p, t) => .markEdge p t (x % natRadix)
    else if tag = 24 then (if x = 0 then some .backwriteIn else none)
    else if tag = 25 then (if h : x < 533 then some (.backwriteEdge ⟨x, h⟩) else none)
    else if tag = 26 then (if x = 0 then some .backwriteResume else none)
    else none

def dec (c : Nat) : Option Label := decF 2 c

/-! ## The codec law

`dec` inverts `enc` on the labels whose edge indices fit their radix and that carry at most two
`downDown` layers (`small`). The stock's face function checks `small` (a few comparisons) instead of
decoding. -/

/-- `omega` after unfolding the radices. -/
macro "q6arith" : tactic => `(tactic| ((try simp only [stateRadix, natRadix] at *) <;> omega))

def smallN : NorthPort → Bool
  | .lo _ _ n => decide (n < natRadix)
  | .northPath _ n => decide (n < natRadix)
  | .oddRepair _ n => decide (n < natRadix)
  | .returnPath _ n => decide (n < natRadix)
  | _ => true

def smallF : Nat → Label → Bool
  | _, .north p => smallN p
  | 0, .downDown _ => false
  | f + 1, .downDown l => smallF f l
  | _, .markEdge _ _ i => decide (i < natRadix)
  | _, _ => true

/-- The labels `dec` inverts. -/
def small (l : Label) : Bool := smallF 2 l

theorem n2b_b2n (b : Bool) : n2b (b2n b) = b := by cases b <;> rfl

theorem b2n_le (b : Bool) : b2n b ≤ 1 := by cases b <;> decide

theorem n2b_mul2 (x : Nat) (b : Bool) : n2b (x * 2 + b2n b) = b := by
  cases b <;> simp [n2b, b2n]

theorem fin2_mul2 (x : Nat) (e : Fin 2) : fin2 (x * 2 + e.val) = e := by
  apply Fin.ext; simp only [fin2]; q6arith

theorem encPS_lt (p : Bool) (s : State) : encPS p s < 2 * stateRadix := by
  have := encS_lt s; have := b2n_le p; unfold encPS; q6arith

theorem decPS_encPS (p : Bool) (s : State) : decPS (encPS p s) = some (p, s) := by
  have hs := encS_lt s
  have hb := b2n_le p
  have hm : encPS p s % stateRadix = encS s := by unfold encPS; q6arith
  have hd : encPS p s / stateRadix = b2n p := by unfold encPS; q6arith
  simp only [decPS, hm, hd, decS_encS, n2b_b2n, Option.map_some]

theorem decPS_div (p : Bool) (s : State) (k r : Nat) (hr : r < k) :
    decPS ((encPS p s * k + r) / k) = some (p, s) := by
  rw [show (encPS p s * k + r) / k = encPS p s by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by q6arith), Nat.div_eq_of_lt hr, Nat.zero_add]]
  exact decPS_encPS p s

theorem decTr_encTr (tr : Transition) : decTr (encTr tr) = some tr := by
  obtain ⟨p, s, r, w, t⟩ := tr
  have ht := encS_lt t
  have hp := encPS_lt p s
  have hr := b2n_le r
  have hw := b2n_le w
  have h4 : encTr ⟨p, s, r, w, t⟩ / stateRadix / 4 = encPS p s := by
      unfold encTr; dsimp only; q6arith
  have hm : encTr ⟨p, s, r, w, t⟩ % stateRadix = encS t := by unfold encTr; dsimp only; q6arith
  have h2 : encTr ⟨p, s, r, w, t⟩ / stateRadix / 2 = encPS p s * 2 + b2n r := by
    unfold encTr; dsimp only; q6arith
  have h1 : encTr ⟨p, s, r, w, t⟩ / stateRadix = (encPS p s * 2 + b2n r) * 2 + b2n w := by
    unfold encTr; dsimp only; q6arith
  simp only [decTr]
  rw [h4, h2, hm, h1]
  simp only [decPS_encPS, decS_encS, n2b_mul2]

theorem decTr_div (tr : Transition) (k r : Nat) (hr : r < k) :
    decTr ((encTr tr * k + r) / k) = some tr := by
  rw [show (encTr tr * k + r) / k = encTr tr by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by q6arith), Nat.div_eq_of_lt hr, Nat.zero_add]]
  exact decTr_encTr tr

theorem decStoreEdge_enc (x : Nat) (e : StoreEdge) : decStoreEdge (x * 3 + encStoreEdge e) = e := by
  cases e <;> simp [decStoreEdge, encStoreEdge]

theorem decNorth_encNorth (p : NorthPort) (h : smallN p = true) :
    decNorth (encNorth p).1 (encNorth p).2 = some p := by
  cases p with
  | lo p s n =>
    simp only [smallN, decide_eq_true_eq] at h
    simp only [encNorth, decNorth, Nat.mod_eq_of_lt h, decPS_div p s natRadix n h, Option.map_some]
    congr 2; q6arith
  | ln p s e =>
    simp only [encNorth, decNorth, decPS_div p s 2 e.val e.isLt, Option.map_some, fin2_mul2]
  | bi p s => simp only [encNorth, decNorth, Nat.div_one, decPS_encPS, Option.map_some]
  | cp p s => simp only [encNorth, decNorth, Nat.div_one, decPS_encPS, Option.map_some]
  | branch p s b =>
    simp only [encNorth, decNorth, decPS_div p s 2 (b2n b) (by have := b2n_le b; q6arith),
      Option.map_some, n2b_mul2]
  | q p s b =>
    simp only [encNorth, decNorth, decPS_div p s 2 (b2n b) (by have := b2n_le b; q6arith),
      Option.map_some, n2b_mul2]
  | d p s b =>
    simp only [encNorth, decNorth, decPS_div p s 2 (b2n b) (by have := b2n_le b; q6arith),
      Option.map_some, n2b_mul2]
  | sa p s b =>
    simp only [encNorth, decNorth, decPS_div p s 2 (b2n b) (by have := b2n_le b; q6arith),
      Option.map_some, n2b_mul2]
  | store tr e =>
    simp only [encNorth, decNorth, decTr_div tr 3 (encStoreEdge e) (by cases e <;> decide),
      Option.map_some, decStoreEdge_enc]
  | northPath tr n =>
    simp only [smallN, decide_eq_true_eq] at h
    simp only [encNorth, decNorth, Nat.mod_eq_of_lt h, decTr_div tr natRadix n h, Option.map_some]
    congr 2; q6arith
  | evenJog tr e => simp only [encNorth, decNorth, decTr_div tr 2 e.val e.isLt, Option.map_some,
      fin2_mul2]
  | evenDrop tr e => simp only [encNorth, decNorth, decTr_div tr 2 e.val e.isLt, Option.map_some,
      fin2_mul2]
  | oddRepair tr n =>
    simp only [smallN, decide_eq_true_eq] at h
    simp only [encNorth, decNorth, Nat.mod_eq_of_lt h, decTr_div tr natRadix n h, Option.map_some]
    congr 2; q6arith
  | returnPath tr n =>
    simp only [smallN, decide_eq_true_eq] at h
    simp only [encNorth, decNorth, Nat.mod_eq_of_lt h, decTr_div tr natRadix n h, Option.map_some]
    congr 2; q6arith
  | bridge tr k o =>
    have hk := k.isLt
    have ho := b2n_le o
    have h4 : ((encTr tr * 2 + k.val) * 2 + b2n o) / 4 = encTr tr := by q6arith
    have h2 : ((encTr tr * 2 + k.val) * 2 + b2n o) / 2 = encTr tr * 2 + k.val := by q6arith
    simp only [encNorth, decNorth, h4, h2, decTr_encTr, Option.map_some, fin2_mul2, n2b_mul2]

theorem decPort_encPort (port : GuidePort) : decPort (encPort port) = port := by
  cases port with
  | entrance => rfl
  | edge i =>
    simp [decPort, encPort, i.isLt]
  | fork => rfl

theorem decKey_encKey (k : ResetKey) : decKey (encKey k) = some k := by
  cases k with
  | complete => rfl
  | dormant s => simp [decKey, encKey, decS_encS]

/-- **The codec law**: `dec` inverts `enc` on small labels. -/
theorem decF_enc : ∀ (l : Label) (f : Nat), smallF f l = true → decF f (enc l) = some l := by
  intro l
  induction l with
  | north port =>
    intro f h
    have htag : (encNorth port).1 < 15 := by cases port <;> simp [encNorth]
    have h1 : ((encNorth port).1 + 32 * (encNorth port).2) % 32 = (encNorth port).1 := by q6arith
    have h2 : ((encNorth port).1 + 32 * (encNorth port).2) / 32 = (encNorth port).2 := by q6arith
    have hs : smallN port = true := by simpa [smallF] using h
    unfold decF
    simp only [enc, h1, h2]
    rw [if_pos htag, decNorth_encNorth port hs]
    rfl
  | downDown l ih =>
    intro f h
    cases f with
    | zero => simp [smallF] at h
    | succ f =>
      have h1 : (15 + 32 * enc l) % 32 = 15 := by q6arith
      have h2 : (15 + 32 * enc l) / 32 = enc l := by q6arith
      unfold decF
      simp only [enc, h1, h2]
      simp only [Nat.lt_irrefl, if_false, if_true]
      rw [ih f (by simpa [smallF] using h)]
      rfl
  | entryRoute => intro f _; unfold decF; simp [enc]
  | guide p t port =>
    intro f _
    have hp : encPort port < 64 := by
      cases port with
      | entrance => decide
      | edge i => have := i.isLt; simp only [encPort]; q6arith
      | fork => decide
    have h1 : (17 + 32 * (encPS p t * 64 + encPort port)) % 32 = 17 := by q6arith
    have h2 : (17 + 32 * (encPS p t * 64 + encPort port)) / 32 = encPS p t * 64 + encPort port := by
        q6arith
    have h3 : (encPS p t * 64 + encPort port) % 64 = encPort port := by q6arith
    unfold decF
    simp only [enc, h1, h2]
    simp [decPS_div p t 64 _ hp, h3, decPort_encPort]
  | resetStart p key =>
    intro f _
    have hb := b2n_le p
    have h1 : (18 + 32 * (encKey key * 2 + b2n p)) % 32 = 18 := by q6arith
    have h2 : (18 + 32 * (encKey key * 2 + b2n p)) / 32 = encKey key * 2 + b2n p := by q6arith
    have h3 : (encKey key * 2 + b2n p) / 2 = encKey key := by q6arith
    unfold decF
    simp only [enc, h1, h2]
    simp [h3, decKey_encKey, n2b_mul2]
  | doubleIn p s b =>
    intro f _
    have hb := b2n_le b
    have h1 : (19 + 32 * (encPS p s * 2 + b2n b)) % 32 = 19 := by q6arith
    have h2 : (19 + 32 * (encPS p s * 2 + b2n b)) / 32 = encPS p s * 2 + b2n b := by q6arith
    unfold decF
    simp only [enc, h1, h2]
    simp [decPS_div p s 2 (b2n b) (by q6arith), n2b_mul2]
  | doubleOut p s b =>
    intro f _
    have hb := b2n_le b
    have h1 : (20 + 32 * (encPS p s * 2 + b2n b)) % 32 = 20 := by q6arith
    have h2 : (20 + 32 * (encPS p s * 2 + b2n b)) / 32 = encPS p s * 2 + b2n b := by q6arith
    unfold decF
    simp only [enc, h1, h2]
    simp [decPS_div p s 2 (b2n b) (by q6arith), n2b_mul2]
  | doubleEdge p s b i =>
    intro f _
    have hb := b2n_le b
    have hi := i.isLt
    have h1 : (21 + 32 * ((encPS p s * 2 + b2n b) * 29 + i.val)) % 32 = 21 := by q6arith
    have h2 : (21 + 32 * ((encPS p s * 2 + b2n b) * 29 + i.val)) / 32 =
        (encPS p s * 2 + b2n b) * 29 + i.val := by q6arith
    have h3 : ((encPS p s * 2 + b2n b) * 29 + i.val) / 29 = encPS p s * 2 + b2n b := by q6arith
    have h4 : ((encPS p s * 2 + b2n b) * 29 + i.val) % 29 = i.val := by q6arith
    unfold decF
    simp only [enc, h1, h2]
    simp [h3, h4, decPS_div p s 2 (b2n b) (by q6arith), n2b_mul2]
  | markIn p t =>
    intro f _
    have h1 : (22 + 32 * encPS p t) % 32 = 22 := by q6arith
    have h2 : (22 + 32 * encPS p t) / 32 = encPS p t := by q6arith
    unfold decF
    simp only [enc, h1, h2]
    simp [decPS_encPS]
  | markEdge p t i =>
    intro f h
    have hi : i < natRadix := by cases f <;> simpa [smallF] using h
    have h1 : (23 + 32 * (encPS p t * natRadix + i % natRadix)) % 32 = 23 := by q6arith
    have h2 : (23 + 32 * (encPS p t * natRadix + i % natRadix)) / 32 = encPS p t * natRadix +
        i := by
      rw [Nat.mod_eq_of_lt hi]; q6arith
    have h3 : (encPS p t * natRadix + i) % natRadix = i := by q6arith
    unfold decF
    simp only [enc, h1, h2]
    simp [decPS_div p t natRadix i hi, h3]
  | backwriteIn => intro f _; unfold decF; simp [enc]
  | backwriteEdge i =>
    intro f _
    have hi := i.isLt
    have h1 : (25 + 32 * i.val) % 32 = 25 := by q6arith
    have h2 : (25 + 32 * i.val) / 32 = i.val := by q6arith
    unfold decF
    simp only [enc, h1, h2]
    simp [hi]
  | backwriteResume => intro f _; unfold decF; simp [enc]

theorem dec_enc (l : Label) (h : small l = true) : dec (enc l) = some l := decF_enc l 2 h


end Tile.Construction.Prefix.StockLabels
