/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.ProbeReader
public import Tile.Construction.Prefix.StockProbe

@[expose] public section


/-!
# PROBE6 station labels as numbers

As `Tile.Construction.Prefix.StockLabels` for the PROBE6 label grammar
(`Tile.Construction.Prefix.ProbeReader.Label`): a tag below 32 and a mixed-radix payload; countdown
states by `Tile.Construction.Prefix.StockProbe.encP`. Used only through the round-trip test in the
stock's face function.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.StockProbeLabels

open Tile.Construction.Prefix.ProbeReader
open Tile.Construction.Prefix.StockProbe (PState encP decP encP_lt decP_encP)

/-- Radix of a state field (`encP s < stateRadix`). -/
abbrev stateRadix : Nat := 10 * 63
/-- Radix of a natural-number edge field. -/
abbrev natRadix : Nat := 1024

def b2n (b : Bool) : Nat := if b then 1 else 0
def n2b (n : Nat) : Bool := n % 2 == 1

def encPS (p : Bool) (s : PState) : Nat := b2n p * stateRadix + encP s
def decPS (c : Nat) : Option (Bool × PState) :=
  (decP (c % stateRadix)).map fun s => (n2b (c / stateRadix), s)

def encTr (tr : Transition) : Nat :=
  ((encPS tr.parity tr.current * 2 + b2n tr.readBit) * 2 + b2n tr.writtenBit) * stateRadix +
    encP tr.next

def decTr (c : Nat) : Option Transition :=
  match decPS (c / stateRadix / 4), decP (c % stateRadix) with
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
  | .continueKey => 0 | .terminalKey => 1 | .dormant s => encP s + 2

def decKey (n : Nat) : Option ResetKey :=
  if n = 0 then some .continueKey else if n = 1 then some .terminalKey
  else (decP (n - 2)).map .dormant

/-- **Label code**: tag `< 32` plus `32 *` payload. -/
def enc : Label → Nat
  | .north port => (encNorth port).1 + 32 * (encNorth port).2
  | .guide p t port => 17 + 32 * (encPS p t * 64 + encPort port)
  | .resetStart p key => 18 + 32 * (encKey key * 2 + b2n p)

def dec (c : Nat) : Option Label :=
  let tag := c % 32
  let x := c / 32
  if tag < 15 then (decNorth tag x).map .north
  else if tag = 17 then (decPS (x / 64)).map fun (p, t) => .guide p t (decPort (x % 64))
  else if tag = 18 then (decKey (x / 2)).map fun k => .resetStart (n2b x) k
  else none

/-! ## The codec law

`dec` inverts `enc` on the labels whose edge indices fit their radix and that fit (`small`). The
stock's face function checks `small` (a few comparisons) instead of decoding. -/

/-- `omega` after unfolding the radices. -/
macro "q6parith" : tactic => `(tactic| ((try simp only [stateRadix, natRadix] at *) <;> omega))

def smallN : NorthPort → Bool
  | .lo _ _ n => decide (n < natRadix)
  | .northPath _ n => decide (n < natRadix)
  | .oddRepair _ n => decide (n < natRadix)
  | .returnPath _ n => decide (n < natRadix)
  | _ => true

/-- The labels `dec` inverts. -/
def small : Label → Bool
  | .north p => smallN p
  | _ => true

theorem n2b_b2n (b : Bool) : n2b (b2n b) = b := by cases b <;> rfl

theorem b2n_le (b : Bool) : b2n b ≤ 1 := by cases b <;> decide

theorem n2b_mul2 (x : Nat) (b : Bool) : n2b (x * 2 + b2n b) = b := by
  cases b <;> simp [n2b, b2n]

theorem fin2_mul2 (x : Nat) (e : Fin 2) : fin2 (x * 2 + e.val) = e := by
  apply Fin.ext; simp only [fin2]; q6parith

theorem encPS_lt (p : Bool) (s : PState) : encPS p s < 2 * stateRadix := by
  have := encP_lt s; have := b2n_le p; unfold encPS; q6parith

theorem decPS_encPS (p : Bool) (s : PState) : decPS (encPS p s) = some (p, s) := by
  have hs := encP_lt s
  have hb := b2n_le p
  have hm : encPS p s % stateRadix = encP s := by unfold encPS; q6parith
  have hd : encPS p s / stateRadix = b2n p := by unfold encPS; q6parith
  simp only [decPS, hm, hd, decP_encP, n2b_b2n, Option.map_some]

theorem decPS_div (p : Bool) (s : PState) (k r : Nat) (hr : r < k) :
    decPS ((encPS p s * k + r) / k) = some (p, s) := by
  rw [show (encPS p s * k + r) / k = encPS p s by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by q6parith), Nat.div_eq_of_lt hr, Nat.zero_add]]
  exact decPS_encPS p s

theorem decTr_encTr (tr : Transition) : decTr (encTr tr) = some tr := by
  obtain ⟨p, s, r, w, t⟩ := tr
  have ht := encP_lt t
  have hp := encPS_lt p s
  have hr := b2n_le r
  have hw := b2n_le w
  have h4 : encTr ⟨p, s, r, w, t⟩ / stateRadix / 4 = encPS p s := by
      unfold encTr; dsimp only; q6parith
  have hm : encTr ⟨p, s, r, w, t⟩ % stateRadix = encP t := by unfold encTr; dsimp only; q6parith
  have h2 : encTr ⟨p, s, r, w, t⟩ / stateRadix / 2 = encPS p s * 2 + b2n r := by
    unfold encTr; dsimp only; q6parith
  have h1 : encTr ⟨p, s, r, w, t⟩ / stateRadix = (encPS p s * 2 + b2n r) * 2 + b2n w := by
    unfold encTr; dsimp only; q6parith
  simp only [decTr]
  rw [h4, h2, hm, h1]
  simp only [decPS_encPS, decP_encP, n2b_mul2]

theorem decTr_div (tr : Transition) (k r : Nat) (hr : r < k) :
    decTr ((encTr tr * k + r) / k) = some tr := by
  rw [show (encTr tr * k + r) / k = encTr tr by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by q6parith), Nat.div_eq_of_lt hr, Nat.zero_add]]
  exact decTr_encTr tr

theorem decStoreEdge_enc (x : Nat) (e : StoreEdge) : decStoreEdge (x * 3 + encStoreEdge e) = e := by
  cases e <;> simp [decStoreEdge, encStoreEdge]

theorem decNorth_encNorth (p : NorthPort) (h : smallN p = true) :
    decNorth (encNorth p).1 (encNorth p).2 = some p := by
  cases p with
  | lo p s n =>
    simp only [smallN, decide_eq_true_eq] at h
    simp only [encNorth, decNorth, Nat.mod_eq_of_lt h, decPS_div p s natRadix n h, Option.map_some]
    congr 2; q6parith
  | ln p s e =>
    simp only [encNorth, decNorth, decPS_div p s 2 e.val e.isLt, Option.map_some, fin2_mul2]
  | bi p s => simp only [encNorth, decNorth, Nat.div_one, decPS_encPS, Option.map_some]
  | cp p s => simp only [encNorth, decNorth, Nat.div_one, decPS_encPS, Option.map_some]
  | branch p s b =>
    simp only [encNorth, decNorth, decPS_div p s 2 (b2n b) (by have := b2n_le b; q6parith),
      Option.map_some, n2b_mul2]
  | q p s b =>
    simp only [encNorth, decNorth, decPS_div p s 2 (b2n b) (by have := b2n_le b; q6parith),
      Option.map_some, n2b_mul2]
  | d p s b =>
    simp only [encNorth, decNorth, decPS_div p s 2 (b2n b) (by have := b2n_le b; q6parith),
      Option.map_some, n2b_mul2]
  | sa p s b =>
    simp only [encNorth, decNorth, decPS_div p s 2 (b2n b) (by have := b2n_le b; q6parith),
      Option.map_some, n2b_mul2]
  | store tr e =>
    simp only [encNorth, decNorth, decTr_div tr 3 (encStoreEdge e) (by cases e <;> decide),
      Option.map_some, decStoreEdge_enc]
  | northPath tr n =>
    simp only [smallN, decide_eq_true_eq] at h
    simp only [encNorth, decNorth, Nat.mod_eq_of_lt h, decTr_div tr natRadix n h, Option.map_some]
    congr 2; q6parith
  | evenJog tr e => simp only [encNorth, decNorth, decTr_div tr 2 e.val e.isLt, Option.map_some,
      fin2_mul2]
  | evenDrop tr e => simp only [encNorth, decNorth, decTr_div tr 2 e.val e.isLt, Option.map_some,
      fin2_mul2]
  | oddRepair tr n =>
    simp only [smallN, decide_eq_true_eq] at h
    simp only [encNorth, decNorth, Nat.mod_eq_of_lt h, decTr_div tr natRadix n h, Option.map_some]
    congr 2; q6parith
  | returnPath tr n =>
    simp only [smallN, decide_eq_true_eq] at h
    simp only [encNorth, decNorth, Nat.mod_eq_of_lt h, decTr_div tr natRadix n h, Option.map_some]
    congr 2; q6parith
  | bridge tr k o =>
    have hk := k.isLt
    have ho := b2n_le o
    have h4 : ((encTr tr * 2 + k.val) * 2 + b2n o) / 4 = encTr tr := by q6parith
    have h2 : ((encTr tr * 2 + k.val) * 2 + b2n o) / 2 = encTr tr * 2 + k.val := by q6parith
    simp only [encNorth, decNorth, h4, h2, decTr_encTr, Option.map_some, fin2_mul2, n2b_mul2]

theorem decPort_encPort (port : GuidePort) : decPort (encPort port) = port := by
  cases port with
  | entrance => rfl
  | edge i =>
    simp [decPort, encPort, i.isLt]
  | fork => rfl

theorem decKey_encKey (k : ResetKey) : decKey (encKey k) = some k := by
  cases k with
  | continueKey => rfl
  | terminalKey => rfl
  | dormant s =>
    have h2 : encP s + 2 - 2 = encP s := by omega
    simp [decKey, encKey, h2, decP_encP]

/-- **The codec law**: `dec` inverts `enc` on small labels. -/
theorem dec_enc (l : Label) (h : small l = true) : dec (enc l) = some l := by
  cases l with
  | north port =>
    have htag : (encNorth port).1 < 15 := by cases port <;> simp [encNorth]
    have h1 : ((encNorth port).1 + 32 * (encNorth port).2) % 32 = (encNorth port).1 := by omega
    have h2 : ((encNorth port).1 + 32 * (encNorth port).2) / 32 = (encNorth port).2 := by omega
    unfold dec
    simp only [enc, h1, h2]
    rw [if_pos htag, decNorth_encNorth port (by simpa [small] using h)]
    rfl
  | guide p t port =>
    have hp : encPort port < 64 := by
      cases port with
      | entrance => decide
      | edge i => have := i.isLt; simp only [encPort]; omega
      | fork => decide
    have h1 : (17 + 32 * (encPS p t * 64 + encPort port)) % 32 = 17 := by omega
    have h2 : (17 + 32 * (encPS p t * 64 + encPort port)) / 32 = encPS p t * 64 + encPort port := by
        omega
    have h3 : (encPS p t * 64 + encPort port) % 64 = encPort port := by omega
    unfold dec
    simp only [enc, h1, h2]
    simp [decPS_div p t 64 _ hp, h3, decPort_encPort]
  | resetStart p key =>
    have hb := b2n_le p
    have h1 : (18 + 32 * (encKey key * 2 + b2n p)) % 32 = 18 := by omega
    have h2 : (18 + 32 * (encKey key * 2 + b2n p)) / 32 = encKey key * 2 + b2n p := by omega
    have h3 : (encKey key * 2 + b2n p) / 2 = encKey key := by omega
    unfold dec
    simp only [enc, h1, h2]
    simp [h3, decKey_encKey, n2b_mul2]

end Tile.Construction.Prefix.StockProbeLabels
