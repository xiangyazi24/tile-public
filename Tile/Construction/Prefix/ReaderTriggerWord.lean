/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.ReaderWord

@[expose] public section


/-!
# Delivered Q6SER words reach the tail-opening separator

The input grammar has a leading bit, two direction symbols, fifteen counters,
a counter-closing separator, an arbitrary list of BODY symbols, and a probe
tail.  The counter widths, marks, pristine and working digits are unrestricted.
The probe digits are unrestricted as well.  Single-symbol state checks use the
emitted driver table; append composition and list induction lift them to words.

The trigger is the third bit of the separator between BODY and the probe tail.
Its unread suffix is `100`, followed by probe digits, the closing separator and
the end symbol.  Station membership and physical backwrite production are
proved by the consumer module, using this module's prefix and completion facts.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Prefix.Q6serGen
open Tile.Construction.Prefix.ReaderWord

/-! ## The delivered-word grammar -/

/-- BODY symbols allowed by the Q6SER ABI.  A boundary has mark and dagger
bits; segment and direction symbols have one data bit; a flag has four. -/
inductive BodySymbol where
  | boundary (mark dagger : Bool)
  | segment (bit : Bool)
  | direction (bit : Bool)
  | flag (a b c d : Bool)
  deriving DecidableEq, Repr

/-- Direction symbol `D x = 0101x0`, used in both the header and BODY. -/
def dirSym (x : Bool) : List Bool := [false, true, false, true, x, false]

/-- End symbol `E = 001000`, terminating the probe tail. -/
def endSym : List Bool := [false, false, true, false, false, false]

/-- Six-bit encoding of one BODY symbol, with ABI field order preserved. -/
def bodySymbolBits : BodySymbol → List Bool
  | .boundary mark dagger => [false, false, true, true, mark, dagger]
  | .segment bit => [false, true, false, false, bit, false]
  | .direction bit => dirSym bit
  | .flag a b c d => [true, a, b, c, d, false]

/-- Concatenation of the six-bit encodings of an arbitrary BODY list. -/
def bodyBits (body : List BodySymbol) : List Bool := body.flatMap bodySymbolBits

/-- Probe digits, each encoded by the ABI's six-bit `BIT` symbol. -/
def probeBits (ds : List Bool) : List Bool := ds.flatMap bitSym

/-- The suffix after the tail-opening separator: probe digits, `S 0`, then `E`. -/
def probeTail (ds : List Bool) : List Bool := probeBits ds ++ sepSym false ++ endSym

/-- Leading bit and the two direction symbols that precede the counter block. -/
def header (d0 d1 : Bool) : List Bool := true :: (dirSym d0 ++ dirSym d1)

/-- Counter block with first separator mark `m`, first counter `c`, further
fields `fs`, and the unmarked separator that closes the block.  Headline
theorems require exactly fourteen further fields, hence fifteen counters. -/
def counterBlock (m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) : List Bool :=
  sepSym m ++ pairsIn c ++ fieldsIn fs ++ sepSym false

/-- All bits before the tail-opening separator: header, counters and BODY. -/
def wordPrefix (d0 d1 m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (body : List BodySymbol) : List Bool :=
  header d0 d1 ++ counterBlock m c fs ++ bodyBits body

/-- Delivered word with its leading bit removed, matching the row producer's
`b :: w` interface.  The BODY and probe tail are separated by `S 0`. -/
def deliveredTail (d0 d1 m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (body : List BodySymbol)
    (ds : List Bool) : List Bool :=
  dirSym d0 ++ dirSym d1 ++ counterBlock m c fs ++ bodyBits body ++
    sepSym false ++ probeTail ds

/-- Complete delivered Q6SER input, including the leading `true` bit. -/
def deliveredWord (d0 d1 m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (body : List BodySymbol)
    (ds : List Bool) : List Bool :=
  true :: deliveredTail d0 d1 m c fs body ds

/-- Unread bits after the trigger at the third bit of the tail-opening `S 0`:
the separator's final three bits `100`, followed by the probe tail. -/
def triggerSuffix (ds : List Bool) : List Bool := [true, false, false] ++ probeTail ds

/-! ## State composition and finite symbol checks -/

/-- State-only form of `qrun_append`, used to compose symbol and block facts
without imposing any claim about the driver's rewritten output. -/
theorem qrun_append_state (s : QState) (u v : List Bool) :
    (qrun s (u ++ v)).2 = (qrun (qrun s u).2 v).2 := by
  simp only [qrun_append]

/-- The header reaches MARK for either choice of each direction bit. -/
theorem header_state : ∀ d0 d1 : Bool, (qrun qInitial (header d0 d1)).2 = qMark := by
  decide +kernel

/-- Every allowed BODY symbol returns to BODY.  The cases are finite checks
against the emitted Q6SER transition table. -/
theorem bodySymbol_state (s : BodySymbol) :
    (qrun qBody (bodySymbolBits s)).2 = qBody := by
  cases s with
  | boundary mark dagger => cases mark <;> cases dagger <;> decide +kernel
  | segment bit => cases bit <;> decide +kernel
  | direction bit => cases bit <;> decide +kernel
  | flag a b c d => cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

/-- Reading the tail-opening unmarked separator leaves BODY for the probe
digit state; its third input bit is the station used by the trigger theorem. -/
theorem body_separator_state :
    (qrun qBody (sepSym false)).2 = QState.q_P_15_0_p := by
  decide +kernel

/-- A single probe digit preserves the probe digit state, for either bit. -/
theorem probe_bit_state : ∀ b : Bool,
    (qrun QState.q_P_15_0_p (bitSym b)).2 = QState.q_P_15_0_p := by
  decide +kernel

/-- The separator closing the probe digits moves to the end-symbol state. -/
theorem probe_separator_state :
    (qrun QState.q_P_15_0_p (sepSym false)).2 = QState.q_E_15_0_p := by
  decide +kernel

/-- The end symbol reaches the emitted driver's DONE state. -/
theorem end_state :
    (qrun QState.q_E_15_0_p endSym).2 = QState.q_DONE_15_0_p := by
  decide +kernel

/-! ## Arbitrary lists and the complete word -/

/-- Arbitrary finite BODY lists preserve BODY, by concatenating the
single-symbol state facts. -/
theorem bodyBits_state (body : List BodySymbol) :
    (qrun qBody (bodyBits body)).2 = qBody := by
  induction body with
  | nil => rfl
  | cons s body ih =>
      change (qrun qBody (bodySymbolBits s ++ bodyBits body)).2 = qBody
      rw [qrun_append_state, bodySymbol_state, ih]

/-- The fifteen-counter block reaches BODY, inheriting arbitrary widths,
marks and digit values from the existing restoration theorem. -/
theorem counterBlock_state (m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (hfs : fs.length = 14) :
    (qrun qMark (counterBlock m c fs)).2 = qBody := by
  exact congrArg Prod.snd (counterBlock_restore m c fs hfs)

/-- Every delivered prefix reaches BODY immediately before its tail-opening
separator.  Exactly fifteen counters are required; their widths and contents,
the two direction bits and all BODY symbols are arbitrary. -/
theorem prefix_state (d0 d1 m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (hfs : fs.length = 14)
    (body : List BodySymbol) :
    (qrun qInitial (wordPrefix d0 d1 m c fs body)).2 = qBody := by
  unfold wordPrefix
  rw [qrun_append_state, qrun_append_state, header_state,
    counterBlock_state m c fs hfs, bodyBits_state]

/-- Arbitrary probe digit lists preserve the probe digit state. -/
theorem probeBits_state (ds : List Bool) :
    (qrun QState.q_P_15_0_p (probeBits ds)).2 = QState.q_P_15_0_p := by
  induction ds with
  | nil => rfl
  | cons b ds ih =>
      change (qrun QState.q_P_15_0_p (bitSym b ++ probeBits ds)).2 = QState.q_P_15_0_p
      rw [qrun_append_state, probe_bit_state, ih]

/-- Probe digits followed by their separator and end symbol reach DONE. -/
theorem probeTail_state (ds : List Bool) :
    (qrun QState.q_P_15_0_p (probeTail ds)).2 = QState.q_DONE_15_0_p := by
  unfold probeTail
  rw [qrun_append_state, qrun_append_state, probeBits_state,
    probe_separator_state, end_state]

/-- Split the delivered input immediately before its tail-opening separator.
This associates the row producer's leading-bit format with the prefix theorem. -/
theorem deliveredWord_split (d0 d1 m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (body : List BodySymbol)
    (ds : List Bool) :
    deliveredWord d0 d1 m c fs body ds =
      wordPrefix d0 d1 m c fs body ++ sepSym false ++ probeTail ds := by
  simp [deliveredWord, deliveredTail, wordPrefix, header, List.append_assoc]

/-- Every delivered word in the stated grammar completes the real Q6SER
driver.  This supplies the row-completion premise to the physical producer
without restricting any counter width, digit value, BODY list or probe list. -/
theorem deliveredWord_done (d0 d1 m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (hfs : fs.length = 14)
    (body : List BodySymbol) (ds : List Bool) :
    qdone (qrun qInitial (deliveredWord d0 d1 m c fs body ds)).2 = true := by
  rw [deliveredWord_split, qrun_append_state, qrun_append_state,
    prefix_state d0 d1 m c fs hfs body, body_separator_state, probeTail_state]
  rfl

/-- Each probe digit contributes exactly six bits, independently of its value. -/
theorem probeBits_length (ds : List Bool) : (probeBits ds).length = 6 * ds.length := by
  induction ds with
  | nil => rfl
  | cons b ds ih =>
      change (bitSym b ++ probeBits ds).length = 6 * (ds.length + 1)
      simp only [List.length_append, bitSym, List.length_cons, List.length_nil, ih]
      omega

/-- The explicit trigger suffix has three remaining separator bits, six bits
per probe digit, and twelve final separator/end bits. -/
theorem triggerSuffix_length (ds : List Bool) :
    (triggerSuffix ds).length = 15 + 6 * ds.length := by
  simp only [triggerSuffix, probeTail, List.length_append, probeBits_length,
    sepSym, endSym, List.length_cons, List.length_nil]
  omega

#print axioms prefix_state
#print axioms deliveredWord_done
#print axioms triggerSuffix_length

end Tile.Construction.Prefix.ReaderTriggerWord
