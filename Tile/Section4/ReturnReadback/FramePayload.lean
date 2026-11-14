/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.ReturnReadback.Alphabet

/-!
# Self-delimiting payload frames for Section 4 readback

The winning input superside carries two finite bit strings: construction data
`S` and a target-system description `T`.  A serial reader needs an unambiguous
boundary between them.  This module uses a unary length header for `S`:

```text
  true repeated |S| times, false, S, T.
```

The parser first reads the unary length, then takes exactly that many payload
bits as `S`; all remaining bits are `T`.  The definitions are executable and
the round-trip and uniqueness theorems are independent of any tile geometry or
scheduler.
-/

namespace Tile
namespace Section4
namespace ReturnReadback

/-- Encode two bit strings with a unary length prefix and one delimiter. -/
def framePayload (source target : List Bool) : List Bool :=
  List.replicate source.length true ++ false :: (source ++ target)

/-- Parse a leading unary natural number terminated by `false`, returning the
unconsumed suffix.  A list containing only `true` bits is rejected because it
has no delimiter. -/
def readUnary : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest =>
      match readUnary rest with
      | none => none
      | some (count, payload) => some (count + 1, payload)

/-- The unary parser recognizes every canonical unary header. -/
theorem readUnary_replicate_true_false (count : ℕ) (rest : List Bool) :
    readUnary (List.replicate count true ++ false :: rest) =
      some (count, rest) := by
  induction count with
  | zero => rfl
  | succ count ih =>
      simp [List.replicate_succ, readUnary, ih]

/-- Every successful unary parse reconstructs its input exactly from the
reported count, delimiter, and suffix. -/
theorem readUnary_sound {input : List Bool} {count : ℕ} {rest : List Bool}
    (h : readUnary input = some (count, rest)) :
    input = List.replicate count true ++ false :: rest := by
  induction input generalizing count rest with
  | nil => simp [readUnary] at h
  | cons bit tail ih =>
      cases bit with
      | false =>
          simp only [readUnary] at h
          have hpair : (0, tail) = (count, rest) := Option.some.inj h
          cases hpair
          rfl
      | true =>
          simp only [readUnary] at h
          cases htail : readUnary tail with
          | none => simp [htail] at h
          | some result =>
              rcases result with ⟨tailCount, tailRest⟩
              rw [htail] at h
              have hpair : (tailCount + 1, tailRest) = (count, rest) :=
                Option.some.inj h
              cases hpair
              rw [ih htail]
              simp [List.replicate_succ]

/-- Decode a framed bit string.  A header whose announced source length exceeds
the remaining payload is rejected rather than silently truncating `S`. -/
def decodeFrame (bits : List Bool) : Option (List Bool × List Bool) :=
  match readUnary bits with
  | none => none
  | some (sourceLength, payload) =>
      if sourceLength ≤ payload.length then
        some (payload.take sourceLength, payload.drop sourceLength)
      else none

/-- Framing followed by decoding returns the original pair of bit strings. -/
@[simp]
theorem decodeFrame_framePayload (source target : List Bool) :
    decodeFrame (framePayload source target) = some (source, target) := by
  have hunary : readUnary (framePayload source target) =
      some (source.length, source ++ target) := by
    exact readUnary_replicate_true_false source.length (source ++ target)
  have hlength : source.length ≤ (source ++ target).length := by simp
  simp only [decodeFrame, hunary]
  rw [if_pos hlength]
  simp

/-- A successful frame decode reconstructs the entire input; no trailing or
unclassified bits are discarded. -/
theorem decodeFrame_sound {bits source target : List Bool}
    (h : decodeFrame bits = some (source, target)) :
    bits = framePayload source target := by
  unfold decodeFrame at h
  cases hunary : readUnary bits with
  | none => simp [hunary] at h
  | some result =>
      rcases result with ⟨sourceLength, payload⟩
      simp only [hunary] at h
      by_cases hlength : sourceLength ≤ payload.length
      · rw [if_pos hlength] at h
        have hpair :
            (payload.take sourceLength, payload.drop sourceLength) =
              (source, target) := Option.some.inj h
        have hsource : payload.take sourceLength = source :=
          congrArg Prod.fst hpair
        have htarget : payload.drop sourceLength = target :=
          congrArg Prod.snd hpair
        have hsourceLength : sourceLength = source.length := by
          have hlengthEq := congrArg List.length hsource
          simpa [List.length_take_of_le hlength] using hlengthEq
        have hpayload : payload = source ++ target := by
          calc
            payload = payload.take sourceLength ++ payload.drop sourceLength :=
              (List.take_append_drop sourceLength payload).symm
            _ = source ++ target := by rw [hsource, htarget]
        rw [readUnary_sound hunary, hsourceLength, hpayload]
        rfl
      · rw [if_neg hlength] at h
        exact absurd h (by simp)

/-- Exact parser normal form: a bit string decodes to `(S,T)` exactly when it
is the canonical frame of `(S,T)`. -/
theorem decodeFrame_eq_some_iff (bits source target : List Bool) :
    decodeFrame bits = some (source, target) ↔
      bits = framePayload source target := by
  constructor
  · exact decodeFrame_sound
  · rintro rfl
    exact decodeFrame_framePayload source target

/-- Canonical framing is injective in both bit strings. -/
theorem framePayload_injective :
    Function.Injective (fun pair : List Bool × List Bool =>
      framePayload pair.1 pair.2) := by
  intro first second h
  have hdecode := congrArg decodeFrame h
  simpa using hdecode

/-- The exact serialized length: two copies of the source length, one unary
delimiter, and the target length. -/
@[simp]
theorem framePayload_length (source target : List Bool) :
    (framePayload source target).length =
      source.length + 1 + source.length + target.length := by
  simp only [framePayload, List.length_append, List.length_replicate,
    List.length_cons]
  omega

end ReturnReadback
end Section4
end Tile
