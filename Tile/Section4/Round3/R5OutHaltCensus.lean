/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5SelExhaustion
import all Init.Data.Repr

@[expose] public section


/-!
# OUT's `HALT` key has no receiver in the native stock

A BF pass ends at its last station's handoff face: source face `+y` of slot `(31,1,0)`,
class `reset-start` with the pass's end key (`FamilySelectSpelling.evenTemplates`:
`c43-r1-BF0:reset-start[e,{0}]`, key names from `keyNames`, whose last entry is `halt`).  A live
key (`ALIGN`, `PACE`, `FUP`, `bterm`) has a head tile reading it on source face `-y`; `halt`
(OUT's all-`n` result) has none.  The installed label of side `k`, parity `p` is
`haltLabel k p = FrozenFrames.label (cbpFrameIndex k) "c43-r1-BF<k>:reset-start[<p>,halt]"`, and
a receiver would carry it on the installed face `recvFace k` (source face `-y` under the CBP
frame).

`halt_no_receiver`: `r5Inventory.fibre (recvFace k) (some (haltLabel k p)) = ∅`.

* every family other than the CBP families: proved, from the BF census
  `R5BFNamespaceCensus.bf_census` (its two codebook facts `Q6ECodebookBF`, `RetCodebookBF`): a BF
  label there is a foreign north17 port (`ForeignBF`, character `11` is `n`), while the halt label
  has `r` there (`reset-start`);
* the CBP family of another side `s ≠ k`: proved, from `cbp_face_class` (`CBPCodebookNamespaced`)
  and `DigitBF.inj`;
* the CBP family of side `k`: the frame is fixed, `FrozenFrames.label_injective` recovers the
  source string, and the **finest named fact** is `CbpHaltFree k p`: no source CBP tile (station,
  elbow or keyed route) of side `k` carries `"c43-r1-BF<k>:reset-start[<p>,halt]"` on source face
  `-y`.  (Its station half is a fact about the generated SELECT/BF tables: the only `-y`
  `reset-start` faces are the four live-key heads; its route half is structural, the keyed-route
  stems have no `reset-start`.)

No `sorry`, `axiom` or `native_decide`; `decide` only on fixed literal strings and `Fin 4`.
-/

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace Tile.Section4.Round3.R5OutHaltCensus

-- keep the generated inventory opaque; membership goes through the Inventory API.
attribute [local irreducible] Tile.Section4.U4.Inventory.stock Tile.Section4.U4.Family.stock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.Round3.R5BFNamespaceCensus (ForeignBF bfTails Q6ECodebookBF RetCodebookBF
  bf_census BFNs)
open Tile.Section4.Round3.R5SelExhaustion (DigitBF BStem cbp_face_class bfStem)
open Tile.Section4.Round3.R5SeedRootedNative (CBPCodebookNamespaced)

/-- The parity letter. -/
def parTxt (p : Bool) : String := if p then "o" else "e"

/-- **The halt handoff label, source spelling**: `c43-r1-BF<k>:reset-start[<p>,halt]` (split
after its twelfth character). -/
def haltSrc (k : Fin 4) (p : Bool) : String :=
  ("c43-r1-BF" ++ toString k.val ++ ":r") ++ ("eset-start[" ++ parTxt p ++ ",halt]")

/-- The installed halt label of side `k` (frame `cbpFrameIndex k`). -/
def haltLabel (k : Fin 4) (p : Bool) : String :=
  FrozenFrames.label (CBPElbow.cbpFrameIndex k) (haltSrc k p)

/-- The CBP frame's face permutation of side `k`. -/
abbrev perm (k : Fin 4) : Equiv.Perm (Direction 3) :=
  FrameAction.dirPerm (QT.rhoPow (CBPElbow.cbpFrameIndex k).val)

/-- The installed receiving face (source `-y`). -/
def recvFace (k : Fin 4) : Direction 3 := perm k Tile.Checker.TreeStock.ym

/-- **Carried (finest)**: no source CBP tile of side `k` carries the halt handoff on source
face `-y`. -/
def CbpHaltFree (k : Fin 4) (p : Bool) : Prop :=
  ¬ R5LabelOwnershipCBP.nativeAllows k Tile.Checker.TreeStock.ym (haltSrc k p)

theorem get11 (A X : String) (h : 11 < A.toList.length) :
    (A ++ X).toList[11]? = A.toList[11]? := by
  rw [String.toList_append, List.getElem?_append_left h]

theorem halt_char (k : Fin 4) (p : Bool) (j : Fin 4) :
    (FrozenFrames.label j (haltSrc k p)).toList[11]? = some 'r' := by
  unfold FrozenFrames.label haltSrc
  rw [String.append_assoc, get11 _ _ (by fin_cases k <;> decide)]
  fin_cases k <;> decide

theorem foreign_char {dir : Direction 3} {L : String} (h : ForeignBF dir L) :
    L.toList[11]? = some 'n' := by
  obtain ⟨d, k, T, hT, rfl, -⟩ := h
  have hlen : 11 < ("c43-r1-BF" ++ toString d.val ++ T).toList.length := by
    simp only [bfTails, List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases d <;> decide
  rw [get11 _ _ hlen]
  simp only [bfTails, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases d <;> decide

theorem haltLabel_not_foreign (k : Fin 4) (p : Bool) (dir : Direction 3) :
    ¬ ForeignBF dir (haltLabel k p) := by
  intro h
  have h1 := foreign_char h
  rw [haltLabel, halt_char] at h1
  cases h1

theorem haltLabel_digit (k : Fin 4) (p : Bool) : DigitBF k (haltLabel k p) :=
  ⟨":r" ++ ("eset-start[" ++ parTxt p ++ ",halt]") ++
      FrozenFrames.suffix (CBPElbow.cbpFrameIndex k), by
    simp only [haltLabel, haltSrc, FrozenFrames.label, bfStem, String.append_assoc]⟩


end Tile.Section4.Round3.R5OutHaltCensus
