/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Out.OutgoingSource

@[expose] public section


/-! # W1: the bay word of a dispatch root

`docs/r5-transport-proof.md` §1.1, **W1 (bay word) [P]**. The OUT word of FAN bay `bay` of a
dispatch root `ρ` is the root's FAN word with the two `D` digits rewritten to the chain digits
of the bay, every mark unchanged:

  `(ρ.bayWord bay fork).bits =
     true :: bits (render {ρ.content with dig := chainDigits bay}
       (stage ρ.live ρ.chosen ρ.content.n (ρ.content.n + 1)))`

(`bayWord_bits`, from `Tile.Construction.Passes.Fan.StructuralWord.fan_word`). Its marks
(`stage_fan`): no `S*`, no `B*`, `B†` on record `a = ρ.chosen + 1`, LIVE `ρ.live`, no EM, `T =
ρ.chosen`; in particular the OUT premises `mk.sstar = none`, `mk.bdag = some a`, `1 ≤ a ≤ n` of
W2. -/
set_option autoImplicit false

namespace Tile.Construction.Transport.BayWord
open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage cursorMarks)
open Tile.Construction.Select.SiteIndex (bits)
open Tile.Construction.Passes.Fan.StructuralWord (fanRun fanInit bayBit chainDigits fan_word)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

/-- The FAN word of a root is its phase word after the last phase. -/
theorem fanWord_bits (ρ : Root) :
    ρ.fanWord.bits = true :: bits (render ρ.content (stage ρ.live ρ.chosen.val ρ.content.n
      (ρ.content.n + 1))) := rfl

/-- **W1.** The OUT word of bay `bay`. -/
theorem bayWord_bits (ρ : Root) (bay : Fin 3) (fork :
    Tile.Construction.Passes.Out.OutgoingSource.EntryRef) :
    (ρ.bayWord bay fork).bits = true :: bits (render { ρ.content with dig := chainDigits bay }
      (stage ρ.live ρ.chosen.val ρ.content.n (ρ.content.n + 1))) := by
  show ((fanRun fanInit ρ.fanWord.bits).1.map (bayBit bay)) = _
  rw [fanWord_bits]
  exact (fan_word _ _).2 bay

/-- FAN finishes on the root word (`live` of the FAN head and gate pieces). -/
theorem fanFinalState_done (ρ : Root) : ρ.fanFinalState = .done := by
  show (fanRun fanInit ρ.fanWord.bits).2 = .done
  rw [fanWord_bits]
  exact (fan_word _ _).1

/-- **The marks of the bay word**: the stage marks after the last ALIGN/PACE phase. -/
theorem stage_fan (lv : ℕ × Fin 4) {j n : ℕ} (hj : j < n) :
    stage lv j n (n + 1) = ⟨none, none, some (j + 1), some lv, none, some j⟩ := by
  unfold stage cursorMarks
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem stage_fan_sstar (lv : ℕ × Fin 4) (j n : ℕ) (hj : j < n) :
    (stage lv j n (n + 1)).sstar = none := by rw [stage_fan lv hj]

theorem stage_fan_bdag (lv : ℕ × Fin 4) (j n : ℕ) (hj : j < n) :
    (stage lv j n (n + 1)).bdag = some (j + 1) := by rw [stage_fan lv hj]

/-- The root's chosen record `a = chosen + 1` is a record: `1 ≤ a ≤ n`. -/
theorem chosen_range (ρ : Root) : 1 ≤ ρ.chosen.val + 1 ∧ ρ.chosen.val + 1 ≤ ρ.content.n :=
  ⟨Nat.succ_pos _, ρ.chosen.isLt⟩

end Tile.Construction.Transport.BayWord

#print axioms Tile.Construction.Transport.BayWord.bayWord_bits
#print axioms Tile.Construction.Transport.BayWord.fanFinalState_done
#print axioms Tile.Construction.Transport.BayWord.stage_fan
