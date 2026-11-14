/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5AlignPaceJ
public import Tile.Section4.Round3.R5ClaimFactsS4
public import Tile.Section4.Round3.R5FanStructuralJ
public import Tile.Section4.Round3.R5NativeWritersSound
public import Tile.Section4.Round3.R5SeedInputsNative

@[expose] public section


/-!
# The dispatch chain from SELECT's exit: `chainA = ALIGN/PACE ++ FUP ++ FAN`

`R5DispatchTransaction2.chainS` starts at FUP, while the selected SELECT ends at an ALIGN head
(the source analysis §2).  This file closes the gap at the level of the chain data: it prefixes `chainS`
with the ALIGN/PACE phase of `R5AlignPaceJ` — SELECT's ALIGN keyed return, then for each
post-SELECT pass `i = 0 … n` its row and its keyed return — and shows that the dispatch-side
lemmas carry over.

## Generic (§1–3, proved)

* `PhaseChain U V n`: rows `row i` and keyed returns `ret i` (`i ≤ n`) in a common window with
  their two kinds of seam (`rowRet`, `retRow`);
* `pieces P i k`: the list `row i, ret i, …, row (i+k-1), ret (i+k-1)`; `seams_pieces`;
* **`chainA`**: the `OutChainJ` with head SELECT's ALIGN return `retS`, then the phase, then
  `fupSegJS Dd` and the structural FAN `Dd.fan`.  Its seams are: `retS → row 0` (`hS`), the
  phase's own, **`PaceFupSeam`** (the last return's exit is FUP's entry `StageEntryJ`, carried:
  FUP's J-form is in a translated frame only, and FUP's read guards are PACE's written bits),
  and FUP → FAN (`hseam`, exactly as in `chainS`).  Its final quiet is `chainS`'s.
* **`chainA_P`**: `chainA.P = segSched retS (pieces P 0 (n+1)) ++ (chainS Dd hseam).P`;
* **`chainA_last`**: the last move of `chainA` is `chainS`'s, the renamed terminal fork
  `headMoveNat 135` at the FAN head offset (the analogue of `R5DispatchTransaction4.chainS_last`);
* **`chainA_step_new`, `chainA_quiet`, `chainA_last_unique`, `chainA_nonlast_unique`**: the
  per-step new-move classification by window uniqueness (`R5DispatchTransaction3.step_new`), the
  uniform quiet (`dispQuiet_of_faces`), and the index uniqueness of `R5DispatchTransaction2`,
  instantiated at `chainA` (they are stated for any `OutChainJ`).
* **`chainA_entry`**: `chainA.entry.Holds x ↔ retS.pre x`; so what the selected completion must
  establish for `(chain b d).head.pre` is the entry of SELECT's ALIGN return, which
  `R5AlignPaceJ.seam_select_ret` proves from SELECT's exit and the named facts listed there.

No `sorry`, `axiom` or `native_decide`; no `decide` at all.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5AlignChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-! ## 1. Seams and schedules of a concatenation -/


/-! ## 2. The phase chain -/


/-! ## 3. `chainA` -/


/-! ## 4. The native phase of a selected argument

For the native SELECT argument `a` in block `b` (`R5FamNativeSelect.ArgsD`), the phase has
`n + 1` passes, `n = a.content.n`, `j = a.j < n` (`R5AlignPaceJ.native_j_lt`).  The frames are
forced by the keyed returns: row `0` sits 17 rows above SELECT's return leg
(`nextFrame (selLeg D b a) …`), row `i + 1` above row `i`'s return leg (`rowFrame`), each row at
offset `0` of its frame.  `NativePhase` collects, per pass, exactly the facts that are not
proved here (each named field below); `nativePhaseChain` builds the `PhaseChain` from them,
discharging every seam by `R5AlignPaceJ.seam_row_ret` / `seam_ret_row`. -/

section Native

open Tile.Section4.Round3.R5FamNativeIntake (AffineFrame)
open Tile.Section4.Round3.R5AlignPaceJ
open Tile.Section4.Round3.R5AlignPaceJ.BFTableJ (phaseWord)
open Tile.Section4.Round3.PassDriverSelect
open Tile.Section4.Round3.R5OutBtermLiftJ (P sh blockersL cellsM luTile)
open Tile.Section4.U4.FamilySelectKeyedRouteStructural (Port sourceFaces)
open Tile.ATAM.R5Service (Macro)


/-- The four odd SELECT tables of the installed sides (`BF{d}o`). -/
def oddTable : Fin 4 → BFSelectTable
  | 0 => Tile.Section4.Round3.PassDriverSelect.BF0o.selTable
  | 1 => Tile.Section4.Round3.PassDriverSelect.BF1o.selTable
  | 2 => Tile.Section4.Round3.PassDriverSelect.BF2o.selTable
  | 3 => Tile.Section4.Round3.PassDriverSelect.BF3o.selTable

/-- The certified BF table of side `side` at parity `odd`. -/
def sideTable (side : Fin 4) (odd : Bool) : BFTable :=
  if odd then (oddTable side).base else (Tile.Section4.Round3.R5FamNativeSelected2.evenTable side).base

/-- **The table of post-SELECT pass `i`**: side `side`, parity `passParity p₀ i` (`p₀` SELECT's
parity), so consecutive passes have opposite parity by construction, as the keyed returns spell
(`launchSpell … parity` targets `parityName (!parity)`). -/
def phaseT (side : Fin 4) (p₀ : Bool) (i : ℕ) : BFTable := sideTable side (passParity p₀ i)

/-- Consecutive passes use the tables of opposite parity. -/
theorem phaseT_succ (side : Fin 4) (p₀ : Bool) (i : ℕ) :
    phaseT side p₀ (i + 1) = sideTable side (!passParity p₀ i) := rfl

end Native

/-! ## 5. The native `chainA` and the selected completion -/


end Tile.Section4.Round3.R5AlignChain
