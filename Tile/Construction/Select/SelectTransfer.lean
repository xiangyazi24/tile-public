/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.SelectTable
public import Tile.Construction.Select.Transfer

@[expose] public section


/-!
# Moving the SELECT checks to a sibling table

The SELECT symbol, end and header checks (`Tile.Construction.Select.SelectTable`) read the
machine table only through table runs from the codes, the reset keys and the
live keys, so two tables that agree outside a set `R` of states
(`Data.TablesAgree`, `Tile.Construction.Select.Transfer`) pass the same checks on a code
table whose codes, and start, lie outside `R`.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

namespace Data

namespace TablesAgree

variable {R : List ℕ} {D E : Data}

/-- **The SELECT symbol check of a code table outside `R` is the same in both tables.** -/
theorem selStepCheckB_eq (h : TablesAgree R D E) {ct : SelCode}
    (hc : ct.all (fun x => !R.contains x.2) = true) :
    D.selStepCheckB ct = E.selStepCheckB ct := by
  unfold Data.selStepCheckB
  refine all_congr_mem fun x hx => ?_
  unfold Data.selRowB
  rw [h.tableScan_fun (out_of_all hc hx)]

/-- **The SELECT end check of a code table outside `R` is the same in both tables.** -/
theorem selEndCheckB_eq (h : TablesAgree R D E) {ct : SelCode}
    (hc : ct.all (fun x => !R.contains x.2) = true) (kAlign : ℕ) :
    D.selEndCheckB ct kAlign = E.selEndCheckB ct kAlign := by
  unfold Data.selEndCheckB
  refine all_congr_mem fun x hx => ?_
  try dsimp only
  rw [h.tableScan_fun (out_of_all hc hx), h.keyOf_eq, h.live]

/-- **The SELECT header check from a start outside `R` is the same in both tables.** -/
theorem selHeaderCheckB_eq (h : TablesAgree R D E) (ct : SelCode) {start : ℕ}
    (hs : R.contains start = false) :
    D.selHeaderCheckB ct start = E.selHeaderCheckB ct start := by
  unfold Data.selHeaderCheckB
  rw [h.pick hs]

theorem selStepCheckB (h : TablesAgree R D E) {ct : SelCode}
    (hc : ct.all (fun x => !R.contains x.2) = true)
    (hD : D.selStepCheckB ct = true) : E.selStepCheckB ct = true :=
  (h.selStepCheckB_eq hc).symm.trans hD

theorem selEndCheckB (h : TablesAgree R D E) {ct : SelCode} {kAlign : ℕ}
    (hc : ct.all (fun x => !R.contains x.2) = true)
    (hD : D.selEndCheckB ct kAlign = true) : E.selEndCheckB ct kAlign = true :=
  (h.selEndCheckB_eq hc kAlign).symm.trans hD

theorem selHeaderCheckB (h : TablesAgree R D E) {ct : SelCode} {start : ℕ}
    (hs : R.contains start = false)
    (hD : D.selHeaderCheckB ct start = true) : E.selHeaderCheckB ct start = true :=
  (h.selHeaderCheckB_eq ct hs).symm.trans hD

end TablesAgree

end Data

end Tile.Construction.Select.Select

#print axioms Tile.Construction.Select.Select.Data.TablesAgree.selStepCheckB
#print axioms Tile.Construction.Select.Select.Data.TablesAgree.selEndCheckB
#print axioms Tile.Construction.Select.Select.Data.TablesAgree.selHeaderCheckB
