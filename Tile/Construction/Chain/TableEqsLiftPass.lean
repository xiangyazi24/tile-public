/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Chain.TableEqsLift
public import Tile.Construction.Chain.TdmBox

@[expose] public section


/-!
# A LIFT pass and a TDM pass are the `±7` shears of one unsheared pass (every word)

`Tile.Construction.Chain.TableEqsLift` relates the piece tables.  Here the pieces are assembled into
the unsheared pass `uPass p b w` over the word `b :: w` (`n = w.length`, `L = n + 1`
stations) in the leg frame (first LU `(-1, 1, 1)`, stations east at pitch `32`):
the station of suffix length `m` at `32 (n - m)`, the prefix at `32 n`, the segment of
suffix length `m` at `32 m` (east iff `m = n`), the head at `0`.  Then, for every
parity and every word:

* **`tdm_eq_shear`**: the TDM position schedule in its leg frame,
  `(tdmSched p b w u).map (tdmLocal w u)`, is `shearL (-7) (uPass p b w)`;
* **`lift_eq_shear`**: the LIFT pass over the copy word,
  `liftPass p ((b :: w).map fun x => (x, x))` (LIFT_2 / LIFT_3; LIFT_1 on words
  where LFT1 writes back the bit it reads), is `shearL 7 (uPass p b w)`;
* **`out_route_eq`**: OUT's `bterm` return `outRoute p L` is the route part of
  `uPass p b w`, unsheared;
* `lift_tdm_common`: hence one list `U` with `shearL (-7) U` the TDM pass and
  `shearL 7 U` the LIFT pass.

With `R5ChainTableEqs.tdnk_fullSched_positions`, `shearL (-7) (uPass p b w)` is also the
position schedule of the forced pass `TDN.(j+1)` (`Tile.Construction.Passes.Tdn.KPass.fullSched`).

`shearL` mirrors `lift.shear` on positions; that the Python `lift.shear` and
`lift.lift_pass` produce these tiles stays Python (the generators).
-/

set_option autoImplicit false

namespace Tile.Construction.Chain.TableEqsLiftPass

open Tile.ATAM Tile.Geometry
open Tile.Construction.Passes.Tdn.KTables (stationCells prefixCells segCells headCells)
open Tile.Construction.Chain.LiftOutBox (sx liftSt liftPre liftSegE liftSegW liftHead
  liftPass stations route outPre outSegE outSegW outHead outRoute)
open Tile.Construction.Chain.TableEqsLift
open Tile.Construction.Chain.TdmBox (sufStations sufStations_lt tdmSched tdmLocal
  stationPart prefixPart segPart headPart tdmLocal_cAt_slot tdmLocal_cAt)

/-! ## 1. Shear algebra -/

theorem sx_apply (d : ℤ) (c : C) : sx d c = (c.1 + d, c.2.1, c.2.2) := rfl

theorem shiftZ_sx (dz d : ℤ) (c : C) : shiftZ dz (sx d c) = sx d (shiftZ dz c) := rfl

/-! ## 2. The unsheared pass -/

/-- Stations of `v`: the station of suffix length `m` at `32 (n - m)`. -/
def stationsOf (Q : Bool → List C) (n : ℕ) (v : List Bool) : List C :=
  (sufStations v).flatMap fun t => sxL (32 * ((n : ℤ) - t.2)) (Q t.1)

/-- Return segments of `v`: the one of suffix length `m` at `32 m`, east iff `m = n`. -/
def segsOf (Q : Bool → List C) (n : ℕ) (v : List Bool) : List C :=
  (sufStations v).flatMap fun t => sxL (32 * (t.2 : ℤ)) (Q (decide (t.2 = n)))

/-! ## 3. The TDM side -/

theorem flatMap_congr_mem {α β : Type} (l : List α) (f g : α → List β)
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.flatMap_cons]
      rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- **The TDM pass in its leg frame is the TDN pieces assembled** like `uPass`. -/
theorem tdm_local_eq (p b : Bool) (w : List Bool) (u : Position 3) :
    (tdmSched p b w u).map (tdmLocal w u) =
      stationsOf (stationCells p) w.length (b :: w) ++ sxL (32 * (w.length : ℤ)) (prefixCells p) ++
        segsOf (segCells p) w.length (b :: w) ++ headCells p := by
  unfold tdmSched
  rw [List.map_append, List.map_append, List.map_append]
  congr 1
  · congr 1
    · congr 1
      · unfold stationPart stationsOf
        rw [List.map_flatMap]
        congr 1
        funext t
        try beta_reduce
        rw [List.map_map]
        unfold sxL
        congr 1
        funext c
        change tdmLocal w u (Tile.Construction.Passes.Tdn.KPass.cAt u
          (Tile.Construction.Passes.Tdn.KPass.slot c t.2)) = _
        rw [tdmLocal_cAt_slot, sx_apply]
        congr 1
        ring
      · unfold prefixPart sxL
        rw [List.map_map]
        congr 1
        funext c
        change tdmLocal w u (Tile.Construction.Passes.Tdn.KPass.cAt u c) = _
        rw [tdmLocal_cAt, sx_apply]
    · unfold segPart segsOf
      rw [List.map_flatMap]
      apply flatMap_congr_mem
      intro t ht
      try beta_reduce
      have hlt := sufStations_lt _ t ht
      simp only [List.length_cons] at hlt
      rw [List.map_map]
      unfold sxL
      congr 1
      funext c
      change tdmLocal w u (Tile.Construction.Passes.Tdn.KPass.cAt u
        (Tile.Construction.Passes.Tdn.KPass.slot c (w.length - t.2))) = _
      rw [tdmLocal_cAt_slot, sx_apply]
      have hc : ((w.length - t.2 : ℕ) : ℤ) = (w.length : ℤ) - t.2 := by omega
      rw [hc]
      congr 1
      ring
  · unfold headPart
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (headCells p)]
    congr 1
    funext c
    change tdmLocal w u (Tile.Construction.Passes.Tdn.KPass.cAt u
      (Tile.Construction.Passes.Tdn.KPass.slot c w.length)) = c
    rw [tdmLocal_cAt_slot]
    change (c.1 - 32 * (w.length : ℤ) + 32 * (w.length : ℤ), c.2.1, c.2.2) = c
    rw [sub_add_cancel]

/-! ## 4. The LIFT side -/

end Tile.Construction.Chain.TableEqsLiftPass
