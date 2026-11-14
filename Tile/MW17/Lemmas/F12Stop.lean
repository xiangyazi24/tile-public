/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.F11Pump
import Tile.MW17.Lemmas.F9PUFinite
set_option autoImplicit false
set_option relaxedAutoImplicit false


namespace MW17.PumpStop

open Tile Tile.ATAM MW17 MW17.Pump
open Tile.Geometry

variable {Label : Type*} [DecidableEq Label]

/-- Interactions are invariant under simultaneous translation. -/
theorem interacts_translate {S : System 2 Label} {a b : PTile Label}
    (v : MW17.Pos) (h : Interacts S a b) :
    Interacts S (trT v a) (trT v b) := by
  obtain ⟨e, he, hb⟩ := h
  refine ⟨e, ?_, ?_⟩
  · funext k
    have hk := congrFun he k
    simp only [Position.translate_apply] at hk ⊢
    simp only [trT, Pi.add_apply] at *
    omega
  · exact hb

/-- Every type occurring in the pumped word belongs to the inventory. -/
theorem pump_inventory {S : System 2 Label} {P : List (PTile Label)}
    {i j : ℕ} (hij : i < j) (hj : j + 1 < P.length)
    (hinv : ∀ a ∈ P, a.2 ∈ S.tileSet) (t : ℕ) :
    (pumpW P i j t).2 ∈ S.tileSet := by
  by_cases ht : t ≤ j
  · rw [pumpW_of_le P hij ht]
    have htP : t < P.length := by omega
    apply hinv
    have hm : P[t] ∈ P := List.getElem_mem htP
    simpa [tl, htP] using hm
  · have hd : 0 < j - i := by omega
    have hr : (t - i - 1) % (j - i) < j - i :=
      Nat.mod_lt _ hd
    have hb : i + 1 + (t - i - 1) % (j - i) < P.length := by
      omega
    have hm :
        tl P (i + 1 + (t - i - 1) % (j - i)) ∈ P := by
      have hx : P[i + 1 + (t - i - 1) % (j - i)] ∈ P :=
        List.getElem_mem hb
      simpa [tl, hb] using hx
    have htInv := hinv _ hm
    unfold pumpW
    rw [if_neg (by omega)]
    simpa [trT] using htInv

/-- The first tile past the seam has the position of P_{j+1}. -/
theorem pump_succ_pos {P : List (PTile Label)} {s : Side} {i j : ℕ}
    (hij : i < j) (hi : OutputDir P i s.dir)
    (hj' : OutputDir P j s.dir) :
    (pumpW P i j (j + 1)).1 = ps P (j + 1) := by
  have he : (pumpW P i j (j + 1)).1 = ps P (i + 1) + delta P i j := by
    rw [show j + 1 = (i + 1) + (j - i) by omega, pumpW_period P hij (by omega),
      pumpW_of_le P hij (by omega)]
    rfl
  rw [he]
  have hi' := hi.2
  have hj'' := hj'.2
  funext k
  have hik := congrFun hi' k
  have hjk := congrFun hj'' k
  simp only [Position.translate_apply] at hik hjk
  simp only [delta, Pi.add_apply, Pi.sub_apply]
  omega

end MW17.PumpStop
