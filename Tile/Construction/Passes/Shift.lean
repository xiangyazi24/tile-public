/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Driver
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# Pass drivers placed at a lattice offset

`Tile.Construction.Passes.Driver.Driver` places the last station of a row at the lattice origin.
A stage made of several passes (the generations of a DELAY stage, the return
route after a pass) needs the same pass at another origin.  `Driver.offset D v`
is the driver `D` with every template, launch, exit and blocker translated
by `v` (same automaton, same pitch), and `Obligations.offset` transports the
finite obligations: translations are injective and commute with each other,
and the whole-stock route check is translation invariant
(`RouteOK.translate`).  So `pass_forced` applies verbatim to a pass at any
offset.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Driver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

theorem translate_comm (u v p : Position d) :
    Position.translate u (Position.translate v p) =
      Position.translate v (Position.translate u p) := by
  funext i
  simp only [Position.translate_apply]
  ring

theorem translateMove_comm (u v : Position d) (m : PhysicalMove d Label) :
    translateMove u (translateMove v m) = translateMove v (translateMove u m) := by
  simp [translateMove, translate_comm]

theorem translateMove_fst (v : Position d) (m : PhysicalMove d Label) :
    (translateMove v m).1 = Position.translate v m.1 := rfl

namespace Driver

variable (D : Driver d Label)

/-- **The driver `D` placed at offset `v`.** -/
def offset (v : Position d) : Driver d Label where
  State := D.State
  step := D.step
  shift := D.shift
  template := fun s b => (D.template s b).map (translateMove v)
  first := fun s b => translateMove v (D.first s b)
  exit := fun s b final => translateMove v (D.exit s b final)
  carried := fun s b final => (D.carried s b final).image (Position.translate v)
  parent := fun s b final => (D.parent s b final).image (Position.translate v)
  live := D.live

variable {D}

/-- The station origins of a translated driver are those of the driver. -/
theorem offset_origin (v : Position d) (k : ℕ) : (D.offset v).origin k = D.origin k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      show Position.translate D.shift ((D.offset v).origin k) =
          Position.translate D.shift (D.origin k)
      rw [ih]

/-- **The obligations transport to every offset.** -/
theorem Obligations.offset {S : System d Label} {index : PortIndex d Label}
    (O : D.Obligations S index) (v : Position d) : (D.offset v).Obligations S index where
  head_first := by
    intro s b
    show ((D.template s b).map (translateMove v)).head? = some (translateMove v (D.first s b))
    rw [List.head?_map, O.head_first s b]
    rfl
  nodup := by
    intro s b final hlive
    have h := (O.nodup s b final hlive).map (Position.translate_injective v)
    show (((D.template s b).map (translateMove v) ++ [translateMove v (D.exit s b final)]).map
      Prod.fst).Nodup
    simpa [List.map_map, translateMove, Function.comp_def] using h
  route := by
    intro s b final hlive
    have h := RouteOK.translate _ _ (O.route s b final hlive) v
    show RouteOK S index ((D.carried s b final).image (Position.translate v) ∪
        (D.parent s b final).image (Position.translate v))
      ((D.template s b).map (translateMove v) ++ [translateMove v (D.exit s b final)])
    rw [← Finset.image_union]
    simpa [List.map_append] using h
  exit_nonfinal := by
    intro s b b'
    show translateMove v (D.first (D.step s b) b') =
      translateMove D.shift (translateMove v (D.exit s b false))
    rw [O.exit_nonfinal s b b', translateMove_comm]
  parent_produced := by
    intro s b b' final p hp
    obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q, hq, hqp⟩ := O.parent_produced s b b' final p0 hp0
    refine ⟨translateMove v q, List.mem_map.mpr ⟨q, hq, rfl⟩, ?_⟩
    show Position.translate v p0 = Position.translate D.shift (Position.translate v q.1)
    rw [hqp, translate_comm]
  separated := by
    intro j hj s b s' b' q hq q' hq' heq
    obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
    obtain ⟨q0', hq0', rfl⟩ := List.mem_map.mp hq'
    apply O.separated j hj s b s' b' q0 hq0 q0' hq0'
    apply Position.translate_injective v
    have horigin : (D.offset v).origin j = D.origin j := offset_origin v j
    simp only [translateMove_fst, horigin] at heq
    rw [← heq, translate_comm]
  exit_separated := by
    intro j hj s b s' b' hlive q hq heq
    obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
    apply O.exit_separated j hj s b s' b' hlive q0 hq0
    apply Position.translate_injective v
    have horigin : (D.offset v).origin j = D.origin j := offset_origin v j
    simp only [translateMove_fst, horigin] at heq
    rw [translate_comm]
    exact heq

theorem offset_placed (v : Position d) (s : D.State) (b : Bool) (k : ℕ) :
    (D.offset v).placed s b k = (D.placed s b k).map (translateMove v) := by
  show ((D.template s b).map (translateMove v)).map (translateMove ((D.offset v).origin k)) =
    ((D.template s b).map (translateMove (D.origin k))).map (translateMove v)
  rw [offset_origin, List.map_map, List.map_map]
  apply List.map_congr_left
  intro m _
  exact translateMove_comm _ _ _

#print axioms Obligations.offset

end Driver

end Tile.Construction.Passes.Driver
