/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverFollow
public import Tile.Section4.Round3.Q6serGen.StockOK
public import Tile.Section4.Round3.Q6serStationSides
public import Tile.Section4.Round3.Q6serOrder
public import Tile.Section4.Round3.Q6serWord
import all Tile.Section4.Round3.Q6serGen.Templates

@[expose] public section


/-!
# The Q6SER restoration pass as a pass driver

R4 §6.3 (PFX = Q6SER, P5): after the last TDN pass the delivered word is read
once more by the R1 pass `Q6SER`, one station per bit at pitch 32 and generation
`+17`, driven by the 447-state causal bit reader `Q6SER`
(`probe6_serializer_prefix.drv_build`, emitted as `Q6serGen.qdelta`).  The pass
restores every working counter digit from its pristine digit (`a := b`), clears
the marks, and in its tail stations stores every bit a second time on the Q6
row 14 cells below (the double stores); the unique trigger station carries the
534-cell BACKWRITE detour.  A completed row ends at the first tile of the
working reset, `(31, 2, 0)` from the last station.

This module packages the driver and its route-free geometry and ordered
separation facts over the pinned Q6SER / PROBE6 overlay stock. The full
`FollowObligations` and forced-pass result remain available from
`PassDriverQ6serCertificate`, which imports the generated route certificates.
Here `q6serNodupObligations` suffices for distinct station positions, and
`q6ser_writes` identifies the working and probe cells from geometry alone.

The separation argument is ordered (`PassDriverFollow`): the detour of the
trigger station meets the double stores of a tail station up to three pitches
*earlier*, which no row realises, since the trigger state is unreachable from
every tail state (`qpost`).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverQ6ser

-- Definitions over the Q6ser reader templates (proof data, noncomputable).
noncomputable section

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.PassDriver Tile.Section4.Round3.Q6serGen
open Tile.Section4.Round3.Q6serWord (qrun)

/-! ## The driver -/

/-- The physical tile of a stock row. -/
def tileOf (i : Nat) : PhysicalTile 3 Label := stock.tileAt (N := labelCount) i

/-- The physical station route read in state `s` with bit `b`. -/
def localMoves (s : QState) (b : Bool) : List (PhysicalMove 3 Label) :=
  (qtemplate s b).map (stock.decode (N := labelCount))

/-- The LU tile entered in state `s`. -/
def luTile (s : QState) : PhysicalTile 3 Label := tileOf (qLu s)

/-- The first tile of the working reset: the handoff of a completed row. -/
def headTile : PhysicalTile 3 Label := tileOf qHead

/-- The exit guard: at a nonfinal station the reset cell, at the final station
the next-LU cell. -/
def exitGuard (final : Bool) : Position 3 := if final then pos 31 1 1 else pos 31 2 0

/-- **The Q6SER pass** (odd generation parity), as a pass driver. -/
def q6serDriver : Driver 3 Label where
  State := QState
  step := fun s b => (qdelta s b).2
  shift := pos (-32) 0 0
  template := localMoves
  first := fun s _ => (pos (-1) 1 1, luTile s)
  exit := fun s b final =>
    if final then (pos 31 2 0, headTile) else (pos 31 1 1, luTile (qdelta s b).2)
  carried := fun _ b final => {readGuard b, exitGuard final}
  parent := fun _ _ _ => {pos (-1) 1 0}
  live := fun s b => qdone (qdelta s b).2

/-! ## Route-free station geometry -/

/-- The station geometry facts, independent of route certificates. -/
theorem stationSides_parts (s : QState) (b : Bool) :
    (qtemplate s b).head? = some (pos (-1) 1 1, qLu s) ∧
    pos 31 1 0 ∈ (qtemplate s b).map Prod.fst ∧
    ((qtemplate s b).map Prod.fst).all (qcellOK (qcls s b)) = true ∧
    ((qtemplate s b).map Prod.fst ++ [pos 31 1 1]).Nodup ∧
    (qdone (qdelta s b).2 = true →
      ((qtemplate s b).map Prod.fst ++ [pos 31 2 0]).Nodup) ∧
    (qgeom (qgeoOf s b)).length = (qidx s b).length ∧
    qwriteOK s b = true := by
  exact ⟨qhead_ok s b, qmem_ok s b, qcell_ok s b, qnodup_next s b,
    fun _ => qnodup_done s b, qlen_ok s b, qwrite_ok s b⟩

theorem localMoves_fst (s : QState) (b : Bool) :
    (localMoves s b).map Prod.fst = (qtemplate s b).map Prod.fst := by
  simp [localMoves, Stock.decode, Function.comp_def]

theorem cell_of_mem (s : QState) (b : Bool) (q : PhysicalMove 3 Label)
    (hq : q ∈ localMoves s b) : qcellOK (qcls s b) q.1 = true := by
  have hall := (stationSides_parts s b).2.2.1
  have hmem : q.1 ∈ (qtemplate s b).map Prod.fst := by
    rw [← localMoves_fst]
    exact List.mem_map.mpr ⟨q, hq, rfl⟩
  exact List.all_eq_true.mp hall q.1 hmem

/-! ## Ordered separation

A cell at or above the working row (`z ≥ 0`) lies in the slab `-1 ≤ x ≤ 31`
with the two faces of `PassDriver.Extent`; below it (`z < 0`) a cell has
`x ≤ 27`, has `x ≥ -4` unless its station is the trigger, and never belongs to
an ordinary station.  Hence a cell of a station shifted `j ≥ 1` pitches west
can meet a cell of a later station only below the working row, where the
later station must be the trigger and the earlier one a tail or trigger
station; the order facts exclude that pair. -/

theorem pos_apply0 (x y z : ℤ) : pos x y z 0 = x := rfl
theorem pos_apply1 (x y z : ℤ) : pos x y z 1 = y := rfl
theorem pos_apply2 (x y z : ℤ) : pos x y z 2 = z := rfl

theorem pos_ext (p : Position 3) (x y z : ℤ) (h0 : p 0 = x) (h1 : p 1 = y) (h2 : p 2 = z) :
    p = pos x y z := by
  funext a
  fin_cases a
  · exact h0
  · exact h1
  · exact h2

/-- The coordinates of a station cell shifted `j` pitches west. -/
theorem shifted_apply (j : ℕ) (p : Position 3) :
    (Position.translate (q6serDriver.origin j) p) 0 = p 0 - 32 * j ∧
    (Position.translate (q6serDriver.origin j) p) 1 = p 1 ∧
    (Position.translate (q6serDriver.origin j) p) 2 = p 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Position.translate_apply, Driver.origin_apply] <;>
    simp [q6serDriver, pos] <;> ring

/-- **The geometric core.** -/
theorem cells_apart (j : ℕ) (hj : 1 ≤ j) (c c' : Nat) (p p' : Position 3)
    (hp : qcellOK c p = true) (hp' : qcellOK c' p' = true) (hord : c ≠ 0 → c' ≠ 2) :
    Position.translate (q6serDriver.origin j) p ≠ p' := by
  intro heq
  obtain ⟨e0, e1, e2⟩ := shifted_apply j p
  rw [heq] at e0 e1 e2
  simp only [qcellOK, decide_eq_true_eq] at hp hp'
  obtain ⟨hpA, hpB⟩ := hp
  obtain ⟨hpA', hpB'⟩ := hp'
  have hj' : (1 : ℤ) ≤ j := by exact_mod_cast hj
  rcases le_or_gt 0 (p 2) with hz | hz
  · obtain ⟨hlo, hhi, hlf, hhf⟩ := hpA hz
    obtain ⟨hlo', hhi', hlf', hhf'⟩ := hpA' (by omega)
    -- only j = 1 with p on the east face and p' on the west face
    have hx' : p' 0 = -1 := by omega
    have hx : p 0 = 31 := by omega
    obtain ⟨hz', hne'⟩ := hlf' hx'
    rcases hhf hx with hfork | h6
    · apply hne'
      apply pos_ext
      · exact hx'
      · rw [e1, hfork]; rfl
      · rw [e2, hfork]; rfl
    · omega
  · obtain ⟨hx27, hT, hA⟩ := hpB hz
    obtain ⟨hx27', hT', hA'⟩ := hpB' (by omega)
    have h4 := hT' (hord hA)
    omega

/-- The order relation of the Q6SER stations: after a station whose successor
state cannot reach the trigger, no later state can. -/
def q6serFollows (s : QState) (b : Bool) (t : QState) : Prop :=
  qpost (qdelta s b).2 = true → qpost t = true

theorem order_parts (s : QState) (b : Bool) :
    (qpost s = true → qpost (qdelta s b).2 = true) ∧
    (qcls s b ≠ 0 → qpost (qdelta s b).2 = true) ∧
    (qcls s b = 2 → qpost s = false) := by
  have h := qorderOK_all s b
  unfold qorderOK at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro hp; rcases h1 with h | h
    · rw [hp] at h; exact absurd h (by decide)
    · exact h
  · intro hc; rcases h2 with h | h
    · exact h
    · exact absurd h hc
  · intro hc; rcases h3 with h | h
    · exact absurd hc h
    · exact h

set_option backward.isDefEq.respectTransparency false in
/-- The Q6SER distinctness obligations use only station geometry and order. -/
def q6serNodupObligations : q6serDriver.NodupObligations where
  follows := q6serFollows
  follows_step := by
    intro s b h; exact h
  follows_closed := by
    intro s b t b' h hpost
    exact (order_parts t b').1 (h hpost)
  nodup := by
    intro s b final hlive
    change ((localMoves s b ++ [q6serDriver.exit s b final]).map Prod.fst).Nodup
    rw [List.map_append, localMoves_fst]
    cases final with
    | false => exact (stationSides_parts s b).2.2.2.1
    | true => exact (stationSides_parts s b).2.2.2.2.1 (hlive rfl)
  separated := by
    intro j hj s b s' b' hfol q hq q' hq'
    apply cells_apart j hj (qcls s b) (qcls s' b') q.1 q'.1
      (cell_of_mem s b q hq) (cell_of_mem s' b' q' hq')
    intro hc h2
    have hpost := hfol ((order_parts s b).2.1 hc)
    rw [(order_parts s' b').2.2 h2] at hpost
    exact absurd hpost (by decide)

/-! ## The pass theorem -/

set_option backward.isDefEq.respectTransparency false in
theorem lastStation_step :
    ∀ (w : List Bool) (s : QState) (b : Bool),
      (qdelta (q6serDriver.lastStation s b w).1 (q6serDriver.lastStation s b w).2).2 =
        (qrun s (b :: w)).2 := by
  intro w
  induction w with
  | nil => intro s b; rfl
  | cons b' w ih =>
      intro s b
      rw [Driver.lastStation_cons]
      exact ih _ _

/-! ## What a station writes -/

/-- **A station writes its output bit.**  The station read in state `s` with
bit `b` occupies the next generation's cell of the written bit `(qdelta s b).1`
(the working row) and not the cell of the other bit; a tail station also
occupies the probe-row cell (14 below) of the written bit and not the other
one. -/
theorem q6ser_writes (s : QState) (b : Bool) :
    nextReadGuard (qdelta s b).1 ∈ (localMoves s b).map Prod.fst ∧
    nextReadGuard (!(qdelta s b).1) ∉ (localMoves s b).map Prod.fst ∧
    (qcls s b = 1 →
      probeStore (qdelta s b).1 ∈ (localMoves s b).map Prod.fst ∧
      probeStore (!(qdelta s b).1) ∉ (localMoves s b).map Prod.fst) := by
  have hw := (stationSides_parts s b).2.2.2.2.2.2
  have hlen := (stationSides_parts s b).2.2.2.2.2.1
  have hgeom : (localMoves s b).map Prod.fst = qgeom (qgeoOf s b) := by
    rw [localMoves_fst]
    unfold qtemplate
    rw [List.map_fst_zip (le_of_eq hlen)]
  rw [hgeom]
  unfold qwriteOK at hw
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨h1, h2⟩, h3⟩ := hw
  refine ⟨h1, h2, ?_⟩
  intro hc
  rcases h3 with h | h
  · exact absurd hc h
  · exact h

#print axioms stationSides_parts
#print axioms q6serNodupObligations
#print axioms q6ser_writes

end

end Tile.Section4.Round3.PassDriverQ6ser
