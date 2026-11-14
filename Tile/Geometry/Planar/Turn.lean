/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.Grid
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-!
# Planar turns: incoming heading, signed outgoing order, sign transport

Plan §7.2 row `Geometry/Planar/Turn` and §7.10 row `Geometry/Planar/Turn` (contract:
*explicit incoming edge, nonbacktracking alternatives*).  Consumers: the positional part
of ORD1 (MW17 Def. 2.7, right priority), P9.cmp and EC.  Paper source: MW17 Def. 2.6
(turns relative to the clockwise order), F r01 §3.9 ORD1, P r06 (turn signature:
incoming direction and the nonbacktracking outgoing directions), P r07 C2.5 / C1.4, and
D r07 (each trie node has one fixed child order).

Mathematics.  A planar direction is one of `east`, `west`, `north`, `south`.  The heading
of an explicit incoming edge `u → x` (grid-adjacent) is the unique direction `h` with
`x = u + h`.  At `x` the three *nonbacktracking* outgoing directions are those different
from `h.opposite` (the step back to `u`); they are exactly the left turn, straight on, and
the right turn of `h`, in the clockwise order of MW17 Def. 2.6.  For a sign `ε` the signed
outgoing order ranks them

* `ε = positive` (right priority): left `0` < straight `1` < right `2`;
* `ε = negative` (left priority): right `0` < straight `1` < left `2`;

and `signedOutgoingOrder ε h a b` says that `a` and `b` are both nonbacktracking and that
`b` is strictly more `ε`-priority than `a`.  On the three alternatives it is a strict total
order, and changing the sign reverses it.

Sign transport.  A coordinate-axis reflection (`x ↦ -x` for axis `0`, `y ↦ -y` for axis
`1`) maps grid edges to grid edges and headings to reflected headings, and it exchanges
left and right turns; therefore it carries the `ε` order to the `-ε` order
(`signTransport_turn`).  This is a statement about positions only; a typed-system
transport additionally transforms ports, physics, inventory and seed (VIS4 contract).

## Exported declarations (plan §7.10 row `Geometry/Planar/Turn`)

* `Tile.Geometry.Planar.incomingHeading` — heading of an explicit incoming edge
  (§7.10 `incomingHeading`; ORD1 positional), with
  `Tile.Geometry.Planar.incomingHeading_spec`, `Tile.Geometry.Planar.incomingHeading_eq_iff`,
  `Tile.Geometry.Planar.translate_ne_predecessor_iff` (nonbacktracking = not back to the
  predecessor).
* `Tile.Geometry.Planar.signedOutgoingOrder` — the signed order of the nonbacktracking
  alternatives (§7.10 `signedOutgoingOrder`; ORD1 positional, P9.cmp, EC), with
  `Tile.Geometry.Planar.signedOutgoingOrder_irrefl`,
  `Tile.Geometry.Planar.signedOutgoingOrder_asymm`,
  `Tile.Geometry.Planar.signedOutgoingOrder_trans`,
  `Tile.Geometry.Planar.signedOutgoingOrder_trichotomous`,
  `Tile.Geometry.Planar.signedOutgoingOrder_opposite_sign`,
  `Tile.Geometry.Planar.signedOutgoingOrder_strictTotal` (bundled strict total order).
* `Tile.Geometry.Planar.outgoingTurnOrder` — the same order read on an explicit incoming
  edge `u → x` and two outgoing edges `x → y`, `x → z`
  (`Tile.Geometry.Planar.outgoingTurnOrder_iff`).
* `Tile.Geometry.Planar.signTransport_turn` — reflection carries the `ε` order to the
  `-ε` order and headings to reflected headings (§7.10 `signTransport_turn`; VIS4 for
  turns), with `Tile.Geometry.Planar.reflectPosition`,
  `Tile.Geometry.Planar.reflectDirection`, `Tile.Geometry.Planar.reflectPosition_step`,
  `Tile.Geometry.Planar.reflectPosition_translate`,
  `Tile.Geometry.Planar.adjacent_reflect`, `Tile.Geometry.Planar.adjacent_reflect_iff`,
  `Tile.Geometry.Planar.incomingHeading_reflect`,
  `Tile.Geometry.Planar.turnLeft_reflect`, `Tile.Geometry.Planar.turnRight_reflect`,
  `Tile.Geometry.Planar.signedRank_reflect`.
* Supporting definitions: `Tile.Geometry.Planar.east`, `west`, `north`, `south`,
  `direction_cases`, `turnLeft`, `turnRight`, `signedRank`, `nonbacktracking_iff`,
  `signedRank_lt_three`, `signedRank_inj`.
* Non-vacuity: `Tile.Geometry.Planar.example_turn_east` (an explicit east incoming edge
  with left, straight and right continuations, ordered for `ε = positive`) and
  `Tile.Geometry.Planar.example_signTransport` (its mirror image under `x ↦ -x`).
-/

namespace Tile
namespace Geometry
namespace Planar

/-! ### Planar directions and quarter turns -/

/-- `+x`. -/
def east : Direction 2 := ⟨0, .positive⟩
/-- `-x`. -/
def west : Direction 2 := ⟨0, .negative⟩
/-- `+y`. -/
def north : Direction 2 := ⟨1, .positive⟩
/-- `-y`. -/
def south : Direction 2 := ⟨1, .negative⟩

theorem direction_cases (e : Direction 2) : e = east ∨ e = west ∨ e = north ∨ e = south := by
  obtain ⟨a, s⟩ := e
  fin_cases a <;> cases s <;> simp [east, west, north, south]

/-- The counterclockwise quarter turn: `east ↦ north ↦ west ↦ south ↦ east`. -/
def turnLeft (e : Direction 2) : Direction 2 :=
  if e.axis = 0 then ⟨1, e.sign⟩ else ⟨0, e.sign.opposite⟩

/-- The clockwise quarter turn: `east ↦ south ↦ west ↦ north ↦ east`. -/
def turnRight (e : Direction 2) : Direction 2 :=
  if e.axis = 0 then ⟨1, e.sign.opposite⟩ else ⟨0, e.sign⟩

theorem turnLeft_east : turnLeft east = north := by decide
theorem turnLeft_north : turnLeft north = west := by decide
theorem turnLeft_west : turnLeft west = south := by decide
theorem turnLeft_south : turnLeft south = east := by decide
theorem turnRight_east : turnRight east = south := by decide
theorem turnRight_north : turnRight north = east := by decide
theorem turnRight_west : turnRight west = north := by decide
theorem turnRight_south : turnRight south = west := by decide

/-- The four outgoing directions at a vertex entered with heading `h`: left, straight,
right and back are pairwise distinct and exhaust `Direction 2`. -/
theorem turn_cases (h e : Direction 2) :
    e = turnLeft h ∨ e = h ∨ e = turnRight h ∨ e = h.opposite := by
  rcases direction_cases h with rfl | rfl | rfl | rfl <;>
    rcases direction_cases e with rfl | rfl | rfl | rfl <;> decide

theorem turnLeft_ne_self (h : Direction 2) : turnLeft h ≠ h := by
  rcases direction_cases h with rfl | rfl | rfl | rfl <;> decide

theorem turnRight_ne_self (h : Direction 2) : turnRight h ≠ h := by
  rcases direction_cases h with rfl | rfl | rfl | rfl <;> decide

theorem turnLeft_ne_turnRight (h : Direction 2) : turnLeft h ≠ turnRight h := by
  rcases direction_cases h with rfl | rfl | rfl | rfl <;> decide

theorem turnLeft_ne_opposite (h : Direction 2) : turnLeft h ≠ h.opposite := by
  rcases direction_cases h with rfl | rfl | rfl | rfl <;> decide

theorem turnRight_ne_opposite (h : Direction 2) : turnRight h ≠ h.opposite := by
  rcases direction_cases h with rfl | rfl | rfl | rfl <;> decide

/-- The nonbacktracking alternatives after heading `h` are exactly left, straight, right. -/
theorem nonbacktracking_iff (h e : Direction 2) :
    e ≠ h.opposite ↔ e = turnLeft h ∨ e = h ∨ e = turnRight h := by
  constructor
  · intro he
    rcases turn_cases h e with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
    · exact absurd h1 he
  · rintro (he | he | he) <;> rw [he]
    · exact turnLeft_ne_opposite h
    · exact (Direction.opposite_ne_self h).symm
    · exact turnRight_ne_opposite h

/-! ### The signed outgoing order -/

/-- Rank of the outgoing direction `e` after heading `h`, for the sign `ε`: for
`ε = positive` (right priority) left `0`, straight `1`, right `2`; for `ε = negative`
(left priority) right `0`, straight `1`, left `2`; backtracking `3` in both cases. -/
def signedRank : AxisSign → Direction 2 → Direction 2 → ℕ
  | .positive, h, e =>
      if e = turnLeft h then 0 else if e = h then 1 else if e = turnRight h then 2 else 3
  | .negative, h, e =>
      if e = turnRight h then 0 else if e = h then 1 else if e = turnLeft h then 2 else 3

/-- **Signed outgoing order** (plan §7.10 `signedOutgoingOrder`).  For the heading `h` of
the incoming edge, `signedOutgoingOrder ε h a b` holds when `a` and `b` are nonbacktracking
outgoing directions and `b` is strictly more `ε`-priority than `a` (for `ε = positive`:
`b` lies clockwise after `a`, i.e. turns further right, MW17 Def. 2.6/2.7). -/
def signedOutgoingOrder (ε : AxisSign) (h a b : Direction 2) : Prop :=
  a ≠ h.opposite ∧ b ≠ h.opposite ∧ signedRank ε h a < signedRank ε h b

instance (ε : AxisSign) (h a b : Direction 2) : Decidable (signedOutgoingOrder ε h a b) := by
  unfold signedOutgoingOrder; infer_instance

/-- The rank of each alternative, as a closed formula: `signedRank ε h e` is the
position of `e` in the `ε`-order (left/straight/right for `positive`, mirrored for
`negative`). -/
theorem signedRank_turnLeft (h : Direction 2) :
    signedRank .positive h (turnLeft h) = 0 ∧ signedRank .negative h (turnLeft h) = 2 := by
  simp [signedRank, turnLeft_ne_turnRight, (turnLeft_ne_self h)]

theorem signedRank_self (h : Direction 2) :
    signedRank .positive h h = 1 ∧ signedRank .negative h h = 1 := by
  simp [signedRank, (turnLeft_ne_self h).symm, (turnRight_ne_self h).symm]

theorem signedRank_turnRight (h : Direction 2) :
    signedRank .positive h (turnRight h) = 2 ∧ signedRank .negative h (turnRight h) = 0 := by
  simp [signedRank, (turnLeft_ne_turnRight h).symm, turnRight_ne_self]

/-- Every nonbacktracking alternative has rank below three, and changing the sign maps
rank `r` to `2 - r`. -/
theorem signedRank_spec (ε : AxisSign) {h e : Direction 2} (he : e ≠ h.opposite) :
    signedRank ε h e < 3 ∧ signedRank ε.opposite h e = 2 - signedRank ε h e := by
  obtain ⟨l1, l2⟩ := signedRank_turnLeft h
  obtain ⟨s1, s2⟩ := signedRank_self h
  obtain ⟨r1, r2⟩ := signedRank_turnRight h
  rcases (nonbacktracking_iff h e).mp he with he' | he' | he' <;> rw [he'] <;> cases ε <;>
    refine ⟨?_, ?_⟩ <;> simp [AxisSign.opposite, l1, l2, s1, s2, r1, r2]

theorem signedRank_lt_three (ε : AxisSign) {h e : Direction 2} (he : e ≠ h.opposite) :
    signedRank ε h e < 3 :=
  (signedRank_spec ε he).1

/-- The rank separates the three nonbacktracking alternatives. -/
theorem signedRank_inj (ε : AxisSign) {h a b : Direction 2} (ha : a ≠ h.opposite)
    (hb : b ≠ h.opposite) (hab : signedRank ε h a = signedRank ε h b) : a = b := by
  have key : ∀ e, e ≠ h.opposite → signedRank .positive h e = 0 ∧ e = turnLeft h ∨
      signedRank .positive h e = 1 ∧ e = h ∨ signedRank .positive h e = 2 ∧ e = turnRight h := by
    intro e he
    rcases (nonbacktracking_iff h e).mp he with he' | he' | he' <;> rw [he']
    · exact Or.inl ⟨(signedRank_turnLeft h).1, rfl⟩
    · exact Or.inr (Or.inl ⟨(signedRank_self h).1, rfl⟩)
    · exact Or.inr (Or.inr ⟨(signedRank_turnRight h).1, rfl⟩)
  have hpos : signedRank .positive h a = signedRank .positive h b := by
    cases ε
    · have h1 := (signedRank_spec .negative ha).2
      have h2 := (signedRank_spec .negative hb).2
      have h3 := (signedRank_spec .negative ha).1
      have h4 := (signedRank_spec .negative hb).1
      simp only [AxisSign.opposite] at h1 h2
      omega
    · exact hab
  rcases key a ha with ⟨ra, rfl⟩ | ⟨ra, rfl⟩ | ⟨ra, rfl⟩ <;>
    rcases key b hb with ⟨rb, hb'⟩ | ⟨rb, hb'⟩ | ⟨rb, hb'⟩ <;>
    first | exact hb'.symm | omega

theorem signedOutgoingOrder_irrefl (ε : AxisSign) (h a : Direction 2) :
    ¬signedOutgoingOrder ε h a a := fun hh => lt_irrefl _ hh.2.2

theorem signedOutgoingOrder_asymm {ε : AxisSign} {h a b : Direction 2}
    (hab : signedOutgoingOrder ε h a b) : ¬signedOutgoingOrder ε h b a :=
  fun hba => lt_asymm hab.2.2 hba.2.2

theorem signedOutgoingOrder_trans {ε : AxisSign} {h a b c : Direction 2}
    (hab : signedOutgoingOrder ε h a b) (hbc : signedOutgoingOrder ε h b c) :
    signedOutgoingOrder ε h a c :=
  ⟨hab.1, hbc.2.1, lt_trans hab.2.2 hbc.2.2⟩

theorem signedOutgoingOrder_trichotomous (ε : AxisSign) {h a b : Direction 2}
    (ha : a ≠ h.opposite) (hb : b ≠ h.opposite) (hab : a ≠ b) :
    signedOutgoingOrder ε h a b ∨ signedOutgoingOrder ε h b a := by
  rcases lt_trichotomy (signedRank ε h a) (signedRank ε h b) with hlt | heq | hgt
  · exact Or.inl ⟨ha, hb, hlt⟩
  · exact absurd (signedRank_inj ε ha hb heq) hab
  · exact Or.inr ⟨hb, ha, hgt⟩

/-- Changing the sign reverses the order of the three alternatives. -/
theorem signedOutgoingOrder_opposite_sign (ε : AxisSign) (h a b : Direction 2) :
    signedOutgoingOrder ε.opposite h a b ↔ signedOutgoingOrder ε h b a := by
  unfold signedOutgoingOrder
  constructor
  · rintro ⟨ha, hb, hlt⟩
    have := signedRank_spec ε ha
    have := signedRank_spec ε hb
    exact ⟨hb, ha, by omega⟩
  · rintro ⟨hb, ha, hlt⟩
    have := signedRank_spec ε ha
    have := signedRank_spec ε hb
    exact ⟨ha, hb, by omega⟩

/-- **The signed outgoing order is a strict total order on the nonbacktracking
alternatives** (irreflexive, transitive, trichotomous on `{e | e ≠ h.opposite}`). -/
theorem signedOutgoingOrder_strictTotal (ε : AxisSign) (h : Direction 2) :
    (∀ a, ¬signedOutgoingOrder ε h a a) ∧
      (∀ a b c, signedOutgoingOrder ε h a b → signedOutgoingOrder ε h b c →
        signedOutgoingOrder ε h a c) ∧
      (∀ a b, a ≠ h.opposite → b ≠ h.opposite → a ≠ b →
        signedOutgoingOrder ε h a b ∨ signedOutgoingOrder ε h b a) :=
  ⟨signedOutgoingOrder_irrefl ε h, fun _ _ _ => signedOutgoingOrder_trans,
    fun _ _ ha hb hab => signedOutgoingOrder_trichotomous ε ha hb hab⟩

/-! ### Heading of an explicit incoming edge -/

/-- **Incoming heading** (plan §7.10 `incomingHeading`): the direction of the explicit
grid edge `u → x`, i.e. the unique `h` with `x = u + h.step`. -/
noncomputable def incomingHeading {d : ℕ} {u x : Position d} (hux : Adjacent u x) :
    Direction d :=
  Classical.choose hux

theorem incomingHeading_spec {d : ℕ} {u x : Position d} (hux : Adjacent u x) :
    x = Position.translate (incomingHeading hux).step u :=
  Classical.choose_spec hux

theorem incomingHeading_eq_iff {d : ℕ} {u x : Position d} (hux : Adjacent u x)
    (e : Direction d) : incomingHeading hux = e ↔ x = Position.translate e.step u := by
  constructor
  · rintro rfl; exact incomingHeading_spec hux
  · intro he; exact Adjacent.direction_unique (incomingHeading_spec hux) he

/-- Stepping back along the heading's opposite returns to the predecessor. -/
theorem translate_opposite_incomingHeading {d : ℕ} {u x : Position d} (hux : Adjacent u x) :
    Position.translate (incomingHeading hux).opposite.step x = u := by
  have hs := incomingHeading_spec hux
  generalize incomingHeading hux = e at hs ⊢
  subst hs
  rw [Direction.step_opposite, Position.translate_neg]

/-- **Nonbacktracking = not back to the predecessor.**  After the explicit edge `u → x`,
the step from `x` in direction `e` avoids `u` exactly when `e` is not the opposite of the
incoming heading. -/
theorem translate_ne_predecessor_iff {d : ℕ} {u x : Position d} (hux : Adjacent u x)
    (e : Direction d) :
    Position.translate e.step x ≠ u ↔ e ≠ (incomingHeading hux).opposite := by
  rw [not_iff_not]
  constructor
  · intro he
    apply Direction.step_injective
    have h2 := translate_opposite_incomingHeading hux
    exact add_right_cancel (he.trans h2.symm)
  · rintro rfl; exact translate_opposite_incomingHeading hux

/-- The signed order read on an explicit incoming edge `u → x` and two outgoing edges
`x → y`, `x → z`: `z` is strictly more `ε`-priority than `y`. -/
def outgoingTurnOrder (ε : AxisSign) {u x y z : Position 2} (hux : Adjacent u x)
    (hxy : Adjacent x y) (hxz : Adjacent x z) : Prop :=
  signedOutgoingOrder ε (incomingHeading hux) (incomingHeading hxy) (incomingHeading hxz)

/-- Unfolded form: both continuations avoid the predecessor and the ranks compare. -/
theorem outgoingTurnOrder_iff (ε : AxisSign) {u x y z : Position 2} (hux : Adjacent u x)
    (hxy : Adjacent x y) (hxz : Adjacent x z) :
    outgoingTurnOrder ε hux hxy hxz ↔
      y ≠ u ∧ z ≠ u ∧
        signedRank ε (incomingHeading hux) (incomingHeading hxy) <
          signedRank ε (incomingHeading hux) (incomingHeading hxz) := by
  unfold outgoingTurnOrder signedOutgoingOrder
  have hy := translate_ne_predecessor_iff hux (incomingHeading hxy)
  have hz := translate_ne_predecessor_iff hux (incomingHeading hxz)
  rw [← incomingHeading_spec hxy] at hy
  rw [← incomingHeading_spec hxz] at hz
  rw [hy, hz]

/-! ### Coordinate-axis reflections (sign transport) -/

/-- Reflection of a planar position in the coordinate axis `i` (`i = 0`: `x ↦ -x`;
`i = 1`: `y ↦ -y`). -/
def reflectPosition (i : Fin 2) (p : Position 2) : Position 2 :=
  fun j => if j = i then -p j else p j

/-- Reflection of a planar direction in the coordinate axis `i`. -/
def reflectDirection (i : Fin 2) (e : Direction 2) : Direction 2 :=
  if e.axis = i then e.opposite else e

@[simp] theorem reflectPosition_reflectPosition (i : Fin 2) (p : Position 2) :
    reflectPosition i (reflectPosition i p) = p := by
  funext j; unfold reflectPosition; split_ifs <;> simp

@[simp] theorem reflectDirection_reflectDirection (i : Fin 2) (e : Direction 2) :
    reflectDirection i (reflectDirection i e) = e := by
  unfold reflectDirection; split_ifs <;> simp_all

theorem reflectDirection_injective (i : Fin 2) : Function.Injective (reflectDirection i) := by
  intro a b h
  simpa using congrArg (reflectDirection i) h

theorem reflectPosition_injective (i : Fin 2) : Function.Injective (reflectPosition i) := by
  intro a b h
  simpa using congrArg (reflectPosition i) h

/-- Reflection of a unit displacement is the displacement of the reflected direction. -/
theorem reflectPosition_step (i : Fin 2) (e : Direction 2) :
    reflectPosition i e.step = (reflectDirection i e).step := by
  obtain ⟨a, s⟩ := e
  funext j
  fin_cases i <;> fin_cases a <;> cases s <;> fin_cases j <;>
    simp [reflectPosition, reflectDirection, Direction.step, Direction.opposite,
      AxisSign.opposite, AxisSign.coefficient, Pi.single_apply]

theorem reflectPosition_translate (i : Fin 2) (v p : Position 2) :
    reflectPosition i (Position.translate v p) =
      Position.translate (reflectPosition i v) (reflectPosition i p) := by
  funext j
  simp only [reflectPosition, Position.translate_apply]
  split_ifs <;> omega

theorem adjacent_reflect (i : Fin 2) {p q : Position 2} (h : Adjacent p q) :
    Adjacent (reflectPosition i p) (reflectPosition i q) := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨reflectDirection i e, by rw [reflectPosition_translate, reflectPosition_step]⟩

/-- **Incidence transport.** Reflection preserves and reflects grid adjacency. -/
theorem adjacent_reflect_iff (i : Fin 2) {p q : Position 2} :
    Adjacent (reflectPosition i p) (reflectPosition i q) ↔ Adjacent p q :=
  ⟨fun h => by simpa using adjacent_reflect i h, fun h => adjacent_reflect i h⟩

/-- The heading of a reflected edge is the reflected heading. -/
theorem incomingHeading_reflect (i : Fin 2) {u x : Position 2} (hux : Adjacent u x) :
    incomingHeading (adjacent_reflect i hux) = reflectDirection i (incomingHeading hux) := by
  rw [incomingHeading_eq_iff, ← reflectPosition_step, ← reflectPosition_translate,
    ← incomingHeading_spec hux]

/-- Reflection exchanges left and right turns. -/
theorem turnLeft_reflect (i : Fin 2) (h : Direction 2) :
    turnLeft (reflectDirection i h) = reflectDirection i (turnRight h) := by
  fin_cases i <;> rcases direction_cases h with rfl | rfl | rfl | rfl <;> decide

theorem turnRight_reflect (i : Fin 2) (h : Direction 2) :
    turnRight (reflectDirection i h) = reflectDirection i (turnLeft h) := by
  fin_cases i <;> rcases direction_cases h with rfl | rfl | rfl | rfl <;> decide

theorem reflectDirection_opposite (i : Fin 2) (h : Direction 2) :
    reflectDirection i h.opposite = (reflectDirection i h).opposite := by
  fin_cases i <;> rcases direction_cases h with rfl | rfl | rfl | rfl <;> decide

/-- Reflection carries the `ε` rank to the `-ε` rank. -/
theorem signedRank_reflect (i : Fin 2) (ε : AxisSign) (h e : Direction 2) :
    signedRank ε.opposite (reflectDirection i h) (reflectDirection i e) = signedRank ε h e := by
  have inj := reflectDirection_injective i
  cases ε <;>
    simp only [signedRank, AxisSign.opposite, turnLeft_reflect, turnRight_reflect, inj.eq_iff]

/-- **Sign transport of turns** (plan §7.10 `signTransport_turn`).  Under the reflection
in the axis `i`, an explicit edge `u → x` goes to an edge whose heading is the reflected
heading, nonbacktracking is preserved, and the `ε` order of the alternatives becomes the
`-ε` order of the reflected alternatives: left and right are exchanged. -/
theorem signTransport_turn (i : Fin 2) (ε : AxisSign) {u x : Position 2}
    (hux : Adjacent u x) (a b : Direction 2) :
    incomingHeading (adjacent_reflect i hux) = reflectDirection i (incomingHeading hux) ∧
      (reflectDirection i a ≠ (incomingHeading (adjacent_reflect i hux)).opposite ↔
        a ≠ (incomingHeading hux).opposite) ∧
      (signedOutgoingOrder ε.opposite (incomingHeading (adjacent_reflect i hux))
          (reflectDirection i a) (reflectDirection i b) ↔
        signedOutgoingOrder ε (incomingHeading hux) a b) := by
  have inj := reflectDirection_injective i
  refine ⟨incomingHeading_reflect i hux, ?_, ?_⟩
  · rw [incomingHeading_reflect, ← reflectDirection_opposite, inj.ne_iff]
  · rw [incomingHeading_reflect]
    unfold signedOutgoingOrder
    rw [← reflectDirection_opposite, inj.ne_iff, inj.ne_iff, signedRank_reflect,
      signedRank_reflect]

/-! ### Non-vacuity -/

/-- The explicit east edge `(0,0) → (1,0)`. -/
theorem example_adjacent_east : Adjacent (![0, 0] : Position 2) ![1, 0] :=
  ⟨east, by
    funext j
    fin_cases j <;> simp [east, Direction.step, AxisSign.coefficient, Position.translate,
      Pi.single_apply]⟩

/-- **Non-vacuity of the turn order.**  On the explicit incoming east edge
`(0,0) → (1,0)`, the three nonbacktracking alternatives are north (left), east (straight)
and south (right), and for `ε = positive` (right priority) they are ordered
north < east < south; west (back to `(0,0)`) is excluded. -/
theorem example_turn_east :
    incomingHeading example_adjacent_east = east ∧
      signedOutgoingOrder .positive east north east ∧
      signedOutgoingOrder .positive east east south ∧
      ¬signedOutgoingOrder .positive east west south := by
  refine ⟨?_, by decide, by decide, by decide⟩
  rw [incomingHeading_eq_iff]
  funext j
  fin_cases j <;> simp [east, Direction.step, AxisSign.coefficient, Position.translate,
    Pi.single_apply]

/-- **Non-vacuity of sign transport.**  Reflecting `x ↦ -x`, the east edge becomes a west
edge, and the right-priority order north < south becomes the left-priority order
north < south on the west heading (left of west is south, right of west is north). -/
theorem example_signTransport :
    incomingHeading (adjacent_reflect 0 example_adjacent_east) = west ∧
      signedOutgoingOrder .negative west (reflectDirection 0 north)
        (reflectDirection 0 south) := by
  have h := signTransport_turn 0 .positive example_adjacent_east north south
  rw [example_turn_east.1] at h
  have e1 : reflectDirection 0 east = west := by decide
  refine ⟨h.1.trans e1, ?_⟩
  have h3 := h.2.2
  rw [h.1, e1] at h3
  exact h3.mpr (by decide)

end Planar
end Geometry
end Tile
