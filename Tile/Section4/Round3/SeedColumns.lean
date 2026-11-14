/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.FiniteSeedCertificate
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# Column-periodic seeds: stability for every word from finitely many checks

The P13 seed (R4 A.5 with ruling X-7; Python source of truth
`.tilecc/rebuild/tables/design-round4/A/seed_periodic.py`) for a target word
`w = b₀ … b_{L-1}` is the residue of one z-level `DRP` identity pass over `w`
(stations, keyed return route, gate), a seed-private root under the first
launch tile, the source-row anchors (read blockers, inter-station guards, cap,
head guard), and a seed-private tree (`SEEDC`, its frame, a spine at `z = -2`
with drops to the anchors).  Every cell of that seed belongs to one *column*
`i < L`, and the cells of column `i`, read in the column's own coordinates
(origin `o + (32 i, 0, 0)`), depend only on the column's *variant*: the bit
`bᵢ`, whether `i = 0`, and whether `i = L - 1`.  So the whole seed is eight
finite templates laid side by side.

This module proves, for an arbitrary family of eight templates, that
finitely many Boolean checks on the templates (`checksB`) imply, **for every
nonempty word**:

* the cell positions of the manifest are pairwise distinct
  (`seedManifest_position_nodup`, hence `ValueConsistent`);
* the positive-bond graph of the materialised seed is connected
  (`seedManifest_bindingConnected`), hence `Stable 1`
  (`seedManifest_stable`) and `IsAssembly`;
* the seed uses only the template tiles (`seedManifest_usesOnly`),
  and so it is the seed of a genuine temperature-one `System` (`seedSystem`).

## The checks

* *separation*: each template has distinct coordinates, `x ≤ 32` everywhere
  and `-1 ≤ x` except in the first column, and a non-last template never
  meets a non-first template shifted one pitch east.  Columns two or more
  pitches apart are disjoint by the `x`-extent alone.
* *reachability certificate*: every entry is in class `A` (anchored at the
  root cell `(-1, 1, rootZ T)` of column `0`; `rootZ T = 0` for the DRP seed, `7` for
  the TDN_12 seed) or class `B` (anchored at the gate
  cell `(-1, 18, 0)` of column `0`), and names a parent direction: the parent
  is an earlier entry of the same template and class, or (flag `prev`) a
  same-class cell of **every** possible previous column template, or the entry
  is its class's anchor in the first column.  The glue across the parent face
  is checked equal and nonblank (all glues have strength one).
* *bridge*: every last template has a class-`B` cell bonded to a class-`A`
  cell, which joins the two anchors.

Reachability then follows by induction on the column index with an inner
induction along the template's certificate order; the previous column is
always a column already treated.  This is why the certificate may only look
west: the keyed return route of the DRP pass runs east to west, so it is
anchored at its western end (the gate) and joined to the stations only at the
last column (the bridge).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.SeedColumns

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSeed

/-! ## Physical encoding -/

/-- Glue labels are natural numbers (the generated `labelName` lists the
Python glue string of each). -/
abbrev Label := ℕ

/-- A physical tile over the natural-number labels. -/
abbrev PTile := TileType 3 (GluePort Label)

/-- Every glue has strength one (temperature-one R1/DRP/SEED stock). -/
def physics : GluePhysics Label where
  strength := fun _ => 1

/-- Face code `0` is the blank face, `n + 1` carries label `n`. -/
def decodePort : ℕ → GluePort Label
  | 0 => none
  | n + 1 => some n

/-- A lattice point. -/
def pos (x y z : ℤ) : Position 3 := ![x, y, z]

/-- The six directions in the order `xm, xp, ym, yp, zm, zp`. -/
def dirOf : ℕ → Direction 3
  | 0 => ⟨0, .negative⟩
  | 1 => ⟨0, .positive⟩
  | 2 => ⟨1, .negative⟩
  | 3 => ⟨1, .positive⟩
  | 4 => ⟨2, .negative⟩
  | _ => ⟨2, .positive⟩

/-- The index of a direction in the order of `dirOf`. -/
def dirIndex (q : Direction 3) : ℕ :=
  2 * q.axis.val + match q.sign with
    | .negative => 0
    | .positive => 1

/-- The index of the opposite direction. -/
def opp : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2
  | 4 => 5
  | _ => 4

/-- Unit displacement of direction `k`, by coordinate. -/
def dx : ℕ → ℤ
  | 0 => -1
  | 1 => 1
  | _ => 0

/-- Unit displacement of direction `k`, `y` coordinate. -/
def dy : ℕ → ℤ
  | 2 => -1
  | 3 => 1
  | _ => 0

/-- Unit displacement of direction `k`, `z` coordinate. -/
def dz : ℕ → ℤ
  | 4 => -1
  | 5 => 1
  | _ => 0

/-- One cell of a column template: its column coordinates, its six face codes
(`xm, xp, ym, yp, zm, zp`), its class (`route = true` for class `B`), and its
parent certificate (direction index `pd`, `6` for a class anchor; `prev` when
the parent lies in the previous column). -/
structure Entry where
  x : ℤ
  y : ℤ
  z : ℤ
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  c5 : ℕ
  route : Bool
  pd : ℕ
  prev : Bool
  deriving DecidableEq, Repr

/-- The face code of an entry in direction index `k`. -/
def Entry.code (e : Entry) : ℕ → ℕ
  | 0 => e.c0
  | 1 => e.c1
  | 2 => e.c2
  | 3 => e.c3
  | 4 => e.c4
  | _ => e.c5

/-- The physical tile of an entry. -/
def Entry.tile (e : Entry) : PTile := fun q => decodePort (e.code (dirIndex q))

theorem dirIndex_dirOf {k : ℕ} (hk : k < 6) : dirIndex (dirOf k) = k := by
  interval_cases k <;> rfl

theorem opposite_dirOf {k : ℕ} (hk : k < 6) : (dirOf k).opposite = dirOf (opp k) := by
  interval_cases k <;> rfl

theorem opp_lt {k : ℕ} (hk : k < 6) : opp k < 6 := by
  interval_cases k <;> decide

theorem step_dirOf {k : ℕ} (hk : k < 6) : (dirOf k).step = pos (dx k) (dy k) (dz k) := by
  interval_cases k <;> funext a <;> fin_cases a <;> rfl

/-- Equal nonblank face codes across direction `k` give a positive bond. -/
theorem bond_pos {e e' : Entry} {k : ℕ} (hk : k < 6) (hne : e.code k ≠ 0)
    (heq : e.code k = e'.code (opp k)) :
    0 < bondStrength physics.interactionLaw e.tile e'.tile (dirOf k) := by
  obtain ⟨n, hn⟩ : ∃ n, e.code k = n + 1 := ⟨e.code k - 1, by omega⟩
  have h1 : e.tile (dirOf k) = some n := by
    simp only [Entry.tile, dirIndex_dirOf hk, hn, decodePort]
  have h2 : e'.tile (dirOf k).opposite = some n := by
    simp only [Entry.tile, opposite_dirOf hk, dirIndex_dirOf (opp_lt hk), ← heq, hn,
      decodePort]
  unfold bondStrength
  rw [h1, h2]
  simp [GluePhysics.interactionLaw, GluePhysics.bond, physics]

/-! ## Columns and the manifest -/

/-- The absolute position of a template entry of column `i`: the column
origin is `o + (32 i, 0, 0)`. -/
def cellPos (o : Position 3) (i : ℕ) (e : Entry) : Position 3 :=
  o + pos (32 * (i : ℤ) + e.x) e.y e.z

theorem pos_eq_iff {a b c a' b' c' : ℤ} :
    pos a b c = pos a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  constructor
  · intro h
    exact ⟨by simpa [pos] using congrFun h 0, by simpa [pos] using congrFun h 1,
      by simpa [pos] using congrFun h 2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem cellPos_eq_iff {o : Position 3} {i j : ℕ} {e e' : Entry} :
    cellPos o i e = cellPos o j e' ↔
      32 * (i : ℤ) + e.x = 32 * (j : ℤ) + e'.x ∧ e.y = e'.y ∧ e.z = e'.z := by
  unfold cellPos
  rw [add_right_inj, pos_eq_iff]

/-- Moving from a cell across direction `k` lands on the cell whose column
coordinates differ by the unit displacement. -/
theorem translate_step_cellPos {o : Position 3} {i j : ℕ} {e e' : Entry} {k : ℕ}
    (hk : k < 6)
    (hx : 32 * (j : ℤ) + e'.x = 32 * (i : ℤ) + e.x + dx k)
    (hy : e'.y = e.y + dy k) (hz : e'.z = e.z + dz k) :
    Position.translate (dirOf k).step (cellPos o i e) = cellPos o j e' := by
  rw [step_dirOf hk]
  funext a
  fin_cases a <;> simp [Position.translate, cellPos, pos] <;> linarith

/-- A family of column templates, indexed by bit, first, last. -/
abbrev Templates := Bool → Bool → Bool → List Entry

/-- The template of column `i` of the word `w`. -/
def colTemplate (T : Templates) (w : List Bool) (i : ℕ) : List Entry :=
  T (w.getD i false) (i == 0) (i + 1 == w.length)

/-- A template entry of column `i` as a manifest cell. -/
def colCell (o : Position 3) (i : ℕ) (e : Entry) : SeedCell 3 Label :=
  ⟨cellPos o i e, e.tile⟩

/-- The cells of column `i`. -/
def column (T : Templates) (o : Position 3) (w : List Bool) (i : ℕ) :
    Manifest 3 Label :=
  (colTemplate T w i).map (colCell o i)

/-- **The seed manifest of a word**: its columns side by side. -/
def seedManifest (T : Templates) (o : Position 3) (w : List Bool) : Manifest 3 Label :=
  (List.range w.length).flatMap (column T o w)

theorem mem_seedManifest {T : Templates} {o : Position 3} {w : List Bool}
    {c : SeedCell 3 Label} :
    c ∈ seedManifest T o w ↔ ∃ i < w.length, ∃ e ∈ colTemplate T w i, c = colCell o i e := by
  simp only [seedManifest, column, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨i, hi, e, he, rfl⟩
    exact ⟨i, hi, e, he, rfl⟩
  · rintro ⟨i, hi, e, he, rfl⟩
    exact ⟨i, hi, e, he, rfl⟩

/-! ## The finite checks -/

/-- Two entries share their column coordinates. -/
def sameCoord (e e' : Entry) : Bool := e.x == e'.x && e.y == e'.y && e.z == e'.z

/-- Distinct column coordinates within a template. -/
def nodupB : List Entry → Bool
  | [] => true
  | e :: rest => rest.all (fun e' => !sameCoord e e') && nodupB rest

/-- `e'` is the neighbour of `e` across direction `k` when `e'`'s column is
`s / 32` pitches west, and the abutting codes are one nonblank glue. -/
def linkB (e e' : Entry) (k : ℕ) (s : ℤ) : Bool :=
  decide (k < 6) && e'.x == e.x + dx k + s && e'.y == e.y + dy k && e'.z == e.z + dz k &&
    e.code k != 0 && e.code k == e'.code (opp k)

/-- The height of the class-`A` anchor (the root) of a template family: the `z` of the
first class-`A` anchor entry of the template `(false, true, false)`, else `0`.  It is `0`
for the DRP seed (root `(-1, 1, 0)`) and `7` for the TDN_12 seed (root `(-1, 1, 7)`, the
pass read at `z = 7`, gate at `z = 0`). -/
def rootZ (T : Templates) : ℤ :=
  match (T false true false).find? (fun e => !e.route && e.pd == 6) with
  | some e => e.z
  | none => 0

/-- The class anchors in column `0` coordinates: the root `(-1, 1, rootZ T)` for
class `A`, the gate `(-1, 18, 0)` for class `B`. -/
def anchorB (T : Templates) (e : Entry) : Bool :=
  if e.route then e.x == -1 && e.y == 18 && e.z == 0 else e.x == -1 && e.y == 1 && e.z == rootZ T

/-- A parent in every possible previous column (any bit, first or not, never
last). -/
def prevOK (T : Templates) (e : Entry) : Bool :=
  [false, true].all fun b => [false, true].all fun f =>
    (T b f false).any fun e' => e'.route == e.route && linkB e e' e.pd 32

/-- The parent certificate of one entry, given the entries before it. -/
def parentB (T : Templates) (first : Bool) (pre : List Entry) (e : Entry) : Bool :=
  if e.pd < 6 then
    if e.prev then !first && prevOK T e
    else pre.any fun e' => e'.route == e.route && linkB e e' e.pd 0
  else first && anchorB T e

/-- The certificate walk over a template in its listed order. -/
def walkB (T : Templates) (first : Bool) : List Entry → List Entry → Bool
  | _, [] => true
  | pre, e :: rest => parentB T first pre e && walkB T first (e :: pre) rest

/-- A class-`B` cell bonded to a class-`A` cell of the same template. -/
def bridgeB (tm : List Entry) : Bool :=
  tm.any fun eB => eB.route && tm.any fun eA =>
    !eA.route && (List.range 6).any fun k => linkB eB eA k 0

/-- A non-last template (west) and a non-first template (east, one pitch on)
share no cell. -/
def adjB (tm tm' : List Entry) : Bool :=
  (tm.filter fun e => decide (31 ≤ e.x)).all fun e =>
    (tm'.filter fun e' => decide (e'.x ≤ 0)).all fun e' =>
      !(e.x == e'.x + 32 && e.y == e'.y && e.z == e'.z)

/-- A Boolean statement for both values of a Boolean. -/
def allBool (p : Bool → Bool) : Bool := [false, true].all p

theorem allBool_iff (p : Bool → Bool) : allBool p = true ↔ ∀ b, p b = true := by
  constructor
  · intro h b
    simp only [allBool, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
    cases b
    · exact h.1
    · exact h.2
  · intro h
    simp [allBool, h]

/-- The per-template obligations. -/
def templateB (T : Templates) (b f l : Bool) : Bool :=
  nodupB (T b f l) && walkB T f [] (T b f l) &&
    (T b f l).all (fun e => decide (e.x ≤ 32)) &&
    (f || (T b f l).all (fun e => decide (-1 ≤ e.x))) &&
    (!l || bridgeB (T b f l)) && !(T b f l).isEmpty

/-- **All finite obligations of a template family.** -/
def checksB (T : Templates) : Bool :=
  (allBool fun b => allBool fun f => allBool fun l => templateB T b f l) &&
    (allBool fun b => allBool fun f => allBool fun b' => allBool fun l' =>
      adjB (T b f false) (T b' false l'))

/-! ## Unpacking the checks -/

section Checks

variable {T : Templates} (hT : checksB T = true)
include hT

theorem checks_template (b f l : Bool) : templateB T b f l = true := by
  have h := (Bool.and_eq_true_iff.mp hT).1
  exact (allBool_iff _).mp ((allBool_iff _).mp ((allBool_iff _).mp h b) f) l

theorem checks_adj (b f b' l' : Bool) : adjB (T b f false) (T b' false l') = true := by
  have h := (Bool.and_eq_true_iff.mp hT).2
  exact (allBool_iff _).mp ((allBool_iff _).mp ((allBool_iff _).mp
    ((allBool_iff _).mp h b) f) b') l'

theorem checks_nodup (b f l : Bool) : nodupB (T b f l) = true := by
  have h := checks_template hT b f l
  simp only [templateB, Bool.and_eq_true] at h
  exact h.1.1.1.1.1

theorem checks_walk (b f l : Bool) : walkB T f [] (T b f l) = true := by
  have h := checks_template hT b f l
  simp only [templateB, Bool.and_eq_true] at h
  exact h.1.1.1.1.2

theorem checks_hi (b f l : Bool) : ∀ e ∈ T b f l, e.x ≤ 32 := by
  have h := checks_template hT b f l
  simp only [templateB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.2

theorem checks_lo (b l : Bool) : ∀ e ∈ T b false l, -1 ≤ e.x := by
  have h := checks_template hT b false l
  simp only [templateB, Bool.and_eq_true, Bool.false_or, List.all_eq_true,
    decide_eq_true_eq] at h
  exact h.1.1.2

theorem checks_bridge (b f : Bool) : bridgeB (T b f true) = true := by
  have h := checks_template hT b f true
  simp only [templateB, Bool.and_eq_true, Bool.not_true, Bool.false_or] at h
  exact h.1.2

theorem checks_nonempty (b f l : Bool) : T b f l ≠ [] := by
  intro hnil
  have h := checks_template hT b f l
  rw [templateB, hnil] at h
  simp at h

end Checks

theorem linkB_iff {e e' : Entry} {k : ℕ} {s : ℤ} :
    linkB e e' k s = true ↔
      k < 6 ∧ e'.x = e.x + dx k + s ∧ e'.y = e.y + dy k ∧ e'.z = e.z + dz k ∧
        e.code k ≠ 0 ∧ e.code k = e'.code (opp k) := by
  simp only [linkB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq]
  tauto

theorem sameCoord_false {e e' : Entry} (h : (!sameCoord e e') = true) :
    ¬(e.x = e'.x ∧ e.y = e'.y ∧ e.z = e'.z) := by
  rintro ⟨hx, hy, hz⟩
  simp [sameCoord, hx, hy, hz] at h

theorem nodupB_map (o : Position 3) (i : ℕ) :
    ∀ l : List Entry, nodupB l = true → (l.map (cellPos o i)).Nodup
  | [], _ => List.nodup_nil
  | e :: rest, h => by
      simp only [nodupB, Bool.and_eq_true, List.all_eq_true] at h
      refine List.nodup_cons.mpr ⟨?_, nodupB_map o i rest h.2⟩
      intro hmem
      obtain ⟨e', he', heq⟩ := List.mem_map.mp hmem
      obtain ⟨hx, hy, hz⟩ := cellPos_eq_iff.mp heq
      exact sameCoord_false (h.1 e' he') ⟨by omega, hy.symm, hz.symm⟩

/-! ## Distinct positions for every word -/

section Separation

variable {T : Templates} (hT : checksB T = true) (o : Position 3)
include hT

theorem colTemplate_hi (w : List Bool) (i : ℕ) : ∀ e ∈ colTemplate T w i, e.x ≤ 32 :=
  checks_hi hT _ _ _

theorem colTemplate_lo (w : List Bool) {i : ℕ} (hi : i ≠ 0) :
    ∀ e ∈ colTemplate T w i, -1 ≤ e.x := by
  have h0 : (i == 0) = false := by simpa using hi
  unfold colTemplate
  rw [h0]
  exact checks_lo hT _ _

/-- Columns `i < j` share no cell. -/
theorem columns_disjoint (w : List Bool) {i j : ℕ} (hij : i < j) (hj : j < w.length)
    {e e' : Entry} (he : e ∈ colTemplate T w i) (he' : e' ∈ colTemplate T w j) :
    cellPos o i e ≠ cellPos o j e' := by
  intro heq
  obtain ⟨hx, hy, hz⟩ := cellPos_eq_iff.mp heq
  have hhi := colTemplate_hi hT w i e he
  have hlo := colTemplate_lo hT w (by omega : j ≠ 0) e' he'
  have hj1 : j = i + 1 := by omega
  subst hj1
  have hlast : (i + 1 == w.length) = false := by simpa using (by omega : i + 1 ≠ w.length)
  have hfirst : (i + 1 == 0) = false := by simp
  unfold colTemplate at he he'
  rw [hlast] at he
  rw [hfirst] at he'
  have hadj := checks_adj hT (w.getD i false) (i == 0) (w.getD (i + 1) false)
    (i + 1 + 1 == w.length)
  simp only [adjB, List.all_eq_true, List.mem_filter, decide_eq_true_eq] at hadj
  have hx' : e.x = e'.x + 32 := by push_cast at hx; omega
  have := hadj e ⟨he, by omega⟩ e' ⟨he', by omega⟩
  simp [hx', hy, hz] at this

/-- **Distinct positions.** For every word the manifest names every position
at most once. -/
theorem seedManifest_position_nodup (w : List Bool) :
    ((seedManifest T o w).map SeedCell.position).Nodup := by
  have hmap : (seedManifest T o w).map SeedCell.position =
      (List.range w.length).flatMap fun i => (colTemplate T w i).map (cellPos o i) := by
    simp only [seedManifest, column, List.map_flatMap, List.map_map]
    rfl
  rw [hmap, List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · unfold colTemplate
    exact nodupB_map o i _ (checks_nodup hT _ _ _)
  · refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := w.length))
    intro i j hi hj hij
    simp only [Function.onFun]
    intro p hp hp'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    obtain ⟨e', he', heq⟩ := List.mem_map.mp hp'
    exact columns_disjoint hT o w hij (List.mem_range.mp hj) he he' heq.symm

theorem seedManifest_valueConsistent (w : List Bool) :
    (seedManifest T o w).ValueConsistent :=
  Manifest.valueConsistent_of_position_nodup (seedManifest_position_nodup hT o w)

theorem raw_cellPos (w : List Bool) {i : ℕ} (hi : i < w.length) {e : Entry}
    (he : e ∈ colTemplate T w i) :
    (seedManifest T o w).raw (cellPos o i e) = some e.tile :=
  Manifest.raw_apply_of_mem_of_position_nodup (cell := colCell o i e)
    (mem_seedManifest.mpr ⟨i, hi, e, he, rfl⟩) (seedManifest_position_nodup hT o w)

end Separation

/-! ## Reachability for every word -/

section Reach

variable {T : Templates} (hT : checksB T = true) (o : Position 3) (w : List Bool)

/-- The support-restricted positive-bond relation of the seed. -/
def edge (T : Templates) (o : Position 3) (w : List Bool) : Position 3 → Position 3 → Prop :=
  RestrictedEdge (Bonded physics.interactionLaw (seedManifest T o w).raw)
    (seedManifest T o w).raw.support

theorem edge_symm {T : Templates} {o : Position 3} {w : List Bool} {p q : Position 3}
    (h : edge T o w p q) : edge T o w q p :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- The anchor of a class, in absolute coordinates. -/
def anchor (T : Templates) (o : Position 3) (route : Bool) : Position 3 :=
  if route then cellPos o 0 ⟨-1, 18, 0, 0, 0, 0, 0, 0, 0, true, 6, false⟩
  else cellPos o 0 ⟨-1, 1, rootZ T, 0, 0, 0, 0, 0, 0, false, 6, false⟩

include hT

/-- A checked link between two placed template entries is an edge of the
positive-bond graph (from the parent to the child). -/
theorem edge_of_link {i j : ℕ} (hi : i < w.length) (hj : j < w.length)
    {e e' : Entry} (he : e ∈ colTemplate T w i) (he' : e' ∈ colTemplate T w j)
    {k : ℕ} {s : ℤ} (hlink : linkB e e' k s = true) (hs : 32 * (j : ℤ) + s = 32 * i) :
    edge T o w (cellPos o j e') (cellPos o i e) := by
  obtain ⟨hk, hx, hy, hz, hne, hcode⟩ := linkB_iff.mp hlink
  have hraw := raw_cellPos hT o w hi he
  have hraw' := raw_cellPos hT o w hj he'
  have hstep : Position.translate (dirOf k).step (cellPos o i e) = cellPos o j e' :=
    translate_step_cellPos hk (by rw [hx]; linarith) hy hz
  have hbond : Bonded physics.interactionLaw (seedManifest T o w).raw
      (cellPos o i e) (cellPos o j e') := by
    refine ⟨Face.based (cellPos o i e) (dirOf k), rfl, hstep, ?_⟩
    unfold PositiveBond faceStrength
    simp only [Face.based_cell, Face.based_neighbor, Face.based_direction, hstep, hraw,
      hraw']
    exact bond_pos hk hne hcode
  refine ⟨?_, ?_, hbond.symm⟩
  · simp [Configuration.support, hraw']
  · simp [Configuration.support, hraw]

/-- The certificate walk of column `i`, given that every cell of the previous
column reaches its class anchor. -/
theorem walk_reach {i : ℕ} (hi : i < w.length)
    (hprev : 0 < i → ∀ e' ∈ colTemplate T w (i - 1),
      Relation.ReflTransGen (edge T o w) (anchor T o e'.route) (cellPos o (i - 1) e')) :
    ∀ (pre rest : List Entry), walkB T (i == 0) pre rest = true →
      (∀ e ∈ pre, e ∈ colTemplate T w i ∧
        Relation.ReflTransGen (edge T o w) (anchor T o e.route) (cellPos o i e)) →
      (∀ e ∈ rest, e ∈ colTemplate T w i) →
      ∀ e ∈ rest, Relation.ReflTransGen (edge T o w) (anchor T o e.route) (cellPos o i e) := by
  intro pre rest
  induction rest generalizing pre with
  | nil => intro _ _ _ e he; simp at he
  | cons e rest ih =>
      intro hwalk hpre hmem
      simp only [walkB, Bool.and_eq_true] at hwalk
      have he : e ∈ colTemplate T w i := hmem e List.mem_cons_self
      have hreach : Relation.ReflTransGen (edge T o w) (anchor T o e.route) (cellPos o i e) := by
        have hpar := hwalk.1
        unfold parentB at hpar
        split_ifs at hpar with hpd hprevFlag
        · -- parent in the previous column
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hpar
          have hi0 : 0 < i := Nat.pos_of_ne_zero hpar.1
          have hok := hpar.2
          simp only [prevOK, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
            List.any_eq_true, beq_iff_eq] at hok
          have hsel : ∃ e' ∈ colTemplate T w (i - 1), e'.route = e.route ∧
              linkB e e' e.pd 32 = true := by
            have hlast : (i - 1 + 1 == w.length) = false := by
              simpa using (by omega : i - 1 + 1 ≠ w.length)
            unfold colTemplate
            rw [hlast]
            rcases hok with ⟨⟨h00, h01⟩, h10, h11⟩
            cases w.getD (i - 1) false <;> cases (i - 1 == 0) <;> assumption
          obtain ⟨e', he', hroute, hlink⟩ := hsel
          have hedge := edge_of_link hT o w hi (by omega) he he' hlink
            (by omega)
          rw [← hroute]
          exact (hprev hi0 e' he').tail hedge
        · -- parent earlier in the same column
          simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hpar
          obtain ⟨e', he'pre, hroute, hlink⟩ := hpar
          obtain ⟨he', hreach'⟩ := hpre e' he'pre
          have hedge := edge_of_link hT o w hi hi he he' hlink (by ring)
          rw [← hroute]
          exact hreach'.tail hedge
        · -- the class anchor itself
          simp only [Bool.and_eq_true, beq_iff_eq] at hpar
          obtain ⟨hi0, hanc⟩ := hpar
          subst hi0
          have hpos : cellPos o 0 e = anchor T o e.route := by
            unfold anchorB at hanc
            unfold anchor
            cases hr : e.route
            · simp only [hr, Bool.false_eq_true, ↓reduceIte, Int.reduceNeg, Bool.and_eq_true,
                beq_iff_eq] at hanc ⊢
              rw [cellPos_eq_iff]; dsimp only; omega
            · simp only [hr, ↓reduceIte, Int.reduceNeg, Bool.and_eq_true, beq_iff_eq] at hanc ⊢
              rw [cellPos_eq_iff]; dsimp only; omega
          rw [hpos]
      refine List.forall_mem_cons.mpr ⟨hreach, ?_⟩
      exact ih (e :: pre) hwalk.2
        (List.forall_mem_cons.mpr ⟨⟨he, hreach⟩, hpre⟩)
        (fun x hx => hmem x (List.mem_cons_of_mem _ hx))

/-- Every cell of every column reaches its class anchor. -/
theorem column_reach : ∀ i, i < w.length → ∀ e ∈ colTemplate T w i,
    Relation.ReflTransGen (edge T o w) (anchor T o e.route) (cellPos o i e) := by
  intro i
  induction i with
  | zero =>
      intro hi
      apply walk_reach hT o w hi (fun h => absurd h (lt_irrefl 0)) [] _ _ (by simp)
        (fun _ h => h)
      exact checks_walk hT _ _ _
  | succ i ih =>
      intro hi
      apply walk_reach hT o w hi (fun _ => by simpa using ih (by omega)) [] _ _ (by simp)
        (fun _ h => h)
      exact checks_walk hT _ _ _

/-- The two class anchors are joined through the bridge of the last column. -/
theorem anchors_joined (hw : w ≠ []) :
    Relation.ReflTransGen (edge T o w) (anchor T o false) (anchor T o true) := by
  have hL : 0 < w.length := List.length_pos_iff.mpr hw
  set i := w.length - 1 with hi_def
  have hi : i < w.length := by omega
  have hlast : (i + 1 == w.length) = true := by simp; omega
  have hbr := checks_bridge hT (w.getD i false) (i == 0)
  simp only [bridgeB, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hbr
  obtain ⟨eB, heB, hB, eA, heA, hA, k, _, hlink⟩ := hbr
  have heB' : eB ∈ colTemplate T w i := by unfold colTemplate; rw [hlast]; exact heB
  have heA' : eA ∈ colTemplate T w i := by unfold colTemplate; rw [hlast]; exact heA
  have hedge := edge_of_link hT o w hi hi heB' heA' hlink (by ring)
  have hA' := column_reach hT o w i hi eA heA'
  have hB' := column_reach hT o w i hi eB heB'
  rw [hA] at hA'
  rw [hB] at hB'
  have hback := Geometry.reflTransGen_symm_of_symm (fun _ _ h => edge_symm h) hB'
  exact (hA'.tail hedge).trans hback

theorem reach_root (hw : w ≠ []) {i : ℕ} (hi : i < w.length) {e : Entry}
    (he : e ∈ colTemplate T w i) :
    Relation.ReflTransGen (edge T o w) (anchor T o false) (cellPos o i e) := by
  have h := column_reach hT o w i hi e he
  cases hr : e.route
  · rw [hr] at h; exact h
  · rw [hr] at h; exact (anchors_joined hT o w hw).trans h

omit hT in
theorem support_cell {p : Position 3} (hp : p ∈ (seedManifest T o w).raw.support) :
    ∃ i < w.length, ∃ e ∈ colTemplate T w i, p = cellPos o i e := by
  rw [Manifest.support_raw] at hp
  simp only [Manifest.supportFinset, Finset.mem_coe, List.mem_toFinset, List.mem_map] at hp
  obtain ⟨c, hc, rfl⟩ := hp
  obtain ⟨i, hi, e, he, rfl⟩ := mem_seedManifest.mp hc
  exact ⟨i, hi, e, he, rfl⟩

/-- **Connectivity.** For every nonempty word the positive-bond graph of the
seed is connected. -/
theorem seedManifest_bindingConnected (hw : w ≠ []) :
    BindingConnected physics.interactionLaw (seedManifest T o w).raw := by
  intro p hp q hq
  obtain ⟨i, hi, e, he, rfl⟩ := support_cell o w hp
  obtain ⟨j, hj, e', he', rfl⟩ := support_cell o w hq
  have hp' := reach_root hT o w hw hi he
  have hq' := reach_root hT o w hw hj he'
  exact (Geometry.reflTransGen_symm_of_symm (fun _ _ h => edge_symm h) hp').trans hq'

/-- **Temperature-one stability** of the seed of every nonempty word. -/
theorem seedManifest_stable (hw : w ≠ []) :
    Stable 1 physics.interactionLaw (seedManifest T o w).raw :=
  stable_one_of_bindingConnected (seedManifest_bindingConnected hT o w hw)

theorem seedManifest_nonempty (hw : w ≠ []) :
    (seedManifest T o w).raw.support.Nonempty := by
  have hL : 0 < w.length := List.length_pos_iff.mpr hw
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ (checks_nonempty hT (w.getD 0 false)
    (0 == 0) (0 + 1 == w.length))
  refine ⟨cellPos o 0 e, ?_⟩
  have hraw := raw_cellPos hT o w hL (e := e) he
  simp [Configuration.support, hraw]

theorem seedManifest_isAssembly (hw : w ≠ []) : IsAssembly (seedManifest T o w).raw :=
  ⟨seedManifest_nonempty hT o w hw,
    bindingConnected_gridConnected (seedManifest_bindingConnected hT o w hw)⟩

end Reach


/-! ## Exposed faces for every word

The only nonblank face of the seed that points into an empty cell is the
gate's `zp` face, and the cell it points into (the port) is empty.  Stated
without reference to any stock: it says that whatever the stock, a tile can
only ever attach to the seed at the port, through the gate's `zp` glue. -/

/-- An entry sits at column coordinates `(x, y, z)`. -/
def atB (e : Entry) (x y z : ℤ) : Bool := e.x == x && e.y == y && e.z == z

/-- Column coordinates `(x, y, z)` of a column of variant `(f, l)` are
occupied: by the column itself, by every possible previous column, or by every
possible next column. -/
def occB (T : Templates) (f l : Bool) (tm : List Entry) (x y z : ℤ) : Bool :=
  tm.any (fun e' => atB e' x y z) ||
    (!f && allBool fun b => allBool fun f' => (T b f' false).any fun e' => atB e' (x + 32) y z) ||
    (!l && allBool fun b => allBool fun l' => (T b false l').any fun e' => atB e' (x - 32) y z)

/-- The port face: the `zp` face of the gate of the first column. -/
def portFaceB (f : Bool) (e : Entry) (k : ℕ) : Bool :=
  f && e.route && atB e (-1) 18 0 && k == 5

/-- Every nonblank face of every entry of a template is the port face or
points into an occupied cell. -/
def facesB (T : Templates) (b f l : Bool) : Bool :=
  (T b f l).all fun e => (List.range 6).all fun k =>
    e.code k == 0 || portFaceB f e k ||
      occB T f l (T b f l) (e.x + dx k) (e.y + dy k) (e.z + dz k)

/-- The gate carries label `code` on `zp` in every first template, and no
first template has a cell at the port `(-1, 18, 1)`. -/
def portB (T : Templates) (code : ℕ) : Bool :=
  allBool fun b => allBool fun l =>
    (T b true l).any (fun e => e.route && atB e (-1) 18 0 && e.c5 == code + 1) &&
      (T b true l).all (fun e => !atB e (-1) 18 1)

/-- **The exposed-face obligations of a template family.** -/
def exposedB (T : Templates) (code : ℕ) : Bool :=
  (allBool fun b => allBool fun f => allBool fun l => facesB T b f l) && portB T code

/-- The gate cell, `(-1, 18, 0)` in column `0`. -/
def gateCell (o : Position 3) : Position 3 := o + pos (-1) 18 0

/-- The port cell, `(-1, 18, 1)` in column `0`, above the gate. -/
def portCell (o : Position 3) : Position 3 := o + pos (-1) 18 1

theorem atB_iff {e : Entry} {x y z : ℤ} : atB e x y z = true ↔ e.x = x ∧ e.y = y ∧ e.z = z := by
  simp only [atB, Bool.and_eq_true, beq_iff_eq, and_assoc]

theorem cellPos_eq_pos_iff {o : Position 3} {i : ℕ} {e : Entry} {a b c : ℤ} :
    cellPos o i e = o + pos a b c ↔ 32 * (i : ℤ) + e.x = a ∧ e.y = b ∧ e.z = c := by
  unfold cellPos
  rw [add_right_inj, pos_eq_iff]

theorem dirOf_dirIndex (q : Direction 3) : dirOf (dirIndex q) = q := by
  obtain ⟨a, s⟩ := q
  fin_cases a <;> cases s <;> rfl

theorem dirIndex_lt (q : Direction 3) : dirIndex q < 6 := by
  obtain ⟨a, s⟩ := q
  fin_cases a <;> cases s <;> decide

theorem translate_step_cellPos' {o : Position 3} {i : ℕ} {e : Entry} {k : ℕ} (hk : k < 6) :
    Position.translate (dirOf k).step (cellPos o i e) =
      o + pos (32 * (i : ℤ) + (e.x + dx k)) (e.y + dy k) (e.z + dz k) := by
  rw [step_dirOf hk]
  funext a
  fin_cases a <;> simp [Position.translate, cellPos, pos] <;> ring

section Exposed

variable {T : Templates} (hT : checksB T = true) (o : Position 3) (w : List Bool)
include hT

/-- Checked occupancy is real occupancy. -/
theorem occupied_of_occB {i : ℕ} (hi : i < w.length) {x y z : ℤ}
    (hocc : occB T (i == 0) (i + 1 == w.length) (colTemplate T w i) x y z = true) :
    (seedManifest T o w).raw (o + pos (32 * (i : ℤ) + x) y z) ≠ none := by
  simp only [occB, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true]
    at hocc
  rcases hocc with (⟨e', he', hat⟩ | ⟨hf, hprev⟩) | ⟨hl, hnext⟩
  · obtain ⟨hx, hy, hz⟩ := atB_iff.mp hat
    have h := raw_cellPos hT o w hi he'
    rw [show cellPos o i e' = o + pos (32 * (i : ℤ) + x) y z from
      cellPos_eq_pos_iff.mpr ⟨by rw [hx], hy, hz⟩] at h
    simp [h]
  · have hi0 : i ≠ 0 := by simpa using hf
    have hlast : (i - 1 + 1 == w.length) = false := by
      simpa using (by omega : i - 1 + 1 ≠ w.length)
    have hsel := (allBool_iff _).mp ((allBool_iff _).mp hprev (w.getD (i - 1) false))
      (i - 1 == 0)
    simp only [List.any_eq_true] at hsel
    obtain ⟨e', he', hat⟩ := hsel
    have he'' : e' ∈ colTemplate T w (i - 1) := by
      unfold colTemplate; rw [hlast]; exact he'
    obtain ⟨hx, hy, hz⟩ := atB_iff.mp hat
    have h := raw_cellPos hT o w (by omega) he''
    rw [show cellPos o (i - 1) e' = o + pos (32 * (i : ℤ) + x) y z from
      cellPos_eq_pos_iff.mpr ⟨by rw [hx]; omega, hy, hz⟩] at h
    simp [h]
  · have hi1 : i + 1 < w.length := by
      have : i + 1 ≠ w.length := by simpa using hl
      omega
    have hsel := (allBool_iff _).mp ((allBool_iff _).mp hnext (w.getD (i + 1) false))
      (i + 1 + 1 == w.length)
    simp only [List.any_eq_true] at hsel
    obtain ⟨e', he', hat⟩ := hsel
    have he'' : e' ∈ colTemplate T w (i + 1) := by
      unfold colTemplate
      rw [show (i + 1 == 0) = false by simp]
      exact he'
    obtain ⟨hx, hy, hz⟩ := atB_iff.mp hat
    have h := raw_cellPos hT o w hi1 he''
    rw [show cellPos o (i + 1) e' = o + pos (32 * (i : ℤ) + x) y z from
      cellPos_eq_pos_iff.mpr ⟨by rw [hx]; push_cast; ring, hy, hz⟩] at h
    simp [h]

variable {code : ℕ} (hE : exposedB T code = true)
include hE

omit hT in
theorem exposed_faces (b f l : Bool) : facesB T b f l = true :=
  (allBool_iff _).mp ((allBool_iff _).mp ((allBool_iff _).mp
    (Bool.and_eq_true_iff.mp hE).1 b) f) l

/-- **Exposed faces.** For every word, a nonblank face of a seed tile that
points into an empty cell is the `zp` face of the gate. -/
theorem seedManifest_exposed {p : Position 3} {t : PTile}
    (hp : (seedManifest T o w).raw p = some t) {q : Direction 3} {ℓ : Label}
    (hq : t q = some ℓ)
    (hempty : (seedManifest T o w).raw (Position.translate q.step p) = none) :
    p = gateCell o ∧ q = dirOf 5 := by
  have hsupp : p ∈ (seedManifest T o w).raw.support := by
    simp [Configuration.support, hp]
  obtain ⟨i, hi, e, he, rfl⟩ := support_cell o w hsupp
  have ht : t = e.tile := by
    rw [raw_cellPos hT o w hi he] at hp
    exact (Option.some.inj hp).symm
  subst ht
  set k := dirIndex q with hk_def
  have hk : k < 6 := dirIndex_lt q
  have hqk : q = dirOf k := (dirOf_dirIndex q).symm
  have hcode : e.code k ≠ 0 := by
    intro h0
    simp [Entry.tile, ← hk_def, h0, decodePort] at hq
  have hfaces := exposed_faces hE (w.getD i false) (i == 0) (i + 1 == w.length)
  simp only [facesB, List.all_eq_true] at hfaces
  have hek := hfaces e he k (List.mem_range.mpr hk)
  simp only [Bool.or_eq_true, beq_iff_eq] at hek
  rcases hek with (h0 | hport) | hocc
  · exact absurd h0 hcode
  · simp only [portFaceB, Bool.and_eq_true, beq_iff_eq] at hport
    obtain ⟨⟨⟨hi0, _⟩, hat⟩, hk5⟩ := hport
    have hi0 : i = 0 := by simpa using hi0
    subst hi0
    obtain ⟨hx, hy, hz⟩ := atB_iff.mp hat
    refine ⟨cellPos_eq_pos_iff.mpr ⟨by rw [hx]; simp, hy, hz⟩, ?_⟩
    rw [hqk, hk5]
  · exfalso
    apply occupied_of_occB hT o w hi hocc
    rw [← translate_step_cellPos' hk, ← hqk]
    exact hempty

/-- The gate carries label `code` on its `zp` face. -/
theorem seedManifest_gate (hw : w ≠ []) :
    ∃ t : PTile, (seedManifest T o w).raw (gateCell o) = some t ∧ t (dirOf 5) = some code := by
  have hL : 0 < w.length := List.length_pos_iff.mpr hw
  have hport := (Bool.and_eq_true_iff.mp hE).2
  have hb := (allBool_iff _).mp ((allBool_iff _).mp hport (w.getD 0 false)) (0 + 1 == w.length)
  simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hb
  obtain ⟨⟨e, he, ⟨_, hat⟩, hc⟩, _⟩ := hb
  obtain ⟨hx, hy, hz⟩ := atB_iff.mp hat
  refine ⟨e.tile, ?_, ?_⟩
  · have h := raw_cellPos hT o w hL (e := e) he
    rwa [show cellPos o 0 e = gateCell o from
      cellPos_eq_pos_iff.mpr ⟨by rw [hx]; simp, hy, hz⟩] at h
  · change decodePort (e.code (dirIndex (dirOf 5))) = some code
    rw [dirIndex_dirOf (by norm_num)]
    change decodePort e.c5 = some code
    rw [hc]
    rfl

/-- The port above the gate is empty. -/
theorem seedManifest_port_vacant : (seedManifest T o w).raw (portCell o) = none := by
  apply Manifest.raw_apply_none_of_not_mem_position
  intro hmem
  obtain ⟨c, hc, hcp⟩ := List.mem_map.mp hmem
  obtain ⟨i, hi, e, he, rfl⟩ := mem_seedManifest.mp hc
  obtain ⟨hx, hy, hz⟩ := cellPos_eq_pos_iff.mp hcp
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · have hport := (Bool.and_eq_true_iff.mp hE).2
    have hb := (allBool_iff _).mp ((allBool_iff _).mp hport (w.getD 0 false))
      (0 + 1 == w.length)
    simp only [Bool.and_eq_true, List.all_eq_true] at hb
    have := hb.2 e he
    rw [Bool.not_eq_true', ← Bool.not_eq_true] at this
    exact this (atB_iff.mpr ⟨by simpa using hx, hy, hz⟩)
  · have hlo := colTemplate_lo hT w (by omega : i ≠ 0) e he
    have : (32 : ℤ) * i ≥ 32 := by exact_mod_cast (by omega : 32 * i ≥ 32)
    omega

end Exposed

/-! ## Inventory and the system -/

/-- The eight variants. -/
def allVars : List (Bool × Bool × Bool) :=
  [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
   (true, false, false), (true, false, true), (true, true, false), (true, true, true)]

/-- The seed's own tile set: every tile of every template (a finite set that
does not depend on the word). -/
def tileSet (T : Templates) : Finset PTile :=
  ((allVars.flatMap fun v => T v.1 v.2.1 v.2.2).map Entry.tile).toFinset

theorem tile_mem_tileSet {T : Templates} {b f l : Bool} {e : Entry} (he : e ∈ T b f l) :
    e.tile ∈ tileSet T := by
  unfold tileSet
  rw [List.mem_toFinset]
  refine List.mem_map.mpr ⟨e, List.mem_flatMap.mpr ⟨(b, f, l), ?_, he⟩, rfl⟩
  cases b <;> cases f <;> cases l <;> simp [allVars]

theorem seedManifest_usesOnly (T : Templates) (o : Position 3) (w : List Bool) :
    UsesOnly (tileSet T) (seedManifest T o w).raw := by
  apply Manifest.usesOnly
  intro c hc
  obtain ⟨i, _, e, he, rfl⟩ := mem_seedManifest.mp hc
  exact tile_mem_tileSet he

/-- **The seed of every nonempty word as a temperature-one system** over the
templates' own tile set. -/
noncomputable def seedSystem {T : Templates} (hT : checksB T = true) (o : Position 3)
    (w : List Bool) (hw : w ≠ []) : System 3 Label where
  glue := physics
  tileSet := tileSet T
  seed := (seedManifest T o w).raw
  temperature := 1
  temperature_pos := by omega
  seed_finite := Manifest.finite_support _
  seed_isAssembly := seedManifest_isAssembly hT o w hw
  seed_usesOnly := seedManifest_usesOnly T o w
  seed_stable := seedManifest_stable hT o w hw

#print axioms seedManifest_position_nodup
#print axioms seedManifest_bindingConnected
#print axioms seedManifest_stable
#print axioms seedSystem
#print axioms seedManifest_exposed
#print axioms seedManifest_gate
#print axioms seedManifest_port_vacant

end Tile.Section4.Round3.SeedColumns
