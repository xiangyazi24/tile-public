/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5SeedClosure
public import Tile.Section4.Round3.MacroSeedR5Census

@[expose] public section


/-!
# SeedPortsClosed from the seed's exposed faces (BOARD P13/P15)

`R5SeedClosure.SeedPortsClosed S X` (no seed-family type bonds into a seed-vacant cell)
splits into a **geometric** and a **label** part:

* `ExposedOnlyPorts S P` (seed geometry): every nonblank seed face that points at a
  seed-vacant cell is a `+z` face carrying a port label (`P ℓ`); the census finds exactly
  four such faces for n = 1, 2, 3, all `+z` with the Q6SER entry label
  (`SeedColumnsGenerated.portCode`, one per rotation tag);
* `XNoPortBelow S X P` (stock, independent of `n` since the union is one fixed platform):
  no seed-family type carries a port label on its `−z` face (census part E, E2).

`seedPortsClosed_of_ports` proves the split.

## The residue branches, every word and origin

`branch_exposed`: for any template family `T` with `checksB T` and the head-aware exposure
check `exposedHeadB T code` (defined here: `facesB` with one more allowed face, the branch
head's `zm`), a nonblank face of a branch tile pointing at a cell empty in the branch is
the gate's `zp` (the port) or the head's `zm`.  `head_below_riser`: with the emitted origin
(head at the riser column top `(Xb, Yb, 0)`) the head's `zm` neighbour is the last riser
cell `(Xb, Yb, -1)` of `lanePath n`, so in the whole seed it is occupied and only the gate
remains exposed.  Both hold for every `n`, word and origin.

## Still named (P13 construction)

* interface closure of the centre component and the lanes (every nonblank trunk, hub,
  lane and `SEEDC` face points at a seed cell): their tile shapes are not yet Lean data;
* the whole seed as the union of the pieces through `ρᵏ` and the label map `ι`
  (`r5Program`, P13 plan §c.6), which turns `branch_exposed` + `head_below_riser` + the
  closure into `ExposedOnlyPorts` for `S.seed`;
* `exposedHeadB branchTemplates portCode = true`, one `decide +kernel` once
  `MacroSeedR5Branch` is committed (checked here on the committed `templates`).

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5SeedPorts

open Tile.ATAM Tile.Geometry
open Tile.Section4.Round3.R5SeedRooted (zDown)
open Tile.Section4.Round3.R5SeedClosure (SeedPortsClosed)

/-! ## 1. The split -/

section Split

variable {SL : Type} [DecidableEq SL]

/-- Every nonblank seed face pointing at a seed-vacant cell is a `+z` port face. -/
def ExposedOnlyPorts (S : System 3 SL) (P : SL → Prop) : Prop :=
  ∀ (q : Position 3) (e : Direction 3) (t : TileType 3 (GluePort SL)),
    S.seed q = none → S.seed (Position.translate e.step q) = some t →
      ∀ ℓ, t e.opposite = some ℓ → e = zDown ∧ P ℓ

/-- No seed-family type carries a port label on its `−z` face. -/
def XNoPortBelow (S : System 3 SL) (X : TileType 3 (GluePort SL) → Prop) (P : SL → Prop) :
    Prop :=
  ∀ u ∈ S.tileSet, X u → ∀ ℓ, P ℓ → u zDown ≠ some ℓ

/-- **SeedPortsClosed from the split.** -/
theorem seedPortsClosed_of_ports (S : System 3 SL) (X : TileType 3 (GluePort SL) → Prop)
    (P : SL → Prop) (hexp : ExposedOnlyPorts S P) (hlab : XNoPortBelow S X P) :
    SeedPortsClosed S X := by
  intro q e u t hu hX hq ht
  by_contra hne
  have hpos : 0 < S.glue.bond (u e) (t e.opposite) := Nat.pos_of_ne_zero hne
  obtain ⟨ℓ, hue, hte, -⟩ := (GluePhysics.bond_pos_iff _ _ _).1 hpos
  obtain ⟨rfl, hP⟩ := hexp q e t hq ht ℓ hte
  exact hlab u hu hX ℓ hP hue

end Split

/-! ## 2. Residue branches: only the gate and the head are exposed -/

section Branch

open Tile.Section4.Round3.SeedColumns

/-- The branch head's incoming face: `zm` of the head `(-41, -39, 0)` of the first column. -/
def headFaceB (f : Bool) (e : Entry) (k : ℕ) : Bool :=
  f && atB e (-41) (-39) 0 && k == 4

/-- `facesB` allowing the head's `zm` face. -/
def facesHeadB (T : Templates) (b f l : Bool) : Bool :=
  (T b f l).all fun e => (List.range 6).all fun k =>
    e.code k == 0 || portFaceB f e k || headFaceB f e k ||
      occB T f l (T b f l) (e.x + dx k) (e.y + dy k) (e.z + dz k)

/-- The head-aware exposure check. -/
def exposedHeadB (T : Templates) : Bool :=
  allBool fun b => allBool fun f => allBool fun l => facesHeadB T b f l

/-- The head cell of a branch with origin `o`. -/
def headCell (o : Position 3) : Position 3 := o + pos (-41) (-39) 0

variable {T : Templates} (hT : checksB T = true) (o : Position 3) (w : List Bool)
  (hE : exposedHeadB T = true)
include hT hE

/-- **Branch exposure, every word and origin.** A nonblank face of a branch tile pointing
at a cell empty in the branch is the gate's `zp` or the head's `zm`. -/
theorem branch_exposed {p : Position 3} {t : PTile}
    (hp : (seedManifest T o w).raw p = some t) {q : Direction 3} {ℓ : Label}
    (hq : t q = some ℓ)
    (hempty : (seedManifest T o w).raw (Position.translate q.step p) = none) :
    (p = gateCell o ∧ q = dirOf 5) ∨ (p = headCell o ∧ q = dirOf 4) := by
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
  have hfaces := (allBool_iff _).mp ((allBool_iff _).mp ((allBool_iff _).mp hE
    (w.getD i false)) (i == 0)) (i + 1 == w.length)
  simp only [facesHeadB, List.all_eq_true] at hfaces
  have hek := hfaces e he k (List.mem_range.mpr hk)
  simp only [Bool.or_eq_true, beq_iff_eq] at hek
  rcases hek with ((h0 | hport) | hhead) | hocc
  · exact absurd h0 hcode
  · simp only [portFaceB, Bool.and_eq_true, beq_iff_eq] at hport
    obtain ⟨⟨⟨hi0, _⟩, hat⟩, hk5⟩ := hport
    have hi0 : i = 0 := by simpa using hi0
    subst hi0
    obtain ⟨hx, hy, hz⟩ := atB_iff.mp hat
    exact Or.inl ⟨cellPos_eq_pos_iff.mpr ⟨by rw [hx]; simp, hy, hz⟩, by rw [hqk, hk5]⟩
  · simp only [headFaceB, Bool.and_eq_true, beq_iff_eq] at hhead
    obtain ⟨⟨hi0, hat⟩, hk4⟩ := hhead
    have hi0 : i = 0 := by simpa using hi0
    subst hi0
    obtain ⟨hx, hy, hz⟩ := atB_iff.mp hat
    exact Or.inr ⟨cellPos_eq_pos_iff.mpr ⟨by rw [hx]; simp, hy, hz⟩, by rw [hqk, hk4]⟩
  · exfalso
    apply occupied_of_occB hT o w hi hocc
    rw [← translate_step_cellPos' hk, ← hqk]
    exact hempty

end Branch

/-! One kernel check per template (read bit, first, last): all eight at once peaked at 8.4 GiB
in the the build host build 60604363. -/

/-! ## 3. The head sits on the riser -/

section Riser

open Tile.Section4.Round3.MacroSeedR5Census

/-- **The head's `zm` neighbour is the last riser cell**, for every `n`, when the branch
origin puts the head at the riser column top `(Xb, Yb, 0)`. -/
theorem head_below_riser (n : ℕ) (o : Position 3)
    (ho : headCell o = MacroSeedR5Census.pos (laneX n) (laneY n) 0) :
    Position.translate (SeedColumns.dirOf 4).step (headCell o) ∈ lanePath n := by
  rw [ho]
  simp only [lanePath, List.mem_append, List.mem_map, List.mem_range]
  refine Or.inr ⟨30, by norm_num, ?_⟩
  funext i
  fin_cases i <;>
    simp [Position.translate, SeedColumns.dirOf, Direction.step, AxisSign.coefficient,
      MacroSeedR5Census.pos]

end Riser

end Tile.Section4.Round3.R5SeedPorts

#print axioms Tile.Section4.Round3.R5SeedPorts.seedPortsClosed_of_ports
#print axioms Tile.Section4.Round3.R5SeedPorts.branch_exposed
#print axioms Tile.Section4.Round3.R5SeedPorts.head_below_riser
