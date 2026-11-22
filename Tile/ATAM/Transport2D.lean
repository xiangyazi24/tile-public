/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Paths.Pump
import Tile.ATAM.Paths.Compatible
import Tile.Geometry.Planar.Visibility
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Set.Card

/-!
# SL4: whole-system lattice transport (rotations, reflections, translations)

MRW20 PLAN §4 row **SL4** ("whole-system planar transport"; consumers nodes 13, 37, 39,
42–44), module location X16 (`ATAM/Transport2D`, PLAN §5.2, §5.6 row C14, gap G8: "coordinate
swap and the action on faces, inventory, seed, system, productions and terminality").

The paper (Meunier, Regnault, Woods, arXiv:2002.04012v1) argues "by symmetry" several
times: Lemma 2.3 and Lemma 4.2 for the mirrored cases, Corollary 4.4 as Lemma 4.3
"rotated" (mrw. 2571–2576), Lemma 4.5 "without loss of generality both up", which is a
whole-system mirror (PLAN ledger S11), and the proof of Theorem 1.1 (mrw. 2424–2453):
"we simply rotate all tiles of T, and the seed assembly σ" and "we translate P ∪ σ".  This
module makes those steps theorems.

## The group

`LatticeSymmetry d` is one isometry of the lattice `ℤᵈ`: a coordinate permutation `perm`,
a sign per target coordinate `sign`, and a translation `shift`,
`pos p i = sign(i) · p(perm⁻¹ i) + shift i`.
These are exactly the affine maps of `ℤᵈ` preserving unit steps (the hyperoctahedral group
extended by translations).  In the plane (`d = 2`) the shift-free ones are the eight
elements of the dihedral group D4 (`d4`, `d4_injective`, `exists_d4`): four rotations
(`rotation`) and four reflections.  A symmetry acts

* on directions (`dir`), compatibly with unit steps (`pos_step`) and opposite faces
  (`dir_opposite`);
* on fixed-orientation tile types by permuting their sides (`tile`): the glue the source
  tile shows on side `e` is shown by the image tile on side `dir e` (`tile_apply_dir`);
* on raw assemblies, typed nodes, systems (`system`: glue physics and temperature
  unchanged, tile set and seed mapped), legal states (`state`, `stateEquiv`), placements,
  finite and omega production, producibility and terminality;
* on typed paths and rays of `ATAM/Paths` (`path`, `ray`), anchoring, conflicts and pump
  words.

Every transport theorem is an `iff` between a source statement and its image, or an
equivalence of types; the inverse is `symm` (`symm_pos_pos`, `pos_symm_pos`).  The image
system has as many tile types as the source (`card_tileSet_system`) and as many seed tiles
(`ncard_seed_system`): one image inventory, not a closure of `T` under the group (P8-2
Step 5).

Reflections reverse planar orientation (left and right); every statement here is
orientation-free.  Translation covariance of systems also exists in
`ATAM/TranslationDynamics`; `translation v` is the same coordinate change
(`translation_pos`), included here so that one structure carries both halves of the
paper's "rotate; translate".

## Main declarations

* `LatticeSymmetry`, `.pos`, `.dir`, `.lin`, `.symm`, `.tile`, `.node`, `.assembly`,
  `.system`, `.state`, `.path`, `.ray`.
* `adjacent_pos_iff`, `bondStrength_tile`, `enabledAt_iff`, `isLegalAssembly_iff`.
* `canAttach_iff`, `oneStep_iff`, `placementRun_iff`, `finiteProduces_iff`,
  `omegaProduces_iff`, `produces_iff`, `producible_iff`, `terminal_iff`.
* `card_tileSet_system`, `ncard_seed_system`.
* `positiveRouteStep_iff`, `anchored_iff`, `seedAnchored_iff`, `rayAnchored_iff`,
  `conflict_iff`, `path_pumpWord`.
* `d4`, `rotation`, `translation`, `d4_injective`, `exists_d4`, `abs_pos_apply`.
-/

namespace Tile
namespace ATAM
namespace Transport2D

open Geometry Paths

/-! ## 1. Sign products -/

/-- The product of two signs: `twist positive s = s`, `twist negative s = s.opposite`. -/
def twist : AxisSign → AxisSign → AxisSign
  | .positive, s => s
  | .negative, s => s.opposite

@[simp]
theorem twist_twist (ε s : AxisSign) : twist ε (twist ε s) = s := by
  cases ε <;> cases s <;> rfl

@[simp]
theorem twist_opposite (ε s : AxisSign) : twist ε s.opposite = (twist ε s).opposite := by
  cases ε <;> cases s <;> rfl

theorem coefficient_twist (ε s : AxisSign) :
    (twist ε s).coefficient = ε.coefficient * s.coefficient := by
  cases ε <;> cases s <;> simp [twist, AxisSign.coefficient, AxisSign.opposite]

theorem coefficient_mul_self (s : AxisSign) : s.coefficient * s.coefficient = 1 := by
  cases s <;> simp [AxisSign.coefficient]

theorem abs_coefficient (s : AxisSign) : |s.coefficient| = 1 := by
  cases s <;> simp [AxisSign.coefficient]

/-! ## 2. Lattice symmetries -/

/-- **SL4.** An isometry of the lattice `ℤᵈ`: target coordinate `i` of the image of `p` is
`sign i · p (perm⁻¹ i) + shift i`.  With `shift = 0` and `d = 2` these are the eight
symmetries of the square (`d4`); `shift` alone gives the translations. -/
structure LatticeSymmetry (d : ℕ) where
  /-- Target coordinate `i` reads source coordinate `perm⁻¹ i`. -/
  perm : Equiv.Perm (Fin d)
  /-- Sign applied to target coordinate `i`. -/
  sign : Fin d → AxisSign
  /-- Translation applied after the signed permutation. -/
  shift : Position d

namespace LatticeSymmetry

variable {d : ℕ}

/-- The linear part (signed coordinate permutation) acting on displacement vectors. -/
def lin (g : LatticeSymmetry d) (v : Position d) : Position d :=
  fun i => (g.sign i).coefficient * v (g.perm.symm i)

/-- The action on lattice positions. -/
def pos (g : LatticeSymmetry d) (p : Position d) : Position d :=
  fun i => (g.sign i).coefficient * p (g.perm.symm i) + g.shift i

/-- The action on oriented directions: axis `a` goes to axis `perm a`, its sign is
multiplied by the sign of that target axis. -/
def dir (g : LatticeSymmetry d) (e : Direction d) : Direction d :=
  ⟨g.perm e.axis, twist (g.sign (g.perm e.axis)) e.sign⟩

/-- The inverse isometry. -/
def symm (g : LatticeSymmetry d) : LatticeSymmetry d where
  perm := g.perm.symm
  sign i := g.sign (g.perm i)
  shift i := -((g.sign (g.perm i)).coefficient * g.shift (g.perm i))

variable (g : LatticeSymmetry d)

@[simp]
theorem pos_apply (p : Position d) (i : Fin d) :
    g.pos p i = (g.sign i).coefficient * p (g.perm.symm i) + g.shift i := rfl

@[simp]
theorem lin_apply (v : Position d) (i : Fin d) :
    g.lin v i = (g.sign i).coefficient * v (g.perm.symm i) := rfl

@[simp] theorem symm_perm : g.symm.perm = g.perm.symm := rfl

@[simp] theorem symm_sign (i : Fin d) : g.symm.sign i = g.sign (g.perm i) := rfl

@[simp]
theorem symm_shift (i : Fin d) :
    g.symm.shift i = -((g.sign (g.perm i)).coefficient * g.shift (g.perm i)) := rfl

@[simp] theorem dir_axis (e : Direction d) : (g.dir e).axis = g.perm e.axis := rfl

@[simp]
theorem dir_sign (e : Direction d) :
    (g.dir e).sign = twist (g.sign (g.perm e.axis)) e.sign := rfl

/-- The inverse of the inverse is the symmetry itself. -/
@[simp]
theorem symm_symm : g.symm.symm = g := by
  obtain ⟨perm, sign, shift⟩ := g
  simp only [symm, mk.injEq]
  refine ⟨Equiv.symm_symm perm, ?_, ?_⟩
  · funext i
    simp only [Equiv.apply_symm_apply]
  · funext i
    simp only [Equiv.apply_symm_apply]
    linear_combination (shift i) * coefficient_mul_self (sign i)

/-- The inverse undoes the symmetry on positions. -/
@[simp]
theorem symm_pos_pos (p : Position d) : g.symm.pos (g.pos p) = p := by
  funext i
  simp only [pos_apply, symm_perm, symm_sign, symm_shift, Equiv.symm_symm,
    Equiv.symm_apply_apply]
  linear_combination (p i) * coefficient_mul_self (g.sign (g.perm i))

/-- The symmetry undoes its inverse on positions. -/
@[simp]
theorem pos_symm_pos (p : Position d) : g.pos (g.symm.pos p) = p := by
  funext i
  simp only [pos_apply, symm_perm, symm_sign, symm_shift, Equiv.symm_symm,
    Equiv.apply_symm_apply]
  linear_combination (p i - g.shift i) * coefficient_mul_self (g.sign i)

/-- The inverse undoes the symmetry on directions. -/
@[simp]
theorem symm_dir_dir (e : Direction d) : g.symm.dir (g.dir e) = e := by
  apply Direction.ext <;> simp [dir, symm]

/-- The symmetry undoes its inverse on directions. -/
@[simp]
theorem dir_symm_dir (e : Direction d) : g.dir (g.symm.dir e) = e := by
  apply Direction.ext <;> simp [dir, symm]

theorem pos_injective : Function.Injective g.pos := by
  intro p q h
  simpa using congrArg g.symm.pos h

theorem dir_injective : Function.Injective g.dir := by
  intro e f h
  simpa using congrArg g.symm.dir h

/-- The position action as an equivalence. -/
def posEquiv : Position d ≃ Position d where
  toFun := g.pos
  invFun := g.symm.pos
  left_inv := g.symm_pos_pos
  right_inv := g.pos_symm_pos

/-- The direction action as an equivalence; it reindexes sums over the `2d` faces. -/
def dirEquiv : Direction d ≃ Direction d where
  toFun := g.dir
  invFun := g.symm.dir
  left_inv := g.symm_dir_dir
  right_inv := g.dir_symm_dir

/-- Reversing a face commutes with the symmetry. -/
@[simp]
theorem dir_opposite (e : Direction d) : g.dir e.opposite = (g.dir e).opposite := by
  apply Direction.ext <;> simp [dir]

/-- The unit displacement of an image direction is the linear image of the source unit
displacement. -/
theorem dir_step (e : Direction d) : (g.dir e).step = g.lin e.step := by
  funext i
  by_cases h : i = g.perm e.axis
  · subst h
    simp [Direction.step, coefficient_twist]
  · have h' : g.perm.symm i ≠ e.axis := fun h' => h (by rw [← h']; simp)
    simp [Direction.step, h, h']

/-- The position action is affine with linear part `lin`. -/
theorem pos_translate (v p : Position d) :
    g.pos (Position.translate v p) = Position.translate (g.lin v) (g.pos p) := by
  funext i
  simp only [pos_apply, Position.translate_apply, lin_apply]
  ring

/-- A unit step is carried to the unit step of the image direction. -/
theorem pos_step (e : Direction d) (p : Position d) :
    g.pos (Position.translate e.step p) =
      Position.translate (g.dir e).step (g.pos p) := by
  rw [pos_translate, dir_step]

/-- Differences of image points are linear images of differences. -/
theorem pos_sub_pos (p q : Position d) : g.pos p - g.pos q = g.lin (p - q) := by
  funext i
  simp only [Pi.sub_apply, pos_apply, lin_apply]
  ring

/-- The linear part commutes with natural multiples. -/
theorem lin_nsmul (k : ℕ) (v : Position d) : g.lin (k • v) = k • g.lin v := by
  funext i
  simp only [lin_apply, Pi.smul_apply, nsmul_eq_mul]
  ring

/-- Grid adjacency is exactly invariant. -/
theorem adjacent_pos_iff (p q : Position d) :
    Adjacent (g.pos p) (g.pos q) ↔ Adjacent p q := by
  have hfwd : ∀ (h : LatticeSymmetry d) (p q : Position d),
      Adjacent p q → Adjacent (h.pos p) (h.pos q) := by
    rintro h p q ⟨e, rfl⟩
    exact ⟨h.dir e, h.pos_step e p⟩
  refine ⟨fun hpq => ?_, hfwd g p q⟩
  simpa using hfwd g.symm _ _ hpq

/-- A shift-free symmetry permutes absolute coordinate values. -/
theorem abs_pos_apply (hshift : g.shift = 0) (p : Position d) (i : Fin d) :
    |g.pos p i| = |p (g.perm.symm i)| := by
  simp [hshift, abs_mul, abs_coefficient]

/-! ## 3. Tiles, nodes and raw assemblies -/

variable {PortState : Type*}

/-- A tile type with its sides permuted: side `dir e` of the image shows side `e` of the
source (P8-2 Step 5: "label and strength on side Rd equal to those of c on side d"). -/
def tile (t : TileType d PortState) : TileType d PortState :=
  fun e => t (g.symm.dir e)

@[simp]
theorem tile_apply_dir (t : TileType d PortState) (e : Direction d) :
    g.tile t (g.dir e) = t e := by
  simp [tile]

@[simp]
theorem symm_tile_tile (t : TileType d PortState) : g.symm.tile (g.tile t) = t := by
  funext e
  simp [tile]

@[simp]
theorem tile_symm_tile (t : TileType d PortState) : g.tile (g.symm.tile t) = t := by
  funext e
  simp [tile]

theorem tile_injective : Function.Injective (g.tile (PortState := PortState)) := by
  intro t u h
  simpa using congrArg g.symm.tile h

/-- Permuting the sides of both tiles together with the face preserves bond strength. -/
theorem bondStrength_tile (law : Model.InteractionLaw PortState)
    (t u : TileType d PortState) (e : Direction d) :
    bondStrength law (g.tile t) (g.tile u) (g.dir e) = bondStrength law t u e := by
  unfold bondStrength
  rw [tile_apply_dir, ← dir_opposite, tile_apply_dir]

/-- The action on typed nodes. -/
def node (n : Node d PortState) : Node d PortState := (g.pos n.1, g.tile n.2)

@[simp] theorem node_fst (n : Node d PortState) : (g.node n).1 = g.pos n.1 := rfl

@[simp] theorem node_snd (n : Node d PortState) : (g.node n).2 = g.tile n.2 := rfl

@[simp]
theorem symm_node_node (n : Node d PortState) : g.symm.node (g.node n) = n := by
  simp [node]

@[simp]
theorem node_symm_node (n : Node d PortState) : g.node (g.symm.node n) = n := by
  simp [node]

theorem node_injective : Function.Injective (g.node (PortState := PortState)) := by
  intro a b h
  simpa using congrArg g.symm.node h

/-- The action on raw assemblies: positions and tile sides together. -/
def assembly (α : RawAssembly d PortState) : RawAssembly d PortState :=
  fun p => (α (g.symm.pos p)).map g.tile

@[simp]
theorem assembly_apply_pos (α : RawAssembly d PortState) (p : Position d) :
    g.assembly α (g.pos p) = (α p).map g.tile := by
  simp [assembly]

@[simp]
theorem symm_assembly_assembly (α : RawAssembly d PortState) :
    g.symm.assembly (g.assembly α) = α := by
  funext p
  simp [assembly, Option.map_map, Function.comp_def]

@[simp]
theorem assembly_symm_assembly (α : RawAssembly d PortState) :
    g.assembly (g.symm.assembly α) = α := by
  funext p
  simp [assembly, Option.map_map, Function.comp_def]

/-- An image cell holds the image of a tile exactly when the source cell holds the tile. -/
theorem assembly_pos_eq_some_iff (α : RawAssembly d PortState) (p : Position d)
    (t : TileType d PortState) :
    g.assembly α (g.pos p) = some (g.tile t) ↔ α p = some t := by
  rw [assembly_apply_pos]
  constructor
  · intro h
    rcases Option.map_eq_some_iff.mp h with ⟨u, hu, hut⟩
    rw [hu, g.tile_injective hut]
  · intro h
    rw [h]
    rfl

theorem assembly_mono {small large : RawAssembly d PortState}
    (hsub : Configuration.IsSubconfiguration small large) :
    Configuration.IsSubconfiguration (g.assembly small) (g.assembly large) := by
  intro p t ht
  unfold assembly at ht ⊢
  cases hs : small (g.symm.pos p) with
  | none => simp [hs] at ht
  | some u =>
      rw [hs] at ht
      rw [hsub _ u hs]
      exact ht

/-- One directional contribution is invariant. -/
theorem contribution_map (law : Model.InteractionLaw PortState)
    (α : RawAssembly d PortState) (p : Position d) (t : TileType d PortState)
    (e : Direction d) :
    contribution law (g.assembly α) (g.pos p) (g.tile t) (g.dir e) =
      contribution law α p t e := by
  unfold contribution
  rw [← g.pos_step e p, assembly_apply_pos]
  cases α (Position.translate e.step p) with
  | none => rfl
  | some u => exact g.bondStrength_tile law t u e

/-- The total attachment strength is invariant (sum reindexed by `dirEquiv`). -/
theorem attachmentStrength_map (law : Model.InteractionLaw PortState)
    (α : RawAssembly d PortState) (p : Position d) (t : TileType d PortState) :
    attachmentStrength law (g.assembly α) (g.pos p) (g.tile t) =
      attachmentStrength law α p t := by
  unfold attachmentStrength
  exact (Fintype.sum_equiv g.dirEquiv
    (fun e => contribution law α p t e)
    (fun e => contribution law (g.assembly α) (g.pos p) (g.tile t) e)
    (fun e => (g.contribution_map law α p t e).symm)).symm

theorem vacant_iff (α : RawAssembly d PortState) (p : Position d) :
    Configuration.Vacant (g.assembly α) (g.pos p) ↔ Configuration.Vacant α p := by
  unfold Configuration.Vacant
  rw [assembly_apply_pos]
  simp

/-- The local threshold attachment test is invariant. -/
theorem enabledAt_iff (temperature : ℕ) (law : Model.InteractionLaw PortState)
    (α : RawAssembly d PortState) (p : Position d) (t : TileType d PortState) :
    EnabledAt temperature law (g.assembly α) (g.pos p) (g.tile t) ↔
      EnabledAt temperature law α p t := by
  unfold EnabledAt
  rw [vacant_iff, attachmentStrength_map]

theorem assembly_place (α : RawAssembly d PortState) (p : Position d)
    (t : TileType d PortState) :
    g.assembly (α.place p t) = (g.assembly α).place (g.pos p) (g.tile t) := by
  funext r
  by_cases hr : r = g.pos p
  · subst r
    simp [assembly, Configuration.place]
  · have hpre : g.symm.pos r ≠ p := by
      intro h
      apply hr
      rw [← h, pos_symm_pos]
    simp [assembly, Configuration.place, hr, hpre]

/-! ## 4. Faces, support, assemblyhood and stability -/

/-- The action on oriented faces. -/
def face (f : Face d) : Face d := ⟨g.pos f.cell, g.dir f.direction⟩

@[simp] theorem face_cell (f : Face d) : (g.face f).cell = g.pos f.cell := rfl

@[simp]
theorem face_neighbor (f : Face d) : (g.face f).neighbor = g.pos f.neighbor := by
  simpa only [face, Face.neighbor] using (g.pos_step f.direction f.cell).symm

theorem face_injective : Function.Injective g.face := by
  intro f f' h
  have hc : g.pos f.cell = g.pos f'.cell := congrArg Face.cell h
  have hd : g.dir f.direction = g.dir f'.direction := congrArg Face.direction h
  exact Face.ext (g.pos_injective hc) (g.dir_injective hd)

theorem faceStrength_map (law : Model.InteractionLaw PortState)
    (α : RawAssembly d PortState) (f : Face d) :
    faceStrength law (g.assembly α) (g.face f) = faceStrength law α f := by
  unfold faceStrength
  rw [face_cell, face_neighbor, assembly_apply_pos, assembly_apply_pos]
  cases α f.cell with
  | none => rfl
  | some t =>
      cases α f.neighbor with
      | none => rfl
      | some u => exact g.bondStrength_tile law t u f.direction

theorem mem_support_iff (α : RawAssembly d PortState) (p : Position d) :
    g.pos p ∈ (g.assembly α).support ↔ p ∈ α.support := by
  change g.assembly α (g.pos p) ≠ none ↔ α p ≠ none
  rw [assembly_apply_pos]
  cases α p <;> simp

theorem support_assembly (α : RawAssembly d PortState) :
    (g.assembly α).support = g.pos '' α.support := by
  ext p
  constructor
  · intro hp
    refine ⟨g.symm.pos p, ?_, g.pos_symm_pos p⟩
    apply (g.mem_support_iff α (g.symm.pos p)).mp
    simpa using hp
  · rintro ⟨q, hq, rfl⟩
    exact (g.mem_support_iff α q).mpr hq

theorem finite_support_iff (α : RawAssembly d PortState) :
    (g.assembly α).support.Finite ↔ α.support.Finite := by
  rw [support_assembly]
  exact Set.finite_image_iff g.pos_injective.injOn

theorem ncard_support (α : RawAssembly d PortState) :
    (g.assembly α).support.ncard = α.support.ncard := by
  rw [support_assembly]
  exact Set.ncard_image_of_injective _ g.pos_injective

theorem isAssembly_map {α : RawAssembly d PortState} (hα : IsAssembly α) :
    IsAssembly (g.assembly α) := by
  constructor
  · rcases hα.nonempty with ⟨p, hp⟩
    exact ⟨g.pos p, (g.mem_support_iff α p).mpr hp⟩
  · intro x hx y hy
    have hx' : g.symm.pos x ∈ α.support := by
      apply (g.mem_support_iff α (g.symm.pos x)).mp
      simpa using hx
    have hy' : g.symm.pos y ∈ α.support := by
      apply (g.mem_support_iff α (g.symm.pos y)).mp
      simpa using hy
    have hpath := hα.connected hx' hy'
    have hlift : Relation.ReflTransGen (RestrictedEdge Adjacent (g.assembly α).support)
        (g.pos (g.symm.pos x)) (g.pos (g.symm.pos y)) := by
      apply hpath.lift g.pos
      intro a b edge
      exact ⟨(g.mem_support_iff α a).mpr edge.1, (g.mem_support_iff α b).mpr edge.2.1,
        (g.adjacent_pos_iff a b).mpr edge.2.2⟩
    simpa using hlift

theorem isAssembly_iff (α : RawAssembly d PortState) :
    IsAssembly (g.assembly α) ↔ IsAssembly α := by
  refine ⟨fun h => ?_, g.isAssembly_map⟩
  simpa using g.symm.isAssembly_map h

theorem stable_map (law : Model.InteractionLaw PortState) {temperature : ℕ}
    {α : RawAssembly d PortState} (hstable : Stable temperature law α) :
    Stable temperature law (g.assembly α) := by
  intro side hcut
  let sourceSide : Window d := fun p => side (g.pos p)
  have sourceCut : NontrivialCut α sourceSide := by
    rcases hcut with ⟨⟨a, ha, hfa⟩, ⟨b, hb, htb⟩⟩
    refine ⟨⟨g.symm.pos a, ?_, ?_⟩, ⟨g.symm.pos b, ?_, ?_⟩⟩
    · apply (g.mem_support_iff α (g.symm.pos a)).mp
      simpa using ha
    · simpa [sourceSide] using hfa
    · apply (g.mem_support_iff α (g.symm.pos b)).mp
      simpa using hb
    · simpa [sourceSide] using htb
  rcases hstable sourceSide sourceCut with ⟨faces, hfaces, hweight⟩
  refine ⟨faces.image g.face, ?_, ?_⟩
  · intro f hf
    rcases Finset.mem_image.mp hf with ⟨f₀, hf₀, rfl⟩
    rcases hfaces f₀ hf₀ with ⟨hfalse, htrue, hpositive⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [sourceSide] using hfalse
    · simpa [sourceSide] using htrue
    · unfold PositiveBond at hpositive ⊢
      rw [g.faceStrength_map]
      exact hpositive
  · calc
      temperature ≤ ∑ f ∈ faces, faceStrength law α f := hweight
      _ = ∑ f ∈ faces.image g.face, faceStrength law (g.assembly α) f := by
        rw [Finset.sum_image (fun f _ f' _ h => g.face_injective h)]
        exact Finset.sum_congr rfl (fun f _ => (g.faceStrength_map law α f).symm)

theorem stable_iff (temperature : ℕ) (law : Model.InteractionLaw PortState)
    (α : RawAssembly d PortState) :
    Stable temperature law (g.assembly α) ↔ Stable temperature law α := by
  refine ⟨fun h => ?_, g.stable_map law⟩
  simpa using g.symm.stable_map law h

/-! ## 5. Inventories and systems -/

/-- The tile action as an embedding, used to map finite inventories. -/
def tileEmbedding : TileType d PortState ↪ TileType d PortState :=
  ⟨g.tile, g.tile_injective⟩

/-- The image inventory: one image of each tile type (not a closure under the group). -/
def tileSet (T : Finset (TileType d PortState)) : Finset (TileType d PortState) :=
  T.map g.tileEmbedding

@[simp]
theorem tile_mem_tileSet_iff (T : Finset (TileType d PortState)) (t : TileType d PortState) :
    g.tile t ∈ g.tileSet T ↔ t ∈ T := by
  constructor
  · intro h
    rcases Finset.mem_map.mp h with ⟨u, hu, hut⟩
    rw [← g.tile_injective hut]
    exact hu
  · intro h
    exact Finset.mem_map.mpr ⟨t, h, rfl⟩

theorem card_tileSet (T : Finset (TileType d PortState)) : (g.tileSet T).card = T.card :=
  Finset.card_map _

theorem usesOnly_map [DecidableEq PortState] {T : Finset (TileType d PortState)}
    {α : RawAssembly d PortState} (h : UsesOnly T α) :
    UsesOnly (g.tileSet T) (g.assembly α) := by
  intro p t ht
  unfold assembly at ht
  cases hs : α (g.symm.pos p) with
  | none => simp [hs] at ht
  | some u =>
      rw [hs] at ht
      cases ht
      exact (g.tile_mem_tileSet_iff T u).mpr (h _ u hs)

theorem usesOnly_iff [DecidableEq PortState] (T : Finset (TileType d PortState))
    (α : RawAssembly d PortState) :
    UsesOnly (g.tileSet T) (g.assembly α) ↔ UsesOnly T α := by
  refine ⟨fun h p t ht => ?_, g.usesOnly_map⟩
  have h' : g.assembly α (g.pos p) = some (g.tile t) := (g.assembly_pos_eq_some_iff α p t).mpr ht
  exact (g.tile_mem_tileSet_iff T t).mp (h _ _ h')

variable {Label : Type*} [DecidableEq Label]

/-- **SL4.** The image of a whole tile assembly system: the glue physics and the
temperature are unchanged; every tile type of the inventory and the seed (positions and
tile sides) are mapped.  Legality of the image seed is transported, not assumed. -/
def system (S : System d Label) : System d Label where
  glue := S.glue
  tileSet := g.tileSet S.tileSet
  seed := g.assembly S.seed
  temperature := S.temperature
  temperature_pos := S.temperature_pos
  seed_finite := (g.finite_support_iff S.seed).mpr S.seed_finite
  seed_isAssembly := g.isAssembly_map S.seed_isAssembly
  seed_usesOnly := g.usesOnly_map S.seed_usesOnly
  seed_stable := g.stable_map S.glue.interactionLaw S.seed_stable

@[simp] theorem system_glue (S : System d Label) : (g.system S).glue = S.glue := rfl

@[simp]
theorem system_tileSet (S : System d Label) : (g.system S).tileSet = g.tileSet S.tileSet :=
  rfl

@[simp] theorem system_seed (S : System d Label) : (g.system S).seed = g.assembly S.seed := rfl

@[simp]
theorem system_temperature (S : System d Label) :
    (g.system S).temperature = S.temperature := rfl

theorem temperatureOne_iff (S : System d Label) :
    (g.system S).TemperatureOne ↔ S.TemperatureOne := Iff.rfl

/-- **SL4.** `|T|` is unchanged. -/
theorem card_tileSet_system (S : System d Label) :
    (g.system S).tileSet.card = S.tileSet.card :=
  g.card_tileSet S.tileSet

/-- **SL4.** `|σ|` (number of seed tiles) is unchanged. -/
theorem ncard_seed_system (S : System d Label) :
    (g.system S).seed.support.ncard = S.seed.support.ncard :=
  g.ncard_support S.seed

theorem isLegalAssembly_iff (S : System d Label) (α : RawAssembly d (GluePort Label)) :
    (g.system S).IsLegalAssembly (g.assembly α) ↔ S.IsLegalAssembly α := by
  simp only [System.IsLegalAssembly, system_tileSet, system_temperature, system_glue]
  rw [usesOnly_iff, isAssembly_iff, stable_iff]

/-- The image of a legal state. -/
def state (S : System d Label) (α : S.State) : (g.system S).State :=
  ⟨g.assembly α.1, (g.isLegalAssembly_iff S α.1).mpr α.2⟩

/-- The source state of a legal image state. -/
def unstate (S : System d Label) (β : (g.system S).State) : S.State :=
  ⟨g.symm.assembly β.1, by
    apply (g.isLegalAssembly_iff S (g.symm.assembly β.1)).mp
    simpa using β.2⟩

@[simp] theorem state_val (S : System d Label) (α : S.State) :
    (g.state S α).1 = g.assembly α.1 := rfl

@[simp] theorem unstate_val (S : System d Label) (β : (g.system S).State) :
    (g.unstate S β).1 = g.symm.assembly β.1 := rfl

@[simp]
theorem unstate_state (S : System d Label) (α : S.State) : g.unstate S (g.state S α) = α :=
  Subtype.ext (by simp)

@[simp]
theorem state_unstate (S : System d Label) (β : (g.system S).State) :
    g.state S (g.unstate S β) = β :=
  Subtype.ext (by simp)

/-- **SL4.** Legal assemblies of the source and of the image system correspond
bijectively. -/
def stateEquiv (S : System d Label) : S.State ≃ (g.system S).State where
  toFun := g.state S
  invFun := g.unstate S
  left_inv := g.unstate_state S
  right_inv := g.state_unstate S

@[simp]
theorem state_seedState (S : System d Label) : g.state S S.seedState = (g.system S).seedState :=
  rfl

/-! ## 6. One-step growth, placement runs and production -/

theorem canAttach_iff (S : System d Label) (α : S.State) (p : Position d)
    (t : TileType d (GluePort Label)) :
    (g.system S).CanAttach (g.state S α) (g.pos p) (g.tile t) ↔ S.CanAttach α p t := by
  change (g.tile t ∈ g.tileSet S.tileSet ∧
      EnabledAt S.temperature S.glue.interactionLaw (g.assembly α.1) (g.pos p) (g.tile t)) ↔
    t ∈ S.tileSet ∧ EnabledAt S.temperature S.glue.interactionLaw α.1 p t
  rw [tile_mem_tileSet_iff, enabledAt_iff]

theorem canAttach_unstate_iff (S : System d Label) (β : (g.system S).State) (p : Position d)
    (t : TileType d (GluePort Label)) :
    S.CanAttach (g.unstate S β) (g.symm.pos p) (g.symm.tile t) ↔
      (g.system S).CanAttach β p t := by
  have h := (g.canAttach_iff S (g.unstate S β) (g.symm.pos p) (g.symm.tile t)).symm
  simpa using h

theorem attachState_map (S : System d Label) (α : S.State) (p : Position d)
    (t : TileType d (GluePort Label)) (h : S.CanAttach α p t) :
    (g.system S).attachState (g.state S α) (g.pos p) (g.tile t)
        ((g.canAttach_iff S α p t).mpr h) =
      g.state S (S.attachState α p t h) := by
  apply Subtype.ext
  simp only [state_val, System.attachState_val]
  exact (g.assembly_place α.1 p t).symm

theorem attachState_unstate (S : System d Label) (β : (g.system S).State) (p : Position d)
    (t : TileType d (GluePort Label)) (h : (g.system S).CanAttach β p t) :
    g.unstate S ((g.system S).attachState β p t h) =
      S.attachState (g.unstate S β) (g.symm.pos p) (g.symm.tile t)
        ((g.canAttach_unstate_iff S β p t).mpr h) := by
  apply Subtype.ext
  simp only [unstate_val, System.attachState_val]
  exact g.symm.assembly_place β.1 p t

theorem addsOne_iff (S : System d Label) (α β : RawAssembly d (GluePort Label)) :
    (g.system S).AddsOne (g.assembly α) (g.assembly β) ↔ S.AddsOne α β := by
  constructor
  · rintro ⟨p, t, ht, hfree, hafter⟩
    refine ⟨g.symm.pos p, g.symm.tile t, ?_, ?_, ?_⟩
    · apply (g.tile_mem_tileSet_iff S.tileSet (g.symm.tile t)).mp
      simpa using ht
    · apply (g.vacant_iff α (g.symm.pos p)).mp
      simpa using hfree
    · have h := congrArg g.symm.assembly hafter
      simpa [g.symm.assembly_place] using h
  · rintro ⟨p, t, ht, hfree, rfl⟩
    exact ⟨g.pos p, g.tile t, (g.tile_mem_tileSet_iff S.tileSet t).mpr ht,
      (g.vacant_iff α p).mpr hfree, g.assembly_place α p t⟩

theorem oneStep_iff (S : System d Label) (α β : S.State) :
    (g.system S).OneStep (g.state S α) (g.state S β) ↔ S.OneStep α β :=
  g.addsOne_iff S α.1 β.1

theorem oneStep_unstate_iff (S : System d Label) (α β : (g.system S).State) :
    S.OneStep (g.unstate S α) (g.unstate S β) ↔ (g.system S).OneStep α β := by
  have h := (g.oneStep_iff S (g.unstate S α) (g.unstate S β)).symm
  simpa using h

/-- The image of one chronological placement. -/
def placement (S : System d Label) (z : S.Placement) : (g.system S).Placement :=
  ⟨g.pos z.position, g.tile z.tile⟩

/-- The source of one image placement. -/
def unplacement (S : System d Label) (z : (g.system S).Placement) : S.Placement :=
  ⟨g.symm.pos z.position, g.symm.tile z.tile⟩

@[simp]
theorem unplacement_placement (S : System d Label) (z : S.Placement) :
    g.unplacement S (g.placement S z) = z := by
  ext <;> simp [placement, unplacement]

@[simp]
theorem placement_unplacement (S : System d Label) (z : (g.system S).Placement) :
    g.placement S (g.unplacement S z) = z := by
  ext <;> simp [placement, unplacement]

theorem placementRun_map (S : System d Label) {α β : S.State} {zs : List S.Placement}
    (run : S.PlacementRun α zs β) :
    (g.system S).PlacementRun (g.state S α) (zs.map (g.placement S)) (g.state S β) := by
  induction run with
  | nil => exact System.PlacementRun.nil _
  | @cons before finish z rest enabled tail ih =>
      let enabled' := (g.canAttach_iff S before z.position z.tile).mpr enabled
      have tail' : (g.system S).PlacementRun
          ((g.system S).attachState (g.state S before) (g.pos z.position) (g.tile z.tile)
            enabled') (rest.map (g.placement S)) (g.state S finish) := by
        rw [g.attachState_map S before z.position z.tile enabled]
        exact ih
      simpa [placement] using System.PlacementRun.cons enabled' tail'

theorem placementRun_unmap (S : System d Label) {α β : (g.system S).State}
    {zs : List (g.system S).Placement} (run : (g.system S).PlacementRun α zs β) :
    S.PlacementRun (g.unstate S α) (zs.map (g.unplacement S)) (g.unstate S β) := by
  induction run with
  | nil => exact System.PlacementRun.nil _
  | @cons before finish z rest enabled tail ih =>
      let enabled' := (g.canAttach_unstate_iff S before z.position z.tile).mpr enabled
      have tail' : S.PlacementRun
          (S.attachState (g.unstate S before) (g.symm.pos z.position) (g.symm.tile z.tile)
            enabled') (rest.map (g.unplacement S)) (g.unstate S finish) := by
        rw [← g.attachState_unstate S before z.position z.tile enabled]
        exact ih
      simpa [unplacement] using System.PlacementRun.cons enabled' tail'

/-- Explicit placement histories correspond exactly, event by event. -/
theorem placementRun_iff (S : System d Label) {α β : S.State} (zs : List S.Placement) :
    (g.system S).PlacementRun (g.state S α) (zs.map (g.placement S)) (g.state S β) ↔
      S.PlacementRun α zs β := by
  refine ⟨fun h => ?_, g.placementRun_map S⟩
  simpa [List.map_map, Function.comp_def] using g.placementRun_unmap S h

/-- **SL4.** Finite production is exactly invariant. -/
theorem finiteProduces_iff (S : System d Label) (α β : S.State) :
    (g.system S).FiniteProduces (g.state S α) (g.state S β) ↔ S.FiniteProduces α β := by
  constructor
  · intro h
    rcases System.PlacementRun.exists_of_finiteProduces (g.system S) h with ⟨zs, run⟩
    simpa using (g.placementRun_unmap S run).toFiniteProduces S
  · intro h
    rcases System.PlacementRun.exists_of_finiteProduces S h with ⟨zs, run⟩
    exact (g.placementRun_map S run).toFiniteProduces (g.system S)

/-- The image of an omega sequence. -/
def omegaSequence (S : System d Label) {α : S.State} (run : S.OmegaSequence α) :
    (g.system S).OmegaSequence (g.state S α) where
  state n := g.state S (run.state n)
  start := by simpa using congrArg (g.state S) run.start
  step n := (g.oneStep_iff S (run.state n) (run.state (n + 1))).mpr (run.step n)

/-- The source of an image omega sequence starting at an image state. -/
def unomegaSequence (S : System d Label) {α : S.State}
    (run : (g.system S).OmegaSequence (g.state S α)) : S.OmegaSequence α where
  state n := g.unstate S (run.state n)
  start := by simpa using congrArg (g.unstate S) run.start
  step n := (g.oneStep_unstate_iff S (run.state n) (run.state (n + 1))).mpr (run.step n)

theorem omegaSequence_limitRaw_apply_pos (S : System d Label) {α : S.State}
    (run : S.OmegaSequence α) (p : Position d) :
    (g.omegaSequence S run).limitRaw (g.system S) (g.pos p) =
      (run.limitRaw S p).map g.tile := by
  cases hsource : run.limitRaw S p with
  | none =>
      cases htarget : (g.omegaSequence S run).limitRaw (g.system S) (g.pos p) with
      | none => rfl
      | some u =>
          exfalso
          rcases ((g.omegaSequence S run).limitRaw_eq_some_iff (g.system S) (g.pos p) u).mp
            htarget with ⟨n, hn⟩
          change g.assembly (run.state n).1 (g.pos p) = some u at hn
          rw [assembly_apply_pos] at hn
          cases hs : (run.state n).1 p with
          | none => simp [hs] at hn
          | some t =>
              have hlim := run.stage_le_limitRaw S n p t hs
              rw [hsource] at hlim
              contradiction
  | some t =>
      rcases (run.limitRaw_eq_some_iff S p t).mp hsource with ⟨n, hn⟩
      apply ((g.omegaSequence S run).limitRaw_eq_some_iff (g.system S) (g.pos p)
        (g.tile t)).mpr
      refine ⟨n, ?_⟩
      change g.assembly (run.state n).1 (g.pos p) = some (g.tile t)
      rw [assembly_apply_pos, hn]
      rfl

theorem omegaSequence_limitState (S : System d Label) {α : S.State}
    (run : S.OmegaSequence α) :
    (g.omegaSequence S run).limitState (g.system S) = g.state S (run.limitState S) := by
  apply Subtype.ext
  simp only [System.OmegaSequence.limitState_val, state_val]
  funext p
  have h := g.omegaSequence_limitRaw_apply_pos S run (g.symm.pos p)
  simpa [assembly] using h

theorem unomegaSequence_limitRaw_apply (S : System d Label) {α : S.State}
    (run : (g.system S).OmegaSequence (g.state S α)) (p : Position d) :
    (g.unomegaSequence S run).limitRaw S p =
      (run.limitRaw (g.system S) (g.pos p)).map g.symm.tile := by
  cases htarget : run.limitRaw (g.system S) (g.pos p) with
  | none =>
      cases hsource : (g.unomegaSequence S run).limitRaw S p with
      | none => rfl
      | some t =>
          exfalso
          rcases ((g.unomegaSequence S run).limitRaw_eq_some_iff S p t).mp hsource with
            ⟨n, hn⟩
          change g.symm.assembly (run.state n).1 p = some t at hn
          have hn' : (run.state n).1 (g.pos p) = some (g.tile t) := by
            have h := congrArg (Option.map g.tile) hn
            simpa [assembly, Option.map_map, Function.comp_def] using h
          have hlim := run.stage_le_limitRaw (g.system S) n (g.pos p) (g.tile t) hn'
          rw [htarget] at hlim
          contradiction
  | some u =>
      rcases (run.limitRaw_eq_some_iff (g.system S) (g.pos p) u).mp htarget with ⟨n, hn⟩
      apply ((g.unomegaSequence S run).limitRaw_eq_some_iff S p (g.symm.tile u)).mpr
      refine ⟨n, ?_⟩
      change g.symm.assembly (run.state n).1 p = some (g.symm.tile u)
      unfold assembly
      simp [hn]

theorem unomegaSequence_limitState (S : System d Label) {α : S.State}
    (run : (g.system S).OmegaSequence (g.state S α)) :
    (g.unomegaSequence S run).limitState S = g.unstate S (run.limitState (g.system S)) := by
  apply Subtype.ext
  simp only [System.OmegaSequence.limitState_val, unstate_val]
  funext p
  rw [g.unomegaSequence_limitRaw_apply S run p]
  simp [assembly]

/-- **SL4.** Omega production (with its pointwise-union result) is exactly invariant. -/
theorem omegaProduces_iff (S : System d Label) (α β : S.State) :
    (g.system S).OmegaProduces (g.state S α) (g.state S β) ↔ S.OmegaProduces α β := by
  constructor
  · rintro ⟨run, hresult⟩
    refine ⟨g.unomegaSequence S run, ?_⟩
    rw [unomegaSequence_limitState]
    simpa using congrArg (g.unstate S) hresult
  · rintro ⟨run, hresult⟩
    refine ⟨g.omegaSequence S run, ?_⟩
    rw [omegaSequence_limitState]
    exact congrArg (g.state S) hresult

/-- **SL4.** The paper's finite-or-omega production relation is exactly invariant. -/
theorem produces_iff (S : System d Label) (α β : S.State) :
    (g.system S).Produces (g.state S α) (g.state S β) ↔ S.Produces α β := by
  unfold System.Produces
  rw [finiteProduces_iff, omegaProduces_iff]

/-- **SL4.** `S.Producible α ↔ (g•S).Producible (g•α)`. -/
theorem producible_iff (S : System d Label) (α : S.State) :
    (g.system S).Producible (g.state S α) ↔ S.Producible α := by
  change (g.system S).Produces (g.system S).seedState (g.state S α) ↔
    S.Produces S.seedState α
  rw [← state_seedState, produces_iff]

theorem producible_unstate_iff (S : System d Label) (β : (g.system S).State) :
    S.Producible (g.unstate S β) ↔ (g.system S).Producible β := by
  have h := (g.producible_iff S (g.unstate S β)).symm
  simpa using h

/-- **SL4.** Terminality is exactly invariant. -/
theorem terminal_iff (S : System d Label) (α : S.State) :
    (g.system S).Terminal (g.state S α) ↔ S.Terminal α := by
  constructor
  · intro h
    change ∀ β, ¬(g.system S).OneStep (g.state S α) β at h
    change ∀ β, ¬S.OneStep α β
    intro β hstep
    exact h (g.state S β) ((g.oneStep_iff S α β).mpr hstep)
  · intro h
    change ∀ β, ¬S.OneStep α β at h
    change ∀ β, ¬(g.system S).OneStep (g.state S α) β
    intro β hstep
    apply h (g.unstate S β)
    simpa using (g.oneStep_unstate_iff S (g.state S α) β).mpr hstep

/-- **SL4.** Producible terminal assemblies correspond bijectively. -/
def terminalEquiv (S : System d Label) :
    {α : S.State // S.Producible α ∧ S.Terminal α} ≃
      {β : (g.system S).State // (g.system S).Producible β ∧ (g.system S).Terminal β} where
  toFun α := ⟨g.state S α.1, (g.producible_iff S α.1).mpr α.2.1,
    (g.terminal_iff S α.1).mpr α.2.2⟩
  invFun β := ⟨g.unstate S β.1, by
    refine ⟨(g.producible_unstate_iff S β.1).mpr β.2.1, ?_⟩
    apply (g.terminal_iff S (g.unstate S β.1)).mp
    simpa using β.2.2⟩
  left_inv α := Subtype.ext (g.unstate_state S α.1)
  right_inv β := Subtype.ext (g.state_unstate S β.1)

/-! ## 7. Typed paths, rays, anchoring, conflicts and pump words -/

section Paths

variable {law : Model.InteractionLaw PortState}

theorem positiveRouteStep_map {a b : Node d PortState} (h : PositiveRouteStep law a b) :
    PositiveRouteStep law (g.node a) (g.node b) := by
  rcases h with ⟨e, hpos, hstr⟩
  refine ⟨g.dir e, ?_, ?_⟩
  · simp only [node_fst]
    rw [← g.pos_step, hpos]
  · simpa [node, g.bondStrength_tile] using hstr

/-- One oriented positive bond step is exactly invariant. -/
theorem positiveRouteStep_iff (a b : Node d PortState) :
    PositiveRouteStep law (g.node a) (g.node b) ↔ PositiveRouteStep law a b := by
  refine ⟨fun h => ?_, g.positiveRouteStep_map⟩
  simpa using g.symm.positiveRouteStep_map h

theorem positions_map (w : TypedWord d PortState) :
    TypedWord.positions (w.map g.node) = (TypedWord.positions w).map g.pos := by
  simp [TypedWord.positions, Function.comp_def]

/-- The image of a typed path: same order, every node mapped. -/
def path (P : TypedPath d law) : TypedPath d law where
  nodes := P.nodes.map g.node
  ne_nil := by simpa using P.ne_nil
  simple := by
    refine ⟨?_, ?_⟩
    · rw [positions_map]
      exact P.simple.1.map g.pos_injective
    · rw [List.isChain_map]
      exact P.simple.2.imp fun a b h => g.positiveRouteStep_map h

@[simp] theorem path_nodes (P : TypedPath d law) : (g.path P).nodes = P.nodes.map g.node :=
  rfl

theorem path_length (P : TypedPath d law) : (g.path P).nodes.length = P.nodes.length := by
  simp

theorem path_ext {P Q : TypedPath d law} (h : P.nodes = Q.nodes) : P = Q := by
  cases P
  cases Q
  simp only at h
  subst h
  rfl

@[simp]
theorem symm_path_path (P : TypedPath d law) : g.symm.path (g.path P) = P :=
  path_ext (by simp [List.map_map, Function.comp_def])

@[simp]
theorem path_symm_path (P : TypedPath d law) : g.path (g.symm.path P) = P :=
  path_ext (by simp [List.map_map, Function.comp_def])

theorem path_head (P : TypedPath d law) : (g.path P).head = g.node P.head := by
  simp [TypedPath.head, List.head_map]

theorem path_last (P : TypedPath d law) : (g.path P).last = g.node P.last := by
  simp [TypedPath.last, List.getLast_map]

theorem path_take (P : TypedPath d law) (n : ℕ) (hn : 0 < n) :
    (g.path P).take n hn = g.path (P.take n hn) :=
  path_ext (by simp [List.map_take])

/-- The image of a typed ray. -/
def ray (R : TypedRay d law) : TypedRay d law where
  node n := g.node (R.node n)
  injective := by
    intro m n h
    exact R.injective (g.pos_injective h)
  step n := g.positiveRouteStep_map (R.step n)

@[simp] theorem ray_node (R : TypedRay d law) (n : ℕ) : (g.ray R).node n = g.node (R.node n) :=
  rfl

theorem ray_ext {R Q : TypedRay d law} (h : R.node = Q.node) : R = Q := by
  cases R
  cases Q
  simp only at h
  subst h
  rfl

@[simp]
theorem symm_ray_ray (R : TypedRay d law) : g.symm.ray (g.ray R) = R :=
  ray_ext (by funext n; simp)

@[simp]
theorem ray_symm_ray (R : TypedRay d law) : g.ray (g.symm.ray R) = R :=
  ray_ext (by funext n; simp)

theorem ray_prefixPath (R : TypedRay d law) (n : ℕ) :
    (g.ray R).prefixPath n = g.path (R.prefixPath n) :=
  path_ext (by simp [List.map_map, Function.comp_def])

/-- A typed conflict is exactly invariant. -/
theorem conflict_iff (α : RawAssembly d PortState) (w : TypedWord d PortState) :
    TypedWord.Conflict (g.assembly α) (w.map g.node) ↔ TypedWord.Conflict α w := by
  constructor
  · rintro ⟨n, hn, t, ht, hne⟩
    rcases List.mem_map.mp hn with ⟨m, hm, rfl⟩
    refine ⟨m, hm, g.symm.tile t, ?_, ?_⟩
    · have h := congrArg (Option.map g.symm.tile) ht
      simpa [assembly, Option.map_map, Function.comp_def] using h
    · intro heq
      apply hne
      simp [← heq]
  · rintro ⟨n, hn, t, ht, hne⟩
    refine ⟨g.node n, List.mem_map.mpr ⟨n, hn, rfl⟩, g.tile t, ?_, ?_⟩
    · simp [ht]
    · intro heq
      exact hne (g.tile_injective heq)

/-- The pump word of an image path is the image of the pump word: the pumping vector is
transported by the linear part (P8-2 Step 8, `f(z + n v) = f(z) + n R v`). -/
theorem path_pumpWord (P : TypedPath d law) (i j : ℕ) (hij : i < j)
    (hj : j < P.nodes.length) :
    (g.path P).pumpWord i j hij (by simpa using hj) =
      fun n => g.node (P.pumpWord i j hij hj n) := by
  funext n
  unfold TypedPath.pumpWord
  by_cases hn : n ≤ i
  · simp [hn]
  · simp only [hn, dif_neg, not_false_eq_true, path_nodes, List.getElem_map]
    simp only [Node.translate, node, TypedPath.pumpVector, path_nodes, List.getElem_map,
      g.pos_translate, g.lin_nsmul, g.pos_sub_pos]

end Paths

section Anchored

/-- **SL4.** Anchoring of a typed path at a legal state is exactly invariant. -/
theorem anchored_iff (S : System d Label) (α : S.State) (parent : Node d (GluePort Label))
    (P : TypedPath d S.glue.interactionLaw) :
    Anchored (g.system S) (g.state S α) (g.node parent) (g.path P) ↔
      Anchored S α parent P := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (g.assembly_pos_eq_some_iff α.1 parent.1 parent.2).mp h.parent_occupied
    · have hs : PositiveRouteStep S.glue.interactionLaw (g.node parent) (g.node P.head) := by
        rw [← path_head]
        exact h.parent_step
      exact (g.positiveRouteStep_iff parent P.head).mp hs
    · intro n hn
      exact (g.tile_mem_tileSet_iff S.tileSet n.2).mp
        (h.inventory (g.node n) (List.mem_map.mpr ⟨n, hn, rfl⟩))
    · intro n hn
      exact (g.vacant_iff α.1 n.1).mp (h.vacant (g.node n) (List.mem_map.mpr ⟨n, hn, rfl⟩))
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (g.assembly_pos_eq_some_iff α.1 parent.1 parent.2).mpr h.parent_occupied
    · show PositiveRouteStep S.glue.interactionLaw (g.node parent) (g.path P).head
      rw [path_head]
      exact (g.positiveRouteStep_iff parent P.head).mpr h.parent_step
    · intro n hn
      rcases List.mem_map.mp hn with ⟨m, hm, rfl⟩
      exact (g.tile_mem_tileSet_iff S.tileSet m.2).mpr (h.inventory m hm)
    · intro n hn
      rcases List.mem_map.mp hn with ⟨m, hm, rfl⟩
      exact (g.vacant_iff α.1 m.1).mpr (h.vacant m hm)

/-- **SL4.** Producible (seed-anchored) paths correspond: `P` is anchored at the seed of
`S` through `parent` iff its image is anchored at the seed of the image system through the
image parent. -/
theorem seedAnchored_iff (S : System d Label) (parent : Node d (GluePort Label))
    (P : TypedPath d S.glue.interactionLaw) :
    SeedAnchored (g.system S) (g.node parent) (g.path P) ↔ SeedAnchored S parent P :=
  g.anchored_iff S S.seedState parent P

/-- **SL4.** Anchoring of a typed ray is exactly invariant. -/
theorem rayAnchored_iff (S : System d Label) (α : S.State) (parent : Node d (GluePort Label))
    (R : TypedRay d S.glue.interactionLaw) :
    RayAnchored (g.system S) (g.state S α) (g.node parent) (g.ray R) ↔
      RayAnchored S α parent R := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (g.assembly_pos_eq_some_iff α.1 parent.1 parent.2).mp h.parent_occupied
    · exact (g.positiveRouteStep_iff parent (R.node 0)).mp h.parent_step
    · intro n
      exact (g.tile_mem_tileSet_iff S.tileSet _).mp (h.inventory n)
    · intro n
      exact (g.vacant_iff α.1 _).mp (h.vacant n)
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (g.assembly_pos_eq_some_iff α.1 parent.1 parent.2).mpr h.parent_occupied
    · exact (g.positiveRouteStep_iff parent (R.node 0)).mpr h.parent_step
    · intro n
      exact (g.tile_mem_tileSet_iff S.tileSet _).mpr (h.inventory n)
    · intro n
      exact (g.vacant_iff α.1 _).mpr (h.vacant n)

/-- Inventory membership read through the inverse tile map. -/
theorem symm_tile_mem_iff (S : System d Label) (t : TileType d (GluePort Label)) :
    g.symm.tile t ∈ S.tileSet ↔ t ∈ (g.system S).tileSet := by
  have h := g.tile_mem_tileSet_iff S.tileSet (g.symm.tile t)
  rw [tile_symm_tile] at h
  exact h.symm

/-- **SL4.** Anchoring of an arbitrary ray of the image system, read back through the
inverse maps. -/
theorem rayAnchored_unstate_iff (S : System d Label) (β : (g.system S).State)
    (parent : Node d (GluePort Label)) (Q : TypedRay d (g.system S).glue.interactionLaw) :
    RayAnchored S (g.unstate S β) (g.symm.node parent) (g.symm.ray Q) ↔
      RayAnchored (g.system S) β parent Q := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (g.symm.assembly_pos_eq_some_iff β.1 parent.1 parent.2).mp h.parent_occupied
    · exact (g.symm.positiveRouteStep_iff parent (Q.node 0)).mp h.parent_step
    · intro n
      exact (g.symm_tile_mem_iff S _).mp (h.inventory n)
    · intro n
      exact (g.symm.vacant_iff β.1 _).mp (h.vacant n)
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (g.symm.assembly_pos_eq_some_iff β.1 parent.1 parent.2).mpr h.parent_occupied
    · exact (g.symm.positiveRouteStep_iff parent (Q.node 0)).mpr h.parent_step
    · intro n
      exact (g.symm_tile_mem_iff S _).mpr (h.inventory n)
    · intro n
      exact (g.symm.vacant_iff β.1 _).mpr (h.vacant n)

end Anchored

end LatticeSymmetry

/-! ## 8. The planar group: translations and the eight symmetries of the square -/

namespace LatticeSymmetry

/-- Translation by `v` (identity permutation, positive signs). -/
def translation {d : ℕ} (v : Position d) : LatticeSymmetry d :=
  ⟨Equiv.refl _, fun _ => .positive, v⟩

@[simp]
theorem translation_pos {d : ℕ} (v p : Position d) :
    (translation v).pos p = Position.translate v p := by
  funext i
  simp [translation, Position.translate, AxisSign.coefficient, add_comm]

@[simp]
theorem translation_tile {d : ℕ} {PortState : Type*} (v : Position d)
    (t : TileType d PortState) : (translation v).tile t = t := by
  funext e
  rfl

/-- The eight elements of the dihedral group D4 acting on `ℤ²`, as `(k, m)`: first the
reflection `x ↦ −x` when `m`, then the counterclockwise rotation by `k · 90°`.
Rows `(perm, sign 0, sign 1)`: `(0,f) = id`, `(1,f) = (x,y) ↦ (−y,x)`,
`(2,f) = (x,y) ↦ (−x,−y)`, `(3,f) = (x,y) ↦ (y,−x)`, `(0,t) = (x,y) ↦ (−x,y)`,
`(1,t) = (x,y) ↦ (−y,−x)`, `(2,t) = (x,y) ↦ (x,−y)`, `(3,t) = (x,y) ↦ (y,x)`. -/
def d4 : Fin 4 × Bool → LatticeSymmetry 2
  | (0, false) => ⟨Equiv.refl _, ![.positive, .positive], 0⟩
  | (1, false) => ⟨Equiv.swap 0 1, ![.negative, .positive], 0⟩
  | (2, false) => ⟨Equiv.refl _, ![.negative, .negative], 0⟩
  | (3, false) => ⟨Equiv.swap 0 1, ![.positive, .negative], 0⟩
  | (0, true) => ⟨Equiv.refl _, ![.negative, .positive], 0⟩
  | (1, true) => ⟨Equiv.swap 0 1, ![.negative, .negative], 0⟩
  | (2, true) => ⟨Equiv.refl _, ![.positive, .negative], 0⟩
  | (3, true) => ⟨Equiv.swap 0 1, ![.positive, .positive], 0⟩

/-- The four rotations (counterclockwise by `k · 90°`). -/
def rotation (k : Fin 4) : LatticeSymmetry 2 := d4 (k, false)

theorem d4_shift (km : Fin 4 × Bool) : (d4 km).shift = 0 := by
  rcases km with ⟨k, m⟩
  fin_cases k <;> cases m <;> rfl

/-- The only permutations of two coordinates. -/
theorem perm_fin_two (σ : Equiv.Perm (Fin 2)) : σ = Equiv.refl _ ∨ σ = Equiv.swap 0 1 := by
  rcases Fin.exists_fin_two.mp ⟨σ 0, rfl⟩ with h0 | h0
  · left
    have h1 : σ 1 = 1 := by
      have hne : σ 1 ≠ σ 0 := fun h => absurd (σ.injective h) (by decide)
      rw [h0] at hne
      revert hne
      generalize σ 1 = x
      fin_cases x <;> simp
    ext i
    fin_cases i <;> simp [h0, h1]
  · right
    have h1 : σ 1 = 0 := by
      have hne : σ 1 ≠ σ 0 := fun h => absurd (σ.injective h) (by decide)
      rw [h0] at hne
      revert hne
      generalize σ 1 = x
      fin_cases x <;> simp
    ext i
    fin_cases i <;> simp [h0, h1]

/-- **SL4.** Every shift-free symmetry of `ℤ²` is one of the eight elements of `d4`. -/
theorem exists_d4 (g : LatticeSymmetry 2) (hshift : g.shift = 0) : ∃ km, d4 km = g := by
  obtain ⟨perm, sign, shift⟩ := g
  simp only at hshift
  subst hshift
  have hsign : sign = ![sign 0, sign 1] := by
    funext i
    fin_cases i <;> rfl
  rcases perm_fin_two perm with rfl | rfl <;> rw [hsign] <;>
    cases sign 0 <;> cases sign 1
  · exact ⟨(2, false), rfl⟩
  · exact ⟨(0, true), rfl⟩
  · exact ⟨(2, true), rfl⟩
  · exact ⟨(0, false), rfl⟩
  · exact ⟨(1, true), rfl⟩
  · exact ⟨(1, false), rfl⟩
  · exact ⟨(3, false), rfl⟩
  · exact ⟨(3, true), rfl⟩

/-- **SL4.** The eight elements of `d4` are distinct, already as maps of positions. -/
theorem d4_injective : Function.Injective (fun km => (d4 km).pos) := by
  intro a b h
  have h1 := congrFun (congrFun h ![1, 2]) 0
  have h2 := congrFun (congrFun h ![1, 2]) 1
  rcases a with ⟨a, ma⟩
  rcases b with ⟨b, mb⟩
  fin_cases a <;> cases ma <;> fin_cases b <;> cases mb <;>
    simp [d4, AxisSign.coefficient] at h1 h2 ⊢

/-- The two shift-free symmetries that send a vector to one with first coordinate
`± v a`: the rotation used in the proof of Theorem 1.1 sends the side first hit to the
east (P8-2 Step 5 table: east `id`, north `(x,y) ↦ (y,−x)`, west `(x,y) ↦ (−x,−y)`,
south `(x,y) ↦ (−y,x)`). -/
def toEast : Fin 2 → AxisSign → Fin 4
  | 0, .positive => 0
  | 0, .negative => 2
  | 1, .positive => 3
  | 1, .negative => 1

theorem rotation_toEast_pos_zero (a : Fin 2) (s : AxisSign) (v : Position 2) :
    (rotation (toEast a s)).pos v 0 = s.coefficient * v a := by
  fin_cases a <;> cases s <;>
    simp [rotation, toEast, d4, AxisSign.coefficient]

/-- The rotation `toEast a s` reads its second target coordinate from the axis other than
`a`. -/
theorem rotation_toEast_perm_symm_one (a : Fin 2) (s : AxisSign) :
    (rotation (toEast a s)).perm.symm 1 ≠ a := by
  fin_cases a <;> cases s <;> simp [rotation, toEast, d4]

/-- A shift-free symmetry fixes the origin. -/
theorem pos_zero {d : ℕ} (g : LatticeSymmetry d) (hshift : g.shift = 0) : g.pos 0 = 0 := by
  funext i
  simp [hshift]

/-! ## 9. Visibility (VIS0) is transported

The obstacle carrier of MRW20 (`Geometry.Planar.VisibleFrom`, microgrid of scale four) is
transported when the bond, the viewing direction and the whole obstacle set are mapped
together (P8-2 Step 6: "a visibility ray g + λd maps to f(g) + λRd").  This generalizes
`Geometry.Planar.visible_signTransport` (one coordinate reflection) to every planar lattice
symmetry, rotations and translations included. -/

open Geometry.Planar

/-- Coordinates of a microgrid point. -/
def pointVec (x : Point) : Position 2 := ![x.1, x.2]

@[simp] theorem pointVec_zero (x : Point) : pointVec x 0 = x.1 := rfl

@[simp] theorem pointVec_one (x : Point) : pointVec x 1 = x.2 := rfl

@[simp]
theorem pointVec_ofPosition (p : Position 2) : pointVec (Point.ofPosition p) = p := by
  funext i
  fin_cases i <;> rfl

@[simp]
theorem ofPosition_pointVec (x : Point) : Point.ofPosition (pointVec x) = x := rfl

/-- The same symmetry at microgrid scale four (translation part multiplied by four). -/
def scale4 (g : LatticeSymmetry 2) : LatticeSymmetry 2 :=
  ⟨g.perm, g.sign, fun i => 4 * g.shift i⟩

/-- The action on microgrid points. -/
def point (g : LatticeSymmetry 2) (x : Point) : Point :=
  Point.ofPosition (g.scale4.pos (pointVec x))

@[simp]
theorem point_fst (g : LatticeSymmetry 2) (x : Point) :
    (g.point x).1 = (g.sign 0).coefficient * pointVec x (g.perm.symm 0) + 4 * g.shift 0 := rfl

@[simp]
theorem point_snd (g : LatticeSymmetry 2) (x : Point) :
    (g.point x).2 = (g.sign 1).coefficient * pointVec x (g.perm.symm 1) + 4 * g.shift 1 := rfl

theorem point_surjective (g : LatticeSymmetry 2) : Function.Surjective g.point := by
  intro x
  refine ⟨Point.ofPosition (g.scale4.symm.pos (pointVec x)), ?_⟩
  simp only [point, pointVec_ofPosition, pos_symm_pos, ofPosition_pointVec]

theorem pointVec_scale4Position (p : Position 2) :
    pointVec (scale4Position p) = fun j => 4 * p j := by
  funext j
  fin_cases j <;> rfl

theorem pointVec_scale4Midpoint (p q : Position 2) :
    pointVec (scale4Midpoint p q) = fun j => 2 * (p j + q j) := by
  funext j
  fin_cases j <;> rfl

theorem scale4Position_pos (g : LatticeSymmetry 2) (p : Position 2) :
    scale4Position (g.pos p) = g.point (scale4Position p) := by
  apply Prod.ext <;> simp only [point_fst, point_snd] <;> rw [pointVec_scale4Position] <;>
    simp only [scale4Position, pos_apply] <;> ring

theorem scale4Midpoint_pos (g : LatticeSymmetry 2) (p q : Position 2) :
    scale4Midpoint (g.pos p) (g.pos q) = g.point (scale4Midpoint p q) := by
  apply Prod.ext <;> simp only [point_fst, point_snd] <;> rw [pointVec_scale4Midpoint] <;>
    simp only [scale4Midpoint, pos_apply] <;> ring

theorem stepVector_dir_fst (g : LatticeSymmetry 2) (e : Direction 2) :
    (stepVector (g.dir e)).1 = (g.sign 0).coefficient *
        pointVec (stepVector e) (g.perm.symm 0) := by
  show (g.dir e).step 0 = _
  rw [g.dir_step e, show pointVec (stepVector e) = e.step from pointVec_ofPosition e.step]
  rfl

theorem stepVector_dir_snd (g : LatticeSymmetry 2) (e : Direction 2) :
    (stepVector (g.dir e)).2 = (g.sign 1).coefficient *
        pointVec (stepVector e) (g.perm.symm 1) := by
  show (g.dir e).step 1 = _
  rw [g.dir_step e, show pointVec (stepVector e) = e.step from pointVec_ofPosition e.step]
  rfl

/-- `x` lies between `a` and `b` (the coordinate form of `OnSegment`). -/
def Between (a b x : ℤ) : Prop := (a ≤ x ∧ x ≤ b) ∨ (b ≤ x ∧ x ≤ a)

theorem onSegment_iff_between (a b x : Point) :
    OnSegment a b x ↔ Between a.1 b.1 x.1 ∧ Between a.2 b.2 x.2 := Iff.rfl

theorem between_affine (s : AxisSign) (t a b x : ℤ) :
    Between (s.coefficient * a + t) (s.coefficient * b + t) (s.coefficient * x + t) ↔
      Between a b x := by
  unfold Between
  cases s <;> simp only [AxisSign.coefficient] <;> constructor <;> intro h <;> omega

theorem ray_coord_affine (s : AxisSign) (t m x k v : ℤ) :
    s.coefficient * x + t = s.coefficient * m + t + k * (s.coefficient * v) ↔
      x = m + k * v := by
  cases s <;> simp only [AxisSign.coefficient] <;> constructor <;> intro h <;> linarith

theorem onSegment_point_iff (g : LatticeSymmetry 2) (a b x : Point) :
    OnSegment (g.point a) (g.point b) (g.point x) ↔ OnSegment a b x := by
  rw [onSegment_iff_between, onSegment_iff_between]
  simp only [point_fst, point_snd, between_affine]
  rcases perm_fin_two g.perm with h | h <;> rw [h]
  · simp
  · simp only [Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right, pointVec_zero,
      pointVec_one]
    exact and_comm

theorem onOpenRay_point_iff (g : LatticeSymmetry 2) (m : Point) (e : Direction 2)
    (x : Point) : OnOpenRay (g.point m) (g.dir e) (g.point x) ↔ OnOpenRay m e x := by
  unfold OnOpenRay
  simp only [point_fst, point_snd, stepVector_dir_fst, stepVector_dir_snd, ray_coord_affine]
  rcases perm_fin_two g.perm with h | h <;> rw [h]
  · simp
  · simp only [Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right, pointVec_zero,
      pointVec_one]
    exact exists_congr fun k => and_congr_right fun _ => and_comm

/-- The action on obstacle segments (both endpoints). -/
def segment {d : ℕ} (g : LatticeSymmetry d) (s : Position d × Position d) :
    Position d × Position d :=
  (g.pos s.1, g.pos s.2)

@[simp]
theorem symm_segment_segment {d : ℕ} (g : LatticeSymmetry d) (s : Position d × Position d) :
    g.symm.segment (g.segment s) = s := by
  simp [segment]

theorem visibleFrom_map (g : LatticeSymmetry 2) {O : Set Segment} {e : Direction 2}
    {p q : Position 2} (h : VisibleFrom O e p q) :
    VisibleFrom (g.segment '' O) (g.dir e) (g.pos p) (g.pos q) := by
  rintro s ⟨s₀, hs₀, rfl⟩ x hx hhit
  obtain ⟨y, rfl⟩ := g.point_surjective x
  rw [scale4Midpoint_pos, onOpenRay_point_iff] at hx
  apply h s₀ hs₀ y hx
  unfold SegmentHits at hhit ⊢
  simp only [segment] at hhit
  rwa [scale4Position_pos, scale4Position_pos, onSegment_point_iff] at hhit

/-- **SL4 (visibility).**  `VisibleFrom` is exactly invariant when the bond, the viewing
direction and the obstacle set are transported together by any planar lattice symmetry. -/
theorem visibleFrom_iff (g : LatticeSymmetry 2) (O : Set Segment) (e : Direction 2)
    (p q : Position 2) :
    VisibleFrom (g.segment '' O) (g.dir e) (g.pos p) (g.pos q) ↔ VisibleFrom O e p q := by
  refine ⟨fun h => ?_, g.visibleFrom_map⟩
  have h' := g.symm.visibleFrom_map h
  simpa [Set.image_image] using h'

end LatticeSymmetry

/-! ## 10. Non-vacuity

A one-type planar system: one tile type with glue `()` of strength one on every side,
the seed one tile at the origin, temperature one.  The horizontal path
`(1,0), (2,0), (3,0)` is anchored at the seed; its image under the quarter turn
`rotation 1` is the vertical path `(0,1), (0,2), (0,3)`, anchored at the image seed.
Horizontal width two becomes vertical height two. -/

namespace Example

open LatticeSymmetry

/-- The tile type with glue `()` on all four sides. -/
def allTile : TileType 2 (GluePort Unit) := fun _ => some ()

/-- The point `(x, y)`. -/
def pt2 (x y : ℤ) : Position 2 := ![x, y]

/-- One seed tile at the origin. -/
def seedRaw : RawAssembly 2 (GluePort Unit) := fun p => if p = pt2 0 0 then some allTile else none

theorem seedRaw_support : seedRaw.support = {pt2 0 0} := by
  ext p
  by_cases hp : p = pt2 0 0 <;> simp [seedRaw, hp]

/-- The one-type temperature-one planar system. -/
def planeSystem : System 2 Unit where
  glue := ⟨fun _ => 1⟩
  tileSet := {allTile}
  seed := seedRaw
  temperature := 1
  temperature_pos := Nat.one_pos
  seed_finite := by rw [seedRaw_support]; exact Set.finite_singleton _
  seed_isAssembly := by
    refine ⟨⟨pt2 0 0, by simp [seedRaw_support]⟩, ?_⟩
    intro x hx y hy
    rw [seedRaw_support] at hx hy
    rw [hx, hy]
  seed_usesOnly := by
    intro p t ht
    by_cases hp : p = pt2 0 0 <;> simp [seedRaw, hp] at ht
    simp [← ht]
  seed_stable := by
    intro side hcut
    exfalso
    rcases hcut with ⟨⟨a, ha, hfa⟩, ⟨b, hb, htb⟩⟩
    rw [seedRaw_support] at ha hb
    rw [Set.mem_singleton_iff] at ha hb
    subst ha hb
    rw [hfa] at htb
    exact Bool.false_ne_true htb

theorem allTile_step (x y : ℤ) :
    PositiveRouteStep planeSystem.glue.interactionLaw (pt2 x y, allTile)
      (pt2 (x + 1) y, allTile) := by
  refine ⟨⟨0, AxisSign.negative⟩, ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [pt2, Position.translate, Direction.step, AxisSign.coefficient]
  · simp [bondStrength, planeSystem, allTile, GluePhysics.interactionLaw, GluePhysics.bond]

/-- The horizontal path `(1,0), (2,0), (3,0)`. -/
def east3 : TypedPath 2 planeSystem.glue.interactionLaw where
  nodes := [(pt2 1 0, allTile), (pt2 2 0, allTile), (pt2 3 0, allTile)]
  ne_nil := by simp
  simple := by
    refine ⟨?_, ?_⟩
    · simp [TypedWord.positions, pt2]
    · refine List.IsChain.cons_cons ?_ (List.IsChain.cons_cons ?_ (List.isChain_singleton _))
      · simpa using allTile_step 1 0
      · simpa using allTile_step 2 0

theorem east3_seedAnchored : SeedAnchored planeSystem (pt2 0 0, allTile) east3 where
  parent_occupied := by simp [System.seedState, planeSystem, seedRaw]
  parent_step := by simpa [east3, TypedPath.head] using allTile_step 0 0
  inventory := by
    intro n hn
    simp [east3] at hn
    rcases hn with rfl | rfl | rfl <;> simp [planeSystem]
  vacant := by
    intro n hn
    simp [east3] at hn
    rcases hn with rfl | rfl | rfl <;>
      simp [Configuration.Vacant, System.seedState, planeSystem, seedRaw, pt2]

/-- The quarter turn sends `(x, y)` to `(−y, x)`. -/
theorem rotation_one_pt2 (x y : ℤ) : (rotation 1).pos (pt2 x y) = pt2 (-y) x := by
  funext i
  fin_cases i <;> simp [rotation, d4, pt2, AxisSign.coefficient]

/-- `allTile` has all sides equal, so it is fixed by every symmetry. -/
theorem tile_allTile (g : LatticeSymmetry 2) : g.tile allTile = allTile := rfl

/-- The image path is the vertical path `(0,1), (0,2), (0,3)`, and it is a producible
path of the image system. -/
example : ((rotation 1).path east3).nodes =
      [(pt2 0 1, allTile), (pt2 0 2, allTile), (pt2 0 3, allTile)] ∧
    SeedAnchored ((rotation 1).system planeSystem) (pt2 0 0, allTile)
      ((rotation 1).path east3) := by
  refine ⟨?_, ?_⟩
  · simp [east3, node, rotation_one_pt2, tile_allTile]
  · have h := ((rotation 1).seedAnchored_iff planeSystem (pt2 0 0, allTile) east3).mpr
      east3_seedAnchored
    simpa [node, rotation_one_pt2, tile_allTile] using h

/-- Width two (along axis `0`) of `east3` becomes height two (along axis `1`) of its
quarter-turn image, with width zero. -/
example : (east3.nodes.getLast (by simp [east3])).1 0 - (east3.head).1 0 = 2 ∧
    (((rotation 1).path east3).last).1 1 - (((rotation 1).path east3).head).1 1 = 2 ∧
    (((rotation 1).path east3).last).1 0 - (((rotation 1).path east3).head).1 0 = 0 := by
  simp [east3, TypedPath.last, TypedPath.head, LatticeSymmetry.path, node, rotation, d4,
    pt2, AxisSign.coefficient]

/-- `|T|` and `|σ|` are unchanged by the quarter turn. -/
example : ((rotation 1).system planeSystem).tileSet.card = 1 ∧
    ((rotation 1).system planeSystem).seed.support.ncard = 1 := by
  rw [card_tileSet_system, ncard_seed_system]
  simp [planeSystem, seedRaw_support]

end Example

end Transport2D
end ATAM
end Tile
