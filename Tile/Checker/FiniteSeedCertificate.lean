/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.Connectivity
public import Tile.ATAM.System

@[expose] public section


/-!
# Reflected certificates for finite physical seeds

A compiler should emit finite physical data, not proofs that its output is a
legal stable seed.  This file checks a physical manifest together with a rooted
positive-bond spanning tree.  Successful computation is reflected into finite
support, inventory use, binding connectivity, `IsAssembly`, and temperature-one
stability.

Logical roles are absent.  Repeated manifest claims are accepted exactly when
their extensional physical tile values agree.
-/

namespace Tile
namespace Checker
namespace FiniteSeed

open Tile.ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

abbrev PhysicalTile (d : ℕ) (Label : Type*) :=
  TileType d (GluePort Label)

/-- One finite compiler claim about a physical seed cell. -/
structure SeedCell (d : ℕ) (Label : Type*) where
  position : Geometry.Position d
  tile : PhysicalTile d Label
  deriving DecidableEq

abbrev Manifest (d : ℕ) (Label : Type*) := List (SeedCell d Label)

namespace Manifest

/-- Materialize a manifest as a raw configuration.  Later list entries are
placed first; value consistency makes duplicate claims order-independent. -/
def raw : Manifest d Label → RawAssembly d (GluePort Label)
  | [] => Configuration.empty
  | cell :: rest => (raw rest).place cell.position cell.tile

/-- The distinct coordinates named by the manifest. -/
def supportFinset (manifest : Manifest d Label) :
    Finset (Geometry.Position d) :=
  (manifest.map SeedCell.position).toFinset

omit [DecidableEq Label] in
theorem support_raw (manifest : Manifest d Label) :
    manifest.raw.support =
      (manifest.supportFinset : Set (Geometry.Position d)) := by
  induction manifest with
  | nil => simp [raw, supportFinset, Configuration.empty,
      Configuration.support]
  | cons cell rest ih =>
      rw [raw, Configuration.support_place, ih]
      ext position
      simp [supportFinset]

omit [DecidableEq Label] in
theorem finite_support (manifest : Manifest d Label) :
    manifest.raw.support.Finite := by
  rw [support_raw]
  exact Finset.finite_toSet manifest.supportFinset

/-- Repeated coordinate claims agree as extensional physical tiles. -/
def ValueConsistent (manifest : Manifest d Label) : Prop :=
  ∀ ⦃first⦄, first ∈ manifest → ∀ ⦃second⦄, second ∈ manifest →
    first.position = second.position → first.tile = second.tile

/-- Quadratic reflected consistency check.  Compiler manifests are small
enough that keeping this simple table is preferable to adding a map invariant. -/
def valueConsistentB (manifest : Manifest d Label) : Bool :=
  manifest.all fun first => manifest.all fun second =>
    decide (first.position ≠ second.position ∨ first.tile = second.tile)

theorem valueConsistentB_eq_true_iff (manifest : Manifest d Label) :
    manifest.valueConsistentB = true ↔ manifest.ValueConsistent := by
  simp only [valueConsistentB, List.all_eq_true, decide_eq_true_eq,
    ValueConsistent]
  constructor
  · intro h first hfirst second hsecond hposition
    rcases h first hfirst second hsecond with hne | heq
    · exact (hne hposition).elim
    · exact heq
  · intro h first hfirst second hsecond
    by_cases hposition : first.position = second.position
    · exact Or.inr (h hfirst hsecond hposition)
    · exact Or.inl hposition

omit [DecidableEq Label] in
/-- A manifest with no repeated coordinates is value-consistent without
running the quadratic reflected comparison. -/
theorem valueConsistent_of_position_nodup
    {manifest : Manifest d Label}
    (hnodup : (manifest.map SeedCell.position).Nodup) :
    manifest.ValueConsistent := by
  intro first hfirst second hsecond hposition
  induction manifest with
  | nil => simp at hfirst
  | cons head tail ih =>
      simp only [List.map_cons, List.nodup_cons] at hnodup
      simp only [List.mem_cons] at hfirst hsecond
      rcases hfirst with rfl | hfirst
      · rcases hsecond with rfl | hsecond
        · rfl
        · exfalso
          apply hnodup.1
          rw [hposition]
          exact List.mem_map_of_mem hsecond
      · rcases hsecond with rfl | hsecond
        · exfalso
          apply hnodup.1
          rw [← hposition]
          exact List.mem_map_of_mem hfirst
        · exact ih hnodup.2 hfirst hsecond

omit [DecidableEq Label] in
/-- A member of a coordinate-injective manifest is materialized at its named
position with its exact tile value. -/
theorem raw_apply_of_mem_of_position_nodup
    {manifest : Manifest d Label} {cell : SeedCell d Label}
    (hcell : cell ∈ manifest)
    (hnodup : (manifest.map SeedCell.position).Nodup) :
    manifest.raw cell.position = some cell.tile := by
  induction manifest with
  | nil => simp at hcell
  | cons head tail ih =>
      simp only [List.mem_cons] at hcell
      simp only [List.map_cons, List.nodup_cons] at hnodup
      rw [raw]
      rcases hcell with rfl | htail
      · exact Configuration.place_same _ _ _
      · have hne : cell.position ≠ head.position := by
          intro equality
          apply hnodup.1
          rw [← equality]
          exact List.mem_map_of_mem htail
        rw [Configuration.place_of_ne _ _ hne]
        exact ih htail hnodup.2

omit [DecidableEq Label] in
/-- A coordinate absent from a manifest's position list remains vacant in its
materialized raw assembly. -/
theorem raw_apply_none_of_not_mem_position
    (manifest : Manifest d Label) (position : Geometry.Position d)
    (hposition : position ∉ manifest.map SeedCell.position) :
    manifest.raw position = none := by
  induction manifest with
  | nil => simp [raw, Configuration.empty]
  | cons head tail ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hposition
      rw [raw, Configuration.place_of_ne _ _ hposition.1]
      exact ih hposition.2

omit [DecidableEq Label] in
/-- For a cell in the left manifest, the appended manifest's raw agrees with
the left manifest's raw at that cell's position. -/
theorem raw_append_left
    {manifest1 manifest2 : Manifest d Label}
    (hnodup : ((manifest1 ++ manifest2).map SeedCell.position).Nodup)
    {cell : SeedCell d Label} (hmem : cell ∈ manifest1) :
    (manifest1 ++ manifest2).raw cell.position =
      manifest1.raw cell.position := by
  have hnodup1 : (manifest1.map SeedCell.position).Nodup := by
    have h := hnodup; rw [List.map_append] at h; exact h.of_append_left
  exact (raw_apply_of_mem_of_position_nodup
    (List.mem_append_left manifest2 hmem) hnodup).trans
    (raw_apply_of_mem_of_position_nodup hmem hnodup1).symm

omit [DecidableEq Label] in
/-- If the left manifest places a tile at position `p`, the appended manifest
places the same tile there (positions are disjoint by nodup). -/
theorem raw_append_ext
    {manifest1 manifest2 : Manifest d Label}
    (hnodup : ((manifest1 ++ manifest2).map SeedCell.position).Nodup)
    {p : Geometry.Position d} {tile : PhysicalTile d Label}
    (h : manifest1.raw p = some tile) :
    (manifest1 ++ manifest2).raw p = some tile := by
  induction manifest1 with
  | nil => simp [raw, Configuration.empty] at h
  | cons cell rest ih =>
    rw [raw] at h
    rw [List.cons_append, raw]
    by_cases heq : cell.position = p
    · subst p
      rw [Configuration.place_same] at h ⊢
      exact h
    · have hne : p ≠ cell.position := Ne.symm heq
      rw [Configuration.place_of_ne _ _ hne] at h ⊢
      have hnodup' : ((rest ++ manifest2).map SeedCell.position).Nodup := by
        have := hnodup; simp only [List.cons_append, List.map_cons,
          List.nodup_cons] at this; exact this.2
      exact ih hnodup' h

/-- Every physical tile claimed by the manifest belongs to an inventory. -/
def TilesIn (tileSet : Finset (PhysicalTile d Label))
    (manifest : Manifest d Label) : Prop :=
  ∀ cell ∈ manifest, cell.tile ∈ tileSet

def tilesInB (tileSet : Finset (PhysicalTile d Label))
    (manifest : Manifest d Label) : Bool :=
  manifest.all fun cell => decide (cell.tile ∈ tileSet)

theorem tilesInB_eq_true_iff (tileSet : Finset (PhysicalTile d Label))
    (manifest : Manifest d Label) :
    manifest.tilesInB tileSet = true ↔ manifest.TilesIn tileSet := by
  simp [tilesInB, TilesIn]

theorem usesOnly {tileSet : Finset (PhysicalTile d Label)}
    {manifest : Manifest d Label} (htiles : manifest.TilesIn tileSet) :
    UsesOnly tileSet manifest.raw := by
  induction manifest with
  | nil =>
      intro position tile hvalue
      simp [raw, Configuration.empty] at hvalue
  | cons cell rest ih =>
      apply System.usesOnly_place
      · apply ih
        intro other hother
        exact htiles other (List.Mem.tail cell hother)
      · exact htiles cell (List.Mem.head rest)

end Manifest

/-! ## Rooted positive-bond tree -/

/-- A parent position and the direction from it to the child. -/
structure ParentStep (d : ℕ) where
  parent : Geometry.Position d
  direction : Geometry.Direction d
  deriving DecidableEq

/-- Distinct support positions in rooted discovery order, with one parent
record aligned to every non-root position. -/
structure SpanningTreeCert (d : ℕ) where
  order : List (Geometry.Position d)
  parents : List (ParentStep d)
  deriving DecidableEq

/-- Check one actual positive-bond edge from an already discovered parent. -/
def parentStepOKB (law : Model.InteractionLaw (GluePort Label))
    (seed : RawAssembly d (GluePort Label))
    (seen : Finset (Geometry.Position d))
    (child : Geometry.Position d) (step : ParentStep d) : Bool :=
  match seed step.parent, seed child with
  | some parentTile, some childTile =>
      decide (step.parent ∈ seen) &&
        decide (child = Geometry.Position.translate step.direction.step
          step.parent) &&
        decide (0 < bondStrength law parentTile childTile step.direction)
  | _, _ => false

omit [DecidableEq Label] in
theorem parentStepOKB_eq_true_iff
    (law : Model.InteractionLaw (GluePort Label))
    (seed : RawAssembly d (GluePort Label))
    (seen : Finset (Geometry.Position d))
    (child : Geometry.Position d) (step : ParentStep d) :
    parentStepOKB law seed seen child step = true ↔
      ∃ parentTile childTile,
        seed step.parent = some parentTile ∧
        seed child = some childTile ∧
        ((step.parent ∈ seen ∧
          child = Geometry.Position.translate step.direction.step step.parent) ∧
          0 < bondStrength law parentTile childTile step.direction) := by
  unfold parentStepOKB
  split <;> simp_all [Bool.and_eq_true]

omit [DecidableEq Label] in
/-- Successful local checking supplies an edge of the actual positive binding
graph, with both endpoints in the seed support. -/
theorem parentStepOKB_restrictedEdge
    {law : Model.InteractionLaw (GluePort Label)}
    {seed : RawAssembly d (GluePort Label)}
    {seen : Finset (Geometry.Position d)}
    {child : Geometry.Position d} {step : ParentStep d}
    (hcheck : parentStepOKB law seed seen child step = true) :
    step.parent ∈ seen ∧
      Geometry.RestrictedEdge (Bonded law seed) seed.support
        step.parent child := by
  rcases (parentStepOKB_eq_true_iff law seed seen child step).mp hcheck with
    ⟨parentTile, childTile, hparent, hchild, ⟨hseen, hposition⟩, hbond⟩
  refine ⟨hseen, ?_, ?_, ?_⟩
  · simp [Configuration.support, hparent]
  · simp [Configuration.support, hchild]
  · refine ⟨Geometry.Face.based step.parent step.direction, rfl, ?_, ?_⟩
    · simpa using hposition.symm
    · unfold PositiveBond faceStrength
      simp only [Geometry.Face.based_cell, Geometry.Face.based_neighbor,
        Geometry.Face.based_direction, hparent]
      rw [← hposition, hchild]
      exact hbond

omit [DecidableEq Label] in
/-- `parentStepOKB` is preserved when the raw assembly is extended to a larger
one that agrees at all occupied positions. -/
theorem parentStepOKB_mono_raw_ext
    {law : Model.InteractionLaw (GluePort Label)}
    {old new : RawAssembly d (GluePort Label)}
    (hext : ∀ p tile, old p = some tile → new p = some tile)
    {s : Finset (Geometry.Position d)}
    {child : Geometry.Position d}
    {step : ParentStep d}
    (h : parentStepOKB law old s child step = true) :
    parentStepOKB law new s child step = true := by
  rcases (parentStepOKB_eq_true_iff law old s child step).mp h with
    ⟨pt, ct, hold_p, hold_c, hconds⟩
  exact (parentStepOKB_eq_true_iff law new s child step).mpr
    ⟨pt, ct, hext _ _ hold_p, hext _ _ hold_c, hconds⟩

/-- Check the remainder of a rooted discovery order. -/
def walkOKB (law : Model.InteractionLaw (GluePort Label))
    (seed : RawAssembly d (GluePort Label)) :
    Finset (Geometry.Position d) → List (Geometry.Position d) →
      List (ParentStep d) → Bool
  | _, [], [] => true
  | seen, child :: children, step :: steps =>
      parentStepOKB law seed seen child step &&
        walkOKB law seed (insert child seen) children steps
  | _, _, _ => false

/-- Top-level tree check: one occupied root, exact support coverage, no repeated
positions, and a checked parent edge for every later position. -/
def treeOKB (law : Model.InteractionLaw (GluePort Label))
    (manifest : Manifest d Label) (tree : SpanningTreeCert d) : Bool :=
  match tree.order with
  | [] => false
  | root :: rest =>
      decide tree.order.Nodup &&
        decide (tree.order.toFinset = manifest.supportFinset) &&
        decide (manifest.raw root ≠ none) &&
        walkOKB law manifest.raw {root} rest tree.parents

/-- Every position accumulated by the walk is occupied and reachable from the
root in the support-restricted physical binding graph. -/
def ReachInvariant (law : Model.InteractionLaw (GluePort Label))
    (seed : RawAssembly d (GluePort Label))
    (root : Geometry.Position d)
    (seen : Finset (Geometry.Position d)) : Prop :=
  ∀ position ∈ seen,
    position ∈ seed.support ∧
      Relation.ReflTransGen
        (Geometry.RestrictedEdge (Bonded law seed) seed.support)
        root position

omit [DecidableEq Label] in
theorem walkOKB_reaches
    {law : Model.InteractionLaw (GluePort Label)}
    {seed : RawAssembly d (GluePort Label)}
    {root : Geometry.Position d}
    {seen : Finset (Geometry.Position d)}
    {children : List (Geometry.Position d)}
    {steps : List (ParentStep d)}
    (hinvariant : ReachInvariant law seed root seen)
    (hwalk : walkOKB law seed seen children steps = true) :
    ∀ child ∈ children,
      child ∈ seed.support ∧
        Relation.ReflTransGen
          (Geometry.RestrictedEdge (Bonded law seed) seed.support)
          root child := by
  induction children generalizing seen steps with
  | nil => simp
  | cons child children ih =>
      cases steps with
      | nil => simp [walkOKB] at hwalk
      | cons step steps =>
          have hparts := Bool.and_eq_true_iff.mp hwalk
          have hedge := parentStepOKB_restrictedEdge hparts.1
          have hparent := hinvariant step.parent hedge.1
          have hchildReach := hparent.2.tail hedge.2
          have hinvariant' : ReachInvariant law seed root (insert child seen) := by
            intro position hposition
            rw [Finset.mem_insert] at hposition
            rcases hposition with rfl | hposition
            · exact ⟨hedge.2.2.1, hchildReach⟩
            · exact hinvariant position hposition
          intro queried hqueried
          rw [List.mem_cons] at hqueried
          rcases hqueried with rfl | hqueried
          · exact ⟨hedge.2.2.1, hchildReach⟩
          · exact ih hinvariant' hparts.2 queried hqueried

omit [DecidableEq Label] in
/-- A successful tree check exhibits one occupied root reaching the entire
physical support. -/
theorem treeOKB_root_reaches_support
    {law : Model.InteractionLaw (GluePort Label)}
    {manifest : Manifest d Label} {tree : SpanningTreeCert d}
    (hcheck : treeOKB law manifest tree = true) :
    ∃ root,
      root ∈ manifest.raw.support ∧
      ∀ position ∈ manifest.raw.support,
        Relation.ReflTransGen
          (Geometry.RestrictedEdge (Bonded law manifest.raw)
            manifest.raw.support) root position := by
  cases horder : tree.order with
  | nil => simp [treeOKB, horder] at hcheck
  | cons root rest =>
      have hparts :
          ((tree.order.Nodup ∧
            tree.order.toFinset = manifest.supportFinset) ∧
            manifest.raw root ≠ none) ∧
            walkOKB law manifest.raw {root} rest tree.parents = true := by
        simpa [treeOKB, horder, Bool.and_eq_true] using hcheck
      rcases hparts with
        ⟨⟨⟨_hnodup, hcover⟩, hrootOccupied⟩, hwalk⟩
      have hroot : root ∈ manifest.raw.support := by
        simp [Configuration.support, hrootOccupied]
      have hinvariant : ReachInvariant law manifest.raw root {root} := by
        intro position hposition
        simp only [Finset.mem_singleton] at hposition
        subst position
        exact ⟨hroot, Relation.ReflTransGen.refl⟩
      have hrest := walkOKB_reaches hinvariant hwalk
      refine ⟨root, hroot, ?_⟩
      intro position hposition
      have hsupportFin : position ∈ manifest.supportFinset := by
        have hsupportSet :
            position ∈ (manifest.supportFinset : Set (Geometry.Position d)) := by
          rw [← Manifest.support_raw]
          exact hposition
        exact hsupportSet
      have hfinset : position ∈ tree.order.toFinset := by
        rw [hcover]
        exact hsupportFin
      rw [horder] at hfinset
      simp only [List.toFinset_cons, Finset.mem_insert,
        List.mem_toFinset] at hfinset
      rcases hfinset with rfl | hrestMem
      · exact Relation.ReflTransGen.refl
      · exact (hrest position hrestMem).2

omit [DecidableEq Label] in
theorem treeOKB_bindingConnected
    {law : Model.InteractionLaw (GluePort Label)}
    {manifest : Manifest d Label} {tree : SpanningTreeCert d}
    (hcheck : treeOKB law manifest tree = true) :
    BindingConnected law manifest.raw := by
  rcases treeOKB_root_reaches_support hcheck with
    ⟨root, _hroot, hreaches⟩
  intro first hfirst second hsecond
  have hfirstRoot := Geometry.reflTransGen_symm_of_symm
    (fun _ _ edge => ⟨edge.2.1, edge.1, edge.2.2.symm⟩)
    (hreaches first hfirst)
  exact hfirstRoot.trans (hreaches second hsecond)

omit [DecidableEq Label] in
/-- Positive binding connectivity projects to ordinary grid connectivity. -/
theorem bindingConnected_gridConnected
    {law : Model.InteractionLaw (GluePort Label)}
    {seed : RawAssembly d (GluePort Label)}
    (hconnected : BindingConnected law seed) :
  Geometry.ConnectedWithin Geometry.Adjacent seed.support := by
  intro first hfirst second hsecond
  have hmono :
      Geometry.RestrictedEdge (Bonded law seed) seed.support ≤
        Geometry.RestrictedEdge Geometry.Adjacent seed.support := by
    intro _ _ edge
    exact ⟨edge.1, edge.2.1, edge.2.2.adjacent⟩
  exact Relation.ReflTransGen.mono hmono first second
    (hconnected hfirst hsecond)

omit [DecidableEq Label] in
theorem treeOKB_nonempty
    {law : Model.InteractionLaw (GluePort Label)}
    {manifest : Manifest d Label} {tree : SpanningTreeCert d}
    (hcheck : treeOKB law manifest tree = true) :
    manifest.raw.support.Nonempty := by
  rcases treeOKB_root_reaches_support hcheck with ⟨root, hroot, _⟩
  exact ⟨root, hroot⟩

omit [DecidableEq Label] in
theorem treeOKB_isAssembly
    {law : Model.InteractionLaw (GluePort Label)}
    {manifest : Manifest d Label} {tree : SpanningTreeCert d}
    (hcheck : treeOKB law manifest tree = true) :
  IsAssembly manifest.raw :=
  ⟨treeOKB_nonempty hcheck,
    bindingConnected_gridConnected (treeOKB_bindingConnected hcheck)⟩

omit [DecidableEq Label] in
theorem treeOKB_stable
    {law : Model.InteractionLaw (GluePort Label)}
    {manifest : Manifest d Label} {tree : SpanningTreeCert d}
    (hcheck : treeOKB law manifest tree = true) :
    Stable 1 law manifest.raw :=
  stable_one_of_bindingConnected (treeOKB_bindingConnected hcheck)

/-! ## Compositional walk lemmas -/

/-- The accumulated seen set after processing a list of children. -/
def seenAfter (seen : Finset (Geometry.Position d)) :
    List (Geometry.Position d) → Finset (Geometry.Position d)
  | [] => seen
  | child :: children => seenAfter (insert child seen) children

theorem seenAfter_nil (seen : Finset (Geometry.Position d)) :
    seenAfter seen [] = seen := rfl

theorem seenAfter_cons (seen : Finset (Geometry.Position d))
    (child : Geometry.Position d) (children : List (Geometry.Position d)) :
    seenAfter seen (child :: children) = seenAfter (insert child seen) children := rfl

theorem mem_seenAfter_of_mem {seen : Finset (Geometry.Position d)}
    {children : List (Geometry.Position d)} {p : Geometry.Position d}
    (h : p ∈ seen) :
    p ∈ seenAfter seen children := by
  induction children generalizing seen with
  | nil => exact h
  | cons child rest ih =>
    show p ∈ seenAfter (insert child seen) rest
    exact ih (Finset.mem_insert.mpr (Or.inr h))

theorem child_mem_seenAfter {seen : Finset (Geometry.Position d)}
    {child : Geometry.Position d} {children : List (Geometry.Position d)} :
    child ∈ seenAfter seen (child :: children) := by
  show child ∈ seenAfter (insert child seen) children
  exact mem_seenAfter_of_mem (Finset.mem_insert.mpr (Or.inl rfl))

theorem seenAfter_append (seen : Finset (Geometry.Position d))
    (c1 c2 : List (Geometry.Position d)) :
    seenAfter seen (c1 ++ c2) = seenAfter (seenAfter seen c1) c2 := by
  induction c1 generalizing seen with
  | nil => rfl
  | cons child rest ih => exact ih (insert child seen)

/-- Accumulating a child list is exactly finite-set union with the list's
support.  This extensional form lets downstream proofs reason about a large
symbolic child list without recursively reducing it. -/
theorem seenAfter_eq_union_toFinset (seen : Finset (Geometry.Position d))
    (children : List (Geometry.Position d)) :
    seenAfter seen children = seen ∪ children.toFinset := by
  induction children generalizing seen with
  | nil => simp [seenAfter]
  | cons child rest ih =>
      rw [seenAfter_cons, ih]
      ext p
      simp [or_assoc, or_left_comm, or_comm]

omit [DecidableEq Label] in
/-- Concatenating two successful walks produces a successful walk. -/
theorem walkOKB_append
    {law : Model.InteractionLaw (GluePort Label)}
    {seed : RawAssembly d (GluePort Label)}
    {seen : Finset (Geometry.Position d)}
    {c1 c2 : List (Geometry.Position d)}
    {s1 s2 : List (ParentStep d)}
    (h1 : walkOKB law seed seen c1 s1 = true)
    (h2 : walkOKB law seed (seenAfter seen c1) c2 s2 = true) :
    walkOKB law seed seen (c1 ++ c2) (s1 ++ s2) = true := by
  induction c1 generalizing seen s1 with
  | nil =>
      cases s1 with
      | nil => simpa [seenAfter] using h2
      | cons => simp [walkOKB] at h1
  | cons child children ih =>
      cases s1 with
      | nil => simp [walkOKB] at h1
      | cons step steps =>
          have hparts := Bool.and_eq_true_iff.mp h1
          simp only [List.cons_append, walkOKB]
          exact Bool.and_eq_true_iff.mpr ⟨hparts.1, ih hparts.2 h2⟩

omit [DecidableEq Label] in
/-- A checked walk remains valid when the underlying seed is extended, provided
every local parent-step check is preserved. -/
theorem walkOKB_mono
    {law : Model.InteractionLaw (GluePort Label)}
    {oldSeed newSeed : RawAssembly d (GluePort Label)}
    {seen : Finset (Geometry.Position d)}
    {children : List (Geometry.Position d)}
    {steps : List (ParentStep d)}
    (hstep : ∀ s child step,
      parentStepOKB law oldSeed s child step = true →
        parentStepOKB law newSeed s child step = true)
    (hwalk : walkOKB law oldSeed seen children steps = true) :
    walkOKB law newSeed seen children steps = true := by
  induction children generalizing seen steps with
  | nil =>
      cases steps with
      | nil => exact hwalk
      | cons => simp [walkOKB] at hwalk
  | cons child children ih =>
      cases steps with
      | nil => simp [walkOKB] at hwalk
      | cons step steps =>
          have hparts := Bool.and_eq_true_iff.mp hwalk
          simp only [walkOKB]
          exact Bool.and_eq_true_iff.mpr
            ⟨hstep seen child step hparts.1, ih hparts.2⟩

omit [DecidableEq Label] in
/-- A single-step walk: one `parentStepOKB` check yields a one-element walk. -/
theorem walkOKB_single
    {law : Model.InteractionLaw (GluePort Label)}
    {seed : RawAssembly d (GluePort Label)}
    {seen : Finset (Geometry.Position d)}
    {child : Geometry.Position d}
    {step : ParentStep d}
    (h : parentStepOKB law seed seen child step = true) :
    walkOKB law seed seen [child] [step] = true := by
  simp only [walkOKB, Bool.and_eq_true]; exact ⟨h, trivial⟩

/-! ## Combined compiler-facing certificate -/

def seedGraphCheckB (physics : GluePhysics Label)
    (tileSet : Finset (PhysicalTile d Label))
    (manifest : Manifest d Label) (tree : SpanningTreeCert d) : Bool :=
  manifest.valueConsistentB && manifest.tilesInB tileSet &&
    treeOKB physics.interactionLaw manifest tree

structure CheckedSeedFacts (physics : GluePhysics Label)
    (tileSet : Finset (PhysicalTile d Label))
    (manifest : Manifest d Label) : Prop where
  valueConsistent : manifest.ValueConsistent
  finite : manifest.raw.support.Finite
  nonempty : manifest.raw.support.Nonempty
  usesOnly : UsesOnly tileSet manifest.raw
  bindingConnected : BindingConnected physics.interactionLaw manifest.raw
  isAssembly : IsAssembly manifest.raw
  stable : Stable 1 physics.interactionLaw manifest.raw

theorem seedGraphCheckB_sound
    {physics : GluePhysics Label}
    {tileSet : Finset (PhysicalTile d Label)}
    {manifest : Manifest d Label} {tree : SpanningTreeCert d}
    (hcheck : seedGraphCheckB physics tileSet manifest tree = true) :
    CheckedSeedFacts physics tileSet manifest := by
  have hparts := Bool.and_eq_true_iff.mp hcheck
  have hprefix := Bool.and_eq_true_iff.mp hparts.1
  have hconsistent :=
    (Manifest.valueConsistentB_eq_true_iff manifest).mp hprefix.1
  have htiles :=
    (Manifest.tilesInB_eq_true_iff tileSet manifest).mp hprefix.2
  have htree := hparts.2
  exact
    { valueConsistent := hconsistent
      finite := manifest.finite_support
      nonempty := treeOKB_nonempty htree
      usesOnly := Manifest.usesOnly htiles
      bindingConnected := treeOKB_bindingConnected htree
      isAssembly := treeOKB_isAssembly htree
      stable := treeOKB_stable htree }

/-- A successful finite certificate packages a genuine temperature-one aTAM
system without accepting stability or assembly proofs from the compiler. -/
def systemOfCheckedSeed (physics : GluePhysics Label)
    (tileSet : Finset (PhysicalTile d Label))
    (manifest : Manifest d Label) (tree : SpanningTreeCert d)
    (hcheck : seedGraphCheckB physics tileSet manifest tree = true) :
    System d Label :=
  let facts := seedGraphCheckB_sound hcheck
  { glue := physics
    tileSet := tileSet
    seed := manifest.raw
    temperature := 1
    temperature_pos := by omega
    seed_finite := facts.finite
    seed_isAssembly := facts.isAssembly
    seed_usesOnly := facts.usesOnly
    seed_stable := facts.stable }

end FiniteSeed
end Checker
end Tile
