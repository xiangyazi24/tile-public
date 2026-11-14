/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Environment

/-!
# The exact successor kernel

This module supplies the one semantic successor schema of `UNDERSTANDING.md`
("One exact successor schema, two wrappers", "Reflected gadget checker").

**This layer is a certified reimplementation, not a transcription.** Section 4
of the source does not specify an exact universal tile set, so nothing here may
be read as formalising a construction the paper gave. Labelled per
`UNDERSTANDING.md:1111`.

## The one thing this file is careful about

The semantic one-step relation is `Tile.ATAM.System.CanAttach`
(`Tile/ATAM/System.lean:134`) — inventory membership together with `EnabledAt`,
itself vacancy plus the temperature threshold on `attachmentStrength`. It is
**not defined here**, and no second notion of "a tile may attach" is
introduced. The enumerator below is a *finite witness* for that relation, and
the adequacy theorem is a two-directional `iff` between them.

Keeping the semantics in a module the enumerator imports is what makes the
prohibited failure mode structurally impossible: a Boolean checker cannot
quietly become the definition of the property it is claimed to verify when the
definition lives upstream of it.

## Why a finite scan is complete

`Gadgets.Footprint.mem_scanned_of_canAttach` proves that under confinement to
the owned region, every position at which `CanAttach` holds already lies in
`scanned = owned ∪ escapeRing`. That is a fact about the attachment rule —
`temperature_pos` forces a positive contribution, hence an occupied neighbour —
and not a modelling convenience. It is the reason `escapeRing` exists: a *first
departure* from the owned region is outside `owned` by definition, so an
enumerator that scanned only `owned` could not represent one.

## Classification, and where the stutter lives

There are two adequacy statements here, because there are two relations, and
conflating them would hide a real gap.

* `candidates` / `enumerate` describe **attachments**. Every enumerated
  candidate is `internal`, `port` or `escape`, with `escape` exactly the case
  of a candidate position outside `owned`. `mem_candidates_iff` and
  `mem_enumerate_iff_canAttach` are the `iff`s for this relation.
* An **environment stutter** is not an attachment — it places no tile — so it
  can never appear in the image of `classify`, and no amount of relabelling
  would put it there. Section 4 of the specification nevertheless asks for a
  total internal / port / environment-stutter / `Escape` classification. That
  is supplied by a *separately stated* relation, `LocalStep`, which is either a
  semantic attachment or the identity, together with `enumerateSteps` (the
  labelled attachments plus `Action.stutter`) and the exact
  `localStep_iff_exists_action`.

Both `CanAttach` and `LocalStep` are defined without reference to any
enumerator.
-/

namespace Tile
namespace Checker

open Tile.ATAM
open Tile.Gadgets

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-! ## 1. What a gadget declares -/

/-- The finite declaration a constant primitive supplies: its footprint, the
immutable environment mode it runs in, and its declared oriented port faces.

Nothing here is trusted. The port list is *declared*, and the certificate of
`Gadgets/Contract.lean` is what checks that positive boundary glue appears only
at these faces. -/
structure GadgetSpec (d : ℕ) (Label : Type*) [DecidableEq Label] where
  /-- The owned core together with its one-cell interaction collar. -/
  footprint : Footprint d
  /-- Immutable environment facts, fixed for the whole run. -/
  env : EnvironmentMode d Label
  /-- The oriented faces at which this gadget is allowed to expose glue. -/
  ports : Finset (Geometry.Face d)

namespace GadgetSpec

variable (G : GadgetSpec d Label)

/-- Shorthand for the owned region. -/
def owned : Finset (Geometry.Position d) := G.footprint.owned

/-- Shorthand for the scanned region: owned together with the escape ring. -/
def scanned : Finset (Geometry.Position d) := G.footprint.scanned

/-- The oriented faces leaving the owned region. Every one of the `2 * d`
faces of an owned cell is considered; see `Gadgets.card_directions`. -/
def outwardFaces : Finset (Geometry.Face d) := G.footprint.outwardFaces

/-- A declared port face at `p` is an outward face of `p` that the gadget
listed. -/
def IsDeclaredPortAt (p : Geometry.Position d) (e : Geometry.Direction d) : Prop :=
  Geometry.Face.mk p e ∈ G.ports

/-- **Well-formed port declaration.**  A gadget may not declare a face that
does not leave its owned region.  Without this, a bogus extra entry in `ports`
could relabel an internal step as a port action. -/
def PortsWellFormed : Prop := G.ports ⊆ G.footprint.outwardFaces

theorem mem_outwardFaces_of_declared (hwf : G.PortsWellFormed)
    {f : Geometry.Face d} (hf : f ∈ G.ports) : f ∈ G.footprint.outwardFaces :=
  hwf hf

end GadgetSpec

/-! ### Exposed glue, at tile level

A `port` label must mean something a later primitive can use: the placed tile
really exposes positive glue, in a direction whose face is really declared and
really outward.  Location alone is not a causal event. -/

/-- The tile exposes a positive-strength glue in direction `e`. -/
def ExposesPositive (S : System d Label)
    (tile : TileType d (GluePort Label)) (e : Geometry.Direction d) : Prop :=
  match tile e with
  | none => False
  | some label => 0 < S.glue.strength label

instance decidableExposesPositive (S : System d Label)
    (tile : TileType d (GluePort Label)) (e : Geometry.Direction d) :
    Decidable (ExposesPositive S tile e) := by
  unfold ExposesPositive
  split
  · exact isFalse not_false
  · infer_instance

/-- The declared, outward faces at `p` on which `tile` actually exposes
positive glue.  This is the finite evidence a `port` label carries. -/
def declaredExposedDirections (G : GadgetSpec d Label) (S : System d Label)
    (p : Geometry.Position d) (tile : TileType d (GluePort Label)) :
    Finset (Geometry.Direction d) :=
  Finset.univ.filter fun e =>
    Geometry.Face.mk p e ∈ G.ports ∧ ExposesPositive S tile e

theorem mem_declaredExposedDirections_iff (G : GadgetSpec d Label)
    (S : System d Label) (p : Geometry.Position d)
    (tile : TileType d (GluePort Label)) (e : Geometry.Direction d) :
    e ∈ declaredExposedDirections G S p tile ↔
      Geometry.Face.mk p e ∈ G.ports ∧ ExposesPositive S tile e := by
  classical
  simp [declaredExposedDirections]

/-! ## 2. The candidate set: the finite witness for `CanAttach`

`candidates` is deliberately a set of raw position/tile pairs rather than of
labelled actions. The adequacy theorem is stated at this level so that it is an
literal extensional equality with `CanAttach`, with no dependence on how the
labelling function happens to collapse cases. -/

/-! ### Decidability of the semantic relation

`CanAttach` is genuinely decidable, and this matters: it is what lets the
candidate set be *computed* rather than classically postulated, and hence what
lets `Tile/Checker/Reflection.lean` expose real Boolean checks instead of a
`noncomputable if`.

`TileType d (GluePort Label)` is `Geometry.Direction d → Option Label`, and
`Direction d` is a `Fintype`, so tile equality is decidable from
`DecidableEq Label` alone; vacancy is an equation between options and the
threshold test is an inequality of naturals. No finiteness of `Label` is used. -/

instance decidableCanAttach (S : System d Label) (before : S.State)
    (p : Geometry.Position d) (tile : TileType d (GluePort Label)) :
    Decidable (S.CanAttach before p tile) := by
  unfold System.CanAttach EnabledAt Configuration.Vacant
  infer_instance

/-- Every position of the scanned region paired with every tile of the actual
finite inventory `S.tileSet`, kept when the *semantic* relation holds.

Computable: the filter runs against `decidableCanAttach`. -/
def candidates (G : GadgetSpec d Label) (S : System d Label)
    (before : S.State) :
    Finset (Geometry.Position d × TileType d (GluePort Label)) :=
  (G.scanned ×ˢ S.tileSet).filter fun pt => S.CanAttach before pt.1 pt.2

/-- **Exact adequacy of the finite scan.**

The enumerated candidate set is extensionally the semantic successor relation,
under the confinement invariant. Both directions are proved:

* `→` is soundness (gate 2): a listed pair really is a semantic successor;
* `←` is completeness (gate 1): a semantic successor really is listed, which
  consumes `Footprint.mem_scanned_of_canAttach` for the position and the
  inventory clause of `CanAttach` for the tile.

Nothing about list order, multiplicity or search strategy enters the
statement. -/
theorem mem_candidates_iff (G : GadgetSpec d Label) (S : System d Label)
    {before : S.State} (hconfined : ∀ q ∈ before.1.support, q ∈ G.footprint.owned)
    (p : Geometry.Position d) (tile : TileType d (GluePort Label)) :
    (p, tile) ∈ candidates G S before ↔ S.CanAttach before p tile := by
  classical
  constructor
  · intro hmem
    exact (Finset.mem_filter.mp hmem).2
  · intro hattach
    refine Finset.mem_filter.mpr ⟨?_, hattach⟩
    refine Finset.mem_product.mpr ⟨?_, hattach.1⟩
    exact G.footprint.mem_scanned_of_canAttach S hconfined hattach

/-- Soundness alone, in the shape downstream inductions consume. -/
theorem canAttach_of_mem_candidates (G : GadgetSpec d Label) (S : System d Label)
    {before : S.State} {p : Geometry.Position d}
    {tile : TileType d (GluePort Label)}
    (hmem : (p, tile) ∈ candidates G S before) :
    S.CanAttach before p tile := by
  classical
  exact (Finset.mem_filter.mp hmem).2

/-- Completeness alone, in the shape downstream inductions consume. -/
theorem mem_candidates_of_canAttach (G : GadgetSpec d Label) (S : System d Label)
    {before : S.State} (hconfined : ∀ q ∈ before.1.support, q ∈ G.footprint.owned)
    {p : Geometry.Position d} {tile : TileType d (GluePort Label)}
    (hattach : S.CanAttach before p tile) :
    (p, tile) ∈ candidates G S before :=
  (mem_candidates_iff G S hconfined p tile).mpr hattach

/-! ## 3. Total classification, with `escape` for a first departure -/

/-- The label an enumerated candidate carries. `stutter` places no tile. -/
inductive Action (d : ℕ) (Label : Type*) where
  | internal (p : Geometry.Position d) (tile : TileType d (GluePort Label))
  | port (p : Geometry.Position d) (tile : TileType d (GluePort Label))
      (faces : Finset (Geometry.Direction d))
  | stutter
  | escape (p : Geometry.Position d) (tile : TileType d (GluePort Label))

/-- Actions have decidable equality whenever glue labels do, so the labelled
enumerator below is computable rather than classical. -/
instance instDecidableEqAction : DecidableEq (Action d Label) := fun a b =>
  match a, b with
  | .internal p t, .internal q u => decidable_of_iff (p = q ∧ t = u) (by simp)
  | .port p t f, .port q u g => decidable_of_iff (p = q ∧ t = u ∧ f = g) (by simp)
  | .stutter, .stutter => isTrue rfl
  | .escape p t, .escape q u => decidable_of_iff (p = q ∧ t = u) (by simp)
  | .internal .., .port .. => isFalse (by simp)
  | .internal .., .stutter => isFalse (by simp)
  | .internal .., .escape .. => isFalse (by simp)
  | .port .., .internal .. => isFalse (by simp)
  | .port .., .stutter => isFalse (by simp)
  | .port .., .escape .. => isFalse (by simp)
  | .stutter, .internal .. => isFalse (by simp)
  | .stutter, .port .. => isFalse (by simp)
  | .stutter, .escape .. => isFalse (by simp)
  | .escape .., .internal .. => isFalse (by simp)
  | .escape .., .port .. => isFalse (by simp)
  | .escape .., .stutter => isFalse (by simp)

namespace Action

/-- The position an action acts at, if any. -/
def position : Action d Label → Option (Geometry.Position d)
  | .internal p _ => some p
  | .port p _ _ => some p
  | .stutter => none
  | .escape p _ => some p

/-- The tile an action places, if any. -/
def tile : Action d Label → Option (TileType d (GluePort Label))
  | .internal _ t => some t
  | .port _ t _ => some t
  | .stutter => none
  | .escape _ t => some t

/-- Whether this action is a first departure from the owned region. -/
def IsEscape : Action d Label → Prop
  | .escape _ _ => True
  | _ => False

end Action

/-- Label one candidate. A candidate outside the owned region is an `escape`;
inside, it is a `port` action carrying **every** declared outward direction on
which the placed tile exposes positive glue, and an `internal` action when that
set is empty.

Computable, and no direction is discarded: an earlier draft chose one face
classically, which both broke executability and lost the remaining faces. -/
def classify (G : GadgetSpec d Label) (S : System d Label)
    (pt : Geometry.Position d × TileType d (GluePort Label)) : Action d Label :=
  if pt.1 ∈ G.footprint.owned then
    let ds := declaredExposedDirections G S pt.1 pt.2
    if ds.Nonempty then Action.port pt.1 pt.2 ds else Action.internal pt.1 pt.2
  else Action.escape pt.1 pt.2

/-- **A `port` label carries exactly the right evidence.**  The set it records
is precisely the declared directions on which the placed tile exposes positive
glue — no face is dropped and none is invented. -/
theorem port_faces_eq (G : GadgetSpec d Label) (S : System d Label)
    {pt : Geometry.Position d × TileType d (GluePort Label)}
    {p : Geometry.Position d} {tile : TileType d (GluePort Label)}
    {ds : Finset (Geometry.Direction d)}
    (hcl : classify G S pt = Action.port p tile ds) :
    p = pt.1 ∧ tile = pt.2 ∧ ds = declaredExposedDirections G S pt.1 pt.2 := by
  classical
  unfold classify at hcl
  by_cases hp : pt.1 ∈ G.footprint.owned
  · rw [if_pos hp] at hcl
    by_cases hne : (declaredExposedDirections G S pt.1 pt.2).Nonempty
    · simp only [hne, if_true] at hcl
      obtain ⟨hp', ht', hd'⟩ := Action.port.inj hcl
      exact ⟨hp'.symm, ht'.symm, hd'.symm⟩
    · simp only [hne, if_false] at hcl; exact absurd hcl (by simp)
  · rw [if_neg hp] at hcl; exact absurd hcl (by simp)

/-- Every direction a port label records is a declared face carrying positive
glue; with a well-formed declaration it also genuinely leaves the owned
region. -/
theorem port_face_outward (G : GadgetSpec d Label) (S : System d Label)
    (hwf : G.PortsWellFormed)
    {pt : Geometry.Position d × TileType d (GluePort Label)}
    {p : Geometry.Position d} {tile : TileType d (GluePort Label)}
    {ds : Finset (Geometry.Direction d)}
    (hcl : classify G S pt = Action.port p tile ds)
    {e : Geometry.Direction d} (he : e ∈ ds) :
    Geometry.Face.mk pt.1 e ∈ G.footprint.outwardFaces ∧
      ExposesPositive S pt.2 e := by
  obtain ⟨-, -, hds⟩ := port_faces_eq G S hcl
  subst hds
  obtain ⟨hport, hexp⟩ := (mem_declaredExposedDirections_iff G S _ _ _).mp he
  exact ⟨G.mem_outwardFaces_of_declared hwf hport, hexp⟩

/-- A classified candidate escapes exactly when its position leaves the owned
region.  This is the precise sense in which `escape` represents a *first*
departure: the state before the step is confined, so the departing position is
in `escapeRing`. -/
theorem classify_isEscape_iff (G : GadgetSpec d Label) (S : System d Label)
    (pt : Geometry.Position d × TileType d (GluePort Label)) :
    (classify G S pt).IsEscape ↔ pt.1 ∉ G.footprint.owned := by
  classical
  unfold classify
  by_cases hp : pt.1 ∈ G.footprint.owned
  · simp only [hp, if_true]
    by_cases hport : (declaredExposedDirections G S pt.1 pt.2).Nonempty
    · simp [hport, Action.IsEscape]
    · simp [hport, Action.IsEscape]
  · simp [hp, Action.IsEscape]

/-- A classified candidate keeps its position. -/
theorem classify_position (G : GadgetSpec d Label) (S : System d Label)
    (pt : Geometry.Position d × TileType d (GluePort Label)) :
    (classify G S pt).position = some pt.1 := by
  classical
  unfold classify
  by_cases hp : pt.1 ∈ G.footprint.owned
  · simp only [hp, if_true]
    by_cases hport : (declaredExposedDirections G S pt.1 pt.2).Nonempty
    · simp [hport, Action.position]
    · simp [hport, Action.position]
  · simp [hp, Action.position]

/-- A classified candidate keeps its tile. -/
theorem classify_tile (G : GadgetSpec d Label) (S : System d Label)
    (pt : Geometry.Position d × TileType d (GluePort Label)) :
    (classify G S pt).tile = some pt.2 := by
  classical
  unfold classify
  by_cases hp : pt.1 ∈ G.footprint.owned
  · simp only [hp, if_true]
    by_cases hport : (declaredExposedDirections G S pt.1 pt.2).Nonempty
    · simp [hport, Action.tile]
    · simp [hport, Action.tile]
  · simp [hp, Action.tile]

/-- The enumerated action set: every semantic successor, labelled.
Computable: `classify` is computable and `Action` has decidable equality. -/
def enumerate (G : GadgetSpec d Label) (S : System d Label)
    (before : S.State) : Finset (Action d Label) :=
  (candidates G S before).image (classify G S)

/-- **The exact successor equivalence, at the level of labelled actions.**

A semantic successor in the modeled environment is exactly an enumerated
internal / port action, or an explicit `escape`. This is the statement
`UNDERSTANDING.md` requires of the enumerator, and it is an `iff`, not a list
convention. -/
theorem mem_enumerate_iff_canAttach (G : GadgetSpec d Label) (S : System d Label)
    {before : S.State} (hconfined : ∀ q ∈ before.1.support, q ∈ G.footprint.owned)
    (p : Geometry.Position d) (tile : TileType d (GluePort Label)) :
    (∃ a ∈ enumerate G S before,
        a.position = some p ∧ a.tile = some tile) ↔
      S.CanAttach before p tile := by
  classical
  constructor
  · rintro ⟨a, hmem, hpos, htile⟩
    obtain ⟨pt, hpt, rfl⟩ := Finset.mem_image.mp hmem
    rw [classify_position G S pt] at hpos
    rw [classify_tile G S pt] at htile
    have hp : pt.1 = p := Option.some.inj hpos
    have ht : pt.2 = tile := Option.some.inj htile
    have := canAttach_of_mem_candidates G S hpt
    rwa [hp, ht] at this
  · intro hattach
    refine ⟨classify G S (p, tile), Finset.mem_image_of_mem _ ?_, ?_, ?_⟩
    · exact mem_candidates_of_canAttach G S hconfined hattach
    · exact classify_position G S (p, tile)
    · exact classify_tile G S (p, tile)

/-- No enumerated action escapes when every semantic successor stays owned.
The contrapositive is what an accepted certificate rules out. -/
theorem not_isEscape_of_forall_owned (G : GadgetSpec d Label) (S : System d Label)
    {before : S.State}
    (howned : ∀ p tile, S.CanAttach before p tile → p ∈ G.footprint.owned)
    {a : Action d Label} (hmem : a ∈ enumerate G S before) :
    ¬ a.IsEscape := by
  classical
  obtain ⟨pt, hpt, rfl⟩ := Finset.mem_image.mp hmem
  rw [classify_isEscape_iff]
  exact fun hout => hout (howned pt.1 pt.2 (canAttach_of_mem_candidates G S hpt))

/-! ## 4. The modeled local step, including the environment stutter

`candidates` and `enumerate` describe *attachments*. The specification asks for
a total classification into internal / port / environment-stutter / `Escape`,
and a stutter is by definition not an attachment: it is the environment-driven
step that changes nothing. So the stutter cannot appear in the image of
`classify`, and pretending otherwise would be a documentation fix for a
substantive gap.

The sound resolution is a second, separately stated relation — the modeled
local step — which is either a genuine semantic attachment or the identity,
together with an exact `iff` against an enumerator that does contain
`Action.stutter`. `LocalStep` is defined from `System.CanAttach` alone; no
enumerator occurs in it. -/

/-- **The modeled local one-step relation.** Either a genuine semantic
attachment, or an environment stutter that leaves the state unchanged.

Defined from `System.CanAttach` only. This is the relation the enumerator below
is adequate for. -/
inductive LocalStep (S : System d Label) (before : S.State) : S.State → Prop
  | attach {p : Geometry.Position d} {tile : TileType d (GluePort Label)}
      (h : S.CanAttach before p tile) :
      LocalStep S before (S.attachState before p tile h)
  | stutter : LocalStep S before before

/-- What it means for a labelled action to realize a modeled local step.

The three attaching labels realize the same thing — they differ in *where* the
attachment happens, not in *what* it does — and `stutter` realizes the
identity. -/
def Action.Realizes (S : System d Label) (before after : S.State) :
    Action d Label → Prop
  | .stutter => after = before
  | .internal p t => ∃ h : S.CanAttach before p t, after = S.attachState before p t h
  | .port p t _ => ∃ h : S.CanAttach before p t, after = S.attachState before p t h
  | .escape p t => ∃ h : S.CanAttach before p t, after = S.attachState before p t h

/-- The enumerator of modeled local steps: every labelled attachment, together
with the environment stutter, which is always available.  Computable. -/
def enumerateSteps (G : GadgetSpec d Label) (S : System d Label)
    (before : S.State) : Finset (Action d Label) :=
  insert Action.stutter (enumerate G S before)

/-- The stutter is always enumerated. -/
theorem stutter_mem_enumerateSteps (G : GadgetSpec d Label) (S : System d Label)
    (before : S.State) : Action.stutter ∈ enumerateSteps G S before := by
  classical
  exact Finset.mem_insert_self _ _

/-- Every labelled attachment is still enumerated. -/
theorem enumerate_subset_enumerateSteps (G : GadgetSpec d Label)
    (S : System d Label) (before : S.State) :
    enumerate G S before ⊆ enumerateSteps G S before := by
  classical
  exact Finset.subset_insert _ _

/-- **Exact adequacy for the modeled local step, stutter included.**

A modeled local successor in the environment is exactly a realization of some
enumerated internal / port / stutter / `escape` action. Both directions are
proved, and the statement mentions `LocalStep`, which is defined without any
enumerator. -/
theorem localStep_iff_exists_action (G : GadgetSpec d Label) (S : System d Label)
    {before : S.State}
    (hconfined : ∀ q ∈ before.1.support, q ∈ G.footprint.owned)
    (after : S.State) :
    LocalStep S before after ↔
      ∃ a ∈ enumerateSteps G S before, a.Realizes S before after := by
  classical
  constructor
  · intro hstep
    cases hstep with
    | @attach p tile h =>
        refine ⟨classify G S (p, tile), ?_, ?_⟩
        · exact enumerate_subset_enumerateSteps G S before
            (Finset.mem_image_of_mem _ (mem_candidates_of_canAttach G S hconfined h))
        · unfold classify
          by_cases hp : p ∈ G.footprint.owned
          · simp only [hp, if_true]
            by_cases hport : (declaredExposedDirections G S p tile).Nonempty
            · simp only [hport, if_true]
              exact ⟨h, rfl⟩
            · simp only [hport, if_false]
              exact ⟨h, rfl⟩
          · simp only [hp, if_false]
            exact ⟨h, rfl⟩
    | stutter => exact ⟨Action.stutter, stutter_mem_enumerateSteps G S before, rfl⟩
  · rintro ⟨a, -, hrealizes⟩
    cases a with
    | internal p t => obtain ⟨h, rfl⟩ := hrealizes; exact LocalStep.attach h
    | port p t e => obtain ⟨h, rfl⟩ := hrealizes; exact LocalStep.attach h
    | stutter => subst hrealizes; exact LocalStep.stutter
    | escape p t => obtain ⟨h, rfl⟩ := hrealizes; exact LocalStep.attach h

end Checker
end Tile
