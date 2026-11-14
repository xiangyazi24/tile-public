/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Witness.T18.Table
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section


/-!
# Reflected audit of the Figure-4 payload

The declarations here compute from the literal table.  They do not trust a
renderer or simulator.  In particular, `face_manifest_exact` accounts for
every nonblank face and `positiveMatchCount_eq` partitions opposing-face matches by their unique
common label and counts the two- or four-face manifest fibers structurally.
-/

namespace Tile
namespace Witness
namespace T18

open ATAM

/-- Every nonblank occurrence of a label in the source table. -/
def facesWith (label : Glue) : Finset (Role × Geometry.Direction 2) :=
  ((Finset.univ : Finset Role).product
      ({north, east, south, west} : Finset (Geometry.Direction 2))).filter
    fun roleDirection => tile roleDirection.1 roleDirection.2 = some label

/-- Independently written expected manifest for all 36 nonblank faces. -/
def expectedFaces : Glue → Finset (Role × Geometry.Direction 2)
  | .g1 => {(.seed, north), (.topArm0, south)}
  | .g2 => {(.topArm0, north), (.topArm1, south)}
  | .g3 => {(.topArm1, north), (.topArmTurn, south)}
  | .g4 => {(.topArmTurn, east), (.topArmRepeat, west),
      (.topArmRepeat, east), (.topFingerTurn, west)}
  | .g5 => {(.seed, south), (.bottomArm0, north)}
  | .g6 => {(.bottomArm0, south), (.bottomArm1, north)}
  | .g7 => {(.bottomArm1, south), (.bottomArmTurn, north)}
  | .g8 => {(.bottomArmTurn, east), (.bottomArmRepeat, west),
      (.bottomArmRepeat, east), (.bottomFingerTurn, west)}
  | .g9 => {(.topFingerTurn, south), (.topFingerMid, north)}
  | .g10 => {(.topFingerMid, south), (.topFingerTip, north)}
  | .g11 => {(.topFingerTip, south), (.keystone, north)}
  | .g12 => {(.bottomFingerTurn, north), (.bottomFingerMid, south)}
  | .g13 => {(.bottomFingerMid, north), (.bottomFingerTip, south)}
  | .g14 => {(.bottomFingerTip, north), (.keystone, south)}
  | .g15 => {(.keystone, east), (.flagpole, west)}
  | .g16 => {(.flagpole, east), (.flag, west)}

/-- The literal table and the independently written face manifest coincide
for every label. -/
theorem face_manifest_exact (label : Glue) :
    facesWith label = expectedFaces label := by
  cases label <;> decide

/-- An oriented role match uses the actual standard aTAM interaction law. -/
def PositiveMatch (left : Role) (direction : Geometry.Direction 2)
    (right : Role) : Prop :=
  0 < gluePhysics.bond
    (tile left direction) (tile right direction.opposite)

instance (left : Role) (direction : Geometry.Direction 2) (right : Role) :
    Decidable (PositiveMatch left direction right) := by
  unfold PositiveMatch
  infer_instance

/-- The exact positive-match relation contains 44 oriented triples.  The
extra multiplicity beyond 36 comes only from the two repeat/exit namespaces
`g4` and `g8`. -/
def positiveMatchCount : ℕ :=
  (((((Finset.univ : Finset Role).product
      ({north, east, south, west} : Finset (Geometry.Direction 2))).product
        (Finset.univ : Finset Role)).filter
      fun entry => PositiveMatch entry.1.1 entry.1.2 entry.2)).card

/-- Positive matching is exactly equality of one nonblank printed identity;
there is no mismatch veto and every printed identity has positive strength. -/
theorem positiveMatch_iff (left : Role)
    (direction : Geometry.Direction 2) (right : Role) :
    PositiveMatch left direction right ↔
      ∃ label,
        tile left direction = some label ∧
          tile right direction.opposite = some label := by
  rw [PositiveMatch, gluePhysics.bond_pos_iff]
  constructor
  · rintro ⟨label, hleft, hright, _⟩
    exact ⟨label, hleft, hright⟩
  · rintro ⟨label, hleft, hright⟩
    exact ⟨label, hleft, hright, strength_pos label⟩

/-- The face-pair fiber of one printed glue identity. Its two components
are occurrences from the audited manifest, with opposing orientations. -/
private def labelMatchFiber (label : Glue) :
    Finset ((Role × Geometry.Direction 2) × (Role × Geometry.Direction 2)) :=
  ((expectedFaces label) ×ˢ (expectedFaces label)).filter
    fun pair => pair.1.2.opposite = pair.2.2

/-- Ordinary identities have one face in each of two opposing orientations.
For g4 and g8, the two east and two west faces yield 2*2 + 2*2 matches.
Only these two- or four-face manifest fibers are simplified here. -/
private theorem labelMatchFiber_card (label : Glue) :
    (labelMatchFiber label).card =
      2 + (if label = .g4 then 6 else 0) +
        (if label = .g8 then 6 else 0) := by
  cases label <;>
    simp [labelMatchFiber, expectedFaces, Finset.product_eq_biUnion,
      Finset.filter_insert, north, east, south, west,
      Geometry.Direction.opposite, Geometry.AxisSign.opposite]

-- Bridge the protected method notation before any concrete finite set occurs.
private theorem mem_product_direct {α β : Type*}
    {first : Finset α} {second : Finset β} {pair : α × β} :
    pair ∈ first.product second ↔ pair.1 ∈ first ∧ pair.2 ∈ second :=
  Finset.mem_product

-- Keep generic membership inference from reducing the concrete tile payload.
attribute [local irreducible] tile ports PositiveMatch expectedFaces

private def pageDirections : Finset (Geometry.Direction 2) :=
  {north, east, south, west}

private theorem manifest_face_mem (label : Glue) (role : Role) (direction : Geometry.Direction 2) :
    (role, direction) ∈ expectedFaces label ↔
      direction ∈ pageDirections ∧ tile role direction = some label := by
  rw [← face_manifest_exact]
  simp [facesWith, pageDirections]

private theorem pageDirection_opposite_mem (direction : Geometry.Direction 2)
    (hd : direction ∈ pageDirections) : direction.opposite ∈ pageDirections := by
  simp only [pageDirections, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> decide

private def matchTriples : Finset ((Role × Geometry.Direction 2) × Role) :=
  (((Finset.univ : Finset Role).product pageDirections).product
    (Finset.univ : Finset Role)).filter
      fun entry => PositiveMatch entry.1.1 entry.1.2 entry.2

-- The linter weak-head-normalizes binder types. Keep a symbolic triple-set
-- membership from expanding the full concrete finite relation there.
attribute [local irreducible] matchTriples

private def matchFiberMap (entry : (Role × Geometry.Direction 2) × Role) :
    Sigma (fun _ : Glue =>
      (Role × Geometry.Direction 2) × (Role × Geometry.Direction 2)) :=
  ⟨(tile entry.1.1 entry.1.2).getD .g1,
    ((entry.1.1, entry.1.2), (entry.2, entry.1.2.opposite))⟩

private theorem matchFiberMap_mem (entry : (Role × Geometry.Direction 2) × Role)
    (hentry : entry ∈ matchTriples) :
    matchFiberMap entry ∈ (Finset.univ : Finset Glue).sigma labelMatchFiber := by
  simp only [matchTriples, Finset.mem_filter, mem_product_direct, Finset.mem_univ,
    true_and, and_true] at hentry
  obtain ⟨hd, hpositive⟩ := hentry
  obtain ⟨label, hleft, hright⟩ :=
    (positiveMatch_iff entry.1.1 entry.1.2 entry.2).mp hpositive
  dsimp only [matchFiberMap]
  simp only [hleft, Option.getD_some]
  simp only [Finset.mem_sigma, Finset.mem_univ, true_and]
  change ((entry.1.1, entry.1.2), (entry.2, entry.1.2.opposite)) ∈
    labelMatchFiber label
  rw [labelMatchFiber, Finset.mem_filter]
  refine ⟨?_, rfl⟩
  exact Finset.mem_product.mpr
    ⟨(manifest_face_mem label _ _).mpr ⟨hd, hleft⟩,
      (manifest_face_mem label _ _).mpr ⟨pageDirection_opposite_mem _ hd, hright⟩⟩

private theorem matchFiberMap_injective : Function.Injective matchFiberMap := by
  intro first second heq
  have hleft := congrArg
    (fun z : Sigma (fun _ : Glue =>
      (Role × Geometry.Direction 2) × (Role × Geometry.Direction 2)) => z.2.1) heq
  have hright := congrArg
    (fun z : Sigma (fun _ : Glue =>
      (Role × Geometry.Direction 2) × (Role × Geometry.Direction 2)) => z.2.2.1) heq
  exact Prod.ext hleft hright

private theorem matchFiberMap_surjective
    (pair : Sigma (fun _ : Glue =>
      (Role × Geometry.Direction 2) × (Role × Geometry.Direction 2)))
    (hpair : pair ∈ (Finset.univ : Finset Glue).sigma labelMatchFiber) :
    ∃ entry, ∃ _ : entry ∈ matchTriples, matchFiberMap entry = pair := by
  rcases pair with ⟨label, ⟨⟨left, direction⟩, ⟨right, opposite⟩⟩⟩
  simp only [Finset.mem_sigma, Finset.mem_univ, true_and] at hpair
  change ((left, direction), (right, opposite)) ∈ labelMatchFiber label at hpair
  rw [labelMatchFiber, Finset.mem_filter] at hpair
  obtain ⟨hfaces, hsame⟩ := hpair
  obtain ⟨hleftFace, hrightFace⟩ := Finset.mem_product.mp hfaces
  obtain ⟨hd, hleft⟩ := (manifest_face_mem label left direction).mp hleftFace
  obtain ⟨_, hright⟩ := (manifest_face_mem label right opposite).mp hrightFace
  change direction.opposite = opposite at hsame
  subst opposite
  refine ⟨((left, direction), right), ?_, ?_⟩
  · simp only [matchTriples, Finset.mem_filter, mem_product_direct,
      Finset.mem_univ, true_and, and_true]
    exact ⟨hd, (positiveMatch_iff left direction right).mpr
      ⟨label, hleft, hright⟩⟩
  · simp only [matchFiberMap, hleft, Option.getD_some]

private theorem positiveMatch_partition : positiveMatchCount =
    ((Finset.univ : Finset Glue).sigma labelMatchFiber).card := by
  have hcount : positiveMatchCount = matchTriples.card := by
    unfold matchTriples
    rfl
  rw [hcount]
  exact Finset.card_bij (fun entry _ => matchFiberMap entry) matchFiberMap_mem
    (fun first _ second _ heq => matchFiberMap_injective heq)
    matchFiberMap_surjective

/-- The match triples partition by their unique common nonblank identity.
Fourteen ordinary fibers contribute two matches, and the two repeat fibers
contribute eight each: 14*2 + 2*8 = 44. -/
theorem positiveMatchCount_eq : positiveMatchCount = 44 := by
  classical
  rw [positiveMatch_partition, Finset.card_sigma]
  simp only [labelMatchFiber_card, Finset.sum_add_distrib]
  simp [glue_card]

/-- The four page directions exhaust the dimension-generic direction type. -/
theorem direction_eq_page_direction (direction : Geometry.Direction 2) :
    direction = north ∨ direction = east ∨
      direction = south ∨ direction = west := by
  rcases direction with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;> simp [north, east, south, west]

@[simp] theorem north_opposite : north.opposite = south := rfl
@[simp] theorem south_opposite : south.opposite = north := rfl
@[simp] theorem east_opposite : east.opposite = west := rfl
@[simp] theorem west_opposite : west.opposite = east := rfl

/-- Only the two documented weak labels can contribute strength one. -/
theorem bond_eq_one_iff (first second : GluePort Glue) :
    gluePhysics.bond first second = 1 ↔
      (first = some .g11 ∧ second = some .g11) ∨
      (first = some .g14 ∧ second = some .g14) := by
  cases first with
  | none => simp
  | some firstLabel =>
      cases second with
      | none => simp
      | some secondLabel =>
          cases firstLabel <;> cases secondLabel <;> decide

/-- Every positive non-weak match has strength exactly two. -/
theorem bond_eq_two_iff (first second : GluePort Glue) :
    gluePhysics.bond first second = 2 ↔
      ∃ label, label ≠ .g11 ∧ label ≠ .g14 ∧
        first = some label ∧ second = some label := by
  cases first with
  | none => simp
  | some firstLabel =>
      cases second with
      | none => simp
      | some secondLabel =>
          cases firstLabel <;> cases secondLabel <;> decide

end T18
end Witness
end Tile
