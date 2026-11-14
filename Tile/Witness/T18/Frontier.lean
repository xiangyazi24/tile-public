/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Witness.T18.Production
public import Tile.ATAM.Terminal

@[expose] public section


/-!
# Exact frontier of the Figure-4 witness

This file proves the converse direction of the coordinate semantics: every
temperature-two attachment from a valid normal form is one of the advertised
control transitions.  It is deliberately separated from the constructive
production proof so that the exhaustive frontier audit has one small trust
boundary.
-/

namespace Tile
namespace Witness
namespace T18

open ATAM

theorem pageDirections_univ :
    (Finset.univ : Finset (Geometry.Direction 2)) =
      {north, east, south, west} := by
  ext direction
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_iff]
  exact direction_eq_page_direction direction

theorem attachmentStrength_pageSum
    (assembly : RawAssembly 2 (GluePort Glue))
    (p : Geometry.Position 2) (candidate : TileType 2 (GluePort Glue)) :
    attachmentStrength gluePhysics.interactionLaw assembly p candidate =
      contribution gluePhysics.interactionLaw assembly p candidate north +
      contribution gluePhysics.interactionLaw assembly p candidate east +
      contribution gluePhysics.interactionLaw assembly p candidate south +
      contribution gluePhysics.interactionLaw assembly p candidate west := by
  unfold attachmentStrength
  rw [pageDirections_univ]
  rw [Finset.sum_insert (by decide : north ∉
    ({east, south, west} : Finset (Geometry.Direction 2)))]
  rw [Finset.sum_insert (by decide : east ∉
    ({south, west} : Finset (Geometry.Direction 2)))]
  rw [Finset.sum_insert (by decide : south ∉
    ({west} : Finset (Geometry.Direction 2)))]
  rw [Finset.sum_singleton]
  omega

private theorem position_eq_point (p : Geometry.Position 2) :
    p = point (p 0) (p 1) := by
  apply funext
  exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩

private theorem contribution_eq_zero_of_blank
    (assembly : RawAssembly 2 (GluePort Glue))
    (p : Geometry.Position 2) (candidate : TileType 2 (GluePort Glue))
    (direction : Geometry.Direction 2) (hblank : candidate direction = none) :
    contribution gluePhysics.interactionLaw assembly p candidate direction = 0 := by
  unfold contribution
  split
  · rfl
  · rename_i neighbor hneighbor
    simp [bondStrength, hblank, GluePhysics.interactionLaw]

private theorem contribution_eq_zero_or_strength
    (assembly : RawAssembly 2 (GluePort Glue))
    (p : Geometry.Position 2) (candidate : TileType 2 (GluePort Glue))
    (direction : Geometry.Direction 2) (label : Glue)
    (hface : candidate direction = some label) :
    contribution gluePhysics.interactionLaw assembly p candidate direction = 0 ∨
      contribution gluePhysics.interactionLaw assembly p candidate direction =
        strength label := by
  unfold contribution
  split
  · exact Or.inl rfl
  · rename_i neighbor hneighbor
    unfold bondStrength
    rw [hface]
    change gluePhysics.bond (some label) (neighbor direction.opposite) = 0 ∨
      gluePhysics.bond (some label) (neighbor direction.opposite) = strength label
    cases hport : neighbor direction.opposite with
    | none => simp [hport]
    | some other =>
        by_cases heq : label = other
        · subst other
          right
          exact gluePhysics.bond_same label
        · left
          simp [GluePhysics.bond, heq]

private def faceStrength : GluePort Glue → ℕ
  | none => 0
  | some label => strength label

private theorem contribution_eq_zero_or_faceStrength
    (assembly : RawAssembly 2 (GluePort Glue))
    (p : Geometry.Position 2) (candidate : TileType 2 (GluePort Glue))
    (direction : Geometry.Direction 2) :
    contribution gluePhysics.interactionLaw assembly p candidate direction = 0 ∨
      contribution gluePhysics.interactionLaw assembly p candidate direction =
        faceStrength (candidate direction) := by
  cases hface : candidate direction with
  | none =>
      left
      exact contribution_eq_zero_of_blank assembly p candidate direction hface
  | some label =>
      simpa [faceStrength] using
        contribution_eq_zero_or_strength assembly p candidate direction label hface

private theorem contribution_eq_two_exposes_role
    (shape : Shape) (p : Geometry.Position 2) (candidate : Role)
    (direction : Geometry.Direction 2)
    (hstrength : contribution gluePhysics.interactionLaw
      (shapeAssembly shape) p (tile candidate) direction = 2) :
    ∃ neighborRole,
      roleAt shape (Geometry.Position.translate direction.step p) =
          some neighborRole ∧
        bondStrength gluePhysics.interactionLaw
          (tile candidate) (tile neighborRole) direction = 2 := by
  unfold contribution at hstrength
  cases hrole : roleAt shape
      (Geometry.Position.translate direction.step p) with
  | none =>
      simp [shapeAssembly, hrole] at hstrength
  | some neighborRole =>
      refine ⟨neighborRole, rfl, ?_⟩
      simpa [shapeAssembly, hrole] using hstrength

private theorem topArm0_north_match (neighbor : Role)
    (hbond : bondStrength gluePhysics.interactionLaw
      (tile .topArm0) (tile neighbor) north = 2) :
    neighbor = .topArm1 := by
  cases neighbor <;>
    first
    | rfl
    | exfalso
      revert hbond
      decide

private theorem topArm0_south_match (neighbor : Role)
    (hbond : bondStrength gluePhysics.interactionLaw
      (tile .topArm0) (tile neighbor) south = 2) :
    neighbor = .seed := by
  cases neighbor <;>
    first
    | rfl
    | exfalso
      revert hbond
      decide

/-- Oriented strength-two predecessor edges of the literal Figure-4 tile
table.  The direction is read from the child toward its already-present
parent.  The two arm-choice sites deliberately have two possible child roles
and two possible horizontal parent roles. -/
def StrongForward (child : Role) (direction : Geometry.Direction 2)
    (parent : Role) : Prop :=
  (child = .topArm0 ∧ direction = south ∧ parent = .seed) ∨
  (child = .topArm1 ∧ direction = south ∧ parent = .topArm0) ∨
  (child = .topArmTurn ∧ direction = south ∧ parent = .topArm1) ∨
  (child = .topArmRepeat ∧ direction = west ∧ parent = .topArmTurn) ∨
  (child = .topArmRepeat ∧ direction = west ∧ parent = .topArmRepeat) ∨
  (child = .topFingerTurn ∧ direction = west ∧ parent = .topArmTurn) ∨
  (child = .topFingerTurn ∧ direction = west ∧ parent = .topArmRepeat) ∨
  (child = .topFingerMid ∧ direction = north ∧ parent = .topFingerTurn) ∨
  (child = .topFingerTip ∧ direction = north ∧ parent = .topFingerMid) ∨
  (child = .bottomArm0 ∧ direction = north ∧ parent = .seed) ∨
  (child = .bottomArm1 ∧ direction = north ∧ parent = .bottomArm0) ∨
  (child = .bottomArmTurn ∧ direction = north ∧ parent = .bottomArm1) ∨
  (child = .bottomArmRepeat ∧ direction = west ∧ parent = .bottomArmTurn) ∨
  (child = .bottomArmRepeat ∧ direction = west ∧ parent = .bottomArmRepeat) ∨
  (child = .bottomFingerTurn ∧ direction = west ∧ parent = .bottomArmTurn) ∨
  (child = .bottomFingerTurn ∧ direction = west ∧ parent = .bottomArmRepeat) ∨
  (child = .bottomFingerMid ∧ direction = south ∧ parent = .bottomFingerTurn) ∨
  (child = .bottomFingerTip ∧ direction = south ∧ parent = .bottomFingerMid) ∨
  (child = .flagpole ∧ direction = west ∧ parent = .keystone) ∨
  (child = .flag ∧ direction = west ∧ parent = .flagpole)

instance (child parent : Role) (direction : Geometry.Direction 2) :
    Decidable (StrongForward child direction parent) := by
  unfold StrongForward
  infer_instance

/-- The finite strength-two match table is exactly a forward edge or the
same edge viewed in reverse. -/
theorem bondStrength_eq_two_iff_strongForward (child parent : Role)
    (direction : Geometry.Direction 2) :
    bondStrength gluePhysics.interactionLaw
        (tile child) (tile parent) direction = 2 ↔
      StrongForward child direction parent ∨
        StrongForward parent direction.opposite child := by
  rcases direction_eq_page_direction direction with
    rfl | rfl | rfl | rfl <;>
    cases child <;> cases parent <;> decide

private theorem some_eq_two_of_zero_or_two {a b c d : ℕ}
    (hsum : 2 ≤ a + b + c + d)
    (ha : a = 0 ∨ a = 2) (hb : b = 0 ∨ b = 2)
    (hc : c = 0 ∨ c = 2) (hd : d = 0 ∨ d = 2) :
    a = 2 ∨ b = 2 ∨ c = 2 ∨ d = 2 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> omega

private theorem zero_or_two_of_zero_or_eq {a face : ℕ}
    (hvalue : a = 0 ∨ a = face) (hface : face = 0 ∨ face = 2) :
    a = 0 ∨ a = 2 := by
  rcases hvalue with ha | ha
  · exact Or.inl ha
  · rcases hface with rfl | rfl
    · exact Or.inl ha
    · exact Or.inr ha

/-- Every enabled non-keystone tile exposes at least one strength-two side.
The two weak labels cannot add to two on any other role: each such role has at
most one weak face. -/
theorem enabled_nonKeystone_has_strongSide (shape : Shape)
    (p : Geometry.Position 2) (role : Role) (hne : role ≠ .keystone)
    (henabled : EnabledAt 2 gluePhysics.interactionLaw
      (shapeAssembly shape) p (tile role)) :
    ∃ direction, contribution gluePhysics.interactionLaw
      (shapeAssembly shape) p (tile role) direction = 2 := by
  have hstrength := henabled.2
  rw [attachmentStrength_pageSum] at hstrength
  let a := contribution gluePhysics.interactionLaw
    (shapeAssembly shape) p (tile role) north
  let b := contribution gluePhysics.interactionLaw
    (shapeAssembly shape) p (tile role) east
  let c := contribution gluePhysics.interactionLaw
    (shapeAssembly shape) p (tile role) south
  let d := contribution gluePhysics.interactionLaw
    (shapeAssembly shape) p (tile role) west
  have hsum : 2 ≤ a + b + c + d := by
    simpa [a, b, c, d] using hstrength
  have hnorth := contribution_eq_zero_or_faceStrength
    (shapeAssembly shape) p (tile role) north
  have heast := contribution_eq_zero_or_faceStrength
    (shapeAssembly shape) p (tile role) east
  have hsouth := contribution_eq_zero_or_faceStrength
    (shapeAssembly shape) p (tile role) south
  have hwest := contribution_eq_zero_or_faceStrength
    (shapeAssembly shape) p (tile role) west
  cases role
  case keystone => exact (hne rfl).elim
  case topFingerTip =>
    have ha : a = 0 ∨ a = 2 := by
      simpa [a, faceStrength, tile, ports, Ports.at, strength, north] using
        hnorth
    have hb : b = 0 ∨ b = 0 := by
      simpa [b, faceStrength, tile, ports, Ports.at, strength, east] using
        heast
    have hc : c = 0 ∨ c = 1 := by
      simpa [c, faceStrength, tile, ports, Ports.at, strength, south] using
        hsouth
    have hd : d = 0 ∨ d = 0 := by
      simpa [d, faceStrength, tile, ports, Ports.at, strength, west] using
        hwest
    have haTwo : a = 2 := by omega
    exact ⟨north, haTwo⟩
  case bottomFingerTip =>
    have ha : a = 0 ∨ a = 1 := by
      simpa [a, faceStrength, tile, ports, Ports.at, strength, north] using
        hnorth
    have hb : b = 0 ∨ b = 0 := by
      simpa [b, faceStrength, tile, ports, Ports.at, strength, east] using
        heast
    have hc : c = 0 ∨ c = 2 := by
      simpa [c, faceStrength, tile, ports, Ports.at, strength, south] using
        hsouth
    have hd : d = 0 ∨ d = 0 := by
      simpa [d, faceStrength, tile, ports, Ports.at, strength, west] using
        hwest
    have hcTwo : c = 2 := by omega
    exact ⟨south, hcTwo⟩
  all_goals
    have ha : a = 0 ∨ a = 2 := by
      apply zero_or_two_of_zero_or_eq (by simpa [a] using hnorth)
      simp [faceStrength, tile, ports, Ports.at, strength, north]
    have hb : b = 0 ∨ b = 2 := by
      apply zero_or_two_of_zero_or_eq (by simpa [b] using heast)
      simp [faceStrength, tile, ports, Ports.at, strength, east]
    have hc : c = 0 ∨ c = 2 := by
      apply zero_or_two_of_zero_or_eq (by simpa [c] using hsouth)
      simp [faceStrength, tile, ports, Ports.at, strength, south]
    have hd : d = 0 ∨ d = 2 := by
      apply zero_or_two_of_zero_or_eq (by simpa [d] using hwest)
      simp [faceStrength, tile, ports, Ports.at, strength, west]
    rcases some_eq_two_of_zero_or_two hsum ha hb hc hd with
      haTwo | hbTwo | hcTwo | hdTwo
    · exact ⟨north, haTwo⟩
    · exact ⟨east, hbTwo⟩
    · exact ⟨south, hcTwo⟩
    · exact ⟨west, hdTwo⟩

/-- Prefix closure behind every declared strength-two input.  If a normalized
tile is present, the cell from which that role could have attached is also
occupied.  The payload at a repeat predecessor may be either the arm corner
or another repeat, so the conclusion intentionally existentially hides it. -/
private theorem topOpen_west_occupied (n : ℕ) (bottom : Branch)
    (tail : TailStage) :
    ∃ predecessorRole, roleAt ⟨.open n, bottom, tail⟩ (point n 3) =
      some predecessorRole := by
  cases n with
  | zero =>
      exact ⟨.topArmTurn, by simp [roleAt, topValue, topArmValue]⟩
  | succ n =>
      refine ⟨.topArmRepeat, roleAt_eq_some_of_topValue ?_⟩
      simp [topValue, topArmValue]
      omega

private theorem bottomOpen_west_occupied (n : ℕ) (top : Branch)
    (tail : TailStage) :
    ∃ predecessorRole, roleAt ⟨top, .open n, tail⟩ (point n (-3)) =
      some predecessorRole := by
  cases n with
  | zero =>
      exact ⟨.bottomArmTurn, roleAt_eq_some_of_bottomValue (by
        simp [bottomValue, bottomArmValue])⟩
  | succ n =>
      refine ⟨.bottomArmRepeat, roleAt_eq_some_of_bottomValue ?_⟩
      simp [bottomValue, bottomArmValue]
      omega

/-- The tile introduced by an advertised noncooperative event already sees
one occupied declared input. -/
private theorem Next.strongInputOccupiedBefore {before after : Shape}
    {p : Geometry.Position 2} {role : Role}
    (hnext : Next before p role after) {direction : Geometry.Direction 2}
    (hinput : ∃ parent, StrongForward role direction parent) :
    ∃ predecessorRole,
      roleAt before (Geometry.Position.translate direction.step p) =
        some predecessorRole := by
  cases hnext
  case topRepeat n bottom tail =>
      simp [StrongForward] at hinput
      have hdirection : direction = west := by aesop
      subst direction
      simpa using topOpen_west_occupied n bottom tail
  case topTurn n bottom tail =>
      simp [StrongForward] at hinput
      have hdirection : direction = west := by aesop
      subst direction
      simpa using topOpen_west_occupied n bottom tail
  case bottomRepeat n top tail =>
      simp [StrongForward] at hinput
      have hdirection : direction = west := by aesop
      subst direction
      simpa using bottomOpen_west_occupied n top tail
  case bottomTurn n top tail =>
      simp [StrongForward] at hinput
      have hdirection : direction = west := by aesop
      subst direction
      simpa using bottomOpen_west_occupied n top tail
  case bottomStem1 top tail =>
      simp [StrongForward] at hinput
      have hdirection : direction = north := by aesop
      subst direction
      exact ⟨.bottomArm0, roleAt_eq_some_of_bottomValue (by
        simp [bottomValue])⟩
  case bottomOpen top tail =>
      simp [StrongForward] at hinput
      have hdirection : direction = north := by aesop
      subst direction
      exact ⟨.bottomArm1, roleAt_eq_some_of_bottomValue (by
        simp [bottomValue])⟩
  case bottomMid n top tail =>
      simp [StrongForward] at hinput
      have hdirection : direction = south := by aesop
      subst direction
      exact ⟨.bottomFingerTurn, roleAt_eq_some_of_bottomValue (by
        simp [bottomValue])⟩
  case bottomTip n top tail =>
      simp [StrongForward] at hinput
      have hdirection : direction = south := by aesop
      subst direction
      exact ⟨.bottomFingerMid, roleAt_eq_some_of_bottomValue (by
        simp [bottomValue])⟩
  case pole n =>
      simp [StrongForward] at hinput
      have hdirection : direction = west := by aesop
      subst direction
      exact ⟨.keystone, roleAt_eq_some_of_tailValue (by
        simp [tailValue]
        omega)⟩
  case flag n =>
      simp [StrongForward] at hinput
      have hdirection : direction = west := by aesop
      subst direction
      exact ⟨.flagpole, roleAt_eq_some_of_tailValue (by
        simp [tailValue]
        omega)⟩
  case key n => simp [StrongForward] at hinput
  all_goals
    simp [StrongForward] at hinput
    subst_vars
    simp [roleAt, topValue, bottomValue, tailValue, topArmValue,
      bottomArmValue, topValue_eq_none_of_nonpositive,
      bottomValue_eq_none_of_nonnegative]

private theorem strongInputClosed_of_reachable {shape : Shape}
    (hreachable : ShapeReachable shape) {child parent : Role}
    {direction : Geometry.Direction 2} (hforward : StrongForward child direction parent)
    {q : Geometry.Position 2} (hchild : roleAt shape q = some child) :
    ∃ predecessorRole,
      roleAt shape (Geometry.Position.translate direction.step q) =
        some predecessorRole := by
  change Relation.ReflTransGen ShapeStep initialShape shape at hreachable
  induction hreachable with
  | refl =>
      rcases hforward with h | h | h | h | h | h | h | h | h | h |
          h | h | h | h | h | h | h | h | h | h <;>
        rcases h with ⟨rfl, rfl, rfl⟩ <;>
        rw [position_eq_point q] at hchild <;>
        simp [initialShape, roleAt, topValue, bottomValue, tailValue] at hchild
  | @tail middle finish hprefix hstep ih =>
      rcases hstep with ⟨newPosition, newRole, hnext⟩
      have hsub : Configuration.IsSubconfiguration
          (roleAt middle) (roleAt finish) := by
        rw [hnext.roleAt_place]
        exact Configuration.isSubconfiguration_place
          hnext.roleAt_before_target_eq_none
      by_cases hq : q = newPosition
      · subst q
        have hnewRole : newRole = child := by
          rw [hnext.roleAt_place] at hchild
          simpa [Configuration.place] using hchild
        subst child
        rcases hnext.strongInputOccupiedBefore ⟨parent, hforward⟩ with
          ⟨predecessorRole, hpredecessor⟩
        exact ⟨predecessorRole, hsub _ _ hpredecessor⟩
      · have hchildBefore : roleAt middle q = some child := by
          rw [hnext.roleAt_place] at hchild
          simpa [Configuration.place, hq] using hchild
        rcases ih hchildBefore with
          ⟨predecessorRole, hpredecessor⟩
        exact ⟨predecessorRole, hsub _ _ hpredecessor⟩

private theorem StrongForward.inputPrefixClosed {shape : Shape}
    {child parent : Role} {direction : Geometry.Direction 2}
    (hvalid : shape.Valid) (hforward : StrongForward child direction parent)
    {q : Geometry.Position 2} (hchild : roleAt shape q = some child) :
    ∃ predecessorRole,
      roleAt shape (Geometry.Position.translate direction.step q) =
        some predecessorRole :=
  strongInputClosed_of_reachable hvalid.reachable hforward hchild

private theorem topStem0_vacant_frontier {shape : Shape}
    {p : Geometry.Position 2}
    (hparent : roleAt shape (Geometry.Position.translate south.step p) =
      some .seed) (hfree : roleAt shape p = none) :
    ∃ after, Next shape p .topArm0 after := by
  have hq := roleAt_eq_seed_iff.mp hparent
  have hp : p = point 0 1 := by
    rw [position_eq_point p] at hq ⊢
    simp at hq ⊢
    omega
  subst p
  have hfreeTop := topValue_eq_none_of_roleAt_eq_none hfree
  rcases shape with ⟨top, bottom, tail⟩
  cases top
  case start =>
    exact ⟨⟨.stem0, bottom, tail⟩, Next.topStem0 bottom tail⟩
  all_goals simp only [topValue, topArmValue] at hfreeTop
  all_goals repeat' first | split at hfreeTop
  all_goals simp_all <;> omega

private theorem topStem1_vacant_frontier {shape : Shape}
    {p : Geometry.Position 2}
    (hparent : roleAt shape (Geometry.Position.translate south.step p) =
      some .topArm0) (hfree : roleAt shape p = none) :
    ∃ after, Next shape p .topArm1 after := by
  have hparentTop := topValue_eq_some_of_roleAt (by rfl) hparent
  have hfreeTop := topValue_eq_none_of_roleAt_eq_none hfree
  have hq := topArm0_position hparentTop
  have hp : p = point 0 2 := by
    rw [position_eq_point p] at hq ⊢
    simp at hq ⊢
    omega
  subst p
  rcases shape with ⟨top, bottom, tail⟩
  cases top
  case stem0 =>
    exact ⟨⟨.stem1, bottom, tail⟩, Next.topStem1 bottom tail⟩
  all_goals simp only [topValue, topArmValue] at hparentTop hfreeTop
  all_goals repeat' first | split at hparentTop | split at hfreeTop
  all_goals simp_all <;> omega

private theorem topOpen_vacant_frontier {shape : Shape}
    {p : Geometry.Position 2}
    (hparent : roleAt shape (Geometry.Position.translate south.step p) =
      some .topArm1) (hfree : roleAt shape p = none) :
    ∃ after, Next shape p .topArmTurn after := by
  have hparentTop := topValue_eq_some_of_roleAt (by rfl) hparent
  have hfreeTop := topValue_eq_none_of_roleAt_eq_none hfree
  have hq := topArm1_position hparentTop
  have hp : p = point 0 3 := by
    rw [position_eq_point p] at hq ⊢
    simp at hq ⊢
    omega
  subst p
  rcases shape with ⟨top, bottom, tail⟩
  cases top
  case stem1 =>
    exact ⟨⟨.open 0, bottom, tail⟩, Next.topOpen bottom tail⟩
  all_goals simp only [topValue, topArmValue] at hparentTop hfreeTop
  all_goals repeat' first | split at hparentTop | split at hfreeTop
  all_goals simp_all <;> omega

private theorem topMid_vacant_frontier {shape : Shape}
    {p : Geometry.Position 2}
    (hparent : roleAt shape (Geometry.Position.translate north.step p) =
      some .topFingerTurn) (hfree : roleAt shape p = none) :
    ∃ after, Next shape p .topFingerMid after := by
  have hparentTop := topValue_eq_some_of_roleAt (by rfl) hparent
  have hfreeTop := topValue_eq_none_of_roleAt_eq_none hfree
  rcases topFingerTurn_support hparentTop with ⟨n, hstage, hq⟩
  have hp : p = point (n + 1) 2 := by
    rw [position_eq_point p] at hq ⊢
    simp at hq ⊢
    omega
  subst p
  rcases shape with ⟨top, bottom, tail⟩
  simp only at hstage
  rcases hstage with hturn | hmid | htip
  · subst top
    exact ⟨⟨.mid n, bottom, tail⟩, Next.topMid n bottom tail⟩
  · subst top
    simp [topValue] at hfreeTop
  · subst top
    simp [topValue] at hfreeTop

private theorem topTip_vacant_frontier {shape : Shape}
    {p : Geometry.Position 2}
    (hparent : roleAt shape (Geometry.Position.translate north.step p) =
      some .topFingerMid) (hfree : roleAt shape p = none) :
    ∃ after, Next shape p .topFingerTip after := by
  have hparentTop := topValue_eq_some_of_roleAt (by rfl) hparent
  have hfreeTop := topValue_eq_none_of_roleAt_eq_none hfree
  rcases topFingerMid_support hparentTop with ⟨n, hstage, hq⟩
  have hp : p = point (n + 1) 1 := by
    rw [position_eq_point p] at hq ⊢
    simp at hq ⊢
    omega
  subst p
  rcases shape with ⟨top, bottom, tail⟩
  simp only at hstage
  rcases hstage with hmid | htip
  · subst top
    exact ⟨⟨.tip n, bottom, tail⟩, Next.topTip n bottom tail⟩
  · subst top
    simp [topValue] at hfreeTop

private theorem topOpen_of_turnParent {shape : Shape}
    {p : Geometry.Position 2}
    (hparent : roleAt shape (Geometry.Position.translate west.step p) =
      some .topArmTurn) (hfree : roleAt shape p = none) :
    ∃ n, shape.top = .open n ∧ p = point (n + 1) 3 := by
  have hparentTop := topValue_eq_some_of_roleAt (by rfl) hparent
  have hfreeTop := topValue_eq_none_of_roleAt_eq_none hfree
  have hq := topArmTurn_position hparentTop
  have hp : p = point 1 3 := by
    rw [position_eq_point p] at hq ⊢
    simp at hq ⊢
    omega
  subst p
  rcases shape with ⟨top, bottom, tail⟩
  cases top
  case «open» n =>
    cases n with
    | zero => exact ⟨0, rfl, rfl⟩
    | succ n =>
        simp [topValue, topArmValue] at hfreeTop
  all_goals simp only [topValue, topArmValue] at hparentTop hfreeTop
  all_goals repeat' first | split at hparentTop | split at hfreeTop
  all_goals simp_all <;> omega

private theorem topOpen_of_repeatParent {shape : Shape}
    {p : Geometry.Position 2}
    (hparent : roleAt shape (Geometry.Position.translate west.step p) =
      some .topArmRepeat) (hfree : roleAt shape p = none) :
    ∃ n, shape.top = .open n ∧ p = point (n + 1) 3 := by
  have hparentTop := topValue_eq_some_of_roleAt (by rfl) hparent
  have hfreeTop := topValue_eq_none_of_roleAt_eq_none hfree
  rcases topArmRepeat_support hparentTop with
    ⟨n, hstage, hy, hlower, hupper⟩
  have hpY : p 1 = 3 := by
    rw [position_eq_point p] at hy
    simpa [Geometry.Position.translate] using hy
  have hpLower : 2 ≤ p 0 := by
    rw [position_eq_point p] at hlower
    simp [Geometry.Position.translate] at hlower
    omega
  have hpUpper : p 0 ≤ (n : ℤ) + 1 := by
    rw [position_eq_point p] at hupper
    simp [Geometry.Position.translate] at hupper
    omega
  rcases shape with ⟨top, bottom, tail⟩
  simp only at hstage
  rcases hstage with hopen | hturn | hmid | htip
  · subst top
    have hpX : p 0 = (n : ℤ) + 1 := by
      by_contra hne
      have htarget : topValue (.open n) p = some .topArmRepeat := by
        rw [position_eq_point p]
        simp only [topValue, topArmValue]
        rw [if_neg (by simp; omega)]
        rw [if_neg (by simp; omega)]
        rw [if_neg (by simp; omega)]
        rw [if_pos (by simp; omega)]
      rw [htarget] at hfreeTop
      contradiction
    refine ⟨n, rfl, ?_⟩
    rw [position_eq_point p]
    apply point_eq_point.mpr
    omega
  · subst top
    rw [position_eq_point p] at hfreeTop
    simp only [topValue, topArmValue] at hfreeTop
    repeat' first | split at hfreeTop
    all_goals simp_all <;> omega
  · subst top
    rw [position_eq_point p] at hfreeTop
    simp only [topValue, topArmValue] at hfreeTop
    repeat' first | split at hfreeTop
    all_goals simp_all <;> omega
  · subst top
    rw [position_eq_point p] at hfreeTop
    simp only [topValue, topArmValue] at hfreeTop
    repeat' first | split at hfreeTop
    all_goals simp_all <;> omega

private theorem bottomStem0_vacant_frontier {shape : Shape}
    {p : Geometry.Position 2}
    (hparent : roleAt shape (Geometry.Position.translate north.step p) =
      some .seed) (hfree : roleAt shape p = none) :
    ∃ after, Next shape p .bottomArm0 after := by
  have hq := roleAt_eq_seed_iff.mp hparent
  have hp : p = point 0 (-1) := by
    rw [position_eq_point p] at hq ⊢
    simp at hq ⊢
    omega
  subst p
  have hfreeBottom := bottomValue_eq_none_of_roleAt_eq_none hfree
  rcases shape with ⟨top, bottom, tail⟩
  cases bottom
  case start =>
    exact ⟨⟨top, .stem0, tail⟩, Next.bottomStem0 top tail⟩
  all_goals simp only [bottomValue, bottomArmValue] at hfreeBottom
  all_goals repeat' first | split at hfreeBottom
  all_goals simp_all <;> omega

private theorem bottomStem1_vacant_frontier {shape : Shape}
    {p : Geometry.Position 2}
    (hparent : roleAt shape (Geometry.Position.translate north.step p) =
      some .bottomArm0) (hfree : roleAt shape p = none) :
    ∃ after, Next shape p .bottomArm1 after := by
  have hparentBottom := bottomValue_eq_some_of_roleAt (by rfl) hparent
  have hfreeBottom := bottomValue_eq_none_of_roleAt_eq_none hfree
  have hq := bottomArm0_position hparentBottom
  have hp : p = point 0 (-2) := by
    rw [position_eq_point p] at hq ⊢
    simp at hq ⊢
    omega
  subst p
  rcases shape with ⟨top, bottom, tail⟩
  cases bottom
  case stem0 =>
    exact ⟨⟨top, .stem1, tail⟩, Next.bottomStem1 top tail⟩
  all_goals simp only [bottomValue, bottomArmValue] at hparentBottom hfreeBottom
  all_goals repeat' first | split at hparentBottom | split at hfreeBottom
  all_goals simp_all <;> omega

private theorem bottomOpen_vacant_frontier {shape : Shape}
    {p : Geometry.Position 2}
    (hparent : roleAt shape (Geometry.Position.translate north.step p) =
      some .bottomArm1) (hfree : roleAt shape p = none) :
    ∃ after, Next shape p .bottomArmTurn after := by
  have hparentBottom := bottomValue_eq_some_of_roleAt (by rfl) hparent
  have hfreeBottom := bottomValue_eq_none_of_roleAt_eq_none hfree
  have hq := bottomArm1_position hparentBottom
  have hp : p = point 0 (-3) := by
    rw [position_eq_point p] at hq ⊢
    simp at hq ⊢
    omega
  subst p
  rcases shape with ⟨top, bottom, tail⟩
  cases bottom
  case stem1 =>
    exact ⟨⟨top, .open 0, tail⟩, Next.bottomOpen top tail⟩
  all_goals simp only [bottomValue, bottomArmValue] at hparentBottom hfreeBottom
  all_goals repeat' first | split at hparentBottom | split at hfreeBottom
  all_goals simp_all <;> omega

private theorem bottomMid_vacant_frontier {shape : Shape}
    {p : Geometry.Position 2}
    (hparent : roleAt shape (Geometry.Position.translate south.step p) =
      some .bottomFingerTurn) (hfree : roleAt shape p = none) :
    ∃ after, Next shape p .bottomFingerMid after := by
  have hparentBottom := bottomValue_eq_some_of_roleAt (by rfl) hparent
  have hfreeBottom := bottomValue_eq_none_of_roleAt_eq_none hfree
  rcases bottomFingerTurn_support hparentBottom with ⟨n, hstage, hq⟩
  have hp : p = point (n + 1) (-2) := by
    rw [position_eq_point p] at hq ⊢
    simp at hq ⊢
    omega
  subst p
  rcases shape with ⟨top, bottom, tail⟩
  simp only at hstage
  rcases hstage with hturn | hmid | htip
  · subst bottom
    exact ⟨⟨top, .mid n, tail⟩, Next.bottomMid n top tail⟩
  · subst bottom
    simp [bottomValue] at hfreeBottom
  · subst bottom
    simp [bottomValue] at hfreeBottom

private theorem bottomTip_vacant_frontier {shape : Shape}
    {p : Geometry.Position 2}
    (hparent : roleAt shape (Geometry.Position.translate south.step p) =
      some .bottomFingerMid) (hfree : roleAt shape p = none) :
    ∃ after, Next shape p .bottomFingerTip after := by
  have hparentBottom := bottomValue_eq_some_of_roleAt (by rfl) hparent
  have hfreeBottom := bottomValue_eq_none_of_roleAt_eq_none hfree
  rcases bottomFingerMid_support hparentBottom with ⟨n, hstage, hq⟩
  have hp : p = point (n + 1) (-1) := by
    rw [position_eq_point p] at hq ⊢
    simp at hq ⊢
    omega
  subst p
  rcases shape with ⟨top, bottom, tail⟩
  simp only at hstage
  rcases hstage with hmid | htip
  · subst bottom
    exact ⟨⟨top, .tip n, tail⟩, Next.bottomTip n top tail⟩
  · subst bottom
    simp [bottomValue] at hfreeBottom

private theorem bottomOpen_of_turnParent {shape : Shape}
    {p : Geometry.Position 2}
    (hparent : roleAt shape (Geometry.Position.translate west.step p) =
      some .bottomArmTurn) (hfree : roleAt shape p = none) :
    ∃ n, shape.bottom = .open n ∧ p = point (n + 1) (-3) := by
  have hparentBottom := bottomValue_eq_some_of_roleAt (by rfl) hparent
  have hfreeBottom := bottomValue_eq_none_of_roleAt_eq_none hfree
  have hq := bottomArmTurn_position hparentBottom
  have hp : p = point 1 (-3) := by
    rw [position_eq_point p] at hq ⊢
    simp at hq ⊢
    omega
  subst p
  rcases shape with ⟨top, bottom, tail⟩
  cases bottom
  case «open» n =>
    cases n with
    | zero => exact ⟨0, rfl, rfl⟩
    | succ n =>
        simp [bottomValue, bottomArmValue] at hfreeBottom
  all_goals simp only [bottomValue, bottomArmValue] at hparentBottom hfreeBottom
  all_goals repeat' first | split at hparentBottom | split at hfreeBottom
  all_goals simp_all <;> omega

private theorem bottomOpen_of_repeatParent {shape : Shape}
    {p : Geometry.Position 2}
    (hparent : roleAt shape (Geometry.Position.translate west.step p) =
      some .bottomArmRepeat) (hfree : roleAt shape p = none) :
    ∃ n, shape.bottom = .open n ∧ p = point (n + 1) (-3) := by
  have hparentBottom := bottomValue_eq_some_of_roleAt (by rfl) hparent
  have hfreeBottom := bottomValue_eq_none_of_roleAt_eq_none hfree
  rcases bottomArmRepeat_support hparentBottom with
    ⟨n, hstage, hy, hlower, hupper⟩
  have hpY : p 1 = -3 := by
    rw [position_eq_point p] at hy
    simpa [Geometry.Position.translate] using hy
  have hpLower : 2 ≤ p 0 := by
    rw [position_eq_point p] at hlower
    simp [Geometry.Position.translate] at hlower
    omega
  have hpUpper : p 0 ≤ (n : ℤ) + 1 := by
    rw [position_eq_point p] at hupper
    simp [Geometry.Position.translate] at hupper
    omega
  rcases shape with ⟨top, bottom, tail⟩
  simp only at hstage
  rcases hstage with hopen | hturn | hmid | htip
  · subst bottom
    have hpX : p 0 = (n : ℤ) + 1 := by
      by_contra hne
      have htarget : bottomValue (.open n) p = some .bottomArmRepeat := by
        rw [position_eq_point p]
        simp only [bottomValue, bottomArmValue]
        rw [if_neg (by simp; omega)]
        rw [if_neg (by simp; omega)]
        rw [if_neg (by simp; omega)]
        rw [if_pos (by simp; omega)]
      rw [htarget] at hfreeBottom
      contradiction
    refine ⟨n, rfl, ?_⟩
    rw [position_eq_point p]
    apply point_eq_point.mpr
    omega
  · subst bottom
    rw [position_eq_point p] at hfreeBottom
    simp only [bottomValue, bottomArmValue] at hfreeBottom
    repeat' first | split at hfreeBottom
    all_goals simp_all <;> omega
  · subst bottom
    rw [position_eq_point p] at hfreeBottom
    simp only [bottomValue, bottomArmValue] at hfreeBottom
    repeat' first | split at hfreeBottom
    all_goals simp_all <;> omega
  · subst bottom
    rw [position_eq_point p] at hfreeBottom
    simp only [bottomValue, bottomArmValue] at hfreeBottom
    repeat' first | split at hfreeBottom
    all_goals simp_all <;> omega

private theorem tailPole_vacant_frontier {shape : Shape}
    (hvalid : shape.Valid) {p : Geometry.Position 2}
    (hparent : roleAt shape (Geometry.Position.translate west.step p) =
      some .keystone) (hfree : roleAt shape p = none) :
    ∃ after, Next shape p .flagpole after := by
  have hparentTail := tailValue_eq_some_of_roleAt (by rfl) hparent
  have hfreeTail := tailValue_eq_none_of_roleAt_eq_none hfree
  rcases keystone_tailSupport hparentTail with ⟨n, hstage, hq⟩
  have hp : p = point (n + 2) 0 := by
    rw [position_eq_point p] at hq ⊢
    simp at hq ⊢
    omega
  subst p
  rcases shape with ⟨top, bottom, tail⟩
  simp only at hstage
  rcases hstage with hkey | hpole | hflag
  · subst tail
    simp [Shape.Valid] at hvalid
    rcases hvalid with ⟨htop, hbottom⟩
    subst top
    subst bottom
    exact ⟨⟨.tip n, .tip n, .pole n⟩, Next.pole n⟩
  · subst tail
    simp [tailValue] at hfreeTail
  · subst tail
    simp [tailValue] at hfreeTail

private theorem tailFlag_vacant_frontier {shape : Shape}
    (hvalid : shape.Valid) {p : Geometry.Position 2}
    (hparent : roleAt shape (Geometry.Position.translate west.step p) =
      some .flagpole) (hfree : roleAt shape p = none) :
    ∃ after, Next shape p .flag after := by
  have hparentTail := tailValue_eq_some_of_roleAt (by rfl) hparent
  have hfreeTail := tailValue_eq_none_of_roleAt_eq_none hfree
  rcases flagpole_tailSupport hparentTail with ⟨n, hstage, hq⟩
  have hp : p = point (n + 3) 0 := by
    rw [position_eq_point p] at hq ⊢
    simp at hq ⊢
    omega
  subst p
  rcases shape with ⟨top, bottom, tail⟩
  simp only at hstage
  rcases hstage with hpole | hflag
  · subst tail
    simp [Shape.Valid] at hvalid
    rcases hvalid with ⟨htop, hbottom⟩
    subst top
    subst bottom
    exact ⟨⟨.tip n, .tip n, .flag n⟩, Next.flag n⟩
  · subst tail
    simp [tailValue] at hfreeTail

/-- A vacant cell seeing a strength-two parent on one of the declared input
faces is exactly an advertised normal-form frontier event. -/
private theorem StrongForward.vacant_frontier {shape : Shape}
    {child parent : Role} {direction : Geometry.Direction 2}
    (hvalid : shape.Valid) (hforward : StrongForward child direction parent)
    {p : Geometry.Position 2}
    (hparent : roleAt shape (Geometry.Position.translate direction.step p) =
      some parent)
    (hfree : roleAt shape p = none) :
    ∃ after, Next shape p child after := by
  rcases hforward with h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h | h
  · rcases h with ⟨rfl, rfl, rfl⟩
    exact topStem0_vacant_frontier hparent hfree
  · rcases h with ⟨rfl, rfl, rfl⟩
    exact topStem1_vacant_frontier hparent hfree
  · rcases h with ⟨rfl, rfl, rfl⟩
    exact topOpen_vacant_frontier hparent hfree
  · rcases h with ⟨rfl, rfl, rfl⟩
    rcases topOpen_of_turnParent hparent hfree with ⟨n, htop, hp⟩
    rcases shape with ⟨top, bottom, tail⟩
    simp only at htop
    subst top
    subst p
    exact ⟨⟨.open (n + 1), bottom, tail⟩, Next.topRepeat n bottom tail⟩
  · rcases h with ⟨rfl, rfl, rfl⟩
    rcases topOpen_of_repeatParent hparent hfree with ⟨n, htop, hp⟩
    rcases shape with ⟨top, bottom, tail⟩
    simp only at htop
    subst top
    subst p
    exact ⟨⟨.open (n + 1), bottom, tail⟩, Next.topRepeat n bottom tail⟩
  · rcases h with ⟨rfl, rfl, rfl⟩
    rcases topOpen_of_turnParent hparent hfree with ⟨n, htop, hp⟩
    rcases shape with ⟨top, bottom, tail⟩
    simp only at htop
    subst top
    subst p
    exact ⟨⟨.turn n, bottom, tail⟩, Next.topTurn n bottom tail⟩
  · rcases h with ⟨rfl, rfl, rfl⟩
    rcases topOpen_of_repeatParent hparent hfree with ⟨n, htop, hp⟩
    rcases shape with ⟨top, bottom, tail⟩
    simp only at htop
    subst top
    subst p
    exact ⟨⟨.turn n, bottom, tail⟩, Next.topTurn n bottom tail⟩
  · rcases h with ⟨rfl, rfl, rfl⟩
    exact topMid_vacant_frontier hparent hfree
  · rcases h with ⟨rfl, rfl, rfl⟩
    exact topTip_vacant_frontier hparent hfree
  · rcases h with ⟨rfl, rfl, rfl⟩
    exact bottomStem0_vacant_frontier hparent hfree
  · rcases h with ⟨rfl, rfl, rfl⟩
    exact bottomStem1_vacant_frontier hparent hfree
  · rcases h with ⟨rfl, rfl, rfl⟩
    exact bottomOpen_vacant_frontier hparent hfree
  · rcases h with ⟨rfl, rfl, rfl⟩
    rcases bottomOpen_of_turnParent hparent hfree with ⟨n, hbottom, hp⟩
    rcases shape with ⟨top, bottom, tail⟩
    simp only at hbottom
    subst bottom
    subst p
    exact ⟨⟨top, .open (n + 1), tail⟩, Next.bottomRepeat n top tail⟩
  · rcases h with ⟨rfl, rfl, rfl⟩
    rcases bottomOpen_of_repeatParent hparent hfree with ⟨n, hbottom, hp⟩
    rcases shape with ⟨top, bottom, tail⟩
    simp only at hbottom
    subst bottom
    subst p
    exact ⟨⟨top, .open (n + 1), tail⟩, Next.bottomRepeat n top tail⟩
  · rcases h with ⟨rfl, rfl, rfl⟩
    rcases bottomOpen_of_turnParent hparent hfree with ⟨n, hbottom, hp⟩
    rcases shape with ⟨top, bottom, tail⟩
    simp only at hbottom
    subst bottom
    subst p
    exact ⟨⟨top, .turn n, tail⟩, Next.bottomTurn n top tail⟩
  · rcases h with ⟨rfl, rfl, rfl⟩
    rcases bottomOpen_of_repeatParent hparent hfree with ⟨n, hbottom, hp⟩
    rcases shape with ⟨top, bottom, tail⟩
    simp only at hbottom
    subst bottom
    subst p
    exact ⟨⟨top, .turn n, tail⟩, Next.bottomTurn n top tail⟩
  · rcases h with ⟨rfl, rfl, rfl⟩
    exact bottomMid_vacant_frontier hparent hfree
  · rcases h with ⟨rfl, rfl, rfl⟩
    exact bottomTip_vacant_frontier hparent hfree
  · rcases h with ⟨rfl, rfl, rfl⟩
    exact tailPole_vacant_frontier hvalid hparent hfree
  · rcases h with ⟨rfl, rfl, rfl⟩
    exact tailFlag_vacant_frontier hvalid hparent hfree

private theorem strongSide_implies_next {shape : Shape}
    (hvalid : shape.Valid) {p : Geometry.Position 2} {role : Role}
    (hfree : roleAt shape p = none) {direction : Geometry.Direction 2}
    (hstrength : contribution gluePhysics.interactionLaw
      (shapeAssembly shape) p (tile role) direction = 2) :
    ∃ after, Next shape p role after := by
  rcases contribution_eq_two_exposes_role shape p role direction hstrength with
    ⟨neighbor, hneighbor, hbond⟩
  rcases (bondStrength_eq_two_iff_strongForward role neighbor direction).mp
      hbond with hforward | hreverse
  · exact hforward.vacant_frontier hvalid hneighbor hfree
  · rcases hreverse.inputPrefixClosed hvalid hneighbor with
      ⟨predecessor, hpredecessor⟩
    have hcancel : Geometry.Position.translate direction.opposite.step
        (Geometry.Position.translate direction.step p) = p := by
      rw [Geometry.Direction.step_opposite]
      exact Geometry.Position.translate_neg direction.step p
    rw [hcancel, hfree] at hpredecessor
    contradiction

private theorem contribution_eq_one_exposes_role
    (shape : Shape) (p : Geometry.Position 2) (candidate : Role)
    (direction : Geometry.Direction 2)
    (hstrength : contribution gluePhysics.interactionLaw
      (shapeAssembly shape) p (tile candidate) direction = 1) :
    ∃ neighborRole,
      roleAt shape (Geometry.Position.translate direction.step p) =
          some neighborRole ∧
        bondStrength gluePhysics.interactionLaw
          (tile candidate) (tile neighborRole) direction = 1 := by
  unfold contribution at hstrength
  cases hrole : roleAt shape
      (Geometry.Position.translate direction.step p) with
  | none =>
      simp [shapeAssembly, hrole] at hstrength
  | some neighborRole =>
      refine ⟨neighborRole, rfl, ?_⟩
      simpa [shapeAssembly, hrole] using hstrength

private theorem keystone_north_match (neighbor : Role)
    (hbond : bondStrength gluePhysics.interactionLaw
      (tile .keystone) (tile neighbor) north = 1) :
    neighbor = .topFingerTip := by
  cases neighbor <;>
    first
    | rfl
    | exfalso
      revert hbond
      decide

private theorem keystone_south_match (neighbor : Role)
    (hbond : bondStrength gluePhysics.interactionLaw
      (tile .keystone) (tile neighbor) south = 1) :
    neighbor = .bottomFingerTip := by
  cases neighbor <;>
    first
    | rfl
    | exfalso
      revert hbond
      decide

/-- A printed upper fingertip can only come from the upper-track tip phase,
at its unique coordinate.  This is the track-separation fact used by the
cooperative frontier proof. -/
private theorem roleAt_eq_topFingerTip_iff {shape : Shape}
    {q : Geometry.Position 2} :
    roleAt shape q = some .topFingerTip ↔
      ∃ n, shape.top = .tip n ∧ q = point (n + 1) 1 := by
  constructor
  · intro hrole
    exact (topValue_eq_topFingerTip_iff shape.top q).mp
      (topValue_eq_some_of_roleAt (by rfl) hrole)
  · rintro ⟨n, hbranch, rfl⟩
    apply roleAt_eq_some_of_topValue
    exact (topValue_eq_topFingerTip_iff shape.top _).mpr
      ⟨n, hbranch, rfl⟩

/-- Lower-track counterpart of `roleAt_eq_topFingerTip_iff`. -/
private theorem roleAt_eq_bottomFingerTip_iff {shape : Shape}
    {q : Geometry.Position 2} :
    roleAt shape q = some .bottomFingerTip ↔
      ∃ n, shape.bottom = .tip n ∧ q = point (n + 1) (-1) := by
  constructor
  · intro hrole
    exact (bottomValue_eq_bottomFingerTip_iff shape.bottom q).mp
      (bottomValue_eq_some_of_roleAt (by rfl) hrole)
  · rintro ⟨n, hbranch, rfl⟩
    apply roleAt_eq_some_of_bottomValue
    exact (bottomValue_eq_bottomFingerTip_iff shape.bottom _).mpr
      ⟨n, hbranch, rfl⟩

private theorem weakKey_vacant_frontier {shape : Shape}
    (hvalid : shape.Valid) {p : Geometry.Position 2}
    (htop : roleAt shape (Geometry.Position.translate north.step p) =
      some .topFingerTip)
    (hbottom : roleAt shape (Geometry.Position.translate south.step p) =
      some .bottomFingerTip)
    (hfree : roleAt shape p = none) :
    ∃ after, Next shape p .keystone after := by
  rcases (roleAt_eq_topFingerTip_iff.mp htop) with
    ⟨topRepeats, hshapeTop, htopPosition⟩
  rcases (roleAt_eq_bottomFingerTip_iff.mp hbottom) with
    ⟨bottomRepeats, hshapeBottom, hbottomPosition⟩
  rw [position_eq_point p] at htopPosition hbottomPosition
  simp at htopPosition hbottomPosition
  have hrepeats : topRepeats = bottomRepeats := by omega
  have hp : p = point (topRepeats + 1) 0 := by
    rw [position_eq_point p]
    apply point_eq_point.mpr
    omega
  rcases shape with ⟨top, bottom, tail⟩
  simp only at hshapeTop hshapeBottom
  subst top
  subst bottom
  subst bottomRepeats
  subst p
  have hcolumn : (topRepeats : ℤ) + 1 ≠ 0 := by omega
  cases tail with
  | absent =>
      exact ⟨⟨.tip topRepeats, .tip topRepeats, .key topRepeats⟩,
        Next.key topRepeats⟩
  | key n =>
      simp [Shape.Valid] at hvalid
      rcases hvalid with ⟨rfl, _⟩
      have hoccupied :
          roleAt ⟨.tip topRepeats, .tip topRepeats, .key topRepeats⟩
            (point (topRepeats + 1) 0) = some .keystone :=
        roleAt_eq_some_of_tailValue (by simp [tailValue])
      rw [hoccupied] at hfree
      contradiction
  | pole n =>
      simp [Shape.Valid] at hvalid
      rcases hvalid with ⟨rfl, _⟩
      have hoccupied :
          roleAt ⟨.tip topRepeats, .tip topRepeats, .pole topRepeats⟩
            (point (topRepeats + 1) 0) = some .keystone :=
        roleAt_eq_some_of_tailValue (by simp [tailValue])
      rw [hoccupied] at hfree
      contradiction
  | flag n =>
      simp [Shape.Valid] at hvalid
      rcases hvalid with ⟨rfl, _⟩
      have hoccupied :
          roleAt ⟨.tip topRepeats, .tip topRepeats, .flag topRepeats⟩
            (point (topRepeats + 1) 0) = some .keystone :=
        roleAt_eq_some_of_tailValue (by simp [tailValue])
      rw [hoccupied] at hfree
      contradiction

private theorem enabled_keystone_implies_next (shape : Shape)
    (hvalid : shape.Valid) (p : Geometry.Position 2)
    (henabled : EnabledAt 2 gluePhysics.interactionLaw
      (shapeAssembly shape) p (tile .keystone)) :
    ∃ after, Next shape p .keystone after := by
  rcases henabled with ⟨hfreeAssembly, hstrength⟩
  have hfree : roleAt shape p = none := by
    unfold Configuration.Vacant shapeAssembly at hfreeAssembly
    cases hrole : roleAt shape p <;> simp [hrole] at hfreeAssembly ⊢
  rw [attachmentStrength_pageSum] at hstrength
  let a := contribution gluePhysics.interactionLaw
    (shapeAssembly shape) p (tile .keystone) north
  let b := contribution gluePhysics.interactionLaw
    (shapeAssembly shape) p (tile .keystone) east
  let c := contribution gluePhysics.interactionLaw
    (shapeAssembly shape) p (tile .keystone) south
  let d := contribution gluePhysics.interactionLaw
    (shapeAssembly shape) p (tile .keystone) west
  have hsum : 2 ≤ a + b + c + d := by
    simpa [a, b, c, d] using hstrength
  have hnorth := contribution_eq_zero_or_faceStrength
    (shapeAssembly shape) p (tile .keystone) north
  have heast := contribution_eq_zero_or_faceStrength
    (shapeAssembly shape) p (tile .keystone) east
  have hsouth := contribution_eq_zero_or_faceStrength
    (shapeAssembly shape) p (tile .keystone) south
  have hwest := contribution_eq_zero_of_blank
    (shapeAssembly shape) p (tile .keystone) west rfl
  have ha : a = 0 ∨ a = 1 := by
    simpa [a, faceStrength, tile, ports, Ports.at, strength, north] using hnorth
  have hb : b = 0 ∨ b = 2 := by
    simpa [b, faceStrength, tile, ports, Ports.at, strength, east] using heast
  have hc : c = 0 ∨ c = 1 := by
    simpa [c, faceStrength, tile, ports, Ports.at, strength, south] using hsouth
  have hd : d = 0 := by simpa [d] using hwest
  rcases hb with hbZero | hbTwo
  · have haOne : a = 1 := by
      omega
    have hcOne : c = 1 := by
      omega
    have hnorthOne : contribution gluePhysics.interactionLaw
        (shapeAssembly shape) p (tile .keystone) north = 1 := by
      simpa [a] using haOne
    have hsouthOne : contribution gluePhysics.interactionLaw
        (shapeAssembly shape) p (tile .keystone) south = 1 := by
      simpa [c] using hcOne
    rcases contribution_eq_one_exposes_role shape p .keystone north
        hnorthOne with ⟨topNeighbor, htop, htopBond⟩
    rcases contribution_eq_one_exposes_role shape p .keystone south
        hsouthOne with ⟨bottomNeighbor, hbottom, hbottomBond⟩
    have htopRole : topNeighbor = .topFingerTip :=
      keystone_north_match topNeighbor htopBond
    have hbottomRole : bottomNeighbor = .bottomFingerTip :=
      keystone_south_match bottomNeighbor hbottomBond
    subst topNeighbor
    subst bottomNeighbor
    exact weakKey_vacant_frontier hvalid htop hbottom hfree
  · have heastTwo : contribution gluePhysics.interactionLaw
        (shapeAssembly shape) p (tile .keystone) east = 2 := by
      simpa [b] using hbTwo
    exact strongSide_implies_next hvalid hfree heastTwo

private theorem vacant_roleAt_of_enabled {shape : Shape}
    {p : Geometry.Position 2} {role : Role}
    (henabled : EnabledAt 2 gluePhysics.interactionLaw
      (shapeAssembly shape) p (tile role)) : roleAt shape p = none := by
  have hfree := henabled.1
  unfold Configuration.Vacant shapeAssembly at hfree
  cases hrole : roleAt shape p <;> simp [hrole] at hfree ⊢

/-- Exact semantic frontier of every valid Figure-4 normal form. -/
theorem enabledAt_iff_exists_next (shape : Shape) (hvalid : shape.Valid)
    (p : Geometry.Position 2) (role : Role) :
    EnabledAt 2 gluePhysics.interactionLaw (shapeAssembly shape) p (tile role) ↔
      ∃ after, Next shape p role after := by
  constructor
  · intro henabled
    by_cases hkey : role = .keystone
    · subst role
      exact enabled_keystone_implies_next shape hvalid p henabled
    · rcases enabled_nonKeystone_has_strongSide shape p role hkey henabled with
        ⟨direction, hstrength⟩
      exact strongSide_implies_next hvalid
        (vacant_roleAt_of_enabled henabled) hstrength
  · rintro ⟨after, hnext⟩
    rcases hvalid.reachable.exists_finiteProduction with
      ⟨current, _, hcurrent⟩
    have hattach := hnext.canAttach current hcurrent
    simpa [system, hcurrent] using hattach.2

theorem mem_tileSet_iff_exists_role
    (candidate : TileType 2 (GluePort Glue)) :
    candidate ∈ tileSet ↔ ∃ role, tile role = candidate := by
  simp [tileSet]

/-- Inventory membership plus the exact enabled frontier, stated at the
paper-facing `CanAttach` layer. -/
theorem canAttach_iff_exists_next (shape : Shape) (hvalid : shape.Valid)
    (current : system.State) (hcurrent : current.1 = shapeAssembly shape)
    (p : Geometry.Position 2) (candidate : TileType 2 (GluePort Glue)) :
    system.CanAttach current p candidate ↔
      ∃ role after, candidate = tile role ∧ Next shape p role after := by
  constructor
  · rintro ⟨hinventory, henabled⟩
    rcases (mem_tileSet_iff_exists_role candidate).mp hinventory with
      ⟨role, hrole⟩
    subst candidate
    have henabledShape : EnabledAt 2 gluePhysics.interactionLaw
        (shapeAssembly shape) p (tile role) := by
      simpa [system, hcurrent] using henabled
    rcases (enabledAt_iff_exists_next shape hvalid p role).mp
        henabledShape with ⟨after, hnext⟩
    exact ⟨role, after, rfl, hnext⟩
  · rintro ⟨role, after, rfl, hnext⟩
    exact hnext.canAttach current hcurrent

/-- Sound normal form: every finite production from the Figure-4 seed is one
of the reachable coordinate shapes. -/
theorem FiniteProduces.exists_reachableShape {state : system.State}
    (hproduces : system.FiniteProduces system.seedState state) :
    ∃ shape, ShapeReachable shape ∧ state.1 = shapeAssembly shape := by
  change Relation.ReflTransGen system.OneStep system.seedState state at hproduces
  induction hproduces with
  | refl =>
      exact ⟨initialShape, ShapeReachable.initial, initialShape_assembly.symm⟩
  | @tail middle finish hprefix hstep ih =>
      rcases ih with ⟨shape, hreachable, hmiddle⟩
      rcases (system.oneStep_iff_exists_canAttach middle finish).mp hstep with
        ⟨p, candidate, hattach, rfl⟩
      rcases (canAttach_iff_exists_next shape hreachable.valid middle hmiddle
          p candidate).mp hattach with
        ⟨role, afterShape, hcandidate, hnext⟩
      subst candidate
      refine ⟨afterShape,
        hreachable.tail ⟨p, role, hnext⟩, ?_⟩
      rw [system.attachState_val, hmiddle, ← hnext.shapeAssembly_place]

/-- Soundness and completeness of the finite Figure-4 normal form. -/
theorem finiteProduces_iff_exists_reachableShape (state : system.State) :
    system.FiniteProduces system.seedState state ↔
      ∃ shape, ShapeReachable shape ∧ state.1 = shapeAssembly shape := by
  constructor
  · exact FiniteProduces.exists_reachableShape
  · rintro ⟨shape, hreachable, hstate⟩
    rcases hreachable.exists_finiteProduction with
      ⟨canonical, hcanonical, hraw⟩
    have heq : canonical = state := by
      apply Subtype.ext
      exact hraw.trans hstate.symm
    simpa [heq] using hcanonical

/-- A finite normal form has an outgoing abstract event. -/
def ShapeHasNext (shape : Shape) : Prop :=
  ∃ p role after, Next shape p role after

/-- The two kinds of finite terminal assembly in Figure 4: unequal completed
fingers without a tail, or an equal-finger assembly after the flag. -/
def Shape.TerminalForm : Shape → Prop
  | ⟨.tip top, .tip bottom, .absent⟩ => top ≠ bottom
  | ⟨_, _, .flag _⟩ => True
  | _ => False

private theorem topBranch_hasNext {top bottom : Branch} {tail : TailStage}
    (hnotTip : ∀ n, top ≠ .tip n) :
    ShapeHasNext ⟨top, bottom, tail⟩ := by
  cases top with
  | start =>
      exact ⟨point 0 1, .topArm0, ⟨.stem0, bottom, tail⟩,
        Next.topStem0 bottom tail⟩
  | stem0 =>
      exact ⟨point 0 2, .topArm1, ⟨.stem1, bottom, tail⟩,
        Next.topStem1 bottom tail⟩
  | stem1 =>
      exact ⟨point 0 3, .topArmTurn, ⟨.open 0, bottom, tail⟩,
        Next.topOpen bottom tail⟩
  | «open» n =>
      exact ⟨point (n + 1) 3, .topArmRepeat, ⟨.open (n + 1), bottom, tail⟩,
        Next.topRepeat n bottom tail⟩
  | turn n =>
      exact ⟨point (n + 1) 2, .topFingerMid, ⟨.mid n, bottom, tail⟩,
        Next.topMid n bottom tail⟩
  | mid n =>
      exact ⟨point (n + 1) 1, .topFingerTip, ⟨.tip n, bottom, tail⟩,
        Next.topTip n bottom tail⟩
  | tip n => exact (hnotTip n rfl).elim

private theorem bottomBranch_hasNext {top bottom : Branch} {tail : TailStage}
    (hnotTip : ∀ n, bottom ≠ .tip n) :
    ShapeHasNext ⟨top, bottom, tail⟩ := by
  cases bottom with
  | start =>
      exact ⟨point 0 (-1), .bottomArm0, ⟨top, .stem0, tail⟩,
        Next.bottomStem0 top tail⟩
  | stem0 =>
      exact ⟨point 0 (-2), .bottomArm1, ⟨top, .stem1, tail⟩,
        Next.bottomStem1 top tail⟩
  | stem1 =>
      exact ⟨point 0 (-3), .bottomArmTurn, ⟨top, .open 0, tail⟩,
        Next.bottomOpen top tail⟩
  | «open» n =>
      exact ⟨point (n + 1) (-3), .bottomArmRepeat,
        ⟨top, .open (n + 1), tail⟩, Next.bottomRepeat n top tail⟩
  | turn n =>
      exact ⟨point (n + 1) (-2), .bottomFingerMid, ⟨top, .mid n, tail⟩,
        Next.bottomMid n top tail⟩
  | mid n =>
      exact ⟨point (n + 1) (-1), .bottomFingerTip, ⟨top, .tip n, tail⟩,
        Next.bottomTip n top tail⟩
  | tip n => exact (hnotTip n rfl).elim

private theorem terminalForm_cases {shape : Shape}
    (hterminal : shape.TerminalForm) :
    (∃ top bottom,
      shape = ⟨.tip top, .tip bottom, .absent⟩ ∧ top ≠ bottom) ∨
    (∃ top bottom n, shape = ⟨top, bottom, .flag n⟩) := by
  rcases shape with ⟨top, bottom, tail⟩
  cases top <;> cases bottom <;> cases tail <;>
    simp [Shape.TerminalForm] at hterminal ⊢ <;> aesop

theorem shapeHasNext_iff_not_terminalForm (shape : Shape)
    (hvalid : shape.Valid) :
    ShapeHasNext shape ↔ ¬shape.TerminalForm := by
  constructor
  · intro hhas hterminal
    rcases terminalForm_cases hterminal with
      ⟨top, bottom, rfl, hne⟩ | ⟨top, bottom, n, rfl⟩
    · rcases hhas with ⟨p, role, after, hnext⟩
      cases hnext <;> simp_all
    · simp [Shape.Valid] at hvalid
      rcases hvalid with ⟨rfl, rfl⟩
      rcases hhas with ⟨p, role, after, hnext⟩
      cases hnext
  · intro hnotTerminal
    rcases shape with ⟨top, bottom, tail⟩
    by_cases htop : ∃ n, top = .tip n
    · rcases htop with ⟨topRepeats, rfl⟩
      by_cases hbottom : ∃ n, bottom = .tip n
      · rcases hbottom with ⟨bottomRepeats, rfl⟩
        cases tail with
        | absent =>
            have hrepeats : topRepeats = bottomRepeats := by
              by_contra hne
              exact hnotTerminal hne
            subst bottomRepeats
            exact ⟨point (topRepeats + 1) 0, .keystone,
              ⟨.tip topRepeats, .tip topRepeats, .key topRepeats⟩,
              Next.key topRepeats⟩
        | key n =>
            have hrepeats : topRepeats = n ∧ bottomRepeats = n := by
              simpa [Shape.Valid] using hvalid
            rcases hrepeats with ⟨htopRepeats, hbottomRepeats⟩
            subst topRepeats
            subst bottomRepeats
            exact ⟨point (n + 2) 0, .flagpole,
              ⟨.tip n, .tip n, .pole n⟩, Next.pole n⟩
        | pole n =>
            have hrepeats : topRepeats = n ∧ bottomRepeats = n := by
              simpa [Shape.Valid] using hvalid
            rcases hrepeats with ⟨htopRepeats, hbottomRepeats⟩
            subst topRepeats
            subst bottomRepeats
            exact ⟨point (n + 3) 0, .flag,
              ⟨.tip n, .tip n, .flag n⟩, Next.flag n⟩
        | flag n => exact (hnotTerminal trivial).elim
      · exact bottomBranch_hasNext
          (fun n heq => hbottom ⟨n, heq⟩)
    · exact topBranch_hasNext (fun n heq => htop ⟨n, heq⟩)

/-- Terminality of a finite produced state is exactly the two-panel terminal
dichotomy stated below Figure 4. -/
theorem terminal_iff_terminalForm {shape : Shape} (hvalid : shape.Valid)
    (state : system.State) (hstate : state.1 = shapeAssembly shape) :
    system.Terminal state ↔ shape.TerminalForm := by
  rw [system.terminal_iff_no_canAttach]
  constructor
  · intro hterminal
    by_contra hnot
    rcases (shapeHasNext_iff_not_terminalForm shape hvalid).mpr hnot with
      ⟨p, role, after, hnext⟩
    exact hterminal p (tile role) (hnext.canAttach state hstate)
  · intro hterminal p candidate hattach
    rcases (canAttach_iff_exists_next shape hvalid state hstate p candidate).mp
        hattach with ⟨role, after, _, hnext⟩
    have hhas : ShapeHasNext shape := ⟨p, role, after, hnext⟩
    exact (shapeHasNext_iff_not_terminalForm shape hvalid).mp hhas hterminal

end T18
end Witness
end Tile
