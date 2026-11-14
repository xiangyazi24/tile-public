/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Witness.T18.Frontier
public import Tile.ATAM.LocalConsistency
public import Tile.ATAM.Locality

@[expose] public section


/-!
# Behavioral properties of the Figure-4 witness

The normal-form theorem turns the prose claims following Figure 4 into exact
statements about terminal outcomes, cooperative events, binding strength, and
glue compatibility.
-/

namespace Tile
namespace Witness
namespace T18

open ATAM

/-- Every advertised attachment binds with total strength exactly the system
temperature. -/
theorem Next.attachmentStrength_eq_two {before after : Shape}
    {p : Geometry.Position 2} {role : Role}
    (hnext : Next before p role after) (hvalid : before.Valid) :
    attachmentStrength gluePhysics.interactionLaw
      (shapeAssembly before) p (tile role) = 2 := by
  cases hnext <;>
    rw [attachmentStrength_pageSum] <;>
    simp only [contribution, shapeAssembly, translate_north, translate_east,
      translate_south, translate_west] <;>
    simp (disch := omega) [Shape.Valid, topValue, bottomValue, tailValue,
      topArmValue, bottomArmValue, bondStrength, gluePhysics,
      GluePhysics.interactionLaw, GluePhysics.bond, tile, ports, Ports.at,
      strength, north, east, south, west, Geometry.Direction.opposite,
      Geometry.AxisSign.opposite] at hvalid ⊢
  case topRepeat n bottom tail =>
    cases tail <;> split_ifs <;>
      simp_all [tile, ports, Ports.at] <;> omega
  case topTurn n bottom tail =>
    cases tail <;> split_ifs <;>
      simp_all [tile, ports, Ports.at] <;> omega
  case topMid n bottom tail =>
    cases tail <;> split_ifs <;>
      simp_all [Ports.at]
  case topTip n bottom tail =>
    cases tail <;> split_ifs <;>
      simp_all
  case bottomRepeat n top tail =>
    cases tail <;> split_ifs <;>
      simp_all [tile, ports, Ports.at] <;> omega
  case bottomTurn n top tail =>
    cases tail <;> split_ifs <;>
      simp_all [tile, ports, Ports.at] <;> omega
  case bottomMid n top tail =>
    cases tail <;> split_ifs <;>
      simp_all [Ports.at]
  case bottomTip n top tail =>
    cases tail <;> split_ifs <;>
      simp_all
  case key n =>
    cases roleAt ⟨.tip n, .tip n, .absent⟩ (point (n : ℤ) 0) <;> rfl
  case pole n =>
    have hzero : (n : ℤ) + 2 ≠ 0 := by omega
    have hwest : (n : ℤ) + 2 - 1 = (n : ℤ) + 1 := by omega
    simp [hzero, hwest, Ports.at]
  case flag n =>
    have hzero : (n : ℤ) + 3 ≠ 0 := by omega
    have heast : (n : ℤ) + 3 + 1 ≠ (n : ℤ) + 2 := by omega
    have hwest : (n : ℤ) + 3 - 1 = (n : ℤ) + 2 := by omega
    simp [hzero, heast, hwest, tile, ports, Ports.at]

/-- North-facing local contacts in every control transition agree. -/
private theorem Next.newTileMatchesNorth {before after : Shape}
    {p : Geometry.Position 2} {role : Role}
    (hnext : Next before p role after) (hvalid : before.Valid)
    {neighbor : TileType 2 (GluePort Glue)}
    (hneighbor : shapeAssembly before
      (Geometry.Position.translate north.step p) = some neighbor) :
    tile role north = neighbor south := by
  have hport := congrArg (Option.map fun candidate => candidate south) hneighbor
  clear hneighbor
  cases hnext <;>
    simp only [shapeAssembly, translate_north] at hport <;>
    simp_all [Shape.Valid, topValue, bottomValue, tailValue,
      topArmValue, bottomArmValue, tile, ports, Ports.at, north, south]
  all_goals try omega
  case bottomTip n top tail =>
    cases tail <;> simp_all

/-- East-facing local contacts in every control transition agree. -/
private theorem Next.newTileMatchesEast {before after : Shape}
    {p : Geometry.Position 2} {role : Role}
    (hnext : Next before p role after) (hvalid : before.Valid)
    {neighbor : TileType 2 (GluePort Glue)}
    (hneighbor : shapeAssembly before
      (Geometry.Position.translate east.step p) = some neighbor) :
    tile role east = neighbor west := by
  have hport := congrArg (Option.map fun candidate => candidate west) hneighbor
  clear hneighbor
  cases hnext <;>
    simp only [shapeAssembly, translate_east] at hport <;>
    simp_all [Shape.Valid, topValue, bottomValue,
      topArmValue, bottomArmValue, tile, ports, Ports.at, east, west]
  all_goals
    try split_ifs at hport <;>
      try simp_all <;>
      try omega
  case key n =>
    have htop : topValue (.tip n) (point ((n : ℤ) + 2) 0) = none :=
      topValue_eq_none_of_nonpositive _ _ (by simp)
    have hbottom : bottomValue (.tip n) (point ((n : ℤ) + 2) 0) = none :=
      bottomValue_eq_none_of_nonnegative _ _ (by simp)
    simp (disch := omega) [htop, hbottom, tailValue] at hport
  case pole n =>
    have htop : topValue (.tip n) (point ((n : ℤ) + 3) 0) = none :=
      topValue_eq_none_of_nonpositive _ _ (by simp)
    have hbottom : bottomValue (.tip n) (point ((n : ℤ) + 3) 0) = none :=
      bottomValue_eq_none_of_nonnegative _ _ (by simp)
    simp (disch := omega) [htop, hbottom, tailValue] at hport
  case flag n =>
    have htop : topValue (.tip n) (point ((n : ℤ) + 4) 0) = none :=
      topValue_eq_none_of_nonpositive _ _ (by simp)
    have hbottom : bottomValue (.tip n) (point ((n : ℤ) + 4) 0) = none :=
      bottomValue_eq_none_of_nonnegative _ _ (by simp)
    simp (disch := omega) [htop, hbottom, tailValue] at hport
    omega

/-- South-facing local contacts in every control transition agree. -/
private theorem Next.newTileMatchesSouth {before after : Shape}
    {p : Geometry.Position 2} {role : Role}
    (hnext : Next before p role after) (hvalid : before.Valid)
    {neighbor : TileType 2 (GluePort Glue)}
    (hneighbor : shapeAssembly before
      (Geometry.Position.translate south.step p) = some neighbor) :
    tile role south = neighbor north := by
  have hport := congrArg (Option.map fun candidate => candidate north) hneighbor
  clear hneighbor
  cases hnext <;>
    simp only [shapeAssembly, translate_south] at hport <;>
    simp_all [Shape.Valid, topValue, bottomValue, tailValue,
      topArmValue, bottomArmValue, tile, ports, Ports.at, south, north]
  all_goals try omega
  case topTip n bottom tail =>
    cases tail <;> simp_all

/-- West-facing local contacts in every control transition agree. -/
private theorem Next.newTileMatchesWest {before after : Shape}
    {p : Geometry.Position 2} {role : Role}
    (hnext : Next before p role after) (hvalid : before.Valid)
    {neighbor : TileType 2 (GluePort Glue)}
    (hneighbor : shapeAssembly before
      (Geometry.Position.translate west.step p) = some neighbor) :
    tile role west = neighbor east := by
  have hport := congrArg (Option.map fun candidate => candidate east) hneighbor
  clear hneighbor
  cases hnext <;>
    simp only [shapeAssembly, translate_west] at hport <;>
    simp_all [Shape.Valid, topValue, bottomValue,
      topArmValue, bottomArmValue, tile, ports, Ports.at, west, east]
  all_goals
    try split_ifs at hport <;>
      try simp_all
  case key n =>
    cases n with
    | zero =>
        simp_all [roleAt, topValue, bottomValue, tailValue, tile, ports, Ports.at]
    | succ n =>
        have htop : topValue (.tip (n + 1)) (point ((n : ℤ) + 1) 0) = none :=
          topValue_eq_none_of_nonpositive _ _ (by simp)
        have hbottom : bottomValue (.tip (n + 1)) (point ((n : ℤ) + 1) 0) = none :=
          bottomValue_eq_none_of_nonnegative _ _ (by simp)
        simp (disch := omega) [htop, hbottom, tailValue] at hport
  case pole n =>
    have htop : topValue (.tip n) (point ((n : ℤ) + 1) 0) = none :=
      topValue_eq_none_of_nonpositive _ _ (by simp)
    have hbottom : bottomValue (.tip n) (point ((n : ℤ) + 1) 0) = none :=
      bottomValue_eq_none_of_nonnegative _ _ (by simp)
    obtain ⟨neighborRole, hrole, heast⟩ := hport
    have hneighborRole : neighborRole = .keystone := by
      have hcoordinate : (n : ℤ) + 2 - 1 = (n : ℤ) + 1 := by omega
      rw [hcoordinate] at hrole
      have hroleEval :
          roleAt ⟨.tip n, .tip n, .key n⟩ (point ((n : ℤ) + 1) 0) =
            some .keystone := by simp [tailValue]
      rw [hroleEval] at hrole
      exact Option.some.inj hrole.symm
    subst neighborRole
    simpa [tile, ports, Ports.at] using heast
  case flag n =>
    have htop : topValue (.tip n) (point ((n : ℤ) + 2) 0) = none :=
      topValue_eq_none_of_nonpositive _ _ (by simp)
    have hbottom : bottomValue (.tip n) (point ((n : ℤ) + 2) 0) = none :=
      bottomValue_eq_none_of_nonnegative _ _ (by simp)
    obtain ⟨neighborRole, hrole, heast⟩ := hport
    have hneighborRole : neighborRole = .flagpole := by
      have hcoordinate : (n : ℤ) + 3 - 1 = (n : ℤ) + 2 := by omega
      rw [hcoordinate] at hrole
      have hroleEval :
          roleAt ⟨.tip n, .tip n, .pole n⟩ (point ((n : ℤ) + 2) 0) =
            some .flagpole := by simp [tailValue]
      rw [hroleEval] at hrole
      exact Option.some.inj hrole.symm
    subst neighborRole
    simpa [tile, ports, Ports.at] using heast

/-- The new tile of a control transition agrees with every already occupied
neighbor.  This is the finite local table check used by the generic placement
invariant below. -/
private theorem Next.newTileMatchesNeighbors {before after : Shape}
    {p : Geometry.Position 2} {role : Role}
    (hnext : Next before p role after) (hvalid : before.Valid) :
    ∀ direction neighbor,
      shapeAssembly before
          (Geometry.Position.translate direction.step p) = some neighbor →
        tile role direction = neighbor direction.opposite := by
  intro direction neighbor hneighbor
  rcases direction_eq_page_direction direction with rfl | rfl | rfl | rfl
  · simpa using hnext.newTileMatchesNorth hvalid hneighbor
  · simpa using hnext.newTileMatchesEast hvalid hneighbor
  · simpa using hnext.newTileMatchesSouth hvalid hneighbor
  · simpa using hnext.newTileMatchesWest hvalid hneighbor

/-- Every occupied adjacency in a valid coordinate normal form carries the
same port on both abutting faces. -/
theorem shapeAssembly_noGlueMismatches (shape : Shape) (hvalid : shape.Valid) :
    NoGlueMismatches (shapeAssembly shape) := by
  have hreachable := hvalid.reachable
  change Relation.ReflTransGen ShapeStep initialShape shape at hreachable
  induction hreachable with
  | refl =>
      rw [initialShape_assembly]
      intro p direction first second hfirst hsecond
      by_cases hp : p = Geometry.Position.origin
      · subst p
        have hneighborNe :
            Geometry.Position.translate direction.step
                Geometry.Position.origin ≠ Geometry.Position.origin :=
          (Geometry.Adjacent.ne
            (Geometry.Adjacent.of_step Geometry.Position.origin direction)).symm
        rw [rawSeed_of_ne hneighborNe] at hsecond
        contradiction
      · rw [rawSeed_of_ne hp] at hfirst
        contradiction
  | @tail before after hprefix hstep ih =>
      rcases hstep with ⟨p, role, hnext⟩
      rw [hnext.shapeAssembly_place]
      exact NoGlueMismatches.place (ih (ShapeReachable.valid hprefix))
        (hnext.newTileMatchesNeighbors (ShapeReachable.valid hprefix))

/-- Exact initial binding strength for every finite Figure-4 production. -/
theorem FiniteProduces.attachmentStrength_eq_two {state : system.State}
    (hproduces : system.FiniteProduces system.seedState state)
    {p : Geometry.Position 2} {candidate : TileType 2 (GluePort Glue)}
    (hattach : system.CanAttach state p candidate) :
    attachmentStrength gluePhysics.interactionLaw state.1 p candidate = 2 := by
  rcases FiniteProduces.exists_reachableShape hproduces with
    ⟨shape, hreachable, hstate⟩
  rcases (canAttach_iff_exists_next shape hreachable.valid state hstate
      p candidate).mp hattach with
    ⟨role, after, hcandidate, hnext⟩
  subst candidate
  simpa [hstate] using hnext.attachmentStrength_eq_two hreachable.valid

/-- Glue compatibility for every finite Figure-4 production. -/
theorem FiniteProduces.noGlueMismatches {state : system.State}
    (hproduces : system.FiniteProduces system.seedState state) :
    NoGlueMismatches state.1 := by
  rcases FiniteProduces.exists_reachableShape hproduces with
    ⟨shape, hreachable, hstate⟩
  rw [hstate]
  exact shapeAssembly_noGlueMismatches shape hreachable.valid

/-- The exact-threshold half of local consistency holds for both finite and
omega productions.  At an omega limit the attachment neighborhood has already
stabilized at one finite prefix. -/
theorem system_exactThresholdGrowth : system.ExactThresholdGrowth := by
  intro state hproduces p candidate hattach
  rcases hproduces with hfinite | homega
  · simpa [system] using
      FiniteProduces.attachmentStrength_eq_two hfinite hattach
  · rcases homega with ⟨run, hresult⟩
    subst state
    rcases run.canAttach_eventually_of_limit system hattach with
      ⟨attachmentStage, hattachmentStage⟩
    rcases run.eventually_sameAttachmentView system p with
      ⟨viewStage, hviewStage⟩
    let stage := max attachmentStage viewStage
    have hattachAtStage : system.CanAttach (run.state stage) p candidate :=
      hattachmentStage stage (Nat.le_max_left _ _)
    have hprefix :
        system.FiniteProduces system.seedState (run.state stage) := by
      change system.dynamics.FiniteProduces system.seedState (run.state stage)
      exact run.finiteProduces_state stage
    have hexact :=
      FiniteProduces.attachmentStrength_eq_two hprefix hattachAtStage
    have hsame := attachmentStrength_eq_of_sameAttachmentView
      (law := gluePhysics.interactionLaw)
      (hviewStage stage (Nat.le_max_right _ _)) candidate
    change attachmentStrength gluePhysics.interactionLaw
      (run.limitRaw system) p candidate = 2
    exact hsame.symm.trans hexact

/-- The mismatch-free half of local consistency also passes to omega unions:
two occupied neighbors are both present at a common finite prefix. -/
theorem system_produciblyMismatchFree :
    system.ProduciblyMismatchFree := by
  intro state hproduces
  rcases hproduces with hfinite | homega
  · exact FiniteProduces.noGlueMismatches hfinite
  · rcases homega with ⟨run, hresult⟩
    subst state
    intro p direction first second hfirst hsecond
    change run.limitRaw system p = some first at hfirst
    change run.limitRaw system
      (Geometry.Position.translate direction.step p) = some second at hsecond
    rcases (run.limitRaw_eq_some_iff system p first).mp hfirst with
      ⟨firstStage, hfirstStage⟩
    rcases (run.limitRaw_eq_some_iff system
        (Geometry.Position.translate direction.step p) second).mp hsecond with
      ⟨secondStage, hsecondStage⟩
    let stage := max firstStage secondStage
    have hfirstAtStage : (run.state stage).1 p = some first :=
      (run.toOmegaChain system).mono (Nat.le_max_left _ _) p first hfirstStage
    have hsecondAtStage : (run.state stage).1
        (Geometry.Position.translate direction.step p) = some second :=
      (run.toOmegaChain system).mono (Nat.le_max_right _ _) _ second
        hsecondStage
    have hprefix :
        system.FiniteProduces system.seedState (run.state stage) := by
      change system.dynamics.FiniteProduces system.seedState (run.state stage)
      exact run.finiteProduces_state stage
    exact FiniteProduces.noGlueMismatches hprefix p direction first second
      hfirstAtStage hsecondAtStage

/-- The Figure-4 temperature-two witness belongs to the standard locally
consistent class. -/
theorem system_locallyConsistent : system.LocallyConsistent :=
  ⟨system_exactThresholdGrowth, system_produciblyMismatchFree⟩

private theorem Next.keystone_contribution_le_one {before after : Shape}
    {p : Geometry.Position 2} {role : Role}
    (hnext : Next before p role after) (hrole : role = .keystone)
    (direction : Geometry.Direction 2) :
    contribution gluePhysics.interactionLaw
      (shapeAssembly before) p (tile role) direction ≤ 1 := by
  subst role
  cases hnext with
  | key n =>
      rcases direction_eq_page_direction direction with
        rfl | rfl | rfl | rfl <;>
        simp only [contribution, shapeAssembly, translate_north, translate_east,
          translate_south, translate_west] <;>
        simp [roleAt, topValue, bottomValue,
          topArmValue, bottomArmValue, tailValue, bondStrength, gluePhysics,
          GluePhysics.interactionLaw, GluePhysics.bond, tile, ports, Ports.at,
          strength, north, east, south, west, Geometry.Direction.opposite,
          Geometry.AxisSign.opposite]
      all_goals
        split_ifs <;> simp_all <;> omega

/-- The keystone is exactly the cooperative event among all Figure-4
transitions; every other event has one side that already reaches temperature
two. -/
theorem Next.cooperativeEvent_iff_keystone {before after : Shape}
    {p : Geometry.Position 2} {role : Role}
    (hnext : Next before p role after) (hvalid : before.Valid) :
    CooperativeEvent 2 gluePhysics.interactionLaw
      (shapeAssembly before) p (tile role) ↔ role = .keystone := by
  have henabled : EnabledAt 2 gluePhysics.interactionLaw
      (shapeAssembly before) p (tile role) := by
    refine ⟨hnext.shapeAssembly_before_vacant, ?_⟩
    rw [hnext.attachmentStrength_eq_two hvalid]
  constructor
  · rintro ⟨_, hnonsingle⟩
    by_contra hrole
    apply hnonsingle
    rcases enabled_nonKeystone_has_strongSide before p role hrole henabled with
      ⟨direction, hstrength⟩
    exact ⟨direction, by omega⟩
  · intro hrole
    refine ⟨henabled, ?_⟩
    rintro ⟨direction, hdirection⟩
    have hle := hnext.keystone_contribution_le_one hrole direction
    omega

end T18
end Witness
end Tile
