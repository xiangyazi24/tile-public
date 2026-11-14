/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.ShapeFacts
import Tile.ATAM.Replay
import Tile.ATAM.Terminal
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Range
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe v

private theorem singleton_mem_eq
    {Label : Type v} [DecidableEq Label]
    {S : System 2 Label} {tile candidate : TTy Label}
    (htiles : S.tileSet = {tile})
    (hcandidate : candidate ∈ S.tileSet) :
    candidate = tile := by
  rw [htiles, Finset.mem_singleton] at hcandidate
  exact hcandidate

private theorem exists_seed_axis_minimum
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (tile : TTy Label)
    (htiles : S.tileSet = {tile}) (axis : Fin 2) :
    ∃ base : Pos,
      S.seed base = some tile ∧
      base ∈ S.seed.support ∧
      ∀ position ∈ S.seed.support, base axis ≤ position axis := by
  classical
  obtain ⟨witness, hwitness⟩ := S.seed_isAssembly.nonempty
  let supportFinset : Finset Pos := S.seed_finite.toFinset
  have hnonempty : supportFinset.Nonempty := by
    refine ⟨witness, ?_⟩
    simpa [supportFinset] using
      (S.seed_finite.mem_toFinset.2 hwitness)
  obtain ⟨base, hbaseFinite, hminimum⟩ :=
    supportFinset.exists_min_image
      (fun position : Pos => position axis) hnonempty
  have hbaseSupport : base ∈ S.seed.support := by
    exact S.seed_finite.mem_toFinset.1 (by
      simpa [supportFinset] using hbaseFinite)
  obtain ⟨candidate, hcandidate⟩ :=
    Option.ne_none_iff_exists'.mp hbaseSupport
  have hcandidateEq : candidate = tile :=
    singleton_mem_eq htiles
      (S.seed_usesOnly base candidate hcandidate)
  subst candidate
  refine ⟨base, hcandidate, hbaseSupport, ?_⟩
  intro position hposition
  exact hminimum position (by
    simpa [supportFinset] using
      (S.seed_finite.mem_toFinset.2 hposition))

private def westPosition (base : Pos) (index : ℕ) : Pos :=
  ![base 0 - (index : ℤ), base 1]

private def southPosition (base : Pos) (index : ℕ) : Pos :=
  ![base 0, base 1 - (index : ℤ)]

@[simp]
private theorem westPosition_zero (base : Pos) :
    westPosition base 0 = base := by
  funext coordinate
  fin_cases coordinate <;> simp [westPosition]

@[simp]
private theorem southPosition_zero (base : Pos) :
    southPosition base 0 = base := by
  funext coordinate
  fin_cases coordinate <;> simp [southPosition]

private def westNode {Label : Type v}
    (base : Pos) (tile : TTy Label) (index : ℕ) :
    Pos × TTy Label :=
  (westPosition base index, tile)

private def southNode {Label : Type v}
    (base : Pos) (tile : TTy Label) (index : ℕ) :
    Pos × TTy Label :=
  (southPosition base index, tile)

private def westTail {Label : Type v}
    (base : Pos) (tile : TTy Label) (start count : ℕ) :
    List (Pos × TTy Label) :=
  (List.range' (start + 1) count).map (westNode base tile)

private def southTail {Label : Type v}
    (base : Pos) (tile : TTy Label) (start count : ℕ) :
    List (Pos × TTy Label) :=
  (List.range' (start + 1) count).map (southNode base tile)

private theorem west_route_step
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (base : Pos) (tile : TTy Label)
    (hbond :
      0 < bondStrength S.glue.interactionLaw tile tile east)
    (index : ℕ) :
    PositiveRouteStep S.glue.interactionLaw
      (westNode base tile index)
      (westNode base tile (index + 1)) := by
  refine ⟨east, ?_, hbond⟩
  funext coordinate
  fin_cases coordinate <;>
    simp [westNode, westPosition, east, Position.translate,
      Direction.step, AxisSign.coefficient] <;>
    omega

private theorem south_route_step
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (base : Pos) (tile : TTy Label)
    (hbond :
      0 < bondStrength S.glue.interactionLaw tile tile north)
    (index : ℕ) :
    PositiveRouteStep S.glue.interactionLaw
      (southNode base tile index)
      (southNode base tile (index + 1)) := by
  refine ⟨north, ?_, hbond⟩
  funext coordinate
  fin_cases coordinate <;>
    simp [southNode, southPosition, north, Position.translate,
      Direction.step, AxisSign.coefficient] <;>
    omega

private theorem west_tail_positive
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (base : Pos) (tile : TTy Label)
    (hbond :
      0 < bondStrength S.glue.interactionLaw tile tile east)
    (start count : ℕ) :
    PositiveLabeledPath S.glue.interactionLaw
      (westNode base tile start)
      (westTail base tile start count) := by
  induction count generalizing start with
  | zero =>
      simp only [westTail, List.range'_zero, List.map_nil]
      exact .nil _
  | succ count ih =>
      rw [westTail, List.range'_succ, List.map_cons]
      refine .cons (west_route_step S base tile hbond start) ?_
      simpa [westTail, Nat.add_assoc] using
        (ih (start := start + 1))

private theorem south_tail_positive
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (base : Pos) (tile : TTy Label)
    (hbond :
      0 < bondStrength S.glue.interactionLaw tile tile north)
    (start count : ℕ) :
    PositiveLabeledPath S.glue.interactionLaw
      (southNode base tile start)
      (southTail base tile start count) := by
  induction count generalizing start with
  | zero =>
      simp only [southTail, List.range'_zero, List.map_nil]
      exact .nil _
  | succ count ih =>
      rw [southTail, List.range'_succ, List.map_cons]
      refine .cons (south_route_step S base tile hbond start) ?_
      simpa [southTail, Nat.add_assoc] using
        (ih (start := start + 1))

private theorem west_tail_positions_nodup
    {Label : Type v} (base : Pos) (tile : TTy Label)
    (start count : ℕ) :
    ((westTail base tile start count).map Prod.fst).Nodup := by
  rw [westTail, List.map_map]
  apply List.Nodup.map_on _ List.nodup_range'
  intro left _ right _ hequal
  have hcoordinate := congrFun hequal (0 : Fin 2)
  simp [Function.comp_apply, westNode, westPosition] at hcoordinate
  omega

private theorem south_tail_positions_nodup
    {Label : Type v} (base : Pos) (tile : TTy Label)
    (start count : ℕ) :
    ((southTail base tile start count).map Prod.fst).Nodup := by
  rw [southTail, List.map_map]
  apply List.Nodup.map_on _ List.nodup_range'
  intro left _ right _ hequal
  have hcoordinate := congrFun hequal (1 : Fin 2)
  simp [Function.comp_apply, southNode, southPosition] at hcoordinate
  omega

private theorem west_tail_inventory
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (base : Pos) (tile : TTy Label)
    (htile : tile ∈ S.tileSet) (start count : ℕ) :
    ∀ node ∈ westTail base tile start count,
      node.2 ∈ S.tileSet := by
  intro node hnode
  rw [westTail] at hnode
  obtain ⟨index, _, rfl⟩ := List.mem_map.mp hnode
  simpa [westNode] using htile

private theorem south_tail_inventory
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (base : Pos) (tile : TTy Label)
    (htile : tile ∈ S.tileSet) (start count : ℕ) :
    ∀ node ∈ southTail base tile start count,
      node.2 ∈ S.tileSet := by
  intro node hnode
  rw [southTail] at hnode
  obtain ⟨index, _, rfl⟩ := List.mem_map.mp hnode
  simpa [southNode] using htile

private theorem west_tail_vacant
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (base : Pos) (tile : TTy Label)
    (hminimum :
      ∀ position ∈ S.seed.support, base 0 ≤ position 0)
    (start count : ℕ) :
    ∀ node ∈ westTail base tile start count,
      Configuration.Vacant S.seedState.1 node.1 := by
  intro node hnode
  rw [westTail] at hnode
  obtain ⟨index, hindex, rfl⟩ := List.mem_map.mp hnode
  have hindexLower : start + 1 ≤ index :=
    (List.mem_range'_1.mp hindex).1
  have hindexPositive : 0 < index := by omega
  have hindexPositiveInt : 0 < (index : ℤ) :=
    Int.natCast_pos.mpr hindexPositive
  unfold Configuration.Vacant
  change S.seedState.1 (westPosition base index) = none
  have hseedState : S.seedState.1 = S.seed := rfl
  rw [hseedState]
  by_contra hoccupied
  have hsupport : westPosition base index ∈ S.seed.support :=
    (Configuration.mem_support S.seed _).2 hoccupied
  have hminimal := hminimum _ hsupport
  simp [westPosition] at hminimal
  omega

private theorem south_tail_vacant
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (base : Pos) (tile : TTy Label)
    (hminimum :
      ∀ position ∈ S.seed.support, base 1 ≤ position 1)
    (start count : ℕ) :
    ∀ node ∈ southTail base tile start count,
      Configuration.Vacant S.seedState.1 node.1 := by
  intro node hnode
  rw [southTail] at hnode
  obtain ⟨index, hindex, rfl⟩ := List.mem_map.mp hnode
  have hindexLower : start + 1 ≤ index :=
    (List.mem_range'_1.mp hindex).1
  have hindexPositive : 0 < index := by omega
  have hindexPositiveInt : 0 < (index : ℤ) :=
    Int.natCast_pos.mpr hindexPositive
  unfold Configuration.Vacant
  change S.seedState.1 (southPosition base index) = none
  have hseedState : S.seedState.1 = S.seed := rfl
  rw [hseedState]
  by_contra hoccupied
  have hsupport : southPosition base index ∈ S.seed.support :=
    (Configuration.mem_support S.seed _).2 hoccupied
  have hminimal := hminimum _ hsupport
  simp [southPosition] at hminimal
  omega

private theorem range_endpoint_mem
    (start count : ℕ) (hcount : 0 < count) :
    start + count ∈ List.range' (start + 1) count := by
  rw [List.mem_range'_1]
  omega

private theorem west_endpoint_mem
    {Label : Type v} (base : Pos) (tile : TTy Label)
    (start count : ℕ) (hcount : 0 < count) :
    westNode base tile (start + count) ∈
      westTail base tile start count := by
  unfold westTail
  exact List.mem_map.mpr
    ⟨start + count, range_endpoint_mem start count hcount, rfl⟩

private theorem south_endpoint_mem
    {Label : Type v} (base : Pos) (tile : TTy Label)
    (start count : ℕ) (hcount : 0 < count) :
    southNode base tile (start + count) ∈
      southTail base tile start count := by
  unfold southTail
  exact List.mem_map.mpr
    ⟨start + count, range_endpoint_mem start count hcount, rfl⟩

private def escapeLength (m : ℕ+) : ℕ :=
  3 * (m : ℕ)

private theorem escapeLength_pos (m : ℕ+) :
    0 < escapeLength m := by
  unfold escapeLength
  have hm := m.pos
  omega

private theorem simulationZone_lower_bounds
    (m : ℕ+) (N : ℕ) {position : Pos}
    (hposition : position ∈ simulationZone m N) :
    -(m : ℤ) ≤ position 0 ∧ -(m : ℤ) ≤ position 1 := by
  simp only [simulationZone, Set.mem_setOf_eq] at hposition
  have hm : 0 < (m : ℤ) := by
    simpa [scaleInt] using scaleInt_pos m
  have hNm : 0 ≤ (N : ℤ) * (m : ℤ) :=
    mul_nonneg (Int.ofNat_nonneg N) (le_of_lt hm)
  rcases hposition with hband | hrest
  · rcases hband with ⟨hx, _, hy, _⟩
    constructor <;> omega
  · rcases hrest with hleft | harm
    · rcases hleft with ⟨hx, _, hy, _⟩
      constructor <;> omega
    · rcases harm with ⟨hx, _, hy⟩
      constructor <;> omega

private theorem west_escape_below
    (m : ℕ+) (base : Pos)
    (hbase : base 0 < 2 * (m : ℤ)) :
    westPosition base (escapeLength m) 0 < -(m : ℤ) := by
  simp [westPosition, escapeLength]
  omega

private theorem south_escape_below
    (m : ℕ+) (base : Pos)
    (hbase : base 1 < 2 * (m : ℤ)) :
    southPosition base (escapeLength m) 1 < -(m : ℤ) := by
  simp [southPosition, escapeLength]
  omega

private theorem west_escape_not_mem_zone
    (N : ℕ) (m : ℕ+) (base : Pos)
    (hbase : base 0 < 2 * (m : ℤ)) :
    westPosition base (escapeLength m) ∉ simulationZone m N := by
  intro hzone
  have hlower := (simulationZone_lower_bounds m N hzone).1
  have hbelow := west_escape_below m base hbase
  omega

private theorem south_escape_not_mem_zone
    (N : ℕ) (m : ℕ+) (base : Pos)
    (hbase : base 1 < 2 * (m : ℤ)) :
    southPosition base (escapeLength m) ∉ simulationZone m N := by
  intro hzone
  have hlower := (simulationZone_lower_bounds m N hzone).2
  have hbelow := south_escape_below m base hbase
  omega

private theorem false_of_horizontal_self_bond
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+) (tile : TTy Label)
    (htiles : S.tileSet = {tile})
    (hshape : ShapeFacts S N m)
    (hbond :
      0 < bondStrength S.glue.interactionLaw tile tile east) :
    False := by
  obtain ⟨base, hbaseValue, hbaseSupport, hminimum⟩ :=
    exists_seed_axis_minimum S tile htiles (0 : Fin 2)
  have htile : tile ∈ S.tileSet := by
    rw [htiles]
    exact Finset.mem_singleton_self tile
  have hseedValue : S.seedState.1 base = some tile := by
    have hseedState : S.seedState.1 = S.seed := rfl
    rw [hseedState]
    exact hbaseValue
  have hchain :
      PositiveLabeledPath S.glue.interactionLaw
        (base, tile)
        (westTail base tile 0 (escapeLength m)) := by
    simpa [westNode] using
      (west_tail_positive S base tile hbond 0 (escapeLength m))
  obtain ⟨finish, hfinite, hplaced, _⟩ :=
    S.replayPositivePath htemp S.seedState (base, tile)
      (westTail base tile 0 (escapeLength m))
      hseedValue hchain
      (west_tail_positions_nodup base tile 0 (escapeLength m))
      (west_tail_inventory S base tile htile 0 (escapeLength m))
      (west_tail_vacant S base tile hminimum 0 (escapeLength m))
  have hendMem :
      westNode base tile (escapeLength m) ∈
        westTail base tile 0 (escapeLength m) := by
    simpa using
      (west_endpoint_mem base tile 0 (escapeLength m)
        (escapeLength_pos m))
  have hendValue :
      finish.1 (westPosition base (escapeLength m)) = some tile := by
    simpa [westNode] using
      (hplaced (westNode base tile (escapeLength m)) hendMem)
  have hendSupport :
      westPosition base (escapeLength m) ∈ finish.1.support := by
    exact (Configuration.mem_support finish.1 _).2 (by
      rw [hendValue]
      simp)
  have hproducible : S.Producible finish :=
    System.FiniteProduces.toProduces S hfinite
  have hzone :
      westPosition base (escapeLength m) ∈ simulationZone m N :=
    hshape.zone finish hproducible hendSupport
  have hbaseUpper : base 0 < 2 * (m : ℤ) :=
    (hshape.seedCage base hbaseSupport).2.1
  exact (west_escape_not_mem_zone N m base hbaseUpper) hzone

private theorem false_of_vertical_self_bond
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+) (tile : TTy Label)
    (htiles : S.tileSet = {tile})
    (hshape : ShapeFacts S N m)
    (hbond :
      0 < bondStrength S.glue.interactionLaw tile tile north) :
    False := by
  obtain ⟨base, hbaseValue, hbaseSupport, hminimum⟩ :=
    exists_seed_axis_minimum S tile htiles (1 : Fin 2)
  have htile : tile ∈ S.tileSet := by
    rw [htiles]
    exact Finset.mem_singleton_self tile
  have hseedValue : S.seedState.1 base = some tile := by
    have hseedState : S.seedState.1 = S.seed := rfl
    rw [hseedState]
    exact hbaseValue
  have hchain :
      PositiveLabeledPath S.glue.interactionLaw
        (base, tile)
        (southTail base tile 0 (escapeLength m)) := by
    simpa [southNode] using
      (south_tail_positive S base tile hbond 0 (escapeLength m))
  obtain ⟨finish, hfinite, hplaced, _⟩ :=
    S.replayPositivePath htemp S.seedState (base, tile)
      (southTail base tile 0 (escapeLength m))
      hseedValue hchain
      (south_tail_positions_nodup base tile 0 (escapeLength m))
      (south_tail_inventory S base tile htile 0 (escapeLength m))
      (south_tail_vacant S base tile hminimum 0 (escapeLength m))
  have hendMem :
      southNode base tile (escapeLength m) ∈
        southTail base tile 0 (escapeLength m) := by
    simpa using
      (south_endpoint_mem base tile 0 (escapeLength m)
        (escapeLength_pos m))
  have hendValue :
      finish.1 (southPosition base (escapeLength m)) = some tile := by
    simpa [southNode] using
      (hplaced (southNode base tile (escapeLength m)) hendMem)
  have hendSupport :
      southPosition base (escapeLength m) ∈ finish.1.support := by
    exact (Configuration.mem_support finish.1 _).2 (by
      rw [hendValue]
      simp)
  have hproducible : S.Producible finish :=
    System.FiniteProduces.toProduces S hfinite
  have hzone :
      southPosition base (escapeLength m) ∈ simulationZone m N :=
    hshape.zone finish hproducible hendSupport
  have hbaseUpper : base 1 < 2 * (m : ℤ) :=
    (hshape.seedCage base hbaseSupport).2.2.2
  exact (south_escape_not_mem_zone N m base hbaseUpper) hzone

private theorem planar_self_bond_zero
    {PortState : Type*}
    (law : Model.InteractionLaw PortState)
    (tile : TileType 2 PortState)
    (heast : ¬0 < bondStrength law tile tile east)
    (hnorth : ¬0 < bondStrength law tile tile north)
    (direction : Direction 2) :
    bondStrength law tile tile direction = 0 := by
  have heastZero : bondStrength law tile tile east = 0 :=
    Nat.eq_zero_of_not_pos heast
  have hnorthZero : bondStrength law tile tile north = 0 :=
    Nat.eq_zero_of_not_pos hnorth
  rcases direction with ⟨axis, sign⟩
  fin_cases axis <;> cases sign
  · calc
      bondStrength law tile tile ⟨0, .negative⟩ =
          bondStrength law tile tile east := by
        simpa [east, Direction.opposite, AxisSign.opposite] using
          (bondStrength_reverse law tile tile east)
      _ = 0 := heastZero
  · simpa [east] using heastZero
  · calc
      bondStrength law tile tile ⟨1, .negative⟩ =
          bondStrength law tile tile north := by
        simpa [north, Direction.opposite, AxisSign.opposite] using
          (bondStrength_reverse law tile tile north)
      _ = 0 := hnorthZero
  · simpa [north] using hnorthZero

private theorem seed_terminal_of_no_self_bonds
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (tile : TTy Label) (htiles : S.tileSet = {tile})
    (hzero : ∀ direction : Direction 2,
      bondStrength S.glue.interactionLaw tile tile direction = 0) :
    S.Terminal S.seedState := by
  apply (S.terminal_iff_no_canAttach S.seedState).2
  intro position candidate hattach
  have hcandidateEq : candidate = tile :=
    singleton_mem_eq htiles hattach.1
  subst candidate
  have hstrength :
      attachmentStrength S.glue.interactionLaw
        S.seedState.1 position tile = 0 := by
    unfold attachmentStrength
    apply Finset.sum_eq_zero
    intro direction _
    unfold contribution
    cases hneighbor :
        S.seedState.1
          (Position.translate direction.step position) with
    | none =>
        rfl
    | some neighbor =>
        have hneighborMem : neighbor ∈ S.tileSet :=
          S.seedState.2.1 _ _ hneighbor
        have hneighborEq : neighbor = tile :=
          singleton_mem_eq htiles hneighborMem
        subst neighbor
        exact hzero direction
  have hthreshold := hattach.2.2
  rw [htemp, hstrength] at hthreshold
  omega

private theorem false_of_seed_terminal
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (hshape : ShapeFacts S N m)
    (hterminal : S.Terminal S.seedState) :
    False := by
  let topBlock : Pos := ![((N : ℤ) + 1), 10]
  have htop :
      (extract m S.seedState.1 topBlock).support.Nonempty := by
    simpa [topBlock] using
      (hshape.terminalTop S.seedState
        S.seed_producible hterminal)
  obtain ⟨position, hcell, hoccupied⟩ :=
    (extract_support_nonempty_iff m S.seedState.1 topBlock).mp htop
  have hseedState : S.seedState.1 = S.seed := rfl
  have hseedOccupied : position ∈ S.seed.support := by
    rw [← hseedState]
    exact hoccupied
  have hyUpper : position 1 < 2 * (m : ℤ) :=
    (hshape.seedCage position hseedOccupied).2.2.2
  have hindex : blockIndex m position = topBlock :=
    (mem_cells_iff m topBlock position).mp hcell
  have hyIndex : blockIndex m position (1 : Fin 2) = 10 := by
    have hcoordinate := congrFun hindex (1 : Fin 2)
    simpa [topBlock] using hcoordinate
  have hyLower :=
    (coordinate_bounds_of_blockIndex_eq
      m position (1 : Fin 2) 10 hyIndex).1
  have hm : 0 < (m : ℤ) := by
    simpa [scaleInt] using scaleInt_pos m
  simp [scaleInt] at hyLower
  omega

theorem shapeFacts_false_of_singleton_inventory
    {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+) (hcard : S.tileSet.card = 1)
    (hshape : ShapeFacts S N m) : False := by
  obtain ⟨tile, htiles⟩ := Finset.card_eq_one.mp hcard
  by_cases heast :
      0 < bondStrength S.glue.interactionLaw tile tile east
  · exact false_of_horizontal_self_bond
      S htemp N m tile htiles hshape heast
  by_cases hnorth :
      0 < bondStrength S.glue.interactionLaw tile tile north
  · exact false_of_vertical_self_bond
      S htemp N m tile htiles hshape hnorth
  have hzero : ∀ direction : Direction 2,
      bondStrength S.glue.interactionLaw tile tile direction = 0 := by
    intro direction
    exact planar_self_bond_zero
      S.glue.interactionLaw tile heast hnorth direction
  have hterminal : S.Terminal S.seedState :=
    seed_terminal_of_no_self_bonds S htemp tile htiles hzero
  exact false_of_seed_terminal S N m hshape hterminal

end MW17
