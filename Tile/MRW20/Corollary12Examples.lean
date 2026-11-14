/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.Corollary12
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# MRW20 Corollary 1.2: a non-vacuity instance

compiled after three controller repairs (import order, an explicit `List.nodup_range`
argument, `TwoHAM.System.singletonSeedATAM` in one simp set).
A one-tile 2HAM system with one strength-one glue on the east and west
ports and blank north/south ports.  The path `line n` consists of the
`n + 1` tiles at `(0,0),...,(n,0)`.
-/


namespace Tile
namespace MRW20
namespace Corollary12Examples

open Geometry ATAM ATAM.Paths ATAM.Paths.TypedWord

abbrev Label := Unit

/-- The sole glue has strength one. -/
def gluePhysics : GluePhysics Label where
  strength := fun _ => 1

/-- The four planar directions, named locally to keep the example explicit. -/
def eastDir : Direction 2 := ⟨0, .positive⟩
def westDir : Direction 2 := ⟨0, .negative⟩
def northDir : Direction 2 := ⟨1, .positive⟩
def southDir : Direction 2 := ⟨1, .negative⟩

/-- The unique tile type: the same glue on east/west, blank north/south. -/
def lineTile : TileType 2 (GluePort Label) := fun e =>
  if e.axis = (0 : Fin 2) then some () else none

@[simp] theorem lineTile_east : lineTile eastDir = some () := by
  simp [lineTile, eastDir]

@[simp] theorem lineTile_west : lineTile westDir = some () := by
  simp [lineTile, westDir]

@[simp] theorem lineTile_north : lineTile northDir = none := by
  simp [lineTile, northDir]

@[simp] theorem lineTile_south : lineTile southDir = none := by
  simp [lineTile, southDir]

/-- The concrete one-type 2HAM system.  Temperature one is built into
`TwoHAM.System.IsLegalAssembly` and `FinitelyProducible`. -/
def lineSystem : TwoHAM.System 2 Label where
  glue := gluePhysics
  tileSet := {lineTile}

@[simp] theorem lineTile_mem : lineTile ∈ lineSystem.tileSet := by
  simp [lineSystem]

@[simp] theorem lineSystem_tileSet_card : lineSystem.tileSet.card = 1 := by
  simp [lineSystem]

/-- The point `(n,0)`. -/
def linePos (n : ℕ) : Position 2 := ![(n : ℤ), 0]

@[simp] theorem linePos_zero_coord (n : ℕ) : linePos n 0 = n := rfl
@[simp] theorem linePos_one_coord (n : ℕ) : linePos n 1 = 0 := rfl

 theorem linePos_injective : Function.Injective linePos := by
  intro a b h
  have hcoord : (a : ℤ) = b := by
    simpa [linePos] using congrFun h 0
  exact_mod_cast hcoord

/-- The line node at index `n`. -/
def lineNode (n : ℕ) : Node 2 (GluePort Label) :=
  (linePos n, lineTile)

/-- Viewed from the child, the parent is its western neighbour. -/
theorem west_neighbor (n : ℕ) :
    Position.translate westDir.step (linePos (n + 1)) = linePos n := by
  funext axis
  fin_cases axis <;>
    simp [westDir, linePos, Position.translate, Direction.step,
      AxisSign.coefficient] <;>
    omega

/-- Every consecutive pair of line nodes has a positive unit-strength bond. -/
theorem line_step (n : ℕ) :
    PositiveRouteStep lineSystem.glue.interactionLaw
      (lineNode n) (lineNode (n + 1)) := by
  refine ⟨westDir, west_neighbor n, ?_⟩
  simp [bondStrength, lineNode, lineTile, westDir, lineSystem,
    gluePhysics, GluePhysics.interactionLaw, GluePhysics.bond,
    Direction.opposite, AxisSign.opposite]

/-- Nodes `(0,0),...,(n,0)`. -/
def lineNodes (n : ℕ) : TypedWord 2 (GluePort Label) :=
  (List.range (n + 1)).map lineNode

/-- The horizontal path of `n + 1` tiles, starting at the origin. -/
def line (n : ℕ) : TypedPath 2 lineSystem.glue.interactionLaw where
  nodes := lineNodes n
  ne_nil := by simp [lineNodes]
  simple := by
    refine ⟨?_, ?_⟩
    · have h := (List.nodup_range (n := n + 1)).map linePos_injective
      simpa [lineNodes, lineNode, TypedWord.positions,
        List.map_map, Function.comp_def] using h
    · unfold lineNodes
      rw [List.isChain_map, List.isChain_range_succ]
      intro k hk
      exact line_step k

@[simp] theorem line_nodes (n : ℕ) :
    (line n).nodes = (List.range (n + 1)).map lineNode := rfl

@[simp] theorem line_length (n : ℕ) :
    (line n).nodes.length = n + 1 := by
  simp [line, lineNodes]

@[simp] theorem line_getElem {n k : ℕ}
    (hk : k < (line n).nodes.length) :
    (line n).nodes[k] = lineNode k := by
  simp [line, lineNodes]

/-- The endpoints witness horizontal extent exactly `n`. -/
theorem line_extent (n : ℕ) :
    ExtentAtLeast (line n).nodes (0 : Fin 2) (n : ℤ) := by
  refine ⟨lineNode 0, ?_, lineNode n, ?_, ?_⟩
  · rw [line_nodes]
    exact List.mem_map.mpr
      ⟨0, List.mem_range.mpr (by omega), rfl⟩
  · rw [line_nodes]
    exact List.mem_map.mpr
      ⟨n, List.mem_range.mpr (by omega), rfl⟩
  · simp [lineNode, linePos]

/-! ## A structural finite history and its 2HAM image -/

/-- The singleton-seeded temperature-one aTAM used only to display the
one-tile-at-a-time history. -/
abbrev lineATAM : ATAM.System 2 Label :=
  lineSystem.singletonSeedATAM (lineNode 0) lineTile_mem

/-- Raw assembly after the first `n + 1` line cells have been placed. -/
def lineRaw : ℕ → RawAssembly 2 (GluePort Label)
  | 0 => ATAM.System.SingletonRoot.raw (linePos 0) lineTile
  | n + 1 => (lineRaw n).place (linePos (n + 1)) lineTile

@[simp] theorem lineRaw_zero : lineRaw 0 = lineATAM.seed := rfl

@[simp] theorem lineRaw_succ (n : ℕ) :
    lineRaw (n + 1) =
      (lineRaw n).place (linePos (n + 1)) lineTile := rfl

/-- Every already listed line position contains the unique tile. -/
theorem lineRaw_pos_of_le {n k : ℕ} (hk : k ≤ n) :
    lineRaw n (linePos k) = some lineTile := by
  induction n generalizing k with
  | zero =>
      have hkzero : k = 0 := by omega
      subst k
      exact ATAM.System.SingletonRoot.raw_root (linePos 0) lineTile
  | succ n ih =>
      by_cases hlast : k = n + 1
      · subst k
        rw [lineRaw_succ]
        exact Configuration.place_same _ _ _
      · have hkn : k ≤ n := by omega
        have hne : linePos k ≠ linePos (n + 1) := by
          intro hpos
          exact hlast (linePos_injective hpos)
        rw [lineRaw_succ, Configuration.place_of_ne _ _ hne]
        exact ih hkn

/-- Every line position strictly beyond the current endpoint is vacant. -/
theorem lineRaw_pos_of_gt {n k : ℕ} (hnk : n < k) :
    lineRaw n (linePos k) = none := by
  induction n generalizing k with
  | zero =>
      exact ATAM.System.SingletonRoot.raw_of_ne lineTile (by
        intro hpos
        have := linePos_injective hpos
        omega)
  | succ n ih =>
      have hne : linePos k ≠ linePos (n + 1) := by
        intro hpos
        have := linePos_injective hpos
        omega
      rw [lineRaw_succ, Configuration.place_of_ne _ _ hne]
      exact ih (by omega)

/-- The next cell is enabled by the west/east strength-one bond. -/
theorem canAttach_line (n : ℕ) {state : lineATAM.State}
    (hstate : state.1 = lineRaw n) :
    lineATAM.CanAttach state (linePos (n + 1)) lineTile := by
  unfold ATAM.System.CanAttach ATAM.EnabledAt
  refine ⟨?_, ?_, ?_⟩
  · change lineTile ∈ lineSystem.tileSet
    exact lineTile_mem
  · show state.1 (linePos (n + 1)) = none
    rw [hstate]
    exact lineRaw_pos_of_gt (Nat.lt_succ_self n)
  · have hwest :
        contribution lineATAM.glue.interactionLaw state.1
          (linePos (n + 1)) lineTile westDir = 1 := by
      unfold contribution
      rw [west_neighbor, hstate,
        lineRaw_pos_of_le (n := n) (k := n) le_rfl]
      simp [bondStrength, lineATAM, lineSystem, gluePhysics,
        lineTile, westDir, GluePhysics.interactionLaw,
        GluePhysics.bond, Direction.opposite, AxisSign.opposite,
        TwoHAM.System.singletonSeedATAM]
    change 1 ≤ attachmentStrength lineATAM.glue.interactionLaw state.1
      (linePos (n + 1)) lineTile
    exact hwest.symm.le.trans
      (Finset.single_le_sum (fun e _ => Nat.zero_le _)
        (Finset.mem_univ westDir))

/-- Legal aTAM stages carrying the exact raw line assembly. -/
noncomputable def lineState : (n : ℕ) →
    {state : lineATAM.State // state.1 = lineRaw n}
  | 0 =>
      ⟨lineATAM.seedState, by
        change lineATAM.seed = lineRaw 0
        exact lineRaw_zero.symm⟩
  | n + 1 =>
      let hattach := canAttach_line n (lineState n).2
      ⟨lineATAM.attachState (lineState n).1
          (linePos (n + 1)) lineTile hattach, by
        rw [ATAM.System.attachState_val, (lineState n).2,
          lineRaw_succ]⟩

/-- The displayed history is a finite one-tile attachment history. -/
theorem line_finiteProduces : ∀ n : ℕ,
    lineATAM.FiniteProduces lineATAM.seedState (lineState n).1
  | 0 => Relation.ReflTransGen.refl
  | n + 1 =>
      (line_finiteProduces n).tail
        (lineATAM.canAttach_oneStep (lineState n).1
          (linePos (n + 1)) lineTile
          (canAttach_line n (lineState n).2))

/-- The corresponding concrete 2HAM supertile is finitely producible.
`producible_of_finiteProduces` performs induction on the preceding history;
each successor invokes `FinitelyProducible.combine` with one produced
inventory singleton. -/
theorem lineAssembly_producible (n : ℕ) :
    lineSystem.Producible
      (lineSystem.classOf
        (lineSystem.asAssembly (lineNode 0) lineTile_mem
          (lineState n).1)) :=
  lineSystem.producible_of_finiteProduces
    (lineNode 0) lineTile_mem (line_finiteProduces n)

/-- The entire path occurs, with translation zero, in that produced supertile. -/
theorem line_pathProducible (n : ℕ) :
    lineSystem.PathProducible (line n) := by
  refine ⟨lineSystem.classOf
      (lineSystem.asAssembly (lineNode 0) lineTile_mem
        (lineState n).1),
    lineAssembly_producible n,
    lineSystem.asAssembly (lineNode 0) lineTile_mem
      (lineState n).1,
    rfl, 0, ?_⟩
  intro z hz
  rw [line_nodes] at hz
  rcases List.mem_map.mp hz with ⟨k, hk, rfl⟩
  have hkn : k ≤ n := by
    have := List.mem_range.mp hk
    omega
  change (lineState n).1.1
    (Position.translate 0 (linePos k)) = some lineTile
  rw [(lineState n).2]
  simpa [Position.translate] using
    (lineRaw_pos_of_le (n := n) (k := k) hkn)

/-! ## Direct period-one pumping -/

/-- The infinite horizontal ray from the origin. -/
def lineRay : TypedRay 2 lineSystem.glue.interactionLaw where
  node := lineNode
  injective := by
    intro a b h
    exact linePos_injective h
  step := line_step

@[simp] theorem lineRay_prefix_nodes (n : ℕ) :
    (lineRay.prefixPath n).nodes = (line n).nodes := rfl

/-- Every finite prefix of the horizontal ray is 2HAM path-producible. -/
theorem lineRay_prefixProducible :
    lineSystem.PrefixRayProducible lineRay := by
  intro n
  simpa only [TwoHAM.System.PathProducible,
    lineRay_prefix_nodes] using (line_pathProducible n)

/-- The displacement of the period-one pump. -/
def periodVector : Position 2 := ![1, 0]

/-- The pump vector from line index zero to one is `(1,0)`. -/
theorem line_pumpVector (N : ℕ) (hN : 1 ≤ N)
    (hj : 1 < (line N).nodes.length) :
    (line N).pumpVector 0 1
      (by rw [line_length]; omega) hj = periodVector := by
  unfold TypedPath.pumpVector
  rw [line_getElem, line_getElem]
  funext axis
  fin_cases axis <;>
    simp [lineNode, linePos, periodVector]

/-- Translating the node at one by `r` periods gives node `r+1`. -/
theorem lineNode_translate_period (r : ℕ) :
    (lineNode 1).translate (r • periodVector) =
      lineNode (r + 1) := by
  apply Prod.ext
  · funext axis
    fin_cases axis <;>
      simp [lineNode, linePos, periodVector, Node.translate,
        Position.translate] <;>
      push_cast <;>
      omega
  · rfl

/-- The pump word at indices `(0,1)` is exactly the horizontal ray. -/
theorem line_pumpWord_apply (N : ℕ) (hN : 1 ≤ N) (r : ℕ) :
    (line N).pumpWord 0 1 (by omega)
      (by rw [line_length]; omega) r = lineNode r := by
  let hij : 0 < 1 := by omega
  have hj : 1 < (line N).nodes.length := by
    rw [line_length]
    omega
  change (line N).pumpWord 0 1 hij hj r = lineNode r
  cases r with
  | zero =>
      rw [(line N).pumpWord_of_le 0 1 hij hj (by omega)]
      exact line_getElem (n := N) (k := 0)
        (by rw [line_length]; omega)
  | succ r =>
      have hclosed :=
        (line N).pumpWord_eq 0 1 hij hj r 0 (by omega)
      have hindex :
          0 + 1 + ((1 - 0) * r + 0) = r + 1 := by omega
      rw [hindex] at hclosed
      rw [hclosed]
      have hbase : (line N).nodes[1] = lineNode 1 :=
        line_getElem (n := N) (k := 1) hj
      rw [hbase, line_pumpVector N hN hj]
      exact lineNode_translate_period r

/-- Every nontrivial finite line is PrefixPumpable, witnessed directly by
period `(0,1)` and `lineRay`. -/
theorem line_prefixPumpable (N : ℕ) (hN : 1 ≤ N) :
    lineSystem.PrefixPumpable (line N) := by
  have hij : 0 < 1 := by omega
  have hj : 1 < (line N).nodes.length := by
    rw [line_length]
    omega
  refine ⟨0, 1, hij, hj, ?_⟩
  refine ⟨lineRay, ?_, lineRay_prefixProducible⟩
  funext r
  change lineNode r =
    (line N).pumpWord 0 1 hij hj r
  exact (line_pumpWord_apply N hN r).symm

/-! ## The Corollary 1.2 threshold instance -/

/-- The printed one-tile threshold. -/
def bound : ℕ := corollary12Bound 1

theorem bound_positive : 1 ≤ bound := by
  have h := corollary12Bound_pos 1 (by omega)
  unfold bound
  omega

/-- The requested conditional Corollary 1.2 instance at
`N = corollary12Bound 1`. -/
theorem corollary_instance
    (shieldLemma : ShieldLemmaStatement Label) :
    lineSystem.PrefixPumpable (line bound) ∨
      lineSystem.Fragile2HAM (line bound) := by
  apply corollary_1_2_of_shieldLemma
    shieldLemma lineSystem (line bound)
  · exact line_pathProducible bound
  · left
    rw [lineSystem_tileSet_card]
    change ExtentAtLeast (line bound).nodes 0 ((bound : ℤ) - 1)
    exact (line_extent bound).mono (by omega)

/-- The pump disjunct in the preceding theorem is independently inhabited;
it does not depend on `shieldLemma`. -/
theorem bound_line_prefixPumpable :
    lineSystem.PrefixPumpable (line bound) :=
  line_prefixPumpable bound bound_positive

end Corollary12Examples
end MRW20
end Tile
