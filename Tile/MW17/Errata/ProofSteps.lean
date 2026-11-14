/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
MW17 errata: kernel checks for printed proof steps (docs/errata/mw17.md E1, E2, E4).
against lean/mw17-port 273519371; seven `decide` sites on
non-decidable goals (vacancy, HasGlue, OutputDir, CanAttach) replaced by the controller with structural
proofs. Controller compile: 29 theorems, standard axioms.

E1: the typed recurrence fails at the initial pumping endpoint.
E2: the literal midpoint-only visibility test includes a north output.
E4: Definition 2.2's producible union need not grow in the listed order;
    the refuted printed assertion is footnote 6, not the definition.

The two MW17 namespaces are intentional:
* _root_.MW17 contains the ported paper definitions and Cov52 fixture;
* Tile.MW17 contains the native typed-path/visibility consumers.
-/
import Tile.MW17.Definitions.Def_MW17_defs
import Tile.MW17.Definitions.Def_MW17_shape
import Tile.MW17.Frame
import Tile.MW17.Visibility
import Tile.MW17.Order
import Tile.MW17.PumpVisibility
import Tile.ATAM.PrivateBondTable
import Tile.MW17.Lemmas.Cov52

namespace Tile.MW17.ErrataProofSteps

open Geometry Geometry.Planar ATAM ATAM.Paths
open _root_.MW17.Lemma52Example (sys tile interacts_of)

/-! ## Adapter to the existing ported Definition 2.2 -/

private theorem typed_nodes_isPath
    {Label : Type*} [DecidableEq Label]
    {S : System 2 Label}
    (P : TypedPath 2 S.glue.interactionLaw) :
    _root_.MW17.IsPath S P.nodes := by
  have htl (n : ℕ) (hn : n < P.nodes.length) :
      _root_.MW17.tl P.nodes n = P.nodes[n] := by
    simp only [_root_.MW17.tl, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hn, Option.getD_some]
  refine ⟨?_, ?_⟩
  · intro i hi
    change PositiveRouteStep S.glue.interactionLaw
      (_root_.MW17.tl P.nodes i)
      (_root_.MW17.tl P.nodes (i + 1))
    rw [htl i (by omega), htl (i + 1) hi]
    exact P.chain.getElem i hi
  · intro i j hi hj h
    change (_root_.MW17.tl P.nodes i).1 =
      (_root_.MW17.tl P.nodes j).1 at h
    rw [htl i hi, htl j hj] at h
    have hmap :
        (P.nodes.map Prod.fst)[i]'(by simpa using hi) =
          (P.nodes.map Prod.fst)[j]'(by simpa using hj) := by
      simpa only [List.getElem_map] using h
    exact P.nodup.getElem_inj_iff.mp hmap

/-! ## E1: a two-tile source in the existing flipped-L system -/

/-- In T_1, the arm tile at (1,0) followed by the corner at (2,0).
Their intervening glue matches, but their east ports differ. -/
def eOnePath :
    TypedPath 2
      (_root_.MW17.FlippedL.system.{0} 1).glue.interactionLaw where
  nodes :=
    [((![1, 0] : Position 2), _root_.MW17.FlippedL.armTile 1 0),
     ((![2, 0] : Position 2), _root_.MW17.FlippedL.cornerTile 1)]
  ne_nil := by decide
  simple := by
    refine ⟨by decide,
      List.IsChain.cons_cons ?_ (List.isChain_singleton _)⟩
    exact ⟨_root_.MW17.west, by decide, by decide⟩

/-- The source is even seed-anchored and uses the actual inventory.
Thus the example also satisfies Definition 2.4's producibility context. -/
theorem eOne_seedAnchored :
    SeedAnchored (_root_.MW17.FlippedL.system.{0} 1)
      (Position.origin, _root_.MW17.FlippedL.seedTile 1) eOnePath where
  parent_occupied := by decide
  parent_step := by
    exact ⟨_root_.MW17.west, by decide, by decide⟩
  inventory := by
    intro n hn
    simp only [eOnePath, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl <;> decide
  vacant := by
    intro n hn
    show System.SingletonRoot.raw Position.origin (_root_.MW17.FlippedL.seedTile 1) n.1 = none
    apply System.SingletonRoot.raw_of_ne
    simp only [eOnePath, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl <;>
      simp [Position.origin, funext_iff, Fin.forall_fin_two]

/-- The failed equality is at k=i=0, j=1. Projection to the east
port gives none = some(g_1); positions are not the problem. -/
theorem eOne_endpoint_false :
    eOnePath.pumpWord 0 1 (by decide) (by decide) (0 + (1 - 0)) ≠
      (eOnePath.pumpWord 0 1 (by decide) (by decide) 0).translate
        (eOnePath.pumpVector 0 1 (by decide) (by decide)) := by
  intro h
  have ht := congrArg
    (fun n : Node 2 (GluePort (_root_.MW17.FlippedL.Label.{0} 1)) =>
      n.2 _root_.MW17.east) h
  change (none : GluePort (_root_.MW17.FlippedL.Label.{0} 1)) =
    some (_root_.MW17.FlippedL.glue 1 1) at ht
  cases ht

/-- MW17 Lemma 2.5, literal typed recurrence, on this source. -/
theorem eOne_printed_false :
    ¬ (∀ k : ℕ, 0 ≤ k →
      eOnePath.pumpWord 0 1 (by decide) (by decide) (k + (1 - 0)) =
        (eOnePath.pumpWord 0 1 (by decide) (by decide) k).translate
          (eOnePath.pumpVector 0 1 (by decide) (by decide))) := by
  intro h
  exact eOne_endpoint_false (h 0 (by decide))

/-- The position recurrence includes the endpoint, as in PUMP2. -/
theorem eOne_position_period :
    ∀ k : ℕ, 0 ≤ k →
      (eOnePath.pumpWord 0 1 (by decide) (by decide)
        (k + (1 - 0))).1 =
        Position.translate
          (eOnePath.pumpVector 0 1 (by decide) (by decide))
          (eOnePath.pumpWord 0 1 (by decide) (by decide) k).1 :=
  (eOnePath.pumpWord_period 0 1 (by decide) (by decide)).1

/-- The full typed recurrence is valid strictly after the endpoint. -/
theorem eOne_typed_period_after_endpoint :
    ∀ k : ℕ, 0 < k →
      eOnePath.pumpWord 0 1 (by decide) (by decide) (k + (1 - 0)) =
        (eOnePath.pumpWord 0 1 (by decide) (by decide) k).translate
          (eOnePath.pumpVector 0 1 (by decide) (by decide)) :=
  (eOnePath.pumpWord_period 0 1 (by decide) (by decide)).2

/-! ## E2: the ledger's three-tile elbow, with real tile data -/

/-- The path (0,0),(1,0),(1,1), using the existing all-glue tile
and the existing Cov52 system whose seed is at (0,-1). -/
def eTwoPath : TypedPath 2 sys.glue.interactionLaw where
  nodes :=
    [((![0, 0] : Position 2), tile),
     ((![1, 0] : Position 2), tile),
     ((![1, 1] : Position 2), tile)]
  ne_nil := by decide
  simple := by
    refine ⟨by decide, List.IsChain.cons_cons ?_
      (List.IsChain.cons_cons ?_ (List.isChain_singleton _))⟩
    · exact interacts_of _ _ _root_.MW17.west (by decide)
    · exact interacts_of _ _ _root_.MW17.south (by decide)

theorem eTwo_seedAnchored :
    SeedAnchored sys ((![0, -1] : Position 2), tile) eTwoPath where
  parent_occupied := by decide
  parent_step := by
    exact interacts_of _ _ _root_.MW17.south (by decide)
  inventory := by
    intro n hn
    simp only [eTwoPath, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl <;> decide
  vacant := by
    intro n hn
    show System.SingletonRoot.raw (![0, -1] : Position 2) tile n.1 = none
    apply System.SingletonRoot.raw_of_ne
    simp only [eTwoPath, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl <;> simp [funext_iff, Fin.forall_fin_two]

theorem eTwo_isPath : _root_.MW17.IsPath sys eTwoPath.nodes :=
  typed_nodes_isPath (S := sys) eTwoPath

/-- Twice the two glue midpoints: (1,0) and (2,1). -/
theorem eTwo_midpoints :
    _root_.MW17.mid2 eTwoPath.nodes 0 = (![1, 0] : Position 2) ∧
      _root_.MW17.mid2 eTwoPath.nodes 1 = (![2, 1] : Position 2) := by
  constructor <;> decide

/-- The literal Definition 5.1 test: no OTHER glue midpoint lies
on the closed south ray from glue 1. No horizontal-bond premise is added. -/
theorem eTwo_midpoint_clear :
    ∀ j : ℕ, _root_.MW17.HasGlue eTwoPath.nodes j → j ≠ 1 →
      ¬ (_root_.MW17.mid2 eTwoPath.nodes j 0 =
            _root_.MW17.mid2 eTwoPath.nodes 1 0 ∧
          _root_.MW17.mid2 eTwoPath.nodes j 1 ≤
            _root_.MW17.mid2 eTwoPath.nodes 1 1) := by
  intro j hj hne
  change j + 1 < 3 at hj
  have hzero : j = 0 := by omega
  subst j
  rw [eTwo_midpoints.1, eTwo_midpoints.2]
  norm_num

/-- The same midpoint is recognized by the existing lowest-glue-on-line
predicate, which does not impose the repaired horizontal restriction. -/
theorem eTwo_visibleGlueOn :
    _root_.MW17.VisibleGlueOn eTwoPath.nodes
      (_root_.MW17.mid2 eTwoPath.nodes 1 0) 1 := by
  refine ⟨show (1 : ℕ) + 1 < 3 by decide, rfl, ?_⟩
  intro j hj hne hcol hbelow
  exact eTwo_midpoint_clear j hj hne ⟨hcol, hbelow.le⟩

theorem eTwo_north_output :
    _root_.MW17.OutputDir eTwoPath.nodes 1 _root_.MW17.north := by
  refine ⟨show (1 : ℕ) + 1 < 3 by decide, ?_⟩
  funext k
  fin_cases k <;>
    simp [_root_.MW17.ps, _root_.MW17.tl, eTwoPath, _root_.MW17.north,
      Direction.step, AxisSign.coefficient, Position.translate]

theorem eTwo_no_east_or_west_output :
    ¬ (_root_.MW17.OutputDir eTwoPath.nodes 1 _root_.MW17.east ∨
       _root_.MW17.OutputDir eTwoPath.nodes 1 _root_.MW17.west) := by
  rintro (⟨-, h⟩ | ⟨-, h⟩) <;>
  · have h1 := congrFun h 1
    simp [_root_.MW17.ps, _root_.MW17.tl, eTwoPath, _root_.MW17.east, _root_.MW17.west,
      Direction.step, AxisSign.coefficient, Position.translate] at h1

/-- The local coverage implication required by the printed partition
claim fails. Its premise is written using existing HasGlue and mid2,
NOT the repository's already repaired Visible predicate. -/
theorem eTwo_printed_false :
    ¬ ((_root_.MW17.HasGlue eTwoPath.nodes 1 ∧
        ∀ j : ℕ, _root_.MW17.HasGlue eTwoPath.nodes j → j ≠ 1 →
          ¬ (_root_.MW17.mid2 eTwoPath.nodes j 0 =
                _root_.MW17.mid2 eTwoPath.nodes 1 0 ∧
              _root_.MW17.mid2 eTwoPath.nodes j 1 ≤
                _root_.MW17.mid2 eTwoPath.nodes 1 1)) →
      (_root_.MW17.OutputDir eTwoPath.nodes 1 _root_.MW17.east ∨
       _root_.MW17.OutputDir eTwoPath.nodes 1 _root_.MW17.west)) := by
  intro h
  exact eTwo_no_east_or_west_output
    (h ⟨show (1 : ℕ) + 1 < 3 by decide, eTwo_midpoint_clear⟩)

/-- This is not a counterexample to the repaired repository predicate:
the vertical bond is deliberately excluded there. -/
theorem eTwo_not_repaired_visible :
    ¬ _root_.MW17.Visible eTwoPath.nodes 1 := by
  intro h
  have hh := h.2.1
  change (1 : ℤ) = 0 at hh
  norm_num at hh

/-! ## E4: the same union, but the wrong listed order -/

/-- The chronologically growable two-tile prefix: (0,0),(1,0). -/
def forwardPath : TypedPath 2 sys.glue.interactionLaw :=
  eTwoPath.take 2 (by decide)

theorem forward_seedAnchored :
    SeedAnchored sys ((![0, -1] : Position 2), tile) forwardPath :=
  eTwo_seedAnchored.take 2 (by decide)

/-- The same two tiles in the opposite listed order. -/
def reversedPath : TypedPath 2 sys.glue.interactionLaw where
  nodes :=
    [((![1, 0] : Position 2), tile),
     ((![0, 0] : Position 2), tile)]
  ne_nil := by decide
  simple := by
    refine ⟨by decide,
      List.IsChain.cons_cons ?_ (List.isChain_singleton _)⟩
    exact interacts_of _ _ _root_.MW17.east (by decide)

theorem reversed_forward_nodes (n : Node 2 (GluePort Unit)) :
    n ∈ reversedPath.nodes ↔ n ∈ forwardPath.nodes := by
  simp [reversedPath, forwardPath, eTwoPath, TypedPath.take, or_comm]

theorem reversed_forward_positions (p : Position 2) :
    p ∈ TypedWord.positions reversedPath.nodes ↔
      p ∈ TypedWord.positions forwardPath.nodes := by
  simp [TypedWord.positions, reversedPath, forwardPath, eTwoPath,
    TypedPath.take, or_comm]

theorem reversed_vacant (n : Node 2 (GluePort Unit))
    (hn : n ∈ reversedPath.nodes) :
    sys.seed n.1 = none :=
  forward_seedAnchored.vacant n ((reversed_forward_nodes n).mp hn)

/-- The union in the printed definition is an actual compatible join. -/
theorem reversed_compatible :
    Configuration.Compatible sys.seed
      (TypedWord.asm reversedPath.nodes) := by
  intro p a b ha hb
  have hn : (p, b) ∈ reversedPath.nodes :=
    TypedWord.mem_of_asm_eq_some hb
  have hv : sys.seed p = none := reversed_vacant (p, b) hn
  rw [hv] at ha
  cases ha

/-- Actual finite production of EXACTLY the seed union the reversed
path assembly. Only the order used to produce it is forwardPath. -/
theorem eFour_union_produced :
    ∃ β : sys.State,
      sys.FiniteProduces sys.seedState β ∧
        β.1 = Configuration.join sys.seed
          (TypedWord.asm reversedPath.nodes) reversed_compatible := by
  obtain ⟨β, _hrun, hprod, hon, hoff⟩ :=
    anchored_placementRun sys rfl forward_seedAnchored
  refine ⟨β, hprod, ?_⟩
  funext p
  by_cases hp : p ∈ TypedWord.positions reversedPath.nodes
  · obtain ⟨n, hn, rfl⟩ := TypedWord.mem_positions.mp hp
    have hforward : n ∈ forwardPath.nodes :=
      (reversed_forward_nodes n).mp hn
    have hvac : sys.seed n.1 = none := reversed_vacant n hn
    rw [hon n hforward]
    simp only [Configuration.join, hvac]
    exact (TypedWord.asm_of_mem reversedPath.nodup hn).symm
  · have hnotForward : p ∉ forwardPath.nodes.map Prod.fst := by
      change p ∉ TypedWord.positions forwardPath.nodes
      intro hf
      exact hp ((reversed_forward_positions p).mpr hf)
    have hAsm : TypedWord.asm reversedPath.nodes p = none :=
      (TypedWord.asm_eq_none_iff reversedPath.nodes p).mpr hp
    have hraw : β.1 p = sys.seed p := hoff p hnotForward
    rw [hraw]
    cases hseed : sys.seed p <;>
      simp [Configuration.join, hseed, hAsm]

/-- The proposed first tile is at (1,0), diagonally separated from
seed (0,-1). The actual local attachment test has strength zero. -/
theorem eFour_first_not_enabled :
    ¬ sys.CanAttach sys.seedState reversedPath.head.1
      reversedPath.head.2 := by
  rintro ⟨-, hen⟩
  obtain ⟨-, dir, nb, hocc, -⟩ :=
    (PrivateBondTable.enabledAt_one_iff_exists_positive_neighbor _ _ _ _).1 hen
  change System.SingletonRoot.raw (![0, -1] : Position 2) tile
    (Position.translate dir.step (![1, 0] : Position 2)) = some nb at hocc
  rw [System.SingletonRoot.raw_of_ne] at hocc
  · cases hocc
  rcases dir with ⟨a, s⟩
  fin_cases a <;> cases s <;>
    simp [funext_iff, Fin.forall_fin_two, Direction.step, AxisSign.coefficient,
      Position.translate]

/-- There is no chronological run with the printed list as its
placement list, not merely a missing proof of anchoring. -/
theorem eFour_no_ordered_run :
    ¬ ∃ β : sys.State,
      sys.PlacementRun sys.seedState
        (reversedPath.nodes.map (System.placementOfNode sys)) β := by
  rintro ⟨β, hrun⟩
  simp only [reversedPath, List.map_cons, List.map_nil] at hrun
  cases hrun with
  | cons enabled tail =>
      exact eFour_first_not_enabled enabled

/-- The already repaired GrowsFrom predicate also rejects this order. -/
theorem eFour_not_growsFrom :
    ¬ _root_.MW17.GrowsFrom sys sys.seedState reversedPath.nodes := by
  rintro ⟨_hpath, _hne, hvac, ⟨q, t, hq, hstep⟩, hinv⟩
  have hanch : SeedAnchored sys (q, t) reversedPath := by
    refine ⟨hq, ?_, hinv, hvac⟩
    exact hstep
  obtain ⟨β, hrun, _⟩ := anchored_placementRun sys rfl hanch
  exact eFour_no_ordered_run ⟨β, hrun⟩

/-- Definition 2.2's union criterion holds on a genuine nonempty,
inventory-valued, seed-disjoint path, but footnote 6's path-order
chronology does not. The definition itself is consistent. -/
theorem eFour_printed_chronology_false :
    _root_.MW17.IsPath sys reversedPath.nodes ∧
      reversedPath.nodes ≠ [] ∧
      (∀ n ∈ reversedPath.nodes, n.2 ∈ sys.tileSet) ∧
      (∀ n ∈ reversedPath.nodes, sys.seed n.1 = none) ∧
      (∃ β : sys.State, sys.Producible β ∧
        β.1 = Configuration.join sys.seed
          (TypedWord.asm reversedPath.nodes) reversed_compatible) ∧
      ¬ _root_.MW17.GrowsFrom sys sys.seedState reversedPath.nodes ∧
      ¬ (∃ β : sys.State,
        sys.PlacementRun sys.seedState
          (reversedPath.nodes.map (System.placementOfNode sys)) β) := by
  obtain ⟨β, hprod, heq⟩ := eFour_union_produced
  refine ⟨typed_nodes_isPath (S := sys) reversedPath,
    reversedPath.ne_nil, ?_, reversed_vacant,
    ⟨β, System.FiniteProduces.toProduces sys hprod, heq⟩,
    eFour_not_growsFrom, eFour_no_ordered_run⟩
  intro n hn
  exact forward_seedAnchored.inventory n
    ((reversed_forward_nodes n).mp hn)

end Tile.MW17.ErrataProofSteps
