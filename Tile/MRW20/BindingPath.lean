/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.Route.Candidate
import Tile.ATAM.Connectivity
import Tile.ATAM.Paths.Typed
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Binding paths and Mathlib walks

MRW20 Definition 2: a binding path of an assembly is a nonempty, duplicate-free sequence of
positions occupied by the assembly in which consecutive positions are joined by a positive bond.
The occupancy field matters only for singleton words (a word of length at least two is occupied
by its bonds, `occupied_of_chain_cons`); without it `[p]` would be a binding path of every
assembly, including one with `assembly p = none` (the source analysis caveat).
-/

namespace Tile
namespace MRW20

open Geometry ATAM ATAM.Paths

/-- The project's positive-bond graph on ambient lattice positions. -/
abbrev bindingGraph {PortState : Type*}
    (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 2 PortState) :
    SimpleGraph (Position 2) :=
  ATAM.bindingGraph law assembly

/-- **MRW20 Definition 2.** A nonempty, duplicate-free word of occupied positions whose
consecutive vertices are joined by positive binding edges. -/
structure BindingPath {PortState : Type*}
    (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 2 PortState)
    (q : List (Position 2)) : Prop where
  nonempty : q ≠ []
  occupied : ∀ p ∈ q, (assembly p).isSome = true
  connected : q.IsChain (bindingGraph law assembly).Adj
  simple : q.Nodup

/-- The near end of a positive bond is occupied. -/
theorem bonded_occupied_left {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {assembly : RawAssembly 2 PortState} {p q : Position 2}
    (h : Bonded law assembly p q) : (assembly p).isSome = true := by
  rcases h with ⟨f, rfl, -, hf⟩
  unfold PositiveBond faceStrength at hf
  cases hc : assembly f.cell with
  | none => simp [hc] at hf
  | some t => rfl

/-- The far end of a positive bond is occupied. -/
theorem bonded_occupied_right {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {assembly : RawAssembly 2 PortState} {p q : Position 2}
    (h : Bonded law assembly p q) : (assembly q).isSome = true :=
  bonded_occupied_left h.symm

/-- A bond chain starting at an occupied position is occupied throughout. -/
theorem occupied_of_chain {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {assembly : RawAssembly 2 PortState} :
    ∀ (a : Position 2) (rest : List (Position 2)),
      (a :: rest).IsChain (Bonded law assembly) → (assembly a).isSome = true →
      ∀ p ∈ a :: rest, (assembly p).isSome = true
  | a, [], _, ha, p, hp => by
      simp only [List.mem_singleton] at hp
      exact hp ▸ ha
  | a, b :: rest, hc, ha, p, hp => by
      have hab := (List.isChain_cons_cons.mp hc).1
      have htail := (List.isChain_cons_cons.mp hc).2
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ha
      · exact occupied_of_chain b rest htail (bonded_occupied_right hab) p hp'

/-- A bond chain with at least two vertices is occupied throughout. -/
theorem occupied_of_chain_cons {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {assembly : RawAssembly 2 PortState}
    {a b : Position 2} {rest : List (Position 2)}
    (hc : (a :: b :: rest).IsChain (Bonded law assembly)) :
    ∀ p ∈ a :: b :: rest, (assembly p).isSome = true :=
  occupied_of_chain a (b :: rest) hc
    (bonded_occupied_left (List.isChain_cons_cons.mp hc).1)

/-- Every binding-path edge is a genuine positive bond. -/
theorem BindingPath.bonded {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {assembly : RawAssembly 2 PortState}
    {q : List (Position 2)}
    (hq : BindingPath law assembly q) :
    q.IsChain (Bonded law assembly) := by
  exact hq.connected

/-- Introduction from nonemptiness, positive bonds, and no repetitions. -/
theorem BindingPath.of_chain {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {assembly : RawAssembly 2 PortState}
    {q : List (Position 2)}
    (hne : q ≠ [])
    (hocc : ∀ p ∈ q, (assembly p).isSome = true)
    (hchain : q.IsChain (Bonded law assembly))
    (hnd : q.Nodup) :
    BindingPath law assembly q :=
  ⟨hne, hocc, hchain, hnd⟩

/-- An admissible route is a binding path when every auxiliary graph edge
is realized by a positive bond in the specified target assembly. -/
theorem bindingPath_of_admissible
    {Label : Type*} [DecidableEq Label]
    {S : System 2 Label}
    {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ}
    (h : IsShield S P i j k)
    (assembly : RawAssembly 2 (GluePort Label))
    (q : List (Position 2))
    (hq : Route.Admissible h q)
    (hedge : ∀ x y, Route.GraphEdge P i j k x y →
      Bonded S.glue.interactionLaw assembly x y) :
    BindingPath S.glue.interactionLaw assembly q := by
  have hlen := Route.two_le_length_of_take hq.firstTwo
  have hchain : q.IsChain (Bonded S.glue.interactionLaw assembly) :=
    hq.edges.imp (fun _ _ e => hedge _ _ e)
  match q, hlen, hchain, hq with
  | a :: b :: rest, _, hchain, hq =>
      exact ⟨List.cons_ne_nil _ _, occupied_of_chain_cons hchain, hchain, hq.nodup⟩

/-- A positive typed step whose endpoint tiles are present yields an
actual assembly bond. The step direction is viewed from the child. -/
theorem bonded_of_positiveRouteStep
    {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {assembly : RawAssembly 2 PortState}
    {parent child : Node 2 PortState}
    (hstep : PositiveRouteStep law parent child)
    (hparent : assembly parent.1 = some parent.2)
    (hchild : assembly child.1 = some child.2) :
    Bonded law assembly parent.1 child.1 := by
  rcases hstep with ⟨direction, hposition, hstrength⟩
  have hreverse : Bonded law assembly child.1 parent.1 := by
    refine ⟨Geometry.Face.based child.1 direction, rfl, ?_, ?_⟩
    · exact hposition
    · unfold PositiveBond faceStrength
      simpa [Geometry.Face.based, Geometry.Face.neighbor,
        hposition, hchild, hparent] using hstrength
  exact hreverse.symm

/-- Word induction keeps the occupancy certificate for the current word.
The recursive call obtains its certificate by inclusion of the tail. -/
private theorem word_chain_bonded
    {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {assembly : RawAssembly 2 PortState} :
    ∀ (w : List (Node 2 PortState)),
      w.IsChain (PositiveRouteStep law) →
      (∀ n ∈ w, assembly n.1 = some n.2) →
      (w.map Prod.fst).IsChain (Bonded law assembly)
  | [], _, _ => by simp
  | [a], _, _ => by simp
  | a :: b :: rest, hc, hocc => by
      have hab : PositiveRouteStep law a b :=
        (List.isChain_cons_cons.mp hc).1
      have htail : (b :: rest).IsChain (PositiveRouteStep law) :=
        (List.isChain_cons_cons.mp hc).2
      change (a.1 :: b.1 :: rest.map Prod.fst).IsChain
        (Bonded law assembly)
      apply List.IsChain.cons_cons
      · exact bonded_of_positiveRouteStep hab
          (hocc a List.mem_cons_self)
          (hocc b (List.mem_cons_of_mem a List.mem_cons_self))
      · exact word_chain_bonded (b :: rest) htail
          (fun n hn => hocc n (List.mem_cons_of_mem a hn))

/-- The positions of a typed path contained with its declared tile types
in an assembly form a binding path of that assembly. -/
theorem bindingPath_of_typedPath
    {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {assembly : RawAssembly 2 PortState}
    (P : TypedPath 2 law)
    (hcontained : ∀ n ∈ P.nodes, assembly n.1 = some n.2) :
    BindingPath law assembly (TypedWord.positions P.nodes) := by
  refine ⟨?_, ?_, ?_, P.nodup⟩
  · intro he
    apply P.ne_nil
    have hlen : P.nodes.length = 0 := by
      have hlength := congrArg List.length he
      simpa only [TypedWord.positions, List.length_map, List.length_nil]
        using hlength
    exact List.length_eq_zero_iff.mp hlen
  · intro p hp
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hp
    simp [hcontained n hn]
  · exact word_chain_bonded P.nodes P.chain hcontained

/-- Compatibility name from the earlier draft, with the same statement.
It uses the same membership-tracking proof as the primary declaration. -/
theorem bindingPath_of_typedPath_verifiedShape
    {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {assembly : RawAssembly 2 PortState}
    (P : TypedPath 2 law)
    (hcontained : ∀ n ∈ P.nodes, assembly n.1 = some n.2) :
    BindingPath law assembly (TypedWord.positions P.nodes) :=
  bindingPath_of_typedPath P hcontained

/-- Construct a walk from a chain, retaining its entire ordered support. -/
private def walkOfChain {V : Type*} (G : SimpleGraph V)
    (a : V) :
    (tail : List V) →
    (a :: tail).IsChain G.Adj →
    Σ b : V, {w : G.Walk a b // w.support = a :: tail}
  | [], _ => ⟨a, ⟨SimpleGraph.Walk.nil, rfl⟩⟩
  | b :: rest, h => by
      have hab : G.Adj a b := (List.isChain_cons_cons.mp h).1
      have hrest : (b :: rest).IsChain G.Adj :=
        (List.isChain_cons_cons.mp h).2
      obtain ⟨z, ⟨w, hw⟩⟩ := walkOfChain G b rest hrest
      refine ⟨z, ⟨SimpleGraph.Walk.cons hab w, ?_⟩⟩
      change a :: w.support = a :: b :: rest
      exact congrArg (List.cons a) hw

/-- Every binding path is the exact ordered support of a Mathlib path. -/
theorem BindingPath.exists_walk
    {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {assembly : RawAssembly 2 PortState}
    {q : List (Position 2)}
    (hq : BindingPath law assembly q) :
    ∃ a b, ∃ w : (bindingGraph law assembly).Walk a b,
      w.support = q ∧ w.IsPath := by
  cases q with
  | nil => exact (hq.nonempty rfl).elim
  | cons a rest =>
      obtain ⟨b, ⟨w, hw⟩⟩ :=
        walkOfChain (bindingGraph law assembly) a rest hq.connected
      refine ⟨a, b, w, hw, ?_⟩
      apply (SimpleGraph.Walk.isPath_def w).mpr
      simpa only [hw] using hq.simple

/-- Conversely, the ordered support of a Mathlib path from an occupied start is a binding path.
(The start hypothesis matters only for the empty walk; every other vertex is occupied by a bond.) -/
theorem bindingPath_of_walk
    {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {assembly : RawAssembly 2 PortState}
    {a b : Position 2}
    (w : (bindingGraph law assembly).Walk a b)
    (hw : w.IsPath)
    (ha : (assembly a).isSome = true) :
    BindingPath law assembly w.support := by
  have hchain := SimpleGraph.Walk.isChain_adj_support w
  refine ⟨SimpleGraph.Walk.support_ne_nil w, ?_, hchain, hw.support_nodup⟩
  have hs : w.support = a :: w.support.tail := (SimpleGraph.Walk.cons_tail_support w).symm
  rw [hs] at hchain ⊢
  exact occupied_of_chain a _ hchain ha

namespace BindingPathExample

open ATAM.Paths.Example

/-- Two explicitly occupied cells of the unit-strength model. -/
def pairAssembly : RawAssembly 2 Unit :=
  fun p =>
    if p = col 0 then some unitTile
    else if p = col 1 then some unitTile
    else none

private theorem pair_zero :
    pairAssembly (col 0) = some unitTile := by
  simp [pairAssembly]

private theorem pair_one :
    pairAssembly (col 1) = some unitTile := by
  simp [pairAssembly, col]

theorem pair_binding :
    BindingPath unitLaw pairAssembly [col 0, col 1] := by
  refine ⟨by simp, ?_, ?_, by simp [col]⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp [pair_zero]
    · simp [pair_one]
  apply List.IsChain.cons_cons
  · exact bonded_of_positiveRouteStep (col_step 0) pair_zero pair_one
  · exact List.isChain_singleton _

/-- An unoccupied singleton is not a binding path (Definition 2 uses tile positions). -/
theorem unoccupied_rejected :
    ¬ BindingPath unitLaw pairAssembly [col 2] := by
  intro h
  have := h.occupied (col 2) (by simp)
  simp [pairAssembly, col] at this

/-- A word repeating its initial vertex is not a binding path. -/
theorem repeated_rejected :
    ¬ BindingPath unitLaw pairAssembly [col 0, col 1, col 0] := by
  intro h
  have hnd := h.simple
  simp at hnd

end BindingPathExample

end MRW20
end Tile
