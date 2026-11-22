/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.DepositCatalogSources
public import Tile.Construction.Passes.Delay.DepositRepairStock
public import Tile.Construction.Passes.Delay.TailForkReceivers
public import Tile.Construction.Passes.Delay.GateTerminal

@[expose] public section


/-! Source DELAY encoding and the signature of every physically removed
deposit-prefix type. This module makes no F-stock receiver classification. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.DepositSignature
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.DepositBoundaryEncoding

theorem noAt_bitName (b : Bool) : NoAt (Tile.Construction.Passes.Delay.Control.bitName b) := by
  cases b <;> unfold NoAt Tile.Construction.Passes.Delay.Control.bitName <;> decide

theorem noAt_stateName (s : DState) : NoAt (Tile.Construction.Passes.Delay.Control.stateName
    s) := by
  unfold Tile.Construction.Passes.Delay.Control.stateName
  cases hv : s.val with
  | idle ph =>
    simp only [noAt_append_iff,noAt_nat,and_true]
    unfold NoAt; decide
  | output ph first held seen =>
    simp only [noAt_append_iff,noAt_nat,noAt_bitName,and_true]
    cases first <;> unfold NoAt <;> decide

theorem noAt_sourceStateName (p : Parity) (s : DState) :
    NoAt (Tile.Construction.Passes.Delay.Control.sourceStateName p s) := by
  cases p with
  | even =>
    change NoAt ("e" ++ ":k" ++ Tile.Construction.Passes.Delay.Control.stateName s)
    simp only [noAt_append_iff,noAt_stateName,and_true]
    unfold NoAt; decide
  | odd =>
    change NoAt ("o" ++ ":k" ++ Tile.Construction.Passes.Delay.Control.stateName s)
    simp only [noAt_append_iff,noAt_stateName,and_true]
    unfold NoAt; decide

theorem noAt_bridgeFlag (b : Bool) : NoAt (if b then "out" else "in") := by
  cases b <;> unfold NoAt <;> decide

theorem noAt_firstWord (b : Bool) : NoAt (if b then "first" else "middle") := by
  cases b <;> unfold NoAt <;> decide

theorem noAt_transition (tr : Tile.Construction.Passes.Delay.Core.Transition) :
    NoAt (Tile.Construction.Passes.Delay.NorthSpelling.transitionTuple tr) := by
  unfold Tile.Construction.Passes.Delay.NorthSpelling.transitionTuple
  simp only [noAt_append_iff,noAt_parity,noAt_sourceStateName,noAt_bit,and_true]
  unfold NoAt; decide

theorem noAt_storeEdge (e : Tile.Construction.Passes.Delay.Core.StoreEdge) :
    NoAt (Tile.Construction.Passes.Delay.NorthSpelling.storeEdgeSpell e) := by
  cases e <;> unfold NoAt Tile.Construction.Passes.Delay.NorthSpelling.storeEdgeSpell <;> decide

theorem noAt_northBase (s : String) (h : NoAt s) :
    NoAt (Tile.Construction.Passes.Delay.NorthSpelling.northBase s) := by
  unfold Tile.Construction.Passes.Delay.NorthSpelling.northBase
  simp only [noAt_append_iff,h,and_true]
  unfold NoAt; decide

theorem noAt_portSpell (port : Tile.Construction.Passes.Delay.Core.NorthPort) :
    NoAt (Tile.Construction.Passes.Delay.NorthSpelling.portSpell port) := by
  -- Bridge uses a distinct literal wrapper. Do not ask unification to
  -- reconstruct a northBase argument through that different long prefix.
  cases port with
  | bridge tr number outgoing =>
    dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.portSpell]
    simp only [noAt_append_iff,noAt_transition,noAt_nat,noAt_bridgeFlag,and_true]
    unfold NoAt
    decide
  | _ =>
    dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.portSpell]
    apply noAt_northBase
    simp only [noAt_append_iff,noAt_nat,noAt_parity,noAt_sourceStateName,
      noAt_bit,noAt_transition,noAt_storeEdge,and_true]
    unfold NoAt
    decide

theorem noAt_north (μ : Mode) (port : Tile.Construction.Passes.Delay.Core.NorthPort) :
    NoAt (Tile.Construction.Passes.Delay.NorthSpelling.spell μ port) := by
  unfold Tile.Construction.Passes.Delay.NorthSpelling.spell
  simp only [noAt_append_iff,noAt_portSpell,noAt_mode,true_and]
  unfold NoAt; decide

theorem noAt_guide (μ : Mode) (p : Parity) (s : DState)
    (port : Tile.Construction.Passes.Delay.Core.GuidePort) :
    NoAt (Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell μ p s port) := by
  cases port <;> dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell]
  all_goals simp only [noAt_append_iff,noAt_parity,noAt_mode,noAt_stateName,noAt_nat,and_true]
  all_goals unfold NoAt
  all_goals decide

theorem noAt_westPort (p : Parity) (port : Tile.Construction.Passes.Delay.West.WestPort) :
    NoAt (Tile.Construction.Passes.Delay.WestSpelling.portSpell p port) := by
  cases port <;> dsimp only [Tile.Construction.Passes.Delay.WestSpelling.portSpell]
  all_goals simp only [noAt_append_iff,noAt_parity,noAt_nat,and_true]
  all_goals unfold NoAt
  all_goals decide

theorem noAt_west (g : Tile.Construction.Passes.Delay.West.WestLabel) :
    NoAt (Tile.Construction.Passes.Delay.WestSpelling.spell g) := by
  unfold Tile.Construction.Passes.Delay.WestSpelling.spell
  simp only [noAt_append_iff,noAt_westPort,noAt_key,noAt_mode,true_and]
  unfold NoAt; decide

theorem noAt_routePort (p : Parity) (port : Tile.Construction.Passes.Delay.Core.RoutePort) :
    NoAt (Tile.Construction.Passes.Delay.Spelling.routePortSpell p port) := by
  cases port <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.routePortSpell]
  all_goals simp only [noAt_append_iff,noAt_parity,noAt_nat,noAt_firstWord,and_true]
  all_goals unfold NoAt
  all_goals decide

theorem noAt_route (μ : Mode) (p : Parity) (key : DKey)
    (port : Tile.Construction.Passes.Delay.Core.RoutePort) :
    NoAt (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p key port) := by
  unfold Tile.Construction.Passes.Delay.Spelling.routeSpell
  simp only [noAt_append_iff,noAt_routePort,noAt_key,noAt_mode,true_and]
  unfold NoAt; decide

theorem noAt_gateBase (μ : Mode) (p : Parity) : NoAt
    (Tile.Construction.Family.F0DelayTagged.gateBase μ p) := by
  cases μ <;> cases p <;> unfold NoAt Tile.Construction.Family.F0DelayTagged.gateBase
    Tile.Construction.Passes.Delay.WestSpelling.paritySpell
        Tile.Construction.Passes.Delay.WestSpelling.modeSpell <;> decide

/-- Only the normalized gate tag differs from zero; the base of every
semantic DELAY label has no frame-marker character. -/
theorem noAt_taggedSpell (g : Tile.Construction.Passes.Delay.Core.Label) :
    NoAt (Tile.Construction.Family.F0DelayTagged.taggedSpell g).1 := by
  cases g with
  | north μ port => exact noAt_north μ port
  | guide μ p s port => exact noAt_guide μ p s port
  | excursion μ p s b =>
    change NoAt "UNUSED-EXCURSION-LABEL"
    unfold NoAt; decide
  | resetStart μ p token => exact noAt_reset μ p token
  | west g => exact noAt_west g
  | route μ p key port => exact noAt_route μ p key port
  | gate μ p => exact noAt_gateBase μ p

theorem noAt_querySpell (q : Tile.Construction.Passes.Delay.DepositProbeTailBoundary.Query) :
    NoAt (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.querySpell q) := by
  cases q with
  | reset μ p token => exact noAt_reset μ p token
  | tail μ p key => exact noAt_tail μ p key
  | excursion μ p ph b f z n => exact noAt_route μ p (.deposit ph b f z) (.excursionEdge n)

theorem dly_render_query_reflect (g : Tile.Construction.Passes.Delay.Core.Label) (j r : Fin 4)
    (q : Tile.Construction.Passes.Delay.DepositProbeTailBoundary.Query)
    (h : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j =
        Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery q r) :
    (Tile.Construction.Family.F0DelayTagged.taggedSpell g).1 =
        Tile.Construction.Passes.Delay.DepositProbeTailBoundary.querySpell q ∧
      ((Tile.Construction.Family.FrameAction.standard String).rotLabel j
          (Tile.Construction.Family.F0DelayTagged.taggedSpell g)).2 = r := by
  apply Tile.Construction.Passes.Delay.DepositRepairLabels.render_no_at_injective _ _ _ _
    (noAt_taggedSpell g) (noAt_querySpell q)
  exact h

/-- Decimal edge indices and complete control keys are decoded symbolically;
the old excursion signature has no bounded-index or scheduled-row premise. -/
theorem excursionSpell_reflect (μ ν : Mode) (p q : Parity) (k l : DKey) (m n : Nat)
    (h : Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k (.excursionEdge m) =
      Tile.Construction.Passes.Delay.Spelling.routeSpell ν q l (.excursionEdge n)) :
    μ = ν ∧ p = q ∧ m = n ∧ k = l := by
  obtain ⟨hbody,hmode⟩ := Tile.Construction.Passes.Delay.SpellingFields.string_fixed_suffix_inj
    ("c43-r1-edge[dlyx," ++ Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++ "," ++
      toString m ++ "]" ++ "#" ++ Tile.Construction.Passes.Delay.WestSpelling.keySpell k ++ "~")
    (Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ)
    ("c43-r1-edge[dlyx," ++ Tile.Construction.Passes.Delay.WestSpelling.paritySpell q ++ "," ++
      toString n ++ "]" ++ "#" ++ Tile.Construction.Passes.Delay.WestSpelling.keySpell l ++ "~")
    (Tile.Construction.Passes.Delay.WestSpelling.modeSpell ν)
    (by cases μ <;> cases ν <;> decide) h
  have htail : Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++
        ("," ++ toString m ++ "]" ++ "#" ++ Tile.Construction.Passes.Delay.WestSpelling.keySpell
            k) =
      Tile.Construction.Passes.Delay.WestSpelling.paritySpell q ++
        ("," ++ toString n ++ "]" ++ "#" ++ Tile.Construction.Passes.Delay.WestSpelling.keySpell
            l) := by
    apply (String.append_right_inj "c43-r1-edge[dlyx,").mp
    simpa only [String.append_assoc] using (String.append_left_inj "~").mp hbody
  obtain ⟨hpar,hrest⟩ := Tile.Construction.Passes.Delay.SpellingFields.string_fixed_prefix_inj
    (Tile.Construction.Passes.Delay.WestSpelling.paritySpell p) _
    (Tile.Construction.Passes.Delay.WestSpelling.paritySpell q) _
    (by cases p <;> cases q <;> decide) htail
  have hnum : toString m ++ String.singleton ']' ++ ("#" ++
      Tile.Construction.Passes.Delay.WestSpelling.keySpell k) =
      toString n ++ String.singleton ']' ++
          ("#" ++ Tile.Construction.Passes.Delay.WestSpelling.keySpell l) := by
    have hlit : "]" = String.singleton ']' := rfl
    have hrest' : "," ++
        (toString m ++ "]" ++ "#" ++ Tile.Construction.Passes.Delay.WestSpelling.keySpell k) =
        "," ++ (toString n ++ "]" ++ "#" ++ Tile.Construction.Passes.Delay.WestSpelling.keySpell
            l) := by
      simpa only [String.append_assoc] using hrest
    have he := (String.append_right_inj ",").mp hrest'
    simpa only [hlit,String.append_assoc] using he
  obtain ⟨hm,hkey⟩ := Tile.Construction.Passes.Delay.SpellingFields.nat_field_inj ']' (by decide) m
      n _ _ hnum
  exact ⟨modeSpell_injective hmode,paritySpell_injective hpar,hm,
    keySpell_injective ((String.append_right_inj "#").mp hkey)⟩

theorem old_excursion_start (ph : Nat) (bit first final : Bool) :
    ∃ rest, Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionPoints 31 0 ph bit first final =
      (31,2,0) :: (32,2,0) :: rest := by
  have hc : ∃ rest, Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners 31 0
      (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph) bit first final =
      (31,2,0) :: (34,2,0) :: rest := by
    cases first <;> cases final <;> exact ⟨_,rfl⟩
  obtain ⟨rest,hc⟩ := hc
  rw [Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionPoints,
    Tile.Construction.Passes.Delay.PrefixGeometry.polyline_cleanCorners,hc]
  simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline]
  norm_num [Tile.Construction.Passes.Fan.StructuralGuide.axisSegment,List.range_succ]

theorem oldPoints_start (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params) :
    ∃ rest, Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a = (31,2,0) :: (32,2,0) ::
        rest := by
  obtain ⟨ph,b,f,z,hk⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  obtain ⟨rest,hr⟩ := old_excursion_start ph b f z
  unfold Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints
  simp only [hk,Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints]
  cases z <;> simp only [Bool.false_eq_true,↓reduceIte,hr,List.cons_append]
  all_goals exact ⟨_,rfl⟩

/-- Every old deposit-prefix physical type has a signature face. At zero
the distinct east output supplies it; elsewhere the incoming rule does. -/
theorem oldTyped_dlyx_face (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a).length) :
    ∃ (e : Direction 3) (n : Nat),
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a) 31 0 i e =
        some (.route a.1 a.2.1 (Tile.Construction.Passes.Delay.DepositRepairStock.key a)
            (.excursionEdge n)) := by
  obtain ⟨ph,b,f,z,hk⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  by_cases hz : i.val = 0
  · obtain ⟨rest,hs⟩ := oldPoints_start a
    have hn : i.val + 1 < (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints
        a).length := by
      simp only [hs,List.length_cons]
      omega
    have hh : Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i = (31,2,0) := by
      simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,hs,hz]
    have hnext : Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a)
        ⟨i.val+1,hn⟩ = (32,2,0) := by
      simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,hs,hz]
    have hin : Tile.Construction.Passes.Fan.StructuralGuide.toward
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i)
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0) i) = ym := by
      simp [hh,Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior,hz,
          Tile.Construction.Passes.Fan.StructuralGuide.toward,ym]
    have hout : Tile.Construction.Passes.Fan.StructuralGuide.toward
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i)
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) ⟨i.val+1,hn⟩) = xp := by
      rw [hh,hnext]
      rfl
    simp only [hz,Nat.zero_add] at hn hout
    refine ⟨xp,0,?_⟩
    change Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0)
      (.resetStart a.1 a.2.1 (.live (Tile.Construction.Passes.Delay.DepositRepairStock.key a)))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a)) i xp = _
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile,hin,
      if_neg (by decide : xp ≠ ym),hz,Nat.zero_add,dif_pos hn,hout,if_pos rfl,
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge,hk,hz,ite_true]
  · refine ⟨Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
          (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i)
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior
          (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0) i),i.val-1,?_⟩
    change Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0)
      (.resetStart a.1 a.2.1 (.live (Tile.Construction.Passes.Delay.DepositRepairStock.key a)))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a)) i _ = _
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile,if_pos rfl,if_neg hz]
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge,hk]

theorem oldTile_dlyx_face (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params) (j : Fin 4)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a).length) :
    ∃ (e : Direction 3) (ph : Nat) (b f z : Bool) (n : Nat),
      Tile.Construction.Passes.Delay.DepositRepairStock.key a = .deposit ph b f z ∧
      Tile.Construction.Passes.Delay.DepositRepairStock.oldTile a j i e =
        some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
            (.excursion a.1 a.2.1 ph b f z n) j) := by
  obtain ⟨ph,b,f,z,hk⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  obtain ⟨e,n,he⟩ := oldTyped_dlyx_face a i
  refine ⟨(Tile.Construction.Family.FrameAction.standard String).rotDir j e,ph,b,f,z,n,hk,?_⟩
  simp only [Tile.Construction.Passes.Delay.DepositRepairStock.oldTile,
      Tile.Construction.Passes.Delay.DepositRepairStock.renderTile,
    GlueLift.liftTile_apply,Tile.Construction.Family.FrameAction.rotateTile_apply,
        Equiv.symm_apply_apply,
    he,Option.map_some]
  simp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
      Tile.Construction.Passes.Delay.Spelling.spell,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd,Equiv.coe_fn_mk,zero_add,
    Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery,
        Tile.Construction.Passes.Delay.DepositProbeTailBoundary.querySpell,hk]

theorem E_has_dlyx (t : PhysicalTile 3 String) (ht : t ∈
    Tile.Construction.Passes.Delay.DepositRepairStock.E) :
    ∃ (e : Direction 3) (μ : Mode) (p : Parity) (ph : Nat) (b f z : Bool)
      (n : Nat) (j : Fin 4),
      t e = some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
          (.excursion μ p ph b f z n) j) := by
  obtain ⟨a,j,i,rfl⟩ := (Tile.Construction.Passes.Delay.DepositRepairStock.mem_E_iff t).mp ht
  obtain ⟨e,ph,b,f,z,n,_,he⟩ := oldTile_dlyx_face a j i
  exact ⟨e,a.1,a.2.1,ph,b,f,z,n,j,he⟩

#print axioms noAt_bitName
#print axioms noAt_stateName
#print axioms noAt_sourceStateName
#print axioms noAt_bridgeFlag
#print axioms noAt_firstWord
#print axioms noAt_transition
#print axioms noAt_storeEdge
#print axioms noAt_northBase
#print axioms noAt_portSpell
#print axioms noAt_north
#print axioms noAt_guide
#print axioms noAt_westPort
#print axioms noAt_west
#print axioms noAt_routePort
#print axioms noAt_route
#print axioms noAt_gateBase
#print axioms noAt_taggedSpell
#print axioms noAt_querySpell
#print axioms dly_render_query_reflect
#print axioms excursionSpell_reflect
#print axioms old_excursion_start
#print axioms oldPoints_start
#print axioms oldTyped_dlyx_face
#print axioms oldTile_dlyx_face
#print axioms E_has_dlyx
#check E_has_dlyx
#check dly_render_query_reflect
end Tile.Construction.Passes.Delay.DepositSignature
