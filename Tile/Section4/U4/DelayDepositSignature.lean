/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayDepositCatalogSources
public import Tile.Section4.U4.DelayDepositRepairStock
public import Tile.Section4.U4.DelayStructuralTailForkReceivers
public import Tile.Section4.U4.DelayStructuralGateTerminal

@[expose] public section


/-! Source DELAY encoding and the signature of every physically removed
deposit-prefix type. This module makes no F-stock receiver classification. -/
set_option autoImplicit false
namespace Tile.Section4.U4.DelayDepositSignature
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.DelayStructuralControl
open DelayDepositBoundaryEncoding

theorem noAt_bitName (b : Bool) : NoAt (DelayStructuralControl.bitName b) := by
  cases b <;> unfold NoAt DelayStructuralControl.bitName <;> decide

theorem noAt_stateName (s : DState) : NoAt (DelayStructuralControl.stateName s) := by
  unfold DelayStructuralControl.stateName
  cases hv : s.val with
  | idle ph =>
    simp only [noAt_append_iff,noAt_nat,and_true]
    unfold NoAt; decide
  | output ph first held seen =>
    simp only [noAt_append_iff,noAt_nat,noAt_bitName,and_true]
    cases first <;> unfold NoAt <;> decide

theorem noAt_sourceStateName (p : Parity) (s : DState) :
    NoAt (DelayStructuralControl.sourceStateName p s) := by
  cases p with
  | even =>
    change NoAt ("e" ++ ":k" ++ DelayStructuralControl.stateName s)
    simp only [noAt_append_iff,noAt_stateName,and_true]
    unfold NoAt; decide
  | odd =>
    change NoAt ("o" ++ ":k" ++ DelayStructuralControl.stateName s)
    simp only [noAt_append_iff,noAt_stateName,and_true]
    unfold NoAt; decide

theorem noAt_bridgeFlag (b : Bool) : NoAt (if b then "out" else "in") := by
  cases b <;> unfold NoAt <;> decide

theorem noAt_firstWord (b : Bool) : NoAt (if b then "first" else "middle") := by
  cases b <;> unfold NoAt <;> decide

theorem noAt_transition (tr : DelayStructuralCore.Transition) :
    NoAt (DelayStructuralNorthSpelling.transitionTuple tr) := by
  unfold DelayStructuralNorthSpelling.transitionTuple
  simp only [noAt_append_iff,noAt_parity,noAt_sourceStateName,noAt_bit,and_true]
  unfold NoAt; decide

theorem noAt_storeEdge (e : DelayStructuralCore.StoreEdge) :
    NoAt (DelayStructuralNorthSpelling.storeEdgeSpell e) := by
  cases e <;> unfold NoAt DelayStructuralNorthSpelling.storeEdgeSpell <;> decide

theorem noAt_northBase (s : String) (h : NoAt s) :
    NoAt (DelayStructuralNorthSpelling.northBase s) := by
  unfold DelayStructuralNorthSpelling.northBase
  simp only [noAt_append_iff,h,and_true]
  unfold NoAt; decide

theorem noAt_portSpell (port : DelayStructuralCore.NorthPort) :
    NoAt (DelayStructuralNorthSpelling.portSpell port) := by
  -- Bridge uses a distinct literal wrapper. Do not ask unification to
  -- reconstruct a northBase argument through that different long prefix.
  cases port with
  | bridge tr number outgoing =>
    dsimp only [DelayStructuralNorthSpelling.portSpell]
    simp only [noAt_append_iff,noAt_transition,noAt_nat,noAt_bridgeFlag,and_true]
    unfold NoAt
    decide
  | _ =>
    dsimp only [DelayStructuralNorthSpelling.portSpell]
    apply noAt_northBase
    simp only [noAt_append_iff,noAt_nat,noAt_parity,noAt_sourceStateName,
      noAt_bit,noAt_transition,noAt_storeEdge,and_true]
    unfold NoAt
    decide

theorem noAt_north (μ : Mode) (port : DelayStructuralCore.NorthPort) :
    NoAt (DelayStructuralNorthSpelling.spell μ port) := by
  unfold DelayStructuralNorthSpelling.spell
  simp only [noAt_append_iff,noAt_portSpell,noAt_mode,true_and]
  unfold NoAt; decide

theorem noAt_guide (μ : Mode) (p : Parity) (s : DState) (port : DelayStructuralCore.GuidePort) :
    NoAt (DelayStructuralNorthSpelling.guidePortSpell μ p s port) := by
  cases port <;> dsimp only [DelayStructuralNorthSpelling.guidePortSpell]
  all_goals simp only [noAt_append_iff,noAt_parity,noAt_mode,noAt_stateName,noAt_nat,and_true]
  all_goals unfold NoAt
  all_goals decide

theorem noAt_westPort (p : Parity) (port : DelayStructuralWest.WestPort) :
    NoAt (DelayStructuralWestSpelling.portSpell p port) := by
  cases port <;> dsimp only [DelayStructuralWestSpelling.portSpell]
  all_goals simp only [noAt_append_iff,noAt_parity,noAt_nat,and_true]
  all_goals unfold NoAt
  all_goals decide

theorem noAt_west (g : DelayStructuralWest.WestLabel) :
    NoAt (DelayStructuralWestSpelling.spell g) := by
  unfold DelayStructuralWestSpelling.spell
  simp only [noAt_append_iff,noAt_westPort,noAt_key,noAt_mode,true_and]
  unfold NoAt; decide

theorem noAt_routePort (p : Parity) (port : DelayStructuralCore.RoutePort) :
    NoAt (DelayStructuralSpelling.routePortSpell p port) := by
  cases port <;> dsimp only [DelayStructuralSpelling.routePortSpell]
  all_goals simp only [noAt_append_iff,noAt_parity,noAt_nat,noAt_firstWord,and_true]
  all_goals unfold NoAt
  all_goals decide

theorem noAt_route (μ : Mode) (p : Parity) (key : DKey) (port : DelayStructuralCore.RoutePort) :
    NoAt (DelayStructuralSpelling.routeSpell μ p key port) := by
  unfold DelayStructuralSpelling.routeSpell
  simp only [noAt_append_iff,noAt_routePort,noAt_key,noAt_mode,true_and]
  unfold NoAt; decide

theorem noAt_gateBase (μ : Mode) (p : Parity) : NoAt (FamilyF0DelayTagged.gateBase μ p) := by
  cases μ <;> cases p <;> unfold NoAt FamilyF0DelayTagged.gateBase
    DelayStructuralWestSpelling.paritySpell DelayStructuralWestSpelling.modeSpell <;> decide

/-- Only the normalized gate tag differs from zero; the base of every
semantic DELAY label has no frame-marker character. -/
theorem noAt_taggedSpell (g : DelayStructuralCore.Label) :
    NoAt (FamilyF0DelayTagged.taggedSpell g).1 := by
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

theorem noAt_querySpell (q : DelayDepositP5Boundary.Query) :
    NoAt (DelayDepositP5Boundary.querySpell q) := by
  cases q with
  | reset μ p token => exact noAt_reset μ p token
  | tail μ p key => exact noAt_tail μ p key
  | excursion μ p ph b f z n => exact noAt_route μ p (.deposit ph b f z) (.excursionEdge n)

theorem dly_render_query_reflect (g : DelayStructuralCore.Label) (j r : Fin 4)
    (q : DelayDepositP5Boundary.Query)
    (h : DelayDepositRepairLabels.boundaryRendered g j = DelayDepositP5Boundary.framedQuery q r) :
    (FamilyF0DelayTagged.taggedSpell g).1 = DelayDepositP5Boundary.querySpell q ∧
      ((FrameAction.standard String).rotLabel j (FamilyF0DelayTagged.taggedSpell g)).2 = r := by
  apply DelayDepositRepairLabels.render_no_at_injective _ _ _ _
    (noAt_taggedSpell g) (noAt_querySpell q)
  exact h

/-- Decimal edge indices and complete control keys are decoded symbolically;
the old excursion signature has no bounded-index or scheduled-row premise. -/
theorem excursionSpell_reflect (μ ν : Mode) (p q : Parity) (k l : DKey) (m n : Nat)
    (h : DelayStructuralSpelling.routeSpell μ p k (.excursionEdge m) =
      DelayStructuralSpelling.routeSpell ν q l (.excursionEdge n)) :
    μ = ν ∧ p = q ∧ m = n ∧ k = l := by
  obtain ⟨hbody,hmode⟩ := DelayStructuralSpellingFields.string_fixed_suffix_inj
    ("c43-r1-edge[dlyx," ++ DelayStructuralWestSpelling.paritySpell p ++ "," ++
      toString m ++ "]" ++ "#" ++ DelayStructuralWestSpelling.keySpell k ++ "~")
    (DelayStructuralWestSpelling.modeSpell μ)
    ("c43-r1-edge[dlyx," ++ DelayStructuralWestSpelling.paritySpell q ++ "," ++
      toString n ++ "]" ++ "#" ++ DelayStructuralWestSpelling.keySpell l ++ "~")
    (DelayStructuralWestSpelling.modeSpell ν)
    (by cases μ <;> cases ν <;> decide) h
  have htail : DelayStructuralWestSpelling.paritySpell p ++
        ("," ++ toString m ++ "]" ++ "#" ++ DelayStructuralWestSpelling.keySpell k) =
      DelayStructuralWestSpelling.paritySpell q ++
        ("," ++ toString n ++ "]" ++ "#" ++ DelayStructuralWestSpelling.keySpell l) := by
    apply (String.append_right_inj "c43-r1-edge[dlyx,").mp
    simpa only [String.append_assoc] using (String.append_left_inj "~").mp hbody
  obtain ⟨hpar,hrest⟩ := DelayStructuralSpellingFields.string_fixed_prefix_inj
    (DelayStructuralWestSpelling.paritySpell p) _
    (DelayStructuralWestSpelling.paritySpell q) _
    (by cases p <;> cases q <;> decide) htail
  have hnum : toString m ++ String.singleton ']' ++ ("#" ++ DelayStructuralWestSpelling.keySpell k) =
      toString n ++ String.singleton ']' ++ ("#" ++ DelayStructuralWestSpelling.keySpell l) := by
    have hlit : "]" = String.singleton ']' := rfl
    have hrest' : "," ++ (toString m ++ "]" ++ "#" ++ DelayStructuralWestSpelling.keySpell k) =
        "," ++ (toString n ++ "]" ++ "#" ++ DelayStructuralWestSpelling.keySpell l) := by
      simpa only [String.append_assoc] using hrest
    have he := (String.append_right_inj ",").mp hrest'
    simpa only [hlit,String.append_assoc] using he
  obtain ⟨hm,hkey⟩ := DelayStructuralSpellingFields.nat_field_inj ']' (by decide) m n _ _ hnum
  exact ⟨modeSpell_injective hmode,paritySpell_injective hpar,hm,
    keySpell_injective ((String.append_right_inj "#").mp hkey)⟩

theorem framed_excursion_reflect (μ ν : Mode) (p q : Parity) (k l : DKey)
    (m n : Nat) (j r : Fin 4)
    (h : FamilyF0DelayTagged.render (DelayStructuralSpelling.routeSpell μ p k (.excursionEdge m),j) =
      FamilyF0DelayTagged.render (DelayStructuralSpelling.routeSpell ν q l (.excursionEdge n),r)) :
    μ = ν ∧ p = q ∧ m = n ∧ k = l ∧ j = r := by
  obtain ⟨hb,hj⟩ := DelayDepositRepairLabels.render_no_at_injective _ _ j r
    (noAt_route μ p k (.excursionEdge m)) (noAt_route ν q l (.excursionEdge n)) h
  obtain ⟨hμ,hp,hn,hk⟩ := excursionSpell_reflect μ ν p q k l m n hb
  exact ⟨hμ,hp,hn,hk,hj⟩

theorem old_excursion_start (ph : Nat) (bit first final : Bool) :
    ∃ rest, DelayStructuralRouteGeometry.excursionPoints 31 0 ph bit first final =
      (31,2,0) :: (32,2,0) :: rest := by
  have hc : ∃ rest, DelayStructuralRouteGeometry.excursionCorners 31 0
      (DelayStructuralRouteGeometry.depositOffset ph) bit first final =
      (31,2,0) :: (34,2,0) :: rest := by
    cases first <;> cases final <;> exact ⟨_,rfl⟩
  obtain ⟨rest,hc⟩ := hc
  rw [DelayStructuralRouteGeometry.excursionPoints,
    DelayStructuralPrefixGeometry.polyline_cleanCorners,hc]
  simp only [FanStructuralGuide.polyline]
  norm_num [FanStructuralGuide.axisSegment,List.range_succ]

theorem oldPoints_start (a : DelayDepositRepairStock.Params) :
    ∃ rest, DelayDepositRepairStock.oldPoints a = (31,2,0) :: (32,2,0) :: rest := by
  obtain ⟨ph,b,f,z,hk⟩ := DelayDepositRepairStock.key_deposit a
  obtain ⟨rest,hr⟩ := old_excursion_start ph b f z
  unfold DelayDepositRepairStock.oldPoints
  simp only [hk,DelayStructuralRouteGeometry.prefixPoints]
  cases z <;> simp only [Bool.false_eq_true,↓reduceIte,hr,List.cons_append]
  all_goals exact ⟨_,rfl⟩

/-- Every old deposit-prefix physical type has a signature face. At zero
the distinct east output supplies it; elsewhere the incoming rule does. -/
theorem oldTyped_dlyx_face (a : DelayDepositRepairStock.Params)
    (i : Fin (DelayDepositRepairStock.oldPoints a).length) :
    ∃ (e : Direction 3) (n : Nat),
      DelayStructuralRoutePrefix.prefixTile a.1 a.2.1 (DelayDepositRepairStock.key a) 31 0 i e =
        some (.route a.1 a.2.1 (DelayDepositRepairStock.key a) (.excursionEdge n)) := by
  obtain ⟨ph,b,f,z,hk⟩ := DelayDepositRepairStock.key_deposit a
  by_cases hz : i.val = 0
  · obtain ⟨rest,hs⟩ := oldPoints_start a
    have hn : i.val + 1 < (DelayDepositRepairStock.oldPoints a).length := by
      simp only [hs,List.length_cons]
      omega
    have hh : DelayStructuralRoutePrefix.point (DelayDepositRepairStock.oldPoints a) i = (31,2,0) := by
      simp [DelayStructuralRoutePrefix.point,hs,hz]
    have hnext : DelayStructuralRoutePrefix.point (DelayDepositRepairStock.oldPoints a)
        ⟨i.val+1,hn⟩ = (32,2,0) := by
      simp [DelayStructuralRoutePrefix.point,hs,hz]
    have hin : FanStructuralGuide.toward
        (DelayStructuralRoutePrefix.point (DelayDepositRepairStock.oldPoints a) i)
        (DelayStructuralRoutePrefix.prior (DelayDepositRepairStock.oldPoints a) (31,1,0) i) = ym := by
      simp [hh,DelayStructuralRoutePrefix.prior,hz,FanStructuralGuide.toward,ym]
    have hout : FanStructuralGuide.toward
        (DelayStructuralRoutePrefix.point (DelayDepositRepairStock.oldPoints a) i)
        (DelayStructuralRoutePrefix.point (DelayDepositRepairStock.oldPoints a) ⟨i.val+1,hn⟩) = xp := by
      rw [hh,hnext]
      rfl
    simp only [hz,Nat.zero_add] at hn hout
    refine ⟨xp,0,?_⟩
    change DelayStructuralRoutePrefix.serialTile (DelayDepositRepairStock.oldPoints a) (31,1,0)
      (.resetStart a.1 a.2.1 (.live (DelayDepositRepairStock.key a)))
      (DelayStructuralRoutePrefix.prefixEdge a.1 a.2.1 (DelayDepositRepairStock.key a))
      (DelayStructuralRoutePrefix.prefixFinal a.1 a.2.1 (DelayDepositRepairStock.key a)) i xp = _
    simp only [DelayStructuralRoutePrefix.serialTile,hin,
      if_neg (by decide : xp ≠ ym),hz,Nat.zero_add,dif_pos hn,hout,if_pos rfl,
      DelayStructuralRoutePrefix.prefixEdge,hk,hz,ite_true]
  · refine ⟨FanStructuralGuide.toward
      (DelayStructuralRoutePrefix.point (DelayDepositRepairStock.oldPoints a) i)
      (DelayStructuralRoutePrefix.prior (DelayDepositRepairStock.oldPoints a) (31,1,0) i),i.val-1,?_⟩
    change DelayStructuralRoutePrefix.serialTile (DelayDepositRepairStock.oldPoints a) (31,1,0)
      (.resetStart a.1 a.2.1 (.live (DelayDepositRepairStock.key a)))
      (DelayStructuralRoutePrefix.prefixEdge a.1 a.2.1 (DelayDepositRepairStock.key a))
      (DelayStructuralRoutePrefix.prefixFinal a.1 a.2.1 (DelayDepositRepairStock.key a)) i _ = _
    simp only [DelayStructuralRoutePrefix.serialTile,if_pos rfl,if_neg hz]
    simp only [DelayStructuralRoutePrefix.prefixEdge,hk]

theorem oldTile_dlyx_face (a : DelayDepositRepairStock.Params) (j : Fin 4)
    (i : Fin (DelayDepositRepairStock.oldPoints a).length) :
    ∃ (e : Direction 3) (ph : Nat) (b f z : Bool) (n : Nat),
      DelayDepositRepairStock.key a = .deposit ph b f z ∧
      DelayDepositRepairStock.oldTile a j i e =
        some (DelayDepositP5Boundary.framedQuery (.excursion a.1 a.2.1 ph b f z n) j) := by
  obtain ⟨ph,b,f,z,hk⟩ := DelayDepositRepairStock.key_deposit a
  obtain ⟨e,n,he⟩ := oldTyped_dlyx_face a i
  refine ⟨(FrameAction.standard String).rotDir j e,ph,b,f,z,n,hk,?_⟩
  simp only [DelayDepositRepairStock.oldTile,DelayDepositRepairStock.renderTile,
    GlueLift.liftTile_apply,FrameAction.rotateTile_apply,Equiv.symm_apply_apply,
    he,Option.map_some]
  simp only [FamilyF0DelayTagged.taggedSpell,DelayStructuralSpelling.spell,
    FrameAction.standard_rotLabel,FrameAction.tagAdd,Equiv.coe_fn_mk,zero_add,
    DelayDepositP5Boundary.framedQuery,DelayDepositP5Boundary.querySpell,hk]

theorem E_has_dlyx (t : PhysicalTile 3 String) (ht : t ∈ DelayDepositRepairStock.E) :
    ∃ (e : Direction 3) (μ : Mode) (p : Parity) (ph : Nat) (b f z : Bool)
      (n : Nat) (j : Fin 4),
      t e = some (DelayDepositP5Boundary.framedQuery (.excursion μ p ph b f z n) j) := by
  obtain ⟨a,j,i,rfl⟩ := (DelayDepositRepairStock.mem_E_iff t).mp ht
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
#print axioms framed_excursion_reflect
#print axioms old_excursion_start
#print axioms oldPoints_start
#print axioms oldTyped_dlyx_face
#print axioms oldTile_dlyx_face
#print axioms E_has_dlyx
#check E_has_dlyx
#check dly_render_query_reflect
#check framed_excursion_reflect
end Tile.Section4.U4.DelayDepositSignature
