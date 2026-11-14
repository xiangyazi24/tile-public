/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayDepositCatalogSources
public import Tile.Section4.U4.FamilyF0TdnStructural
public import Tile.Section4.U4.DelayDepositTravelBoundary

@[expose] public section


/-! The actual TDN source component excludes every DELAY boundary query.
The proof follows station, guide, fork, route and shear constructors, retaining
TDN's last-pass Q6SER launch and its actual installed frame renderer. -/
set_option autoImplicit false
namespace Tile.Section4.U4.DelayDepositTdnBoundary
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open DelayDepositQ6Foreign DelayDepositCatalogForeign DelayDepositCatalogSources
open TdnStructuralCore

theorem tdn_lo_head (j : TdnStructuralCore.Pass) (p : Bool) (n : Nat) :
    Head (TdnStructuralCore.lo j p n) := by
  cases p <;> dsimp only [TdnStructuralCore.lo,TdnStructuralCore.northBase,
    TdnStructuralCore.parityName,TdnStructuralCore.stateName,TdnStructuralCore.passName] <;>
    q6foreign_head_tac

theorem tdn_guideIn_head (j : TdnStructuralCore.Pass) (p : Bool) :
    Head (TdnStructuralCore.guideIn j p) := by
  dsimp only [TdnStructuralCore.guideIn]
  q6foreign_head_tac

theorem tdn_guideEdge_head (j : TdnStructuralCore.Pass) (p : Bool) (n : Fin 62) :
    Head (TdnStructuralCore.guideEdge j p n) := by
  dsimp only [TdnStructuralCore.guideEdge]
  q6foreign_head_tac

theorem tdn_guideFork_head (j : TdnStructuralCore.Pass) (p : Bool) :
    Head (TdnStructuralCore.guideFork j p) := by
  dsimp only [TdnStructuralCore.guideFork]
  q6foreign_head_tac

theorem tdn_reset_head (j : TdnStructuralCore.Pass) (p : Bool) :
    Head (TdnStructuralCore.resetStart j p) := by
  cases p <;> dsimp only [TdnStructuralCore.resetStart,TdnStructuralCore.parityName,
    TdnStructuralCore.keyName]
  all_goals split_ifs <;> q6foreign_head_tac

theorem tdn_q6Launch_head (p : Bool) : Head (TdnStructuralCore.q6serLaunch p) := by
  cases p <;> dsimp only [TdnStructuralCore.q6serLaunch,TdnStructuralCore.northBase,
    TdnStructuralCore.parityName] <;> q6foreign_head_tac

theorem tdn_nextLaunch_head (j : TdnStructuralCore.Pass) (p : Bool) :
    Head (TdnStructuralCore.nextLaunch j p) := by
  unfold TdnStructuralCore.nextLaunch
  split_ifs
  · exact tdn_lo_head _ _ _
  · exact tdn_q6Launch_head _

theorem tdn_shear_head (s : String) (n : Nat) : Head (TdnStructuralCore.shearSpelling s n) := by
  dsimp only [TdnStructuralCore.shearSpelling]
  q6foreign_head_tac

/-- The family argument is checked at its literal constructor at each call;
arbitrary field payloads are then appended symbolically. -/
theorem tdn_baseLab_head (family : String) (fields : List String)
    (hf : PrefixHead ("c43-r1-north[north17[base," ++ family ++ "[")) :
    Head (TdnStructuralStation.baseLab family fields) := by
  have h := ((hf.append (String.intercalate "," fields)).append "]").append "]]"
  apply Head.of_prefix
  dsimp only [TdnStructuralStation.baseLab,TdnStructuralCore.northBase,
    TdnStructuralStation.rawLab]
  simpa only [String.append_assoc] using h

theorem tdn_localLab_head (j : TdnStructuralCore.Pass) (p : Bool)
    (family : String) (fields : List String)
    (hf : PrefixHead ("c43-r1-north[north17[base," ++ family ++ "[")) :
    Head (TdnStructuralStation.localLab j p family fields) := tdn_baseLab_head _ _ hf

theorem tdn_transitionLab_head (j : TdnStructuralCore.Pass) (p b : Bool)
    (family : String) (fields : List String)
    (hf : PrefixHead ("c43-r1-north[north17[base," ++ family ++ "[")) :
    Head (TdnStructuralStation.transitionLab j p b family fields) := tdn_baseLab_head _ _ hf

theorem tdn_bridgeLab_head (j : TdnStructuralCore.Pass) (p b : Bool)
    (n : Fin 2) (outgoing : Bool) : Head (TdnStructuralStation.bridgeLab j p b n outgoing) := by
  dsimp only [TdnStructuralStation.bridgeLab]
  q6foreign_head_tac

theorem tdn_sa_head (j : TdnStructuralCore.Pass) (p b : Bool) :
    Head (TdnStructuralStation.sa j p b) := by
  apply tdn_localLab_head
  q6foreign_prefix_tac

/-- Every present face of the tile carries a label with a separating stem. -/
def TS (t : PhysicalTile 3 String) : Prop := ∀ e l, t e = some l → Head l

/-- An optional face value is absent or a stemmed label. -/
def OS (v : Option String) : Prop := ∀ l, v = some l → Head l

theorem OS_none : OS none := fun _ h => by cases h

theorem OS_some {g : String} (h : Head g) : OS (some g) := fun _ hl => by
  cases hl; exact h

theorem tile2_TS {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : Head g₁) (h₂ : Head g₂) :
    TS (TdmStructuralNorth.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [TdmStructuralNorth.tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tile3_TS {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : Head g₁) (h₂ : Head g₂) (h₃ : Head g₃) :
    TS (TdmStructuralNorth.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [TdmStructuralNorth.tile3] at h
  split_ifs at h <;> cases h <;> assumption

theorem withFace_TS {t : PhysicalTile 3 String} {f : Direction 3} {v : Option String}
    (ht : TS t) (hv : OS v) : TS (FamilyF0TdmStructural.withFace t f v) := by
  intro e l h
  simp only [FamilyF0TdmStructural.withFace] at h
  split_ifs at h
  · exact hv l h
  · exact ht e l h

theorem ite_TS {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TS a) (hb : TS b) : TS (if c then a else b) := by
  split <;> assumption

/-- The generic serial route tile: faces are the incoming label, an edge label,
or the final port label. -/
theorem serialTile_TS (xs : List TdmStructuralRouteFamily.Pt)
    (producer : TdmStructuralRouteFamily.Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length) (hin : Head incoming) (hedge : ∀ n, Head (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → Head g) :
    TS (TdmStructuralRouteFamily.serialTile xs producer incoming edge finalPort i) := by
  intro e l h
  simp only [TdmStructuralRouteFamily.serialTile] at h
  split at h
  · cases h
    split
    · exact hin
    · exact hedge _
  · split at h
    · rename_i d g hdg
      split at h
      · cases h
        split at hdg
        · cases hdg; exact hedge _
        · exact hfin d l hdg
      · cases h
    · cases h

/-- Route families are checked at their actual literal constructor. -/
theorem routeLabel_head (j : Pass) (family : String) (fields : List String)
    (hf : PrefixHead ("c43-r1-" ++ family ++ "[")) :
    Head (TdnStructuralRoute.routeLabel j family fields) := by
  apply Head.of_prefix
  have h := (((hf.append (String.intercalate "," fields)).append "]").append "#").append
    (keyName j)
  dsimp only [TdnStructuralRoute.routeLabel,TdnStructuralRoute.keyed]
  simpa only [String.append_assoc] using h

theorem tailEdge_head (j : Pass) (p : Bool) (i : Nat) :
    Head (TdnStructuralRoute.tailEdge j p i) := by
  dsimp only [TdnStructuralRoute.tailEdge,TdnStructuralRoute.routeLabel,
    TdnStructuralRoute.keyed]
  simp only [String.intercalate_cons_cons,String.intercalate_singleton,
    ← String.append_assoc,String.reduceAppend]
  q6foreign_head_tac

theorem lowerEdge_head (j : Pass) (p : Bool) (first : Bool) (i : Nat) :
    Head (TdnStructuralRoute.lowerEdge j p first i) := by
  dsimp only [TdnStructuralRoute.lowerEdge,TdnStructuralRoute.routeLabel,
    TdnStructuralRoute.keyed]
  simp only [String.intercalate_cons_cons,String.intercalate_singleton,
    ← String.append_assoc,String.reduceAppend]
  q6foreign_head_tac

theorem westEdge_head (j : Pass) (p : Bool) (i : Nat) :
    Head (TdnStructuralRoute.westEdge j p i) := by
  dsimp only [TdnStructuralRoute.westEdge,TdnStructuralRoute.routeLabel,
    TdnStructuralRoute.keyed]
  simp only [String.intercalate_cons_cons,String.intercalate_singleton,
    ← String.append_assoc,String.reduceAppend]
  q6foreign_head_tac

theorem headEdge_head (j : Pass) (p : Bool) (i : Nat) :
    Head (TdnStructuralRoute.headEdge j p i) := by
  dsimp only [TdnStructuralRoute.headEdge,TdnStructuralRoute.routeLabel,
    TdnStructuralRoute.keyed]
  simp only [String.intercalate_cons_cons,String.intercalate_singleton,
    ← String.append_assoc,String.reduceAppend]
  q6foreign_head_tac

theorem tailFork_head (j : Pass) (p : Bool) :
    Head (TdnStructuralRoute.tailFork j p) := by
  cases p <;> dsimp only [TdnStructuralRoute.tailFork,TdnStructuralRoute.routeLabel,
    TdnStructuralRoute.keyed,parityName,keyName]
  all_goals simp only [Bool.false_eq_true,↓reduceIte,String.intercalate_singleton,
    ← String.append_assoc,String.reduceAppend]
  all_goals split_ifs <;> q6foreign_head_tac

theorem lowerStart_head (j : Pass) (p : Bool) (first : Bool) :
    Head (TdnStructuralRoute.lowerStart j p first) := by
  apply routeLabel_head
  q6foreign_prefix_tac

theorem westIn_head (j : Pass) (p : Bool) :
    Head (TdnStructuralRoute.westIn j p) := by
  apply routeLabel_head
  q6foreign_prefix_tac

theorem westArrive_head (j : Pass) (p : Bool) :
    Head (TdnStructuralRoute.westArrive j p) := by
  apply routeLabel_head
  q6foreign_prefix_tac

theorem upperStart_head (j : Pass) (p : Bool) :
    Head (TdnStructuralRoute.upperStart j p) := by
  apply routeLabel_head
  q6foreign_prefix_tac

/-- Constructor closure for the actual TDN grammar. Literal family arguments
are proved separating at the point where a source constructor fixes them. -/
macro "tdn_ts_tac" : tactic =>
  `(tactic| repeat (with_reducible first
      | apply tile2_TS
      | apply tile3_TS
      | apply ite_TS
      | apply withFace_TS
      | exact OS_none
      | apply OS_some
      | exact tdn_lo_head _ _ _
      | exact tdn_nextLaunch_head _ _
      | exact tdn_shear_head _ _
      | exact tdn_guideIn_head _ _
      | exact tdn_guideEdge_head _ _ _
      | exact tdn_guideFork_head _ _
      | exact tdn_reset_head _ _
      | (apply tdn_localLab_head; q6foreign_prefix_tac)
      | (apply tdn_transitionLab_head; q6foreign_prefix_tac)
      | exact tdn_sa_head _ _ _
      | exact tdn_bridgeLab_head _ _ _ _ _
      | exact tailEdge_head _ _ _
      | exact tailFork_head _ _
      | exact lowerStart_head _ _ _
      | exact lowerEdge_head _ _ _ _
      | exact westIn_head _ _
      | exact westEdge_head _ _ _
      | exact westArrive_head _ _
      | exact upperStart_head _ _
      | exact headEdge_head _ _ _
      | assumption))

/-! ## Stations -/

open TdnStructuralStation in
theorem reader_TS (j : Pass) (p : Bool) (b : Bool) :
    ∀ m ∈ reader j p b, TS m.2 := by
  intro m hm
  cases b <;> simp only [reader, Bool.false_eq_true, if_true, if_false, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm <;>
    rcases hm with h | h | h | h | h | h | h | h <;> subst h <;> (try dsimp only) <;> tdn_ts_tac

open TdnStructuralStation in
theorem store_TS (j : Pass) (p : Bool) (b : Bool) :
    ∀ m ∈ store j p b, TS m.2 := by
  intro m hm
  unfold store at hm
  dsimp only at hm
  simp only [List.mem_append] at hm
  rcases hm with ((hstart | htwo | hrun) | hfinish)
  · cases p <;> simp only [Bool.false_eq_true, if_true, if_false, List.mem_cons,
      List.not_mem_nil, or_false] at hstart <;>
      (try rcases hstart with h | h) <;> (try subst h) <;>
      (try dsimp only) <;> tdn_ts_tac
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at htwo
    rcases htwo with h | h <;> subst h <;> (try dsimp only) <;> tdn_ts_tac
  · obtain ⟨k, _, hk⟩ := List.mem_map.mp hrun
    subst hk
    (try dsimp only)
    tdn_ts_tac
  · cases p <;> simp only [Bool.false_eq_true, if_true, if_false, List.mem_cons,
      List.not_mem_nil, or_false] at hfinish
    · rcases hfinish with h | h | h | h | h <;> subst h <;> (try dsimp only) <;> tdn_ts_tac
    · rcases hfinish with h | h | h | h | h | h <;> subst h <;> (try dsimp only) <;> tdn_ts_tac

open TdnStructuralStation in
theorem returning_TS (j : Pass) (p : Bool) (b : Bool) :
    ∀ m ∈ returning j p b, TS m.2 := by
  intro m hm
  unfold returning at hm
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
  subst hi
  dsimp only
  unfold returnTile
  dsimp only
  apply tile2_TS
  · apply tdn_transitionLab_head; q6foreign_prefix_tac
  · split
    · apply tdn_transitionLab_head; q6foreign_prefix_tac
    · exact tdn_lo_head _ _ _

open TdnStructuralStation in
theorem loTail_TS (j : Pass) (p : Bool) :
    ∀ m ∈ loTail j p, TS m.2 := by
  intro m hm
  cases p <;> simp only [loTail, Bool.false_eq_true, if_true, if_false, List.mem_cons,
    List.not_mem_nil, or_false] at hm
  · rcases hm with h | h | h <;> subst h <;> (try dsimp only) <;> tdn_ts_tac
  · subst hm; (try dsimp only); tdn_ts_tac

open TdnStructuralStation in
theorem rawNative_TS (j : Pass) (p : Bool) (b : Bool) :
    ∀ m ∈ rawNative j p b, TS m.2 := by
  intro m hm
  unfold rawNative at hm
  simp only [List.mem_append] at hm
  rcases hm with ((h | h) | h) | h
  · exact reader_TS j p b m h
  · exact store_TS j p b m h
  · exact returning_TS j p b m h
  · exact loTail_TS j p m h

open TdnStructuralStation in
theorem patchLo3_TS (j : Pass) (p : Bool) (q : Position 3) {t : PhysicalTile 3 String}
    (ht : TS t) : TS (patchLo3 j p q t) := by
  unfold patchLo3
  tdn_ts_tac

open TdnStructuralStation in
theorem bridge0_TS (j : Pass) (p : Bool) (b : Bool) : TS (bridge0 j p b).2 := by
  unfold bridge0; dsimp only; tdn_ts_tac

open TdnStructuralStation in
theorem bridge1_TS (j : Pass) (p : Bool) (b : Bool) : TS (bridge1 j p b).2 := by
  unfold bridge1; dsimp only; tdn_ts_tac

open TdnStructuralStation in
theorem nativeStation_TS (j : Pass) (p : Bool) (b : Bool) :
    ∀ m ∈ nativeStation j p b, TS m.2 := by
  intro m hm
  unfold nativeStation at hm
  obtain ⟨⟨q, t⟩, ha, hm⟩ := List.mem_flatMap.mp hm
  have ht : TS t := rawNative_TS j p b (q, t) ha
  dsimp only at hm
  split_ifs at hm <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;>
    (try rcases hm with h | h) <;> (try subst h) <;>
    first
      | exact bridge0_TS j p b
      | exact bridge1_TS j p b
      | (apply patchLo3_TS; tdn_ts_tac)

open TdnStructuralStation in
theorem outerBaseMove_TS (j : Pass) (p : Bool) (b : Bool) (m : TdmStructuralNorth.Move)
    (h : TS m.2) : TS (outerBaseMove j p b m).2 := by
  unfold outerBaseMove
  dsimp only
  tdn_ts_tac

theorem stationBase_TS (i : TdnStructuralStation.stationBaseFamily.Index) :
    TS (TdnStructuralStation.stationBaseFamily.gen i) := by
  change TS ((TdnStructuralStation.outerBaseMoves
      i.1.1.1 i.1.1.2 i.1.2)[i.2.val]'i.2.isLt).2
  have hm := List.getElem_mem (l := TdnStructuralStation.outerBaseMoves
      i.1.1.1 i.1.1.2 i.1.2) i.2.isLt
  unfold TdnStructuralStation.outerBaseMoves at hm ⊢
  obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
  rw [← he]
  exact outerBaseMove_TS _ _ _ a (nativeStation_TS _ _ _ a ha)

theorem stationBridge_TS (i : TdnStructuralStation.stationBridgeFamily.Index) :
    TS (TdnStructuralStation.stationBridgeFamily.gen i) := by
  change TS (TdnStructuralStation.bridgeTile i.1.1.1 i.1.1.2 i.1.2 i.2.1 i.2.2)
  unfold TdnStructuralStation.bridgeTile
  split <;> split <;> simp only [TdnStructuralStation.shearBridgeTile] <;> tdn_ts_tac

/-! ## Guide and fork -/

theorem guide_TS (i : TdnStructuralGuideFork.guideFamily.Index) :
    TS (TdnStructuralGuideFork.guideFamily.gen i) := by
  rcases i with ⟨q, k⟩
  change TS (GlueLift.liftTile (TdnStructuralGuideFork.guideRelabel q)
      (TdmStructuralGuideFamily.baseTile k))
  intro e l h
  rw [GlueLift.liftTile_apply] at h
  cases hg : TdmStructuralGuideFamily.baseTile k e with
  | none => rw [hg] at h; cases h
  | some g =>
      rw [hg] at h
      cases h
      cases g <;> (dsimp only [TdnStructuralGuideFork.guideRelabel] <;> (try dsimp only)) <;>
          tdn_ts_tac

theorem fork_TS (i : TdnStructuralGuideFork.forkFamily.Index) :
    TS (TdnStructuralGuideFork.forkFamily.gen i) := by
  change TS (TdnStructuralGuideFork.forkTile i.1 i.2)
  unfold TdnStructuralGuideFork.forkTile
  tdn_ts_tac

/-! ## Keyed return route -/

open TdnStructuralRoute in
theorem roleTile_TS (j : Pass) (p : Bool) (r : Role) : TS (roleTile j p r) := by
  cases r with
  | tail i =>
      exact serialTile_TS _ _ _ _ _ i (tdn_reset_head _ _) (tailEdge_head _ _)
        (fun d g h => by cases h; exact tailFork_head _ _)
  | tailFork =>
      intro e l h
      simp only [roleTile, tailForkTile] at h
      split_ifs at h <;> cases h <;> tdn_ts_tac
  | lowerFirst i =>
      exact serialTile_TS _ _ _ _ _ i (lowerStart_head _ _ _) (lowerEdge_head _ _ _)
        (fun d g h => by cases h; exact westIn_head _ _)
  | lowerMiddle i =>
      exact serialTile_TS _ _ _ _ _ i (lowerStart_head _ _ _) (lowerEdge_head _ _ _)
        (fun d g h => by cases h; exact westIn_head _ _)
  | west i =>
      intro e l h
      simp only [roleTile, westTile] at h
      split_ifs at h <;> cases h <;> tdn_ts_tac
  | middleFork =>
      intro e l h
      simp only [roleTile, middleForkTile] at h
      split_ifs at h <;> cases h <;> tdn_ts_tac
  | head i =>
      exact serialTile_TS _ _ _ _ _ i (upperStart_head _ _) (headEdge_head _ _)
        (fun d g h => by cases h; exact tdn_nextLaunch_head _ _)

open TdnStructuralRoute in
theorem routeBase_TS (j : Pass) (p : Bool) (r : Role) : TS (baseTile j p r) := by
  have hl : ∀ f i, TS (lowerTile j p f i) := fun f i => by
    cases f
    · exact roleTile_TS j p (.lowerMiddle i)
    · exact roleTile_TS j p (.lowerFirst i)
  have hh : ∀ i, TS (headTile j p i) := fun i => roleTile_TS j p (.head i)
  cases r <;> dsimp only [baseTile,clearAndSet]
  all_goals (try split_ifs) <;> first
      | exact roleTile_TS j p _
      | (repeat (with_reducible first
          | apply ite_TS
          | apply withFace_TS
          | exact OS_none
          | apply OS_some
          | exact tdn_shear_head _ _
          | (dsimp only [shearLabel]; exact tdn_shear_head _ _)
          | exact hl _ _
          | exact hh _))

open TdnStructuralRoute in
theorem route_TS (i : shearedRouteFamily.Index) : TS (shearedRouteFamily.gen i) := by
  change TS (shearedRoleTile i.1.1 i.1.2 i.2)
  cases i.2 with
  | base r => exact routeBase_TS _ _ r
  | bridge c k =>
      simp only [shearedRoleTile, bridgeTile]
      cases c <;> dsimp only <;> split <;>
        simp only [TdnStructuralStation.shearBridgeTile] <;> tdn_ts_tac

/-! ## Assembly -/

theorem stock_TS_of_gen {F : Family String} (h : ∀ i, TS (F.gen i)) :
    ∀ t ∈ F.stock, TS t := by
  intro t ht
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  exact h i

theorem component_stock_TS :
    ∀ t ∈ FamilyF0TdnStructural.componentFamily.stock, TS t := by
  intro t ht
  rw [FamilyF0TdnStructural.component_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hg) | hf) | hr
  · rw [TdnStructuralStation.shearedStationFamily, Family.stock_union,
      Finset.mem_union] at hs
    rcases hs with hb | hb
    · exact stock_TS_of_gen stationBase_TS t hb
    · exact stock_TS_of_gen stationBridge_TS t hb
  · exact stock_TS_of_gen guide_TS t hg
  · exact stock_TS_of_gen fork_TS t hf
  · exact stock_TS_of_gen route_TS t hr


theorem component_head : FaceHead FamilyF0TdnStructural.componentFamily := by
  apply faceHead_of_stock
  exact component_stock_TS

/-- The exact installed standard-frame and renderer for the TDN summand. -/
def tdnComponent (j : Fin 4) : Family String :=
  (FamilyF0Structural.tdnTagged.frame (FrameAction.standard String) j).lift
    FamilyF0TaggedCore.render

theorem tdn_foreign (j : Fin 4) : Foreign (tdnComponent j) := by
  apply foreign_framed
  intro i e s h
  change GlueLift.liftTile FamilyF0TaggedCore.render
    ((FrameAction.standard String).rotateTile j
      (GlueLift.liftTile (FrameAction.tag0 String)
        (FamilyF0TdnStructural.componentFamily.gen i))) e = some s at h
  rw [DelayDepositTravelBoundary.plain_frame_tile,FrozenFrames.tile_apply] at h
  obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp h
  refine ⟨a,j,head_separated a (component_head i _ a ha),?_⟩
  simpa only [DelayDepositP5Boundary.frozen_eq_frame] using he

#print axioms tdn_lo_head
#print axioms tdn_guideIn_head
#print axioms tdn_guideEdge_head
#print axioms tdn_guideFork_head
#print axioms tdn_reset_head
#print axioms tdn_q6Launch_head
#print axioms tdn_nextLaunch_head
#print axioms tdn_shear_head
#print axioms tdn_baseLab_head
#print axioms tdn_localLab_head
#print axioms tdn_transitionLab_head
#print axioms tdn_bridgeLab_head
#print axioms tdn_sa_head
#print axioms TS
#print axioms OS
#print axioms OS_none
#print axioms OS_some
#print axioms tile2_TS
#print axioms tile3_TS
#print axioms withFace_TS
#print axioms ite_TS
#print axioms serialTile_TS
#print axioms routeLabel_head
#print axioms tailEdge_head
#print axioms lowerEdge_head
#print axioms westEdge_head
#print axioms headEdge_head
#print axioms tailFork_head
#print axioms lowerStart_head
#print axioms westIn_head
#print axioms westArrive_head
#print axioms upperStart_head
#print axioms reader_TS
#print axioms store_TS
#print axioms returning_TS
#print axioms loTail_TS
#print axioms rawNative_TS
#print axioms patchLo3_TS
#print axioms bridge0_TS
#print axioms bridge1_TS
#print axioms nativeStation_TS
#print axioms outerBaseMove_TS
#print axioms stationBase_TS
#print axioms stationBridge_TS
#print axioms guide_TS
#print axioms fork_TS
#print axioms roleTile_TS
#print axioms routeBase_TS
#print axioms route_TS
#print axioms stock_TS_of_gen
#print axioms component_stock_TS
#print axioms component_head
#print axioms tdnComponent
#print axioms tdn_foreign

#check @component_head
#check @tdn_foreign

end Tile.Section4.U4.DelayDepositTdnBoundary
