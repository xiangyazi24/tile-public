/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayDepositCatalogSources
public import Tile.Section4.U4.DelayDepositTravelBoundary

@[expose] public section


/-! Complete source grammar of the actual TDM component: station and route
shears, guide, and fork. All decimal indices remain symbolic. -/
set_option autoImplicit false
namespace Tile.Section4.U4.DelayDepositTdmBoundary
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.TdmStructuralCore
open DelayDepositQ6Foreign DelayDepositP5Boundary DelayDepositCatalogForeign DelayDepositCatalogSources

theorem modeSpell_stem {a : String} (h : PrefixHead a) (μ : Mode) : PrefixHead (modeSpell μ a) :=
  h.append _

theorem baseLab_stem (μ : Mode) (family : String) (fields : List String)
    (hf : PrefixHead ("c43-r1-north[north17[base," ++ family ++ "[")) :
    PrefixHead (TdmStructuralNorth.baseLab μ family fields) := by
  have h := ((((hf.append (String.intercalate "," fields)).append "]").append "]]").append
    (if μ then "~T" else "~D"))
  simpa only [TdmStructuralNorth.baseLab,TdmStructuralNorth.rawLab,modeSpell,
    String.append_assoc] using h

theorem localLab_stem (j : Pass) (μ : Mode) (p : Parity) (family : String)
    (fields : List String)
    (hf : PrefixHead ("c43-r1-north[north17[base," ++ family ++ "[")) :
    PrefixHead (TdmStructuralNorth.localLab j μ p family fields) :=
  baseLab_stem _ _ _ hf

theorem transitionLab_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool)
    (family : String) (fields : List String)
    (hf : PrefixHead ("c43-r1-north[north17[base," ++ family ++ "[")) :
    PrefixHead (TdmStructuralNorth.transitionLab j μ p b family fields) :=
  baseLab_stem _ _ _ hf

theorem lo_stem (j : Pass) (μ : Mode) (p : Parity) (k : Nat) :
    PrefixHead (TdmStructuralNorth.lo j μ p k) := by
  cases p <;> dsimp only [TdmStructuralNorth.lo,TdmStructuralNorth.localLab,
    TdmStructuralNorth.baseLab,TdmStructuralNorth.rawLab,TdmStructuralNorth.stateName,
    parityName,passName,modeSpell]
  all_goals simp only [String.intercalate_cons_cons,String.intercalate_singleton]
  all_goals q6foreign_prefix_tac

theorem sa_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    PrefixHead (TdmStructuralNorth.sa j μ p b) := by
  apply localLab_stem
  q6foreign_prefix_tac

theorem bridgeLab_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool)
    (n : Fin 2) (o : Bool) : PrefixHead (TdmStructuralNorth.bridgeLab j μ p b n o) := by
  unfold TdmStructuralNorth.bridgeLab
  apply modeSpell_stem
  q6foreign_prefix_tac

theorem guidePortSpell_stem (j : Pass) (p : Parity) (g : GuidePort) :
    PrefixHead (guidePortSpell j p g) := by
  cases g <;> dsimp only [guidePortSpell] <;> q6foreign_prefix_tac

theorem shearSpelling_stem (c : String) (k : Nat) :
    PrefixHead (FamilyF0TdmStructural.shearSpelling c k) := by
  unfold FamilyF0TdmStructural.shearSpelling
  q6foreign_prefix_tac

theorem resetStart_stem (j : Pass) (μ : Mode) (p : Parity) :
    PrefixHead (TdmStructuralRouteFamily.resetStart j μ p) := by
  cases p <;> dsimp only [TdmStructuralRouteFamily.resetStart,
    TdmStructuralRouteFamily.routeKey,parityName]
  all_goals apply modeSpell_stem
  all_goals q6foreign_prefix_tac

theorem delay_lo_stem (μ : DelayStructuralControl.Mode) (p : DelayStructuralControl.Parity)
    (s : DelayStructuralControl.DState) (n : Nat) :
    PrefixHead (DelayStructuralNorthSpelling.spell μ (.lo p s n)) := by
  have he : (DelayStructuralControl.Parity.even == DelayStructuralControl.Parity.even) = true := rfl
  have ho : (DelayStructuralControl.Parity.odd == DelayStructuralControl.Parity.even) = false := rfl
  cases p <;> cases hv : s.val <;>
    dsimp only [DelayStructuralNorthSpelling.spell,DelayStructuralNorthSpelling.portSpell,
      DelayStructuralNorthSpelling.northBase,DelayStructuralControl.sourceStateName,
      DelayStructuralWestSpelling.paritySpell]
  all_goals simp only [he,ho,↓reduceIte,DelayStructuralControl.stateName,hv]
  all_goals q6foreign_prefix_tac

theorem nextLaunch_stem (j : Pass) (μ : Mode) (p : Parity) :
    PrefixHead (TdmStructuralRouteFamily.nextLaunch j μ p) := by
  unfold TdmStructuralRouteFamily.nextLaunch
  split
  · exact lo_stem _ _ _ _
  · exact delay_lo_stem _ _ _ _

theorem tailFork_stem (j : Pass) (μ : Mode) (p : Parity) :
    PrefixHead (TdmStructuralRouteFamily.tailFork j μ p) := by
  cases p <;> dsimp only [TdmStructuralRouteFamily.tailFork,TdmStructuralRouteFamily.routeLabel,
    TdmStructuralRouteFamily.keyed,TdmStructuralRouteFamily.routeKey,parityName]
  all_goals simp only [String.intercalate_singleton]
  all_goals apply modeSpell_stem
  all_goals q6foreign_prefix_tac

/-! ## Tiles whose every face carries a stem -/

/-- Every nonblank face of `t` carries a label with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → PrefixHead l

theorem tile2_stem {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : PrefixHead g₁) (h₂ : PrefixHead g₂) :
    TileStem (TdmStructuralNorth.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [TdmStructuralNorth.tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tile3_stem {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : PrefixHead g₁) (h₂ : PrefixHead g₂) (h₃ : PrefixHead g₃) :
    TileStem (TdmStructuralNorth.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [TdmStructuralNorth.tile3] at h
  split_ifs at h <;> cases h <;> assumption

theorem withFace_some_stem {t : PhysicalTile 3 String} {f : Direction 3} {g : String}
    (ht : TileStem t) (hg : PrefixHead g) :
    TileStem (FamilyF0TdmStructural.withFace t f (some g)) := by
  intro e l h
  simp only [FamilyF0TdmStructural.withFace] at h
  split_ifs at h
  · cases h; exact hg
  · exact ht e l h

theorem withFace_none_stem {t : PhysicalTile 3 String} {f : Direction 3}
    (ht : TileStem t) : TileStem (FamilyF0TdmStructural.withFace t f none) := by
  intro e l h
  simp only [FamilyF0TdmStructural.withFace] at h
  split_ifs at h
  exact ht e l h

theorem ite_stem {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TileStem a) (hb : TileStem b) : TileStem (if c then a else b) := by
  split <;> assumption

theorem shearBridgeTile_stem (c : String) (k : Nat) (i o : Direction 3) :
    TileStem (FamilyF0TdmStructural.shearBridgeTile c k i o) := by
  intro e l h
  simp only [FamilyF0TdmStructural.shearBridgeTile] at h
  split_ifs at h <;> cases h <;> exact shearSpelling_stem _ _

theorem liftTile_stem {α : Type} (f : α → String) (hf : ∀ a, PrefixHead (f a))
    (t : PhysicalTile 3 α) : TileStem (GlueLift.liftTile f t) := by
  intro e l h
  rw [GlueLift.liftTile_apply] at h
  cases ht : t e with
  | none => simp [ht] at h
  | some a =>
      simp only [ht, Option.map_some, Option.some.injEq] at h
      subst h
      exact hf a

theorem serialTile_stem (xs : List TdmStructuralRouteFamily.Pt)
    (producer : TdmStructuralRouteFamily.Pt) (incoming : String) (edge : Nat → String)
    (d : Direction 3) (g : String) (i : Fin xs.length)
    (hin : PrefixHead incoming) (hedge : ∀ n, PrefixHead (edge n)) (hg : PrefixHead g) :
    TileStem (TdmStructuralRouteFamily.serialTile xs producer incoming edge
      (some (d, g)) i) := by
  intro e l h
  simp only [TdmStructuralRouteFamily.serialTile] at h
  split_ifs at h <;> simp_all <;>
    first
    | (subst h; exact hedge _)
    | (obtain ⟨-, rfl⟩ := h; exact hedge _)

/-! ## Lists of placed tiles -/

/-- Every placed tile of `L` has stems on all its faces. -/
def MovesStem (L : List TdmStructuralNorth.Move) : Prop := ∀ m ∈ L, TileStem m.2

theorem MovesStem.nil : MovesStem [] := by intro m hm; simp at hm

theorem MovesStem.cons {m : TdmStructuralNorth.Move} {L : List TdmStructuralNorth.Move}
    (hm : TileStem m.2) (hL : MovesStem L) : MovesStem (m :: L) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hm
  · exact hL x hx

theorem MovesStem.append {L M : List TdmStructuralNorth.Move}
    (hL : MovesStem L) (hM : MovesStem M) : MovesStem (L ++ M) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hL x hx
  · exact hM x hx

theorem MovesStem.map {α : Type} (L : List α) (f : α → TdmStructuralNorth.Move)
    (h : ∀ a ∈ L, TileStem (f a).2) : MovesStem (L.map f) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact h a ha

theorem MovesStem.flatMap {α : Type} (L : List α) (f : α → List TdmStructuralNorth.Move)
    (h : ∀ a ∈ L, MovesStem (f a)) : MovesStem (L.flatMap f) := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  exact h a ha x hx

/-- Discharge a label-stem goal produced by the station grammar. -/
macro "ddtm_lab_tac" : tactic =>
  `(tactic| with_reducible first
    | exact lo_stem _ _ _ _
    | exact sa_stem _ _ _ _
    | (apply localLab_stem; q6foreign_prefix_tac)
    | (apply transitionLab_stem; q6foreign_prefix_tac)
    | exact bridgeLab_stem _ _ _ _ _ _
    | exact shearSpelling_stem _ _
    | exact modeSpell_stem (guidePortSpell_stem _ _ _) _)

/-- Discharge a tile-stem goal built from `tile2`/`tile3`/`withFace`/`if`. -/
macro "ddtm_tile_tac" : tactic =>
  `(tactic| repeat (with_reducible first
    | assumption
    | apply ite_stem
    | apply withFace_none_stem
    | apply withFace_some_stem
    | apply tile2_stem
    | apply tile3_stem
    | ddtm_lab_tac))

/-- Peel a list of placed tiles. -/
macro "ddtm_moves_tac" : tactic =>
  `(tactic| repeat (with_reducible first
    | exact MovesStem.nil
    | apply MovesStem.cons
    | apply MovesStem.append
    | (dsimp only; ddtm_tile_tac)))

/-! ## Station -/

theorem reader_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (TdmStructuralNorth.reader j μ p b) := by
  unfold TdmStructuralNorth.reader
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ddtm_moves_tac

theorem store_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (TdmStructuralNorth.store j μ p b) := by
  unfold TdmStructuralNorth.store
  dsimp only
  refine MovesStem.append (MovesStem.append ?_ ?_) ?_
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ddtm_moves_tac
  · refine MovesStem.append ?_ (MovesStem.map _ _ fun k _ => ?_)
    · ddtm_moves_tac
    · dsimp only; ddtm_tile_tac
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ddtm_moves_tac

theorem returning_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (TdmStructuralNorth.returning j μ p b) := by
  unfold TdmStructuralNorth.returning
  refine MovesStem.map _ _ fun i _ => ?_
  dsimp only
  unfold TdmStructuralNorth.returnTile
  dsimp only
  apply tile2_stem
  · ddtm_lab_tac
  · split <;> ddtm_lab_tac

theorem loTail_stem (j : Pass) (μ : Mode) (p : Parity) :
    MovesStem (TdmStructuralNorth.loTail j μ p) := by
  unfold TdmStructuralNorth.loTail
  cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ddtm_moves_tac

theorem rawNative_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (TdmStructuralNorth.rawNative j μ p b) := by
  unfold TdmStructuralNorth.rawNative
  exact ((reader_stem j μ p b).append (store_stem j μ p b)).append
    (returning_stem j μ p b) |>.append (loTail_stem j μ p)

theorem patchLo3_stem (j : Pass) (μ : Mode) (p : Parity) (q : Position 3)
    {t : PhysicalTile 3 String} (ht : TileStem t) :
    TileStem (TdmStructuralNorth.patchLo3 j μ p q t) := by
  unfold TdmStructuralNorth.patchLo3
  ddtm_tile_tac

theorem nativeStation_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (TdmStructuralNorth.nativeStation j μ p b) := by
  unfold TdmStructuralNorth.nativeStation
  refine MovesStem.flatMap _ _ fun ⟨q, t⟩ ha => ?_
  have ht : TileStem t := rawNative_stem j μ p b (q, t) ha
  dsimp only
  have hp : ∀ s : PhysicalTile 3 String, TileStem s →
      TileStem (TdmStructuralNorth.patchLo3 j μ p q s) :=
    fun s hs => patchLo3_stem j μ p q hs
  have hb0 : TileStem (TdmStructuralNorth.bridge0 j μ p b).2 :=
    tile2_stem (bridgeLab_stem _ _ _ _ _ _) (bridgeLab_stem _ _ _ _ _ _)
  have hb1 : TileStem (TdmStructuralNorth.bridge1 j μ p b).2 :=
    tile2_stem (bridgeLab_stem _ _ _ _ _ _) (bridgeLab_stem _ _ _ _ _ _)
  split_ifs <;>
    repeat (with_reducible first
      | exact MovesStem.nil
      | exact hb0
      | exact hb1
      | apply MovesStem.cons
      | (apply hp; ddtm_tile_tac))

theorem outerBaseMoves_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (TdmStructuralStationShear.outerBaseMoves j μ p b) := by
  unfold TdmStructuralStationShear.outerBaseMoves
  refine MovesStem.map _ _ fun ⟨q, t⟩ ha => ?_
  have ht : TileStem t := nativeStation_stem j μ p b (q, t) ha
  simp only [TdmStructuralStationShear.outerBaseMove]
  ddtm_tile_tac

theorem station_stem (t : PhysicalTile 3 String)
    (ht : t ∈ TdmStructuralStationShear.shearedStationFamily.stock) : TileStem t := by
  rw [TdmStructuralStationShear.shearedStationFamily, Family.stock_union,
    Finset.mem_union] at ht
  rcases ht with hb | hb
  · obtain ⟨i, rfl⟩ := Family.mem_stock.mp hb
    change TileStem ((TdmStructuralStationShear.outerBaseMoves
      i.1.1.1 i.1.1.2.1 i.1.1.2.2 i.1.2)[i.2.val]'i.2.isLt).2
    exact outerBaseMoves_stem _ _ _ _ _ (List.getElem_mem i.2.isLt)
  · obtain ⟨i, rfl⟩ := Family.mem_stock.mp hb
    change TileStem (TdmStructuralStationShear.bridgeTile
      i.1.1.1 i.1.1.2.1 i.1.1.2.2 i.1.2 i.2.1 i.2.2)
    unfold TdmStructuralStationShear.bridgeTile
    split <;> exact ite_stem (shearBridgeTile_stem _ _ _ _) (shearBridgeTile_stem _ _ _ _)

/-! ## Guide and fork -/

theorem guide_stem (t : PhysicalTile 3 String)
    (ht : t ∈ TdmStructuralPassFamily.Guide.family.stock) : TileStem t := by
  obtain ⟨⟨q, k⟩, rfl⟩ := Family.mem_stock.mp ht
  change TileStem (GlueLift.liftTile (TdmStructuralPassFamily.Guide.relabel q)
    (TdmStructuralGuideFamily.baseTile k))
  exact liftTile_stem _ (fun g => modeSpell_stem (guidePortSpell_stem _ _ _) _) _

theorem fork_stem (t : PhysicalTile 3 String)
    (ht : t ∈ TdmStructuralForkFamily.forkFamily.stock) : TileStem t := by
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  change TileStem (TdmStructuralForkFamily.forkTile i.1 i.2.1 i.2.2)
  unfold TdmStructuralForkFamily.forkTile
  apply tile3_stem
  · exact modeSpell_stem (guidePortSpell_stem _ _ _) _
  · exact lo_stem _ _ _ _
  · change PrefixHead (TdmStructuralForkFamily.resetStartForkSpelling i.1 i.2.1 i.2.2)
    cases hp : i.2.2 <;> dsimp only [TdmStructuralForkFamily.resetStartForkSpelling]
    all_goals simp only [hp,parityName]
    all_goals apply modeSpell_stem
    all_goals q6foreign_prefix_tac

/-! ## Sheared keyed return route -/

/-- Discharge a keyed route label of a literal family. -/
macro "ddtm_route_lab" : tactic =>
  `(tactic| first
    | with_reducible exact resetStart_stem _ _ _
    | with_reducible exact tailFork_stem _ _ _
    | with_reducible exact nextLaunch_stem _ _ _
    | with_reducible exact shearSpelling_stem _ _
    | (simp only [TdmStructuralRouteFamily.tailEdge, TdmStructuralRouteFamily.tailFork,
        TdmStructuralRouteFamily.lowerStart, TdmStructuralRouteFamily.lowerEdge,
        TdmStructuralRouteFamily.westIn, TdmStructuralRouteFamily.westEdge,
        TdmStructuralRouteFamily.westArrive, TdmStructuralRouteFamily.upperStart,
        TdmStructuralRouteFamily.headEdge, TdmStructuralRouteFamily.routeLabel,
        TdmStructuralRouteFamily.keyed,TdmStructuralRouteFamily.routeKey,parityName, String.reduceAppend, String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
       apply modeSpell_stem
       q6foreign_prefix_tac))

theorem role_stem (j : Pass) (μ : Mode) (p : Parity) (r : TdmStructuralRouteFamily.Role) :
    TileStem (TdmStructuralRouteFamily.roleTile j μ p r) := by
  cases r with
  | tail i =>
      simp only [TdmStructuralRouteFamily.roleTile, TdmStructuralRouteFamily.tailTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ddtm_route_lab | ddtm_route_lab
  | tailFork =>
      intro e l h
      simp only [TdmStructuralRouteFamily.roleTile,
        TdmStructuralRouteFamily.tailForkTile] at h
      split_ifs at h <;> cases h <;> ddtm_route_lab
  | lowerFirst i =>
      simp only [TdmStructuralRouteFamily.roleTile, TdmStructuralRouteFamily.lowerTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ddtm_route_lab | ddtm_route_lab
  | lowerMiddle i =>
      simp only [TdmStructuralRouteFamily.roleTile, TdmStructuralRouteFamily.lowerTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ddtm_route_lab | ddtm_route_lab
  | west i =>
      intro e l h
      simp only [TdmStructuralRouteFamily.roleTile,
        TdmStructuralRouteFamily.westTile] at h
      split_ifs at h <;> cases h <;> ddtm_route_lab
  | middleFork =>
      intro e l h
      simp only [TdmStructuralRouteFamily.roleTile,
        TdmStructuralRouteFamily.middleForkTile] at h
      split_ifs at h <;> cases h <;> ddtm_route_lab
  | head i =>
      simp only [TdmStructuralRouteFamily.roleTile, TdmStructuralRouteFamily.headTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ddtm_route_lab | ddtm_route_lab

theorem routeBase_stem (j : Pass) (μ : Mode) (p : Parity)
    (r : TdmStructuralRouteFamily.Role) :
    TileStem (TdmStructuralRouteShear.baseTile j μ p r) := by
  have hr := role_stem j μ p
  have hLF : ∀ i, TileStem (TdmStructuralRouteFamily.lowerTile j μ p true i) :=
    fun i => hr (.lowerFirst i)
  have hLM : ∀ i, TileStem (TdmStructuralRouteFamily.lowerTile j μ p false i) :=
    fun i => hr (.lowerMiddle i)
  have hH : ∀ i, TileStem (TdmStructuralRouteFamily.headTile j μ p i) :=
    fun i => hr (.head i)
  cases r <;> simp only [TdmStructuralRouteShear.baseTile,
    TdmStructuralRouteShear.clearAndSet, TdmStructuralRouteShear.shearLabel] <;>
    repeat (with_reducible first
      | exact hLF _
      | exact hLM _
      | exact hH _
      | exact hr _
      | exact shearSpelling_stem _ _
      | apply ite_stem
      | apply withFace_none_stem
      | apply withFace_some_stem)

theorem route_stem (t : PhysicalTile 3 String)
    (ht : t ∈ TdmStructuralRouteShear.shearedRouteFamily.stock) : TileStem t := by
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  change TileStem (TdmStructuralRouteShear.shearedRoleTile i.1.1 i.1.2.1 i.1.2.2 i.2)
  cases i.2 with
  | base r => exact routeBase_stem _ _ _ r
  | bridge c k =>
      simp only [TdmStructuralRouteShear.shearedRoleTile]
      unfold TdmStructuralRouteShear.bridgeTile
      split <;> exact ite_stem (shearBridgeTile_stem _ _ _ _) (shearBridgeTile_stem _ _ _ _)

/-- All physical source generators of the installed TDM component have a
literal prefix incomparable with every DELAY boundary query. -/
theorem component_head : FaceHead TdmStructuralPassFamily.componentFamily := by
  intro i e l h
  apply Head.of_prefix
  have hs := Family.gen_mem_stock TdmStructuralPassFamily.componentFamily i
  rw [TdmStructuralPassFamily.component_stock] at hs
  simp only [Finset.mem_union] at hs
  rcases hs with ((hs | hg) | hf) | hr
  · exact station_stem _ hs e l h
  · exact guide_stem _ hg e l h
  · exact fork_stem _ hf e l h
  · exact route_stem _ hr e l h

def tdmComponent (j : Fin 4) : Family String :=
  (FamilyF0FourStructural.tdmTagged.frame (FrameAction.standard String) j).lift
    FamilyF0TaggedCore.render

theorem tdm_foreign (j : Fin 4) : Foreign (tdmComponent j) := by
  apply foreign_framed
  intro i e s h
  change GlueLift.liftTile FamilyF0TaggedCore.render
    ((FrameAction.standard String).rotateTile j
      (GlueLift.liftTile (FrameAction.tag0 String)
        (TdmStructuralPassFamily.componentFamily.gen i))) e = some s at h
  rw [DelayDepositTravelBoundary.plain_frame_tile,FrozenFrames.tile_apply] at h
  obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp h
  refine ⟨a,j,head_separated a (component_head i _ a ha),?_⟩
  simpa only [frozen_eq_frame] using he

#check @component_head
#check @tdm_foreign

#print axioms modeSpell_stem
#print axioms baseLab_stem
#print axioms localLab_stem
#print axioms transitionLab_stem
#print axioms lo_stem
#print axioms sa_stem
#print axioms bridgeLab_stem
#print axioms guidePortSpell_stem
#print axioms shearSpelling_stem
#print axioms resetStart_stem
#print axioms nextLaunch_stem
#print axioms delay_lo_stem
#print axioms tailFork_stem
#print axioms TileStem
#print axioms tile2_stem
#print axioms tile3_stem
#print axioms withFace_some_stem
#print axioms withFace_none_stem
#print axioms ite_stem
#print axioms shearBridgeTile_stem
#print axioms liftTile_stem
#print axioms serialTile_stem
#print axioms MovesStem
#print axioms MovesStem.nil
#print axioms MovesStem.cons
#print axioms MovesStem.append
#print axioms MovesStem.map
#print axioms MovesStem.flatMap
#print axioms reader_stem
#print axioms store_stem
#print axioms returning_stem
#print axioms loTail_stem
#print axioms rawNative_stem
#print axioms patchLo3_stem
#print axioms nativeStation_stem
#print axioms outerBaseMoves_stem
#print axioms station_stem
#print axioms guide_stem
#print axioms fork_stem
#print axioms role_stem
#print axioms routeBase_stem
#print axioms route_stem
#print axioms component_head
#print axioms tdmComponent
#print axioms tdm_foreign
end Tile.Section4.U4.DelayDepositTdmBoundary
