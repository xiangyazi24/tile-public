/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.DepositCatalogSources
public import Tile.Construction.Passes.Delay.DepositTravelBoundary

@[expose] public section


/-! Complete source grammar of the actual TDM component: station and route
shears, guide, and fork. All decimal indices remain symbolic. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.DepositTdmBoundary
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Tdm.Core
open Tile.Construction.Passes.Delay.DepositPrefixForeign
open Tile.Construction.Passes.Delay.DepositProbeTailBoundary
open Tile.Construction.Passes.Delay.DepositCatalogForeign
open Tile.Construction.Passes.Delay.DepositCatalogSources

theorem modeSpell_stem {a : String} (h : PrefixHead a) (μ : Mode) : PrefixHead (modeSpell μ a) :=
  h.append _

theorem baseLab_stem (μ : Mode) (family : String) (fields : List String)
    (hf : PrefixHead ("c43-r1-north[north17[base," ++ family ++ "[")) :
    PrefixHead (Tile.Construction.Passes.Tdm.North.baseLab μ family fields) := by
  have h := ((((hf.append (String.intercalate "," fields)).append "]").append "]]").append
    (if μ then "~T" else "~D"))
  simpa only [Tile.Construction.Passes.Tdm.North.baseLab,Tile.Construction.Passes.Tdm.North.rawLab,
      modeSpell,
    String.append_assoc] using h

theorem localLab_stem (j : Pass) (μ : Mode) (p : Parity) (family : String)
    (fields : List String)
    (hf : PrefixHead ("c43-r1-north[north17[base," ++ family ++ "[")) :
    PrefixHead (Tile.Construction.Passes.Tdm.North.localLab j μ p family fields) :=
  baseLab_stem _ _ _ hf

theorem transitionLab_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool)
    (family : String) (fields : List String)
    (hf : PrefixHead ("c43-r1-north[north17[base," ++ family ++ "[")) :
    PrefixHead (Tile.Construction.Passes.Tdm.North.transitionLab j μ p b family fields) :=
  baseLab_stem _ _ _ hf

theorem lo_stem (j : Pass) (μ : Mode) (p : Parity) (k : Nat) :
    PrefixHead (Tile.Construction.Passes.Tdm.North.lo j μ p k) := by
  cases p <;> dsimp only [Tile.Construction.Passes.Tdm.North.lo,
      Tile.Construction.Passes.Tdm.North.localLab,
    Tile.Construction.Passes.Tdm.North.baseLab,Tile.Construction.Passes.Tdm.North.rawLab,
        Tile.Construction.Passes.Tdm.North.stateName,
    parityName,passName,modeSpell]
  all_goals simp only [String.intercalate_cons_cons,String.intercalate_singleton]
  all_goals q6foreign_prefix_tac

theorem sa_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    PrefixHead (Tile.Construction.Passes.Tdm.North.sa j μ p b) := by
  apply localLab_stem
  q6foreign_prefix_tac

theorem bridgeLab_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool)
    (n : Fin 2) (o : Bool) : PrefixHead (Tile.Construction.Passes.Tdm.North.bridgeLab j μ p b n
        o) := by
  unfold Tile.Construction.Passes.Tdm.North.bridgeLab
  apply modeSpell_stem
  q6foreign_prefix_tac

theorem guidePortSpell_stem (j : Pass) (p : Parity) (g : GuidePort) :
    PrefixHead (guidePortSpell j p g) := by
  cases g <;> dsimp only [guidePortSpell] <;> q6foreign_prefix_tac

theorem shearSpelling_stem (c : String) (k : Nat) :
    PrefixHead (Tile.Construction.Family.F0Tdm.shearSpelling c k) := by
  unfold Tile.Construction.Family.F0Tdm.shearSpelling
  q6foreign_prefix_tac

theorem resetStart_stem (j : Pass) (μ : Mode) (p : Parity) :
    PrefixHead (Tile.Construction.Passes.Tdm.RouteFamily.resetStart j μ p) := by
  cases p <;> dsimp only [Tile.Construction.Passes.Tdm.RouteFamily.resetStart,
    Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName]
  all_goals apply modeSpell_stem
  all_goals q6foreign_prefix_tac

theorem delay_lo_stem (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s : Tile.Construction.Passes.Delay.Control.DState) (n : Nat) :
    PrefixHead (Tile.Construction.Passes.Delay.NorthSpelling.spell μ (.lo p s n)) := by
  have he : (Tile.Construction.Passes.Delay.Control.Parity.even ==
      Tile.Construction.Passes.Delay.Control.Parity.even) = true := rfl
  have ho : (Tile.Construction.Passes.Delay.Control.Parity.odd ==
      Tile.Construction.Passes.Delay.Control.Parity.even) = false := rfl
  cases p <;> cases hv : s.val <;>
    dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
        Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
      Tile.Construction.Passes.Delay.NorthSpelling.northBase,
          Tile.Construction.Passes.Delay.Control.sourceStateName,
      Tile.Construction.Passes.Delay.WestSpelling.paritySpell]
  all_goals simp only [he,ho,↓reduceIte,Tile.Construction.Passes.Delay.Control.stateName,hv]
  all_goals q6foreign_prefix_tac

theorem nextLaunch_stem (j : Pass) (μ : Mode) (p : Parity) :
    PrefixHead (Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j μ p) := by
  unfold Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch
  split
  · exact lo_stem _ _ _ _
  · exact delay_lo_stem _ _ _ _

theorem tailFork_stem (j : Pass) (μ : Mode) (p : Parity) :
    PrefixHead (Tile.Construction.Passes.Tdm.RouteFamily.tailFork j μ p) := by
  cases p <;> dsimp only [Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
      Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
    Tile.Construction.Passes.Tdm.RouteFamily.keyed,
        Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName]
  all_goals simp only [String.intercalate_singleton]
  all_goals apply modeSpell_stem
  all_goals q6foreign_prefix_tac

/-! ## Tiles whose every face carries a stem -/

/-- Every nonblank face of `t` carries a label with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → PrefixHead l

theorem tile2_stem {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : PrefixHead g₁)
    (h₂ : PrefixHead g₂) :
    TileStem (Tile.Construction.Passes.Tdm.North.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tile3_stem {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : PrefixHead g₁) (h₂ : PrefixHead g₂) (h₃ : PrefixHead g₃) :
    TileStem (Tile.Construction.Passes.Tdm.North.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile3] at h
  split_ifs at h <;> cases h <;> assumption

theorem withFace_some_stem {t : PhysicalTile 3 String} {f : Direction 3} {g : String}
    (ht : TileStem t) (hg : PrefixHead g) :
    TileStem (Tile.Construction.Family.F0Tdm.withFace t f (some g)) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  · cases h; exact hg
  · exact ht e l h

theorem withFace_none_stem {t : PhysicalTile 3 String} {f : Direction 3}
    (ht : TileStem t) : TileStem (Tile.Construction.Family.F0Tdm.withFace t f none) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  exact ht e l h

theorem ite_stem {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TileStem a) (hb : TileStem b) : TileStem (if c then a else b) := by
  split <;> assumption

theorem shearBridgeTile_stem (c : String) (k : Nat) (i o : Direction 3) :
    TileStem (Tile.Construction.Family.F0Tdm.shearBridgeTile c k i o) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.shearBridgeTile] at h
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

theorem serialTile_stem (xs : List Tile.Construction.Passes.Tdm.RouteFamily.Pt)
    (producer : Tile.Construction.Passes.Tdm.RouteFamily.Pt) (incoming : String)
        (edge : Nat → String)
    (d : Direction 3) (g : String) (i : Fin xs.length)
    (hin : PrefixHead incoming) (hedge : ∀ n, PrefixHead (edge n)) (hg : PrefixHead g) :
    TileStem (Tile.Construction.Passes.Tdm.RouteFamily.serialTile xs producer incoming edge
      (some (d, g)) i) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.serialTile] at h
  split_ifs at h <;> simp_all <;>
    first
    | (subst h; exact hedge _)
    | (obtain ⟨-, rfl⟩ := h; exact hedge _)

/-! ## Lists of placed tiles -/

/-- Every placed tile of `L` has stems on all its faces. -/
def MovesStem (L : List Tile.Construction.Passes.Tdm.North.Move) : Prop := ∀ m ∈ L, TileStem m.2

theorem MovesStem.nil : MovesStem [] := by intro m hm; simp at hm

theorem MovesStem.cons {m : Tile.Construction.Passes.Tdm.North.Move}
    {L : List Tile.Construction.Passes.Tdm.North.Move}
    (hm : TileStem m.2) (hL : MovesStem L) : MovesStem (m :: L) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hm
  · exact hL x hx

theorem MovesStem.append {L M : List Tile.Construction.Passes.Tdm.North.Move}
    (hL : MovesStem L) (hM : MovesStem M) : MovesStem (L ++ M) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hL x hx
  · exact hM x hx

theorem MovesStem.map {α : Type} (L : List α) (f : α → Tile.Construction.Passes.Tdm.North.Move)
    (h : ∀ a ∈ L, TileStem (f a).2) : MovesStem (L.map f) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact h a ha

theorem MovesStem.flatMap {α : Type} (L : List α) (f : α →
    List Tile.Construction.Passes.Tdm.North.Move)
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
    MovesStem (Tile.Construction.Passes.Tdm.North.reader j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.reader
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ddtm_moves_tac

theorem store_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.store j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.store
  dsimp only
  refine MovesStem.append (MovesStem.append ?_ ?_) ?_
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ddtm_moves_tac
  · refine MovesStem.append ?_ (MovesStem.map _ _ fun k _ => ?_)
    · ddtm_moves_tac
    · dsimp only; ddtm_tile_tac
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ddtm_moves_tac

theorem returning_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.returning j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.returning
  refine MovesStem.map _ _ fun i _ => ?_
  dsimp only
  unfold Tile.Construction.Passes.Tdm.North.returnTile
  dsimp only
  apply tile2_stem
  · ddtm_lab_tac
  · split <;> ddtm_lab_tac

theorem loTail_stem (j : Pass) (μ : Mode) (p : Parity) :
    MovesStem (Tile.Construction.Passes.Tdm.North.loTail j μ p) := by
  unfold Tile.Construction.Passes.Tdm.North.loTail
  cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> ddtm_moves_tac

theorem rawNative_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.rawNative j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.rawNative
  exact ((reader_stem j μ p b).append (store_stem j μ p b)).append
    (returning_stem j μ p b) |>.append (loTail_stem j μ p)

theorem patchLo3_stem (j : Pass) (μ : Mode) (p : Parity) (q : Position 3)
    {t : PhysicalTile 3 String} (ht : TileStem t) :
    TileStem (Tile.Construction.Passes.Tdm.North.patchLo3 j μ p q t) := by
  unfold Tile.Construction.Passes.Tdm.North.patchLo3
  ddtm_tile_tac

theorem nativeStation_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.nativeStation j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.nativeStation
  refine MovesStem.flatMap _ _ fun ⟨q, t⟩ ha => ?_
  have ht : TileStem t := rawNative_stem j μ p b (q, t) ha
  dsimp only
  have hp : ∀ s : PhysicalTile 3 String, TileStem s →
      TileStem (Tile.Construction.Passes.Tdm.North.patchLo3 j μ p q s) :=
    fun s hs => patchLo3_stem j μ p q hs
  have hb0 : TileStem (Tile.Construction.Passes.Tdm.North.bridge0 j μ p b).2 :=
    tile2_stem (bridgeLab_stem _ _ _ _ _ _) (bridgeLab_stem _ _ _ _ _ _)
  have hb1 : TileStem (Tile.Construction.Passes.Tdm.North.bridge1 j μ p b).2 :=
    tile2_stem (bridgeLab_stem _ _ _ _ _ _) (bridgeLab_stem _ _ _ _ _ _)
  split_ifs <;>
    repeat (with_reducible first
      | exact MovesStem.nil
      | exact hb0
      | exact hb1
      | apply MovesStem.cons
      | (apply hp; ddtm_tile_tac))

theorem outerBaseMoves_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves
  refine MovesStem.map _ _ fun ⟨q, t⟩ ha => ?_
  have ht : TileStem t := nativeStation_stem j μ p b (q, t) ha
  simp only [Tile.Construction.Passes.Tdm.StationShear.outerBaseMove]
  ddtm_tile_tac

theorem station_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.StationShear.shearedStationFamily.stock) :
        TileStem t := by
  rw [Tile.Construction.Passes.Tdm.StationShear.shearedStationFamily,
      Tile.Construction.Family.Family.stock_union,
    Finset.mem_union] at ht
  rcases ht with hb | hb
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hb
    change TileStem ((Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves
      i.1.1.1 i.1.1.2.1 i.1.1.2.2 i.1.2)[i.2.val]'i.2.isLt).2
    exact outerBaseMoves_stem _ _ _ _ _ (List.getElem_mem i.2.isLt)
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hb
    change TileStem (Tile.Construction.Passes.Tdm.StationShear.bridgeTile
      i.1.1.1 i.1.1.2.1 i.1.1.2.2 i.1.2 i.2.1 i.2.2)
    unfold Tile.Construction.Passes.Tdm.StationShear.bridgeTile
    split <;> exact ite_stem (shearBridgeTile_stem _ _ _ _) (shearBridgeTile_stem _ _ _ _)

/-! ## Guide and fork -/

theorem guide_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.PassFamily.Guide.family.stock) : TileStem t := by
  obtain ⟨⟨q, k⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (GlueLift.liftTile (Tile.Construction.Passes.Tdm.PassFamily.Guide.relabel q)
    (Tile.Construction.Passes.Tdm.GuideFamily.baseTile k))
  exact liftTile_stem _ (fun g => modeSpell_stem (guidePortSpell_stem _ _ _) _) _

theorem fork_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.ForkFamily.forkFamily.stock) : TileStem t := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (Tile.Construction.Passes.Tdm.ForkFamily.forkTile i.1 i.2.1 i.2.2)
  unfold Tile.Construction.Passes.Tdm.ForkFamily.forkTile
  apply tile3_stem
  · exact modeSpell_stem (guidePortSpell_stem _ _ _) _
  · exact lo_stem _ _ _ _
  · change PrefixHead (Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling i.1 i.2.1
      i.2.2)
    cases hp : i.2.2 <;> dsimp only [Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling]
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
    | (simp only [Tile.Construction.Passes.Tdm.RouteFamily.tailEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.tailFork,
        Tile.Construction.Passes.Tdm.RouteFamily.lowerStart,
            Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.westIn,
            Tile.Construction.Passes.Tdm.RouteFamily.westEdge,
        Tile.Construction.Passes.Tdm.RouteFamily.westArrive,
            Tile.Construction.Passes.Tdm.RouteFamily.upperStart,
        Tile.Construction.Passes.Tdm.RouteFamily.headEdge,
            Tile.Construction.Passes.Tdm.RouteFamily.routeLabel,
        Tile.Construction.Passes.Tdm.RouteFamily.keyed,
            Tile.Construction.Passes.Tdm.RouteFamily.routeKey,parityName, String.reduceAppend,
            String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc]
       apply modeSpell_stem
       q6foreign_prefix_tac))

theorem role_stem (j : Pass) (μ : Mode) (p : Parity)
    (r : Tile.Construction.Passes.Tdm.RouteFamily.Role) :
    TileStem (Tile.Construction.Passes.Tdm.RouteFamily.roleTile j μ p r) := by
  cases r with
  | tail i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.tailTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ddtm_route_lab | ddtm_route_lab
  | tailFork =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.tailForkTile] at h
      split_ifs at h <;> cases h <;> ddtm_route_lab
  | lowerFirst i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ddtm_route_lab | ddtm_route_lab
  | lowerMiddle i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ddtm_route_lab | ddtm_route_lab
  | west i =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.westTile] at h
      split_ifs at h <;> cases h <;> ddtm_route_lab
  | middleFork =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.middleForkTile] at h
      split_ifs at h <;> cases h <;> ddtm_route_lab
  | head i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.headTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; ddtm_route_lab | ddtm_route_lab

theorem routeBase_stem (j : Pass) (μ : Mode) (p : Parity)
    (r : Tile.Construction.Passes.Tdm.RouteFamily.Role) :
    TileStem (Tile.Construction.Passes.Tdm.RouteShear.baseTile j μ p r) := by
  have hr := role_stem j μ p
  have hLF : ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.lowerTile j μ p true i) :=
    fun i => hr (.lowerFirst i)
  have hLM : ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.lowerTile j μ p false i) :=
    fun i => hr (.lowerMiddle i)
  have hH : ∀ i, TileStem (Tile.Construction.Passes.Tdm.RouteFamily.headTile j μ p i) :=
    fun i => hr (.head i)
  cases r <;> simp only [Tile.Construction.Passes.Tdm.RouteShear.baseTile,
    Tile.Construction.Passes.Tdm.RouteShear.clearAndSet,
        Tile.Construction.Passes.Tdm.RouteShear.shearLabel] <;>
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
    (ht : t ∈ Tile.Construction.Passes.Tdm.RouteShear.shearedRouteFamily.stock) : TileStem t := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile i.1.1 i.1.2.1 i.1.2.2
      i.2)
  cases i.2 with
  | base r => exact routeBase_stem _ _ _ r
  | bridge c k =>
      simp only [Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile]
      unfold Tile.Construction.Passes.Tdm.RouteShear.bridgeTile
      split <;> exact ite_stem (shearBridgeTile_stem _ _ _ _) (shearBridgeTile_stem _ _ _ _)

/-- All physical source generators of the installed TDM component have a
literal prefix incomparable with every DELAY boundary query. -/
theorem component_head : FaceHead Tile.Construction.Passes.Tdm.PassFamily.componentFamily := by
  intro i e l h
  apply Head.of_prefix
  have hs := Tile.Construction.Family.Family.gen_mem_stock
      Tile.Construction.Passes.Tdm.PassFamily.componentFamily i
  rw [Tile.Construction.Passes.Tdm.PassFamily.component_stock] at hs
  simp only [Finset.mem_union] at hs
  rcases hs with ((hs | hg) | hf) | hr
  · exact station_stem _ hs e l h
  · exact guide_stem _ hg e l h
  · exact fork_stem _ hf e l h
  · exact route_stem _ hr e l h

def tdmComponent (j : Fin 4) : Tile.Construction.Family.Family String :=
  (Tile.Construction.Family.F0Four.tdmTagged.frame (Tile.Construction.Family.FrameAction.standard
      String) j).lift
    Tile.Construction.Family.F0TaggedCore.render

theorem tdm_foreign (j : Fin 4) : Foreign (tdmComponent j) := by
  apply foreign_framed
  intro i e s h
  change GlueLift.liftTile Tile.Construction.Family.F0TaggedCore.render
    ((Tile.Construction.Family.FrameAction.standard String).rotateTile j
      (GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String)
        (Tile.Construction.Passes.Tdm.PassFamily.componentFamily.gen i))) e = some s at h
  rw [Tile.Construction.Passes.Delay.DepositTravelBoundary.plain_frame_tile,
      Tile.Construction.Frames.Frozen.tile_apply] at h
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
end Tile.Construction.Passes.Delay.DepositTdmBoundary
