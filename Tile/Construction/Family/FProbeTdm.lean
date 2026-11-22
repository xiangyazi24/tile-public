/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.FProbeDly

/-!
# F source exclusion against the combined PROBE/reset/CHAIN heads: the TDM component

`tdm_source_exclusion`: every face label of every tile of
`Tile.Construction.Passes.Tdm.PassFamily.componentFamily` (sheared stations with their bridges, the
63-tile guide, the decision fork, the sheared keyed return route) satisfies
`Tile.Construction.Family.ProbeTailFSourceExclusion.SourceOK
Tile.Construction.Family.ProbeTailFCombinedTransport.heads`, the TDM producer of
`Tile.Construction.Family.ProbeTailFSourceExclusion.source_ok_of_components`.

The walk is that of `Tile.Construction.Family.OwnedFamFTdm`.  Every TDM spelling except the shear
labels ends with the TDM mode suffix `~D`/`~T` (`Tile.Construction.Passes.Tdm.Core.modeSpell`), and
the final DELAY launch with the DELAY mode letter, so those labels are unframed and not closed
(`Tile.Construction.Family.ProbeTailFSourceLeaves.mode_sourceOK`); the shear labels begin with the
separated literal `c43-r1-shear[tdm,`.

No `sorry`, `axiom` or `native_decide`; no stock or generated table is inspected.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FProbe

namespace FTdm

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

/-! ## Label leaves -/

/-- A TDM mode-suffixed spelling is `OK`. -/
theorem mode_ok (μ : Mode) (a : String) : OK (modeSpell μ a) := by
  apply Tile.Construction.Family.ProbeTailFSourceLeaves.mode_sourceOK H
  cases μ
  · exact Or.inl (by
      unfold modeSpell
      rw [Tile.Construction.Family.ProbeTailOwnStrings.lastChar_append _ (by decide)]; decide)
  · exact Or.inr (by
      unfold modeSpell
      rw [Tile.Construction.Family.ProbeTailOwnStrings.lastChar_append _ (by decide)]; decide)

theorem localLab_ok (j : Pass) (μ : Mode) (p : Parity) (family : String)
    (fields : List String) : OK (Tile.Construction.Passes.Tdm.North.localLab j μ p family fields) :=
  mode_ok _ _

theorem transitionLab_ok (j : Pass) (μ : Mode) (p : Parity) (b : Bool) (family : String)
    (fields : List String) : OK (Tile.Construction.Passes.Tdm.North.transitionLab j μ p b family
        fields) :=
  mode_ok _ _

theorem lo_ok (j : Pass) (μ : Mode) (p : Parity) (k : Nat) :
    OK (Tile.Construction.Passes.Tdm.North.lo j μ p k) := mode_ok _ _

theorem sa_ok (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    OK (Tile.Construction.Passes.Tdm.North.sa j μ p b) := mode_ok _ _

theorem bridgeLab_ok (j : Pass) (μ : Mode) (p : Parity) (b : Bool)
    (n : Fin 2) (o : Bool) : OK (Tile.Construction.Passes.Tdm.North.bridgeLab j μ p b n o) :=
        mode_ok _ _

theorem shearSpelling_ok (c : String) (k : Nat) :
    OK (Tile.Construction.Family.F0Tdm.shearSpelling c k) := by
  unfold Tile.Construction.Family.F0Tdm.shearSpelling
  apply Stem.ok
  repeat (first
    | exact Stem.lit (by fpl_stem_lit)
    | apply Stem.append)

theorem routeLabel_ok (j : Pass) (μ : Mode) (family : String) (fields : List String) :
    OK (Tile.Construction.Passes.Tdm.RouteFamily.routeLabel j μ family fields) := mode_ok _ _

open Tile.Construction.Passes.Tdm.RouteFamily in
theorem tailEdge_ok (j : Pass) (μ : Mode) (p : Parity) (i : Nat) :
    OK (tailEdge j μ p i) := routeLabel_ok _ _ _ _
open Tile.Construction.Passes.Tdm.RouteFamily in
theorem tailFork_ok (j : Pass) (μ : Mode) (p : Parity) :
    OK (tailFork j μ p) := routeLabel_ok _ _ _ _
open Tile.Construction.Passes.Tdm.RouteFamily in
theorem lowerStart_ok (j : Pass) (μ : Mode) (p : Parity) (f : Bool) :
    OK (lowerStart j μ p f) := routeLabel_ok _ _ _ _
open Tile.Construction.Passes.Tdm.RouteFamily in
theorem lowerEdge_ok (j : Pass) (μ : Mode) (p : Parity) (f : Bool) (i : Nat) :
    OK (lowerEdge j μ p f i) := routeLabel_ok _ _ _ _
open Tile.Construction.Passes.Tdm.RouteFamily in
theorem westIn_ok (j : Pass) (μ : Mode) (p : Parity) :
    OK (westIn j μ p) := routeLabel_ok _ _ _ _
open Tile.Construction.Passes.Tdm.RouteFamily in
theorem westEdge_ok (j : Pass) (μ : Mode) (p : Parity) (i : Nat) :
    OK (westEdge j μ p i) := routeLabel_ok _ _ _ _
open Tile.Construction.Passes.Tdm.RouteFamily in
theorem westArrive_ok (j : Pass) (μ : Mode) (p : Parity) :
    OK (westArrive j μ p) := routeLabel_ok _ _ _ _
open Tile.Construction.Passes.Tdm.RouteFamily in
theorem upperStart_ok (j : Pass) (μ : Mode) (p : Parity) :
    OK (upperStart j μ p) := routeLabel_ok _ _ _ _
open Tile.Construction.Passes.Tdm.RouteFamily in
theorem headEdge_ok (j : Pass) (μ : Mode) (p : Parity) (i : Nat) :
    OK (headEdge j μ p i) := routeLabel_ok _ _ _ _

theorem resetStart_ok (j : Pass) (μ : Mode) (p : Parity) :
    OK (Tile.Construction.Passes.Tdm.RouteFamily.resetStart j μ p) := mode_ok _ _

theorem resetStartFork_ok (j : Pass) (μ : Mode) (p : Parity) :
    OK (Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling j μ p) := mode_ok _ _

/-- The next TDM pass launch is mode-suffixed; the final DELAY launch ends with the DELAY mode
letter. -/
theorem nextLaunch_ok (j : Pass) (μ : Mode) (p : Parity) :
    OK (Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j μ p) := by
  unfold Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch
  split
  · exact lo_ok _ _ _ _
  · exact FDly.mode_ok _ _

/-! ## Tiles whose every face carries a stem -/

/-- Every nonblank face of `t` carries a label with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → OK l

theorem tile2_stem {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : OK g₁) (h₂ : OK g₂) :
    TileStem (Tile.Construction.Passes.Tdm.North.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tile3_stem {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : OK g₁) (h₂ : OK g₂) (h₃ : OK g₃) :
    TileStem (Tile.Construction.Passes.Tdm.North.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile3] at h
  split_ifs at h <;> cases h <;> assumption

theorem withFace_some_stem {t : PhysicalTile 3 String} {f : Direction 3} {g : String}
    (ht : TileStem t) (hg : OK g) :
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
  split_ifs at h <;> cases h <;> exact shearSpelling_ok _ _

theorem liftTile_stem {α : Type} (f : α → String) (hf : ∀ a, OK (f a))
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
    (hin : OK incoming) (hedge : ∀ n, OK (edge n)) (hg : OK g) :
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

/-- Discharge a label goal produced by the station grammar. -/
macro "np_lab_tac" : tactic =>
  `(tactic| with_reducible first
    | exact lo_ok _ _ _ _
    | exact sa_ok _ _ _ _
    | exact localLab_ok _ _ _ _ _
    | exact transitionLab_ok _ _ _ _ _ _
    | exact bridgeLab_ok _ _ _ _ _ _
    | exact shearSpelling_ok _ _
    | exact mode_ok _ _)

/-- Discharge a tile-stem goal built from `tile2`/`tile3`/`withFace`/`if`. -/
macro "np_tile_tac" : tactic =>
  `(tactic| repeat (with_reducible first
    | assumption
    | apply ite_stem
    | apply withFace_none_stem
    | apply withFace_some_stem
    | apply tile2_stem
    | apply tile3_stem
    | np_lab_tac))

/-- Peel a list of placed tiles. -/
macro "np_moves_tac" : tactic =>
  `(tactic| repeat (with_reducible first
    | exact MovesStem.nil
    | apply MovesStem.cons
    | apply MovesStem.append
    | (dsimp only; np_tile_tac)))

/-! ## Station -/

theorem reader_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.reader j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.reader
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> np_moves_tac

theorem store_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.store j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.store
  dsimp only
  refine MovesStem.append (MovesStem.append ?_ ?_) ?_
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> np_moves_tac
  · refine MovesStem.append ?_ (MovesStem.map _ _ fun k _ => ?_)
    · np_moves_tac
    · dsimp only; np_tile_tac
  · cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> np_moves_tac

theorem returning_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.returning j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.returning
  refine MovesStem.map _ _ fun i _ => ?_
  dsimp only
  unfold Tile.Construction.Passes.Tdm.North.returnTile
  dsimp only
  apply tile2_stem
  · np_lab_tac
  · split <;> np_lab_tac

theorem loTail_stem (j : Pass) (μ : Mode) (p : Parity) :
    MovesStem (Tile.Construction.Passes.Tdm.North.loTail j μ p) := by
  unfold Tile.Construction.Passes.Tdm.North.loTail
  cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> np_moves_tac

theorem rawNative_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.North.rawNative j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.North.rawNative
  exact ((reader_stem j μ p b).append (store_stem j μ p b)).append
    (returning_stem j μ p b) |>.append (loTail_stem j μ p)

theorem patchLo3_stem (j : Pass) (μ : Mode) (p : Parity) (q : Position 3)
    {t : PhysicalTile 3 String} (ht : TileStem t) :
    TileStem (Tile.Construction.Passes.Tdm.North.patchLo3 j μ p q t) := by
  unfold Tile.Construction.Passes.Tdm.North.patchLo3
  np_tile_tac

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
    tile2_stem (bridgeLab_ok _ _ _ _ _ _) (bridgeLab_ok _ _ _ _ _ _)
  have hb1 : TileStem (Tile.Construction.Passes.Tdm.North.bridge1 j μ p b).2 :=
    tile2_stem (bridgeLab_ok _ _ _ _ _ _) (bridgeLab_ok _ _ _ _ _ _)
  split_ifs <;>
    repeat (with_reducible first
      | exact MovesStem.nil
      | exact hb0
      | exact hb1
      | apply MovesStem.cons
      | (apply hp; np_tile_tac))

theorem outerBaseMoves_stem (j : Pass) (μ : Mode) (p : Parity) (b : Bool) :
    MovesStem (Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves j μ p b) := by
  unfold Tile.Construction.Passes.Tdm.StationShear.outerBaseMoves
  refine MovesStem.map _ _ fun ⟨q, t⟩ ha => ?_
  have ht : TileStem t := nativeStation_stem j μ p b (q, t) ha
  simp only [Tile.Construction.Passes.Tdm.StationShear.outerBaseMove]
  np_tile_tac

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
  exact liftTile_stem _ (fun g => mode_ok _ _) _

theorem fork_stem (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.ForkFamily.forkFamily.stock) : TileStem t := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change TileStem (Tile.Construction.Passes.Tdm.ForkFamily.forkTile i.1 i.2.1 i.2.2)
  unfold Tile.Construction.Passes.Tdm.ForkFamily.forkTile
  apply tile3_stem
  · exact mode_ok _ _
  · exact lo_ok _ _ _ _
  · exact resetStartFork_ok _ _ _

/-! ## Sheared keyed return route -/

/-- Discharge a keyed route label. -/
macro "np_route_lab" : tactic =>
  `(tactic| with_reducible first
    | exact resetStart_ok _ _ _
    | exact nextLaunch_ok _ _ _
    | exact shearSpelling_ok _ _
    | exact tailEdge_ok _ _ _ _
    | exact tailFork_ok _ _ _
    | exact lowerStart_ok _ _ _ _
    | exact lowerEdge_ok _ _ _ _ _
    | exact westIn_ok _ _ _
    | exact westEdge_ok _ _ _ _
    | exact westArrive_ok _ _ _
    | exact upperStart_ok _ _ _
    | exact headEdge_ok _ _ _ _)

theorem role_stem (j : Pass) (μ : Mode) (p : Parity)
    (r : Tile.Construction.Passes.Tdm.RouteFamily.Role) :
    TileStem (Tile.Construction.Passes.Tdm.RouteFamily.roleTile j μ p r) := by
  cases r with
  | tail i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.tailTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; np_route_lab | np_route_lab
  | tailFork =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.tailForkTile] at h
      split_ifs at h <;> cases h <;> np_route_lab
  | lowerFirst i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; np_route_lab | np_route_lab
  | lowerMiddle i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.lowerTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; np_route_lab | np_route_lab
  | west i =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.westTile] at h
      split_ifs at h <;> cases h <;> np_route_lab
  | middleFork =>
      intro e l h
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
        Tile.Construction.Passes.Tdm.RouteFamily.middleForkTile] at h
      split_ifs at h <;> cases h <;> np_route_lab
  | head i =>
      simp only [Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
          Tile.Construction.Passes.Tdm.RouteFamily.headTile]
      with_reducible apply serialTile_stem
      all_goals first | intro; np_route_lab | np_route_lab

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
      | exact shearSpelling_ok _ _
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

end TdmHard

open TdmHard in
theorem tdm_source_exclusion_aux :
    Tile.Construction.Passes.Tdm.PassFamily.componentFamily.FaceLabelsIn
      (fun _ ℓ => OK ℓ) := by
  intro i e l h
  have hs : Tile.Construction.Passes.Tdm.PassFamily.componentFamily.gen i ∈
      Tile.Construction.Passes.Tdm.PassFamily.componentFamily.stock :=
          Tile.Construction.Family.Family.mem_stock.mpr ⟨i, rfl⟩
  rw [Tile.Construction.Passes.Tdm.PassFamily.component_stock] at hs
  simp only [Finset.mem_union] at hs
  rcases hs with ((hs | hg) | hf) | hr
  · exact station_stem _ hs e l h
  · exact guide_stem _ hg e l h
  · exact fork_stem _ hf e l h
  · exact route_stem _ hr e l h

end FTdm

/-- **TDM source exclusion.** Every face label of every tile of the TDM component meets the
combined PROBE/reset/CHAIN source grammar `SourceOK heads`. -/
theorem tdm_source_exclusion :
    Tile.Construction.Passes.Tdm.PassFamily.componentFamily.FaceLabelsIn
      (fun _ s => Tile.Construction.Family.ProbeTailFSourceExclusion.SourceOK
          Tile.Construction.Family.ProbeTailFCombinedTransport.heads s) :=
  FTdm.tdm_source_exclusion_aux

end Tile.Construction.Family.FProbe

#print axioms Tile.Construction.Family.FProbe.tdm_source_exclusion
