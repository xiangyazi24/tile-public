/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayDepositQ6Foreign
public import Tile.Section4.U4.DelayDepositCatalogForeign
public import Tile.Section4.U4.DelayStructuralTrvStationExclusion
public import Tile.Section4.U4.DelayStructuralTrvRouteExclusion
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Tile.Section4.Round3.PassDriverReturnGenerated
import all Tile.Section4.U4.FamilyOriginEProbeData
import all Tile.Section4.U4.FupSpellingData
import all Init.Prelude
import all Init.Data.Repr
import all Init.Core
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter.Basic
import all Init.Data.String.Iter.Intercalate
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.Pattern.String
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice
import all Mathlib.Data.Finset.Dedup
import all Mathlib.Data.Finset.Insert
import all Init.Data.List.Attach
import all Mathlib.Data.Multiset.AddSub
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.UInt.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.List.Basic
import all Mathlib.Data.Multiset.Filter
import all Init.Data.Zero
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Data.Multiset.Range
import all Init.WF
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Prod
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Init.Data.Cast
import all Mathlib.Data.SProd
import all Mathlib.Data.Finset.Union
import all Init.Data.ByteArray.Bootstrap
import all Mathlib.Logic.Function.Defs
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.Finset.Range
import all Mathlib.Data.Multiset.MapFold
import all Init.Data.List.Sublist
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Init.Data.BitVec.Basic
import all Mathlib.Data.Fintype.Sum
import all Mathlib.Data.Set.Defs
import all Mathlib.Data.Finset.Empty
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Init.Data.List.FinRange
import all Mathlib.Data.FunLike.Equiv
import all Init.PropLemmas
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.Int.Basic
import all Init.Data.List.OfFn
import all Init.Data.UInt.BasicAux
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Finset.Filter
import all Mathlib.Algebra.Order.Group.Multiset
import all Init.Data.Sum.Basic
import all Mathlib.Data.Multiset.Sum
import all Mathlib.Data.Finset.Sum
import all Mathlib.Data.Fintype.Defs
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Init.Util
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.List.Monad
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Init.GetElem
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Data.FunLike.Basic

@[expose] public section


/-! The actual TRAVEL initial-LU receiver of a DELAY gate. Identification
uses equality of complete physical LU values, not inversion of state ordinals. -/
set_option autoImplicit false
namespace Tile.Section4.U4.DelayDepositTravelBoundary
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.DelayStructuralControl
open DelayDepositP5Boundary DelayDepositCatalogForeign

attribute [local irreducible] TravelTrvR5Control.row TravelTrvR5Control.stateName
  TravelTrvR5Control.sourceStateName TravelTrvR5Control.written TravelTrvR5Control.step
  TravelTrvR5Spelling.sourceStateName TravelTrvR5Spelling.transitionTuple

def travelMode : Mode → TravelTrvR5Key.Mode | .D => .D | .T => .T

def initialLU (μ : Mode) (p : DelayStructuralControl.Parity) : PhysicalTile 3 String :=
  TravelTrvR5Reader.readerTile p (TravelTrvR5Control.initial (travelMode μ)) false .lu

def renderedLU (r : Fin 4) (μ : Mode) (p : DelayStructuralControl.Parity) : PhysicalTile 3 String :=
  FrozenFrames.tile r (initialLU μ p)

def trvComponent (j : Fin 4) : Family String :=
  (FamilyF0FourStructural.trvTagged.frame (FrameAction.standard String) j).lift
    FamilyF0TaggedCore.render

def loPayload (p : DelayStructuralControl.Parity) (s : TravelTrvR5Control.State) : String :=
  TravelTrvR5Spelling.paritySpell p ++ "," ++ TravelTrvR5Spelling.sourceStateName p s

theorem lo3_formula (p : DelayStructuralControl.Parity) (s : TravelTrvR5Control.State) :
    TravelTrvR5Spelling.northPortSpell (.lo p s 3) =
      "c43-r1-north[north17[base,lo[" ++ loPayload p s ++ ",3]]]" := by
  dsimp only [TravelTrvR5Spelling.northPortSpell,TravelTrvR5Spelling.northBase,loPayload]
  rw [show "c43-r1-north[north17[base,lo[" =
    "c43-r1-north[north17[base," ++ "lo[" by decide]
  rw [show ",3]]]" = "," ++ "3" ++ "]" ++ "]]" by decide]
  rw [show toString (3 : Nat) = "3" by decide]
  simp only [String.append_assoc]

theorem ln0_formula (p : DelayStructuralControl.Parity) (s : TravelTrvR5Control.State) :
    TravelTrvR5Spelling.northPortSpell (.ln p s 0) =
      "c43-r1-north[north17[base,ln[" ++ loPayload p s ++ ",0]]]" := by
  dsimp only [TravelTrvR5Spelling.northPortSpell,TravelTrvR5Spelling.northBase,loPayload]
  rw [show "c43-r1-north[north17[base,ln[" =
    "c43-r1-north[north17[base," ++ "ln[" by decide]
  rw [show ",0]]]" = "," ++ "0" ++ "]" ++ "]]" by decide]
  rw [show toString ((0 : Fin 2).val) = "0" by decide]
  simp only [String.append_assoc]

theorem lu_eq_of_lo3_eq (p q : DelayStructuralControl.Parity) (s t : TravelTrvR5Control.State) (b c : Bool)
    (h : TravelTrvR5Spelling.northPortSpell (.lo p s 3) =
      TravelTrvR5Spelling.northPortSpell (.lo q t 3)) :
    TravelTrvR5Reader.readerTile p s b .lu = TravelTrvR5Reader.readerTile q t c .lu := by
  have hp : loPayload p s = loPayload q t := by
    rw [lo3_formula,lo3_formula] at h
    exact (String.append_right_inj "c43-r1-north[north17[base,lo[").mp
      ((String.append_left_inj ",3]]]").mp h)
  have hn : TravelTrvR5Spelling.northPortSpell (.ln p s 0) =
      TravelTrvR5Spelling.northPortSpell (.ln q t 0) := by
    rw [ln0_formula,ln0_formula,hp]
  funext e
  simp only [TravelTrvR5Reader.readerTile]
  split_ifs <;> first | exact congrArg some h | exact congrArg some hn | rfl

theorem initial_lo3 (μ : Mode) (p : DelayStructuralControl.Parity) :
    TravelTrvR5Spelling.northPortSpell
      (.lo p (TravelTrvR5Control.initial (travelMode μ)) 3) =
      FamilyF0DelayTagged.gateBase μ p := by
  have hc : TravelTrvR5Control.sourceStateName (TravelTrvR5Control.initial (travelMode μ)) =
      "TRV.H" ++ DelayStructuralWestSpelling.modeSpell μ := by
    cases μ with
    | D =>
      rw [travelMode,TravelTrvR5Control.sourceStateName,
        TravelTrvR5Control.stateName_initial_D,TravelTrvR5Control.renderStateName]
      rfl
    | T =>
      rw [travelMode,TravelTrvR5Control.sourceStateName,
        TravelTrvR5Control.stateName_initial_T,TravelTrvR5Control.renderStateName]
      rfl
  have hp : TravelTrvR5Spelling.paritySpell p = DelayStructuralWestSpelling.paritySpell p := by
    cases p <;> rfl
  rw [lo3_formula]
  unfold loPayload TravelTrvR5Spelling.sourceStateName FamilyF0DelayTagged.gateBase
  rw [hc,hp]
  rw [show ":kTRV.H" = ":k" ++ "TRV.H" by decide]
  simp only [String.append_assoc]

theorem initialLU_face (μ : Mode) (p : DelayStructuralControl.Parity) :
    initialLU μ p zm = some (FamilyF0DelayTagged.gateBase μ p) := by
  simpa only [initialLU,TravelTrvR5Reader.readerTile,ite_true] using congrArg some (initial_lo3 μ p)

theorem initialLU_mem (μ : Mode) (p : DelayStructuralControl.Parity) :
    initialLU μ p ∈ TravelTrvR5Family.trvFamily.stock := by
  apply (TravelTrvR5Family.mem_trvFamily_stock_iff (initialLU μ p)).mpr
  apply Or.inl
  apply (TravelTrvR5Station.mem_stationFamily_stock_iff (initialLU μ p)).mpr
  refine ⟨p,TravelTrvR5Control.initial (travelMode μ),false,
    TravelTrvR5Reader.readerPos false .lu,?_⟩
  have hr : (TravelTrvR5Reader.readerPos false .lu,initialLU μ p) ∈
      TravelTrvR5Reader.readerPiece p (TravelTrvR5Control.initial (travelMode μ)) false := by
    apply List.mem_map.mpr
    exact ⟨.lu,by simp,rfl⟩
  simp only [TravelTrvR5Station.stationPiece,TravelTrvR5Station.nativeStationPiece,List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl hr)))

theorem plain_frame_tile (j : Fin 4) (t : PhysicalTile 3 String) :
    GlueLift.liftTile FamilyF0TaggedCore.render
      ((FrameAction.standard String).rotateTile j
        (GlueLift.liftTile (FrameAction.tag0 String) t)) = FrozenFrames.tile j t := by
  rw [FrameAction.standard_rotateTile_tag0]
  funext e
  simp only [GlueLift.liftTile_apply,Option.map_map,FrozenFrames.tile_apply]
  congr 1
  funext s
  change FamilyF0DelayTagged.render (s,j) = FrozenFrames.label j s
  rw [render_eq_frame,frozen_eq_frame]

theorem component_stock (j : Fin 4) :
    (trvComponent j).stock = TravelTrvR5Family.trvFamily.stock.image (FrozenFrames.tile j) := by
  rw [trvComponent,Family.stock_lift,Family.stock_frame,FamilyF0FourStructural.trvTagged,
    FamilyF0TaggedCore.plainTagged,Family.stock_lift,Finset.image_image,Finset.image_image]
  apply Finset.image_congr
  intro t _
  exact plain_frame_tile j t

theorem renderedLU_mem (r : Fin 4) (μ : Mode) (p : DelayStructuralControl.Parity) :
    renderedLU r μ p ∈ (trvComponent r).stock := by
  rw [component_stock]
  exact Finset.mem_image.mpr ⟨initialLU μ p,initialLU_mem μ p,rfl⟩

theorem renderedLU_face (r : Fin 4) (μ : Mode) (p : DelayStructuralControl.Parity) :
    renderedLU r μ p zm =
      some (FamilyF0DelayTagged.render (FamilyF0DelayTagged.gateBase μ p,r)) := by
  change (initialLU μ p _).map (FrozenFrames.label r) = _
  have hz : (FrameAction.dirPerm (Tile.Section4.Round3.QT.rhoPow r.val)).symm zm = zm := by
    fin_cases r <;> rfl
  rw [hz,initialLU_face]
  simp only [Option.map_some]
  congr 1
  rw [frozen_eq_frame,render_eq_frame]


/-! Source-level receiving grammar. -/
open TravelTrvR5Spelling TravelTrvR5Reader TravelTrvR5Store
open TravelTrvR5Return TravelTrvR5Guide TravelTrvR5Station
open DelayDepositQ6Foreign

/-- A source label excludes every independently framed gate query. -/
def GateFree (s : String) : Prop := ∀ (k : Fin 4) (μ : Mode) (p : DelayStructuralControl.Parity) (r : Fin 4),
  SourceSpell.frame s k ≠ FamilyF0DelayTagged.render (FamilyF0DelayTagged.gateBase μ p,r)

/-- A literal separating prefix persists after the physical frame suffix. -/
theorem prefix_gate_free (s : String) (hs : PrefixHead s) : GateFree s := by
  intro k μ p r h
  have ha : Head (FrozenFrames.label k s) := Head.of_prefix (hs.append _)
  exact ha.ne_query (foreign_query_rendered μ p _
    (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) r) h

/-- Namespace characters other than n exclude the gate in every frame. -/
theorem namespace_gate_free (s : String) (c : Char)
    (hc : s.toList[7]? = some c) (hn : c ≠ 'n') : GateFree s := by
  intro k μ p r h
  exact gate_ne_namespace s c hc hn μ p r k h.symm

/-- Unframed exclusion follows by specializing both frames to zero. -/
theorem gate_free_base (s : String) (hs : GateFree s) (μ : Mode) (p : DelayStructuralControl.Parity) :
    s ≠ FamilyF0DelayTagged.gateBase μ p := by
  simpa only [SourceLabelGrammar.frame_zero,FamilyF0DelayTagged.render,
    Fin.val_zero,ite_true] using hs 0 μ p 0

/-- All north roles except LO have a literal role prefix distinct from LO. -/
def NonLo : NorthPort → Prop | .lo _ _ _ => False | _ => True

theorem north_nonlo_free (a : NorthPort) (ha : NonLo a) : GateFree (northPortSpell a) := by
  apply prefix_gate_free
  cases a with
  | lo _ _ _ => exact False.elim ha
  | _ =>
    dsimp only [northPortSpell,northBase]
    q6foreign_prefix_tac

theorem guide_free (p : DelayStructuralControl.Parity) (s : TravelTrvR5Control.State) (a : GuidePort) :
    GateFree (guidePortSpell p s a) := by
  apply prefix_gate_free
  cases a <;> dsimp only [guidePortSpell] <;> q6foreign_prefix_tac

/-- A zero-level LO port and a level-three gate have different final fields. -/
theorem lo0_ne_gate (p : DelayStructuralControl.Parity) (s : TravelTrvR5Control.State)
    (μ : Mode) (q : DelayStructuralControl.Parity) : northPortSpell (.lo p s 0) ≠
      FamilyF0DelayTagged.gateBase μ q := by
  intro h
  have hc := congrArg (fun a : String => a.toList.reverse.take 4) h
  dsimp only [northPortSpell,northBase,FamilyF0DelayTagged.gateBase] at hc
  simp [String.toList_append,List.reverse_append] at hc

/-- A tile whose downward face never receives a base gate. -/
def NoGateZm (t : PhysicalTile 3 String) : Prop :=
  ∀ μ p, t zm ≠ some (FamilyF0DelayTagged.gateBase μ p)

def NoGatePiece (xs : List (Position 3 × PhysicalTile 3 String)) : Prop :=
  ∀ m ∈ xs, NoGateZm m.2

@[simp] theorem noGate_nil : NoGatePiece [] := by simp [NoGatePiece]
@[simp] theorem noGate_cons (m) (xs) :
    NoGatePiece (m :: xs) ↔ NoGateZm m.2 ∧ NoGatePiece xs := by simp [NoGatePiece]
@[simp] theorem noGate_append (xs ys) :
    NoGatePiece (xs ++ ys) ↔ NoGatePiece xs ∧ NoGatePiece ys := by
  simp [NoGatePiece,or_imp,forall_and]
@[simp] theorem noGate_map {α : Type} (xs : List α)
    (f : α → Position 3 × PhysicalTile 3 String) :
    NoGatePiece (xs.map f) ↔ ∀ a ∈ xs, NoGateZm (f a).2 := by simp [NoGatePiece]
@[simp] theorem noGate_flatMap {α : Type} (xs : List α)
    (f : α → List (Position 3 × PhysicalTile 3 String)) :
    NoGatePiece (xs.flatMap f) ↔ ∀ a ∈ xs, NoGatePiece (f a) := by
  constructor
  · intro h a ha m hm
    exact h m (List.mem_flatMap.mpr ⟨a,ha,hm⟩)
  · intro h m hm
    obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hm
    exact h a ha m hm

/-- Two non-LO north ports cannot receive a gate on any direction. -/
theorem north_tile2_noGate (d₁ d₂ : Direction 3) (a b : NorthPort)
    (ha : NonLo a) (hb : NonLo b) :
    NoGateZm (tile2 d₁ (northPortSpell a) d₂ (northPortSpell b)) := by
  intro μ p h
  unfold tile2 at h
  split_ifs at h
  · exact gate_free_base _ (north_nonlo_free a ha) μ p (Option.some.inj h)
  · exact gate_free_base _ (north_nonlo_free b hb) μ p (Option.some.inj h)

/-- Every raw store role uses the store, north path, bridge or repair grammar. -/
theorem basic_store_noGate (p : DelayStructuralControl.Parity) (s : TravelTrvR5Control.State) (b : Bool) :
    NoGateZm (startTile p s b) ∧ NoGateZm (startSecondTile p s b) ∧
      NoGateZm (bridgeStartTile p s b) ∧ NoGateZm (northCornerTile p s b) := by
  simp only [startTile,startSecondTile,bridgeStartTile,northCornerTile]
  split_ifs <;> exact ⟨north_tile2_noGate _ _ _ _ trivial trivial,
    north_tile2_noGate _ _ _ _ trivial trivial,
    north_tile2_noGate _ _ _ _ trivial trivial,
    north_tile2_noGate _ _ _ _ trivial trivial⟩

theorem terminal_noGate (p : DelayStructuralControl.Parity) (s : TravelTrvR5Control.State) (b : Bool) :
    NoGatePiece (evenTerminal p s b) ∧ NoGatePiece (oddTerminal p s b) := by
  simp only [evenTerminal,oddTerminal,noGate_cons,noGate_nil,and_true]
  exact ⟨⟨north_tile2_noGate _ _ _ _ trivial trivial,
    north_tile2_noGate _ _ _ _ trivial trivial,north_tile2_noGate _ _ _ _ trivial trivial,
    north_tile2_noGate _ _ _ _ trivial trivial,north_tile2_noGate _ _ _ _ trivial trivial⟩,
    ⟨north_tile2_noGate _ _ _ _ trivial trivial,north_tile2_noGate _ _ _ _ trivial trivial,
    north_tile2_noGate _ _ _ _ trivial trivial,north_tile2_noGate _ _ _ _ trivial trivial,
    north_tile2_noGate _ _ _ _ trivial trivial,north_tile2_noGate _ _ _ _ trivial trivial⟩⟩

theorem raw_store_noGate (p : DelayStructuralControl.Parity) (s : TravelTrvR5Control.State) (b : Bool) :
    NoGatePiece (rawStorePiece p s b) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := basic_store_noGate p s b
  obtain ⟨he,ho⟩ := terminal_noGate p s b
  unfold rawStorePiece
  split_ifs <;> simp only [noGate_append,noGate_cons,noGate_nil,noGate_map,and_true]
  all_goals
    repeat' constructor
    all_goals first | assumption |
      (intro i _; exact north_tile2_noGate _ _ _ _ trivial trivial)

/-- The store shear changes only horizontal faces. -/
theorem changed_store_zm (p : DelayStructuralControl.Parity) (s : TravelTrvR5Control.State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) :
    changedStoreTile p s b q t zm = t zm := by
  simp [changedStoreTile,zm,yp,ym]

theorem native_store_noGate (p : DelayStructuralControl.Parity) (s : TravelTrvR5Control.State) (b : Bool) :
    NoGatePiece (nativeStorePiece p s b) := by
  unfold nativeStorePiece
  rw [noGate_flatMap]
  rintro ⟨q,t⟩ hm
  have ht : NoGateZm (changedStoreTile p s b q t) := by
    intro μ a
    rw [changed_store_zm]
    exact raw_store_noGate p s b _ hm μ a
  dsimp only
  split_ifs <;> simp only [noGate_cons,noGate_nil,and_true]
  · exact ⟨north_tile2_noGate _ _ _ _ trivial trivial,ht⟩
  · exact ht

/-- The only LO value emitted by the ordinary return path has level zero. -/
theorem return_noGate (p : DelayStructuralControl.Parity) (s : TravelTrvR5Control.State) (b : Bool)
    (i : Fin (returnPoints p (TravelTrvR5Control.written s b)).length) :
    NoGateZm (returnTile p s b i) := by
  intro μ q h
  simp only [returnTile] at h
  split_ifs at h
  · exact gate_free_base _
      (north_nonlo_free (.returnPath (transitionOf p s b) i.val) trivial) μ q (Option.some.inj h)
  · exact gate_free_base _
      (north_nonlo_free (.returnPath (transitionOf p s b) (i.val+1)) trivial) μ q (Option.some.inj h)
  · exact lo0_ne_gate _ _ μ q (Option.some.inj h)

theorem changed_return_zm (p : DelayStructuralControl.Parity) (s : TravelTrvR5Control.State) (b : Bool)
    (i : Fin (returnPoints p (TravelTrvR5Control.written s b)).length) :
    changedReturnTile p s b i zm = returnTile p s b i zm := by
  simp [changedReturnTile,zm,ym,yp]

theorem native_return_path_noGate (p : DelayStructuralControl.Parity) (s : TravelTrvR5Control.State) (b : Bool) :
    NoGatePiece (nativeReturnPath p s b) := by
  unfold nativeReturnPath
  rw [noGate_flatMap]
  intro i _
  have ht : NoGateZm (changedReturnTile p s b i) := by
    intro μ q
    rw [changed_return_zm]
    exact return_noGate p s b i μ q
  split_ifs <;> simp only [noGate_cons,noGate_nil,and_true]
  · exact ⟨ht,north_tile2_noGate _ _ _ _ trivial trivial⟩
  · exact ht

/-- Raw LO tails have horizontal input and upward output, hence no lower face. -/
theorem lo_tail_blank (p : DelayStructuralControl.Parity) (s : TravelTrvR5Control.State) (b : Bool) :
    (∀ m ∈ evenLoTail p s b, m.2 zm = none) ∧
    (∀ m ∈ oddLoTail p s b, m.2 zm = none) := by
  simp [evenLoTail,oddLoTail,tile2,zm,xm,xp,zp]

/-- The installed LO repair removes its upward launch and replaces a side
face, while keeping its blank lower face. -/
theorem changed_lo_zm (p : DelayStructuralControl.Parity) (s : TravelTrvR5Control.State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) : changedLoTile p s b q t zm = t zm := by
  simp [changedLoTile,zm,zp,xp]

theorem native_return_noGate (p : DelayStructuralControl.Parity) (s : TravelTrvR5Control.State) (b : Bool) :
    NoGatePiece (nativeReturnPiece p s b) := by
  rw [nativeReturnPiece,noGate_append]
  refine ⟨native_return_path_noGate p s b,?_⟩
  rw [noGate_map]
  rintro ⟨q,t⟩ hm
  intro μ a h
  dsimp only at h
  rw [changed_lo_zm] at h
  have hb : t zm = none := by
    split_ifs at hm
    · exact (lo_tail_blank p s b).2 _ hm
    · exact (lo_tail_blank p s b).1 _ hm
  rw [hb] at h
  contradiction

theorem guide_noGate (p : DelayStructuralControl.Parity) (s : TravelTrvR5Control.State) (i : Fin 63) :
    NoGateZm (guideTile p s i) := by
  intro μ q h
  simp only [guideTile] at h
  split_ifs at h <;> simp only [Option.some.injEq,reduceCtorEq] at h
  all_goals exact gate_free_base _ (guide_free _ _ _) μ q h

/-- The station fork emits LO3 upward, never on its lower face. -/
theorem fork_zm_blank (p : DelayStructuralControl.Parity) (s : TravelTrvR5Control.State) (b : Bool) :
    forkTile p s b zm = none := by simp [forkTile,zm,xm,zp,yp]

/-- Among the reader roles, only LU can receive the base gate. Its entire
physical value is determined by that LO3 equality. -/
theorem reader_gate_eq (q : DelayStructuralControl.Parity) (s : TravelTrvR5Control.State) (b : Bool)
    (role : TravelTrvR5Reader.Role) (μ : Mode) (p : DelayStructuralControl.Parity)
    (h : readerTile q s b role zm = some (FamilyF0DelayTagged.gateBase μ p)) :
    readerTile q s b role = initialLU μ p := by
  cases role
  case lu =>
    have hl : northPortSpell (.lo q s 3) = FamilyF0DelayTagged.gateBase μ p := by
      simpa [readerTile] using h
    exact lu_eq_of_lo3_eq q p s (TravelTrvR5Control.initial (travelMode μ)) b false
      (hl.trans (initial_lo3 μ p).symm)
  case pb =>
    have hl : northPortSpell (.bi q s) = FamilyF0DelayTagged.gateBase μ p := by
      simpa [readerTile,zm,xm] using h
    exact False.elim (gate_free_base _ (north_nonlo_free (.bi q s) trivial) μ p hl)
  all_goals cases b <;> simp [readerTile,zm,xm,xp,ym,yp,zp] at h

/-- The actual station list has no other downward gate receiver. -/
theorem station_gate_eq (q : DelayStructuralControl.Parity) (s : TravelTrvR5Control.State) (b : Bool)
    (m : Position 3 × PhysicalTile 3 String) (hm : m ∈ stationPiece q s b)
    (μ : Mode) (p : DelayStructuralControl.Parity) (hf : m.2 zm = some (FamilyF0DelayTagged.gateBase μ p)) :
    m.2 = initialLU μ p := by
  simp only [stationPiece,nativeStationPiece,List.mem_append] at hm
  rcases hm with (((hm | hm) | hm) | hm) | hm
  · obtain ⟨role,_,rfl⟩ := List.mem_map.mp hm
    exact reader_gate_eq q s b role μ p hf
  · exact False.elim (native_store_noGate q s b _ hm μ p hf)
  · exact False.elim (native_return_noGate q s b _ hm μ p hf)
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    exact False.elim (guide_noGate q (TravelTrvR5Control.step s b) i μ p hf)
  · simp only [List.mem_singleton] at hm
    subst m
    dsimp only at hf
    rw [fork_zm_blank] at hf
    contradiction

/-! Keyed routes: private ports have the edge/reset namespace, while
terminal launches occur only on the upward face. -/

open TravelTrvR5Route

theorem route_label_free (key : TravelTrvR5Key.Key) (family : String)
    (fields : List String) (c : Char)
    (hc : ("c43-r1-" ++ family).toList[7]? = some c) (hn : c ≠ 'n') :
    GateFree (routeLabel key family fields) := by
  apply namespace_gate_free _ c ?_ hn
  unfold routeLabel keyed
  repeat (first | exact hc | apply char_append)

theorem route_reset_free (p : DelayStructuralControl.Parity) (key : TravelTrvR5Key.Key) :
    GateFree (TravelTrvR5Route.resetStart p key) := by
  apply namespace_gate_free _ 'r' ?_ (by decide)
  dsimp only [TravelTrvR5Route.resetStart]
  simp only [String.append_assoc]
  apply char_append
  exact (by decide : ("c43-r1-reset-start[" : String).toList[7]? = some 'r')

/-- A framed route tile has no downward gate receiver. -/
def FrameNoGateZm (t : PhysicalTile 3 String) : Prop :=
  ∀ (k : Fin 4) (μ : Mode) (p : DelayStructuralControl.Parity) (r : Fin 4),
    (t zm).map (FrozenFrames.label k) ≠
      some (FamilyF0DelayTagged.render (FamilyF0DelayTagged.gateBase μ p,r))

def FrameNoGatePiece (xs : List (Position 3 × PhysicalTile 3 String)) : Prop :=
  ∀ m ∈ xs, FrameNoGateZm m.2

@[simp] theorem frameNoGate_append (xs ys) :
    FrameNoGatePiece (xs ++ ys) ↔ FrameNoGatePiece xs ∧ FrameNoGatePiece ys := by
  simp [FrameNoGatePiece,or_imp,forall_and]

/-- A serial match of the framed query must be its final port. The source
constructor keeps the final direction, which is never downward here. -/
theorem serial_noGate (xs : List TravelTrvR5Route.Pt)
    (producer : TravelTrvR5Route.Pt) (incoming : String) (edge : Nat → String)
    (d : Direction 3) (out : String)
    (hin : GateFree incoming) (hedge : ∀ n, GateFree (edge n)) (hd : d ≠ zm) :
    FrameNoGatePiece (serialPiece xs producer incoming edge (some (d,out))) := by
  intro m hm k μ p r h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
  obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp h
  have hin' : a ≠ incoming := by
    intro heq
    subst a
    exact hin k μ p r he
  have hedge' : ∀ n, a ≠ edge n := by
    intro n heq
    subst a
    exact hedge n k μ p r he
  have hf := (DelayStructuralTrvRouteExclusion.serial_final_of_face xs producer incoming
    edge (some (d,out)) i zm a hin' hedge' ha).2
  exact hd (Prod.mk.inj (Option.some.inj hf)).1

theorem tail_route_noGate (p : DelayStructuralControl.Parity) (key : TravelTrvR5Key.Key) (x : Int) :
    FrameNoGatePiece (tailPiece p key x) := by
  apply serial_noGate
  · exact route_reset_free p key
  · intro n
    exact route_label_free key "edge" _ 'e' (by decide) (by decide)
  · decide

theorem lower_route_noGate (p : DelayStructuralControl.Parity) (key : TravelTrvR5Key.Key)
    (first : Bool) (x : Int) : FrameNoGatePiece (lowerPiece p key first x) := by
  apply serial_noGate
  · exact route_label_free key "reset-lower" _ 'r' (by decide) (by decide)
  · intro n
    exact route_label_free key "edge" _ 'e' (by decide) (by decide)
  · decide

theorem head_route_noGate (p : DelayStructuralControl.Parity) (key : TravelTrvR5Key.Key) :
    FrameNoGatePiece (headPiece p key) := by
  apply serial_noGate
  · exact route_label_free key "reset-upper" _ 'r' (by decide) (by decide)
  · intro n
    exact route_label_free key "edge" _ 'e' (by decide) (by decide)
  · decide

/-- The two actual keyed forks expose only their private lower-start port
on zm. Their north launch is on zp. -/
theorem route_forks_noGate (p : DelayStructuralControl.Parity) (key : TravelTrvR5Key.Key) :
    FrameNoGateZm (tailForkTile p key) ∧ FrameNoGateZm (middleForkTile p key) := by
  constructor <;> intro k μ q r h
  · have he : FrozenFrames.label k (lowerStart p key true) =
        FamilyF0DelayTagged.render (FamilyF0DelayTagged.gateBase μ q,r) := by
      simpa [tailForkTile,zm,xp,zp] using h
    exact route_label_free key "reset-lower" _ 'r' (by decide) (by decide) k μ q r he
  · have he : FrozenFrames.label k (lowerStart p key false) =
        FamilyF0DelayTagged.render (FamilyF0DelayTagged.gateBase μ q,r) := by
      simpa [middleForkTile,zm,xp,zp] using h
    exact route_label_free key "reset-lower" _ 'r' (by decide) (by decide) k μ q r he

theorem west_route_noGate (p : DelayStructuralControl.Parity) (key : TravelTrvR5Key.Key) (x : Int) :
    FrameNoGatePiece (westPiece p key x) := by
  intro m hm k μ q r h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
  simp [westTile,zm,xp,xm] at h

/-- The entire actual keyed-route list has no downward receiver, for every
source/query frame. No key-specific terminal launch is excluded by spelling. -/
theorem route_piece_noGate (p : DelayStructuralControl.Parity) (key : TravelTrvR5Key.Key) (n : Fin 5) :
    FrameNoGatePiece (routePiece p key n) := by
  unfold routePiece
  simp only [frameNoGate_append]
  refine ⟨⟨⟨tail_route_noGate p key _,?_⟩,?_⟩,head_route_noGate p key⟩
  · intro m hm
    simp only [List.mem_singleton] at hm
    subst m
    exact (route_forks_noGate p key).1
  · intro m hm
    obtain ⟨i,_,hm⟩ := List.mem_flatMap.mp hm
    have hs : FrameNoGatePiece (segmentPiece p key (decide (i+1=n.val+1)) (i+1)) := by
      unfold segmentPiece
      simp only [frameNoGate_append]
      refine ⟨⟨lower_route_noGate p key _ _,west_route_noGate p key _⟩,?_⟩
      intro m hm
      simp only [List.mem_singleton] at hm
      subst m
      exact (route_forks_noGate p key).2
    exact hs m hm

/-- A source family member is a concrete occurrence of its constructed route. -/
theorem route_member_noGate (t : PhysicalTile 3 String)
    (ht : t ∈ TravelTrvR5Route.routeFamily.stock) : FrameNoGateZm t := by
  obtain ⟨i,rfl⟩ := Family.mem_stock.mp ht
  exact route_piece_noGate i.1.1 i.1.2.1 i.1.2.2 _ (List.getElem_mem i.2.isLt)

/-- Both source LO3 and the queried gate end with the literal source closing
bracket, so their normalized outer frame is determined before base parsing. -/
theorem gate_closed (μ : Mode) (p : DelayStructuralControl.Parity) :
    SourceLabelGrammar.Closed (FamilyF0DelayTagged.gateBase μ p) := by
  unfold FamilyF0DelayTagged.gateBase SourceLabelGrammar.Closed
  exact SourceLabelGrammar.lastChar_append _ (by decide)

theorem zm_frame (k : Fin 4) :
    (FrameAction.dirPerm (Tile.Section4.Round3.QT.rhoPow k.val)).symm zm = zm := by
  fin_cases k <;> rfl

/-- Complete reverse classification of the actual framed TRAVEL stock.
Matching serialized LO3 determines its whole LU tile, including the LN0 face. -/
theorem component_receiver (k r : Fin 4) (μ : Mode) (p : DelayStructuralControl.Parity)
    (t : PhysicalTile 3 String) (ht : t ∈ (trvComponent k).stock)
    (hf : t zm = some (FamilyF0DelayTagged.render (FamilyF0DelayTagged.gateBase μ p,r))) :
    k = r ∧ t = renderedLU r μ p := by
  rw [component_stock] at ht
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
  rw [FrozenFrames.tile_apply,zm_frame] at hf
  rcases TravelTrvR5Family.mem_trvFamily_stock_iff u |>.mp hu with hs | hr
  · obtain ⟨q,s,b,pos,hm⟩ := TravelTrvR5Station.mem_stationFamily_stock_iff u |>.mp hs
    obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp hf
    obtain ⟨pre,hpre⟩ := DelayStructuralTrvStationExclusion.station_face_closed
      q s b pos u hm zm a ha
    have hclosed : SourceLabelGrammar.Closed a := by
      rw [hpre]
      simp [SourceLabelGrammar.Closed,SourceLabelGrammar.lastChar,String.toList_append]
    have hfr : SourceSpell.frame a k =
        SourceSpell.frame (FamilyF0DelayTagged.gateBase μ p) r := by
      simpa only [frozen_eq_frame,render_eq_frame] using he
    obtain ⟨hkr,heq⟩ := SourceLabelGrammar.frame_eq_of_unframed
      hclosed.unframed (gate_closed μ p).unframed hfr
    subst r
    rw [heq] at ha
    have hut : u = initialLU μ p := station_gate_eq q s b (pos,u) hm μ p ha
    exact ⟨rfl,congrArg (FrozenFrames.tile k) hut⟩
  · exact False.elim (route_member_noGate u hr k μ p r hf)

/-- Exact cross-frame receiver fibre: the actual initial LU when the
normalized component and query frames agree, and an empty fibre otherwise. -/
theorem trv_gate_fibre (k r : Fin 4) (μ : Mode) (p : DelayStructuralControl.Parity) :
    (trvComponent k).fibre zm
      (some (FamilyF0DelayTagged.render (FamilyF0DelayTagged.gateBase μ p,r))) =
    if k = r then {renderedLU r μ p} else ∅ := by
  ext t
  rw [Family.mem_fibre]
  by_cases hkr : k = r
  · rw [if_pos hkr,Finset.mem_singleton]
    subst k
    constructor
    · rintro ⟨ht,hf⟩
      exact (component_receiver r r μ p t ht hf).2
    · intro he
      subst t
      exact ⟨renderedLU_mem r μ p,renderedLU_face r μ p⟩
  · rw [if_neg hkr]
    constructor
    · rintro ⟨ht,hf⟩
      exact False.elim (hkr (component_receiver k r μ p t ht hf).1)
    · intro h
      exact False.elim (Finset.notMem_empty _ h)

/-- Every north constructor has the n namespace at its seventh character. -/
theorem north_namespace (a : NorthPort) : (northPortSpell a).toList[7]? = some 'n' := by
  cases a <;> dsimp only [northPortSpell,northBase]
  all_goals simp only [String.append_assoc]
  all_goals apply char_append
  all_goals first
    | exact (by decide : ("c43-r1-north[north17[base," : String).toList[7]? = some 'n')
    | exact (by decide : ("c43-r1-north[north17[bridge," : String).toList[7]? = some 'n')

/-- North and dlyx have distinct literal namespaces after all frame suffixes. -/
theorem north_no_dlyx (a : NorthPort) (k r : Fin 4) (ν : Mode) (q : DelayStructuralControl.Parity)
    (ph : Nat) (bit first final : Bool) (n : Nat) :
    FrozenFrames.label k (northPortSpell a) ≠ FamilyF0DelayTagged.render
      (DelayStructuralSpelling.routeSpell ν q (.deposit ph bit first final) (.excursionEdge n),r) := by
  intro h
  have hsource := frame_char (northPortSpell a) k 7 'n' (north_namespace a)
  have hquery : (DelayStructuralSpelling.routeSpell ν q
      (.deposit ph bit first final) (.excursionEdge n)).toList[7]? = some 'e' := by
    dsimp only [DelayStructuralSpelling.routeSpell,DelayStructuralSpelling.routePortSpell]
    simp only [String.append_assoc]
    apply char_append
    exact (by decide : ("c43-r1-edge[dlyx," : String).toList[7]? = some 'e')
  have hquery := frame_char _ r 7 'e' hquery
  rw [frozen_eq_frame,render_eq_frame] at h
  rw [h,hquery] at hsource
  contradiction

/-- The actual LU's two north faces remain outside every dlyx query after
independently chosen source and query frames. -/
theorem renderedLU_no_dlyx (k : Fin 4) (μ : Mode) (p : DelayStructuralControl.Parity) (e : Direction 3)
    (r : Fin 4) (ν : Mode) (q : DelayStructuralControl.Parity) (ph : Nat) (bit first final : Bool) (n : Nat) :
    renderedLU k μ p e ≠ some (FamilyF0DelayTagged.render
      (DelayStructuralSpelling.routeSpell ν q (.deposit ph bit first final) (.excursionEdge n),r)) := by
  intro h
  change ((initialLU μ p) _).map (FrozenFrames.label k) = _ at h
  simp only [initialLU,TravelTrvR5Reader.readerTile] at h
  split_ifs at h <;> simp only [Option.map_some,Option.map_none,Option.some.injEq,reduceCtorEq] at h
  all_goals exact north_no_dlyx _ k r ν q ph bit first final n h

#check @trv_gate_fibre
#check @component_receiver
#check @renderedLU_no_dlyx
#print axioms travelMode
#print axioms initialLU
#print axioms renderedLU
#print axioms trvComponent
#print axioms loPayload
#print axioms lo3_formula
#print axioms ln0_formula
#print axioms lu_eq_of_lo3_eq
#print axioms initial_lo3
#print axioms initialLU_face
#print axioms initialLU_mem
#print axioms plain_frame_tile
#print axioms component_stock
#print axioms renderedLU_mem
#print axioms renderedLU_face
#print axioms GateFree
#print axioms prefix_gate_free
#print axioms namespace_gate_free
#print axioms gate_free_base
#print axioms NonLo
#print axioms north_nonlo_free
#print axioms guide_free
#print axioms lo0_ne_gate
#print axioms NoGateZm
#print axioms NoGatePiece
#print axioms north_tile2_noGate
#print axioms basic_store_noGate
#print axioms terminal_noGate
#print axioms raw_store_noGate
#print axioms changed_store_zm
#print axioms native_store_noGate
#print axioms return_noGate
#print axioms changed_return_zm
#print axioms native_return_path_noGate
#print axioms lo_tail_blank
#print axioms changed_lo_zm
#print axioms native_return_noGate
#print axioms guide_noGate
#print axioms fork_zm_blank
#print axioms reader_gate_eq
#print axioms station_gate_eq
#print axioms route_label_free
#print axioms route_reset_free
#print axioms FrameNoGateZm
#print axioms FrameNoGatePiece
#print axioms serial_noGate
#print axioms tail_route_noGate
#print axioms lower_route_noGate
#print axioms head_route_noGate
#print axioms route_forks_noGate
#print axioms west_route_noGate
#print axioms route_piece_noGate
#print axioms route_member_noGate
#print axioms gate_closed
#print axioms zm_frame
#print axioms component_receiver
#print axioms trv_gate_fibre
#print axioms north_namespace
#print axioms north_no_dlyx
#print axioms renderedLU_no_dlyx
end Tile.Section4.U4.DelayDepositTravelBoundary
