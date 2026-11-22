/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.DepositRepairGeometry
public import Tile.Construction.Passes.Delay.DepositRepairLabels
public import Tile.Construction.Passes.Delay.SerialClassifier
public import Tile.Construction.Passes.Delay.RouteFacts

@[expose] public section


/-! The global physical replacement of the deposit prefix. Old families
are restricted by complete six-face equality, so aliases in other catalog
families cannot reintroduce a deleted type. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.DepositRepairStock
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Fan.StructuralGuide (Pt toward polyline axisSegment)
open Tile.Construction.Passes.Delay.PrefixGeometry (polyline_cleanCorners)

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

/-- Every parameter is an actual deposit key of a valid source control. -/
abbrev Params := Mode × Parity × Tile.Construction.Passes.Delay.DepositRepairGeometry.DepositState

def key (a : Params) : DKey := keyOf a.2.2.val

theorem key_deposit (a : Params) : ∃ ph bit first final,
    key a = .deposit ph bit first final := a.2.2.property

def oldPoints (a : Params) : List Pt :=
  Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints 31 0 (key a)

def newPoints (a : Params) : List Pt :=
  match key a with
  | .deposit ph bit first final => Tile.Construction.Passes.Delay.DepositRepairGeometry.points ph
                                      bit first final
  | _ => []

def fields (a : Params) (n : Nat) : Tile.Construction.Passes.Delay.DepositRepairLabels.Fields :=
  match key a with
  | .deposit ph bit first final => ⟨a.1,a.2.1,ph,bit,first,final,n⟩
  | _ => ⟨a.1,a.2.1,0,false,false,false,n⟩

def freshTag (a : Params) (n : Nat) : String × Fin 4 :=
  (Tile.Construction.Passes.Delay.DepositRepairLabels.freshBase (fields a n),0)

/-- The installed normalized direction and label action, followed once by
the physical String renderer. -/
def renderTile (j : Fin 4) (t : PhysicalTile 3 (String × Fin 4)) :
    PhysicalTile 3 String :=
  GlueLift.liftTile Tile.Construction.Family.F0DelayTagged.render
      ((Tile.Construction.Family.FrameAction.standard String).rotateTile j t)

def oldTile (a : Params) (j : Fin 4) (i : Fin (oldPoints a).length) :
    PhysicalTile 3 String :=
  renderTile j (GlueLift.liftTile Tile.Construction.Family.F0DelayTagged.taggedSpell
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile a.1 a.2.1 (key a) 31 0 i))

/-- The source serial rule generalized to the normalized old/fresh alphabet. -/
def serialPort {α : Type} (inputFace : Direction 3) (input : α)
    (output : Option (Direction 3 × α)) : PhysicalTile 3 α :=
  fun e => if e = inputFace then some input else
    match output with
    | none => none
    | some (d,g) => if e = d then some g else none

def newInputFace (a : Params) (i : Fin (newPoints a).length) : Direction 3 :=
  toward (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point (newPoints a) i)
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior (newPoints a)
        Tile.Construction.Passes.Delay.DepositRepairGeometry.producer i)

def newInput (a : Params) (i : Fin (newPoints a).length) : String × Fin 4 :=
  if i.val = 0 then Tile.Construction.Family.F0DelayTagged.taggedSpell
                      (.resetStart a.1 a.2.1 (.live (key a)))
  else freshTag a (i.val-1)

def newOutput (a : Params) (i : Fin (newPoints a).length) :
    Option (Direction 3 × (String × Fin 4)) :=
  if h : i.val+1 < (newPoints a).length then
    some (toward (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point (newPoints a) i)
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point (newPoints a) ⟨i.val+1,h⟩),
          freshTag a i.val)
  else (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a)).map
    (fun dg => (dg.1,Tile.Construction.Family.F0DelayTagged.taggedSpell dg.2))

def newTaggedTile (a : Params) (i : Fin (newPoints a).length) :
    PhysicalTile 3 (String × Fin 4) := serialPort (newInputFace a i) (newInput a i) (newOutput a i)

def newTile (a : Params) (j : Fin 4) (i : Fin (newPoints a).length) :
    PhysicalTile 3 String := renderTile j (newTaggedTile a i)

abbrev OldIndex := Σ a : Params, Fin 4 × Fin (oldPoints a).length
abbrev NewIndex := Σ a : Params, Fin 4 × Fin (newPoints a).length

noncomputable def oldFamily : Tile.Construction.Family.Family String where
  Index := OldIndex
  gen i := oldTile i.1 i.2.1 i.2.2

noncomputable def newFamily : Tile.Construction.Family.Family String where
  Index := NewIndex
  gen i := newTile i.1 i.2.1 i.2.2

noncomputable def E : Finset (PhysicalTile 3 String) := oldFamily.stock
noncomputable def N : Finset (PhysicalTile 3 String) := newFamily.stock

attribute [local irreducible] E N

/-- Keep each old generator exactly when its complete physical function
is outside E, in every old family. -/
noncomputable def retainedFamily
    (f : Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.Fam) :
    Tile.Construction.Family.Family String :=
  (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family f).restrict
    (fun i => (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family f).gen i ∉ E)

noncomputable def starInventory : Tile.Construction.Family.Inventory String where
  Fam := Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.Fam ⊕ Unit
  family
    | .inl f => retainedFamily f
    | .inr _ => newFamily

attribute [local irreducible] starInventory

theorem mem_E_iff (t : PhysicalTile 3 String) :
    t ∈ E ↔ ∃ a j i, oldTile a j i = t := by
  rw [E,Tile.Construction.Family.Family.mem_stock]
  constructor
  · rintro ⟨⟨a,j,i⟩,h⟩
    exact ⟨a,j,i,h⟩
  · rintro ⟨a,j,i,h⟩
    exact ⟨⟨a,j,i⟩,h⟩

theorem mem_N_iff (t : PhysicalTile 3 String) :
    t ∈ N ↔ ∃ a j i, newTile a j i = t := by
  rw [N,Tile.Construction.Family.Family.mem_stock]
  constructor
  · rintro ⟨⟨a,j,i⟩,h⟩
    exact ⟨a,j,i,h⟩
  · rintro ⟨a,j,i,h⟩
    exact ⟨⟨a,j,i⟩,h⟩

theorem mem_star_iff (t : PhysicalTile 3 String) :
    t ∈ starInventory.stock ↔
        (t ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock ∧ t ∉ E) ∨ t ∈ N := by
  rw [starInventory,Tile.Construction.Family.Inventory.mem_stock]
  constructor
  · rintro ⟨f,hf⟩
    cases f with
    | inl f =>
      obtain ⟨i,hi,he⟩ := Tile.Construction.Family.Family.mem_stock_restrict.mp hf
      exact Or.inl ⟨Tile.Construction.Family.Inventory.mem_stock.mpr
          ⟨f,Tile.Construction.Family.Family.mem_stock.mpr ⟨i,he⟩⟩,he ▸ hi⟩
    | inr u =>
      apply Or.inr
      rw [N]
      exact hf
  · rintro (⟨ht,he⟩ | hn)
    · obtain ⟨f,hf⟩ := Tile.Construction.Family.Inventory.mem_stock.mp ht
      obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hf
      exact ⟨.inl f,Tile.Construction.Family.Family.mem_stock_restrict.mpr ⟨i,he,rfl⟩⟩
    · refine ⟨.inr (),?_⟩
      rw [N] at hn
      exact hn

theorem old_mem_star (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock) (he : t ∉ E) :
    t ∈ starInventory.stock := (mem_star_iff t).mpr (Or.inl ⟨ht,he⟩)

theorem new_mem_star (a : Params) (j : Fin 4) (i : Fin (newPoints a).length) :
    newTile a j i ∈ starInventory.stock :=
  (mem_star_iff _).mpr (Or.inr ((mem_N_iff _).mpr ⟨a,j,i,rfl⟩))

/-- The first two replacement sites are the fixed eastward entry edge. -/
theorem newPoints_start (a : Params) :
    ∃ rest, newPoints a = (31,2,0) :: (32,2,0) :: rest := by
  obtain ⟨ph,bit,first,final,hk⟩ := key_deposit a
  simp only [newPoints,hk]
  rw [Tile.Construction.Passes.Delay.DepositRepairGeometry.points,polyline_cleanCorners]
  have he : ∃ rest, Tile.Construction.Passes.Delay.DepositRepairGeometry.repairedExcursionCorners
      (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph) bit first
          final = (32,5,0) :: rest := by
    cases first <;> cases final <;>
      dsimp [Tile.Construction.Passes.Delay.DepositRepairGeometry.repairedExcursionCorners,
        Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners,
            Tile.Construction.Passes.Delay.DepositRepairGeometry.translate]
    all_goals exact ⟨_,rfl⟩
  obtain ⟨rest,he⟩ := he
  simp only [Tile.Construction.Passes.Delay.DepositRepairGeometry.corners,he,List.cons_append,
      List.nil_append,
    polyline,List.drop_succ_cons,List.drop_zero]
  norm_num [axisSegment]

theorem newTaggedTile_fresh_face (a : Params) (i : Fin (newPoints a).length) :
    ∃ e n, newTaggedTile a i e = some (freshTag a n) := by
  by_cases hz : i.val = 0
  · obtain ⟨rest,hs⟩ := newPoints_start a
    have hn : i.val+1 < (newPoints a).length := by simp [hs,hz]
    have hh : Tile.Construction.Passes.Delay.StructuralRoutePrefix.point (newPoints a) i =
        (31,2,0) := by
      simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,hs,hz]
    have hnxt : Tile.Construction.Passes.Delay.StructuralRoutePrefix.point (newPoints a)
        ⟨i.val+1,hn⟩ = (32,2,0) := by
      simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,hs,hz]
    have hout : newOutput a i = some (xp,freshTag a i.val) := by
      simp only [newOutput,dif_pos hn,hh,hnxt]
      rfl
    have hin : newInputFace a i = ym := by
      simp [newInputFace,hh,Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior,hz,
        Tile.Construction.Passes.Delay.DepositRepairGeometry.producer,toward,ym]
    exact ⟨xp,i.val,by simp [newTaggedTile,serialPort,hin,hout,xp,ym]⟩
  · refine ⟨newInputFace a i,i.val-1,?_⟩
    simp [newTaggedTile,serialPort,newInput,hz]

theorem newTile_fresh_face (a : Params) (j : Fin 4) (i : Fin (newPoints a).length) :
    ∃ e n, newTile a j i e = some (Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered
        (fields a n) j) := by
  obtain ⟨e,n,he⟩ := newTaggedTile_fresh_face a i
  refine ⟨(Tile.Construction.Family.FrameAction.standard String).rotDir j e,n,?_⟩
  simp only [newTile,renderTile,GlueLift.liftTile_apply,
      Tile.Construction.Family.FrameAction.rotateTile_apply,
    Equiv.symm_apply_apply,he,Option.map_some]
  simp only [freshTag,Tile.Construction.Family.FrameAction.standard_rotLabel,
      Tile.Construction.Family.FrameAction.tagAdd,
    Equiv.coe_fn_mk,zero_add,Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered]

theorem N_disjoint_oldStock :
    Disjoint N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock := by
  apply Finset.disjoint_left.mpr
  intro t hn ho
  obtain ⟨a,j,i,rfl⟩ := (mem_N_iff t).mp hn
  obtain ⟨e,n,he⟩ := newTile_fresh_face a j i
  exact Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered_ne_old_face (fields a n) j
      _ ho e _ he rfl

/-- Each old generator follows the installed typed DELAY summand and its
actual normalized renderer, then the F-family catalog entry. -/
theorem oldTile_mem_U0 (a : Params) (j : Fin 4) (i : Fin (oldPoints a).length) :
    oldTile a j i ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock := by
  have hlive : (key a).live = true := by
    obtain ⟨ph,bit,first,final,hk⟩ := key_deposit a
    simp [hk,DKey.live]
  let raw := Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile a.1 a.2.1 (key a) 31 0
      i
  have hraw : raw ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.stock := by
    apply (Tile.Construction.Passes.Delay.Inventory.mem_delayFamily_stock_iff raw).mpr
    apply Or.inr
    exact Tile.Construction.Family.Family.gen_mem_stock
        Tile.Construction.Passes.Delay.StructuralRouteRoles.routeFamily
      ⟨(a.1,a.2.1,⟨a.2.2.val,hlive⟩),.prefix i⟩
  have htag : GlueLift.liftTile Tile.Construction.Family.F0DelayTagged.taggedSpell raw ∈
      Tile.Construction.Family.F0.taggedFamily.stock := by
    rw [Tile.Construction.Family.F0.tagged_stock]
    apply Finset.mem_union_left
    apply (Tile.Construction.Family.F0Four.mem_stock_iff _).mpr
    apply Or.inr ∘ Or.inl
    exact (Tile.Construction.Family.F0DelayTagged.mem_dlyTagged_iff _).mpr ⟨raw,hraw,rfl⟩
  rw [Tile.Construction.Labels.Inventory.r5Inventory,Tile.Construction.Family.Inventory.mem_stock]
  refine ⟨Tile.Construction.Labels.Inventory.Fam.f j,?_⟩
  change oldTile a j i ∈ (Tile.Construction.Family.F0.family j).stock
  rw [Tile.Construction.Family.F0.family_eq_base,
      Tile.Construction.Family.F0.mem_stock_baseFamily_iff]
  exact ⟨_,htag,rfl⟩

theorem E_subset_U0 : E ⊆ Tile.Construction.Labels.Inventory.r5Inventory.stock := by
  intro t ht
  obtain ⟨a,j,i,rfl⟩ := (mem_E_iff t).mp ht
  exact oldTile_mem_U0 a j i

theorem E_disjoint_N : Disjoint E N := by
  apply Finset.disjoint_left.mpr
  intro t he hn
  apply Finset.disjoint_left.mp N_disjoint_oldStock hn
  rw [Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock]
  exact Finset.mem_union_left _ (E_subset_U0 he)

/-- No duplicate occurrence in any old family can survive physical
subtraction, and the fresh family cannot add a deleted physical function. -/
theorem deleted_not_mem_star (t : PhysicalTile 3 String) (he : t ∈ E) :
    t ∉ starInventory.stock := by
  intro ht
  rcases (mem_star_iff t).mp ht with ⟨_,hne⟩ | hn
  · exact hne he
  · exact Finset.disjoint_left.mp E_disjoint_N he hn

/-- A directional cover records support without any label comparison. -/
def PortCover {α : Type} (t : PhysicalTile 3 α) : Prop :=
  ∃ a b : Direction 3, ∀ e, t e ≠ none → e = a ∨ e = b

def ThreePorts {α : Type} (t : PhysicalTile 3 α) : Prop :=
  ∃ a b c : Direction 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    t a ≠ none ∧ t b ≠ none ∧ t c ≠ none

theorem not_cover_of_three {α : Type} (t : PhysicalTile 3 α)
    (h3 : ThreePorts t) : ¬ PortCover t := by
  rintro ⟨u,v,h⟩
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h3
  rcases h a ha with hau | hav <;>
    rcases h b hb with hbu | hbv <;>
    rcases h c hc with hcu | hcv <;> simp_all

theorem map_ne_none {α β : Type} (f : α → β) (o : Option α) :
    o.map f ≠ none ↔ o ≠ none := by cases o <;> simp

theorem cover_lift {α β : Type} (f : α → β) (t : PhysicalTile 3 α)
    (h : PortCover t) : PortCover (GlueLift.liftTile f t) := by
  obtain ⟨a,b,h⟩ := h
  exact ⟨a,b,fun e he => h e ((map_ne_none f _).mp he)⟩

theorem cover_image {α β : Type} (f : α → β) (π : Equiv.Perm (Direction 3))
    (t : PhysicalTile 3 α) (h : PortCover t) :
    PortCover (fun d => (t (π.symm d)).map f) := by
  obtain ⟨a,b,h⟩ := h
  refine ⟨π a,π b,?_⟩
  intro d hd
  rcases h (π.symm d) ((map_ne_none f _).mp hd) with ha | hb
  · exact Or.inl (by simpa using congrArg π ha)
  · exact Or.inr (by simpa using congrArg π hb)

theorem three_lift {α β : Type} (f : α → β) (t : PhysicalTile 3 α)
    (h : ThreePorts t) : ThreePorts (GlueLift.liftTile f t) := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h
  exact ⟨a,b,c,hab,hac,hbc,(map_ne_none f _).mpr ha,
    (map_ne_none f _).mpr hb,(map_ne_none f _).mpr hc⟩

theorem three_image {α β : Type} (f : α → β) (π : Equiv.Perm (Direction 3))
    (t : PhysicalTile 3 α) (h : ThreePorts t) :
    ThreePorts (fun d => (t (π.symm d)).map f) := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h
  refine ⟨π a,π b,π c,fun h => hab (π.injective h),
    fun h => hac (π.injective h),fun h => hbc (π.injective h),?_,?_,?_⟩
  · simpa only [Equiv.symm_apply_apply,map_ne_none] using ha
  · simpa only [Equiv.symm_apply_apply,map_ne_none] using hb
  · simpa only [Equiv.symm_apply_apply,map_ne_none] using hc

theorem sourceSerial_cover (xs : List Pt) (producer : Pt)
    (incoming : Tile.Construction.Passes.Delay.Core.Label)
        (edge : Nat → Tile.Construction.Passes.Delay.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label))
        (i : Fin xs.length) :
    PortCover (Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile xs producer incoming
        edge finalPort i) := by
  -- Audit: the source has one input test and at most one output test,
  -- even for degenerate walks. No reachability or distinct-face premise is needed.
  let din := toward (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point xs i)
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior xs producer i)
  let out : Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label) :=
    if h : i.val+1 < xs.length then
      some (toward (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point xs i)
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point xs ⟨i.val+1,h⟩),edge i.val)
    else finalPort
  change PortCover (fun e => if e = din then
    some (if i.val = 0 then incoming else edge (i.val-1)) else
    match out with
    | some (d,g) => if e = d then some g else none
    | none => none)
  cases hout : out with
  | none =>
    refine ⟨din,din,?_⟩
    intro e he
    by_cases hi : e = din
    · exact Or.inl hi
    · simp [hi] at he
  | some dg =>
    rcases dg with ⟨dout,gout⟩
    refine ⟨din,dout,?_⟩
    intro e he
    by_cases hi : e = din
    · exact Or.inl hi
    · by_cases ho : e = dout
      · exact Or.inr ho
      · simp [hi,ho] at he

/-- The three source fork ports are distinct for every symbolic parity. -/
theorem nativeFork_three (p : Bool) : ThreePorts (Tile.Construction.Race.Race55Source.nativeTile
    (.fork p)) := by
  refine ⟨Tile.Construction.Race.Race55Source.xm,Tile.Construction.Race.Race55Source.yp,
      Tile.Construction.Race.Race55Source.zp,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [Tile.Construction.Race.Race55Source.nativeTile,
      Tile.Construction.Race.Race55Source.xm,Tile.Construction.Race.Race55Source.yp,
      Tile.Construction.Race.Race55Source.zp]

theorem sideZeroFork_three (t : PhysicalTile 3 String) (h : ThreePorts t) :
    ThreePorts (Tile.Construction.Prefix.InventoryRepair.sideZeroFork t) := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h
  have hs (d : Direction 3) : Tile.Construction.Prefix.InventoryRepair.sideZeroFork t d ≠ none ↔
      t d ≠ none := by
    by_cases hd : d = yp <;> simp [Tile.Construction.Prefix.InventoryRepair.sideZeroFork,hd,
        map_ne_none]
  exact ⟨a,b,c,hab,hac,hbc,(hs a).mpr ha,(hs b).mpr hb,(hs c).mpr hc⟩

/-- All actual P5-deleted fork functions retain three ports after framing. -/
theorem oldFork_three (j : Fin 4) (p : Bool) :
    ThreePorts (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p) := by
  apply three_image
  apply sideZeroFork_three
  apply three_lift
  exact nativeFork_three p

#check @newTile_fresh_face
#print axioms Params
#print axioms key
#print axioms key_deposit
#print axioms oldPoints
#print axioms newPoints
#print axioms fields
#print axioms freshTag
#print axioms renderTile
#print axioms oldTile
#print axioms serialPort
#print axioms newInputFace
#print axioms newInput
#print axioms newOutput
#print axioms newTaggedTile
#print axioms newTile
#print axioms OldIndex
#print axioms NewIndex
#print axioms oldFamily
#print axioms newFamily
#print axioms E
#print axioms N
#print axioms retainedFamily
#print axioms starInventory
#print axioms mem_E_iff
#print axioms mem_N_iff
#print axioms mem_star_iff
#print axioms old_mem_star
#print axioms new_mem_star
#print axioms newPoints_start
#print axioms newTaggedTile_fresh_face
#print axioms newTile_fresh_face
#print axioms N_disjoint_oldStock
#print axioms oldTile_mem_U0
#print axioms E_subset_U0
#print axioms E_disjoint_N
#print axioms deleted_not_mem_star
#print axioms PortCover
#print axioms ThreePorts
#print axioms not_cover_of_three
#print axioms map_ne_none
#print axioms cover_lift
#print axioms cover_image
#print axioms three_lift
#print axioms three_image
#print axioms sourceSerial_cover
#print axioms nativeFork_three
#print axioms sideZeroFork_three
#print axioms oldFork_three
end Tile.Construction.Passes.Delay.DepositRepairStock
