/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Actual periodic-return source receiver fibres at Tile pin 602169ee.
Proofs split symbolic constructor conditions, never an installed stock table.
Compilation status and matching source hash are recorded separately.
-/
module
public import Tile.Construction.Return.PeriodicReturnEntrance
public import Tile.Construction.Return.PeriodicReturnMiddle
public import Tile.Construction.Return.PeriodicReturnTerminal
public import Tile.Construction.Return.PeriodicReturnMerge
public import Tile.Construction.Return.PeriodicReturnEndpoints

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Return.PeriodicReturnFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.Return

/-- The physical source stock is a set, so duplicate constructor images need
no extra uniqueness hypothesis. This is not an installed-union assertion. -/
theorem stock_fibre_of_unique (e : Direction 3) (p : Port) (next : Role)
    (hnext : typedFaces next e = some p)
    (hunique : ∀ r, typedFaces r e = some p → r = next) :
    recipe.stock.filter (fun t => t e = some (spell p)) = {faces next} := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨ht, he⟩
    obtain ⟨r, rfl⟩ := (mem_stock_iff t).mp ht
    exact congrArg faces (hunique r ((faces_eq_some_iff r e p).mp he))
  · intro ht
    subst t
    exact ⟨(mem_stock_iff _).mpr ⟨next, rfl⟩,
      (faces_eq_some_iff next e p).mpr hnext⟩

theorem entrance_stock_fibre (i : Fin 34) :
    recipe.stock.filter (fun t =>
      t (entranceNextInDir i) = some (spell (.entrance (i.val + 1)))) =
      {faces (.entrance ⟨i.val + 1, by omega⟩)} :=
  stock_fibre_of_unique _ _ _ (entrance_step i).2 (entrance_unique i)

theorem middle_stock_fibre (i : Fin 34) :
    recipe.stock.filter (fun t =>
      t (middleNextInDir i) = some (spell (.middle (i.val + 1)))) =
      {faces (.middle ⟨i.val + 1, by omega⟩)} :=
  stock_fibre_of_unique _ _ _ (middle_step i).2 (middle_unique i)

theorem terminal_stock_fibre (i : Fin 35) :
    recipe.stock.filter (fun t =>
      t (terminalNextInDir i) = some (spell (.terminal (i.val + 1)))) =
      {faces (.terminal ⟨i.val + 1, by omega⟩)} :=
  stock_fibre_of_unique _ _ _ (terminal_step i).2 (terminal_unique i)

theorem fork_stock_fibre :
    recipe.stock.filter (fun t => t zm = some (spell .forkIn)) = {faces .fork} :=
  stock_fibre_of_unique _ _ _ entrance_fork_bond.2 forkIn_unique

theorem continue_stock_fibre :
    recipe.stock.filter (fun t => t yp = some (spell .continuePort)) =
      {faces (.middle ⟨0, by decide⟩)} :=
  stock_fibre_of_unique _ _ _ fork_continue_bond.2 continue_unique

theorem stop_stock_fibre :
    recipe.stock.filter (fun t => t xp = some (spell .stopPort)) =
      {faces (.terminal ⟨0, by decide⟩)} :=
  stock_fibre_of_unique _ _ _ fork_stop_bond.2 stop_unique

theorem fromHead_stock_fibre :
    recipe.stock.filter (fun t => t zp = some (spell .fromHead)) =
      {faces (.entrance ⟨0, by decide⟩)} :=
  stock_fibre_of_unique _ _ _ rfl fromHead_unique

theorem toQ0_forward_stock_empty :
    recipe.stock.filter (fun t => t xp = some (spell .toQ0)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨ht, he⟩ := Finset.mem_filter.mp ht
  obtain ⟨r, rfl⟩ := (mem_stock_iff t).mp ht
  exact toQ0_forward_absent r ((faces_eq_some_iff r xp .toQ0).mp he)

end Tile.Construction.Return.PeriodicReturnFibres

#print axioms Tile.Construction.Return.PeriodicReturnFibres.spell_injective
#print axioms Tile.Construction.Return.PeriodicReturnFibres.entrance_stock_fibre
#print axioms Tile.Construction.Return.PeriodicReturnFibres.middle_stock_fibre
#print axioms Tile.Construction.Return.PeriodicReturnFibres.terminal_stock_fibre

#print axioms Tile.Construction.Return.PeriodicReturnFibres.fork_stock_fibre

#print axioms Tile.Construction.Return.PeriodicReturnFibres.continue_stock_fibre

#print axioms Tile.Construction.Return.PeriodicReturnFibres.stop_stock_fibre

#print axioms Tile.Construction.Return.PeriodicReturnFibres.fromHead_stock_fibre

#print axioms Tile.Construction.Return.PeriodicReturnFibres.toQ0_forward_stock_empty
