/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralReleaseTailPrefix
public import Tile.Section4.U4.FanStructuralReleasePassHandoff

@[expose] public section


/-! The first release fork has two source-native potential receivers. This is
the PendingRoute boundary, before any of the later gate rows. -/
set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralReleaseForkBranch

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralGuide
open Tile.Section4.U4.FanStructuralRoute
open Tile.Section4.U4.FanStructuralRouteRoles
open Tile.Section4.U4.FanStructuralCanonicalInventory

theorem polyline_cons_cons_pos (a b : Pt) (rest : List Pt) :
    0 < (polyline (a :: b :: rest)).length := by
  rw [polyline]
  simp

def lowerFirstIndex : Fin (lowerPoints true 31).length :=
  ⟨0, polyline_cons_cons_pos _ _ _⟩
def headFirstIndex : Fin (headPoints (-1)).length :=
  ⟨0, polyline_cons_cons_pos _ _ _⟩

/-- Both branches are exposed by the source's physical fork tile. -/
theorem fork_lower_face (p : Parity) :
    tailForkTile p zm = some (.route p (.lowerStart true)) := by
  cases p <;> decide

theorem fork_upper_face (p : Parity) :
    tailForkTile p zp = some (.route p .upperStart) := by
  cases p <;> decide

/-- The lower route begins one cell beneath the fork. -/
theorem lowerFirst_receiver (p : Parity) :
    roleTile p (.lowerFirst lowerFirstIndex) zp =
      some (.route p (.lowerStart true)) := by
  cases p <;> decide

/-- The reusable head role can also receive immediately above the fork.
Its source placement is later translated, but its physical six-face tile is
already present in the canonical local stock. -/
theorem headFirst_receiver (p : Parity) :
    roleTile p (.head headFirstIndex) zm =
      some (.route p .upperStart) := by
  cases p <;> decide

theorem fork_branch_cells_distinct :
    pos 31 8 4 ≠ (pos 31 8 6 : Position 3) := by decide

/-- Both candidate tiles really belong to the same canonical FAN stock. -/
theorem lowerFirst_mem_stock (p : Parity) :
    roleTile p (.lowerFirst lowerFirstIndex) ∈ canonicalFanFamily.stock := by
  have hr := FanStructuralRouteCoverage.role_mem p (.lowerFirst lowerFirstIndex)
  simp only [canonicalFanFamily,Family.stock_union,Finset.mem_union]
  exact Or.inl (Or.inr hr)

theorem headFirst_mem_stock (p : Parity) :
    roleTile p (.head headFirstIndex) ∈ canonicalFanFamily.stock := by
  have hr := FanStructuralRouteCoverage.role_mem p (.head headFirstIndex)
  simp only [canonicalFanFamily,Family.stock_union,Finset.mem_union]
  exact Or.inl (Or.inr hr)

/-- Source geometry gives two distinct one-bond candidates in the fork's
physical receiver sets. A vacant upper neighbor cannot be ignored by a
post-fork unique-frontier argument. -/
theorem fork_two_incoming (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (p : Parity) :
    roleTile p (.lowerFirst lowerFirstIndex) ∈ incomingTiles S (tailForkTile p) zm ∧
    roleTile p (.head headFirstIndex) ∈ incomingTiles S (tailForkTile p) zp := by
  constructor
  · rw [mem_incomingTiles,fork_lower_face]
    change _ ∈ S.tileSet ∧
      0 < S.glue.bond (roleTile p (.lowerFirst lowerFirstIndex) zp)
        (some (.route p (.lowerStart true)))
    constructor
    · simpa only [hstock] using lowerFirst_mem_stock p
    · rw [lowerFirst_receiver]
      exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
        ⟨.route p (.lowerStart true),rfl,rfl,hpos _⟩
  · rw [mem_incomingTiles,fork_upper_face]
    change _ ∈ S.tileSet ∧
      0 < S.glue.bond (roleTile p (.head headFirstIndex) zm)
        (some (.route p .upperStart))
    constructor
    · simpa only [hstock] using headFirst_mem_stock p
    · rw [headFirst_receiver]
      exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
        ⟨.route p .upperStart,rfl,rfl,hpos _⟩

/-- With both branch cells vacant after the fork attaches, the actual
frontier contains two distinct moves. A unique-frontier release proof must
therefore end at this fork or provide a blocker for the upper cell. -/
theorem fork_frontier_branches (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g)
    (hτ : S.temperature = 1)
    (p : Parity) (st : S.State) (fr : EnabledFrontier S st)
    (hfork : st.1 (pos 31 8 5) = some (tailForkTile p))
    (hlower : Configuration.Vacant st.1 (pos 31 8 4))
    (hupper : Configuration.Vacant st.1 (pos 31 8 6)) :
    let lower : Position 3 × PhysicalTile 3 Label :=
      (pos 31 8 4,roleTile p (.lowerFirst lowerFirstIndex))
    let upper : Position 3 × PhysicalTile 3 Label :=
      (pos 31 8 6,roleTile p (.head headFirstIndex))
    lower ∈ fr.moves ∧ upper ∈ fr.moves ∧ lower ≠ upper ∧
      ¬ ∃ only, fr.moves = {only} := by
  dsimp
  have hin := fork_two_incoming S hstock hpos p
  have hlroute : PositiveRouteStep S.glue.interactionLaw
      (pos 31 8 5,tailForkTile p)
      (pos 31 8 4,roleTile p (.lowerFirst lowerFirstIndex)) := by
    refine ⟨zp,?_,?_⟩
    · change Position.translate zp.step (pos 31 8 4) = pos 31 8 5
      decide
    exact (mem_incomingTiles.mp hin.1).2
  have huroute : PositiveRouteStep S.glue.interactionLaw
      (pos 31 8 5,tailForkTile p)
      (pos 31 8 6,roleTile p (.head headFirstIndex)) := by
    refine ⟨zm,?_,?_⟩
    · change Position.translate zm.step (pos 31 8 6) = pos 31 8 5
      decide
    exact (mem_incomingTiles.mp hin.2).2
  have hlattach := System.CanAttach.of_positiveRouteStep S hτ st hfork
    (by simpa only [hstock] using lowerFirst_mem_stock p) hlower hlroute
  have huattach := System.CanAttach.of_positiveRouteStep S hτ st hfork
    (by simpa only [hstock] using headFirst_mem_stock p) hupper huroute
  have hlmem := (fr.exact _ _).2 hlattach
  have humem := (fr.exact _ _).2 huattach
  have hne : (pos 31 8 4,roleTile p (.lowerFirst lowerFirstIndex)) ≠
      (pos 31 8 6,roleTile p (.head headFirstIndex)) := by
    intro he
    exact fork_branch_cells_distinct (congrArg Prod.fst he)
  refine ⟨hlmem,humem,hne,?_⟩
  rintro ⟨only,honly⟩
  have hlonly := Finset.mem_singleton.mp (honly ▸ hlmem)
  have huonly := Finset.mem_singleton.mp (honly ▸ humem)
  exact hne (hlonly.trans huonly.symm)

#print axioms lowerFirst_receiver
#print axioms headFirst_receiver
#print axioms fork_two_incoming
#print axioms fork_frontier_branches

end Tile.Section4.U4.FanStructuralReleaseForkBranch
