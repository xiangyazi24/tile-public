/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.MiddleForkLowerFibre
public import Tile.Checker.FiniteSingletonRouteTranslation

@[expose] public section


/-! At a nonterminal segment fork, the previous station guide blocks the
upper head branch and leaves only the next lower segment enabled. -/
set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.MiddleForkLowerStep

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.StructuralGuide
open Tile.Construction.Passes.Fan.Route
open Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory
open Tile.Construction.Passes.Fan.MiddleForkLowerFibre

def middleForkBlockers : Finset (Position 3) :=
  {pos 32 8 5,pos 31 8 6}

def nextMiddleFirst (p : Parity) : PhysicalMove 3 Label :=
  (pos 31 8 4,roleTile p (.lowerMiddle middleFirstIndex))

theorem middleFork_lower_receivers_iff (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity)
    (t : PhysicalTile 3 Label) :
    t ∈ incomingTiles S (middleForkTile p) zm ↔
      t = roleTile p (.lowerMiddle middleFirstIndex) := by
  rw [mem_incomingTiles]
  have hface : middleForkTile p zm =
      some (.route p (.lowerStart false)) := by cases p <;> decide
  rw [hface]
  change (t ∈ S.tileSet ∧ 0 < S.glue.bond (t zp)
    (some (.route p (.lowerStart false)))) ↔ _
  constructor
  · rintro ⟨ht,hbond⟩
    obtain ⟨g,hg,he,_⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hbond
    have hf : t zp = some (.route p (.lowerStart false)) := by
      rw [hg,Option.some.inj he]
    have hm : t ∈ canonicalFanFamily.fibre zp
        (some (.route p (.lowerStart false))) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨by simpa only [hstock] using ht,hf⟩
    rw [canonical_middleStart_fibre] at hm
    exact Finset.mem_singleton.mp hm
  · intro ht
    have hm : t ∈ canonicalFanFamily.fibre zp
        (some (.route p (.lowerStart false))) := by
      rw [canonical_middleStart_fibre]
      exact Finset.mem_singleton.mpr ht
    obtain ⟨hs,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp hm
    refine ⟨by simpa only [hstock] using hs,?_⟩
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr
      ⟨.route p (.lowerStart false),hf,rfl,hpos _⟩

theorem middleFork_lower_localStep (S : System 3 Label)
    (hstock : S.tileSet = canonicalFanFamily.stock)
    (hpos : ∀ g, 0 < S.glue.strength g) (p : Parity) :
    LocalStepOK S (canonicalIndex S.tileSet) middleForkBlockers
      ⟨(pos 31 8 5,middleForkTile p),zm,nextMiddleFirst p⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · change nbr (pos 31 8 5) zm = pos 31 8 4
    decide
  · change pos 31 8 4 ∉ middleForkBlockers
    decide
  · rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    ext t
    exact (middleFork_lower_receivers_iff S hstock hpos p t).trans
      Finset.mem_singleton.symm
  · intro d hd
    by_cases hxp : d = xp
    · left
      subst d
      change nbr (pos 31 8 5) xp ∈ middleForkBlockers
      decide
    by_cases hzp : d = zp
    · left
      subst d
      change nbr (pos 31 8 5) zp ∈ middleForkBlockers
      decide
    right
    rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB _)]
    apply incomingTiles_of_blank
    change d ≠ zm at hd
    fin_cases d <;>
      first
      | exact False.elim (hd (by decide))
      | exact False.elim (hxp (by decide))
      | exact False.elim (hzp (by decide))
      | (cases p <;> decide)

#print axioms middleFork_lower_localStep

end Tile.Construction.Passes.Fan.MiddleForkLowerStep
