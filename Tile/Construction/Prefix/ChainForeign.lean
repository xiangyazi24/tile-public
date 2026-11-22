/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Labels.LabelHead
import Tile.Construction.Prefix.Source
import Tile.Construction.Labels.SelExhaustion

/-!
# Receiver Q6, CHAIN, apex and claim tiles carry only foreign labels

`docs/r5-m1m2-proof.md` §0.1: the receiver's own Q6 serializer, CHAIN script (working reset,
periodic return, seal), apex bridge and claim tile are spelled in their own `c43-r1-…`
namespaces.  Every face label of every such source move is foreign
(`Tile.Construction.Labels.LabelHead.Fg`): neither a SELECT store label nor the SEED centre bond.

* `q6Moves_fg`, `chainMoves_fg`, `apexMove_fg`, `claimTile_fg`.

Each label is peeled to its head literal (`fg_tac`); the literal is checked by `decide`
against `c43-r1-BF` and against the SEED/DRP heads.  The P5 seam repair only replaces a
whole tile by a seam fork, whose faces are again foreign (`seamRepairAll_fg`).
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.ChainForeign

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Labels.LabelHead

/-- A literal head separating from both namespaces is foreign. -/
theorem fg_lit {p : String} (h1 : Tile.Construction.Labels.BFNamespaceCensus.Sep p)
    (h2 : Tile.Construction.Seed.RootedNative.Sep p) :
    Fg p :=
  Fg.of_stems (Tile.Construction.Labels.BFNamespaceCensus.Stem.lit h1)
      (Tile.Construction.Seed.RootedNative.Stem.lit h2)

/-- Peel a left-associated spelling down to a foreign head literal. -/
macro "fg_tac" : tactic =>
  `(tactic| repeat (first | exact fg_lit (by decide) (by decide) | apply Fg.append))

/-! ## Q6 serializer -/

theorem q6_labelSpell_fg (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    Fg (Tile.Construction.Prefix.Spelling.labelSpell l) := by
  cases l with
  | north g =>
    cases g <;>
      (dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
          Tile.Construction.Prefix.Spelling.northPortSpell,
        Tile.Construction.Prefix.Spelling.northBase]) <;> fg_tac
  | guide a b port =>
    cases port <;> (dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
      Tile.Construction.Prefix.Spelling.guidePortSpell]) <;> fg_tac
  | markIn p s =>
    dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]; fg_tac
  | markEdge p s i =>
    dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]; fg_tac
  | _ => (dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]) <;> fg_tac

theorem physicalSpell_fg
    (t : PhysicalTile 3 Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    FgTile (Tile.Construction.Prefix.Spelling.physicalSpell t) := by
  intro e l h
  obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact q6_labelSpell_fg a

variable {code : CanonicalTargetCode 2} (hcode : code.Valid) (hseed : code.seed.length = 1)
  (context : Tile.Construction.Prefix.Source.ReceiverContext code)

theorem q6Moves_fg (column : Fin context.original.bits.length) :
    FgMoves (context.q6Moves column) := by
  intro m hm
  rw [Tile.Construction.Prefix.Source.ReceiverContext.q6Moves] at hm
  obtain ⟨move, hmove, rfl⟩ := List.mem_map.mp hm
  apply FgTile.frame
  unfold Tile.Construction.Prefix.Source.q6SourcePiece at hmove
  rw [if_pos rfl] at hmove
  obtain ⟨qt, _, rfl⟩ := List.mem_map.mp hmove
  exact physicalSpell_fg qt.2

/-! ## Race55 spellings, the P5 seam forks, apex and claim -/

theorem race55_baseSpell_fg (b : Tile.Construction.Race.Race55Source.BaseLabel) :
    Fg (Tile.Construction.Race.Race55Source.baseSpell b) := by
  cases b <;>
    (dsimp only [Tile.Construction.Race.Race55Source.baseSpell,
        Tile.Construction.Labels.SourceSpell.rlab, Tile.Construction.Labels.SourceSpell.lab,
        Tile.Construction.Labels.SourceSpell.chain]) <;>
    fg_tac

theorem race55_spell_fg (g : Tile.Construction.Race.Race55Source.Label) :
    Fg (Tile.Construction.Race.Race55Source.spell g) := by
  unfold Tile.Construction.Race.Race55Source.spell Tile.Construction.Labels.SourceSpell.side
      Tile.Construction.Labels.SourceSpell.suffix
  exact (race55_baseSpell_fg g.2).append _

theorem race55_gen_fg (i : Tile.Construction.Race.Race55Source.Index) :
    FgTile (Tile.Construction.Race.Race55Source.stringFamily.gen i) :=
  FgTile.lift Tile.Construction.Race.Race55Source.spell race55_spell_fg _

theorem claimTile_fg : FgTile context.claimTile :=
  (race55_gen_fg _).frame 2

theorem apexMove_fg (index : Fin 55) : FgTile (context.apexMove hcode hseed index).2 :=
  (race55_gen_fg _).frame 2

theorem sideZeroFork_fg {t : PhysicalTile 3 String} (h : FgTile t) :
    FgTile (Tile.Construction.Prefix.InventoryRepair.sideZeroFork t) := by
  intro e l hl
  unfold Tile.Construction.Prefix.InventoryRepair.sideZeroFork at hl
  split_ifs at hl with he
  · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hl
    exact (h _ a ha).append _
  · exact h e l hl

theorem oldFork_fg (j : Fin 4) (p : Bool) : FgTile
    (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p) := by
  unfold Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork
      Tile.Construction.Prefix.ProbeTailForkReplacementDesign.sourceFork
  exact (sideZeroFork_fg (FgTile.lift _ race55_baseSpell_fg _)).frame j

theorem seamFork_fg (j : Fin 4) (p : Bool) : FgTile
    (Tile.Construction.FrameZero.ApexSeamRepair.seamFork j p) := by
  intro e l hl
  unfold Tile.Construction.FrameZero.ApexSeamRepair.seamFork
      Tile.Construction.Prefix.ProbeTailForkReplacementDesign.newFork at hl
  split_ifs at hl
  · cases hl
    exact (race55_spell_fg _).label 2
  · exact oldFork_fg j p e l hl

theorem seamRepair_fg (j : Fin 4) {t : PhysicalTile 3 String} (h : FgTile t) :
    FgTile (Tile.Construction.FrameZero.ApexSeamRepair.seamRepair j t) := by
  unfold Tile.Construction.FrameZero.ApexSeamRepair.seamRepair
  split_ifs
  · exact seamFork_fg j true
  · exact seamFork_fg j false
  · exact h

theorem seamRepairAll_fg {t : PhysicalTile 3 String} (h : FgTile t) :
    FgTile (Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll t) :=
  seamRepair_fg 0 (seamRepair_fg 1 (seamRepair_fg 3 h))

/-! ## CHAIN: working reset, periodic return, seal -/

theorem reset_resetTile_fg (p : Tile.Construction.Prefix.Stitch.ResetPhase)
    (i : Fin (Tile.Construction.Prefix.Stitch.points p).length) :
    FgTile (Tile.Construction.Prefix.WorkingReset.resetTile p i) := by
  have hfirst : Fg (Tile.Construction.Prefix.WorkingReset.firstLabel p) := by
    cases p <;> (dsimp only [Tile.Construction.Prefix.WorkingReset.firstLabel,
      Tile.Construction.Prefix.WorkingReset.namespaceReset]) <;> fg_tac
  have hfinal : Fg (Tile.Construction.Prefix.WorkingReset.finalLabel p) := by
    cases p <;> (dsimp only [Tile.Construction.Prefix.WorkingReset.finalLabel,
      Tile.Construction.Prefix.WorkingReset.namespaceReset]) <;> fg_tac
  have hedge : ∀ k, Fg (Tile.Construction.Prefix.WorkingReset.edge p k) := by
    intro k
    dsimp only [Tile.Construction.Prefix.WorkingReset.edge,
        Tile.Construction.Prefix.WorkingReset.namespaceReset]
    fg_tac
  intro e l h
  simp only [Tile.Construction.Prefix.WorkingReset.resetTile] at h
  split_ifs at h <;> simp only [Option.some.injEq] at h
  all_goals subst h
  all_goals first | exact hfirst | exact hfinal | exact hedge _

theorem reset_resetFork_fg (first : Bool) :
    FgTile (Tile.Construction.Prefix.WorkingReset.resetFork first) := by
  intro e l h
  cases first <;> simp only [Tile.Construction.Prefix.WorkingReset.resetFork, Bool.false_eq_true,
    ↓reduceIte] at h <;> split_ifs at h <;> simp only [Option.some.injEq] at h
  all_goals subst h
  all_goals (dsimp only [Tile.Construction.Prefix.WorkingReset.firstLabel,
    Tile.Construction.Prefix.WorkingReset.namespaceReset,
        Tile.Construction.Prefix.WorkingReset.resetEntry]; fg_tac)

theorem reset_faces_fg (r : Tile.Construction.Prefix.WorkingReset.ResetRole) :
    FgTile (Tile.Construction.Prefix.WorkingReset.faces r) := by
  rcases r with ⟨p, i⟩ | first
  · exact reset_resetTile_fg p i
  · exact reset_resetFork_fg first

theorem return_spell_fg (a : Tile.Construction.Prefix.Return.Port) :
    Fg (Tile.Construction.Prefix.Return.spell a) := by
  cases a <;> (dsimp only [Tile.Construction.Prefix.Return.spell,
                  Tile.Construction.Prefix.Return.lab]) <;> fg_tac

theorem seal_spell_fg (a : Tile.Construction.Prefix.SealLN.Port) :
    Fg (Tile.Construction.Prefix.SealLN.spell a) := by
  cases a <;> (dsimp only [Tile.Construction.Prefix.SealLN.spell,
      Tile.Construction.Prefix.SealLN.oddNamespace,
    Tile.Construction.Prefix.WorkingReset.resetEntry,
        Tile.Construction.Prefix.WorkingReset.returnExit]) <;> fg_tac

theorem chain_faces_fg (r : Tile.Construction.Passes.Lift.ChainStock.Role) :
    FgTile (Tile.Construction.Passes.Lift.ChainStock.faces r) := by
  rcases r with r | r | r
  · exact reset_faces_fg r
  · intro e l h
    obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact return_spell_fg a
  · intro e l h
    obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact seal_spell_fg a

theorem renderS_fg (s : Fin 4) {u : PhysicalTile 3 String} (h : FgTile u) :
    FgTile (Tile.Construction.Prefix.ProbeTailDrivers.renderS s u) :=
  seamRepairAll_fg (h.frame _)

theorem mem_zipWith_exists {α β γ : Type} (f : α → β → γ) :
    ∀ (l₁ : List α) (l₂ : List β) (m : γ), m ∈ List.zipWith f l₁ l₂ →
      ∃ a b, b ∈ l₂ ∧ m = f a b
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: l₁, b :: l₂, m, h => by
      rw [List.zipWith_cons_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨a, b, List.mem_cons_self, rfl⟩
      · obtain ⟨a', b', hb', rfl⟩ := mem_zipWith_exists f l₁ l₂ m h
        exact ⟨a', b', List.mem_cons_of_mem _ hb', rfl⟩

theorem pmS_fg (s : Fin 4) (x : Q6serGen.CKind × ℤ) :
    ∀ m ∈ Tile.Construction.Prefix.ProbeTailDrivers.pmS s x, FgTile m.2 := by
  intro m hm
  unfold Tile.Construction.Prefix.ProbeTailDrivers.pmS at hm
  obtain ⟨_, r, _, rfl⟩ := mem_zipWith_exists _ _ _ m hm
  exact renderS_fg s (chain_faces_fg r)

theorem routeS_fg (s : Fin 4) :
    ∀ (xs : List (Q6serGen.CKind × ℤ)), ∀ m ∈ Tile.Construction.Prefix.ProbeTailDrivers.routeS s xs,
        FgTile m.2
  | [], m, hm => by simp [Tile.Construction.Prefix.ProbeTailDrivers.routeS] at hm
  | x :: xs, m, hm => by
      rw [Tile.Construction.Prefix.ProbeTailDrivers.routeS, List.mem_append] at hm
      rcases hm with hm | hm
      · exact pmS_fg s x m hm
      · exact routeS_fg s xs m hm

theorem chainMoves_fg : FgMoves context.chainMoves := by
  intro m hm
  rw [Tile.Construction.Prefix.Source.ReceiverContext.chainMoves] at hm
  obtain ⟨move, hmove, rfl⟩ := List.mem_map.mp hm
  exact routeS_fg _ _ move hmove

#print axioms q6Moves_fg
#print axioms chainMoves_fg
#print axioms apexMove_fg
#print axioms claimTile_fg
#print axioms seamRepairAll_fg

end Tile.Construction.Prefix.ChainForeign
