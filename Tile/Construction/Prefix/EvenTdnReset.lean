/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Prefix.EvenSourceLabels
import Tile.Construction.Passes.Tdn.Core
import Tile.Construction.Travel.TrvComponentOrient
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenTdnReset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

/-! ## Literal prefix separation -/

/-- `A` is a character prefix of `ℓ`. -/
private def Starts (A ℓ : String) : Prop := A.toList <+: ℓ.toList
private instance (A ℓ : String) : Decidable (Starts A ℓ) := by
  unfold Starts; infer_instance

/-- Two prefix-incomparable strings cannot be prefixes of one common string. -/
private theorem ne_of_starts {A B L R : String}
    (hAB : ¬ A.toList <+: B.toList) (hBA : ¬ B.toList <+: A.toList)
    (hL : Starts A L) (hR : Starts B R) (heq : L = R) : False := by
  have hA : A.toList <+: R.toList := heq ▸ hL
  rcases List.prefix_or_prefix_of_prefix hA hR with h | h
  · exact hAB h
  · exact hBA h

/-- A spelling whose exposed leading literal is prefix-incomparable with the TDN reset
start differs from that label. -/
private theorem reset_ne_of_starts {A L : String} {j : Tile.Construction.Passes.Tdn.Core.Pass}
    {q : Bool}
    (hAB : ¬ A.toList <+: ("c43-r1-reset-start[" : String).toList)
    (hBA : ¬ ("c43-r1-reset-start[" : String).toList <+: A.toList)
    (hL : Starts A L) :
    L ≠ Tile.Construction.Passes.Tdn.Core.resetStart j q := by
  intro heq
  exact ne_of_starts (A := A) (B := "c43-r1-reset-start[") hAB hBA hL
    (by dsimp only [Tile.Construction.Passes.Tdn.Core.resetStart]; unfold Starts; simp
            [String.append_assoc]) heq

example : Starts "c43-r1-north[north17[" ("c43-r1-north[north17[base," ++ "x") := by
  unfold Starts; simp [String.append_assoc]
example : Starts "abc" ("abc" ++ "def") := by
  unfold Starts; simp

example (x : String) : Starts "abc" (("ab" ++ "c") ++ x) := by
  unfold Starts; simp [String.append_assoc]

/-! ## The TDN key root -/

private theorem keyName_root (j : Tile.Construction.Passes.Tdn.Core.Pass) :
    (∃ r : String, Tile.Construction.Passes.Tdn.Core.keyName j = "T" ++ r) ∨
      Tile.Construction.Passes.Tdn.Core.keyName j = "Q6SER-land" := by
  unfold Tile.Construction.Passes.Tdn.Core.keyName
  split
  · exact Or.inl ⟨"DN" ++ toString (j.val + 1), by
      rw [← String.append_assoc, show ("T" ++ "DN" : String) = "TDN" by decide]⟩
  · exact Or.inr rfl

/-- A Q6E/`Q6SER` dormant reset label differs from every TDN reset start. -/
private theorem dormant_label_ne (par : Bool) (name : String)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (q : Bool) :
    ("c43-r1-reset-start[" ++ Tile.Construction.Prefix.Spelling.paritySpell par ++
      ",dormant-" ++ name ++ "]") ≠ Tile.Construction.Passes.Tdn.Core.resetStart j q := by
  cases q
  · -- q false
    rcases keyName_root j with ⟨r, hr⟩ | hr
    · -- T key
          cases par
          · -- par false
            intro heq
            have hL : Starts ("c43-r1-reset-start[e,dormant-")
                ("c43-r1-reset-start[" ++ Tile.Construction.Prefix.Spelling.paritySpell false ++
                ",dormant-" ++ name ++ "]") := by
              unfold Starts
              simp [String.append_assoc, Tile.Construction.Prefix.Spelling.paritySpell,
                  Bool.false_eq_true]
            have hR :
                Starts ("c43-r1-reset-start[e,T") (Tile.Construction.Passes.Tdn.Core.resetStart j
                false) := by
              dsimp only [Tile.Construction.Passes.Tdn.Core.resetStart,
                  Tile.Construction.Passes.Tdn.Core.parityName]
              rw [hr]
              try simp only [String.reduceAppend]
              unfold Starts; simp [String.append_assoc]
            exact ne_of_starts (A := "c43-r1-reset-start[e,dormant-")
                (B := "c43-r1-reset-start[e,T")
              (by decide) (by decide) hL hR heq
          · -- par true

            intro heq
            have hL : Starts ("c43-r1-reset-start[o,dormant-")
                ("c43-r1-reset-start[" ++ Tile.Construction.Prefix.Spelling.paritySpell true ++
                ",dormant-" ++ name ++ "]") := by
              unfold Starts
              simp [String.append_assoc, Tile.Construction.Prefix.Spelling.paritySpell,
                  Bool.false_eq_true]
            have hR :
                Starts ("c43-r1-reset-start[e,T") (Tile.Construction.Passes.Tdn.Core.resetStart j
                false) := by
              dsimp only [Tile.Construction.Passes.Tdn.Core.resetStart,
                  Tile.Construction.Passes.Tdn.Core.parityName]
              rw [hr]
              try simp only [String.reduceAppend]
              unfold Starts; simp [String.append_assoc]
            exact ne_of_starts (A := "c43-r1-reset-start[o,dormant-")
                (B := "c43-r1-reset-start[e,T")
              (by decide) (by decide) hL hR heq
    · -- Q6SER-land key
          cases par
          · -- par false
            intro heq
            have hL : Starts ("c43-r1-reset-start[e,dormant-")
                ("c43-r1-reset-start[" ++ Tile.Construction.Prefix.Spelling.paritySpell false ++
                ",dormant-" ++ name ++ "]") := by
              unfold Starts
              simp [String.append_assoc, Tile.Construction.Prefix.Spelling.paritySpell,
                  Bool.false_eq_true]
            have hR :
                Starts ("c43-r1-reset-start[e,Q6SER-l")
                (Tile.Construction.Passes.Tdn.Core.resetStart j false) := by
              dsimp only [Tile.Construction.Passes.Tdn.Core.resetStart,
                  Tile.Construction.Passes.Tdn.Core.parityName]
              rw [hr]
              try simp only [String.reduceAppend]
              unfold Starts; simp [String.append_assoc]
            exact ne_of_starts (A := "c43-r1-reset-start[e,dormant-")
                (B := "c43-r1-reset-start[e,Q6SER-l")
              (by decide) (by decide) hL hR heq
          · -- par true

            intro heq
            have hL : Starts ("c43-r1-reset-start[o,dormant-")
                ("c43-r1-reset-start[" ++ Tile.Construction.Prefix.Spelling.paritySpell true ++
                ",dormant-" ++ name ++ "]") := by
              unfold Starts
              simp [String.append_assoc, Tile.Construction.Prefix.Spelling.paritySpell,
                  Bool.false_eq_true]
            have hR :
                Starts ("c43-r1-reset-start[e,Q6SER-l")
                (Tile.Construction.Passes.Tdn.Core.resetStart j false) := by
              dsimp only [Tile.Construction.Passes.Tdn.Core.resetStart,
                  Tile.Construction.Passes.Tdn.Core.parityName]
              rw [hr]
              try simp only [String.reduceAppend]
              unfold Starts; simp [String.append_assoc]
            exact ne_of_starts (A := "c43-r1-reset-start[o,dormant-")
                (B := "c43-r1-reset-start[e,Q6SER-l")
              (by decide) (by decide) hL hR heq
  · -- q true
    rcases keyName_root j with ⟨r, hr⟩ | hr
    · -- T key
          cases par
          · -- par false
            intro heq
            have hL : Starts ("c43-r1-reset-start[e,dormant-")
                ("c43-r1-reset-start[" ++ Tile.Construction.Prefix.Spelling.paritySpell false ++
                ",dormant-" ++ name ++ "]") := by
              unfold Starts
              simp [String.append_assoc, Tile.Construction.Prefix.Spelling.paritySpell,
                  Bool.false_eq_true]
            have hR :
                Starts ("c43-r1-reset-start[o,T") (Tile.Construction.Passes.Tdn.Core.resetStart j
                true) := by
              dsimp only [Tile.Construction.Passes.Tdn.Core.resetStart,
                  Tile.Construction.Passes.Tdn.Core.parityName]
              rw [hr]
              try simp only [String.reduceAppend]
              unfold Starts; simp [String.append_assoc]
            exact ne_of_starts (A := "c43-r1-reset-start[e,dormant-")
                (B := "c43-r1-reset-start[o,T")
              (by decide) (by decide) hL hR heq
          · -- par true

            intro heq
            have hL : Starts ("c43-r1-reset-start[o,dormant-")
                ("c43-r1-reset-start[" ++ Tile.Construction.Prefix.Spelling.paritySpell true ++
                ",dormant-" ++ name ++ "]") := by
              unfold Starts
              simp [String.append_assoc, Tile.Construction.Prefix.Spelling.paritySpell,
                  Bool.false_eq_true]
            have hR :
                Starts ("c43-r1-reset-start[o,T") (Tile.Construction.Passes.Tdn.Core.resetStart j
                true) := by
              dsimp only [Tile.Construction.Passes.Tdn.Core.resetStart,
                  Tile.Construction.Passes.Tdn.Core.parityName]
              rw [hr]
              try simp only [String.reduceAppend]
              unfold Starts; simp [String.append_assoc]
            exact ne_of_starts (A := "c43-r1-reset-start[o,dormant-")
                (B := "c43-r1-reset-start[o,T")
              (by decide) (by decide) hL hR heq
    · -- Q6SER-land key
          cases par
          · -- par false
            intro heq
            have hL : Starts ("c43-r1-reset-start[e,dormant-")
                ("c43-r1-reset-start[" ++ Tile.Construction.Prefix.Spelling.paritySpell false ++
                ",dormant-" ++ name ++ "]") := by
              unfold Starts
              simp [String.append_assoc, Tile.Construction.Prefix.Spelling.paritySpell,
                  Bool.false_eq_true]
            have hR :
                Starts ("c43-r1-reset-start[o,Q6SER-l")
                (Tile.Construction.Passes.Tdn.Core.resetStart j true) := by
              dsimp only [Tile.Construction.Passes.Tdn.Core.resetStart,
                  Tile.Construction.Passes.Tdn.Core.parityName]
              rw [hr]
              try simp only [String.reduceAppend]
              unfold Starts; simp [String.append_assoc]
            exact ne_of_starts (A := "c43-r1-reset-start[e,dormant-")
                (B := "c43-r1-reset-start[o,Q6SER-l")
              (by decide) (by decide) hL hR heq
          · -- par true

            intro heq
            have hL : Starts ("c43-r1-reset-start[o,dormant-")
                ("c43-r1-reset-start[" ++ Tile.Construction.Prefix.Spelling.paritySpell true ++
                ",dormant-" ++ name ++ "]") := by
              unfold Starts
              simp [String.append_assoc, Tile.Construction.Prefix.Spelling.paritySpell,
                  Bool.false_eq_true]
            have hR :
                Starts ("c43-r1-reset-start[o,Q6SER-l")
                (Tile.Construction.Passes.Tdn.Core.resetStart j true) := by
              dsimp only [Tile.Construction.Passes.Tdn.Core.resetStart,
                  Tile.Construction.Passes.Tdn.Core.parityName]
              rw [hr]
              try simp only [String.reduceAppend]
              unfold Starts; simp [String.append_assoc]
            exact ne_of_starts (A := "c43-r1-reset-start[o,dormant-")
                (B := "c43-r1-reset-start[o,Q6SER-l")
              (by decide) (by decide) hL hR heq

/-- The reset-start spelling's comma/dormant literal grouping is only associativity. -/
private theorem dormant_combine (p : Bool) (s : String) :
    ((("c43-r1-reset-start[" ++ Tile.Construction.Prefix.Spelling.paritySpell p) ++ ",") ++
      ("dormant-" ++ s)) ++ "]" =
    ("c43-r1-reset-start[" ++ Tile.Construction.Prefix.Spelling.paritySpell p ++
      ",dormant-" ++ s ++ "]") := by
  apply String.toList_injective
  simp only [String.toList_append, String.toList_ofList, List.append_assoc]
  rfl

/-! ## The Q6SER station spelling -/

/-- Every typed Q6SER station spelling differs from every TDN reset start. -/
private theorem labelSpell_reset_ne (l : Tile.Construction.Prefix.PrefixStructuralReader.Label)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (q : Bool) :
    Tile.Construction.Prefix.Spelling.labelSpell l ≠
      Tile.Construction.Passes.Tdn.Core.resetStart j q := by
  cases l with
  | north g =>
    cases g <;> dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
      Tile.Construction.Prefix.Spelling.northPortSpell,
      Tile.Construction.Prefix.Spelling.northBase]
    all_goals
      intro heq
      exact reset_ne_of_starts (A := "c43-r1-north[north17[")
        (by decide) (by decide)
        (by unfold Starts; simp [String.append_assoc]) heq
  | downDown g =>
    dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
    intro heq
    exact reset_ne_of_starts (A := "z9-down[z9-down[")
      (by decide) (by decide)
      (by unfold Starts; simp [String.append_assoc]) heq
  | entryRoute =>
    dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-Q6SER[entry-route]")
      (by decide) (by decide)
      (by unfold Starts; simp [String.append_assoc]) heq
  | guide p s port =>
    cases port
    · dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
        Tile.Construction.Prefix.Spelling.guidePortSpell]
      intro heq
      exact reset_ne_of_starts (A := "c43-r1-guide-in[")
        (by decide) (by decide)
        (by unfold Starts; simp [String.append_assoc]) heq
    · dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
        Tile.Construction.Prefix.Spelling.guidePortSpell]
      intro heq
      exact reset_ne_of_starts (A := "c43-r1-edge[guide,")
        (by decide) (by decide)
        (by unfold Starts; simp [String.append_assoc]) heq
    · dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
        Tile.Construction.Prefix.Spelling.guidePortSpell]
      intro heq
      exact reset_ne_of_starts (A := "c43-r1-guide-fork[")
        (by decide) (by decide)
        (by unfold Starts; simp [String.append_assoc]) heq
  | doubleIn p s b =>
    dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-Q6SER-double-in[")
      (by decide) (by decide)
      (by unfold Starts; simp [String.append_assoc]) heq
  | doubleOut p s b =>
    dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-Q6SER-double-out[")
      (by decide) (by decide)
      (by unfold Starts; simp [String.append_assoc]) heq
  | doubleEdge p s b i =>
    dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-edge[Q6SER,double-store,")
      (by decide) (by decide)
      (by unfold Starts; simp [String.append_assoc]) heq
  | markIn p s =>
    dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-Q6SEAL-mark[")
      (by decide) (by decide)
      (by unfold Starts; simp [String.append_assoc]) heq
  | markEdge p s i =>
    dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-edge[Q6SEAL,mark,")
      (by decide) (by decide)
      (by unfold Starts; simp [String.append_assoc]) heq
  | backwriteIn =>
    dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-Q6SER[backwrite,o,in]")
      (by decide) (by decide)
      (by unfold Starts; simp [String.append_assoc]) heq
  | backwriteEdge i =>
    dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-edge[Q6SER,backwrite,o,")
      (by decide) (by decide)
      (by unfold Starts; simp [String.append_assoc]) heq
  | backwriteResume =>
    dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-Q6SER[backwrite,o,resume]")
      (by decide) (by decide)
      (by unfold Starts; simp [String.append_assoc]) heq
  | resetStart p key =>
    cases key with
    | complete =>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
        Tile.Construction.Prefix.Spelling.resetKeySpell]
      fin_cases j <;> cases p <;> cases q <;> decide
    | dormant s =>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
        Tile.Construction.Prefix.Spelling.resetKeySpell]
      rw [dormant_combine p (Tile.Construction.Prefix.State.sourceName s)]
      exact dormant_label_ne p (Tile.Construction.Prefix.State.sourceName s) j q

/-- The even station spelling differs from the TDN reset start: the two BACKWRITE literals
are added to the Q6SER grammar. -/
private theorem evenSpell_reset_ne (l : Tile.Construction.Prefix.PrefixStructuralReader.Label)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (q : Bool) :
    Tile.Construction.Prefix.EvenStation.evenSpell l ≠
      Tile.Construction.Passes.Tdn.Core.resetStart j q := by
  cases l with
  | backwriteIn =>
    dsimp only [Tile.Construction.Prefix.EvenStation.evenSpell,
      Tile.Construction.Prefix.EvenStation.backwriteIn]
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-Q6SER[backwrite,e,in]")
      (by decide) (by decide) (by unfold Starts; simp) heq
  | backwriteResume =>
    dsimp only [Tile.Construction.Prefix.EvenStation.evenSpell,
      Tile.Construction.Prefix.EvenStation.backwriteResume]
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-Q6SER[backwrite,e,resume]")
      (by decide) (by decide) (by unfold Starts; simp) heq
  | _ =>
    simpa only [Tile.Construction.Prefix.EvenStation.evenSpell] using
      labelSpell_reset_ne _ j q

/-- The repaired even BACKWRITE edge labels differ from every TDN reset start. -/
private theorem backwriteEdge_reset_ne (i : Nat) (j : Tile.Construction.Passes.Tdn.Core.Pass)
    (q : Bool) :
    Tile.Construction.Prefix.EvenStation.backwriteEdge i ≠
      Tile.Construction.Passes.Tdn.Core.resetStart j q := by
  dsimp only [Tile.Construction.Prefix.EvenStation.backwriteEdge]
  intro heq
  exact reset_ne_of_starts (A := "c43-r1-edge[Q6SER,backwrite,e,")
    (by decide) (by decide) (by unfold Starts; simp [String.append_assoc]) heq

/-- Every face label of an even station piece differs from every TDN reset start. -/
private theorem stationPiece_reset_ne (s : Tile.Construction.Prefix.State.State)
    (b : Bool) (q0 : Position 3) (t : PhysicalTile 3 String)
    (hm : (q0, t) ∈ Tile.Construction.Prefix.EvenStation.stationPiece s b)
    (e : Direction 3) (ℓ : String) (h : t e = some ℓ)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (q : Bool) : ℓ ≠
        Tile.Construction.Passes.Tdn.Core.resetStart j q := by
  simp only [Tile.Construction.Prefix.EvenStation.stationPiece, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨⟨q1, t1⟩, -, he⟩ := List.mem_map.mp hm
    cases he
    obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact evenSpell_reset_ne l j q
  · obtain ⟨i, -, he⟩ := List.mem_map.mp
      (Tile.Construction.Prefix.PrefixeTypedEven.mem_ite_nil hm)
    cases he
    exact Tile.Construction.Prefix.PrefixeTypedEven.detour_cases
      (fun ℓ => ℓ ≠ Tile.Construction.Passes.Tdn.Core.resetStart j q)
      (evenSpell_reset_ne .backwriteIn j q)
      (evenSpell_reset_ne .backwriteResume j q)
      (fun k => backwriteEdge_reset_ne k j q) i e ℓ h
  · obtain ⟨⟨q1, t1⟩, -, he⟩ := List.mem_map.mp hm
    cases he
    obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact evenSpell_reset_ne l j q

/-- Every face label of the typed even station family differs from every TDN reset start. -/
private theorem station_reset_ne (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.EvenStation.family.stock)
    (e : Direction 3) (ℓ : String) (h : t e = some ℓ)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (q : Bool) : ℓ ≠
        Tile.Construction.Passes.Tdn.Core.resetStart j q := by
  change t ∈ Tile.Construction.Prefix.EvenStation.recipe.family.stock at ht
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
    Tile.Construction.Prefix.Index.Recipe.mem_stock_iff] at ht
  obtain ⟨i, rfl⟩ := ht
  let cell := (Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2)[i.2.val]
  have hm : cell ∈ Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2 :=
    List.getElem_mem i.2.isLt
  exact stationPiece_reset_ne i.1.1 i.1.2 cell.1 cell.2 hm e ℓ h j q

/-- Every typed PROBE spelling differs from every TDN reset start. -/
private theorem probeSpell_reset_ne (l : Tile.Construction.Prefix.ProbeReader.Label)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (q : Bool) :
    Tile.Construction.Prefix.ProbeReader.labelSpell l ≠
      Tile.Construction.Passes.Tdn.Core.resetStart j q := by
  cases l with
  | north g =>
    cases g <;> dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
      Tile.Construction.Prefix.ProbeReader.northPortSpell,
      Tile.Construction.Prefix.ProbeReader.northBase]
    all_goals
      intro heq
      exact reset_ne_of_starts (A := "c43-r1-north[north17[")
        (by decide) (by decide)
        (by unfold Starts; simp [String.append_assoc]) heq
  | guide p s port =>
    cases port
    · dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
        Tile.Construction.Prefix.ProbeReader.guidePortSpell]
      intro heq
      exact reset_ne_of_starts (A := "c43-r1-guide-in[")
        (by decide) (by decide)
        (by unfold Starts; simp [String.append_assoc]) heq
    · dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
        Tile.Construction.Prefix.ProbeReader.guidePortSpell]
      intro heq
      exact reset_ne_of_starts (A := "c43-r1-edge[guide,")
        (by decide) (by decide)
        (by unfold Starts; simp [String.append_assoc]) heq
    · dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
        Tile.Construction.Prefix.ProbeReader.guidePortSpell]
      intro heq
      exact reset_ne_of_starts (A := "c43-r1-guide-fork[")
        (by decide) (by decide)
        (by unfold Starts; simp [String.append_assoc]) heq
  | resetStart p key =>
    cases key with
    | continueKey =>
      dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
        Tile.Construction.Prefix.ProbeReader.resetKeySpell]
      fin_cases j <;> cases p <;> cases q <;> decide
    | terminalKey =>
      dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
        Tile.Construction.Prefix.ProbeReader.resetKeySpell]
      fin_cases j <;> cases p <;> cases q <;> decide
    | dormant s =>
      dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
        Tile.Construction.Prefix.ProbeReader.resetKeySpell]
      have hpar : Tile.Construction.Prefix.ProbeReader.paritySpell p =
          Tile.Construction.Prefix.Spelling.paritySpell p := rfl
      rw [hpar, dormant_combine p (Tile.Construction.Prefix.ProbeState.sourceName s)]
      exact dormant_label_ne p (Tile.Construction.Prefix.ProbeState.sourceName s) j q

/-- A `#side0`-tagged label is never a TDN reset start (the endings differ). -/
private theorem side0_ne_reset (a : String) (j : Tile.Construction.Passes.Tdn.Core.Pass)
    (q : Bool) :
    a ++ "#side0" ≠ Tile.Construction.Passes.Tdn.Core.resetStart j q := by
  intro h
  have hlast := congrArg (fun s => s.toList.getLast?) h
  have hL : (a ++ "#side0").toList.getLast? = some '0' := by
    rw [String.toList_append, List.getLast?_append]
    rfl
  have hR : (Tile.Construction.Passes.Tdn.Core.resetStart j q).toList.getLast? = some ']' := by
    fin_cases j <;> cases q <;> decide
  rw [hL, hR] at hlast
  exact absurd (Option.some.inj hlast) (by decide)

/-- Every PROBE reset port differs from every TDN reset start. -/
private theorem resetPort_reset_ne (p : Tile.Construction.Prefix.ProbeResetLN.Port)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (q : Bool) :
    Tile.Construction.Prefix.ProbeResetLN.spell p ≠
      Tile.Construction.Passes.Tdn.Core.resetStart j q := by
  cases p with
  | edge p ph i =>
    dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell,
      Tile.Construction.Prefix.ProbeResetLN.phaseStem]
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-edge[")
      (by decide) (by decide) (by unfold Starts; simp [String.append_assoc]) heq
  | continueIn p =>
    dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
    fin_cases j <;> cases p <;> cases q <;> decide
  | terminalIn p =>
    dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
    fin_cases j <;> cases p <;> cases q <;> decide
  | tailFork p =>
    dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-reset-tail-fork[")
      (by decide) (by decide) (by unfold Starts; simp [String.append_assoc]) heq
  | lower p first =>
    dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-reset-lower[")
      (by decide) (by decide) (by unfold Starts; simp [String.append_assoc]) heq
  | westIn p =>
    dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-reset-west-in[")
      (by decide) (by decide) (by unfold Starts; simp [String.append_assoc]) heq
  | arrive p =>
    dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-reset-arrive[")
      (by decide) (by decide) (by unfold Starts; simp [String.append_assoc]) heq
  | upper p =>
    dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-reset-upper[")
      (by decide) (by decide) (by unfold Starts; simp [String.append_assoc]) heq
  | launch p =>
    dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
    exact probeSpell_reset_ne _ j q
  | r2 =>
    dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-r2-port[]")
      (by decide) (by decide) (by unfold Starts; simp) heq

/-- Every retained even seal port differs from every TDN reset start. -/
private theorem sealSpell_reset_ne (p : Tile.Construction.Prefix.SealLN.Port)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (q : Bool) :
    Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p ≠
      Tile.Construction.Passes.Tdn.Core.resetStart j q := by
  cases p with
  | edge ph i =>
    show ("c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," ++
      Tile.Construction.Prefix.SealLN.phaseName ph ++ "," ++ toString i ++ "]]") ≠
        Tile.Construction.Passes.Tdn.Core.resetStart j q
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-Q6SEAL-even[")
      (by decide) (by decide) (by unfold Starts; simp [String.append_assoc]) heq
  | forkIn =>
    show ("c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[fork-in]]") ≠
      Tile.Construction.Passes.Tdn.Core.resetStart j q
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-Q6SEAL-even[")
      (by decide) (by decide) (by unfold Starts; simp) heq
  | continuePort =>
    show ("c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[continue]]") ≠
      Tile.Construction.Passes.Tdn.Core.resetStart j q
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-Q6SEAL-even[")
      (by decide) (by decide) (by unfold Starts; simp) heq
  | stopPort =>
    show ("c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[stop]]") ≠
      Tile.Construction.Passes.Tdn.Core.resetStart j q
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-Q6SEAL-even[")
      (by decide) (by decide) (by unfold Starts; simp) heq
  | originalReset =>
    show "c43-r1-reset-start[e,Q6SER-complete]" ≠ Tile.Construction.Passes.Tdn.Core.resetStart j q
    fin_cases j <;> cases q <;> decide
  | directReturn =>
    show "c43-r1-Q6SER-direct-return-even[to-q0]" ≠ Tile.Construction.Passes.Tdn.Core.resetStart j q
    intro heq
    exact reset_ne_of_starts (A := "c43-r1-Q6SER-direct-return-even[")
      (by decide) (by decide) (by unfold Starts; simp) heq
  | launch =>
    show Tile.Construction.Prefix.ProbeReader.labelSpell
      (.north (.lo true .head 3)) ≠ Tile.Construction.Passes.Tdn.Core.resetStart j q
    exact probeSpell_reset_ne _ j q

/-- Every retained even seal face label differs from every TDN reset start. -/
private theorem seal_reset_ne (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.stock)
    (d : Direction 3) (ℓ : String) (h : t d = some ℓ)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (q : Bool) : ℓ ≠
        Tile.Construction.Passes.Tdn.Core.resetStart j q := by
  obtain ⟨r, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change (Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces r d).map
    Tile.Construction.Prefix.Lo3PrefixEven.sealSpell = some ℓ at h
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact sealSpell_reset_ne p j q

/-- Every repaired PROBE station face label differs from every TDN reset start. -/
private theorem probeStation_reset_ne (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock)
    (d : Direction 3) (ℓ : String) (h : t d = some ℓ)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (q : Bool) : ℓ ≠
        Tile.Construction.Passes.Tdn.Core.resetStart j q := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change Tile.Construction.FrameZero.Probe.repair
    (Tile.Construction.Prefix.ProbeReader.physicalSpell
      (Tile.Construction.Prefix.ProbeFamily.stationFamily.gen i)) d = some ℓ at h
  generalize Tile.Construction.Prefix.ProbeFamily.stationFamily.gen i = a at h
  rcases Tile.Construction.Prefix.PrefixeTypedProbe.repair_face _ _ _ h with h' | ⟨ℓ0, h', rfl⟩
  · obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp h'
    exact probeSpell_reset_ne l j q
  · exact side0_ne_reset ℓ0 j q

/-- Every retained PROBE reset role differs from every TDN reset start. -/
private theorem probeReset_reset_ne (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock)
    (d : Direction 3) (ℓ : String) (h : t d = some ℓ)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (q : Bool) : ℓ ≠
        Tile.Construction.Passes.Tdn.Core.resetStart j q := by
  obtain ⟨r, -, rfl⟩ :=
    (Tile.Construction.FrameZero.Probe.mem_reset_stock t).mp ht
  change (Tile.Construction.Prefix.ProbeResetLN.typedFaces r d).map
    Tile.Construction.Prefix.ProbeResetLN.spell = some ℓ at h
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact resetPort_reset_ne p j q

/-- No face label of the typed Q6E source union is a TDN reset start. -/
private theorem sourceBase_reset_ne (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock)
    (d : Direction 3) (ℓ : String) (h : t d = some ℓ)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (q : Bool) : ℓ ≠
        Tile.Construction.Passes.Tdn.Core.resetStart j q := by
  rcases (Tile.Construction.Prefix.PrefixeTypedFamily.mem_base_stock t).mp ht with
    ht | ht | ht | ht
  · exact station_reset_ne t ht d ℓ h j q
  · exact seal_reset_ne t ht d ℓ h j q
  · exact probeStation_reset_ne t ht d ℓ h j q
  · exact probeReset_reset_ne t ht d ℓ h j q

/-- A TDN reset start ends in `]`. -/
private theorem resetStart_endsBr (j : Tile.Construction.Passes.Tdn.Core.Pass) (q : Bool) :
    Tile.Construction.Travel.TrvStationOrient.EndsBr
      (Tile.Construction.Passes.Tdn.Core.resetStart j q) := by
  unfold Tile.Construction.Travel.TrvStationOrient.EndsBr
  fin_cases j <;> cases q <;> decide

/-- A `#side0`-tagged label is frame-safe: its second-to-last character is not `F`. -/
private theorem side0_frameSafe (a : String) :
    Tile.Construction.Travel.TrvComponentOrient.FrameSafe (a ++ "#side0") := by
  right
  rw [String.toList_append, List.reverse_append]
  simp

/-- A Q6E source face label is frame-safe. -/
private theorem sourceLabel_frameSafe (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock)
    (d : Direction 3) (ℓ : String) (h : t d = some ℓ) :
    Tile.Construction.Travel.TrvComponentOrient.FrameSafe ℓ := by
  rcases Tile.Construction.Prefix.EvenSourceLabels.base_closed t ht d ℓ h with hc | ⟨a, rfl⟩
  · exact Or.inl hc
  · exact side0_frameSafe a

/-- No TDN reset start is a face label of the original Q6E source, at any frame. -/
theorem q6e_tdn_reset_ne (jf f : Fin 4) (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (i : (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily jf).Index) :
    (Tile.Construction.Prefix.Lo3PrefixEven.sourceFamily jf).gen i
        (Tile.Construction.Travel.TrvStationOrient.rot f
          Tile.Checker.TreeStock.ym) ≠
      some (Tile.Construction.Frames.Frozen.label f
        (Tile.Construction.Passes.Tdn.Core.resetStart j p)) := by
  intro hface
  obtain ⟨t, ht, d, ℓ, hℓ, heq⟩ :=
    Tile.Construction.Prefix.EvenSourceLabels.family_face jf i _ _ hface
  have hsrc : Tile.Construction.Travel.TrvComponentOrient.FrameSafe
      (Tile.Construction.Passes.Tdn.Core.resetStart j p) := Or.inl (resetStart_endsBr j p)
  have hℓfs : Tile.Construction.Travel.TrvComponentOrient.FrameSafe ℓ :=
    sourceLabel_frameSafe t ht d ℓ hℓ
  obtain ⟨-, hbase⟩ :=
    Tile.Construction.Travel.TrvComponentOrient.frame_eq hsrc hℓfs heq
  exact sourceBase_reset_ne t ht d ℓ hℓ j p hbase.symm

#check @q6e_tdn_reset_ne
#print axioms q6e_tdn_reset_ne

#check @station_reset_ne
#check @labelSpell_reset_ne

end Tile.Construction.Prefix.EvenTdnReset
