/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Race.Labels

@[expose] public section


/-!
# The RACE55 base spelling is injective at every outgoing label

`Race55Source.baseSpell` spells nine label constructors.  An outgoing label (`IsOut`: bridge
edge, centre port, climb, RET_START edge, A entry, AIN edge) is recovered from its spelling:
`baseSpell_inj_out` says `baseSpell b' = baseSpell b → b' = b` for every `b'` when `IsOut b`.

The proof reads constructor heads, never an enumeration of labels: the first 11 characters
(`cls11`) separate the seven families `guide`, `reset`, `north`, `edge`, `R5-centre`,
`win-climb` and `ret[`; inside `ret[` the characters 12 and 14 separate the RET_START tuple,
the A entry and the AIN tuple; the parity letter and the decimal index
(`Tile.Construction.Race.ApexEdgeSep.repr_bracket_inj_string`) pin the parameters.  Only short
literal strings are decided.
-/

set_option autoImplicit false

namespace Tile.Construction.Race.Spell

open Tile.Construction.Race.Race55Source (BaseLabel parityName)
open Tile.Construction.Race.Labels

/-- A prefix of the first factor survives appending. -/
theorem take_of_eq_append {g P rest : String} (h : g = P ++ rest) (n : Nat)
    (hn : n ≤ P.toList.length) : g.toList.take n = P.toList.take n := by
  rw [h, String.toList_append, List.take_append_of_le_length hn]

/-- Two strings with differing literal prefixes differ. -/
theorem ne_of_take {a b P Q ra rb : String} (ha : a = P ++ ra) (hb : b = Q ++ rb) (n : Nat)
    (h1 : n ≤ P.toList.length) (h2 : n ≤ Q.toList.length)
    (hd : P.toList.take n ≠ Q.toList.take n) : a ≠ b := by
  intro hab
  apply hd
  rw [← take_of_eq_append ha n h1, ← take_of_eq_append hb n h2, hab]

/-- The first eleven characters of each constructor's spelling. -/
def cls11 : BaseLabel → String
  | .guideFork _ => "c43-r1-guid"
  | .resetTerminal _ => "c43-r1-rese"
  | .launchNorth _ => "c43-r1-nort"
  | .apexEdge _ _ => "c43-r1-edge"
  | .centre => "c43-r1-R5-c"
  | .climb => "c43-r1-win-"
  | .startEdge _ => "c43-r1-ret["
  | .aEntry => "c43-r1-ret["
  | .ainEdge0 => "c43-r1-ret["

theorem take11 (b : BaseLabel) :
    (Race55Source.baseSpell b).toList.take 11 = (cls11 b).toList := by
  cases b with
  | guideFork p =>
    rw [take_of_eq_append (P := "c43-r1-" ++ "guide-fork" ++ "[") (rest := _)
      (by simp only [Race55Source.baseSpell]; exact Tile.Construction.Family.FamNativeCentre.rlab_eq
              _ _) 11 (by decide)]
    simp only [cls11]; decide
  | resetTerminal p =>
    rw [take_of_eq_append (P := "c43-r1-" ++ "reset-start" ++ "[") (rest := _)
      (by simp only [Race55Source.baseSpell]; exact Tile.Construction.Family.FamNativeCentre.rlab_eq
              _ _) 11 (by decide)]
    simp only [cls11]; decide
  | launchNorth p =>
    rw [take_of_eq_append (P := "c43-r1-" ++ "north" ++ "[") (rest := _)
      (by simp only [Race55Source.baseSpell]; exact Tile.Construction.Family.FamNativeCentre.rlab_eq
              _ _) 11 (by decide)]
    simp only [cls11]; decide
  | apexEdge p k =>
    rw [take_of_eq_append (Tile.Construction.Family.FamNativeCentre.baseSpell_apexEdge p k) 11
        (by decide)]
    simp only [cls11]; decide
  | centre => rw [baseSpell_centre]; decide
  | climb => rw [baseSpell_climb]; decide
  | startEdge k =>
    rw [take_of_eq_append (baseSpell_startEdge k) 11 (by decide)]
    simp only [cls11]; decide
  | aEntry => rw [baseSpell_aEntry]; decide
  | ainEdge0 => rw [baseSpell_ainEdge0]; decide

/-- Equal spellings have equal constructor heads. -/
theorem cls11_eq {b b' : BaseLabel}
    (h : Race55Source.baseSpell b' = Race55Source.baseSpell b) : cls11 b' = cls11 b := by
  have h11 := congrArg (fun x : String => x.toList.take 11) h
  simp only [take11] at h11
  exact String.toList_injective h11

theorem parity_inj {p p' : Bool} {x x' : String}
    (h : parityName p' ++ x' = parityName p ++ x) : p' = p := by
  cases p' <;> cases p
  · rfl
  · exfalso
    have := congrArg (fun x : String => x.toList.head?) h
    simp [parityName] at this
  · exfalso
    have := congrArg (fun x : String => x.toList.head?) h
    simp [parityName] at this
  · rfl

theorem apexEdge_inj {p p' : Bool} {k k' : Fin 54}
    (h : Race55Source.baseSpell (.apexEdge p' k') = Race55Source.baseSpell (.apexEdge p k)) :
    p' = p ∧ k' = k := by
  rw [Tile.Construction.Family.FamNativeCentre.baseSpell_apexEdge,
      Tile.Construction.Family.FamNativeCentre.baseSpell_apexEdge,
    String.append_right_inj] at h
  have hp := parity_inj h
  subst hp
  rw [String.append_right_inj, String.append_right_inj] at h
  have h' : ("" : String) ++ (toString k'.val ++ ("]" ++ "")) =
      "" ++ (toString k.val ++ ("]" ++ "")) := by
    simpa only [String.empty_append, String.append_empty] using h
  exact ⟨rfl, Fin.ext (Tile.Construction.Race.ApexEdgeSep.repr_bracket_inj_string h').1⟩

theorem startEdge_inj {k k' : Fin 91}
    (h : Race55Source.baseSpell (.startEdge k') = Race55Source.baseSpell (.startEdge k)) :
    k' = k := by
  rw [baseSpell_startEdge, baseSpell_startEdge, String.append_right_inj] at h
  have h' : ("" : String) ++ (toString k'.val ++ ("]" ++ "")) =
      "" ++ (toString k.val ++ ("]" ++ "")) := by
    simpa only [String.empty_append, String.append_empty] using h
  exact Fin.ext (Tile.Construction.Race.ApexEdgeSep.repr_bracket_inj_string h').1

theorem startEdge_ne_aEntry (k : Fin 91) :
    Race55Source.baseSpell (.startEdge k) ≠ Race55Source.baseSpell .aEntry :=
  ne_of_take (Q := "c43-r1-ret[A,entry]") (rb := "") (baseSpell_startEdge k)
    (by rw [baseSpell_aEntry, String.append_empty])
    12 (by decide) (by decide) (by decide)

theorem startEdge_ne_ainEdge0 (k : Fin 91) :
    Race55Source.baseSpell (.startEdge k) ≠ Race55Source.baseSpell .ainEdge0 :=
  ne_of_take (Q := "c43-r1-ret[('Ain',),0]") (rb := "") (baseSpell_startEdge k)
    (by rw [baseSpell_ainEdge0, String.append_empty])
    14 (by decide) (by decide) (by decide)

theorem aEntry_ne_ainEdge0 :
    Race55Source.baseSpell .aEntry ≠ Race55Source.baseSpell .ainEdge0 := by
  rw [baseSpell_aEntry, baseSpell_ainEdge0]
  decide

/-- **Injectivity at an outgoing label.** -/
theorem baseSpell_inj_out {b b' : BaseLabel} (hb : IsOut b)
    (h : Race55Source.baseSpell b' = Race55Source.baseSpell b) : b' = b := by
  have hc := cls11_eq h
  cases b with
  | guideFork p => exact absurd hb (by simp [IsOut])
  | resetTerminal p => exact absurd hb (by simp [IsOut])
  | launchNorth p => exact absurd hb (by simp [IsOut])
  | apexEdge p k =>
    cases b' with
    | apexEdge p' k' =>
      obtain ⟨rfl, rfl⟩ := apexEdge_inj h
      rfl
    | _ => exact absurd hc (by simp only [cls11] <;> decide)
  | centre =>
    cases b' with
    | centre => rfl
    | _ => exact absurd hc (by simp only [cls11] <;> decide)
  | climb =>
    cases b' with
    | climb => rfl
    | _ => exact absurd hc (by simp only [cls11] <;> decide)
  | startEdge k =>
    cases b' with
    | startEdge k' => rw [startEdge_inj h]
    | aEntry => exact absurd h.symm (startEdge_ne_aEntry k)
    | ainEdge0 => exact absurd h.symm (startEdge_ne_ainEdge0 k)
    | _ => exact absurd hc (by simp only [cls11] <;> decide)
  | aEntry =>
    cases b' with
    | aEntry => rfl
    | startEdge k' => exact absurd h (startEdge_ne_aEntry k')
    | ainEdge0 => exact absurd h.symm aEntry_ne_ainEdge0
    | _ => exact absurd hc (by simp only [cls11] <;> decide)
  | ainEdge0 =>
    cases b' with
    | ainEdge0 => rfl
    | startEdge k' => exact absurd h (startEdge_ne_ainEdge0 k')
    | aEntry => exact absurd h aEntry_ne_ainEdge0
    | _ => exact absurd hc (by simp only [cls11] <;> decide)

end Tile.Construction.Race.Spell

#print axioms Tile.Construction.Race.Spell.take11
#print axioms Tile.Construction.Race.Spell.baseSpell_inj_out
