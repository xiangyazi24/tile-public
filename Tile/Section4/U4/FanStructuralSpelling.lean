/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralStation
public import Tile.Section4.U4.FanStructuralCore
public import Std.Data.String.ToNat

@[expose] public section


/-!
Source spelling of the structured FAN glue algebra. The typed `Label` is the
primary Lean glue; this serialization is used for an external source diff and
for the eventual common-platform relabel. Blank faces remain `none` under
`Option.map` and the two BF0 launch wires retain their shared source names.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralSpelling

open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.FanStructuralCore

def sourceTuple (tr : Transition) : String :=
  paritySpell tr.parity ++ "," ++ stateSourceName tr.parity tr.current ++ "," ++
    bitSpell tr.readBit ++ "," ++ bitSpell tr.writtenBit ++ "," ++
    stateSourceName tr.parity tr.next

def storeEdgeSpell : StoreEdge → String
  | .saSa2 => "sa-sa2"
  | .saSb => "sa-sb"
  | .sbSc => "sb-sc"

def northBase (raw : String) : String :=
  "c43-r1-FAN0:north[north17[base," ++ raw ++ "]]"

def northPortSpell : NorthPort → String
  | .lo p s n => northBase <|
      "lo[" ++ paritySpell p ++ "," ++ stateSourceName p s ++ "," ++ toString n ++ "]"
  | .ln p s n => northBase <|
      "ln[" ++ paritySpell p ++ "," ++ stateSourceName p s ++ "," ++ toString n.val ++ "]"
  | .bi p s => northBase <| "bi[" ++ paritySpell p ++ "," ++ stateSourceName p s ++ "]"
  | .cp p s => northBase <| "cp[" ++ paritySpell p ++ "," ++ stateSourceName p s ++ "]"
  | .branch p s b => northBase <| "branch[" ++ paritySpell p ++ "," ++
      stateSourceName p s ++ "," ++ bitSpell b ++ "]"
  | .q p s b => northBase <| "q[" ++ paritySpell p ++ "," ++
      stateSourceName p s ++ "," ++ bitSpell b ++ "]"
  | .d p s b => northBase <| "d[" ++ paritySpell p ++ "," ++
      stateSourceName p s ++ "," ++ bitSpell b ++ "]"
  | .sa p s b => northBase <| "sa[" ++ paritySpell p ++ "," ++
      stateSourceName p s ++ "," ++ bitSpell b ++ "]"
  | .store tr edge => northBase <|
      "store[" ++ sourceTuple tr ++ "," ++ storeEdgeSpell edge ++ "]"
  | .northPath tr edge => northBase <|
      "np[" ++ sourceTuple tr ++ "," ++ toString edge ++ "]"
  | .evenJog tr edge => northBase <|
      "even-jog[" ++ sourceTuple tr ++ "," ++ toString edge.val ++ "]"
  | .evenDrop tr edge => northBase <|
      "even-drop[" ++ sourceTuple tr ++ "," ++ toString edge.val ++ "]"
  | .oddRepair tr edge => northBase <|
      "odd-repair[" ++ sourceTuple tr ++ "," ++ toString edge ++ "]"
  | .returnPath tr edge => northBase <|
      "return[" ++ sourceTuple tr ++ "," ++ toString edge ++ "]"
  | .bridge tr number outgoing =>
      "c43-r1-FAN0:north[north17[bridge," ++ sourceTuple tr ++ "," ++
        toString number.val ++ "," ++ (if outgoing then "out" else "in") ++ "]]"

def guidePortSpell (p : Parity) (s : State) : GuidePort → String
  | .entrance => "c43-r1-FAN0:guide-in[" ++ paritySpell p ++ "," ++ stateName s ++ "]"
  | .edge i => "c43-r1-FAN0:edge[guide," ++ paritySpell p ++ "," ++
      stateName s ++ "," ++ toString i.val ++ "]"
  | .fork => "c43-r1-FAN0:guide-fork[" ++ paritySpell p ++ "," ++ stateName s ++ "]"

def excursionPortSpell (p : Parity) (s : State) (b : Bool) : ExcursionPort → String
  | .entrance => "c43-r1-FAN0:fanx-in[" ++ paritySpell p ++ "," ++
      stateName s ++ "," ++ bitSpell b ++ "]"
  | .edge i => "c43-r1-FAN0:edge[fanx," ++ paritySpell p ++ "," ++
      stateName s ++ "," ++ bitSpell b ++ "," ++ toString i ++ "]"
  | .exit => "c43-r1-FAN0:fanx-out[" ++ paritySpell p ++ "," ++
      stateName s ++ "," ++ bitSpell b ++ "]"

def resetKeySpell : ResetKey → String
  | .live => "FAN0.OUT"
  | .dormant s => "dormant-" ++ stateName s

def routePortSpell (p : Parity) : RoutePort → String
  | .tailEdge i => "c43-r1-FAN0:edge[tail," ++ paritySpell p ++ "," ++
      toString i ++ "]#FAN0.OUT"
  | .tailFork => "c43-r1-FAN0:reset-tail-fork[" ++ paritySpell p ++ "]#FAN0.OUT"
  | .lowerStart first => "c43-r1-FAN0:reset-lower[" ++ paritySpell p ++
      "," ++ (if first then "first" else "middle") ++ "]#FAN0.OUT"
  | .upperStart => "c43-r1-FAN0:reset-upper[" ++ paritySpell p ++ "]#FAN0.OUT"
  | .lowerEdge first i => "c43-r1-FAN0:edge[fanlower," ++ paritySpell p ++
      "," ++ (if first then "first" else "middle") ++ "," ++
      toString i ++ "]#FAN0.OUT"
  | .headEdge i => "c43-r1-FAN0:edge[fanhead," ++ paritySpell p ++
      "," ++ toString i ++ "]#FAN0.OUT"

def spell : Label → String
  | .north g => northPortSpell g
  | .guide p s g => guidePortSpell p s g
  | .excursion p s b g => excursionPortSpell p s b g
  | .resetStart p key => "c43-r1-FAN0:reset-start[" ++ paritySpell p ++
      "," ++ resetKeySpell key ++ "]"
  | .west p g => westPortSpell p g
  | .route p g => routePortSpell p g
  | .gateWire p k => gateWireSpell p k
  | .bfLaunch p => "c43-r1-BF0:north[north17[base,lo[" ++
      paritySpell p ++ "," ++ paritySpell p ++ ":kH.out,3]]]"
  | .bfReaderStart p => "c43-r1-BF0:north[north17[base,ln[" ++
      paritySpell p ++ "," ++ paritySpell p ++ ":kH.out,0]]]"

def spellTile (t : PhysicalTile 3 Label) : PhysicalTile 3 String :=
  fun e => (t e).map spell

end Tile.Section4.U4.FanStructuralSpelling

#check @Tile.Section4.U4.FanStructuralSpelling.spellTile

/-!
The source west connector uses three disjoint spelling forms: reset entry,
indexed interior edge, and reset arrival. This file recovers the semantic
parity and port from an equal physical String label without enumerating the
29 edge indices. It supports transport of structural west receiver fibres.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralWestSpelling

open Tile.Section4.U4.FanStructuralCore

theorem paritySpell_injective : Function.Injective paritySpell := by
  intro p q h
  cases p <;> cases q <;> simp [paritySpell] at h ⊢

private theorem take20_fixed_prefix (headChars tailChars : String)
    (h : 20 ≤ headChars.toList.length) :
    (headChars ++ tailChars).toList.take 20 = headChars.toList.take 20 := by
  rw [String.toList_append, List.take_append_of_le_length h]

private theorem fixed_prefixes_disjoint (a b x y : String)
    (ha : 20 ≤ a.toList.length) (hb : 20 ≤ b.toList.length)
    (hne : a.toList.take 20 ≠ b.toList.take 20) : a ++ x ≠ b ++ y := by
  intro heq
  have ht := congrArg (fun s : String => s.toList.take 20) heq
  rw [take20_fixed_prefix a x ha, take20_fixed_prefix b y hb] at ht
  exact hne ht

private theorem parity_e_o_disjoint (x y : String) : "e" ++ x ≠ "o" ++ y := by
  intro heq
  have hh := congrArg (fun s : String => s.toList.head?) heq
  simp [String.toList_append] at hh

private theorem parity_o_e_disjoint (x y : String) : "o" ++ x ≠ "e" ++ y := by
  intro heq
  exact parity_e_o_disjoint y x heq.symm

/-- Equal source west labels have the same parity and semantic connector
port. Distinct static prefixes separate the three constructors; the index
in an interior edge is recovered by cancellation and decimal uniqueness. -/
theorem westPortSpell_injective :
    Function.Injective (fun x : Parity × WestPort => westPortSpell x.1 x.2) := by
  rintro ⟨p, w⟩ ⟨q, v⟩ h

  /- Cancel a common String prefix and suffix without converting the
     variable middle to a character list.  Note the API names:
       append_left_inj  cancels a common right suffix;
       append_right_inj cancels a common left prefix. -/
  have cancelBoth {pre a b post : String}
      (h' : pre ++ a ++ post = pre ++ b ++ post) : a = b := by
    have hs : (pre ++ a) ++ post = (pre ++ b) ++ post := by
      simpa only [String.append_assoc] using h'
    exact (String.append_right_inj pre).mp
      ((String.append_left_inj post).mp hs)

  cases w with
  | entrance =>
      cases v with
      | entrance =>
          unfold westPortSpell at h
          have hp : paritySpell p = paritySpell q := by
            exact cancelBoth (pre := "c43-r1-FAN0:reset-west-in[")
              (post := "]#FAN0.OUT") h
          cases paritySpell_injective hp
          rfl

      | edge j =>
          unfold westPortSpell at h
          simp only [String.append_assoc] at h
          exfalso
          exact (fixed_prefixes_disjoint "c43-r1-FAN0:reset-west-in["
            "c43-r1-FAN0:edge[west," _ _ (by decide) (by decide) (by decide)) h

      | arrive =>
          unfold westPortSpell at h
          simp only [String.append_assoc] at h
          exfalso
          exact (fixed_prefixes_disjoint "c43-r1-FAN0:reset-west-in["
            "c43-r1-FAN0:reset-arrive[" _ _ (by decide) (by decide) (by decide)) h

  | edge i =>
      cases v with
      | entrance =>
          unfold westPortSpell at h
          simp only [String.append_assoc] at h
          exfalso
          exact (fixed_prefixes_disjoint "c43-r1-FAN0:edge[west,"
            "c43-r1-FAN0:reset-west-in[" _ _ (by decide) (by decide) (by decide)) h

      | edge j =>
          unfold westPortSpell at h
          have hcore :
              paritySpell p ++ "," ++ toString i.val =
                paritySpell q ++ "," ++ toString j.val := by
            apply cancelBoth
              (pre := "c43-r1-FAN0:edge[west,")
              (post := "]#FAN0.OUT")
            simpa only [String.append_assoc] using h

          cases p with
          | false =>
              cases q with
              | false =>
                  change
                    "e" ++ ("," ++ toString i.val) =
                      "e" ++ ("," ++ toString j.val) at hcore
                  have hcomma :
                      "," ++ toString i.val = "," ++ toString j.val :=
                    (String.append_right_inj "e").mp hcore
                  have hnum : toString i.val = toString j.val :=
                    (String.append_right_inj ",").mp hcomma
                  change Nat.repr i.val = Nat.repr j.val at hnum
                  have hij : i.val = j.val := Nat.repr_injective hnum
                  cases Fin.ext hij
                  rfl

              | true =>
                  change
                    "e" ++ ("," ++ toString i.val) =
                      "o" ++ ("," ++ toString j.val) at hcore
                  exfalso
                  exact (parity_e_o_disjoint _ _) hcore

          | true =>
              cases q with
              | false =>
                  change
                    "o" ++ ("," ++ toString i.val) =
                      "e" ++ ("," ++ toString j.val) at hcore
                  exfalso
                  exact (parity_o_e_disjoint _ _) hcore

              | true =>
                  change
                    "o" ++ ("," ++ toString i.val) =
                      "o" ++ ("," ++ toString j.val) at hcore
                  have hcomma :
                      "," ++ toString i.val = "," ++ toString j.val :=
                    (String.append_right_inj "o").mp hcore
                  have hnum : toString i.val = toString j.val :=
                    (String.append_right_inj ",").mp hcomma
                  change Nat.repr i.val = Nat.repr j.val at hnum
                  have hij : i.val = j.val := Nat.repr_injective hnum
                  cases Fin.ext hij
                  rfl

      | arrive =>
          unfold westPortSpell at h
          simp only [String.append_assoc] at h
          exfalso
          exact (fixed_prefixes_disjoint "c43-r1-FAN0:edge[west,"
            "c43-r1-FAN0:reset-arrive[" _ _ (by decide) (by decide) (by decide)) h

  | arrive =>
      cases v with
      | entrance =>
          unfold westPortSpell at h
          simp only [String.append_assoc] at h
          exfalso
          exact (fixed_prefixes_disjoint "c43-r1-FAN0:reset-arrive["
            "c43-r1-FAN0:reset-west-in[" _ _ (by decide) (by decide) (by decide)) h

      | edge j =>
          unfold westPortSpell at h
          simp only [String.append_assoc] at h
          exfalso
          exact (fixed_prefixes_disjoint "c43-r1-FAN0:reset-arrive["
            "c43-r1-FAN0:edge[west," _ _ (by decide) (by decide) (by decide)) h

      | arrive =>
          unfold westPortSpell at h
          have hp : paritySpell p = paritySpell q := by
            exact cancelBoth (pre := "c43-r1-FAN0:reset-arrive[")
              (post := "]#FAN0.OUT") h
          cases paritySpell_injective hp
          rfl
#check westPortSpell_injective
#print axioms westPortSpell_injective

end Tile.Section4.U4.FanStructuralWestSpelling
