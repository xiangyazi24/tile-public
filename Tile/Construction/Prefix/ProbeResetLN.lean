/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.SealLN

@[expose] public section


/-!
# Nonstation PROBE6 private inventory and the LN boundary

Source: `c43_r1_r2_seam.py:331-401` adds an empty guard, continue tail,
reset fork, terminal bridge, both lower paths, west chain, middle fork, and
patched head for each parity. Geometry is `c43_r1_restart_concrete.py:174-251`.
The Probe head retains the final launch cell omitted by the Q6SER working
reset. The terminal bridge ends on yp at the R2 port. This source image is
not yet an equality with the complete frozen local inventory.
-/
set_option autoImplicit false
namespace Tile.Construction.Prefix.ProbeResetLN
open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader
open Tile.Construction.Prefix.Spelling Tile.Construction.Prefix.StationRouteReceivers
open Tile.Construction.Prefix.NativeReturn (Pt toward)
open Tile.Construction.Prefix.Guide (polyline)

set_option backward.isDefEq.respectTransparency false in
inductive Phase where
  | tail | lowerFirst | lowerMiddle | west | head | bridge
  deriving DecidableEq, Fintype

/-- Original restart geometry, including the full Probe head and terminal bridge. -/
def points : Phase → List Pt
  | .tail => Tile.Construction.Prefix.Stitch.points .tail
  | .lowerFirst => Tile.Construction.Prefix.Stitch.points .lowerFirst
  | .lowerMiddle => Tile.Construction.Prefix.Stitch.points .lowerMiddle
  | .west => Tile.Construction.Prefix.Stitch.points .west
  | .head => polyline Tile.Construction.Prefix.Stitch.headCorners
  | .bridge => [(0,2,0),(0,3,0),(0,4,0)]

inductive Port where
  | edge (p : Bool) (phase : Phase) (i : Nat)
  | continueIn (p : Bool) | terminalIn (p : Bool)
  | tailFork (p : Bool) | lower (p : Bool) (first : Bool)
  | westIn (p : Bool) | arrive (p : Bool) | upper (p : Bool)
  | launch (p : Bool) | r2
  deriving DecidableEq

def phaseStem (p : Bool) : Phase → String
  | .tail => "tail," ++ Tile.Construction.Prefix.ProbeReader.paritySpell p
  | .lowerFirst => "lower," ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ ",first"
  | .lowerMiddle => "lower," ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ ",middle"
  | .west => "west," ++ Tile.Construction.Prefix.ProbeReader.paritySpell p
  | .head => "head," ++ Tile.Construction.Prefix.ProbeReader.paritySpell p
  | .bridge => "bridge," ++ Tile.Construction.Prefix.ProbeReader.paritySpell p

/-- Original rlab spellings, with the head's actual opposite-parity Probe launch. -/
def spell : Port → String
  | .edge p ph i => "c43-r1-edge[" ++ phaseStem p ph ++ "," ++ toString i ++ "]"
  | .continueIn p => "c43-r1-reset-start[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++
                      ",continue]"
  | .terminalIn p => "c43-r1-reset-start[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++
                      ",terminal]"
  | .tailFork p => "c43-r1-reset-tail-fork[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell
                      p ++ "]"
  | .lower p first => "c43-r1-reset-lower[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++
      (if first then ",first]" else ",middle]")
  | .westIn p => "c43-r1-reset-west-in[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++
                  "]"
  | .arrive p => "c43-r1-reset-arrive[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "]"
  | .upper p => "c43-r1-reset-upper[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "]"
  | .launch p => Tile.Construction.Prefix.ProbeReader.labelSpell (.north (.lo (!p) .head 3))
  | .r2 => "c43-r1-r2-port[]"

def producer : Phase → Pt
  | .tail | .bridge => (0,1,0)
  | .lowerFirst | .lowerMiddle | .head => (0,8,5)
  | .west => (-1,8,5)

def firstPort (p : Bool) : Phase → Port
  | .tail => .continueIn p | .bridge => .terminalIn p
  | .lowerFirst => .lower p true | .lowerMiddle => .lower p false
  | .west => .westIn p | .head => .upper p

def finalPort (p : Bool) : Phase → Port
  | .tail => .tailFork p
  | .lowerFirst | .lowerMiddle => .westIn p
  | .west => .arrive p | .head => .launch p | .bridge => .r2

def finalDirection : Phase → Direction 3
  | .head => zp | .bridge => yp | _ => xm

/-- Serial source roles preserve outgoing/final overwrite priority. The continue
patch is exactly the first tail tile's ym input, represented by firstPort. -/
def serialTile (p : Bool) (ph : Phase) (i : Fin (points ph).length) : PhysicalTile 3 Port :=
  let here := (points ph)[i.val]
  let prev := if h : i.val = 0 then producer ph else (points ph)[i.val-1]'(by omega)
  let input := if i.val = 0 then firstPort p ph else .edge p ph (i.val-1)
  fun e =>
    if h : i.val+1 < (points ph).length then
      if e = toward here ((points ph)[i.val+1]'h) then some (.edge p ph i.val)
      else if e = toward here prev then some input else none
    else if e = finalDirection ph then some (finalPort p ph)
    else if e = toward here prev then some input else none

/-- Both actual reset forks, distinguished by first/middle incoming and lower ports. -/
def forkTile (p first : Bool) : PhysicalTile 3 Port := fun e =>
  if e = xp then some (if first then .tailFork p else .arrive p)
  else if e = zm then some (.lower p first)
  else if e = zp then some (.upper p) else none

inductive Role where
  | serial (p : Bool) (ph : Phase) (i : Fin (points ph).length)
  | fork (p first : Bool)
  | guard
  deriving DecidableEq, Fintype

opaque roleFintype : Fintype Role := inferInstance

def typedFaces : Role → PhysicalTile 3 Port
  | .serial p ph i => serialTile p ph i
  | .fork p first => forkTile p first
  | .guard => fun _ => none

def faces (r : Role) : PhysicalTile 3 String := fun e => (typedFaces r e).map spell

def recipe : Tile.Construction.Prefix.Index.Recipe String where
  RawIndex := Role
  finite := roleFintype
  faces := faces

def family : Tile.Construction.Family.Family String := recipe.family

/-- Exact image of all nonstation roles added by Probe private_inventory. -/
theorem mem_stock_iff (t : PhysicalTile 3 String) :
    t ∈ family.stock ↔ ∃ r : Role, faces r = t := by
  change t ∈ recipe.family.stock ↔ _
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
      Tile.Construction.Prefix.Index.Recipe.mem_stock_iff]
  rfl

private theorem prefix_char (k : Nat) (pre tail : String)
    (hk : k < pre.toList.length) :
    (pre ++ tail).toList[k]? = pre.toList[k]? := by
  rw [String.toList_append, List.getElem?_append_left hk]

private theorem append_assoc3 (a b c : String) :
    a ++ b ++ c = a ++ (b ++ (c)) := by
  simp only [String.append_assoc]

private theorem append_assoc5 (a b c d e : String) :
    a ++ b ++ c ++ d ++ e = a ++ (b ++ (c ++ (d ++ (e)))) := by
  simp only [String.append_assoc]

private theorem q6_northBase_char7 (raw : String) :
    (northBase raw).toList[7]? = some 'n' := by
  change (("c43-r1-north[north17[base," ++ raw) ++ "]]").toList[7]? = some 'n'
  rw [String.append_assoc,
    prefix_char 7 "c43-r1-north[north17[base," _ (by decide)]
  decide

private theorem q6_ln_char7 (s : State) :
    (labelSpell (.north (.ln true s 0))).toList[7]? = some 'n' := by
  change (northBase ("ln[" ++ paritySpell true ++ "," ++ stateSpell true s ++ "," ++
    toString (0 : Fin 2).val ++ "]")).toList[7]? = some 'n'
  exact q6_northBase_char7 _

private theorem q6_down_first (l : Label) :
    (labelSpell (.downDown l)).toList[0]? = some 'z' := by
  change (("z9-down[z9-down[" ++ labelSpell l) ++ "]]").toList[0]? = some 'z'
  rw [String.append_assoc,
    prefix_char 0 "z9-down[z9-down[" _ (by decide)]
  decide

private theorem spell_grammar (port : Port) :
    (∃ p : Bool, spell port =
      Tile.Construction.Prefix.ProbeReader.labelSpell (.north (.lo (!p) .head 3))) ∨
    (∃ pre tail : String, spell port = pre ++ tail ∧
      7 < pre.toList.length ∧ pre.toList[0]? = some 'c' ∧
      pre.toList[7]? ≠ some 'n') := by
  cases port with
  | launch p => exact Or.inl ⟨p, rfl⟩
  | edge p ph i =>
    refine Or.inr ⟨"c43-r1-edge[",
      phaseStem p ph ++ ("," ++ (toString i ++ "]")), ?_,
      by decide, by decide, by decide⟩
    change "c43-r1-edge[" ++ phaseStem p ph ++ "," ++ toString i ++ "]" = _
    exact append_assoc5 _ _ _ _ _
  | continueIn p =>
    refine Or.inr ⟨"c43-r1-reset-start[",
      Tile.Construction.Prefix.ProbeReader.paritySpell p ++ ",continue]", ?_,
      by decide, by decide, by decide⟩
    change "c43-r1-reset-start[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++
        ",continue]" = _
    exact append_assoc3 _ _ _
  | terminalIn p =>
    refine Or.inr ⟨"c43-r1-reset-start[",
      Tile.Construction.Prefix.ProbeReader.paritySpell p ++ ",terminal]", ?_,
      by decide, by decide, by decide⟩
    change "c43-r1-reset-start[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++
        ",terminal]" = _
    exact append_assoc3 _ _ _
  | tailFork p =>
    refine Or.inr ⟨"c43-r1-reset-tail-fork[",
      Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "]", ?_,
      by decide, by decide, by decide⟩
    change "c43-r1-reset-tail-fork[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "]" =
        _
    exact append_assoc3 _ _ _
  | lower p first =>
    refine Or.inr ⟨"c43-r1-reset-lower[",
      Tile.Construction.Prefix.ProbeReader.paritySpell p ++
          (if first then ",first]" else ",middle]"), ?_,
      by decide, by decide, by decide⟩
    change "c43-r1-reset-lower[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++
        (if first then ",first]" else ",middle]") = _
    exact append_assoc3 _ _ _
  | westIn p =>
    refine Or.inr ⟨"c43-r1-reset-west-in[",
      Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "]", ?_,
      by decide, by decide, by decide⟩
    change "c43-r1-reset-west-in[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "]" = _
    exact append_assoc3 _ _ _
  | arrive p =>
    refine Or.inr ⟨"c43-r1-reset-arrive[",
      Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "]", ?_,
      by decide, by decide, by decide⟩
    change "c43-r1-reset-arrive[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "]" = _
    exact append_assoc3 _ _ _
  | upper p =>
    refine Or.inr ⟨"c43-r1-reset-upper[",
      Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "]", ?_,
      by decide, by decide, by decide⟩
    change "c43-r1-reset-upper[" ++ Tile.Construction.Prefix.ProbeReader.paritySpell p ++ "]" = _
    exact append_assoc3 _ _ _
  | r2 =>
    refine Or.inr ⟨"c43-r1-r2-port[]", "", ?_,
      by decide, by decide, by decide⟩
    change "c43-r1-r2-port[]" = "c43-r1-r2-port[]" ++ ""
    decide

/-- Internal restart tags and the external Probe launch cannot spell a Q6SER LN port. -/
theorem port_ne_ln (p : Port) (s : State) : spell p ≠ labelSpell (lnPort s) := by
  rcases spell_grammar p with ⟨q, hspell⟩ | ⟨pre, tail, hspell, hlen, hfirst, hnot⟩
  · intro he
    exact Tile.Construction.Prefix.ProbeLN.probe_label_ne_ln _ s (hspell.symm.trans he)
  · intro he
    unfold lnPort at he
    split_ifs at he
    · have hc := congrArg (fun a : String => a.toList[0]?) (hspell.symm.trans he)
      rw [prefix_char 0 pre tail (by omega), hfirst, q6_down_first] at hc
      cases hc
    · have hc := congrArg (fun a : String => a.toList[7]?) (hspell.symm.trans he)
      rw [prefix_char 7 pre tail hlen, q6_ln_char7] at hc
      exact hnot hc

/-- Pointwise exclusion feeds the common physical String inventory union. -/
theorem reset_ln_no_receiver (s : State) (e : Direction 3)
    (t : PhysicalTile 3 String) (ht : t ∈ family.stock) :
    t e ≠ some (labelSpell (lnPort s)) := by
  obtain ⟨r,rfl⟩ := (mem_stock_iff t).mp ht
  intro hf
  unfold faces at hf
  cases he : typedFaces r e with
  | none => simp [he] at hf
  | some p =>
    simp only [he, Option.map_some, Option.some.injEq] at hf
    exact port_ne_ln p s hf

end Tile.Construction.Prefix.ProbeResetLN
#print axioms Tile.Construction.Prefix.ProbeResetLN.mem_stock_iff
#print axioms Tile.Construction.Prefix.ProbeResetLN.port_ne_ln
#print axioms Tile.Construction.Prefix.ProbeResetLN.reset_ln_no_receiver
