/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.SelectPrefixEffect

@[expose] public section


/-! Pointwise SELECT source-name lookup. The five-entry source prefix is kept
verbatim; a positive name is constructed only after projecting its Nat from
the existing source order. No mapped source-name array is evaluated by the
computational getter, and the semantic TAKE relation remains unchanged. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.SelectPrefixNames
open R5CommonSelectSourceDecoder (StateName)
open Tile.Section4.U4.FamilySelectSpelling

/-- A lookup through an abstract positive order, including the exact five-entry
source prefix and the source array's out-of-range `none` behavior. -/
def nameFromPositive (positive : Array Nat) (s : Nat) : Option StateName :=
  if s < 5 then
    #[StateName.al,StateName.out,StateName.pa,StateName.sel,StateName.q 0][s]?
  else positive[s-5]?.map (fun k => StateName.q (k+1))

/-- This structural array identity never inspects the positive order. -/
theorem nameFromPositive_eq (positive : Array Nat) (s : Nat) :
    nameFromPositive positive s =
      (#[StateName.al,StateName.out,StateName.pa,StateName.sel,StateName.q 0] ++
        positive.map (fun k => StateName.q (k+1)))[s]? := by
  simp only [nameFromPositive,Array.getElem?_append,Array.getElem?_map] <;> rfl

/-- The actual getter projects the original Nat array and constructs only
the requested positive-q source name. -/
def fastName (s : Nat) : Option StateName := nameFromPositive stationPositiveQOrder s

/-- Every index, including an invalid one, agrees with the original name
array. Only the append/map definition is exposed at specialization. -/
theorem fastName_eq (s : Nat) : fastName s = stationStateNames[s]? := by
  simpa only [fastName,stationStateNames] using nameFromPositive_eq stationPositiveQOrder s

theorem fastName_none_iff (s : Nat) : fastName s = none ↔ stationStateNames.size ≤ s := by
  rw [fastName_eq,Array.getElem?_eq_none_iff]

/-- The source edge test over two abstract optional names. This small
function keeps its congruence proof independent of any concrete array. -/
def takeFromNames (b bp : Bool) (a z : Option StateName) : Bool :=
  !b && bp && match a,z with
    | some s, some t => SelectPrefixEffect.semTakeB s t
    | _, _ => false

theorem takeFromNames_congr (b bp : Bool) (a a' z z' : Option StateName)
    (ha : a = a') (hz : z = z') :
    takeFromNames b bp a z = takeFromNames b bp a' z' :=
  congrArg₂ (takeFromNames b bp) ha hz

/-- The original four semantic pairs and read/write-bit conditions are
used unchanged; only their source-name getters differ computationally. -/
def fastNamedTakeB (s : Nat) (b bp : Bool) (t : Nat) : Bool :=
  takeFromNames b bp (fastName s) (fastName t)

theorem fastNamedTakeB_eq (s : Nat) (b bp : Bool) (t : Nat) :
    fastNamedTakeB s b bp t = SelectPrefixEffect.namedTakeB s b bp t := by
  -- The two generated Option matchers are compared only after their
  -- scrutinees have become constructors. Comparing them at concrete
  -- mapped-array getters would force unnecessary kernel reduction.
  cases hs : fastName s <;> cases ht : fastName t
  all_goals
    have hs' := (fastName_eq s).symm.trans hs
    have ht' := (fastName_eq t).symm.trans ht
    simp only [fastNamedTakeB,takeFromNames,SelectPrefixEffect.namedTakeB,hs,ht,hs',ht']

/-- The fast Boolean still denotes exactly the installed named TAKE
annotation, with both original source-name witnesses retained. -/
theorem fastNamedTakeB_spec (s t : Nat) (b bp : Bool) (a z : StateName)
    (hs : stationStateNames[s]? = some a) (ht : stationStateNames[t]? = some z) :
    fastNamedTakeB s b bp t = true ↔
      b = false ∧ bp = true ∧ R5TakePrime.SemTake a z := by
  rw [fastNamedTakeB_eq]
  exact SelectPrefixEffect.namedTakeB_spec s t b bp a z hs ht

#print axioms nameFromPositive
#print axioms nameFromPositive_eq
#print axioms fastName
#print axioms fastName_eq
#print axioms fastName_none_iff
#print axioms takeFromNames
#print axioms takeFromNames_congr
#print axioms fastNamedTakeB
#print axioms fastNamedTakeB_eq
#print axioms fastNamedTakeB_spec
#check @fastName_eq
#check @fastNamedTakeB_eq
#check @fastNamedTakeB_spec
end Tile.Section4.Round3.SelectPrefixNames
