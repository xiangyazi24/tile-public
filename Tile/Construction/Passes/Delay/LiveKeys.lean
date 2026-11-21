/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.ControlCardinality
public import Tile.Construction.Passes.Delay.West

@[expose] public section


/-! Live reset keys retain their source control state. Dormant states are
excluded before taking the image, so their deliberate key collapse does not
enter the live-key count. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.Control

theorem keyOf_injective_on_live (s t : DState) (hs : (keyOf s).live = true)
    (he : keyOf s = keyOf t) : s = t := by
  rcases s with ⟨sv,sh⟩
  rcases t with ⟨tv,th⟩
  apply Subtype.ext
  cases sv with
  | idle p =>
      cases tv with
      | idle q =>
          have hp : p = q := Fin.ext (DKey.idle.inj he)
          exact congrArg StateView.idle hp
      | output q first held seen =>
          simp only [keyOf] at he
          split_ifs at he
  | output p first held seen =>
      have hn : ¬(!seen && (!held || first)) = true := by
        intro h
        simp [keyOf,h,DKey.live] at hs
      cases tv with
      | idle q => simp [keyOf,hn] at he
      | output q first' held' seen' =>
          have hn' : ¬(!seen' && (!held' || first')) = true := by
            intro h
            simp [keyOf,hn,h] at he
          simp only [keyOf,if_neg hn,if_neg hn',DKey.deposit.injEq] at he
          obtain ⟨hp,hheld,hfirst,hseen⟩ := he
          have hp' : p = q := Fin.ext hp
          have hs' : seen = seen' := by simpa using congrArg Bool.not hseen
          subst q
          subst held'
          subst first'
          subst seen'
          rfl

/-- The live source key image, with any physical role sharing accounted for. -/
def liveKeys : Finset DKey := Finset.univ.image (fun s : LiveControlState => keyOf s.val)

#print axioms keyOf_injective_on_live
end Tile.Construction.Passes.Delay.Control
