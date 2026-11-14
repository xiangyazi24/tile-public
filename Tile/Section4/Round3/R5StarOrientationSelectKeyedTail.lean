/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarOrientationSelectKeyedFibre
import Tile.Section4.Round3.R5OutBtermLiftJ

/-!
# Structural inversion at an actual keyed tail-zero interface

The spelling argument compares constructor prefixes and cuts the decimal
index at its closing bracket. It never enumerates ports, indices or stock.
The role conclusion uses the existing structural face_spec theorem.

This handles the retained keyed branch. Even/odd station and foreign
receiver branches remain separate obligations of global head contact.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationSelectKeyedTail

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open R5StarOrientationSelectKeyedFibre
open R5SelExhaustion (σk σk_opp σk_symm)

namespace KR
abbrev Key := FamilySelectKeyedRouteStructural.Key
abbrev Port := FamilySelectKeyedRouteStructural.Port
abbrev Role := FamilySelectKeyedRouteStructural.Role
abbrev Index := FamilySelectKeyedRouteStructural.Index
end KR

/-- A delimiter absent from both prefixes identifies those prefixes.
This is ordinary list induction, independent of any source catalogue. -/
private theorem delimited_prefix {α : Type*} (sep : α) :
    ∀ (a c b d : List α), sep ∉ a → sep ∉ c →
      a ++ sep :: b = c ++ sep :: d → a = c
  | [], [], _, _, _, _, _ => rfl
  | [], y :: c, b, d, _, hc, h => by
      have hy : sep = y := (List.cons.inj h).1
      exact (hc (by rw [hy] <;> exact List.mem_cons_self ..)).elim
  | x :: a, [], b, d, ha, _, h => by
      have hx : x = sep := (List.cons.inj h).1
      exact (ha (by rw [← hx] <;> exact List.mem_cons_self ..)).elim
  | x :: a, y :: c, b, d, ha, hc, h => by
      obtain ⟨hxy, ht⟩ := List.cons.inj h
      have he := delimited_prefix sep a c b d
        (fun hm => ha (List.mem_cons_of_mem x hm))
        (fun hm => hc (List.mem_cons_of_mem y hm)) ht
      exact congrArg₂ List.cons hxy he

/-- Equality with any exact keyed tail-zero spelling forces its port to
be tailEdge zero. The parity and key need not be recovered. -/
theorem spelled_tail_zero_inv (k : Fin 4) (parity parity₀ : Bool)
    (key key₀ : KR.Key) (p : KR.Port)
    (h : FamilySelectKeyedRouteStructural.spell k parity key p =
      FamilySelectKeyedRouteStructural.spell k parity₀ key₀ (.tailEdge 0)) :
    p = .tailEdge 0 := by
  have hchars := congrArg String.toList h
  obtain ⟨c, hc⟩ := SelectStoreSpelling.toString_fin4 k
  have htoString : ∀ s : String, toString s = s := fun _ => rfl
  have hzero : Nat.toDigits 10 0 = ['0'] := rfl
  cases p with
  | tailEdge i =>
      have hd : (toString i.val).toList = (toString (0 : Nat)).toList := by
        cases parity <;> cases parity₀
        all_goals
          simp [FamilySelectKeyedRouteStructural.spell,
            FamilySelectKeyedRouteStructural.stem,
            FamilySelectKeyedRouteStructural.parityName, htoString,
            String.toList_append, List.append_assoc, hc] at hchars
        all_goals
          have hsplit :
              (toString i.val).toList ++ ']' :: '#' ::
                  (FamilySelectKeyedRouteStructural.keyName key).toList =
                (toString (0 : Nat)).toList ++ ']' :: '#' ::
                  (FamilySelectKeyedRouteStructural.keyName key₀).toList := by
            simpa only [Nat.toString_eq_ofList_toDigits, String.toList_ofList,
              hzero, List.cons_append, List.nil_append] using hchars
          exact delimited_prefix ']' _ _ _ _
            (SelectSpellInj.rbr_not_mem_toString i.val)
            (SelectSpellInj.rbr_not_mem_toString 0) hsplit
      have hi : i.val = 0 := SelectSpellInj.toString_inj (String.toList_injective hd)
      exact congrArg FamilySelectKeyedRouteStructural.Port.tailEdge (Fin.ext hi)
  | launch =>
      cases key <;> cases parity <;> cases parity₀ <;>
        simp [FamilySelectKeyedRouteStructural.spell,
          FamilySelectKeyedRouteStructural.launchSpell,
          FamilySelectKeyedRouteStructural.stem,
          FamilySelectKeyedRouteStructural.parityName, htoString,
          String.toList_append, List.append_assoc, hc] at hchars
  | tailFork | resetLower _ | lowerEdge _ _ | resetWestIn | westEdge _ |
      resetArrive | resetUpper | headEdge _ =>
      cases parity <;> cases parity₀ <;>
        simp [FamilySelectKeyedRouteStructural.spell,
          FamilySelectKeyedRouteStructural.stem,
          FamilySelectKeyedRouteStructural.parityName, htoString,
          String.toList_append, List.append_assoc, hc] at hchars

/-- The source role receiving tailEdge zero from below is exactly tailRest
zero. The impossible producing alternative points upward. -/
theorem tail_zero_role (r : KR.Role)
    (h : FamilySelectKeyedRouteStructural.sourceFaces r
      PassDriverSelect.zm = some (.tailEdge 0)) :
    r = .tailRest 0 := by
  have hs := R5OutBtermLiftJ.face_spec (.role r) PassDriverSelect.zm (.tailEdge 0) h
  rcases hs with ⟨hr, _⟩ | he
  · change R5OutBtermLiftJ.RT.role r = R5OutBtermLiftJ.RT.role (.tailRest 0) at hr
    exact R5OutBtermLiftJ.RT.role.inj hr
  · change PassDriverSelect.zm = PassDriverSelect.zp at he
    have hsign := congrArg Direction.sign he
    cases hsign

/-- A physically rendered keyed receiver of a head's tail-zero output has
the actual first tail role, even when its spelling witness uses another
parity or key. No spelling-injectivity assumption is added. -/
theorem rendered_tail_zero_role (k : Fin 4) (idx : KR.Index)
    (parity : Bool) (key : KR.Key)
    (h : renderKeyed k idx (σk k PassDriverSelect.zp).opposite =
      some (FrozenFrames.label (CBPElbow.cbpFrameIndex k)
        (FamilySelectKeyedRouteStructural.spell k parity key (.tailEdge 0)))) :
    idx.role = .tailRest 0 := by
  rw [renderKeyed, σk_opp, FrozenFrames.tile_apply, σk_symm] at h
  change ((FamilySelectKeyedRouteStructural.sourceFaces idx.role PassDriverSelect.zm).map
    (FamilySelectKeyedRouteStructural.spell k idx.parity idx.key)).map
    (FrozenFrames.label (CBPElbow.cbpFrameIndex k)) = _ at h
  obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp ha
  have hs := FrozenFrames.label_injective (CBPElbow.cbpFrameIndex k) he
  have hport := spelled_tail_zero_inv k idx.parity parity idx.key key p hs
  rw [hport] at hp
  exact tail_zero_role idx.role hp

/-- Actual nonblank physical input of every source tail-zero constructor. -/
theorem tail_zero_input (k : Fin 4) (parity : Bool) (key : KR.Key) :
    renderKeyed k ⟨parity, key, .tailRest 0⟩ (σk k PassDriverSelect.zm) =
      some (FrozenFrames.label (CBPElbow.cbpFrameIndex k)
        (FamilySelectKeyedRouteStructural.spell k parity key (.tailEdge 0))) := by
  rw [renderKeyed, FrozenFrames.tile_apply, σk_symm] <;> rfl

end Tile.Section4.Round3.R5StarOrientationSelectKeyedTail

#print axioms Tile.Section4.Round3.R5StarOrientationSelectKeyedTail.spelled_tail_zero_inv
#print axioms Tile.Section4.Round3.R5StarOrientationSelectKeyedTail.rendered_tail_zero_role
#print axioms Tile.Section4.Round3.R5StarOrientationSelectKeyedTail.tail_zero_input
