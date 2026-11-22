/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Lift.Lft1RouteOrient
import Tile.Construction.Travel.TrvLabelDir

/-!
# The receiving direction of a LIFT_1 label is a function of its spelling

`RecvL L d`: `L` is a LIFT_1 station label `spellG γ` (canonical) received on `dirG γ`
(`Tile.Construction.Passes.Lift.Lift1J`), or a LIFT_1 route label `spellR p k l` (shallow) received
on `dirR (p, k, l)` (`Tile.Construction.Passes.Lift.Lift1RouteJ`).  **`recvL_functional`**: two
readings of one String give one direction.

Within a kind: the injectivity of the spellings
(`Tile.Construction.Passes.Delay.SpellFaithful2.spellG_inj` with the proved codebooks,
`Tile.Construction.Passes.Lift.SpellFaithful.spellR_inj`).  Across the kinds the spellings separate:
station labels end in `]` and have eighth character `n`, `g`, `e`, `r` or `s` (shear); route labels
end in the key letter, except the reset start (`r`, received on `ym` like a station reset start) and
the route shear labels (`s`), whose crossed labels end in the key letter or are the reset start.

No `sorry`, `axiom` or `native_decide`; `decide` only on literal strings, characters and the
fixed route blocks.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1LabelDir

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lft1Control (State)
open Tile.Construction.Passes.Lift.Lft1Spelling (NorthPort northPortSpell northBase guidePortSpell
  resetStartSpell GuidePort transitionOf)
open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routeKeyName)
open Tile.Construction.Passes.Lift.Lift1J (GLab spellG spellC baseL spellW dirG LL)
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR GR dirR spellR spellWR baseR)
open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_br)
open Tile.Construction.Travel.TrvLabelDir (Char7 char7_eq NotBr notBr_append not_endsBr_notBr)

abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity

/-! ## Eighth characters -/

theorem north_c7 (g : NorthPort) : Char7 'n' (northPortSpell g) := by
  cases g <;> (dsimp only [Char7, northPortSpell, northBase]) <;> simp []

theorem guide_c7 (p : Parity) (q : State) (g : GuidePort) :
    Char7 'g' (guidePortSpell p q g) ∨ Char7 'e' (guidePortSpell p q g) := by
  cases g
  · left; dsimp only [Char7, guidePortSpell]; simp []
  · right; dsimp only [Char7, guidePortSpell]; simp []
  · left; dsimp only [Char7, guidePortSpell]; simp []

theorem reset_c7 (p : Parity) (q : State) : Char7 'r' (resetStartSpell p q) := by
  dsimp only [Char7, resetStartSpell]; simp []

theorem shear_c7 (x : String) (k : ℕ) :
    Char7 's' (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel x k) := by
  dsimp only [Char7, Tile.Construction.Passes.Lift.Lft1Shear.shearLabel]; simp []

theorem rst_c7 (p : Parity) (k : RouteKey) : Char7 'r'
    (Tile.Construction.Passes.Lift.Lft1Route.resetStart p k) := by
  dsimp only [Char7, Tile.Construction.Passes.Lift.Lft1Route.resetStart]; simp []

/-! ## Endings -/

theorem north_endsBr (g : NorthPort) : EndsBr (northPortSpell g) :=
  Tile.Construction.Passes.Lift.Lft1StationOrient.northPort_endsBr g

theorem shear_endsBr (x : String) (k : ℕ) : EndsBr
    (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel x k) := by
  unfold Tile.Construction.Passes.Lift.Lft1Shear.shearLabel
  apply endsBr_append
  exact endsBr_br

theorem rst_endsBr (p : Parity) (k : RouteKey) : EndsBr
    (Tile.Construction.Passes.Lift.Lft1Route.resetStart p k) := by
  unfold Tile.Construction.Passes.Lift.Lft1Route.resetStart
  apply endsBr_append
  exact endsBr_br

theorem keyName_notBr (k : RouteKey) : NotBr (routeKeyName k) ∧ (routeKeyName k).toList ≠ [] := by
  cases k <;> exact ⟨by unfold NotBr; decide, by decide⟩

theorem keyed_notBr (k : RouteKey) (base : String) :
    NotBr (Tile.Construction.Passes.Lift.Lft1Route.keyed k base) := by
  unfold Tile.Construction.Passes.Lift.Lft1Route.keyed
  exact notBr_append _ _ (keyName_notBr k).1 (keyName_notBr k).2

theorem launch_notBr (p : Parity) (k : RouteKey) :
    NotBr (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p k) := by
  cases k
  · unfold Tile.Construction.Passes.Lift.Lft1Route.nextLaunch
    exact notBr_append _ _ (by unfold NotBr; decide) (by decide)
  · unfold Tile.Construction.Passes.Lift.Lft1Route.nextLaunch
    exact notBr_append _ _ (by unfold NotBr; decide) (by decide)

/-! ## The classes of the two kinds -/

/-- The four spelling classes of a canonical LIFT_1 station label. -/
theorem station_class (γ : GLab) (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB γ =
    true) :
    (∃ g, spellG γ = northPortSpell g) ∨
    (∃ p x g, spellG γ = guidePortSpell p x g) ∨
    (dirG γ = ym ∧ ∃ p x, spellG γ = resetStartSpell p x) ∨
    (∃ g k, spellG γ = Tile.Construction.Passes.Lift.Lft1Shear.shearLabel (northPortSpell g)
        k) := by
  rcases γ with ⟨p, x, l⟩ | ⟨p, s, b, l⟩
  · cases l with
    | lo nxt n => exact Or.inl ⟨.lo p x n, rfl⟩
    | ln e => exact Or.inl ⟨.ln p x e, rfl⟩
    | bi => exact Or.inl ⟨.bi p x, rfl⟩
    | cp => exact Or.inl ⟨.cp p x, rfl⟩
    | branch b' => exact Or.inl ⟨.branch p x b', rfl⟩
    | q b' => exact Or.inl ⟨.q p x b', rfl⟩
    | d b' => exact Or.inl ⟨.d p x b', rfl⟩
    | sa b' => exact Or.inl ⟨.sa p x b', rfl⟩
    | guide g => exact Or.inr (Or.inl ⟨p, x, g, rfl⟩)
    | reset => exact Or.inr (Or.inr (Or.inl ⟨rfl, p, x, rfl⟩))
    | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonB,
        Tile.Construction.Passes.Lift.Lift1J.isCur])
  · cases l with
    | store e => exact Or.inl ⟨.store (transitionOf p s b) e, rfl⟩
    | northPath n => exact Or.inl ⟨.northPath (transitionOf p s b) n, rfl⟩
    | evenJog e => exact Or.inl ⟨.evenJog (transitionOf p s b) e, rfl⟩
    | evenDrop e => exact Or.inl ⟨.evenDrop (transitionOf p s b) e, rfl⟩
    | oddRepair n => exact Or.inl ⟨.oddRepair (transitionOf p s b) n, rfl⟩
    | returnPath n => exact Or.inl ⟨.returnPath (transitionOf p s b) n, rfl⟩
    | bridge k o => exact Or.inl ⟨.bridge (transitionOf p s b) k o, rfl⟩
    | shear l k =>
      refine Or.inr (Or.inr (Or.inr ?_))
      cases l with
      | store e => exact ⟨.store (transitionOf p s b) e, k, rfl⟩
      | northPath n => exact ⟨.northPath (transitionOf p s b) n, k, rfl⟩
      | evenJog e => exact ⟨.evenJog (transitionOf p s b) e, k, rfl⟩
      | evenDrop e => exact ⟨.evenDrop (transitionOf p s b) e, k, rfl⟩
      | oddRepair n => exact ⟨.oddRepair (transitionOf p s b) n, k, rfl⟩
      | returnPath n => exact ⟨.returnPath (transitionOf p s b) n, k, rfl⟩
      | bridge k' o => exact ⟨.bridge (transitionOf p s b) k' o, k, rfl⟩
      | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonB,
          Tile.Construction.Passes.Delay.SpellFaithful2.privBase])
    | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonB,
        Tile.Construction.Passes.Delay.SpellFaithful2.privBase])

theorem dirR_rst (p : Parity) (k : RouteKey) : dirR (p, k, .resetStart) = ym := by
  show ((Tile.Construction.Passes.Lift.Lift1RouteJ.searchR .resetStart).map
      Tile.Construction.Passes.Lift.Lift1RouteJ.EntR.ind).getD xp = ym
  decide

/-- A base (non-shear) route label: keyed, the launch, or the reset start. -/
theorem base_class (p : Parity) (k : RouteKey) (l : LR)
    (hl : Tile.Construction.Passes.Lift.SpellFaithful.NotShear l) :
    NotBr (spellR p k l) ∨ (spellR p k l = Tile.Construction.Passes.Lift.Lft1Route.resetStart p k ∧
        l = .resetStart) := by
  cases l with
  | resetStart => exact Or.inr ⟨rfl, rfl⟩
  | launch => exact Or.inl (launch_notBr p k)
  | shear l k => exact (hl : False).elim
  | missing => exact (hl : False).elim
  | _ => exact Or.inl (keyed_notBr k _)

/-- The classes of a shallow LIFT_1 route label. -/
theorem route_class (p : Parity) (k : RouteKey) (l : LR)
    (hl : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l) :
    NotBr (spellR p k l) ∨ (spellR p k l = Tile.Construction.Passes.Lift.Lft1Route.resetStart p k ∧
        l = .resetStart) ∨
    (∃ x n, spellR p k l = Tile.Construction.Passes.Lift.Lft1Shear.shearLabel x n ∧
      (NotBr x ∨ x = Tile.Construction.Passes.Lift.Lft1Route.resetStart p k)) := by
  cases l with
  | shear l' n =>
    refine Or.inr (Or.inr ⟨spellR p k l', n, rfl, ?_⟩)
    rcases base_class p k l' hl with h | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  | missing => exact (hl : False).elim
  | resetStart => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | launch => exact Or.inl (launch_notBr p k)
  | _ => exact Or.inl (keyed_notBr k _)

/-- Equal shear labels have equal crossed labels. -/
theorem shear_split {x y : String} {k k' : ℕ}
    (h : Tile.Construction.Passes.Lift.Lft1Shear.shearLabel x k =
        Tile.Construction.Passes.Lift.Lft1Shear.shearLabel y k') : x = y := by
  have h' := congrArg String.toList h
  have h2 : ("c43-r1-shear[lft,".toList ++ x.toList) ++ ',' :: (Nat.toDigits 10 k ++ [']']) =
      ("c43-r1-shear[lft,".toList ++ y.toList) ++ ',' :: (Nat.toDigits 10 k' ++ [']']) := by
    dsimp only [Tile.Construction.Passes.Lift.Lft1Shear.shearLabel] at h'
    simpa [] using h'
  have h3 := (Tile.Construction.Passes.Lift.SpellFaithful.rsplit_comma k k' h2).1
  exact String.toList_inj.mp (List.append_cancel_left h3)

/-! ## The receiving direction relation of LIFT_1 -/

/-- `L` is a LIFT_1 label received on `d`. -/
def RecvL (L : String) (d : Direction 3) : Prop :=
  (∃ γ, Tile.Construction.Passes.Delay.SpellFaithful2.CanonB γ = true ∧ spellG γ = L ∧ dirG γ = d) ∨
  (∃ (p : Parity) (k : RouteKey) (l : LR), Tile.Construction.Passes.Lift.SpellFaithful.Shallow l ∧
      spellR p k l = L ∧
    dirR (p, k, l) = d)

theorem station_endsBr (γ : GLab) (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB γ =
    true) : EndsBr (spellG γ) := by
  rcases station_class γ hγ with ⟨g, hg⟩ | ⟨p, x, g, hg⟩ | ⟨-, p, x, hg⟩ | ⟨g, k, hg⟩ <;> rw [hg]
  · exact north_endsBr g
  · exact Tile.Construction.Passes.Lift.Lft1StationOrient.guidePort_endsBr p x g
  · exact Tile.Construction.Passes.Lift.Lft1StationOrient.reset_endsBr p x
  · exact shear_endsBr _ k

/-- A station label against a route label. -/
theorem station_route (γ : GLab) (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB γ =
    true) (p : Parity)
    (k : RouteKey) (l : LR) (hl : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l)
        (h : spellG γ = spellR p k l) :
    dirG γ = dirR (p, k, l) := by
  have hs := station_endsBr γ hγ
  rcases route_class p k l hl with hn | ⟨hr, rfl⟩ | ⟨x, n, hx, hxc⟩
  · exact (not_endsBr_notBr hs (h ▸ hn)).elim
  · -- the reset start
    have H := rst_c7 p k
    rw [← hr, ← h] at H
    rw [dirR_rst]
    rcases station_class γ hγ with ⟨g, hg⟩ | ⟨p', x, g, hg⟩ | ⟨hd, -⟩ | ⟨g, k', hg⟩
    · rw [hg] at H; exact absurd (char7_eq (north_c7 g) H) (by decide)
    · rw [hg] at H
      rcases guide_c7 p' x g with H' | H' <;> exact absurd (char7_eq H' H) (by decide)
    · exact hd
    · rw [hg] at H; exact absurd (char7_eq (shear_c7 _ k') H) (by decide)
  · -- a route shear label
    have H := shear_c7 x n
    rw [← hx, ← h] at H
    rcases station_class γ hγ with ⟨g, hg⟩ | ⟨p', y, g, hg⟩ | ⟨-, p', y, hg⟩ | ⟨g, k', hg⟩
    · rw [hg] at H; exact absurd (char7_eq (north_c7 g) H) (by decide)
    · rw [hg] at H
      rcases guide_c7 p' y g with H' | H' <;> exact absurd (char7_eq H' H) (by decide)
    · rw [hg] at H; exact absurd (char7_eq (reset_c7 p' y) H) (by decide)
    · have hxy := shear_split (hg.symm.trans (h.trans hx))
      rcases hxc with hxn | rfl
      · exact (not_endsBr_notBr (hxy ▸ north_endsBr g) hxn).elim
      · exact absurd (char7_eq (north_c7 g) (hxy ▸ rst_c7 p k)) (by decide)

/-- **The receiving direction of a LIFT_1 label is a function of its spelling.** -/
theorem recvL_functional {L : String} {d d' : Direction 3} (h : RecvL L d) (h' : RecvL L d') :
    d = d' := by
  rcases h with ⟨γ, hγ, rfl, rfl⟩ | ⟨p, k, l, hl, rfl, rfl⟩ <;>
  rcases h' with ⟨γ', hγ', he, rfl⟩ | ⟨p', k', l', hl', he, rfl⟩
  · rw [Tile.Construction.Passes.Delay.SpellFaithful2.spellG_inj
      Tile.Construction.Family.FStationCodebook.liftName
      Tile.Construction.Family.FStationCodebook.liftFinal _ _ hγ hγ' he.symm]
  · exact station_route γ hγ p' k' l' hl' he.symm
  · exact (station_route γ' hγ' p k l hl he).symm
  · obtain ⟨rfl, rfl, rfl⟩ := Tile.Construction.Passes.Lift.SpellFaithful.spellR_inj p p' k k' l l'
      hl hl' he.symm
    rfl

end Tile.Construction.Passes.Lift.Lft1LabelDir

#print axioms Tile.Construction.Passes.Lift.Lft1LabelDir.recvL_functional
#print axioms Tile.Construction.Passes.Lift.Lft1LabelDir.station_route
