/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Inventory

/-!
# Partial port inversion for the uniquely-owned protocol keys

`roleOfPort d g` inverts the (direction, glue) pairs that each identify a
single role, and returns `none` on every other pair.

Eleven constructor cases: **ten singleton keys**, each on one glue constructor,
**plus one indexed family** — `climbSeam i k`, whose row is written against the
index rather than enumerated, so it inverts one key per climb step.  So the
table is not "exactly ten keys"; it is ten plus a family.  The soundness lemma
`roleOfPort_sound` says: if the table returns `some r₀`, then every role whose
face at direction `d` carries glue `g` must be `r₀`.

`none` is always the safe answer, so the table may be smaller than the truth
without becoming wrong; what it must never do is name a role for a key that two
roles share.

## Why the direction is load-bearing in every row

Not decoration — each row was checked rather than assumed:

* `railStep k` is published on *west* by both `rail k` and `retHead k`, so only
  the **east** key inverts.
* `hubIn c` is published on *east* by `landing`, `branch 2` and `launcher`, so
  only the **west** key inverts.
* `readDoor c b` on `(micro b).opposite` inverts because `micro b = if b then dn
  else up`, so the hub's face on that same side carries the *other* digit's
  door and the two never collide.

## The climb family

`climbSeam i k` on **inw** is published by exactly one role, `climb i k`, which
is what makes the corridor's uniqueness a lookup rather than an argument.  The
family is indexed because a corridor of fixed length cannot terminate at
temperature one without one glue per step — see `Inventory`'s `climbSeam`.

Note the two rows that moved with it: `railEnd k` now publishes `climbSeam s0 k`
outward, and `arrivalSeam k` is published by `climb s3 k`.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Protocol

open Tile.ATAM

/-- Partial inverse of `port`: returns `some r` exactly on the uniquely-owned
(direction, glue) keys, and `none` everywhere else.

Eleven constructor cases — ten singleton keys plus the indexed `climbSeam`
family, which inverts one key per climb step. -/
def roleOfPort : Tile.Geometry.Direction 3 → Glue → Option Role
  | d, .railStep k => if d = east then some (.rail k) else none
  | d, .railStop k => if d = dn then some (.railEnd k) else none
  | d, .arrivalSeam k => if d = inw then some (.arrival k) else none
  | d, .frameLandingSeam k => if d = outw then some (.landing k) else none
  | d, .frameEntry k => if d = west then some (.frameBlocker k) else none
  | d, .frameStep1 k => if d = inw then some (.frameBridgeOut k) else none
  | d, .frameStep2 k => if d = up then some (.frameSentinel k) else none
  | d, .frameStep3 k => if d = east then some (.frameBridgeIn k) else none
  | d, .readDoor c b =>
      if d = (micro b).opposite then some (.branch 0 c b) else none
  | d, .bodySeam 0 c b => if d = west then some (.branch 1 c b) else none
  | d, .bodySeam 1 c b =>
      if d = micro b then some (.branch 2 c b) else none
  | d, .eowDoor c => if d = inw then some (.eowBranch c) else none
  | d, .retSeam k => if d = inw then some (.retHead k) else none
  | d, .hubIn c => if d = west then some (.hub c) else none
  | d, .climbSeam i k => if d = inw then some (.climb i k) else none
  | _, _ => none

private theorem micro_false : micro false = up := rfl
private theorem micro_true : micro true = dn := rfl
private theorem micro_false_opp : (micro false).opposite = dn := rfl
private theorem micro_true_opp : (micro true).opposite = up := rfl

-- After substituting a concrete (d, g) from the faceList, roleOfPort d g
-- becomes an if-then-else on a direction equality. This helper resolves
-- the `none` case when the direction test is false.
private theorem roleOfPort_none_of_if_neg {d d' : Tile.Geometry.Direction 3}
    {r : Role} (h : d ≠ d') :
    (if d = d' then some r else none) = (none : Option Role) :=
  if_neg h

/-- At a key this role actually publishes, the inverse either names *this*
role or declines. -/
theorem roleOfPort_of_port {r : Role} {d : Tile.Geometry.Direction 3}
    {g : Glue} (hp : port r d = some g) :
    roleOfPort d g = some r ∨ roleOfPort d g = none := by
  have hmem := port_mem_faceList hp
  cases r with
  | hub c =>
      simp [faceList] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (by simp [roleOfPort])
      · exact Or.inr (show roleOfPort up (.readDoor c false) = none by
          simp only [roleOfPort, micro_false_opp]; exact if_neg (by decide))
      · exact Or.inr (show roleOfPort dn (.readDoor c true) = none by
          simp only [roleOfPort, micro_true_opp]; exact if_neg (by decide))
      · exact Or.inr (show roleOfPort outw (.eowDoor c) = none by
          simp only [roleOfPort]; exact if_neg (by decide))
  | branch k c b =>
      fin_cases k <;> cases b <;>
        simp [faceList, micro_false, micro_true] at hmem <;>
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (
          first
            | exact Or.inr (by simp only [roleOfPort]; exact if_neg (by decide))
            | exact Or.inl (by simp [roleOfPort, micro_false, micro_true]))
  | eowBranch c =>
      simp only [faceList, List.mem_cons, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | hmem'
      · exact Or.inl (by simp [roleOfPort])
      · cases heow : c.eow <;> simp [heow] at hmem'
        · obtain ⟨rfl, rfl⟩ := hmem'
          exact Or.inr (by simp [roleOfPort])
        · obtain ⟨rfl, rfl⟩ := hmem'
          exact Or.inr (by simp only [roleOfPort]; exact if_neg (by decide))
  | retHead k =>
      simp [faceList] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (by simp [roleOfPort])
      · exact Or.inr (by simp only [roleOfPort]; exact if_neg (by decide))
  | rail k =>
      simp [faceList] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (by simp [roleOfPort])
      · exact Or.inr (by simp only [roleOfPort]; exact if_neg (by decide))
      · exact Or.inr (by simp only [roleOfPort]; exact if_neg (by decide))
  | railEnd k =>
      simp [faceList] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (by simp [roleOfPort])
      · exact Or.inr (by simp only [roleOfPort]; exact if_neg (by decide))
  | arrival k =>
      simp [faceList] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (by simp [roleOfPort])
      · exact Or.inr (by simp only [roleOfPort]; exact if_neg (by decide))
  | landing k =>
      simp [faceList] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (by simp [roleOfPort])
      · exact Or.inr (by simp only [roleOfPort]; exact if_neg (by decide))
  | marker =>
      simp [faceList] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact Or.inr (by simp [roleOfPort])
  | connector =>
      simp [faceList] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact Or.inr (by simp [roleOfPort])
  | firstStem =>
      simp [faceList] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact Or.inr (by simp [roleOfPort])
  | stem =>
      simp [faceList] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact Or.inr (by simp [roleOfPort])
  | tip =>
      simp [faceList] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact Or.inr (by simp [roleOfPort])
  | claim =>
      simp [faceList] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      exact Or.inr (by simp [roleOfPort])
  | launcher =>
      simp [faceList] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (by simp only [roleOfPort]; exact if_neg (by decide))
      · exact Or.inr (by simp [roleOfPort])
  | scaffoldNode a b t s =>
      simp only [faceList, List.mem_cons, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hmem''
      · exact Or.inr (by simp [roleOfPort])
      · exact Or.inr (by simp [roleOfPort])
      · cases t <;> simp at hmem'' <;>
          obtain ⟨rfl, rfl⟩ := hmem'' <;>
          exact Or.inr (by simp [roleOfPort])
  | supportNode a s =>
      simp [faceList] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact Or.inr (by simp [roleOfPort])
  | cap a on =>
      cases on <;> simp [faceList] at hmem
      · obtain ⟨rfl, rfl⟩ := hmem; exact Or.inr (by simp [roleOfPort])
      · rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact Or.inr (by simp [roleOfPort])
  | blocker a =>
      simp [faceList] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      exact Or.inr (by simp [roleOfPort])
  | climb i k =>
      cases i <;> simp [faceList] at hmem <;>
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (
          first
            | exact Or.inr (by simp only [roleOfPort]; exact if_neg (by decide))
            | exact Or.inl (by simp [roleOfPort]))
  | frameBlocker k =>
      simp [faceList] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (by simp [roleOfPort])
      · exact Or.inr (by simp only [roleOfPort]; exact if_neg (by decide))
  | frameBridgeOut k =>
      simp [faceList] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (by simp [roleOfPort])
      · exact Or.inr (by simp only [roleOfPort]; exact if_neg (by decide))
  | frameSentinel k =>
      simp [faceList] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (by simp [roleOfPort])
      · exact Or.inr (by simp only [roleOfPort]; exact if_neg (by decide))
  | frameBridgeIn k =>
      simp [faceList] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (by simp [roleOfPort])
      · exact Or.inr (by simp only [roleOfPort]; exact if_neg (by decide))

/-- **Soundness of the partial inverse.** If `roleOfPort d g = some r₀`
and `port r d = some g`, then `r = r₀`. -/
theorem roleOfPort_sound {d : Tile.Geometry.Direction 3} {g : Glue}
    {r r₀ : Role} (ho : roleOfPort d g = some r₀) (hp : port r d = some g) :
    r = r₀ := by
  rcases roleOfPort_of_port hp with h | h
  · rw [h] at ho; exact Option.some.inj ho
  · rw [h] at ho; exact absurd ho nofun

end Protocol
end CounterProbe
end Gadgets
end Tile
