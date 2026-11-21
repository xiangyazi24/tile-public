/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Inventory

/-!
# Fibers of the protocol's role-to-tile map

The replacement inventory of `Protocol.Final` has to exclude the old roles that
make the writer race possible.  The obvious way to build it — take the old role
type and drop the offending constructors — does not work, and this module is the
reason why.

**`roleTile` is not injective.**  A tile is a function from the six faces, and
`port` reads a role's row *by direction* with first-match-wins, so two different
roles can name the same physical tile.  Dropping a role therefore does not drop
its tile: a role that survives the cut can produce exactly the tile the cut was
meant to remove.  Whatever `Protocol.Final` does, it owes a *fiber* argument —
the excluded tile has empty preimage under the final map — and not merely a
constructor argument.

Every collapse in the scaffold family follows from one canonical formula, proved
first, rather than from separately-witnessed accidents.  The chain branch of
that formula comes **first**, and that ordering is the whole story: a tee face
on a side the chain already uses is unreachable.

Three consequences, in increasing seriousness.

* `scaffoldNode_plain_side_irrelevant` — a plain node emits no tee, so its side
  parameter is a ghost.  Benign.
* `scaffoldNode_chain_comm` — the two chain sides commute, because the formula's
  leading condition is symmetric.  Benign.
* `scaffoldNode_tee_shadowed` — **a tee on a side the chain already uses is
  silently erased**, so a node meant to carry a cap, or to drop a support below
  itself, carries nothing and its type does not say so.  A defect, not a
  symmetry: `scaffoldNode_tee_visible_distinguishes` shows a cap and a drop on a
  free side really are different tiles, so the collapse is caused by the
  shadowing and not by the tee being inert.

**The scaffold family does not leak.**  Collapses confined to one family are
only useful if the family is closed, and it is: a backbone tile always carries
the chain glue, only the backbone and the launcher ever emit that glue, and the
launcher carries a hub label no backbone ever does.  So an exclusion argument
about backbone tiles cannot be defeated by some other role quietly producing
one.  The argument is structural, not an enumeration — exhaustive `decide` over
`Role × Role` exceeds the recursion limit, and `maxRecDepth`, `decide +kernel`
and `native_decide` are all forbidden here.

**Still not claimed: that other families are internally collapse-free.**  What
is proved is that the scaffold family is closed, not that `hub`, `branch`,
`rail` and the rest are injective on their own parameters.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Protocol

open Tile.ATAM

/-! ## 1. The canonical form of a scaffold tile -/

/-- **First-match lookup past two entries carrying the same glue.**

The generic fact behind the backbone's normal form, and it is generic: nothing
here mentions directions, glues, or how many of either there are.  Two entries
with a common glue are found together, and the rest of the row is consulted only
when neither matches.

Proved by three `by_cases`.  The 648-way enumeration this replaces was not the
content — it was the shape of a row, restated once per combination. -/
theorem faceOf_two_same_cons (a b : Tile.Geometry.Direction 3) (g : Glue)
    (rest : List (Tile.Geometry.Direction 3 × Glue))
    (d : Tile.Geometry.Direction 3) :
    faceOf ((a, g) :: (b, g) :: rest) d =
      if d = a ∨ d = b then some g else faceOf rest d := by
  by_cases ha : a = d
  · subst ha
    simp [faceOf]
  · by_cases hb : b = d
    · subst hb
      simp [faceOf, ha, Ne.symm ha]
    · rw [faceOf, faceOf, List.find?_cons_of_neg (by simpa using ha),
        List.find?_cons_of_neg (by simpa using hb)]
      rw [if_neg]
      rintro (rfl | rfl)
      · exact ha rfl
      · exact hb rfl

/-- **The canonical form of a backbone node's tile.**  Now a corollary of the
lookup lemma rather than an enumeration: the chain entries come first and share
their glue, so they are found together, and the tee is consulted only on a
direction neither chain side claims. -/
theorem roleTile_scaffoldNode_apply (a b s : Side) (t : TeeKind)
    (d : Tile.Geometry.Direction 3) :
    roleTile (.scaffoldNode a b t s) d =
      if d = a.dir ∨ d = b.dir then
        some Glue.scaffoldStep
      else
        match t with
        | .plain => none
        | .cap   => if d = s.dir then some Glue.capBind else none
        | .drop  => if d = s.dir then some Glue.scaffoldDrop else none := by
  show faceOf (faceList (.scaffoldNode a b t s)) d = _
  simp only [faceList]
  rw [faceOf_two_same_cons]
  by_cases h : d = a.dir ∨ d = b.dir
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    cases t
    · rfl
    · by_cases hs : s.dir = d
      · subst hs; simp [faceOf]
      · rw [faceOf, List.find?_cons_of_neg (by simpa using hs)]
        simp [Ne.symm hs]
    · by_cases hs : s.dir = d
      · subst hs; simp [faceOf]
      · rw [faceOf, List.find?_cons_of_neg (by simpa using hs)]
        simp [Ne.symm hs]

/-! ## 2. The three collapses -/

/-- **A plain node ignores its side parameter.** -/
theorem scaffoldNode_plain_side_irrelevant (a b s s' : Side) :
    roleTile (.scaffoldNode a b .plain s) = roleTile (.scaffoldNode a b .plain s') := by
  funext d
  rw [roleTile_scaffoldNode_apply, roleTile_scaffoldNode_apply]

/-- **The two chain sides commute.** -/
theorem scaffoldNode_chain_comm (a b s : Side) (t : TeeKind) :
    roleTile (.scaffoldNode a b t s) = roleTile (.scaffoldNode b a t s) := by
  funext d
  rw [roleTile_scaffoldNode_apply, roleTile_scaffoldNode_apply]
  by_cases h : d = a.dir ∨ d = b.dir
  · rw [if_pos h, if_pos (Or.symm h)]
  · rw [if_neg h, if_neg (fun hc => h (Or.symm hc))]

/-- **A tee on a side the chain already uses is erased.** The constructor
accepts `s ∈ {a, b}`, and the tile is then the one a `plain` node produces. -/
theorem scaffoldNode_tee_shadowed (a b s : Side) (t : TeeKind)
    (hs : s = a ∨ s = b) :
    roleTile (.scaffoldNode a b t s) = roleTile (.scaffoldNode a b .plain s) := by
  funext d
  rw [roleTile_scaffoldNode_apply, roleTile_scaffoldNode_apply]
  by_cases h : d = a.dir ∨ d = b.dir
  · rw [if_pos h, if_pos h]
  · have hd : d ≠ s.dir := by
      rcases hs with rfl | rfl
      · exact fun hc => h (Or.inl hc)
      · exact fun hc => h (Or.inr hc)
    rw [if_neg h, if_neg h]
    cases t <;> simp [hd]

/-- **A shadowed cap, a shadowed drop and a plain node are one tile.** -/
theorem scaffoldNode_shadowed_tees_agree (a b s s' : Side) (t t' : TeeKind)
    (hs : s = a ∨ s = b) (hs' : s' = a ∨ s' = b) :
    roleTile (.scaffoldNode a b t s) = roleTile (.scaffoldNode a b t' s') := by
  rw [scaffoldNode_tee_shadowed a b s t hs, scaffoldNode_tee_shadowed a b s' t' hs',
    scaffoldNode_plain_side_irrelevant a b s s']

/-- **When the tee is not shadowed it does distinguish.** So the collapse above
is caused by the shadowing, not by the tee being inert. -/
theorem scaffoldNode_tee_visible_distinguishes :
    roleTile (.scaffoldNode .xp .xn .cap .yp)
      ≠ roleTile (.scaffoldNode .xp .xn .drop .yp) := by
  intro h
  have := congrFun h Side.yp.dir
  revert this
  decide

/-! ## 3. What this costs the replacement inventory -/

/-- **The role-to-tile map is not injective.** -/
theorem roleTile_not_injective : ¬ Function.Injective roleTile := by
  intro h
  have := h (scaffoldNode_plain_side_irrelevant .xp .xn .yp .yn)
  exact absurd this (by decide)

/-- **Dropping a role does not drop its tile.** A role distinct from the
excluded one produces the excluded one's tile, so a replacement inventory built
by deleting constructors still contains the physical tile it meant to remove. -/
theorem tile_survives_role_exclusion :
    ∃ r : Role, r ≠ .scaffoldNode .xp .xn .plain .yp ∧
      roleTile r = roleTile (.scaffoldNode .xp .xn .plain .yp) :=
  ⟨.scaffoldNode .xp .xn .plain .yn, by decide,
    scaffoldNode_plain_side_irrelevant .xp .xn .yn .yp⟩

/-- **The exclusion predicate a replacement inventory must actually prove**: no
role of the final type produces the tile, quantified over the final roles rather
than over the old ones. -/
def ExcludesTile {F : Type} (finalTile : F → TileType 3 (GluePort Glue))
    (t : TileType 3 (GluePort Glue)) : Prop := ∀ f : F, finalTile f ≠ t

/-- **Restricting the old role type does not by itself discharge
`ExcludesTile`.** Taking the final roles to be everything except one old role
leaves that role's tile in the image, so the predicate fails on the very tile
the restriction was aimed at. -/
theorem restriction_fails_ExcludesTile :
    ¬ ExcludesTile
        (fun f : {r : Role // r ≠ .scaffoldNode .xp .xn .plain .yp} => roleTile f.1)
        (roleTile (.scaffoldNode .xp .xn .plain .yp)) := by
  intro h
  obtain ⟨r, hne, heq⟩ := tile_survives_role_exclusion
  exact h ⟨r, hne⟩ heq

/-- **A well-formedness condition that removes the shadowing defect at the
source.** A backbone node is well-formed when its tee, if it has one, is on a
side the chain does not already use.  Under this condition the tee is visible,
so the constructor's parameters mean what they say. -/
def ScaffoldWF : Role → Prop
  | .scaffoldNode a b t s => t = .plain ∨ (s ≠ a ∧ s ≠ b)
  | _ => True

/-- **The defect is exactly the failure of `ScaffoldWF`.** A node whose tee is
erased is one this predicate rejects, and conversely. -/
theorem not_ScaffoldWF_iff_shadowed (a b s : Side) (t : TeeKind) (ht : t ≠ .plain) :
    ¬ ScaffoldWF (.scaffoldNode a b t s) ↔ (s = a ∨ s = b) := by
  simp only [ScaffoldWF, not_or, not_and_or, not_not]
  constructor
  · rintro ⟨-, h⟩
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact ⟨ht, Or.inl rfl⟩
    · exact ⟨ht, Or.inr rfl⟩


/-! ## 4. The scaffold family does not leak

Every collapse above lives inside `scaffoldNode`.  That is only useful if the
family is closed — if some other role could produce a backbone tile, an
exclusion argument confined to the scaffold family would miss it.  It cannot:
a backbone tile always carries the chain glue, only the backbone and the
launcher ever emit that glue, and the launcher is separated from every
backbone tile by the hub label it carries and a backbone never does. -/

/-- Every scaffold face is blank or carries one of the three scaffold glues. -/
theorem scaffoldNode_face_cases (a b s : Side) (t : TeeKind)
    (d : Tile.Geometry.Direction 3) :
    roleTile (.scaffoldNode a b t s) d = none ∨
      roleTile (.scaffoldNode a b t s) d = some Glue.scaffoldStep ∨
      roleTile (.scaffoldNode a b t s) d = some Glue.capBind ∨
      roleTile (.scaffoldNode a b t s) d = some Glue.scaffoldDrop := by
  rw [roleTile_scaffoldNode_apply]
  cases t <;> split_ifs <;> simp

/-- The chain face of every scaffold node carries `scaffoldStep`. -/
theorem scaffoldNode_chain_face (a b s : Side) (t : TeeKind) :
    roleTile (.scaffoldNode a b t s) a.dir = some Glue.scaffoldStep := by
  rw [roleTile_scaffoldNode_apply, if_pos (Or.inl rfl)]

/-- Only a scaffold node or the launcher can carry `scaffoldStep`. -/
theorem scaffoldStep_source {r : Role} {d : Tile.Geometry.Direction 3}
    (h : port r d = some Glue.scaffoldStep) :
    (∃ a b t s, r = .scaffoldNode a b t s) ∨ r = .launcher := by
  have hm := port_mem_faceList h
  cases r with
  | scaffoldNode a b t s => exact Or.inl ⟨a, b, t, s, rfl⟩
  | launcher => exact Or.inr rfl
  | branch k c b => revert hm; fin_cases k <;> simp [faceList]
  | eowBranch c => revert hm; cases hc : c.eow <;> simp [faceList, hc]
  | cap a on => revert hm; cases on <;> simp [faceList]
  | climb i k => revert hm; cases i <;> cases k <;> simp [faceList]
  | _ => revert hm; simp [faceList]

/-- A scaffold-node tile never carries a hub-input glue. -/
theorem scaffoldNode_no_hubIn (a b s : Side) (t : TeeKind)
    (d : Tile.Geometry.Direction 3) (c : PassCtl) :
    roleTile (.scaffoldNode a b t s) d ≠ some (Glue.hubIn c) := by
  rcases scaffoldNode_face_cases a b s t d with h | h | h | h <;> rw [h] <;> simp

/-- The launcher's east face carries the scan-launch hub input. -/
theorem launcher_east_hubIn :
    roleTile .launcher east = some (Glue.hubIn PassCtl.scanLaunch) := by
  decide

/-- A role outside the scaffold-node family cannot define the same physical
tile as a scaffold node, so scaffold aliases do not leak into another family. -/
theorem roleTile_ne_scaffoldNode_of_ne {r : Role}
    (hr : ∀ a' b' t' s', r ≠ .scaffoldNode a' b' t' s')
    (a b s : Side) (t : TeeKind) :
    roleTile r ≠ roleTile (.scaffoldNode a b t s) := by
  intro heq
  have h1 : port r a.dir = some Glue.scaffoldStep := by
    change roleTile r a.dir = _
    rw [heq]
    exact scaffoldNode_chain_face a b s t
  rcases scaffoldStep_source h1 with ⟨a', b', t', s', rfl⟩ | rfl
  · exact hr a' b' t' s' rfl
  · exact scaffoldNode_no_hubIn a b s t east PassCtl.scanLaunch
      (by rw [← heq]; exact launcher_east_hubIn)

end Protocol
end CounterProbe
end Gadgets
end Tile
