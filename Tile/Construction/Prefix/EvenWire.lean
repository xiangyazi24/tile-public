/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Prefix.ProbeTailRouteChainReceiver

/-!
# The even splice as a respelling of the typed CHAIN wires

The even working reset and periodic return of `Tile.Construction.Prefix.Stitch` have exactly the
geometry of the odd ones: the reset phases share `Tile.Construction.Prefix.Stitch.points`,
`producer` and `finalDirection`, and the return uses the same typed faces with `spellEven`.  So each
of their source tiles is the typed CHAIN tile `Tile.Construction.Prefix.ProbeTailRouteChainTyped.TW`
spelled by the even map `spellE` (`reset_eq`, `fork_eq`, `ret_eq`).

* `spellE_injective`: the even spelling of the wires is injective (closed prefix per tag, then
  the decimal parameter, as `Tile.Construction.Prefix.ProbeTailRouteChainWire.spellW_injective`);
* `typed_recv`: **a respelled reset/return role carrying an output wire `w` of a CHAIN role on
  the face opposite that output is the receiver `recv w` of the odd route**;
* `capReentry_face`: the cap re-entry carries `spellE .toQ0` only on `xp`; its other face is the
  retained even seal edge, which is no wire spelling.

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.EvenWire

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.ProbeTailRouteChainWire
    (W spellW Tag tag num ofTag ofTag_tag num_inj Incomparable
  prefix_cases preT)
open Tile.Construction.Prefix.ProbeTailRouteChainTyped
    (ioT ioOut ioT_cases TW inF inW outs firstW finalW rInF rInW
  rOutF rOutW rPrev retW retInF retInW retOuts)
open Tile.Construction.Prefix.ProbeTailRouteChainReceiver
    (Node recv nodeInF output_target recv_inW direction_ne_opposite)
open Tile.Construction.Prefix.Stitch (ResetPhase points)

/-! ## 1. The even spelling -/

/-- The even spelling of a wire.  The seal wires and the launch keep their odd spelling. -/
def spellE : W → String
  | .rEdge p k => Tile.Construction.Prefix.Stitch.edge p k
  | .rLower true => Tile.Construction.Prefix.Stitch.firstLabel .lowerFirst
  | .rLower false => Tile.Construction.Prefix.Stitch.firstLabel .lowerMiddle
  | .rWestIn => Tile.Construction.Prefix.Stitch.firstLabel .west
  | .rUpper => Tile.Construction.Prefix.Stitch.firstLabel .head
  | .rTailFork => Tile.Construction.Prefix.Stitch.finalLabel .tail
  | .rArrive => Tile.Construction.Prefix.Stitch.finalLabel .west
  | .resetEntry => Tile.Construction.Prefix.Stitch.resetEntry
  | .fromHead => Tile.Construction.Prefix.Stitch.returnEntry
  | .toQ0 => Tile.Construction.Prefix.Stitch.returnExit
  | .retE i => Tile.Construction.Prefix.Return.spellEven (.entrance i)
  | .retM i => Tile.Construction.Prefix.Return.spellEven (.middle i)
  | .retT i => Tile.Construction.Prefix.Return.spellEven (.terminal i)
  | .retFork => Tile.Construction.Prefix.Return.spellEven .forkIn
  | .retCont => Tile.Construction.Prefix.Return.spellEven .continuePort
  | .retStop => Tile.Construction.Prefix.Return.spellEven .stopPort
  | w => spellW w

/-- The closed prefix of a tag in the even spelling. -/
def preE : Tag → String
  | .rEdge p => "c43-r1-Q6SER-working-reset-even[" ++ "c43-r1-edge[" ++
      Tile.Construction.Prefix.Stitch.edgeStem p ++ ","
  | .rLower true => spellE (.rLower true)
  | .rLower false => spellE (.rLower false)
  | .rWestIn => spellE .rWestIn
  | .rUpper => spellE .rUpper
  | .rTailFork => spellE .rTailFork
  | .rArrive => spellE .rArrive
  | .resetEntry => spellE .resetEntry
  | .fromHead => spellE .fromHead
  | .toQ0 => spellE .toQ0
  | .retE => "c43-r1-Q6RET-even[" ++ "c43-r1-Q6SER-periodic-return[" ++ "entrance" ++ ","
  | .retM => "c43-r1-Q6RET-even[" ++ "c43-r1-Q6SER-periodic-return[" ++ "middle" ++ ","
  | .retT => "c43-r1-Q6RET-even[" ++ "c43-r1-Q6SER-periodic-return[" ++ "terminal" ++ ","
  | .retFork => spellE .retFork
  | .retCont => spellE .retCont
  | .retStop => spellE .retStop
  | t => preT t

/-- The rest of an even spelling after its closed prefix. -/
def restE : W → String
  | .rEdge _ k => toString k ++ "]" ++ "]"
  | .retE i | .retM i | .retT i => toString i ++ "]" ++ "]"
  | .sEdge _ i => toString i ++ "]" ++ "]"
  | _ => ""

theorem spellE_eq (w : W) : spellE w = preE (tag w) ++ restE w := by
  cases w with
  | rEdge p k =>
      show Tile.Construction.Prefix.Stitch.edge p k = ("c43-r1-Q6SER-working-reset-even[" ++
          "c43-r1-edge[" ++
        Tile.Construction.Prefix.Stitch.edgeStem p ++ ",") ++ (toString k ++ "]" ++ "]")
      unfold Tile.Construction.Prefix.Stitch.edge Tile.Construction.Prefix.Stitch.namespaceReset
      simp only [String.append_assoc]
  | retE i =>
      show "c43-r1-Q6RET-even[" ++ Tile.Construction.Prefix.Return.lab "entrance" i ++ "]" =
        ("c43-r1-Q6RET-even[" ++ "c43-r1-Q6SER-periodic-return[" ++ "entrance" ++ ",") ++
          (toString i ++ "]" ++ "]")
      unfold Tile.Construction.Prefix.Return.lab
      simp only [String.append_assoc]
  | retM i =>
      show "c43-r1-Q6RET-even[" ++ Tile.Construction.Prefix.Return.lab "middle" i ++ "]" =
        ("c43-r1-Q6RET-even[" ++ "c43-r1-Q6SER-periodic-return[" ++ "middle" ++ ",") ++
          (toString i ++ "]" ++ "]")
      unfold Tile.Construction.Prefix.Return.lab
      simp only [String.append_assoc]
  | retT i =>
      show "c43-r1-Q6RET-even[" ++ Tile.Construction.Prefix.Return.lab "terminal" i ++ "]" =
        ("c43-r1-Q6RET-even[" ++ "c43-r1-Q6SER-periodic-return[" ++ "terminal" ++ ",") ++
          (toString i ++ "]" ++ "]")
      unfold Tile.Construction.Prefix.Return.lab
      simp only [String.append_assoc]
  | sEdge p i =>
      show Tile.Construction.Prefix.SealLN.oddNamespace _ =
          ("c43-r1-Q6SEAL-odd[" ++ "c43-r1-edge[Q6SEAL," ++
        Tile.Construction.Prefix.SealLN.phaseName p ++ ",") ++ (toString i ++ "]" ++ "]")
      unfold Tile.Construction.Prefix.SealLN.oddNamespace
      simp only [String.append_assoc]
  | rLower b => cases b <;> exact (String.append_empty).symm
  | _ => exact (String.append_empty).symm

/-- **The even closed prefixes of distinct tags are incomparable.** -/
theorem preE_incomparable : ∀ t t' : Tag, t ≠ t' →
    Incomparable (preE t).toList (preE t').toList := by
  decide +kernel

theorem tag_eq_of_spellE {w w' : W} (h : spellE w = spellE w') : tag w = tag w' := by
  by_contra hne
  rw [spellE_eq, spellE_eq] at h
  have hl := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at hl
  obtain ⟨h1, h2⟩ := preE_incomparable _ _ hne
  rcases prefix_cases _ _ hl with h3 | h3
  · exact h1 h3
  · exact h2 h3

/-- The rest of an even spelling, from the tag and the numeric parameter. -/
def restTE : Tag → ℕ → String
  | .rEdge _, k | .sEdge _, k | .retE, k | .retM, k | .retT, k => toString k ++ ("]" ++ "]")
  | _, _ => ""

theorem restE_eq (w : W) : restE w = restTE (tag w) (num w) := by
  cases w <;> simp only [restE, restTE, tag, num, String.append_assoc]

theorem num_eq_of_restE (t : Tag) (k k' : ℕ) (h : restTE t k = restTE t k') :
    num (ofTag t k) = num (ofTag t k') := by
  cases t <;> simp only [restTE] at h <;> simp only [ofTag, num] <;>
    try exact num_inj _ h

/-- **The even spelling of wires is injective.** -/
theorem spellE_injective : Function.Injective spellE := by
  intro w w' h
  have ht := tag_eq_of_spellE h
  rw [spellE_eq, spellE_eq, ht, String.append_right_inj, restE_eq, restE_eq, ht] at h
  have hn := num_eq_of_restE _ _ _ h
  rw [← ht, Tile.Construction.Prefix.ProbeTailRouteChainWire.num_ofTag] at hn
  rw [ht, Tile.Construction.Prefix.ProbeTailRouteChainWire.num_ofTag] at hn
  rw [← ofTag_tag w, ← ofTag_tag w', ht, hn]

/-! ## 2. The even source tiles are respelled typed tiles -/

/-- Even spelling of a typed tile. -/
def spellTileE (t : PhysicalTile 3 W) : PhysicalTile 3 String := fun e => (t e).map spellE

theorem spellE_firstW (p : ResetPhase) :
    spellE (firstW p) = Tile.Construction.Prefix.Stitch.firstLabel p := by cases p <;> rfl

theorem spellE_finalW (p : ResetPhase) :
    spellE (finalW p) = Tile.Construction.Prefix.Stitch.finalLabel p := by cases p <;> rfl

theorem spellE_rEdge (p : ResetPhase) (k : ℕ) :
    spellE (.rEdge p k) = Tile.Construction.Prefix.Stitch.edge p k := rfl

theorem spellE_retW (p : Tile.Construction.Prefix.Return.Port) :
    spellE (retW p) = Tile.Construction.Prefix.Return.spellEven p := by cases p <;> rfl

theorem producer_eq (p : ResetPhase) :
    Tile.Construction.Prefix.Stitch.producer p = Tile.Construction.Prefix.WorkingReset.producer
        p := by cases p <;> rfl

theorem finalDirection_eq (p : ResetPhase) :
    Tile.Construction.Prefix.Stitch.finalDirection p =
        Tile.Construction.Prefix.WorkingReset.finalDirection p := by
  cases p <;> rfl

theorem reset_eq (p : ResetPhase) (i : Fin (points p).length) :
    Tile.Construction.Prefix.Stitch.resetTile p i = spellTileE (TW (.inl (.inl ⟨p, i⟩))) := by
  funext d
  simp only [Tile.Construction.Prefix.Stitch.resetTile, spellTileE, TW, inF, inW, outs, ioT, ioOut,
    rInF, rInW, rOutF, rOutW, rPrev, producer_eq, finalDirection_eq]
  by_cases h : i.val + 1 < (points p).length
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    split_ifs <;> simp_all [spellE_firstW, spellE_rEdge]
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    split_ifs <;> simp_all [spellE_firstW, spellE_finalW, spellE_rEdge]

theorem fork_eq (b : Bool) :
    Tile.Construction.Prefix.Stitch.resetFork b = spellTileE (TW (.inl (.inr b))) := by
  funext d
  cases b <;>
    simp only [Tile.Construction.Prefix.Stitch.resetFork, spellTileE, TW, inF, inW, outs, ioT,
        ioOut,
      Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> simp_all <;> rfl

theorem ret_eq (r : Tile.Construction.Prefix.Return.Role) :
    Tile.Construction.Prefix.Return.evenFaces r = spellTileE (TW (.inr (.inl r))) := by
  funext e
  show (Tile.Construction.Prefix.Return.typedFaces r e).map
      Tile.Construction.Prefix.Return.spellEven = _
  simp only
      [spellTileE, TW, inF, inW,
      outs, ← Tile.Construction.Prefix.ProbeTailRouteChainTyped.ret_typed_eq,
    Option.map_map]
  congr 1
  funext p
  exact (spellE_retW p).symm

/-- The typed CHAIN role of a respelled stitch role (`none` for the cap re-entry). -/
def toChain : Tile.Construction.Prefix.Stitch.StitchRole →
    Option Tile.Construction.Passes.Lift.ChainStock.Role
  | .workingReset p i => some (.inl (.inl ⟨p, i⟩))
  | .resetFork b => some (.inl (.inr b))
  | .periodicReturn r => some (.inr (.inl r))
  | .capReentry => none

theorem faces_eq (r : Tile.Construction.Prefix.Stitch.StitchRole)
    (c : Tile.Construction.Passes.Lift.ChainStock.Role)
    (h : toChain r = some c) : Tile.Construction.Prefix.Stitch.faces r = spellTileE (TW c) := by
  cases r with
  | workingReset p i => cases h; exact reset_eq p i
  | resetFork b => cases h; exact fork_eq b
  | periodicReturn r => cases h; exact ret_eq r
  | capReentry => cases h

/-! ## 3. Receivers -/

/-- **A respelled role carrying an output wire on the opposite face is its odd receiver.** -/
theorem typed_recv {c c' : Tile.Construction.Passes.Lift.ChainStock.Role} {o : Direction 3} {w : W}
    {q : Node}
    (hout : (o, w) ∈ outs c) (hrecv : recv w = some q)
    (hface : spellTileE (TW c') o.opposite = some (spellE w)) : q = .role c' := by
  obtain ⟨w', hw', hspell⟩ := Option.map_eq_some_iff.mp hface
  have hww : w' = w := spellE_injective hspell
  subst w'
  obtain ⟨q₀, hq₀, _, hdir₀⟩ := output_target hout
  rw [hrecv] at hq₀
  cases hq₀
  rcases ioT_cases (inF c') (inW c') (outs c') o.opposite w hw' with hin | hout'
  · have hr := recv_inW c'
    rw [← hin.2, hrecv] at hr
    exact Option.some.inj hr
  · obtain ⟨qr, hr, -, hdir⟩ := output_target hout'
    rw [hrecv] at hr
    cases hr
    rw [hdir₀, Direction.opposite_opposite] at hdir
    exact False.elim (direction_ne_opposite _ hdir.symm)

/-- The retained even seal edge received from the cap re-entry. -/
def cap14 : String := "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL,cap,14]]"

theorem spellE_ne_cap14 (w : W) : spellE w ≠ cap14 := by
  intro h
  have hpre : ∀ t : Tag, ¬ (preE t).toList <+: cap14.toList := by decide +kernel
  apply hpre (tag w)
  rw [← h, spellE_eq, String.toList_append]
  exact List.prefix_append _ _

/-- The cap re-entry's faces. -/
theorem capReentry_some {d : Direction 3} {l : String}
    (h : Tile.Construction.Prefix.Stitch.capReentry d = some l) :
    (d = Tile.Construction.Prefix.Return.xp ∧ l = spellE .toQ0) ∨
        (d = Tile.Construction.Prefix.Return.zm ∧ l = cap14) := by
  unfold Tile.Construction.Prefix.Stitch.capReentry at h
  split_ifs at h with h1 h2
  · exact Or.inl ⟨h1, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨h2, (Option.some.inj h).symm⟩

end Tile.Construction.Prefix.EvenWire

#print axioms Tile.Construction.Prefix.EvenWire.spellE_injective
#print axioms Tile.Construction.Prefix.EvenWire.faces_eq
#print axioms Tile.Construction.Prefix.EvenWire.typed_recv
#print axioms Tile.Construction.Prefix.EvenWire.capReentry_some
