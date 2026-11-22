/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.TreeStock

@[expose] public section


/-!
# The numeric route check with positions compared as integer triples

`TreeStock.Stock.rawRouteCheck` tests membership of a cell in the list of occupied cells at
every step, and compares cells as functions `Fin 3 → ℤ`. In the kernel such a comparison goes
through the `Fintype` decision procedure for functions, which is slow and memory-hungry: on a
route of 772 cells (station `q_BODY_15_0_p00` of the Q6SER even driver) one check took 85 GB.

`fastRouteCheck` is the same check with every cell replaced by its coordinate triple
`tripleKey p = (p 0, p 1, p 2)`; `fastRouteCheck_eq` proves the two Boolean values equal, so a
generated certificate can be decided with the fast form and stated with the original one.
`nodup_tripleKey` does the same for `List.Nodup`.
-/

set_option autoImplicit false

namespace Tile.Checker.TreeStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.IndexTree

/-- The coordinate triple of a cell. -/
def tripleKey (p : Position 3) : ℤ × ℤ × ℤ := (p 0, p 1, p 2)

theorem tripleKey_injective : Function.Injective tripleKey := by
  intro p q h
  simp only [tripleKey, Prod.mk.injEq] at h
  obtain ⟨h0, h1, h2⟩ := h
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem tripleKey_eq_iff (p q : Position 3) : tripleKey p = tripleKey q ↔ p = q :=
    tripleKey_injective.eq_iff

theorem mem_map_tripleKey (p : Position 3) (l : List (Position 3)) :
    tripleKey p ∈ l.map tripleKey ↔ p ∈ l := List.mem_map_of_injective tripleKey_injective

/-- `Nodup` of a list of cells is `Nodup` of their triples. -/
theorem nodup_tripleKey (l : List (Position 3)) : (l.map tripleKey).Nodup ↔ l.Nodup :=
  List.nodup_map_iff tripleKey_injective

namespace Stock

variable (s : Stock)

/-- `routeDirection` with cells compared as triples. -/
def fastRouteDirection (current next : Position 3) : Direction 3 :=
  ((directions 3).find? fun d => decide (tripleKey (nbr current d) = tripleKey next)).getD xp

theorem fastRouteDirection_eq (current next : Position 3) :
    fastRouteDirection current next = routeDirection current next := by
  unfold fastRouteDirection routeDirection
  simp only [tripleKey_eq_iff]

/-- `rawRouteCheck` with the occupied cells carried as triples. -/
def fastRouteCheck : List (ℤ × ℤ × ℤ) → List (Position 3 × Nat) → Bool
  | _, [] => true
  | _, [_] => true
  | occupied, current :: next :: rest =>
      let out := fastRouteDirection current.1 next.1
      let r := s.rowAt current.2
      decide (tripleKey (nbr current.1 out) = tripleKey next.1) &&
      decide (tripleKey next.1 ∉ occupied) &&
      decide (s.receiversIdx r out = [next.2]) &&
      ((directions 3).all fun d => decide (d = out) ||
        decide (tripleKey (nbr current.1 d) ∈ occupied) || decide (s.receiversIdx r d = [])) &&
      fastRouteCheck (tripleKey current.1 :: occupied) (next :: rest)

/-- **The fast check computes the same Boolean as `rawRouteCheck`.** -/
theorem fastRouteCheck_eq :
    ∀ (route : List (Position 3 × Nat)) (occupied : List (Position 3)),
      s.fastRouteCheck (occupied.map tripleKey) route = s.rawRouteCheck occupied route
  | [], _ => rfl
  | [_], _ => rfl
  | current :: next :: rest, occupied => by
      have ih := fastRouteCheck_eq (next :: rest) (current.1 :: occupied)
      simp only [List.map_cons] at ih
      simp only [fastRouteCheck, rawRouteCheck, fastRouteDirection_eq, tripleKey_eq_iff,
          mem_map_tripleKey,
        ih]

/-! ## Splitting a route check into segments

The occupied list grows by one cell per step, so a long route can be checked in segments,
each in its own declaration: the segment starting at position `k` is checked against the
occupied cells `occAfter occ (route.take k)`. `fastRouteCheck_chain` joins two consecutive
segments; a generated certificate uses it to assemble the whole route from segment theorems
(kernel memory is bounded per declaration). -/

/-- The occupied triples after the steps `pre` have been taken. -/
def occAfter (occupied : List (ℤ × ℤ × ℤ)) (pre : List (Position 3 × Nat)) :
    List (ℤ × ℤ × ℤ) :=
  pre.foldl (fun o e => tripleKey e.1 :: o) occupied

theorem occAfter_append (occupied : List (ℤ × ℤ × ℤ)) (a b : List (Position 3 × Nat)) :
    occAfter occupied (a ++ b) = occAfter (occAfter occupied a) b := by
  simp [occAfter, List.foldl_append]

theorem fastRouteCheck_split :
    ∀ (pre : List (Position 3 × Nat)) (c : Position 3 × Nat) (post : List (Position 3 × Nat))
      (occupied : List (ℤ × ℤ × ℤ)),
      s.fastRouteCheck occupied (pre ++ c :: post) =
        (s.fastRouteCheck occupied (pre ++ [c]) &&
          s.fastRouteCheck (occAfter occupied pre) (c :: post))
  | [], c, post, occupied => by
      simp [fastRouteCheck, occAfter]
  | [a], c, post, occupied => by
      simp only [List.cons_append, List.nil_append, fastRouteCheck, occAfter, List.foldl_cons,
        List.foldl_nil, Bool.and_true, Bool.and_assoc]
  | a :: b :: pre, c, post, occupied => by
      have ih := fastRouteCheck_split (b :: pre) c post (tripleKey a.1 :: occupied)
      simp only [List.cons_append] at ih ⊢
      rw [fastRouteCheck, fastRouteCheck, ih]
      simp only [occAfter, List.foldl_cons, Bool.and_assoc]

/-- Split at position `k`: the first `k + 1` entries, then everything from entry `k` on. -/
theorem fastRouteCheck_take_drop (occupied : List (ℤ × ℤ × ℤ))
    (route : List (Position 3 × Nat)) (k : Nat) (hk : k < route.length) :
    s.fastRouteCheck occupied route =
      (s.fastRouteCheck occupied (route.take (k + 1)) &&
        s.fastRouteCheck (occAfter occupied (route.take k)) (route.drop k)) := by
  obtain ⟨c, post, hcp⟩ : ∃ c post, route.drop k = c :: post := by
    cases h : route.drop k with
    | nil => simp at h; omega
    | cons c post => exact ⟨c, post, rfl⟩
  have hroute : route = route.take k ++ c :: post := by rw [← hcp, List.take_append_drop]
  have htake : route.take (k + 1) = route.take k ++ [c] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk]
    have : route[k] = c := by
      have := congrArg List.head? hcp
      rw [List.head?_drop] at this
      simpa [List.getElem?_eq_getElem hk] using this
    simp [this]
  rw [htake, hcp]
  conv_lhs => rw [hroute]
  exact fastRouteCheck_split s (route.take k) c post occupied

/-- **Joining two consecutive segments.** -/
theorem fastRouteCheck_chain (occupied : List (ℤ × ℤ × ℤ)) (route : List (Position 3 × Nat))
    (k d k' : Nat) (hk' : k + d = k') (hlen : k' < route.length) :
    s.fastRouteCheck (occAfter occupied (route.take k)) (route.drop k) =
      (s.fastRouteCheck (occAfter occupied (route.take k)) ((route.drop k).take (d + 1)) &&
        s.fastRouteCheck (occAfter occupied (route.take k')) (route.drop k')) := by
  subst hk'
  rw [fastRouteCheck_take_drop s _ (route.drop k) d (by simp; omega)]
  have htk : route.take (k + d) = route.take k ++ (route.drop k).take d := List.take_add ..
  rw [List.drop_drop, htk, occAfter_append]

/-- One step of a segmented route proof: the segment of `d` steps from entry `k`, then the
rest of the route from entry `k'`. -/
theorem fastRouteCheck_step (occupied : List (ℤ × ℤ × ℤ)) (route : List (Position 3 × Nat))
    (k d k' : Nat) (hk' : k + d = k')
    (hseg : s.fastRouteCheck (occAfter occupied (route.take k)) ((route.drop k).take (d + 1)) =
        true)
    (hrest : s.fastRouteCheck (occAfter occupied (route.take k')) (route.drop k') = true)
    (hlen : k' < route.length) :
    s.fastRouteCheck (occAfter occupied (route.take k)) (route.drop k) = true := by
  rw [fastRouteCheck_chain s occupied route k d k' hk' hlen, hseg, hrest, Bool.and_self]

/-- The whole route from the rest from entry `0`. -/
theorem fastRouteCheck_of_rest_zero (occupied : List (ℤ × ℤ × ℤ))
    (route : List (Position 3 × Nat))
    (h : s.fastRouteCheck (occAfter occupied (route.take 0)) (route.drop 0) = true) :
    s.fastRouteCheck occupied route = true := by
  simpa [occAfter] using h

/-- A neighbour is never the cell itself. -/
theorem tripleKey_nbr_ne (p : Position 3) (d : Direction 3) : tripleKey (nbr p d) ≠
    tripleKey p := by
  rw [Ne, tripleKey_eq_iff]
  intro h
  apply d.step_ne_zero
  have h' : d.step + p = 0 + p := by simpa [nbr, Position.translate] using h
  exact add_right_cancel h'

/-- **A checked route visits distinct cells**, none of them (after the first) occupied. So
the `Nodup` test of a station certificate follows from its route check. -/
theorem fastRouteCheck_nodup :
    ∀ (route : List (Position 3 × Nat)) (occupied : List (ℤ × ℤ × ℤ)),
      s.fastRouteCheck occupied route = true →
        (route.map fun e => tripleKey e.1).Nodup ∧ ∀ e ∈ route.drop 1, tripleKey e.1 ∉ occupied
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | c :: n :: rest, occupied, h => by
      simp only [fastRouteCheck, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hnbr, hfree⟩, -⟩, -⟩, hrest⟩ := h
      obtain ⟨hnd, hout⟩ := fastRouteCheck_nodup (n :: rest) (tripleKey c.1 :: occupied) hrest
      refine ⟨?_, ?_⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, hnd⟩
        rw [List.map_cons, List.mem_cons, not_or]
        refine ⟨?_, ?_⟩
        · rw [← hnbr]; exact (tripleKey_nbr_ne _ _).symm
        · intro hm
          obtain ⟨e, he, hek⟩ := List.mem_map.mp hm
          exact hout e (by simpa using he) (by rw [hek]; exact List.mem_cons_self ..)
      · intro e he
        simp only [List.drop_succ_cons, List.drop_zero, List.mem_cons] at he
        rcases he with rfl | he
        · exact hfree
        · exact fun hm => hout e (by simpa using he) (List.mem_cons_of_mem _ hm)

end Stock

end Tile.Checker.TreeStock

#print axioms Tile.Checker.TreeStock.Stock.fastRouteCheck_eq
#print axioms Tile.Checker.TreeStock.nodup_tripleKey
#print axioms Tile.Checker.TreeStock.Stock.fastRouteCheck_chain
#print axioms Tile.Checker.TreeStock.Stock.fastRouteCheck_nodup
