/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.ReaderInstance

@[expose] public section


/-!
# A keyed spanning-tree check for large seeds

`FiniteSeed.treeOKB` walks the spanning tree of a seed by evaluating the raw
assembly (a chain of pointwise updates of a function on positions) and by
membership in a finset of positions; in the kernel both compare positions as
functions, once per seed cell for every seed cell.  For seeds of several
hundred cells this is the dominant cost of a seed certificate.

`walkKeyB` checks the same parent steps on integer triples: the parent of every
later cell is found among the cells already walked by its coordinate triple
(`lookupKey`), the child is the neighbour of the parent in the step direction,
and the two stock tiles bond positively in that direction.  `treeOKB_keyed`
derives `treeOKB` from it and the distinctness of the cells.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.TreeKeyed

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.FiniteSeed
open Tile.Checker.TreeStock
open Tile.Construction.Prefix.Q6serGen
open Tile.Construction.Passes.Driver Tile.Construction.Prefix.PrefixReader
open Tile.Construction.Prefix.ReaderInstance (manifestOf treeOf raw_value cellKey_inj
  manifestOf_positions)

/-- The stock row recorded for a coordinate triple (the first match). -/
def lookupKey (k : ℤ × ℤ × ℤ) : List ((ℤ × ℤ × ℤ) × Nat) → Option Nat
  | [] => none
  | e :: es => if e.1 = k then some e.2 else lookupKey k es

theorem lookupKey_mem {k : ℤ × ℤ × ℤ} :
    ∀ {done : List ((ℤ × ℤ × ℤ) × Nat)} {r : Nat}, lookupKey k done = some r → (k, r) ∈ done
  | [], _, h => by simp [lookupKey] at h
  | e :: es, r, h => by
      unfold lookupKey at h
      split_ifs at h with he
      · cases h
        rw [← he]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (lookupKey_mem h)

/-- **The keyed walk.**  `done` lists the coordinate triples and stock rows of
the cells already walked. -/
def walkKeyB (law : Model.InteractionLaw (GluePort Label)) :
    List ((ℤ × ℤ × ℤ) × Nat) → List (Position 3 × Nat) → List (ParentStep 3) → Bool
  | _, [], [] => true
  | done, c :: cs, s :: ss =>
      (match lookupKey (cellKey s.parent) done with
        | some rp =>
            decide (cellKey c.1 = cellKey (nbr s.parent s.direction)) &&
              decide (0 < bondStrength law (tileOf rp) (tileOf c.2) s.direction)
        | none => false) &&
      walkKeyB law ((cellKey c.1, c.2) :: done) cs ss
  | _, _, _ => false

/-- **Soundness of the keyed walk**: it is the walk of `treeOKB`, whenever the
walked triples name seen cells with their tiles and every remaining cell carries
its tile. -/
theorem walkKeyB_sound (law : Model.InteractionLaw (GluePort Label))
    (raw : RawAssembly 3 (GluePort Label)) :
    ∀ (rest : List (Position 3 × Nat)) (parents : List (ParentStep 3))
      (done : List ((ℤ × ℤ × ℤ) × Nat)) (seen : Finset (Position 3)),
      (∀ e ∈ done, ∃ q ∈ seen, cellKey q = e.1 ∧ raw q = some (tileOf e.2)) →
      (∀ c ∈ rest, raw c.1 = some (tileOf c.2)) →
      walkKeyB law done rest parents = true →
      walkOKB law raw seen (rest.map Prod.fst) parents = true
  | [], [], _, _, _, _, _ => rfl
  | [], _ :: _, _, _, _, _, h => by simp [walkKeyB] at h
  | _ :: _, [], _, _, _, _, h => by simp [walkKeyB] at h
  | c :: cs, s :: ss, done, seen, hd, hr, h => by
      simp only [walkKeyB, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      cases hl : lookupKey (cellKey s.parent) done with
      | none =>
          rw [hl] at h1
          exact absurd h1 Bool.false_ne_true
      | some rp =>
          rw [hl] at h1
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
          obtain ⟨hpos, hbond⟩ := h1
          obtain ⟨q, hq, hqk, hqraw⟩ := hd _ (lookupKey_mem hl)
          have hqp : q = s.parent := cellKey_inj hqk
          subst hqp
          have hc := hr c List.mem_cons_self
          show (parentStepOKB law raw seen c.1 s &&
            walkOKB law raw (insert c.1 seen) (cs.map Prod.fst) ss) = true
          rw [Bool.and_eq_true]
          refine ⟨(parentStepOKB_eq_true_iff law raw seen c.1 s).mpr
            ⟨_, _, hqraw, hc, ⟨hq, cellKey_inj hpos⟩, hbond⟩, ?_⟩
          refine walkKeyB_sound law raw cs ss _ _ ?_
            (fun c' hc' => hr c' (List.mem_cons_of_mem _ hc')) h2
          intro e he
          rcases List.mem_cons.mp he with rfl | he
          · exact ⟨c.1, Finset.mem_insert_self _ _, rfl, hc⟩
          · obtain ⟨q, hq, h1, h2⟩ := hd e he
            exact ⟨q, Finset.mem_insert_of_mem hq, h1, h2⟩

/-- **The spanning-tree check from the keyed walk.** -/
theorem treeOKB_keyed (L : List (Position 3 × Nat)) (parents : List (ParentStep 3))
    (hne : L ≠ []) (hnodup : (L.map Prod.fst).Nodup)
    (hwalk : walkKeyB (physics labelCount).interactionLaw
      ((L.take 1).map fun e => (cellKey e.1, e.2)) L.tail parents = true) :
    treeOKB (physics labelCount).interactionLaw (manifestOf L) (treeOf L parents) = true := by
  obtain ⟨r, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hraw : ∀ c ∈ r :: rest, Manifest.raw (manifestOf (r :: rest)) c.1 = some (tileOf c.2) :=
    fun c hc => raw_value _ hnodup c hc
  unfold treeOKB
  show (decide ((r :: rest).map Prod.fst).Nodup &&
      decide (((r :: rest).map Prod.fst).toFinset = (manifestOf (r :: rest)).supportFinset) &&
      decide (Manifest.raw (manifestOf (r :: rest)) r.1 ≠ none) &&
      walkOKB (physics labelCount).interactionLaw (Manifest.raw (manifestOf (r :: rest))) {r.1}
        (rest.map Prod.fst) parents) = true
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨hnodup, ?_⟩, ?_⟩, ?_⟩
  · rw [Manifest.supportFinset, manifestOf_positions]
  · rw [hraw r List.mem_cons_self]
    exact Option.some_ne_none _
  · refine walkKeyB_sound _ _ rest parents _ _ ?_ (fun c hc => hraw c (List.mem_cons_of_mem _ hc))
      hwalk
    intro e he
    simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
      List.mem_singleton] at he
    subst he
    exact ⟨r.1, Finset.mem_singleton_self _, rfl, hraw r List.mem_cons_self⟩

/-! ## A bucketed key index

Membership of a coordinate triple in a list of `n` triples costs `n`
comparisons in the kernel.  A bucketed index groups the triples by column
block (`x / 32`); a query scans the block labels and then one block.
`indexCheckB` ties an index to a key list with work linear in the key list per
block, and `kmem_iff` turns index queries into list membership. -/

/-- A coordinate triple. -/
abbrev Key := ℤ × ℤ × ℤ

/-- The column block of a triple. -/
def bucketOf (k : Key) : ℤ := k.1 / 32

/-- The triples of the first block labelled `i` (empty if there is none). -/
def bget : List (ℤ × List Key) → ℤ → List Key
  | [], _ => []
  | b :: bs, i => if b.1 = i then b.2 else bget bs i

/-- Membership through the index. -/
def kmem (B : List (ℤ × List Key)) (k : Key) : Bool := decide (k ∈ bget B (bucketOf k))

/-- **The index check**: every key is found through the index, and every block
lists only keys of the key list with that block label, which are distinct. -/
def indexCheckB (B : List (ℤ × List Key)) (keys : List Key) : Bool :=
  keys.all (fun k => kmem B k) &&
    B.all (fun b =>
      decide (keys.filter (fun k => decide (bucketOf k = b.1))).Nodup &&
        b.2.all (fun k => decide (k ∈ keys.filter (fun k' => decide (bucketOf k' = b.1)))))

theorem mem_bget {k : Key} : ∀ {B : List (ℤ × List Key)} {i : ℤ},
    k ∈ bget B i → ∃ b ∈ B, b.1 = i ∧ k ∈ b.2
  | [], _, h => by simp [bget] at h
  | b :: bs, i, h => by
      unfold bget at h
      split_ifs at h with hb
      · exact ⟨b, List.mem_cons_self, hb, h⟩
      · obtain ⟨b', hb', h1, h2⟩ := mem_bget h
        exact ⟨b', List.mem_cons_of_mem _ hb', h1, h2⟩

/-- A list is duplicate-free when each of its blocks is. -/
theorem nodup_of_blocks {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β) (L : List α)
    (h : ∀ a ∈ L, (L.filter (fun x => decide (f x = f a))).Nodup) : L.Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro a
  by_cases ha : a ∈ L
  · have h1 := List.nodup_iff_count_le_one.mp (h a ha) a
    rwa [List.count_filter (by simp)] at h1
  · rw [List.count_eq_zero.mpr ha]
    omega

/-- **The keys of a checked index are distinct.** -/
theorem keys_nodup {B : List (ℤ × List Key)} {keys : List Key} (h : indexCheckB B keys = true) :
    keys.Nodup := by
  have h' := h
  simp only [indexCheckB, Bool.and_eq_true, List.all_eq_true] at h'
  refine nodup_of_blocks bucketOf keys fun k hk => ?_
  obtain ⟨b, hb, hbk, -⟩ := mem_bget (of_decide_eq_true (h'.1 k hk))
  have h2 := (h'.2 b hb).1
  rw [decide_eq_true_eq, hbk] at h2
  exact h2

theorem nodup_of_keys {L : List (Position 3 × Nat)} {keys : List Key}
    (hk : L.map (fun c => cellKey c.1) = keys) (hn : keys.Nodup) : (L.map Prod.fst).Nodup := by
  refine List.Nodup.of_map cellKey ?_
  rw [List.map_map]
  rw [← hk] at hn
  exact hn

end Tile.Construction.Seed.TreeKeyed

#print axioms Tile.Construction.Seed.TreeKeyed.treeOKB_keyed
#print axioms Tile.Construction.Seed.TreeKeyed.keys_nodup
