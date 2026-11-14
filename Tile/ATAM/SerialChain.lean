/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.Frontier
public import Tile.ATAM.ForcedPrefix
public import Tile.ATAM.Terminal

@[expose] public section


/-!
# Serial chains: a forced prefix from a list of serial placements

A *serial step* is one cell, one tile, an input face and an output face.  A
list of serial steps is a *serial chain* at a base state when

* the cells are pairwise distinct and all vacant at the base state,
* every live face of a step's tile other than its input and output faces is
  aimed at a cell occupied at the base state (this is how a probe reads a bit
  by occupancy: the face aimed at the blocker bonds nothing),
* consecutive steps are adjacent through the output face, the next input face
  is the opposite of the previous output face, and the whole inventory answers
  the published output label with exactly the next tile,
* the last output label has no receiver in the inventory.

`serialChain_forced` turns such a chain, together with a singleton frontier for
its first step, into a `ForcedPrefix` whose every cut has exactly one enabled
move, ending in a terminal state that carries exactly the chain's tiles on the
chain's cells and agrees with the base state elsewhere.  It is the one generic
lemma behind the R2 record reader; the reader itself only has to supply the
list and check the local facts.
-/

namespace Tile
namespace ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- One serial placement: a cell, a tile, its input face and its output face. -/
structure SerialStep (d : ℕ) (Label : Type*) where
  pos : Geometry.Position d
  tile : TileType d (GluePort Label)
  inD : Geometry.Direction d
  outD : Geometry.Direction d

/-- Two consecutive serial steps: adjacency through the output face, opposite
input face, and whole-inventory receiver uniqueness for the output label. -/
def SerialStep.Follows (S : System d Label) (a b : SerialStep d Label) : Prop :=
  b.pos = nbr a.pos a.outD ∧ b.inD = a.outD.opposite ∧
    UniqueIncomingTile S a.outD.opposite (a.tile a.outD) b.tile

/-- The local conditions a serial chain needs at its base state `st`. -/
structure SerialChain (S : System d Label) (st : S.State)
    (steps : List (SerialStep d Label)) : Prop where
  nodup : (steps.map SerialStep.pos).Nodup
  vacant : ∀ s ∈ steps, st.1 s.pos = none
  live : ∀ s ∈ steps, ∀ e : Geometry.Direction d, e ≠ s.inD → e ≠ s.outD →
    s.tile e ≠ none → st.1 (nbr s.pos e) ≠ none
  chain : List.IsChain (SerialStep.Follows S) steps

/-! ## Two variants of the serial frontier update -/

/-- Every live face other than `outD` is aimed at an occupied cell, and the
output label is answered by exactly `u'`: the placement creates exactly one
move. -/
theorem newMoves_eq_singleton_of_live_occupied {S : System d Label}
    {A : RawAssembly d (GluePort Label)} {n : Geometry.Position d}
    {u u' : TileType d (GluePort Label)} {outD : Geometry.Direction d}
    (hlive : ∀ e, e ≠ outD → u e ≠ none → ¬ Configuration.Vacant A (nbr n e))
    (hvac : Configuration.Vacant A (nbr n outD))
    (hin : incomingTiles S u outD = {u'}) :
    newMoves S A n u = {(nbr n outD, u')} := by
  ext ⟨p, t⟩
  simp only [newMoves, Finset.mem_biUnion, Finset.mem_image, mem_vacantOutDirs,
    Prod.mk.injEq, Finset.mem_singleton]
  constructor
  · rintro ⟨e, hvac', t', ht', hp, rfl⟩
    by_cases hout : e = outD
    · subst hout
      rw [hin, Finset.mem_singleton] at ht'
      exact ⟨hp.symm, ht'⟩
    · by_cases hblank : u e = none
      · rw [incomingTiles_of_blank hblank] at ht'
        exact absurd ht' (by simp)
      · exact absurd hvac' (hlive e hout hblank)
  · rintro ⟨rfl, rfl⟩
    exact ⟨outD, hvac, _, by rw [hin]; exact Finset.mem_singleton_self _, rfl, rfl⟩

/-- Every live face other than `outD` is aimed at an occupied cell, and the
output label has no receiver: the placement creates no move. -/
theorem newMoves_eq_empty_of_live_occupied {S : System d Label}
    {A : RawAssembly d (GluePort Label)} {n : Geometry.Position d}
    {u : TileType d (GluePort Label)} {outD : Geometry.Direction d}
    (hlive : ∀ e, e ≠ outD → u e ≠ none → ¬ Configuration.Vacant A (nbr n e))
    (hnone : incomingTiles S u outD = ∅) :
    newMoves S A n u = ∅ := by
  ext ⟨p, t⟩
  simp only [newMoves, Finset.mem_biUnion, Finset.mem_image, mem_vacantOutDirs,
    Prod.mk.injEq]
  constructor
  · rintro ⟨e, hvac', t', ht', -, -⟩
    by_cases hout : e = outD
    · subst hout
      rw [hnone] at ht'
      exact absurd ht' (by simp)
    · by_cases hblank : u e = none
      · rw [incomingTiles_of_blank hblank] at ht'
        exact absurd ht' (by simp)
      · exact absurd hvac' (hlive e hout hblank)
  · intro h
    exact absurd h (by simp)

/-! ## The chain theorem -/

/-- **A serial chain is a forced prefix ending terminal.**  From a state whose
whole-inventory frontier is exactly the first step, every step is the unique
enabled move at its cut; the final state is terminal, carries exactly the
chain's tiles on the chain's cells, and agrees with the base state elsewhere. -/
theorem serialChain_forced (S : System d Label) (hτ : S.temperature = 1)
    (rest : List (SerialStep d Label)) :
    ∀ (s0 : SerialStep d Label) (st : S.State),
      (∀ p t, S.CanAttach st p t ↔ p = s0.pos ∧ t = s0.tile) →
      st.1 (nbr s0.pos s0.inD) ≠ none →
      SerialChain S st (s0 :: rest) →
      incomingTiles S ((s0 :: rest).getLast (List.cons_ne_nil _ _)).tile
        ((s0 :: rest).getLast (List.cons_ne_nil _ _)).outD = ∅ →
      ∃ P : ForcedPrefix S (rest.length + 1),
        P.state 0 = st ∧
        (∀ i : Fin (rest.length + 1),
          P.pos i = ((s0 :: rest).get i).pos ∧ P.tile i = ((s0 :: rest).get i).tile) ∧
        (∀ s ∈ s0 :: rest, (P.state (Fin.last _)).1 s.pos = some s.tile) ∧
        (∀ p, (∀ s ∈ s0 :: rest, p ≠ s.pos) → (P.state (Fin.last _)).1 p = st.1 p) ∧
        S.Terminal (P.state (Fin.last _)) := by
  induction rest with
  | nil =>
      intro s0 st hF hocc hchain hlast
      have h0 : S.CanAttach st s0.pos s0.tile := (hF _ _).mpr ⟨rfl, rfl⟩
      let st' := S.attachState st s0.pos s0.tile h0
      have hraw : st'.1 = st.1.place s0.pos s0.tile := S.attachState_val _ _ _ _
      have hlive : ∀ e, e ≠ s0.outD → s0.tile e ≠ none →
          ¬ Configuration.Vacant st.1 (nbr s0.pos e) := by
        intro e hout hne
        by_cases hin : e = s0.inD
        · subst hin
          exact hocc
        · exact hchain.live s0 (List.mem_singleton_self _) e hin hout hne
      have hterm : S.Terminal st' := by
        rw [System.terminal_iff_no_canAttach]
        intro p t
        apply ((EnabledFrontier.ofCanAttachIff hF).advance hτ h0).not_canAttach_of_moves_eq_empty
        show ((EnabledFrontier.ofCanAttachIff hF).moves.filter fun m => m.1 ≠ s0.pos) ∪
          newMoves S st.1 s0.pos s0.tile = ∅
        rw [advance_moves_eq _ rfl]
        exact newMoves_eq_empty_of_live_occupied hlive (by simpa using hlast)
      refine ⟨ForcedPrefix.prepend (ForcedPrefix.nil st') st s0.pos s0.tile h0 hF rfl,
        rfl, ?_, ?_, ?_, hterm⟩
      · intro i
        have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp (by simp))
        subst hi
        exact ⟨rfl, rfl⟩
      · intro s hs
        rw [List.mem_singleton] at hs
        subst hs
        show st'.1 s.pos = some s.tile
        rw [hraw, Configuration.place_same]
      · intro p hp
        show st'.1 p = st.1 p
        rw [hraw, Configuration.place_of_ne _ _ (hp s0 (List.mem_singleton_self _))]
  | cons s1 rest ih =>
      intro s0 st hF hocc hchain hlast
      have h0 : S.CanAttach st s0.pos s0.tile := (hF _ _).mpr ⟨rfl, rfl⟩
      let st' := S.attachState st s0.pos s0.tile h0
      have hraw : st'.1 = st.1.place s0.pos s0.tile := S.attachState_val _ _ _ _
      obtain ⟨hpos1, hin1, huniq1⟩ : SerialStep.Follows S s0 s1 :=
        (List.isChain_cons_cons.mp hchain.chain).1
      have hchain' : List.IsChain (SerialStep.Follows S) (s1 :: rest) :=
        (List.isChain_cons_cons.mp hchain.chain).2
      have hnodup' : ((s1 :: rest).map SerialStep.pos).Nodup := by
        have := hchain.nodup
        rw [List.map_cons, List.nodup_cons] at this
        exact this.2
      have hs0_notin : ∀ s ∈ s1 :: rest, s.pos ≠ s0.pos := by
        intro s hs heq
        have := hchain.nodup
        rw [List.map_cons, List.nodup_cons] at this
        exact this.1 (List.mem_map.mpr ⟨s, hs, heq⟩)
      have hlive : ∀ e, e ≠ s0.outD → s0.tile e ≠ none →
          ¬ Configuration.Vacant st.1 (nbr s0.pos e) := by
        intro e hout hne
        by_cases hin : e = s0.inD
        · subst hin
          exact hocc
        · exact hchain.live s0 (List.mem_cons_self) e hin hout hne
      have hvac1 : Configuration.Vacant st.1 (nbr s0.pos s0.outD) := by
        rw [← hpos1]
        exact hchain.vacant s1 (List.mem_cons_of_mem _ List.mem_cons_self)
      -- the frontier after `s0` is exactly `s1`
      have hF' : ∀ p t, S.CanAttach st' p t ↔ p = s1.pos ∧ t = s1.tile := by
        intro p t
        have hmoves : ((EnabledFrontier.ofCanAttachIff hF).advance hτ h0).moves =
            {(s1.pos, s1.tile)} := by
          show ((EnabledFrontier.ofCanAttachIff hF).moves.filter fun m => m.1 ≠ s0.pos) ∪
            newMoves S st.1 s0.pos s0.tile = _
          rw [advance_moves_eq _ rfl, hpos1]
          exact newMoves_eq_singleton_of_live_occupied hlive hvac1
            (incomingTiles_eq_singleton huniq1)
        exact ((EnabledFrontier.ofCanAttachIff hF).advance hτ h0).canAttach_iff_of_singleton
          hmoves p t
      have hocc' : st'.1 (nbr s1.pos s1.inD) ≠ none := by
        rw [hpos1, hin1, nbr_nbr_opposite, hraw, Configuration.place_same]
        exact Option.some_ne_none _
      have hchainSt' : SerialChain S st' (s1 :: rest) :=
        { nodup := hnodup'
          vacant := by
            intro s hs
            rw [hraw, Configuration.place_of_ne _ _ (hs0_notin s hs)]
            exact hchain.vacant s (List.mem_cons_of_mem _ hs)
          live := by
            intro s hs e hin hout hne
            have hbase := hchain.live s (List.mem_cons_of_mem _ hs) e hin hout hne
            rw [hraw]
            by_cases hq : nbr s.pos e = s0.pos
            · rw [hq, Configuration.place_same]
              exact Option.some_ne_none _
            · rw [Configuration.place_of_ne _ _ hq]
              exact hbase
          chain := hchain' }
      have hlast' : incomingTiles S ((s1 :: rest).getLast (List.cons_ne_nil _ _)).tile
          ((s1 :: rest).getLast (List.cons_ne_nil _ _)).outD = ∅ := by
        rwa [List.getLast_cons (List.cons_ne_nil _ _)] at hlast
      obtain ⟨P', hP'0, hP'idx, hP'placed, hP'else, hP'term⟩ :=
        ih s1 st' hF' hocc' hchainSt' hlast'
      refine ⟨ForcedPrefix.prepend P' st s0.pos s0.tile h0 hF hP'0.symm, rfl, ?_, ?_, ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact ⟨rfl, rfl⟩
        | succ j =>
            obtain ⟨hp, ht⟩ := hP'idx j
            exact ⟨hp, ht⟩
      · intro s hs
        show (P'.state (Fin.last _)).1 s.pos = some s.tile
        rcases List.mem_cons.mp hs with rfl | hs
        · rw [hP'else s.pos (fun s' hs' => (hs0_notin s' hs').symm), hraw,
            Configuration.place_same]
        · exact hP'placed s hs
      · intro p hp
        show (P'.state (Fin.last _)).1 p = st.1 p
        rw [hP'else p (fun s hs => hp s (List.mem_cons_of_mem _ hs)), hraw,
          Configuration.place_of_ne _ _ (hp s0 List.mem_cons_self)]
      · exact hP'term

/-! ## Exposure: only the last output face of a chain is left open -/

/-- Along a serial chain, every step but the last publishes into the cell of a
later step. -/
theorem isChain_follows_out {S : System d Label} :
    ∀ (l : List (SerialStep d Label)), List.IsChain (SerialStep.Follows S) l →
      ∀ s ∈ l.dropLast, nbr s.pos s.outD ∈ l.map SerialStep.pos
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: rest, h => by
      obtain ⟨⟨hpos, -, -⟩, htail⟩ := List.isChain_cons_cons.mp h
      intro s hs
      rw [List.dropLast_cons_cons, List.mem_cons] at hs
      rcases hs with rfl | hs
      · rw [← hpos]
        exact List.mem_map.mpr ⟨b, by simp, rfl⟩
      · have := isChain_follows_out (b :: rest) htail s hs
        exact List.mem_cons_of_mem _ this

/-- Along a serial chain, every step but the first is entered from the cell of
an earlier step. -/
theorem isChain_follows_in {S : System d Label} :
    ∀ (l : List (SerialStep d Label)), List.IsChain (SerialStep.Follows S) l →
      ∀ s ∈ l.tail, nbr s.pos s.inD ∈ l.map SerialStep.pos
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: rest, h => by
      obtain ⟨⟨hpos, hin, -⟩, htail⟩ := List.isChain_cons_cons.mp h
      intro s hs
      rw [List.tail_cons, List.mem_cons] at hs
      rcases hs with rfl | hs
      · rw [hpos, hin, nbr_nbr_opposite]
        exact List.mem_map.mpr ⟨a, by simp, rfl⟩
      · have := isChain_follows_in (b :: rest) htail s hs
        exact List.mem_cons_of_mem _ this

/-- **Exposure of a placed serial chain.**  Let `A` hold every step's tile on
its cell and agree with the base state elsewhere (the final state of
`serialChain_forced`).  Then a live face of a chain tile aimed at a vacant cell
of `A` is the output face of the last step: the input faces are bonded to the
previous step (or, for the first step, to the base state), the output faces
of all but the last step to the next step, and the side faces to base-occupied
cells. -/
theorem SerialChain.exposed {S : System d Label} {st : S.State}
    {l : List (SerialStep d Label)} (hc : SerialChain S st l) (hne : l ≠ [])
    (hocc : st.1 (nbr (l.head hne).pos (l.head hne).inD) ≠ none)
    (A : RawAssembly d (GluePort Label)) (hplaced : ∀ s ∈ l, A s.pos = some s.tile)
    (hrest : ∀ p, (∀ s ∈ l, p ≠ s.pos) → A p = st.1 p) :
    ∀ s ∈ l, ∀ e, s.tile e ≠ none → A (nbr s.pos e) = none →
      s = l.getLast hne ∧ e = (l.getLast hne).outD := by
  have occ : ∀ q, (st.1 q ≠ none ∨ q ∈ l.map SerialStep.pos) → A q ≠ none := by
    intro q hq
    by_cases hmem : q ∈ l.map SerialStep.pos
    · obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hmem
      rw [hplaced s' hs']
      exact Option.some_ne_none _
    · rw [hrest q (fun s' hs' heq => hmem (List.mem_map.mpr ⟨s', hs', heq.symm⟩))]
      exact hq.resolve_right hmem
  intro s hs e hface hvac
  by_cases hin : e = s.inD
  · exfalso
    subst hin
    cases l with
    | nil => exact hne rfl
    | cons a t =>
        by_cases ht : s ∈ t
        · exact occ _ (Or.inr (isChain_follows_in (a :: t) hc.chain s ht)) hvac
        · have hsa : s = a := by
            rcases List.mem_cons.mp hs with h | h
            · exact h
            · exact absurd h ht
          subst hsa
          exact occ _ (Or.inl hocc) hvac
  by_cases hout : e = s.outD
  · subst hout
    have hsplit := List.dropLast_concat_getLast hne
    rw [← hsplit, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · exact absurd hvac (occ _ (Or.inr (isChain_follows_out l hc.chain s hs)))
    · exact ⟨rfl, rfl⟩
  · exact absurd hvac (occ _ (Or.inl (hc.live s hs e hin hout hface)))

#print axioms serialChain_forced
#print axioms SerialChain.exposed

end ATAM
end Tile
