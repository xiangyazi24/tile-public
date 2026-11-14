/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.RouteTransport

@[expose] public section


/-!
# Route certificates from a receiver decoder (P5T, step 4, generic part)

A station route certificate `RouteOK S (canonicalIndex S.tileSet) occ route` has three kinds
of content: the cells are fresh, consecutive cells are adjacent through the bond face, and the
receiver fibres at the open faces are a singleton forward and empty laterally.  This module
separates them so that each can be proved where it is cheapest:

* `Fresh occ route`: every next cell is outside the cut grown so far.  It reads only positions,
  so it can be taken from any certified route with the same cells (`fresh_of_routeOK`);
* `LabelOK S idx occ route`: adjacency and receiver checks; monotone in the cut
  (`labelOK_mono`) and joinable at a common move (`labelOK_join`);
* `routeOK_of_fresh_label`: the two give `RouteOK`;
* `DecoderOK T D`: a receiver decoder `D : face → label → tile` is consistent on the stock `T`
  when every stock tile carrying `l` on `f` is the decoded tile (or the decoder declines).
  `indexed_eq_singleton` turns one decoded bond into the forward fibre `{next}`;
* `SerialOK G inF route dirs`: a chain of bonds along given out-directions in which every other
  labelled face of a tile is its input face (the opposite of the previous out-direction) or
  faces a guard cell in `G`; `labelOK_of_serial` turns it into `LabelOK`.

No stock, label or table is fixed here.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.P5TRouteCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {L : Type} [DecidableEq L]

/-! ## 1. Receiver decoders -/

/-- A receiver decoder is consistent on a stock: a stock tile carrying `l` on face `f` is the
decoded tile, unless the decoder declines `(f, l)`. -/
def DecoderOK (T : Finset (PhysicalTile 3 L)) (D : Direction 3 → L → Option (PhysicalTile 3 L)) :
    Prop :=
  ∀ x ∈ T, ∀ f l, x f = some l → D f l = none ∨ D f l = some x

/-- **One decoded bond is the whole forward fibre.** -/
theorem indexed_eq_singleton (S : System 3 L) (T : Finset (PhysicalTile 3 L))
    (hstock : S.tileSet = T) (hstr : ∀ l, 0 < S.glue.strength l)
    (D : Direction 3 → L → Option (PhysicalTile 3 L)) (hD : DecoderOK T D)
    (u v : PhysicalTile 3 L) (o : Direction 3) (l : L) (hu : u o = some l) (hv : v ∈ T)
    (hvl : v o.opposite = some l) (hdec : D o.opposite l = some v) :
    indexedIncoming S (canonicalIndex S.tileSet) u o = {v} := by
  rw [indexedIncoming_eq_incomingTiles S _ (canonicalIndex_checkB S.tileSet)]
  ext t
  rw [mem_incomingTiles, Finset.mem_singleton]
  constructor
  · rintro ⟨ht, hb⟩
    have hb' : 0 < S.glue.bond (t o.opposite) (u o) := hb
    obtain ⟨g, hg, hug, -⟩ := (GluePhysics.bond_pos_iff S.glue _ _).mp hb'
    rw [hu] at hug
    cases hug
    rw [hstock] at ht
    rcases hD t ht o.opposite l hg with h | h
    · rw [hdec] at h
      cases h
    · rw [hdec] at h
      exact (Option.some.inj h).symm
  · rintro rfl
    refine ⟨hstock ▸ hv, ?_⟩
    show 0 < S.glue.bond (t o.opposite) (u o)
    exact (GluePhysics.bond_pos_iff S.glue _ _).mpr ⟨l, hvl, hu, hstr l⟩

/-- A face without a label receives nothing. -/
theorem indexed_eq_empty (S : System 3 L) (idx : PortIndex 3 L) (u : PhysicalTile 3 L)
    (e : Direction 3) (hu : u e = none) : indexedIncoming S idx u e = ∅ := by
  simp [indexedIncoming, hu]

/-! ## 2. Freshness and label checks -/

/-- Every next cell lies outside the cut grown so far (positions only). -/
def Fresh : Finset (Position 3) → List (PhysicalMove 3 L) → Prop
  | _, [] => True
  | _, [_] => True
  | occ, a :: b :: rest => b.1 ∉ occ ∧ Fresh (insert a.1 occ) (b :: rest)

/-- Adjacency and receiver checks of a route, without freshness. -/
def LabelOK (S : System 3 L) (idx : PortIndex 3 L) :
    Finset (Position 3) → List (PhysicalMove 3 L) → Prop
  | _, [] => True
  | _, [_] => True
  | occ, a :: b :: rest =>
      (∃ o, nbr a.1 o = b.1 ∧ indexedIncoming S idx a.2 o = {b.2} ∧
        ∀ e, e ≠ o → nbr a.1 e ∈ occ ∨ indexedIncoming S idx a.2 e = ∅) ∧
      LabelOK S idx (insert a.1 occ) (b :: rest)

/-- **Freshness and label checks are a route certificate.** -/
theorem routeOK_of_fresh_label (S : System 3 L) (idx : PortIndex 3 L) :
    ∀ (route : List (PhysicalMove 3 L)) (occ : Finset (Position 3)),
      Fresh occ route → LabelOK S idx occ route → RouteOK S idx occ route
  | [], _, _, _ => trivial
  | [_], _, _, _ => trivial
  | a :: b :: rest, occ, hf, hl => by
      obtain ⟨⟨o, hnbr, hin, hlat⟩, hrest⟩ := hl
      exact ⟨⟨o, hnbr, hnbr ▸ hf.1, hin, hlat⟩,
        routeOK_of_fresh_label S idx (b :: rest) (insert a.1 occ) hf.2 hrest⟩

/-- Freshness depends on positions only: it is read off any certified route with the same
cells, in any alphabet. -/
theorem fresh_of_routeOK {L' : Type} [DecidableEq L'] (S' : System 3 L') (idx' : PortIndex 3 L') :
    ∀ (route' : List (PhysicalMove 3 L')) (route : List (PhysicalMove 3 L))
      (occ : Finset (Position 3)),
      RouteOK S' idx' occ route' → route.map Prod.fst = route'.map Prod.fst → Fresh occ route
  | [], [], _, _, _ => trivial
  | [_], [_], _, _, _ => trivial
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | [_], _ :: _ :: _, _, _, h => by simp at h
  | _ :: _ :: _, [_], _, _, h => by simp at h
  | a' :: b' :: rest', a :: b :: rest, occ, hr, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨ha, hb, hrest⟩ := h
      obtain ⟨⟨o, hstep⟩, hr'⟩ := hr
      refine ⟨?_, ?_⟩
      · rw [hb]
        exact hstep.2.1
      · rw [ha]
        exact fresh_of_routeOK S' idx' (b' :: rest') (b :: rest) (insert a'.1 occ) hr'
          (by simp only [List.map_cons, hb, hrest])

/-- Label checks survive a larger cut. -/
theorem labelOK_mono (S : System 3 L) (idx : PortIndex 3 L) :
    ∀ (route : List (PhysicalMove 3 L)) (occ occ' : Finset (Position 3)),
      LabelOK S idx occ route → occ ⊆ occ' → LabelOK S idx occ' route
  | [], _, _, _, _ => trivial
  | [_], _, _, _, _ => trivial
  | a :: b :: rest, occ, occ', hl, hsub => by
      obtain ⟨⟨o, hnbr, hin, hlat⟩, hrest⟩ := hl
      refine ⟨⟨o, hnbr, hin, fun e he => ?_⟩, ?_⟩
      · rcases hlat e he with h | h
        · exact Or.inl (hsub h)
        · exact Or.inr h
      · exact labelOK_mono S idx (b :: rest) _ _ hrest (Finset.insert_subset_insert _ hsub)

/-- Label checks join at a common move. -/
theorem labelOK_join (S : System 3 L) (idx : PortIndex 3 L)
    (xs ys : List (PhysicalMove 3 L)) (middle : PhysicalMove 3 L)
    (occ : Finset (Position 3))
    (hfirst : LabelOK S idx occ (xs ++ [middle]))
    (hsecond : LabelOK S idx (xs.foldl (fun o m => insert m.1 o) occ) (middle :: ys)) :
    LabelOK S idx occ (xs ++ middle :: ys) := by
  induction xs generalizing occ with
  | nil => exact hsecond
  | cons a xs ih =>
    cases xs with
    | nil => exact ⟨hfirst.1, hsecond⟩
    | cons b xs => exact ⟨hfirst.1, ih _ hfirst.2 hsecond⟩

/-- Every position of the prefix is in the folded cut. -/
theorem mem_foldl_insert (xs : List (PhysicalMove 3 L)) (occ : Finset (Position 3)) :
    ∀ q, q ∈ occ ∨ q ∈ xs.map Prod.fst → q ∈ xs.foldl (fun o m => insert m.1 o) occ := by
  induction xs generalizing occ with
  | nil => intro q h; simpa using h
  | cons a xs ih =>
      intro q h
      apply ih
      simp only [List.map_cons, List.mem_cons] at h
      rcases h with h | h | h
      · exact Or.inl (Finset.mem_insert_of_mem h)
      · exact Or.inl (h ▸ Finset.mem_insert_self _ _)
      · exact Or.inr h

/-! ## 3. Serial chains of bonds -/

/-- **A serial chain of bonds** along the out-directions `dirs`: each bond is adjacent and
decoded to the next tile; every other labelled face of a tile is its input face `inF` (the
opposite of the previous out-direction) or faces a guard cell of `G`. -/
def SerialOK (S : System 3 L) (idx : PortIndex 3 L) (G : Finset (Position 3)) :
    Option (Direction 3) → List (PhysicalMove 3 L) → List (Direction 3) → Prop
  | _, [], _ => True
  | _, [_], _ => True
  | _, _ :: _ :: _, [] => False
  | inF, a :: b :: rest, o :: os =>
      nbr a.1 o = b.1 ∧ indexedIncoming S idx a.2 o = {b.2} ∧
      (∀ e, e ≠ o → some e = inF ∨ a.2 e = none ∨ nbr a.1 e ∈ G) ∧
      SerialOK S idx G (some o.opposite) (b :: rest) os

/-- **A serial chain is a label-checked route** once the input face of its first tile and the
guards are occupied. -/
theorem labelOK_of_serial (S : System 3 L) (idx : PortIndex 3 L) (G : Finset (Position 3)) :
    ∀ (route : List (PhysicalMove 3 L)) (dirs : List (Direction 3)) (inF : Option (Direction 3))
      (occ : Finset (Position 3)),
      SerialOK S idx G inF route dirs → G ⊆ occ →
      (∀ e a, inF = some e → route.head? = some a → nbr a.1 e ∈ occ) →
      LabelOK S idx occ route
  | [], _, _, _, _, _, _ => trivial
  | [_], _, _, _, _, _, _ => trivial
  | _ :: _ :: _, [], _, _, h, _, _ => h.elim
  | a :: b :: rest, o :: os, inF, occ, ⟨hnbr, hin, hlat, hrest⟩, hG, hhead => by
      refine ⟨⟨o, hnbr, hin, fun e he => ?_⟩, ?_⟩
      · rcases hlat e he with h | h | h
        · exact Or.inl (hhead e a h.symm rfl)
        · exact Or.inr (indexed_eq_empty S idx a.2 e h)
        · exact Or.inl (hG h)
      · apply labelOK_of_serial S idx G (b :: rest) os (some o.opposite) (insert a.1 occ) hrest
          (hG.trans (Finset.subset_insert _ _))
        intro e c he hc
        simp only [List.head?_cons, Option.some.injEq] at he hc
        subst he hc
        rw [← hnbr, nbr_nbr_opposite]
        exact Finset.mem_insert_self _ _

/-- Serial chains join at a common move `m`; the junction's input face is the opposite of the
last out-direction `o` of the first part. -/
theorem serialOK_join (S : System 3 L) (idx : PortIndex 3 L) (G : Finset (Position 3)) :
    ∀ (xs : List (PhysicalMove 3 L)) (m : PhysicalMove 3 L) (ys : List (PhysicalMove 3 L))
      (ds : List (Direction 3)) (o : Direction 3) (es : List (Direction 3))
      (inF : Option (Direction 3)),
      ds.length + 1 = xs.length →
      SerialOK S idx G inF (xs ++ [m]) (ds ++ [o]) →
      SerialOK S idx G (some o.opposite) (m :: ys) es →
      SerialOK S idx G inF (xs ++ m :: ys) (ds ++ o :: es)
  | [], _, _, _, _, _, _, hl, _, _ => by simp at hl
  | [_], _, _, [], _, _, _, _, h1, h2 => by
      obtain ⟨hnbr, hin, hlat, _⟩ := h1
      exact ⟨hnbr, hin, hlat, h2⟩
  | [_], _, _, _ :: _, _, _, _, hl, _, _ => by simp at hl
  | _ :: _ :: _, _, _, [], _, _, _, hl, _, _ => by simp at hl
  | a :: b :: xs, m, ys, d :: ds, o, es, inF, hl, h1, h2 => by
      obtain ⟨hnbr, hin, hlat, hrest⟩ := h1
      refine ⟨hnbr, hin, hlat, ?_⟩
      exact serialOK_join S idx G (b :: xs) m ys ds o es (some d.opposite)
        (by simpa using hl) hrest h2

/-- The input face of the tile at index `i` of a serial chain. -/
def inFaceAt (inF : Option (Direction 3)) (ds : List (Direction 3)) (i : ℕ) :
    Option (Direction 3) :=
  if i = 0 then inF else (ds[i - 1]?).map Direction.opposite

/-- **Index form of a serial chain.** -/
theorem serialOK_of_getElem (S : System 3 L) (idx : PortIndex 3 L) (G : Finset (Position 3)) :
    ∀ (route : List (PhysicalMove 3 L)) (ds : List (Direction 3)) (inF : Option (Direction 3)),
      ds.length + 1 = route.length →
      (∀ i (h : i + 1 < route.length) (hd : i < ds.length),
        nbr route[i].1 ds[i] = route[i + 1].1 ∧
        indexedIncoming S idx route[i].2 ds[i] = {route[i + 1].2} ∧
        ∀ e, e ≠ ds[i] →
          some e = inFaceAt inF ds i ∨ route[i].2 e = none ∨ nbr route[i].1 e ∈ G) →
      SerialOK S idx G inF route ds
  | [], _, _, _, _ => trivial
  | [_], _, _, _, _ => trivial
  | _ :: _ :: _, [], _, hl, _ => by simp at hl
  | a :: b :: rest, o :: os, inF, hl, h => by
      obtain ⟨h1, h2, h3⟩ := h 0 (by simp) (by simp)
      refine ⟨h1, h2, fun e he => ?_, ?_⟩
      · simpa [inFaceAt] using h3 e he
      · apply serialOK_of_getElem S idx G (b :: rest) os (some o.opposite) (by simpa using hl)
        intro i hi
        intro hd
        obtain ⟨k1, k2, k3⟩ := h (i + 1) (by simp at hi ⊢; omega) (by simp at hd ⊢; omega)
        refine ⟨by simpa using k1, by simpa using k2, fun e he => ?_⟩
        have := k3 e (by simpa using he)
        rcases this with h' | h' | h'
        · left
          cases i with
          | zero => simpa [inFaceAt] using h'
          | succ i => simpa [inFaceAt] using h'
        · exact Or.inr (Or.inl (by simpa using h'))
        · exact Or.inr (Or.inr (by simpa using h'))

/-- **A segment given by index functions, followed by one move, is a serial chain.**
`pos`, `tile`, `outD` describe the `n` moves of the segment; the last out-direction leads to
`m`.  Every labelled face of a tile other than its output is its input face (`in0` for the
first tile, the opposite of the previous out-direction afterwards) or faces a guard. -/
theorem serialOK_of_fun (S : System 3 L) (idx : PortIndex 3 L) (G : Finset (Position 3))
    (n : ℕ) (hn : 0 < n) (pos : ℕ → Position 3) (tile : ℕ → PhysicalTile 3 L)
    (outD : ℕ → Direction 3) (in0 : Direction 3) (Lm : List (PhysicalMove 3 L))
    (hL : Lm.length = n) (hget : ∀ i (h : i < Lm.length), Lm[i] = (pos i, tile i))
    (m : PhysicalMove 3 L)
    (hadj : ∀ i, i + 1 < n → nbr (pos i) (outD i) = pos (i + 1))
    (hfib : ∀ i, i + 1 < n → indexedIncoming S idx (tile i) (outD i) = {tile (i + 1)})
    (hlat : ∀ i, i < n → ∀ e, e ≠ outD i →
      (i = 0 ∧ e = in0) ∨ (0 < i ∧ e = (outD (i - 1)).opposite) ∨ tile i e = none ∨
        nbr (pos i) e ∈ G)
    (hadjm : nbr (pos (n - 1)) (outD (n - 1)) = m.1)
    (hfibm : indexedIncoming S idx (tile (n - 1)) (outD (n - 1)) = {m.2}) :
    SerialOK S idx G (some in0) (Lm ++ [m]) ((List.range n).map outD) := by
  apply serialOK_of_getElem
  · simp [hL]
  · intro i hi hd
    simp only [List.length_append, List.length_singleton, hL] at hi
    simp only [List.length_map, List.length_range] at hd
    have h0 : (Lm ++ [m])[i]'(by simp [hL]; omega) = (pos i, tile i) := by
      rw [List.getElem_append_left (by omega), hget i (by omega)]
    have hdi : ((List.range n).map outD)[i]'(by simp; omega) = outD i := by simp
    rw [h0, hdi]
    have hlat' : ∀ e, e ≠ outD i → some e = inFaceAt (some in0) ((List.range n).map outD) i ∨
        tile i e = none ∨ nbr (pos i) e ∈ G := by
      intro e he
      rcases hlat i (by omega) e he with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h
      · left; simp [inFaceAt, h1, h2]
      · left
        have hne : i ≠ 0 := by omega
        simp only [inFaceAt, hne, ↓reduceIte]
        rw [List.getElem?_eq_getElem (by simp; omega)]
        simp [h2]
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    by_cases hn' : i + 1 < n
    · have h1 : (Lm ++ [m])[i + 1]'(by simp [hL]; omega) = (pos (i + 1), tile (i + 1)) := by
        rw [List.getElem_append_left (by omega), hget (i + 1) (by omega)]
      rw [h1]
      exact ⟨hadj i hn', hfib i hn', hlat'⟩
    · have hi' : i = n - 1 := by omega
      have h1 : (Lm ++ [m])[i + 1]'(by simp [hL]; omega) = m := by
        rw [List.getElem_append_right (by omega)]
        simp [hL, show i + 1 - n = 0 by omega]
      rw [h1]
      subst hi'
      exact ⟨hadjm, hfibm, hlat'⟩

end Tile.Section4.Round3.P5TRouteCore

#print axioms Tile.Section4.Round3.P5TRouteCore.indexed_eq_singleton
#print axioms Tile.Section4.Round3.P5TRouteCore.routeOK_of_fresh_label
#print axioms Tile.Section4.Round3.P5TRouteCore.fresh_of_routeOK
#print axioms Tile.Section4.Round3.P5TRouteCore.labelOK_join
#print axioms Tile.Section4.Round3.P5TRouteCore.labelOK_of_serial
#print axioms Tile.Section4.Round3.P5TRouteCore.serialOK_join
#print axioms Tile.Section4.Round3.P5TRouteCore.serialOK_of_getElem
#print axioms Tile.Section4.Round3.P5TRouteCore.serialOK_of_fun
