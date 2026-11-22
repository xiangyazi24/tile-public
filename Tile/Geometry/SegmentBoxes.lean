/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Geometry.Segments

@[expose] public section


/-!
# Cell lists covered by axis boxes, and box tests for separation

Station, reset, reader, guide and route geometries are polylines: a list of a hundred lattice
cells is a few dozen straight axis segments.  A separation fact between two such lists (no cell
of one equals a cell of the other, up to a shift `v`, or up to a column shift of pitch `32`) is
decided cell pair by cell pair by a plain `decide`; here it is reduced to boxes.

* `Cover L S`: every cell of `L` lies in a box of `S`.  A cover comes either from a check,
  `coverB S L` (one linear pass; `cover_of_coverB`), with the boxes proposed by `segsOf L`
  (maximal straight runs; soundness never looks at how the boxes were found), or from the
  definition of `L`: `cover_polyline` reads it off the corners of a `polyline`, so no cell is
  computed.  `Cover.mono`, `Cover.sub`, `Cover.append`.
* `colClashB bad p q`: `p` and `q` agree in `y`, `z` and `x mod 32`, and `bad` holds at the
  column offset `(p.x - q.x) / 32` (the clash relation of `Tile.Construction.Chain.Chain.sepX`).
  `boxSepB bad s t` (`boxSepB_sound`) and `sepAllB` compare boxes; `colClashB_false_of_covers`.
* `shift b v`, `boxApartB s t v` (`boxApartB_sound`), `apartAllB`: no cell of one box equals a
  cell of the other shifted by `v`; `ne_shift_of_covers`, and by runs `ne_shift_of_apartSegsB`.
* `disjSegsB`, `ne_of_disjSegsB`: two lists share no cell, checked by runs.
* `nodupRunsB`, `nodup_of_nodupRunsB`: a list without repetition, by monotone runs whose
  boxes are pairwise apart (`chunksOf_flat`: the runs concatenate to the list).

This is the one data-free library for these checks; `docs/refactor/ROUTE-STRUCTURAL.md` maps
the names of the earlier `R5StarGridRuns` / `R5StarFanLevelCovers` drafts to these.
The cells, axis segments and polylines are those of `Tile.Geometry.Segments` (`Pt3` is its `Pt`;
`axisSegment`, `polyline` are exported from it), so a cover read off here (`Cover`, `inBoxB`) and a
cover read off there (`Segments.Covers`, `InBox`) are about the same lists: `covers_of_cover`.
No data.  No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Checker.SegmentBoxes

/-- A lattice cell `(x, y, z)`. -/
abbrev Pt3 := Tile.Geometry.Segments.Pt

/-- An axis box `lo ≤ c ≤ hi`, coordinatewise; `(lo, hi)`. -/
abbrev Box := Pt3 × Pt3

/-- `c` lies in the box `b`. -/
def inBoxB (b : Box) (c : Pt3) : Bool :=
  decide (b.1.1 ≤ c.1) && decide (c.1 ≤ b.2.1) && decide (b.1.2.1 ≤ c.2.1) &&
    decide (c.2.1 ≤ b.2.2.1) && decide (b.1.2.2 ≤ c.2.2) && decide (c.2.2 ≤ b.2.2.2)

/-- `inBoxB` as six inequalities (proved on variables; callers state the components of a
concrete box or cell by `show`, so no tuple projection is left to `simp`). -/
theorem inBoxB_iff (b : Box) (c : Pt3) :
    inBoxB b c = true ↔
      ((((b.1.1 ≤ c.1 ∧ c.1 ≤ b.2.1) ∧ b.1.2.1 ≤ c.2.1) ∧ c.2.1 ≤ b.2.2.1) ∧
        b.1.2.2 ≤ c.2.2) ∧ c.2.2 ≤ b.2.2.2 := by
  simp only [inBoxB, Bool.and_eq_true, decide_eq_true_eq, iff_self]

/-! ## Covers -/

/-- The cells of `cs`, read in order, lie in the boxes `bs`: each box consumes the longest
prefix of the remaining cells that lies in it, and no cell is left over. -/
def coverB : List Box → List Pt3 → Bool
  | [], cs => cs.isEmpty
  | b :: bs, cs => coverB bs (cs.dropWhile (inBoxB b))

theorem mem_dropWhile_or {p : Pt3 → Bool} :
    ∀ (l : List Pt3) (c : Pt3), c ∈ l → p c = true ∨ c ∈ l.dropWhile p
  | [], _, h => by simp at h
  | a :: l, c, h => by
    cases ha : p a with
    | false =>
      simp only [List.dropWhile, ha]
      exact Or.inr h
    | true =>
      simp only [List.dropWhile, ha]
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl ha
      · exact mem_dropWhile_or l c h

/-- **Soundness of the cover check.** -/
theorem coverB_sound : ∀ (bs : List Box) (cs : List Pt3), coverB bs cs = true →
    ∀ c ∈ cs, ∃ b ∈ bs, inBoxB b c = true
  | [], cs, h, c, hc => by
    cases cs with
    | nil => simp at hc
    | cons _ _ => simp [coverB] at h
  | b :: bs, cs, h, c, hc => by
    simp only [coverB] at h
    rcases mem_dropWhile_or cs c hc with hb | hd
    · exact ⟨b, by simp, hb⟩
    · obtain ⟨b', hb', hc'⟩ := coverB_sound bs _ h c hd
      exact ⟨b', by simp [hb'], hc'⟩

/-- Every cell of `L` lies in a box of `S`. -/
def Cover (L : List Pt3) (S : List Box) : Prop := ∀ c ∈ L, ∃ b ∈ S, inBoxB b c = true

theorem cover_of_coverB {S : List Box} {L : List Pt3} (h : coverB S L = true) : Cover L S :=
  coverB_sound S L h

theorem Cover.mono {L : List Pt3} {S T : List Box} (h : Cover L S) (hST : ∀ b ∈ S, b ∈ T) :
    Cover L T := fun c hc => by
  obtain ⟨b, hb, hcb⟩ := h c hc
  exact ⟨b, hST b hb, hcb⟩

theorem Cover.sub {L M : List Pt3} {S : List Box} (h : Cover M S) (hLM : ∀ c ∈ L, c ∈ M) :
    Cover L S := fun c hc => h c (hLM c hc)

theorem Cover.append {L M : List Pt3} {S T : List Box} (hL : Cover L S) (hM : Cover M T) :
    Cover (L ++ M) (S ++ T) := fun c hc => by
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨b, hb, hcb⟩ := hL c hc
    exact ⟨b, List.mem_append.mpr (Or.inl hb), hcb⟩
  · obtain ⟨b, hb, hcb⟩ := hM c hc
    exact ⟨b, List.mem_append.mpr (Or.inr hb), hcb⟩

theorem Cover.nil (S : List Box) : Cover [] S := fun c hc => by simp at hc

/-! ## Boxes apart -/

/-- The clash relation of `sepX bad`: same `y`, `z`, `x mod 32`, and `bad` at the column
offset. -/
def colClashB (bad : Int → Bool) (p q : Pt3) : Bool :=
  decide (p.2.1 = q.2.1) && decide (p.2.2 = q.2.2) &&
    decide ((p.1 - q.1) % 32 = 0) && bad ((p.1 - q.1) / 32)

/-- The boxes `s` and `t` are apart for `bad`: disjoint `y` or `z` ranges, or, for every column
offset `d` with `bad d`, disjoint `x` ranges after the shift `32 d`.  The `x` spans are required
below `192`, so `|d| ≤ 5`. -/
def boxSepB (bad : Int → Bool) (s t : Box) : Bool :=
  decide (s.2.2.1 < t.1.2.1) || decide (t.2.2.1 < s.1.2.1) ||
    decide (s.2.2.2 < t.1.2.2) || decide (t.2.2.2 < s.1.2.2) ||
    (decide (s.2.1 - t.1.1 < 192) && decide (t.2.1 - s.1.1 < 192) &&
      ([-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5] : List Int).all fun d =>
        decide (s.2.1 < t.1.1 + 32 * d) || decide (t.2.1 + 32 * d < s.1.1) || !bad d)

/-- **Soundness of the box test**: a cell of `s` and a cell of `t` do not clash. -/
theorem boxSepB_sound {bad : Int → Bool} {s t : Box} (h : boxSepB bad s t = true)
    {p q : Pt3} (hp : inBoxB s p = true) (hq : inBoxB t q = true) :
    colClashB bad p q = false := by
  simp only [inBoxB, Bool.and_eq_true, decide_eq_true_eq] at hp hq
  obtain ⟨⟨⟨⟨⟨hp1, hp2⟩, hp3⟩, hp4⟩, hp5⟩, hp6⟩ := hp
  obtain ⟨⟨⟨⟨⟨hq1, hq2⟩, hq3⟩, hq4⟩, hq5⟩, hq6⟩ := hq
  rw [Bool.eq_false_iff]
  intro hc
  simp only [colClashB, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hy, hz⟩, hx⟩, hbad⟩ := hc
  simp only [boxSepB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (((h | h) | h) | h) | ⟨⟨hs1, hs2⟩, hall⟩
  · omega
  · omega
  · omega
  · omega
  · have hd : (p.1 - q.1) / 32 = -5 ∨ (p.1 - q.1) / 32 = -4 ∨ (p.1 - q.1) / 32 = -3 ∨
        (p.1 - q.1) / 32 = -2 ∨ (p.1 - q.1) / 32 = -1 ∨ (p.1 - q.1) / 32 = 0 ∨
        (p.1 - q.1) / 32 = 1 ∨ (p.1 - q.1) / 32 = 2 ∨ (p.1 - q.1) / 32 = 3 ∨
        (p.1 - q.1) / 32 = 4 ∨ (p.1 - q.1) / 32 = 5 := by
      omega
    have hmem : (p.1 - q.1) / 32 ∈ ([-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5] : List Int) := by
      rcases hd with hv | hv | hv | hv | hv | hv | hv | hv | hv | hv | hv <;> rw [hv] <;> decide
    have key := List.all_eq_true.mp hall _ hmem
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at key
    rcases key with (k | k) | k
    · omega
    · omega
    · rw [k] at hbad
      exact Bool.false_ne_true hbad

/-- Every box of `S` apart from every box of `T` for `bad`. -/
def sepAllB (bad : Int → Bool) (S T : List Box) : Bool :=
  S.all fun s => T.all fun t => boxSepB bad s t

/-- **No clash between two lists covered by apart boxes** (the covers may come from a
check or from a theorem about the list's definition). -/
theorem colClashB_false_of_covers {bad : Int → Bool} {S T : List Box} {L1 L2 : List Pt3}
    (h1 : Cover L1 S) (h2 : Cover L2 T) (hst : sepAllB bad S T = true) {p q : Pt3}
    (hp : p ∈ L1) (hq : q ∈ L2) : colClashB bad p q = false := by
  obtain ⟨s, hs, hps⟩ := h1 p hp
  obtain ⟨t, ht, hqt⟩ := h2 q hq
  exact boxSepB_sound (List.all_eq_true.mp (List.all_eq_true.mp hst s hs) t ht) hps hqt

/-- Covers of both lists, checked, and pairwise apart boxes. -/
def sepBoxesB (bad : Int → Bool) (S T : List Box) (L1 L2 : List Pt3) : Bool :=
  coverB S L1 && coverB T L2 && sepAllB bad S T

/-- **No clash between two covered lists.** -/
theorem colClashB_false_of_sepBoxesB {bad : Int → Bool} {S T : List Box} {L1 L2 : List Pt3}
    (h : sepBoxesB bad S T L1 L2 = true) {p q : Pt3} (hp : p ∈ L1) (hq : q ∈ L2) :
    colClashB bad p q = false := by
  simp only [sepBoxesB, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, hst⟩ := h
  exact colClashB_false_of_covers (cover_of_coverB h1) (cover_of_coverB h2) hst hp hq

/-! ## Boxes apart after a shift

The plain test of `Tile.Construction.Passes.Cbp.GridNodup`-style checks: `a ≠ b + v` for `a` in one
box and `b` in another.  `shift b v` is the componentwise sum; on `ℤ × ℤ × ℤ` with Mathlib's `Prod`
addition, `b + v = shift b v` holds by `rfl`. -/

/-- The cell `b` shifted by `v`. -/
def shift (b v : Pt3) : Pt3 := (b.1 + v.1, b.2.1 + v.2.1, b.2.2 + v.2.2)

/-- The boxes `s` and `t + v` are separated on some coordinate. -/
def boxApartB (s t : Box) (v : Pt3) : Bool :=
  decide (s.2.1 < t.1.1 + v.1) || decide (t.2.1 + v.1 < s.1.1) ||
    decide (s.2.2.1 < t.1.2.1 + v.2.1) || decide (t.2.2.1 + v.2.1 < s.1.2.1) ||
    decide (s.2.2.2 < t.1.2.2 + v.2.2) || decide (t.2.2.2 + v.2.2 < s.1.2.2)

theorem boxApartB_sound {s t : Box} {v : Pt3} (h : boxApartB s t v = true) {a b : Pt3}
    (ha : inBoxB s a = true) (hb : inBoxB t b = true) : a ≠ shift b v := by
  intro hab
  have ha' := (inBoxB_iff s a).1 ha
  have hb' := (inBoxB_iff t b).1 hb
  have e1 : a.1 = b.1 + v.1 := by
    have h' := congrArg (fun x : Pt3 => x.1) hab
    exact h'
  have e2 : a.2.1 = b.2.1 + v.2.1 := by
    have h' := congrArg (fun x : Pt3 => x.2.1) hab
    exact h'
  have e3 : a.2.2 = b.2.2 + v.2.2 := by
    have h' := congrArg (fun x : Pt3 => x.2.2) hab
    exact h'
  simp only [boxApartB, Bool.or_eq_true, decide_eq_true_eq] at h
  omega

/-- The box `s` shifted by `v`. -/
def shiftBox (s : Box) (v : Pt3) : Box := (shift s.1 v, shift s.2 v)

/-- **A shifted list is covered by the shifted boxes.** -/
theorem Cover.map_shift {L : List Pt3} {S : List Box} (h : Cover L S) (v : Pt3) :
    Cover (L.map fun c => shift c v) (S.map fun s => shiftBox s v) := by
  intro c hc
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
  obtain ⟨s, hs, hin⟩ := h c0 hc0
  refine ⟨shiftBox s v, List.mem_map.mpr ⟨s, hs, rfl⟩, (inBoxB_iff _ _).2 ?_⟩
  have h := (inBoxB_iff s c0).1 hin
  show ((((s.1.1 + v.1 ≤ c0.1 + v.1 ∧ c0.1 + v.1 ≤ s.2.1 + v.1) ∧
      s.1.2.1 + v.2.1 ≤ c0.2.1 + v.2.1) ∧ c0.2.1 + v.2.1 ≤ s.2.2.1 + v.2.1) ∧
      s.1.2.2 + v.2.2 ≤ c0.2.2 + v.2.2) ∧ c0.2.2 + v.2.2 ≤ s.2.2.2 + v.2.2
  omega

/-- Every box of `S` apart from every box of `T` shifted by `v`. -/
def apartAllB (S T : List Box) (v : Pt3) : Bool :=
  S.all fun s => T.all fun t => boxApartB s t v

/-- **No cell of `A` is a cell of `B` shifted by `v`**, from covers and apart boxes. -/
theorem ne_shift_of_covers {A B : List Pt3} {S T : List Box} {v : Pt3} (hA : Cover A S)
    (hB : Cover B T) (h : apartAllB S T v = true) {a b : Pt3} (ha : a ∈ A) (hb : b ∈ B) :
    a ≠ shift b v := by
  obtain ⟨s, hs, has⟩ := hA a ha
  obtain ⟨t, ht, hbt⟩ := hB b hb
  exact boxApartB_sound (List.all_eq_true.mp (List.all_eq_true.mp h s hs) t ht) has hbt

/-! ## Proposing the boxes: maximal straight runs -/

/-- The box of the segment from `a` to `b`. -/
def segBox (a b : Pt3) : Box :=
  ((min a.1 b.1, min a.2.1 b.2.1, min a.2.2 b.2.2),
    (max a.1 b.1, max a.2.1 b.2.1, max a.2.2 b.2.2))

/-- `c` continues the straight run from `a` through `b`: a unit step from `b`, and `c`
differs from `a` in at most one coordinate. -/
def continuesB (a b c : Pt3) : Bool :=
  ((c.1 - b.1).natAbs + (c.2.1 - b.2.1).natAbs + (c.2.2 - b.2.2).natAbs == 1) &&
    ((a.1 == c.1 && a.2.1 == c.2.1) || (a.1 == c.1 && a.2.2 == c.2.2) ||
      (a.2.1 == c.2.1 && a.2.2 == c.2.2))

/-- The boxes of the maximal straight runs, the current run going from `a` to `b`. -/
def segsFrom (a b : Pt3) : List Pt3 → List Box
  | [] => [segBox a b]
  | c :: cs =>
    match continuesB a b c with
    | true => segsFrom a c cs
    | false => segBox a b :: segsFrom c c cs

/-- The boxes of the maximal straight runs of a list of cells (a proposal only: soundness
is `coverB_sound`). -/
def segsOf : List Pt3 → List Box
  | [] => []
  | c :: cs => segsFrom c c cs

/-- The cover of a list by its own straight runs, checked. -/
theorem cover_segsOf {L : List Pt3} (h : coverB (segsOf L) L = true) : Cover L (segsOf L) :=
  cover_of_coverB h

/-- The clash check by the straight runs of both lists. -/
def sepSegsB (bad : Int → Bool) (L1 L2 : List Pt3) : Bool :=
  sepBoxesB bad (segsOf L1) (segsOf L2) L1 L2

theorem colClashB_false_of_sepSegsB {bad : Int → Bool} {L1 L2 : List Pt3}
    (h : sepSegsB bad L1 L2 = true) {p q : Pt3} (hp : p ∈ L1) (hq : q ∈ L2) :
    colClashB bad p q = false :=
  colClashB_false_of_sepBoxesB (S := segsOf L1) (T := segsOf L2) h hp hq

/-- The shift check by the straight runs of both lists. -/
def apartSegsB (A B : List Pt3) (v : Pt3) : Bool :=
  coverB (segsOf A) A && coverB (segsOf B) B && apartAllB (segsOf A) (segsOf B) v

theorem ne_shift_of_apartSegsB {A B : List Pt3} {v : Pt3} (h : apartSegsB A B v = true)
    {a b : Pt3} (ha : a ∈ A) (hb : b ∈ B) : a ≠ shift b v := by
  simp only [apartSegsB, Bool.and_eq_true] at h
  exact ne_shift_of_covers (cover_of_coverB h.1.1) (cover_of_coverB h.1.2) h.2 ha hb

/-! ## Disjoint lists -/

/-- Two lists share no cell, checked by straight runs. -/
def disjSegsB (L1 L2 : List Pt3) : Bool := sepSegsB (fun d => decide (d = 0)) L1 L2

/-- **Disjointness from the run check.** -/
theorem ne_of_disjSegsB {L1 L2 : List Pt3} (h : disjSegsB L1 L2 = true) {p q : Pt3}
    (hp : p ∈ L1) (hq : q ∈ L2) : p ≠ q := by
  intro hpq
  subst hpq
  have hf := colClashB_false_of_sepSegsB h hp hq
  simp [colClashB] at hf

/-! ## Lists without repetition, by monotone runs

A list is cut into *chunks*, each strictly increasing in one signed coordinate (a straight
run in a fixed direction is), each inside a box, with the boxes of different chunks apart.
Then the list has no repeated cell (`nodup_of_nodupRunsB`).  The chunks are proposed by
`chunksOf`; the check verifies that they concatenate to the list. -/

/-- The signed coordinate `k`: `x`, `-x`, `y`, `-y`, `z`, `-z` for `k = 0, …, 5`. -/
def key : Nat → Pt3 → Int
  | 0, c => c.1
  | 1, c => -c.1
  | 2, c => c.2.1
  | 3, c => -c.2.1
  | 4, c => c.2.2
  | _, c => -c.2.2

/-- The signed coordinate `k` increases strictly along the list. -/
def incB (k : Nat) : List Pt3 → Bool
  | a :: b :: l => decide (key k a < key k b) && incB k (b :: l)
  | _ => true

theorem lt_of_incB (k : Nat) : ∀ (a : Pt3) (l : List Pt3), incB k (a :: l) = true →
    ∀ b ∈ l, key k a < key k b
  | _, [], _, b, hb => by simp at hb
  | a, c :: l, h, b, hb => by
    simp only [incB, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h.1
    · have := lt_of_incB k c l h.2 b hb
      omega

theorem nodup_of_incB (k : Nat) : ∀ l : List Pt3, incB k l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    refine List.nodup_cons.mpr ⟨fun ha => ?_, nodup_of_incB k l ?_⟩
    · have := lt_of_incB k a l h a ha
      omega
    · cases l with
      | nil => rfl
      | cons c l =>
        simp only [incB, Bool.and_eq_true] at h
        exact h.2

/-- A chunk `(k, b, cs)`: `cs` increases in the signed coordinate `k` and lies in `b`. -/
def chunkOK (r : Nat × Box × List Pt3) : Bool := incB r.1 r.2.2 && r.2.2.all (inBoxB r.2.1)

/-- Every chunk is good, and the box of each chunk is apart from the boxes of all later
chunks. -/
def nodupChunksB : List (Nat × Box × List Pt3) → Bool
  | [] => true
  | r :: rest =>
    chunkOK r && rest.all (fun r' => boxSepB (fun d => decide (d = 0)) r.2.1 r'.2.1) &&
      nodupChunksB rest

theorem chunkOK_of_nodupChunksB : ∀ (C : List (Nat × Box × List Pt3)),
    nodupChunksB C = true → ∀ r ∈ C, chunkOK r = true
  | [], _, r, hr => by simp at hr
  | r :: rest, h, r', hr' => by
    simp only [nodupChunksB, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact h.1.1
    · exact chunkOK_of_nodupChunksB rest h.2 r' hr'

theorem ne_of_boxes {b b' : Box} (h : boxSepB (fun d => decide (d = 0)) b b' = true) {p q : Pt3}
    (hp : inBoxB b p = true) (hq : inBoxB b' q = true) : p ≠ q := by
  intro hpq
  subst hpq
  have hf := boxSepB_sound h hp hq
  simp [colClashB] at hf

/-- **No repetition from good, pairwise apart chunks.** -/
theorem nodup_of_nodupChunksB : ∀ (C : List (Nat × Box × List Pt3)),
    nodupChunksB C = true → (C.flatMap fun r => r.2.2).Nodup
  | [], _ => List.nodup_nil
  | r :: rest, h => by
    have hall := chunkOK_of_nodupChunksB (r :: rest) h
    simp only [nodupChunksB, Bool.and_eq_true] at h
    obtain ⟨⟨hr, hsep⟩, hrest⟩ := h
    simp only [chunkOK, Bool.and_eq_true] at hr
    rw [List.flatMap_cons]
    unfold List.Nodup
    rw [List.pairwise_append]
    refine ⟨nodup_of_incB r.1 r.2.2 hr.1, nodup_of_nodupChunksB rest hrest, ?_⟩
    intro a ha a' ha'
    obtain ⟨r', hr', ha''⟩ := List.mem_flatMap.mp ha'
    have hok := hall r' (List.mem_cons_of_mem _ hr')
    simp only [chunkOK, Bool.and_eq_true] at hok
    exact ne_of_boxes (List.all_eq_true.mp hsep r' hr') (List.all_eq_true.mp hr.2 a ha)
      (List.all_eq_true.mp hok.2 a' ha'')

/-- The direction of the unit step from `a` to `b` (`0, …, 5` as in `key`), or `6`. -/
def stepKey (a b : Pt3) : Nat :=
  if b = (a.1 + 1, a.2.1, a.2.2) then 0
  else if b = (a.1 - 1, a.2.1, a.2.2) then 1
  else if b = (a.1, a.2.1 + 1, a.2.2) then 2
  else if b = (a.1, a.2.1 - 1, a.2.2) then 3
  else if b = (a.1, a.2.1, a.2.2 + 1) then 4
  else if b = (a.1, a.2.1, a.2.2 - 1) then 5
  else 6

/-- Close a chunk held in reverse order. -/
def mkChunk (k : Nat) (rev : List Pt3) : Nat × Box × List Pt3 :=
  (k, segBox (rev.reverse.headD (0, 0, 0)) (rev.headD (0, 0, 0)), rev.reverse)

/-- The chunks of the remaining cells; the current chunk is `rev` (reversed, nonempty) in
direction `k` (`6`: one cell, no direction yet). -/
def chunksFrom : Nat → List Pt3 → List Pt3 → List (Nat × Box × List Pt3)
  | k, rev, [] => [mkChunk k rev]
  | k, rev, c :: cs =>
    let k' := stepKey (rev.headD (0, 0, 0)) c
    if k == 6 && decide (k' < 6) then chunksFrom k' (c :: rev) cs
    else if k' == k && decide (k < 6) then chunksFrom k (c :: rev) cs
    else mkChunk k rev :: chunksFrom 6 [c] cs

/-- The maximal straight monotone runs of a list (a proposal only). -/
def chunksOf : List Pt3 → List (Nat × Box × List Pt3)
  | [] => []
  | c :: cs => chunksFrom 6 [c] cs

/-- The chunks of `chunksFrom k rev cs` concatenate to `rev.reverse ++ cs`. -/
theorem chunksFrom_flat : ∀ (k : Nat) (rev cs : List Pt3),
    (chunksFrom k rev cs).flatMap (fun r => r.2.2) = rev.reverse ++ cs
  | k, rev, [] => by simp [chunksFrom, mkChunk]
  | k, rev, c :: cs => by
    simp only [chunksFrom]
    split
    · rw [chunksFrom_flat _ _ cs]
      simp
    · split
      · rw [chunksFrom_flat _ _ cs]
        simp
      · rw [List.flatMap_cons, chunksFrom_flat 6 [c] cs]
        simp [mkChunk]

/-- **The chunks of a list concatenate to the list.** -/
theorem chunksOf_flat : ∀ L : List Pt3, (chunksOf L).flatMap (fun r => r.2.2) = L
  | [] => rfl
  | c :: cs => by
    rw [chunksOf, chunksFrom_flat]
    simp

/-- The chunks of the list are good and pairwise apart. -/
def nodupRunsB (L : List Pt3) : Bool := nodupChunksB (chunksOf L)

/-- **A list without repetition, checked by its runs.** -/
theorem nodup_of_nodupRunsB {L : List Pt3} (h : nodupRunsB L = true) : L.Nodup := by
  rw [← chunksOf_flat L]
  exact nodup_of_nodupChunksB _ h

/-! ## Polylines and their corner boxes

The station, guide, probe and route pieces are written as `polyline corners`; the same
`axisSegment`/`polyline` bodies occur in several geometry modules
(`Tile.Construction.Passes.Fan.StructuralGuide`, `Tile.Construction.Prefix.ProbeGuide`,
`Tile.Construction.Prefix.Guide`, `Tile.Construction.Labels.DRPString`), each with its own name, and
each equals the library version by induction (`polyline` of the client, unfolded, is this one).
`cover_polyline` reads a cover off the corners: no cell of the polyline is computed. -/

-- The axis segments and polylines are those of `Tile.Geometry.Segments` (one definition for the
-- geometry library).
export Tile.Geometry.Segments (axisSegment polyline)

/-- The boxes of the corner segments. -/
def cornerBoxes : List Pt3 → List Box
  | [] => []
  | [a] => [segBox a a]
  | a :: b :: rest => segBox a b :: cornerBoxes (b :: rest)

theorem inBoxB_segBox {a b c : Pt3}
    (hx : (a.1 ≤ c.1 ∧ c.1 ≤ b.1) ∨ (b.1 ≤ c.1 ∧ c.1 ≤ a.1))
    (hy : (a.2.1 ≤ c.2.1 ∧ c.2.1 ≤ b.2.1) ∨ (b.2.1 ≤ c.2.1 ∧ c.2.1 ≤ a.2.1))
    (hz : (a.2.2 ≤ c.2.2 ∧ c.2.2 ≤ b.2.2) ∨ (b.2.2 ≤ c.2.2 ∧ c.2.2 ≤ a.2.2)) :
    inBoxB (segBox a b) c = true := by
  have h1 := Int.min_le_left a.1 b.1
  have h2 := Int.min_le_right a.1 b.1
  have h3 := Int.le_max_left a.1 b.1
  have h4 := Int.le_max_right a.1 b.1
  have h5 := Int.min_le_left a.2.1 b.2.1
  have h6 := Int.min_le_right a.2.1 b.2.1
  have h7 := Int.le_max_left a.2.1 b.2.1
  have h8 := Int.le_max_right a.2.1 b.2.1
  have h9 := Int.min_le_left a.2.2 b.2.2
  have h10 := Int.min_le_right a.2.2 b.2.2
  have h11 := Int.le_max_left a.2.2 b.2.2
  have h12 := Int.le_max_right a.2.2 b.2.2
  refine (inBoxB_iff _ _).2 ?_
  show ((((min a.1 b.1 ≤ c.1 ∧ c.1 ≤ max a.1 b.1) ∧ min a.2.1 b.2.1 ≤ c.2.1) ∧
      c.2.1 ≤ max a.2.1 b.2.1) ∧ min a.2.2 b.2.2 ≤ c.2.2) ∧ c.2.2 ≤ max a.2.2 b.2.2
  omega

/-- An end coordinate lies between the ends. -/
theorem between_left (u v : Int) : (u ≤ u ∧ u ≤ v) ∨ (v ≤ u ∧ u ≤ u) := by omega

theorem between_right (u v : Int) : (u ≤ v ∧ v ≤ v) ∨ (v ≤ v ∧ v ≤ u) := by omega

theorem segBox_left (a b : Pt3) : inBoxB (segBox a b) a = true :=
  inBoxB_segBox (between_left _ _) (between_left _ _) (between_left _ _)

theorem segBox_right (a b : Pt3) : inBoxB (segBox a b) b = true :=
  inBoxB_segBox (between_right _ _) (between_right _ _) (between_right _ _)

/-- A unit step `i + 1 ≤ |b - a|` from `a` towards `b` stays between `a` and `b`. -/
theorem step_between (a b : Int) (i : Nat) (hi : i < (b - a).natAbs) :
    (a ≤ a + (if 0 < b - a then 1 else -1) * ((i + 1 : Nat) : Int) ∧
        a + (if 0 < b - a then 1 else -1) * ((i + 1 : Nat) : Int) ≤ b) ∨
      (b ≤ a + (if 0 < b - a then 1 else -1) * ((i + 1 : Nat) : Int) ∧
        a + (if 0 < b - a then 1 else -1) * ((i + 1 : Nat) : Int) ≤ a) := by
  have hi' : (i : Int) < ((b - a).natAbs : Int) := by omega
  by_cases hp : 0 < b - a
  · rw [if_pos hp]
    have hn : (((b - a).natAbs : Nat) : Int) = b - a := Int.natAbs_of_nonneg (Int.le_of_lt hp)
    omega
  · rw [if_neg hp]
    have hn : (((b - a).natAbs : Nat) : Int) = a - b := by
      rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (by omega)]
      omega
    omega

/-- **An axis segment lies in the box of its ends.** -/
theorem axisSegment_inBox {a b q : Pt3} (hq : q ∈ axisSegment a b) :
    inBoxB (segBox a b) q = true := by
  simp only [axisSegment] at hq
  split at hq
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    exact inBoxB_segBox (step_between _ _ i (List.mem_range.mp hi)) (between_left _ _)
      (between_left _ _)
  · split at hq
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      exact inBoxB_segBox (between_left _ _) (step_between _ _ i (List.mem_range.mp hi))
        (between_left _ _)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      exact inBoxB_segBox (between_left _ _) (between_left _ _)
        (step_between _ _ i (List.mem_range.mp hi))

/-- **A polyline lies in the boxes of its corner segments.** -/
theorem cover_polyline : ∀ xs : List Pt3, Cover (polyline xs) (cornerBoxes xs)
  | [] => fun c hc => by simp [polyline] at hc
  | [a] => fun c hc => by
    simp only [Tile.Geometry.Segments.polyline, Tile.Geometry.Segments.polyFrom,
      List.mem_singleton] at hc
    refine ⟨segBox a a, by simp [cornerBoxes], ?_⟩
    rw [hc]
    exact segBox_left a a
  | a :: b :: rest => fun c hc => by
    -- `a :: axisSegment a b ++ L` is `(a :: axisSegment a b) ++ L`
    rw [Tile.Geometry.Segments.polyline_cons_cons] at hc
    simp only [List.mem_cons, List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · refine ⟨segBox a b, by simp [cornerBoxes], ?_⟩
      rw [hc]
      exact segBox_left a b
    · exact ⟨segBox a b, by simp [cornerBoxes], axisSegment_inBox hc⟩
    · obtain ⟨s, hs, hcs⟩ := cover_polyline (b :: rest) c (List.mem_of_mem_drop hc)
      exact ⟨s, by simp only [cornerBoxes, List.mem_cons]; exact Or.inr hs, hcs⟩

/-- A polyline followed by another covered list. -/
theorem cover_polyline_append (xs : List Pt3) {L : List Pt3} {S : List Box} (h : Cover L S) :
    Cover (polyline xs ++ L) (cornerBoxes xs ++ S) :=
  (cover_polyline xs).append h

/-- **A cover by oriented boxes is a cover in the sense of `Tile.Geometry.Segments`.** -/
theorem covers_of_cover {L : List Pt3} {S : List Box} (h : Cover L S) :
    Tile.Geometry.Segments.Covers L S := by
  intro c hc
  obtain ⟨b, hb, hin⟩ := h c hc
  refine ⟨b, hb, ?_⟩
  have h6 := (inBoxB_iff b c).1 hin
  unfold Tile.Geometry.Segments.InBox
  omega

end Tile.Checker.SegmentBoxes
