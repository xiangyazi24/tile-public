/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.IndexTree
public import Tile.Checker.FiniteSingletonRoute
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section


/-!
# Large physical stocks stored as index trees

The counter R1 stock (11,725 types) is stored as literal lists and arrays, and
every receiver query of a route check walks a prefix of a list.  A stock ten
times larger (the DELAY family, 116,564 types) makes those walks the whole
cost of a certificate.  This module stores a stock of three-dimensional
physical tiles as

* `rows`: an `IndexTree` of numeric tile rows (six face codes, `0` = blank),
* for every direction `d`, the receiver buckets of the port graph: `bucket d`
  (at position `c`, the indices of the rows carrying the label with code `c` on
  their `d` face),

so that a receiver query is a logarithmic tree descent.  Label codes are
`Fin N`.  Nothing about the stock is assumed: `Stock.OK` consists of finite
Boolean checks, evaluated in index-range chunks by the kernel (tree size
annotations exact; every bucket entry is a row carrying that label; every row
carrying a label is in its bucket), and from it

* `Stock.portIndex_check`: the tree buckets are exactly the port graph of the
  tile set `Stock.tileSet`, i.e. the checked `PortIndex` consumed by
  `route_forcedPrefix`;
* `Stock.rawRouteCheck_sound`: a numeric route check on `(position, row index)`
  pairs, evaluated by the kernel through tree lookups, gives `RouteOK` of the
  physical system.
-/

set_option autoImplicit false

namespace Tile.Checker.TreeStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.IndexTree

/-! ## Physical ABI -/

def xm : Direction 3 := ⟨0, .negative⟩
def xp : Direction 3 := ⟨0, .positive⟩
def ym : Direction 3 := ⟨1, .negative⟩
def yp : Direction 3 := ⟨1, .positive⟩
def zm : Direction 3 := ⟨2, .negative⟩
def zp : Direction 3 := ⟨2, .positive⟩

/-- A lattice point of `ℤ³`. -/
def pos (x y z : ℤ) : Position 3 := ![x, y, z]

/-- A tile type as six numeric face codes (`0` for a blank face, `c + 1` for
the label with code `c`), in the order `xm xp ym yp zm zp`. -/
structure TileRow where
  xmCode : Nat
  xpCode : Nat
  ymCode : Nat
  ypCode : Nat
  zmCode : Nat
  zpCode : Nat
  deriving DecidableEq, Repr

/-- The row with six blank faces (the default of an out-of-range lookup). -/
def blankRow : TileRow := ⟨0, 0, 0, 0, 0, 0⟩

/-- The face code of a row in a direction. -/
def TileRow.code (r : TileRow) (q : Direction 3) : Nat :=
  if q = xm then r.xmCode else if q = xp then r.xpCode else
  if q = ym then r.ymCode else if q = yp then r.ypCode else
  if q = zm then r.zmCode else r.zpCode

theorem blankRow_code (q : Direction 3) : blankRow.code q = 0 := by
  unfold TileRow.code blankRow
  split_ifs <;> rfl

variable (N : ℕ)

/-- Decode a face code into a glue port over `N` labels. -/
def decodePort : Nat → GluePort (Fin N)
  | 0 => none
  | n + 1 => if h : n < N then some ⟨n, h⟩ else none

/-- The numeric code of a glue port (`0` for blank). -/
def faceCode : GluePort (Fin N) → Nat
  | none => 0
  | some label => label.val + 1

/-- Every label binds with strength one. -/
def physics : GluePhysics (Fin N) where
  strength := fun _ => 1

/-- The physical tile of a row. -/
def TileRow.toPhysical (r : TileRow) : PhysicalTile 3 (Fin N) :=
  fun q => decodePort N (r.code q)

variable {N}

theorem faceCode_injective : Function.Injective (faceCode N) := by
  intro a b hab
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some y => exact False.elim (Nat.noConfusion hab)
  | some x =>
    cases b with
    | none => exact False.elim (Nat.noConfusion hab)
    | some y =>
      apply congrArg some
      exact Fin.ext (Nat.add_right_cancel hab)

theorem faceCode_decodePort (n : Nat) (h : n ≤ N) : faceCode N (decodePort N n) = n := by
  cases n with
  | zero => rfl
  | succ k =>
      have hk : k < N := by omega
      simp [decodePort, hk, faceCode]

/-! ## The stock -/

/-- A stock stored as index trees: the rows, and for each direction the label
buckets (bucket `c` lists the rows with face code `c + 1`). -/
structure Stock where
  rows : T TileRow
  bucket : Direction 3 → T (List Nat)

namespace Stock

variable (s : Stock)

/-- The number of rows. -/
def count : Nat := s.rows.size

/-- The row at an index, by tree descent (`blankRow` out of range). -/
def rowAt (i : Nat) : TileRow := (s.rows.get? i).getD blankRow

/-- The physical tile at an index. -/
def tileAt (i : Nat) : PhysicalTile 3 (Fin N) := (s.rowAt i).toPhysical N

/-- **The tile set of the stock**: the physical tiles of rows `0 .. count - 1`. -/
def tileSet : Finset (PhysicalTile 3 (Fin N)) :=
  ((List.range s.count).map (s.tileAt (N := N))).toFinset

/-- The bucket of label code `c` in direction `d`. -/
def bucketAt (d : Direction 3) (c : Nat) : List Nat := ((s.bucket d).get? c).getD []

/-- Chunk check (soundness of buckets `lo .. lo + n - 1`): every entry is a row
carrying that label. -/
def bucketsOKRange (d : Direction 3) (lo n : Nat) : Bool :=
  (List.range' lo n).all fun c =>
    (s.bucketAt d c).all fun i => decide (i < s.count) && decide ((s.rowAt i).code d = c + 1)

/-- Chunk check (completeness for rows `lo .. lo + n - 1`): every row carrying a
label is in that label's bucket. -/
def rowsOKRange (d : Direction 3) (lo n : Nat) : Bool :=
  (List.range' lo n).all fun i =>
    match (s.rowAt i).code d with
    | 0 => true
    | c + 1 => (s.bucketAt d c).contains i

/-- **The certificate of a stock**: exact tree sizes, sound and complete
buckets. -/
structure OK : Prop where
  rows_wf : s.rows.wfB = true
  bucket_wf : ∀ d, (s.bucket d).wfB = true
  bucket_size : ∀ d, (s.bucket d).size ≤ N
  sound : ∀ d c i, i ∈ s.bucketAt d c → i < s.count ∧ (s.rowAt i).code d = c + 1
  complete : ∀ d i, i < s.count → ∀ c, (s.rowAt i).code d = c + 1 → i ∈ s.bucketAt d c

theorem sound_of_range (d : Direction 3) (lo n : Nat) (h : s.bucketsOKRange d lo n = true)
    (c : Nat) (hlo : lo ≤ c) (hhi : c < lo + n) (i : Nat) (hi : i ∈ s.bucketAt d c) :
    i < s.count ∧ (s.rowAt i).code d = c + 1 := by
  unfold bucketsOKRange at h
  have hc := List.all_eq_true.mp h c (List.mem_range'_1.mpr ⟨hlo, hhi⟩)
  have hh := List.all_eq_true.mp hc i hi
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using hh

theorem complete_of_range (d : Direction 3) (lo n : Nat) (h : s.rowsOKRange d lo n = true)
    (i : Nat) (hlo : lo ≤ i) (hhi : i < lo + n) (c : Nat) (hc : (s.rowAt i).code d = c + 1) :
    i ∈ s.bucketAt d c := by
  unfold rowsOKRange at h
  have hh := List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨hlo, hhi⟩)
  rw [hc] at hh
  simpa using hh

/-- Buckets beyond the tree are empty. -/
theorem bucketAt_of_ge (d : Direction 3) (hwf : (s.bucket d).wfB = true) (c : Nat)
    (hc : (s.bucket d).size ≤ c) : s.bucketAt d c = [] := by
  unfold bucketAt
  rw [T.get?_eq _ hwf, List.getElem?_eq_none]
  · rfl
  · rw [← T.size_eq_length _ hwf]; exact hc

/-- Soundness of all buckets from `K` chunk checks of width `C` covering the
bucket tree. -/
theorem sound_of_chunks (d : Direction 3) (C K : Nat) (hwf : (s.bucket d).wfB = true)
    (hsize : (s.bucket d).size ≤ K * C)
    (hK : ∀ k, k < K → s.bucketsOKRange d (k * C) C = true) :
    ∀ c i, i ∈ s.bucketAt d c → i < s.count ∧ (s.rowAt i).code d = c + 1 := by
  intro c i hi
  by_cases hc : c < K * C
  · have hCpos : 0 < C := by
      rcases Nat.eq_zero_or_pos C with h0 | h0
      · subst h0; simp at hc
      · exact h0
    have hk : c / C < K := (Nat.div_lt_iff_lt_mul hCpos).2 hc
    refine s.sound_of_range d _ _ (hK _ hk) c (Nat.div_mul_le_self c C) ?_ i hi
    have h1 := Nat.div_add_mod' c C
    have h2 := Nat.mod_lt c hCpos
    omega
  · rw [s.bucketAt_of_ge d hwf c (le_trans hsize (Nat.le_of_not_lt hc))] at hi
    simp at hi

/-- Completeness of all buckets from `K` chunk checks of width `C` covering the
rows. -/
theorem complete_of_chunks (d : Direction 3) (C K : Nat) (hcount : s.count ≤ K * C)
    (hK : ∀ k, k < K → s.rowsOKRange d (k * C) C = true) :
    ∀ i, i < s.count → ∀ c, (s.rowAt i).code d = c + 1 → i ∈ s.bucketAt d c := by
  intro i hi c hc
  have hi' : i < K * C := lt_of_lt_of_le hi hcount
  have hCpos : 0 < C := by
    rcases Nat.eq_zero_or_pos C with h0 | h0
    · subst h0; simp at hi'
    · exact h0
  have hk : i / C < K := (Nat.div_lt_iff_lt_mul hCpos).2 hi'
  refine s.complete_of_range d _ _ (hK _ hk) i (Nat.div_mul_le_self i C) ?_ c hc
  have h1 := Nat.div_add_mod' i C
  have h2 := Nat.mod_lt i hCpos
  omega

/-- Case analysis over the six directions of the cubic grid. -/
theorem dir_cases (P : Direction 3 → Prop) (h1 : P xm) (h2 : P xp) (h3 : P ym) (h4 : P yp)
    (h5 : P zm) (h6 : P zp) : ∀ d, P d := by
  rintro ⟨a, sg⟩
  fin_cases a <;> cases sg <;>
    first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6

/-- The receiver fibre of a port key: blank ports by definition, labels by
their bucket. -/
def portFiber (key : PortKey 3 (Fin N)) : Finset (PhysicalTile 3 (Fin N)) :=
  match key.2 with
  | none => (s.tileSet (N := N)).filter fun t => t key.1 = none
  | some l => ((s.bucketAt key.1 l.val).map (s.tileAt (N := N))).toFinset

/-- The receiver index of the stock. -/
def portIndex : PortIndex 3 (Fin N) where
  keys := Finset.univ
  fiber := s.portFiber

variable {s}

theorem mem_tileSet_iff (tile : PhysicalTile 3 (Fin N)) :
    tile ∈ s.tileSet ↔ ∃ i, i < s.count ∧ s.tileAt i = tile := by
  simp [tileSet]

theorem decodePort_eq_some (c : Nat) (l : Fin N) (h : decodePort N c = some l) :
    c = l.val + 1 := by
  cases c with
  | zero => simp [decodePort] at h
  | succ k =>
      by_cases hk : k < N
      · simp only [decodePort, hk, dif_pos, Option.some.injEq] at h
        subst h
        rfl
      · simp [decodePort, hk] at h

theorem mem_portFiber_iff (h : s.OK (N := N)) (key : PortKey 3 (Fin N))
    (tile : PhysicalTile 3 (Fin N)) :
    tile ∈ s.portFiber key ↔ tile ∈ s.tileSet ∧ tile key.1 = key.2 := by
  rcases key with ⟨d, port⟩
  cases port with
  | none => simp [portFiber]
  | some l =>
      simp only [portFiber, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨i, hi, rfl⟩
        obtain ⟨hlt, hcode⟩ := h.sound d l.val i hi
        refine ⟨(mem_tileSet_iff _).2 ⟨i, hlt, rfl⟩, ?_⟩
        show decodePort N ((s.rowAt i).code d) = some l
        rw [hcode]
        simp [decodePort, l.isLt]
      · rintro ⟨hmem, hport⟩
        obtain ⟨i, hlt, rfl⟩ := (mem_tileSet_iff _).1 hmem
        refine ⟨i, h.complete d i hlt l.val (decodePort_eq_some _ l hport), rfl⟩

/-- **The tree buckets are the port graph of the stock.** -/
theorem portIndex_check (h : s.OK (N := N)) :
    (s.portIndex (N := N)).checkB (s.tileSet (N := N)) = true := by
  unfold PortIndex.checkB
  apply decide_eq_true_iff.mpr
  ext ⟨⟨direction, port⟩, tile⟩
  rw [PortIndex.mem_expectedPortEntries_iff]
  simp only [PortIndex.proposedEntries, portIndex, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨key, t, ht, hk, rfl⟩
    subst hk
    exact (mem_portFiber_iff h _ t).1 ht
  · intro hmem
    exact ⟨(direction, port), tile, (mem_portFiber_iff h (direction, port) tile).2 hmem, rfl, rfl⟩

/-! ## Receiver queries through the trees -/

variable (s)

/-- The row indices receiving the face of row `r` in direction `out`. -/
def receiversIdx (r : TileRow) (out : Direction 3) : List Nat :=
  match r.code out with
  | 0 => []
  | c + 1 => s.bucketAt out.opposite c

variable {s}

/-- **A receiver query is a tree lookup.** -/
theorem indexedIncoming_tileAt (S : System 3 (Fin N)) (hphysics : S.glue = physics N)
    (h : s.OK (N := N)) (i : Nat) (out : Direction 3) :
    indexedIncoming S s.portIndex (s.tileAt i) out =
      ((s.receiversIdx (s.rowAt i) out).map (s.tileAt (N := N))).toFinset := by
  have htile : s.tileAt i out = decodePort N ((s.rowAt i).code out) := rfl
  unfold indexedIncoming receiversIdx
  rw [htile]
  generalize (s.rowAt i).code out = c
  cases c with
  | zero => simp [decodePort]
  | succ k =>
      by_cases hk : k < N
      · simp only [decodePort, hk, dif_pos, hphysics, physics, zero_lt_one, if_true,
          PortIndex.lookup, portIndex, Finset.mem_univ, portFiber]
      · -- an out-of-range code decodes to a blank face, and its bucket is empty
        have hnil : s.bucketAt out.opposite k = [] :=
          s.bucketAt_of_ge _ (h.bucket_wf _) k (le_trans (h.bucket_size _) (Nat.le_of_not_lt hk))
        simp [decodePort, hk, hnil]

/-! ## Numeric route checks -/

variable (s)

/-- The direction from a cell to an adjacent one (`xp` if not adjacent). -/
def routeDirection (current next : Position 3) : Direction 3 :=
  ((directions 3).find? fun d => decide (nbr current d = next)).getD xp

/-- A route of `(position, row index)` pairs is forced from the occupied
cells: at every step the next cell is the adjacent vacant cell whose unique
receiver is the next row, and every other face of the current tile either
points at an occupied cell or has no receiver in the whole stock. -/
def rawRouteCheck : List (Position 3) → List (Position 3 × Nat) → Bool
  | _, [] => true
  | _, [_] => true
  | occupied, current :: next :: rest =>
      let out := routeDirection current.1 next.1
      let r := s.rowAt current.2
      decide (nbr current.1 out = next.1) &&
      decide (next.1 ∉ occupied) &&
      decide (s.receiversIdx r out = [next.2]) &&
      ((directions 3).all fun d => decide (d = out) ||
        decide (nbr current.1 d ∈ occupied) || decide (s.receiversIdx r d = [])) &&
      rawRouteCheck (current.1 :: occupied) (next :: rest)

/-- The physical move of a numeric route entry. -/
def decode (e : Position 3 × Nat) : PhysicalMove 3 (Fin N) := (e.1, s.tileAt e.2)

variable {s}

/-- **Soundness of the numeric route check.** -/
theorem rawRouteCheck_sound (S : System 3 (Fin N)) (hphysics : S.glue = physics N)
    (h : s.OK (N := N)) (route : List (Position 3 × Nat)) (occupied : List (Position 3))
    (hcheck : s.rawRouteCheck occupied route = true) :
    RouteOK S s.portIndex occupied.toFinset (route.map (s.decode (N := N))) := by
  induction route generalizing occupied with
  | nil => trivial
  | cons current rest ih =>
      cases rest with
      | nil => trivial
      | cons next rest =>
          simp only [rawRouteCheck, Bool.and_eq_true, decide_eq_true_eq] at hcheck
          simp only [List.map_cons]
          obtain ⟨⟨⟨⟨hnbr, hfree⟩, hrecv⟩, hall⟩, hrest⟩ := hcheck
          refine ⟨⟨routeDirection current.1 next.1, ?_, ?_, ?_, ?_⟩, ?_⟩
          · exact hnbr
          · simpa [decode] using hfree
          · change indexedIncoming S s.portIndex (s.tileAt current.2) _ = {s.tileAt next.2}
            rw [indexedIncoming_tileAt S hphysics h, hrecv]
            simp
          · intro d hd
            have hh := List.all_eq_true.mp hall d (mem_directions d)
            simp only [Bool.or_eq_true, decide_eq_true_eq] at hh
            rcases hh with (hh | hh) | hh
            · exact False.elim (hd hh)
            · left; simpa [decode] using hh
            · right
              change indexedIncoming S s.portIndex (s.tileAt current.2) d = ∅
              rw [indexedIncoming_tileAt S hphysics h, hh]
              simp
          · have := ih (current.1 :: occupied) hrest
            simpa [decode, List.toFinset_cons] using this

end Stock

#print axioms Stock.portIndex_check
#print axioms Stock.indexedIncoming_tileAt
#print axioms Stock.rawRouteCheck_sound

end Tile.Checker.TreeStock
