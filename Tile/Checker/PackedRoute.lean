/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.PackedStock
public import Tile.Checker.FiniteSingletonRoute
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section


/-!
# Route checks over a packed stock

A route of a generated certificate is a list of entries `(position key, stock row)`.
A *position key* is `(x + 1) * 4096 + (y + 1) * 64 + z` (`keyPos` decodes it; the
decoding is injective on all of `ℕ`), so that positions are compared as numbers and
neighbours are computed by addition.  The occupied cells are carried as a bitmask
(bit `k` set = the cell of key `k` is occupied), so that one membership test and one
insertion cost one kernel operation each.

`stepCheck` is the Boolean form of `LocalStepOK` for one step of a route: the move
direction is found among the six key neighbours, the next cell is not occupied, the
receivers of the out face are exactly the next tile, and every other face is blank,
faces an occupied cell, or has no receiver.  `routeCheck` runs it along the route,
setting the bit of each placed cell.

* `routeCheck_sound`: a checked route is `RouteOK` for every occupied set that the
  mask represents exactly on key positions, in any system whose glue strengths are
  positive and whose index is the packed index of `PackedStock`.
* `routeCheck_nodup`: the cells of a checked route are distinct.
* `routeCheck_mono`, `routeCheck_snoc`: enlarging the mask by cells the route never
  uses, and splitting off the last step.
-/

set_option autoImplicit false

namespace Tile.Checker.PackedRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.PackedTable
open Tile.Checker.PackedStock

/-! ## Position keys -/

/-- The position of a key: `x = k / 4096 - 1`, `y = (k / 64) % 64 - 1`, `z = k % 64`. -/
def keyPos (k : ℕ) : Position 3 :=
  ![((k / 4096 : ℕ) : ℤ) - 1, (((k / 64) % 64 : ℕ) : ℤ) - 1, ((k % 64 : ℕ) : ℤ)]

theorem keyPos_apply0 (k : ℕ) : keyPos k 0 = ((k / 4096 : ℕ) : ℤ) - 1 := rfl
theorem keyPos_apply1 (k : ℕ) : keyPos k 1 = (((k / 64) % 64 : ℕ) : ℤ) - 1 := rfl
theorem keyPos_apply2 (k : ℕ) : keyPos k 2 = ((k % 64 : ℕ) : ℤ) := rfl

theorem keyPos_injective : Function.Injective keyPos := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [keyPos_apply0, keyPos_apply1, keyPos_apply2] at h0 h1 h2
  have e0 : a / 4096 = b / 4096 := by omega
  have e1 : (a / 64) % 64 = (b / 64) % 64 := by omega
  have e2 : a % 64 = b % 64 := by omega
  omega

/-- Whether the neighbour of key `k` in direction index `d` is representable. -/
def nbrOK (k d : ℕ) : Bool :=
  cond (Nat.beq d 0) (Nat.ble 1 (Nat.div k 4096)) <|
  cond (Nat.beq d 1) true <|
  cond (Nat.beq d 2) (Nat.ble 1 (Nat.mod (Nat.div k 64) 64)) <|
  cond (Nat.beq d 3) (Nat.blt (Nat.mod (Nat.div k 64) 64) 63) <|
  cond (Nat.beq d 4) (Nat.ble 1 (Nat.mod k 64)) (Nat.blt (Nat.mod k 64) 63)

/-- The key of the neighbour of `k` in direction index `d` (meaningful when `nbrOK`). -/
def nbrKey (k d : ℕ) : ℕ :=
  cond (Nat.beq d 0) (Nat.sub k 4096) <|
  cond (Nat.beq d 1) (Nat.add k 4096) <|
  cond (Nat.beq d 2) (Nat.sub k 64) <|
  cond (Nat.beq d 3) (Nat.add k 64) <|
  cond (Nat.beq d 4) (Nat.sub k 1) (Nat.add k 1)

theorem nbrKey_spec (k d : ℕ) (hd : d < 6) (h : nbrOK k d = true) :
    nbr (keyPos k) (dirOfIdx d) = keyPos (nbrKey k d) := by
  funext a
  simp only [nbr, Position.translate, Direction.step, dirOfIdx, Pi.add_apply]
  interval_cases d <;>
    simp only [nbrOK, nbrKey, Nat.beq_refl, cond_true, cond_false, ble_iff, blt_iff,
      raw_div, raw_mod, raw_add, raw_sub, show Nat.beq 1 0 = false from rfl,
      show Nat.beq 2 0 = false from rfl, show Nat.beq 2 1 = false from rfl,
      show Nat.beq 3 0 = false from rfl, show Nat.beq 3 1 = false from rfl,
      show Nat.beq 3 2 = false from rfl, show Nat.beq 4 0 = false from rfl,
      show Nat.beq 4 1 = false from rfl, show Nat.beq 4 2 = false from rfl,
      show Nat.beq 4 3 = false from rfl, show Nat.beq 5 0 = false from rfl,
      show Nat.beq 5 1 = false from rfl, show Nat.beq 5 2 = false from rfl,
      show Nat.beq 5 3 = false from rfl, show Nat.beq 5 4 = false from rfl,
      decide_eq_true_eq] at h ⊢ <;>
    fin_cases a <;>
    simp [keyPos, AxisSign.coefficient, Pi.single_apply, Fin.ext_iff] <;> omega

theorem nbrKey_ne (k d : ℕ) (hd : d < 6) (h : nbrOK k d = true) : nbrKey k d ≠ k := by
  intro heq
  have h1 := nbrKey_spec k d hd h
  rw [heq] at h1
  have h2 := congrFun h1 (dirOfIdx d).axis
  simp only [nbr, Position.translate, Pi.add_apply, Direction.step, Pi.single_eq_same,
    add_eq_right] at h2
  exact AxisSign.coefficient_ne_zero _ h2

/-! ## Occupancy masks -/

/-- Bit `k` of the mask `m`. -/
def occ (m k : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m k) 1) 1

/-- Set bit `k`. -/
def setOcc (m k : ℕ) : ℕ := Nat.lor m (Nat.shiftLeft 1 k)

theorem occ_iff (m k : ℕ) : occ m k = true ↔ m.testBit k = true := by
  simp only [occ, beq_iff]
  rw [Nat.testBit_eq_decide_div_mod_eq]
  change (m >>> k) &&& 1 = 1 ↔ _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  simp

theorem occ_setOcc (m k j : ℕ) : occ (setOcc m k) j = true ↔ occ m j = true ∨ j = k := by
  rw [occ_iff, occ_iff]
  change (m ||| 1 <<< k).testBit j = true ↔ _
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  exact or_congr Iff.rfl eq_comm

/-- The mask `m` represents the occupied set `O` exactly on key positions. -/
def Represents (m : ℕ) (O : Finset (Position 3)) : Prop :=
  ∀ k, occ m k = true ↔ keyPos k ∈ O

theorem Represents.insert {m : ℕ} {O : Finset (Position 3)} (h : Represents m O) (k : ℕ) :
    Represents (setOcc m k) (Insert.insert (keyPos k) O) := by
  intro j
  rw [occ_setOcc, h j, Finset.mem_insert]
  constructor
  · rintro (h | rfl)
    · exact Or.inr h
    · exact Or.inl rfl
  · rintro (h | h)
    · exact Or.inr (keyPos_injective h)
    · exact Or.inl h

/-! ## The step check -/

variable {L : ℕ} (S : Stock L)

/-- The receiver rows of face `k` of row `r`. -/
def recvRows (r k : ℕ) : List ℕ :=
  cond (Nat.beq (S.code r k) 0) [] (S.fibreRows (opIdx k) (S.code r k))

/-- A side face is harmless: it is the out face, it is blank, it faces an occupied
cell, or it has no receiver. -/
def sideOK (m : ℕ) (cur : ℕ × ℕ) (o d : ℕ) : Bool :=
  Nat.beq d o || Nat.beq (S.code cur.2 d) 0 ||
    (nbrOK cur.1 d && occ m (nbrKey cur.1 d)) || (recvRows S cur.2 d).isEmpty

/-- The step from `cur` to `nxt` through the out face `o`. -/
noncomputable def stepVia (m : ℕ) (cur nxt : ℕ × ℕ) (o : ℕ) : Bool :=
  nbrOK cur.1 o && Nat.beq (nbrKey cur.1 o) nxt.1 && Nat.blt cur.2 S.N &&
    !(occ m nxt.1) && decide (recvRows S cur.2 o = [nxt.2]) && allFrom (sideOK S m cur o) 0 6

/-- **One step of a route**: some out face `o < 6` works. -/
noncomputable def stepCheck (m : ℕ) (cur nxt : ℕ × ℕ) : Bool :=
  stepVia S m cur nxt 0 || stepVia S m cur nxt 1 || stepVia S m cur nxt 2 ||
    stepVia S m cur nxt 3 || stepVia S m cur nxt 4 || stepVia S m cur nxt 5

/-- **A route**: every step checked, each placed cell added to the mask. -/
noncomputable def routeCheck (m : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | cur :: nxt :: rest => stepCheck S m cur nxt && routeCheck (setOcc m cur.1) (nxt :: rest)

/-- The decoded move of an entry. -/
def decode (e : ℕ × ℕ) : Position 3 × TileType 3 (GluePort (Fin L)) := (keyPos e.1, S.tile e.2)

variable {S}

theorem recvRows_eq (r k : ℕ) :
    recvRows S r k = if S.code r k = 0 then [] else S.fibreRows (opIdx k) (S.code r k) := by
  unfold recvRows
  split_ifs with h
  · simp [h]
  · have : Nat.beq (S.code r k) 0 = false := (beq_false_iff _ _).2 h
    rw [this]; rfl

theorem recvRows_toFinset (h : S.Checks) {Sys : System 3 (Fin L)}
    (hstr : ∀ l, 0 < Sys.glue.strength l) (r k : ℕ) (hr : r < S.N) (hk : k < 6) :
    indexedIncoming Sys S.portIndex (S.tile r) (dirOfIdx k) =
      ((recvRows S r k).map S.tile).toFinset := by
  rw [h.indexedIncoming_eq hstr r hr k hk, recvRows_eq]

theorem stepCheck_exists (m : ℕ) (cur nxt : ℕ × ℕ) (hc : stepCheck S m cur nxt = true) :
    ∃ o, o < 6 ∧ stepVia S m cur nxt o = true := by
  simp only [stepCheck, Bool.or_eq_true] at hc
  rcases hc with ((((h | h) | h) | h) | h) | h
  exacts [⟨0, by norm_num, h⟩, ⟨1, by norm_num, h⟩, ⟨2, by norm_num, h⟩, ⟨3, by norm_num, h⟩,
    ⟨4, by norm_num, h⟩, ⟨5, by norm_num, h⟩]

theorem stepVia_parts {m : ℕ} {cur nxt : ℕ × ℕ} {o : ℕ} (hc : stepVia S m cur nxt o = true) :
    nbrOK cur.1 o = true ∧ nbrKey cur.1 o = nxt.1 ∧ cur.2 < S.N ∧ occ m nxt.1 = false ∧
      recvRows S cur.2 o = [nxt.2] ∧ allFrom (sideOK S m cur o) 0 6 = true := by
  simp only [stepVia, Bool.and_eq_true, beq_iff, blt_iff, decide_eq_true_eq,
    Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hc
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- **Soundness of one step.** -/
theorem stepCheck_sound (h : S.Checks) {Sys : System 3 (Fin L)}
    (hstr : ∀ l, 0 < Sys.glue.strength l) (m : ℕ) (O : Finset (Position 3))
    (hO : Represents m O) (cur nxt : ℕ × ℕ) (hc : stepCheck S m cur nxt = true) :
    ∃ out, LocalStepOK Sys S.portIndex O ⟨decode S cur, out, decode S nxt⟩ := by
  obtain ⟨o, ho6, hv⟩ := stepCheck_exists m cur nxt hc
  obtain ⟨hok, hkey, hN, hfree, hrecv, hside⟩ := stepVia_parts hv
  refine ⟨dirOfIdx o, ?_, ?_, ?_, ?_⟩
  · simp only [decode]; rw [nbrKey_spec _ _ ho6 hok, hkey]
  · simp only [decode]
    intro hmem
    rw [← hO] at hmem
    rw [hfree] at hmem
    exact absurd hmem (by decide)
  · simp only [decode]
    rw [recvRows_toFinset h hstr _ _ hN ho6, hrecv]
    simp
  · intro dir hdir
    have hd6 := dirIdx_lt dir
    have hs := allFrom_of _ 0 6 hside (dirIdx dir) (Nat.zero_le _) (by omega)
    simp only [sideOK, Bool.or_eq_true, Bool.and_eq_true, beq_iff] at hs
    have hdo : dirIdx dir ≠ o := by
      intro heq; apply hdir; rw [← dirOfIdx_dirIdx dir, heq]
    simp only [decode]
    rw [← dirOfIdx_dirIdx dir]
    rcases hs with ((hs | hs) | ⟨hs1, hs2⟩) | hs
    · exact absurd hs hdo
    · right
      rw [recvRows_toFinset h hstr _ _ hN hd6, recvRows_eq]
      simp [hs]
    · left
      rw [nbrKey_spec _ _ hd6 hs1]
      exact (hO _).1 hs2
    · right
      rw [recvRows_toFinset h hstr _ _ hN hd6]
      rw [List.isEmpty_iff] at hs
      simp [hs]

/-- **Soundness of a route check.** -/
theorem routeCheck_sound (h : S.Checks) {Sys : System 3 (Fin L)}
    (hstr : ∀ l, 0 < Sys.glue.strength l) :
    ∀ (ents : List (ℕ × ℕ)) (m : ℕ) (O : Finset (Position 3)), Represents m O →
      routeCheck S m ents = true → RouteOK Sys S.portIndex O (ents.map (decode S)) := by
  intro ents
  induction ents with
  | nil => intro _ _ _ _; trivial
  | cons cur rest ih =>
      intro m O hO hc
      cases rest with
      | nil => trivial
      | cons nxt rest =>
          simp only [routeCheck, Bool.and_eq_true] at hc
          refine ⟨stepCheck_sound h hstr m O hO cur nxt hc.1, ?_⟩
          exact ih (setOcc m cur.1) _ (hO.insert cur.1) hc.2

/-- The next cell of a checked step is a neighbour of the current one, hence different,
and it is not occupied. -/
theorem stepCheck_next (m : ℕ) (cur nxt : ℕ × ℕ) (hc : stepCheck S m cur nxt = true) :
    nxt.1 ≠ cur.1 ∧ occ m nxt.1 = false := by
  obtain ⟨o, ho6, hv⟩ := stepCheck_exists m cur nxt hc
  obtain ⟨hok, hkey, -, hfree, -⟩ := stepVia_parts hv
  exact ⟨hkey ▸ nbrKey_ne _ _ ho6 hok, hfree⟩

/-- The rest of a checked route is checked with the first cell placed. -/
theorem routeCheck_tail (m : ℕ) (cur : ℕ × ℕ) (rest : List (ℕ × ℕ))
    (hc : routeCheck S m (cur :: rest) = true) : routeCheck S (setOcc m cur.1) rest = true := by
  cases rest with
  | nil => rfl
  | cons nxt rest =>
      simp only [routeCheck, Bool.and_eq_true] at hc
      exact hc.2

/-- Every later cell of a checked route is free in the starting mask and differs from
the first cell. -/
theorem routeCheck_later :
    ∀ (rest : List (ℕ × ℕ)) (m : ℕ) (cur : ℕ × ℕ), routeCheck S m (cur :: rest) = true →
      ∀ e ∈ rest, occ m e.1 = false ∧ e.1 ≠ cur.1 := by
  intro rest
  induction rest with
  | nil => intro _ _ _ e he; simp at he
  | cons nxt rest ih =>
      intro m cur hc e he
      have hstep : stepCheck S m cur nxt = true := by
        simp only [routeCheck, Bool.and_eq_true] at hc; exact hc.1
      obtain ⟨hne, hfree⟩ := stepCheck_next m cur nxt hstep
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨hfree, hne⟩
      · have := ih (setOcc m cur.1) nxt (routeCheck_tail m cur _ hc) e he
        have hocc := this.1
        refine ⟨?_, ?_⟩
        · cases hb : occ m e.1 with
          | false => rfl
          | true =>
              have := (occ_setOcc m cur.1 e.1).2 (Or.inl hb)
              rw [hocc] at this; exact absurd this (by decide)
        · intro heq
          have := (occ_setOcc m cur.1 e.1).2 (Or.inr heq)
          rw [hocc] at this; exact absurd this (by decide)

/-- The keys of a checked route are distinct. -/
theorem routeCheck_nodup :
    ∀ (ents : List (ℕ × ℕ)) (m : ℕ), routeCheck S m ents = true → (ents.map Prod.fst).Nodup := by
  intro ents
  induction ents with
  | nil => intro _ _; simp
  | cons cur rest ih =>
      intro m hc
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih _ (routeCheck_tail m cur rest hc)⟩
      intro hmem
      obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
      exact (routeCheck_later rest m cur hc e he).2 heq

/-- The later cells of a checked route avoid the starting mask. -/
theorem routeCheck_avoid (m : ℕ) (cur : ℕ × ℕ) (rest : List (ℕ × ℕ))
    (hc : routeCheck S m (cur :: rest) = true) : ∀ e ∈ rest, occ m e.1 = false :=
  fun e he => (routeCheck_later rest m cur hc e he).1

/-- Enlarging the mask by cells the route never uses keeps a route checked. -/
theorem routeCheck_mono :
    ∀ (ents : List (ℕ × ℕ)) (m m' : ℕ), (∀ k, occ m k = true → occ m' k = true) →
      (∀ k, occ m' k = true → occ m k = true ∨ ∀ e ∈ ents, e.1 ≠ k) →
      routeCheck S m ents = true → routeCheck S m' ents = true := by
  intro ents
  induction ents with
  | nil => intro _ _ _ _ _; rfl
  | cons cur rest ih =>
      intro m m' hsub hnew hc
      cases rest with
      | nil => rfl
      | cons nxt rest =>
          simp only [routeCheck, Bool.and_eq_true] at hc ⊢
          refine ⟨?_, ih (setOcc m cur.1) (setOcc m' cur.1) ?_ ?_ hc.2⟩
          · obtain ⟨o, ho6, hv⟩ := stepCheck_exists m cur nxt hc.1
            obtain ⟨hok, hkey, hN, hfree, hrecv, hside⟩ := stepVia_parts hv
            have hv' : stepVia S m' cur nxt o = true := by
              simp only [stepVia, Bool.and_eq_true, beq_iff, blt_iff,
                decide_eq_true_eq, Bool.not_eq_true']
              refine ⟨⟨⟨⟨⟨hok, hkey⟩, hN⟩, ?_⟩, hrecv⟩, ?_⟩
              · cases hb : occ m' nxt.1 with
                | false => rfl
                | true =>
                    exfalso
                    rcases hnew _ hb with hin | hno
                    · rw [hfree] at hin; exact absurd hin (by decide)
                    · exact hno nxt (by simp) rfl
              · rw [allFrom_spec] at hside ⊢
                intro d hd1 hd2
                have := hside d hd1 hd2
                simp only [sideOK, Bool.or_eq_true, Bool.and_eq_true] at this ⊢
                rcases this with ((h1 | h1) | ⟨h1, h2⟩) | h1
                · exact Or.inl (Or.inl (Or.inl h1))
                · exact Or.inl (Or.inl (Or.inr h1))
                · exact Or.inl (Or.inr ⟨h1, hsub _ h2⟩)
                · exact Or.inr h1
            simp only [stepCheck, Bool.or_eq_true]
            interval_cases o <;> simp_all
          · intro k hk
            rw [occ_setOcc] at hk ⊢
            rcases hk with hk | hk
            · exact Or.inl (hsub k hk)
            · exact Or.inr hk
          · intro k hk
            rw [occ_setOcc] at hk
            rw [occ_setOcc]
            rcases hk with hk | rfl
            · rcases hnew k hk with hin | hno
              · exact Or.inl (Or.inl hin)
              · right
                intro e he
                exact hno e (List.mem_cons_of_mem _ he)
            · exact Or.inl (Or.inr rfl)

/-- Splitting a route check at its last step. -/
theorem routeCheck_snoc (m : ℕ) (pre : List (ℕ × ℕ)) (a b : ℕ × ℕ) :
    routeCheck S m (pre ++ [a, b]) =
      (routeCheck S m (pre ++ [a]) &&
        stepCheck S (pre.foldl (fun m e => setOcc m e.1) m) a b) := by
  induction pre generalizing m with
  | nil => simp [routeCheck]
  | cons c pre ih =>
      cases pre with
      | nil => simp [routeCheck, Bool.and_assoc]
      | cons c' pre =>
          simp only [List.cons_append, routeCheck, List.foldl_cons] at ih ⊢
          rw [ih]
          simp [Bool.and_assoc]

end Tile.Checker.PackedRoute
