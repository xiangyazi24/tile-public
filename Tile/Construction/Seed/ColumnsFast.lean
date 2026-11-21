/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Seed.Columns

@[expose] public section


/-!
# Linear-pass forms of the column-template checks

`Tile.Construction.Seed.Columns.checksB` and `exposedB` compare pairs of template entries: `nodupB`, `bridgeB`
and `occB` are quadratic in the template size, and their `Int` comparisons dominated the
kernel cost of the instances (9 GiB for `bridgeB`, 5.6 GiB for `nodupB`, 11 GiB for `exposedB`).
This module replaces those three parts by one pass over numeric keys: a bit mask of the
occupied cells (entries of a template lie in a fixed window of coordinates, where the key is
injective), a bridge witness given by entry index and direction. Each `*Fast` check implies
the original one. They only make a closed computation cheaper; the statements `checksB T =
true`, `exposedB T code = true` of the instances are unchanged. The checks still compute, so
this is a reduced certificate, not a structural proof.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.Columns

/-- The window of coordinates in which keys are injective. -/
def inWin (x y z : ℤ) : Bool :=
  decide (-80 ≤ x) && decide (x < 80) && decide (-40 ≤ y) && decide (y < 32) &&
    decide (-2 ≤ z) && decide (z < 22)

/-- A numeric key of a coordinate triple. -/
def wKey (x y z : ℤ) : ℕ :=
  (x + 80).toNat + 160 * ((y + 40).toNat + 72 * (z + 2).toNat)

/-- Inside the window the key determines the coordinates. -/
theorem wKey_inj {x y z x' y' z' : ℤ} (h1 : inWin x y z = true) (h2 : inWin x' y' z' = true)
    (h : wKey x y z = wKey x' y' z') : x = x' ∧ y = y' ∧ z = z' := by
  simp only [inWin, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
  simp only [wKey] at h
  omega

/-- The key of an entry. -/
def entryKey (e : Entry) : ℕ := wKey e.x e.y e.z

/-- Bit mask of the keys of the entries. -/
def entryMask (l : List Entry) : ℕ := l.foldl (fun m e => m ||| 2 ^ entryKey e) 0

theorem testBit_foldl_entry (k : ℕ) : ∀ (l : List Entry) (m : ℕ),
    (l.foldl (fun m e => m ||| 2 ^ entryKey e) m).testBit k = true →
      m.testBit k = true ∨ ∃ e ∈ l, entryKey e = k := by
  intro l
  induction l with
  | nil => intro m h; exact Or.inl h
  | cons e l ih =>
      intro m h
      rcases ih _ h with h' | ⟨e', he', hk⟩
      · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at h'
        rcases h' with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨e, List.mem_cons_self, by simpa using h'⟩
      · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', hk⟩

/-- A key in the mask comes from a listed entry. -/
theorem exists_of_testBit_entryMask {l : List Entry} {k : ℕ}
    (h : (entryMask l).testBit k = true) : ∃ e ∈ l, entryKey e = k := by
  rcases testBit_foldl_entry k l 0 h with h' | h'
  · simp at h'
  · exact h'

/-- Every key of the list is new when inserted into the growing mask. -/
def distinctBits : List ℕ → ℕ → Bool
  | [], _ => true
  | k :: ks, m => !(m.testBit k) && distinctBits ks (m ||| 2 ^ k)

theorem distinctBits_sound : ∀ (ks : List ℕ) (m : ℕ), distinctBits ks m = true →
    (∀ x ∈ ks, m.testBit x = false) ∧ ks.Nodup := by
  intro ks
  induction ks with
  | nil => intro m _; simp
  | cons k ks ih =>
      intro m h
      simp only [distinctBits, Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨hk, hrest⟩ := h
      obtain ⟨h1, h2⟩ := ih _ hrest
      have hx : ∀ x ∈ ks, m.testBit x = false ∧ x ≠ k := by
        intro x hx
        have := h1 x hx
        rw [Nat.testBit_or, Bool.or_eq_false_iff, Nat.testBit_two_pow] at this
        exact ⟨this.1, fun hxk => by simp [hxk] at this⟩
      refine ⟨?_, ?_⟩
      · intro x hx'
        rcases List.mem_cons.mp hx' with rfl | hx'
        · exact hk
        · exact (hx x hx').1
      · exact List.nodup_cons.mpr ⟨fun hmem => (hx k hmem).2 rfl, h2⟩

/-- Two entries with the same coordinates have the same key. -/
theorem entryKey_eq_of_sameCoord {e e' : Entry} (h : sameCoord e e' = true) :
    entryKey e = entryKey e' := by
  simp only [sameCoord, Bool.and_eq_true, beq_iff_eq] at h
  simp only [entryKey, wKey, h.1.1, h.1.2, h.2]

/-- Distinct keys give distinct coordinates. -/
theorem nodupB_of_keys : ∀ (l : List Entry), (l.map entryKey).Nodup → nodupB l = true := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons e l ih =>
      intro h
      obtain ⟨hk, hl⟩ := List.nodup_cons.mp h
      simp only [nodupB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
      refine ⟨fun e' he' => ?_, ih hl⟩
      by_contra hc
      rw [Bool.not_eq_false] at hc
      exact hk (List.mem_map.mpr ⟨e', he', (entryKey_eq_of_sameCoord hc).symm⟩)

/-- Linear check of `nodupB`. -/
def nodupFast (l : List Entry) : Bool := distinctBits (l.map entryKey) 0

theorem nodupB_of_fast {l : List Entry} (h : nodupFast l = true) : nodupB l = true :=
  nodupB_of_keys l (distinctBits_sound _ _ h).2

/-- A bridge witness: entry indices and a direction. -/
def bridgeAt (tm : List Entry) (w : ℕ × ℕ × ℕ) : Bool :=
  match tm[w.1]?, tm[w.2.1]? with
  | some eB, some eA => eB.route && !eA.route && decide (w.2.2 < 6) && linkB eB eA w.2.2 0
  | _, _ => false

theorem bridgeB_of_at {tm : List Entry} {w : ℕ × ℕ × ℕ} (h : bridgeAt tm w = true) :
    bridgeB tm = true := by
  unfold bridgeAt at h
  split at h
  · rename_i eB eA hB hA
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have hmB := List.mem_of_getElem? hB
    have hmA := List.mem_of_getElem? hA
    simp only [bridgeB, List.any_eq_true, Bool.and_eq_true]
    refine ⟨eB, hmB, h1, eA, hmA, by simp [h2], ?_⟩
    exact ⟨w.2.2, List.mem_range.mpr h3, h4⟩
  · exact absurd h (by simp)

/-- Every entry of the template lies in the window. -/
def templateInWin (tm : List Entry) : Bool := tm.all fun e => inWin e.x e.y e.z

/-- Membership of coordinates in a template, by mask. -/
def occAt (tm : List Entry) (x y z : ℤ) : Bool :=
  inWin x y z && (entryMask tm).testBit (wKey x y z)

theorem any_atB_of_occAt {tm : List Entry} {x y z : ℤ} (hw : templateInWin tm = true)
    (h : occAt tm x y z = true) : tm.any (fun e' => atB e' x y z) = true := by
  simp only [occAt, Bool.and_eq_true] at h
  obtain ⟨e, he, hk⟩ := exists_of_testBit_entryMask h.2
  have hwe := List.all_eq_true.mp hw e he
  obtain ⟨hx, hy, hz⟩ := wKey_inj hwe h.1 hk
  exact List.any_eq_true.mpr ⟨e, he, by simp [atB, hx, hy, hz]⟩

/-- Fast form of `occB`. -/
def occFast (T : Templates) (f l : Bool) (tm : List Entry) (x y z : ℤ) : Bool :=
  occAt tm x y z ||
    (!f && allBool fun b => allBool fun f' => occAt (T b f' false) (x + 32) y z) ||
    (!l && allBool fun b => allBool fun l' => occAt (T b false l') (x - 32) y z)

/-- Every template of the family lies in the window. -/
def allInWin (T : Templates) : Bool :=
  allBool fun b => allBool fun f => allBool fun l => templateInWin (T b f l)

theorem templateInWin_of_all {T : Templates} (h : allInWin T = true) (b f l : Bool) :
    templateInWin (T b f l) = true :=
  (allBool_iff _).mp ((allBool_iff _).mp ((allBool_iff _).mp h b) f) l

theorem occB_of_fast {T : Templates} (hw : allInWin T = true) {f l : Bool} {tm : List Entry}
    (hm : templateInWin tm = true) {x y z : ℤ} (h : occFast T f l tm x y z = true) :
    occB T f l tm x y z = true := by
  unfold occFast at h
  unfold occB
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h ⊢
  rcases h with (h | ⟨hf, h⟩) | ⟨hl, h⟩
  · exact Or.inl (Or.inl (any_atB_of_occAt hm h))
  · refine Or.inl (Or.inr ⟨hf, ?_⟩)
    refine (allBool_iff _).mpr fun b => (allBool_iff _).mpr fun f' => ?_
    exact any_atB_of_occAt (templateInWin_of_all hw b f' false)
      ((allBool_iff _).mp ((allBool_iff _).mp h b) f')
  · refine Or.inr ⟨hl, ?_⟩
    refine (allBool_iff _).mpr fun b => (allBool_iff _).mpr fun l' => ?_
    exact any_atB_of_occAt (templateInWin_of_all hw b false l')
      ((allBool_iff _).mp ((allBool_iff _).mp h b) l')

/-- Fast form of `facesB`. -/
def facesFast (T : Templates) (b f l : Bool) : Bool :=
  (T b f l).all fun e => (List.range 6).all fun k =>
    e.code k == 0 || portFaceB f e k ||
      occFast T f l (T b f l) (e.x + dx k) (e.y + dy k) (e.z + dz k)

theorem facesB_of_fast {T : Templates} (hw : allInWin T = true) {b f l : Bool}
    (h : facesFast T b f l = true) : facesB T b f l = true := by
  unfold facesFast at h
  unfold facesB
  rw [List.all_eq_true] at h ⊢
  intro e he
  have h1 := h e he
  rw [List.all_eq_true] at h1 ⊢
  intro k hk
  have h2 := h1 k hk
  simp only [Bool.or_eq_true] at h2 ⊢
  rcases h2 with h2 | h2
  · exact Or.inl h2
  · exact Or.inr (occB_of_fast hw (templateInWin_of_all hw b f l) h2)

/-- Fast form of the exposed-face obligations. -/
def exposedFast (T : Templates) (code : ℕ) : Bool :=
  allInWin T && (allBool fun b => allBool fun f => allBool fun l => facesFast T b f l) &&
    portB T code

theorem exposedB_of_fast {T : Templates} {code : ℕ} (h : exposedFast T code = true) :
    exposedB T code = true := by
  simp only [exposedFast, Bool.and_eq_true] at h
  obtain ⟨⟨hw, hf⟩, hp⟩ := h
  unfold exposedB
  rw [hp, Bool.and_true]
  refine (allBool_iff _).mpr fun b => (allBool_iff _).mpr fun f => (allBool_iff _).mpr fun l => ?_
  exact facesB_of_fast hw ((allBool_iff _).mp ((allBool_iff _).mp ((allBool_iff _).mp hf b) f) l)

/-- Bridge witnesses per template. -/
abbrev BridgeWit := Bool → Bool → Bool → ℕ × ℕ × ℕ

/-- Fast form of `templateB` with the `nodupB` and `bridgeB` parts replaced. -/
def templateFast (T : Templates) (W : BridgeWit) (b f l : Bool) : Bool :=
  nodupFast (T b f l) && walkB T f [] (T b f l) &&
    (T b f l).all (fun e => decide (e.x ≤ 32)) &&
    (f || (T b f l).all (fun e => decide (-1 ≤ e.x))) &&
    (!l || bridgeAt (T b f l) (W b f l)) && !(T b f l).isEmpty

theorem templateB_of_fast {T : Templates} {W : BridgeWit} {b f l : Bool}
    (h : templateFast T W b f l = true) : templateB T b f l = true := by
  simp only [templateFast, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hn, hw⟩, hx⟩, hf⟩, hb⟩, he⟩ := h
  simp only [templateB, Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨⟨⟨nodupB_of_fast hn, hw⟩, hx⟩, hf⟩, ?_⟩, he⟩
  rcases hb with hb | hb
  · exact Or.inl hb
  · exact Or.inr (bridgeB_of_at hb)

/-- Fast form of `checksB`. -/
def checksFast (T : Templates) (W : BridgeWit) : Bool :=
  (allBool fun b => allBool fun f => allBool fun l => templateFast T W b f l) &&
    (allBool fun b => allBool fun f => allBool fun b' => allBool fun l' =>
      adjB (T b f false) (T b' false l'))

theorem checksB_of_fast {T : Templates} {W : BridgeWit} (h : checksFast T W = true) :
    checksB T = true := by
  simp only [checksFast, Bool.and_eq_true] at h
  unfold checksB
  rw [Bool.and_eq_true]
  refine ⟨(allBool_iff _).mpr fun b => (allBool_iff _).mpr fun f => (allBool_iff _).mpr fun l =>
    templateB_of_fast ((allBool_iff _).mp ((allBool_iff _).mp ((allBool_iff _).mp h.1 b) f) l), h.2⟩

end Tile.Construction.Seed.Columns
