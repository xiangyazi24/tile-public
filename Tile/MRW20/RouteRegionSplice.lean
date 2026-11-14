/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.RouteRegionExchange

/-!
# Row 33 (Claim 3.13): the splice and the higher stop beat `q*`

The two exchange constructions of Claim 3.13 (mrw. 1452–1530), stated for an abstract inserted
block `E` of fresh positions.

* `splice_false` — keep `q*` through the route vertex `r_a`, insert `E`, rejoin the route at
  `r_{a'}` (`a < a'`), keep the rest.  If the inserted bonds are checked edge-aware and the first
  inserted step beats `r_{a+1}` in the `.positive` turn order at `r_a`, the word is admissible
  and `≻_H`-above `q*`: impossible.  (The return to a later route point, and, read backwards,
  the return to an earlier one: there the turn is taken at the earlier vertex.)
* `stop_false` — keep `q*` through `r_a`, insert `E` and stop at a checked terminal strictly
  higher than `q*`: impossible.

No property of the block beyond the displayed hypotheses is used.
-/

namespace Tile
namespace MRW20
namespace Route

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

set_option linter.unusedSectionVars false

/-! ## Consecutive pairs of lists -/

section Pairs

variable {α : Type*}

theorem pairs_take {l : List α} {n : ℕ} {e : α × α} (he : e ∈ (l.take n).zip (l.take n).tail) :
    e ∈ l.zip l.tail := by
  obtain ⟨m, hm, rfl⟩ := Geometry.mem_zip_tail_iff.mp he
  simp only [List.length_take] at hm
  exact Geometry.mem_zip_tail_iff.mpr ⟨m, by omega, by simp [List.getElem_take]⟩

theorem pairs_drop {l : List α} {n : ℕ} {e : α × α} (he : e ∈ (l.drop n).zip (l.drop n).tail) :
    e ∈ l.zip l.tail := by
  obtain ⟨m, hm, rfl⟩ := Geometry.mem_zip_tail_iff.mp he
  simp only [List.length_drop] at hm
  refine Geometry.mem_zip_tail_iff.mpr ⟨n + m, by omega, ?_⟩
  simp only [List.getElem_drop]
  rfl

theorem pairs_append {l₁ l₂ : List α} {e : α × α}
    (he : e ∈ (l₁ ++ l₂).zip (l₁ ++ l₂).tail) :
    e ∈ l₁.zip l₁.tail ∨ e ∈ l₂.zip l₂.tail ∨
      ∃ (h₁ : 0 < l₁.length) (h₂ : 0 < l₂.length), e = (l₁[l₁.length - 1], l₂[0]) := by
  obtain ⟨m, hm, rfl⟩ := Geometry.mem_zip_tail_iff.mp he
  simp only [List.length_append] at hm
  by_cases h1 : m + 1 < l₁.length
  · left
    refine Geometry.mem_zip_tail_iff.mpr ⟨m, h1, ?_⟩
    rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
  · by_cases h2 : l₁.length ≤ m
    · right; left
      refine Geometry.mem_zip_tail_iff.mpr ⟨m - l₁.length, by omega, ?_⟩
      rw [List.getElem_append_right h2, List.getElem_append_right (by omega)]
      congr 2; omega
    · right; right
      refine ⟨by omega, by omega, ?_⟩
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      congr 2 <;> omega

theorem pairs_mem_cons {l : List α} {x : α} {e : α × α} (he : e ∈ l.zip l.tail) :
    e ∈ (x :: l).zip (x :: l).tail := by
  obtain ⟨m, hm, rfl⟩ := Geometry.mem_zip_tail_iff.mp he
  exact Geometry.mem_zip_tail_iff.mpr ⟨m + 1, by simp; omega, by simp⟩

theorem pairs_mem_append_left {l m : List α} {e : α × α} (he : e ∈ l.zip l.tail) :
    e ∈ (l ++ m).zip (l ++ m).tail := by
  obtain ⟨n, hn, rfl⟩ := Geometry.mem_zip_tail_iff.mp he
  refine Geometry.mem_zip_tail_iff.mpr ⟨n, by simp; omega, ?_⟩
  rw [List.getElem_append_left (by omega), List.getElem_append_left hn]

end Pairs

/-! ## The splice -/

section Splice

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

theorem lastPos_append_ne {X Y : List (Position 2)} (hY : Y ≠ []) :
    lastPos (X ++ Y) = lastPos Y := by
  obtain ⟨y, hy⟩ : ∃ y, Y.getLast? = some y :=
    Option.ne_none_iff_exists'.mp (by rwa [ne_eq, List.getLast?_eq_none_iff])
  unfold lastPos
  rw [List.getLast?_append, hy]
  rfl

theorem lastPos_drop {r : List (Position 2)} {n : ℕ} (hn : n < r.length) :
    lastPos (r.drop n) = lastPos r := by
  unfold lastPos
  rw [List.getLast?_drop, if_neg (by omega)]

theorem lastPos_cons' {x : Position 2} {r : List (Position 2)} (hr : r ≠ []) :
    lastPos (x :: r) = lastPos r := by
  rw [lastPos_cons hr, lastPos_eq hr]

/-! ### The spliced list -/

section SpliceList

variable {α : Type*} {r E : List α} {a a' : ℕ}

theorem splice_pairs (haa : a < a') (ha' : a' < r.length) {e : α × α}
    (he : e ∈ (r.take (a + 1) ++ (E ++ r.drop a')).zip (r.take (a + 1) ++ (E ++ r.drop a')).tail) :
    e ∈ r.zip r.tail ∨ e ∈ (r[a] :: (E ++ [r[a']])).zip (r[a] :: (E ++ [r[a']])).tail := by
  rcases pairs_append he with he | he | ⟨h1, h2, rfl⟩
  · exact Or.inl (pairs_take he)
  · rcases pairs_append he with he | he | ⟨h1', h2', rfl⟩
    · exact Or.inr (pairs_mem_cons (pairs_mem_append_left he))
    · exact Or.inl (pairs_drop he)
    · right
      refine pairs_mem_cons (Geometry.mem_zip_tail_iff.mpr ⟨E.length - 1, by simp; omega, ?_⟩)
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      simp only [List.getElem_drop, List.getElem_singleton]
      congr 2
  · right
    refine Geometry.mem_zip_tail_iff.mpr ⟨0, by simp, ?_⟩
    simp only [List.length_take, List.getElem_take, List.getElem_cons_zero,
      List.getElem_cons_succ]
    congr 1
    · congr 1; omega
    · rcases E with _ | ⟨x, E⟩
      · simp [List.getElem_drop]
      · rfl

theorem splice_nodup (haa : a < a') (hnd : r.Nodup) (hEnd : E.Nodup) (hEr : ∀ x ∈ E, x ∉ r) :
    (r.take (a + 1) ++ (E ++ r.drop a')).Nodup := by
  have hsplit : (r.take (a + 1)).Disjoint (r.drop a') := by
    have hnd' : (r.take (a + 1) ++ r.drop (a + 1)).Nodup := by
      rw [List.take_append_drop]; exact hnd
    have hd := List.disjoint_of_nodup_append hnd'
    intro x hx1 hx2
    apply hd hx1
    have : r.drop a' = (r.drop (a + 1)).drop (a' - (a + 1)) := by
      rw [List.drop_drop]; congr 1; omega
    rw [this] at hx2
    exact List.mem_of_mem_drop hx2
  rw [List.nodup_append, List.nodup_append]
  refine ⟨(List.take_sublist _ _).nodup hnd, ⟨hEnd, (List.drop_sublist _ _).nodup hnd, ?_⟩, ?_⟩
  · intro x hx y hy hxy; subst hxy; exact hEr x hx (List.mem_of_mem_drop hy)
  · intro x hx y hy hxy
    subst hxy
    rcases List.mem_append.mp hy with hy | hy
    · exact hEr x hy (List.mem_of_mem_take hx)
    · exact hsplit hx hy

theorem splice_take (haa : a < a') (ha' : a' < r.length) :
    (r.take (a + 1) ++ (E ++ r.drop a')).take (a + 1) = r.take (a + 1) := by
  rw [List.take_append_of_le_length (by simp; omega), List.take_take, Nat.min_self]

theorem splice_get (haa : a < a') (ha' : a' < r.length) :
    (r.take (a + 1) ++ (E ++ r.drop a'))[a + 1]? = some ((E ++ [r[a']])[0]'(by simp)) := by
  rw [List.getElem?_append_right (by simp <;> omega)]
  simp only [List.length_take, show min (a + 1) r.length = a + 1 by omega, Nat.sub_self]
  rcases E with _ | ⟨x, E⟩
  · simp [List.getElem?_drop, ha']
  · rfl

end SpliceList

theorem cutRoute_getElem (h : IsShield S P i j k) {g : ℕ} (hg : g < (cutRoute h).length) :
    (route h)[g]'(lt_of_lt_of_le hg (cutRoute_prefix h).length_le) = (cutRoute h)[g] :=
  prefix_getElem (cutRoute_prefix h) hg

theorem rW_vertexAt_route (h : IsShield S P i j k) {g : ℕ} (hg : g < (cutRoute h).length) :
    (rW h).vertexAt g = (route h)[g]'(lt_of_lt_of_le hg (cutRoute_prefix h).length_le) :=
  (rW_vertexAt h hg).trans (cutRoute_getElem h hg).symm

theorem qStar_getElem_succ (h : IsShield S P i j k) {g : ℕ} (hg : g < (route h).length) :
    (qStar h)[g + 1]? = some ((route h)[g]) := by
  rw [qStar_eq_cons h]; simp [hg]

theorem qStar_getElem_pred (h : IsShield S P i j k) {g : ℕ} (hg : g < (cutRoute h).length) :
    (qStar h)[g]? = some (rPred h g) := by
  rw [qStar_eq_cons h]
  unfold rPred
  split_ifs with h0
  · subst h0; simp
  · obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hl := (cutRoute_prefix h).length_le
    simp only [List.getElem?_cons_succ, Nat.add_sub_cancel]
    rw [rW_vertexAt_route h (by omega)]
    simp [show g' < (route h).length by omega]

theorem route_i_not_mem (h : IsShield S P i j k) : pathPos P i ∉ route h :=
  adm_i_not_mem (qStar_admissible h)

theorem route_nodup (h : IsShield S P i j k) : (route h).Nodup :=
  adm_tail_nodup (qStar_admissible h)

theorem take_route_first (h : IsShield S P i j k) (a : ℕ) {L : List (Position 2)}
    (hL : L.take (a + 1) = (route h).take (a + 1)) :
    (pathPos P i :: L).take 2 = [pathPos P i, pathPos P (i + 1)] := by
  obtain ⟨rest, hrest⟩ := route_head h
  have h1 : L.take 1 = [pathPos P (i + 1)] := by
    have := congrArg (List.take 1) hL
    rw [List.take_take, List.take_take, show min 1 (a + 1) = 1 by omega, hrest] at this
    simpa using this
  cases L with
  | nil => simp at h1
  | cons y L => simp at h1 ⊢; exact h1

/-- **The splice beats `q*`** (mrw. 1452–1530): keep `q*` through `r_a`, insert the fresh block
`E`, rejoin at `r_{a'}`.  With edge-aware inserted bonds and a `.positive` win of the first
inserted step at `r_a`, the spliced word is admissible and `succH`-above `q*`. -/
theorem splice_false (h : IsShield S P i j k) {a a' : ℕ} (haa : a < a')
    (ha : a < (cutRoute h).length) (ha' : a' < (route h).length) (E : List (Position 2))
    (hEnd : E.Nodup) (hEfresh : ∀ x ∈ E, x ∉ qStar h)
    (hEv : ∀ x ∈ E, GraphVertex P i j k x ∧ h.cut.ClosedRight (scale4Position x))
    (hins : ∀ e ∈ ((route h)[a]'(by omega) :: (E ++ [(route h)[a']])).zip
      ((route h)[a]'(by omega) :: (E ++ [(route h)[a']])).tail, InsBond h e.1 e.2)
    (hturn : TurnBeats .positive (rPred h a) ((route h)[a]'(by omega))
      ((route h)[a + 1]'(by omega)) ((E ++ [(route h)[a']])[0]'(by simp))) : False := by
  have hq := qStar_admissible h
  have hqe := qStar_eq_cons h
  have hnd := route_nodup h
  have hPi := route_i_not_mem h
  have hrl : a < (route h).length := by omega
  have hEr : ∀ x ∈ E, x ∉ route h := fun x hx hxr =>
    hEfresh x hx (by rw [hqe]; exact List.mem_cons_of_mem _ hxr)
  have hEi : ∀ x ∈ E, x ≠ pathPos P i := fun x hx hxi =>
    hEfresh x hx (by rw [hqe, hxi]; exact List.mem_cons_self)
  have hLnd := splice_nodup (r := route h) haa hnd hEnd hEr
  have hq'nd : (pathPos P i :: ((route h).take (a + 1) ++ (E ++ (route h).drop a'))).Nodup := by
    rw [List.nodup_cons]
    refine ⟨fun hm => ?_, hLnd⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact hPi (List.mem_of_mem_take hm)
    · rcases List.mem_append.mp hm with hm | hm
      · exact hEi _ hm rfl
      · exact hPi (List.mem_of_mem_drop hm)
  have hfirst := take_route_first h a (splice_take (E := E) haa ha')
  have hpair : ∀ e ∈ ((route h).take (a + 1) ++ (E ++ (route h).drop a')).zip
      ((route h).take (a + 1) ++ (E ++ (route h).drop a')).tail,
      e ∈ (qStar h).tail.zip (qStar h).tail.tail ∨ InsBond h e.1 e.2 := by
    intro e he
    rw [hqe, List.tail_cons]
    rcases splice_pairs haa ha' he with he | he
    · exact Or.inl he
    · exact Or.inr (hins e he)
  have hvert : ∀ x ∈ (route h).take (a + 1) ++ (E ++ (route h).drop a'),
      x ∈ (qStar h).tail ∨ (GraphVertex P i j k x ∧ h.cut.ClosedRight (scale4Position x)) := by
    intro x hx
    rw [hqe, List.tail_cons]
    rcases List.mem_append.mp hx with hx | hx
    · exact Or.inl (List.mem_of_mem_take hx)
    · rcases List.mem_append.mp hx with hx | hx
      · exact Or.inr (hEv x hx)
      · exact Or.inl (List.mem_of_mem_drop hx)
  have hlast : lastPos (pathPos P i :: ((route h).take (a + 1) ++ (E ++ (route h).drop a'))) =
      lastPos (qStar h) := by
    have hd : (route h).drop a' ≠ [] := by simp; omega
    have hne : route h ≠ [] := route_ne_nil h
    rw [hqe, lastPos_cons' (by simp; omega), lastPos_cons' hne, ← List.append_assoc,
      lastPos_append_ne hd, lastPos_drop ha']
  have hadm := admissible_of_pairs h hq hfirst hq'nd hvert hpair (Or.inl hlast)
  have hh : height (qStar h) =
      height (pathPos P i :: ((route h).take (a + 1) ++ (E ++ (route h).drop a'))) := by
    rw [height_eq_lastPos, height_eq_lastPos, hlast]
  have htake : (qStar h).take (a + 2) =
      (pathPos P i :: ((route h).take (a + 1) ++ (E ++ (route h).drop a'))).take (a + 2) := by
    rw [hqe, List.take_succ_cons, List.take_succ_cons, splice_take haa ha']
  have hbet := succH_of_turn hh (n := a + 2) (by omega) htake
    (by rw [show a + 2 - 2 = a by omega]; exact qStar_getElem_pred h ha)
    (by rw [show a + 2 - 1 = a + 1 by omega]; exact qStar_getElem_succ h hrl)
    (qStar_getElem_succ h (by omega))
    (by rw [List.getElem?_cons_succ]; exact splice_get haa ha') hturn
  exact not_better_than_qStar h hadm (fun e => succH_irrefl _ (e ▸ hbet)) hbet

/-- **A strictly higher stop beats `q*`**: keep `q*` through `r_a`, insert the fresh block `E`,
stop at a checked terminal strictly above the terminal height of `q*`. -/
theorem stop_false (h : IsShield S P i j k) {a : ℕ} (ha : a < (route h).length)
    (E : List (Position 2)) (hEnd : E.Nodup) (hEfresh : ∀ x ∈ E, x ∉ qStar h)
    (hEv : ∀ x ∈ E, GraphVertex P i j k x ∧ h.cut.ClosedRight (scale4Position x))
    (hins : ∀ e ∈ ((route h)[a] :: E).zip ((route h)[a] :: E).tail, InsBond h e.1 e.2)
    (hterm : TermOK h (pathPos P i :: ((route h).take (a + 1) ++ E)))
    (hhigh : height (qStar h) < height (pathPos P i :: ((route h).take (a + 1) ++ E))) :
    False := by
  have hq := qStar_admissible h
  have hqe := qStar_eq_cons h
  have hnd := route_nodup h
  have hPi := route_i_not_mem h
  have hEr : ∀ x ∈ E, x ∉ route h := fun x hx hxr =>
    hEfresh x hx (by rw [hqe]; exact List.mem_cons_of_mem _ hxr)
  have hEi : ∀ x ∈ E, x ≠ pathPos P i := fun x hx hxi =>
    hEfresh x hx (by rw [hqe, hxi]; exact List.mem_cons_self)
  have hq'nd : (pathPos P i :: ((route h).take (a + 1) ++ E)).Nodup := by
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨fun hm => ?_, (List.take_sublist _ _).nodup hnd, hEnd, ?_⟩
    · rcases List.mem_append.mp hm with hm | hm
      · exact hPi (List.mem_of_mem_take hm)
      · exact hEi _ hm rfl
    · intro x hx y hy hxy; subst hxy; exact hEr x hy (List.mem_of_mem_take hx)
  have hfirst := take_route_first h a (L := (route h).take (a + 1) ++ E)
    (by rw [List.take_append_of_le_length (by simp; omega), List.take_take, Nat.min_self])
  have hpair : ∀ e ∈ ((route h).take (a + 1) ++ E).zip ((route h).take (a + 1) ++ E).tail,
      e ∈ (qStar h).tail.zip (qStar h).tail.tail ∨ InsBond h e.1 e.2 := by
    intro e he
    rw [hqe, List.tail_cons]
    rcases pairs_append he with he | he | ⟨h1, h2, rfl⟩
    · exact Or.inl (pairs_take he)
    · exact Or.inr (hins _ (pairs_mem_cons he))
    · right
      apply hins
      refine Geometry.mem_zip_tail_iff.mpr ⟨0, by simp; omega, ?_⟩
      simp only [List.length_take, List.getElem_take, List.getElem_cons_zero,
        List.getElem_cons_succ]
      congr 2; omega
  have hvert : ∀ x ∈ (route h).take (a + 1) ++ E, x ∈ (qStar h).tail ∨
      (GraphVertex P i j k x ∧ h.cut.ClosedRight (scale4Position x)) := by
    intro x hx
    rw [hqe, List.tail_cons]
    rcases List.mem_append.mp hx with hx | hx
    · exact Or.inl (List.mem_of_mem_take hx)
    · exact Or.inr (hEv x hx)
  have hadm := admissible_of_pairs h hq hfirst hq'nd hvert hpair (Or.inr hterm)
  have hbet : succH (qStar h) (pathPos P i :: ((route h).take (a + 1) ++ E)) := Or.inl hhigh
  exact not_better_than_qStar h hadm (fun e => succH_irrefl _ (e ▸ hbet)) hbet

end Splice

end Route
end MRW20
end Tile
