/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MRW20.InitBridge
import Tile.MRW20.SideRegion

/-!
# MRW20 Lemma 3.1, the repaired conflict arm (errata S43)

The repaired public Lemma 3.1 is `PumpsWithVector ∨ ShieldConflictWitness` (S43: the printed
"moreover" clause fails on a pumpable fragile path).  `ShieldConflictWitness h` is a typed
continuation `Q` after `P_{0..i}` whose whole embedding lies in the workspace `C`, with
`P_{0..i} Q` seed-anchored and a tile of `Q` conflicting in type with a tile of `P_{i+1..k}`.

* F1, `shieldConflictWitness_of_routeConflict`: both arms of row 34's `RouteConflict` give the
  witness (`R ++ [z]` in `C`; `P_{i+1..j} ++ (R + w) ++ [z]`, the translated part in `D ⊆ C` by
  row 33).
* F2, `IsShield.shieldConflictWitness_of_take`: a witness for the prefix `P_{0..k+1}` is one for
  `P` (`IsShield.cut_take_eq`: same cut).

Draft: Pro the source analysis (elaboration repaired; statements kept).
-/

namespace Tile
namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths
open Route TwoWay

variable {Label : Type*} [DecidableEq Label]

/-! ## The repaired local witness -/

/-- A typed continuation after `P_{0..i}` whose complete micro-embedding is in the shield
workspace and which contains a tile-type conflict with `P_{i+1..k}`. -/
def ShieldConflictWitness
    {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k) : Prop :=
  ∃ Q : TypedWord 2 (GluePort Label),
    (∀ x, Route.EmbPt (TypedWord.positions Q) x → h.cut.ClosedRight x) ∧
    ∃ parent : Node 2 (GluePort Label),
      ∃ W : TypedPath 2 S.glue.interactionLaw,
        SeedAnchored S parent W ∧
        W.nodes = P.nodes.take (i + 1) ++ Q ∧
        ∃ z ∈ Q, ∃ r,
          i + 1 ≤ r ∧ r ≤ k ∧
          z.1 = pathPos P r ∧ z.2 ≠ (pathNode P r).2

/-- Forgetting the local geometric data gives the existing fragility predicate. -/
theorem ShieldConflictWitness.fragile
    {S : System 2 Label} (htemperature : S.TemperatureOne)
    {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}
    {h : IsShield S P i j k} (hw : ShieldConflictWitness h) :
    FragilePath S P := by
  rcases hw with
    ⟨Q, _hQ, parent, W, hW, hWnodes, z, hz, r, _hrlo, hrhi, hpos, htype⟩
  exact TwoWay.lastNode_fragile htemperature hW
    (by rw [hWnodes]; exact List.mem_append_right _ hz)
    (by have := h.lt_len; omega) hpos htype

/-! ## Generic list and embedding bridges -/

namespace Route

/-- `EmbPt` is monotone when its position word is enlarged by a suffix. -/
theorem EmbPt.mono_prefix {r s : List (Position 2)} (hrs : r <+: s)
    {x : Point} (hx : EmbPt r x) : EmbPt s x := by
  obtain ⟨tail, htail⟩ := hrs
  rw [← htail]
  rcases hx with ⟨y, hy, hxy⟩ | ⟨e, he, t, ht, hxy⟩
  · exact Or.inl ⟨y, List.mem_append_left _ hy, hxy⟩
  · right
    obtain ⟨n, hn, rfl⟩ := Geometry.mem_zip_tail_iff.mp he
    refine ⟨(r[n], r[n + 1]), ?_, t, ht, hxy⟩
    refine Geometry.mem_zip_tail_iff.mpr ⟨n, by simp only [List.length_append]; omega, ?_⟩
    rw [List.getElem_append_left (by omega), List.getElem_append_left hn]

/-- An embedded point of an append belongs to the left word, the right word, or the single
seam bond from the last left vertex to the first right vertex. -/
theorem EmbPt.append_cases {r s : List (Position 2)} {x : Point}
    (hx : EmbPt (r ++ s) x) :
    EmbPt r x ∨ EmbPt s x ∨
      ∃ (hr : r ≠ []) (hs : s ≠ []) (t : ℕ),
        t ≤ 4 ∧ x = segPt (r.getLast hr) (s.head hs) t := by
  rcases hx with ⟨y, hy, hxy⟩ | ⟨e, he, t, ht, hxy⟩
  · rcases List.mem_append.mp hy with hy | hy
    · exact Or.inl (Or.inl ⟨y, hy, hxy⟩)
    · exact Or.inr (Or.inl (Or.inl ⟨y, hy, hxy⟩))
  · obtain ⟨n, hn, rfl⟩ := Geometry.mem_zip_tail_iff.mp he
    by_cases hleft : n + 1 < r.length
    · left
      right
      refine ⟨(r[n], r[n + 1]), Geometry.mem_zip_tail_iff.mpr ⟨n, hleft, rfl⟩,
        t, ht, ?_⟩
      rw [List.getElem_append_left (by omega), List.getElem_append_left hleft] at hxy
      exact hxy
    by_cases hseam : n + 1 = r.length
    · have hr : r ≠ [] := by
        intro hr
        simp [hr] at hseam
      have hs : s ≠ [] := by
        intro hs
        simp [hs, hseam] at hn
      right
      right
      refine ⟨hr, hs, t, ht, ?_⟩
      rw [List.getElem_append_left (by omega),
        List.getElem_append_right (by omega)] at hxy
      obtain rfl : n = r.length - 1 := by omega
      have h0 : r.length - 1 + 1 - r.length = 0 := by omega
      simp only [h0] at hxy
      rw [List.getLast_eq_getElem, List.head_eq_getElem]
      exact hxy
    · have hright : r.length ≤ n := by omega
      have hsn : n - r.length + 1 < s.length := by
        simp only [List.length_append] at hn
        omega
      right
      left
      right
      refine ⟨(s[n - r.length], s[n - r.length + 1]),
        Geometry.mem_zip_tail_iff.mpr ⟨n - r.length, hsn, rfl⟩,
        t, ht, ?_⟩
      rw [List.getElem_append_right hright,
        List.getElem_append_right (by omega)] at hxy
      simpa [show n + 1 - r.length = n - r.length + 1 by omega] using hxy

/-- Every embedded point of the normalized route is a point of the admissible route curve. -/
theorem embPt_cutRoute_routeCurve
    {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k) {x : Point}
    (hx : EmbPt (cutRoute h) x) : RouteCurve P i k (qStar h) x := by
  have hx' : EmbPt (route h) x := EmbPt.mono_prefix (cutRoute_prefix h) hx
  rcases hx' with ⟨y, hy, hxy⟩ | ⟨e, he, t, ht, hxy⟩
  · exact Or.inr (Or.inl ⟨y, by simpa [route] using hy, hxy⟩)
  · exact Or.inr (Or.inr (Or.inl
      ⟨e, by simpa [route] using he, t, ht, hxy⟩))

/-- The complete embedded normalized route lies in the shield workspace. -/
theorem embPt_cutRoute_closedRight
    {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k) {x : Point}
    (hx : EmbPt (cutRoute h) x) : h.cut.ClosedRight x :=
  (qStar_admissible h).curve x (embPt_cutRoute_routeCurve h hx)

end Route

/-- Heads agree for two nonempty lists when the first is a prefix of the second. -/
theorem head_eq_head_of_prefix_ne_nil {α : Type*} {r s : List α}
    (hr : r ≠ []) (hs : s ≠ []) (hpre : r <+: s) :
    r.head hr = s.head hs := by
  obtain ⟨tail, htail⟩ := hpre
  cases r with
  | nil => exact absurd rfl hr
  | cons x xs =>
      subst htail
      rfl

/-- The head of a nonempty prefix of `a :: rest` is `a`. -/
theorem head_of_prefix_cons {α : Type*} {r rest : List α} {a : α} (hr : r ≠ [])
    (hpre : r <+: a :: rest) : r.head hr = a := by
  obtain ⟨tail, htail⟩ := hpre
  cases r with
  | nil => exact absurd rfl hr
  | cons x xs =>
      simp only [List.cons_append, List.cons.injEq] at htail
      exact htail.1

@[simp] theorem typedWord_positions_append
    {d : ℕ} {PortState : Type*}
    (A B : TypedWord d PortState) :
    TypedWord.positions (A ++ B) = TypedWord.positions A ++ TypedWord.positions B := by
  simp [TypedWord.positions]

@[simp] theorem typedWord_positions_singleton
    {d : ℕ} {PortState : Type*} (z : Node d PortState) :
    TypedWord.positions [z] = [z.1] := rfl

@[simp] theorem typedWord_positions_translate
    {d : ℕ} {PortState : Type*} (v : Position d)
    (R : TypedWord d PortState) :
    TypedWord.positions (TypedWord.translate v R) =
      (TypedWord.positions R).map (Position.translate v) := by
  simp [TypedWord.positions, TypedWord.translate, List.map_map, Function.comp_def]

/-- Mapping the back-shifted row-34 prefix by `fwdShift` gives the actual translated prefix,
including the final conflicting vertex. -/
theorem translated_tail_prefix
    {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k)
    {R : TypedWord 2 (GluePort Label)} {z : Node 2 (GluePort Label)}
    (hpre : TypedWord.positions R ++
      [Position.translate (backShift P i j) z.1] <+: Route.cutRoute h) :
    TypedWord.positions
        (TypedWord.translate (fwdShift P i j) R ++ [z])
      <+: Route.translatedRoute P i j (Route.cutRoute h) := by
  obtain ⟨rest, hrest⟩ := hpre
  refine ⟨rest.map (Position.translate (fwdShift P i j)), ?_⟩
  rw [typedWord_positions_append, typedWord_positions_translate,
    typedWord_positions_singleton, Route.translatedRoute,
    ← hrest, List.map_append, List.map_append, List.map_singleton,
    Route.fwd_back]

/-! ## The fixed source block in the j-side conflict arm -/

/-- The typed word `P_{i+1}, …, P_j`. -/
def shieldMiddle
    {law : Model.InteractionLaw (GluePort Label)}
    (P : TypedPath 2 law) (i j : ℕ) : TypedWord 2 (GluePort Label) :=
  (P.nodes.drop (i + 1)).take (j - i)

theorem shieldMiddle_length
    {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k) :
    (shieldMiddle P i j).length = j - i := by
  unfold shieldMiddle
  simp only [List.length_take, List.length_drop]
  have := h.lt_len
  have := h.lt_ij
  have := h.le_jk
  omega

theorem shieldMiddle_positions_length
    {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k) :
    (TypedWord.positions (shieldMiddle P i j)).length = j - i := by
  rw [TypedWord.positions, List.length_map, shieldMiddle_length h]

theorem shieldMiddle_positions_getElem
    {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k) {n : ℕ}
    (hn : n < (TypedWord.positions (shieldMiddle P i j)).length) :
    (TypedWord.positions (shieldMiddle P i j))[n] = pathPos P (i + 1 + n) := by
  have hn' : n < j - i := by
    rwa [shieldMiddle_positions_length h] at hn
  have hk := h.lt_len
  have hjk := h.le_jk
  have key : ∀ (L : List (Position 2)),
      L = ((P.nodes.drop (i + 1)).take (j - i)).map Prod.fst → ∀ hL : n < L.length,
        L[n] = pathPos P (i + 1 + n) := by
    rintro L rfl hL
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop]
    rw [pathPos_eq_getElem P (by omega)]
  exact key _ rfl hn

/-- The position word of `P_{i+1..j}` is nonempty. -/
theorem shieldMiddle_positions_ne_nil
    {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k) :
    TypedWord.positions (shieldMiddle P i j) ≠ [] := by
  have := h.lt_ij
  rw [List.ne_nil_iff_length_pos, shieldMiddle_positions_length h]
  omega

/-- The final position of `P_{i+1..j}` is `P_j`. -/
theorem shieldMiddle_positions_last
    {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k) :
    (TypedWord.positions (shieldMiddle P i j)).getLast
      (shieldMiddle_positions_ne_nil h) = pathPos P j := by
  have := h.lt_ij
  rw [List.getLast_eq_getElem, shieldMiddle_positions_getElem h]
  congr 1
  rw [shieldMiddle_positions_length h]
  omega

/-- The original prefix through `j` factors through the prefix through `i` and the middle word. -/
theorem IsShield.prefix_middle_nodes
    {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k) :
    P.nodes.take (i + 1) ++ shieldMiddle P i j = P.nodes.take (j + 1) := by
  have := h.lt_ij
  unfold shieldMiddle
  rw [← List.take_add]
  congr 1
  omega

/-- Every micro point of the fixed source block is on the shield cut.  The strict hypothesis
`j < k` is exactly what makes the whole seam bond `P_j P_{j+1}` part of the cut rather than
only its first half. -/
theorem IsShield.embPt_shieldMiddle_closedRight
    {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k) (hjk : j < k)
    {x : Point} (hx : Route.EmbPt (TypedWord.positions (shieldMiddle P i j)) x) :
    h.cut.ClosedRight x := by
  have hk := h.lt_len
  have hij := h.lt_ij
  have hlen := shieldMiddle_positions_length h
  rcases hx with ⟨y, hy, hxy⟩ | ⟨e, he, t, ht, hxy⟩
  · obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hy
    rw [shieldMiddle_positions_getElem h hn, ← embPt_tile P (by omega)] at hxy
    rw [hxy]
    exact Or.inl (h.onCut_embPt (by omega) (by omega))
  · obtain ⟨n, hn, rfl⟩ := Geometry.mem_zip_tail_iff.mp he
    dsimp only at hxy
    rw [shieldMiddle_positions_getElem h (by omega),
      shieldMiddle_positions_getElem h hn, show i + 1 + (n + 1) = i + 1 + n + 1 by omega,
      ← embPt_bond P (by omega) ht] at hxy
    rw [hxy]
    exact Or.inl (h.onCut_embPt (by omega) (by omega))

/-- The translated conflict tail is nonempty because it ends in the appended conflicting node. -/
theorem translated_tail_positions_ne_nil
    {law : Model.InteractionLaw (GluePort Label)}
    (P : TypedPath 2 law) (i j : ℕ)
    (R : TypedWord 2 (GluePort Label)) (z : Node 2 (GluePort Label)) :
    TypedWord.positions
      (TypedWord.translate (fwdShift P i j) R ++ [z]) ≠ [] := by
  simp

/-- The first position of the translated conflict tail is `P_{j+1}`. -/
theorem translated_tail_positions_head
    {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k)
    {R : TypedWord 2 (GluePort Label)} {z : Node 2 (GluePort Label)}
    (hpre : TypedWord.positions R ++
      [Position.translate (backShift P i j) z.1] <+: Route.cutRoute h) :
    (TypedWord.positions
      (TypedWord.translate (fwdShift P i j) R ++ [z])).head
        (translated_tail_positions_ne_nil P i j R z) = pathPos P (j + 1) := by
  have htail := translated_tail_prefix h hpre
  obtain ⟨rest, hroute⟩ := Route.fwd_head h
  rw [hroute] at htail
  exact head_of_prefix_cons _ htail

/-! ## F1: row-34 conflict -> repaired witness -/

/-- Both arms of the repaired row-34 conflict produce the branch-sensitive workspace witness.
The theorem is scoped to `j < k`, the only branch in which row 34 is called by the final
Shield-Lemma assembly. -/
theorem shieldConflictWitness_of_routeConflict
    {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k) (hjk : j < k)
    (h33 : Route.TranslatedRouteInD h)
    {parent : Node 2 (GluePort Label)}
    {R : TypedWord 2 (GluePort Label)}
    (hc : TwoWay.RouteConflict h parent R) : ShieldConflictWitness h := by
  have hk := h.lt_len
  have hij := h.lt_ij
  rcases hc with
    ⟨z, W, hW, hWnodes, hpre, _hzC, a, haLo, haHi, hpos, htype⟩ |
    ⟨z, W, hW, hWnodes, hpre, _hzD, b, hbLo, hbHi, hpos, htype⟩
  · refine ⟨R ++ [z], ?_, parent, W, hW, ?_, z, by simp, a,
      haLo, haHi, hpos, htype⟩
    · intro x hx
      have hword : TypedWord.positions (R ++ [z]) <+: Route.cutRoute h := by
        simpa using hpre
      exact Route.embPt_cutRoute_closedRight h
        (Route.EmbPt.mono_prefix hword hx)
    · simpa [List.append_assoc] using hWnodes
  · let M : TypedWord 2 (GluePort Label) := shieldMiddle P i j
    let T : TypedWord 2 (GluePort Label) :=
      TypedWord.translate (fwdShift P i j) R ++ [z]
    have htail : TypedWord.positions T <+:
        Route.translatedRoute P i j (Route.cutRoute h) := by
      dsimp only [T]
      exact translated_tail_prefix h hpre
    have hMne : TypedWord.positions M ≠ [] := by
      dsimp only [M]
      exact shieldMiddle_positions_ne_nil h
    have hTne : TypedWord.positions T ≠ [] := by
      dsimp only [T]
      exact translated_tail_positions_ne_nil P i j R z
    have hMlast : (TypedWord.positions M).getLast hMne = pathPos P j := by
      dsimp only [M]
      exact shieldMiddle_positions_last h
    have hThead : (TypedWord.positions T).head hTne = pathPos P (j + 1) := by
      dsimp only [T]
      exact translated_tail_positions_head h hpre
    refine ⟨M ++ T, ?_, parent, W, hW, ?_, z, ?_, b,
      by omega, hbHi, hpos, htype⟩
    · intro x hx
      rw [typedWord_positions_append] at hx
      rcases Route.EmbPt.append_cases hx with hM | hT |
          ⟨hMne', hTne', t, ht, hseam⟩
      · dsimp only [M] at hM
        exact h.embPt_shieldMiddle_closedRight hjk hM
      · exact h.regionD_subset (h33.pts x
          (Route.EmbPt.mono_prefix htail hT))
      · have hlast : (TypedWord.positions M).getLast hMne' = pathPos P j := by
          simpa using hMlast
        have hhead : (TypedWord.positions T).head hTne' = pathPos P (j + 1) := by
          simpa using hThead
        rw [hlast, hhead, ← embPt_bond P (by omega) ht] at hseam
        rw [hseam]
        exact Or.inl (h.onCut_embPt (by omega) (by omega))
    · calc
        W.nodes = P.nodes.take (j + 1) ++
            TypedWord.translate (fwdShift P i j) R ++ [z] := hWnodes
        _ = P.nodes.take (j + 1) ++ T := by
          dsimp only [T]
          simp only [List.append_assoc]
        _ = (P.nodes.take (i + 1) ++ M) ++ T := by
          rw [show P.nodes.take (i + 1) ++ M = P.nodes.take (j + 1) by
            dsimp only [M]
            exact h.prefix_middle_nodes]
        _ = P.nodes.take (i + 1) ++ (M ++ T) := by
          simp only [List.append_assoc]
    · dsimp only [M, T]
      simp

/-! ## F2: the shield cut and witness survive prefix truncation -/

/-- The canonical micro-walk of the prefix and of the path agree through the midpoint of
glue `k`. -/
theorem IsShield.microWalk_take_pt_eq
    {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k) {t : ℕ} (ht : t ≤ 4 * k + 2) :
    MicroPath.pt (microWalk (positionPath (P.take (k + 2) (by have := h.lt_len; omega)))) t =
      MicroPath.pt (microWalk (positionPath P)) t := by
  have hk := h.lt_len
  have hQlen : (P.take (k + 2) (by omega)).nodes.length = k + 2 := by simp; omega
  have hsplit : t = 4 * (t / 4) + t % 4 := (Nat.div_add_mod t 4).symm
  rw [hsplit,
    microWalk_glue (positionPath (P.take (k + 2) (by omega)))
      (by rw [positionPath_length, hQlen]; omega) (by omega),
    microWalk_glue (positionPath P) (by rw [positionPath_length]; omega) (by omega),
    positionPath_vertexAt (P.take (k + 2) (by omega)) (by rw [hQlen]; omega),
    positionPath_vertexAt (P.take (k + 2) (by omega)) (by rw [hQlen]; omega),
    positionPath_vertexAt P (by omega), positionPath_vertexAt P (by omega),
    pathPos_take P _ (by omega) (by omega), pathPos_take P _ (by omega) (by omega)]

private theorem twoEndedCut_ext {A B : TwoEndedCut} (h1 : A.core = B.core) (h2 : A.d0 = B.d0)
    (h3 : A.d1 = B.d1) : A = B := by
  cases A; cases B
  simp only at h1 h2 h3
  subst h1 h2 h3
  rfl

private theorem latticePath_ext {A B : LatticePath 2} (h : A.vertices = B.vertices) : A = B := by
  cases A; cases B
  simp only at h
  subst h
  rfl

/-- **The shield cut is unchanged by the prefix reduction** (row 17): the core of the cut of
`P_{0..k+1}` is the micro walk between the midpoints of glues `i` and `k`, which only reads
`P_{i..k+1}`. -/
theorem IsShield.cut_take_eq
    {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k) : (h.take).cut = h.cut := by
  have hk := h.lt_len
  have hik := h.lt_ik
  refine twoEndedCut_ext (latticePath_ext ?_) rfl rfl
  have hA := (h.take).cut.core.length_eq
  have hB := h.cut.core.length_eq
  have hmA : (h.take).cut.core.len = 4 * (k - i) := (h.take).cut_m
  have hmB : h.cut.core.len = 4 * (k - i) := h.cut_m
  apply List.ext_getElem (by omega)
  intro n h1 h2
  apply Point.ofPosition_injective
  rw [← (h.take).cut.core.vertexAt_eq h1, ← h.cut.core.vertexAt_eq h2]
  change MicroPath.pt (glueCore (positionPath (P.take (k + 2) (by omega)))
      (h.take).lt_ik.le (h.take).len_pos) n =
    MicroPath.pt (glueCore (positionPath P) h.lt_ik.le h.len_pos) n
  rw [glueCore_pt _ _ _ (by omega), glueCore_pt _ _ _ (by omega)]
  exact h.microWalk_take_pt_eq (by omega)

/-- Taking the prefix through `k+1` and then taking the prefix through `i` gives the original
prefix through `i`. -/
theorem IsShield.take_take_nodes
    {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k) :
    (P.take (k + 2) (by omega)).nodes.take (i + 1) =
      P.nodes.take (i + 1) := by
  have := h.lt_ik
  simp only [TypedPath.take_nodes, List.take_take]
  congr 1
  omega

/-- F2: a local witness for the prefix `P_{0..k+1}` is the same local witness for `P`. -/
theorem IsShield.shieldConflictWitness_of_take
    {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw}
    {i j k : ℕ} (h : IsShield S P i j k)
    (hw : ShieldConflictWitness (h.take)) : ShieldConflictWitness h := by
  rcases hw with
    ⟨Q, hQ, parent, W, hW, hWnodes, z, hz, r,
      hrLo, hrHi, hpos, htype⟩
  refine ⟨Q, ?_, parent, W, hW, ?_, z, hz, r,
    hrLo, hrHi, ?_, ?_⟩
  · intro x hx
    rw [← h.cut_take_eq]
    exact hQ x hx
  · calc
      W.nodes = (P.take (k + 2) (by omega)).nodes.take (i + 1) ++ Q := hWnodes
      _ = P.nodes.take (i + 1) ++ Q := by rw [h.take_take_nodes]
  · rw [pathPos_take P (by omega) (by omega)
      (by have := h.lt_len; omega)] at hpos
    exact hpos
  · rw [pathNode_take P (by omega) (by omega)
      (by have := h.lt_len; omega)] at htype
    exact htype

end MRW20
end Tile
