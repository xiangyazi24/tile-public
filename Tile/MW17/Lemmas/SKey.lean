/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.SPrep
import Tile.MW17.Lemmas.GrowsProduced
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# F16: key order and splices into `Live(α)` (ANSWER-d8 §6, §7; S8, S12 of §18.2)

* `lex_irrefl`, `lex_asymm`, `lex_of_diff`: the lexicographic order of keys (larger entry
  earlier) is a strict order, and a first strict difference decides it;
* `not_live`: a live path is never strictly earlier in key order than the first live path `L`;
* `keyBefore_of_profile`: if `L ∈ [P]_t` and `Q` agrees with `P` on `y_1, …, y_{r-1}` (and on `ε`
  when `r ≥ 2`) and has `y_r(Q) > y_r(P)`, `r ≤ t ≤ w`, then `Q` is earlier than `L`;
* `le_yOn`, `lt_yOn`: lower bounds for `y` from lower bounds of all glues on a line;
* prefixes of grown paths grow (`grows_prefix`);
* `splice_live`: `F[0..v] Y[b+1..] ∈ Live(α)` when `asm(F) ⊆ α`, `Y ∈ Live(α)` (S8);
* `tile_eq_of_pos`, `tile_eq_replay`: a path compatible with an assembly holds its tiles.
-/

namespace MW17.SKey

open Tile Tile.ATAM Tile.ATAM.Paths Tile.Geometry MW17 MW17.Profile

variable {Label : Type*} [DecidableEq Label]

/-! ## Lexicographic order -/

theorem lex_irrefl : ∀ l : List (WithTop ℤ), ¬ List.Lex (fun a b : WithTop ℤ => b < a) l l
  | [], h => by cases h
  | a :: l, h => by
    cases h with
    | cons h => exact lex_irrefl l h
    | rel h => exact lt_irrefl a h

theorem lex_asymm : ∀ l₁ l₂ : List (WithTop ℤ),
    List.Lex (fun a b : WithTop ℤ => b < a) l₁ l₂ →
      List.Lex (fun a b : WithTop ℤ => b < a) l₂ l₁ → False
  | [], _, h, h' => by cases h'
  | _ :: _, [], h, _ => by cases h
  | a :: l₁, b :: l₂, h, h' => by
    cases h with
    | cons h =>
      cases h' with
      | cons h' => exact lex_asymm _ _ h h'
      | rel h' => exact lt_irrefl _ h'
    | rel h =>
      cases h' with
      | cons h' => exact lt_irrefl _ h
      | rel h' => exact lt_asymm h h'

theorem lex_of_diff {β : Type*} {r : β → β → Prop} : ∀ (l₁ l₂ : List β) (i : ℕ),
    (∀ j < i, l₁[j]? = l₂[j]?) → ∀ a b, l₁[i]? = some a → l₂[i]? = some b → r a b →
      List.Lex r l₁ l₂
  | [], _, _, _, _, _, ha, _, _ => by simp at ha
  | _ :: _, [], _, _, _, _, _, hb, _ => by simp at hb
  | x :: l₁, y :: l₂, 0, _, a, b, ha, hb, hr => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb
    subst ha hb
    exact List.Lex.rel hr
  | x :: l₁, y :: l₂, i + 1, h, a, b, ha, hb, hr => by
    have hxy : x = y := by simpa using h 0 (by omega)
    subst hxy
    exact List.Lex.cons (lex_of_diff l₁ l₂ i (fun j hj => by simpa using h (j + 1) (by omega))
      a b (by simpa using ha) (by simpa using hb) hr)

/-! ## Key entries -/

omit [DecidableEq Label] in
theorem key_get0 (x2 : ℤ) (w : ℕ) (P : List (PTile Label)) :
    (key x2 w P)[0]? = some (y x2 P 1) := by
  simp [key]

omit [DecidableEq Label] in
theorem key_get1 (x2 : ℤ) (w : ℕ) (P : List (PTile Label)) :
    (key x2 w P)[1]? = some (code (eps x2 P)) := by
  simp [key]

omit [DecidableEq Label] in
theorem key_get (x2 : ℤ) {w r : ℕ} (P : List (PTile Label)) (hr2 : 2 ≤ r) (hrw : r ≤ w) :
    (key x2 w P)[r]? = some (y x2 P r) := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 2 := ⟨r - 2, by omega⟩
  simp [key, List.getElem?_range (show q < w - 1 by omega)]

/-- A live path is never strictly earlier than the first live path. -/
theorem not_live {S : System 2 Label} {m : ℕ+} {x2 : ℤ} {w : ℕ}
    {tie : List (PTile Label) → List (PTile Label) → Prop} {α : RawAssembly 2 (GluePort Label)}
    {L Q : List (PTile Label)} (hL : MinDepth.IsFirst x2 w tie (MinDepth.Live S m α) L)
    (hQ : Q ∈ MinDepth.Live S m α) (hb : KeyBefore x2 w Q L) : False := by
  by_cases hQL : Q = L
  · subst hQL; exact lex_irrefl _ hb
  · rcases hL.2 Q hQ hQL with h | ⟨h, -⟩
    · exact lex_asymm _ _ h hb
    · unfold KeyBefore at hb; rw [h] at hb; exact lex_irrefl _ hb

omit [DecidableEq Label] in
/-- **First strict profile entry.** -/
theorem keyBefore_of_profile {x2 : ℤ} {w t : ℕ} {P L Q : List (PTile Label)} (htw : t ≤ w)
    (hLP : InClass x2 P t L) {r : ℕ} (hr1 : 1 ≤ r) (hrt : r ≤ t)
    (heq : ∀ s, 1 ≤ s → s < r → y x2 Q s = y x2 P s) (heps : 2 ≤ r → eps x2 Q = eps x2 P)
    (hlt : y x2 P r < y x2 Q r) : KeyBefore x2 w Q L := by
  unfold KeyBefore
  have hL : ∀ s, 1 ≤ s → s ≤ t → y x2 L s = y x2 P s := hLP.2
  by_cases hr : r = 1
  · subst hr
    refine lex_of_diff _ _ 0 (fun j hj => absurd hj (by omega)) _ _ (key_get0 x2 w Q)
      (key_get0 x2 w L) ?_
    show y x2 L 1 < y x2 Q 1
    rw [hL 1 le_rfl hrt]; exact hlt
  · refine lex_of_diff _ _ r ?_ _ _ (key_get x2 Q (by omega) (by omega))
      (key_get x2 L (by omega) (by omega)) ?_
    · intro j hj
      rcases j with _ | _ | j
      · rw [key_get0, key_get0, heq 1 le_rfl (by omega), hL 1 le_rfl (by omega)]
      · rw [key_get1, key_get1, heps (by omega), hLP.1]
      · rw [key_get x2 Q (by omega) (by omega), key_get x2 L (by omega) (by omega),
          heq (j + 2) (by omega) hj, hL (j + 2) (by omega) (by omega)]
    · show y x2 L r < y x2 Q r
      rw [hL r hr1 hrt]; exact hlt

/-! ## Bounds for `y` -/

omit [DecidableEq Label] in
theorem le_yOn {P : List (PTile Label)} {X c : ℤ}
    (h : ∀ j, j + 1 < P.length → mid2 P j 0 = X → c ≤ mid2 P j 1) :
    ((c : ℤ) : WithTop ℤ) ≤ yOn P X := by
  by_cases hex : ∃ i, VisibleGlueOn P X i
  · obtain ⟨i, hi⟩ := hex
    rw [yOn_eq hi]; exact WithTop.coe_le_coe.2 (h i hi.1 hi.2.1)
  · rw [yOn_eq_top hex]; exact le_top

omit [DecidableEq Label] in
theorem lt_yOn {P : List (PTile Label)} {X c : ℤ}
    (h : ∀ j, j + 1 < P.length → mid2 P j 0 = X → c < mid2 P j 1) :
    ((c : ℤ) : WithTop ℤ) < yOn P X := by
  by_cases hex : ∃ i, VisibleGlueOn P X i
  · obtain ⟨i, hi⟩ := hex
    rw [yOn_eq hi]; exact WithTop.coe_lt_coe.2 (h i hi.1 hi.2.1)
  · rw [yOn_eq_top hex]; exact WithTop.coe_lt_top c

/-! ## Prefixes -/

omit [DecidableEq Label] in
theorem tl_prefix {F T : List (PTile Label)} {i : ℕ} (hi : i < F.length) :
    tl (F ++ T) i = tl F i := by
  unfold tl
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hi,
    List.getElem_append_left hi]

omit [DecidableEq Label] in
theorem ps_prefix {F T : List (PTile Label)} {i : ℕ} (hi : i < F.length) :
    ps (F ++ T) i = ps F i := by
  unfold ps; rw [tl_prefix hi]

omit [DecidableEq Label] in
theorem mid2_prefix {F T : List (PTile Label)} {i : ℕ} (hi : i + 1 < F.length) :
    mid2 (F ++ T) i = mid2 F i := by
  unfold mid2; rw [ps_prefix (by omega), ps_prefix hi]

theorem isPath_prefix {S : System 2 Label} {F T : List (PTile Label)} (hE : IsPath S (F ++ T)) :
    IsPath S F := by
  refine ⟨fun i hi => ?_, fun i j hi hj h => ?_⟩
  · have := hE.1 i (by simp; omega)
    rwa [tl_prefix (by omega), tl_prefix hi] at this
  · apply hE.2 i j (by simp; omega) (by simp; omega)
    rwa [ps_prefix hi, ps_prefix hj]

theorem grows_prefix {S : System 2 Label} {α : S.State} {F E : List (PTile Label)}
    (hE : GrowsFrom S α E) (hFE : F <+: E) (hF : F ≠ []) : GrowsFrom S α F := by
  obtain ⟨T, rfl⟩ := hFE
  obtain ⟨hp, -, hvac, ⟨q, t', hq, hint⟩, hts⟩ := hE
  refine ⟨isPath_prefix hp, hF, fun a ha => hvac a (List.mem_append_left _ ha),
    ⟨q, t', hq, ?_⟩, fun a ha => hts a (List.mem_append_left _ ha)⟩
  rwa [tl_prefix (List.length_pos_of_ne_nil hF)] at hint

omit [DecidableEq Label] in
theorem low_prefix {m : ℕ+} {F E : List (PTile Label)} (hE : NowhereHSuccessful m E)
    (hFE : F <+: E) : NowhereHSuccessful m F :=
  fun a ha => hE a (hFE.subset ha)

/-! ## Splices into `Live(α)` -/

omit [DecidableEq Label] in
/-- A path with no conflict with `α` holds the tiles of `α` at its cells. -/
theorem tile_eq_of_pos {α : RawAssembly 2 (GluePort Label)} {Y : List (PTile Label)}
    (hY : ¬ ConflictsWith Y α) {b : ℕ} (hb : b < Y.length) {a : PTile Label}
    (ha : α a.1 = some a.2) (hpos : ps Y b = a.1) : tl Y b = a := by
  by_contra hne
  apply hY
  refine ⟨tl Y b, SP.tl_mem hb, a.2, ?_, fun h => hne (Prod.ext hpos h.symm)⟩
  show α (ps Y b) = _
  rw [hpos]; exact ha

theorem splice_live {S : System 2 Label} {m : ℕ+} {α : RawAssembly 2 (GluePort Label)}
    {F Y : List (PTile Label)} {v b : ℕ}
    (hF : GrowsFrom S S.seedState F) (hlow : NowhereHSuccessful m F)
    (hFα : ∀ a ∈ F, α a.1 = some a.2) (hY : Y ∈ MinDepth.Live S m α) (hv : v < F.length)
    (hb : b < Y.length) (hpos : ps Y b = ps F v)
    (hdisj : ∀ y a, b < y → y < Y.length → a ≤ v → ps Y y ≠ ps F a) :
    F.take (v + 1) ++ Y.drop (b + 1) ∈ MinDepth.Live S m α := by
  have heq : tl Y b = tl F v := tile_eq_of_pos hY.2 hb (hFα _ (SP.tl_mem hv)) hpos
  refine ⟨SP.sp_mem_PU hF hlow hY.1 hv hb heq hdisj, ?_⟩
  rintro ⟨a, ha, t, hat, hne⟩
  rcases List.mem_append.1 ha with h | h
  · rw [hFα a (List.mem_of_mem_take h)] at hat
    exact hne (Option.some.inj hat).symm
  · exact hY.2 ⟨a, List.mem_of_mem_drop h, t, hat, hne⟩

/-- The replayed assembly holds the tiles of the replayed prefix. -/
theorem replayAsm_of_lt {S : System 2 Label} {α : RawAssembly 2 (GluePort Label)}
    {E : List (PTile Label)} (hE : IsPath S E) {r : ℕ} (hr : r < (replayed α E).length) :
    replayAsm α E (ps E r) = some (tl E r).2 := by
  obtain ⟨T, hT⟩ := replayed_prefix α E
  have htl : tl E r = tl (replayed α E) r :=
    calc tl E r = tl (replayed α E ++ T) r := by rw [hT]
      _ = tl (replayed α E) r := tl_prefix hr
  have hmem : tl E r ∈ replayed α E := by rw [htl]; exact SP.tl_mem hr
  have hps : ps E r = (tl E r).1 := rfl
  unfold replayAsm
  rcases hα : α (ps E r) with _ | x
  · simp only
    rw [hps]
    have hFp : IsPath S (replayed α E) := by
      have hE' : IsPath S (replayed α E ++ T) := by rw [hT]; exact hE
      exact isPath_prefix hE'
    exact TypedWord.asm_of_mem (GrowsProduced.nodup_positions hFp) hmem
  · simp only
    rcases replayed_agree α E _ hmem with h | h
    · rw [← hps, hα] at h; cases h
    · rw [← hps, hα] at h; exact h

theorem tile_eq_replay {S : System 2 Label} {α : RawAssembly 2 (GluePort Label)}
    {E Y : List (PTile Label)} (hE : IsPath S E) (hY : ¬ ConflictsWith Y (replayAsm α E))
    {r j : ℕ} (hr : r < (replayed α E).length) (hj : j < Y.length) (hpos : ps Y j = ps E r) :
    tl Y j = tl E r :=
  tile_eq_of_pos hY hj (replayAsm_of_lt hE hr) hpos

/-! ## `y` and lowest glues -/

omit [DecidableEq Label] in
theorem yOn_le_glue {P : List (PTile Label)} {X : ℤ} {j : ℕ} (hj : j + 1 < P.length)
    (hjX : mid2 P j 0 = X) : yOn P X ≤ ((mid2 P j 1 : ℤ) : WithTop ℤ) := by
  obtain ⟨g, hg⟩ := ClaimU.exists_visibleGlueOn hj hjX
  rw [yOn_eq hg]
  exact WithTop.coe_le_coe.2 (SPrep.lowest_le hg hj hjX)

omit [DecidableEq Label] in
theorem glueOn_of_yOn {P : List (PTile Label)} {X : ℤ} {g : ℕ} (hg : g + 1 < P.length)
    (hgX : mid2 P g 0 = X) (hy : yOn P X = ((mid2 P g 1 : ℤ) : WithTop ℤ)) :
    VisibleGlueOn P X g := by
  refine ⟨hg, hgX, fun j hj _ hjX hlt => ?_⟩
  have h1 := yOn_le_glue hj hjX
  rw [hy] at h1
  exact absurd (WithTop.coe_le_coe.1 h1) (not_le.2 hlt)

omit [DecidableEq Label] in
theorem depth_pos {x2 X : ℤ} {e : Side} (hb : 0 < Profile.sign e * (X - x2)) :
    1 ≤ Profile.depthAt x2 e X := by
  unfold Profile.depthAt
  omega

theorem hsucc_last {S : System 2 Label} {m : ℕ+} {P : List (PTile Label)}
    (hP : HSuccessful S m P) : 0 < P.length ∧ ps P (P.length - 1) 1 = hHeight m := by
  have hl : 0 < P.length := List.length_pos_of_ne_nil hP.1.2.1
  exact ⟨hl, (hP.2 (P.length - 1) (by omega)).2 (by omega)⟩

/-! ## Turn indices of lattice steps -/

omit [DecidableEq Label] in
theorem pos_eq_iff (w v : MW17.Pos) : w = v ↔ w 0 = v 0 ∧ w 1 = v 1 :=
  ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun h => pos_ext h.1 h.2⟩

omit [DecidableEq Label] in
theorem tau_coord (u w : MW17.Pos) : tauIndex u w =
    if w 0 = u 1 ∧ w 1 = -u 0 then 1 else if w 0 = -u 0 ∧ w 1 = -u 1 then 2
      else if w 0 = -u 1 ∧ w 1 = u 0 then 3 else 0 := by
  have e1 : w = rho u ↔ w 0 = u 1 ∧ w 1 = -u 0 := by rw [pos_eq_iff]; simp [rho]
  have e2 : w = rho (rho u) ↔ w 0 = -u 0 ∧ w 1 = -u 1 := by rw [pos_eq_iff]; simp [rho]
  have e3 : w = rho (rho (rho u)) ↔ w 0 = -u 1 ∧ w 1 = u 0 := by rw [pos_eq_iff]; simp [rho]
  unfold tauIndex
  by_cases c1 : w 0 = u 1 ∧ w 1 = -u 0
  · rw [if_pos (e1.2 c1), if_pos c1]
  rw [if_neg (mt e1.1 c1), if_neg c1]
  by_cases c2 : w 0 = -u 0 ∧ w 1 = -u 1
  · rw [if_pos (e2.2 c2), if_pos c2]
  rw [if_neg (mt e2.1 c2), if_neg c2]
  by_cases c3 : w 0 = -u 1 ∧ w 1 = u 0
  · rw [if_pos (e3.2 c3), if_pos c3]
  rw [if_neg (mt e3.1 c3), if_neg c3]

/-- `τ` positions of unit vectors, in coordinates. -/
def tauZ (x0 x1 y0 y1 : ℤ) : ℕ :=
  if y0 = x1 ∧ y1 = -x0 then 1 else if y0 = -x0 ∧ y1 = -x1 then 2
    else if y0 = -x1 ∧ y1 = x0 then 3 else 0

def UnitZ (x0 x1 : ℤ) : Prop :=
  (x0 = 1 ∧ x1 = 0) ∨ (x0 = -1 ∧ x1 = 0) ∨ (x0 = 0 ∧ x1 = 1) ∨ (x0 = 0 ∧ x1 = -1)

theorem tauZ_pos {x0 x1 y0 y1 : ℤ} (hx : UnitZ x0 x1) (hy : UnitZ y0 y1)
    (hne : ¬(x0 = y0 ∧ x1 = y1)) : 0 < tauZ x0 x1 y0 y1 := by
  revert hne
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem tauZ_ne {x0 x1 y0 y1 z0 z1 : ℤ} (hx : UnitZ x0 x1) (hy : UnitZ y0 y1)
    (hz : UnitZ z0 z1) (h1 : ¬(x0 = y0 ∧ x1 = y1)) (h2 : ¬(x0 = z0 ∧ x1 = z1))
    (h3 : ¬(y0 = z0 ∧ y1 = z1)) : tauZ x0 x1 y0 y1 ≠ tauZ x0 x1 z0 z1 := by
  revert h1 h2 h3
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem tau_eq_tauZ (u w : MW17.Pos) : tauIndex u w = tauZ (u 0) (u 1) (w 0) (w 1) := by
  rw [tau_coord]; rfl

theorem unit_of_nbr {c a : MW17.Pos} (ha : Curve.Nbr c a) : UnitZ ((a - c) 0) ((a - c) 1) := by
  rw [Curve.nbr_iff] at ha
  simp only [UnitZ, Pi.sub_apply]
  omega

theorem sub_ne {c a b : MW17.Pos} (h : a ≠ b) : ¬((a - c) 0 = (b - c) 0 ∧ (a - c) 1 = (b - c) 1) := by
  rw [Ne, pos_eq_iff] at h
  simp only [Pi.sub_apply]
  omega

theorem tau_pos {c a b : MW17.Pos} (ha : Curve.Nbr c a) (hb : Curve.Nbr c b) (hab : a ≠ b) :
    0 < tauIndex (a - c) (b - c) := by
  rw [tau_eq_tauZ]
  exact tauZ_pos (unit_of_nbr ha) (unit_of_nbr hb) (sub_ne hab)

theorem tau_ne {c a b b' : MW17.Pos} (ha : Curve.Nbr c a) (hb : Curve.Nbr c b)
    (hb' : Curve.Nbr c b') (h1 : a ≠ b) (h2 : a ≠ b') (h3 : b ≠ b') :
    tauIndex (a - c) (b - c) ≠ tauIndex (a - c) (b' - c) := by
  rw [tau_eq_tauZ, tau_eq_tauZ]
  exact tauZ_ne (unit_of_nbr ha) (unit_of_nbr hb) (unit_of_nbr hb') (sub_ne h1) (sub_ne h2)
    (sub_ne h3)

end MW17.SKey
