/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Successful
import Tile.ATAM.Paths.Priority
import Mathlib.Data.Finset.Sort

/-!
# MW17: the global order of h-successful paths (ORD2)

Plan §7.10 row `MW17/Order` (declarations `successfulOrder_strictTotal`,
`successfulOrder_enumeration` [ORD2, batch 1c]; contract: *lowest height, sign, typed suffix
priority, injective whole-word code*), §3 row ORD2 ("global order: −height(ℓ-glue), + before
−, less ε-priority suffix first, injective code"; proof (F, D), P READY).  Paper sources:
F r01 §3.9 ORD2 (key `(−row(ℓ-glue), sign, W_ε(suffix from the ℓ-glue), code)`), P r01 D0
(displayed rule: at equal height and sign the **less** `ε`-priority suffix first), D r07 D3
(ACCEPT: lexicographic composition of total orders, the final injective code separates
distinct paths with equal suffixes; equal suffixes need not mean equal paths), P r07 C2.8
and D r08 C4 (frozen binders: finite `H`, one fixed inventory rank, one injective whole-path
code on `H`).

## The order

Fix the tile column `c` of `ℓ` (the column between `x = c` and `x = c + 1`), one
`TileRank` `R` whose inventory contains the system's tile set, and one code
`code : TypedPath → ℕ` injective on the h-successful paths.  For a planar typed path `P`:

* `GlueAt c P k`: the bond `P_k → P_(k+1)` is horizontal in column `c` (an `ℓ`-edge);
* `Crosses c P`: some `GlueAt`; `glueIdx c P`: an `ℓ`-edge index of least row (the lowest
  `ℓ`-edge, `glueIdx_spec`), `glueRow`, and the sign `glueSign` (`+` = east-pointing);
* `postSuffix c P = P[glueIdx..]` (the post-`ℓ` suffix, starting with the two tiles of the
  lowest `ℓ`-edge), `[]` if `P` does not cross.

`SuccessfulOrder c R code A B` (`A ≺ B`, `A` comes first) compares lexicographically:
crossing paths before non-crossing ones; then **decreasing** height of the lowest `ℓ`-edge;
then east (`+`) before west (`−`); then the **less** `ε`-priority post-`ℓ` suffix first
(`TypedPriority ε R (postSuffix A) (postSuffix B)`, ORD1, with `ε` the common sign); then the
smaller code when the suffixes are equal.  In MW17 every h-successful path crosses `ℓ` (H4,
`hsucc_crosses_column`), so the crossing flag only makes the order total without an added
premise.

* **ORD2** (`successfulOrder_strictTotal`): irreflexive and transitive on all paths;
  total on the h-successful paths.  At equal height and sign the two lowest `ℓ`-edges are
  the same oriented bond, so the suffixes share their first two positions; they are not
  proper prefixes of each other (height-last at `h`); so ORD1's `PriorityDomain` applies.
* **ORD2, enumeration** (`successfulOrder_enumeration`): for finite `H` (H2), an
  enumeration `P⁰ ≺ P¹ ≺ … ≺ P^(n−1)` of exactly the h-successful paths.

## Exported declarations (plan §7.10 row `MW17/Order`, node ORD2)

* `Tile.MW17.nodeAt`, `Tile.MW17.nodeAt_eq` — node access.
* `Tile.MW17.GlueAt`, `Tile.MW17.Crosses`, `Tile.MW17.exists_lowestGlue`,
  `Tile.MW17.glueIdx`, `Tile.MW17.glueRow`, `Tile.MW17.glueIdx_spec`, `Tile.MW17.eastKey`,
  `Tile.MW17.glueSign`, `Tile.MW17.crossKey`, `Tile.MW17.postSuffix` — the lowest `ℓ`-edge
  and the post-`ℓ` suffix [ORD2 data].
* `Tile.MW17.crosses_of_bonds` — adapter from H4's bond form.
* `Tile.MW17.KeyLT`, `Tile.MW17.KeyEq`, `Tile.MW17.SuccessfulOrder` — the order [ORD2].
* `Tile.MW17.eq_of_prefix_of_heightLast`, `Tile.MW17.postSuffix_eq`,
  `Tile.MW17.postSuffix_length`, `Tile.MW17.postSuffix_take_two`,
  `Tile.MW17.postSuffix_getLast`, `Tile.MW17.postSuffix_dropLast`,
  `Tile.MW17.glue_positions_eq`, `Tile.MW17.glueSign_eq_of_eastKey_eq`,
  `Tile.MW17.postSuffix_domain` — the ORD1 domain of equal-key suffixes.
* `Tile.MW17.successfulOrder_strictTotal` — **ORD2**.
* `Tile.MW17.successfulOrder_enumeration` — **ORD2**, finite enumeration.
* `Tile.MW17.successfulOrder_of_rowLt`, `Tile.MW17.successfulOrder_of_sign`,
  `Tile.MW17.successfulOrder_of_suffix`, `Tile.MW17.successfulOrder_of_code` — the four
  ways to be earlier (consumer forms for INV, FL3, C1, C3.eq).
* `Tile.MW17.exists_injOn_nat`, `Tile.MW17.exists_tileRank` — a code and a rank exist.
* Non-vacuity: `Tile.MW17.identity_successfulOrder_enumeration` — for the scale-one identity
  self-simulation of `T_N` (`N ≥ 3`), `h = 10`, `c = 2`: a rank and a code exist, the
  enumeration is nonempty, and every enumerated path crosses `ℓ`.
-/

namespace Tile

open Geometry Geometry.Planar

namespace MW17

open ATAM ATAM.Paths

universe u v

section Glue

variable {PortState : Type*} {law : Model.InteractionLaw PortState}

/-- The node at index `k` (the head past the end). -/
def nodeAt (P : TypedPath 2 law) (k : ℕ) : Node 2 PortState := P.nodes.getD k P.head

theorem nodeAt_eq (P : TypedPath 2 law) {k : ℕ} (hk : k < P.nodes.length) :
    nodeAt P k = P.nodes[k] := by
  rw [nodeAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

/-- `P_k → P_(k+1)` is a bond of `P` horizontal in tile column `c` (an `ℓ`-edge). -/
def GlueAt (c : ℤ) (P : TypedPath 2 law) (k : ℕ) : Prop :=
  k + 1 < P.nodes.length ∧
    HorizontalAt ((nodeAt P k).1, (nodeAt P (k + 1)).1) c ((nodeAt P k).1 1)

/-- `P` crosses the column `c`. -/
def Crosses (c : ℤ) (P : TypedPath 2 law) : Prop := ∃ k, GlueAt c P k

/-- A crossing path has an `ℓ`-edge of least row. -/
theorem exists_lowestGlue {c : ℤ} {P : TypedPath 2 law} (h : Crosses c P) :
    ∃ k, GlueAt c P k ∧ ∀ k', GlueAt c P k' → (nodeAt P k).1 1 ≤ (nodeAt P k').1 1 := by
  classical
  obtain ⟨k0, hk0⟩ := h
  obtain ⟨k, hk, hmin⟩ := ((Finset.range P.nodes.length).filter (GlueAt c P)).exists_min_image
    (fun k => (nodeAt P k).1 1)
    ⟨k0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hk0.1; omega), hk0⟩⟩
  exact ⟨k, (Finset.mem_filter.mp hk).2, fun k' hk' => hmin k'
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hk'.1; omega), hk'⟩)⟩

open Classical in
/-- Index of the lowest `ℓ`-edge (`0` if `P` does not cross). -/
noncomputable def glueIdx (c : ℤ) (P : TypedPath 2 law) : ℕ :=
  if h : Crosses c P then Classical.choose (exists_lowestGlue h) else 0

/-- Height (row) of the lowest `ℓ`-edge. -/
noncomputable def glueRow (c : ℤ) (P : TypedPath 2 law) : ℤ := (nodeAt P (glueIdx c P)).1 1

/-- The lowest `ℓ`-edge is an `ℓ`-edge of least row. -/
theorem glueIdx_spec {c : ℤ} {P : TypedPath 2 law} (h : Crosses c P) :
    GlueAt c P (glueIdx c P) ∧ ∀ k', GlueAt c P k' → glueRow c P ≤ (nodeAt P k').1 1 := by
  have hs := Classical.choose_spec (exists_lowestGlue h)
  unfold glueRow glueIdx
  rw [dif_pos h]
  exact hs

/-- `0` if the lowest `ℓ`-edge points east (`+`), `1` if west (`−`). -/
noncomputable def eastKey (c : ℤ) (P : TypedPath 2 law) : ℤ :=
  if (nodeAt P (glueIdx c P + 1)).1 0 = (nodeAt P (glueIdx c P)).1 0 + 1 then 0 else 1

/-- The sign `ε` of the lowest `ℓ`-edge (`positive` = east). -/
noncomputable def glueSign (c : ℤ) (P : TypedPath 2 law) : AxisSign :=
  if eastKey c P = 0 then .positive else .negative

open Classical in
/-- `0` for crossing paths, `1` otherwise. -/
noncomputable def crossKey (c : ℤ) (P : TypedPath 2 law) : ℤ := if Crosses c P then 0 else 1

open Classical in
/-- The post-`ℓ` suffix `P[glueIdx..]` (`[]` if `P` does not cross). -/
noncomputable def postSuffix (c : ℤ) (P : TypedPath 2 law) : TypedWord 2 PortState :=
  if Crosses c P then P.nodes.drop (glueIdx c P) else []

theorem crossKey_eq_zero {c : ℤ} {P : TypedPath 2 law} (h : Crosses c P) : crossKey c P = 0 := by
  unfold crossKey; rw [if_pos h]

theorem crossKey_eq_one {c : ℤ} {P : TypedPath 2 law} (h : ¬Crosses c P) :
    crossKey c P = 1 := by
  unfold crossKey; rw [if_neg h]

theorem postSuffix_eq {c : ℤ} {P : TypedPath 2 law} (h : Crosses c P) :
    postSuffix c P = P.nodes.drop (glueIdx c P) := by
  unfold postSuffix; rw [if_pos h]

theorem postSuffix_nil {c : ℤ} {P : TypedPath 2 law} (h : ¬Crosses c P) : postSuffix c P = [] := by
  unfold postSuffix; rw [if_neg h]

/-- Adapter from the bond form of H4 (`hsucc_crosses_column`). -/
theorem crosses_of_bonds {c : ℤ} {P : TypedPath 2 law}
    (h : ∃ s ∈ P.toLatticePath.bonds, ∃ r, HorizontalAt s c r) : Crosses c P := by
  obtain ⟨s, hs, r, hr⟩ := h
  obtain ⟨k, hk, rfl⟩ := (LatticePath.mem_bonds_iff _).mp hs
  simp only [TypedPath.toLatticePath_vertices, List.length_map] at hk
  refine ⟨k, hk, ?_⟩
  rw [nodeAt_eq P (by omega), nodeAt_eq P hk]
  simp only [TypedPath.toLatticePath_vertices, List.getElem_map] at hr
  rw [← hr.1] at hr
  exact hr

theorem glueSign_eq_of_eastKey_eq {c : ℤ} {A B : TypedPath 2 law}
    (h : eastKey c A = eastKey c B) : glueSign c A = glueSign c B := by
  unfold glueSign; rw [h]

/-- Equal height and sign of the lowest `ℓ`-edges: the two edges are the same oriented bond. -/
theorem glue_positions_eq {c : ℤ} {A B : TypedPath 2 law} (hA : Crosses c A) (hB : Crosses c B)
    (hrow : glueRow c A = glueRow c B) (heast : eastKey c A = eastKey c B) :
    (nodeAt A (glueIdx c A)).1 = (nodeAt B (glueIdx c B)).1 ∧
      (nodeAt A (glueIdx c A + 1)).1 = (nodeAt B (glueIdx c B + 1)).1 := by
  obtain ⟨⟨-, ha1, ha2, ha3⟩, -⟩ := glueIdx_spec hA
  obtain ⟨⟨-, hb1, hb2, hb3⟩, -⟩ := glueIdx_spec hB
  unfold glueRow at hrow
  unfold eastKey at heast
  dsimp only at ha1 ha2 ha3 hb1 hb2 hb3
  constructor <;> apply position2_ext <;> split_ifs at heast <;> omega

end Glue

section HeightLastWord

variable {PortState : Type*}

/-- Two words, each with last node at height `h` and earlier nodes below `h`: if one is a
prefix of the other they are equal (the shorter one's `h`-node would be an earlier node of
the longer one). -/
theorem eq_of_prefix_of_heightLast {X Y : List (Node 2 PortState)} {h : ℤ} (hX : X ≠ [])
    (hXl : (X.getLast hX).1 1 = h) (hY : ∀ n ∈ Y.dropLast, n.1 1 < h) (hpre : X <+: Y) :
    X = Y := by
  obtain ⟨t, rfl⟩ := hpre
  by_cases ht : t = []
  · simp [ht]
  · have hmem : X.getLast hX ∈ (X ++ t).dropLast := by
      rw [List.dropLast_append_of_ne_nil ht]
      exact List.mem_append_left _ (List.getLast_mem hX)
    have := hY _ hmem
    omega

end HeightLastWord

section Suffix

variable {Label : Type v} [DecidableEq Label] {S : System 2 Label} {h c : ℤ}

theorem postSuffix_length {P : TypedPath 2 S.glue.interactionLaw} (hc : Crosses c P) :
    2 ≤ (postSuffix c P).length := by
  rw [postSuffix_eq hc, List.length_drop]
  have := (glueIdx_spec hc).1.1
  omega

theorem postSuffix_take_two {P : TypedPath 2 S.glue.interactionLaw} (hc : Crosses c P) :
    ((postSuffix c P).map Prod.fst).take 2 =
      [(nodeAt P (glueIdx c P)).1, (nodeAt P (glueIdx c P + 1)).1] := by
  have hk := (glueIdx_spec hc).1.1
  rw [postSuffix_eq hc, List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons hk, nodeAt_eq P (by omega), nodeAt_eq P hk]
  rfl

theorem postSuffix_ne_nil {P : TypedPath 2 S.glue.interactionLaw} (hc : Crosses c P) :
    postSuffix c P ≠ [] := by
  intro h0
  have := postSuffix_length hc
  rw [h0] at this
  simp at this

theorem postSuffix_getLast {P : TypedPath 2 S.glue.interactionLaw} (hP : HSucc S h P)
    (hc : Crosses c P) : ((postSuffix c P).getLast (postSuffix_ne_nil hc)).1 1 = h := by
  have hne := postSuffix_ne_nil hc
  have e : (postSuffix c P).getLast hne = P.last := by
    simp only [postSuffix_eq hc] at hne ⊢
    rw [List.getLast_drop]
    rfl
  rw [e]
  exact hP.2.1

theorem postSuffix_dropLast {P : TypedPath 2 S.glue.interactionLaw} (hP : HSucc S h P)
    (hc : Crosses c P) : ∀ n ∈ (postSuffix c P).dropLast, n.1 1 < h := by
  have hne := postSuffix_ne_nil hc
  rw [postSuffix_eq hc] at hne ⊢
  have e : P.nodes.dropLast = P.nodes.take (glueIdx c P) ++ (P.nodes.drop (glueIdx c P)).dropLast := by
    conv_lhs => rw [← List.take_append_drop (glueIdx c P) P.nodes]
    exact List.dropLast_append_of_ne_nil hne
  intro n hn
  exact hP.2.2 n (by rw [e]; exact List.mem_append_right _ hn)

/-- **The ORD1 domain of an equal-key class.**  The post-`ℓ` suffixes of crossing
h-successful paths whose lowest `ℓ`-edges have one row `r` and one sign form a
`PriorityDomain` for any rank whose inventory contains the tile set. -/
theorem postSuffix_domain (R : TileRank (GluePort Label))
    (hR : ∀ t ∈ S.tileSet, t ∈ R.inventory) (r e : ℤ) :
    PriorityDomain R {w | ∃ P : TypedPath 2 S.glue.interactionLaw, HSucc S h P ∧ Crosses c P ∧
      glueRow c P = r ∧ eastKey c P = e ∧ w = postSuffix c P} where
  two_le := by
    rintro _ ⟨P, -, hc, -, -, rfl⟩
    exact postSuffix_length hc
  nodup := by
    rintro _ ⟨P, -, hc, -, -, rfl⟩
    rw [postSuffix_eq hc, List.map_drop]
    exact P.nodup.sublist (List.drop_sublist _ _)
  adjacent := by
    rintro _ ⟨P, -, hc, -, -, rfl⟩
    rw [postSuffix_eq hc]
    exact P.adjacent_chain.drop _
  inventory := by
    rintro _ ⟨P, hP, hc, -, -, rfl⟩ n hn
    rw [postSuffix_eq hc] at hn
    obtain ⟨parent, hanch⟩ := hP.1
    exact hR _ (hanch.inventory n (List.mem_of_mem_drop hn))
  firstTwo := by
    rintro _ ⟨A, -, hA, hrA, heA, rfl⟩ _ ⟨B, -, hB, hrB, heB, rfl⟩
    rw [postSuffix_take_two hA, postSuffix_take_two hB]
    obtain ⟨e1, e2⟩ := glue_positions_eq hA hB (hrA.trans hrB.symm) (heA.trans heB.symm)
    rw [e1, e2]
  nonPrefix := by
    rintro _ ⟨A, hAs, hA, -, -, rfl⟩ _ ⟨B, hBs, hB, -, -, rfl⟩ hpre
    exact eq_of_prefix_of_heightLast (postSuffix_ne_nil hA) (postSuffix_getLast hAs hA)
      (postSuffix_dropLast hBs hB) hpre

end Suffix

section Order

variable {PortState : Type*} {law : Model.InteractionLaw PortState}

/-- Strict comparison of the numeric keys: crossing first, then higher lowest `ℓ`-edge,
then east before west. -/
def KeyLT (c : ℤ) (A B : TypedPath 2 law) : Prop :=
  crossKey c A < crossKey c B ∨ (crossKey c A = crossKey c B ∧
    (glueRow c B < glueRow c A ∨ (glueRow c A = glueRow c B ∧ eastKey c A < eastKey c B)))

/-- Equality of the numeric keys. -/
def KeyEq (c : ℤ) (A B : TypedPath 2 law) : Prop :=
  crossKey c A = crossKey c B ∧ glueRow c A = glueRow c B ∧ eastKey c A = eastKey c B

/-- **The ORD2 order** `A ≺ B` (`A` comes first): crossing paths first; then decreasing
height of the lowest `ℓ`-edge; then east (`+`) before west (`−`); then the **less**
`ε`-priority post-`ℓ` suffix first (ORD1, `ε` the common sign); then the smaller code. -/
def SuccessfulOrder (c : ℤ) (R : TileRank PortState) (code : TypedPath 2 law → ℕ)
    (A B : TypedPath 2 law) : Prop :=
  KeyLT c A B ∨ (KeyEq c A B ∧
    (TypedPriority (glueSign c A) R (postSuffix c A) (postSuffix c B) ∨
      (postSuffix c A = postSuffix c B ∧ code A < code B)))

variable {c : ℤ} {R : TileRank PortState} {code : TypedPath 2 law → ℕ}

theorem successfulOrder_irrefl (A : TypedPath 2 law) : ¬SuccessfulOrder c R code A A := by
  rintro (h | ⟨-, ⟨k, hk⟩ | ⟨-, hlt⟩⟩)
  · unfold KeyLT at h; omega
  · exact PriorityAt.irrefl k _ hk
  · exact lt_irrefl _ hlt

theorem successfulOrder_trans {A B C : TypedPath 2 law} (h1 : SuccessfulOrder c R code A B)
    (h2 : SuccessfulOrder c R code B C) : SuccessfulOrder c R code A C := by
  unfold SuccessfulOrder KeyLT KeyEq at *
  rcases h1 with h1 | ⟨⟨e1, e2, e3⟩, h1⟩ <;> rcases h2 with h2 | ⟨⟨f1, f2, f3⟩, h2⟩
  · left; omega
  · left; clear h2; omega
  · left; clear h1; omega
  · right
    refine ⟨⟨by omega, by omega, by omega⟩, ?_⟩
    have hs : glueSign c A = glueSign c B := glueSign_eq_of_eastKey_eq e3
    rcases h1 with p1 | ⟨q1, c1⟩ <;> rcases h2 with p2 | ⟨q2, c2⟩
    · left; rw [← hs] at p2; exact typedPriority_trans p1 p2
    · left; rw [← q2]; exact p1
    · left; rw [q1, hs]; exact p2
    · right; exact ⟨q1.trans q2, c1.trans c2⟩

/-- **ORD2** (plan §7.10 `successfulOrder_strictTotal`; F r01 §3.9, D r07 D3, P r07 C2.8).
For the column `c` of `ℓ`, one rank `R` whose inventory contains the tile set and one code
injective on the h-successful paths, `SuccessfulOrder c R code` is irreflexive and
transitive, and any two distinct h-successful paths are comparable. -/
theorem successfulOrder_strictTotal {Label : Type v} [DecidableEq Label] (S : System 2 Label)
    (h c : ℤ) (R : TileRank (GluePort Label)) (hR : ∀ t ∈ S.tileSet, t ∈ R.inventory)
    (code : TypedPath 2 S.glue.interactionLaw → ℕ) (hcode : Set.InjOn code {P | HSucc S h P}) :
    (∀ A, ¬SuccessfulOrder c R code A A) ∧
      (∀ A B C, SuccessfulOrder c R code A B → SuccessfulOrder c R code B C →
        SuccessfulOrder c R code A C) ∧
      (∀ A B, HSucc S h A → HSucc S h B → A ≠ B →
        SuccessfulOrder c R code A B ∨ SuccessfulOrder c R code B A) := by
  refine ⟨successfulOrder_irrefl, fun _ _ _ => successfulOrder_trans, ?_⟩
  intro A B hA hB hAB
  -- the numeric keys
  by_cases hkey : KeyEq c A B
  swap
  · have hlt : KeyLT c A B ∨ KeyLT c B A := by
      unfold KeyEq at hkey
      unfold KeyLT
      omega
    rcases hlt with h' | h'
    · exact Or.inl (Or.inl h')
    · exact Or.inr (Or.inl h')
  -- equal keys: compare suffixes, then codes
  have hcodes : code A < code B ∨ code B < code A := by
    rcases lt_trichotomy (code A) (code B) with h' | h' | h'
    · exact Or.inl h'
    · exact absurd (hcode hA hB h') hAB
    · exact Or.inr h'
  have hkey' : KeyEq c B A := ⟨hkey.1.symm, hkey.2.1.symm, hkey.2.2.symm⟩
  by_cases hsuf : postSuffix c A = postSuffix c B
  · rcases hcodes with h' | h'
    · exact Or.inl (Or.inr ⟨hkey, Or.inr ⟨hsuf, h'⟩⟩)
    · exact Or.inr (Or.inr ⟨hkey', Or.inr ⟨hsuf.symm, h'⟩⟩)
  · -- distinct suffixes: both paths cross (non-crossing suffixes are `[]`)
    have hcA : Crosses c A := by
      by_contra hn
      have hnB : ¬Crosses c B := by
        intro hcB
        have := hkey.1
        rw [crossKey_eq_one hn, crossKey_eq_zero hcB] at this
        omega
      exact hsuf (by rw [postSuffix_nil hn, postSuffix_nil hnB])
    have hcB : Crosses c B := by
      by_contra hn
      have := hkey.1
      rw [crossKey_eq_zero hcA, crossKey_eq_one hn] at this
      omega
    have hdom := postSuffix_domain (h := h) (c := c) R hR (glueRow c A) (eastKey c A)
    have hmA : postSuffix c A ∈ {w | ∃ P : TypedPath 2 S.glue.interactionLaw, HSucc S h P ∧
        Crosses c P ∧ glueRow c P = glueRow c A ∧ eastKey c P = eastKey c A ∧
          w = postSuffix c P} := ⟨A, hA, hcA, rfl, rfl, rfl⟩
    have hmB : postSuffix c B ∈ {w | ∃ P : TypedPath 2 S.glue.interactionLaw, HSucc S h P ∧
        Crosses c P ∧ glueRow c P = glueRow c A ∧ eastKey c P = eastKey c A ∧
          w = postSuffix c P} := ⟨B, hB, hcB, hkey.2.1.symm, hkey.2.2.symm, rfl⟩
    rcases (typedPriority_strictTotal (glueSign c A) R hdom).2.2 _ hmA _ hmB hsuf with h' | h'
    · exact Or.inl (Or.inr ⟨hkey, Or.inl h'⟩)
    · refine Or.inr (Or.inr ⟨hkey', Or.inl ?_⟩)
      rw [glueSign_eq_of_eastKey_eq hkey'.2.2]
      exact h'

/-- **ORD2, finite enumeration** (plan §7.10 `successfulOrder_enumeration`).  If the set of
h-successful paths is finite (H2), it is enumerated as `e 0 ≺ e 1 ≺ ⋯ ≺ e (n−1)`: every
`e i` is h-successful, every h-successful path is some `e i`, and `i < j ↔ e i ≺ e j`. -/
theorem successfulOrder_enumeration {Label : Type v} [DecidableEq Label] (S : System 2 Label)
    (h c : ℤ) (R : TileRank (GluePort Label)) (hR : ∀ t ∈ S.tileSet, t ∈ R.inventory)
    (code : TypedPath 2 S.glue.interactionLaw → ℕ) (hcode : Set.InjOn code {P | HSucc S h P})
    (hfin : {P | HSucc S h P}.Finite) :
    ∃ n : ℕ, ∃ e : Fin n → TypedPath 2 S.glue.interactionLaw,
      (∀ i, HSucc S h (e i)) ∧ (∀ P, HSucc S h P → ∃ i, e i = P) ∧
        ∀ i j, i < j ↔ SuccessfulOrder c R code (e i) (e j) := by
  classical
  obtain ⟨hirr, htr, htot⟩ := successfulOrder_strictTotal S h c R hR code hcode
  let H := {P : TypedPath 2 S.glue.interactionLaw | HSucc S h P}
  let r : H → H → Prop := fun a b => SuccessfulOrder c R code a.1 b.1
  have : IsStrictTotalOrder H r :=
    { irrefl := fun a => hirr a.1
      trans := fun a b d h1 h2 => htr a.1 b.1 d.1 h1 h2
      trichotomous := fun a b h1 h2 => by
        by_contra hne
        rcases htot a.1 b.1 a.2 b.2 (fun he => hne (Subtype.ext he)) with h' | h'
        · exact h1 h'
        · exact h2 h' }
  letI : LinearOrder H := linearOrderOfSTO r
  haveI : Fintype H := hfin.fintype
  let iso := (Finset.univ : Finset H).orderIsoOfFin rfl
  refine ⟨_, fun i => (iso i).1.1, fun i => (iso i).1.2, fun P hP => ?_, fun i j => ?_⟩
  · obtain ⟨i, hi⟩ := iso.surjective ⟨⟨P, hP⟩, Finset.mem_univ _⟩
    exact ⟨i, by show (iso i).1.1 = P; rw [hi]⟩
  · rw [← iso.lt_iff_lt]
    exact Iff.rfl

/-- `A` comes first when its lowest `ℓ`-edge is strictly higher. -/
theorem successfulOrder_of_rowLt {A B : TypedPath 2 law} (hA : Crosses c A) (hB : Crosses c B)
    (hrow : glueRow c B < glueRow c A) : SuccessfulOrder c R code A B :=
  Or.inl (Or.inr ⟨by rw [crossKey_eq_zero hA, crossKey_eq_zero hB], Or.inl hrow⟩)

/-- At equal height, an east lowest `ℓ`-edge comes before a west one. -/
theorem successfulOrder_of_sign {A B : TypedPath 2 law} (hA : Crosses c A) (hB : Crosses c B)
    (hrow : glueRow c A = glueRow c B) (heA : eastKey c A = 0) (heB : eastKey c B = 1) :
    SuccessfulOrder c R code A B :=
  Or.inl (Or.inr ⟨by rw [crossKey_eq_zero hA, crossKey_eq_zero hB], Or.inr ⟨hrow, by omega⟩⟩)

/-- At equal keys, the less `ε`-priority post-`ℓ` suffix comes first. -/
theorem successfulOrder_of_suffix {A B : TypedPath 2 law} (hkey : KeyEq c A B)
    (hpri : TypedPriority (glueSign c A) R (postSuffix c A) (postSuffix c B)) :
    SuccessfulOrder c R code A B :=
  Or.inr ⟨hkey, Or.inl hpri⟩

/-- At equal keys and equal suffixes, the smaller code comes first. -/
theorem successfulOrder_of_code {A B : TypedPath 2 law} (hkey : KeyEq c A B)
    (hsuf : postSuffix c A = postSuffix c B) (hcode : code A < code B) :
    SuccessfulOrder c R code A B :=
  Or.inr ⟨hkey, Or.inr ⟨hsuf, hcode⟩⟩

end Order

/-! ### Existence of the fixed rank and code -/

/-- A finite set admits a code into `ℕ` injective on it. -/
theorem exists_injOn_nat {α : Type*} {H : Set α} (hfin : H.Finite) :
    ∃ code : α → ℕ, Set.InjOn code H := by
  classical
  haveI := hfin.fintype
  refine ⟨fun a => if h : a ∈ H then ((Fintype.equivFin H) ⟨a, h⟩ : ℕ) else 0, ?_⟩
  intro a ha b hb hab
  simp only [dif_pos (show a ∈ H from ha), dif_pos (show b ∈ H from hb)] at hab
  have := (Fintype.equivFin H).injective (Fin.ext hab)
  exact congrArg Subtype.val this

/-- One fixed rank on a finite inventory exists. -/
theorem exists_tileRank {PortState : Type*} (T : Finset (TileType 2 PortState)) :
    ∃ R : TileRank PortState, R.inventory = ↑T := by
  obtain ⟨code, hcode⟩ := exists_injOn_nat (H := (↑T : Set (TileType 2 PortState))) T.finite_toSet
  exact ⟨⟨↑T, code, hcode⟩, rfl⟩

/-! ### Non-vacuity: the scale-one identity self-simulation of `T_N` -/

/-- **Non-vacuity of ORD2.**  For the scale-one identity self-simulation of the flipped-L
target `T_N` (`N ≥ 3`; outside the refuted frozen setup, as in `MW17/Setup`), `h = 10` and
the column `c = 2`: a rank on the tile set and a code on the (finite, H2) h-successful paths
exist; for them the enumeration of ORD2 is nonempty and every enumerated path crosses `ℓ`
(H4), so the height/sign/suffix comparison is exercised. -/
theorem identity_successfulOrder_enumeration (N : ℕ) (hN : 3 ≤ N) :
    ∃ R : TileRank (GluePort (Witness.FlippedL.Label.{u} N)),
      R.inventory = ↑(Witness.FlippedL.system.{u} N).tileSet ∧
      ∃ code : TypedPath 2 (Witness.FlippedL.system.{u} N).glue.interactionLaw → ℕ,
        Set.InjOn code {P | HSucc (Witness.FlippedL.system.{u} N) (height (Blocks.scaleInt 1)) P} ∧
        ∃ n : ℕ, ∃ e : Fin n → TypedPath 2 (Witness.FlippedL.system.{u} N).glue.interactionLaw,
          0 < n ∧ (∀ i, HSucc (Witness.FlippedL.system.{u} N) (height (Blocks.scaleInt 1)) (e i)) ∧
          (∀ i, Crosses 2 (e i)) ∧
          ∀ i j, i < j ↔ SuccessfulOrder 2 R code (e i) (e j) := by
  obtain ⟨R, hR⟩ := exists_tileRank (Witness.FlippedL.system.{u} N).tileSet
  have hfin := identity_hsucc_finite.{u} N
  obtain ⟨code, hcode⟩ := exists_injOn_nat hfin
  obtain ⟨n, e, he, hsurj, hord⟩ := successfulOrder_enumeration
    (Witness.FlippedL.system.{u} N) (height (Blocks.scaleInt 1)) 2 R
    (fun t ht => by rw [hR]; exact ht) code hcode hfin
  obtain ⟨P, hP, -⟩ := identity_exists_hsucc.{u} N
  obtain ⟨i0, -⟩ := hsurj P hP
  refine ⟨R, hR, code, hcode, n, e, Fin.pos i0, he, fun i => ?_, hord⟩
  exact crosses_of_bonds (hsucc_crosses_column (Witness.FlippedL.temperature_one N)
    (identity_equivalentProductions _) (he i) (c := 2)
    (by simp only [Blocks.scaleInt, PNat.one_coe, Nat.cast_one, mul_one]; omega)
    (by simp only [Blocks.scaleInt, PNat.one_coe, Nat.cast_one, mul_one]; omega))

end MW17
end Tile
