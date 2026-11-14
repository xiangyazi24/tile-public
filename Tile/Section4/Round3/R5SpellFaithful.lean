/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5RotatedRef

/-!
# Faithful spellings (structurally): the LIFT keyed-route family

`R5RotatedRef` reduces the native law witnesses to `SpellFaithful S g Dom`: labels that meet
across a face are equal once their spellings are.  This file proves it **structurally** (no
decision over a stock or a generated table) for the LIFT keyed-route spelling
`R5Lift1RouteJ.spellGR` on its reference stock, and composes it with the frame rendering.

## String toolkit (§1)

* `split_delim`: two digit strings followed by non-digit delimiters split uniquely;
  `toDigits_append_cons`: its `Nat.toDigits` form (a `simp` lemma with decidable side goals).
* `rsplit_comma`: the last comma before a trailing numeral splits uniquely.
* `renderR_injective`: the frame rendering `l ↦ render (l, r)` is injective.

## The LIFT route spelling (§2)

* `Shallow`: a route label with at most one shear level over a base label, never the
  placeholder `missing` (its spelling `"<missing-crossing>"` ignores the context `(p, k)`, so the
  spelling is **not** injective on all of `GR`).  Every face label of the reference stock is
  shallow: `allE_shallow`, a check of the fixed local route blocks `allE`, not of a stock.
* **`spellR_inj`**: for shallow labels, `spellR p k l = spellR p' k' l'` forces
  `(p, k, l) = (p', k', l')`.  Different constructors differ in a literal prefix; equal
  constructors are separated by the numerals (`toDigits_append_cons`) and, for shear labels,
  by the last comma (`rsplit_comma`).
* **`spellFaithful_routeSys`**: `SpellFaithful routeSys (renderR r ∘ spellGR) (· ∈ stock)`.
* **`routeLawS_native`**: `RouteLawS` at the native unpatched route map
  `frameTileR r ∘ relabel spellGR` holds on its image system, every turn `r`.

No `sorry`, `axiom` or `native_decide`; `decide` only on fixed local blocks and characters.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5SpellFaithful

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.R5RotatedRef

/-! ## 1. String toolkit -/

theorem digits_isDigit (i : ℕ) : ∀ a ∈ Nat.toDigits 10 i, a.isDigit = true :=
  fun _ h => Nat.isDigit_of_mem_toDigits (by norm_num) (by norm_num) h

/-- Digit prefixes followed by non-digit delimiters split uniquely. -/
theorem split_delim : ∀ {x y r r' : List Char} {c c' : Char},
    (∀ a ∈ x, a.isDigit = true) → (∀ a ∈ y, a.isDigit = true) →
    c.isDigit = false → c'.isDigit = false →
    (x ++ c :: r = y ++ c' :: r' ↔ x = y ∧ c = c' ∧ r = r')
  | [], [], _, _, _, _, _, _, _, _ => by simp
  | [], b :: y, _, _, c, _, _, hy, hc, _ => by
      have hb := hy b (by simp)
      constructor
      · intro h
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        rw [h.1] at hc
        simp [hc] at hb
      · rintro ⟨h, -⟩; cases h
  | a :: x, [], _, _, _, c', hx, _, _, hc' => by
      have ha := hx a (by simp)
      constructor
      · intro h
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        rw [← h.1] at hc'
        simp [hc'] at ha
      · rintro ⟨h, -⟩; cases h
  | a :: x, b :: y, r, r', c, c', hx, hy, hc, hc' => by
      simp only [List.cons_append, List.cons.injEq]
      rw [split_delim (fun z hz => hx z (by simp [hz])) (fun z hz => hy z (by simp [hz])) hc hc']
      constructor
      · rintro ⟨rfl, h⟩; exact ⟨⟨rfl, h.1⟩, h.2⟩
      · rintro ⟨⟨rfl, h1⟩, h2⟩; exact ⟨rfl, h1, h2⟩

theorem toDigits_inj {i j : ℕ} (h : Nat.toDigits 10 i = Nat.toDigits 10 j) : i = j := by
  have h' : toString i = toString j := String.toList_inj.mp (by simpa using h)
  simpa using h'

@[simp] theorem toDigits_eq_iff (i j : ℕ) : Nat.toDigits 10 i = Nat.toDigits 10 j ↔ i = j :=
  ⟨toDigits_inj, fun h => h ▸ rfl⟩

/-- **Numerals followed by delimiters** (`simp` form). -/
@[simp] theorem toDigits_append_cons (i j : ℕ) (c c' : Char) (r r' : List Char)
    (hc : c.isDigit = false) (hc' : c'.isDigit = false) :
    Nat.toDigits 10 i ++ c :: r = Nat.toDigits 10 j ++ c' :: r' ↔ i = j ∧ c = c' ∧ r = r' := by
  rw [split_delim (digits_isDigit i) (digits_isDigit j) hc hc']
  constructor
  · rintro ⟨h, h2, h3⟩; exact ⟨toDigits_inj h, h2, h3⟩
  · rintro ⟨rfl, h2, h3⟩; exact ⟨rfl, h2, h3⟩

/-- **The last comma before a trailing numeral and `]` splits uniquely.** -/
theorem rsplit_comma {x y : List Char} (i j : ℕ)
    (h : x ++ ',' :: (Nat.toDigits 10 i ++ [']']) = y ++ ',' :: (Nat.toDigits 10 j ++ [']'])) :
    x = y ∧ i = j := by
  have hr := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.append_assoc, List.singleton_append, List.cons_append] at hr
  simp only [List.cons.injEq, true_and] at hr
  have hd : ∀ i : ℕ, ∀ a ∈ (Nat.toDigits 10 i).reverse, a.isDigit = true :=
    fun i a ha => digits_isDigit i a (List.mem_reverse.mp ha)
  have := (split_delim (r := x.reverse) (r' := y.reverse) (c := ',') (c' := ',') (hd i) (hd j) (by decide) (by decide)).mp
    (by simpa [List.append_assoc] using hr)
  refine ⟨List.reverse_injective this.2.2, toDigits_inj (List.reverse_injective this.1)⟩

/-- **The frame rendering is injective.** -/
theorem renderR_injective (r : ℕ) : Function.Injective (renderR r) := by
  intro a b h
  simp only [renderR, Tile.Section4.U4.FamilyF0TaggedCore.render] at h
  split_ifs at h
  · exact h
  · simpa using h

/-! ## 2. The LIFT keyed-route spelling -/

open Tile.Section4.Round3.R5Lift1RouteJ (LR spellR spellWR baseR spellGR GR routeSys allE tagR
  stockR mem_stockR)
open Tile.Section4.Round3.R5Lift1J (Parity relabel)
open Tile.Section4.U4.LiftLft1R5Route (RouteKey)

/-- A base route label: neither a shear nor the `missing` placeholder (whose spelling
`"<missing-crossing>"` does not depend on the context, so it is excluded). -/
def NotShear : LR → Prop
  | .shear _ _ => False
  | .missing => False
  | _ => True

/-- A shallow route label: a base label, or one shear level over a base label. -/
def Shallow : LR → Prop
  | .shear l _ => NotShear l
  | .missing => False
  | _ => True

/-- Boolean form, for the check of the fixed local blocks. -/
def notShearB : LR → Bool
  | .shear _ _ => false
  | .missing => false
  | _ => true

def shallowB : LR → Bool
  | .shear l _ => notShearB l
  | .missing => false
  | _ => true

theorem shallow_of_B {l : LR} (h : shallowB l = true) : Shallow l := by
  rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨l, k⟩ | _
  case shear =>
    rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨l, k⟩ | _
    all_goals first | trivial | exact absurd h (by simp [shallowB, notShearB])
  all_goals first | trivial | exact absurd h (by simp [shallowB])

/-- Every face label of the fixed local route blocks is shallow (fixed blocks, not a stock). -/
theorem allE_shallowB : (allE.all fun en =>
    (Tile.Section4.Round3.R5OutBtermLiftJ.dirs.all fun e =>
      match en.t e with | some l => shallowB l | none => true)) = true := by
  decide +kernel

theorem allE_shallow (en : Tile.Section4.Round3.R5Lift1RouteJ.EntR) (hen : en ∈ allE)
    (e : Direction 3) (l : LR) (hl : en.t e = some l) : Shallow l := by
  have h1 := List.all_eq_true.mp allE_shallowB en hen
  have h2 := List.all_eq_true.mp h1 e (Tile.Section4.Round3.R5OutBtermLiftJ.mem_dirs e)
  rw [hl] at h2
  exact shallow_of_B h2

theorem intercalate1 (s a : String) : String.intercalate s [a] = a := rfl
theorem intercalate2 (s a b : String) : String.intercalate s [a, b] = a ++ s ++ b := rfl
theorem intercalate3 (s a b c : String) :
    String.intercalate s [a, b, c] = a ++ s ++ b ++ s ++ c := rfl
theorem intercalate4 (s a b c d : String) :
    String.intercalate s [a, b, c, d] = a ++ s ++ b ++ s ++ c ++ s ++ d := rfl

/-- The spelling of a non-shear label. -/
theorem spellR_base (p : Parity) (k : RouteKey) (l : LR) (hl : NotShear l) :
    spellR p k l = spellWR (baseR p k) l := rfl

/-! ### Structural separation of the route spellings

Each shallow spelling is `tag ++ body` with a literal `tag` fixed by the label constructor
(`tagsR`, indexed by `codeR`); the twelve tags are pairwise prefix-incomparable (one finite
check over the literal tags).  Equal spellings therefore come from the same constructor, and
within one constructor the fields separate structurally: the parity letter, the phase word, the
numerals before a delimiter (`toDigits_append_cons`) and the key suffix.  No case split on the
parity or the key outside the launch label. -/

/-- If literal tags are pairwise prefix-incomparable, two tagged lists that agree carry the
same tag. -/
private theorem sepR_of_pairwise {tags : List (List Char)}
    (hpw : tags.Pairwise fun a b => ¬ a <+: b ∧ ¬ b <+: a)
    {i j : ℕ} (hi : i < tags.length) (hj : j < tags.length) {r r' : List Char}
    (h : tags[i] ++ r = tags[j] ++ r') : i = j := by
  by_cases hne : i = j
  · exact hne
  exfalso
  have h1 : tags[i] <+: tags[j] ++ r' := h ▸ List.prefix_append _ _
  have h2 : tags[j] <+: tags[j] ++ r' := List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix h1 h2 with h3 | h3
  · rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact (List.pairwise_iff_getElem.mp hpw i j hi hj hlt).1 h3
    · exact (List.pairwise_iff_getElem.mp hpw j i hj hi hlt).2 h3
  · rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact (List.pairwise_iff_getElem.mp hpw i j hi hj hlt).2 h3
    · exact (List.pairwise_iff_getElem.mp hpw j i hj hi hlt).1 h3

/-- The literal heads of the LIFT route spellings, indexed by `codeR`. -/
private def tagsR : List (List Char) :=
  ["c43-r1-reset-start[".toList, "c43-r1-edge[tail,".toList, "c43-r1-reset-tail-fork[".toList,
   "c43-r1-reset-lower[".toList, "c43-r1-edge[lower,".toList, "c43-r1-reset-west-in[".toList,
   "c43-r1-edge[west,".toList, "c43-r1-reset-arrive[".toList, "c43-r1-reset-upper[".toList,
   "c43-r1-edge[head,".toList, "c43-r1-north[".toList, "c43-r1-shear[".toList]

/-- The constructor code of a route label (its index in `tagsR`). -/
private def codeR : LR → ℕ
  | .resetStart => 0
  | .tailEdge _ => 1
  | .tailFork => 2
  | .lowerStart _ => 3
  | .lowerEdge _ _ => 4
  | .westIn => 5
  | .westEdge _ => 6
  | .westArrive => 7
  | .upperStart => 8
  | .headEdge _ => 9
  | .launch => 10
  | .shear _ _ => 11
  | .missing => 12

private theorem tagsR_pairwise : tagsR.Pairwise fun a b => ¬ a <+: b ∧ ¬ b <+: a := by
  decide

private theorem codeR_lt {l : LR} (hl : Shallow l) : codeR l < tagsR.length := by
  cases l <;> first | exact absurd hl id | (dsimp only [codeR, tagsR]; decide)

/-- Every shallow spelling starts with the head of its constructor. -/
private theorem spellR_tag (p : Parity) (k : RouteKey) (l : LR) (hl : Shallow l) :
    ∃ r, (spellR p k l).toList = tagsR[codeR l]'(codeR_lt hl) ++ r := by
  cases l <;> first
    | exact absurd hl id
    | (dsimp only [spellR, spellWR, baseR, tagsR, codeR, Tile.Section4.U4.LiftLft1R5Route.resetStart, Tile.Section4.U4.LiftLft1R5Route.tailEdge, Tile.Section4.U4.LiftLft1R5Route.tailFork, Tile.Section4.U4.LiftLft1R5Route.lowerStart, Tile.Section4.U4.LiftLft1R5Route.lowerEdge, Tile.Section4.U4.LiftLft1R5Route.westIn, Tile.Section4.U4.LiftLft1R5Route.westEdge, Tile.Section4.U4.LiftLft1R5Route.westArrive, Tile.Section4.U4.LiftLft1R5Route.upperStart, Tile.Section4.U4.LiftLft1R5Route.headEdge, Tile.Section4.U4.LiftLft1R5Route.nextLaunch, Tile.Section4.U4.LiftLft1R5Route.routeLabel, Tile.Section4.U4.LiftLft1R5Route.keyed, Tile.Section4.U4.LiftLft1R5Route.routeKeyName,
        Tile.Section4.U4.LiftLft1R5Shear.shearLabel,
        intercalate1, intercalate2, intercalate3, intercalate4]
       (try split) <;> simp <;> exact ⟨_, rfl⟩)

/-- Equal shallow spellings come from the same constructor. -/
private theorem codeR_eq {p p' : Parity} {k k' : RouteKey} {l l' : LR} (hl : Shallow l)
    (hl' : Shallow l') (h : (spellR p k l).toList = (spellR p' k' l').toList) :
    codeR l = codeR l' := by
  obtain ⟨r, hr⟩ := spellR_tag p k l hl
  obtain ⟨r', hr'⟩ := spellR_tag p' k' l' hl'
  exact sepR_of_pairwise tagsR_pairwise (codeR_lt hl) (codeR_lt hl') (hr ▸ hr' ▸ h)

private theorem shallowR_of_notShear {l : LR} (hl : NotShear l) : Shallow l := by
  cases l <;> first | exact absurd hl id | trivial

/-- The parity letter separates. -/
private theorem paritySpell_toList_append_inj (p p' : Parity) (r r' : List Char) :
    (Tile.Section4.U4.LiftLft1R5Spelling.paritySpell p).toList ++ r =
      (Tile.Section4.U4.LiftLft1R5Spelling.paritySpell p').toList ++ r' ↔ p = p' ∧ r = r' := by
  cases p <;> cases p' <;> dsimp only [Tile.Section4.U4.LiftLft1R5Spelling.paritySpell] <;> simp

/-- The key suffix separates. -/
private theorem routeKeyName_toList_inj (k k' : RouteKey) :
    (Tile.Section4.U4.LiftLft1R5Route.routeKeyName k).toList =
      (Tile.Section4.U4.LiftLft1R5Route.routeKeyName k').toList ↔ k = k' := by
  cases k <;> cases k' <;> dsimp only [Tile.Section4.U4.LiftLft1R5Route.routeKeyName] <;> simp

private theorem routeKeyName_toList_append_inj (k k' : RouteKey) (r r' : List Char) :
    (Tile.Section4.U4.LiftLft1R5Route.routeKeyName k).toList ++ r =
      (Tile.Section4.U4.LiftLft1R5Route.routeKeyName k').toList ++ r' ↔ k = k' ∧ r = r' := by
  cases k <;> cases k' <;> dsimp only [Tile.Section4.U4.LiftLft1R5Route.routeKeyName] <;> simp

/-- The lower-phase word separates. -/
private theorem phaseWordR_toList_append_inj (f f' : Bool) (r r' : List Char) :
    (if f then "first" else "middle").toList ++ r =
      (if f' then "first" else "middle").toList ++ r' ↔ f = f' ∧ r = r' := by
  cases f <;> cases f' <;> simp

/-- **Injectivity of the base (non-shear) route spelling.** -/
theorem spellR_inj_base (p p' : Parity) (k k' : RouteKey) (l l' : LR) (hl : NotShear l)
    (hl' : NotShear l')
    (h : (spellR p k l).toList = (spellR p' k' l').toList) : p = p' ∧ k = k' ∧ l = l' := by
  have hc := codeR_eq (shallowR_of_notShear hl) (shallowR_of_notShear hl') h
  rcases l with _ | i | _ | f | ⟨f, i⟩ | _ | i | _ | _ | i | _ | ⟨l, kk⟩ | _ <;>
  rcases l' with _ | i' | _ | f' | ⟨f', i'⟩ | _ | i' | _ | _ | i' | _ | ⟨l', kk'⟩ | _
  case launch.launch =>
    cases p <;> cases p' <;> cases k <;> cases k' <;>
      ((dsimp only [spellR, spellWR, baseR, Tile.Section4.U4.LiftLft1R5Route.nextLaunch,
          Tile.Section4.U4.LiftLft1R5Spelling.paritySpell,
          Tile.Section4.U4.DelayStructuralControl.Parity.flip] at h ⊢) <;>
        simp at h ⊢)
  all_goals first
    | exact absurd hl id
    | exact absurd hl' id
    | (dsimp only [codeR] at hc; omega)
    | ((dsimp only [spellR, spellWR, baseR, Tile.Section4.U4.LiftLft1R5Route.resetStart, Tile.Section4.U4.LiftLft1R5Route.tailEdge, Tile.Section4.U4.LiftLft1R5Route.tailFork, Tile.Section4.U4.LiftLft1R5Route.lowerStart, Tile.Section4.U4.LiftLft1R5Route.lowerEdge, Tile.Section4.U4.LiftLft1R5Route.westIn, Tile.Section4.U4.LiftLft1R5Route.westEdge, Tile.Section4.U4.LiftLft1R5Route.westArrive, Tile.Section4.U4.LiftLft1R5Route.upperStart, Tile.Section4.U4.LiftLft1R5Route.headEdge, Tile.Section4.U4.LiftLft1R5Route.nextLaunch, Tile.Section4.U4.LiftLft1R5Route.routeLabel, Tile.Section4.U4.LiftLft1R5Route.keyed,
         intercalate1, intercalate2, intercalate3, intercalate4] at h) <;>
       simp (disch := decide) [paritySpell_toList_append_inj, routeKeyName_toList_inj,
         routeKeyName_toList_append_inj, phaseWordR_toList_append_inj] at h ⊢ <;>
       first
         | exact h
         | (simp [h]; done)
         | tauto)


/-- **Injectivity of the route spelling on shallow labels.** -/
theorem spellR_inj (p p' : Parity) (k k' : RouteKey) (l l' : LR) (hl : Shallow l)
    (hl' : Shallow l') (h : spellR p k l = spellR p' k' l') : p = p' ∧ k = k' ∧ l = l' := by
  have h' := congrArg String.toList h
  have hc := codeR_eq hl hl' h'
  rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨a, i⟩ | _ <;>
  rcases l' with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨b, j⟩ | _
  all_goals first
    | exact absurd hl id
    | exact absurd hl' id
    | (dsimp only [codeR] at hc; omega)
    | exact spellR_inj_base p p' k k' _ _ trivial trivial h'
    | (have hs : (spellR p k a).toList ++ ',' :: (Nat.toDigits 10 i ++ [']']) =
          (spellR p' k' b).toList ++ ',' :: (Nat.toDigits 10 j ++ [']']) := by
          dsimp only [spellR, spellWR, Tile.Section4.U4.LiftLft1R5Shear.shearLabel] at h' ⊢
          simpa using h'
       obtain ⟨hab, rfl⟩ := rsplit_comma i j hs
       obtain ⟨rfl, rfl, rfl⟩ := spellR_inj_base p p' k k' a b hl hl' hab
       exact ⟨rfl, rfl, rfl⟩)

/-- Every face label of a reference route stock tile is a tagged shallow label. -/
theorem stock_label {t : PhysicalTile 3 GR} (ht : t ∈ stockR) {d : Direction 3} {a : GR}
    (ha : t d = some a) : ∃ p k l, a = (p, k, l) ∧ Shallow l := by
  obtain ⟨⟨p, k⟩, -, hpk⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨en, hen, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hpk)
  simp only [relabel] at ha
  cases hl : en.t d with
  | none => rw [hl] at ha; cases ha
  | some l =>
      rw [hl] at ha
      cases ha
      exact ⟨p, k, l, rfl, allE_shallow en hen d l hl⟩

/-- **The native route spelling is faithful across faces** on the reference stock, every turn. -/
theorem spellFaithful_routeSys (r : ℕ) :
    SpellFaithful routeSys (fun l => renderR r (spellGR l)) (· ∈ routeSys.tileSet) := by
  intro u hu e t ht h
  cases ha : t e.opposite with
  | none =>
      cases hb : u e with
      | none => rfl
      | some b => rw [ha, hb] at h; cases h
  | some a =>
      cases hb : u e with
      | none => rw [ha, hb] at h; cases h
      | some b =>
          rw [ha, hb] at h
          have hg := renderR_injective r (Option.some.inj h)
          obtain ⟨p, k, l, rfl, hl⟩ := stock_label ht ha
          obtain ⟨p', k', l', rfl, hl'⟩ := stock_label hu hb
          obtain ⟨rfl, rfl, rfl⟩ := spellR_inj p p' k k' l l' hl hl' hg
          rfl

end Tile.Section4.Round3.R5SpellFaithful

#print axioms Tile.Section4.Round3.R5SpellFaithful.split_delim
#print axioms Tile.Section4.Round3.R5SpellFaithful.rsplit_comma
#print axioms Tile.Section4.Round3.R5SpellFaithful.renderR_injective
#print axioms Tile.Section4.Round3.R5SpellFaithful.spellR_inj_base
#print axioms Tile.Section4.Round3.R5SpellFaithful.spellR_inj
#print axioms Tile.Section4.Round3.R5SpellFaithful.spellFaithful_routeSys