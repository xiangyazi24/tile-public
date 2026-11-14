/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.CombStmt
import Tile.MW17.Lemmas.SPrep
import Tile.MW17.Lemmas.SKey
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.RelClasses
set_option autoImplicit false
set_option relaxedAutoImplicit false


namespace MW17.Comb

open Tile Tile.ATAM Tile.ATAM.Paths Tile.Geometry
open MW17 MW17.Profile MW17.LemmaS

variable {Label : Type*} [DecidableEq Label]

noncomputable section

open Classical

abbrev Path (Label : Type*) := List (PTile Label)
abbrev Raw (Label : Type*) := RawAssembly 2 (GluePort Label)

/-! ## 1. Fixed records and a uniform key width -/

/-- The fixed record chosen from `hrec`. -/
def recOf {S : System 2 Label} {m : ℕ+}
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (P : Path Label) (hP : HSuccessful S m P) : Record S m P :=
  Classical.choice (hrec P hP)

/-- Total record data, with a dummy value off `PU`. -/
def recData {S : System 2 Label} {m : ℕ+}
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P)) :
    Path Label → Side × ℕ × Path Label := fun P =>
  if hP : HSuccessful S m P then
    let R := recOf hrec P hP
    (R.s, R.k, R.D)
  else
    (.plus, 0, [])

@[simp] theorem recData_of_hsucc {S : System 2 Label} {m : ℕ+}
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    {P : Path Label} (hP : HSuccessful S m P) :
    recData hrec P =
      ((recOf hrec P hP).s, (recOf hrec P hP).k, (recOf hrec P hP).D) := by
  simp only [recData, dif_pos hP]

@[simp] theorem recPrefix_of_hsucc {S : System 2 Label} {m : ℕ+}
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    {P : Path Label} (hP : HSuccessful S m P) :
    MinDepth.recPrefix (recData hrec) P = Epre (recOf hrec P hP) := by
  simp [MinDepth.recPrefix, Epre, recData, hP]

@[simp] theorem depth_of_hsucc {S : System 2 Label} {m : ℕ+}
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    {P : Path Label} (hP : HSuccessful S m P) :
    MinDepth.depth (ell2 S m) (recData hrec) P = tdep (recOf hrec P hP) := by
  simp [MinDepth.depth, tdep, recData, hP]

/-- Every record branch has at least the retained tile and the omitted closing tile. -/
theorem rec_two {S : System 2 Label} {m : ℕ+} {P : Path Label}
    (R : Record S m P) : 2 ≤ R.D.length := by
  have hv := SPrep.rec_visE R
  have hl := SPrep.rec_len R
  unfold Visible HasGlue at hv
  omega

/-- The full record prefix reaches index `k+1`. -/
theorem recPrefix_k2 {S : System 2 Label} {m : ℕ+} {P : Path Label}
    (R : Record S m P) : R.k + 2 ≤ (Epre R).length := by
  have hD := rec_two R
  have hl := SPrep.rec_len R
  unfold Epre
  omega

/-- Maximum chosen record depth over the finite set `PU`. -/
def keyWidth {S : System 2 Label} {m : ℕ+}
    (hfin : {P : Path Label | HSuccessful S m P}.Finite)
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P)) : ℕ :=
  hfin.toFinset.sup fun P =>
    if hP : HSuccessful S m P then tdep (recOf hrec P hP) else 0

theorem depth_le_keyWidth {S : System 2 Label} {m : ℕ+}
    (hfin : {P : Path Label | HSuccessful S m P}.Finite)
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    {P : Path Label} (hP : HSuccessful S m P) :
    tdep (recOf hrec P hP) ≤ keyWidth hfin hrec := by
  have hm : P ∈ hfin.toFinset := by simpa using hP
  have hs := Finset.le_sup
    (f := fun Q => if hQ : HSuccessful S m Q then tdep (recOf hrec Q hQ) else 0) hm
  simpa [keyWidth, hP] using hs

/-! ## 2. The order used by `MIN-DEPTH` -/

private theorem lexRev_trans {a b c : List (WithTop ℤ)}
    (hab : List.Lex (fun x y : WithTop ℤ => y < x) a b)
    (hbc : List.Lex (fun x y : WithTop ℤ => y < x) b c) :
    List.Lex (fun x y : WithTop ℤ => y < x) a c := by
  exact List.lex_trans (fun h₁ h₂ => h₂.trans h₁) hab hbc

/-- Trichotomy of reverse lexicographic order on equal-length lists. -/
private theorem lexRev_trichotomy :
    ∀ (a b : List (WithTop ℤ)), a.length = b.length →
      a = b ∨
      List.Lex (fun x y : WithTop ℤ => y < x) a b ∨
      List.Lex (fun x y : WithTop ℤ => y < x) b a
  | [], [], _ => Or.inl rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
      have hlen : xs.length = ys.length := by simpa using h
      rcases lt_trichotomy x y with hxy | hxy | hyx
      · exact Or.inr (Or.inr (List.Lex.rel hxy))
      · subst y
        rcases lexRev_trichotomy xs ys hlen with e | h | h
        · exact Or.inl (congrArg (List.cons x) e)
        · exact Or.inr (Or.inl (List.Lex.cons h))
        · exact Or.inr (Or.inr (List.Lex.cons h))
      · exact Or.inr (Or.inl (List.Lex.rel hyx))

private theorem keyBefore_trans {x2 : ℤ} {w : ℕ} {P Q R : Path Label}
    (hPQ : KeyBefore x2 w P Q) (hQR : KeyBefore x2 w Q R) :
    KeyBefore x2 w P R := by
  unfold KeyBefore at hPQ hQR ⊢
  exact lexRev_trans hPQ hQR

private theorem key_trichotomy (x2 : ℤ) (w : ℕ) (P Q : Path Label) :
    key x2 w P = key x2 w Q ∨ KeyBefore x2 w P Q ∨ KeyBefore x2 w Q P := by
  apply lexRev_trichotomy
  rw [key_length, key_length]

private theorem before_irrefl (x2 : ℤ) (w : ℕ) (P : Path Label) :
    ¬ Before x2 w WellOrderingRel P P := by
  rintro (h | ⟨_, h⟩)
  · exact SKey.lex_irrefl _ h
  · exact (irrefl_of WellOrderingRel P) h

private theorem before_trans {x2 : ℤ} {w : ℕ} {P Q R : Path Label}
    (hPQ : Before x2 w WellOrderingRel P Q)
    (hQR : Before x2 w WellOrderingRel Q R) :
    Before x2 w WellOrderingRel P R := by
  rcases hPQ with hPQ | ⟨ePQ, tPQ⟩
  · rcases hQR with hQR | ⟨eQR, _⟩
    · exact Or.inl (keyBefore_trans hPQ hQR)
    · left
      unfold KeyBefore at hPQ ⊢
      rwa [← eQR]
  · rcases hQR with hQR | ⟨eQR, tQR⟩
    · left
      unfold KeyBefore at hQR ⊢
      rwa [ePQ]
    · exact Or.inr ⟨ePQ.trans eQR, _root_.trans tPQ tQR⟩

private theorem before_total {x2 : ℤ} {w : ℕ} {P Q : Path Label} (hne : P ≠ Q) :
    Before x2 w WellOrderingRel P Q ∨ Before x2 w WellOrderingRel Q P := by
  rcases key_trichotomy x2 w P Q with e | h | h
  · rcases trichotomous_of WellOrderingRel P Q with h | h | h
    · exact Or.inl (Or.inr ⟨e, h⟩)
    · exact absurd h hne
    · exact Or.inr (Or.inr ⟨e.symm, h⟩)
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl h)

/-- A finite nonempty set has a first element for any strict total relation. -/
private theorem finset_first {α : Type*} (r : α → α → Prop)
    (htrans : ∀ {a b c}, r a b → r b c → r a c)
    (htri : ∀ a b, r a b ∨ a = b ∨ r b a) :
    ∀ (s : Finset α), s.Nonempty →
      ∃ a ∈ s, ∀ b ∈ s, b ≠ a → r a b := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro h; simp at h
  | insert a s ha ih =>
      intro h
      by_cases hs : s.Nonempty
      · obtain ⟨b, hb, hfirst⟩ := ih hs
        rcases htri a b with hab | hab | hba
        · refine ⟨a, by simp, ?_⟩
          intro c hc hca
          rcases (by simpa using hc : c = a ∨ c ∈ s) with rfl | hcs
          · exact (hca rfl).elim
          · by_cases hcb : c = b
            · subst c; exact hab
            · exact htrans hab (hfirst c hcs hcb)
        · subst a
          refine ⟨b, by simp [hb], ?_⟩
          intro c hc hcb
          rcases (by simpa using hc : c = b ∨ c ∈ s) with rfl | hcs
          · exact (hcb rfl).elim
          · exact hfirst c hcs hcb
        · refine ⟨b, by simp [hb], ?_⟩
          intro c hc hcb
          rcases (by simpa using hc : c = a ∨ c ∈ s) with rfl | hcs
          · exact hba
          · exact hfirst c hcs hcb
      · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst s
        refine ⟨a, by simp, ?_⟩
        intro b hb hba
        have : b = a := by simpa using hb
        exact (hba this).elim

private theorem finite_first {x2 : ℤ} {w : ℕ} {A : Set (Path Label)}
    (hA : A.Finite) (hne : A.Nonempty) :
    ∃ L, MinDepth.IsFirst x2 w WellOrderingRel A L := by
  classical
  have hne' : hA.toFinset.Nonempty := by simpa using hne
  obtain ⟨L, hL, hfirst⟩ := finset_first
    (Before x2 w WellOrderingRel)
    (fun h₁ h₂ => before_trans h₁ h₂)
    (fun P Q => by
      by_cases e : P = Q
      · exact Or.inr (Or.inl e)
      · rcases before_total (x2 := x2) (w := w) e with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h))
    hA.toFinset hne'
  refine ⟨L, ?_, ?_⟩
  · simpa using hL
  · intro Q hQ hneQL
    exact hfirst Q (by simpa using hQ) hneQL

/-! ## 3. `pick`: existence and specification -/

private theorem live_finite {S : System 2 Label} {m : ℕ+}
    (hfin : {P : Path Label | HSuccessful S m P}.Finite)
    (α : Raw Label) : (MinDepth.Live S m α).Finite :=
  hfin.subset fun _ h => h.1

private theorem cand_finite {S : System 2 Label} {m : ℕ+} {x2 : ℤ}
    {rec : Path Label → Side × ℕ × Path Label}
    (hfin : {P : Path Label | HSuccessful S m P}.Finite)
    (α : Raw Label) (L : Path Label) :
    (MinDepth.Cand S m x2 rec α L).Finite :=
  (live_finite hfin α).subset fun _ h => h.1

private theorem first_live_exists {S : System 2 Label} {m : ℕ+} {x2 : ℤ} {w : ℕ}
    (hfin : {P : Path Label | HSuccessful S m P}.Finite)
    {α : Raw Label} (hne : (MinDepth.Live S m α).Nonempty) :
    ∃ L, MinDepth.IsFirst x2 w WellOrderingRel (MinDepth.Live S m α) L :=
  finite_first (live_finite hfin α) hne

private theorem pick_exists_of_live {S : System 2 Label} {m : ℕ+} {x2 : ℤ} {w : ℕ}
    {rec : Path Label → Side × ℕ × Path Label}
    (hfin : {P : Path Label | HSuccessful S m P}.Finite)
    {α : Raw Label} (hne : (MinDepth.Live S m α).Nonempty) :
    ∃ P L,
      MinDepth.pick S m x2 w WellOrderingRel rec α = some P ∧
      MinDepth.IsFirst x2 w WellOrderingRel (MinDepth.Live S m α) L ∧
      P ∈ MinDepth.Cand S m x2 rec α L ∧
      ∀ Q ∈ MinDepth.Cand S m x2 rec α L,
        MinDepth.depth x2 rec P ≤ MinDepth.depth x2 rec Q := by
  classical
  have hf : ∃ L, MinDepth.IsFirst x2 w WellOrderingRel (MinDepth.Live S m α) L :=
    first_live_exists hfin hne
  have hLcand : hf.choose ∈ MinDepth.Cand S m x2 rec α hf.choose :=
    ⟨hf.choose_spec.1, inClass_refl x2 hf.choose (MinDepth.depth x2 rec hf.choose)⟩
  have hcf : (MinDepth.Cand S m x2 rec α hf.choose).Finite :=
    cand_finite hfin α hf.choose
  obtain ⟨P, hPcand, hPmin⟩ := Set.exists_min_image
    (MinDepth.Cand S m x2 rec α hf.choose)
    (MinDepth.depth x2 rec) hcf ⟨hf.choose, hLcand⟩
  have hm : ∃ P ∈ MinDepth.Cand S m x2 rec α hf.choose,
      ∀ Q ∈ MinDepth.Cand S m x2 rec α hf.choose,
        MinDepth.depth x2 rec P ≤ MinDepth.depth x2 rec Q :=
    ⟨P, hPcand, hPmin⟩
  refine ⟨hm.choose, hf.choose, ?_, hf.choose_spec, hm.choose_spec.1, hm.choose_spec.2⟩
  unfold MinDepth.pick
  rw [dif_pos hf, dif_pos hm]

private theorem pick_spec_of_eq_some {S : System 2 Label} {m : ℕ+} {x2 : ℤ} {w : ℕ}
    {rec : Path Label → Side × ℕ × Path Label} {α : Raw Label} {P : Path Label}
    (hpick : MinDepth.pick S m x2 w WellOrderingRel rec α = some P) :
    ∃ L,
      MinDepth.IsFirst x2 w WellOrderingRel (MinDepth.Live S m α) L ∧
      P ∈ MinDepth.Cand S m x2 rec α L ∧
      ∀ Q ∈ MinDepth.Cand S m x2 rec α L,
        MinDepth.depth x2 rec P ≤ MinDepth.depth x2 rec Q := by
  classical
  unfold MinDepth.pick at hpick
  split at hpick
  next hf =>
    split at hpick
    next hm =>
      have e : hm.choose = P := Option.some.inj hpick
      subst P
      exact ⟨hf.choose, hf.choose_spec, hm.choose_spec.1, hm.choose_spec.2⟩
    next _ => simp at hpick
  next _ => simp at hpick

/-! ## 4. The stage sequence and elementary monotonicity -/

abbrev Stage {S : System 2 Label} (m : ℕ+)
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (w n : ℕ) : Raw Label :=
  MinDepth.stage S m (ell2 S m) w WellOrderingRel (recData hrec) n

abbrev PickAt {S : System 2 Label} (m : ℕ+)
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (w n : ℕ) : Option (Path Label) :=
  MinDepth.pick S m (ell2 S m) w WellOrderingRel (recData hrec) (Stage m hrec w n)

abbrev LiveAt {S : System 2 Label} (m : ℕ+)
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (w n : ℕ) : Set (Path Label) :=
  MinDepth.Live S m (Stage m hrec w n)

def SelectedAt {S : System 2 Label} (m : ℕ+)
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (w n : ℕ) (P : Path Label) : Prop :=
  PickAt m hrec w n = some P

private theorem subconfig_refl (α : Raw Label) :
    Configuration.IsSubconfiguration α α := fun _ _ h => h

private theorem subconfig_trans {α β γ : Raw Label}
    (hαβ : Configuration.IsSubconfiguration α β)
    (hβγ : Configuration.IsSubconfiguration β γ) :
    Configuration.IsSubconfiguration α γ :=
  fun p t h => hβγ p t (hαβ p t h)

private theorem stage_sub_stage {S : System 2 Label} {m : ℕ+}
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (w : ℕ) {a b : ℕ} (hab : a ≤ b) :
    Configuration.IsSubconfiguration (Stage m hrec w a) (Stage m hrec w b) := by
  induction b, hab using Nat.le_induction with
  | base => exact subconfig_refl _
  | succ b _ ih =>
      exact subconfig_trans ih
        (MinDepth.stage_mono S m (ell2 S m) w WellOrderingRel (recData hrec) b)

private theorem conflicts_mono {P : Path Label} {α β : Raw Label}
    (hαβ : Configuration.IsSubconfiguration α β)
    (h : ConflictsWith P α) : ConflictsWith P β := by
  rcases h with ⟨a, ha, t, hat, hne⟩
  exact ⟨a, ha, t, hαβ a.1 t hat, hne⟩

private theorem live_of_later {S : System 2 Label} {m : ℕ+}
    {P : Path Label} {α β : Raw Label}
    (hαβ : Configuration.IsSubconfiguration α β)
    (hP : P ∈ MinDepth.Live S m β) : P ∈ MinDepth.Live S m α := by
  refine ⟨hP.1, ?_⟩
  intro hc
  exact hP.2 (conflicts_mono hαβ hc)

private theorem live_stage_mono {S : System 2 Label} {m : ℕ+}
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (w : ℕ) {a b : ℕ} (hab : a ≤ b) :
    LiveAt m hrec w b ⊆ LiveAt m hrec w a :=
  fun _ hP => live_of_later (stage_sub_stage hrec w hab) hP

/-! ## 5. Producible, low states realizing every stage -/

private theorem stage_state {S : System 2 Label} (htemp : S.TemperatureOne) {m : ℕ+}
    (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m)
    (hfin : {P : Path Label | HSuccessful S m P}.Finite)
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (hRep : StmtReplay S m) (w : ℕ) :
    ∀ n, ∃ β : S.State,
      S.Producible β ∧ β.1 = Stage m hrec w n ∧
      ∀ p ∈ β.1.support, p 1 < hHeight m
  | 0 => by
      refine ⟨S.seedState, S.seed_producible, rfl, ?_⟩
      intro p hp
      exact hbelow p hp
  | n + 1 => by
      obtain ⟨β, hβprod, hβraw, hβlow⟩ := stage_state htemp hbelow hfin hrec hRep w n
      cases hpick : PickAt m hrec w n with
      | none =>
          refine ⟨β, hβprod, ?_, hβlow⟩
          simpa [Stage, PickAt, MinDepth.stage, hpick] using hβraw
      | some P =>
          obtain ⟨L, hfirst, hPcand, hleast⟩ :=
            pick_spec_of_eq_some (x2 := ell2 S m) (w := w)
              (rec := recData hrec) hpick
          have hP : HSuccessful S m P := hPcand.1.1
          have hE : GrowsFrom S S.seedState (MinDepth.recPrefix (recData hrec) P) := by
            rw [recPrefix_of_hsucc hrec hP]
            exact SPrep.rec_grows (recOf hrec P hP)
          have hElow : NowhereHSuccessful m (MinDepth.recPrefix (recData hrec) P) := by
            rw [recPrefix_of_hsucc hrec hP]
            exact (recOf hrec P hP).low
          obtain ⟨β', hβ'prod, hβ'raw, hβ'low⟩ :=
            hRep htemp hbelow hβprod hβlow hE hElow
          refine ⟨β', hβ'prod, ?_, hβ'low⟩
          calc
            β'.1 = replayAsm β.1 (MinDepth.recPrefix (recData hrec) P) := hβ'raw
            _ = replayAsm (Stage m hrec w n) (MinDepth.recPrefix (recData hrec) P) := by rw [hβraw]
            _ = Stage m hrec w (n + 1) := by
              simp [Stage, PickAt, MinDepth.stage, hpick]

/-! ## 6. The precise strong-induction invariant -/

/-- The witnesses selected by `pick` at stage `n`. -/
def SelectionData {S : System 2 Label} {m : ℕ+}
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (w n : ℕ) (P : Path Label) : Prop :=
  ∃ L,
    MinDepth.IsFirst (ell2 S m) w WellOrderingRel (LiveAt m hrec w n) L ∧
    P ∈ MinDepth.Cand S m (ell2 S m) (recData hrec) (Stage m hrec w n) L ∧
    ∀ Q ∈ MinDepth.Cand S m (ell2 S m) (recData hrec) (Stage m hrec w n) L,
      MinDepth.depth (ell2 S m) (recData hrec) P ≤
        MinDepth.depth (ell2 S m) (recData hrec) Q

/-- Claim 1 for the path selected from stage `n`. -/
def ClaimOne {S : System 2 Label} {m : ℕ+}
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (w n : ℕ) (P : Path Label) : Prop :=
  ConflictsWith P (Stage m hrec w (n + 1)) ∧
  (recData hrec P).2.1 + 2 ≤
    (replayed (Stage m hrec w n) (MinDepth.recPrefix (recData hrec) P)).length

/-- Claim 2 for the path selected from stage `n`. -/
def ClaimTwo {S : System 2 Label} {m : ℕ+}
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (w n : ℕ) (P : Path Label) : Prop :=
  ∀ r, n + 1 ≤ r → ∀ X,
    X ∈ LiveAt m hrec w r →
    ¬ InClass (ell2 S m) P (MinDepth.depth (ell2 S m) (recData hrec) P) X

/-- Every occupied nonseed cell of stage `n` came from an earlier replayed prefix. -/
def Provenance {S : System 2 Label} {m : ℕ+}
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (w n : ℕ) : Prop :=
  ∀ p t, Stage m hrec w n p = some t →
    S.seed p = some t ∨
    ∃ j < n, ∃ P,
      SelectedAt m hrec w j P ∧
      (p, t) ∈ replayed (Stage m hrec w j) (MinDepth.recPrefix (recData hrec) P)

/-- The paper's simultaneous induction: all earlier selections carry their first-path and
least-depth witnesses, Claim 1, Claim 2, and the current-stage provenance invariant. -/
def RunInv {S : System 2 Label} {m : ℕ+}
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (w n : ℕ) : Prop :=
  (∀ j, j < n → ∀ P, SelectedAt m hrec w j P →
      SelectionData hrec w j P ∧ ClaimOne hrec w j P ∧ ClaimTwo hrec w j P) ∧
  Provenance hrec w n

/-! ## 6.1 Core-induction adapters -/

/-- Converse of `TypedWord.asm_of_mem`. -/
private theorem asm_eq_some_mem {F : Path Label} {p : Pos}
    {t : TileType 2 (GluePort Label)}
    (hnd : (TypedWord.positions F).Nodup)
    (h : TypedWord.asm F p = some t) : (p, t) ∈ F := by
  have _ := hnd
  exact TypedWord.mem_of_asm_eq_some h

private theorem exists_tl_eq_of_mem {a : PTile Label} :
    ∀ {F : Path Label}, a ∈ F → ∃ i, i < F.length ∧ tl F i = a
  | [], h => by simp at h
  | b :: F, h => by
      simp only [List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨0, by simp, rfl⟩
      · obtain ⟨i, hi, hit⟩ := exists_tl_eq_of_mem h
        refine ⟨i + 1, by simp; omega, ?_⟩
        simpa [tl] using hit

private theorem tl_eq_of_prefix {F E : Path Label} (hFE : F <+: E)
    {i : ℕ} (hi : i < F.length) : tl E i = tl F i := by
  obtain ⟨T, hT⟩ := hFE
  calc
    tl E i = tl (F ++ T) i := by rw [hT]
    _ = tl F i := SKey.tl_prefix hi

private theorem replayed_isPath {S : System 2 Label} {α : Raw Label} {E : Path Label}
    (hE : IsPath S E) : IsPath S (replayed α E) := by
  obtain ⟨T, hT⟩ := replayed_prefix α E
  have h : IsPath S (replayed α E ++ T) := by
    rw [hT]
    exact hE
  exact SKey.isPath_prefix h

private theorem stage_succ_of_selected {S : System 2 Label} {m : ℕ+}
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (w n : ℕ) {P : Path Label} (hs : SelectedAt m hrec w n P) :
    Stage m hrec w (n + 1) =
      replayAsm (Stage m hrec w n) (MinDepth.recPrefix (recData hrec) P) := by
  unfold SelectedAt at hs
  change
    (match PickAt m hrec w n with
      | none => Stage m hrec w n
      | some Q => replayAsm (Stage m hrec w n) (MinDepth.recPrefix (recData hrec) Q)) = _
  rw [hs]

private theorem stage_succ_of_none {S : System 2 Label} {m : ℕ+}
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (w n : ℕ) (hpick : PickAt m hrec w n = none) :
    Stage m hrec w (n + 1) = Stage m hrec w n := by
  change
    (match PickAt m hrec w n with
      | none => Stage m hrec w n
      | some Q => replayAsm (Stage m hrec w n) (MinDepth.recPrefix (recData hrec) Q)) = _
  rw [hpick]

private theorem record_depth_le_width {S : System 2 Label} {m : ℕ+}
    (hfin : {P : Path Label | HSuccessful S m P}.Finite)
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (w : ℕ) (hw : w = keyWidth hfin hrec) {P : Path Label}
    (hP : HSuccessful S m P) : tdep (recOf hrec P hP) ≤ w := by
  rw [hw]
  exact depth_le_keyWidth hfin hrec hP

private theorem replay_stops_of_conflict {S : System 2 Label} {α : Raw Label}
    {E Y : Path Label} (hE : IsPath S E)
    (hconf : ConflictsWith Y (TypedWord.asm E))
    (hcomp : ¬ ConflictsWith Y (replayAsm α E)) :
    (replayed α E).length < E.length := by
  by_contra hn
  have hge : E.length ≤ (replayed α E).length := Nat.le_of_not_gt hn
  obtain ⟨T, hT⟩ := replayed_prefix α E
  have hle : (replayed α E).length ≤ E.length := by
    have h := congrArg List.length hT
    rw [List.length_append] at h
    omega
  have heq : (replayed α E).length = E.length := Nat.le_antisymm hle hge
  rcases hconf with ⟨a, ha, t, hat, hne⟩
  have hmem : (a.1, t) ∈ E :=
    asm_eq_some_mem (GrowsProduced.nodup_positions hE) hat
  obtain ⟨r, hr, htl⟩ := exists_tl_eq_of_mem hmem
  have hrF : r < (replayed α E).length := by omega
  apply hcomp
  refine ⟨a, ha, t, ?_, hne⟩
  have hplace := SKey.replayAsm_of_lt hE hrF
  simpa [ps, htl] using hplace

private theorem replay_length_of_conflict {S : System 2 Label} {m : ℕ+}
    {P : Path Label} (R : Record S m P) {α : Raw Label}
    (hP : HSuccessful S m P) (hlive : ¬ ConflictsWith P α)
    (hconf : ConflictsWith P (replayAsm α (Epre R))) :
    R.k + 2 ≤ (replayed α (Epre R)).length := by
  by_contra hshort
  have hlen : (replayed α (Epre R)).length ≤ R.k + 1 := by omega
  rcases hconf with ⟨a, ha, t, hat, hne⟩
  unfold replayAsm at hat
  cases hα : α a.1 with
  | none =>
      simp only [hα] at hat
      have hFpath : IsPath S (replayed α (Epre R)) :=
        replayed_isPath (SPrep.rec_path R)
      have hmem : (a.1, t) ∈ replayed α (Epre R) :=
        asm_eq_some_mem (GrowsProduced.nodup_positions hFpath) hat
      obtain ⟨r, hr, htlF⟩ := exists_tl_eq_of_mem hmem
      have hrk : r ≤ R.k := by omega
      have htlP : tl P r = (a.1, t) :=
        calc
          tl P r = tl (Epre R) r := (SPrep.rec_tl_le R hrk).symm
          _ = tl (replayed α (Epre R)) r :=
            tl_eq_of_prefix (replayed_prefix α (Epre R)) hr
          _ = (a.1, t) := htlF
      obtain ⟨i, hi, htli⟩ := exists_tl_eq_of_mem ha
      have hir : i = r := by
        apply hP.1.1.2 i r hi (by have hk := SPrep.rec_kP R; omega)
        simp [ps, htli, htlP]
      subst i
      have hae : a = (a.1, t) := htli.symm.trans htlP
      have hatype : a.2 = t := congrArg Prod.snd hae
      exact hne hatype.symm
  | some x =>
      simp only [hα] at hat
      have hxt : x = t := by simpa using hat
      apply hlive
      refine ⟨a, ha, x, hα, ?_⟩
      intro hxa
      apply hne
      rw [← hxt]
      exact hxa

private theorem selected_replayed_held {S : System 2 Label} {m : ℕ+}
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (w : ℕ) {j r : ℕ} {P : Path Label}
    (hs : SelectedAt m hrec w j P) (hP : HSuccessful S m P)
    (hjr : j + 1 ≤ r) :
    ∀ a ∈ replayed (Stage m hrec w j) (MinDepth.recPrefix (recData hrec) P),
      Stage m hrec w r a.1 = some a.2 := by
  intro a ha
  obtain ⟨i, hi, htlF⟩ := exists_tl_eq_of_mem ha
  have hEpath : IsPath S (MinDepth.recPrefix (recData hrec) P) := by
    rw [recPrefix_of_hsucc hrec hP]
    exact SPrep.rec_path (recOf hrec P hP)
  have htlE : tl (MinDepth.recPrefix (recData hrec) P) i = a :=
    (tl_eq_of_prefix (replayed_prefix (Stage m hrec w j)
      (MinDepth.recPrefix (recData hrec) P)) hi).trans htlF
  have hhere : Stage m hrec w (j + 1) a.1 = some a.2 := by
    rw [stage_succ_of_selected hrec w j hs]
    have hplace := SKey.replayAsm_of_lt hEpath hi
    simpa [ps, htlE] using hplace
  exact (stage_sub_stage hrec w hjr) a.1 a.2 hhere

private theorem keyBefore_of_orientation {x2 : ℤ} {w t : ℕ}
    {P L Q : Path Label} (ht : 1 ≤ t) (hLP : InClass x2 P t L)
    (hy : y x2 Q 1 = y x2 P 1)
    (hQ : eps x2 Q = .plus) (hP : eps x2 P = .minus) :
    KeyBefore x2 w Q L := by
  unfold KeyBefore
  refine SKey.lex_of_diff (key x2 w Q) (key x2 w L) 1 ?_
    _ _ (SKey.key_get1 x2 w Q) (SKey.key_get1 x2 w L) ?_
  · intro j hj
    have hj0 : j = 0 := by omega
    subst j
    rw [SKey.key_get0, SKey.key_get0, hy, hLP.2 1 le_rfl ht]
  · show code (eps x2 L) < code (eps x2 Q)
    rw [hLP.1, hP, hQ]
    simp [code]

/-- Paper §8(a)--(d): an earlier selected record differs from the current one at an admissible
height/orientation entry in the direction required by Lemma S. -/
private theorem prior_entry {S : System 2 Label} {m : ℕ+}
    (hfin : {P : Path Label | HSuccessful S m P}.Finite)
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (w : ℕ) (hw : w = keyWidth hfin hrec) {n j : ℕ}
    (hInv : RunInv hrec w n) (hj : j < n)
    {P P' : Path Label} (hs : SelectedAt m hrec w n P)
    (hP : HSuccessful S m P) (hsel : SelectionData hrec w n P)
    (hs' : SelectedAt m hrec w j P') (hP' : HSuccessful S m P') :
    OrientEntry (recOf hrec P hP) (recOf hrec P' hP') ∨
      ∃ s1, LineEntry (recOf hrec P hP) (recOf hrec P' hP') s1 := by
  set R : Record S m P := recOf hrec P hP with hRdef
  set R' : Record S m P' := recOf hrec P' hP' with hRdef'
  have e1 : tdep R = tdep (recOf hrec P hP) := rfl
  have e2 : tdep R' = tdep (recOf hrec P' hP') := rfl
  obtain ⟨L, hfirst, hPcand, hleast⟩ := hsel
  obtain ⟨hsel', hC1', hC2'⟩ := hInv.1 j hj P' hs'
  obtain ⟨L', hfirst', hPcand', hleast'⟩ := hsel'
  have ht : 1 ≤ tdep R := SKey.depth_pos (SPrep.rec_beyond R)
  have ht' : 1 ≤ tdep R' := SKey.depth_pos (SPrep.rec_beyond R')
  have htw' : tdep R' ≤ w := by
    rw [hw]
    exact depth_le_keyWidth hfin hrec hP'
  have hclass : InClass (ell2 S m) P (tdep R) L := by
    have h := hPcand.2
    rw [depth_of_hsucc hrec hP] at h
    exact h
  have hclass' : InClass (ell2 S m) P' (tdep R') L' := by
    have h := hPcand'.2
    rw [depth_of_hsucc hrec hP'] at h
    exact h
  have hPj : P ∈ LiveAt m hrec w j :=
    live_stage_mono hrec w (show j ≤ n by omega) hPcand.1

  rcases lt_trichotomy (y (ell2 S m) P 1) (y (ell2 S m) P' 1) with hlt | heq | hgt
  · right
    refine ⟨1, by
      refine ⟨le_rfl, ht, ht', ?_, ?_, hlt⟩
      · intro h; omega
      · intro s hs1 hslt; omega⟩
  · by_cases heps : R'.s = R.s
    · by_cases hdiff : ∃ s, 2 ≤ s ∧ s ≤ min (tdep R) (tdep R') ∧
          y (ell2 S m) P' s ≠ y (ell2 S m) P s
      · generalize hs1eq : Nat.find hdiff = s1
        have hs1spec : 2 ≤ s1 ∧ s1 ≤ min (tdep R) (tdep R') ∧
            y (ell2 S m) P' s1 ≠ y (ell2 S m) P s1 := by
          rw [← hs1eq]
          exact Nat.find_spec hdiff
        have hprev : ∀ s, 1 ≤ s → s < s1 →
            y (ell2 S m) P' s = y (ell2 S m) P s := by
          intro s hspos hslt
          by_cases hsone : s = 1
          · subst s; exact heq.symm
          · have hs2 : 2 ≤ s := by omega
            by_contra hne
            have hsu : s ≤ min (tdep R) (tdep R') := by omega
            have hmin : s1 ≤ s := by
              rw [← hs1eq]
              exact Nat.find_min' hdiff ⟨hs2, hsu, hne⟩
            omega
        rcases lt_trichotomy (y (ell2 S m) P s1)
            (y (ell2 S m) P' s1) with hlt | heq1 | hgt1
        · right
          refine ⟨s1, ?_⟩
          refine ⟨by omega,
            hs1spec.2.1.trans (min_le_left _ _),
            hs1spec.2.1.trans (min_le_right _ _),
            fun _ => heps, hprev, hlt⟩
        · exact (hs1spec.2.2 heq1.symm).elim
        · have hepsPP' : eps (ell2 S m) P = eps (ell2 S m) P' := by
            calc
              eps (ell2 S m) P = R.s := SPrep.rec_eps R
              _ = R'.s := heps.symm
              _ = eps (ell2 S m) P' := (SPrep.rec_eps R').symm
          have hb : KeyBefore (ell2 S m) w P L' :=
            SKey.keyBefore_of_profile (r := s1) htw' hclass'
              (by omega)
              (hs1spec.2.1.trans (min_le_right _ _))
              (fun s hs hslt => (hprev s hs hslt).symm)
              (fun _ => hepsPP') hgt1
          exact (SKey.not_live hfirst' hPj hb).elim
      · have hEqRange : ∀ s, 1 ≤ s → s ≤ min (tdep R) (tdep R') →
            y (ell2 S m) P' s = y (ell2 S m) P s := by
          intro s hspos hsu
          by_cases hsone : s = 1
          · subst s; exact heq.symm
          · have hs2 : 2 ≤ s := by omega
            by_contra hne
            exact hdiff ⟨s, hs2, hsu, hne⟩
        by_cases hle : tdep R' ≤ tdep R
        · have hLclass : InClass (ell2 S m) P' (tdep R') L := by
            refine ⟨?_, ?_⟩
            · calc
                eps (ell2 S m) L = eps (ell2 S m) P := hclass.1
                _ = R.s := SPrep.rec_eps R
                _ = R'.s := heps.symm
                _ = eps (ell2 S m) P' := (SPrep.rec_eps R').symm
            · intro s hspos hst
              calc
                y (ell2 S m) L s = y (ell2 S m) P s :=
                  hclass.2 s hspos (hst.trans hle)
                _ = y (ell2 S m) P' s :=
                  (hEqRange s hspos (le_min (hst.trans hle) hst)).symm
          have hC2 := hC2'
          unfold ClaimTwo at hC2
          have hnot := hC2 n (by omega) L hfirst.1
          rw [depth_of_hsucc hrec hP'] at hnot
          exact (hnot hLclass).elim
        · have hltDepth : tdep R < tdep R' := by omega
          have hLPclass : InClass (ell2 S m) P (tdep R) L' := by
            refine ⟨?_, ?_⟩
            · calc
                eps (ell2 S m) L' = eps (ell2 S m) P' := hclass'.1
                _ = R'.s := SPrep.rec_eps R'
                _ = R.s := heps
                _ = eps (ell2 S m) P := (SPrep.rec_eps R).symm
            · intro s hspos hst
              calc
                y (ell2 S m) L' s = y (ell2 S m) P' s :=
                  hclass'.2 s hspos (by omega)
                _ = y (ell2 S m) P s :=
                  hEqRange s hspos (le_min hst (by omega))
          have hCand : P ∈ MinDepth.Cand S m (ell2 S m) (recData hrec)
              (Stage m hrec w j) L' := by
            refine ⟨hPj, ?_⟩
            rw [depth_of_hsucc hrec hP]
            exact hLPclass
          have hd := hleast' P hCand
          rw [depth_of_hsucc hrec hP', depth_of_hsucc hrec hP] at hd
          omega
    · have hcases :
          (R'.s = .plus ∧ R.s = .minus) ∨ (R'.s = .minus ∧ R.s = .plus) := by
        cases hR' : R'.s <;> cases hR : R.s <;> simp_all
      rcases hcases with ⟨hp, hm⟩ | ⟨hm, hp⟩
      · exact Or.inl ⟨heq.symm, hp, hm⟩
      · have hcur : eps (ell2 S m) P = .plus := by
          calc
            eps (ell2 S m) P = R.s := SPrep.rec_eps R
            _ = .plus := hp
        have hprev : eps (ell2 S m) P' = .minus := by
          calc
            eps (ell2 S m) P' = R'.s := SPrep.rec_eps R'
            _ = .minus := hm
        have hb : KeyBefore (ell2 S m) w P L' :=
          keyBefore_of_orientation ht' hclass' heq hcur hprev
        exact (SKey.not_live hfirst' hPj hb).elim
  · have hb : KeyBefore (ell2 S m) w P L' :=
      SKey.keyBefore_of_profile (r := 1) htw' hclass' le_rfl ht'
        (fun s hs hslt => by omega) (fun hs => by omega) hgt
    exact (SKey.not_live hfirst' hPj hb).elim

/-- A stopped current replay has an earlier selected replay at its stop cell. -/
private theorem stop_source {S : System 2 Label} {m : ℕ+}
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (w n : ℕ) (hInv : RunInv hrec w n) {P : Path Label}
    (hP : HSuccessful S m P)
    (hstop : (replayed (Stage m hrec w n) (Epre (recOf hrec P hP))).length <
      (Epre (recOf hrec P hP)).length) :
    ∃ (j : ℕ) (hj : j < n) (P' : Path Label)
      (hs' : SelectedAt m hrec w j P') (hP' : HSuccessful S m P'),
      SEarlier S m (Stage m hrec w n) (Epre (recOf hrec P hP))
        (recOf hrec P' hP')
        (replayed (Stage m hrec w j) (Epre (recOf hrec P' hP'))) := by
  set R : Record S m P := recOf hrec P hP with hRdef
  obtain ⟨t, ht, hne⟩ := replayed_stop (Stage m hrec w n) (Epre R) hstop
  have hget :
      ((Epre R)[(replayed (Stage m hrec w n) (Epre R)).length]).1 =
        ps (Epre R) (replayed (Stage m hrec w n) (Epre R)).length := by
    rw [← GrowsProduced.tl_eq_getElem (Epre R) hstop]
    rfl
  rw [hget] at ht
  have hvac0 := (SPrep.rec_grows R).2.2.1
    (tl (Epre R) (replayed (Stage m hrec w n) (Epre R)).length)
    (SP.tl_mem hstop)
  have hvac : S.seed (ps (Epre R) (replayed (Stage m hrec w n) (Epre R)).length) = none := by
    change S.seed (tl (Epre R) (replayed (Stage m hrec w n) (Epre R)).length).1 = none at hvac0
    simpa only [ps] using hvac0
  rcases hInv.2 _ _ ht with hseed | ⟨j, hj, P', hs', hmem⟩
  · rw [hseed] at hvac
    cases hvac
  · obtain ⟨hsel', hC1', hC2'⟩ := hInv.1 j hj P' hs'
    obtain ⟨L', hfirst', hPcand', hleast'⟩ := hsel'
    have hP' : HSuccessful S m P' := hPcand'.1.1
    set R' : Record S m P' := recOf hrec P' hP' with hRdef'
    have hmem' :
        (ps (Epre R) (replayed (Stage m hrec w n) (Epre R)).length, t) ∈
          replayed (Stage m hrec w j) (Epre R') := by
      rw [← recPrefix_of_hsucc hrec hP']
      exact hmem
    refine ⟨j, hj, P', hs', hP', ?_⟩
    refine
      { pre := replayed_prefix _ _
        inα := ?_
        len := ?_
        cell := ?_ }
    · intro a ha
      have ha' : a ∈ replayed (Stage m hrec w j)
          (MinDepth.recPrefix (recData hrec) P') := by
        rw [recPrefix_of_hsucc hrec hP']
        exact ha
      exact selected_replayed_held hrec w hs' hP' (by omega) a ha'
    · have hlen := hC1'.2
      rw [recData_of_hsucc hrec hP', recPrefix_of_hsucc hrec hP'] at hlen
      exact hlen
    · obtain ⟨i, hi, htli⟩ := exists_tl_eq_of_mem hmem'
      refine ⟨i, hi, ?_⟩
      have h := congrArg Prod.fst htli
      exact h

private theorem stop_contradiction {S : System 2 Label} {m : ℕ+}
    (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m)
    (hfin : {P : Path Label | HSuccessful S m P}.Finite)
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (hS : StmtS S m) (w : ℕ) (hw : w = keyWidth hfin hrec)
    {n : ℕ} (hInv : RunInv hrec w n) {P : Path Label}
    (hs : SelectedAt m hrec w n P) (hP : HSuccessful S m P)
    (hsel : SelectionData hrec w n P) {Y : Path Label}
    (hYlive : Y ∈ LiveAt m hrec w n)
    (hpre : ∀ i, i ≤ (recOf hrec P hP).k → tl Y i = tl P i)
    (hsucc : ps Y ((recOf hrec P hP).k + 1) = ps (recOf hrec P hP).D 0)
    (hvis : Visible Y (recOf hrec P hP).k)
    (hyclass : InClass (ell2 S m) P (tdep (recOf hrec P hP)) Y)
    (hcomp : ¬ ConflictsWith Y
      (replayAsm (Stage m hrec w n) (Epre (recOf hrec P hP))))
    (hconf : ConflictsWith Y (TypedWord.asm (Epre (recOf hrec P hP)))) : False := by
  set R : Record S m P := recOf hrec P hP with hRdef
  have hstop := replay_stops_of_conflict (SPrep.rec_path R) hconf hcomp
  obtain ⟨j, hj, P', hs', hP', hearlier⟩ :=
    stop_source hrec w n hInv hP hstop
  set R' : Record S m P' := recOf hrec P' hP' with hRdef'
  obtain ⟨L, hfirst, hPcand, hleast⟩ := id hsel
  have hLP : InClass (ell2 S m) P (tdep R) L := by
    have h := hPcand.2
    rw [depth_of_hsucc hrec hP] at h
    exact h
  have htw : tdep R ≤ w := record_depth_le_width hfin hrec w hw hP
  have hcommon : SCommon S m (Stage m hrec w n) w WellOrderingRel L P R Y :=
    { below := hbelow
      first := hfirst
      tw := htw
      inclass := hLP
      live := hYlive
      pre := hpre
      succ := hsucc
      vis := hvis
      yclass := hyclass
      stop := hstop
      comp := hcomp }
  have hentry := prior_entry hfin hrec w hw hInv hj hs hP hsel hs' hP'
  exact hS R R' hcommon hearlier hentry

private theorem claims_of_selected {S : System 2 Label} {m : ℕ+}
    (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m)
    (hfin : {P : Path Label | HSuccessful S m P}.Finite)
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (hT : StmtT S m) (hN : StmtN S m) (hS : StmtS S m)
    (w : ℕ) (hw : w = keyWidth hfin hrec) {n : ℕ}
    (hInv : RunInv hrec w n) {P : Path Label}
    (hs : SelectedAt m hrec w n P) (hsel : SelectionData hrec w n P) :
    ClaimOne hrec w n P ∧ ClaimTwo hrec w n P := by
  obtain ⟨L, hfirst, hPcand, hleast⟩ := id hsel
  have hP : HSuccessful S m P := hPcand.1.1
  set R : Record S m P := recOf hrec P hP with hRdef
  have hstage0 := stage_succ_of_selected hrec w n hs
  have hstage : Stage m hrec w (n + 1) = replayAsm (Stage m hrec w n) (Epre R) := by
    rw [hstage0]
    exact congrArg _ (recPrefix_of_hsucc hrec hP)
  have hLP : InClass (ell2 S m) P (tdep R) L := by
    have h := hPcand.2
    rw [depth_of_hsucc hrec hP] at h
    exact h
  have htw : tdep R ≤ w := record_depth_le_width hfin hrec w hw hP

  have hconfStage : ConflictsWith P (Stage m hrec w (n + 1)) := by
    by_contra hcompStage
    have hcompReplay : ¬ ConflictsWith P
        (replayAsm (Stage m hrec w n) (Epre R)) := by
      intro hc
      apply hcompStage
      rw [hstage]
      exact hc
    have hconfE : ConflictsWith P (TypedWord.asm (Epre R)) :=
      hT hbelow R hP (fun i hi => rfl) (SPrep.rec_D0 R).symm
        (SPrep.rec_visP R) rfl
    exact stop_contradiction hbelow hfin hrec hS w hw hInv hs hP hsel
      hPcand.1 (fun i hi => rfl) (SPrep.rec_D0 R).symm
      (SPrep.rec_visP R) (inClass_refl (ell2 S m) P (tdep R))
      hcompReplay hconfE

  have hconfReplay : ConflictsWith P
      (replayAsm (Stage m hrec w n) (Epre R)) := by
    have h := hconfStage
    rw [hstage] at h
    exact h
  have hlen : R.k + 2 ≤
      (replayed (Stage m hrec w n) (Epre R)).length :=
    replay_length_of_conflict R hP hPcand.1.2 hconfReplay

  have hC1 : ClaimOne hrec w n P := by
    refine ⟨hconfStage, ?_⟩
    rw [recData_of_hsucc hrec hP, recPrefix_of_hsucc hrec hP]
    exact hlen

  have hC2 : ClaimTwo hrec w n P := by
    unfold ClaimTwo
    intro r hnr X hXlive hXP0
    have hXnext : X ∈ LiveAt m hrec w (n + 1) :=
      live_stage_mono hrec w hnr hXlive
    have hXreplay : X ∈ MinDepth.Live S m
        (replayAsm (Stage m hrec w n) (Epre R)) := by
      rw [← hstage]
      exact hXnext
    have hXP : InClass (ell2 S m) P (tdep R) X := by
      rw [depth_of_hsucc hrec hP] at hXP0
      exact hXP0
    obtain ⟨q, hq, hq0, hq1, hdisj, hYreplay,
      hYpre, hYsucc, hYvis, hYclass⟩ :=
      hN hbelow R hfirst hPcand.1 htw hLP hlen hXreplay hXP
    have hYnext : Xnorm R X q ∈ LiveAt m hrec w (n + 1) := by
      show Xnorm R X q ∈ MinDepth.Live S m (Stage m hrec w (n + 1))
      rw [hstage]
      exact hYreplay
    have hYlive : Xnorm R X q ∈ LiveAt m hrec w n :=
      live_stage_mono hrec w (Nat.le_succ n) hYnext
    have ht : 1 ≤ tdep R := SKey.depth_pos (SPrep.rec_beyond R)
    have hy1 : y (ell2 S m) (Xnorm R X q) 1 = y (ell2 S m) P 1 :=
      hYclass.2 1 le_rfl ht
    have hconfE : ConflictsWith (Xnorm R X q) (TypedWord.asm (Epre R)) :=
      hT hbelow R hYreplay.1 hYpre hYsucc hYvis hy1
    exact stop_contradiction hbelow hfin hrec hS w hw hInv hs hP hsel
      hYlive hYpre hYsucc hYvis hYclass hYreplay.2 hconfE

  exact ⟨hC1, hC2⟩

private theorem provenance_succ_selected {S : System 2 Label} {m : ℕ+}
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (w n : ℕ) (hprov : Provenance hrec w n) {P : Path Label}
    (hs : SelectedAt m hrec w n P) (hP : HSuccessful S m P) :
    Provenance hrec w (n + 1) := by
  intro p t hpt
  rw [stage_succ_of_selected hrec w n hs] at hpt
  unfold replayAsm at hpt
  cases hα : Stage m hrec w n p with
  | none =>
      simp only [hα] at hpt
      have hEpath : IsPath S (MinDepth.recPrefix (recData hrec) P) := by
        rw [recPrefix_of_hsucc hrec hP]
        exact SPrep.rec_path (recOf hrec P hP)
      have hFpath : IsPath S
          (replayed (Stage m hrec w n) (MinDepth.recPrefix (recData hrec) P)) :=
        replayed_isPath hEpath
      have hmem : (p, t) ∈ replayed (Stage m hrec w n)
          (MinDepth.recPrefix (recData hrec) P) :=
        asm_eq_some_mem (GrowsProduced.nodup_positions hFpath) hpt
      exact Or.inr ⟨n, Nat.lt_succ_self n, P, hs, hmem⟩
  | some x =>
      simp only [hα] at hpt
      have hxt : x = t := by simpa using hpt
      subst t
      rcases hprov p x hα with h | ⟨j, hj, Q, hQ, hm⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, by omega, Q, hQ, hm⟩

private theorem provenance_succ_none {S : System 2 Label} {m : ℕ+}
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (w n : ℕ) (hprov : Provenance hrec w n)
    (hpick : PickAt m hrec w n = none) : Provenance hrec w (n + 1) := by
  intro p t hpt
  rw [stage_succ_of_none hrec w n hpick] at hpt
  rcases hprov p t hpt with h | ⟨j, hj, Q, hQ, hm⟩
  · exact Or.inl h
  · exact Or.inr ⟨j, by omega, Q, hQ, hm⟩

/-! ## 7. Finite descent once the invariant is available -/

private theorem eventually_empty_of_strict_descent {α : Type*} (A : ℕ → Set α)
    (hfinite : (A 0).Finite)
    (hmono : ∀ n, A (n + 1) ⊆ A n)
    (hstrict : ∀ n, (A n).Nonempty → A (n + 1) ⊂ A n) :
    ∃ n, A n = ∅ := by
  classical
  by_contra hno
  have hne : ∀ n, (A n).Nonempty := by
    intro n
    rw [Set.nonempty_iff_ne_empty]
    intro e
    exact hno ⟨n, e⟩
  have hmono_le : ∀ {a b}, a ≤ b → A b ⊆ A a := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact Set.Subset.rfl
    | succ b _ ih => exact fun x hx => ih (hmono b hx)
  have hfinite_all : ∀ n, (A n).Finite := fun n => hfinite.subset (hmono_le (Nat.zero_le n))
  have hdec : ∀ n, (A (n + 1)).ncard < (A n).ncard := fun n =>
    Set.ncard_lt_ncard (hstrict n (hne n)) (hfinite_all n)
  have hbound : ∀ n, (A n).ncard + n ≤ (A 0).ncard := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have hd := hdec n
        omega
  have := hbound ((A 0).ncard + 1)
  omega

/-! ## 8. Combination theorem -/

/-- THE CORE: the paper's simultaneous strong induction (Claims 1 and 2, provenance). -/
theorem run_inv (S : System 2 Label) (htemp : S.TemperatureOne) (m : ℕ+)
    (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m)
    (hfin : {P : Path Label | HSuccessful S m P}.Finite)
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (hRep : StmtReplay S m) (hT : StmtT S m) (hN : StmtN S m) (hS : StmtS S m)
    (w : ℕ) (hw : w = keyWidth hfin hrec) :
    ∀ n, RunInv hrec w n := by
  intro n
  induction n with
  | zero =>
      refine ⟨?_, ?_⟩
      · intro j hj P hs
        omega
      · intro p t hpt
        left
        simpa [Stage, MinDepth.stage] using hpt
  | succ n ih =>
      cases hpick : PickAt m hrec w n with
      | none =>
          refine ⟨?_, provenance_succ_none hrec w n ih.2 hpick⟩
          intro j hj P hs
          by_cases hjn : j < n
          · exact ih.1 j hjn P hs
          · have hjeq : j = n := by omega
            subst j
            unfold SelectedAt at hs
            rw [hpick] at hs
            cases hs
      | some P0 =>
          have hs0 : SelectedAt m hrec w n P0 := hpick
          have hsel0 : SelectionData hrec w n P0 :=
            pick_spec_of_eq_some (x2 := ell2 S m) (w := w)
              (rec := recData hrec) hpick
          obtain ⟨L0, hfirst0, hPcand0, hleast0⟩ := id hsel0
          have hP0 : HSuccessful S m P0 := hPcand0.1.1
          obtain ⟨hC10, hC20⟩ :=
            claims_of_selected hbelow hfin hrec hT hN hS w hw ih hs0 hsel0
          refine ⟨?_, provenance_succ_selected hrec w n ih.2 hs0 hP0⟩
          intro j hj P hs
          by_cases hjn : j < n
          · exact ih.1 j hjn P hs
          · have hjeq : j = n := by omega
            subst j
            unfold SelectedAt at hs
            have hPP0 : P = P0 := Option.some.inj (hs.symm.trans hpick)
            subst P
            exact ⟨hsel0, hC10, hC20⟩

theorem combination_of_lemmas (S : System 2 Label) (htemp : S.TemperatureOne) (m : ℕ+)
    (hbelow : ∀ q, S.seed q ≠ none → q 1 < hHeight m)
    (hfin : {P : Path Label | HSuccessful S m P}.Finite)
    (hrec : ∀ P, HSuccessful S m P → Nonempty (Record S m P))
    (hRep : StmtReplay S m) (hT : StmtT S m) (hN : StmtN S m) (hS : StmtS S m) :
    ∃ α : S.State, S.Producible α ∧ (∀ p ∈ α.1.support, p 1 < hHeight m) ∧
      ∀ P, HSuccessful S m P → ConflictsWith P α.1 := by
  classical
  obtain ⟨w, hw⟩ : ∃ w, w = keyWidth hfin hrec := ⟨_, rfl⟩

  /-
  This is the one unfinished `have`.  Its statement is exactly the simultaneous strong
  induction requested in the question.  The induction step must use `hT`, `hN`, and `hS` as
  described after the file; no additional mathematical hypothesis is needed.
  -/
  have hInv : ∀ n, RunInv hrec w n :=
    run_inv S htemp m hbelow hfin hrec hRep hT hN hS w hw

  have hlive_mono : ∀ n, LiveAt m hrec w (n + 1) ⊆ LiveAt m hrec w n := by
    intro n
    exact live_stage_mono hrec w (Nat.le_succ n)

  have hlive_strict : ∀ n, (LiveAt m hrec w n).Nonempty →
      LiveAt m hrec w (n + 1) ⊂ LiveAt m hrec w n := by
    intro n hne
    obtain ⟨P, L, hpick, hfirst, hPcand, hleast⟩ :=
      pick_exists_of_live (x2 := ell2 S m) (w := w)
        (rec := recData hrec) hfin hne
    have hs : SelectedAt m hrec w n P := hpick
    obtain ⟨hsel, hC1, hC2⟩ := (hInv (n + 1)).1 n (by omega) P hs
    refine ⟨hlive_mono n, ?_⟩
    intro heq
    have hPnext : P ∈ LiveAt m hrec w (n + 1) := by
      exact heq hPcand.1
    exact hPnext.2 hC1.1

  have hLive0 : (LiveAt m hrec w 0).Finite := live_finite hfin _
  obtain ⟨N, hNempty⟩ := eventually_empty_of_strict_descent
    (fun n => LiveAt m hrec w n) hLive0 hlive_mono hlive_strict

  obtain ⟨β, hβprod, hβraw, hβlow⟩ :=
    stage_state htemp hbelow hfin hrec hRep w N
  refine ⟨β, hβprod, hβlow, ?_⟩
  intro P hP
  by_contra hcomp
  have hLive : P ∈ LiveAt m hrec w N := ⟨hP, by rw [← hβraw]; exact hcomp⟩
  rw [hNempty] at hLive
  exact hLive

end

end MW17.Comb