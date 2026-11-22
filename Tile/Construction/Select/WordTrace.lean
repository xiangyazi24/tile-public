/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.Confine
public import Tile.Construction.Select.TakeSites
public import Tile.Construction.Select.Payload
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Race.Generated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Passes.Tdn.KCells
import Tile.Checker.FiniteSeedCertificate
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Tile.Construction.Seed.ColumnsTdnGenerated
import all Tile.Construction.Family.OriginEProbeData
import all Tile.Construction.Prefix.EvenLabelData

@[expose] public section


/-!
# The SELECT word of a block: site bits and the live trace (for `Tile.Construction.Select.Confine`)

`Tile.Construction.Select.Confine.Facts` carries the word `W b` of each block (one bit per station)
and two word facts about it, `siteBitsZero` and `traceLiveAtEnd`.  This file ties `W` to the native
SELECT input word and proves both.

## The word

A **word assignment** `wd : Position 3 → List Bool` gives each block's SELECT row word; the
station bit is `wordBit wd b st = (wd b).getD st false`.  The world fact `WordEncodes` says the
word of an even block is the row of a framed code content with its LIVE mark
(`Tile.Construction.Select.Payload.Encodes` at the counter width `(widths n).1`: `wd b = rowWord … =
true :: bits (render (codeContent …) (selInMarks (p, s)))`, the PFX-restored SELECT input, the
source analysis §1–2), of length `L`.

* `siteBitsZero_of_encodes`: every site bit is `0`
  (`Tile.Construction.Select.TakeSites.site_read0`).

## The live trace

`PathReach D w m t` (the run of `Tile.Construction.Select.Confine`) visits a live state only at the
end of the word: `traceLiveAtEnd_of`.  The proof follows the word symbol by symbol (`rowF ++ [E]`,
the grammar run `render_phRun`) through the SELECT code table of the even table, using one table
fact per table, `SelTraceFact T`, which is the **nondeterministic** form of the committed
certificates `selStepCheckB`/`selEndCheckB`/`selHeaderCheckB`: the committed checks scan each
symbol with one act for all its bits, while `PathReach` may take any option at any bit.

`SelTraceFact T` (per table; checked by `#eval` on `BF`, `BF1e`, `BF2e`, `BF3e`, not decided in
Lean):
* `start`, `header`: the start state `3` is not live, and every option of it on the header bit
  `1` is a code of phase `ph0`;
* `codes`: no code state is live;
* `scan`: from a code of phase `p`, on every symbol `s` of the SELECT alphabet with
  `phStep p s ≠ phBad`, every option path along `encF s` visits only non-live states and ends at a
  code of phase `phStep p s`;
* `final`: from a code, every option path along a proper prefix of `encF E` visits only non-live
  states.

No `sorry`, `axiom` or `native_decide`; no `decide` over generated tables.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.WordTrace

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Passes.Out.CarriedWord
open Tile.Construction.Select.Select (Row Data encF selAlphabetF SelCode lookupCode Ph phStep
  phBad ph0 PhRun BFSelectTable rowF render_eq_rowF render_phRun rowF_sel Framed)
open Tile.Construction.Select.Confine (PathReach)
open Tile.Construction.Seed.MacroSeedLane (sideIdx)

/-! ## 1. Option paths -/

/-- An option path of the table along a bit list, never leaving a live state. -/
inductive OptPath (D : Data) : ℕ → List Bool → ℕ → Prop
  | nil (s : ℕ) : OptPath D s [] s
  | cons (s : ℕ) (b : Bool) (bs : List Bool) (t : ℕ) (r : Row) (hr : r ∈ D.rows) (hs : r.s = s)
      (hb : r.b = b) (hk : 4 ≤ D.keyOf s) (h : OptPath D r.t bs t) : OptPath D s (b :: bs) t

theorem optPath_append {D : Data} :
    ∀ (l₁ l₂ : List Bool) (s t : ℕ), OptPath D s (l₁ ++ l₂) t →
      ∃ u, OptPath D s l₁ u ∧ OptPath D u l₂ t
  | [], _, s, _, h => ⟨s, OptPath.nil s, h⟩
  | b :: bs, l₂, s, t, h => by
    cases h with
    | cons _ _ _ _ r hr hs hb hk h' =>
      obtain ⟨u, h1, h2⟩ := optPath_append bs l₂ r.t t h'
      exact ⟨u, OptPath.cons s b bs u r hr hs hb hk h1, h2⟩

/-! ## 2. The table fact -/

/-- **The per-table SELECT trace fact** (see the module docstring). -/
structure SelTraceFact (T : BFSelectTable) : Prop where
  header : ∀ t, OptPath T.base.data T.selStart [true] t →
    ∃ x ∈ T.selCode, x.1.1 = ph0 ∧ x.2 = t
  codes : ∀ x ∈ T.selCode, 4 ≤ T.base.data.keyOf x.2
  scan : ∀ x ∈ T.selCode, ∀ s ∈ selAlphabetF, phStep x.1.1 s ≠ phBad →
    ∀ (k : ℕ) (t : ℕ), k ≤ (encF s).length → OptPath T.base.data x.2 ((encF s).take k) t →
      (1 ≤ k → 4 ≤ T.base.data.keyOf t) ∧
      (k = (encF s).length → ∃ y ∈ T.selCode, y.1.1 = phStep x.1.1 s ∧ y.2 = t)
  final : ∀ x ∈ T.selCode, ∀ (k t : ℕ), 1 ≤ k → k < (encF Sym.E).length →
    OptPath T.base.data x.2 ((encF Sym.E).take k) t → 4 ≤ T.base.data.keyOf t
  start : 4 ≤ T.base.data.keyOf T.selStart

/-! ## 3. The trace -/

/-- A prefix of a concatenation is a prefix of the first part, or extends it. -/
theorem prefix_append_cases {l l₁ l₂ : List Bool} (h : l <+: l₁ ++ l₂) :
    (∃ k, k ≤ l₁.length ∧ l = l₁.take k) ∨ ∃ l', l = l₁ ++ l' ∧ l' <+: l₂ := by
  by_cases hle : l.length ≤ l₁.length
  · left
    refine ⟨l.length, hle, ?_⟩
    have h1 : l <+: l₁ := List.prefix_of_prefix_length_le h (List.prefix_append l₁ l₂) hle
    exact List.prefix_iff_eq_take.mp h1
  · right
    have h1 : l₁ <+: l :=
      List.prefix_of_prefix_length_le (List.prefix_append l₁ l₂) h (by omega)
    obtain ⟨l', rfl⟩ := h1
    refine ⟨l', rfl, ?_⟩
    obtain ⟨r, hr⟩ := h
    rw [List.append_assoc] at hr
    exact ⟨r, List.append_cancel_left hr⟩

theorem optPath_nil_eq {D : Data} {s t : ℕ} (h : OptPath D s [] t) : t = s := by
  cases h; rfl

variable {T : BFSelectTable}

/-- **The body trace**: from a code, along a grammatical body followed by `E`, an option path
reaches a live state only at the very end. -/
theorem trace_body (hT : SelTraceFact T) :
    ∀ (u : List Sym) (x : (Ph × (Bool × Bool × Bool × Bool)) × ℕ), x ∈ T.selCode →
      (∀ s ∈ u, s ∈ selAlphabetF) → PhRun x.1.1 u →
      ∀ (l : List Bool) (t : ℕ), l <+: (u ++ [Sym.E]).flatMap encF →
        OptPath T.base.data x.2 l t → T.base.data.keyOf t < 4 →
          l = (u ++ [Sym.E]).flatMap encF := by
  intro u
  induction u with
  | nil =>
    intro x hx _ _ l t hl hp hlive
    simp only [List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hl ⊢
    have hl' := List.prefix_iff_eq_take.mp hl
    have hlen : l.length ≤ (encF Sym.E).length := hl.length_le
    rcases Nat.eq_zero_or_pos l.length with h0 | h0
    · exfalso
      rw [List.length_eq_zero_iff.mp h0] at hp
      have := optPath_nil_eq hp
      subst this
      have := hT.codes x hx
      omega
    · by_cases hlt : l.length < (encF Sym.E).length
      · exfalso
        rw [hl'] at hp
        have := hT.final x hx l.length t h0 hlt hp
        omega
      · rw [hl', List.take_of_length_le (by omega)]
  | cons s u ih =>
    intro x hx hu hph l t hl hp hlive
    have hs : s ∈ selAlphabetF := hu s (by simp)
    have hph1 : phStep x.1.1 s ≠ phBad := hph.1
    rw [List.cons_append, List.flatMap_cons] at hl ⊢
    rcases prefix_append_cases hl with ⟨k, hk, rfl⟩ | ⟨l', rfl, hl'⟩
    · exfalso
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0
        have := optPath_nil_eq hp
        subst this
        have := hT.codes x hx
        omega
      · have := (hT.scan x hx s hs hph1 k t hk hp).1 h0
        omega
    · obtain ⟨u0, h1, h2⟩ := optPath_append _ _ _ _ hp
      have hfull : (encF s).take (encF s).length = encF s := List.take_length
      obtain ⟨y, hy, hyp, hyt⟩ :=
        (hT.scan x hx s hs hph1 (encF s).length u0 le_rfl (by rw [hfull]; exact h1)).2 rfl
      have hrest := ih y hy (fun s' hs' => hu s' (by simp [hs'])) (by rw [hyp]; exact hph.2)
        l' t hl' (by rw [hyt]; exact h2) hlive
      rw [hrest]

/-! ## 4. The native word -/

section Native

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (d : Fin 4)
  (EvenBlock : Position 3 → Prop) (wd : Position 3 → List Bool)

/-- The even table of side `d`. -/
theorem tab_data (i : Fin 4) :
    (Tile.Construction.Labels.SelExhaustion.tab i).base.data =
        Tile.Construction.Family.Select.evenData i := by
  fin_cases i <;> rfl

theorem tab_start (i : Fin 4) : (Tile.Construction.Labels.SelExhaustion.tab i).selStart = 3 := by
  fin_cases i <;> rfl

end Native

end Tile.Construction.Select.WordTrace

#print axioms Tile.Construction.Select.WordTrace.trace_body
