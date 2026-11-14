/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5SelectConfine
public import Tile.Section4.Round3.R5SelectTakeSites
public import Tile.Section4.Round3.R5SelectPayload
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Tile.Section4.Round3.PassDriverRaceGenerated
import all Tile.Section4.Round3.PassDriverReturnGenerated
import all Tile.Section4.Round3.PassDriverTDNKGenerated
import all Tile.Section4.Round3.PassDriverTDNPieceGenerated
import all Tile.Section4.Round3.Q6serGenEven.Templates
import all Tile.Section4.Round3.SeedColumnsTdnGenerated
import all Tile.Section4.U4.FamilyOriginEProbeData
import all Tile.Section4.U4.FupSpellingData
import all Tile.Section4.U4.Q6EvenLabelData

@[expose] public section


/-!
# The SELECT word of a block: site bits and the live trace (for `R5SelectConfine`)

`R5SelectConfine.Facts` carries the word `W b` of each block (one bit per station) and two word
facts about it, `siteBitsZero` and `traceLiveAtEnd`.  This file ties `W` to the native SELECT
input word and proves both.

## The word

A **word assignment** `wd : Position 3 → List Bool` gives each block's SELECT row word; the
station bit is `wordBit wd b st = (wd b).getD st false`.  The world fact `WordEncodes` says the
word of an even block is the row of a framed code content with its LIVE mark
(`R5SelectPayload.Encodes` at the counter width `(widths n).1`: `wd b = rowWord … = true :: bits
(render (codeContent …) (selInMarks (p, s)))`, the PFX-restored SELECT input, the source analysis §1–2), of
length `L`.

* `siteBitsZero_of_encodes`: every site bit is `0` (`R5SelectTakeSites.site_read0`).

## The live trace

`PathReach D w m t` (the run of `R5SelectConfine`) visits a live state only at the end of the
word: `traceLiveAtEnd_of`.  The proof follows the word symbol by symbol (`rowF ++ [E]`, the
grammar run `render_phRun`) through the SELECT code table of the even table, using one table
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

namespace Tile.Section4.Round3.R5SelectWordTrace

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Section4.U4
open Tile.Section4.Round3.CarriedWord
open Tile.Section4.Round3.PassDriverSelect (Row Data encF selAlphabetF SelCode lookupCode Ph phStep
  phBad ph0 PhRun BFSelectTable rowF render_eq_rowF render_phRun rowF_sel Framed)
open Tile.Section4.Round3.R5SelectConfine (PathReach)
open Tile.Section4.Round3.MacroSeedR5Lane (sideIdx)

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

theorem optPath_snoc {D : Data} :
    ∀ (l : List Bool) (s u : ℕ) (r : Row), OptPath D s l u → r ∈ D.rows → r.s = u →
      4 ≤ D.keyOf u → OptPath D s (l ++ [r.b]) r.t
  | [], s, u, r, h, hr, hs, hk => by
    cases h
    exact OptPath.cons _ _ _ _ r hr hs rfl hk (OptPath.nil _)
  | b :: bs, s, u, r, h, hr, hs, hk => by
    cases h with
    | cons _ _ _ _ r' hr' hs' hb' hk' h' =>
      exact OptPath.cons s b _ _ r' hr' hs' hb' hk' (optPath_snoc bs r'.t u r h' hr hs hk)

/-- A run of a word list is an option path along its prefix. -/
theorem optPath_of_pathReach {D : Data} (v : List Bool) {m t : ℕ}
    (h : PathReach D (fun i => v.getD i false) m t) (hm : m ≤ v.length) :
    OptPath D 3 (v.take m) t := by
  induction h with
  | start => exact OptPath.nil 3
  | step st r hr hs hb hk ih =>
    have h1 := ih (by omega)
    have hst : st < v.length := by omega
    rw [List.take_succ, List.getElem?_eq_getElem hst]
    have hbit : r.b = v[st] := by rw [hb]; simp [List.getD_eq_getElem?_getD, hst]
    rw [show (Option.toList (some v[st])) = [r.b] by rw [hbit]; rfl]
    exact optPath_snoc _ _ _ r h1 hr rfl hk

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

/-- **The live trace of a SELECT word**: on the word `true :: bits (body ++ [E])` of a grammatical
body, the run reaches a live state at no station before the end. -/
theorem trace_live (hT : SelTraceFact T) (hstart : T.selStart = 3) (body : List Sym)
    (hb : ∀ s ∈ body, s ∈ selAlphabetF) (hph : PhRun ph0 body) (v : List Bool)
    (hv : v = true :: (body ++ [Sym.E]).flatMap encF) :
    ∀ (m t : ℕ), PathReach T.base.data (fun i => v.getD i false) m t →
      T.base.data.keyOf t < 4 → m ≤ v.length → m = v.length := by
  intro m t hp hlive hm
  have hop := optPath_of_pathReach v hp hm
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · exfalso
    subst h0
    have := optPath_nil_eq hop
    subst this
    have := hT.start
    rw [hstart] at this
    omega
  · rw [hv] at hop hm ⊢
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [List.take_succ_cons] at hop
    cases hop with
    | cons _ _ _ _ r hr hs hb' hk h' =>
      obtain ⟨x, hx, hx0, hxt⟩ := hT.header r.t
        (OptPath.cons _ _ _ _ r hr (by rw [hs, hstart]) hb' (by rw [hstart]; exact hk)
          (OptPath.nil _))
      have hpre : ((body ++ [Sym.E]).flatMap encF).take m' <+: (body ++ [Sym.E]).flatMap encF :=
        List.take_prefix _ _
      have := trace_body hT body x hx hb (by rw [hx0]; exact hph) _ t hpre
        (by rw [hxt]; exact h') hlive
      have hlen := congrArg List.length this
      rw [List.length_take] at hlen
      simp only [List.length_cons] at hm ⊢
      omega

/-! ## 4. The native word -/

section Native

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (d : Fin 4)
  (EvenBlock : Position 3 → Prop) (wd : Position 3 → List Bool)

/-- The station bit of block `b`'s SELECT word. -/
def wordBit (b : Position 3) (st : ℕ) : Bool := (wd b).getD st false

/-- **The world fact on the words**: the SELECT word of every even block is the row of a framed
code content with its LIVE mark, at the counter width `(widths n).1`, and has length `L`. -/
def WordEncodes : Prop :=
  ∀ b, EvenBlock b →
    (∃ (p : ℕ) (s : Fin 4), R5SelectPayload.Encodes code hcode
      (ScaleR5.widths code.tiles.length).1 (wd b) p s) ∧
    (wd b).length = ScaleR5.wordLengthR5 code.tiles.length

/-- **Site bits are zero** (`R5SelectTakeSites.site_read0`). -/
theorem siteBitsZero_of_encodes (hW : WordEncodes code hcode EvenBlock wd) (b : Position 3)
    (k : ℕ) (hb : EvenBlock b) (hk : k < R5SelectSites.siteCount code.tiles.length) :
    wordBit wd b (R5SelectSites.siteBit code.tiles.length
      (ScaleR5.widths code.tiles.length).1 k) = false := by
  obtain ⟨⟨p, s, ⟨hp1, hpn⟩, dig, cb, probe, hfr, hwid, hv⟩, -⟩ := hW b hb
  set c := CarriedWordSelection.codeContent code hcode dig cb probe with hc
  obtain ⟨r, s', j', hr1, hrn, hs', hj', rfl⟩ :=
    R5SelectTakeSites.site_decomp code.tiles.length k hk
  have hfst : ((wd b).map fun x => (x, false)).map Prod.fst =
      true :: R5SelectSiteIndex.bits (render c (selInMarks (p, s))) := by
    rw [List.map_map]
    simp only [Function.comp_def, List.map_id']
    rw [hv]
    rfl
  obtain ⟨hlt, hbit⟩ := R5SelectTakeSites.site_read0 c
    (CarriedWordSelection.codeContent_wf code hcode dig cb probe)
    (ScaleR5.widths code.tiles.length).1 hfr.1 hwid (p, s) _ hfst r ⟨s', hs'⟩ j' ⟨hr1, hrn⟩ hj'
  show wordBit wd b (R5SelectSites.siteBit c.n (ScaleR5.widths code.tiles.length).1
    (4 * c.n * (r - 1) + c.n * (⟨s', hs'⟩ : Fin 4).val + j')) = false
  have hlt' := hlt
  rw [List.length_map] at hlt'
  unfold wordBit
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt']
  simpa using hbit

/-- The even table of side `d`. -/
theorem tab_data (i : Fin 4) :
    (R5SelExhaustion.tab i).base.data = FamilySelect.evenData i := by
  fin_cases i <;> rfl

theorem tab_start (i : Fin 4) : (R5SelExhaustion.tab i).selStart = 3 := by
  fin_cases i <;> rfl

/-- **`traceLiveAtEnd` from the word fact and the table fact.** -/
theorem traceLiveAtEnd_of (hW : WordEncodes code hcode EvenBlock wd)
    (hT : SelTraceFact (R5SelExhaustion.tab (sideIdx d))) (b : Position 3) (hb : EvenBlock b)
    (m t : ℕ) (hp : PathReach (FamilySelect.evenData (sideIdx d)) (wordBit wd b) m t)
    (hlive : (FamilySelect.evenData (sideIdx d)).keyOf t < 4)
    (hm : m ≤ ScaleR5.wordLengthR5 code.tiles.length) :
    m = ScaleR5.wordLengthR5 code.tiles.length := by
  obtain ⟨⟨p, s, -, dig, cb, probe, hfr, -, hv⟩, hlen⟩ := hW b hb
  set c := CarriedWordSelection.codeContent code hcode dig cb probe with hc
  rw [← tab_data] at hp hlive
  have hv' : wd b = true :: (rowF c (selInMarks (p, s)) ++ [Sym.E]).flatMap encF := by
    rw [hv, ← render_eq_rowF]; rfl
  obtain ⟨hph, -⟩ := render_phRun c hfr (selInMarks (p, s)) rfl
  have := trace_live hT (tab_start _) (rowF c (selInMarks (p, s))) (rowF_sel c (p, s)) hph
    (wd b) hv' m t hp hlive (by rw [hlen]; exact hm)
  rw [this, hlen]

/-- **The two word fields of `R5SelectConfine.Facts`** for the native word `wordBit wd`. -/
theorem word_fields (hW : WordEncodes code hcode EvenBlock wd)
    (hT : SelTraceFact (R5SelExhaustion.tab (sideIdx d))) :
    (∀ (b : Position 3) (k : ℕ), EvenBlock b → k < R5SelectConfine.scnt code →
        wordBit wd b (R5SelectConfine.sb code k) = false) ∧
    (∀ (b : Position 3), EvenBlock b → ∀ st t : ℕ,
      PathReach (R5SelectConfine.ED d) (wordBit wd b) st t →
        (R5SelectConfine.ED d).keyOf t < 4 → st ≤ R5SelectConfine.Lw code →
          st = R5SelectConfine.Lw code) :=
  ⟨fun b k hb hk => siteBitsZero_of_encodes code hcode EvenBlock wd hW b k hb hk,
    fun b hb st t hp hl hm => traceLiveAtEnd_of code hcode d EvenBlock wd hW hT b hb st t hp hl hm⟩

end Native

end Tile.Section4.Round3.R5SelectWordTrace

#print axioms Tile.Section4.Round3.R5SelectWordTrace.trace_body
#print axioms Tile.Section4.Round3.R5SelectWordTrace.trace_live
#print axioms Tile.Section4.Round3.R5SelectWordTrace.siteBitsZero_of_encodes
#print axioms Tile.Section4.Round3.R5SelectWordTrace.traceLiveAtEnd_of
#print axioms Tile.Section4.Round3.R5SelectWordTrace.word_fields
