/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Take.Decode

/-! # A semantic TAKE station wrote `0` at every earlier site

`Tile.Construction.Take.Decode.TakeSitesPassed`, the automaton half of `docs/r5-m4-proof.md`
§2.4 "the actual earlier advertised PASS stores". On a word that `Encodes` a
SELECT row, the option path of a semantic TAKE station is a canonical TAKE
prefix (`canonical_current_iff_named`). Before its last cut:

* no step takes: a take sets `taken`, a set `taken` persists, and the final
  semantic TAKE needs an untaken state (`stp_untaken`, `step_taken_some`);
* so every fully read flag writes its T bit (bit 4) as `0`: SELECT copies a dead
  flag, and a live untaken step that writes T would have taken (`stp_flag_out`).

Every earlier site bit is bit 4 of an actual flag of the rendered row
(`Tile.Construction.Select.SiteIndex.render_split`, `siteBit` arithmetic as in `written_site`),
read in full before the TAKE's own bit. No table is decided. -/
set_option autoImplicit false
namespace Tile.Construction.Take.Sites
open Tile.Geometry Tile.Simulation
open Tile.Construction.Encoding.SideEncoder (Mark)
open Tile.Construction.Encoding.SelectionAutomaton (Act)
open Tile.Construction.Passes.Out.CarriedWord
open Tile.Construction.Select.Select (encF enc sig rowF render_eq_rowF Framed)
open Tile.Construction.Select.PrefixEffect (semanticTake)
open Tile.Construction.Take.PrimeRecognition (SemanticTakePrefix HselTakePrefix
  CanonicalTakePrefix)
open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append bits_nil len_flagSyms)
open Tile.Construction.Prefix.Source

/-! ## 1. Takes persist -/

theorem encF_flag_four (m : Mark) (e t : Bool) : (encF (Sym.flag m e t))[4]? = some t := by
  cases m <;> cases e <;> cases t <;> rfl

theorem selMark_taken {tk : Option ℕ} {i : ℕ} {m : Mark} {a : Act} {r : Option ℕ × Bool}
    (h : selMark tk i m a = some r) : (tk.isSome = true → r.1.isSome = true) ∧
      (r.2 = true → r.1.isSome = true) := by
  cases tk <;> cases m <;> cases a <;> simp [selMark] at h <;> subst h <;> simp

theorem step_taken_some {q : SState} {s : Sym} {a : Act} {s' : Sym} {q' : SState}
    (h : selectStep (fun _ => a) q s = some (s', q')) (hq : q.taken.isSome = true) :
    q'.taken.isSome = true := by
  cases s with
  | B st dg =>
      simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact hq
  | SEG l =>
      simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact hq
  | flag m e t =>
      by_cases hl : q.live = true
      · simp only [selectStep, hl, ↓reduceIte] at h
        obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at he
        rw [← he.2]
        exact (selMark_taken hr).1 hq
      · simp only [selectStep, hl, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
          Prod.mk.injEq] at h
        rw [← h.2]; exact hq
  | _ =>
      simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact hq

/-- The state before a semantic TAKE prefix is untaken. -/
theorem stp_untaken : ∀ {q : SState} {w : List Sym} {i o e : List Bool},
    SemanticTakePrefix q w i o e → q.taken.isSome = false := by
  intro q w i o e h
  induction h with
  | here q s rest a s' q' hk step take =>
      obtain ⟨-, hu, -⟩ := (Tile.Construction.Take.PrimeRecognition.semanticTake_spec _ _ _).mp take
      simpa [sig] using hu
  | next q s rest a s' q' input out events step tail ih =>
      cases hq : q.taken.isSome
      · rfl
      · have := step_taken_some step hq
        rw [ih] at this
        cases this

/-! ## 2. A fully read flag writes T = 0 -/

/-- **A flag read in full before the cut writes its T bit as `0`.** -/
theorem stp_flag_out : ∀ (X : List Sym) (q : SState) (m : Mark) (e : Bool) (Y : List Sym)
    (inp out ev : List Bool),
    SemanticTakePrefix q (X ++ Sym.flag m e false :: Y) inp out ev →
    (bits X).length + 4 < inp.length - 1 →
    out[(bits X).length + 4]? = some false := by
  intro X
  induction X with
  | nil =>
    intro q m e Y inp out ev h hlen
    cases h with
    | here _ _ _ a s' q' hk step take =>
        simp [encF, enc] at hlen
    | next _ _ _ a s' q' input out' events step tail =>
        have hu := stp_untaken tail
        have hs' : (encF s')[4]? = some false := by
          by_cases hl : q.live = true
          · simp only [selectStep, hl, ↓reduceIte] at step
            obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.mp step
            simp only [Prod.mk.injEq] at he
            have hr2 : r.2 = false := by
              cases h2 : r.2
              · rfl
              · have := (selMark_taken hr).2 h2
                rw [← he.2] at hu
                simp only at hu
                rw [hu] at this
                cases this
            rw [← he.1, encF_flag_four, hr2]
          · simp only [selectStep, hl, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
              Prod.mk.injEq] at step
            rw [← step.1, encF_flag_four]
        simp only [bits_nil, List.length_nil, zero_add]
        rw [List.getElem?_append_left (by
          have := Tile.Construction.Take.PrimeRecognition.step_encoding_length _ _ _ _ _ step
          rw [this, Tile.Construction.Select.SiteIndex.encF_flag_len]; norm_num)]
        exact hs'
  | cons x X ih =>
    intro q m e Y inp out ev h hlen
    rw [List.cons_append] at h
    cases h with
    | here _ _ _ a s' q' hk step take =>
        have hx : (encF x).length ≤ (bits (x :: X)).length := by
          rw [bits_cons, List.length_append]; omega
        simp only [List.length_take] at hlen
        omega
    | next _ _ _ a s' q' input out' events step tail =>
        have hlx := Tile.Construction.Take.PrimeRecognition.step_encoding_length _ _ _ _ _ step
        rw [bits_cons, List.length_append] at hlen ⊢
        rw [List.length_append] at hlen
        have := ih q' m e Y input out' events tail (by omega)
        rw [show (encF x).length + (bits X).length + 4 = (encF s').length + ((bits X).length + 4)
          by rw [hlx]; ring]
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
        exact this

theorem flagSyms_append (L : Bool) (em t : Option ℕ) :
    ∀ (i : ℕ) (ms₁ ms₂ : List Mark),
      flagSyms L em t i (ms₁ ++ ms₂) = flagSyms L em t i ms₁ ++ flagSyms L em t (i + ms₁.length) ms₂
  | _, [], _ => by simp [flagSyms]
  | i, m :: ms₁, ms₂ => by
      simp only [List.cons_append, flagSyms, List.length_cons]
      rw [flagSyms_append L em t (i + 1) ms₁ ms₂,
        show i + 1 + ms₁.length = i + (ms₁.length + 1) by omega]

/-! ## 3. The earlier sites -/

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

/-- An earlier site bit of the TAKE's own input, read in full, was written `0`. -/
theorem prefix_site_zero (W : ℕ) (dig : Bool × Bool) (cb : List (List (Bool × Bool)))
    (probe : List Bool) (hfr : Framed (Tile.Construction.Select.CarriedWordSelection.codeContent
        code hcode dig cb probe))
    (hw : ∀ x ∈ cb, x.length = W) (p : ℕ) (s : Fin 4) (inp out ev : List Bool)
    (h : SemanticTakePrefix Tile.Construction.Select.Select.Data.q0
      (render (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe)
          (selInMarks (p, s)))
      inp out ev)
    (j : ℕ) (hj : j < Tile.Construction.Select.Sites.siteCount code.tiles.length)
    (hlt : Tile.Construction.Select.Sites.siteBit code.tiles.length W j < inp.length) :
    (true :: out)[Tile.Construction.Select.Sites.siteBit code.tiles.length W j]? = some false := by
  set c := Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe with hc
  have hwf := Tile.Construction.Select.CarriedWordSelection.codeContent_wf code hcode dig cb probe
  have hn : c.n = code.tiles.length := rfl
  obtain ⟨r, s', j', hr1, hrn, hs', hj', hk⟩ :=
    Tile.Construction.Select.TakeSites.site_decomp code.tiles.length j (by
      unfold Tile.Construction.Select.Sites.siteCount at hj; exact hj)
  set S : Fin 4 := ⟨s', hs'⟩ with hS
  obtain ⟨A, R, hAR, hA⟩ := Tile.Construction.Select.SiteIndex.render_split c hwf W hfr.1 hw
      (selInMarks (p, s)) r
    ⟨hr1, by rw [hn]; exact hrn⟩ S
  have htab : (c.tab r S).length = code.tiles.length := hwf r S hr1 (by rw [hn]; exact hrn)
  have hj'l : j' < (c.tab r S).length := by rw [htab]; exact hj'
  have hpos : Tile.Construction.Select.Sites.siteBit code.tiles.length W j = (bits A).length +
      (6 * j' + 4) + 1 := by
    have hpos0 : 0 < code.tiles.length := by omega
    have hk1 : j / code.tiles.length = 4 * (r - 1) + s' := by
      rw [hk, show 4 * code.tiles.length * (r - 1) + code.tiles.length * s' + j' =
          j' + code.tiles.length * (4 * (r - 1) + s') by ring,
        Nat.add_mul_div_left _ _ hpos0, Nat.div_eq_of_lt hj', zero_add]
    have hk2 : j / (4 * code.tiles.length) = r - 1 := by
      rw [hk, show 4 * code.tiles.length * (r - 1) + code.tiles.length * s' + j' =
          (code.tiles.length * s' + j') + 4 * code.tiles.length * (r - 1) by ring,
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by nlinarith), zero_add]
    unfold Tile.Construction.Select.Sites.siteBit
    rw [hk1, hk2, hA, hn, hk]
    ring
  -- the flag of site `j` in the rendered row
  have hsplit : c.tab r S = (c.tab r S).take j' ++ (c.tab r S)[j'] ::
      (c.tab r S).drop (j' + 1) := by
    conv_lhs => rw [← List.take_append_drop j' (c.tab r S)]
    rw [List.drop_eq_getElem_cons hj'l]
  have hflags : flagSyms (decide ((selInMarks (p, s)).live = some (r, S))) (selInMarks (p, s)).em
      (selInMarks (p, s)).t 0 (c.tab r S) =
      flagSyms (decide ((selInMarks (p, s)).live = some (r, S))) none none 0
          ((c.tab r S).take j') ++
        Sym.flag (c.tab r S)[j'] false false ::
          flagSyms (decide ((selInMarks (p, s)).live = some (r, S))) none none (j' + 1)
            ((c.tab r S).drop (j' + 1)) := by
    conv_lhs => rw [hsplit]
    rw [flagSyms_append]
    simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hj'l), zero_add, flagSyms,
      selInMarks, reduceCtorEq, decide_false, Bool.and_false]
  rw [hAR, hflags] at h
  simp only [List.append_assoc, List.cons_append] at h
  rw [← List.append_assoc] at h
  have hX : (bits (A ++ flagSyms (decide ((selInMarks (p, s)).live = some (r, S))) none none 0
      ((c.tab r S).take j'))).length = (bits A).length + 6 * j' := by
    rw [bits_append, List.length_append, len_flagSyms, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hj'l)]
  have hout := stp_flag_out _ _ _ _ _ inp out ev h (by rw [hX]; omega)
  rw [hX] at hout
  rw [hpos, List.getElem?_cons_succ, show (bits A).length + (6 * j' + 4) =
    (bits A).length + 6 * j' + 4 by ring]
  exact hout

/-- **`TakeSitesPassed`**: the option path of a semantic TAKE station on an
encoded word wrote `0` at every earlier site bit. -/
theorem takeSitesPassed : Tile.Construction.Take.Decode.TakeSitesPassed code hcode := by
  intro role hodd htake p s hEnc j hj
  obtain ⟨d, hd⟩ : ∃ d, Tile.Construction.Seed.MacroSeedLane.sideIdx d = role.side :=
    (Finite.surjective_of_injective
        Tile.Construction.Invariant.FirstDecodeChronology.sideIdx_injective) role.side
  have hside : role.side = Tile.Construction.Seed.MacroSeedLane.sideIdx d := hd.symm
  -- the canonical TAKE prefix with the station's own written prefix
  have hD : Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd =
      Tile.Construction.Family.Select.evenData (Tile.Construction.Seed.MacroSeedLane.sideIdx
          d) := by
    rw [hodd, hside]; rfl
  have hpath := role.trace.path
  rw [hD] at hpath
  obtain ⟨events, hev⟩ := Tile.Construction.Select.PrefixEffect.effectPath_of_outputPath
    Tile.Construction.Select.PrefixEffect.namedTakeB hpath
  have hr : role.trace.row ∈ (Tile.Construction.Family.Select.evenData
      (Tile.Construction.Seed.MacroSeedLane.sideIdx d)).rows := by
    have := role.trace.row_mem
    rwa [hD] at this
  have hbit : role.word.bits[role.column.val]? = some role.trace.row.b := by
    rw [role.trace.read_eq, List.getElem?_eq_getElem role.column.isLt]
  have hk : 4 ≤ (Tile.Construction.Family.Select.evenData
      (Tile.Construction.Seed.MacroSeedLane.sideIdx d)).keyOf role.trace.row.s := by
    have := Tile.Construction.Invariant.StationTake.take_source_keyed role.side role.odd
        role.trace.row.s
      role.trace.row.b role.trace.row.bp role.trace.row.t htake.2
    rwa [hD] at this
  have hpath' : Tile.Construction.Select.PrefixEffect.EffectPath
      (Tile.Construction.Family.Select.evenData (Tile.Construction.Seed.MacroSeedLane.sideIdx d))
      Tile.Construction.Select.PrefixEffect.namedTakeB 3 (role.word.bits.take role.column.val)
      role.trace.writtenPrefix events role.trace.row.s := by
    rw [role.trace.source_eq]; exact hev
  have hc := (Tile.Construction.Take.PrimeRecognition.canonical_current_iff_named code hcode d
    (Tile.Construction.Model.Scale.widths code.tiles.length).1 role.word.bits p s hEnc
        role.column.val role.trace.row hr
    hbit hk role.trace.writtenPrefix events hpath').mpr htake.2
  -- the TAKE's own site `k` bounds `j`
  obtain ⟨k, hkc, hlen, -⟩ := Tile.Construction.Select.Take.encodes_take_candidate code hcode _ _ p
      s d hEnc
    _ _ _ hc
  have hcol : role.column.val = Tile.Construction.Select.Sites.siteBit code.tiles.length
      (Tile.Construction.Model.Scale.widths code.tiles.length).1 k := by
    have : (role.word.bits.take role.column.val ++ [role.trace.row.b]).length =
        role.column.val + 1 := by
      rw [List.length_append, List.length_take, List.length_singleton,
        Nat.min_eq_left (Nat.le_of_lt role.column.isLt)]
    omega
  have hjk : j < k := by
    by_contra hge
    have := (Tile.Construction.Select.Sites.siteBit_strictMono code.tiles.length
      (Tile.Construction.Model.Scale.widths code.tiles.length).1).monotone (Nat.le_of_not_lt hge)
    omega
  obtain ⟨dig, cb, probe, hfr, hw, -, hsel⟩ := hc
  generalize hI : role.word.bits.take role.column.val ++ [role.trace.row.b] = I at hsel
  generalize hO : role.trace.writtenPrefix ++ [role.trace.row.bp] = O at hsel
  generalize hE : events ++ [Tile.Construction.Select.PrefixEffect.namedTakeB role.trace.row.s
      role.trace.row.b
    role.trace.row.bp role.trace.row.t] = E at hsel
  cases hsel with
  | header inp out ev tail =>
      rw [← render_eq_rowF] at tail
      have hIl : (true :: inp).length = role.column.val + 1 := by
        rw [← hI, List.length_append, List.length_take, List.length_singleton,
          Nat.min_eq_left (Nat.le_of_lt role.column.isLt)]
      have hz := prefix_site_zero code hcode _ dig cb probe hfr hw p s inp out ev tail j
        (by omega) (by simp only [List.length_cons] at hIl; omega)
      rw [← hO, List.getElem?_append_left
        (by rw [Tile.Construction.Select.Trace.writtenPrefix_length]; exact hj)] at hz
      exact hz

/-- **An actual semantic TAKE decodes its sender**, from lane (A)'s input
encoding alone. -/
theorem noTakeBeforeDecode_of_encoded {hseed : code.seed.length = 1}
    (enc : Tile.Construction.Take.Decode.CdInputEncoded code hcode hseed) :
    Tile.Construction.Progress.CaseEntry.NoTakeBeforeDecode code hcode hseed :=
  Tile.Construction.Take.Decode.noTakeBeforeDecode_of enc (takeSitesPassed code hcode)

#print axioms encF_flag_four
#print axioms selMark_taken
#print axioms step_taken_some
#print axioms stp_untaken
#print axioms stp_flag_out
#print axioms flagSyms_append
#print axioms prefix_site_zero
#print axioms takeSitesPassed
#print axioms noTakeBeforeDecode_of_encoded

end Tile.Construction.Take.Sites
