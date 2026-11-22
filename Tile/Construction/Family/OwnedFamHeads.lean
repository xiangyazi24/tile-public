/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.OwnedCore

/-!
# Head sets of the three consumers and the stem tooling of the family modules

* `HOdd`: the FINE head set of the odd typed Q6SER station labels
  (`Tile.Construction.Prefix.Spelling.labelSpell` at parity `o`): role, parity `o`, and the
  state-name root `Q6SER.` wherever the constructor spells a state name.  Coarse role heads (for
  instance `c43-r1-north[north17[base,lo[`) do not separate the catalogue families; these do.
* `seamStems`: the two literal stems of the P5 seam label
  (`c43-r1-reset-start[<parity>,terminal]`), and `seam_grammar`.
* `free_installed_of_grammar` / `famOwned_of_grammar`: a v7g family with a stem grammar whose
  stems (and the seam stems) separate from a head set `H` is free of `HeadIn H` after the seam
  repair, hence owns nothing of any source presenting only `HeadIn H`.

Nothing here inspects a stock or a generated table.  No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamHeads

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Family.OwnedCore

/-! ## 1. Stem constructors -/

/-- A label spelled `p ++ rest` has the first stem of `p :: P`. -/
theorem stemIn_head {p : String} {P : List String} {ℓ : String} (rest : String)
    (h : ℓ = p ++ rest) : StemIn (p :: P) ℓ :=
  ⟨p, List.Mem.head _, rest, h⟩

/-- Weakening by one more stem in front. -/
theorem stemIn_tail {q : String} {P : List String} {ℓ : String} (h : StemIn P ℓ) :
    StemIn (q :: P) ℓ :=
  h.mono (fun _ hp => List.Mem.tail _ hp)

/-- A label with a literal prefix `p ∈ P` has a stem of `P`. -/
theorem stemIn_of_prefix {p : String} {P : List String} {ℓ : String} (hp : p ∈ P)
    (h : p.toList <+: ℓ.toList) : StemIn P ℓ := by
  obtain ⟨t, ht⟩ := h
  refine ⟨p, hp, String.ofList t, ?_⟩
  calc ℓ = String.ofList ℓ.toList := (String.ofList_toList).symm
    _ = String.ofList (p.toList ++ t) := by rw [ht]
    _ = String.ofList p.toList ++ String.ofList t := String.ofList_append
    _ = p ++ String.ofList t := by rw [String.ofList_toList]

/-- A frozen frame only appends its suffix. -/
theorem stemIn_frame {P : List String} {ℓ : String} (h : StemIn P ℓ) (j : Fin 4) :
    StemIn P (Tile.Construction.Frames.Frozen.label j ℓ) :=
  h.append _

/-- A stem grammar of the generator survives a frozen frame. -/
theorem stemGrammar_frozen {P : List String} {F : Family String} (j : Fin 4)
    (h : ∀ (i : F.Index) (e : Direction 3) (l : String), F.gen i e = some l → StemIn P l) :
    ∀ (i : F.Index) (e : Direction 3) (l : String),
      Tile.Construction.Frames.Frozen.tile j (F.gen i) e = some l → StemIn P l := by
  intro i e l hl
  rw [Tile.Construction.Frames.Frozen.tile_apply] at hl
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hl
  exact stemIn_frame (h i _ x hx) j

/-- A smaller head set has a smaller namespace. -/
theorem headIn_mono {H H' : List String} {ℓ : String} (h : HeadIn H ℓ) (hs : ∀ p ∈ H, p ∈ H') :
    HeadIn H' ℓ := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hs p hp, hpre⟩

/-! ## 2. The P5 seam label -/

/-- The two literal stems of the seam label. -/
def seamStems : List String :=
  ["c43-r1-reset-start[o,terminal]", "c43-r1-reset-start[e,terminal]"]

theorem resetTerminal_spell (p : Bool) :
    Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) =
      if p then "c43-r1-reset-start[o,terminal]" else "c43-r1-reset-start[e,terminal]" := by
  cases p <;> rfl

/-- **The seam label begins with `c43-r1-reset-start[<parity>,terminal]`.** -/
theorem seam_grammar (s : Fin 4) (p : Bool) :
    StemIn seamStems (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p) := by
  have h : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p =
      Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) ++
        ("#side" ++ toString s.val ++ Tile.Construction.Frames.Frozen.suffix 2) := by
    unfold Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel
        Tile.Construction.Frames.Frozen.label Tile.Construction.Race.Race55Source.spell
      Tile.Construction.Labels.SourceSpell.side Tile.Construction.Labels.SourceSpell.suffix
    exact String.append_assoc ..
  rw [resetTerminal_spell] at h
  cases p
  · exact stemIn_tail (stemIn_head _ h)
  · exact stemIn_head _ h

/-! ## 3. From a v7g stem grammar to the installed family -/

/-- **Installed freeness from a v7g stem grammar.** -/
theorem free_installed_of_grammar {H P : List String} {k : Inv.Fam}
    (hG : StemGrammar P (Inv.family k)) (hsep : ∀ p ∈ P, Sep p H)
    (hseam : ∀ p ∈ seamStems, Sep p H) : Free (HeadIn H) (InstInv.family k) :=
  free_installed_of_old (HeadIn H) k (free_of_stemGrammar hG hsep)
    (fun j p _ => not_headIn_of_stemIn hseam (seam_grammar (j + 2) p))

variable {La : Type} [DecidableEq La]

/-- **The per-family receiver law from a v7g stem grammar**, for any source presenting only
labels of `HeadIn H` on the non-exempt faces of its domain. -/
theorem famOwned_of_grammar {H P : List String} {S : System 3 La}
    {f : PhysicalTile 3 La → PhysicalTile 3 String} {σ : Direction 3 → Direction 3}
    {Dom : PhysicalTile 3 La → Prop} {X : PhysicalTile 3 La → Direction 3 → Prop}
    (hP : Presents (HeadIn H) f σ Dom X) {k : Inv.Fam}
    (hG : StemGrammar P (Inv.family k)) (hsep : ∀ p ∈ P, Sep p H)
    (hseam : ∀ p ∈ seamStems, Sep p H) : FamOwned S f σ Dom X k :=
  famOwned_of_free hP (free_installed_of_grammar hG hsep hseam)

/-! ## 4. The fine odd Q6SER head set -/

/-- **The fine head set of the odd typed Q6SER station labels.**  One head per constructor of
`Tile.Construction.Prefix.Spelling.labelSpell` at parity `o` (`z9-down[z9-down[` for the recursive
`downDown` wrapper, which no catalogue family of this module group spells). -/
def HOdd : List String :=
  [ "c43-r1-north[north17[base,lo[o,o:kQ6SER.",
    "c43-r1-north[north17[base,ln[o,o:kQ6SER.",
    "c43-r1-north[north17[base,bi[o,o:kQ6SER.",
    "c43-r1-north[north17[base,cp[o,o:kQ6SER.",
    "c43-r1-north[north17[base,branch[o,o:kQ6SER.",
    "c43-r1-north[north17[base,q[o,o:kQ6SER.",
    "c43-r1-north[north17[base,d[o,o:kQ6SER.",
    "c43-r1-north[north17[base,sa[o,o:kQ6SER.",
    "c43-r1-north[north17[base,store[o,o:kQ6SER.",
    "c43-r1-north[north17[base,np[o,o:kQ6SER.",
    "c43-r1-north[north17[base,even-jog[o,o:kQ6SER.",
    "c43-r1-north[north17[base,even-drop[o,o:kQ6SER.",
    "c43-r1-north[north17[base,odd-repair[o,o:kQ6SER.",
    "c43-r1-north[north17[base,return[o,o:kQ6SER.",
    "c43-r1-north[north17[bridge,o,o:kQ6SER.",
    "z9-down[z9-down[",
    "c43-r1-Q6SER[entry-route]",
    "c43-r1-guide-in[o,Q6SER.",
    "c43-r1-edge[guide,o,Q6SER.",
    "c43-r1-guide-fork[o,Q6SER.",
    "c43-r1-reset-start[o,Q6SER-complete]",
    "c43-r1-reset-start[o,dormant-Q6SER.",
    "c43-r1-Q6SER-double-in[o,Q6SER.",
    "c43-r1-Q6SER-double-out[o,Q6SER.",
    "c43-r1-edge[Q6SER,double-store,o,Q6SER.",
    "c43-r1-Q6SEAL-mark[c43-r1-guide-in[o,Q6SER.",
    "c43-r1-edge[Q6SEAL,mark,c43-r1-guide-in[o,Q6SER.",
    "c43-r1-Q6SER[backwrite,o,",
    "c43-r1-edge[Q6SER,backwrite,o," ]

/-- The seam stems separate from the odd Q6SER heads. -/
theorem seam_sep_odd : ∀ p ∈ seamStems, Sep p HOdd := by decide

end Tile.Construction.Family.OwnedFamHeads

#print axioms Tile.Construction.Family.OwnedFamHeads.seam_grammar
#print axioms Tile.Construction.Family.OwnedFamHeads.famOwned_of_grammar
#print axioms Tile.Construction.Family.OwnedFamHeads.seam_sep_odd
