/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.OwnedTdnCore

/-!
# The platform-wide receiver ("owned") law: the generic per-family form

**The law.** For a source system `S` (labels `La`), a spelling-and-framing map
`f : PhysicalTile 3 La → PhysicalTile 3 String`, a direction map `σ`, a domain `Dom` of source
tiles and an exemption `X` (source tile, face), `Tile.Construction.Family.ExemptWorld.OwnedX S f σ
Dom X` says: every tile of the installed platform
`Tile.Construction.Platform.TileNumbering.platform` presenting, on the face opposite to `σ e`, the
label `f u (σ e)` of a domain tile `u` on a non-exempt face `e`, is an image tile `f t`, `t ∈
S.tileSet`.  All three consumers of the I2 headline (G2 `hroute`, the tail `P5RecvGoal`, G10
`tdnLaw`/`emittingLaw`) are instances; the instantiation is in
`Tile.Construction.Family.OwnedAssembly`.

**The per-family split.** The platform stock is the union of the 21 catalogue families
(`Tile.Construction.Labels.Inventory.Fam`, each P5 seam-repaired:
`Tile.Construction.Platform.TileNumbering.installedInventory`).  `FamOwned … k` is the law
restricted to family `k` (the generalisation of `Tile.Construction.Family.OwnedTdnCore.FamOwnedN` to
an arbitrary source), and `owned_of_parts` assembles `OwnedX` from the 21 named family facts.

**The namespace route.** A family that never presents a label of the namespace `Ns` the source
uses on its non-exempt faces (`Free Ns F`, `Presents Ns f σ Dom X`) owns nothing of the source
(`famOwned_of_free`).  Namespaces are literal head lists (`HeadIn H`), and a family's labels are
classified by a literal stem list (`StemIn P`, `StemGrammar P F`): when every stem of `P` is
prefix-incomparable with every head of `H` (`Sep`, decided), the family is free
(`free_of_stemGrammar`).  No stock or generated table is inspected: a stem grammar is read off
the family's generator.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Family.ExemptWorld (OwnedX ownedX_of_families)

/-- The v7g inventory (family names `Fam`). -/
abbrev Inv := Tile.Construction.Labels.Inventory.r5Inventory

/-- The installed (P5 seam-repaired) inventory;
`Tile.Construction.Platform.TileNumbering.platform.tileSet` is its stock. -/
abbrev InstInv := Tile.Construction.Platform.TileNumbering.installedInventory

variable {La : Type} [DecidableEq La]

/-! ## 1. The law per catalogue family -/

/-- **The owned law restricted to the installed family `k`**: every tile of family `k`
presenting the label `f u (σ e)` of a domain tile `u` on the face opposite to a non-exempt
face is an image tile. -/
def FamOwned (S : System 3 La) (f : PhysicalTile 3 La → PhysicalTile 3 String)
    (σ : Direction 3 → Direction 3) (Dom : PhysicalTile 3 La → Prop)
    (X : PhysicalTile 3 La → Direction 3 → Prop) (k : Inv.Fam) : Prop :=
  ∀ u, Dom u → ∀ e, ¬ X u e → ∀ x ∈ (InstInv.family k).stock,
    x (σ e).opposite = f u (σ e) → (f u (σ e)).isSome → x ∈ S.tileSet.image f

/-- `OwnedX` from the law on every family (the platform stock is their union). -/
theorem ownedX_of_famOwned {S : System 3 La} {f : PhysicalTile 3 La → PhysicalTile 3 String}
    {σ : Direction 3 → Direction 3} {Dom : PhysicalTile 3 La → Prop}
    {X : PhysicalTile 3 La → Direction 3 → Prop}
    (h : ∀ k, FamOwned S f σ Dom X k) : OwnedX S f σ Dom X :=
  ownedX_of_families h

/-- **The platform-wide receiver law from its 21 catalogue families.**  Each hypothesis is the
law on one family constructor of `Tile.Construction.Labels.Inventory.Fam` (frames and sides
quantified). -/
theorem owned_of_parts (S : System 3 La) (f : PhysicalTile 3 La → PhysicalTile 3 String)
    (σ : Direction 3 → Direction 3) (Dom : PhysicalTile 3 La → Prop)
    (X : PhysicalTile 3 La → Direction 3 → Prop)
    (hbgate : ∀ j, FamOwned S f σ Dom X (.bgate j))
    (hbgateSide : ∀ s j, FamOwned S f σ Dom X (.bgateSide s j))
    (hcbp : ∀ s, FamOwned S f σ Dom X (.cbp s))
    (hcdprime : ∀ j, FamOwned S f σ Dom X (.cdprime j))
    (hdrp : ∀ j, FamOwned S f σ Dom X (.drp j))
    (hf : ∀ j, FamOwned S f σ Dom X (.f j))
    (hfan : ∀ s, FamOwned S f σ Dom X (.fan s))
    (hfup : ∀ s, FamOwned S f σ Dom X (.fup s))
    (hleg : ∀ j, FamOwned S f σ Dom X (.leg j))
    (horiginGate : ∀ j, FamOwned S f σ Dom X (.originGate j))
    (horiginProbeRace : ∀ j, FamOwned S f σ Dom X (.originProbeRace j))
    (horiginRetCd : ∀ j, FamOwned S f σ Dom X (.originRetCd j))
    (horiginSeal : ∀ j, FamOwned S f σ Dom X (.originSeal j))
    (hq6d : ∀ j, FamOwned S f σ Dom X (.q6d j))
    (hq6eStitch : ∀ j, FamOwned S f σ Dom X (.q6eStitch j))
    (hq6e : ∀ j, FamOwned S f σ Dom X (.q6e j))
    (hrace55 : ∀ j, FamOwned S f σ Dom X (.race55 j))
    (hret : ∀ j, FamOwned S f σ Dom X (.ret j))
    (hretSide : ∀ s j, FamOwned S f σ Dom X (.retSide s j))
    (hseed : FamOwned S f σ Dom X .seed)
    (hz10b : ∀ j, FamOwned S f σ Dom X (.z10b j)) :
    OwnedX S f σ Dom X := by
  apply ownedX_of_famOwned
  intro k
  cases k with
  | bgate j => exact hbgate j
  | bgateSide s j => exact hbgateSide s j
  | cbp s => exact hcbp s
  | cdprime j => exact hcdprime j
  | drp j => exact hdrp j
  | f j => exact hf j
  | fan s => exact hfan s
  | fup s => exact hfup s
  | leg j => exact hleg j
  | originGate j => exact horiginGate j
  | originProbeRace j => exact horiginProbeRace j
  | originRetCd j => exact horiginRetCd j
  | originSeal j => exact horiginSeal j
  | q6d j => exact hq6d j
  | q6eStitch j => exact hq6eStitch j
  | q6e j => exact hq6e j
  | race55 j => exact hrace55 j
  | ret j => exact hret j
  | retSide s j => exact hretSide s j
  | seed => exact hseed
  | z10b j => exact hz10b j

/-! ## 2. The namespace route: a family free of the source's labels owns nothing -/

/-- A family none of whose face labels lies in the namespace `Ns`. -/
def Free (Ns : String → Prop) (F : Family String) : Prop :=
  ∀ x ∈ F.stock, ∀ d ℓ, x d = some ℓ → ¬ Ns ℓ

/-- The source presents only labels of `Ns` on the non-exempt faces of its domain. -/
def Presents (Ns : String → Prop) (f : PhysicalTile 3 La → PhysicalTile 3 String)
    (σ : Direction 3 → Direction 3) (Dom : PhysicalTile 3 La → Prop)
    (X : PhysicalTile 3 La → Direction 3 → Prop) : Prop :=
  ∀ u, Dom u → ∀ e, ¬ X u e → ∀ ℓ, f u (σ e) = some ℓ → Ns ℓ

/-- **A family free of the presented namespace owns nothing of the source.** -/
theorem famOwned_of_free {Ns : String → Prop} {S : System 3 La}
    {f : PhysicalTile 3 La → PhysicalTile 3 String} {σ : Direction 3 → Direction 3}
    {Dom : PhysicalTile 3 La → Prop} {X : PhysicalTile 3 La → Direction 3 → Prop}
    (hP : Presents Ns f σ Dom X) {k : Inv.Fam} (hF : Free Ns (InstInv.family k)) :
    FamOwned S f σ Dom X k := by
  intro u hu e he x hx hxe hs
  obtain ⟨ℓ, hℓ⟩ := Option.isSome_iff_exists.mp hs
  rw [hℓ] at hxe
  exact (hF x hx _ _ hxe (hP u hu e he ℓ hℓ)).elim

/-- Freeness of the installed family from freeness of the v7g family and of the seam output
labels of the P5 fork replacement
(`Tile.Construction.Family.OwnedTdnCore.installed_faces_of_old`). -/
theorem free_installed_of_old (Ns : String → Prop) (k : Inv.Fam)
    (hold : Free Ns (Inv.family k))
    (hseam : ∀ j p, j ≠ 2 → ¬ Ns (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel
        (j + 2) p)) :
    Free Ns (InstInv.family k) :=
  Tile.Construction.Family.OwnedTdnCore.installed_faces_of_old k (fun ℓ => ¬ Ns ℓ) hold hseam

/-! ## 3. Literal head namespaces and literal stem grammars -/

/-- The namespace of the literal heads `H`: labels beginning with one of them. -/
def HeadIn (H : List String) (ℓ : String) : Prop := ∃ h ∈ H, h.toList <+: ℓ.toList

/-- A literal stem `p` separates from every head of `H`: prefix-incomparable with each. -/
def Sep (p : String) (H : List String) : Prop :=
  ∀ h ∈ H, ¬ p.toList <+: h.toList ∧ ¬ h.toList <+: p.toList

instance (p : String) (H : List String) : Decidable (Sep p H) := by
  unfold Sep; infer_instance

/-- A separating stem followed by anything is outside the namespace. -/
theorem not_headIn_of_sep {H : List String} {p rest : String} (hp : Sep p H) :
    ¬ HeadIn H (p ++ rest) := by
  rintro ⟨h, hh, hpre⟩
  obtain ⟨hD1, hD2⟩ := hp h hh
  rw [String.toList_append] at hpre
  have hp1 : p.toList <+: p.toList ++ rest.toList := List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix hpre hp1 with h' | h'
  · exact hD2 h'
  · exact hD1 h'

/-- `ℓ` begins with one of the literal stems `P`. -/
def StemIn (P : List String) (ℓ : String) : Prop := ∃ p ∈ P, ∃ rest, ℓ = p ++ rest

theorem StemIn.lit {P : List String} {ℓ : String} (h : ℓ ∈ P) : StemIn P ℓ :=
  ⟨ℓ, h, "", by simp⟩

theorem StemIn.append {P : List String} {ℓ : String} (h : StemIn P ℓ) (x : String) :
    StemIn P (ℓ ++ x) := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hp, rest ++ x, String.append_assoc ..⟩

theorem StemIn.mono {P P' : List String} {ℓ : String} (h : StemIn P ℓ) (hs : ∀ p ∈ P, p ∈ P') :
    StemIn P' ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hs p hp, rest, rfl⟩

/-- A label with a stem separating from `H` is outside the namespace of `H`. -/
theorem not_headIn_of_stemIn {H P : List String} (hsep : ∀ p ∈ P, Sep p H) {ℓ : String}
    (h : StemIn P ℓ) : ¬ HeadIn H ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact not_headIn_of_sep (hsep p hp)

/-- **A stem grammar of a family**: every non-blank face label begins with one of the literal
stems `P`.  Proved from the generator, never from the stock. -/
def StemGrammar (P : List String) (F : Family String) : Prop :=
  ∀ x ∈ F.stock, ∀ d ℓ, x d = some ℓ → StemIn P ℓ

theorem stemGrammar_of_gen {P : List String} {F : Family String}
    (h : ∀ (i : F.Index) (e : Direction 3) (l : String), F.gen i e = some l → StemIn P l) :
    StemGrammar P F := by
  intro x hx d ℓ hℓ
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hx
  exact h i d ℓ hℓ

theorem stemGrammar_of_faceLabelsIn {P : List String} {F : Family String}
    (h : F.FaceLabelsIn (fun _ ℓ => StemIn P ℓ)) : StemGrammar P F :=
  stemGrammar_of_gen h

/-- **The disjointness table entry**: a family whose stems all separate from the heads `H` is
free of the namespace `HeadIn H`.  The separation is a decidable literal fact. -/
theorem free_of_stemGrammar {H P : List String} {F : Family String} (hG : StemGrammar P F)
    (hsep : ∀ p ∈ P, Sep p H) : Free (HeadIn H) F :=
  fun x hx d ℓ hℓ => not_headIn_of_stemIn hsep (hG x hx d ℓ hℓ)

/-- `HeadIn` is preserved by appending (frame suffixes, side tags). -/
theorem HeadIn.append {H : List String} {ℓ : String} (h : HeadIn H ℓ) (x : String) :
    HeadIn H (ℓ ++ x) := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact hpre.trans (List.prefix_append _ _)⟩

theorem HeadIn.of_stemIn {H : List String} {ℓ : String} (h : StemIn H ℓ) : HeadIn H ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact List.prefix_append _ _⟩

end Tile.Construction.Family.OwnedCore

#print axioms Tile.Construction.Family.OwnedCore.owned_of_parts
#print axioms Tile.Construction.Family.OwnedCore.famOwned_of_free
#print axioms Tile.Construction.Family.OwnedCore.free_installed_of_old
#print axioms Tile.Construction.Family.OwnedCore.free_of_stemGrammar
