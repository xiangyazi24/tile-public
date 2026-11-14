/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.PrivateBondTable
public import Tile.ATAM.SingletonRoot
public import Tile.ATAM.OriginParametric

@[expose] public section


/-!
# Alphabet extension: a private certificate survives a bigger inventory

Every gadget of the platform is certified in a system of its own: its private
tile set `T`, the shared glue physics, temperature one, and whatever seed makes
the certificate convenient.  The platform runs one system `S'` whose inventory
is the union of all those private alphabets.  This file is the transfer that
lets the per-gadget certificates be *reused verbatim* in `S'`.

## What extension costs

`System.State` is `IsLegalAssembly`, and `IsLegalAssembly` names the inventory
(through `UsesOnly`), the temperature and the glue law (through `Stable`).  So
`S.State` and `S'.State` are **not** the same type, and they are not defeq
either: enlarging the inventory strictly *enlarges* the state space.  What is
available is a one-way embedding, `embed`, whose underlying raw assembly is
literally unchanged, and its partial inverse `restrict`, defined exactly on the
states that use no added tile.

That asymmetry is the whole difficulty.  `RegionLocal`'s clauses are universally
quantified over `S.State`; the target clauses are universally quantified over
the *larger* `S'.State`.  No amount of alphabet reasoning can widen a universal
quantifier by itself, so the transfer needs, besides the alphabet hypothesis
`Inert`, one genuinely ambient input: `Ambient`, below.

## The alphabet hypothesis

`Inert S S' priv` says every tile of `S'.tileSet \ S.tileSet` is bond-dead
against every tile of the gadget's alphabet `priv`, in both orders and every
direction, phrased as non-membership in `positiveBondTable` so that a concrete
finite platform discharges it by kernel computation (`Toy.inert` below).

## What transfers for free, and what does not

* `canAttach_extends` — complete.  Around a cell whose occupied neighbours all
  carry alphabet tiles, `S'`-attachability and `S`-attachability agree, *for
  every tile*: old tiles because `EnabledAt` never reads the inventory, new
  tiles because `Inert` denies them their one positive bond at temperature one.
* `portClosed_extends` — complete.  Port closure quantifies over the inventory,
  and the added tiles are handled by `Inert` alone.
* `rimClean_extends` — complete, given the alphabet purity of the rim.
* `regionLocal_extends` — needs `Ambient`.
* `envBlank_extends` — `EnvBlank` speaks about *producible* states, and the two
  systems have different seeds, so it does not transfer at all; it is passed
  through as the platform's own obligation.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM
namespace AlphabetExtension

open PrivateBondTable

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-! ## 1. The extension relation -/

/-- **`S'` extends `S` by alphabet only.**  Same dimension, same glue physics,
same temperature, a larger inventory, and no constraint whatsoever on the two
seeds. -/
structure Extends (S S' : System d Label) : Prop where
  /-- The interaction law is shared. -/
  glue_eq : S'.glue = S.glue
  /-- The inventory only grows. -/
  tileSet_subset : S.tileSet ⊆ S'.tileSet
  /-- The threshold is shared. -/
  temperature_eq : S'.temperature = S.temperature

namespace Extends

/-- Every system extends itself. -/
theorem refl (S : System d Label) : Extends S S :=
  ⟨rfl, Finset.Subset.refl _, rfl⟩

/-- **Extensions compose**, which is what a chain of gadget alphabets needs. -/
theorem trans {S S' S'' : System d Label} (h : Extends S S')
    (h' : Extends S' S'') : Extends S S'' :=
  ⟨h'.glue_eq.trans h.glue_eq, h.tileSet_subset.trans h'.tileSet_subset,
    h'.temperature_eq.trans h.temperature_eq⟩

end Extends

/-- **A legal state of the small system is a legal state of the big one**, with
literally the same raw assembly.  The converse map does not exist: see
`restrict`. -/
def embed {S S' : System d Label} (h : Extends S S') (st : S.State) : S'.State :=
  ⟨st.1, by
    refine ⟨fun p t hpt => h.tileSet_subset (st.2.1 p t hpt), st.2.2.1, ?_⟩
    rw [h.glue_eq, h.temperature_eq]
    exact st.2.2.2⟩

@[simp]
theorem embed_val {S S' : System d Label} (h : Extends S S') (st : S.State) :
    (embed h st).1 = st.1 := rfl

/-- **The partial inverse.**  An extended state comes back to the small system
exactly when it uses no added tile; this is the precise sense in which the two
state spaces fail to coincide. -/
def restrict {S S' : System d Label} (h : Extends S S') (st' : S'.State)
    (huses : UsesOnly S.tileSet st'.1) : S.State :=
  ⟨st'.1, by
    refine ⟨huses, st'.2.2.1, ?_⟩
    have hstable := st'.2.2.2
    rw [h.glue_eq, h.temperature_eq] at hstable
    exact hstable⟩

@[simp]
theorem restrict_val {S S' : System d Label} (h : Extends S S') (st' : S'.State)
    (huses : UsesOnly S.tileSet st'.1) : (restrict h st' huses).1 = st'.1 := rfl

/-- The two maps are mutually inverse where both are defined, so the extended
state space is the old one plus exactly the states that use an added tile. -/
@[simp]
theorem restrict_embed {S S' : System d Label} (h : Extends S S') (st : S.State)
    (huses : UsesOnly S.tileSet (embed h st).1) :
    restrict h (embed h st) huses = st := Subtype.ext rfl

@[simp]
theorem embed_restrict {S S' : System d Label} (h : Extends S S')
    (st' : S'.State) (huses : UsesOnly S.tileSet st'.1) :
    embed h (restrict h st' huses) = st' := Subtype.ext rfl

/-! ## 2. The alphabet hypothesis -/

/-- **The added tiles are bond-dead against the gadget's alphabet.**  Stated as
non-membership in the finite `positiveBondTable` of the extended inventory, so
a concrete platform closes it by `decide`.

The two conjuncts are equivalent under `bondStrength_reverse` because the
direction is quantified; both are kept so that the finite scan a platform runs
is literally symmetric. -/
def Inert (S S' : System d Label)
    (priv : Finset (TileType d (GluePort Label))) : Prop :=
  ∀ u ∈ S'.tileSet \ S.tileSet, ∀ t ∈ priv, ∀ e : Geometry.Direction d,
    ((u, t), e) ∉ positiveBondTable S'.glue.interactionLaw S'.tileSet ∧
      ((t, u), e) ∉ positiveBondTable S'.glue.interactionLaw S'.tileSet

/-- A zero bond is never a table key. -/
theorem not_mem_positiveBondTable_of_eq_zero {S' : System d Label}
    {u t : TileType d (GluePort Label)} {e : Geometry.Direction d}
    (hzero : bondStrength S'.glue.interactionLaw u t e = 0) :
    ((u, t), e) ∉ positiveBondTable S'.glue.interactionLaw S'.tileSet := by
  intro hmem
  have hpos := ((mem_positiveBondTable_iff _ _ _ _ _).1 hmem).2.2
  omega

namespace Inert

variable {S S' : System d Label} {priv : Finset (TileType d (GluePort Label))}

/-- **The semantic reading**: an added tile forms no bond onto an alphabet
tile. -/
theorem bondStrength_eq_zero (hin : Inert S S' priv) (h : Extends S S')
    (hpriv : priv ⊆ S.tileSet) {u t : TileType d (GluePort Label)}
    (humem : u ∈ S'.tileSet) (hu : u ∉ S.tileSet) (ht : t ∈ priv)
    (e : Geometry.Direction d) :
    bondStrength S'.glue.interactionLaw u t e = 0 := by
  by_contra hne
  refine (hin u (Finset.mem_sdiff.2 ⟨humem, hu⟩) t ht e).1 ?_
  exact (mem_positiveBondTable_iff _ _ _ _ _).2
    ⟨humem, h.tileSet_subset (hpriv ht), Nat.pos_of_ne_zero hne⟩

/-- **And none onto it from an alphabet tile.** -/
theorem bondStrength_eq_zero' (hin : Inert S S' priv) (h : Extends S S')
    (hpriv : priv ⊆ S.tileSet) {u t : TileType d (GluePort Label)}
    (humem : u ∈ S'.tileSet) (hu : u ∉ S.tileSet) (ht : t ∈ priv)
    (e : Geometry.Direction d) :
    bondStrength S'.glue.interactionLaw t u e = 0 := by
  by_contra hne
  refine (hin u (Finset.mem_sdiff.2 ⟨humem, hu⟩) t ht e).2 ?_
  exact (mem_positiveBondTable_iff _ _ _ _ _).2
    ⟨h.tileSet_subset (hpriv ht), humem, Nat.pos_of_ne_zero hne⟩

/-- **Shrinking the alphabet is free.** -/
theorem mono (hin : Inert S S' priv)
    {small : Finset (TileType d (GluePort Label))} (hsub : small ⊆ priv) :
    Inert S S' small :=
  fun u hu t ht e => hin u hu t (hsub ht) e

/-- **Two gadgets' alphabets merge.**  This is what makes the platform's
per-gadget certificates simultaneously transferable. -/
theorem union [DecidableEq (TileType d (GluePort Label))]
    {left right : Finset (TileType d (GluePort Label))}
    (hleft : Inert S S' left) (hright : Inert S S' right) :
    Inert S S' (left ∪ right) := by
  intro u hu t ht e
  rcases Finset.mem_union.1 ht with h | h
  · exact hleft u hu t h e
  · exact hright u hu t h e

end Inert

/-- **Inertness is exactly a bond-strength statement**, once the alphabet is
known to live in the small inventory. -/
theorem inert_iff_bondStrength {S S' : System d Label}
    {priv : Finset (TileType d (GluePort Label))} (h : Extends S S')
    (hpriv : priv ⊆ S.tileSet) :
    Inert S S' priv ↔ ∀ u ∈ S'.tileSet \ S.tileSet, ∀ t ∈ priv,
      ∀ e : Geometry.Direction d,
        bondStrength S'.glue.interactionLaw u t e = 0 ∧
          bondStrength S'.glue.interactionLaw t u e = 0 := by
  constructor
  · intro hin u hu t ht e
    obtain ⟨humem, hunot⟩ := Finset.mem_sdiff.1 hu
    exact ⟨hin.bondStrength_eq_zero h hpriv humem hunot ht e,
      hin.bondStrength_eq_zero' h hpriv humem hunot ht e⟩
  · intro hzero u hu t ht e
    exact ⟨not_mem_positiveBondTable_of_eq_zero (hzero u hu t ht e).1,
      not_mem_positiveBondTable_of_eq_zero (hzero u hu t ht e).2⟩

/-- **Inertness composes along a chain of extensions.** -/
theorem Inert.trans {S S' S'' : System d Label}
    {priv : Finset (TileType d (GluePort Label))} (h : Extends S S')
    (h' : Extends S' S'') (hpriv : priv ⊆ S.tileSet)
    (hlow : Inert S S' priv) (hhigh : Inert S' S'' priv) :
    Inert S S'' priv := by
  have hpriv' : priv ⊆ S'.tileSet := hpriv.trans h.tileSet_subset
  refine (inert_iff_bondStrength (h.trans h') hpriv).2 ?_
  intro u hu t ht e
  obtain ⟨humem, hunot⟩ := Finset.mem_sdiff.1 hu
  by_cases hu' : u ∈ S'.tileSet
  · have hlow' := (inert_iff_bondStrength h hpriv).1 hlow u
      (Finset.mem_sdiff.2 ⟨hu', hunot⟩) t ht e
    rw [h'.glue_eq]
    exact hlow'
  · exact (inert_iff_bondStrength h' hpriv').1 hhigh u
      (Finset.mem_sdiff.2 ⟨humem, hu'⟩) t ht e

/-- **Inertness against a bigger platform restricts to any intermediate
system.**  Checking the scan once against the full union inventory is therefore
enough for every stage of an incremental build. -/
theorem Inert.mono_system {S S' S'' : System d Label}
    {priv : Finset (TileType d (GluePort Label))} (h : Extends S S')
    (h' : Extends S' S'') (hpriv : priv ⊆ S.tileSet)
    (hbig : Inert S S'' priv) : Inert S S' priv := by
  refine (inert_iff_bondStrength h hpriv).2 ?_
  intro u hu t ht e
  obtain ⟨humem, hunot⟩ := Finset.mem_sdiff.1 hu
  have hbig' := (inert_iff_bondStrength (h.trans h') hpriv).1 hbig u
    (Finset.mem_sdiff.2 ⟨h'.tileSet_subset humem, hunot⟩) t ht e
  rw [h'.glue_eq] at hbig'
  exact hbig'

/-! ## 3. Attachability transfers -/

/-- **The neighbourhood condition the classifier needs.**  Every occupied
neighbour of `p` carries a tile of the gadget's alphabet, so `Inert` applies to
each of them. -/
def PrivateNeighbourhood (S' : System d Label)
    (priv : Finset (TileType d (GluePort Label))) (st' : S'.State)
    (p : Geometry.Position d) : Prop :=
  ∀ (e : Geometry.Direction d) (t : TileType d (GluePort Label)),
    st'.1 (nbr p e) = some t → t ∈ priv

/-- The same, at every cell of a footprint. -/
def PrivateRim (S' : System d Label) (region : Finset (Geometry.Position d))
    (priv : Finset (TileType d (GluePort Label))) (st' : S'.State) : Prop :=
  ∀ p ∈ region, PrivateNeighbourhood S' priv st' p

omit [DecidableEq Label] in
/-- One face reads one neighbour, so agreeing there is enough. -/
theorem contribution_congr {law : Model.InteractionLaw (GluePort Label)}
    {c c' : RawAssembly d (GluePort Label)} {p : Geometry.Position d}
    {t : TileType d (GluePort Label)} {e : Geometry.Direction d}
    (hnbr : c (nbr p e) = c' (nbr p e)) :
    contribution law c p t e = contribution law c' p t e := by
  have hstep : c (Geometry.Position.translate e.step p) =
      c' (Geometry.Position.translate e.step p) := hnbr
  unfold contribution
  rw [hstep]

omit [DecidableEq Label] in
/-- The finite sum reads only the neighbours. -/
theorem attachmentStrength_congr {law : Model.InteractionLaw (GluePort Label)}
    {c c' : RawAssembly d (GluePort Label)} {p : Geometry.Position d}
    (hnbr : ∀ e : Geometry.Direction d, c (nbr p e) = c' (nbr p e))
    (t : TileType d (GluePort Label)) :
    attachmentStrength law c p t = attachmentStrength law c' p t := by
  unfold attachmentStrength
  exact Finset.sum_congr rfl fun e _ => contribution_congr (hnbr e)

/-- **An old tile attaches in the extension exactly when it attached before.**
`EnabledAt` reads the temperature, the law and the neighbours, and never the
inventory, so nothing but the membership test can change — and for an old tile
that test is settled on both sides. -/
theorem canAttach_congr {S S' : System d Label} (h : Extends S S')
    {st : S.State} {st' : S'.State} {p : Geometry.Position d}
    {t : TileType d (GluePort Label)} (ht : t ∈ S.tileSet)
    (hp : st.1 p = st'.1 p)
    (hnbr : ∀ e : Geometry.Direction d, st.1 (nbr p e) = st'.1 (nbr p e)) :
    S.CanAttach st p t ↔ S'.CanAttach st' p t := by
  unfold System.CanAttach EnabledAt
  rw [h.temperature_eq, h.glue_eq, attachmentStrength_congr hnbr t]
  constructor
  · rintro ⟨-, hvac, hstr⟩
    refine ⟨h.tileSet_subset ht, ?_, hstr⟩
    change st'.1 p = none
    rw [← hp]
    exact hvac
  · rintro ⟨-, hvac, hstr⟩
    refine ⟨ht, ?_, hstr⟩
    change st.1 p = none
    rw [hp]
    exact hvac

/-- **An added tile never attaches inside a private neighbourhood.**  At
temperature one an attachment needs one strictly positive bond onto an occupied
neighbour; every such neighbour is an alphabet tile, and `Inert` kills every
bond onto those. -/
theorem not_canAttach_of_new_tile {S S' : System d Label} (h : Extends S S')
    (htemp : S.temperature = 1) {priv : Finset (TileType d (GluePort Label))}
    (hin : Inert S S' priv) {st' : S'.State} {p : Geometry.Position d}
    {u : TileType d (GluePort Label)} (hu : u ∉ S.tileSet)
    (hnb : PrivateNeighbourhood S' priv st' p) : ¬S'.CanAttach st' p u := by
  intro hattach
  have htemp' : S'.temperature = 1 := h.temperature_eq.trans htemp
  obtain ⟨humem, -, e, neighbour, hval, hmem, hpos⟩ :=
    (canAttach_one_iff_exists_positive_neighbor S' htemp' st' p u).1 hattach
  refine (hin u (Finset.mem_sdiff.2 ⟨humem, hu⟩) neighbour
    (hnb e neighbour hval) e).1 ?_
  exact (mem_positiveBondTable_iff _ _ _ _ _).2 ⟨humem, hmem, hpos⟩

/-- **The full attachment transfer.**  Around a cell with a private
neighbourhood the two systems classify *every* candidate tile identically. -/
theorem canAttach_extends {S S' : System d Label} (h : Extends S S')
    (htemp : S.temperature = 1) {priv : Finset (TileType d (GluePort Label))}
    (hin : Inert S S' priv) {st : S.State} {st' : S'.State}
    {p : Geometry.Position d} (hp : st.1 p = st'.1 p)
    (hnbr : ∀ e : Geometry.Direction d, st.1 (nbr p e) = st'.1 (nbr p e))
    (hnb : PrivateNeighbourhood S' priv st' p)
    (t : TileType d (GluePort Label)) :
    S'.CanAttach st' p t ↔ S.CanAttach st p t := by
  by_cases ht : t ∈ S.tileSet
  · exact (canAttach_congr h ht hp hnbr).symm
  · exact ⟨fun hc => absurd hc (not_canAttach_of_new_tile h htemp hin ht hnb),
      fun hc => absurd hc.1 ht⟩

/-! ## 4. The window a gadget reads -/

/-- **Everything a footprint's contract can look at**: the entry cell, the
footprint, and every neighbour of a footprint cell.  `Phase`, `RimClean`,
`Fed`-by-content and `CanAttach`-inside all read this set and nothing else. -/
def InWindow (region : Finset (Geometry.Position d))
    (entry p : Geometry.Position d) : Prop :=
  p = entry ∨ p ∈ region ∨
    ∃ q ∈ region, ∃ e : Geometry.Direction d, p = nbr q e

/-- Two states of two systems carry the same tiles on the window. -/
def AgreeOn {S S' : System d Label} (region : Finset (Geometry.Position d))
    (entry : Geometry.Position d) (st : S.State) (st' : S'.State) : Prop :=
  ∀ p, InWindow region entry p → st.1 p = st'.1 p

/-- **The same chronology, read in the extended system.**  `RegionChronology`
carries no field whose type mentions the system, so this only retypes it. -/
def transfer (S' : System d Label) {S : System d Label} {N : ℕ}
    (C : RegionChronology S N) : RegionChronology S' N where
  region := C.region
  pos := C.pos
  tile := C.tile
  pos_mem := C.pos_mem
  pos_injective := C.pos_injective

@[simp]
theorem transfer_region (S' : System d Label) {S : System d Label} {N : ℕ}
    (C : RegionChronology S N) : (transfer S' C).region = C.region := rfl

@[simp]
theorem transfer_pos (S' : System d Label) {S : System d Label} {N : ℕ}
    (C : RegionChronology S N) : (transfer S' C).pos = C.pos := rfl

@[simp]
theorem transfer_tile (S' : System d Label) {S : System d Label} {N : ℕ}
    (C : RegionChronology S N) : (transfer S' C).tile = C.tile := rfl

/-- **The phase is a window fact.** -/
theorem phase_transfer {S S' : System d Label} {N : ℕ}
    {C : RegionChronology S N} {entry : Geometry.Position d} {st : S.State}
    {st' : S'.State} (hagree : AgreeOn C.region entry st st')
    (i : Fin (N + 1)) : (transfer S' C).Phase i st' ↔ C.Phase i st := by
  have hpos : ∀ j : Fin N, st.1 (C.pos j) = st'.1 (C.pos j) := fun j =>
    hagree _ (Or.inr (Or.inl (C.pos_mem j)))
  constructor
  · rintro ⟨hfilled, hvacant⟩
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rw [hpos j]
      exact hfilled j hj
    · change st.1 (C.pos j) = none
      rw [hpos j]
      exact hvacant j hj
  · rintro ⟨hfilled, hvacant⟩
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · change st'.1 (C.pos j) = some (C.tile j)
      rw [← hpos j]
      exact hfilled j hj
    · change st'.1 (C.pos j) = none
      rw [← hpos j]
      exact hvacant j hj

/-- **A clean rim in the extension is a clean rim below it.**  This direction is
free: `RimClean` quantifies over the inventory, and the extended inventory is
the larger one. -/
theorem rimClean_of_extends {S S' : System d Label} (h : Extends S S') {N : ℕ}
    {C : RegionChronology S N} {entry : Geometry.Position d} {st : S.State}
    {st' : S'.State} (hagree : AgreeOn C.region entry st st')
    (hrim : RimClean S' C.region entry st') :
    RimClean S C.region entry st := by
  intro p hp hvac e hout hentry t ht
  have hpp : st.1 p = st'.1 p := hagree p (Or.inr (Or.inl hp))
  have hnbr : st.1 (nbr p e) = st'.1 (nbr p e) :=
    hagree _ (Or.inr (Or.inr ⟨p, hp, e, rfl⟩))
  have hvac' : Configuration.Vacant st'.1 p := by
    change st'.1 p = none
    rw [← hpp]
    exact hvac
  have hzero := hrim p hp hvac' e hout hentry t (h.tileSet_subset ht)
  rw [h.glue_eq] at hzero
  rw [contribution_congr (law := S.glue.interactionLaw) hnbr]
  exact hzero

/-- **And the rim stays clean upward**, which is the direction that needs the
alphabet hypothesis: an added tile could only be fed by an occupied neighbour of
a vacant footprint cell, and every such neighbour is an alphabet tile. -/
theorem rimClean_extends {S S' : System d Label} (h : Extends S S')
    {priv : Finset (TileType d (GluePort Label))} (hpriv : priv ⊆ S.tileSet)
    (hin : Inert S S' priv) {N : ℕ} {C : RegionChronology S N}
    {entry : Geometry.Position d} {st : S.State} {st' : S'.State}
    (hagree : AgreeOn C.region entry st st')
    (hwin : PrivateRim S' C.region priv st')
    (hrim : RimClean S C.region entry st) :
    RimClean S' C.region entry st' := by
  intro p hp hvac e hout hentry t ht
  have hpp : st.1 p = st'.1 p := hagree p (Or.inr (Or.inl hp))
  have hnbr : st.1 (nbr p e) = st'.1 (nbr p e) :=
    hagree _ (Or.inr (Or.inr ⟨p, hp, e, rfl⟩))
  by_cases hts : t ∈ S.tileSet
  · have hvacS : Configuration.Vacant st.1 p := by
      change st.1 p = none
      rw [hpp]
      exact hvac
    have hzero := hrim p hp hvacS e hout hentry t hts
    rw [h.glue_eq, ← contribution_congr (law := S.glue.interactionLaw) hnbr]
    exact hzero
  · unfold contribution
    cases hval : st'.1 (Geometry.Position.translate e.step p) with
    | none => rfl
    | some neighbour =>
        have hmem : neighbour ∈ priv := hwin p hp e neighbour hval
        exact hin.bondStrength_eq_zero h hpriv ht hts hmem e

/-! ## 5. The residual ambient obligation -/

/-- **What alphabet reasoning cannot supply.**  The certificate's clauses run
over `S.State`; the target's run over the strictly larger `S'.State`.  These two
fields are exactly the gap, and both are platform facts about the states the
gadget is actually asked about — those satisfying its own feeding predicate.

* `private_rim`: around the footprint, the extended state shows only alphabet
  tiles.  This is what licenses `Inert` at every face the classifier reads, and
  it is decidable cell by cell for a concrete layout.
* `shadow`: each such extended state is mirrored, on the window only, by some
  legal state of the private system that is fed.  The mirror carries no
  information about the rest of the plane; it exists precisely because the
  gadget's window is a legal private configuration. -/
structure Ambient (S S' : System d Label) {N : ℕ} (C : RegionChronology S N)
    (entry : Geometry.Position d)
    (priv : Finset (TileType d (GluePort Label)))
    (Fed : S.State → Prop) (Fed' : S'.State → Prop) : Prop where
  /-- The footprint sees only alphabet tiles. -/
  private_rim : ∀ st' : S'.State, Fed' st' → PrivateRim S' C.region priv st'
  /-- Every fed extended state is mirrored on the window by a fed private one. -/
  shadow : ∀ st' : S'.State, Fed' st' →
    ∃ st : S.State, AgreeOn C.region entry st st' ∧ Fed st

/-- **The obligation is not vacuous.**  With no tile added it is discharged
outright, as soon as the declared alphabet covers the inventory: the mirror is
the state itself.  This pins down that `Ambient` asks only for what extension
genuinely removes. -/
theorem Ambient.refl {S : System d Label} {N : ℕ} {C : RegionChronology S N}
    {entry : Geometry.Position d}
    {priv : Finset (TileType d (GluePort Label))} {Fed : S.State → Prop}
    (hcover : S.tileSet ⊆ priv) : Ambient S S C entry priv Fed Fed where
  private_rim := fun st' _ _ _ e t hval => hcover (st'.2.1 (nbr _ e) t hval)
  shadow := fun st' hfed => ⟨st', fun _ _ => rfl, hfed⟩

/-! ## 6. The transfer theorems -/

/-- **The local contract transfers.**  Clause by clause: `entry_not_mem` is
retyping; `fed_occupied` reads the entry cell through the shadow;
`unique_inside` and `done_inside` are the shadow's classifier moved across
`canAttach_extends`. -/
theorem regionLocal_extends {S S' : System d Label} (h : Extends S S')
    (htemp : S.temperature = 1) {priv : Finset (TileType d (GluePort Label))}
    (hin : Inert S S' priv) {N : ℕ} {C : RegionChronology S N}
    {entry : Geometry.Position d} {Fed : S.State → Prop}
    {Fed' : S'.State → Prop} (hamb : Ambient S S' C entry priv Fed Fed')
    (hloc : RegionLocal S C entry Fed) :
    RegionLocal S' (transfer S' C) entry Fed' where
  entry_not_mem := hloc.entry_not_mem
  fed_occupied := by
    intro st' hfed hvac
    obtain ⟨st, hagree, hfeds⟩ := hamb.shadow st' hfed
    refine hloc.fed_occupied st hfeds ?_
    change st.1 entry = none
    rw [hagree entry (Or.inl rfl)]
    exact hvac
  unique_inside := by
    intro i st' hphase hrim hfed p hp t
    obtain ⟨st, hagree, hfeds⟩ := hamb.shadow st' hfed
    have hpreg : p ∈ C.region := hp
    have hpp : st.1 p = st'.1 p := hagree p (Or.inr (Or.inl hpreg))
    have hnbr : ∀ e : Geometry.Direction d,
        st.1 (nbr p e) = st'.1 (nbr p e) := fun e =>
      hagree _ (Or.inr (Or.inr ⟨p, hpreg, e, rfl⟩))
    rw [canAttach_extends h htemp hin hpp hnbr
      (hamb.private_rim st' hfed p hpreg) t]
    exact hloc.unique_inside i st ((phase_transfer hagree i.castSucc).1 hphase)
      (rimClean_of_extends h hagree hrim) hfeds p hpreg t
  done_inside := by
    intro st' hphase hrim hfed p hp t
    obtain ⟨st, hagree, hfeds⟩ := hamb.shadow st' hfed
    have hpreg : p ∈ C.region := hp
    have hpp : st.1 p = st'.1 p := hagree p (Or.inr (Or.inl hpreg))
    have hnbr : ∀ e : Geometry.Direction d,
        st.1 (nbr p e) = st'.1 (nbr p e) := fun e =>
      hagree _ (Or.inr (Or.inr ⟨p, hpreg, e, rfl⟩))
    rw [canAttach_extends h htemp hin hpp hnbr
      (hamb.private_rim st' hfed p hpreg) t]
    exact hloc.done_inside st ((phase_transfer hagree (Fin.last N)).1 hphase)
      (rimClean_of_extends h hagree hrim) hfeds p hpreg t

/-- **Port closure transfers on the alphabet alone.**  Old tiles are the
hypothesis; added tiles are `Inert` read in the opposite direction. -/
theorem portClosed_extends {S S' : System d Label} (h : Extends S S')
    {priv : Finset (TileType d (GluePort Label))} (hpriv : priv ⊆ S.tileSet)
    (hin : Inert S S' priv) {N : ℕ} {C : RegionChronology S N}
    (htiles : ∀ i, C.tile i ∈ priv)
    {ports : Finset (Geometry.Position d)} (hports : PortClosed S C ports) :
    PortClosed S' (transfer S' C) ports := by
  intro i e hout hport t ht
  by_cases hts : t ∈ S.tileSet
  · rw [h.glue_eq]
    exact hports i e hout hport t hts
  · have hzero := hin.bondStrength_eq_zero h hpriv ht hts (htiles i) e.opposite
    unfold bondStrength at hzero
    rw [Geometry.Direction.opposite_opposite] at hzero
    exact hzero

/-- **The environment does not transfer.**  `EnvBlank` speaks about producible
states, producibility is measured from the seed, and the two seeds are
unrelated by `Extends`.  So this is a pass-through: both clauses are the
platform's own obligations, recorded here in the shape `forced_at` consumes. -/
theorem envBlank_extends {S S' : System d Label} {N : ℕ}
    {C : RegionChronology S N} {entry : Geometry.Position d}
    {dead : Finset (Geometry.Position d)}
    (hrim : ∀ st' : S'.State, S'.Producible st' →
      RimClean S' C.region entry st')
    (hocc : ∀ st' : S'.State, S'.Producible st' → ∀ q ∈ dead,
      ¬Configuration.Vacant st'.1 q) :
    EnvBlank S' (transfer S' C) entry dead where
  rim := hrim
  occupied := hocc

/-- **The useful form of the same obligation.**  If every producible extended
state has an alphabet-pure footprint and a window shadow whose rim is clean in
the private system, then `rimClean_extends` supplies the rim clause and only the
occupancy of the spent ports is left. -/
theorem envBlank_extends_of_shadow {S S' : System d Label} (h : Extends S S')
    {priv : Finset (TileType d (GluePort Label))} (hpriv : priv ⊆ S.tileSet)
    (hin : Inert S S' priv) {N : ℕ} {C : RegionChronology S N}
    {entry : Geometry.Position d} {dead : Finset (Geometry.Position d)}
    (hwin : ∀ st' : S'.State, S'.Producible st' →
      PrivateRim S' C.region priv st')
    (hshadow : ∀ st' : S'.State, S'.Producible st' → ∃ st : S.State,
      AgreeOn C.region entry st st' ∧ RimClean S C.region entry st)
    (hocc : ∀ st' : S'.State, S'.Producible st' → ∀ q ∈ dead,
      ¬Configuration.Vacant st'.1 q) :
    EnvBlank S' (transfer S' C) entry dead := by
  refine envBlank_extends (fun st' hprod => ?_) hocc
  obtain ⟨st, hagree, hrim⟩ := hshadow st' hprod
  exact rimClean_extends h hpriv hin hagree (hwin st' hprod) hrim

/-- **The gadget contract at the platform's alphabet.**  A private local
contract, a private port closure, the alphabet hypothesis, the ambient
obligation, and the platform's own feeding and environment facts. -/
theorem forced_at_extends {S S' : System d Label} (h : Extends S S')
    (htemp : S.temperature = 1) {priv : Finset (TileType d (GluePort Label))}
    (hpriv : priv ⊆ S.tileSet) (hin : Inert S S' priv) {N : ℕ}
    {C : RegionChronology S N} {entry exit : Geometry.Position d}
    {Fed : S.State → Prop} {Fed' : S'.State → Prop}
    {dead : Finset (Geometry.Position d)} (htiles : ∀ i, C.tile i ∈ priv)
    (hloc : RegionLocal S C entry Fed)
    (hports : PortClosed S C (insert entry (insert exit dead)))
    (hamb : Ambient S S' C entry priv Fed Fed')
    (hpres : ∀ st' : S'.State, S'.Producible st' → ∀ (p : Geometry.Position d)
      (t : TileType d (GluePort Label)) (hc : S'.CanAttach st' p t), Fed' st' →
      p ≠ entry → Fed' (S'.attachState st' p t hc))
    (henv : EnvBlank S' (transfer S' C) entry dead) :
    RegionForced S' (transfer S' C) entry exit Fed' :=
  forced_at (regionLocal_extends h htemp hin hamb hloc)
    (portClosed_extends h hpriv hin htiles hports) hpres henv

/-! ## 7. A worked pair of toy systems

Two one-dimensional systems over the glue alphabet `Bool`.  The private one
carries a two-tile chain alphabet speaking only the glue `true`; the extended
one adds a tile speaking only `false`, and is seeded differently.  The alphabet
hypothesis is closed by kernel computation. -/

namespace Toy

/-- Every glue identity has strength one. -/
def glue : GluePhysics Bool where
  strength := fun _ => 1

/-- The one-dimensional toy tiles. -/
abbrev ToyTile := TileType 1 (GluePort Bool)

private instance : DecidableEq ToyTile :=
  fun left right => Fintype.decidablePiFintype left right

/-- Bonds on its positive face with the glue `true`. -/
def leftTile : ToyTile := fun e =>
  match e.sign with
  | .negative => none
  | .positive => some true

/-- Bonds on its negative face with the glue `true`. -/
def rightTile : ToyTile := fun e =>
  match e.sign with
  | .negative => some true
  | .positive => none

/-- The added tile speaks only the glue `false`, on both faces. -/
def addedTile : ToyTile := fun _ => some false

/-- The gadget's private alphabet. -/
def smallInv : Finset ToyTile := {leftTile, rightTile}

/-- The platform inventory. -/
def bigInv : Finset ToyTile := {leftTile, rightTile, addedTile}

/-- A singleton seed uses only an inventory that contains its tile. -/
theorem raw_usesOnly {inv : Finset ToyTile} {tile : ToyTile} (h : tile ∈ inv) :
    UsesOnly inv (System.SingletonRoot.raw Geometry.Position.origin tile) := by
  intro p candidate hvalue
  by_cases hp : p = Geometry.Position.origin
  · subst hp
    rw [System.SingletonRoot.raw_root] at hvalue
    exact Option.some.inj hvalue ▸ h
  · rw [System.SingletonRoot.raw_of_ne tile hp] at hvalue
    exact absurd hvalue (by simp)

/-- The gadget's own private system, seeded on its own alphabet. -/
def small : System 1 Bool where
  glue := glue
  tileSet := smallInv
  seed := System.SingletonRoot.raw Geometry.Position.origin leftTile
  temperature := 1
  temperature_pos := Nat.one_pos
  seed_finite := by
    rw [System.SingletonRoot.raw_support]
    exact Set.finite_singleton _
  seed_isAssembly := System.SingletonRoot.raw_isAssembly _ _
  seed_usesOnly := raw_usesOnly (by decide)
  seed_stable :=
    stable_one_of_bindingConnected
      (System.SingletonRoot.raw_bindingConnected glue.interactionLaw _ _)

/-- The platform system: one more tile, and a different seed. -/
def big : System 1 Bool where
  glue := glue
  tileSet := bigInv
  seed := System.SingletonRoot.raw Geometry.Position.origin addedTile
  temperature := 1
  temperature_pos := Nat.one_pos
  seed_finite := by
    rw [System.SingletonRoot.raw_support]
    exact Set.finite_singleton _
  seed_isAssembly := System.SingletonRoot.raw_isAssembly _ _
  seed_usesOnly := raw_usesOnly (by decide)
  seed_stable :=
    stable_one_of_bindingConnected
      (System.SingletonRoot.raw_bindingConnected glue.interactionLaw _ _)

/-- The platform inventory is an alphabet extension of the private one. -/
theorem extends_small_big : Extends small big where
  glue_eq := rfl
  tileSet_subset := by decide
  temperature_eq := rfl

/-- Both systems run at temperature one. -/
theorem small_temperature : small.temperature = 1 := rfl

/-- The private alphabet lies in the private inventory. -/
theorem priv_subset : smallInv ⊆ small.tileSet := Finset.Subset.refl _

/-- **The alphabet hypothesis, by kernel computation.**  The added tile speaks
`false` on both faces and the alphabet speaks `true`, so the complete
three-by-two-by-two scan closes. -/
theorem inert : Inert small big smallInv := by
  unfold Inert
  decide

end Toy

/-! ### Axiom audit -/

#print axioms canAttach_extends
#print axioms regionLocal_extends
#print axioms portClosed_extends
#print axioms rimClean_extends
#print axioms envBlank_extends
#print axioms forced_at_extends
#print axioms Inert.trans
#print axioms Inert.mono_system
#print axioms Ambient.refl
#print axioms Toy.extends_small_big
#print axioms Toy.inert

end AlphabetExtension
end ATAM
end Tile
