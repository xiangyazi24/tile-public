/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.PrivateOrigin
public import Tile.ATAM.OriginParametric

@[expose] public section


/-!
# Every gadget's environment obligation, from one global provenance invariant

Each gadget contract in this development is split the same way: the clauses that
quantify over arbitrary *legal* states are local and are discharged by a finite
scan, and the two clauses that quantify over *producible* states are not.  Those
two are the environment, and they appear under three names —
`Tile.ATAM.EnvBlank`'s `rim`, `Tile.Section4.Paper.ShiftRow.StackEnv`, and
`Tile.Section4.Paper.EntryScan.EntryEnv`'s `frozen` and `rim`.  Up to now every
one of them was a hypothesis handed to the caller.

This file proves the generic environment facts from the provenance invariant
of `Tile.ATAM.PrivateOrigin`. The concrete ShiftRow stack and SelectionRow entry
adapters live in `Tile.Section4.Paper.EnvFromProvenance`.

## The argument

`PrivateOriginInv` says that in a producible state every occurrence of a private
tile is the canonical occurrence of one gadget instance.  Add three platform
facts — every inventory tile is private or fixture, an instance's cells lie in
its declared region, and distinct instances have disjoint regions — and the
*identity* of every occupied cell is known: it is either a fixture cell or a
cell of exactly one instance, carrying that instance's family alphabet.

`RimClean` reads outward from a vacant cell `p` of `I`'s region along a face
whose neighbour lies outside the region and is not the entry.  The neighbour is
therefore an occupied cell of some *other* instance `J`, or a fixture cell, and
in each case a static bond fact closes the face: `fixture_inert`, `inert`
(different families) or `sameFamily_bond` (same family, different instances).
The declared hand-off seams need no exemption clause of their own, because
`RimClean` already exempts the entry by name and the exit is a region cell, so
the two geometric guards `nbr p e ∉ regionOf I` and `nbr p e ≠ entry I` *are*
the off-seam condition.  This is `rimClean_of_provenance`, and it holds at every
producible state with no phase, feed or rim premise at all.

## What the candidate tile ranges over

`RimClean` asks its condition for every `t ∈ S.tileSet`, not for the instance's
own alphabet: it is the statement that *nothing whatsoever* attaches at `p` from
that face.  So `inert` and `sameFamily_bond` quantify the candidate over the
whole inventory and only the occupied neighbour over `alph (fam J)`.  This is
the one place where the shape here is strictly stronger than the extension-style
`Tile.ATAM.Inert` of `AlphabetExtension`, whose `inert_iff_bondStrength` pairs
two named alphabets; a platform still proves it by the same finite bond scan.

## The outward direction, and what is genuinely false

The mirror statement — *nothing outside `I` is attachable* — is false in any
platform with more than one live gadget, and `not_outsideFrozenAll` records
that: one producible attachment anywhere outside `I` refutes it outright.  What
`RegionForced.outside_frozen` and `EntryEnv.frozen` actually ask is weaker and
true: placing one of `I`'s cells does not change attachability at a cell outside
`I`'s region, away from the exit.  Provenance identifies the placed tile as
`I`'s own, and then two things can happen at an outside neighbour — either the
face is bond-dead (`outward_seam`) or the cell is a declared blocker that the
fixture keeps occupied.  Both routes are needed: `EntryScan`'s own
`a1_opens_a_blocked_gate` exhibits an entry tile that *does* open gate cells
outside the footprint, and the real row survives only because those cells are
never vacant.  So `blockers` is a platform field and its occupancy is an
argument, exactly as `EnvBlank.occupied` supplies it for the dead ports.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM
namespace EnvFromProvenance

open Tile.ATAM.PrivateOrigin

variable {d : ℕ} {Label : Type*} [DecidableEq Label] {S : System d Label}

/-! ## 0. Reading one face -/

/-- **An occupied neighbour contributes its bond**, in the form the rim lemmas
read it.  The companion of `contribution_of_vacant_nbr`. -/
theorem contribution_of_some {st : S.State} {p : Geometry.Position d}
    {e : Geometry.Direction d} {t u : TileType d (GluePort Label)}
    (h : st.1 (nbr p e) = some u) :
    contribution S.glue.interactionLaw st.1 p t e =
      bondStrength S.glue.interactionLaw t u e := by
  simp only [contribution, nbr] at h ⊢
  rw [h]

/-- **A cell the seed already fills is occupied in every producible state.** -/
theorem seed_isSubconfiguration {st : S.State} (hprod : S.Producible st) :
    Configuration.IsSubconfiguration S.seedState.1 st.1 := by
  rcases hprod with hfin | ⟨run, rfl⟩
  · change Relation.ReflTransGen S.OneStep S.seedState st at hfin
    induction hfin with
    | refl => exact Configuration.isSubconfiguration_refl _
    | @tail middle finish _hprefix hstep ih =>
        exact ih.trans (hstep.isSubconfiguration S)
  · have h0 := run.stage_le_limitRaw S 0
    rw [run.start] at h0
    exact h0

/-- **Seed-planted ports stay planted.**  This is what a platform uses to feed
`EnvBlank.occupied`: the fixture put the blocker there before anything ran. -/
theorem occupied_of_seed {q : Geometry.Position d} {st : S.State}
    (hprod : S.Producible st) (h : ¬Configuration.Vacant S.seedState.1 q) :
    ¬Configuration.Vacant st.1 q := by
  intro hv
  apply h
  by_contra hne
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hne
  have hst := seed_isSubconfiguration hprod q a ha
  rw [show st.1 q = none from hv] at hst
  exact Option.some_ne_none a hst.symm

/-! ## 1. The platform -/

/-- **A platform**: a whole temperature-one construction, seen only through its
provenance discipline.

The data is an atlas with its classifier, a partition of the instances into
families with one alphabet each, a fixture alphabet with the cells it may
occupy, and, per instance, a region, an entry, an exit and the blockers the
fixture keeps full on its behalf.

The static facts are of three kinds.  *Geometry*: an instance's cells lie in its
region, distinct instances have disjoint regions, and no fixture cell lies
inside a region.  *Provenance*: every inventory tile is private or fixture, and
fixture tiles occur only at fixture cells.  *Bonds*: four finite scans, three
inward and one outward, each stated exactly at the faces the rim conditions
read, so a concrete platform closes them by `decide` over its bond table. -/
structure Platform (S : System d Label) where
  /-- The provenance atlas of the whole construction. -/
  A : Atlas S
  /-- Its private attachment classifier. -/
  classifier : Classifier A
  /-- The gadget families. -/
  Family : Type
  /-- Which family an instance belongs to. -/
  fam : A.Instance → Family
  /-- The alphabet one family may deposit. -/
  alph : Family → Finset (TileType d (GluePort Label))
  /-- The tiles the seed and the previous construction own. -/
  fixture : Finset (TileType d (GluePort Label))
  /-- The cells at which fixture tiles may sit. -/
  fixtureCells : Set (Geometry.Position d)
  /-- One instance's declared footprint. -/
  regionOf : A.Instance → Finset (Geometry.Position d)
  /-- Its entry cell, outside the footprint. -/
  entry : A.Instance → Geometry.Position d
  /-- Its exit cell, the one face it publishes through. -/
  exitOf : A.Instance → Geometry.Position d
  /-- The outside cells the fixture keeps occupied on its behalf. -/
  blockers : A.Instance → Finset (Geometry.Position d)
  /-- Every slot role belongs to its instance's family alphabet. -/
  expected_mem : ∀ (I : A.Instance) (payload : A.Payload) (q : A.Slot),
    A.expected I payload q ∈ alph (fam I)
  /-- The region contains all of the instance's cells. -/
  cell_mem_region : ∀ (I : A.Instance) (q : A.Slot), A.cell I q ∈ regionOf I
  /-- Distinct instances occupy disjoint regions. -/
  regions_disjoint : ∀ {I J : A.Instance}, I ≠ J →
    Disjoint (regionOf I) (regionOf J)
  /-- Every inventory tile is private to the atlas or a fixture tile. -/
  private_or_fixture : ∀ t ∈ S.tileSet, A.Private t ∨ t ∈ fixture
  /-- A fixture tile is only ever seen where the fixture put it. -/
  fixture_cells : ∀ st : S.State, S.Producible st →
    ∀ (p : Geometry.Position d) (t : TileType d (GluePort Label)),
      st.1 p = some t → t ∈ fixture → p ∈ fixtureCells
  /-- No fixture cell lies inside an instance's footprint. -/
  fixture_off_region : ∀ (I : A.Instance), ∀ p ∈ regionOf I, p ∉ fixtureCells
  /-- **The fixture is inert inward**, at the faces `RimClean` reads. -/
  fixture_inert : ∀ (I : A.Instance), ∀ p ∈ regionOf I,
    ∀ e : Geometry.Direction d, nbr p e ∉ regionOf I → nbr p e ≠ entry I →
      nbr p e ∈ fixtureCells → ∀ t ∈ S.tileSet, ∀ u ∈ fixture,
        bondStrength S.glue.interactionLaw t u e = 0
  /-- **Cross-family inertness.**  Off the declared seam — that is, at a face
  leaving `I`'s footprint for a foreign one and missing `I`'s entry — a tile of
  another family offers no bond to any inventory tile. -/
  inert : ∀ {I J : A.Instance}, fam I ≠ fam J → ∀ p ∈ regionOf I,
    ∀ e : Geometry.Direction d, nbr p e ∈ regionOf J → nbr p e ∉ regionOf I →
      nbr p e ≠ entry I → ∀ t ∈ S.tileSet, ∀ u ∈ alph (fam J),
        bondStrength S.glue.interactionLaw t u e = 0
  /-- **Within-family separation.**  Two instances of one family are at stride
  offsets and expose glue only on their entry and exit faces, so off the seam
  they are mutually dead as well.  Kept apart from `inert` because a platform
  proves it from stride geometry, not from alphabet separation. -/
  sameFamily_bond : ∀ {I J : A.Instance}, fam I = fam J → I ≠ J →
    ∀ p ∈ regionOf I, ∀ e : Geometry.Direction d, nbr p e ∈ regionOf J →
      nbr p e ∉ regionOf I → nbr p e ≠ entry I → ∀ t ∈ S.tileSet,
        ∀ u ∈ alph (fam J), bondStrength S.glue.interactionLaw t u e = 0
  /-- **The outward seam.**  Read from an outside cell that is neither the exit
  nor a declared blocker, `I`'s own alphabet offers no bond back. -/
  outward_seam : ∀ (I : A.Instance) (p : Geometry.Position d),
    p ∉ regionOf I → p ≠ exitOf I → p ∉ blockers I →
      ∀ e : Geometry.Direction d, nbr p e ∈ regionOf I → ∀ t ∈ S.tileSet,
        ∀ u ∈ alph (fam I), bondStrength S.glue.interactionLaw t u e = 0

/-! ## 2. Who owns an occupied cell -/

/-- **Every occupied cell of a producible state is explained.**  It carries
either a fixture tile at a fixture cell, or the alphabet of the unique instance
whose region contains it.  This is the whole use of `PrivateOriginInv`. -/
theorem owner_of_occupied (P : Platform S) {st : S.State}
    (hprod : S.Producible st) {p : Geometry.Position d}
    {u : TileType d (GluePort Label)} (h : st.1 p = some u) :
    (u ∈ P.fixture ∧ p ∈ P.fixtureCells) ∨
      ∃ J : P.A.Instance, p ∈ P.regionOf J ∧ u ∈ P.alph (P.fam J) := by
  have hmem : u ∈ S.tileSet := st.2.1 p u h
  rcases P.private_or_fixture u hmem with hpriv | hfix
  · obtain ⟨J, r, payload, howns, hexp, _, _⟩ :=
      privateOriginInv_of_producible P.classifier hprod p u h hpriv
    refine Or.inr ⟨J, ?_, ?_⟩
    · rw [← P.A.owns_cell howns]
      exact P.cell_mem_region J r
    · rw [← hexp]
      exact P.expected_mem J payload r
  · exact Or.inl ⟨hfix, P.fixture_cells st hprod p u h hfix⟩

/-- **The unique owner of a region cell.**  A cell inside `I`'s footprint that
carries a tile carries one of `I`'s own. -/
theorem alph_of_region_occupied (P : Platform S) (I : P.A.Instance)
    {st : S.State} (hprod : S.Producible st) {p : Geometry.Position d}
    (hp : p ∈ P.regionOf I) {u : TileType d (GluePort Label)}
    (h : st.1 p = some u) : u ∈ P.alph (P.fam I) := by
  rcases owner_of_occupied P hprod h with ⟨_, hcell⟩ | ⟨J, hJ, hualph⟩
  · exact absurd hcell (P.fixture_off_region I p hp)
  · have hIJ : J = I := by
      by_contra hne
      exact (Finset.disjoint_left.mp (P.regions_disjoint hne) hJ) hp
    rwa [hIJ] at hualph

/-! ## 3. The rim of every instance, in every producible state -/

/-- **The main theorem.**  In a platform whose non-fixture tiles are private to
its gadget families, whose families are mutually inert off their declared
seams, and whose instance regions are disjoint, the rim of *every* instance is
clean in *every* producible state.

No phase, no feed, no prior rim: the only inputs are the provenance invariant
and the platform's four bond scans. -/
theorem rimClean_of_provenance (P : Platform S) (I : P.A.Instance)
    {st : S.State} (hprod : S.Producible st) :
    RimClean S (P.regionOf I) (P.entry I) st := by
  intro p hp _hvac e hout hentry t ht
  rcases hu : st.1 (nbr p e) with _ | u
  · exact contribution_of_vacant_nbr hu
  · rw [contribution_of_some hu]
    rcases owner_of_occupied P hprod hu with ⟨hfix, hcell⟩ | ⟨J, hJ, hualph⟩
    · exact P.fixture_inert I p hp e hout hentry hcell t ht u hfix
    · have hne : J ≠ I := fun hc => hout (hc ▸ hJ)
      by_cases hfam : P.fam I = P.fam J
      · exact P.sameFamily_bond hfam (Ne.symm hne) p hp e hJ hout hentry t ht u
          hualph
      · exact P.inert hfam p hp e hJ hout hentry t ht u hualph

/-- **`RegionForced.rim_preserved` and `EntryEnv.rim`, with every premise
dropped.**  Outside activity cannot dirty a rim that is clean in all producible
states to begin with. -/
theorem rimPreserved_of_provenance (P : Platform S) (I : P.A.Instance)
    {region : Finset (Geometry.Position d)} (hreg : region = P.regionOf I)
    {st : S.State} (hprod : S.Producible st) {p : Geometry.Position d}
    {t : TileType d (GluePort Label)} (h : S.CanAttach st p t) :
    RimClean S region (P.entry I) (S.attachState st p t h) := by
  rw [hreg]
  exact rimClean_of_provenance P I (producible_attachState h hprod)

/-! ## 4. `EnvBlank`, one instance and whole stacks -/

/-- **`EnvBlank` from provenance.**  The rim clause is the main theorem; the
`occupied` clause is not a provenance statement at all — a spent port is
occupied because the fixture filled it — so it stays an argument. -/
theorem envBlank_of_provenance (P : Platform S) (I : P.A.Instance) {N : ℕ}
    (C : RegionChronology S N) (hreg : C.region = P.regionOf I)
    (dead : Finset (Geometry.Position d))
    (hdead : ∀ st : S.State, S.Producible st → ∀ q ∈ dead,
      ¬Configuration.Vacant st.1 q) :
    EnvBlank S C (P.entry I) dead where
  rim := by
    intro st hprod
    rw [hreg]
    exact rimClean_of_provenance P I hprod
  occupied := hdead

/-- The same with the dead ports discharged the way a fixture discharges them:
the seed already fills them. -/
theorem envBlank_of_seedPorts (P : Platform S) (I : P.A.Instance) {N : ℕ}
    (C : RegionChronology S N) (hreg : C.region = P.regionOf I)
    (dead : Finset (Geometry.Position d))
    (hdead : ∀ q ∈ dead, ¬Configuration.Vacant S.seedState.1 q) :
    EnvBlank S C (P.entry I) dead :=
  envBlank_of_provenance P I C hreg dead
    fun _ hprod q hq => occupied_of_seed hprod (hdead q hq)

/-- **A whole stack's environment at once.**  `RowEnv` and `StackEnv` are
exactly this shape — one `EnvBlank` per slot of an indexed family of instances —
so a stack of any width and depth costs one application. -/
theorem stackEnv_of_provenance (P : Platform S) {ι : Type*}
    (inst : ι → P.A.Instance) (N : ι → ℕ) (C : ∀ i : ι, RegionChronology S (N i))
    (hreg : ∀ i : ι, (C i).region = P.regionOf (inst i))
    (dead : ι → Finset (Geometry.Position d))
    (hdead : ∀ (i : ι) (st : S.State), S.Producible st → ∀ q ∈ dead i,
      ¬Configuration.Vacant st.1 q) (i : ι) :
    EnvBlank S (C i) (P.entry (inst i)) (dead i) :=
  envBlank_of_provenance P (inst i) (C i) (hreg i) (dead i) (hdead i)


/-! ## 5. The outward direction -/

/-- **`I`'s footprint supports nothing outside it**, away from its exit and its
blockers.  This is the exact outward statement: the exemptions are not
optional, because a gadget publishes through its exit and, in the real
selection row, through blocked gate cells as well. -/
theorem no_support_from_region (P : Platform S) (I : P.A.Instance)
    {st : S.State} (hprod : S.Producible st) {p : Geometry.Position d}
    (hp : p ∉ P.regionOf I) (hx : p ≠ P.exitOf I) (hb : p ∉ P.blockers I)
    {e : Geometry.Direction d} (he : nbr p e ∈ P.regionOf I)
    {t : TileType d (GluePort Label)} (ht : t ∈ S.tileSet) :
    contribution S.glue.interactionLaw st.1 p t e = 0 := by
  rcases hu : st.1 (nbr p e) with _ | u
  · exact contribution_of_vacant_nbr hu
  · rw [contribution_of_some hu]
    exact P.outward_seam I p hp hx hb e he t ht u
      (alph_of_region_occupied P I hprod he hu)

/-- **`RegionForced.outside_frozen` and `EntryEnv.frozen`, discharged.**
Placing any tile at any cell of `I`'s footprint leaves attachability unchanged
at every cell outside the footprint other than the exit — at a blocker because
nothing was attachable there, and elsewhere because `I`'s alphabet is dead in
that direction.

The occupancy of the blockers is an argument, exactly as `EnvBlank.occupied`
supplies it: it is a fixture fact, not a provenance one. -/
theorem canAttach_attach_iff_of_provenance (P : Platform S) (I : P.A.Instance)
    {st : S.State} (hprod : S.Producible st) {q : Geometry.Position d}
    (hq : q ∈ P.regionOf I) {u : TileType d (GluePort Label)}
    (hatt : S.CanAttach st q u) {p : Geometry.Position d}
    (hp : p ∉ P.regionOf I) (hx : p ≠ P.exitOf I)
    (hblock : ∀ r ∈ P.blockers I, ¬Configuration.Vacant st.1 r)
    (t : TileType d (GluePort Label)) :
    S.CanAttach (S.attachState st q u hatt) p t ↔ S.CanAttach st p t := by
  by_cases hb : p ∈ P.blockers I
  · have hocc : ¬Configuration.Vacant st.1 p := hblock p hb
    exact ⟨fun hc => absurd (vacant_of_attachState hatt hc.2.1) hocc,
      fun hc => absurd hc.2.1 hocc⟩
  · by_cases ht : t ∈ S.tileSet
    · have hne : p ≠ q := fun hc => hp (hc ▸ hq)
      have hval : (S.attachState st q u hatt).1 p = st.1 p := by
        rw [S.attachState_val]
        exact Configuration.place_of_ne st.1 u hne
      have hvacIff : Configuration.Vacant (S.attachState st q u hatt).1 p ↔
          Configuration.Vacant st.1 p := by
        unfold Configuration.Vacant
        rw [hval]
      have hualph : u ∈ P.alph (P.fam I) := by
        refine alph_of_region_occupied P I (producible_attachState hatt hprod)
          hq ?_
        rw [S.attachState_val]
        exact Configuration.place_same st.1 q u
      have hstr : attachmentStrength S.glue.interactionLaw
          (S.attachState st q u hatt).1 p t =
            attachmentStrength S.glue.interactionLaw st.1 p t := by
        rw [S.attachState_val]
        simp only [attachmentStrength]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases he : nbr p e = q
        · have hin : nbr p e ∈ P.regionOf I := by rw [he]; exact hq
          have hvac : Configuration.Vacant st.1 (nbr p e) := by
            rw [he]; exact hatt.2.1
          rw [contribution_place_of_eq S.glue.interactionLaw st.1 q p u t he,
            show S.glue.interactionLaw.strength (t e) (u e.opposite) =
              bondStrength S.glue.interactionLaw t u e from rfl,
            P.outward_seam I p hp hx hb e hin t ht u hualph]
          exact (contribution_of_vacant_nbr hvac).symm
        · exact contribution_place_of_ne S.glue.interactionLaw st.1 q p u t he
      constructor
      · rintro ⟨_, hvac, hs⟩
        exact ⟨ht, hvacIff.mp hvac, by rw [← hstr]; exact hs⟩
      · rintro ⟨_, hvac, hs⟩
        exact ⟨ht, hvacIff.mpr hvac, by rw [hstr]; exact hs⟩
    · exact ⟨fun hc => absurd hc.1 ht, fun hc => absurd hc.1 ht⟩

/-! ## 6. What provenance cannot give, and does not -/

/-- **The clause one might have hoped for**: nothing outside `I`'s footprint,
other than its entry, is ever attachable. -/
def OutsideFrozenAll (P : Platform S) (I : P.A.Instance) : Prop :=
  ∀ st : S.State, S.Producible st → ∀ p : Geometry.Position d,
    p ∉ P.regionOf I → p ≠ P.entry I →
      ∀ t : TileType d (GluePort Label), ¬S.CanAttach st p t

/-- **It freezes every other instance in the platform.**  Read at the cells of
another gadget, it says that gadget never places anything. -/
theorem outsideFrozenAll_freezes (P : Platform S) {I : P.A.Instance}
    (h : OutsideFrozenAll P I) {J : P.A.Instance} (r : P.A.Slot)
    (hJ : P.A.cell J r ∉ P.regionOf I) (hE : P.A.cell J r ≠ P.entry I)
    {st : S.State} (hprod : S.Producible st)
    (t : TileType d (GluePort Label)) : ¬S.CanAttach st (P.A.cell J r) t :=
  h st hprod _ hJ hE t

/-- **And so it is refuted outright** by a single producible attachment
anywhere outside `I`.  In a multi-gadget platform that witness always exists, so
no environment structure may state this clause; `EnvBlank`, `RegionForced` and
`EntryEnv` all state the weaker, true one that
`canAttach_attach_iff_of_provenance` discharges. -/
theorem not_outsideFrozenAll (P : Platform S) (I : P.A.Instance) {st : S.State}
    (hprod : S.Producible st) {p : Geometry.Position d}
    (hp : p ∉ P.regionOf I) (hE : p ≠ P.entry I)
    {t : TileType d (GluePort Label)} (hatt : S.CanAttach st p t) :
    ¬OutsideFrozenAll P I :=
  fun h => h st hprod p hp hE t hatt


#print axioms rimClean_of_provenance
#print axioms rimPreserved_of_provenance
#print axioms envBlank_of_provenance
#print axioms envBlank_of_seedPorts
#print axioms stackEnv_of_provenance
#print axioms no_support_from_region
#print axioms canAttach_attach_iff_of_provenance
#print axioms not_outsideFrozenAll

end EnvFromProvenance
end ATAM
end Tile
