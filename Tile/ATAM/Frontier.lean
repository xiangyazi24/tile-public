/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.Advance
public import Tile.ATAM.ForcedPrefix

@[expose] public section


/-!
# The attachment frontier, maintained rather than recomputed

`Advance` says exactly what one placement changes: the target drops out, nothing
else is lost, and the gain is `NewSupport`.  That is an equation, so the set of
available attachments can be *carried along* a run and updated in place instead
of being re-derived at every stage from the whole assembly.

`EnabledFrontier` is that carried set together with the proof that it is
correct.  Its update, `advance`, is the only place the equation is spent.

## The orientation, which is where the bookkeeping lives

`NewSupport` is stated from the *attaching* cell looking inward at the placed
one — `∃ e, nbr p e = n ∧ 0 < strength (t e) (u e.opposite)` — because that is
how `contribution` reads a face.  The finite construction has to iterate the
other way, outward from the placed cell over its six neighbours, since that is
the direction in which the work is bounded.  `newSupport_iff_outward` is the
bridge, and it uses nothing but `opposite_opposite`: no symmetry of the
interaction law is needed, which is worth knowing because that symmetry is an
axiom of the glue system and this file should not depend on it.
-/

namespace Tile
namespace ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable [DecidableEq (Geometry.Position d)]

omit [DecidableEq Label] [DecidableEq (Geometry.Position d)] in
/-- The vacancy test as a Boolean, so a `Finset` can filter on it.  Deciding
`A q = none` directly would want `DecidableEq` on tiles, which are functions;
`Option.isNone` only inspects the outer constructor. -/
@[simp]
theorem isNone_iff_vacant (A : RawAssembly d (GluePort Label))
    (q : Geometry.Position d) :
    (A q).isNone = true ↔ Configuration.Vacant A q := by
  cases h : A q <;> simp [Configuration.Vacant, h]

/-- **The tiles a newly exposed face admits.**  The face is `u`'s face along
`e`; a tile joins it through its own face along `e.opposite`. -/
def incomingTiles (S : System d Label) (u : TileType d (GluePort Label))
    (e : Geometry.Direction d) : Finset (TileType d (GluePort Label)) :=
  S.tileSet.filter fun t => 0 < S.glue.interactionLaw.strength (t e.opposite) (u e)

omit [DecidableEq (Geometry.Position d)] in
theorem mem_incomingTiles {S : System d Label} {u t : TileType d (GluePort Label)}
    {e : Geometry.Direction d} :
    t ∈ incomingTiles S u e ↔
      t ∈ S.tileSet ∧ 0 < S.glue.interactionLaw.strength (t e.opposite) (u e) := by
  simp [incomingTiles]

/-- The directions out of a cell whose neighbour is vacant. -/
def vacantOutDirs (A : RawAssembly d (GluePort Label)) (n : Geometry.Position d) :
    Finset (Geometry.Direction d) :=
  Finset.univ.filter fun e => (A (nbr n e)).isNone = true

omit [DecidableEq Label] [DecidableEq (Geometry.Position d)] in
theorem mem_vacantOutDirs {A : RawAssembly d (GluePort Label)}
    {n : Geometry.Position d} {e : Geometry.Direction d} :
    e ∈ vacantOutDirs A n ↔ Configuration.Vacant A (nbr n e) := by
  simp only [vacantOutDirs, Finset.mem_filter, Finset.mem_univ, true_and,
    isNone_iff_vacant]

omit [DecidableEq Label] [DecidableEq (Geometry.Position d)] in
/-- **A unit step never returns to where it started.**  Needed because
`NewSupport n u p t` at `p = n` would assert a face pointing from a cell at
itself, and that is what rules out the placed cell reappearing in the updated
frontier. -/
theorem nbr_ne_self (q : Geometry.Position d) (e : Geometry.Direction d) :
    nbr q e ≠ q := by
  intro h
  have hax := congrFun h e.axis
  simp only [nbr, Geometry.Position.translate, Geometry.Direction.step,
    Pi.add_apply, Pi.single_eq_same] at hax
  cases hsign : e.sign <;>
    · rw [hsign] at hax
      simp [Geometry.AxisSign.coefficient] at hax

omit [DecidableEq Label] [DecidableEq (Geometry.Position d)] in
/-- **`NewSupport`, read outward from the placed cell.**

The only rewrites are `opposite_opposite`; in particular no symmetry of the
interaction law is used, so this holds for an asymmetric law too. -/
theorem newSupport_iff_outward (law : Model.InteractionLaw (GluePort Label))
    (n : Geometry.Position d) (u : TileType d (GluePort Label))
    (p : Geometry.Position d) (t : TileType d (GluePort Label)) :
    NewSupport law n u p t ↔
      ∃ e : Geometry.Direction d, nbr n e = p ∧
        0 < law.strength (t e.opposite) (u e) := by
  constructor
  · rintro ⟨f, hfn, hs⟩
    refine ⟨f.opposite, ?_, ?_⟩
    · rw [← hfn, nbr_nbr_opposite]
    · rw [Geometry.Direction.opposite_opposite]
      exact hs
  · rintro ⟨e, hen, hs⟩
    refine ⟨e.opposite, ?_, ?_⟩
    · rw [← hen, nbr_nbr_opposite]
    · rw [Geometry.Direction.opposite_opposite]
      exact hs

variable [DecidableEq (TileType d (GluePort Label))]

/-- **The moves a placement creates**: for each outward direction whose
neighbour is vacant, the tiles that face admits, at that neighbour. -/
def newMoves (S : System d Label) (A : RawAssembly d (GluePort Label))
    (n : Geometry.Position d) (u : TileType d (GluePort Label)) :
    Finset (Geometry.Position d × TileType d (GluePort Label)) :=
  (vacantOutDirs A n).biUnion fun e =>
    (incomingTiles S u e).image fun t => (nbr n e, t)

/-- And its membership is exactly the gain term of `canAttach_attachState_iff`,
which is the whole point: the `Finset` is not an approximation. -/
theorem mem_newMoves {S : System d Label} {A : RawAssembly d (GluePort Label)}
    {n p : Geometry.Position d} {u t : TileType d (GluePort Label)} :
    (p, t) ∈ newMoves S A n u ↔
      t ∈ S.tileSet ∧ Configuration.Vacant A p ∧
        NewSupport S.glue.interactionLaw n u p t := by
  simp only [newMoves, Finset.mem_biUnion, Finset.mem_image, mem_vacantOutDirs,
    mem_incomingTiles, Prod.mk.injEq, newSupport_iff_outward]
  constructor
  · rintro ⟨e, hvac, t', ⟨hmem, hs⟩, hp, rfl⟩
    exact ⟨hmem, hp ▸ hvac, e, hp, hs⟩
  · rintro ⟨hmem, hvac, e, hp, hs⟩
    exact ⟨e, hp ▸ hvac, t, ⟨hmem, hs⟩, hp, rfl⟩

/-! ## Blank faces cost nothing

The update's arithmetic is six `Finset.filter`s over the whole tile set, one per
face of the placed tile.  In this construction almost every face of almost every
tile is *blank*, and a blank face bonds with nothing — `GluePhysics.bond`
returns zero unless both ports are `some` and equal.  So most of the six filters
are empty and the per-stage check collapses to the faces the route actually
uses.

**How many faces that is depends on where in the route the tile sits.**  A
*source* or *endpoint* tile has one live face and the single-face lemma below
applies to it directly.  An *interior* tile of a serial route has **two** — it
consumes on one side and publishes on the other — and for those the single-face
lemma is simply false.  What removes the inward face there is not blankness but
occupancy: the predecessor is already placed, so that face meets no vacancy.
`mem_newMoves_of_serial` is the interior case and is the one the climb uses.

This is what makes the per-stage obligation small.  Without it the frontier
machinery would be correct and unaffordable. -/

omit [DecidableEq (Geometry.Position d)] [DecidableEq (TileType d (GluePort Label))] in
/-- **A blank face admits nothing.** -/
theorem incomingTiles_of_blank {S : System d Label}
    {u : TileType d (GluePort Label)} {e : Geometry.Direction d}
    (h : u e = none) : incomingTiles S u e = ∅ := by
  refine Finset.filter_eq_empty_iff.mpr ?_
  intro t _
  simp only [GluePhysics.interactionLaw, h]
  cases ht : t e.opposite <;> simp [GluePhysics.bond]

/-- **So a tile with one live face creates moves only there.**

Six filters over the tile set collapse to one.  This is the **source and
endpoint** case: a tile that only publishes, with nothing behind it to consume.

It does *not* describe an interior route cell, which has two live faces; using
it there would be proving a stage lemma about a tile the construction does not
contain.  `mem_newMoves_of_serial` is the interior case. -/
theorem mem_newMoves_of_single_face {S : System d Label}
    {A : RawAssembly d (GluePort Label)} {n : Geometry.Position d}
    {u : TileType d (GluePort Label)} {out : Geometry.Direction d}
    (hblank : ∀ e, e ≠ out → u e = none) (p : Geometry.Position d)
    (t : TileType d (GluePort Label)) :
    (p, t) ∈ newMoves S A n u ↔
      p = nbr n out ∧ Configuration.Vacant A p ∧ t ∈ incomingTiles S u out := by
  simp only [newMoves, Finset.mem_biUnion, Finset.mem_image, mem_vacantOutDirs,
    Prod.mk.injEq]
  constructor
  · rintro ⟨e, hvac, t', ht', hp, rfl⟩
    by_cases he : e = out
    · subst he
      exact ⟨hp.symm, hp ▸ hvac, ht'⟩
    · rw [incomingTiles_of_blank (hblank e he)] at ht'
      exact absurd ht' (by simp)
  · rintro ⟨rfl, hvac, ht⟩
    exact ⟨out, hvac, t, ht, rfl, rfl⟩

/-! ## The inventory fact behind a forced step

Whether a stage is forced is, in the end, a fact about the *alphabet*: does
exactly one tile of the inventory bond with the glue the last tile published?
Stating that over **tiles** rather than over roles is what makes it usable here,
because the role-to-tile map of this construction is not injective — two roles
may carry the same tile, and a `Finset` of tiles is right to identify them. -/

/-- **Exactly one tile of the inventory answers this glue on this face.** -/
def UniqueIncomingTile (S : System d Label) (dir : Geometry.Direction d)
    (g : GluePort Label) (t₀ : TileType d (GluePort Label)) : Prop :=
  t₀ ∈ S.tileSet ∧
    ∀ t ∈ S.tileSet, (0 < S.glue.interactionLaw.strength (t dir) g ↔ t = t₀)

omit [DecidableEq (Geometry.Position d)] [DecidableEq (TileType d (GluePort Label))] in
/-- So the incoming set is a singleton, which is the only thing the frontier
update needs from the inventory. -/
theorem incomingTiles_eq_singleton {S : System d Label}
    {u t₀ : TileType d (GluePort Label)} {out : Geometry.Direction d}
    (huniq : UniqueIncomingTile S out.opposite (u out) t₀) :
    incomingTiles S u out = {t₀} := by
  ext t
  rw [mem_incomingTiles, Finset.mem_singleton]
  constructor
  · rintro ⟨ht, hb⟩
    exact (huniq.2 t ht).mp hb
  · rintro rfl
    exact ⟨huniq.1, (huniq.2 _ huniq.1).mpr rfl⟩

/-- **A serial tile creates exactly one move.**

This is the shape a route tile actually has, and it is weaker than requiring a
single non-blank face: a route cell *consumes* on one side and *publishes* on
the other, so it has two live faces, not one.  What kills the inward one is not
blankness but **occupancy** — the predecessor is already there, so that face
faces no vacancy and contributes no move.

Stating it this way matters.  The single-live-face version is false of every
interior route cell, and a development that leaned on it would be proving its
stage lemmas about tiles the construction does not contain.

## Why `hdirs` is here even though the proof does not use it

Without `inD ≠ outD` this family is a trap.  Its consumers pair `hocc`, that the
inward neighbour is **occupied**, with `hvac`, that the outward neighbour is
**vacant**; if the two directions coincide those are the same cell and the
premises are contradictory, so an instance can never exist and every consumer
downstream is reasoning from an impossible hypothesis.  The theorem would still
be true, and useless, and nothing would say so.

The proof below happens not to need the disequality.  It is carried anyway,
because an interface is not only what is provable from it but what it means, and
`serial` means two ends.  Consumers must exhibit it, which is what stops the
family from being satisfied vacuously. -/
theorem mem_newMoves_of_serial {S : System d Label}
    {A : RawAssembly d (GluePort Label)} {n : Geometry.Position d}
    {u : TileType d (GluePort Label)} {inD outD : Geometry.Direction d}
    (hdirs : inD ≠ outD)
    (hblank : ∀ e, e ≠ inD → e ≠ outD → u e = none)
    (hocc : ¬ Configuration.Vacant A (nbr n inD))
    (p : Geometry.Position d) (t : TileType d (GluePort Label)) :
    (p, t) ∈ newMoves S A n u ↔
      p = nbr n outD ∧ Configuration.Vacant A p ∧ t ∈ incomingTiles S u outD := by
  simp only [newMoves, Finset.mem_biUnion, Finset.mem_image, mem_vacantOutDirs,
    Prod.mk.injEq]
  constructor
  · rintro ⟨e, hvac, t', ht', hp, rfl⟩
    by_cases hout : e = outD
    · subst hout
      exact ⟨hp.symm, hp ▸ hvac, ht'⟩
    · by_cases hin : e = inD
      · subst hin
        exact absurd hvac hocc
      · rw [incomingTiles_of_blank (hblank e hin hout)] at ht'
        exact absurd ht' (by simp)
  · rintro ⟨rfl, hvac, ht⟩
    exact ⟨outD, hvac, t, ht, rfl, rfl⟩

/-- The serial update as a `Finset` equation, which is the form a stage
consumes. -/
theorem newMoves_serial_eq_singleton {S : System d Label}
    {A : RawAssembly d (GluePort Label)} {n : Geometry.Position d}
    {u u' : TileType d (GluePort Label)} {inD outD : Geometry.Direction d}
    (hdirs : inD ≠ outD)
    (hblank : ∀ e, e ≠ inD → e ≠ outD → u e = none)
    (hocc : ¬ Configuration.Vacant A (nbr n inD))
    (hvac : Configuration.Vacant A (nbr n outD))
    (hin : incomingTiles S u outD = {u'}) :
    newMoves S A n u = {(nbr n outD, u')} := by
  ext ⟨p, t⟩
  rw [mem_newMoves_of_serial hdirs hblank hocc, Finset.mem_singleton, Prod.mk.injEq,
    hin, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl, -, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, hvac, rfl⟩

/-! ## The carried frontier -/

/-- **The attachments available at a state**, carried as finite data together
with the proof that it is exactly right. -/
structure EnabledFrontier (S : System d Label) (st : S.State) where
  /-- The available `(cell, tile)` pairs. -/
  moves : Finset (Geometry.Position d × TileType d (GluePort Label))
  /-- And they are exactly the attachments. -/
  exact : ∀ p t, (p, t) ∈ moves ↔ S.CanAttach st p t

/-- **The frontier after one attachment.**

Everything at the placed cell drops; nothing else is lost; the gain is
`newMoves`.  The filter and the union are the two halves of
`canAttach_attachState_iff`, and no part of the assembly is re-scanned. -/
def EnabledFrontier.advance {S : System d Label} {st : S.State}
    (F : EnabledFrontier S st) (hτ : S.temperature = 1)
    {n : Geometry.Position d} {u : TileType d (GluePort Label)}
    (hu : S.CanAttach st n u) :
    EnabledFrontier S (S.attachState st n u hu) where
  moves := (F.moves.filter fun m => m.1 ≠ n) ∪ newMoves S st.1 n u
  exact := by
    intro p t
    rw [canAttach_attachState_iff S hτ st hu p t, Finset.mem_union,
      Finset.mem_filter, F.exact, mem_newMoves]
    constructor
    · rintro (⟨hold, hpn⟩ | ⟨hmem, hvac, hnew⟩)
      · exact ⟨hpn, Or.inl hold⟩
      · refine ⟨?_, Or.inr ⟨hmem, hvac, hnew⟩⟩
        rintro rfl
        obtain ⟨e, he, -⟩ := hnew
        exact nbr_ne_self p e he
    · rintro ⟨hpn, hold | hnew⟩
      · exact Or.inl ⟨hold, hpn⟩
      · exact Or.inr hnew

/-! ## What the frontier is for

The point of carrying it is that a stage's uniqueness theorem — the shape every
protocol proof in this development has been written by hand, about forty lines
each — becomes a *rewrite* once the frontier at that stage is known to be a
singleton. -/

omit [DecidableEq (Geometry.Position d)] [DecidableEq (TileType d (GluePort Label))] in
/-- **A singleton frontier is a stage's uniqueness theorem.**

`CanAttach st p t ↔ (p = n ∧ t = u)` is exactly the statement each of the
protocol's stage lemmas makes.  Given the frontier, it is one rewrite. -/
theorem EnabledFrontier.canAttach_iff_of_singleton {S : System d Label}
    {st : S.State} (F : EnabledFrontier S st)
    {n : Geometry.Position d} {u : TileType d (GluePort Label)}
    (h : F.moves = {(n, u)}) (p : Geometry.Position d)
    (t : TileType d (GluePort Label)) :
    S.CanAttach st p t ↔ (p = n ∧ t = u) := by
  rw [← F.exact, h, Finset.mem_singleton, Prod.ext_iff]

/-- And the converse: a stage lemma *is* a frontier, so the two presentations
are interchangeable and a development can migrate one stage at a time. -/
def EnabledFrontier.ofCanAttachIff {S : System d Label} {st : S.State}
    {n : Geometry.Position d} {u : TileType d (GluePort Label)}
    (h : ∀ p t, S.CanAttach st p t ↔ (p = n ∧ t = u)) :
    EnabledFrontier S st where
  moves := {(n, u)}
  exact := by
    intro p t
    rw [Finset.mem_singleton, Prod.ext_iff, ← h]

/-- **The frontier of a state with no attachments at all**, which is what a
terminal assembly has. -/
def EnabledFrontier.ofTerminal {S : System d Label} {st : S.State}
    (h : ∀ p t, ¬ S.CanAttach st p t) : EnabledFrontier S st where
  moves := ∅
  exact := by
    intro p t
    constructor
    · intro hm
      exact absurd hm (by simp)
    · intro hc
      exact absurd hc (h p t)

omit [DecidableEq (Geometry.Position d)] [DecidableEq (TileType d (GluePort Label))] in
/-- A frontier that is empty says the state is terminal — no attachment
anywhere, which is the property a production argument has to establish and
which is otherwise a quantifier over the whole lattice. -/
theorem EnabledFrontier.not_canAttach_of_moves_eq_empty {S : System d Label}
    {st : S.State} (F : EnabledFrontier S st) (h : F.moves = ∅)
    (p : Geometry.Position d) (t : TileType d (GluePort Label)) :
    ¬ S.CanAttach st p t := by
  rw [← F.exact, h]
  simp

/-- The previous stage's singleton contributes nothing after its cell is
filled, so the updated frontier is exactly the new moves. -/
theorem advance_moves_eq {S : System d Label} {st : S.State}
    (F : EnabledFrontier S st) {n : Geometry.Position d}
    {u : TileType d (GluePort Label)} (hF : F.moves = {(n, u)}) :
    (F.moves.filter fun m => m.1 ≠ n) ∪ newMoves S st.1 n u
      = newMoves S st.1 n u := by
  rw [hF, show ({(n, u)} : Finset (Geometry.Position d × TileType d (GluePort Label))).filter
      (fun m => m.1 ≠ n) = ∅ from Finset.filter_eq_empty_iff.mpr (by simp), Finset.empty_union]

/-! ## The keystone: a forced prefix from a chain of frontiers

`ForcedPrefix`'s `unique` field is where all its content sits, and populating it
by hand costs one uniqueness theorem per stage.  A frontier that is a *singleton*
already says exactly that, so a chain of frontiers supplies `unique` and `legal`
for free and leaves only `next` — which, when the states are defined as
`attachState` of one another, is `System.attachState_congr`.

This is what the whole stack was for.  The remaining per-stage work is to show
one `Finset` equals one singleton, and `advance` computes that `Finset` from the
previous one without touching the assembly. -/

/-- **A forced prefix from a chain of singleton frontiers.**

`legal` and `unique` come from the singletons; only `next` is supplied. -/
def ForcedPrefix.ofFrontiers {S : System d Label} {N : ℕ}
    (state : Fin (N + 1) → S.State)
    (pos : Fin N → Geometry.Position d)
    (tile : Fin N → TileType d (GluePort Label))
    (F : ∀ i : Fin (N + 1), EnabledFrontier S (state i))
    (hsing : ∀ i : Fin N, (F i.castSucc).moves = {(pos i, tile i)})
    (hnext : ∀ (i : Fin N) (h : S.CanAttach (state i.castSucc) (pos i) (tile i)),
      S.attachState (state i.castSucc) (pos i) (tile i) h = state i.succ) :
    ForcedPrefix S N where
  state := state
  pos := pos
  tile := tile
  legal := fun i =>
    ((F i.castSucc).canAttach_iff_of_singleton (hsing i) (pos i) (tile i)).mpr
      ⟨rfl, rfl⟩
  next := fun i => hnext i _
  unique := fun i p t =>
    (F i.castSucc).canAttach_iff_of_singleton (hsing i) p t

/-- **And the frontier at the next stage is computed, not re-derived.**  Given
the singleton at stage `i`, `advance` gives the frontier at stage `i + 1`
directly, so a chain of frontiers is built by iterating one update rather than
by proving one theorem per stage. -/
def EnabledFrontier.step {S : System d Label} {st : S.State}
    (F : EnabledFrontier S st) (hτ : S.temperature = 1)
    {n : Geometry.Position d} {u : TileType d (GluePort Label)}
    (hsing : F.moves = {(n, u)}) :
    EnabledFrontier S
      (S.attachState st n u
        ((F.canAttach_iff_of_singleton hsing n u).mpr ⟨rfl, rfl⟩)) :=
  F.advance hτ _

/-! ## One serial step, end to end

Everything above meets here.  A stage supplies four local facts — which faces of
the placed tile are blank, that its predecessor is occupied, that its successor
is vacant, and that the inventory answers its outward glue uniquely — and gets
the next stage's uniqueness theorem. -/

/-- **The frontier after a serial placement is again a singleton.** -/
theorem EnabledFrontier.advance_moves_singleton {S : System d Label} {st : S.State}
    (F : EnabledFrontier S st) (hτ : S.temperature = 1)
    {n : Geometry.Position d} {u u' : TileType d (GluePort Label)}
    (hF : F.moves = {(n, u)}) (hu : S.CanAttach st n u)
    {inD outD : Geometry.Direction d} (hdirs : inD ≠ outD)
    (hblank : ∀ e, e ≠ inD → e ≠ outD → u e = none)
    (hocc : ¬ Configuration.Vacant st.1 (nbr n inD))
    (hvac : Configuration.Vacant st.1 (nbr n outD))
    (huniq : UniqueIncomingTile S outD.opposite (u outD) u') :
    (F.advance hτ hu).moves = {(nbr n outD, u')} := by
  show (F.moves.filter fun m => m.1 ≠ n) ∪ newMoves S st.1 n u = _
  rw [advance_moves_eq F hF,
    newMoves_serial_eq_singleton hdirs hblank hocc hvac (incomingTiles_eq_singleton huniq)]

/-- **And therefore the next stage is forced**, for arbitrary `p` and `t`.

This is the theorem a protocol stage cites.  Note that it quantifies over *all*
cells and *all* tiles — it is not a statement about coordinates, it says nothing
else in the entire inventory can attach anywhere else in the entire lattice. -/
theorem EnabledFrontier.canAttach_serial_iff {S : System d Label} {st : S.State}
    (F : EnabledFrontier S st) (hτ : S.temperature = 1)
    {n : Geometry.Position d} {u u' : TileType d (GluePort Label)}
    (hF : F.moves = {(n, u)}) (hu : S.CanAttach st n u)
    {inD outD : Geometry.Direction d} (hdirs : inD ≠ outD)
    (hblank : ∀ e, e ≠ inD → e ≠ outD → u e = none)
    (hocc : ¬ Configuration.Vacant st.1 (nbr n inD))
    (hvac : Configuration.Vacant st.1 (nbr n outD))
    (huniq : UniqueIncomingTile S outD.opposite (u outD) u')
    (p : Geometry.Position d) (t : TileType d (GluePort Label)) :
    S.CanAttach (S.attachState st n u hu) p t ↔ (p = nbr n outD ∧ t = u') :=
  (F.advance hτ hu).canAttach_iff_of_singleton
    (F.advance_moves_singleton hτ hF hu hdirs hblank hocc hvac huniq) p t

end ATAM
end Tile
