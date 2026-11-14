/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.Terminal

@[expose] public section


/-!
# Private-origin provenance for forced gadget instances

A temperature-one construction reserves a *private* sub-alphabet for the tiles
its gadgets deposit.  The whole point of that reservation is a provenance
claim: wherever such a tile is seen in a producible assembly, it must be the
canonical occurrence of one physical gadget instance, that instance must have
been fed, and everything the instance had to write before that slot must
already be present in the *same* assembly.

This file builds that claim once, generically.  Nothing here mentions glues,
coordinates, bond tables, or a particular gadget family.  The geometry and the
alphabet discipline are packaged as an `Atlas`, the one genuinely construction
specific fact is packaged as a `Classifier`, and the provenance theorem is then
proved by the repository's own `FiniteProduces` induction and lifted to omega
results through finite birth of the single queried occurrence.

## The shape of the argument

* `PrivateOriginInv` is a safety invariant on states, not a property of runs.
* `privateOriginInv_attach` preserves it across one attachment, given the
  `Classifier`.  Old occurrences survive by monotonicity; the fresh occurrence
  is explained by the classifier, whose `Ready` output only supplies the
  *immediate* predecessors — the rest of the causal prefix is recovered by
  applying the invariant to those predecessors, which is legitimate because
  `Atlas.expected_private` makes every slot role private.
* `privateOriginInv_of_finiteProduces` is the `Relation.ReflTransGen`
  induction; `private_tile_has_fed_origin` adds the omega branch through
  `limitRaw_eq_some_iff`, `finiteProduces_state` and `stage_le_limitRaw`.
* The corollaries are *same-assembly* backward causality: no history variable
  survives into their statements.

## Which atlas fields carry which weight

`Fed_mono` is what lets an old certificate survive a later attachment and the
omega limit.  `expected_private` is what lets the prefix be closed under
predecessors — an atlas must therefore expose only genuinely private slots and
push a public entry cell into `Fed` instead.  `owns_cell`, `owns_canonical`,
`owns_unique` and `payload_unique` together say that a private occurrence
determines its instance, its slot and its payload; they are needed exactly
where a canonical occurrence has to be recognised as its own origin, that is
inside `Atlas.origin_eq`, hence in the prefix-closure step of
`privateOriginInv_attach` and in both same-assembly corollaries.  The finite
induction and the omega lift themselves use none of the uniqueness fields.
-/

namespace Tile
namespace ATAM
namespace PrivateOrigin

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- `Present α p t` is the occurrence relation: the state `α` carries the tile
type `t` at the cell `p`.  Reducible on purpose, so that occurrence facts
compose with the repository's raw `Configuration` lemmas. -/
abbrev Present {S : System d Label} (α : S.State) (p : Geometry.Position d)
    (t : TileType d (GluePort Label)) : Prop :=
  α.1 p = some t

/-- Occurrences persist along state inclusion. -/
theorem Present.mono {S : System d Label} {α β : S.State}
    {p : Geometry.Position d} {t : TileType d (GluePort Label)}
    (h : Present α p t)
    (hsub : Configuration.IsSubconfiguration α.1 β.1) : Present β p t :=
  hsub p t h

/-- An **atlas** of gadget instances with a private alphabet.

`Instance` is a *physical* instance (anchor, orientation, kind); `Payload` is
ghost metadata certified by the feed; `Slot` names the cells one instance
writes.  `cell` and `expected` are the static coordinate and role tables,
`pred` is the finite causal requirement DAG on slots, `Fed` is the feed
certificate, `Private` is the reserved alphabet, and `Owns` is the static
canonical-origin predicate of the source analysis §3.

Only data and *static* facts live here: nothing about glues, bond strengths or
attachability.  All dynamic content is in `Classifier`. -/
structure Atlas (S : System d Label) where
  /-- Physical gadget instances. -/
  Instance : Type
  /-- The cells one instance is responsible for. -/
  Slot : Type
  /-- Ghost semantic content carried by one instance. -/
  Payload : Type
  /-- Static coordinate table: where a slot of an instance lives. -/
  cell : Instance → Slot → Geometry.Position d
  /-- Static role table: which tile a slot must carry for a given payload. -/
  expected : Instance → Payload → Slot → TileType d (GluePort Label)
  /-- Finite immediate causal predecessors of a slot. -/
  pred : Instance → Slot → Finset Slot
  /-- The feed certificate for an instance with a payload. -/
  Fed : S.State → Instance → Payload → Prop
  /-- The reserved private sub-alphabet. -/
  Private : TileType d (GluePort Label) → Prop
  /-- Canonical origin: instance `I` owns the occurrence of `t` at `p` in its
  slot `q`. -/
  Owns : Instance → Slot → Geometry.Position d → TileType d (GluePort Label) → Prop
  /-- Feed certificates persist along state inclusion. -/
  Fed_mono : ∀ {α β : S.State}, Configuration.IsSubconfiguration α.1 β.1 →
    ∀ {I : Instance} {payload : Payload}, Fed α I payload → Fed β I payload
  /-- Every slot role is private.  An atlas must therefore expose only private
  slots; a public entry cell belongs in `Fed`, not in `Slot`. -/
  expected_private : ∀ (I : Instance) (payload : Payload) (q : Slot),
    Private (expected I payload q)
  /-- Ownership determines the cell. -/
  owns_cell : ∀ {I : Instance} {q : Slot} {p : Geometry.Position d}
    {t : TileType d (GluePort Label)}, Owns I q p t → cell I q = p
  /-- Every canonical occurrence is owned by its own instance and slot. -/
  owns_canonical : ∀ (I : Instance) (payload : Payload) (q : Slot),
    Owns I q (cell I q) (expected I payload q)
  /-- A private occurrence has at most one owner. -/
  owns_unique : ∀ {I I' : Instance} {q q' : Slot} {p : Geometry.Position d}
    {t : TileType d (GluePort Label)}, Owns I q p t → Owns I' q' p t →
    I = I' ∧ q = q'
  /-- A slot role determines the payload. -/
  payload_unique : ∀ {I : Instance} {q : Slot} {payload payload' : Payload},
    expected I payload q = expected I payload' q → payload = payload'

variable {S : System d Label}

/-! ### The causal prefix -/

/-- The reflexive-transitive closure of `Atlas.pred`: every slot that `q`
causally depends on, including `q` itself. -/
def Below (A : Atlas S) (I : A.Instance) (q : A.Slot) : Set A.Slot :=
  {r | Relation.ReflTransGen (fun x y => x ∈ A.pred I y) r q}

/-- A slot lies below itself. -/
theorem self_mem_below (A : Atlas S) (I : A.Instance) (q : A.Slot) :
    q ∈ Below A I q :=
  Relation.ReflTransGen.refl

/-- An immediate predecessor lies below. -/
theorem mem_below_of_pred (A : Atlas S) {I : A.Instance} {q r : A.Slot}
    (h : r ∈ A.pred I q) : r ∈ Below A I q :=
  Relation.ReflTransGen.single h

/-- `Below` is transitive. -/
theorem below_trans (A : Atlas S) {I : A.Instance} {r s q : A.Slot}
    (hrs : r ∈ Below A I s) (hsq : s ∈ Below A I q) : r ∈ Below A I q :=
  Relation.ReflTransGen.trans hrs hsq

/-- The whole causal prefix through `q` is present, all of it agreeing with the
single payload.  Because `Below` is already predecessor-closed, this predicate
is automatically closed downwards, which is what makes
`present_later_implies_present_earlier` a one-liner. -/
def PrefixThrough (A : Atlas S) (α : S.State) (I : A.Instance)
    (payload : A.Payload) (q : A.Slot) : Prop :=
  ∀ r ∈ Below A I q, Present α (A.cell I r) (A.expected I payload r)

/-- Prefixes persist along state inclusion. -/
theorem PrefixThrough.mono {A : Atlas S} {α β : S.State} {I : A.Instance}
    {payload : A.Payload} {q : A.Slot} (h : PrefixThrough A α I payload q)
    (hsub : Configuration.IsSubconfiguration α.1 β.1) :
    PrefixThrough A β I payload q :=
  fun r hr => (h r hr).mono hsub

/-! ### The invariant -/

/-- **The private-origin invariant.**  Every private occurrence in `α` is the
canonical occurrence of one fed instance at one slot, with its whole causal
prefix present in the same `α`. -/
def PrivateOriginInv (A : Atlas S) (α : S.State) : Prop :=
  ∀ (p : Geometry.Position d) (t : TileType d (GluePort Label)),
    Present α p t → A.Private t →
      ∃ (I : A.Instance) (q : A.Slot) (payload : A.Payload),
        A.Owns I q p t ∧ A.expected I payload q = t ∧
          A.Fed α I payload ∧ PrefixThrough A α I payload q

/-- A canonical occurrence recognises itself: any origin offered for the
occurrence of `expected I payload q` at `cell I q` is `(I, q, payload)`.  This
is the only consumer of `owns_canonical`, `owns_unique` and `payload_unique`. -/
theorem Atlas.origin_eq (A : Atlas S) {I I' : A.Instance} {q q' : A.Slot}
    {payload payload' : A.Payload}
    (howns : A.Owns I' q' (A.cell I q) (A.expected I payload q))
    (hexp : A.expected I' payload' q' = A.expected I payload q) :
    I' = I ∧ q' = q ∧ payload' = payload := by
  obtain ⟨hI, hq⟩ := A.owns_unique howns (A.owns_canonical I payload q)
  subst hI
  subst hq
  exact ⟨rfl, rfl, A.payload_unique hexp⟩

/-! ### The classifier hypothesis -/

/-- The instance is fed and every *immediate* causal predecessor of `q` is
already present.  This is all a local attachment argument can see. -/
def Ready (A : Atlas S) (α : S.State) (I : A.Instance) (payload : A.Payload)
    (q : A.Slot) : Prop :=
  A.Fed α I payload ∧
    ∀ r ∈ A.pred I q, Present α (A.cell I r) (A.expected I payload r)

/-- The classifier's one-step content, on its own.  It is split out from the
structure below because the induction never needs the seed to be private-free:
that field only supplies the base case, and a construction whose seed already
contains gadget material supplies a different one.  The theorems taking a base
case as a hypothesis are the general ones; the structure bundles this statement
with the vacuous base case, and the original theorems are its corollaries. -/
def ClassifiesPrivateAttachments (A : Atlas S) : Prop :=
  ∀ (before : S.State) (p : Geometry.Position d)
    (t : TileType d (GluePort Label)), PrivateOriginInv A before →
    S.CanAttach before p t → A.Private t →
      ∃ (I : A.Instance) (q : A.Slot) (payload : A.Payload),
        A.Owns I q p t ∧ A.expected I payload q = t ∧
          Ready A before I payload q

/-- The two construction-specific facts.  `classify` is the source analysis's *private
attachment classifier*: in a state already satisfying the invariant, a legal
attachment of a private tile can only be the canonical, causally ready move of
some instance.  It is what excludes counterfeit placements, and it is exactly
where an exact positive-bond table, coordinate arithmetic and rim discipline
get spent.  `seed_no_private` says the private alphabet is not seed-rooted. -/
structure Classifier (A : Atlas S) where
  /-- The seed contains no private tile. -/
  seed_no_private : ∀ (p : Geometry.Position d)
    (t : TileType d (GluePort Label)), Present S.seedState p t → ¬ A.Private t
  /-- Legal private attachments are canonical and causally ready. -/
  classify : ClassifiesPrivateAttachments A

/-! ### Preservation, seed, and the finite induction -/

/-- **One-step preservation.**  The fresh occurrence is explained by the
classifier; its full causal prefix is recovered by applying the invariant to
the immediate predecessors, which are private by `Atlas.expected_private`. -/
theorem privateOriginInv_attach_of_classifies {A : Atlas S}
    (hclassify : ClassifiesPrivateAttachments A)
    {before : S.State} {p : Geometry.Position d}
    {t : TileType d (GluePort Label)} (hinv : PrivateOriginInv A before)
    (hattach : S.CanAttach before p t) :
    PrivateOriginInv A (S.attachState before p t hattach) := by
  have hsub : Configuration.IsSubconfiguration before.1
      (S.attachState before p t hattach).1 :=
    (S.canAttach_oneStep before p t hattach).isSubconfiguration S
  have hval : (S.attachState before p t hattach).1 = before.1.place p t :=
    S.attachState_val before p t hattach
  have hnew : Present (S.attachState before p t hattach) p t := by
    change (S.attachState before p t hattach).1 p = some t
    rw [hval]
    exact Configuration.place_same before.1 p t
  intro p' t' hocc hpriv
  by_cases hp : p' = p
  · subst hp
    have ht : t' = t := Option.some.inj (hocc.symm.trans hnew)
    subst ht
    obtain ⟨I, q, payload, howns, hexp, hready⟩ :=
      hclassify before p' t' hinv hattach hpriv
    refine ⟨I, q, payload, howns, hexp, A.Fed_mono hsub hready.1, ?_⟩
    intro r hr
    have hr' : Relation.ReflTransGen (fun x y => x ∈ A.pred I y) r q := hr
    rcases hr'.cases_tail with rfl | ⟨s, hrs, hsq⟩
    · rw [A.owns_cell howns, hexp]
      exact hnew
    · have hspre : Present before (A.cell I s) (A.expected I payload s) :=
        hready.2 s hsq
      obtain ⟨I₂, q₂, pl₂, howns₂, hexp₂, _, hpre₂⟩ :=
        hinv (A.cell I s) (A.expected I payload s) hspre
          (A.expected_private I payload s)
      obtain ⟨rfl, rfl, rfl⟩ := A.origin_eq howns₂ hexp₂
      exact (hpre₂ r hrs).mono hsub
  · have hold : Present before p' t' := by
      have hocc' : (S.attachState before p t hattach).1 p' = some t' := hocc
      rw [hval, Configuration.place_of_ne before.1 t hp] at hocc'
      exact hocc'
    obtain ⟨I, q, payload, howns, hexp, hfed, hpre⟩ := hinv p' t' hold hpriv
    exact ⟨I, q, payload, howns, hexp, A.Fed_mono hsub hfed, hpre.mono hsub⟩

/-- One-step preservation for a bundled classifier. -/
theorem privateOriginInv_attach {A : Atlas S} (C : Classifier A)
    {before : S.State} {p : Geometry.Position d}
    {t : TileType d (GluePort Label)} (hinv : PrivateOriginInv A before)
    (hattach : S.CanAttach before p t) :
    PrivateOriginInv A (S.attachState before p t hattach) :=
  privateOriginInv_attach_of_classifies C.classify hinv hattach

/-- **Base case.**  Vacuous, because the private alphabet is not seed-rooted. -/
theorem privateOriginInv_seed {A : Atlas S} (C : Classifier A) :
    PrivateOriginInv A S.seedState := by
  intro p t hocc hpriv
  exact absurd hpriv (C.seed_no_private p t hocc)

/-- **The finite induction.**  The invariant holds at every finitely produced
state, over arbitrary legal interleavings — not along a preferred run. -/
theorem privateOriginInv_of_finiteProduces_of_base {A : Atlas S}
    (hclassify : ClassifiesPrivateAttachments A)
    (hbase : PrivateOriginInv A S.seedState)
    {α : S.State} (h : S.FiniteProduces S.seedState α) :
    PrivateOriginInv A α := by
  change Relation.ReflTransGen S.OneStep S.seedState α at h
  induction h with
  | refl => exact hbase
  | @tail before after _hprefix hstep ih =>
      rcases (S.oneStep_iff_exists_canAttach before after).mp hstep with
        ⟨p, t, hattach, rfl⟩
      exact privateOriginInv_attach_of_classifies hclassify ih hattach

/-- The finite induction for a bundled classifier. -/
theorem privateOriginInv_of_finiteProduces {A : Atlas S} (C : Classifier A)
    {α : S.State} (h : S.FiniteProduces S.seedState α) :
    PrivateOriginInv A α :=
  privateOriginInv_of_finiteProduces_of_base C.classify
    (privateOriginInv_seed C) h

/-! ### The omega lift and the same-assembly corollaries -/

/-- **The omega lift.**  The invariant survives to every producible state,
finite or omega.  The omega branch is the finite birth of the single queried
occurrence together with persistence of its finite causal certificate; no
global causal projection of the run is needed. -/
theorem privateOriginInv_of_producible_of_base {A : Atlas S}
    (hclassify : ClassifiesPrivateAttachments A)
    (hbase : PrivateOriginInv A S.seedState)
    {α : S.State} (hprod : S.Producible α) : PrivateOriginInv A α := by
  have hcases : S.FiniteProduces S.seedState α ∨
      S.OmegaProduces S.seedState α := hprod
  rcases hcases with hfin | homega
  · exact privateOriginInv_of_finiteProduces_of_base hclassify hbase hfin
  · obtain ⟨run, rfl⟩ := homega
    intro p t hocc hpriv
    have hraw : run.limitRaw S p = some t := hocc
    obtain ⟨n, hn⟩ := (run.limitRaw_eq_some_iff S p t).mp hraw
    have hfin : S.FiniteProduces S.seedState (run.state n) :=
      run.finiteProduces_state n
    obtain ⟨I, q, payload, howns, hexp, hfed, hpre⟩ :=
      privateOriginInv_of_finiteProduces_of_base hclassify hbase hfin p t hn hpriv
    have hsub : Configuration.IsSubconfiguration (run.state n).1
        (run.limitState S).1 := run.stage_le_limitRaw S n
    exact ⟨I, q, payload, howns, hexp, A.Fed_mono hsub hfed, hpre.mono hsub⟩

/-- The omega lift for a bundled classifier. -/
theorem privateOriginInv_of_producible {A : Atlas S} (C : Classifier A)
    {α : S.State} (hprod : S.Producible α) : PrivateOriginInv A α :=
  privateOriginInv_of_producible_of_base C.classify
    (privateOriginInv_seed C) hprod

/-- **The elimination theorem.**  Every private occurrence in a producible
assembly — finite or omega — has a canonical fed origin whose prefix is present
in that same assembly. -/
theorem private_tile_has_fed_origin {A : Atlas S} (C : Classifier A)
    {α : S.State} {p : Geometry.Position d} {t : TileType d (GluePort Label)}
    (hprod : S.Producible α) (hocc : Present α p t) (hpriv : A.Private t) :
    ∃ (I : A.Instance) (q : A.Slot) (payload : A.Payload),
      A.Owns I q p t ∧ A.expected I payload q = t ∧
        A.Fed α I payload ∧ PrefixThrough A α I payload q :=
  privateOriginInv_of_producible C hprod p t hocc hpriv

/-- **Backward causality, same assembly.**  Seeing one canonical private role
in a producible `α` already certifies, inside that same `α`, that its instance
was fed with that very payload.  Needs `owns_canonical`, `owns_unique` and
`payload_unique` through `Atlas.origin_eq`. -/
theorem present_private_implies_fed {A : Atlas S} (C : Classifier A)
    {α : S.State} {I : A.Instance} {payload : A.Payload} {q : A.Slot}
    (hprod : S.Producible α)
    (h : Present α (A.cell I q) (A.expected I payload q)) :
    A.Fed α I payload := by
  obtain ⟨I', q', pl', howns, hexp, hfed, _⟩ :=
    private_tile_has_fed_origin C hprod h (A.expected_private I payload q)
  obtain ⟨rfl, rfl, rfl⟩ := A.origin_eq howns hexp
  exact hfed

/-- **Backward causality, same assembly.**  A later canonical role forces every
earlier one, with the same payload, in the same `α`.  Needs the same three
uniqueness fields, again only through `Atlas.origin_eq`. -/
theorem present_later_implies_present_earlier {A : Atlas S} (C : Classifier A)
    {α : S.State} {I : A.Instance} {payload : A.Payload} {q r : A.Slot}
    (hprod : S.Producible α)
    (h : Present α (A.cell I q) (A.expected I payload q))
    (hr : r ∈ Below A I q) :
    Present α (A.cell I r) (A.expected I payload r) := by
  obtain ⟨I', q', pl', howns, hexp, _, hpre⟩ :=
    private_tile_has_fed_origin C hprod h (A.expected_private I payload q)
  obtain ⟨rfl, rfl, rfl⟩ := A.origin_eq howns hexp
  exact hpre r hr

/-- The full package at a canonical occurrence: fed, with the whole prefix. -/
theorem present_private_origin {A : Atlas S} (C : Classifier A)
    {α : S.State} {I : A.Instance} {payload : A.Payload} {q : A.Slot}
    (hprod : S.Producible α)
    (h : Present α (A.cell I q) (A.expected I payload q)) :
    A.Fed α I payload ∧ PrefixThrough A α I payload q :=
  ⟨present_private_implies_fed C hprod h,
    fun _ hr => present_later_implies_present_earlier C hprod h hr⟩

#print axioms privateOriginInv_attach
#print axioms privateOriginInv_seed
#print axioms privateOriginInv_of_finiteProduces
#print axioms privateOriginInv_of_producible
#print axioms private_tile_has_fed_origin
#print axioms present_private_implies_fed
#print axioms present_later_implies_present_earlier
#print axioms present_private_origin

end PrivateOrigin
end ATAM
end Tile
