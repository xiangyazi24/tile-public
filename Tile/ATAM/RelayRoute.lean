/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.SealedRegion

/-! # Forwarding receivers on a declared route

`Tile/ATAM/SealedRegion.lean` confines a system to a region once every legal
attachment inside it is boundary-safe.  Discharging that obligation needs a
classifier: at a vacant cell next to an exposed glue, the whole stock must
collapse to one tile.  The §4 seed repair did this with *terminal caps* -- one
active face, aimed back at an immutable seed cell -- which confines but forwards
no computation.

Here the receiver forwards.  A **key** `k` names one link of a route.  It knows
the direction `dir k` the link points, the key `next k` it hands on, and the
cell `site k` where its receiver sits.  `relayTile dir next k` carries `k` on the
face pointing back at whoever placed it and, when the route continues, the
successor's key on the face pointing at the successor's cell.

The classification is the same asymmetry the caps used, and it survives
forwarding for free: a tile receiving `k` shows it on face `(dir k).opposite`,
while every tile *offering* `k` -- a core cell at a port, or the relay one step
up the route -- shows it on face `dir k`, and `e.opposite ≠ e`.

A forwarding route admits one attachment a terminal cap does not: a tile placed
*backwards*, into the vacant cell a relay's input face points at.  That case is
closed by `relayTile_offer` -- the only tile in stock that can show `k` on the
face offering `k` is the relay one step up the route -- together with the `site`
coherence fields, which pin the cell it would occupy.  No history argument is
needed; the induction stays pointwise.

Nothing here is specific to a dimension, an alphabet, a construction or a
temperature.  Region, route and stock are caller data fixed before any dynamics.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM

open Tile.Geometry

variable {d : ℕ} {Key : Type*} [DecidableEq Key]

/-- The receiver for key `k`: its input face points back along `dir k`, and its
output face, when the route continues, points along the successor's direction. -/
def relayTile (dir : Key → Direction d) (next : Key → Option Key) (k : Key) :
    TileType d (GluePort (Option Key)) :=
  fun e =>
    if e = (dir k).opposite then some (some k)
    else match next k with
      | some k' => if e = dir k' then some (some k') else none
      | none => none

section Tiles
variable (dir : Key → Direction d) (next : Key → Option Key)

omit [DecidableEq Key] in
@[simp]
theorem relayTile_input (k : Key) :
    relayTile dir next k (dir k).opposite = some (some k) := by
  simp [relayTile]

omit [DecidableEq Key] in
theorem relayTile_output {k k' : Key} (hn : next k = some k')
    (hd : dir k' ≠ (dir k).opposite) :
    relayTile dir next k (dir k') = some (some k') := by
  simp [relayTile, hd, hn]

omit [DecidableEq Key] in
theorem relayTile_blank (k : Key) (e : Direction d)
    (h1 : e ≠ (dir k).opposite) (h2 : ∀ k', next k = some k' → e ≠ dir k') :
    relayTile dir next k e = none := by
  unfold relayTile
  rw [if_neg h1]
  cases hk : next k with
  | none => rfl
  | some k' => exact if_neg (h2 k' hk)

omit [DecidableEq Key] in
/-- The only faces a relay exposes are its input and, if it forwards, its
single output. -/
theorem relayTile_face_cases (k : Key) (e : Direction d)
    (h : relayTile dir next k e ≠ none) :
    e = (dir k).opposite ∨ ∃ k', next k = some k' ∧ e = dir k' := by
  by_cases h1 : e = (dir k).opposite
  · exact Or.inl h1
  · by_cases h2 : ∀ k', next k = some k' → e ≠ dir k'
    · exact absurd (relayTile_blank dir next k e h1 h2) h
    · simp only [not_forall, not_not] at h2
      obtain ⟨k', hk, he⟩ := h2
      exact Or.inr ⟨k', hk, he⟩

omit [DecidableEq Key] in
/-- **A relay can only be received, never faked.**  A tile showing key `k` on
the face that receives `k` is the relay for `k`.  The direction asymmetry does
all the work: an offering face is `dir k`, a receiving face is its opposite. -/
theorem relayTile_receive (k₂ k : Key)
    (h : relayTile dir next k₂ (dir k).opposite = some (some k)) : k₂ = k := by
  by_cases he : (dir k).opposite = (dir k₂).opposite
  · rw [he, relayTile_input] at h
    exact Option.some.inj (Option.some.inj h)
  · cases hk : next k₂ with
    | none =>
      rw [relayTile_blank dir next k₂ _ he (by simp [hk])] at h
      exact absurd h (by simp)
    | some k' =>
      by_cases he2 : (dir k).opposite = dir k'
      · have hout := relayTile_output dir next hk (he2 ▸ he)
        rw [← he2] at hout
        rw [hout] at h
        have hkk : k' = k := Option.some.inj (Option.some.inj h)
        subst hkk
        exact absurd he2 (Direction.opposite_ne_self (dir k'))
      · rw [relayTile_blank dir next k₂ _ he
          (by intro k'' hk''; rw [hk] at hk''; cases hk''; exact he2)] at h
        exact absurd h (by simp)

omit [DecidableEq Key] in
/-- **A relay offers a key only by forwarding it.**  A tile showing key `k` on
the face that *offers* `k` is either impossible or the relay one step up the
route.  This is the mirror of `relayTile_receive`, and it is what closes the one
attachment a forwarding route admits and a terminal cap does not. -/
theorem relayTile_offer (k₂ k : Key)
    (h : relayTile dir next k₂ (dir k) = some (some k)) : next k₂ = some k := by
  by_cases he : dir k = (dir k₂).opposite
  · rw [he, relayTile_input] at h
    have hkk : k₂ = k := Option.some.inj (Option.some.inj h)
    subst hkk
    exact absurd he.symm (Direction.opposite_ne_self (dir k₂))
  · cases hk : next k₂ with
    | none =>
      rw [relayTile_blank dir next k₂ _ he (by simp [hk])] at h
      exact absurd h (by simp)
    | some k' =>
      by_cases he2 : dir k = dir k'
      · have hout := relayTile_output dir next hk (he2 ▸ he)
        rw [← he2] at hout
        rw [hout] at h
        have hkk : k' = k := Option.some.inj (Option.some.inj h)
        rw [hkk]
      · rw [relayTile_blank dir next k₂ _ he
          (by intro k'' hk''; rw [hk] at hk''; cases hk''; exact he2)] at h
        exact absurd h (by simp)


omit [DecidableEq Key] in
/-- A link that forwards nothing is a one-face cap aimed back at its parent.
The §4 confinement fixture's receivers are exactly these, so a terminal route is
the special case of a forwarding one, not a different device. -/
theorem relayTile_terminal (k : Key) :
    relayTile dir (fun _ => none) k
      = fun e => if e = (dir k).opposite then some (some k) else none := by
  funext e
  simp [relayTile]

end Tiles

/-- A declared route over an immutable core.

`core` is the core's support and `ports` its launching faces.  A key `k` names
one link: it points along `dir k`, hands on `next k`, and its receiver sits at
`site k`.  The coherence fields say only that `site` follows the route --
entry keys land one step outside their port, successors land one step along
their own direction, and no link doubles straight back.

`core_key` is the one substantive demand on the core: a core face may show a key
only at a declared port.  Blanks and the internal identity `some none` are
unconstrained, so an ordinary structural seed satisfies it. -/
structure RelayRoute (S : System d (Option Key)) where
  /-- The immutable core's support. -/
  core : Finset (Position d)
  /-- The core faces that launch a route. -/
  ports : Finset (Position d × Direction d)
  /-- The direction a link points. -/
  dir : Key → Direction d
  /-- The key a link hands on, if the route continues past it. -/
  next : Key → Option Key
  /-- Where the receiver for a link sits. -/
  site : Key → Position d
  /-- The key a port launches. -/
  entry : Position d × Direction d → Key
  core_support : S.seed.support = (core : Set (Position d))
  port_source : ∀ f ∈ ports, f.1 ∈ core
  /-- Every glue a core cell shows either faces another core cell or is a port. -/
  core_face : ∀ p t, S.seed p = some t → ∀ e, t e ≠ none →
    Position.translate e.step p ∈ core ∨ (p, e) ∈ ports
  /-- A port really carries the key it launches. -/
  core_port : ∀ f ∈ ports, ∀ t, S.seed f.1 = some t → t f.2 = some (some (entry f))
  /-- A core face shows a key only at a declared port. -/
  core_key : ∀ p t, S.seed p = some t → ∀ e k, t e = some (some k) →
    ∃ f ∈ ports, entry f = k ∧ e = f.2
  entry_dir : ∀ f ∈ ports, dir (entry f) = f.2
  entry_site : ∀ f ∈ ports, site (entry f) = Position.translate f.2.step f.1
  step_site : ∀ k k', next k = some k' → site k' = Position.translate (dir k').step (site k)
  /-- A link never doubles straight back into its own parent. -/
  next_dir : ∀ k k', next k = some k' → dir k' ≠ (dir k).opposite
  /-- Every key is launched by a port or handed on by another key. -/
  key_origin : ∀ k, (∃ f ∈ ports, entry f = k) ∨ ∃ k', next k' = some k
  relay_mem : ∀ k, relayTile dir next k ∈ S.tileSet
  /-- The stock is the core's own tiles together with the declared relays. -/
  stock_split : ∀ t ∈ S.tileSet, (∃ p, S.seed p = some t) ∨ ∃ k, t = relayTile dir next k

namespace RelayRoute

variable {S : System d (Option Key)} (R : RelayRoute S)

/-- Core support together with every declared receiver cell.  Fixed before any
dynamics: it mentions no state and no attachment. -/
def region : Set (Position d) := (R.core : Set (Position d)) ∪ Set.range R.site

/-- The cell a link's input face points at. -/
def parent (k : Key) : Position d :=
  Position.translate (R.dir k).opposite.step (R.site k)

/-- Every occupant is a core cell in place, or the declared relay at its site. -/
def Cell (p : Position d) (t : TileType d (GluePort (Option Key))) : Prop :=
  S.seed p = some t ∨ ∃ k, p = R.site k ∧ t = relayTile R.dir R.next k

theorem mem_core_of_seed {p : Position d} {t : TileType d (GluePort (Option Key))}
    (h : S.seed p = some t) : p ∈ R.core := by
  have hm : p ∈ S.seed.support := by simp [Configuration.mem_support, h]
  rw [R.core_support] at hm
  simpa using hm

theorem seed_ne_none {p : Position d} (h : p ∈ R.core) : S.seed p ≠ none := by
  intro hn
  have hm : p ∉ S.seed.support := by simp [Configuration.mem_support, hn]
  rw [R.core_support] at hm
  exact hm (by simpa using h)

theorem site_mem_region (k : Key) : R.site k ∈ R.region := Or.inr ⟨k, rfl⟩

/-- An entry key's receiver sits exactly one step outside its port. -/
theorem parent_entry {f : Position d × Direction d} (hf : f ∈ R.ports) :
    R.parent (R.entry f) = f.1 := by
  unfold parent
  rw [R.entry_site f hf, R.entry_dir f hf]
  simp [Position.translate, Direction.step_opposite]

/-- A forwarded key's receiver sits one step along its own direction. -/
theorem parent_step {k k' : Key} (h : R.next k = some k') : R.parent k' = R.site k := by
  unfold parent
  rw [R.step_site k k' h]
  simp [Position.translate, Direction.step_opposite]

theorem parent_mem_region (k : Key) : R.parent k ∈ R.region := by
  rcases R.key_origin k with ⟨f, hf, rfl⟩ | ⟨k', hk⟩
  · rw [R.parent_entry hf]
    exact Or.inl (by simpa using R.port_source f hf)
  · rw [R.parent_step hk]
    exact R.site_mem_region k'

/-- **The route never leaks.**  A receiver's only glues point at its parent and
at its own successor, and both cells are declared. -/
theorem relay_boundary (k : Key) :
    BoundaryBlank R.region (R.site k) (relayTile R.dir R.next k) := by
  intro e hout
  by_contra hne
  rcases relayTile_face_cases R.dir R.next k e hne with rfl | ⟨k', hk, rfl⟩
  · exact hout (R.parent_mem_region k)
  · exact hout (R.step_site k k' hk ▸ R.site_mem_region k')

theorem core_boundary {p : Position d} {t : TileType d (GluePort (Option Key))}
    (hp : S.seed p = some t) : BoundaryBlank R.region p t := by
  intro e hout
  by_contra hne
  rcases R.core_face p t hp e hne with hin | hport
  · exact hout (Or.inl (by simpa using hin))
  · refine hout (Or.inr ⟨R.entry (p, e), ?_⟩)
    simpa using R.entry_site (p, e) hport

theorem cell_boundary {p : Position d} {t : TileType d (GluePort (Option Key))}
    (h : R.Cell p t) : BoundaryBlank R.region p t := by
  rcases h with hs | ⟨k, rfl, rfl⟩
  · exact R.core_boundary hs
  · exact R.relay_boundary k

theorem seed_subset : S.seed.support ⊆ R.region := by
  rw [R.core_support]
  exact fun p hp => Or.inl hp

theorem seed_sealed : RegionSealed R.region S.seed :=
  fun _ _ ht _ => R.core_boundary ht

/-- **Every actual attachment is the declared relay at its declared cell.**
The stock is classified over the whole inventory from the physics alone; no
hypothesis identifies an attachment with an intended tile. -/
theorem stock_receiver (t : TileType d (GluePort (Option Key))) (ht : t ∈ S.tileSet)
    (k : Key) (h : t (R.dir k).opposite = some (some k)) :
    t = relayTile R.dir R.next k := by
  rcases R.stock_split t ht with ⟨p, hp⟩ | ⟨k₂, rfl⟩
  · obtain ⟨f, hf, hek, hef⟩ := R.core_key p t hp _ k h
    rw [← hek] at hef
    rw [← R.entry_dir f hf] at hef
    exact absurd hef (Direction.opposite_ne_self (R.dir (R.entry f)))
  · rw [relayTile_receive R.dir R.next k₂ k h]

theorem cell_step {st : S.State} (p : Position d)
    (t : TileType d (GluePort (Option Key))) (hprod : S.Producible st)
    (hi : S.PointwiseHolds R.Cell st) (ha : S.CanAttach st p t) :
    ∃ k, p = R.site k ∧ t = relayTile R.dir R.next k := by
  have hvac : st.1 p = none := ha.2.1
  have hnc : p ∉ R.core := by
    intro hm
    cases hsd : S.seed p with
    | none => exact R.seed_ne_none hm hsd
    | some t' =>
      have hs := System.Produces.isSubconfiguration S hprod p t' hsd
      rw [hvac] at hs
      exact absurd hs (by simp)
  obtain ⟨e, u, hu, hb⟩ := S.exists_supporting_neighbour ha
  change 0 < S.glue.bond (t e) (u e.opposite) at hb
  obtain ⟨lab, hte, hue, _⟩ := (GluePhysics.bond_pos_iff _ _ _).mp hb
  have hback : Position.translate e.opposite.step (Position.translate e.step p) = p := by
    simp [Position.translate, Direction.step_opposite]
  rcases hi _ u hu with hseed | ⟨k₀, hq, rfl⟩
  · -- the supporting neighbour is an immutable core cell: its glue is a port
    have hne : u e.opposite ≠ none := by rw [hue]; simp
    rcases R.core_face _ u hseed e.opposite hne with hin | hport
    · rw [hback] at hin
      exact absurd hin hnc
    · set k := R.entry (Position.translate e.step p, e.opposite)
      have hk : u e.opposite = some (some k) := R.core_port _ hport u hseed
      have hlab : lab = some k := by
        rw [hk] at hue
        exact (Option.some.inj hue).symm
      have hd : R.dir k = e.opposite := R.entry_dir _ hport
      have hsite : R.site k = p := by
        have hes : R.site k
            = Position.translate e.opposite.step (Position.translate e.step p) :=
          R.entry_site _ hport
        rw [hes]
        exact hback
      refine ⟨k, hsite.symm, R.stock_receiver t ha.1 k ?_⟩
      rw [hd, Direction.opposite_opposite, hte, hlab]
  · -- the supporting neighbour is an earlier receiver
    have hne : relayTile R.dir R.next k₀ e.opposite ≠ none := by rw [hue]; simp
    rcases relayTile_face_cases R.dir R.next k₀ e.opposite hne with hin | ⟨k₁, hk1, hin⟩
    · -- it is that receiver's own input face: the new tile forwards into it
      have he : e = R.dir k₀ := by
        have hx := congrArg Direction.opposite hin
        simpa using hx
      have hp' : p = R.parent k₀ := by
        show p = Position.translate (R.dir k₀).opposite.step (R.site k₀)
        rw [← hq, ← he]
        exact hback.symm
      rw [hin, relayTile_input] at hue
      have hlab : lab = some k₀ := (Option.some.inj hue).symm
      have htk : t (R.dir k₀) = some (some k₀) := by rw [← he, hte, hlab]
      rcases R.stock_split t ha.1 with ⟨c, hc⟩ | ⟨k₂, rfl⟩
      · exfalso
        obtain ⟨f, hf, hek, _⟩ := R.core_key c t hc _ k₀ htk
        apply hnc
        rw [hp', ← hek, R.parent_entry hf]
        simpa using R.port_source f hf
      · have hnx := relayTile_offer R.dir R.next k₂ k₀ htk
        exact ⟨k₂, by rw [hp', R.parent_step hnx], rfl⟩
    · -- it is that receiver's output face: the new tile is the next link
      have he : e = (R.dir k₁).opposite := by
        have hx := congrArg Direction.opposite hin
        simpa using hx
      rw [hin, relayTile_output R.dir R.next hk1 (R.next_dir k₀ k₁ hk1)] at hue
      have hlab : lab = some k₁ := (Option.some.inj hue).symm
      have hsite : R.site k₁ = p := by
        rw [R.step_site k₀ k₁ hk1, ← hq, ← hin]
        exact hback
      refine ⟨k₁, hsite.symm, R.stock_receiver t ha.1 k₁ ?_⟩
      rw [← he, hte, hlab]

/-- Every occupant of every finite-or-omega production is a core cell in place
or the declared receiver at its declared cell. -/
theorem provenance {st : S.State} (hp : S.Producible st) :
    S.PointwiseHolds R.Cell st := by
  refine System.pointwise_reachable S R.Cell ?_ ?_ st hp
  · intro p t ht
    exact Or.inl ht
  · intro before p t hprod hbefore ha
    exact Or.inr (R.cell_step p t hprod hbefore ha)

/-- **The route stays on the route.**  Support and sealing hold in every
finite-or-omega producible state, in exactly core support union declared
receiver cells -- fixed in advance, with no halo and no closure. -/
theorem contained {st : S.State} (hp : S.Producible st) :
    st.1.support ⊆ R.region ∧ RegionSealed R.region st.1 := by
  refine reachable_sealed_producible S R.region R.seed_subset R.seed_sealed ?_ st hp
  intro before p t hprod _ _ ha _
  exact R.cell_boundary (Or.inr (R.cell_step p t hprod (R.provenance hprod) ha))

/-- Finitely many links means a finite region. -/
theorem region_finite [Finite Key] : R.region.Finite := by
  refine (R.core.finite_toSet).union ?_
  rw [← Set.image_univ]
  exact Set.Finite.image _ Set.finite_univ

include R in
/-- Hence every production off a finite route is a finite assembly. -/
theorem support_finite [Finite Key] {st : S.State} (hp : S.Producible st) :
    st.1.support.Finite :=
  R.region_finite.subset (R.contained hp).1

/-- Outside the region, after every finite-or-omega history, every candidate
tile whatsoever is offered zero strength. -/
theorem all_history_census {st : S.State} (hp : S.Producible st) (p : Position d)
    (hout : p ∉ R.region) (t : TileType d (GluePort (Option Key))) :
    attachmentStrength S.glue.interactionLaw st.1 p t = 0 :=
  sealed_census S R.region st (R.contained hp).1 (R.contained hp).2 p hout t


/-- **Every declared link is enabled the moment its parent is in place.**
Containment was not bought by shutting the route down: the receiver is live at
its own cell, in any state, as soon as the cell offering its key is occupied. -/
theorem relay_live {st : S.State} (k : Key)
    (hvac : st.1 (R.site k) = none)
    {u : TileType d (GluePort (Option Key))}
    (hpar : st.1 (R.parent k) = some u) (hoff : u (R.dir k) = some (some k))
    (hstr : S.temperature ≤ S.glue.strength (some k)) :
    S.CanAttach st (R.site k) (relayTile R.dir R.next k) := by
  have hpar' : st.1 (Position.translate (R.dir k).opposite.step (R.site k)) = some u := hpar
  refine ⟨R.relay_mem k, enabledAt_of_singleSideSufficient hvac ⟨(R.dir k).opposite, ?_⟩⟩
  show S.temperature ≤ contribution S.glue.interactionLaw st.1 (R.site k)
    (relayTile R.dir R.next k) (R.dir k).opposite
  unfold contribution
  rw [hpar']
  change S.temperature ≤ S.glue.bond _ _
  rw [Direction.opposite_opposite, relayTile_input, hoff, GluePhysics.bond_same]
  exact hstr

/-- The first link of every port is live in the seed itself. -/
theorem entry_live {f : Position d × Direction d} (hf : f ∈ R.ports)
    (hvac : S.seed (R.site (R.entry f)) = none)
    (hstr : S.temperature ≤ S.glue.strength (some (R.entry f))) :
    S.CanAttach S.seedState (R.site (R.entry f)) (relayTile R.dir R.next (R.entry f)) := by
  obtain ⟨u, hu⟩ : ∃ u, S.seed f.1 = some u := by
    cases hc : S.seed f.1 with
    | none => exact absurd hc (R.seed_ne_none (R.port_source f hf))
    | some u => exact ⟨u, rfl⟩
  refine R.relay_live (st := S.seedState) (R.entry f) hvac (u := u) ?_ ?_ hstr
  · show S.seed (R.parent (R.entry f)) = some u
    rw [R.parent_entry hf]
    exact hu
  · rw [R.entry_dir f hf]
    exact R.core_port f hf u hu

end RelayRoute

#check @relayTile_receive
#check @relayTile_offer
#check @RelayRoute.stock_receiver
#check @RelayRoute.cell_step
#check @RelayRoute.contained
#check @RelayRoute.all_history_census
#check @RelayRoute.relay_live
#print axioms relayTile_receive
#print axioms relayTile_offer
#print axioms RelayRoute.stock_receiver
#print axioms RelayRoute.cell_step
#print axioms RelayRoute.provenance
#print axioms RelayRoute.contained
#print axioms RelayRoute.all_history_census
#print axioms RelayRoute.support_finite
#print axioms RelayRoute.relay_live
#print axioms RelayRoute.entry_live

end ATAM
end Tile
