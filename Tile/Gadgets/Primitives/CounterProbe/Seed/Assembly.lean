/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Gadgets.Primitives.CounterProbe.Seed.Sites
public import Tile.ATAM.System

@[expose] public section


/-!
# The seed assembly of the counter probe

The sites of `Seed.Sites` placed in the layout's frame, as an aTAM assembly, with
the four standalone obligations a `System` seed must discharge: finite support,
`IsAssembly`, `UsesOnly`, and `Stable 1`.

**Certified reimplementation, not a transcription.** Meunier et al. §4.2.3 gives
no seed; this launch layer is a reconstruction that stands on its own proofs.

## The exact support, and why the partition is explicit

`rawSeed_support_partition` states the support as a disjoint union of the six
named families — start tile, capped backbone, bit connectors, bit bumps,
sentinel turns/elbows, sentinel blockers — and the pairwise-overlap equations
are exactly `localPos_inj`, which was proved cell by cell rather than assumed.
Nothing here is a weakened "at most" statement: the support is that union and
nothing else.

## Stability is proved from seed-internal bonds only

Every certificate below uses only faces whose **two** endpoints are already seed
cells: `faceStrength_parent` is a bond between a site and its parent, both
occupied. No stability or connectivity step appeals to a tile whose attachment
the seed is meant to enable, so the seed certificate is not circular.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Seed

open Tile.ATAM
open Tile.Gadgets.CounterProbe.Inventory

/-! ## 1. The placed sites -/

/-- **The placed cell of a site**: its local coordinates carried into the frame
the layout supplies. -/
def sitePos (L : Layout.Data) (s : Site) : Tile.Geometry.Position 3 :=
  Frame.frameEmbed L (localPos L s)

/-- Distinct sites of a layout are placed at distinct cells: the frame embedding
is a translation, so it cannot identify two local cells. -/
theorem sitePos_inj {L : Layout.Data} {s t : Site} (hs : s.Valid L)
    (ht : t.Valid L) (h : sitePos L s = sitePos L t) : s = t :=
  localPos_inj hs ht (Frame.frameEmbed_injective L h)

/-- **A placed site is one step from its placed parent.** The frame embedding
commutes with a named face, so the tree survives placement with the same
directions. -/
theorem sitePos_parentOf {L : Layout.Data} {s : Site} (hs : s.Valid L)
    (hne : s ≠ .start) :
    Tile.Geometry.Position.translate (parentDir L s).step (sitePos L s) =
      sitePos L (parentOf L s) := by
  rw [sitePos, sitePos, ← Frame.frameEmbed_translate, localPos_parentOf hs hne]

/-- A placed site is grid-adjacent to its placed parent. -/
theorem adjacent_sitePos_parentOf {L : Layout.Data} {s : Site} (hs : s.Valid L)
    (hne : s ≠ .start) :
    Tile.Geometry.Adjacent (sitePos L s) (sitePos L (parentOf L s)) :=
  ⟨parentDir L s, (sitePos_parentOf hs hne).symm⟩

/-! ## 2. The raw seed -/

open Classical in
/-- **The seed assembly.** Every site of the layout carries the tile of its role;
every other cell is vacant. The definition is a genuine partial map on positions,
not a literal table, so it is meaningful at arbitrary width. -/
noncomputable def rawSeed (L : Layout.Data) : RawAssembly 3 (GluePort Glue) :=
  fun p =>
    if h : ∃ s : Site, s.Valid L ∧ sitePos L s = p then
      some (roleTile (role L h.choose))
    else none

/-- **The value at a site.** -/
theorem rawSeed_sitePos {L : Layout.Data} {s : Site} (hs : s.Valid L) :
    rawSeed L (sitePos L s) = some (roleTile (role L s)) := by
  have hex : ∃ t : Site, t.Valid L ∧ sitePos L t = sitePos L s := ⟨s, hs, rfl⟩
  rw [rawSeed, dif_pos hex]
  obtain ⟨hv, hp⟩ := hex.choose_spec
  rw [sitePos_inj hv hs hp]

/-- **Vacancy off the sites.** -/
theorem rawSeed_vacant {L : Layout.Data} {p : Tile.Geometry.Position 3}
    (h : ∀ s : Site, s.Valid L → sitePos L s ≠ p) : rawSeed L p = none := by
  rw [rawSeed, dif_neg]
  rintro ⟨s, hs, hsp⟩
  exact h s hs hsp

/-- **Occupancy is exactly site membership.** The elimination rule every later
vacancy and candidate statement consumes. -/
theorem rawSeed_ne_none_iff (L : Layout.Data) (p : Tile.Geometry.Position 3) :
    rawSeed L p ≠ none ↔ ∃ s : Site, s.Valid L ∧ sitePos L s = p := by
  constructor
  · intro hne
    by_contra hcon
    exact hne (rawSeed_vacant (fun s hs hsp => hcon ⟨s, hs, hsp⟩))
  · rintro ⟨s, hs, rfl⟩
    rw [rawSeed_sitePos hs]
    exact Option.some_ne_none _

/-- Every site of the layout is occupied. -/
theorem sitePos_mem_support {L : Layout.Data} {s : Site} (hs : s.Valid L) :
    sitePos L s ∈ (rawSeed L).support := by
  rw [Configuration.mem_support]
  exact (rawSeed_ne_none_iff L _).mpr ⟨s, hs, rfl⟩

/-! ## 3. The exact support partition -/

/-- **The exact support of the seed**, as the image of the sites the layout
has. -/
theorem rawSeed_support (L : Layout.Data) :
    (rawSeed L).support = sitePos L '' {s : Site | s.Valid L} := by
  ext p
  rw [Configuration.mem_support, rawSeed_ne_none_iff]
  exact ⟨fun ⟨s, hs, hp⟩ => ⟨s, hs, hp⟩, fun ⟨s, hs, hp⟩ => ⟨s, hs, hp⟩⟩

/-- **The exact support partition.** The occupied cells are the start tile, the
capped backbone — whose cells at multiples of four are the ordinary guards — the
bit connectors, the bit bumps, and the sentinel turns, elbows and blockers, and
nothing else. The six families are pairwise disjoint because `localPos_inj`
identifies a cell's name uniquely; that is the overlap equation, stated once and
proved cell by cell rather than assumed. -/
theorem rawSeed_support_partition (L : Layout.Data) :
    (rawSeed L).support =
      {sitePos L .start, sitePos L .capWest} ∪
        sitePos L '' (Site.lane '' {j | j < 4 * L.width}) ∪
        sitePos L '' (Site.connector '' {i | i < L.width}) ∪
        sitePos L '' (Site.bump '' {i | i < L.width}) ∪
        sitePos L '' (Site.turn '' Set.univ) ∪
        sitePos L '' (Site.elbow '' Set.univ) ∪
        sitePos L '' (Site.blocker '' Set.univ) := by
  rw [rawSeed_support]
  ext p
  constructor
  · rintro ⟨s, hs, rfl⟩
    cases s with
    | start => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (by simp))))))
    | capWest =>
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (by simp))))))
    | lane j =>
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
          ⟨Site.lane j, ⟨j, hs, rfl⟩, rfl⟩)))))
    | connector i =>
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
          ⟨Site.connector i, ⟨i, hs, rfl⟩, rfl⟩))))
    | bump i =>
        exact Or.inl (Or.inl (Or.inl (Or.inr
          ⟨Site.bump i, ⟨i, hs, rfl⟩, rfl⟩)))
    | turn s =>
        exact Or.inl (Or.inl (Or.inr ⟨Site.turn s, ⟨s, trivial, rfl⟩, rfl⟩))
    | elbow s =>
        exact Or.inl (Or.inr ⟨Site.elbow s, ⟨s, trivial, rfl⟩, rfl⟩)
    | blocker s =>
        exact Or.inr ⟨Site.blocker s, ⟨s, trivial, rfl⟩, rfl⟩
  · rintro ((((((h | ⟨x, ⟨j, hj, rfl⟩, rfl⟩) | ⟨x, ⟨i, hi, rfl⟩, rfl⟩) |
      ⟨x, ⟨i, hi, rfl⟩, rfl⟩) | ⟨x, ⟨s, -, rfl⟩, rfl⟩) | ⟨x, ⟨s, -, rfl⟩, rfl⟩) |
      ⟨x, ⟨s, -, rfl⟩, rfl⟩)
    · rcases h with rfl | rfl
      · exact ⟨.start, trivial, rfl⟩
      · exact ⟨.capWest, trivial, rfl⟩
    · exact ⟨.lane j, hj, rfl⟩
    · exact ⟨.connector i, hi, rfl⟩
    · exact ⟨.bump i, hi, rfl⟩
    · exact ⟨.turn s, trivial, rfl⟩
    · exact ⟨.elbow s, trivial, rfl⟩
    · exact ⟨.blocker s, trivial, rfl⟩

/-- **The layout has finitely many sites.** -/
theorem validSites_finite (L : Layout.Data) : {s : Site | s.Valid L}.Finite := by
  have hsub : {s : Site | s.Valid L} ⊆
      ({Site.start, Site.capWest} ∪
        Site.lane '' {j | j < 4 * L.width} ∪
        Site.connector '' {i | i < L.width} ∪
        Site.bump '' {i | i < L.width} ∪
        Site.turn '' Set.univ ∪ Site.elbow '' Set.univ ∪
        Site.blocker '' Set.univ) := by
    intro s hs
    cases s with
    | start => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (by simp))))))
    | capWest =>
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (by simp))))))
    | lane j => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨j, hs, rfl⟩)))))
    | connector i => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, hs, rfl⟩))))
    | bump i => exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, hs, rfl⟩)))
    | turn s => exact Or.inl (Or.inl (Or.inr ⟨s, trivial, rfl⟩))
    | elbow s => exact Or.inl (Or.inr ⟨s, trivial, rfl⟩)
    | blocker s => exact Or.inr ⟨s, trivial, rfl⟩
  refine Set.Finite.subset ?_ hsub
  refine ((((((((Set.finite_singleton Site.capWest).insert Site.start).union
    ((Set.finite_Iio (4 * L.width)).image _)).union
    ((Set.finite_Iio L.width).image _)).union
    ((Set.finite_Iio L.width).image _)).union
    (Set.finite_univ.image _)).union (Set.finite_univ.image _)).union
    (Set.finite_univ.image _))

/-- **The seed is finite**, being the image of a finite set of sites. -/
theorem rawSeed_finite (L : Layout.Data) : (rawSeed L).support.Finite := by
  rw [rawSeed_support]
  exact (validSites_finite L).image _

/-- **The seed uses only the fixed finite inventory.** -/
theorem rawSeed_usesOnly (L : Layout.Data) : UsesOnly tileSet (rawSeed L) := by
  intro p t hpt
  have hne : rawSeed L p ≠ none := by rw [hpt]; exact Option.some_ne_none _
  obtain ⟨s, hs, rfl⟩ := (rawSeed_ne_none_iff L p).mp hne
  rw [rawSeed_sitePos hs] at hpt
  rw [← Option.some.inj hpt]
  exact roleTile_mem_tileSet _

/-! ## 4. Every tree edge is a bond of weight one -/

/-- **The parent seam is a bond of weight one**, and both of its endpoints are
seed cells. This is the seed's only stability certificate, and it is
seed-internal: no future placement is mentioned. -/
theorem faceStrength_parent {L : Layout.Data} {c : Site} (hc : c.Valid L)
    (hne : c ≠ .start) :
    faceStrength physics.interactionLaw (rawSeed L)
      (Tile.Geometry.Face.based (sitePos L c) (parentDir L c)) = 1 := by
  have hcell : (Tile.Geometry.Face.based (sitePos L c) (parentDir L c)).cell =
      sitePos L c := rfl
  have hnb : (Tile.Geometry.Face.based (sitePos L c) (parentDir L c)).neighbor =
      sitePos L (parentOf L c) := sitePos_parentOf hc hne
  rw [faceStrength, hcell, hnb, rawSeed_sitePos hc,
    rawSeed_sitePos (parentOf_valid hc hne)]
  show bondStrength physics.interactionLaw (roleTile (role L c))
    (roleTile (role L (parentOf L c))) (parentDir L c) = 1
  rw [bondStrength, roleTile_apply, roleTile_apply, port_parentDir hc hne,
    port_parentDir_parent hc hne]
  show physics.bond (some _) (some _) = 1
  rw [GluePhysics.bond_same]
  rfl

/-- The parent seam, as a restricted edge of the occupied support. -/
theorem restrictedEdge_parent {L : Layout.Data} {c : Site} (hc : c.Valid L)
    (hne : c ≠ .start) :
    Tile.Geometry.RestrictedEdge Tile.Geometry.Adjacent (rawSeed L).support
      (sitePos L c) (sitePos L (parentOf L c)) :=
  ⟨sitePos_mem_support hc, sitePos_mem_support (parentOf_valid hc hne),
    adjacent_sitePos_parentOf hc hne⟩

/-! ## 5. Connectivity: every site climbs to the start tile -/

/-- **Every site reaches the start tile inside the occupied support**, by
iterating the parent map. The rank of `Seed.Sites` is what makes the climb
terminate, at any width. -/
theorem reaches_start (L : Layout.Data) (s : Site) (hs : s.Valid L) :
    Relation.ReflTransGen (Tile.Geometry.RestrictedEdge Tile.Geometry.Adjacent
      (rawSeed L).support) (sitePos L s) (sitePos L .start) := by
  generalize hn : rank L s = n
  induction n using Nat.strong_induction_on generalizing s with
  | _ n ih =>
      by_cases hst : s = .start
      · subst hst
        exact Relation.ReflTransGen.refl
      · refine Relation.ReflTransGen.head (restrictedEdge_parent hs hst) ?_
        exact ih (rank L (parentOf L s))
          (by rw [← hn]; exact rank_parentOf_lt hs hst) _
          (parentOf_valid hs hst) rfl

/-- **The seed is an assembly**: nonempty, since the start tile is always
present, and grid-connected, since every site climbs to it. -/
theorem rawSeed_isAssembly (L : Layout.Data) : IsAssembly (rawSeed L) := by
  refine ⟨⟨sitePos L .start, sitePos_mem_support trivial⟩, ?_⟩
  intro p hp q hq
  rw [rawSeed_support] at hp hq
  obtain ⟨a, ha, rfl⟩ := hp
  obtain ⟨b, hb, rfl⟩ := hq
  refine (reaches_start L a ha).trans ?_
  refine Tile.Geometry.reflTransGen_symm_of_symm ?_ (reaches_start L b hb)
  rintro x y ⟨hx, hy, hadj⟩
  exact ⟨hy, hx, hadj.symm⟩

/-! ## 6. Stability at temperature one

The tree gives the cut argument directly. A cut with both shores occupied puts
the start tile on one shore and some site on the other, and the parent chain of
that site must flip somewhere; the flipping seam is a positive bond, and its two
endpoints are seed cells. -/

/-- **A site whose shore differs from the root's forces a flipping tree edge.**
Strong induction on the rank: either the site's own parent seam already flips, or
the parent is still on the site's shore and the induction continues. -/
theorem exists_tree_flip (L : Layout.Data) (side : Tile.Geometry.Window 3)
    (s : Site) (hs : s.Valid L)
    (hne : side (sitePos L s) ≠ side (sitePos L .start)) :
    ∃ c : Site, c.Valid L ∧ c ≠ .start ∧
      side (sitePos L c) = side (sitePos L s) ∧
      side (sitePos L (parentOf L c)) ≠ side (sitePos L s) := by
  generalize hn : rank L s = n
  induction n using Nat.strong_induction_on generalizing s with
  | _ n ih =>
      have hst : s ≠ .start := by
        intro h
        exact hne (by rw [h])
      by_cases hflip : side (sitePos L (parentOf L s)) = side (sitePos L s)
      · have hp := parentOf_valid hs hst
        have hpne : side (sitePos L (parentOf L s)) ≠ side (sitePos L .start) := by
          rw [hflip]; exact hne
        obtain ⟨c, hc, hcne, hc1, hc2⟩ :=
          ih (rank L (parentOf L s))
            (by rw [← hn]; exact rank_parentOf_lt hs hst) _ hp hpne rfl
        exact ⟨c, hc, hcne, by rw [hc1, hflip], by rw [hflip] at hc2; exact hc2⟩
      · exact ⟨s, hs, hst, rfl, hflip⟩

/-- **The seed is stable at temperature one.** Every nontrivial cut separates
some site from its parent, and that seam is a positive bond of weight one whose
two endpoints are both seed cells. Stability comes from explicit binding
connectivity, not from a vacuous support. -/
theorem rawSeed_stable (L : Layout.Data) :
    Stable 1 physics.interactionLaw (rawSeed L) := by
  intro side hcut
  obtain ⟨⟨p, hp, hpf⟩, ⟨q, hq, hqt⟩⟩ := hcut
  rw [rawSeed_support] at hp hq
  obtain ⟨a, ha, rfl⟩ := hp
  obtain ⟨b, hb, rfl⟩ := hq
  -- One of the two shores differs from the shore of the start tile, and the
  -- parent chain of a site on that shore must flip somewhere.
  cases hroot : side (sitePos L .start) with
  | false =>
      obtain ⟨c, hc, hcne, hc1, hc2⟩ :=
        exists_tree_flip L side b hb (by simp [hqt, hroot])
      rw [hqt] at hc1 hc2
      have hpar : side (sitePos L (parentOf L c)) = false := by
        cases hx : side (sitePos L (parentOf L c)) with
        | false => rfl
        | true => exact absurd hx hc2
      refine ⟨{(Tile.Geometry.Face.based (sitePos L c) (parentDir L c)).mate}, ?_, ?_⟩
      · intro f hf
        rw [Finset.mem_singleton] at hf
        subst hf
        refine ⟨?_, ?_, ?_⟩
        · show side (Tile.Geometry.Face.based (sitePos L c) (parentDir L c)).neighbor
            = false
          rw [show (Tile.Geometry.Face.based (sitePos L c) (parentDir L c)).neighbor =
            sitePos L (parentOf L c) from sitePos_parentOf hc hcne]
          exact hpar
        · simpa using hc1
        · rw [PositiveBond, faceStrength_mate, faceStrength_parent hc hcne]
          omega
      · rw [Finset.sum_singleton, faceStrength_mate, faceStrength_parent hc hcne]
  | true =>
      obtain ⟨c, hc, hcne, hc1, hc2⟩ :=
        exists_tree_flip L side a ha (by simp [hpf, hroot])
      rw [hpf] at hc1 hc2
      have hpar : side (sitePos L (parentOf L c)) = true := by
        cases hx : side (sitePos L (parentOf L c)) with
        | false => exact absurd hx hc2
        | true => rfl
      refine ⟨{Tile.Geometry.Face.based (sitePos L c) (parentDir L c)}, ?_, ?_⟩
      · intro f hf
        rw [Finset.mem_singleton] at hf
        subst hf
        refine ⟨hc1, ?_, ?_⟩
        · show side (Tile.Geometry.Face.based (sitePos L c) (parentDir L c)).neighbor
            = true
          rw [show (Tile.Geometry.Face.based (sitePos L c) (parentDir L c)).neighbor =
            sitePos L (parentOf L c) from sitePos_parentOf hc hcne]
          exact hpar
        · rw [PositiveBond, faceStrength_parent hc hcne]
          omega
      · rw [Finset.sum_singleton, faceStrength_parent hc hcne]

end Seed
end CounterProbe
end Gadgets
end Tile
