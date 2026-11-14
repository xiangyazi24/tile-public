/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Checker.RouteTransport
public import Tile.ATAM.GlueLift
public import Tile.Simulation.IntrinsicUniversality

@[expose] public section


/-!
# The U4 inventory layer: families, generators, transforms, face fibres

The fixed R5 platform (BOARD I2) is a union of some hundred tile families, seven
million six-face types.  The Lean platform is defined *intensionally*: each family is the finite image of an explicit generator on a
finite index type, the union is the finite union of these images, and the recipe
transformations (frame rotation, origin products, label lifts, exclusions, literal
replacement keys) are Lean functions on families.  Nothing here enumerates the
union: a stock fact is proved per family, and a face fibre of the union is the
union of the face fibres of the families.

* `Family Label`: an index type with `Fintype` and a generator into physical tiles
  over `Label`; `Family.stock` is its image.  Constructors: `ofFinset` (a certified
  table stock as a leaf), `ofList` (literal replacement keys), `map` (any tile
  transform), `lift` (a label embedding), `restrict` (exclusions), `product` (a
  finite parameter such as the four frames), `union`.
* `Inventory Label`: finitely many families; `Inventory.stock` their union and
  `Inventory.platform` the `TilePlatform` it defines.
* `Family.fibre`/`Inventory.fibre`: the tiles showing a given port on a given face.
  `Inventory.incomingTiles_eq_fibre` identifies the semantic receiver set
  `incomingTiles` of any system programmed on the inventory with a fibre, for unit
  strengths; `Inventory.fibre_eq_biUnion` splits a fibre over the families;
  `Inventory.fibre_eq_of_subset` collapses it to one family once every other family's
  fibre is absorbed (private labels: empty, `Family.fibre_lift_eq_empty`; shared tiles:
  contained).
* Leaves: `Family.fibre_ofFinset_lookup` reads a leaf fibre off a checked port index
  (`PortIndex.checkB`), the certificate every generated stock already carries, and
  `Family.fibre_lift` carries a fibre through an injective label lift.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.U4

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

/-! ## Families -/

/-- **A tile family**: a finite index type and an explicit generator.  Two indices
may generate the same physical tile (the recipe shares tiles between families and
between frames); the family's stock is the image, so such duplicates are one aTAM
type. -/
structure Family (Label : Type) where
  /-- The finite control data of the family. -/
  Index : Type
  [fintype : Fintype Index]
  /-- The six faces of the tile with index `i`. -/
  gen : Index → PhysicalTile 3 Label

attribute [instance] Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

/-- The physical stock of a family: the image of its generator. -/
def stock (F : Family Label) : Finset (PhysicalTile 3 Label) :=
  Finset.univ.image F.gen

theorem mem_stock {F : Family Label} {t : PhysicalTile 3 Label} :
    t ∈ F.stock ↔ ∃ i, F.gen i = t := by
  simp [stock]

theorem gen_mem_stock (F : Family Label) (i : F.Index) : F.gen i ∈ F.stock :=
  mem_stock.2 ⟨i, rfl⟩

/-- **The face fibre** of a family: its tiles showing the port `p` on the face `e`. -/
def fibre (F : Family Label) (e : Direction 3) (p : GluePort Label) :
    Finset (PhysicalTile 3 Label) :=
  F.stock.filter fun t => t e = p

theorem mem_fibre {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

/-- Every face of every tile of the family satisfies `P`: the family's face
classification. -/
def FacesIn (F : Family Label) (P : GluePort Label → Prop) : Prop :=
  ∀ (i : F.Index) (e : Direction 3), P (F.gen i e)

/-- A port outside the family's face classification has an empty fibre. -/
theorem fibre_eq_empty_of_facesIn {F : Family Label} {P : GluePort Label → Prop}
    (hF : F.FacesIn P) (e : Direction 3) {p : GluePort Label} (hp : ¬ P p) :
    F.fibre e p = ∅ := by
  refine Finset.filter_eq_empty_iff.2 fun t ht he => ?_
  obtain ⟨i, rfl⟩ := mem_stock.1 ht
  exact hp (he ▸ hF i e)

/-! ### Constructors -/

/-- A certified table stock as a leaf family, indexed by its own elements. -/
def ofFinset (T : Finset (PhysicalTile 3 Label)) : Family Label where
  Index := {t // t ∈ T}
  fintype := Finset.fintypeCoeSort T
  gen := Subtype.val

set_option backward.isDefEq.respectTransparency false in
theorem stock_ofFinset (T : Finset (PhysicalTile 3 Label)) : (ofFinset T).stock = T := by
  ext t
  simp only [stock, ofFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

/-- A literal list of tiles (replacement keys, gate keys) as a family. -/
def ofList (l : List (PhysicalTile 3 Label)) : Family Label :=
  ofFinset l.toFinset

theorem stock_ofList (l : List (PhysicalTile 3 Label)) : (ofList l).stock = l.toFinset :=
  stock_ofFinset _

/-- Transform every tile of a family by a tile map `φ` (rotation, relabelling, tag). -/
def map {Label' : Type} (φ : PhysicalTile 3 Label → PhysicalTile 3 Label')
    (F : Family Label) : Family Label' where
  Index := F.Index
  gen := φ ∘ F.gen

set_option backward.isDefEq.respectTransparency false in
theorem stock_map {Label' : Type} [DecidableEq Label']
    (φ : PhysicalTile 3 Label → PhysicalTile 3 Label') (F : Family Label) :
    (F.map φ).stock = F.stock.image φ := by
  ext t
  simp only [stock, map, Finset.mem_image, Finset.mem_univ, true_and, Function.comp]
  exact ⟨fun ⟨i, hi⟩ => ⟨F.gen i, ⟨i, rfl⟩, hi⟩, fun ⟨s, ⟨i, hi⟩, hs⟩ => ⟨i, by rw [hi, hs]⟩⟩

/-- Embed a family into a larger alphabet along a label map. -/
def lift {Label₀ : Type} (ι : Label₀ → Label) (F : Family Label₀) : Family Label :=
  F.map (GlueLift.liftTile ι)

theorem stock_lift {Label₀ : Type} [DecidableEq Label₀] (ι : Label₀ → Label)
    (F : Family Label₀) : (F.lift ι).stock = F.stock.image (GlueLift.liftTile ι) :=
  stock_map _ F

/-- Exclude indices: the family keeps the indices satisfying `p`. -/
def restrict (F : Family Label) (p : F.Index → Prop) [DecidablePred p] : Family Label where
  Index := {i // p i}
  gen := F.gen ∘ Subtype.val

theorem mem_stock_restrict {F : Family Label} {p : F.Index → Prop} [DecidablePred p]
    {t : PhysicalTile 3 Label} :
    t ∈ (F.restrict p).stock ↔ ∃ i, p i ∧ F.gen i = t := by
  rw [mem_stock]
  constructor
  · rintro ⟨⟨i, hi⟩, h⟩
    exact ⟨i, hi, h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨(⟨i, hi⟩ : {i // p i}), h⟩

/-- The product with a finite parameter (the four frames, the two parities, the
origin variants): index `P × F.Index`, tile `φ a (F.gen i)`. -/
def product {Label' : Type} (P : Type) [Fintype P]
    (φ : P → PhysicalTile 3 Label → PhysicalTile 3 Label') (F : Family Label) :
    Family Label' where
  Index := P × F.Index
  gen := fun ai => φ ai.1 (F.gen ai.2)

set_option backward.isDefEq.respectTransparency false in
theorem stock_product {Label' : Type} [DecidableEq Label'] (P : Type) [Fintype P]
    (φ : P → PhysicalTile 3 Label → PhysicalTile 3 Label') (F : Family Label) :
    (F.product P φ).stock = Finset.univ.biUnion fun a => F.stock.image (φ a) := by
  ext t
  simp only [stock, product, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
    Prod.exists]
  exact ⟨fun ⟨a, i, h⟩ => ⟨a, F.gen i, ⟨i, rfl⟩, h⟩,
    fun ⟨a, s, ⟨i, hi⟩, hs⟩ => ⟨a, i, by rw [hi, hs]⟩⟩

/-- The union of two families. -/
def union (F G : Family Label) : Family Label where
  Index := F.Index ⊕ G.Index
  gen := Sum.elim F.gen G.gen

set_option backward.isDefEq.respectTransparency false in
theorem stock_union (F G : Family Label) : (F.union G).stock = F.stock ∪ G.stock := by
  ext t
  simp only [stock, union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union,
    Sum.exists, Sum.elim_inl, Sum.elim_inr, iff_self]

theorem fibre_union (F G : Family Label) (e : Direction 3) (p : GluePort Label) :
    (F.union G).fibre e p = F.fibre e p ∪ G.fibre e p := by
  simp only [fibre, stock_union, Finset.filter_union]

/-! ### Fibres of leaves and lifts -/

/-- A leaf fibre read off a checked port index. -/
theorem fibre_ofFinset_lookup (T : Finset (PhysicalTile 3 Label)) (index : PortIndex 3 Label)
    (hcheck : index.checkB T = true) (e : Direction 3) (p : GluePort Label) :
    (ofFinset T).fibre e p = index.lookup (e, p) := by
  ext t
  rw [mem_fibre, stock_ofFinset]
  exact (index.mem_lookup_iff T hcheck (e, p) t).symm

/-- A lifted family's fibre at a lifted port is the lifted fibre. -/
theorem fibre_lift {Label₀ : Type} [DecidableEq Label₀] (ι : Label₀ → Label)
    (hι : Function.Injective ι) (F : Family Label₀) (e : Direction 3) (p : GluePort Label₀) :
    (F.lift ι).fibre e (p.map ι) = (F.fibre e p).image (GlueLift.liftTile ι) := by
  ext t
  simp only [mem_fibre, stock_lift, Finset.mem_image]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, he⟩
    refine ⟨s, ⟨hs, ?_⟩, rfl⟩
    rw [GlueLift.liftTile_apply] at he
    exact Option.map_injective hι he
  · rintro ⟨s, ⟨hs, he⟩, rfl⟩
    exact ⟨⟨s, hs, rfl⟩, by rw [GlueLift.liftTile_apply, he]⟩

/-- A lifted family's fibre at a port outside the image of the lift is empty: the
private-label elimination. -/
theorem fibre_lift_eq_empty {Label₀ : Type} [DecidableEq Label₀] (ι : Label₀ → Label)
    (F : Family Label₀) (e : Direction 3) {p : GluePort Label}
    (hp : ∀ p₀ : GluePort Label₀, p₀.map ι ≠ p) : (F.lift ι).fibre e p = ∅ := by
  refine Finset.filter_eq_empty_iff.2 fun t ht he => ?_
  obtain ⟨i, rfl⟩ := mem_stock.1 ht
  exact hp (F.gen i e) he

/-- **Shared wires.** A lift need not be injective: two private labels of one family may be
identified with each other, or a private label of this family with one of another family
(a wire, such as TRAVEL's gate `+z` label and TDN's launch `−z` label).  The fibre of the
lifted family at a port `p` is still the image of one fibre of the leaf, provided `p` has
a unique preimage among the ports the leaf actually carries on the face `e`: every leaf
tile whose face `e` lifts to `p` carries `q` there. -/
theorem fibre_lift_of_unique {Label₀ : Type} [DecidableEq Label₀] (ι : Label₀ → Label)
    (F : Family Label₀) (e : Direction 3) {p : GluePort Label} {q : GluePort Label₀}
    (hq : q.map ι = p) (huniq : ∀ t ∈ F.stock, (t e).map ι = p → t e = q) :
    (F.lift ι).fibre e p = (F.fibre e q).image (GlueLift.liftTile ι) := by
  ext t
  simp only [mem_fibre, stock_lift, Finset.mem_image]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, he⟩
    rw [GlueLift.liftTile_apply] at he
    exact ⟨s, ⟨hs, huniq s hs he⟩, rfl⟩
  · rintro ⟨s, ⟨hs, he⟩, rfl⟩
    exact ⟨⟨s, hs, rfl⟩, by rw [GlueLift.liftTile_apply, he, hq]⟩

/-- The wire form of `fibre_lift_of_unique`: on the face `e`, the leaf carries the
private port `q` and nothing else that lifts to `ι q`. -/
theorem fibre_lift_wire {Label₀ : Type} [DecidableEq Label₀] (ι : Label₀ → Label)
    (F : Family Label₀) (e : Direction 3) (q : GluePort Label₀)
    (huniq : ∀ t ∈ F.stock, (t e).map ι = q.map ι → t e = q) :
    (F.lift ι).fibre e (q.map ι) = (F.fibre e q).image (GlueLift.liftTile ι) :=
  fibre_lift_of_unique ι F e rfl huniq

end Family

/-! ## Inventories -/

/-- **An inventory**: finitely many named families over one alphabet. -/
structure Inventory (Label : Type) where
  /-- The family names. -/
  Fam : Type
  [fintype : Fintype Fam]
  /-- The family of each name. -/
  family : Fam → Family Label

attribute [instance] Inventory.fintype

namespace Inventory

variable {Label : Type} [DecidableEq Label]

/-- The stock of the inventory: the union of the family stocks. -/
def stock (I : Inventory Label) : Finset (PhysicalTile 3 Label) :=
  Finset.univ.biUnion fun f => (I.family f).stock

theorem mem_stock {I : Inventory Label} {t : PhysicalTile 3 Label} :
    t ∈ I.stock ↔ ∃ f, t ∈ (I.family f).stock := by
  simp [stock]

theorem mem_stock_iff_gen {I : Inventory Label} {t : PhysicalTile 3 Label} :
    t ∈ I.stock ↔ ∃ f, ∃ i : (I.family f).Index, (I.family f).gen i = t := by
  simp [stock, Family.mem_stock]

/-- The tile platform of an inventory under a glue physics. -/
def platform (I : Inventory Label) (glue : GluePhysics Label) : TilePlatform 3 Label where
  glue := glue
  tileSet := I.stock

/-- **The face fibre** of the inventory. -/
def fibre (I : Inventory Label) (e : Direction 3) (p : GluePort Label) :
    Finset (PhysicalTile 3 Label) :=
  I.stock.filter fun t => t e = p

theorem mem_fibre {I : Inventory Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ I.fibre e p ↔ t ∈ I.stock ∧ t e = p :=
  Finset.mem_filter

/-- A fibre of the inventory is the union of the family fibres. -/
theorem fibre_eq_biUnion (I : Inventory Label) (e : Direction 3) (p : GluePort Label) :
    I.fibre e p = Finset.univ.biUnion fun f => (I.family f).fibre e p := by
  ext t
  simp only [mem_fibre, mem_stock, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Family.mem_fibre]
  exact ⟨fun ⟨⟨f, hf⟩, he⟩ => ⟨f, hf, he⟩, fun ⟨f, hf, he⟩ => ⟨⟨f, hf⟩, he⟩⟩

/-- A fibre of the inventory collapses to the fibre of one family once every family's
fibre is contained in it (empty for private labels, contained for shared tiles). -/
theorem fibre_eq_of_subset (I : Inventory Label) (f : I.Fam) (e : Direction 3)
    (p : GluePort Label) (h : ∀ g, (I.family g).fibre e p ⊆ (I.family f).fibre e p) :
    I.fibre e p = (I.family f).fibre e p := by
  rw [fibre_eq_biUnion]
  ext t
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun ⟨g, hg⟩ => h g hg, fun hf => ⟨f, hf⟩⟩

/-- The private-label case of `fibre_eq_of_subset`. -/
theorem fibre_eq_of_private (I : Inventory Label) (f : I.Fam) (e : Direction 3)
    (p : GluePort Label) (h : ∀ g, g ≠ f → (I.family g).fibre e p = ∅) :
    I.fibre e p = (I.family f).fibre e p := by
  refine fibre_eq_of_subset I f e p fun g => ?_
  by_cases hg : g = f
  · subst hg; exact subset_rfl
  · rw [h g hg]; exact Finset.empty_subset _

/-! ## Receivers -/

/-- **Receivers are fibres**: in a system programmed on the inventory with positive
strengths, the tiles admitted by the face `e` of `u` carrying label `l` are exactly the
inventory's fibre at the opposite face and the same label. -/
theorem incomingTiles_eq_fibre (I : Inventory Label) (S : System 3 Label)
    (hS : S.tileSet = I.stock) (hpos : ∀ g, 0 < S.glue.strength g)
    (u : PhysicalTile 3 Label) (e : Direction 3) (l : Label) (hu : u e = some l) :
    incomingTiles S u e = I.fibre e.opposite (some l) := by
  ext t
  rw [mem_incomingTiles, mem_fibre, hS, hu]
  constructor
  · rintro ⟨ht, hb⟩
    have hb' : 0 < S.glue.bond (t e.opposite) (some l) := hb
    obtain ⟨g, hg, hl, -⟩ := (GluePhysics.bond_pos_iff S.glue _ _).1 hb'
    exact ⟨ht, by rw [hg, Option.some.inj hl]⟩
  · rintro ⟨ht, he⟩
    refine ⟨ht, ?_⟩
    show 0 < S.glue.bond (t e.opposite) (some l)
    exact (GluePhysics.bond_pos_iff S.glue _ _).2 ⟨l, he, rfl, hpos l⟩

/-- A blank face admits nothing. -/
theorem incomingTiles_eq_empty (S : System 3 Label) (u : PhysicalTile 3 Label)
    (e : Direction 3) (hu : u e = none) : incomingTiles S u e = ∅ := by
  refine Finset.filter_eq_empty_iff.2 fun t _ hb => ?_
  have hb' : 0 < S.glue.bond (t e.opposite) (u e) := hb
  rw [hu] at hb'
  simp at hb'

end Inventory

end Tile.Section4.U4
