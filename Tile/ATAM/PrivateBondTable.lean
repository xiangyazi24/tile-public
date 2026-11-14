/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.System

@[expose] public section



/-!
# Exact positive-bond classification at temperature one

For a finite inventory `inv` and an interaction law, `positiveBondTable`
enumerates every ordered pair of inventory tiles joined by a strictly positive
bond, in every direction; `privatePositiveBondTable` keeps only the keys whose
second endpoint satisfies a decidable `isPrivate` predicate.

The main results turn `System.CanAttach` at temperature one into membership in
that finite table, so a concrete platform can discharge the attachment analysis
by kernel computation on an explicit `allowed` finset.

The finite examples at the end use kernel `decide`.  Native reduction would
close the same goals but adds a compiler-trust axiom, so it is avoided here:
every declaration in this file depends only on `propext`, `Classical.choice`
and `Quot.sound`.
-/


set_option autoImplicit false


namespace Tile
namespace ATAM
namespace PrivateBondTable


universe u


/-- An oriented positive-bond key.  The direction points from the first tile
in the ordered pair toward the second tile. -/
abbrev BondKey (d : ℕ) (PortState : Type u) :=
  (TileType d PortState × TileType d PortState) × Geometry.Direction d


section Tables


variable {d : ℕ} {PortState : Type u}


/-- Every positive ordered bond between inventory tiles, in every direction. -/
def positiveBondTable
    (law : Model.InteractionLaw PortState)
    (inv : Finset (TileType d PortState)) :
    Finset (BondKey d PortState) :=
  (((inv ×ˢ inv) ×ˢ
      (Finset.univ : Finset (Geometry.Direction d))).filter fun key =>
    0 < bondStrength law key.1.1 key.1.2 key.2)


/-- Positive bonds whose second endpoint is a tile selected by `isPrivate`.
Thus a key `((u, t), e)` has `isPrivate t`, and `e` points from `u` to `t`. -/
def privatePositiveBondTable
    (law : Model.InteractionLaw PortState)
    (inv : Finset (TileType d PortState))
    (isPrivate : TileType d PortState → Prop)
    [DecidablePred isPrivate] :
    Finset (BondKey d PortState) :=
  (((inv ×ˢ inv) ×ˢ
      (Finset.univ : Finset (Geometry.Direction d))).filter fun key =>
    isPrivate key.1.2 ∧
      0 < bondStrength law key.1.1 key.1.2 key.2)


@[simp]
theorem mem_positiveBondTable_iff
    (law : Model.InteractionLaw PortState)
    (inv : Finset (TileType d PortState))
    (tile neighbor : TileType d PortState)
    (direction : Geometry.Direction d) :
    ((tile, neighbor), direction) ∈ positiveBondTable law inv ↔
      tile ∈ inv ∧ neighbor ∈ inv ∧
        0 < bondStrength law tile neighbor direction := by
  simp [positiveBondTable, and_assoc]


@[simp]
theorem mem_privatePositiveBondTable_iff
    (law : Model.InteractionLaw PortState)
    (inv : Finset (TileType d PortState))
    (isPrivate : TileType d PortState → Prop)
    [DecidablePred isPrivate]
    (neighbor tile : TileType d PortState)
    (direction : Geometry.Direction d) :
    ((neighbor, tile), direction) ∈
        privatePositiveBondTable law inv isPrivate ↔
      neighbor ∈ inv ∧ tile ∈ inv ∧ isPrivate tile ∧
        0 < bondStrength law neighbor tile direction := by
  simp [privatePositiveBondTable, and_assoc]


/-- Reversing both endpoints and the direction preserves table membership. -/
theorem reverse_mem_positiveBondTable_iff
    (law : Model.InteractionLaw PortState)
    (inv : Finset (TileType d PortState))
    (tile neighbor : TileType d PortState)
    (direction : Geometry.Direction d) :
    ((neighbor, tile), direction.opposite) ∈ positiveBondTable law inv ↔
      ((tile, neighbor), direction) ∈ positiveBondTable law inv := by
  constructor
  · intro h
    rcases (mem_positiveBondTable_iff law inv neighbor tile
      direction.opposite).1 h with ⟨hneighbor, htile, hpositive⟩
    apply (mem_positiveBondTable_iff law inv tile neighbor direction).2
    refine ⟨htile, hneighbor, ?_⟩
    rw [bondStrength_reverse law tile neighbor direction] at hpositive
    exact hpositive
  · intro h
    rcases (mem_positiveBondTable_iff law inv tile neighbor direction).1 h with
      ⟨htile, hneighbor, hpositive⟩
    apply (mem_positiveBondTable_iff law inv neighbor tile
      direction.opposite).2
    refine ⟨hneighbor, htile, ?_⟩
    rw [bondStrength_reverse law tile neighbor direction]
    exact hpositive


/-- Once a finite private table has been checked equal to `allowed`, membership
in `allowed` has the exact semantic positive-bond meaning. -/
theorem mem_allowed_iff_of_private_table_eq
    (law : Model.InteractionLaw PortState)
    (inv : Finset (TileType d PortState))
    (isPrivate : TileType d PortState → Prop)
    [DecidablePred isPrivate]
    (allowed : Finset (BondKey d PortState))
    (htable : privatePositiveBondTable law inv isPrivate = allowed)
    (neighbor tile : TileType d PortState)
    (direction : Geometry.Direction d) :
    ((neighbor, tile), direction) ∈ allowed ↔
      neighbor ∈ inv ∧ tile ∈ inv ∧ isPrivate tile ∧
        0 < bondStrength law neighbor tile direction := by
  rw [← htable]
  exact mem_privatePositiveBondTable_iff
    law inv isPrivate neighbor tile direction


end Tables


section TemperatureOne


variable {d : ℕ} {PortState : Type u}


/-- The threshold-one finite sum is reached exactly when one summand is
positive.  The landed `attachmentStrength_pos_iff` supplies the sum lemma. -/
theorem one_le_attachmentStrength_iff_exists_positive_side
    (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly d PortState)
    (p : Geometry.Position d)
    (tile : TileType d PortState) :
    1 ≤ attachmentStrength law assembly p tile ↔
      ∃ direction,
        0 < contribution law assembly p tile direction := by
  rw [show 1 ≤ attachmentStrength law assembly p tile ↔
      0 < attachmentStrength law assembly p tile by omega]
  simpa [SupportingSide] using
    (attachmentStrength_pos_iff law assembly p tile)


/-- At temperature one, enabledness is vacancy plus one occupied neighboring
tile with a strictly positive physical bond. -/
theorem enabledAt_one_iff_exists_positive_neighbor
    (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly d PortState)
    (p : Geometry.Position d)
    (tile : TileType d PortState) :
    EnabledAt 1 law assembly p tile ↔
      Configuration.Vacant assembly p ∧
        ∃ direction neighbor,
          assembly (Geometry.Position.translate direction.step p) =
              some neighbor ∧
            0 < bondStrength law tile neighbor direction := by
  constructor
  · intro henabled
    rcases (enabledAt_one_iff law assembly p tile).1 henabled with
      ⟨hfree, direction, hside⟩
    unfold SupportingSide contribution at hside
    cases hneighbor :
        assembly (Geometry.Position.translate direction.step p) with
    | none =>
        simp [hneighbor] at hside
    | some neighbor =>
        refine ⟨hfree, direction, neighbor, hneighbor, ?_⟩
        simpa [hneighbor] using hside
  · rintro ⟨hfree, direction, neighbor, hneighbor, hpositive⟩
    apply (enabledAt_one_iff law assembly p tile).2
    refine ⟨hfree, direction, ?_⟩
    unfold SupportingSide contribution
    simpa [hneighbor] using hpositive


end TemperatureOne


section Systems


variable {d : ℕ} {Label : Type*} [DecidableEq Label]


/-- Exact temperature-one `CanAttach` normal form, including the fact that the
occupied witness also belongs to the legal state's physical inventory. -/
theorem canAttach_one_iff_exists_positive_neighbor
    (S : System d Label)
    (htemperature : S.temperature = 1)
    (before : S.State)
    (p : Geometry.Position d)
    (tile : TileType d (GluePort Label)) :
    S.CanAttach before p tile ↔
      tile ∈ S.tileSet ∧ Configuration.Vacant before.1 p ∧
        ∃ direction neighbor,
          before.1 (Geometry.Position.translate direction.step p) =
              some neighbor ∧
            neighbor ∈ S.tileSet ∧
              0 < bondStrength S.glue.interactionLaw
                tile neighbor direction := by
  constructor
  · rintro ⟨htile, henabled⟩
    rw [htemperature] at henabled
    rcases (enabledAt_one_iff_exists_positive_neighbor
      S.glue.interactionLaw before.1 p tile).1 henabled with
      ⟨hfree, direction, neighbor, hneighbor, hpositive⟩
    refine ⟨htile, hfree, direction, neighbor, hneighbor, ?_, hpositive⟩
    exact before.2.1 _ _ hneighbor
  · rintro ⟨htile, hfree, direction, neighbor, hneighbor,
      _hneighborMem, hpositive⟩
    refine ⟨htile, ?_⟩
    rw [htemperature]
    exact (enabledAt_one_iff_exists_positive_neighbor
      S.glue.interactionLaw before.1 p tile).2
      ⟨hfree, direction, neighbor, hneighbor, hpositive⟩


/-- Exact temperature-one attachment classification by the computed finite
positive-bond table of the system inventory. -/
theorem canAttach_one_iff_exists_table_neighbor
    (S : System d Label)
    (htemperature : S.temperature = 1)
    (before : S.State)
    (p : Geometry.Position d)
    (tile : TileType d (GluePort Label)) :
    S.CanAttach before p tile ↔
      Configuration.Vacant before.1 p ∧
        ∃ direction neighbor,
          before.1 (Geometry.Position.translate direction.step p) =
              some neighbor ∧
            ((tile, neighbor), direction) ∈
              positiveBondTable S.glue.interactionLaw S.tileSet := by
  constructor
  · intro hattach
    rcases (canAttach_one_iff_exists_positive_neighbor
      S htemperature before p tile).1 hattach with
      ⟨htile, hfree, direction, neighbor, hneighbor,
        hneighborMem, hpositive⟩
    refine ⟨hfree, direction, neighbor, hneighbor, ?_⟩
    exact (mem_positiveBondTable_iff
      S.glue.interactionLaw S.tileSet tile neighbor direction).2
      ⟨htile, hneighborMem, hpositive⟩
  · rintro ⟨hfree, direction, neighbor, hneighbor, hkey⟩
    have hdata := (mem_positiveBondTable_iff
      S.glue.interactionLaw S.tileSet tile neighbor direction).1 hkey
    apply (canAttach_one_iff_exists_positive_neighbor
      S htemperature before p tile).2
    exact ⟨hdata.1, hfree, direction, neighbor, hneighbor,
      hdata.2.1, hdata.2.2⟩


/-- For a private candidate tile, the same attachment is classified by the
neighbor-first key `((neighbor, tile), direction.opposite)`. -/
theorem private_canAttach_one_iff_exists_table_neighbor
    (S : System d Label)
    (htemperature : S.temperature = 1)
    (isPrivate : TileType d (GluePort Label) → Prop)
    [DecidablePred isPrivate]
    (before : S.State)
    (p : Geometry.Position d)
    (tile : TileType d (GluePort Label))
    (hprivate : isPrivate tile) :
    S.CanAttach before p tile ↔
      Configuration.Vacant before.1 p ∧
        ∃ (direction : Geometry.Direction d) (neighbor : TileType d (GluePort Label)),
          before.1 (Geometry.Position.translate direction.step p) =
              some neighbor ∧
            ((neighbor, tile), direction.opposite) ∈
              privatePositiveBondTable
                S.glue.interactionLaw S.tileSet isPrivate := by
  constructor
  · intro hattach
    rcases (canAttach_one_iff_exists_positive_neighbor
      S htemperature before p tile).1 hattach with
      ⟨htile, hfree, direction, neighbor, hneighbor,
        hneighborMem, hpositive⟩
    refine ⟨hfree, direction, neighbor, hneighbor, ?_⟩
    apply (mem_privatePositiveBondTable_iff
      S.glue.interactionLaw S.tileSet isPrivate neighbor tile
      direction.opposite).2
    refine ⟨hneighborMem, htile, hprivate, ?_⟩
    rw [bondStrength_reverse S.glue.interactionLaw tile neighbor direction]
    exact hpositive
  · rintro ⟨hfree, direction, neighbor, hneighbor, hkey⟩
    have hdata := (mem_privatePositiveBondTable_iff
      S.glue.interactionLaw S.tileSet isPrivate neighbor tile
      direction.opposite).1 hkey
    have hpositive :
        0 < bondStrength S.glue.interactionLaw
          tile neighbor direction := by
      have hreverse := hdata.2.2.2
      rw [bondStrength_reverse S.glue.interactionLaw tile neighbor direction]
        at hreverse
      exact hreverse
    apply (canAttach_one_iff_exists_positive_neighbor
      S htemperature before p tile).2
    exact ⟨hdata.2.1, hfree, direction, neighbor, hneighbor,
      hdata.1, hpositive⟩


/-- Rewriting a checked private table to an explicit `allowed` finset gives
an exact attachment normal form.  This is the finite-reflection interface. -/
theorem private_canAttach_one_iff_exists_allowed_neighbor
    (S : System d Label)
    (htemperature : S.temperature = 1)
    (isPrivate : TileType d (GluePort Label) → Prop)
    [DecidablePred isPrivate]
    (allowed : Finset (BondKey d (GluePort Label)))
    (htable :
      privatePositiveBondTable S.glue.interactionLaw S.tileSet isPrivate =
        allowed)
    (before : S.State)
    (p : Geometry.Position d)
    (tile : TileType d (GluePort Label))
    (hprivate : isPrivate tile) :
    S.CanAttach before p tile ↔
      Configuration.Vacant before.1 p ∧
        ∃ (direction : Geometry.Direction d) (neighbor : TileType d (GluePort Label)),
          before.1 (Geometry.Position.translate direction.step p) =
              some neighbor ∧
            ((neighbor, tile), direction.opposite) ∈ allowed := by
  simpa only [htable] using
    (private_canAttach_one_iff_exists_table_neighbor
      S htemperature isPrivate before p tile hprivate)


/-- The implication form usually consumed by a concrete platform proof. -/
theorem private_attachment_has_allowed_neighbor
    (S : System d Label)
    (htemperature : S.temperature = 1)
    (isPrivate : TileType d (GluePort Label) → Prop)
    [DecidablePred isPrivate]
    (allowed : Finset (BondKey d (GluePort Label)))
    (htable :
      privatePositiveBondTable S.glue.interactionLaw S.tileSet isPrivate =
        allowed)
    (before : S.State)
    (p : Geometry.Position d)
    (tile : TileType d (GluePort Label))
    (hprivate : isPrivate tile)
    (hattach : S.CanAttach before p tile) :
    ∃ (direction : Geometry.Direction d) (neighbor : TileType d (GluePort Label)),
      before.1 (Geometry.Position.translate direction.step p) =
          some neighbor ∧
        ((neighbor, tile), direction.opposite) ∈ allowed := by
  exact
    ((private_canAttach_one_iff_exists_allowed_neighbor
      S htemperature isPrivate allowed htable before p tile hprivate).1
      hattach).2


/-- Variant for a separately named, explicit inventory finset.  A concrete
platform can establish `hinventory` structurally and the finite `htable` by
kernel computation. -/
theorem private_attachment_has_allowed_neighbor_of_tileSet_eq
    (S : System d Label)
    (htemperature : S.temperature = 1)
    (isPrivate : TileType d (GluePort Label) → Prop)
    [DecidablePred isPrivate]
    (inv : Finset (TileType d (GluePort Label)))
    (allowed : Finset (BondKey d (GluePort Label)))
    (hinventory : S.tileSet = inv)
    (htable :
      privatePositiveBondTable S.glue.interactionLaw inv isPrivate = allowed)
    (before : S.State)
    (p : Geometry.Position d)
    (tile : TileType d (GluePort Label))
    (hprivate : isPrivate tile)
    (hattach : S.CanAttach before p tile) :
    ∃ (direction : Geometry.Direction d) (neighbor : TileType d (GluePort Label)),
      before.1 (Geometry.Position.translate direction.step p) =
          some neighbor ∧
        ((neighbor, tile), direction.opposite) ∈ allowed := by
  have htableSystem :
      privatePositiveBondTable S.glue.interactionLaw S.tileSet isPrivate =
        allowed := by
    rw [hinventory]
    exact htable
  exact private_attachment_has_allowed_neighbor
    S htemperature isPrivate allowed htableSystem before p tile
    hprivate hattach


end Systems


namespace Toy


/-- A tiny symmetric interaction carrier used only to execute the table. -/
def law : Model.InteractionLaw Bool where
  strength := fun a b =>
    match a, b with
    | true, true => 1
    | _, _ => 0
  symmetric := by
    intro a b
    cases a <;> cases b <;> rfl


abbrev ToyTile := TileType 1 Bool


instance : DecidableEq ToyTile :=
  fun left right => Fintype.decidablePiFintype left right


/-- Negative and positive directions in the one-dimensional toy grid. -/
def west : Geometry.Direction 1 := ⟨0, .negative⟩


def east : Geometry.Direction 1 := ⟨0, .positive⟩


/-- Bonds only on its positive face. -/
def leftTile : ToyTile := fun direction =>
  match direction.sign with
  | .negative => false
  | .positive => true


/-- Bonds only on its negative face. -/
def rightTile : ToyTile := fun direction =>
  match direction.sign with
  | .negative => true
  | .positive => false


/-- The promised two-tile finite inventory. -/
def inventory : Finset ToyTile := {leftTile, rightTile}


/-- The first tile is the only private tile in the toy classification. -/
def isPrivate (tile : ToyTile) : Prop := tile = leftTile


instance : DecidablePred isPrivate := fun tile => by
  unfold isPrivate
  infer_instance


/-- Exactly the two oriented positive bonds of the toy inventory. -/
def allowed : Finset (BondKey 1 Bool) :=
  {((leftTile, rightTile), east), ((rightTile, leftTile), west)}


/-- Of the oriented bonds ending at a private tile, only this one remains. -/
def privateAllowed : Finset (BondKey 1 Bool) :=
  {((rightTile, leftTile), west)}


/-- Kernel reduction closes the complete two-by-two-by-two bond scan. -/
theorem positiveBondTable_eq_allowed :
    positiveBondTable law inventory = allowed := by
  decide


/-- Kernel reduction also closes the private-endpoint finite scan. -/
theorem privatePositiveBondTable_eq_privateAllowed :
    privatePositiveBondTable law inventory isPrivate = privateAllowed := by
  decide


end Toy


/-! ### Axiom audit

Every result above is proved from `propext`, `Classical.choice` and
`Quot.sound` only; in particular the two finite scans use kernel `decide`. -/

#print axioms mem_positiveBondTable_iff
#print axioms mem_privatePositiveBondTable_iff
#print axioms reverse_mem_positiveBondTable_iff
#print axioms mem_allowed_iff_of_private_table_eq
#print axioms one_le_attachmentStrength_iff_exists_positive_side
#print axioms enabledAt_one_iff_exists_positive_neighbor
#print axioms canAttach_one_iff_exists_positive_neighbor
#print axioms canAttach_one_iff_exists_table_neighbor
#print axioms private_canAttach_one_iff_exists_table_neighbor
#print axioms private_canAttach_one_iff_exists_allowed_neighbor
#print axioms private_attachment_has_allowed_neighbor
#print axioms private_attachment_has_allowed_neighbor_of_tileSet_eq
#print axioms Toy.positiveBondTable_eq_allowed
#print axioms Toy.privatePositiveBondTable_eq_privateAllowed


end PrivateBondTable
end ATAM
end Tile
