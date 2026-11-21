/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.TileType
import Mathlib.Data.List.Basic

/-!
# Conflict-checked overlays of fixed-orientation tile faces

Several construction fragments may describe different faces of one physical
tile.  Combining those descriptions by an unchecked left- or right-biased
`Option` operation would silently discard a glue when two fragments assign
different nonblank values to the same face.  This module separates the
computable overlay operation from the proposition that makes it meaningful:
on each face, every nonblank layer must carry the same glue.

The definitions are independent of any gadget, role alphabet, or global tile
inventory.  A later construction can package the local face tables for a
shared physical role in `CertifiedOverlay`, prove their compatibility, and
then use the package's `tile` as the merged fixed-orientation tile.
-/

namespace Tile
namespace ATAM
namespace TileOverlay

/-! ## 1. Pointwise compatibility and binary overlay

Compatibility is stated before the overlay operation.  It therefore audits
the inputs rather than defining agreement from the result of a biased merge.
-/

/-- Two optional face labels are compatible when simultaneous nonblank values
must be the same glue.  Either face may independently be blank. -/
def FaceCompatible {Glue : Type*} (first second : GluePort Glue) : Prop :=
  ∀ ⦃g h : Glue⦄, first = some g → second = some h → g = h

/-- Face compatibility is symmetric in the two contributing layers. -/
theorem faceCompatible_symm {Glue : Type*} {first second : GluePort Glue}
    (h : FaceCompatible first second) : FaceCompatible second first := by
  intro g k hg hk
  exact (h hk hg).symm

/-- Two tile layers are compatible when their optional labels agree on every
face on which both layers are nonblank. -/
def Compatible {d : ℕ} {Glue : Type*}
    (first second : TileType d (GluePort Glue)) : Prop :=
  ∀ direction, FaceCompatible (first direction) (second direction)

/-- Tile-layer compatibility is symmetric. -/
theorem compatible_symm {d : ℕ} {Glue : Type*}
    {first second : TileType d (GluePort Glue)}
    (h : Compatible first second) : Compatible second first := by
  intro direction
  exact faceCompatible_symm (h direction)

/-- Every tile layer is compatible with itself. -/
theorem compatible_refl {d : ℕ} {Glue : Type*}
    (tile : TileType d (GluePort Glue)) : Compatible tile tile := by
  intro direction g h hg hh
  exact Option.some.inj (hg.symm.trans hh)

/-- The all-blank tile contributes no glue on any face. -/
def blank {d : ℕ} {Glue : Type*} : TileType d (GluePort Glue) :=
  fun _ => none

/-- Left-biased optional overlay.  Compatibility is deliberately not an input
to this executable operation; the accompanying theorems show that the bias is
unobservable exactly when the layers are compatible. -/
def overlayPort {Glue : Type*} : GluePort Glue → GluePort Glue → GluePort Glue
  | some glue, _ => some glue
  | none, second => second

/-- Overlay two fixed-orientation tile layers face by face. -/
def overlay {d : ℕ} {Glue : Type*}
    (first second : TileType d (GluePort Glue)) :
    TileType d (GluePort Glue) :=
  fun direction => overlayPort (first direction) (second direction)

/-- A blank first face leaves the second optional face unchanged. -/
@[simp]
theorem overlayPort_none_left {Glue : Type*} (port : GluePort Glue) :
    overlayPort none port = port := rfl

/-- A nonblank first face is the value selected by the executable overlay. -/
@[simp]
theorem overlayPort_some_left {Glue : Type*} (glue : Glue)
    (port : GluePort Glue) : overlayPort (some glue) port = some glue := rfl

/-- A binary overlay is blank exactly when both contributing faces are blank. -/
theorem overlayPort_eq_none_iff {Glue : Type*} (first second : GluePort Glue) :
    overlayPort first second = none ↔ first = none ∧ second = none := by
  cases first <;> cases second <;> simp [overlayPort]

/-- The blank tile is a left identity for binary overlay. -/
@[simp]
theorem overlay_blank_left {d : ℕ} {Glue : Type*}
    (tile : TileType d (GluePort Glue)) : overlay blank tile = tile := by
  rfl

/-- The blank tile is a right identity for binary overlay. -/
@[simp]
theorem overlay_blank_right {d : ℕ} {Glue : Type*}
    (tile : TileType d (GluePort Glue)) : overlay tile blank = tile := by
  funext direction
  cases hface : tile direction <;> simp [overlay, blank, overlayPort, hface]

/-- Binary overlay is associative even before compatibility is imposed: it
selects the first nonblank face in the ordered list of layers. -/
theorem overlay_assoc {d : ℕ} {Glue : Type*}
    (first second third : TileType d (GluePort Glue)) :
    overlay (overlay first second) third =
      overlay first (overlay second third) := by
  funext direction
  cases hfirst : first direction <;>
    cases hsecond : second direction <;>
      cases hthird : third direction <;>
        simp [overlay, overlayPort, hfirst, hsecond, hthird]

/-- A nonblank face in the first layer is never overwritten by binary
overlay, independently of compatibility. -/
theorem overlay_preserves_left {d : ℕ} {Glue : Type*}
    {first second : TileType d (GluePort Glue)}
    {direction : Geometry.Direction d} {glue : Glue}
    (hface : first direction = some glue) :
    overlay first second direction = some glue := by
  simp [overlay, hface, overlayPort]

/-- Under compatibility, a nonblank face in the second layer is also
preserved; a first-layer value on that face can only be the same glue. -/
theorem overlay_preserves_right {d : ℕ} {Glue : Type*}
    {first second : TileType d (GluePort Glue)}
    (hcompatible : Compatible first second)
    {direction : Geometry.Direction d} {glue : Glue}
    (hface : second direction = some glue) :
    overlay first second direction = some glue := by
  cases hfirst : first direction with
  | none => simpa [overlay, overlayPort, hfirst] using hface
  | some firstGlue =>
      have heq : firstGlue = glue := hcompatible direction hfirst hface
      simp [overlay, overlayPort, hfirst, heq]

/-- Under compatibility, the binary overlay carries a glue exactly when one
of its two layers carries that same glue. -/
theorem overlay_eq_some_iff {d : ℕ} {Glue : Type*}
    {first second : TileType d (GluePort Glue)}
    (hcompatible : Compatible first second)
    (direction : Geometry.Direction d) (glue : Glue) :
    overlay first second direction = some glue ↔
      first direction = some glue ∨ second direction = some glue := by
  constructor
  · intro hoverlay
    cases hfirst : first direction with
    | none =>
        right
        simpa [overlay, overlayPort, hfirst] using hoverlay
    | some firstGlue =>
        left
        simpa [overlay, overlayPort, hfirst] using hoverlay
  · rintro (hfirst | hsecond)
    · exact overlay_preserves_left hfirst
    · exact overlay_preserves_right hcompatible hsecond

/-- Compatibility removes the implementation bias: swapping two compatible
layers produces extensionally equal face assignments. -/
theorem overlay_comm_of_compatible {d : ℕ} {Glue : Type*}
    {first second : TileType d (GluePort Glue)}
    (hcompatible : Compatible first second) :
    overlay first second = overlay second first := by
  funext direction
  cases hfirst : first direction with
  | none =>
      cases hsecond : second direction <;>
        simp [overlay, overlayPort, hfirst, hsecond]
  | some firstGlue =>
      cases hsecond : second direction with
      | none => simp [overlay, overlayPort, hfirst, hsecond]
      | some secondGlue =>
          have heq : firstGlue = secondGlue :=
            hcompatible direction hfirst hsecond
          simp [overlay, overlayPort, hfirst, hsecond, heq]

/-! ## 2. Compatible finite families

The list predicate quantifies over membership, not list order.  Consequently
it both detects repeated conflicting layers and transports directly across a
permutation of the same family.
-/

/-- A finite list of tile layers is compatible when every two members are
facewise compatible. -/
def ListCompatible {d : ℕ} {Glue : Type*}
    (layers : List (TileType d (GluePort Glue))) : Prop :=
  ∀ ⦃first second⦄, first ∈ layers → second ∈ layers →
    Compatible first second

/-- Two layer lists are cross-compatible when each member of the first list
is compatible with each member of the second. -/
def CrossCompatible {d : ℕ} {Glue : Type*}
    (first second : List (TileType d (GluePort Glue))) : Prop :=
  ∀ ⦃left⦄, left ∈ first → ∀ ⦃right⦄, right ∈ second →
    Compatible left right

/-- The empty family is compatible. -/
theorem listCompatible_nil {d : ℕ} {Glue : Type*} :
    ListCompatible ([] : List (TileType d (GluePort Glue))) := by
  intro first second hfirst
  simp at hfirst

/-- Every singleton family is compatible. -/
theorem listCompatible_singleton {d : ℕ} {Glue : Type*}
    (tile : TileType d (GluePort Glue)) : ListCompatible [tile] := by
  intro first second hfirst hsecond
  simp only [List.mem_singleton] at hfirst hsecond
  subst first
  subst second
  exact compatible_refl tile

/-- Compatibility of an appended family is exactly compatibility of both
subfamilies together with compatibility across the join. -/
theorem listCompatible_append_iff {d : ℕ} {Glue : Type*}
    {first second : List (TileType d (GluePort Glue))} :
    ListCompatible (first ++ second) ↔
      ListCompatible first ∧ ListCompatible second ∧
        CrossCompatible first second := by
  constructor
  · intro hall
    refine ⟨?_, ?_, ?_⟩
    · intro left right hleft hright
      exact hall (List.mem_append_left second hleft)
        (List.mem_append_left second hright)
    · intro left right hleft hright
      exact hall (List.mem_append_right first hleft)
        (List.mem_append_right first hright)
    · intro left hleft right hright
      exact hall (List.mem_append_left second hleft)
        (List.mem_append_right first hright)
  · rintro ⟨hfirst, hsecond, hcross⟩ left right hleft hright
    rcases List.mem_append.mp hleft with hleft | hleft <;>
      rcases List.mem_append.mp hright with hright | hright
    · exact hfirst hleft hright
    · exact hcross hleft hright
    · exact compatible_symm (hcross hright hleft)
    · exact hsecond hleft hright

/-- Cross-compatibility is symmetric after exchanging the two lists. -/
theorem crossCompatible_symm {d : ℕ} {Glue : Type*}
    {first second : List (TileType d (GluePort Glue))}
    (h : CrossCompatible first second) : CrossCompatible second first := by
  intro right hright left hleft
  exact compatible_symm (h hleft hright)

/-- Permuting a compatible list preserves its compatibility proof. -/
theorem ListCompatible.perm {d : ℕ} {Glue : Type*}
    {first second : List (TileType d (GluePort Glue))}
    (hcompatible : ListCompatible first) (hperm : first.Perm second) :
    ListCompatible second := by
  intro left right hleft hright
  exact hcompatible (hperm.mem_iff.mpr hleft) (hperm.mem_iff.mpr hright)

/-! ## 3. Finite overlays and their exact face semantics

`overlayList` folds the binary operation from the left end of the list.  Its
raw computation selects the first nonblank value.  Compatibility then proves
that every nonblank member has that same value, so list order disappears from
the mathematical result.
-/

/-- Overlay a finite list of tile layers, using the all-blank tile for the
empty family. -/
def overlayList {d : ℕ} {Glue : Type*} :
    List (TileType d (GluePort Glue)) → TileType d (GluePort Glue)
  | [] => blank
  | tile :: tail => overlay tile (overlayList tail)

/-- The overlay of an empty family is the all-blank tile. -/
@[simp]
theorem overlayList_nil {d : ℕ} {Glue : Type*} :
    overlayList ([] : List (TileType d (GluePort Glue))) = blank := rfl

/-- Overlaying a nonempty family first overlays its head with the merged tail. -/
@[simp]
theorem overlayList_cons {d : ℕ} {Glue : Type*}
    (tile : TileType d (GluePort Glue))
    (tail : List (TileType d (GluePort Glue))) :
    overlayList (tile :: tail) = overlay tile (overlayList tail) := rfl

/-- Overlaying a singleton family recovers its sole tile layer. -/
@[simp]
theorem overlayList_singleton {d : ℕ} {Glue : Type*}
    (tile : TileType d (GluePort Glue)) : overlayList [tile] = tile := by
  simp [overlayList]

/-- Overlaying an appended family composes the two subfamily overlays.  This
computational law does not require compatibility. -/
theorem overlayList_append {d : ℕ} {Glue : Type*}
    (first second : List (TileType d (GluePort Glue))) :
    overlayList (first ++ second) =
      overlay (overlayList first) (overlayList second) := by
  induction first with
  | nil => simp [overlayList]
  | cons tile tail ih =>
      simp [overlayList, ih, overlay_assoc]

/-- A finite overlay is blank on a face exactly when every member layer is
blank on that face.  No compatibility assumption is needed. -/
theorem overlayList_eq_none_iff {d : ℕ} {Glue : Type*}
    (layers : List (TileType d (GluePort Glue)))
    (direction : Geometry.Direction d) :
    overlayList layers direction = none ↔
      ∀ tile ∈ layers, tile direction = none := by
  induction layers with
  | nil => simp [overlayList, blank]
  | cons tile tail ih =>
      simp only [overlayList, overlay, overlayPort_eq_none_iff, ih,
        List.mem_cons]
      constructor
      · rintro ⟨htile, htail⟩ member (rfl | hmember)
        · exact htile
        · exact htail member hmember
      · intro hall
        exact ⟨hall tile (Or.inl rfl), fun member hmember =>
          hall member (Or.inr hmember)⟩

/-- Every nonblank output of a finite overlay comes from an actual member
layer; the executable fold never invents a glue. -/
theorem exists_member_face_of_overlayList_eq_some
    {d : ℕ} {Glue : Type*}
    {layers : List (TileType d (GluePort Glue))}
    {direction : Geometry.Direction d} {glue : Glue}
    (hface : overlayList layers direction = some glue) :
    ∃ tile ∈ layers, tile direction = some glue := by
  induction layers with
  | nil => simp [overlayList, blank] at hface
  | cons tile tail ih =>
      cases htile : tile direction with
      | none =>
          have htail : overlayList tail direction = some glue := by
            simpa [overlayList, overlay, overlayPort, htile] using hface
          obtain ⟨member, hmember, hmemberFace⟩ := ih htail
          exact ⟨member, by simp [hmember], hmemberFace⟩
      | some tileGlue =>
          have heq : tileGlue = glue := by
            have hsome : some tileGlue = some glue := by
              simpa [overlayList, overlay, overlayPort, htile] using hface
            exact Option.some.inj hsome
          subst tileGlue
          exact ⟨tile, by simp, htile⟩

/-- In a compatible family, every member's nonblank face survives in the
finite overlay with exactly the same glue. -/
theorem member_face_preserved {d : ℕ} {Glue : Type*}
    {layers : List (TileType d (GluePort Glue))}
    (hcompatible : ListCompatible layers)
    {tile : TileType d (GluePort Glue)} (hmember : tile ∈ layers)
    {direction : Geometry.Direction d} {glue : Glue}
    (hface : tile direction = some glue) :
    overlayList layers direction = some glue := by
  cases hoverlay : overlayList layers direction with
  | none =>
      have hall := (overlayList_eq_none_iff layers direction).mp hoverlay
      rw [hall tile hmember] at hface
      exact absurd hface (by simp)
  | some outputGlue =>
      obtain ⟨source, hsource, hsourceFace⟩ :=
        exists_member_face_of_overlayList_eq_some hoverlay
      have heq : outputGlue = glue :=
        hcompatible hsource hmember direction hsourceFace hface
      rw [← heq]

/-- No compatible member is overwritten: any nonblank overlay result agrees
with every member that is nonblank on the same face. -/
theorem overlayList_no_overwrite {d : ℕ} {Glue : Type*}
    {layers : List (TileType d (GluePort Glue))}
    (hcompatible : ListCompatible layers)
    {tile : TileType d (GluePort Glue)} (hmember : tile ∈ layers)
    {direction : Geometry.Direction d} {outputGlue memberGlue : Glue}
    (hoverlay : overlayList layers direction = some outputGlue)
    (hmemberFace : tile direction = some memberGlue) :
    outputGlue = memberGlue := by
  obtain ⟨source, hsource, hsourceFace⟩ :=
    exists_member_face_of_overlayList_eq_some hoverlay
  exact hcompatible hsource hmember direction hsourceFace hmemberFace

/-- Under list compatibility, the overlay carries a glue exactly when some
member layer carries that same glue. -/
theorem overlayList_eq_some_iff {d : ℕ} {Glue : Type*}
    {layers : List (TileType d (GluePort Glue))}
    (hcompatible : ListCompatible layers)
    (direction : Geometry.Direction d) (glue : Glue) :
    overlayList layers direction = some glue ↔
      ∃ tile ∈ layers, tile direction = some glue := by
  constructor
  · exact exists_member_face_of_overlayList_eq_some
  · rintro ⟨tile, hmember, hface⟩
    exact member_face_preserved hcompatible hmember hface

/-- A compatible finite overlay is independent of the order in which its
member layers are listed. -/
theorem overlayList_eq_of_perm {d : ℕ} {Glue : Type*}
    {first second : List (TileType d (GluePort Glue))}
    (hcompatible : ListCompatible first) (hperm : first.Perm second) :
    overlayList first = overlayList second := by
  have hcompatibleSecond : ListCompatible second := hcompatible.perm hperm
  funext direction
  cases hfirst : overlayList first direction with
  | none =>
      have hallFirst := (overlayList_eq_none_iff first direction).mp hfirst
      have hallSecond : ∀ tile ∈ second, tile direction = none := by
        intro tile htile
        exact hallFirst tile (hperm.mem_iff.mpr htile)
      have hsecond := (overlayList_eq_none_iff second direction).mpr hallSecond
      rw [hsecond]
  | some glue =>
      obtain ⟨tile, htile, hface⟩ :=
        exists_member_face_of_overlayList_eq_some hfirst
      have htileSecond : tile ∈ second := hperm.mem_iff.mp htile
      have hsecond :=
        member_face_preserved hcompatibleSecond htileSecond hface
      rw [hsecond]

/-! ## 4. Proof-carrying overlay packages

The package stores only a finite family and its compatibility certificate.
Its merged tile is computed by `overlayList`; all preservation and
order-independence facts remain available without asking downstream users to
unpack and rebuild the pointwise proof.
-/

/-- A finite family of local face tables together with a proof that overlaying
them cannot hide a glue conflict. -/
structure CertifiedOverlay (d : ℕ) (Glue : Type*) where
  layers : List (TileType d (GluePort Glue))
  compatible : ListCompatible layers

namespace CertifiedOverlay

/-- The merged physical tile represented by a certified overlay package. -/
def tile {d : ℕ} {Glue : Type*} (overlayData : CertifiedOverlay d Glue) :
    TileType d (GluePort Glue) :=
  overlayList overlayData.layers

/-- Package one local role without changing any of its faces. -/
def singleton {d : ℕ} {Glue : Type*}
    (layer : TileType d (GluePort Glue)) : CertifiedOverlay d Glue where
  layers := [layer]
  compatible := listCompatible_singleton layer

/-- Package two local role tables after proving their face assignments
compatible.  This is the direct constructor for a shared boundary tile. -/
def pair {d : ℕ} {Glue : Type*}
    (first second : TileType d (GluePort Glue))
    (hcompatible : Compatible first second) : CertifiedOverlay d Glue where
  layers := [first, second]
  compatible := by
    rw [show [first, second] = [first] ++ [second] by rfl,
      listCompatible_append_iff]
    refine ⟨listCompatible_singleton first,
      listCompatible_singleton second, ?_⟩
    intro left hleft right hright
    simp only [List.mem_singleton] at hleft hright
    subst left
    subst right
    exact hcompatible

/-- Join two certified packages once the caller proves compatibility across
the package boundary. -/
def append {d : ℕ} {Glue : Type*}
    (first second : CertifiedOverlay d Glue)
    (hcross : CrossCompatible first.layers second.layers) :
    CertifiedOverlay d Glue where
  layers := first.layers ++ second.layers
  compatible := listCompatible_append_iff.mpr
    ⟨first.compatible, second.compatible, hcross⟩

/-- A singleton certified package computes to its sole tile layer. -/
@[simp]
theorem tile_singleton {d : ℕ} {Glue : Type*}
    (layer : TileType d (GluePort Glue)) :
    (singleton layer).tile = layer := by
  exact overlayList_singleton layer

/-- The tile of an appended certified package is the binary overlay of the
two already-certified package tiles. -/
theorem tile_append {d : ℕ} {Glue : Type*}
    (first second : CertifiedOverlay d Glue)
    (hcross : CrossCompatible first.layers second.layers) :
    (first.append second hcross).tile = overlay first.tile second.tile := by
  exact overlayList_append first.layers second.layers

/-- Every nonblank face of every package member is present unchanged in the
package's merged tile. -/
theorem member_face {d : ℕ} {Glue : Type*}
    (overlayData : CertifiedOverlay d Glue)
    {layer : TileType d (GluePort Glue)} (hmember : layer ∈ overlayData.layers)
    {direction : Geometry.Direction d} {glue : Glue}
    (hface : layer direction = some glue) :
    overlayData.tile direction = some glue := by
  exact member_face_preserved overlayData.compatible hmember hface

/-- A package face is blank exactly when every constituent layer is blank on
that face. -/
theorem tile_eq_none_iff {d : ℕ} {Glue : Type*}
    (overlayData : CertifiedOverlay d Glue)
    (direction : Geometry.Direction d) :
    overlayData.tile direction = none ↔
      ∀ layer ∈ overlayData.layers, layer direction = none := by
  exact overlayList_eq_none_iff overlayData.layers direction

/-- A package face carries a glue exactly when some constituent layer carries
that glue. -/
theorem tile_eq_some_iff {d : ℕ} {Glue : Type*}
    (overlayData : CertifiedOverlay d Glue)
    (direction : Geometry.Direction d) (glue : Glue) :
    overlayData.tile direction = some glue ↔
      ∃ layer ∈ overlayData.layers, layer direction = some glue := by
  exact overlayList_eq_some_iff overlayData.compatible direction glue

end CertifiedOverlay
end TileOverlay
end ATAM
end Tile
