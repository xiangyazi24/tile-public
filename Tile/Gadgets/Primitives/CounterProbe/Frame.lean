/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Gadgets.Primitives.CounterProbe.EowComposition
public import Tile.Geometry.Manhattan

@[expose] public section


/-!
# One common frame: transport, the marker/stem seam, and the geometric control

The accepted modules of this development speak in **local counter coordinates**:
lane `4 * i + …` for column `i`, plane `-2 * r` for row `r`. The surrounding
supertile frame speaks in its own coordinates, through `Layout.Data`, which
supplies an `anchor`, a `span` to the `center`, and nothing else. This module
supplies the single translation between the two, and everything downstream that
is a consequence of that translation alone.

**Certified reimplementation, not a transcription.** No coordinate table for the
counter appears in Meunier et al. §4.2.3 or its delegated references, and no
paper erratum is claimed.

## One translation, used once

```text
localFrameBase width = (columnBase width + 3, 0, 0)
frameShift L         = L.anchor - localFrameBase L.width
frameEmbed L p       = translate (frameShift L) p
```

`localFrameBase` is the local address of the marker lane at row zero. Choosing
it as the base is what makes the frame-depth formula of section 4 come out as
`j + 1` rather than as an offset nobody can check.

Because `frameEmbed` is a translation, **every visual fact transports for
free**: `Position.translate_injective` gives injectivity and
`Tile.Geometry.Adjacent.translate_iff` gives adjacency in both directions. No
second coordinate theory is introduced, and in particular **no incidence ledger
is copied**: a later placed classifier must be transported from the accepted
local ledgers of `Classifier`, `GeneratedRow`, `EowContact` and
`EowComposition`, never restated here.

## What the marker rail is

The marker rail is a **geometric projection** of cells that the end-of-word
routes already serialize: `markerRailCell width (2 * r)` is the marker cell of
route `r` and `markerRailCell width (2 * r + 1)` is that route's connector.
Generating it here is a way of *reading* those cells as one inward path, not a
second placement list. A physical plan must not append the rail again; doing so
would place every marker and connector twice.

## What this module does not do

It contains no tile, no glue, no inventory and no assembly. Section 7 gives the
**geometry half** of the one-short spatial-padding control and says so; the
negative control is not complete until a fixed-inventory module proves the
attachment, consumption and no-repair facts named there.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Frame

open Tile.Gadgets.CounterProbe.Layout (pt inward inwardPoint inwardDepth bodyDepth)
open Tile.Gadgets.CounterProbe.Geometry
open Tile.Gadgets.CounterProbe.Incidence
open Tile.Gadgets.CounterProbe.GeneratedRow
open Tile.Gadgets.CounterProbe.EowRoute
open Tile.Gadgets.CounterProbe.EowContact
open Tile.Gadgets.CounterProbe.EowComposition

/-! ## 1. The one translation into the supplied frame -/

/-- **The local address of the frame base.** In local counter coordinates this
is the marker lane of row zero: lane `columnBase width + 3`, plane `0`,
micro-height `0`. It is the only local point this module privileges, and it is
privileged because the frame anchor is defined to sit there. -/
def localFrameBase (width : ℕ) : Tile.Geometry.Position 3 :=
  pt (columnBase width + 3) 0 0

/-- **The frame shift**: the lattice vector carrying the local frame base to the
layout's independently supplied anchor. It is a difference of two given points,
so no choice is made here beyond the choice of base. -/
def frameShift (L : Layout.Data) : Tile.Geometry.Position 3 :=
  L.anchor - localFrameBase L.width

/-- **The frame embedding**: the unique translation from local counter
coordinates into the surrounding supertile frame. Every placed statement in this
development is this map applied to an accepted local statement. -/
def frameEmbed (L : Layout.Data) (p : Tile.Geometry.Position 3) :
    Tile.Geometry.Position 3 :=
  Tile.Geometry.Position.translate (frameShift L) p

/-- **The embedding is injective**, being a translation. This is
`Position.translate_injective` and nothing more; it is stated so that later
`Nodup` transports cite one name. -/
theorem frameEmbed_injective (L : Layout.Data) :
    Function.Injective (frameEmbed L) :=
  Tile.Geometry.Position.translate_injective (frameShift L)

/-- **The embedding reflects and preserves grid adjacency exactly.** Contact in
the frame is contact locally, and conversely; this is what lets a placed
incidence classifier be *transported* from an accepted local one instead of
being reproved. -/
theorem frameEmbed_adjacent_iff (L : Layout.Data)
    (p q : Tile.Geometry.Position 3) :
    Tile.Geometry.Adjacent (frameEmbed L p) (frameEmbed L q) ↔
      Tile.Geometry.Adjacent p q :=
  Tile.Geometry.Adjacent.translate_iff _ _ _

/-- The embedding commutes with an oriented step: a named face survives
placement with the same direction. -/
theorem frameEmbed_translate (L : Layout.Data) (d : Tile.Geometry.Direction 3)
    (p : Tile.Geometry.Position 3) :
    frameEmbed L (Tile.Geometry.Position.translate d.step p) =
      Tile.Geometry.Position.translate d.step (frameEmbed L p) := by
  funext i
  simp only [frameEmbed, Tile.Geometry.Position.translate_apply]
  ring

/-! ## 2. Transported views of the accepted local families

Placed views of the four lists a dynamics or inventory proof consumes. Every
theorem in this section is a transport: its proof cites an accepted local
theorem and one of the two facts above, and it decides no geometry of its own.
-/

/-- Generic `Nodup` transport along the embedding. -/
theorem nodup_map_frameEmbed {L : Layout.Data} {l : List (Tile.Geometry.Position 3)}
    (h : l.Nodup) : (l.map (frameEmbed L)).Nodup :=
  h.map (frameEmbed_injective L)

/-- Generic `IsChain` transport along the embedding. -/
theorem isChain_map_frameEmbed {L : Layout.Data}
    {l : List (Tile.Geometry.Position 3)}
    (h : List.IsChain Tile.Geometry.Adjacent l) :
    List.IsChain Tile.Geometry.Adjacent (l.map (frameEmbed L)) := by
  rw [List.isChain_map]
  exact h.imp fun _ _ hab => (frameEmbed_adjacent_iff L _ _).mpr hab

/-- **The placed body of one counter row.** -/
def placedRow (L : Layout.Data) (r : ℕ) (bIn bOut : ℕ → Bool) :
    List (Tile.Geometry.Position 3) :=
  (generatedRow r bIn bOut L.width).map (frameEmbed L)

/-- **The placed end-of-word route of one counter row.** -/
def placedRoute (L : Layout.Data) (r : ℕ) : List (Tile.Geometry.Position 3) :=
  (eowRoute L.width r).map (frameEmbed L)

/-- **The placed physical row cycle**: body then route continuation. -/
def placedCycle (L : Layout.Data) (r : ℕ) (bIn bOut : ℕ → Bool) :
    List (Tile.Geometry.Position 3) :=
  (rowCycle L.width r bIn bOut).map (frameEmbed L)

/-- **The placed cycle continuation**: the cells one cycle adds after its
already occupied launch hub. -/
def placedCycleTail (L : Layout.Data) (r : ℕ) (bIn bOut : ℕ → Bool) :
    List (Tile.Geometry.Position 3) :=
  (rowCycleTail L.width r bIn bOut).map (frameEmbed L)

/-- The placed row has the local row's length, `26` cells per column. -/
@[simp] theorem length_placedRow (L : Layout.Data) (r : ℕ) (bIn bOut : ℕ → Bool) :
    (placedRow L r bIn bOut).length = 26 * L.width := by
  rw [placedRow, List.length_map, length_generatedRow]

/-- The placed route has the local route's length. -/
@[simp] theorem length_placedRoute (L : Layout.Data) (r : ℕ) :
    (placedRoute L r).length = 4 * L.width + 52 := by
  rw [placedRoute, List.length_map, length_eowRoute]

/-- The placed cycle has the local cycle's length. -/
@[simp] theorem length_placedCycle (L : Layout.Data) (r : ℕ)
    (bIn bOut : ℕ → Bool) :
    (placedCycle L r bIn bOut).length = 30 * L.width + 51 := by
  rw [placedCycle, List.length_map, length_rowCycle]

/-- The placed continuation has the local continuation's length. -/
@[simp] theorem length_placedCycleTail (L : Layout.Data) (r : ℕ)
    (bIn bOut : ℕ → Bool) :
    (placedCycleTail L r bIn bOut).length = 30 * L.width + 50 := by
  rw [placedCycleTail, List.length_map, length_rowCycleTail L.one_le_width]

/-- The placed row is self-avoiding. -/
theorem nodup_placedRow (L : Layout.Data) (r : ℕ) (bIn bOut : ℕ → Bool) :
    (placedRow L r bIn bOut).Nodup :=
  nodup_map_frameEmbed (nodup_generatedRow r bIn bOut L.width)

/-- The placed route is self-avoiding. -/
theorem nodup_placedRoute (L : Layout.Data) (r : ℕ) :
    (placedRoute L r).Nodup :=
  nodup_map_frameEmbed (nodup_eowRoute L.width r L.one_le_width)

/-- The placed cycle is self-avoiding. -/
theorem nodup_placedCycle (L : Layout.Data) (r : ℕ) (bIn bOut : ℕ → Bool) :
    (placedCycle L r bIn bOut).Nodup :=
  nodup_map_frameEmbed (nodup_rowCycle L.one_le_width r bIn bOut)

/-- The placed continuation is self-avoiding. -/
theorem nodup_placedCycleTail (L : Layout.Data) (r : ℕ) (bIn bOut : ℕ → Bool) :
    (placedCycleTail L r bIn bOut).Nodup :=
  nodup_map_frameEmbed (nodup_rowCycleTail L.one_le_width r bIn bOut)

/-- The placed row is a grid path. -/
theorem isChain_placedRow (L : Layout.Data) (r : ℕ) (bIn bOut : ℕ → Bool) :
    List.IsChain Tile.Geometry.Adjacent (placedRow L r bIn bOut) :=
  isChain_map_frameEmbed (isChain_generatedRow r bIn bOut L.width)

/-- The placed route is a grid path. -/
theorem isChain_placedRoute (L : Layout.Data) (r : ℕ) :
    List.IsChain Tile.Geometry.Adjacent (placedRoute L r) :=
  isChain_map_frameEmbed (isChain_eowRoute L.width r)

/-- The placed cycle is a grid path. -/
theorem isChain_placedCycle (L : Layout.Data) (r : ℕ) (bIn bOut : ℕ → Bool)
    {n : ℕ} (hn : L.width = n + 1) :
    List.IsChain Tile.Geometry.Adjacent (placedCycle L r bIn bOut) := by
  rw [placedCycle, hn]
  exact isChain_map_frameEmbed (isChain_rowCycle n r bIn bOut)

/-- The placed continuation is a grid path. -/
theorem isChain_placedCycleTail (L : Layout.Data) (r : ℕ) (bIn bOut : ℕ → Bool)
    {n : ℕ} (hn : L.width = n + 1) :
    List.IsChain Tile.Geometry.Adjacent (placedCycleTail L r bIn bOut) := by
  rw [placedCycleTail, hn]
  exact isChain_map_frameEmbed (isChain_rowCycleTail n r bIn bOut)

/-- The placed row begins at the placed hub of column zero. -/
theorem head?_placedRow (L : Layout.Data) (r : ℕ) (bIn bOut : ℕ → Bool)
    {n : ℕ} (hn : L.width = n + 1) :
    (placedRow L r bIn bOut).head? = some (frameEmbed L (armCell 0 r)) := by
  rw [placedRow, List.head?_map, hn, head?_generatedRow_succ]
  rfl

/-- The placed row ends at the placed exit of its last column. -/
theorem getLast?_placedRow (L : Layout.Data) (r : ℕ) (bIn bOut : ℕ → Bool)
    {n : ℕ} (hn : L.width = n + 1) :
    (placedRow L r bIn bOut).getLast? =
      some (frameEmbed L (columnCell n r (bIn n) (bOut n) 25)) := by
  rw [placedRow, List.getLast?_map, hn, getLast?_generatedRow_succ]
  rfl

/-- The placed cycle begins at the placed hub of column zero. -/
theorem head?_placedCycle (L : Layout.Data) (r : ℕ) (bIn bOut : ℕ → Bool)
    {n : ℕ} (hn : L.width = n + 1) :
    (placedCycle L r bIn bOut).head? = some (frameEmbed L (armCell 0 r)) := by
  rw [placedCycle, List.head?_map, hn, head?_rowCycle]
  rfl

/-- The placed cycle ends at the placed hub of the next row. -/
theorem getLast?_placedCycle (L : Layout.Data) (r : ℕ) (bIn bOut : ℕ → Bool) :
    (placedCycle L r bIn bOut).getLast? =
      some (frameEmbed L (armCell 0 (r + 1))) := by
  rw [placedCycle, List.getLast?_map, getLast?_rowCycle]
  rfl

/-- The placed route ends at the placed hub of the next row. -/
theorem getLast?_placedRoute (L : Layout.Data) (r : ℕ) :
    (placedRoute L r).getLast? = some (frameEmbed L (armCell 0 (r + 1))) := by
  rw [placedRoute, List.getLast?_map, getLast?_eowRoute]
  rfl

/-- The placed continuation begins at the placed written bump of column zero. -/
theorem head?_placedCycleTail (L : Layout.Data) (r : ℕ) (bIn bOut : ℕ → Bool)
    {n : ℕ} (hn : L.width = n + 1) :
    (placedCycleTail L r bIn bOut).head? =
      some (frameEmbed L (columnCell 0 r (bIn 0) (bOut 0) 1)) := by
  rw [placedCycleTail, List.head?_map, hn, head?_rowCycleTail]
  rfl

/-- **The local cycle continuation ends at the next row's hub.** Proved here
rather than upstream because it is only the placed form that a later
concatenation consumes; the cycle has at least two cells, so dropping its launch
hub does not move its last cell. -/
theorem getLast?_rowCycleTail (n r : ℕ) (bIn bOut : ℕ → Bool) :
    (rowCycleTail (n + 1) r bIn bOut).getLast? = some (armCell 0 (r + 1)) := by
  have hlen := length_rowCycle (n + 1) r bIn bOut
  have hlast := getLast?_rowCycle (n + 1) r bIn bOut
  obtain ⟨a, b, m, hc⟩ :
      ∃ a b m, rowCycle (n + 1) r bIn bOut = a :: b :: m := by
    rcases hc : rowCycle (n + 1) r bIn bOut with _ | ⟨x, _ | ⟨y, t⟩⟩
    · rw [hc] at hlen; simp only [List.length_nil] at hlen; omega
    · rw [hc] at hlen
      simp only [List.length_cons, List.length_nil] at hlen; omega
    · exact ⟨x, y, t, rfl⟩
  rw [hc] at hlast
  rw [rowCycleTail, hc]
  simpa using hlast

/-- The placed route begins at the placed exit of the last ordinary column. -/
theorem head?_placedRoute (L : Layout.Data) (r : ℕ) (bI bO : Bool)
    {n : ℕ} (hn : L.width = n + 1) :
    (placedRoute L r).head? = some (frameEmbed L (columnCell n r bI bO 25)) := by
  rw [placedRoute, List.head?_map, hn, head?_eowRoute r n bI bO]
  rfl

/-- The placed continuation ends at the placed hub of the next row. -/
theorem getLast?_placedCycleTail (L : Layout.Data) (r : ℕ) (bIn bOut : ℕ → Bool)
    {n : ℕ} (hn : L.width = n + 1) :
    (placedCycleTail L r bIn bOut).getLast? =
      some (frameEmbed L (armCell 0 (r + 1))) := by
  rw [placedCycleTail, List.getLast?_map, hn, getLast?_rowCycleTail]
  rfl

/-! ## 3. The marker rail

A geometric projection of cells the end-of-word routes already place, read as a
single inward path. It is **not** a second placement list: appending it to a
physical plan would place every marker and connector twice. -/

/-- **The `j`-th marker-rail cell**, in local coordinates. Even indices are the
row markers and odd indices are their connectors; the identities in this section
prove that, so the parity convention is a theorem rather than a naming
convention. -/
def markerRailCell (width j : ℕ) : Tile.Geometry.Position 3 :=
  pt (columnBase width + 3) (-((j : ℤ)) - 1) 0

/-- **The complete marker rail through logical row `h`**: one marker and one
connector for each of the rows `0, …, h`. A projection of route cells, not a
second placement list. -/
def markerRail (width h : ℕ) : List (Tile.Geometry.Position 3) :=
  (List.range (2 * (h + 1))).map (markerRailCell width)

/-- The rail contributes exactly one marker and one connector per logical row. -/
@[simp] theorem length_markerRail (width h : ℕ) :
    (markerRail width h).length = 2 * (h + 1) := by
  simp [markerRail]

/-- Marker-rail cells are indexed injectively, by their inward coordinate. -/
theorem markerRailCell_injective (width : ℕ) :
    Function.Injective (markerRailCell width) := by
  intro a b hab
  have hy := congrFun hab 1
  simp only [markerRailCell, Layout.pt_one] at hy
  omega

/-- **The oriented successor equation**: successive rail indices are one inward
step apart, so the rail is an oriented path along `Layout.inward`. -/
theorem markerRailCell_succ (width j : ℕ) :
    markerRailCell width (j + 1) =
      Tile.Geometry.Position.translate inward.step (markerRailCell width j) := by
  funext k
  fin_cases k <;>
    simp [markerRailCell, Layout.inward, Tile.Geometry.Direction.step,
      Tile.Geometry.AxisSign.coefficient,
      Tile.Geometry.Position.translate_apply, columnBase]
  all_goals omega

/-- The marker rail never repeats a cell. -/
theorem nodup_markerRail (width h : ℕ) : (markerRail width h).Nodup :=
  List.nodup_range.map (markerRailCell_injective width)

/-- **The marker rail is one connected lattice path**, not a scattering of
isolated per-row marker cells. This is what the connectors are for: the row
pitch is two planes, so markers alone would be two apart. -/
theorem isChain_markerRail (width h : ℕ) :
    List.IsChain Tile.Geometry.Adjacent (markerRail width h) := by
  rw [markerRail, List.isChain_map, List.isChain_range]
  intro j _
  exact ⟨inward, markerRailCell_succ width j⟩

/-- **Even indices are markers.** Rail index `2 * r` is exactly the marker cell
that the end-of-word route of row `r` already places. -/
theorem markerRailCell_even (width r : ℕ) :
    markerRailCell width (2 * r) = markerCell width r := by
  funext k
  fin_cases k <;>
    simp [markerRailCell, markerCell, placeOffset, sweepPlane, columnBase]
  all_goals omega

/-- **Odd indices are connectors.** Rail index `2 * r + 1` is exactly the
connector cell that the end-of-word route of row `r` already places. -/
theorem markerRailCell_odd (width r : ℕ) :
    markerRailCell width (2 * r + 1) = markerConnector width r := by
  funext k
  fin_cases k <;>
    simp [markerRailCell, markerConnector, placeOffset, sweepPlane, columnBase]
  all_goals omega

/-- The rail starts at the base row's marker. -/
theorem head?_markerRail (width h : ℕ) :
    (markerRail width h).head? = some (markerCell width 0) := by
  rw [markerRail, show 2 * (h + 1) = (2 * h + 1) + 1 by omega]
  simp only [List.range_succ_eq_map, List.map_cons, List.head?_cons,
    Option.some.injEq]
  simpa using markerRailCell_even width 0

/-- The rail ends at the zero row's connector. -/
theorem getLast?_markerRail (width h : ℕ) :
    (markerRail width h).getLast? = some (markerConnector width h) := by
  rw [markerRail, show 2 * (h + 1) = (2 * h + 1) + 1 by omega]
  simp [List.range_succ, markerRailCell_odd]

/-- **The frame-depth formula.** Under the common embedding the rail occupies
the consecutive inward depths `1, 2, 3, …`: rail index `j` sits at depth
`j + 1`. This is the payoff of choosing `localFrameBase` at the row-zero marker
lane. -/
theorem frameEmbed_markerRailCell (L : Layout.Data) (j : ℕ) :
    frameEmbed L (markerRailCell L.width j) = inwardPoint L.anchor (j + 1) := by
  funext k
  fin_cases k <;>
    simp [frameEmbed, frameShift, localFrameBase, markerRailCell, inwardPoint,
      Tile.Geometry.Position.translate_apply, columnBase, pt, Matrix.vecHead,
      Matrix.vecTail]
  all_goals omega

/-- **Center exclusion for the rail.** Every placed marker or connector through
the zero row is strictly shallower than the span, hence is not the center. -/
theorem frameEmbed_markerRailCell_ne_center (L : Layout.Data) {j : ℕ}
    (hj : j < 2 * (L.initial + 1)) :
    frameEmbed L (markerRailCell L.width j) ≠ L.center := by
  rw [frameEmbed_markerRailCell]
  apply L.inwardPoint_ne_center
  have hroom := L.room
  simp only [Layout.bodyDepth, Layout.scaffoldDepth, Layout.planesPerRow] at hroom
  omega

/-- **A marker belongs to the rail exactly for the rows the rail covers.** The
theorem-level form of the marker index range. -/
theorem markerCell_mem_markerRail (width h r : ℕ) :
    markerCell width r ∈ markerRail width h ↔ r ≤ h := by
  constructor
  · intro hmem
    rw [markerRail, List.mem_map] at hmem
    obtain ⟨j, hj, hje⟩ := hmem
    rw [List.mem_range] at hj
    rw [← markerRailCell_even width r] at hje
    have := markerRailCell_injective width hje
    omega
  · intro hr
    rw [markerRail, List.mem_map]
    exact ⟨2 * r, List.mem_range.mpr (by omega), markerRailCell_even width r⟩

/-- **A connector belongs to the rail exactly for the rows the rail covers.** -/
theorem markerConnector_mem_markerRail (width h r : ℕ) :
    markerConnector width r ∈ markerRail width h ↔ r ≤ h := by
  constructor
  · intro hmem
    rw [markerRail, List.mem_map] at hmem
    obtain ⟨j, hj, hje⟩ := hmem
    rw [List.mem_range] at hj
    rw [← markerRailCell_odd width r] at hje
    have := markerRailCell_injective width hje
    omega
  · intro hr
    rw [markerRail, List.mem_map]
    exact ⟨2 * r + 1, List.mem_range.mpr (by omega), markerRailCell_odd width r⟩

/-! ## 4. The pre-center stem

The one-tile-wide inward path that carries the probe from the end of the counter
body to the pre-center tip. Its indices run from `0` to `spatialPadding`
inclusive, so it contains both its first cell and the tip. -/

/-- **The `j`-th stem cell**, at inward depth `bodyDepth initial + j`. -/
def stemCell (L : Layout.Data) (j : ℕ) : Tile.Geometry.Position 3 :=
  inwardPoint L.anchor (bodyDepth L.initial + j)

/-- **The complete pre-center stem**, from the declared body depth through the
tip inclusive. -/
def stem (L : Layout.Data) : List (Tile.Geometry.Position 3) :=
  (List.range (L.spatialPadding + 1)).map (stemCell L)

/-- The stem contains its start and its tip, hence one more cell than its
number of inward padding edges. -/
@[simp] theorem length_stem (L : Layout.Data) :
    (stem L).length = L.spatialPadding + 1 := by
  simp [stem]

/-- Stem indices are injective, because inward depth is. -/
theorem stemCell_injective (L : Layout.Data) :
    Function.Injective (stemCell L) := by
  intro a b hab
  have hdepth := Layout.inwardPoint_injective L.anchor hab
  omega

/-- **The oriented successor equation** for the stem: consecutive cells are one
inward step apart. -/
theorem stemCell_succ (L : Layout.Data) (j : ℕ) :
    stemCell L (j + 1) =
      Tile.Geometry.Position.translate inward.step (stemCell L j) := by
  rw [stemCell, stemCell,
    show bodyDepth L.initial + (j + 1) = (bodyDepth L.initial + j) + 1 by omega,
    Layout.inwardPoint_succ]

/-- The stem contains no repeated cell. -/
theorem nodup_stem (L : Layout.Data) : (stem L).Nodup :=
  List.nodup_range.map (stemCell_injective L)

/-- The stem is an oriented inward grid path. -/
theorem isChain_stem (L : Layout.Data) :
    List.IsChain Tile.Geometry.Adjacent (stem L) := by
  rw [stem, List.isChain_map, List.isChain_range]
  intro j _
  exact ⟨inward, stemCell_succ L j⟩

/-- The stem begins at the declared body depth. -/
theorem head?_stem (L : Layout.Data) :
    (stem L).head? = some (stemCell L 0) := by
  simp [stem, List.range_succ_eq_map]

/-- The stem's last cell has index `spatialPadding`. -/
theorem getLast?_stem (L : Layout.Data) :
    (stem L).getLast? = some (stemCell L L.spatialPadding) := by
  simp [stem, List.range_succ]

/-- **The generated stem really ends at the layout tip.** The tip was derived
from the body length and the padding, never subtracted back from the center, so
this is an equality of two independently defined points. -/
theorem stemCell_spatialPadding (L : Layout.Data) :
    stemCell L L.spatialPadding = L.tip := by
  rw [stemCell, Layout.Data.tip]

/-- The list endpoint of the generated stem is exactly the layout tip. -/
theorem getLast?_stem_eq_tip (L : Layout.Data) :
    (stem L).getLast? = some L.tip := by
  rw [getLast?_stem, stemCell_spatialPadding]

/-- **Center exclusion for the stem.** Every generated stem cell, the tip
included, is strictly shallower than the span. -/
theorem stemCell_ne_center (L : Layout.Data) {j : ℕ}
    (hj : j < L.spatialPadding + 1) : stemCell L j ≠ L.center := by
  rw [stemCell]
  apply L.inwardPoint_ne_center
  have hsum := L.bodyDepth_add_spatialPadding
  have hspan := L.one_le_span
  omega

/-- **The rail and the stem are disjoint**: the rail ends one depth before the
stem begins, so the two projections never name the same cell. -/
theorem frameEmbed_markerRailCell_ne_stemCell (L : Layout.Data) {j k : ℕ}
    (hj : j < 2 * (L.initial + 1)) :
    frameEmbed L (markerRailCell L.width j) ≠ stemCell L k := by
  rw [frameEmbed_markerRailCell, stemCell]
  intro heq
  have hdepth := Layout.inwardPoint_injective L.anchor heq
  simp only [Layout.bodyDepth, Layout.scaffoldDepth, Layout.planesPerRow] at hdepth
  omega

/-! ## 5. The zero seam

The two equations the request names: where the zero row's connector lands under
the embedding, and that one further inward step from it is exactly the first
stem cell. Together they are the handover from the counting part of the probe to
the padding part. -/

/-- **First zero-seam equation.** Under the embedding, the zero row's marker
connector sits one inward step before the declared counter-body depth. -/
theorem frameEmbed_zeroConnector (L : Layout.Data) :
    frameEmbed L (markerConnector L.width L.initial) =
      inwardPoint L.anchor (bodyDepth L.initial - 1) := by
  funext k
  fin_cases k <;>
    simp [frameEmbed, frameShift, localFrameBase, markerConnector, placeOffset,
      inwardPoint, Tile.Geometry.Position.translate_apply, Layout.bodyDepth,
      Layout.scaffoldDepth, Layout.planesPerRow, sweepPlane, columnBase, pt,
      Matrix.vecHead, Matrix.vecTail]
  all_goals omega

/-- **Second zero-seam equation.** One inward step from the placed zero
connector is exactly the first stem cell, so the stem starts where the counting
part stops, with no gap and no overlap. -/
theorem connector_to_stemCell_zero (L : Layout.Data) :
    Tile.Geometry.Position.translate inward.step
        (frameEmbed L (markerConnector L.width L.initial)) = stemCell L 0 := by
  have hval : bodyDepth L.initial - 1 + 1 = bodyDepth L.initial := by
    have hbd : bodyDepth L.initial = 1 + 2 * (L.initial + 1) := rfl
    omega
  rw [frameEmbed_zeroConnector, Layout.translate_inward_inwardPoint, stemCell,
    hval]
  simp

/-! ## 6. Chronology and the zero-result suffix

Markers and connectors exist for the rows `0, …, initial`; **decrement cycles
exist only for `0, …, initial - 1`.** The zero row is marked and connected, but
it is never decremented, so no decrement cycle and no end-of-word route is
generated at `initial`.

That asymmetry has a concrete consequence which this section is careful about.
Route `r` serializes marker `r` at index `7` and connector `r` at index `8` —
those cells lie in the planes `sweepPlane r - 1` and `sweepPlane r - 2`, so they
belong to route `r` and to no other. In particular **route `r` cannot certify
marker `r + 1`**, and there is no route at `initial` to appeal to. The two cells
marker `initial` and connector `initial` are therefore supplied by a dedicated
generated family, the **zero-result suffix**: after the last real cycle's own
connector, the zero branch takes two further inward cells and then the stem.

**Residual, not proven here.** This module is geometry only. That the zero
branch is *taken* — that the zero row is detected, that for `initial = 0` a
read-only prescan reaches marker zero without any decrement having run, and that
no other branch is enabled — is dynamics, and none of it is asserted below. What
is proved is the shape of the suffix and the three inward seams that join it to
the last cycle and to the stem. -/

/-- **The generated decrement-cycle index family.** A *syntactic* family of the
generated plan: the row indices at which the plan contains a decrement cycle. It
is `range initial`, so the family is indexed by `r < initial` and stops one short
of the marked rows.

It is **not** the semantic claim that the counter performs those cycles. Whether
the plan is followed — that each cycle actually assembles, in this order, and
that nothing else does — is dynamics, and a later module owes it. -/
def decrementRows (L : Layout.Data) : List ℕ := List.range L.initial

/-- Membership in the decrement family is exactly `r < initial`. -/
@[simp] theorem mem_decrementRows (L : Layout.Data) (r : ℕ) :
    r ∈ decrementRows L ↔ r < L.initial := by
  simp [decrementRows]

/-- The plan contains exactly `initial` decrement-cycle indices. A statement
about the generated index family, not about what the assembly does. -/
@[simp] theorem length_decrementRows (L : Layout.Data) :
    (decrementRows L).length = L.initial := by
  simp [decrementRows]

/-- **No decrement cycle is generated at the zero row.** The family-level form
of the chronology gap; the arithmetic form is `Data.subtractOne_rowWord_last`. -/
theorem initial_not_mem_decrementRows (L : Layout.Data) :
    L.initial ∉ decrementRows L := by
  simp

/-- **A generic placed geometry view of counter row `r`**: the ordinary row
cycle with the bit functions this layout's arithmetic supplies rather than
arbitrary ones.

It is a *view*, not a claim about which cycles the construction actually runs.
In particular it uses the **complete** ordinary end-of-word route, so it is the
right object only for an ordinary positive-result row, `r + 1 < initial`. The
final row `r + 1 = initial` does not run a complete ordinary route; its geometry
is `zeroBranch` below. -/
def placedCounterCycle (L : Layout.Data) (r : ℕ) :
    List (Tile.Geometry.Position 3) :=
  placedCycle L r (counterRowIn L.width L.initial r)
    (counterRowOut L.width L.initial r)

/-- A placed counter cycle has the generic placed-cycle length. -/
@[simp] theorem length_placedCounterCycle (L : Layout.Data) (r : ℕ) :
    (placedCounterCycle L r).length = 30 * L.width + 51 :=
  length_placedCycle L r _ _

/-- Placed counter cycles are self-avoiding. -/
theorem nodup_placedCounterCycle (L : Layout.Data) (r : ℕ) :
    (placedCounterCycle L r).Nodup :=
  nodup_placedCycle L r _ _

/-- Placed counter cycles are grid paths. -/
theorem isChain_placedCounterCycle (L : Layout.Data) (r : ℕ) {n : ℕ}
    (hn : L.width = n + 1) :
    List.IsChain Tile.Geometry.Adjacent (placedCounterCycle L r) :=
  isChain_placedCycle L r _ _ hn

/-- **The row handoff of the counter family**: what row `r` writes is what row
`r + 1` reads. Stated on the placed family's bit functions so that a consumer
does not have to reach back into the arithmetic layer. -/
theorem placedCounterCycle_handoff (L : Layout.Data) (r : ℕ) :
    counterRowOut L.width L.initial r = counterRowIn L.width L.initial (r + 1) :=
  counterRow_handoff L.width L.initial r

/-- **Route order, marker.** The placed route of row `r` carries **that row's**
marker at serialization index `7`. It says nothing about marker `r + 1`, which
lies two planes further in and is not a cell of this route. -/
theorem placedRoute_getElem?_markerCell (L : Layout.Data) (r : ℕ) :
    (placedRoute L r)[7]? = some (frameEmbed L (markerCell L.width r)) := by
  rw [placedRoute, List.getElem?_map,
    List.getElem?_eq_getElem (by rw [length_eowRoute]; omega),
    eowRoute_getElem_markerCell]
  rfl

/-- **Route order, connector.** The placed route of row `r` carries that row's
connector at serialization index `8`, immediately after its marker. -/
theorem placedRoute_getElem?_markerConnector (L : Layout.Data) (r : ℕ) :
    (placedRoute L r)[8]? = some (frameEmbed L (markerConnector L.width r)) := by
  rw [placedRoute, List.getElem?_map,
    List.getElem?_eq_getElem (by rw [length_eowRoute]; omega),
    eowRoute_getElem_markerConnector]
  rfl

/-- The placed marker of row `r` sits at inward depth `2 * r + 1`. -/
theorem frameEmbed_markerCell (L : Layout.Data) (r : ℕ) :
    frameEmbed L (markerCell L.width r) = inwardPoint L.anchor (2 * r + 1) := by
  rw [← markerRailCell_even L.width r, frameEmbed_markerRailCell]

/-- The placed connector of row `r` sits at inward depth `2 * r + 2`. -/
theorem frameEmbed_markerConnector (L : Layout.Data) (r : ℕ) :
    frameEmbed L (markerConnector L.width r) =
      inwardPoint L.anchor (2 * r + 2) := by
  rw [← markerRailCell_odd L.width r, frameEmbed_markerRailCell]

/-- **First inward seam of the suffix**: one inward step from a row's marker is
that row's connector. -/
theorem marker_to_connector (L : Layout.Data) (r : ℕ) :
    Tile.Geometry.Position.translate inward.step
        (frameEmbed L (markerCell L.width r)) =
      frameEmbed L (markerConnector L.width r) := by
  rw [frameEmbed_markerCell, frameEmbed_markerConnector,
    Layout.translate_inward_inwardPoint]

/-- **Entry seam of the suffix**: one inward step from row `r`'s connector is
row `r + 1`'s marker. Applied at `r = initial - 1`, this is how the zero branch
leaves the last real cycle. -/
theorem connector_to_next_marker (L : Layout.Data) (r : ℕ) :
    Tile.Geometry.Position.translate inward.step
        (frameEmbed L (markerConnector L.width r)) =
      frameEmbed L (markerCell L.width (r + 1)) := by
  rw [frameEmbed_markerConnector, frameEmbed_markerCell,
    Layout.translate_inward_inwardPoint]
  congr 1

/-- **The generated zero-result suffix.** Two distinct inward cells — marker
`initial` and connector `initial` — followed by the pre-center stem. It is *not*
an end-of-word route: no decrement sweep is generated at `initial`, and this
family supplies exactly the two cells such a route would otherwise have had to
supply. -/
def zeroSuffix (L : Layout.Data) : List (Tile.Geometry.Position 3) :=
  frameEmbed L (markerCell L.width L.initial) ::
    frameEmbed L (markerConnector L.width L.initial) :: stem L

/-- The suffix is two cells plus the stem. -/
@[simp] theorem length_zeroSuffix (L : Layout.Data) :
    (zeroSuffix L).length = L.spatialPadding + 3 := by
  rw [zeroSuffix]
  simp only [List.length_cons, length_stem]

/-- **Suffix order, first cell**: the zero branch takes marker `initial` first. -/
theorem getElem?_zeroSuffix_zero (L : Layout.Data) :
    (zeroSuffix L)[0]? = some (frameEmbed L (markerCell L.width L.initial)) :=
  rfl

/-- **Suffix order, second cell**: then connector `initial`. -/
theorem getElem?_zeroSuffix_one (L : Layout.Data) :
    (zeroSuffix L)[1]? =
      some (frameEmbed L (markerConnector L.width L.initial)) := rfl

/-- The suffix begins at marker `initial`. -/
theorem head?_zeroSuffix (L : Layout.Data) :
    (zeroSuffix L).head? =
      some (frameEmbed L (markerCell L.width L.initial)) := rfl

/-- The suffix ends at the pre-center tip. -/
theorem getLast?_zeroSuffix (L : Layout.Data) :
    (zeroSuffix L).getLast? = some L.tip := by
  have hlen := length_stem L
  obtain ⟨s0, t, hst⟩ : ∃ s0 t, stem L = s0 :: t := by
    rcases hs : stem L with _ | ⟨s0, t⟩
    · rw [hs] at hlen; simp only [List.length_nil] at hlen; omega
    · exact ⟨s0, t, rfl⟩
  have hlast := getLast?_stem_eq_tip L
  rw [zeroSuffix, hst]
  rw [hst] at hlast
  simpa using hlast

/-- A stem membership is a stem index. -/
theorem exists_stemCell_of_mem (L : Layout.Data)
    {p : Tile.Geometry.Position 3} (hp : p ∈ stem L) : ∃ k, stemCell L k = p := by
  rw [stem, List.mem_map] at hp
  obtain ⟨k, -, hk⟩ := hp
  exact ⟨k, hk⟩

/-- Marker `initial` is not a stem cell: it is two inward steps shallower than
the stem's first cell. -/
theorem frameEmbed_markerCell_initial_ne_stemCell (L : Layout.Data) (k : ℕ) :
    frameEmbed L (markerCell L.width L.initial) ≠ stemCell L k := by
  rw [← markerRailCell_even L.width L.initial]
  exact frameEmbed_markerRailCell_ne_stemCell L (by omega)

/-- Connector `initial` is not a stem cell: it is one inward step shallower than
the stem's first cell. -/
theorem frameEmbed_markerConnector_initial_ne_stemCell (L : Layout.Data) (k : ℕ) :
    frameEmbed L (markerConnector L.width L.initial) ≠ stemCell L k := by
  rw [← markerRailCell_odd L.width L.initial]
  exact frameEmbed_markerRailCell_ne_stemCell L (by omega)

/-- **The suffix's two cells are distinct.** They are one inward step apart, so
"two cells" is a theorem rather than a naming convention. -/
theorem frameEmbed_markerCell_ne_markerConnector (L : Layout.Data) (r : ℕ) :
    frameEmbed L (markerCell L.width r) ≠
      frameEmbed L (markerConnector L.width r) := by
  rw [frameEmbed_markerCell, frameEmbed_markerConnector]
  intro h
  have hd := Layout.inwardPoint_injective L.anchor h
  omega

/-- The suffix places no cell twice. -/
theorem nodup_zeroSuffix (L : Layout.Data) : (zeroSuffix L).Nodup := by
  rw [zeroSuffix]
  refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, nodup_stem L⟩⟩
  · simp only [List.mem_cons]
    rintro (h | h)
    · exact frameEmbed_markerCell_ne_markerConnector L L.initial h
    · obtain ⟨k, hk⟩ := exists_stemCell_of_mem L h
      exact frameEmbed_markerCell_initial_ne_stemCell L k hk.symm
  · intro h
    obtain ⟨k, hk⟩ := exists_stemCell_of_mem L h
    exact frameEmbed_markerConnector_initial_ne_stemCell L k hk.symm

/-- **The suffix is one oriented inward path**: marker, connector, then the
stem, each step one `Layout.inward` edge. -/
theorem isChain_zeroSuffix (L : Layout.Data) :
    List.IsChain Tile.Geometry.Adjacent (zeroSuffix L) := by
  have hhead := head?_stem L
  obtain ⟨t, hst⟩ : ∃ t, stem L = stemCell L 0 :: t := by
    rcases hs : stem L with _ | ⟨s0, t⟩
    · rw [hs] at hhead; simp at hhead
    · rw [hs] at hhead
      simp only [List.head?_cons, Option.some.injEq] at hhead
      exact ⟨t, by rw [hhead]⟩
  have hchain : List.IsChain Tile.Geometry.Adjacent (stemCell L 0 :: t) := by
    rw [← hst]; exact isChain_stem L
  rw [zeroSuffix, hst]
  exact List.IsChain.cons_cons ⟨inward, (marker_to_connector L L.initial).symm⟩
    (List.IsChain.cons_cons ⟨inward, (connector_to_stemCell_zero L).symm⟩ hchain)

/-- Every cell of the suffix stays strictly before the center. -/
theorem zeroSuffix_ne_center (L : Layout.Data) {p : Tile.Geometry.Position 3}
    (hp : p ∈ zeroSuffix L) : p ≠ L.center := by
  rw [zeroSuffix, List.mem_cons, List.mem_cons] at hp
  rcases hp with rfl | rfl | hp
  · rw [← markerRailCell_even L.width L.initial]
    exact frameEmbed_markerRailCell_ne_center L (by omega)
  · rw [← markerRailCell_odd L.width L.initial]
    exact frameEmbed_markerRailCell_ne_center L (by omega)
  · obtain ⟨k, rfl⟩ := exists_stemCell_of_mem L hp
    rw [stem, List.mem_map] at hp
    obtain ⟨j, hj, hjk⟩ := hp
    rw [List.mem_range] at hj
    rw [← hjk]
    exact stemCell_ne_center L hj

/-- **The ordinary, positive-result row indices**: those whose decrement leaves
a nonzero word, i.e. `r + 1 < initial`. These are the plan indices carrying a
complete ordinary end-of-word route.

Syntactic, like `decrementRows`: it partitions the generated plan, and asserts
nothing about execution. -/
def ordinaryRows (L : Layout.Data) : List ℕ := List.range (L.initial - 1)

/-- Membership in the ordinary family is exactly `r + 1 < initial`. -/
@[simp] theorem mem_ordinaryRows (L : Layout.Data) (r : ℕ) :
    r ∈ ordinaryRows L ↔ r + 1 < L.initial := by
  simp only [ordinaryRows, List.mem_range]
  omega

/-- **The index split.** A decrement row is either an ordinary positive-result
row, `r + 1 < initial`, or the single final zero-result row, `r + 1 = initial`.
The two regimes generate different geometry, so the split is stated rather than
left implicit. -/
theorem decrementRows_split (L : Layout.Data) (r : ℕ) :
    r ∈ decrementRows L ↔
      (r ∈ ordinaryRows L ∨ (1 ≤ L.initial ∧ r = L.initial - 1)) := by
  simp only [mem_decrementRows, mem_ordinaryRows]
  omega

/-- Route index `7` is the row's marker. -/
theorem routeCell_seven (width r : ℕ) :
    routeCell width r 7 = markerCell width r := by
  rw [routeCell, List.getD_eq_getElem _ _ (by simp),
    eowRoute_getElem_markerCell]

/-- Route index `8` is the row's connector. -/
theorem routeCell_eight (width r : ℕ) :
    routeCell width r 8 = markerConnector width r := by
  rw [routeCell, List.getD_eq_getElem _ _ (by simp),
    eowRoute_getElem_markerConnector]

/-- **The placed route prefix through the connector**: serialization indices
`0 … 8` of row `r`'s end-of-word route. This is as far as the final row's route
runs; the ordinary route continues past it, the zero branch does not.

**Endpoint-bearing view.** Index `0` is the exit of the last ordinary column,
which the row body has *already* placed — see `getElem?_zeroBranch_zero`. A
physical concatenation therefore consumes the tail of this list, exactly as
`EowComposition.rowCycle` consumes `eowRoute.tail`; appending the prefix itself
would place that exit cell twice. -/
def routePrefix (L : Layout.Data) (r : ℕ) : List (Tile.Geometry.Position 3) :=
  ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List ℕ).map
    (fun j => frameEmbed L (routeCell L.width r j))

/-- The prefix is exactly nine cells. -/
@[simp] theorem length_routePrefix (L : Layout.Data) (r : ℕ) :
    (routePrefix L r).length = 9 := by
  simp [routePrefix]

/-- Every serialization index of the prefix is a legal route index; the route is
far longer than nine cells for any admissible width. -/
theorem route_index_lt (L : Layout.Data) {i : ℕ} (h : i < 9) :
    i < 4 * L.width + 52 := by
  have := L.one_le_width
  omega

/-- The prefix carries the row's marker at index `7`. -/
theorem getElem?_routePrefix_seven (L : Layout.Data) (r : ℕ) :
    (routePrefix L r)[7]? = some (frameEmbed L (markerCell L.width r)) := by
  simp [routePrefix, routeCell_seven]

/-- The prefix carries the row's connector at index `8`, its last cell. -/
theorem getElem?_routePrefix_eight (L : Layout.Data) (r : ℕ) :
    (routePrefix L r)[8]? = some (frameEmbed L (markerConnector L.width r)) := by
  simp [routePrefix, routeCell_eight]

/-- The prefix is a grid path: consecutive route indices are consecutive cells,
by the accepted whole-route ledger. -/
theorem isChain_routePrefix (L : Layout.Data) (r : ℕ) :
    List.IsChain Tile.Geometry.Adjacent (routePrefix L r) := by
  rw [routePrefix, List.isChain_map]
  repeat' apply List.IsChain.cons_cons
  all_goals first
    | exact List.IsChain.singleton _
    | exact (frameEmbed_adjacent_iff L _ _).mpr
        ((routeCell_contact_iff L.one_le_width (route_index_lt L (by omega))
          (route_index_lt L (by omega)) (by omega)).mpr (Or.inl rfl))

/-- **The zero-result branch of the final cycle.** The final decrementing row's
route runs only as far as its own connector; from there the zero branch takes
marker `initial`, connector `initial` and the stem. It is *not* the ordinary
route, and no ordinary route is generated at `initial`.

Like `routePrefix` it is **endpoint-bearing**: its index `0` is the row body's
last cell, so a physical plan concatenates `(zeroBranch L r).tail`. -/
def zeroBranch (L : Layout.Data) (r : ℕ) : List (Tile.Geometry.Position 3) :=
  routePrefix L r ++ zeroSuffix L

/-- The branch is the nine-cell prefix followed by the suffix. -/
@[simp] theorem length_zeroBranch (L : Layout.Data) (r : ℕ) :
    (zeroBranch L r).length = L.spatialPadding + 12 := by
  rw [zeroBranch, List.length_append, length_routePrefix, length_zeroSuffix]
  omega

/-- Branch order: the final row's own marker, at index `7`. -/
theorem getElem?_zeroBranch_seven (L : Layout.Data) (r : ℕ) :
    (zeroBranch L r)[7]? = some (frameEmbed L (markerCell L.width r)) := by
  rw [zeroBranch]
  simp [routePrefix, routeCell_seven]

/-- Branch order: the final row's own connector, at index `8`. -/
theorem getElem?_zeroBranch_eight (L : Layout.Data) (r : ℕ) :
    (zeroBranch L r)[8]? = some (frameEmbed L (markerConnector L.width r)) := by
  rw [zeroBranch]
  simp [routePrefix, routeCell_eight]

/-- Branch order: marker `initial`, at index `9`, the first cell of the zero
suffix. -/
theorem getElem?_zeroBranch_nine (L : Layout.Data) (r : ℕ) :
    (zeroBranch L r)[9]? =
      some (frameEmbed L (markerCell L.width L.initial)) := by
  rw [zeroBranch]
  simp [routePrefix, zeroSuffix]

/-- Branch order: connector `initial`, at index `10`. -/
theorem getElem?_zeroBranch_ten (L : Layout.Data) (r : ℕ) :
    (zeroBranch L r)[10]? =
      some (frameEmbed L (markerConnector L.width L.initial)) := by
  rw [zeroBranch]
  simp [routePrefix, zeroSuffix]

/-- **The branch is one grid path**, provided it is taken at the final row: the
junction from the prefix's last cell to the suffix's first cell is the inward
seam `connector r → marker (r + 1)`. -/
theorem isChain_zeroBranch (L : Layout.Data) {r : ℕ} (hr : r + 1 = L.initial) :
    List.IsChain Tile.Geometry.Adjacent (zeroBranch L r) := by
  refine (isChain_routePrefix L r).append (isChain_zeroSuffix L) ?_
  intro x hx y hy
  rw [routePrefix, List.getLast?_map] at hx
  rw [head?_zeroSuffix] at hy
  simp only [Option.mem_def, Option.some.injEq] at hx hy
  subst hy
  have hlast : ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List ℕ).getLast? = some 8 := rfl
  rw [hlast] at hx
  simp only [Option.map_some, Option.some.injEq] at hx
  subst hx
  rw [routeCell_eight, ← hr]
  exact ⟨inward, (connector_to_next_marker L r).symm⟩

/-- The branch ends at the pre-center tip. -/
theorem getLast?_zeroBranch (L : Layout.Data) (r : ℕ) :
    (zeroBranch L r).getLast? = some L.tip := by
  rw [zeroBranch, List.getLast?_append, getLast?_zeroSuffix]
  rfl

/-- **Frame depth of a placed local cell.** The embedding shifts the inward
coordinate by the anchor's own, so the frame depth of a placed cell is exactly
the negation of its local plane. Every depth statement about placed local cells
routes through this one equation. -/
theorem inwardDepth_frameEmbed (L : Layout.Data) (p : Tile.Geometry.Position 3) :
    inwardDepth L.anchor (frameEmbed L p) = -(p 1) := by
  simp only [Layout.inwardDepth, frameEmbed, frameShift, localFrameBase,
    Tile.Geometry.Position.translate_apply, Pi.sub_apply, Layout.pt_one]
  omega

/-- Route cells at legal indices really are cells of the route. -/
theorem routeCell_mem_eowRoute (L : Layout.Data) (r : ℕ) {j : ℕ}
    (hj : j < 4 * L.width + 52) : routeCell L.width r j ∈ eowRoute L.width r :=
  (mem_eowRoute_iff L.width r _).mpr ⟨j, hj, rfl⟩

/-- **Route indices are injective on the legal range**, transported from the
accepted `EowContact.nodup_eowRoute`. -/
theorem routeCell_inj (L : Layout.Data) (r : ℕ) {i j : ℕ}
    (hi : i < 4 * L.width + 52) (hj : j < 4 * L.width + 52)
    (h : routeCell L.width r i = routeCell L.width r j) : i = j := by
  have hnd := nodup_eowRoute L.width r L.one_le_width
  have hli : i < (eowRoute L.width r).length := by rw [length_eowRoute]; omega
  have hlj : j < (eowRoute L.width r).length := by rw [length_eowRoute]; omega
  rw [routeCell, List.getD_eq_getElem _ _ hli, routeCell,
    List.getD_eq_getElem _ _ hlj] at h
  exact (List.Nodup.getElem_inj_iff hnd).mp h

/-- **The prefix places no cell twice**, by the accepted route `Nodup` and the
injectivity of the embedding. `IsChain` says nothing about repetition, so this
is proved rather than inferred from `isChain_routePrefix`. -/
theorem nodup_routePrefix (L : Layout.Data) (r : ℕ) :
    (routePrefix L r).Nodup := by
  rw [routePrefix]
  refine List.Nodup.map_on ?_ (by simp)
  intro x hx y hy hxy
  have hx9 : x < 9 := by simp at hx; omega
  have hy9 : y < 9 := by simp at hy; omega
  exact routeCell_inj L r (route_index_lt L hx9) (route_index_lt L hy9)
    (frameEmbed_injective L hxy)

/-- **Depth bound for the prefix at the final row.** Every cell of route
`initial - 1` lies at frame depth at most `2 * initial`: the route occupies the
planes `sweepPlane r - 2 … sweepPlane r + 1`, and at `r + 1 = initial` the
deepest of those is `2 * initial`. -/
theorem routePrefix_depth_le (L : Layout.Data) {r : ℕ} (hr : r + 1 = L.initial)
    {p : Tile.Geometry.Position 3} (hp : p ∈ routePrefix L r) :
    inwardDepth L.anchor p ≤ 2 * (L.initial : ℤ) := by
  rw [routePrefix, List.mem_map] at hp
  obtain ⟨j, hj, rfl⟩ := hp
  have hj9 : j < 9 := by simp at hj; omega
  have hmem := routeCell_mem_eowRoute L r (route_index_lt L hj9)
  have hy := (eowRoute_y_bounds hmem).1
  have hrz : (r : ℤ) + 1 = (L.initial : ℤ) := by exact_mod_cast hr
  rw [inwardDepth_frameEmbed]
  simp only [sweepPlane] at hy
  omega

/-- **Depth bound for the suffix.** Every cell of the zero-result suffix lies at
frame depth at least `2 * initial + 1`: marker `initial` sits at exactly that
depth, its connector one deeper, and the stem deeper still. -/
theorem zeroSuffix_depth_ge (L : Layout.Data) {p : Tile.Geometry.Position 3}
    (hp : p ∈ zeroSuffix L) :
    2 * (L.initial : ℤ) + 1 ≤ inwardDepth L.anchor p := by
  rw [zeroSuffix, List.mem_cons, List.mem_cons] at hp
  rcases hp with rfl | rfl | hp
  · rw [frameEmbed_markerCell, Layout.inwardDepth_inwardPoint]
    push_cast
    omega
  · rw [frameEmbed_markerConnector, Layout.inwardDepth_inwardPoint]
    push_cast
    omega
  · obtain ⟨k, rfl⟩ := exists_stemCell_of_mem L hp
    rw [stemCell, Layout.inwardDepth_inwardPoint]
    have hbd : bodyDepth L.initial = 1 + 2 * (L.initial + 1) := rfl
    push_cast [hbd]
    omega

/-- **The prefix and the suffix are disjoint**, at the final row, by the two
depth bounds: the prefix stops at depth `2 * initial` and the suffix starts at
`2 * initial + 1`. -/
theorem routePrefix_disjoint_zeroSuffix (L : Layout.Data) {r : ℕ}
    (hr : r + 1 = L.initial) :
    (routePrefix L r).Disjoint (zeroSuffix L) := by
  intro p hp hq
  have h1 := routePrefix_depth_le L hr hp
  have h2 := zeroSuffix_depth_ge L hq
  omega

/-- **The branch places no cell twice**, at the final row. Both halves are
`Nodup` and they are separated by frame depth. -/
theorem nodup_zeroBranch (L : Layout.Data) {r : ℕ} (hr : r + 1 = L.initial) :
    (zeroBranch L r).Nodup := by
  rw [zeroBranch, List.nodup_append]
  refine ⟨nodup_routePrefix L r, nodup_zeroSuffix L, ?_⟩
  intro a ha b hb hab
  exact routePrefix_disjoint_zeroSuffix L hr ha (by rw [hab]; exact hb)

/-- Route index `0` is the exit of the last ordinary column — the cell the row
body has already placed. -/
theorem routeCell_zero (n r : ℕ) (bI bO : Bool) :
    routeCell (n + 1) r 0 = columnCell n r bI bO 25 := by
  have h := head?_eowRoute r n bI bO
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp)] at h
  rw [routeCell, List.getD_eq_getElem _ _ (by simp)]
  exact Option.some.inj h

/-- **The branch launches from a cell the body already placed.** Index `0` of
the branch is the last cell of the placed row, so a physical concatenation must
consume `zeroBranch.tail`; appending the branch itself would place that exit
cell twice. This is the same endpoint convention `rowCycle` uses for the
ordinary route. -/
theorem getElem?_zeroBranch_zero (L : Layout.Data) (r : ℕ) (bIn bOut : ℕ → Bool)
    {n : ℕ} (hn : L.width = n + 1) :
    (zeroBranch L r)[0]? = (placedRow L r bIn bOut).getLast? := by
  rw [getLast?_placedRow L r bIn bOut hn, zeroBranch]
  simp only [routePrefix, List.cons_append, List.map_cons, List.getElem?_cons_zero,
    Option.some.injEq]
  rw [hn, routeCell_zero n r (bIn n) (bOut n)]

/-- **The chronology, at theorem level.** Marker and connector indices range
over `r ≤ initial`; the generated decrement family is indexed exactly by
`r < initial` and omits `initial`; and the arithmetic agrees, with a decrement
successor exactly below `initial` and none at `initial`. -/
theorem chronology (L : Layout.Data) (r : ℕ) :
    (markerCell L.width r ∈ markerRail L.width L.initial ↔ r ≤ L.initial) ∧
      (markerConnector L.width r ∈ markerRail L.width L.initial ↔
        r ≤ L.initial) ∧
      (r ∈ decrementRows L ↔ r < L.initial) ∧
      L.initial ∉ decrementRows L ∧
      (r < L.initial →
        Binary.subtractOne (Binary.rowWord L.width L.initial r) =
          some (Binary.rowWord L.width L.initial (r + 1))) ∧
      Binary.subtractOne (Binary.rowWord L.width L.initial L.initial) = none :=
  ⟨markerCell_mem_markerRail L.width L.initial r,
    markerConnector_mem_markerRail L.width L.initial r,
    mem_decrementRows L r, initial_not_mem_decrementRows L,
    fun hr => L.subtractOne_rowWord hr, L.subtractOne_rowWord_last⟩

/-- **The tail of a positive-initial run**, read off the generated objects.

The last decrement row is `initial - 1`. It belongs to the decrement family,
`initial` does not, and it is **not** an ordinary positive-result row — so it
does not run a complete ordinary end-of-word route. Its geometry is
`zeroBranch`: serialization indices `7` and `8` are its own marker and
connector, one inward step from that connector enters the suffix at marker
`initial` (index `9`), then connector `initial` (index `10`), then the stem,
ending at the tip. The branch is self-avoiding and a grid path. No end-of-word
route at `initial` is invoked, because none is generated.

Index `0` of the branch is the row body's last cell, so a physical plan
concatenates the branch's tail; see `getElem?_zeroBranch_zero`. -/
theorem last_decrement_suffix (L : Layout.Data) (hpos : 1 ≤ L.initial) :
    (L.initial - 1 ∈ decrementRows L) ∧ (L.initial - 1) + 1 = L.initial ∧
      L.initial - 1 ∉ ordinaryRows L ∧ L.initial ∉ decrementRows L ∧
      (zeroBranch L (L.initial - 1))[7]? =
        some (frameEmbed L (markerCell L.width (L.initial - 1))) ∧
      (zeroBranch L (L.initial - 1))[8]? =
        some (frameEmbed L (markerConnector L.width (L.initial - 1))) ∧
      Tile.Geometry.Position.translate inward.step
          (frameEmbed L (markerConnector L.width (L.initial - 1))) =
        frameEmbed L (markerCell L.width L.initial) ∧
      (zeroBranch L (L.initial - 1))[9]? =
        some (frameEmbed L (markerCell L.width L.initial)) ∧
      (zeroBranch L (L.initial - 1))[10]? =
        some (frameEmbed L (markerConnector L.width L.initial)) ∧
      Tile.Geometry.Position.translate inward.step
          (frameEmbed L (markerConnector L.width L.initial)) = stemCell L 0 ∧
      (zeroBranch L (L.initial - 1)).getLast? = some L.tip ∧
      (zeroBranch L (L.initial - 1)).Nodup ∧
      List.IsChain Tile.Geometry.Adjacent (zeroBranch L (L.initial - 1)) := by
  have hidx : L.initial - 1 + 1 = L.initial := by omega
  refine ⟨by simp; omega, hidx, by simp; omega,
    initial_not_mem_decrementRows L,
    getElem?_zeroBranch_seven L (L.initial - 1),
    getElem?_zeroBranch_eight L (L.initial - 1), ?_,
    getElem?_zeroBranch_nine L (L.initial - 1),
    getElem?_zeroBranch_ten L (L.initial - 1),
    connector_to_stemCell_zero L,
    getLast?_zeroBranch L (L.initial - 1),
    nodup_zeroBranch L hidx, isChain_zeroBranch L hidx⟩
  rw [connector_to_next_marker L (L.initial - 1), hidx]

/-- **The zero-initial case.** When the counter starts at zero the generated
decrement family is **empty**: no cycle is invented in order to have something
to serialize. What remains is the same zero-result suffix, now taken directly:
marker `0`, connector `0`, then the stem, with the marker rail consisting of
exactly those two cells.

How the branch is reached in that case — a read-only prescan of the initial word
with no decrement sweep behind it — is dynamics and is **not** asserted here. -/
theorem zero_initial_suffix (L : Layout.Data) (hzero : L.initial = 0) :
    decrementRows L = [] ∧
      (zeroSuffix L)[0]? = some (frameEmbed L (markerCell L.width 0)) ∧
      (zeroSuffix L)[1]? = some (frameEmbed L (markerConnector L.width 0)) ∧
      markerRail L.width L.initial =
        [markerCell L.width 0, markerConnector L.width 0] ∧
      Tile.Geometry.Position.translate inward.step
          (frameEmbed L (markerConnector L.width 0)) = stemCell L 0 := by
  have h0 := getElem?_zeroSuffix_zero L
  have h1 := getElem?_zeroSuffix_one L
  rw [hzero] at h0 h1
  refine ⟨by rw [decrementRows, hzero]; rfl, h0, h1, ?_, ?_⟩
  · have hm : markerRailCell L.width 0 = markerCell L.width 0 := by
      simpa using markerRailCell_even L.width 0
    have hc : markerRailCell L.width 1 = markerConnector L.width 0 := by
      simpa using markerRailCell_odd L.width 0
    rw [markerRail, hzero]
    simp [List.range_succ, hm, hc]
  · have hseam := connector_to_stemCell_zero L
    rw [hzero] at hseam
    exact hseam

/-! ## 7. The geometry half of the one-short spatial-padding control

The control asks what happens if the stem is built one step short. Under
`2 ≤ L.spatialPadding` there is room to name the malformed tip and its inward
mate, and the geometry is decisive on one point: the malformed tip is at L1
distance exactly two from the center, hence is not adjacent to it, while its
inward mate is the good tip and is one step from the center.

**This is not the whole control.** See the residual stated at the end of the
section. -/

/-- The L1 distance between two points at given inward depths from a common
anchor is the difference of those depths. -/
theorem manhattanDist_inwardPoint (a : Tile.Geometry.Position 3) (m n : ℕ) :
    Tile.Geometry.manhattanDist (inwardPoint a m) (inwardPoint a n) =
      ((m : ℤ) - (n : ℤ)).natAbs := by
  simp only [Tile.Geometry.manhattanDist, Fin.sum_univ_three, inwardPoint,
    Tile.Geometry.Position.translate_apply, Layout.pt_zero, Layout.pt_one,
    Layout.pt_two]
  omega

/-- **The malformed tip** of a stem built one inward step short: it stops at
depth `span - 2` instead of `span - 1`. Named under the control hypothesis so
that the depth arithmetic is available. -/
def malformedTip (L : Layout.Data) : Tile.Geometry.Position 3 :=
  inwardPoint L.anchor (L.span - 2)

/-- **The inward mate of the malformed tip**, one further inward step, at depth
`span - 1`. -/
def malformedTipMate (L : Layout.Data) : Tile.Geometry.Position 3 :=
  inwardPoint L.anchor (L.span - 1)

/-- Under the control hypothesis the span is at least two, so the two depths
above are the intended ones and not truncated subtractions. -/
theorem two_le_span (L : Layout.Data) (hpad : 2 ≤ L.spatialPadding) :
    2 ≤ L.span := by
  have hsum := L.bodyDepth_add_spatialPadding
  have hspan := L.one_le_span
  omega

/-- The mate really is one inward step from the malformed tip. -/
theorem translate_inward_malformedTip (L : Layout.Data)
    (hpad : 2 ≤ L.spatialPadding) :
    Tile.Geometry.Position.translate inward.step (malformedTip L) =
      malformedTipMate L := by
  have h2 := two_le_span L hpad
  rw [malformedTip, malformedTipMate, Layout.translate_inward_inwardPoint]
  congr 1
  omega

/-- **The malformed tip is exactly two away from the center**, in the L1 metric
the paper uses for grid edges. -/
theorem manhattanDist_malformedTip_center (L : Layout.Data)
    (hpad : 2 ≤ L.spatialPadding) :
    Tile.Geometry.manhattanDist (malformedTip L) L.center = 2 := by
  have h2 := two_le_span L hpad
  simp only [malformedTip, Layout.Data.center, manhattanDist_inwardPoint]
  omega

/-- **The malformed tip is not adjacent to the center.** This is the geometric
content of the one-short control: a stem that stops one step early does not
merely place a wrong tile next to the center, it fails to reach the center's
neighbourhood at all. -/
theorem malformedTip_not_adjacent_center (L : Layout.Data)
    (hpad : 2 ≤ L.spatialPadding) :
    ¬ Tile.Geometry.Adjacent (malformedTip L) L.center := by
  intro hadj
  have h := Tile.Geometry.Adjacent.manhattanDist_eq_one hadj
  rw [manhattanDist_malformedTip_center L hpad] at h
  omega

/-- **The inward mate is exactly the good tip.** The one-short stem is short by
precisely one cell, and that cell is the tip the correct construction places. -/
theorem malformedTipMate_eq_tip (L : Layout.Data) :
    malformedTipMate L = L.tip := by
  rw [malformedTipMate, L.tip_eq_inwardPoint]

/-- **The good tip is one step from the center**, with the step named. -/
theorem translate_inward_malformedTipMate (L : Layout.Data) :
    Tile.Geometry.Position.translate inward.step (malformedTipMate L) =
      L.center := by
  rw [malformedTipMate_eq_tip]
  exact L.translate_inward_tip

/-- **The good tip is adjacent to the center**, the undirected corollary. -/
theorem malformedTipMate_adjacent_center (L : Layout.Data) :
    Tile.Geometry.Adjacent (malformedTipMate L) L.center :=
  ⟨inward, (translate_inward_malformedTipMate L).symm⟩

/-! ### Residual: what the one-short control still needs

The section above is the **geometry half only**, and the negative control is
*not* complete. Nothing here says which tile attaches at the malformed tip, and
in particular this module deliberately makes **no** claim that the misplaced
claim cell is nonadjacent to anything — only that the malformed tip itself is
two away from the center.

A later fixed-inventory module still owes, over the fixed tile set:

* that the same claim tile attaches at the malformed tip;
* that attaching there consumes its only positive input;
* that no repair is possible afterwards — no alternative attachment order or
  later tile recovers the center.

Until those three are proved, the one-short argument is a geometric observation,
not a negative control, and this module does not assert otherwise. -/

end Frame
end CounterProbe
end Gadgets
end Tile
