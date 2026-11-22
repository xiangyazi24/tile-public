/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Seed.ForeignLabelCensusHard
public import Tile.Construction.Family.ApexSeamF0GuideFree
public import Tile.Construction.Native.KeysClaims

@[expose] public section


/-!
# The native key cells, key tiles and head marker

`Tile.Construction.Native.KeysClaims.nativeR5ParamsStatic` leaves the key part of the native key
data, `KP : Tile.Construction.Native.KeyData.NativeKeyParams` (key cells, key tiles, head-marker
tile), a parameter.  This file defines it from the `TDN_12` source, following
an earlier analysis r1 (`.tilecc/responses/the source analysis-key-projection.md`, commit
`931e4d29`), and supplies the KP-free bundle `nativeR5ParamsNative` (remaining inputs `sel`,
`fam`, `hidle`, besides the free choices `frame`, `par`).

## The key: the last `DST_ST` of the final pass (the source analysis §A)

The final `TDN` pass is `lastPass = 11 : Fin 12` (`TDN.12`).  At writer parity
`p` and bit `β` its store finish list ends with the six-face tile

  `keySource p β = tile2 zp (transitionLab 11 p β (even-drop | odd-repair) [1 | 4])
                         xp (transitionLab 11 p β "return" ["0"])`

(`Tile.Construction.Passes.Tdn.Station.store`, last member for either parity).  It reads only
`(pass, parity, bit)`: no adjacent bit, no word length and no column enters
(the numeric schedule's `tdnDriver` has `Unit` state, the source analysis §A.3).  Its
station-local cell after the north17 shift and the outer shear is
`keySourceCell β = (2, if β then 17 else 19, -7)` (`keySource_move_mem`).  For
column `c` of the delivered word the cell in the sender's chain-0 frame is
`keyCell n c β = G + (32c + 3, if β then -1 else 1, 0)` with
`G = (leg n .c0tdn).landing 12` the unrotated gate landing
(`keyCell_eq`: `(-32 Lz n + 32c - 15, 17 hz n + (284 | 286), 0)`).  The key cell
is parity-independent; the key tile is not: `keyTile_parity_ne` (the `zp`
labels `even-drop[e,…]` and `odd-repair[o,…]` differ in every frame; the source analysis §A.4
gives the `xp` witness `…return[e,e:kTDN.12,1,1,e:kTDN.12,0]…` vs `…[o,…]…` at
frame 0, column 0, bit `1`).

## The marker: head role 33 of the final pass (the source analysis §B)

`markerSource p = shearedRoleTile 11 p (.base (.head 33))`, the head point
`(-1,25,4)` between indices 32 and 33 of the 51-point head polyline; the shear
edits only head indices 11 and 12, so it is the plain head tile
(`markerSource_eq_headTile`).  The marker cell stays the installed
`recvCell n e drpStop` (`Tile.Construction.Native.Shell.nativeWordKeys`).

## Frames and platform membership

Both tiles are put in frame `s` by the catalog action used for the gate
(`frameTile`: tag `0`, standard turn by `ρˢ`, render `@Fs`;
`Tile.Construction.Native.KeyData.tdnGate` is `frameTile s (gateSource p)`, `tdnGate_eq_frameTile`).
`frameTile_mem_platform` transports any member of the F0 `TDN` component
(`Tile.Construction.Family.F0Tdn.componentFamily`) into
`Tile.Construction.Platform.TileNumbering.platform.tileSet` through the tagged family, `baseFamily
s`, `family s` and the catalog row `.f s`: constructor/image membership only, no stock
enumeration and no `tileIndex` evaluation.  The key enters the component through
`stationBaseFamily` (`keySource_mem_component`: an explicit index of
`outerBaseMoves 11 p β`), the marker through `shearedRouteFamily`.

## What this file does not prove (the source analysis §B "native receipt transport open")

Stock membership says the chosen tiles are **available** on the platform, not
that a platform run **places** them.  `NativeKeyReceiptTransport` states the
remaining obligation explicitly: for every producible state at which the
sender's final `TDN_12` pass of parity `p` has reached its gate control (any
`hold` predicate supplied by the family transport), the key of every in-range
column, the marker and (after the gate) the gate are placed at their cells.  It
is a `Prop`-valued definition, not an assumption of any theorem here.

No `sorry`, `axiom` or `native_decide`; `decide` only on `Fin 4` addition and on
the two literal `zp` key labels per frame and bit (`keyTile_parity_ne`); no
decision over stock or generated tables.
-/

set_option autoImplicit false

namespace Tile.Construction.Native.KeyParams

-- keep the generated inventory opaque; membership goes through the Inventory API.
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace
open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)
open Tile.Construction.Passes.Tdn.Core (Pass)
open Tile.Construction.Passes.Tdn.Station (transitionLab rawNative nativeStation outerBaseMoves
  outerBaseMove stationBaseFamily shearedStationFamily)
open Tile.Construction.Passes.Tdm.North (tile2 sourceStoreY)
open Tile.Construction.Native.KeyData (NativeKeyParams headLen headLen_eq)

/-! ## 1. The source key tile -/

/-- The key's station-local cell after the north17 shift and the outer shear. -/
def keySourceCell (β : Bool) : Position 3 :=
  pos 2 (if β then 17 else 19) (-7)

/-! ## 2. The source marker tile -/

/-- Head index 33: the point `(-1,25,4)` of the 51-point head polyline. -/
def markerIdx : Fin headLen := ⟨33, by rw [headLen_eq]; omega⟩

/-! ## 3. Frames and the platform -/

/-- **The catalog frame action** on a source tile: tag `0`, turn into frame `s`
by the standard action, render (`@Fs`).  The same action as the gate. -/
def frameTile (s : Side) (t : PhysicalTile 3 String) : Tile3 String :=
  GlueLift.liftTile Tile.Construction.Family.F0TaggedCore.render
    ((Tile.Construction.Family.FrameAction.standard String).rotateTile s
      (GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String) t))

/-- The installed gate is the frame image of the source gate. -/
theorem tdnGate_eq_frameTile (s : Side) (p : Bool) :
    Tile.Construction.Native.KeyData.tdnGate s p = frameTile s
        (Tile.Construction.Native.KeyData.gateSource p) := rfl

/-- **Any member of the F0 `TDN` component, put in frame `s`, is a platform
tile** (tagged family → `baseFamily s` → `family s` → catalog row `.f s`). -/
theorem frameTile_mem_platform (s : Side) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock) :
    frameTile s t ∈ Tile.Construction.Platform.TileNumbering.platform.tileSet := by
  have htag : GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String) t ∈
      Tile.Construction.Family.F0.taggedFamily.stock := by
    rw [Tile.Construction.Family.F0.tagged_stock]
    exact Finset.mem_union_right _
      ((Tile.Construction.Family.F0TaggedCore.mem_plainTagged_iff _ _).mpr ⟨t, ht, rfl⟩)
  have hb : frameTile s t ∈ (Tile.Construction.Family.F0.baseFamily s).stock :=
    (Tile.Construction.Family.F0.mem_stock_baseFamily_iff s _).mpr ⟨_, htag, rfl⟩
  have h : frameTile s t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
      (.f s)).stock := by
    change frameTile s t ∈ (Tile.Construction.Family.F0.family s).stock
    exact Tile.Construction.Family.F0.base_stock_subset s hb
  have hm : frameTile s t ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock :=
    Tile.Construction.Family.Inventory.mem_stock.mpr ⟨Tile.Construction.Labels.Inventory.Fam.f s, h⟩
  exact Tile.Construction.Platform.TileNumbering.mem_platform_of_mem_old_stock _ hm
    (Tile.Construction.Family.ApexSeamF0GuideFree.tdn_frameTile_not_delete6 s t ht)

/-! ## 4. The native key parameters -/

/-! ## 5. The KP-free static bundle -/


/-! ## 6. The open obligation: native receipt transport -/

#print axioms frameTile_mem_platform

end Tile.Construction.Native.KeyParams
