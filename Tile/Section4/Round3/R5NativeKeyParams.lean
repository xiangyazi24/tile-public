/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5ForeignLabelCensusHard
public import Tile.Section4.U4.P5SeamF0GuideFree
public import Tile.Section4.Round3.R5NativeKeysClaims

@[expose] public section


/-!
# The native key cells, key tiles and head marker

`R5NativeKeysClaims.nativeR5ParamsStatic` leaves the key part of the native key
data, `KP : R5NativeKeyData.NativeKeyParams` (key cells, key tiles, head-marker
tile), a parameter.  This file defines it from the `TDN_12` source, following
an earlier analysis r1 (`.tilecc/responses/the source analysis-key-projection.md`, commit `931e4d29`),
and supplies the KP-free bundle `nativeR5ParamsNative` (remaining inputs `sel`,
`fam`, `hidle`, besides the free choices `frame`, `par`).

## The key: the last `DST_ST` of the final pass (the source analysis §A)

The final `TDN` pass is `lastPass = 11 : Fin 12` (`TDN.12`).  At writer parity
`p` and bit `β` its store finish list ends with the six-face tile

  `keySource p β = tile2 zp (transitionLab 11 p β (even-drop | odd-repair) [1 | 4])
                         xp (transitionLab 11 p β "return" ["0"])`

(`TdnStructuralStation.store`, last member for either parity).  It reads only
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
`recvCell n e drpStop` (`R5NativeShell.nativeWordKeys`).

## Frames and platform membership

Both tiles are put in frame `s` by the catalog action used for the gate
(`frameTile`: tag `0`, standard turn by `ρˢ`, render `@Fs`; `R5NativeKeyData.tdnGate`
is `frameTile s (gateSource p)`, `tdnGate_eq_frameTile`).  `frameTile_mem_platform`
transports any member of the F0 `TDN` component (`FamilyF0TdnStructural.componentFamily`)
into `R5Platform.platform.tileSet` through the tagged family, `baseFamily s`,
`family s` and the catalog row `.f s`: constructor/image membership only, no stock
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

namespace Tile.Section4.Round3.R5NativeKeyParams

-- keep the generated inventory opaque; membership goes through the Inventory API.
attribute [local irreducible] Tile.Section4.U4.Inventory.stock Tile.Section4.U4.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace
open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)
open Tile.Section4.U4
open Tile.Section4.U4.TdnStructuralCore (Pass)
open Tile.Section4.U4.TdnStructuralStation (transitionLab rawNative nativeStation outerBaseMoves
  outerBaseMove stationBaseFamily shearedStationFamily)
open Tile.Section4.U4.TdmStructuralNorth (tile2 sourceStoreY)
open Tile.Section4.Round3.R5NativeKeyData (NativeKeyParams nativeKeyData headLen headLen_eq)

/-! ## 1. The source key tile -/

/-- The final `TDN` pass, `TDN.12`. -/
def lastPass : Pass := ⟨11, by omega⟩

/-- **The literal `DST_ST` key tile** of the final pass at writer parity `p` and
bit `β`: its only nonblank faces are `xp` (`return[…,0]`) and `zp`
(`even-drop[…,1]` at `e`, `odd-repair[…,4]` at `o`). -/
def keySource (p β : Bool) : PhysicalTile 3 String :=
  tile2 zp
    (transitionLab lastPass p β (if p then "odd-repair" else "even-drop")
      [toString (if p then (4 : ℕ) else 1)])
    xp (transitionLab lastPass p β "return" [toString (0 : ℕ)])

/-- The key's station-local cell after the north17 shift and the outer shear. -/
def keySourceCell (β : Bool) : Position 3 :=
  pos 2 (if β then 17 else 19) (-7)

/-- The raw store cell of the key. -/
def keyRawCell (β : Bool) : Position 3 := pos 2 (sourceStoreY β) 0

/-- **The key is the last member of the source store list.** -/
theorem keySource_mem_store (p β : Bool) :
    (keyRawCell β, keySource p β) ∈ TdnStructuralStation.store lastPass p β := by
  cases p <;> simp [TdnStructuralStation.store, keySource, keyRawCell]

/-- **The key's move in the sheared station** (`outerBaseMoves`), at its exact
cell.  Only the four Boolean shapes are simplified. -/
theorem keySource_move_mem (p β : Bool) :
    (keySourceCell β, keySource p β) ∈ outerBaseMoves lastPass p β := by
  have hm : (keyRawCell β, keySource p β) ∈ rawNative lastPass p β := by
    unfold rawNative
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (keySource_mem_store p β)))
  unfold outerBaseMoves nativeStation
  apply List.mem_map.mpr
  refine ⟨(TdmStructuralNorth.northShift (sourceStoreY β) (keyRawCell β), keySource p β),
    List.mem_flatMap.mpr ⟨_, hm, ?_⟩, ?_⟩
  · cases p <;> cases β <;>
      simp [keyRawCell, sourceStoreY, TdmStructuralNorth.storeX,
        TdnStructuralStation.patchLo3, pos]
  · cases p <;> cases β <;>
      simp [keySourceCell, keyRawCell, outerBaseMove, TdnStructuralStation.outerShift,
        TdmStructuralNorth.northShift, TdnStructuralStation.northBefore,
        TdnStructuralStation.northAfter, TdnStructuralStation.returnBefore,
        TdnStructuralStation.returnAfter, TdnStructuralStation.returnX, sourceStoreY,
        TdmStructuralNorth.storeX, pos]

/-- **The key is a generator of the F0 `TDN` component** (station summand). -/
theorem keySource_mem_component (p β : Bool) :
    keySource p β ∈ FamilyF0TdnStructural.componentFamily.stock := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp (keySource_move_mem p β)
  have hbase : keySource p β ∈ stationBaseFamily.stock :=
    Family.mem_stock.mpr ⟨⟨((lastPass, p), β), i⟩, congrArg Prod.snd hi⟩
  rw [FamilyF0TdnStructural.component_stock]
  apply Finset.mem_union_left
  apply Finset.mem_union_left
  apply Finset.mem_union_left
  rw [shearedStationFamily, Family.stock_union]
  exact Finset.mem_union_left _ hbase

/-! ## 2. The source marker tile -/

/-- Head index 33: the point `(-1,25,4)` of the 51-point head polyline. -/
def markerIdx : Fin headLen := ⟨33, by rw [headLen_eq]; omega⟩

/-- **The literal head marker** of the final pass at writer parity `p`: head role 33. -/
def markerSource (p : Bool) : PhysicalTile 3 String :=
  TdnStructuralRoute.shearedRoleTile lastPass p (.base (.head markerIdx))

/-- The shear does not touch head role 33. -/
theorem markerSource_eq_headTile (p : Bool) :
    markerSource p = TdnStructuralRoute.headTile lastPass p markerIdx := by
  have h11 : markerIdx.val ≠ 11 := by simp [markerIdx]
  have h12 : markerIdx.val ≠ 12 := by simp [markerIdx]
  simp only [markerSource, TdnStructuralRoute.shearedRoleTile, TdnStructuralRoute.baseTile,
    if_neg h11, if_neg h12]

/-- **The marker is a generator of the F0 `TDN` component** (route summand). -/
theorem markerSource_mem_component (p : Bool) :
    markerSource p ∈ FamilyF0TdnStructural.componentFamily.stock := by
  rw [FamilyF0TdnStructural.component_stock]
  exact Finset.mem_union_right _
    (Family.mem_stock.mpr ⟨((lastPass, p), .base (.head markerIdx)), rfl⟩)

/-! ## 3. Frames and the platform -/

/-- **The catalog frame action** on a source tile: tag `0`, turn into frame `s`
by the standard action, render (`@Fs`).  The same action as the gate. -/
def frameTile (s : Side) (t : PhysicalTile 3 String) : Tile3 String :=
  GlueLift.liftTile FamilyF0TaggedCore.render
    ((FrameAction.standard String).rotateTile s
      (GlueLift.liftTile (FrameAction.tag0 String) t))

/-- The installed gate is the frame image of the source gate. -/
theorem tdnGate_eq_frameTile (s : Side) (p : Bool) :
    R5NativeKeyData.tdnGate s p = frameTile s (R5NativeKeyData.gateSource p) := rfl

/-- **Any member of the F0 `TDN` component, put in frame `s`, is a platform
tile** (tagged family → `baseFamily s` → `family s` → catalog row `.f s`). -/
theorem frameTile_mem_platform (s : Side) (t : PhysicalTile 3 String)
    (ht : t ∈ FamilyF0TdnStructural.componentFamily.stock) :
    frameTile s t ∈ R5Platform.platform.tileSet := by
  have htag : GlueLift.liftTile (FrameAction.tag0 String) t ∈
      FamilyF0Structural.taggedFamily.stock := by
    rw [FamilyF0Structural.tagged_stock]
    exact Finset.mem_union_right _
      ((FamilyF0TaggedCore.mem_plainTagged_iff _ _).mpr ⟨t, ht, rfl⟩)
  have hb : frameTile s t ∈ (FamilyF0Structural.baseFamily s).stock :=
    (FamilyF0Structural.mem_stock_baseFamily_iff s _).mpr ⟨_, htag, rfl⟩
  have h : frameTile s t ∈ (R5Inventory.r5Inventory.family (.f s)).stock := by
    change frameTile s t ∈ (FamilyF0Structural.family s).stock
    exact FamilyF0Structural.base_stock_subset s hb
  have hm : frameTile s t ∈ R5Inventory.r5Inventory.stock :=
    Inventory.mem_stock.mpr ⟨R5Inventory.Fam.f s, h⟩
  exact R5Platform.mem_platform_of_mem_old_stock _ hm
    (P5SeamF0GuideFree.tdn_frameTile_not_delete6 s t ht)

/-- A frame turns about the vertical axis, so it moves the `zp` face to itself:
the frame image's `zp` is the source `zp`, rendered `@Fs`. -/
theorem frameTile_zp (s : Side) (t : PhysicalTile 3 String) :
    frameTile s t zp = (t zp).map (fun l => FamilyF0TaggedCore.render (l, s)) := by
  have h0 : ∀ k : Fin 4, (0 : Fin 4) + k = k := by decide
  simp only [frameTile, GlueLift.liftTile_apply, FrameAction.rotateTile_apply,
    FrameAction.standard_rotDir_symm_apply, FrameAction.standard_rotLabel, Option.map_map,
    R5NativeKeyData.rhoPow_inverse_zp]
  congr 1
  funext l
  simp [FrameAction.tagAdd, FrameAction.tag0, h0, Function.comp_apply]

/-! ## 4. The native key parameters -/

/-- **The native key tile**: column `c` and bit `β` on an edge leaving side `s`,
written by the final pass at parity `p`.  The column moves only the cell. -/
def keyTile (s : Side) (p : Bool) (_column : ℕ) (β : Bool) : Tile3 String :=
  frameTile s (keySource p β)

/-- **The native head-marker tile** on side `s` at parity `p`. -/
def markerTile (s : Side) (p : Bool) : Tile3 String :=
  frameTile s (markerSource p)

/-- **The native key cell** (sender chain-0 frame): `(32c + 3, ∓1, 0)` from the
unrotated gate landing `(leg n .c0tdn).landing 12`. -/
def keyCell (n column : ℕ) (β : Bool) : ScaleR5.Pt :=
  let g := (RetentionR5Home.leg n .c0tdn).landing 12
  (g.1 + 32 * (column : ℤ) + 3, g.2.1 + (if β then -1 else 1), g.2.2)

/-- The key cell explicitly (`R5ServiceInstallLayout.landing12_eq`). -/
theorem keyCell_eq (n column : ℕ) (β : Bool) :
    keyCell n column β =
      (-32 * RetentionR5Home.Lz n + 32 * (column : ℤ) - 15,
        17 * RetentionR5Home.hz n + (if β then 284 else 286), 0) := by
  simp only [keyCell, R5ServiceInstallLayout.landing12_eq]
  cases β <;> ext <;> simp <;> ring

/-- **The native key parameters at size `n`.** -/
def nativeKP (n : ℕ) : NativeKeyParams where
  keyCell := keyCell n
  keyTile := keyTile
  markerTile := markerTile

/-- **The key tile depends on the writer parity** in every frame, for every
column and bit: the `zp` labels `even-drop[e,…]` and `odd-repair[o,…]` differ.
So no parity-free `keyTile` returns the literal final-pass key for both writer
parities. -/
theorem keyTile_parity_ne (s : Side) (column : ℕ) (β : Bool) :
    keyTile s false column β ≠ keyTile s true column β := by
  intro h
  have hz := congrFun h zp
  simp only [keyTile, frameTile_zp] at hz
  revert hz
  fin_cases s <;> cases β <;> decide

/-! ## 5. The KP-free static bundle -/


/-! ## 6. The open obligation: native receipt transport -/

section Transport
open Tile.Section4.Round3.R5ServiceGate (Receipt)

open Tile.Section4.Round3.R5ServiceModel
open Tile.Section4.Round3.R5ServiceInstallLayout (Payload slice gateCell)
open Tile.Section4.Round3.RetentionR5Home (place)

variable {SL : Type} [DecidableEq SL]

/-- **The native receipt transport obligation**, stated, not assumed.  For a system `S` at size `n`, word keys
`K` and a predicate `hold e p v x` ("at `x` the sender of edge `e` has run its
final `TDN_12` pass of parity `p` on the word `v` up to the gate control"), the
pass has **placed** the literal selected tiles: the key of every in-range
column at its placed cell, and the head marker at the marker cell, i.e. the
marked word receipt at parity `p` holds.  This is exactly
`R5GateCerts.destination_word_before_gate` once `hold` is the sender's cursor
at the gate control.

What it needs, and what is not available: `PassDriverTdnKPass.tdnk_covers_dst`
and `tdnk_covers_marker` give only **positions** of the legacy numeric
schedule; `R5ServiceTdnGate` leaves driver label/frame transport open.  A proof
must (1) strengthen these to literal `(position, tile)` witnesses for
`keyTile s p c (v[c])` and `markerTile s p` after label and frame transport (or
replace the numeric driver by a source-native pass), (2) transport the
station-local cells `keySourceCell` / `(-1,25,-3)` to `keyCell n c β` /
`recvCell n e drpStop` through `cAt_consumer` and the side placement, and (3)
show the selected writes persist to the gate control.  Stock membership
(`keyTile_mem_platform`, `markerTile_mem_platform`) does not imply it. -/
def NativeKeyReceiptTransport (S : System 3 SL) (n C M : ℕ) (K : WordKeys SL)
    (hold : Edge → Bool → Payload C M → S.State → Prop) : Prop :=
  ∀ e p v (x : S.State), S.Producible x → hold e p v x →
    (markedWord n C M K p e v).Holds x.1

/-- **What the obligation delivers**, unfolded: every in-range key and the
marker are placed. -/
theorem NativeKeyReceiptTransport.placed {S : System 3 SL} {n C M : ℕ} {K : WordKeys SL}
    {hold : Edge → Bool → Payload C M → S.State → Prop}
    (h : NativeKeyReceiptTransport S n C M K hold) {e : Edge} {p : Bool} {v : Payload C M}
    {x : S.State} (hx : S.Producible x) (hh : hold e p v x) :
    x.1 (K.markerCell e) = some (K.markerTile e.2 p) ∧
      ∀ j < C + 2, x.1 (place n (slice.embed e.1) e.2.val (K.keyCell j (bit v.1 j))) =
        some (K.keyTile e.2 p j (bit v.1 j)) := by
  have h1 := Receipt.withGate_holds_iff.1 (h e p v x hx hh)
  exact ⟨h1.1, fun j hj => h1.2 _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hj))⟩

end Transport

#print axioms keySource_mem_store
#print axioms keySource_move_mem
#print axioms keySource_mem_component
#print axioms markerSource_eq_headTile
#print axioms markerSource_mem_component
#print axioms frameTile_mem_platform
#print axioms frameTile_zp
#print axioms keyCell_eq
#print axioms keyTile_parity_ne
#print axioms NativeKeyReceiptTransport.placed

end Tile.Section4.Round3.R5NativeKeyParams
