/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.GlobalInventory.Alphabet

/-!
# Fixed roles and tiles of the first global Section 4 inventory

This file turns the three local physical tables into one target-independent
inventory.  Reader roles include both collectors, selector roles retain their
same-cell race, and every return/readback endpoint supplies one oriented
protocol tile.  No role carries a coordinate, counter width, target program,
or simulated tile identity.

The return/readback constructor named `selectorEntrance` remains a boundary
role of that local protocol.  It is not identified with a
`SharedGatewaySelector` role in this wave; the global bond ledger proves that
all selector-to-return/readback contacts have strength zero.
-/

namespace Tile.Construction.GlobalInventory

open Tile.ATAM

/-! ## 1. Finite role carriers -/

set_option backward.isDefEq.respectTransparency false in
/-- The twelve reader-chain roles: ten reader tiles and the two output
collectors that consume the named `OD` and `OU` seams. -/
inductive ReaderRole where
  | arm | entrance | up | down
  | selector0 | support0 | blocker0
  | selector1 | support1 | blocker1
  | collectDown | collectUp
  deriving DecidableEq, Fintype, Repr

set_option backward.isDefEq.respectTransparency false in
/-- The six roles of the shared-gateway selector. -/
inductive SelectorRole where
  | hub | entrance | select0 | select1 | out0 | out1
  deriving DecidableEq, Fintype, Repr

/-- The complete role carrier of this integration wave.  Return/readback
endpoints retain the independent protocol's side orientation. -/
inductive Role where
  | reader : ReaderRole → Role
  | selector : SelectorRole → Role
  | readback : Tile.Construction.ReturnReadback.Endpoint → Role
  deriving DecidableEq, Fintype, Repr

/-- The local reader-chain tile assigned to each reader role. -/
def readerLocalTile : ReaderRole →
    TileType 3 (GluePort Gadgets.BitReader.Glue)
  | .arm => Gadgets.BitReader.armTile
  | .entrance => Gadgets.BitReader.entranceTile
  | .up => Gadgets.BitReader.upTile
  | .down => Gadgets.BitReader.downTile
  | .selector0 => Gadgets.BitReader.sel0Tile
  | .support0 => Gadgets.BitReader.supp0Tile
  | .blocker0 => Gadgets.BitReader.block0Tile
  | .selector1 => Gadgets.BitReader.sel1Tile
  | .support1 => Gadgets.BitReader.supp1Tile
  | .blocker1 => Gadgets.BitReader.block1Tile
  | .collectDown => Gadgets.BitReaderChain.downCollectorTile
  | .collectUp => Gadgets.BitReaderChain.upCollectorTile

/-- The local shared-gateway tile assigned to each selector role. -/
def selectorLocalTile : SelectorRole →
    TileType 3 (GluePort Gadgets.SharedGatewaySelector.Glue)
  | .hub => Gadgets.SharedGatewaySelector.hubTile
  | .entrance => Gadgets.SharedGatewaySelector.entranceTile
  | .select0 => Gadgets.SharedGatewaySelector.select0Tile
  | .select1 => Gadgets.SharedGatewaySelector.select1Tile
  | .out0 => Gadgets.SharedGatewaySelector.out0Tile
  | .out1 => Gadgets.SharedGatewaySelector.out1Tile

/-! ## 2. Glue-map transport of tile faces -/

/-- Map every nonblank face of a fixed-orientation tile through a glue
embedding, leaving blank faces blank. -/
def liftTile {LocalGlue : Type*} (embed : LocalGlue → GlobalGlue)
    (tile : TileType 3 (GluePort LocalGlue)) :
    TileType 3 (GluePort GlobalGlue) :=
  fun direction => (tile direction).map embed

/-- An injective glue map induces an injective map on fixed-orientation tile
tables.  The proof reads each face independently and uses injectivity only in
the nonblank/nonblank case. -/
theorem liftTile_injective {LocalGlue : Type*}
    (embed : LocalGlue → GlobalGlue) (hinjective : Function.Injective embed) :
    Function.Injective (liftTile embed) := by
  intro first second htiles
  funext direction
  have hface := congrFun htiles direction
  cases hfirst : first direction with
  | none =>
      cases hsecond : second direction with
      | none => rfl
      | some secondGlue =>
          simp [liftTile, hfirst, hsecond] at hface
  | some firstGlue =>
      cases hsecond : second direction with
      | none =>
          simp [liftTile, hfirst, hsecond] at hface
      | some secondGlue =>
          have hembed : embed firstGlue = embed secondGlue := by
            simpa [liftTile, hfirst, hsecond] using hface
          simp [hinjective hembed]

/-- The physical tile table of a global role.  The operation changes glue
names only; it does not overlay or discard any local face. -/
def tile : Role → TileType 3 (GluePort GlobalGlue)
  | .reader role => liftTile embedReaderGlue (readerLocalTile role)
  | .selector role => liftTile embedSelectorGlue (selectorLocalTile role)
  | .readback endpoint =>
      liftTile embedReadbackGlue (Tile.Construction.ReturnReadback.protocolTile endpoint)

/-- Reader roles have distinct local tile tables.  This is a finite terminal
check over twelve roles and six fixed directions, after the role table has
reduced the problem to concrete faces. -/
theorem readerLocalTile_injective : Function.Injective readerLocalTile := by
  decide

/-- Selector roles have distinct local tile tables. -/
theorem selectorLocalTile_injective : Function.Injective selectorLocalTile := by
  decide

/-! ## 3. Fragment tags and nonblank anchors -/

set_option backward.isDefEq.respectTransparency false in
/-- The three physical fragments represented in the first global inventory. -/
inductive Fragment where
  | reader | selector | readback
  deriving DecidableEq, Fintype, Repr

/-- Every global glue remembers which fragment owns it; the two collector
seams count as reader glues because both endpoints are reader-chain roles. -/
def GlobalGlue.fragment : GlobalGlue → Fragment
  | .seam _ => .reader
  | .reader _ => .reader
  | .selector _ => .selector
  | .readback _ => .readback

/-- The owning fragment of a role. -/
def Role.fragment : Role → Fragment
  | .reader _ => .reader
  | .selector _ => .selector
  | .readback _ => .readback

/-- Every nonblank face of a role tile carries a glue owned by that role's
fragment.  This is the type-level exclusion of accidental cross-fragment
labels. -/
theorem tile_face_fragment {role : Role} {direction : Geometry.Direction 3}
    {glue : GlobalGlue} (hface : tile role direction = some glue) :
    glue.fragment = role.fragment := by
  cases role with
  | reader readerRole =>
      change Option.map embedReaderGlue
        (readerLocalTile readerRole direction) = some glue at hface
      cases hlocal : readerLocalTile readerRole direction with
      | none => simp [hlocal] at hface
      | some localGlue =>
          rw [hlocal] at hface
          simp only [Option.map_some, Option.some.injEq] at hface
          subst glue
          cases localGlue <;> rfl
  | selector selectorRole =>
      change Option.map embedSelectorGlue
        (selectorLocalTile selectorRole direction) = some glue at hface
      cases hlocal : selectorLocalTile selectorRole direction with
      | none => simp [hlocal] at hface
      | some localGlue =>
          rw [hlocal] at hface
          simp only [Option.map_some, Option.some.injEq] at hface
          subst glue
          cases localGlue <;> rfl
  | readback endpoint =>
      change Option.map embedReadbackGlue
        (Tile.Construction.ReturnReadback.protocolTile endpoint direction) = some glue at hface
      cases hlocal : Tile.Construction.ReturnReadback.protocolTile endpoint direction with
      | none => simp [hlocal] at hface
      | some localGlue =>
          rw [hlocal] at hface
          simp only [Option.map_some, Option.some.injEq] at hface
          subst glue
          rfl

/-- Every return/readback endpoint has a concrete nonblank anchor face.  The
chosen anchors are the incoming protocol face for dynamic receivers and the
support face for static occupancy controls. -/
theorem readbackTile_has_nonblank (endpoint : Tile.Construction.ReturnReadback.Endpoint) :
    ∃ direction glue,
      Tile.Construction.ReturnReadback.protocolTile endpoint direction = some glue := by
  cases endpoint with
  | centerClaim side =>
      exact ⟨Tile.Construction.Orientation.Side4.layerUp, ⟨side, .centerLift⟩, by
        simp [Tile.Construction.ReturnReadback.protocolTile,
            Tile.Construction.ReturnReadback.faceTable,
          Tile.Construction.ReturnReadback.inPort, Tile.Construction.ReturnReadback.outPort]⟩
  | selectorEntrance side =>
      exact ⟨side.towardCenter, ⟨side, .selectorSeam⟩, by
        simp [Tile.Construction.ReturnReadback.protocolTile,
            Tile.Construction.ReturnReadback.faceTable,
          Tile.Construction.ReturnReadback.inPort]⟩
  | rr side role =>
      cases role with
      | overLift =>
          exact ⟨Tile.Construction.Orientation.Side4.layerDown, ⟨side, .centerLift⟩, by
            simp [Tile.Construction.ReturnReadback.protocolTile,
                Tile.Construction.ReturnReadback.faceTable,
              Tile.Construction.ReturnReadback.inPort]⟩
      | overCross =>
          exact ⟨side.towardCenter, ⟨side, .liftCross⟩, by
            simp [Tile.Construction.ReturnReadback.protocolTile,
                Tile.Construction.ReturnReadback.faceTable,
              Tile.Construction.ReturnReadback.inPort]⟩
      | overSide =>
          exact ⟨side.clockwise, ⟨side, .crossSide⟩, by
            simp [Tile.Construction.ReturnReadback.protocolTile,
                Tile.Construction.ReturnReadback.faceTable,
              Tile.Construction.ReturnReadback.inPort]⟩
      | returnHead =>
          exact ⟨Tile.Construction.Orientation.Side4.layerUp, ⟨side, .sideLand⟩, by
            simp [Tile.Construction.ReturnReadback.protocolTile,
                Tile.Construction.ReturnReadback.faceTable,
              Tile.Construction.ReturnReadback.inPort]⟩
      | returnHub =>
          exact ⟨side.towardCenter, ⟨side, .returnWire⟩, by
            simp [Tile.Construction.ReturnReadback.protocolTile,
                Tile.Construction.ReturnReadback.faceTable,
              Tile.Construction.ReturnReadback.inPort]⟩
      | returnGuard =>
          exact ⟨side.clockwise, ⟨side, .guardSupport⟩, by
            simp [Tile.Construction.ReturnReadback.protocolTile,
                Tile.Construction.ReturnReadback.faceTable,
              Tile.Construction.ReturnReadback.inPort, Tile.Construction.ReturnReadback.outPort]⟩
      | returnStop =>
          exact ⟨side.towardBase, ⟨side, .stopSupport⟩, by
            simp [Tile.Construction.ReturnReadback.protocolTile,
                Tile.Construction.ReturnReadback.faceTable,
              Tile.Construction.ReturnReadback.inPort, Tile.Construction.ReturnReadback.outPort]⟩
      | payloadBlock bit =>
          exact ⟨Tile.Construction.ReturnReadback.blockedDirection bit,
            ⟨side, .payloadBlockSupport bit⟩, by
              simp [Tile.Construction.ReturnReadback.protocolTile,
                  Tile.Construction.ReturnReadback.faceTable,
                Tile.Construction.ReturnReadback.inPort, Tile.Construction.ReturnReadback.outPort]⟩
      | payloadGuard =>
          exact ⟨side.towardBase, ⟨side, .payloadGuardSupport⟩, by
            simp [Tile.Construction.ReturnReadback.protocolTile,
                Tile.Construction.ReturnReadback.faceTable,
              Tile.Construction.ReturnReadback.inPort, Tile.Construction.ReturnReadback.outPort]⟩
      | payloadHub =>
          exact ⟨side.counterclockwise, ⟨side, .toPayload⟩, by
            simp [Tile.Construction.ReturnReadback.protocolTile,
                Tile.Construction.ReturnReadback.faceTable,
              Tile.Construction.ReturnReadback.inPort]⟩
      | payloadRead bit =>
          exact ⟨Tile.Construction.ReturnReadback.blockedDirection bit,
            ⟨side, .readBit bit⟩, by
              simp [Tile.Construction.ReturnReadback.protocolTile,
                  Tile.Construction.ReturnReadback.faceTable,
                Tile.Construction.ReturnReadback.inPort]⟩
      | payloadRejoin bit =>
          exact ⟨side.counterclockwise, ⟨side, .rejoinBit bit⟩, by
            simp [Tile.Construction.ReturnReadback.protocolTile,
                Tile.Construction.ReturnReadback.faceTable,
              Tile.Construction.ReturnReadback.inPort]⟩
      | payloadCopy bit =>
          exact ⟨Tile.Construction.ReturnReadback.readDirection bit,
            ⟨side, .copyBit bit⟩, by
              simp [Tile.Construction.ReturnReadback.protocolTile,
                  Tile.Construction.ReturnReadback.faceTable,
                Tile.Construction.ReturnReadback.inPort]⟩
      | payloadEnd =>
          exact ⟨side.towardCenter, ⟨side, .endPayload⟩, by
            simp [Tile.Construction.ReturnReadback.protocolTile,
                Tile.Construction.ReturnReadback.faceTable,
              Tile.Construction.ReturnReadback.inPort]⟩
      | selectorReady =>
          exact ⟨side.counterclockwise, ⟨side, .readySelector⟩, by
            simp [Tile.Construction.ReturnReadback.protocolTile,
                Tile.Construction.ReturnReadback.faceTable,
              Tile.Construction.ReturnReadback.inPort]⟩

/-- Every role tile has at least one nonblank face.  Besides ruling out a
degenerate all-blank inventory member, this lets the owning fragment be
recovered from the physical tile table. -/
theorem tile_has_nonblank (role : Role) :
    ∃ direction glue, tile role direction = some glue := by
  cases role with
  | reader role =>
      cases role with
      | arm => exact ⟨Gadgets.BitReader.zp, .reader .U, by
          simp [tile, liftTile, readerLocalTile, Gadgets.BitReader.armTile,
            embedReaderGlue]⟩
      | entrance => exact ⟨Gadgets.BitReader.xp, .reader .E, by
          simp [tile, liftTile, readerLocalTile, Gadgets.BitReader.entranceTile,
            embedReaderGlue]⟩
      | up => exact ⟨Gadgets.BitReader.zm, .reader .U, by
          simp [tile, liftTile, readerLocalTile, Gadgets.BitReader.upTile,
            embedReaderGlue]⟩
      | down => exact ⟨Gadgets.BitReader.zp, .reader .D, by
          simp [tile, liftTile, readerLocalTile, Gadgets.BitReader.downTile,
            embedReaderGlue]⟩
      | selector0 => exact ⟨Gadgets.BitReader.ym, .reader .SEL, by
          simp [tile, liftTile, readerLocalTile, Gadgets.BitReader.sel0Tile,
            embedReaderGlue]⟩
      | support0 => exact ⟨Gadgets.BitReader.zm, .reader .C0, by
          simp [tile, liftTile, readerLocalTile, Gadgets.BitReader.supp0Tile,
            embedReaderGlue]⟩
      | blocker0 => exact ⟨Gadgets.BitReader.yp, .reader .K0, by
          simp [tile, liftTile, readerLocalTile, Gadgets.BitReader.block0Tile,
            embedReaderGlue]⟩
      | selector1 => exact ⟨Gadgets.BitReader.ym, .reader .SEL, by
          simp [tile, liftTile, readerLocalTile, Gadgets.BitReader.sel1Tile,
            embedReaderGlue]⟩
      | support1 => exact ⟨Gadgets.BitReader.zp, .reader .C1, by
          simp [tile, liftTile, readerLocalTile, Gadgets.BitReader.supp1Tile,
            embedReaderGlue]⟩
      | blocker1 => exact ⟨Gadgets.BitReader.yp, .reader .K1, by
          simp [tile, liftTile, readerLocalTile, Gadgets.BitReader.block1Tile,
            embedReaderGlue]⟩
      | collectDown => exact ⟨Gadgets.BitReader.xm, .seam .readDown, by
          simp [tile, liftTile, readerLocalTile,
            Gadgets.BitReaderChain.downCollectorTile,
            Gadgets.BitReaderChain.collectorTile, embedReaderGlue]⟩
      | collectUp => exact ⟨Gadgets.BitReader.xm, .seam .readUp, by
          simp [tile, liftTile, readerLocalTile,
            Gadgets.BitReaderChain.upCollectorTile,
            Gadgets.BitReaderChain.collectorTile, embedReaderGlue]⟩
  | selector role =>
      cases role with
      | hub => exact ⟨Gadgets.SharedGatewaySelector.xp, .selector .G, by
          simp [tile, liftTile, selectorLocalTile,
            Gadgets.SharedGatewaySelector.hubTile, embedSelectorGlue]⟩
      | entrance => exact ⟨Gadgets.SharedGatewaySelector.xp, .selector .E, by
          simp [tile, liftTile, selectorLocalTile,
            Gadgets.SharedGatewaySelector.entranceTile, embedSelectorGlue]⟩
      | select0 => exact ⟨Gadgets.SharedGatewaySelector.xm, .selector .G, by
          simp [tile, liftTile, selectorLocalTile,
            Gadgets.SharedGatewaySelector.select0Tile, embedSelectorGlue]⟩
      | select1 => exact ⟨Gadgets.SharedGatewaySelector.xm, .selector .G, by
          simp [tile, liftTile, selectorLocalTile,
            Gadgets.SharedGatewaySelector.select1Tile, embedSelectorGlue]⟩
      | out0 => exact ⟨Gadgets.SharedGatewaySelector.zp, .selector .B0, by
          simp [tile, liftTile, selectorLocalTile,
            Gadgets.SharedGatewaySelector.out0Tile, embedSelectorGlue]⟩
      | out1 => exact ⟨Gadgets.SharedGatewaySelector.zm, .selector .B1, by
          simp [tile, liftTile, selectorLocalTile,
            Gadgets.SharedGatewaySelector.out1Tile, embedSelectorGlue]⟩
  | readback endpoint =>
      obtain ⟨direction, glue, hface⟩ := readbackTile_has_nonblank endpoint
      exact ⟨direction, .readback glue, by
        simp [tile, liftTile, embedReadbackGlue, hface]⟩

/-- Equality of physical tile tables forces equality of their fragment tags.
One nonblank anchor from the first tile is transported across the equality;
the face-fragment theorem then reads the same glue from both sides. -/
theorem fragment_eq_of_tile_eq {first second : Role}
    (h : tile first = tile second) : first.fragment = second.fragment := by
  obtain ⟨direction, glue, hface⟩ := tile_has_nonblank first
  have hsecond : tile second direction = some glue := by
    rw [← h]
    exact hface
  exact (tile_face_fragment hface).symm.trans (tile_face_fragment hsecond)

/-! ## 4. Exact finite inventory -/

/-- Distinct global roles produce distinct physical tiles.  Fragment equality
first removes all cross-component cases; injectivity then reduces to the local
role table or the existing return/readback endpoint theorem. -/
theorem tile_injective : Function.Injective tile := by
  intro first second h
  have hfragment := fragment_eq_of_tile_eq h
  cases first with
  | reader firstRole =>
      cases second with
      | reader secondRole =>
          have hlocal : readerLocalTile firstRole =
              readerLocalTile secondRole :=
            (liftTile_injective embedReaderGlue
              embedReaderGlue_injective) h
          exact congrArg Role.reader (readerLocalTile_injective hlocal)
      | selector secondRole => simp [Role.fragment] at hfragment
      | readback secondEndpoint => simp [Role.fragment] at hfragment
  | selector firstRole =>
      cases second with
      | reader secondRole => simp [Role.fragment] at hfragment
      | selector secondRole =>
          have hlocal : selectorLocalTile firstRole =
              selectorLocalTile secondRole :=
            (liftTile_injective embedSelectorGlue
              embedSelectorGlue_injective) h
          exact congrArg Role.selector (selectorLocalTile_injective hlocal)
      | readback secondEndpoint => simp [Role.fragment] at hfragment
  | readback firstEndpoint =>
      cases second with
      | reader secondRole => simp [Role.fragment] at hfragment
      | selector secondRole => simp [Role.fragment] at hfragment
      | readback secondEndpoint =>
          have hlocal : Tile.Construction.ReturnReadback.protocolTile firstEndpoint =
              Tile.Construction.ReturnReadback.protocolTile secondEndpoint :=
            (liftTile_injective embedReadbackGlue
              embedReadbackGlue_injective) h
          exact congrArg Role.readback
            (Tile.Construction.ReturnReadback.protocolTile_injective hlocal)

/-- The fixed physical inventory is the image of all 102 roles. -/
def tileSet : Finset (TileType 3 (GluePort GlobalGlue)) :=
  Finset.univ.image tile

/-- A physical tile belongs to the global inventory exactly when it is the
tile table of one fixed role. -/
theorem mem_tileSet_iff (candidate : TileType 3 (GluePort GlobalGlue)) :
    candidate ∈ tileSet ↔ ∃ role, tile role = candidate := by
  simp [tileSet]

/-- The role carrier has 102 elements: twelve reader-chain roles, six
selector roles, and eighty-four oriented return/readback endpoints. -/
theorem card_role : Fintype.card Role = 102 := by decide

/-- Injectivity makes the physical inventory count equal to the role count,
so no nominal role disappears as a duplicate tile table. -/
theorem card_tileSet : tileSet.card = 102 := by
  rw [tileSet, Finset.card_image_of_injective _ tile_injective,
    Finset.card_univ, card_role]

end Tile.Construction.GlobalInventory
