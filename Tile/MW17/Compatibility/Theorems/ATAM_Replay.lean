/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.Replay

set_option autoImplicit false

/-! Frozen literal proposition definitions only; no theorem receipts. -/

namespace Tile.ATAM
section

def PositiveRouteStep.mw17Signature_of_bonded {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {assembly : RawAssembly d PortState}
    {parentPosition childPosition : Geometry.Position d}
    {parentTile childTile : TileType d PortState}
    (hparent : assembly parentPosition = some parentTile)
    (hchild : assembly childPosition = some childTile)
    (hbonded : Bonded law assembly parentPosition childPosition) : Prop :=
    PositiveRouteStep law (parentPosition, parentTile)
      (childPosition, childTile)
end
end Tile.ATAM

namespace Tile.ATAM
section

def PositiveRouteStep.mw17Signature_translate {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {parent child : Geometry.Position d × TileType d PortState}
    (v : Geometry.Position d) (hstep : PositiveRouteStep law parent child) : Prop :=
    PositiveRouteStep law
      (Geometry.Position.translate v parent.1, parent.2)
      (Geometry.Position.translate v child.1, child.2)
end
end Tile.ATAM

namespace Tile.ATAM
section

def PositiveLabeledPath.mw17Signature_translate {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {parent : Geometry.Position d × TileType d PortState}
    {tail : List (Geometry.Position d × TileType d PortState)}
    (v : Geometry.Position d) (hpath : PositiveLabeledPath law parent tail) : Prop :=
    PositiveLabeledPath law
      (Geometry.Position.translate v parent.1, parent.2)
      (tail.map fun node =>
        (Geometry.Position.translate v node.1, node.2))
end
end Tile.ATAM

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def CanAttach.mw17Signature_mono (S : System d Label) {small large : S.State}
    {p : Geometry.Position d} {tile : TileType d (GluePort Label)}
    (hattach : S.CanAttach small p tile)
    (hsub : Configuration.IsSubconfiguration small.1 large.1)
    (hfree : Configuration.Vacant large.1 p) : Prop :=
    S.CanAttach large p tile
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def CanAttach.mw17Signature_of_positiveRouteStep (S : System d Label)
    (htemperature : S.TemperatureOne) (current : S.State)
    {parent child : Geometry.Position d × TileType d (GluePort Label)}
    (hparent : current.1 parent.1 = some parent.2)
    (hchildInventory : child.2 ∈ S.tileSet)
    (hchildFree : Configuration.Vacant current.1 child.1)
    (hroute : PositiveRouteStep S.glue.interactionLaw parent child) : Prop :=
    S.CanAttach current child.1 child.2
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def CanAttach.mw17Signature_of_thresholdRouteStep (S : System d Label)
    (current : S.State)
    {parent child : Geometry.Position d × TileType d (GluePort Label)}
    (hparent : current.1 parent.1 = some parent.2)
    (hchildInventory : child.2 ∈ S.tileSet)
    (hchildFree : Configuration.Vacant current.1 child.1)
    (hroute : ThresholdRouteStep S.temperature
      S.glue.interactionLaw parent child) : Prop :=
    S.CanAttach current child.1 child.2
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def FiniteProduces.mw17Signature_isSubconfiguration (S : System d Label)
    {before after : S.State} (h : S.FiniteProduces before after) : Prop :=
    Configuration.IsSubconfiguration before.1 after.1
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def Produces.mw17Signature_isSubconfiguration (S : System d Label)
    {before after : S.State} (h : S.Produces before after) : Prop :=
    Configuration.IsSubconfiguration before.1 after.1
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def FiniteProduces.mw17Signature_replayInside (S : System d Label)
    {sourceStart sourceFinish ambient upper : S.State}
    (hsource : S.FiniteProduces sourceStart sourceFinish)
    (hfinishUpper : Configuration.IsSubconfiguration sourceFinish.1 upper.1)
    (hstartAmbient : Configuration.IsSubconfiguration sourceStart.1 ambient.1)
    (hambientUpper : Configuration.IsSubconfiguration ambient.1 upper.1) : Prop :=
    ∃ merged : S.State,
      S.FiniteProduces ambient merged ∧
        Configuration.IsSubconfiguration sourceFinish.1 merged.1 ∧
          Configuration.IsSubconfiguration merged.1 upper.1
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def FiniteProduces.mw17Signature_replayFromIntermediate (S : System d Label)
    {sourceStart sourceFinish ambient : S.State}
    (hsource : S.FiniteProduces sourceStart sourceFinish)
    (hstartAmbient : Configuration.IsSubconfiguration sourceStart.1 ambient.1)
    (hambientFinish : Configuration.IsSubconfiguration ambient.1 sourceFinish.1) : Prop :=
    S.FiniteProduces ambient sourceFinish
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_replayPositivePath (S : System d Label)
    (htemperature : S.TemperatureOne) (current : S.State)
    (parent : Geometry.Position d × TileType d (GluePort Label))
    (tail : List (Geometry.Position d × TileType d (GluePort Label)))
    (hparent : current.1 parent.1 = some parent.2)
    (hchain : PositiveLabeledPath S.glue.interactionLaw parent tail)
    (hnodup : (tail.map Prod.fst).Nodup)
    (hinventory : ∀ node ∈ tail, node.2 ∈ S.tileSet)
    (hvacant : ∀ node ∈ tail,
      Configuration.Vacant current.1 node.1) : Prop :=
    ∃ finish : S.State,
      S.FiniteProduces current finish ∧
        (∀ node ∈ tail, finish.1 node.1 = some node.2) ∧
          ∀ p, p ∉ tail.map Prod.fst → finish.1 p = current.1 p
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_placementOfNode_position (S : System d Label)
    (node : Geometry.Position d × TileType d (GluePort Label)) : Prop :=
    (placementOfNode S node).position = node.1
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_placementOfNode_tile (S : System d Label)
    (node : Geometry.Position d × TileType d (GluePort Label)) : Prop :=
    (placementOfNode S node).tile = node.2
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_placementRunPositivePath (S : System d Label)
    (htemperature : S.TemperatureOne) (current : S.State)
    (parent : Geometry.Position d × TileType d (GluePort Label))
    (tail : List (Geometry.Position d × TileType d (GluePort Label)))
    (hparent : current.1 parent.1 = some parent.2)
    (hchain : PositiveLabeledPath S.glue.interactionLaw parent tail)
    (hnodup : (tail.map Prod.fst).Nodup)
    (hinventory : ∀ node ∈ tail, node.2 ∈ S.tileSet)
    (hvacant : ∀ node ∈ tail,
      Configuration.Vacant current.1 node.1) : Prop :=
    ∃ finish : S.State,
      S.PlacementRun current (tail.map (placementOfNode S)) finish ∧
        (∀ node ∈ tail, finish.1 node.1 = some node.2) ∧
          ∀ p, p ∉ tail.map Prod.fst → finish.1 p = current.1 p
end
end Tile.ATAM.System

namespace Tile.ATAM.System
section
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

def mw17Signature_replayThresholdPath (S : System d Label)
    (current : S.State)
    (parent : Geometry.Position d × TileType d (GluePort Label))
    (tail : List (Geometry.Position d × TileType d (GluePort Label)))
    (hparent : current.1 parent.1 = some parent.2)
    (hchain : ThresholdLabeledPath S.temperature
      S.glue.interactionLaw parent tail)
    (hnodup : (tail.map Prod.fst).Nodup)
    (hinventory : ∀ node ∈ tail, node.2 ∈ S.tileSet)
    (hvacant : ∀ node ∈ tail,
      Configuration.Vacant current.1 node.1) : Prop :=
    ∃ finish : S.State,
      S.FiniteProduces current finish ∧
        ∀ node ∈ tail, finish.1 node.1 = some node.2
end
end Tile.ATAM.System

