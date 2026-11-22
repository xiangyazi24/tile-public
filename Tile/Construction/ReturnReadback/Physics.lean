/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.ReturnReadback.Protocol
import Tile.ATAM.TileType

/-!
# Physical realization of the return/readback protocol fragment

`Protocol.lean` freezes the *logical* ledger `ForwardBond`/`AllowedBond` and
proves its receiver table functional.  This module supplies the matching
*physics*: an explicit finite strength-one port table over an oriented glue
carrier, one total fixed-orientation tile per `Endpoint`, and the certificate
that positive physical bonding between two protocol tiles is equivalent to
the independent ledger:

`0 < bondStrength physics.interactionLaw (protocolTile a) (protocolTile b) d
   ↔ AllowedBond a b d`.

The ledger is imported, never redefined, so the equivalence audits the port
table against the frozen protocol instead of extracting the protocol from
glue equality.

**Oriented carrier.**  Glues live in `OrientedGlue ≃ Side4 × RRGlue`.  Every
face of a side-`s` tile carries only `s`-tagged glues, so the same seam name
on two different macroblock sides can never bond; the cross-side regression
below exhibits two `returnWire` faces on geometrically mating faces of the
north and south lanes whose bond strength is literally `0`.

**Port grammar.**  Each directed seam of the ledger appears exactly once as
an *out-port* (on the sender's face, in the seam direction) and once as an
*in-port* (on the receiver's opposite face), with the glue names prescribed
by the the source analysis grammar.  Static controls (`returnGuard`, `returnStop`,
`payloadBlock bit`, `payloadGuard`) expose only their support glue away from
the dynamic hub and are literally blank toward it; their support glues have
no in-port anywhere in this fragment, so they form no positive bond at all
here.  The `Bool` index on `payloadBlockSupport` is preserved deliberately:
the two blocker roles put their support faces on opposite micro-layer
directions, and the second regression proves the indexed labels cannot form
a vertical support bond.

**Proof architecture.**  The equivalence is assembled structurally from four
finite classification lemmas, never by evaluating `bondStrength` over all
endpoint pairs: (i) every in-port is recognized by the functional receiver
map `receiverPort`; (ii) every out-port satisfies the sender specification
`SenderSpec`; (iii) sender and receiver of one glue always sit on exactly
opposite faces and form a `ForwardBond` (the bridge); (iv) in- and out-ports
of one tile never share a face.  Positivity of a strength-one bond means the
two abutting faces carry one common oriented glue; classifying each of the
two faces as in- or out-port then yields exactly the symmetric closure
`AllowedBond` — the mixed cases give the two orientations, and the pure
in/in and out/out cases are impossible because no face equals its own
opposite.

**Boundary.**  This file certifies the RR-tagged fragment only.  The final
global inventory will sum this carrier with disjointly tagged counter and
selector carriers, and its role tiles for the boundary endpoints
(`centerClaim`, `selectorEntrance`) and for the static supports will
additionally carry those foreign-tagged ports on faces that are blank here;
disjoint tags keep such bonds invisible to this fragment's equivalence.  In
particular the support glues `guardSupport`, `stopSupport`,
`payloadBlockSupport bit`, and `payloadGuardSupport` bond to nothing inside
this fragment — their mates are counter/selector-tagged tiles of the global
inventory.  No final universal `System`, global candidate classification,
atlas geometry, reachability, fairness, or full Section 4 simulation is
claimed.
-/

namespace Tile.Construction.ReturnReadback

open ATAM

/-! ## 1. Side projection and the oriented glue carrier -/

/-- The macroblock side owning an endpoint.  Boundary endpoints belong to
the side whose return/readback lane they touch. -/
def Endpoint.side : Endpoint → Tile.Construction.Orientation.Side4
  | .centerClaim s => s
  | .rr s _ => s
  | .selectorEntrance s => s

@[simp]
theorem Endpoint.side_centerClaim (s : Tile.Construction.Orientation.Side4) :
    (Endpoint.centerClaim s).side = s := rfl

@[simp]
theorem Endpoint.side_rr (s : Tile.Construction.Orientation.Side4) (role : RRRole) :
    (Endpoint.rr s role).side = s := rfl

@[simp]
theorem Endpoint.side_selectorEntrance (s : Tile.Construction.Orientation.Side4) :
    (Endpoint.selectorEntrance s).side = s := rfl

/-- A directed ledger edge never leaves its side. -/
theorem ForwardBond.side_eq {a b : Endpoint} {d : Geometry.Direction 3}
    (h : ForwardBond a b d) : a.side = b.side := by
  cases h <;> rfl

/-- The oriented glue carrier: one seam name per macroblock side.  Tagging
every glue with its side is what makes equal `RRGlue` names on different
sides physically inert — they fall into the mismatch case of the standard
glue model. -/
structure OrientedGlue where
  side : Tile.Construction.Orientation.Side4
  glue : RRGlue
  deriving DecidableEq, Fintype, Repr

/-- The oriented carrier is literally the product `Side4 × RRGlue`. -/
def OrientedGlue.equivProd : OrientedGlue ≃ Tile.Construction.Orientation.Side4 × RRGlue where
  toFun og := (og.side, og.glue)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Strength-one glue physics: every oriented glue binds with strength one,
so temperature-one attachment needs exactly one matching seam. -/
def physics : GluePhysics OrientedGlue := ⟨fun _ => 1⟩

/-- The advertised strength theorem: all oriented glues have strength one. -/
@[simp]
theorem physics_strength (g : OrientedGlue) : physics.strength g = 1 := rfl

/-! ## 2. Frame disequalities

The port evaluations below repeatedly skip if-branches guarded by concrete
frame directions.  Each disequality is a fixed finite leaf: the four sides
(and, where a bit occurs, the two bits) are split, and the concrete
`Direction 3` values are compared by `decide`.
-/

private theorem layerUp_ne_layerDown : Tile.Construction.Orientation.Side4.layerUp ≠
    Tile.Construction.Orientation.Side4.layerDown := by
  decide

private theorem layerUp_ne_towardBase (s : Tile.Construction.Orientation.Side4) :
    Tile.Construction.Orientation.Side4.layerUp ≠ s.towardBase := by cases s <;> decide

private theorem layerUp_ne_clockwise (s : Tile.Construction.Orientation.Side4) :
    Tile.Construction.Orientation.Side4.layerUp ≠ s.clockwise := by cases s <;> decide

private theorem layerUp_ne_counterclockwise (s : Tile.Construction.Orientation.Side4) :
    Tile.Construction.Orientation.Side4.layerUp ≠ s.counterclockwise := by cases s <;> decide

private theorem layerDown_ne_towardBase (s : Tile.Construction.Orientation.Side4) :
    Tile.Construction.Orientation.Side4.layerDown ≠ s.towardBase := by cases s <;> decide

private theorem layerDown_ne_clockwise (s : Tile.Construction.Orientation.Side4) :
    Tile.Construction.Orientation.Side4.layerDown ≠ s.clockwise := by cases s <;> decide

private theorem layerDown_ne_counterclockwise (s : Tile.Construction.Orientation.Side4) :
    Tile.Construction.Orientation.Side4.layerDown ≠ s.counterclockwise := by cases s <;> decide

private theorem towardBase_ne_towardCenter (s : Tile.Construction.Orientation.Side4) :
    s.towardBase ≠ s.towardCenter :=
  (Tile.Construction.Orientation.Side4.towardCenter_ne_towardBase s).symm

private theorem towardBase_ne_clockwise (s : Tile.Construction.Orientation.Side4) :
    s.towardBase ≠ s.clockwise := by cases s <;> decide

private theorem towardBase_ne_counterclockwise (s : Tile.Construction.Orientation.Side4) :
    s.towardBase ≠ s.counterclockwise := by cases s <;> decide

private theorem towardCenter_ne_clockwise (s : Tile.Construction.Orientation.Side4) :
    s.towardCenter ≠ s.clockwise := by cases s <;> decide

private theorem towardCenter_ne_counterclockwise (s : Tile.Construction.Orientation.Side4) :
    s.towardCenter ≠ s.counterclockwise := by cases s <;> decide

private theorem readDirection_ne_towardBase (s : Tile.Construction.Orientation.Side4) (b : Bool) :
    readDirection b ≠ s.towardBase := by cases b <;> cases s <;> decide

private theorem readDirection_ne_clockwise (s : Tile.Construction.Orientation.Side4) (b : Bool) :
    readDirection b ≠ s.clockwise := by cases b <;> cases s <;> decide

private theorem readDirection_ne_counterclockwise (s : Tile.Construction.Orientation.Side4)
    (b : Bool) :
    readDirection b ≠ s.counterclockwise := by cases b <;> cases s <;> decide

private theorem blockedDirection_ne_clockwise (s : Tile.Construction.Orientation.Side4) (b : Bool) :
    blockedDirection b ≠ s.clockwise := by cases b <;> cases s <;> decide

private theorem blockedDirection_ne_counterclockwise (s : Tile.Construction.Orientation.Side4)
    (b : Bool) :
    blockedDirection b ≠ s.counterclockwise := by
  cases b <;> cases s <;> decide

private theorem readDirection_true_ne_false :
    readDirection true ≠ readDirection false := by decide

/-! Opposite-face arithmetic for the sender/receiver bridge. -/

private theorem towardBase_opposite (s : Tile.Construction.Orientation.Side4) :
    s.towardBase.opposite = s.towardCenter := by simp

private theorem clockwise_opposite (s : Tile.Construction.Orientation.Side4) :
    s.clockwise.opposite = s.counterclockwise := rfl

private theorem counterclockwise_opposite (s : Tile.Construction.Orientation.Side4) :
    s.counterclockwise.opposite = s.clockwise := by simp

private theorem layerDown_opposite :
    Tile.Construction.Orientation.Side4.layerDown.opposite =
        Tile.Construction.Orientation.Side4.layerUp := rfl

private theorem blockedDirection_opposite (b : Bool) :
    (blockedDirection b).opposite = readDirection b := by cases b <;> rfl

@[simp]
private theorem blockedDirection_true :
    blockedDirection true = Tile.Construction.Orientation.Side4.layerUp := rfl

@[simp]
private theorem blockedDirection_false :
    blockedDirection false = Tile.Construction.Orientation.Side4.layerDown := rfl

/-- No grid face equals its own opposite: the sign flips. -/
private theorem opposite_ne_self (d : Geometry.Direction 3) :
    d.opposite ≠ d := by
  obtain ⟨axis, sign⟩ := d
  cases sign <;> intro h <;>
    simp [Geometry.Direction.opposite, Geometry.AxisSign.opposite] at h

/-! ## 3. The port tables

Every ledger seam appears exactly once as an out-port and once as an
in-port; static supports appear only as out-ports.  Both tables are total on
all six faces of all endpoints, with `none` on every unlisted face.
-/

/-- In-port table: the glue an endpoint exposes on the single face that
*receives* its incoming seam.  Static controls and the center claim receive
nothing inside this fragment. -/
def inPort : Endpoint → Geometry.Direction 3 → Option RRGlue
  | .centerClaim _, _ => none
  | .selectorEntrance s, d =>
      if d = s.towardCenter then some .selectorSeam else none
  | .rr _ .overLift, d =>
      if d = Tile.Construction.Orientation.Side4.layerDown then some .centerLift else none
  | .rr s .overCross, d =>
      if d = s.towardCenter then some .liftCross else none
  | .rr s .overSide, d =>
      if d = s.clockwise then some .crossSide else none
  | .rr _ .returnHead, d =>
      if d = Tile.Construction.Orientation.Side4.layerUp then some .sideLand else none
  | .rr s .returnHub, d =>
      if d = s.towardCenter then some .returnWire else none
  | .rr s .payloadHub, d =>
      if d = s.counterclockwise then some .toPayload else none
  | .rr _ (.payloadRead bit), d =>
      if d = blockedDirection bit then some (.readBit bit) else none
  | .rr s (.payloadRejoin bit), d =>
      if d = s.counterclockwise then some (.rejoinBit bit) else none
  | .rr _ (.payloadCopy bit), d =>
      if d = readDirection bit then some (.copyBit bit) else none
  | .rr s .payloadEnd, d =>
      if d = s.towardCenter then some .endPayload else none
  | .rr s .selectorReady, d =>
      if d = s.counterclockwise then some .readySelector else none
  | .rr _ .returnGuard, _ => none
  | .rr _ .returnStop, _ => none
  | .rr _ (.payloadBlock _), _ => none
  | .rr _ .payloadGuard, _ => none

/-- Out-port table: the glue an endpoint exposes on each face on which it is
the *sender* of a directed seam, plus the static support faces.  The static
support glues never occur in `inPort`, so inside this fragment they bond to
nothing. -/
def outPort : Endpoint → Geometry.Direction 3 → Option RRGlue
  | .centerClaim _, d =>
      if d = Tile.Construction.Orientation.Side4.layerUp then some .centerLift else none
  | .selectorEntrance _, _ => none
  | .rr s .overLift, d =>
      if d = s.towardBase then some .liftCross else none
  | .rr s .overCross, d =>
      if d = s.counterclockwise then some .crossSide else none
  | .rr _ .overSide, d =>
      if d = Tile.Construction.Orientation.Side4.layerDown then some .sideLand else none
  | .rr s .returnHead, d =>
      if d = s.towardBase then some .returnWire
      else if d = s.clockwise then some .toPayload else none
  | .rr s .returnHub, d =>
      if d = s.towardBase then some .returnWire
      else if d = s.clockwise then some .toPayload else none
  | .rr s .payloadHub, d =>
      if d = readDirection false then some (.readBit false)
      else if d = readDirection true then some (.readBit true)
      else if d = s.towardBase then some .endPayload else none
  | .rr s (.payloadRead bit), d =>
      if d = s.clockwise then some (.rejoinBit bit) else none
  | .rr _ (.payloadRejoin bit), d =>
      if d = blockedDirection bit then some (.copyBit bit) else none
  | .rr s (.payloadCopy _), d =>
      if d = s.clockwise then some .toPayload else none
  | .rr s .payloadEnd, d =>
      if d = s.clockwise then some .readySelector else none
  | .rr s .selectorReady, d =>
      if d = s.towardBase then some .selectorSeam else none
  | .rr s .returnGuard, d =>
      if d = s.clockwise then some .guardSupport else none
  | .rr s .returnStop, d =>
      if d = s.towardBase then some .stopSupport else none
  | .rr _ (.payloadBlock bit), d =>
      if d = blockedDirection bit then some (.payloadBlockSupport bit)
      else none
  | .rr s .payloadGuard, d =>
      if d = s.towardBase then some .payloadGuardSupport else none

/-- The complete face table: the in-port when the face receives, otherwise
the out-port.  The disjointness lemma of §5 shows the priority never
matters. -/
def faceTable (e : Endpoint) (d : Geometry.Direction 3) : Option RRGlue :=
  match inPort e d with
  | some glue => some glue
  | none => outPort e d

/-- The total fixed-orientation protocol tile of an endpoint: its face table
tagged with its own side.  Unlisted faces are literally blank; boundary and
static roles will gain disjointly tagged counter/selector ports only in the
later global inventory. -/
def protocolTile (e : Endpoint) : TileType 3 (GluePort OrientedGlue) :=
  fun d => (faceTable e d).map fun glue => ⟨e.side, glue⟩

/-! Face-table plumbing: the three ways to read the priority match. -/

private theorem faceTable_eq_some {e : Endpoint} {d : Geometry.Direction 3}
    {g : RRGlue} (h : faceTable e d = some g) :
    inPort e d = some g ∨ outPort e d = some g := by
  unfold faceTable at h
  split at h
  · next g' hin => exact Or.inl (hin.trans h)
  · exact Or.inr h

private theorem faceTable_of_inPort {e : Endpoint} {d : Geometry.Direction 3}
    {g : RRGlue} (hin : inPort e d = some g) : faceTable e d = some g := by
  unfold faceTable
  rw [hin]

private theorem protocolTile_eq_some {e : Endpoint}
    {d : Geometry.Direction 3} {og : OrientedGlue}
    (h : protocolTile e d = some og) :
    ∃ g, faceTable e d = some g ∧ og = ⟨e.side, g⟩ := by
  unfold protocolTile at h
  cases hf : faceTable e d with
  | none => rw [hf] at h; exact absurd h (by simp)
  | some g => rw [hf] at h; exact ⟨g, rfl, (Option.some.inj h).symm⟩

private theorem protocolTile_of_faceTable {e : Endpoint}
    {d : Geometry.Direction 3} {g : RRGlue} (h : faceTable e d = some g) :
    protocolTile e d = some ⟨e.side, g⟩ := by
  unfold protocolTile
  rw [h]
  rfl

private theorem protocolTile_of_faceTable_none {e : Endpoint}
    {d : Geometry.Direction 3} (h : faceTable e d = none) :
    protocolTile e d = none := by
  unfold protocolTile
  rw [h]
  rfl

/-! ## 4. Receiver map and sender specification

`receiverPort` is the physical mirror of the ledger's functional receiver
table: for each oriented glue, the unique endpoint and face receiving it, or
`none` for the static support glues.  `SenderSpec` lists the finitely many
senders of each glue together with the single face on which it is ever
sent.  Both are independent finite data, audited against the port tables by
the inversion lemmas of §5.
-/

/-- The unique in-port of each glue: receiving endpoint and receiving face.
Support glues have no receiver inside this fragment. -/
def receiverPort (s : Tile.Construction.Orientation.Side4) :
    RRGlue → Option (Endpoint × Geometry.Direction 3)
  | .centerLift => some (.rr s .overLift, Tile.Construction.Orientation.Side4.layerDown)
  | .liftCross => some (.rr s .overCross, s.towardCenter)
  | .crossSide => some (.rr s .overSide, s.clockwise)
  | .sideLand => some (.rr s .returnHead, Tile.Construction.Orientation.Side4.layerUp)
  | .returnWire => some (.rr s .returnHub, s.towardCenter)
  | .toPayload => some (.rr s .payloadHub, s.counterclockwise)
  | .readBit bit => some (.rr s (.payloadRead bit), blockedDirection bit)
  | .rejoinBit bit => some (.rr s (.payloadRejoin bit), s.counterclockwise)
  | .copyBit bit => some (.rr s (.payloadCopy bit), readDirection bit)
  | .endPayload => some (.rr s .payloadEnd, s.towardCenter)
  | .readySelector => some (.rr s .selectorReady, s.counterclockwise)
  | .selectorSeam => some (.selectorEntrance s, s.towardCenter)
  | .guardSupport => none
  | .stopSupport => none
  | .payloadBlockSupport _ => none
  | .payloadGuardSupport => none

/-- The sender specification of each glue: which side-`s` endpoints may send
it, always on one fixed face.  `returnWire` has the two lane senders, and
`toPayload` records the intentional common receiver class — the head, the
hub, and every `payloadCopy bit` hand the same seam to the next
`payloadHub`.  This multiplicity lives here, in the audited specification,
exactly as it lives in the ledger; it is not hidden by renaming. -/
def SenderSpec (s : Tile.Construction.Orientation.Side4) :
    RRGlue → Endpoint → Geometry.Direction 3 → Prop
  | .centerLift => fun e d => e = .centerClaim s ∧ d = Tile.Construction.Orientation.Side4.layerUp
  | .liftCross => fun e d => e = .rr s .overLift ∧ d = s.towardBase
  | .crossSide => fun e d => e = .rr s .overCross ∧ d = s.counterclockwise
  | .sideLand => fun e d => e = .rr s .overSide ∧ d = Tile.Construction.Orientation.Side4.layerDown
  | .returnWire => fun e d =>
      (e = .rr s .returnHead ∨ e = .rr s .returnHub) ∧ d = s.towardBase
  | .toPayload => fun e d =>
      (e = .rr s .returnHead ∨ e = .rr s .returnHub ∨
        ∃ bit, e = .rr s (.payloadCopy bit)) ∧ d = s.clockwise
  | .readBit bit => fun e d =>
      e = .rr s .payloadHub ∧ d = readDirection bit
  | .rejoinBit bit => fun e d =>
      e = .rr s (.payloadRead bit) ∧ d = s.clockwise
  | .copyBit bit => fun e d =>
      e = .rr s (.payloadRejoin bit) ∧ d = blockedDirection bit
  | .endPayload => fun e d => e = .rr s .payloadHub ∧ d = s.towardBase
  | .readySelector => fun e d => e = .rr s .payloadEnd ∧ d = s.clockwise
  | .selectorSeam => fun e d => e = .rr s .selectorReady ∧ d = s.towardBase
  | .guardSupport => fun e d => e = .rr s .returnGuard ∧ d = s.clockwise
  | .stopSupport => fun e d => e = .rr s .returnStop ∧ d = s.towardBase
  | .payloadBlockSupport bit => fun e d =>
      e = .rr s (.payloadBlock bit) ∧ d = blockedDirection bit
  | .payloadGuardSupport => fun e d =>
      e = .rr s .payloadGuard ∧ d = s.towardBase

/-! ## 5. Port inversions

Each lemma splits the finitely many endpoint constructors and the if-chain
of the corresponding table row.  The invariant consumed throughout is that
the tables of §3 list every seam of the grammar exactly once: each in-port
row names the unique receiver pair of its glue, and each out-port row obeys
the sender specification of its glue.
-/

/-- Every in-port is the unique receiver listed by `receiverPort`. -/
private theorem inPort_eq_some :
    ∀ {e : Endpoint} {d : Geometry.Direction 3} {g : RRGlue},
      inPort e d = some g → receiverPort e.side g = some (e, d) := by
  intro e d g h
  cases e with
  | centerClaim s => exact absurd h (by simp [inPort])
  | selectorEntrance s =>
      simp only [inPort] at h
      split at h
      · next hd => cases h; subst hd; rfl
      · exact absurd h (by simp)
  | rr s role =>
      cases role with
      | returnGuard => exact absurd h (by simp [inPort])
      | returnStop => exact absurd h (by simp [inPort])
      | payloadBlock bit => exact absurd h (by simp [inPort])
      | payloadGuard => exact absurd h (by simp [inPort])
      | overLift =>
          simp only [inPort] at h
          split at h
          · next hd => cases h; subst hd; rfl
          · exact absurd h (by simp)
      | overCross =>
          simp only [inPort] at h
          split at h
          · next hd => cases h; subst hd; rfl
          · exact absurd h (by simp)
      | overSide =>
          simp only [inPort] at h
          split at h
          · next hd => cases h; subst hd; rfl
          · exact absurd h (by simp)
      | returnHead =>
          simp only [inPort] at h
          split at h
          · next hd => cases h; subst hd; rfl
          · exact absurd h (by simp)
      | returnHub =>
          simp only [inPort] at h
          split at h
          · next hd => cases h; subst hd; rfl
          · exact absurd h (by simp)
      | payloadHub =>
          simp only [inPort] at h
          split at h
          · next hd => cases h; subst hd; rfl
          · exact absurd h (by simp)
      | payloadRead bit =>
          simp only [inPort] at h
          split at h
          · next hd => cases h; subst hd; rfl
          · exact absurd h (by simp)
      | payloadRejoin bit =>
          simp only [inPort] at h
          split at h
          · next hd => cases h; subst hd; rfl
          · exact absurd h (by simp)
      | payloadCopy bit =>
          simp only [inPort] at h
          split at h
          · next hd => cases h; subst hd; rfl
          · exact absurd h (by simp)
      | payloadEnd =>
          simp only [inPort] at h
          split at h
          · next hd => cases h; subst hd; rfl
          · exact absurd h (by simp)
      | selectorReady =>
          simp only [inPort] at h
          split at h
          · next hd => cases h; subst hd; rfl
          · exact absurd h (by simp)

/-- Every out-port satisfies the sender specification of its glue. -/
private theorem outPort_eq_some :
    ∀ {e : Endpoint} {d : Geometry.Direction 3} {g : RRGlue},
      outPort e d = some g → SenderSpec e.side g e d := by
  intro e d g h
  cases e with
  | selectorEntrance s => exact absurd h (by simp [outPort])
  | centerClaim s =>
      simp only [outPort] at h
      split at h
      · next hd => cases h; exact ⟨rfl, hd⟩
      · exact absurd h (by simp)
  | rr s role =>
      cases role with
      | overLift =>
          simp only [outPort] at h
          split at h
          · next hd => cases h; exact ⟨rfl, hd⟩
          · exact absurd h (by simp)
      | overCross =>
          simp only [outPort] at h
          split at h
          · next hd => cases h; exact ⟨rfl, hd⟩
          · exact absurd h (by simp)
      | overSide =>
          simp only [outPort] at h
          split at h
          · next hd => cases h; exact ⟨rfl, hd⟩
          · exact absurd h (by simp)
      | returnHead =>
          simp only [outPort] at h
          split at h
          · next hd => cases h; exact ⟨Or.inl rfl, hd⟩
          · split at h
            · next hd => cases h; exact ⟨Or.inl rfl, hd⟩
            · exact absurd h (by simp)
      | returnHub =>
          simp only [outPort] at h
          split at h
          · next hd => cases h; exact ⟨Or.inr rfl, hd⟩
          · split at h
            · next hd => cases h; exact ⟨Or.inr (Or.inl rfl), hd⟩
            · exact absurd h (by simp)
      | payloadHub =>
          simp only [outPort] at h
          split at h
          · next hd => cases h; exact ⟨rfl, hd⟩
          · split at h
            · next hd => cases h; exact ⟨rfl, hd⟩
            · split at h
              · next hd => cases h; exact ⟨rfl, hd⟩
              · exact absurd h (by simp)
      | payloadRead bit =>
          simp only [outPort] at h
          split at h
          · next hd => cases h; exact ⟨rfl, hd⟩
          · exact absurd h (by simp)
      | payloadRejoin bit =>
          simp only [outPort] at h
          split at h
          · next hd => cases h; exact ⟨rfl, hd⟩
          · exact absurd h (by simp)
      | payloadCopy bit =>
          simp only [outPort] at h
          split at h
          · next hd => cases h; exact ⟨Or.inr (Or.inr ⟨bit, rfl⟩), hd⟩
          · exact absurd h (by simp)
      | payloadEnd =>
          simp only [outPort] at h
          split at h
          · next hd => cases h; exact ⟨rfl, hd⟩
          · exact absurd h (by simp)
      | selectorReady =>
          simp only [outPort] at h
          split at h
          · next hd => cases h; exact ⟨rfl, hd⟩
          · exact absurd h (by simp)
      | returnGuard =>
          simp only [outPort] at h
          split at h
          · next hd => cases h; exact ⟨rfl, hd⟩
          · exact absurd h (by simp)
      | returnStop =>
          simp only [outPort] at h
          split at h
          · next hd => cases h; exact ⟨rfl, hd⟩
          · exact absurd h (by simp)
      | payloadBlock bit =>
          simp only [outPort] at h
          split at h
          · next hd => cases h; exact ⟨rfl, hd⟩
          · exact absurd h (by simp)
      | payloadGuard =>
          simp only [outPort] at h
          split at h
          · next hd => cases h; exact ⟨rfl, hd⟩
          · exact absurd h (by simp)

/-- Any two senders of one glue use the same face: the direction component
of `SenderSpec` is a fixed expression for every glue. -/
private theorem senderSpec_direction_eq {s : Tile.Construction.Orientation.Side4} {g : RRGlue}
    {e e' : Endpoint} {d d' : Geometry.Direction 3}
    (h : SenderSpec s g e d) (h' : SenderSpec s g e' d') : d = d' := by
  cases g <;> exact h.2.trans h'.2.symm

/-- In- and out-ports of one endpoint never share a face: every receiving
face is frame-distinct from every sending face of the same role. -/
private theorem outPort_inPort_disjoint :
    ∀ {e : Endpoint} {d : Geometry.Direction 3} {g : RRGlue},
      outPort e d = some g → inPort e d = none := by
  intro e d g h
  cases e with
  | centerClaim s => rfl
  | selectorEntrance s => exact absurd h (by simp [outPort])
  | rr s role =>
      cases role with
      | overLift =>
          simp only [outPort] at h
          split at h
          · next hd =>
              subst hd
              simp only [inPort]
              rw [if_neg ((layerDown_ne_towardBase s).symm)]
          · exact absurd h (by simp)
      | overCross =>
          simp only [outPort] at h
          split at h
          · next hd =>
              subst hd
              simp only [inPort]
              rw [if_neg ((towardCenter_ne_counterclockwise s).symm)]
          · exact absurd h (by simp)
      | overSide =>
          simp only [outPort] at h
          split at h
          · next hd =>
              subst hd
              simp only [inPort]
              rw [if_neg (layerDown_ne_clockwise s)]
          · exact absurd h (by simp)
      | returnHead =>
          simp only [outPort] at h
          split at h
          · next hd =>
              subst hd
              simp only [inPort]
              rw [if_neg ((layerUp_ne_towardBase s).symm)]
          · split at h
            · next hd =>
                subst hd
                simp only [inPort]
                rw [if_neg ((layerUp_ne_clockwise s).symm)]
            · exact absurd h (by simp)
      | returnHub =>
          simp only [outPort] at h
          split at h
          · next hd =>
              subst hd
              simp only [inPort]
              rw [if_neg (towardBase_ne_towardCenter s)]
          · split at h
            · next hd =>
                subst hd
                simp only [inPort]
                rw [if_neg ((towardCenter_ne_clockwise s).symm)]
            · exact absurd h (by simp)
      | payloadHub =>
          simp only [outPort] at h
          split at h
          · next hd =>
              subst hd
              simp only [inPort]
              rw [if_neg (readDirection_ne_counterclockwise s false)]
          · split at h
            · next hd =>
                subst hd
                simp only [inPort]
                rw [if_neg (readDirection_ne_counterclockwise s true)]
            · split at h
              · next hd =>
                  subst hd
                  simp only [inPort]
                  rw [if_neg (towardBase_ne_counterclockwise s)]
              · exact absurd h (by simp)
      | payloadRead bit =>
          simp only [outPort] at h
          split at h
          · next hd =>
              subst hd
              simp only [inPort]
              rw [if_neg ((blockedDirection_ne_clockwise s bit).symm)]
          · exact absurd h (by simp)
      | payloadRejoin bit =>
          simp only [outPort] at h
          split at h
          · next hd =>
              subst hd
              simp only [inPort]
              rw [if_neg (blockedDirection_ne_counterclockwise s bit)]
          · exact absurd h (by simp)
      | payloadCopy bit =>
          simp only [outPort] at h
          split at h
          · next hd =>
              subst hd
              simp only [inPort]
              rw [if_neg ((readDirection_ne_clockwise s bit).symm)]
          · exact absurd h (by simp)
      | payloadEnd =>
          simp only [outPort] at h
          split at h
          · next hd =>
              subst hd
              simp only [inPort]
              rw [if_neg ((towardCenter_ne_clockwise s).symm)]
          · exact absurd h (by simp)
      | selectorReady =>
          simp only [outPort] at h
          split at h
          · next hd =>
              subst hd
              simp only [inPort]
              rw [if_neg (towardBase_ne_counterclockwise s)]
          · exact absurd h (by simp)
      | returnGuard => rfl
      | returnStop => rfl
      | payloadBlock bit => rfl
      | payloadGuard => rfl

private theorem faceTable_of_outPort {e : Endpoint}
    {d : Geometry.Direction 3} {g : RRGlue} (hout : outPort e d = some g) :
    faceTable e d = some g := by
  unfold faceTable
  rw [outPort_inPort_disjoint hout]
  exact hout

/-! ## 6. Ledger completeness

Every directed edge of the frozen ledger is realized by the port tables:
the sender's out-port carries the grammar glue in the seam direction, and
the receiver's in-port carries the same glue on the opposite face.
-/

/-- Every `ForwardBond` edge has matching out- and in-ports with the glue
prescribed by the the source analysis grammar. -/
private theorem forward_ports {a b : Endpoint} {d : Geometry.Direction 3}
    (h : ForwardBond a b d) :
    ∃ g, outPort a d = some g ∧ inPort b d.opposite = some g := by
  cases h with
  | center_over s =>
      exact ⟨.centerLift, rfl, rfl⟩
  | over_lift_cross s =>
      refine ⟨.liftCross, ?_, ?_⟩
      · simp only [outPort]
        rw [if_pos trivial]
      · simp only [inPort]
        rw [if_pos (towardBase_opposite s)]
  | over_cross_side s =>
      refine ⟨.crossSide, ?_, ?_⟩
      · simp only [outPort]
        rw [if_pos trivial]
      · simp only [inPort]
        rw [if_pos (counterclockwise_opposite s)]
  | over_side_land s =>
      exact ⟨.sideLand, rfl, rfl⟩
  | return_head_straight s =>
      refine ⟨.returnWire, ?_, ?_⟩
      · simp only [outPort]
        rw [if_pos trivial]
      · simp only [inPort]
        rw [if_pos (towardBase_opposite s)]
  | return_hub_straight s =>
      refine ⟨.returnWire, ?_, ?_⟩
      · simp only [outPort]
        rw [if_pos trivial]
      · simp only [inPort]
        rw [if_pos (towardBase_opposite s)]
  | return_head_turn s =>
      refine ⟨.toPayload, ?_, ?_⟩
      · simp only [outPort]
        rw [if_neg ((towardBase_ne_clockwise s).symm), if_pos trivial]
      · simp only [inPort]
        rw [if_pos (clockwise_opposite s)]
  | return_hub_turn s =>
      refine ⟨.toPayload, ?_, ?_⟩
      · simp only [outPort]
        rw [if_neg ((towardBase_ne_clockwise s).symm), if_pos trivial]
      · simp only [inPort]
        rw [if_pos (clockwise_opposite s)]
  | payload_read s bit =>
      refine ⟨.readBit bit, ?_, ?_⟩
      · cases bit <;> rfl
      · cases bit <;> rfl
  | payload_end s =>
      refine ⟨.endPayload, ?_, ?_⟩
      · simp only [outPort]
        rw [if_neg ((readDirection_ne_towardBase s false).symm),
          if_neg ((readDirection_ne_towardBase s true).symm), if_pos trivial]
      · simp only [inPort]
        rw [if_pos (towardBase_opposite s)]
  | read_rejoin s bit =>
      refine ⟨.rejoinBit bit, ?_, ?_⟩
      · simp only [outPort]
        rw [if_pos trivial]
      · simp only [inPort]
        rw [if_pos (clockwise_opposite s)]
  | rejoin_copy s bit =>
      refine ⟨.copyBit bit, ?_, ?_⟩
      · simp only [outPort]
        rw [if_pos trivial]
      · simp only [inPort]
        rw [if_pos (blockedDirection_opposite bit)]
  | copy_next s bit =>
      refine ⟨.toPayload, ?_, ?_⟩
      · simp only [outPort]
        rw [if_pos trivial]
      · simp only [inPort]
        rw [if_pos (clockwise_opposite s)]
  | end_ready s =>
      refine ⟨.readySelector, ?_, ?_⟩
      · simp only [outPort]
        rw [if_pos trivial]
      · simp only [inPort]
        rw [if_pos (clockwise_opposite s)]
  | ready_selector s =>
      refine ⟨.selectorSeam, ?_, ?_⟩
      · simp only [outPort]
        rw [if_pos trivial]
      · simp only [inPort]
        rw [if_pos (towardBase_opposite s)]

/-- Tile-level completeness: a ledger edge puts one common oriented glue on
the sender's face and the receiver's opposite face. -/
theorem ForwardBond.protocolTile_ports {a b : Endpoint}
    {d : Geometry.Direction 3} (h : ForwardBond a b d) :
    ∃ g : RRGlue, protocolTile a d = some ⟨a.side, g⟩ ∧
      protocolTile b d.opposite = some ⟨a.side, g⟩ := by
  obtain ⟨g, hout, hin⟩ := forward_ports h
  refine ⟨g, protocolTile_of_faceTable (faceTable_of_outPort hout), ?_⟩
  rw [h.side_eq]
  exact protocolTile_of_faceTable (faceTable_of_inPort hin)

/-! ## 7. The sender/receiver bridge and soundness

The bridge turns one audited sender and the audited receiver of a common
glue into the ledger edge between them, with the two faces exactly
opposite.  Soundness then classifies each of the two positive faces as in-
or out-port: the mixed cases produce the two `AllowedBond` orientations, and
the pure cases collapse to a face equal to its own opposite.
-/

/-- For every seam glue, any specified sender and the unique receiver form a
`ForwardBond` in the sender's direction, and the receiving face is exactly
the opposite face.  Support glues have no receiver, so no case arises. -/
private theorem senderSpec_receiver_bond {s : Tile.Construction.Orientation.Side4} {g : RRGlue}
    {sender receiver : Endpoint} {d f : Geometry.Direction 3}
    (hsend : SenderSpec s g sender d)
    (hrecv : receiverPort s g = some (receiver, f)) :
    ForwardBond sender receiver d ∧ f = d.opposite := by
  cases g with
  | centerLift =>
      obtain ⟨rfl, rfl⟩ := hsend
      simp only [receiverPort, Option.some.injEq, Prod.mk.injEq] at hrecv
      obtain ⟨rfl, rfl⟩ := hrecv
      exact ⟨.center_over s, rfl⟩
  | liftCross =>
      obtain ⟨rfl, rfl⟩ := hsend
      simp only [receiverPort, Option.some.injEq, Prod.mk.injEq] at hrecv
      obtain ⟨rfl, rfl⟩ := hrecv
      exact ⟨.over_lift_cross s, (towardBase_opposite s).symm⟩
  | crossSide =>
      obtain ⟨rfl, rfl⟩ := hsend
      simp only [receiverPort, Option.some.injEq, Prod.mk.injEq] at hrecv
      obtain ⟨rfl, rfl⟩ := hrecv
      exact ⟨.over_cross_side s, (counterclockwise_opposite s).symm⟩
  | sideLand =>
      obtain ⟨rfl, rfl⟩ := hsend
      simp only [receiverPort, Option.some.injEq, Prod.mk.injEq] at hrecv
      obtain ⟨rfl, rfl⟩ := hrecv
      exact ⟨.over_side_land s, rfl⟩
  | returnWire =>
      obtain ⟨hsender, rfl⟩ := hsend
      simp only [receiverPort, Option.some.injEq, Prod.mk.injEq] at hrecv
      obtain ⟨rfl, rfl⟩ := hrecv
      refine ⟨?_, (towardBase_opposite s).symm⟩
      rcases hsender with rfl | rfl
      · exact .return_head_straight s
      · exact .return_hub_straight s
  | toPayload =>
      obtain ⟨hsender, rfl⟩ := hsend
      simp only [receiverPort, Option.some.injEq, Prod.mk.injEq] at hrecv
      obtain ⟨rfl, rfl⟩ := hrecv
      refine ⟨?_, rfl⟩
      rcases hsender with rfl | rfl | ⟨bit, rfl⟩
      · exact .return_head_turn s
      · exact .return_hub_turn s
      · exact .copy_next s bit
  | readBit bit =>
      obtain ⟨rfl, rfl⟩ := hsend
      simp only [receiverPort, Option.some.injEq, Prod.mk.injEq] at hrecv
      obtain ⟨rfl, rfl⟩ := hrecv
      exact ⟨.payload_read s bit, rfl⟩
  | rejoinBit bit =>
      obtain ⟨rfl, rfl⟩ := hsend
      simp only [receiverPort, Option.some.injEq, Prod.mk.injEq] at hrecv
      obtain ⟨rfl, rfl⟩ := hrecv
      exact ⟨.read_rejoin s bit, rfl⟩
  | copyBit bit =>
      obtain ⟨rfl, rfl⟩ := hsend
      simp only [receiverPort, Option.some.injEq, Prod.mk.injEq] at hrecv
      obtain ⟨rfl, rfl⟩ := hrecv
      exact ⟨.rejoin_copy s bit, (blockedDirection_opposite bit).symm⟩
  | endPayload =>
      obtain ⟨rfl, rfl⟩ := hsend
      simp only [receiverPort, Option.some.injEq, Prod.mk.injEq] at hrecv
      obtain ⟨rfl, rfl⟩ := hrecv
      exact ⟨.payload_end s, (towardBase_opposite s).symm⟩
  | readySelector =>
      obtain ⟨rfl, rfl⟩ := hsend
      simp only [receiverPort, Option.some.injEq, Prod.mk.injEq] at hrecv
      obtain ⟨rfl, rfl⟩ := hrecv
      exact ⟨.end_ready s, rfl⟩
  | selectorSeam =>
      obtain ⟨rfl, rfl⟩ := hsend
      simp only [receiverPort, Option.some.injEq, Prod.mk.injEq] at hrecv
      obtain ⟨rfl, rfl⟩ := hrecv
      exact ⟨.ready_selector s, (towardBase_opposite s).symm⟩
  | guardSupport => exact absurd hrecv (by simp [receiverPort])
  | stopSupport => exact absurd hrecv (by simp [receiverPort])
  | payloadBlockSupport bit => exact absurd hrecv (by simp [receiverPort])
  | payloadGuardSupport => exact absurd hrecv (by simp [receiverPort])

/-- Soundness: a common oriented glue on two abutting faces forces a ledger
edge in one of the two orientations. -/
private theorem allowedBond_of_faces {a b : Endpoint}
    {d : Geometry.Direction 3} {og : OrientedGlue}
    (ha : protocolTile a d = some og)
    (hb : protocolTile b d.opposite = some og) :
    AllowedBond a b d := by
  obtain ⟨ga, hfa, hogA⟩ := protocolTile_eq_some ha
  obtain ⟨gb, hfb, hogB⟩ := protocolTile_eq_some hb
  rw [hogA, OrientedGlue.mk.injEq] at hogB
  obtain ⟨hside, hglue⟩ := hogB
  subst hglue
  rcases faceTable_eq_some hfa with hinA | houtA <;>
    rcases faceTable_eq_some hfb with hinB | houtB
  · have hA := inPort_eq_some hinA
    have hB := inPort_eq_some hinB
    rw [← hside] at hB
    rw [hA, Option.some.injEq, Prod.mk.injEq] at hB
    exact absurd hB.2 (opposite_ne_self d).symm
  · have hA := inPort_eq_some hinA
    have hB := outPort_eq_some houtB
    rw [← hside] at hB
    obtain ⟨hbond, -⟩ := senderSpec_receiver_bond hB hA
    exact Or.inr hbond
  · have hA := outPort_eq_some houtA
    have hB := inPort_eq_some hinB
    rw [← hside] at hB
    obtain ⟨hbond, -⟩ := senderSpec_receiver_bond hA hB
    exact Or.inl hbond
  · have hA := outPort_eq_some houtA
    have hB := outPort_eq_some houtB
    rw [← hside] at hB
    exact absurd (senderSpec_direction_eq hA hB) (opposite_ne_self d).symm

/-! ## 8. The main equivalence and physical receiver uniqueness -/

/-- **Main certificate.**  Positive strength-one bonding between two
protocol tiles on an oriented face is equivalent to the frozen independent
ledger `AllowedBond`.  Forward: a positive standard-glue bond exposes one
common oriented glue on the two abutting faces, and §7 classifies it.
Backward: a ledger edge realizes its grammar glue on both faces by §6, and
matching glues bind with strength one. -/
theorem bondStrength_pos_iff_allowedBond (a b : Endpoint)
    (d : Geometry.Direction 3) :
    0 < bondStrength physics.interactionLaw (protocolTile a)
        (protocolTile b) d ↔ AllowedBond a b d := by
  constructor
  · intro hpos
    have hbond : 0 < physics.bond (protocolTile a d)
        (protocolTile b d.opposite) := hpos
    obtain ⟨og, hfa, hfb, -⟩ := (physics.bond_pos_iff _ _).mp hbond
    exact allowedBond_of_faces hfa hfb
  · rintro (h | h)
    · obtain ⟨g, hfa, hfb⟩ := h.protocolTile_ports
      show 0 < physics.bond (protocolTile a d) (protocolTile b d.opposite)
      rw [hfa, hfb, GluePhysics.bond_same]
      exact Nat.one_pos
    · obtain ⟨g, hfb, hfa⟩ := h.protocolTile_ports
      rw [Geometry.Direction.opposite_opposite] at hfa
      show 0 < physics.bond (protocolTile a d) (protocolTile b d.opposite)
      rw [hfa, hfb, GluePhysics.bond_same]
      exact Nat.one_pos

/-- **Physical receiver uniqueness.**  On an active directed output face of
the ledger, every protocol tile that bonds positively is the tile of the
unique ledger receiver.  The forward case is `ForwardBond.receiver_unique`
through the main equivalence; the backward case would make the active
output face simultaneously an in-port, contradicting §5 disjointness. -/
theorem physical_receiver_unique {source first second : Endpoint}
    {direction : Geometry.Direction 3}
    (hledger : ForwardBond source first direction)
    (hbond : 0 < bondStrength physics.interactionLaw (protocolTile source)
      (protocolTile second) direction) :
    second = first := by
  rcases (bondStrength_pos_iff_allowedBond source second direction).mp hbond
    with hfwd | hback
  · exact (hledger.receiver_unique hfwd).symm
  · obtain ⟨g₂, -, hin⟩ := forward_ports hback
    rw [Geometry.Direction.opposite_opposite] at hin
    obtain ⟨g₁, hout, -⟩ := forward_ports hledger
    rw [outPort_inPort_disjoint hout] at hin
    exact absurd hin (by simp)

/-! ## 9. The exact finite inventory

Every endpoint is recovered from its tile by one distinguished anchor face:
the unique receiving face of the dynamic roles, and the unique support or
claim face of the sender-only roles.  Injectivity splits the endpoint
constructors once and inverts the anchor through §5.
-/

/-- Distinct endpoints have distinct protocol tiles.  The consumed finite
invariant: each dynamic role is the unique receiver of its incoming glue at
its receiving face, and each sender-only role is the unique sender of its
glue, whose receiving face (if any) differs from its sending face. -/
theorem protocolTile_injective : Function.Injective protocolTile := by
  intro a b hab
  cases a with
  | centerClaim s =>
      have hval : protocolTile b Tile.Construction.Orientation.Side4.layerUp =
          some ⟨s, .centerLift⟩ := by
        rw [← hab]
        exact protocolTile_of_faceTable
          (faceTable_of_outPort (by simp [outPort]))
      obtain ⟨g', hft, hog⟩ := protocolTile_eq_some hval
      rw [OrientedGlue.mk.injEq] at hog
      obtain ⟨hside, hglue⟩ := hog
      subst hglue
      rcases faceTable_eq_some hft with hin | hout
      · have hrec := inPort_eq_some hin
        rw [← hside] at hrec
        simp only [receiverPort] at hrec
        exact absurd (congrArg Prod.snd (Option.some.inj hrec)).symm
          layerUp_ne_layerDown
      · have hspec := outPort_eq_some hout
        rw [← hside] at hspec
        obtain ⟨rfl, -⟩ := hspec
        rfl
  | selectorEntrance s =>
      have hval : protocolTile b s.towardCenter =
          some ⟨s, .selectorSeam⟩ := by
        rw [← hab]
        exact protocolTile_of_faceTable
          (faceTable_of_inPort (by simp [inPort]))
      obtain ⟨g', hft, hog⟩ := protocolTile_eq_some hval
      rw [OrientedGlue.mk.injEq] at hog
      obtain ⟨hside, hglue⟩ := hog
      subst hglue
      rcases faceTable_eq_some hft with hin | hout
      · have hrec := inPort_eq_some hin
        rw [← hside] at hrec
        simp only [receiverPort] at hrec
        exact congrArg Prod.fst (Option.some.inj hrec)
      · have hspec := outPort_eq_some hout
        rw [← hside] at hspec
        obtain ⟨-, hd⟩ := hspec
        exact absurd hd (Tile.Construction.Orientation.Side4.towardCenter_ne_towardBase s)
  | rr s role =>
      cases role with
      | overLift =>
          have hval : protocolTile b Tile.Construction.Orientation.Side4.layerDown =
              some ⟨s, .centerLift⟩ := by
            rw [← hab]
            exact protocolTile_of_faceTable
              (faceTable_of_inPort (by simp [inPort]))
          obtain ⟨g', hft, hog⟩ := protocolTile_eq_some hval
          rw [OrientedGlue.mk.injEq] at hog
          obtain ⟨hside, hglue⟩ := hog
          subst hglue
          rcases faceTable_eq_some hft with hin | hout
          · have hrec := inPort_eq_some hin
            rw [← hside] at hrec
            simp only [receiverPort] at hrec
            exact congrArg Prod.fst (Option.some.inj hrec)
          · have hspec := outPort_eq_some hout
            rw [← hside] at hspec
            obtain ⟨-, hd⟩ := hspec
            exact absurd hd.symm layerUp_ne_layerDown
      | overCross =>
          have hval : protocolTile b s.towardCenter =
              some ⟨s, .liftCross⟩ := by
            rw [← hab]
            exact protocolTile_of_faceTable
              (faceTable_of_inPort (by simp [inPort]))
          obtain ⟨g', hft, hog⟩ := protocolTile_eq_some hval
          rw [OrientedGlue.mk.injEq] at hog
          obtain ⟨hside, hglue⟩ := hog
          subst hglue
          rcases faceTable_eq_some hft with hin | hout
          · have hrec := inPort_eq_some hin
            rw [← hside] at hrec
            simp only [receiverPort] at hrec
            exact congrArg Prod.fst (Option.some.inj hrec)
          · have hspec := outPort_eq_some hout
            rw [← hside] at hspec
            obtain ⟨-, hd⟩ := hspec
            exact absurd hd (Tile.Construction.Orientation.Side4.towardCenter_ne_towardBase s)
      | overSide =>
          have hval : protocolTile b s.clockwise =
              some ⟨s, .crossSide⟩ := by
            rw [← hab]
            exact protocolTile_of_faceTable
              (faceTable_of_inPort (by simp [inPort]))
          obtain ⟨g', hft, hog⟩ := protocolTile_eq_some hval
          rw [OrientedGlue.mk.injEq] at hog
          obtain ⟨hside, hglue⟩ := hog
          subst hglue
          rcases faceTable_eq_some hft with hin | hout
          · have hrec := inPort_eq_some hin
            rw [← hside] at hrec
            simp only [receiverPort] at hrec
            exact congrArg Prod.fst (Option.some.inj hrec)
          · have hspec := outPort_eq_some hout
            rw [← hside] at hspec
            obtain ⟨-, hd⟩ := hspec
            exact absurd hd (Tile.Construction.Orientation.Side4.clockwise_ne_counterclockwise s)
      | returnHead =>
          have hval : protocolTile b Tile.Construction.Orientation.Side4.layerUp =
              some ⟨s, .sideLand⟩ := by
            rw [← hab]
            exact protocolTile_of_faceTable
              (faceTable_of_inPort (by simp [inPort]))
          obtain ⟨g', hft, hog⟩ := protocolTile_eq_some hval
          rw [OrientedGlue.mk.injEq] at hog
          obtain ⟨hside, hglue⟩ := hog
          subst hglue
          rcases faceTable_eq_some hft with hin | hout
          · have hrec := inPort_eq_some hin
            rw [← hside] at hrec
            simp only [receiverPort] at hrec
            exact congrArg Prod.fst (Option.some.inj hrec)
          · have hspec := outPort_eq_some hout
            rw [← hside] at hspec
            obtain ⟨-, hd⟩ := hspec
            exact absurd hd layerUp_ne_layerDown
      | returnHub =>
          have hval : protocolTile b s.towardCenter =
              some ⟨s, .returnWire⟩ := by
            rw [← hab]
            exact protocolTile_of_faceTable
              (faceTable_of_inPort (by simp [inPort]))
          obtain ⟨g', hft, hog⟩ := protocolTile_eq_some hval
          rw [OrientedGlue.mk.injEq] at hog
          obtain ⟨hside, hglue⟩ := hog
          subst hglue
          rcases faceTable_eq_some hft with hin | hout
          · have hrec := inPort_eq_some hin
            rw [← hside] at hrec
            simp only [receiverPort] at hrec
            exact congrArg Prod.fst (Option.some.inj hrec)
          · have hspec := outPort_eq_some hout
            rw [← hside] at hspec
            obtain ⟨-, hd⟩ := hspec
            exact absurd hd (Tile.Construction.Orientation.Side4.towardCenter_ne_towardBase s)
      | returnGuard =>
          have hval : protocolTile b s.clockwise =
              some ⟨s, .guardSupport⟩ := by
            rw [← hab]
            exact protocolTile_of_faceTable
              (faceTable_of_outPort (by simp [outPort]))
          obtain ⟨g', hft, hog⟩ := protocolTile_eq_some hval
          rw [OrientedGlue.mk.injEq] at hog
          obtain ⟨hside, hglue⟩ := hog
          subst hglue
          rcases faceTable_eq_some hft with hin | hout
          · have hrec := inPort_eq_some hin
            rw [← hside] at hrec
            exact absurd hrec (by simp [receiverPort])
          · have hspec := outPort_eq_some hout
            rw [← hside] at hspec
            obtain ⟨rfl, -⟩ := hspec
            rfl
      | returnStop =>
          have hval : protocolTile b s.towardBase =
              some ⟨s, .stopSupport⟩ := by
            rw [← hab]
            exact protocolTile_of_faceTable
              (faceTable_of_outPort (by simp [outPort]))
          obtain ⟨g', hft, hog⟩ := protocolTile_eq_some hval
          rw [OrientedGlue.mk.injEq] at hog
          obtain ⟨hside, hglue⟩ := hog
          subst hglue
          rcases faceTable_eq_some hft with hin | hout
          · have hrec := inPort_eq_some hin
            rw [← hside] at hrec
            exact absurd hrec (by simp [receiverPort])
          · have hspec := outPort_eq_some hout
            rw [← hside] at hspec
            obtain ⟨rfl, -⟩ := hspec
            rfl
      | payloadBlock bit =>
          have hval : protocolTile b (blockedDirection bit) =
              some ⟨s, .payloadBlockSupport bit⟩ := by
            rw [← hab]
            exact protocolTile_of_faceTable
              (faceTable_of_outPort (by simp [outPort]))
          obtain ⟨g', hft, hog⟩ := protocolTile_eq_some hval
          rw [OrientedGlue.mk.injEq] at hog
          obtain ⟨hside, hglue⟩ := hog
          subst hglue
          rcases faceTable_eq_some hft with hin | hout
          · have hrec := inPort_eq_some hin
            rw [← hside] at hrec
            exact absurd hrec (by simp [receiverPort])
          · have hspec := outPort_eq_some hout
            rw [← hside] at hspec
            obtain ⟨rfl, -⟩ := hspec
            rfl
      | payloadGuard =>
          have hval : protocolTile b s.towardBase =
              some ⟨s, .payloadGuardSupport⟩ := by
            rw [← hab]
            exact protocolTile_of_faceTable
              (faceTable_of_outPort (by simp [outPort]))
          obtain ⟨g', hft, hog⟩ := protocolTile_eq_some hval
          rw [OrientedGlue.mk.injEq] at hog
          obtain ⟨hside, hglue⟩ := hog
          subst hglue
          rcases faceTable_eq_some hft with hin | hout
          · have hrec := inPort_eq_some hin
            rw [← hside] at hrec
            exact absurd hrec (by simp [receiverPort])
          · have hspec := outPort_eq_some hout
            rw [← hside] at hspec
            obtain ⟨rfl, -⟩ := hspec
            rfl
      | payloadHub =>
          have hval : protocolTile b s.counterclockwise =
              some ⟨s, .toPayload⟩ := by
            rw [← hab]
            exact protocolTile_of_faceTable
              (faceTable_of_inPort (by simp [inPort]))
          obtain ⟨g', hft, hog⟩ := protocolTile_eq_some hval
          rw [OrientedGlue.mk.injEq] at hog
          obtain ⟨hside, hglue⟩ := hog
          subst hglue
          rcases faceTable_eq_some hft with hin | hout
          · have hrec := inPort_eq_some hin
            rw [← hside] at hrec
            simp only [receiverPort] at hrec
            exact congrArg Prod.fst (Option.some.inj hrec)
          · have hspec := outPort_eq_some hout
            rw [← hside] at hspec
            obtain ⟨-, hd⟩ := hspec
            exact absurd hd.symm (Tile.Construction.Orientation.Side4.clockwise_ne_counterclockwise
                s)
      | payloadRead bit =>
          have hval : protocolTile b (blockedDirection bit) =
              some ⟨s, .readBit bit⟩ := by
            rw [← hab]
            exact protocolTile_of_faceTable
              (faceTable_of_inPort (by simp [inPort]))
          obtain ⟨g', hft, hog⟩ := protocolTile_eq_some hval
          rw [OrientedGlue.mk.injEq] at hog
          obtain ⟨hside, hglue⟩ := hog
          subst hglue
          rcases faceTable_eq_some hft with hin | hout
          · have hrec := inPort_eq_some hin
            rw [← hside] at hrec
            simp only [receiverPort] at hrec
            exact congrArg Prod.fst (Option.some.inj hrec)
          · have hspec := outPort_eq_some hout
            rw [← hside] at hspec
            obtain ⟨-, hd⟩ := hspec
            exact absurd hd.symm (readDirection_ne_blockedDirection bit)
      | payloadRejoin bit =>
          have hval : protocolTile b s.counterclockwise =
              some ⟨s, .rejoinBit bit⟩ := by
            rw [← hab]
            exact protocolTile_of_faceTable
              (faceTable_of_inPort (by simp [inPort]))
          obtain ⟨g', hft, hog⟩ := protocolTile_eq_some hval
          rw [OrientedGlue.mk.injEq] at hog
          obtain ⟨hside, hglue⟩ := hog
          subst hglue
          rcases faceTable_eq_some hft with hin | hout
          · have hrec := inPort_eq_some hin
            rw [← hside] at hrec
            simp only [receiverPort] at hrec
            exact congrArg Prod.fst (Option.some.inj hrec)
          · have hspec := outPort_eq_some hout
            rw [← hside] at hspec
            obtain ⟨-, hd⟩ := hspec
            exact absurd hd.symm (Tile.Construction.Orientation.Side4.clockwise_ne_counterclockwise
                s)
      | payloadCopy bit =>
          have hval : protocolTile b (readDirection bit) =
              some ⟨s, .copyBit bit⟩ := by
            rw [← hab]
            exact protocolTile_of_faceTable
              (faceTable_of_inPort (by simp [inPort]))
          obtain ⟨g', hft, hog⟩ := protocolTile_eq_some hval
          rw [OrientedGlue.mk.injEq] at hog
          obtain ⟨hside, hglue⟩ := hog
          subst hglue
          rcases faceTable_eq_some hft with hin | hout
          · have hrec := inPort_eq_some hin
            rw [← hside] at hrec
            simp only [receiverPort] at hrec
            exact congrArg Prod.fst (Option.some.inj hrec)
          · have hspec := outPort_eq_some hout
            rw [← hside] at hspec
            obtain ⟨-, hd⟩ := hspec
            exact absurd hd (readDirection_ne_blockedDirection bit)
      | payloadEnd =>
          have hval : protocolTile b s.towardCenter =
              some ⟨s, .endPayload⟩ := by
            rw [← hab]
            exact protocolTile_of_faceTable
              (faceTable_of_inPort (by simp [inPort]))
          obtain ⟨g', hft, hog⟩ := protocolTile_eq_some hval
          rw [OrientedGlue.mk.injEq] at hog
          obtain ⟨hside, hglue⟩ := hog
          subst hglue
          rcases faceTable_eq_some hft with hin | hout
          · have hrec := inPort_eq_some hin
            rw [← hside] at hrec
            simp only [receiverPort] at hrec
            exact congrArg Prod.fst (Option.some.inj hrec)
          · have hspec := outPort_eq_some hout
            rw [← hside] at hspec
            obtain ⟨-, hd⟩ := hspec
            exact absurd hd (Tile.Construction.Orientation.Side4.towardCenter_ne_towardBase s)
      | selectorReady =>
          have hval : protocolTile b s.counterclockwise =
              some ⟨s, .readySelector⟩ := by
            rw [← hab]
            exact protocolTile_of_faceTable
              (faceTable_of_inPort (by simp [inPort]))
          obtain ⟨g', hft, hog⟩ := protocolTile_eq_some hval
          rw [OrientedGlue.mk.injEq] at hog
          obtain ⟨hside, hglue⟩ := hog
          subst hglue
          rcases faceTable_eq_some hft with hin | hout
          · have hrec := inPort_eq_some hin
            rw [← hside] at hrec
            simp only [receiverPort] at hrec
            exact congrArg Prod.fst (Option.some.inj hrec)
          · have hspec := outPort_eq_some hout
            rw [← hside] at hspec
            obtain ⟨-, hd⟩ := hspec
            exact absurd hd.symm (Tile.Construction.Orientation.Side4.clockwise_ne_counterclockwise
                s)

/-- The exact finite inventory realized by this fragment: the image of the
total tile function over all endpoints. -/
def tileSet : Finset (TileType 3 (GluePort OrientedGlue)) :=
  Finset.univ.image protocolTile

/-- Every protocol tile is in the inventory. -/
theorem protocolTile_mem_tileSet (e : Endpoint) : protocolTile e ∈ tileSet :=
  Finset.mem_image_of_mem protocolTile (Finset.mem_univ e)

/-- The inventory contains exactly the protocol tiles. -/
theorem mem_tileSet_iff (tile : TileType 3 (GluePort OrientedGlue)) :
    tile ∈ tileSet ↔ ∃ e, protocolTile e = tile := by
  simp [tileSet]

/-- Unique-role recovery: every inventory tile is the tile of exactly one
endpoint. -/
theorem existsUnique_endpoint_of_mem_tileSet
    {tile : TileType 3 (GluePort OrientedGlue)} (h : tile ∈ tileSet) :
    ∃! e, protocolTile e = tile := by
  obtain ⟨e, he⟩ := (mem_tileSet_iff tile).mp h
  exact ⟨e, he, fun e' he' => protocolTile_injective (he'.trans he.symm)⟩

/-- The inventory has exactly one tile per endpoint. -/
theorem tileSet_card : tileSet.card = Fintype.card Endpoint := by
  rw [tileSet, Finset.card_image_of_injective _ protocolTile_injective,
    Finset.card_univ]

/-! ## 10. Literal blank faces of the static controls

The occupancy controls select routes by occupying a destination cell, never
by bonding toward the dynamic reader: their hub-facing faces are literally
blank. -/

/-- The return-lane guard is blank on its counterclockwise face, toward the
dynamic lane. -/
theorem returnGuard_blank (side : Tile.Construction.Orientation.Side4) :
    protocolTile (.rr side .returnGuard) side.counterclockwise = none :=
  protocolTile_of_faceTable_none (by
    unfold faceTable
    simp only [inPort, outPort]
    rw [if_neg ((Tile.Construction.Orientation.Side4.clockwise_ne_counterclockwise side).symm)])

/-- The base return stop is blank on its inward face, toward the center. -/
theorem returnStop_blank (side : Tile.Construction.Orientation.Side4) :
    protocolTile (.rr side .returnStop) side.towardCenter = none :=
  protocolTile_of_faceTable_none (by
    unfold faceTable
    simp only [inPort, outPort]
    rw [if_neg (Tile.Construction.Orientation.Side4.towardCenter_ne_towardBase side)])

/-- Each payload blocker is blank on the reader door of its own bit: it
blocks by occupancy, not by a bond. -/
theorem payloadBlock_blank (side : Tile.Construction.Orientation.Side4) (bit : Bool) :
    protocolTile (.rr side (.payloadBlock bit)) (readDirection bit) =
      none :=
  protocolTile_of_faceTable_none (by
    unfold faceTable
    simp only [inPort, outPort]
    rw [if_neg (readDirection_ne_blockedDirection bit)])

/-- The payload end guard is blank on its inward face, toward the center. -/
theorem payloadGuard_blank (side : Tile.Construction.Orientation.Side4) :
    protocolTile (.rr side .payloadGuard) side.towardCenter = none :=
  protocolTile_of_faceTable_none (by
    unfold faceTable
    simp only [inPort, outPort]
    rw [if_neg (Tile.Construction.Orientation.Side4.towardCenter_ne_towardBase side)])

/-! ## 11. Negative regressions

Both regressions show *occupied, same-`RRGlue`-family* faces that still
bond with strength zero — the failure is caused exactly by the oriented tag
or the blocker bit index, never by a blank face.
-/

/-- The north and south return hubs both present `returnWire` on the two
geometrically mating faces of the vertical axis between them. -/
theorem regression_crossSide_faces :
    protocolTile (.rr .north .returnHub) (Tile.Construction.Orientation.Side4.north.towardBase) =
        some ⟨.north, .returnWire⟩ ∧
      protocolTile (.rr .south .returnHub)
          (Tile.Construction.Orientation.Side4.north.towardBase).opposite =
        some ⟨.south, .returnWire⟩ := by
  constructor
  · exact protocolTile_of_faceTable (faceTable_of_outPort (by decide))
  · exact protocolTile_of_faceTable (faceTable_of_outPort (by decide))

/-- **Cross-side regression.**  The same seam name on two different
macroblock sides cannot bond: despite the two occupied mating `returnWire`
faces above, the bond strength is literally zero, because the oriented tags
`north` and `south` differ. -/
theorem regression_crossSide_no_bond :
    bondStrength physics.interactionLaw
      (protocolTile (.rr .north .returnHub))
      (protocolTile (.rr .south .returnHub))
          (Tile.Construction.Orientation.Side4.north.towardBase) = 0 := by
  show physics.bond
    (protocolTile (.rr .north .returnHub) (Tile.Construction.Orientation.Side4.north.towardBase))
    (protocolTile (.rr .south .returnHub)
      (Tile.Construction.Orientation.Side4.north.towardBase).opposite) = 0
  rw [regression_crossSide_faces.1, regression_crossSide_faces.2]
  exact GluePhysics.bond_mismatch physics (by decide)

/-- No face of the north return hub ever bonds any face of the south return
hub: cross-side pairs have no ledger edge, so the main equivalence forbids
every positive bond. -/
theorem regression_crossSide_never_bonds (d : Geometry.Direction 3) :
    ¬0 < bondStrength physics.interactionLaw
      (protocolTile (.rr .north .returnHub))
      (protocolTile (.rr .south .returnHub)) d := by
  rw [bondStrength_pos_iff_allowedBond]
  rintro (h | h) <;> exact absurd h.side_eq (by decide)

/-- The two opposite bit blockers both present their support glue on the two
mating vertical faces: blocker `true` supports upward, blocker `false`
supports downward. -/
theorem regression_payloadBlock_faces (side : Tile.Construction.Orientation.Side4) :
    protocolTile (.rr side (.payloadBlock true)) Tile.Construction.Orientation.Side4.layerUp =
        some ⟨side, .payloadBlockSupport true⟩ ∧
      protocolTile (.rr side (.payloadBlock false)) Tile.Construction.Orientation.Side4.layerDown =
        some ⟨side, .payloadBlockSupport false⟩ := by
  constructor
  · exact protocolTile_of_faceTable (faceTable_of_outPort (by simp [outPort]))
  · exact protocolTile_of_faceTable (faceTable_of_outPort (by simp [outPort]))

/-- **Blocker regression.**  The two opposite bit blockers cannot form a
vertical support bond: their support faces meet across the micro-layer
contact, but the deliberate `Bool` index makes the labels distinct, so the
bond strength is literally zero.  Erasing the index would make this exact
contact positive. -/
theorem regression_payloadBlock_no_vertical_bond (side : Tile.Construction.Orientation.Side4) :
    bondStrength physics.interactionLaw
      (protocolTile (.rr side (.payloadBlock true)))
      (protocolTile (.rr side (.payloadBlock false))) Tile.Construction.Orientation.Side4.layerUp =
          0 := by
  show physics.bond
    (protocolTile (.rr side (.payloadBlock true)) Tile.Construction.Orientation.Side4.layerUp)
    (protocolTile (.rr side (.payloadBlock false))
      Tile.Construction.Orientation.Side4.layerUp.opposite) = 0
  rw [show Tile.Construction.Orientation.Side4.layerUp.opposite =
      Tile.Construction.Orientation.Side4.layerDown from rfl,
    (regression_payloadBlock_faces side).1,
    (regression_payloadBlock_faces side).2]
  exact GluePhysics.bond_mismatch physics (by simp)

/-- The two blockers of one side never bond on any face: no ledger edge
mentions a blocker, so the main equivalence forbids every positive bond. -/
theorem regression_payloadBlock_never_bonds (side : Tile.Construction.Orientation.Side4)
    (d : Geometry.Direction 3) :
    ¬0 < bondStrength physics.interactionLaw
      (protocolTile (.rr side (.payloadBlock true)))
      (protocolTile (.rr side (.payloadBlock false))) d := by
  rw [bondStrength_pos_iff_allowedBond]
  rintro (h | h) <;> cases h

end Tile.Construction.ReturnReadback
