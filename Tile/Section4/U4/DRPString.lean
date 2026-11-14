/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DRPSourceNative
public import Tile.Section4.U4.FrozenFrames
public import Tile.Section4.Round3.Q6StructuralProbeGuide

@[expose] public section


/-!
The source-shaped DRP family from `drp.stock([b2p.build(0)])`.
Native station roles come from the one-state identity-copy specialization of
`north.pitch17_path`; the guide and return route are generated from the
finite source paths and local role indices.  The R5 D1 edit removes the two
retired B0-launch heads and inserts the one odd-Q6SER-launch head before any
physical frame is applied.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.DRPString

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (xm xp ym yp zm zp)

abbrev Pt := Int × Int × Int

def parityText (p : Bool) : String := if p then "o" else "e"

def keyText (cont : Bool) : String := if cont then "DRP.cont" else "DRP.PFX"

def drp (s : String) : String := "c43-r1-DRP:" ++ s

def routeLabel (s : String) (key : String) : String := drp (s ++ "#" ++ key)

def raw (s : String) : String := "c43-r1-" ++ s

def stationFork (p : Bool) : PhysicalTile 3 String := fun e =>
  if e = xm then some <| drp ("guide-fork[" ++ parityText p ++ ",DRP.c]")
  else if e = zp then some <| drp ("north[north17[base,lo[" ++ parityText p ++
    "," ++ parityText p ++ ":kDRP.c,3]]]")
  else if e = yp then some <| drp ("reset-start[" ++ parityText p ++ ",DRP.PFX]")
  else none

def stationTiles (p b : Bool) : List (PhysicalTile 3 String) :=
  DRPSourceNative.nativeTiles p b ++
    (Tile.Section4.Round3.Q6StructuralProbeGuide.guidePiece p .bad).map
      (fun (_, t) => GlueLift.liftTile DRPSourceNative.nativeLabel t) ++
    [stationFork p]

def toward (a b : Pt) : Direction 3 :=
  if b.1 = a.1 + 1 then xp else
  if b.1 = a.1 - 1 then xm else
  if b.2.1 = a.2.1 + 1 then yp else
  if b.2.1 = a.2.1 - 1 then ym else
  if b.2.2 = a.2.2 + 1 then zp else zm

def axisSegment (a b : Pt) : List Pt :=
  let dx := b.1 - a.1
  let dy := b.2.1 - a.2.1
  let dz := b.2.2 - a.2.2
  if dx != 0 then
    (List.range dx.natAbs).map fun i =>
      (a.1 + (if 0 < dx then 1 else -1) * ((i + 1 : Nat) : Int), a.2.1, a.2.2)
  else if dy != 0 then
    (List.range dy.natAbs).map fun i =>
      (a.1, a.2.1 + (if 0 < dy then 1 else -1) * ((i + 1 : Nat) : Int), a.2.2)
  else
    (List.range dz.natAbs).map fun i =>
      (a.1, a.2.1, a.2.2 + (if 0 < dz then 1 else -1) * ((i + 1 : Nat) : Int))

def polyline : List Pt → List Pt
  | [] => []
  | [a] => [a]
  | a :: b :: rest => a :: axisSegment a b ++ (polyline (b :: rest)).drop 1

def tailPoints (x : Int) : List Pt :=
  polyline [(x,2,0),(x,2,5),(x+1,2,5),(x+1,8,5)]

def lowerPoints (x : Int) (first : Bool) : List Pt :=
  let markerY : Int := if first then 18 else 19
  let markerZ : Int := if first then 1 else 0
  let initialCorners : List Pt :=
    [(x,8,4),(x,9,4),(x-1,9,4),(x-1,9,9),
     (x-1,markerY,9),(x-1,markerY,markerZ),(x,markerY,markerZ)]
  let suffix : List Pt :=
    if first then
      [(x+1,markerY,markerZ),(x+1,markerY,-1),(x-1,markerY,-1),
       (x-1,8,-1),(x-1,8,5)]
    else
      [(x,markerY,-1),(x-1,markerY,-1),(x-1,8,-1),(x-1,8,5)]
  polyline (initialCorners ++ suffix)

def westPoints (x : Int) : List Pt :=
  (List.range 30).map fun i => (x - 2 - (i : Int),8,5)

def headPoints : List Pt :=
  polyline [(-1,8,6),(-3,8,6),(-3,8,11),(-3,24,11),
    (-3,24,4),(-3,25,4),(-1,25,4),(1,25,4),
    (1,25,-1),(-1,25,-1),(-1,18,-1),(-1,18,0)]

def serialTile (points : List Pt) (producer : Pt)
    (incoming : String) (edge : Nat → String)
    (finalFace : Direction 3 × String)
    (i : Fin points.length) : PhysicalTile 3 String :=
  let here := points[i.val]'i.isLt
  let prev := if i.val = 0 then producer else
    points[i.val - 1]'(by omega)
  let inLabel := if i.val = 0 then incoming else edge (i.val - 1)
  let outFace := if h : i.val + 1 < points.length then
    (toward here (points[i.val + 1]'h), edge i.val)
    else finalFace
  fun d =>
    if d = toward here prev then some inLabel
    else if d = outFace.1 then some outFace.2 else none

def serialTiles (points : List Pt) (producer : Pt)
    (incoming : String) (edge : Nat → String)
    (finalFace : Direction 3 × String) : List (PhysicalTile 3 String) :=
  (List.finRange points.length).map
    (serialTile points producer incoming edge finalFace)

def routeEdge (p : Bool) (key phase : String) (i : Nat) : String :=
  routeLabel ("edge[" ++ phase ++ "," ++ parityText p ++ "," ++ toString i ++ "]") key

def lowerEdge (p : Bool) (key : String) (first : Bool) (i : Nat) : String :=
  routeLabel ("edge[lower," ++ parityText p ++ "," ++
    (if first then "first" else "middle") ++ "," ++ toString i ++ "]") key

def routePort (p : Bool) (key name : String) : String :=
  routeLabel (name ++ "[" ++ parityText p ++ "]") key

def lowerPort (p : Bool) (key : String) (first : Bool) : String :=
  routeLabel ("reset-lower[" ++ parityText p ++ "," ++
    (if first then "first" else "middle") ++ "]") key

def tailTiles (p : Bool) (key : String) (x : Int) : List (PhysicalTile 3 String) :=
  serialTiles (tailPoints x) (x,1,0)
    (drp ("reset-start[" ++ parityText p ++ "," ++ key ++ "]"))
    (routeEdge p key "tail") (xm, routePort p key "reset-tail-fork")

def tailFork (p : Bool) (key : String) : PhysicalTile 3 String := fun d =>
  if d = xp then some (routePort p key "reset-tail-fork")
  else if d = zm then some (lowerPort p key true)
  else if d = zp then some (routePort p key "reset-upper")
  else none

def lowerTiles (p : Bool) (key : String) (x : Int) (first : Bool) :
    List (PhysicalTile 3 String) :=
  serialTiles (lowerPoints x first) (x,8,5)
    (lowerPort p key first) (lowerEdge p key first)
    (xm, routePort p key "reset-west-in")

def westTiles (p : Bool) (key : String) (x : Int) : List (PhysicalTile 3 String) :=
  serialTiles (westPoints x) (x-1,8,5)
    (routePort p key "reset-west-in") (routeEdge p key "west")
    (xm, routePort p key "reset-arrive")

def middleFork (p : Bool) (key : String) : PhysicalTile 3 String := fun d =>
  if d = xp then some (routePort p key "reset-arrive")
  else if d = zm then some (lowerPort p key false)
  else if d = zp then some (routePort p key "reset-upper")
  else none

def portLabel : String :=
  "c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,3]]]"

def oldLaunch (p : Bool) : String :=
  if p then "c43-r1-B0:north[north17[base,lo[e,e:kb372,3]]]"
  else "c43-r1-B0:north[north17[base,lo[o,o:kb372,3]]]"

def contLaunch (p : Bool) : String :=
  drp ("north[north17[base,lo[" ++ (if p then "e" else "o") ++ "," ++
    (if p then "e" else "o") ++ ":kDRP.c,3]]]")

def headTiles (p : Bool) (key launch : String) : List (PhysicalTile 3 String) :=
  serialTiles headPoints (-1,8,5) (routePort p key "reset-upper")
    (routeEdge p key "head") (zp, launch)

def routeTiles (p cont : Bool) (n : Fin 5) : List (PhysicalTile 3 String) :=
  let key := keyText cont
  let length := n.val + 1
  let xLast : Int := 32 * (length : Int) - 1
  let lower := (List.range length).reverse.flatMap fun j =>
    let x : Int := 32 * ((j + 1 : Nat) : Int) - 1
    lowerTiles p key x (j + 1 = length) ++ westTiles p key x ++
      [middleFork p key]
  tailTiles p key xLast ++ [tailFork p key] ++ lower ++
    headTiles p key (if cont then contLaunch p else oldLaunch p)

def routeBodyTiles (p cont : Bool) (n : Fin 5) : List (PhysicalTile 3 String) :=
  (routeTiles p cont n).dropLast

def headTile (p : Bool) (key launch : String) : PhysicalTile 3 String := fun d =>
  if d = zm then some (routeEdge p key "head" 49)
  else if d = zp then some launch else none

def oldHead (p : Bool) : PhysicalTile 3 String :=
  headTile p "DRP.PFX" (oldLaunch p)

def repairedHead : PhysicalTile 3 String :=
  headTile false "DRP.PFX" portLabel

def routeHead (p cont : Bool) : PhysicalTile 3 String :=
  headTile p (keyText cont) (if cont then contLaunch p else oldLaunch p)

abbrev StationParam := Bool × Bool
abbrev RouteParam := Bool × Bool × Fin 5

abbrev SourceRole :=
  ((Sigma fun s : StationParam => Fin (stationTiles s.1 s.2).length) ⊕
   (Sigma fun r : RouteParam => Fin (routeBodyTiles r.1 r.2.1 r.2.2).length)) ⊕
  (Bool × Bool)

def rawGen : SourceRole → PhysicalTile 3 String
  | .inl (.inl ⟨s, i⟩) => (stationTiles s.1 s.2)[i.val]'i.isLt
  | .inl (.inr ⟨r, i⟩) => (routeBodyTiles r.1 r.2.1 r.2.2)[i.val]'i.isLt
  | .inr (p, cont) => routeHead p cont

def rawFamily : Family String where
  Index := SourceRole
  gen := rawGen

theorem raw_stock_image :
    rawFamily.stock = (Finset.univ : Finset SourceRole).image rawGen := by
  rfl

def oldHeadRole (p : Bool) : SourceRole :=
  .inr (p, false)

theorem oldHeadRole_gen (p : Bool) : rawGen (oldHeadRole p) = oldHead p := by
  rfl

theorem oldHead_mem_raw (p : Bool) : oldHead p ∈ rawFamily.stock := by
  rw [← oldHeadRole_gen p]
  exact Family.gen_mem_stock rawFamily (oldHeadRole p)

theorem oldHeads_distinct : oldHead false ≠ oldHead true := by
  intro h
  have hz := congrArg (fun t => t zp) h
  simp [oldHead, headTile, oldLaunch, zp, zm] at hz

theorem repairedHead_ne_old (p : Bool) : repairedHead ≠ oldHead p := by
  intro h
  have hz := congrArg (fun t => t zp) h
  cases p <;> simp [repairedHead, oldHead, headTile, portLabel,
    oldLaunch, zp, zm] at hz

def repairedStock : Finset (PhysicalTile 3 String) :=
  insert repairedHead ((rawFamily.stock.erase (oldHead false)).erase (oldHead true))

def keepRaw (i : SourceRole) : Prop :=
  rawGen i ≠ oldHead false ∧ rawGen i ≠ oldHead true

private instance : DecidableEq (PhysicalTile 3 String) :=
  fun a b => Fintype.decidablePiFintype a b

instance : DecidablePred keepRaw := fun i => by
  unfold keepRaw
  infer_instance

/-- D1 retains every source role except the two retired B0 launch heads, then
adds the odd Q6SER-launch head as a separate semantic replacement role. -/
def base : Family String :=
  (@Family.restrict String rawFamily keepRaw
    (fun i => by
      unfold keepRaw
      infer_instance)).union (Family.ofList [repairedHead])

def frame (j : Fin 4) : Family String := FrozenFrames.family j base

set_option backward.isDefEq.respectTransparency false in
theorem mem_stock_base_iff (t : PhysicalTile 3 String) :
    t ∈ base.stock ↔
      (∃ i : SourceRole, keepRaw i ∧ rawGen i = t) ∨ t = repairedHead := by
  rw [base, Family.stock_union, Finset.mem_union,
    Family.mem_stock_restrict, Family.stock_ofList]
  change (∃ i : SourceRole, keepRaw i ∧ rawGen i = t) ∨
    t ∈ ([repairedHead] : List (PhysicalTile 3 String)).toFinset ↔ _
  simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert]
  simp

theorem stock_base : base.stock = repairedStock := by
  ext t
  rw [mem_stock_base_iff, repairedStock, Finset.mem_insert,
    Finset.mem_erase, Finset.mem_erase, Family.mem_stock]
  constructor
  · rintro (⟨i, hi, rfl⟩ | rfl)
    · right
      exact ⟨hi.2, hi.1, ⟨i, rfl⟩⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨htrue, hfalse, i, rfl⟩)
    · exact Or.inr rfl
    · exact Or.inl ⟨i, ⟨hfalse, htrue⟩, rfl⟩

theorem stock_frame (j : Fin 4) :
    (frame j).stock = base.stock.image (FrozenFrames.tile j) := by
  exact FrozenFrames.stock_family j base

theorem mem_stock_frame_iff (j : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (frame j).stock ↔
      (∃ i : SourceRole, keepRaw i ∧ FrozenFrames.tile j (rawGen i) = t) ∨
      FrozenFrames.tile j repairedHead = t := by
  rw [stock_frame, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases (mem_stock_base_iff s).mp hs with ⟨i, hi, rfl⟩ | rfl
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr rfl
  · rintro (⟨i, hi, rfl⟩ | rfl)
    · exact ⟨rawGen i, (mem_stock_base_iff _).mpr (Or.inl ⟨i, hi, rfl⟩), rfl⟩
    · exact ⟨repairedHead, (mem_stock_base_iff _).mpr (Or.inr rfl), rfl⟩

theorem mem_receiver_iff (j : Fin 4) (e : Direction 3) (p : GluePort String)
    (t : PhysicalTile 3 String) :
    t ∈ (frame j).fibre e p ↔
      (∃ i : base.Index, FrozenFrames.tile j (base.gen i) = t) ∧ t e = p := by
  rw [Family.mem_fibre, Family.mem_stock]
  rfl

theorem mem_receiver_role_iff (j : Fin 4) (e : Direction 3) (p : GluePort String)
    (t : PhysicalTile 3 String) :
    t ∈ (frame j).fibre e p ↔
      ((∃ i : SourceRole, keepRaw i ∧ FrozenFrames.tile j (rawGen i) = t) ∨
        FrozenFrames.tile j repairedHead = t) ∧ t e = p := by
  rw [Family.mem_fibre, mem_stock_frame_iff]

#print axioms stock_base
#print axioms stock_frame
#print axioms mem_receiver_iff
#print axioms oldHead_mem_raw
#print axioms raw_stock_image
#print axioms mem_stock_frame_iff
#print axioms mem_receiver_role_iff

end Tile.Section4.U4.DRPString
