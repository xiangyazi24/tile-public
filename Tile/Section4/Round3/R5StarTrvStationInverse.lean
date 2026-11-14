/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang

# The actual TRAVEL station receiver inverse

`R5TravelJ.recv_in` (checked) says that the receiver of the global label
`tag p s b (inLab en)` of an original station entry `en ∈ entsT p b (written s b)`
is that entry's own tagged local tile, on `en.ind`:
`recvTile (tag …) = some (relabel (tag p s b) en.t)` and `dirG (tag …) = en.ind`.
`R5SpellFaithful2.trv_spellG_inj` (checked, codebooks in `R5StarFStationCodebook`)
makes the String label determine that global label.  Hence the receiving String
label of a station entry determines the whole tagged local tile, and therefore
(after spelling) the whole String tile — independently of the state/bit context
the other candidate came from.

Combined with the checked orientation/separation layer
(`R5StarFOrientCore` for frames and input faces, `R5StarTrvComponentOrient.mem_trv_cases`
for the three kinds of TRAVEL stock, `R5StarTrvLabelDir` for the spelling
separation of station, keyed-port and route-reset labels) this yields the
full-tile inverse: a stock tile that carries the station entry's receiving label
on the entry's receiving face *is* the entry's tile.  No blank-face or
orientation-only conclusion is used: the hypothesis is exactly a nonempty
receiving-face equality.
-/
import Tile.Section4.Round3.R5StarFOrientCore
import Tile.Section4.Round3.R5StarTrvLabelDir

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarTrvStationInverse

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (ym)
open Tile.Section4.U4
open Tile.Section4.U4.TravelTrvR5Control (State written)
open Tile.Section4.U4.TravelTrvR5Spelling (northPortSpell guidePortSpell resetStartSpell)
open Tile.Section4.U4.TravelTrvR5Key (Key)
open Tile.Section4.U4.FamilySelectKeyedRouteStructural (Role Port)
open Tile.Section4.Round3.R5TravelJ (GLab entsT tag dirG spellG recvTile recv_in allShapesT
  ShapeFacts portSpell)
open Tile.Section4.Round3.R5Lift1J (Ent LL relabel inLab inFace_some inOK isPriv)
open Tile.Section4.Round3.R5StarTrvStationOrient (strTile strTile_eq face_canon rot)
open Tile.Section4.Round3.R5StarTrvComponentOrient (Oriented FrameSafe frame_eq mem_trv_cases
  station_oriented role_oriented tail0_oriented roleTile tail0Tile tail0_ym inR role_in
  trv_oriented inPort)
open Tile.Section4.Round3.R5StarTrvLabelDir (RecvDir recvDir_functional station_class
  station_endsBr port_notBr northPort_c7 guidePort_c7 rst_c7 char7_eq not_endsBr_notBr)
open Tile.Section4.Round3.R5StarFOrientCore (OrientedBy Functional Safe oriented_fs of_trv
  trv_functional trv_safe)

abbrev Parity := Tile.Section4.U4.DelayStructuralControl.Parity

/-! ## The generic same-face receiver step (the one missing link)

`R5StarFOrientCore.framed` treats a *bond* (`h1 : tile j T e = some L`,
`h2 : tile j' U e.opposite = some L`).  The inverse here compares the two tiles
on the *same* face, so it needs the same two ingredients the bond version uses:
frame safety of every `R` label and functionality of `R` on one label. -/

/-- An oriented candidate that carries the label `label` on the query face `rot f d`
has `label` on its own input face `i`, in the query frame. -/
theorem input_from_query {R : String → Direction 3 → Prop}
    (functional : Functional R) (safe : Safe R)
    {t : PhysicalTile 3 String} {i : Direction 3}
    (oriented : OrientedBy R t i)
    (label : String) (d : Direction 3) (receiving : R label d)
    (f f' : Fin 4)
    (face : FrozenFrames.tile f' t (rot f d) = some (FrozenFrames.label f label)) :
    f' = f ∧ d = i ∧ t i = some label := by
  rw [FrozenFrames.tile_apply] at face
  obtain ⟨a, ha, labels⟩ := Option.map_eq_some_iff.mp face
  -- keep the two components named: a `rfl` pattern would eliminate `label`
  obtain ⟨hframe, hlabel⟩ := frame_eq
    (oriented_fs safe oriented _ a ha) (safe label d receiving) labels
  rw [hframe, hlabel] at ha
  have actual : t d = some label := by
    simpa only [rot, Equiv.symm_apply_apply] using ha
  by_cases same : d = i
  · exact ⟨hframe, same, same ▸ actual⟩
  · have output := oriented.2 d label actual same
    have impossible := functional label d d.opposite receiving output
    exact (Direction.opposite_ne_self d impossible.symm).elim

/-! ## The two source-level side facts behind the kind separation -/

/-- No keyed-route role is entered at the `launch` port: `inPort` is a
tail, lower, west, arrive or head port. -/
theorem inPort_ne_launch (r : Role) : inPort r ≠ Port.launch := by
  cases r with
  | tailRest i => simp [inPort]
  | tailFork => simp [inPort]
  | lower ph i => by_cases h : i.val = 0 <;> simp [inPort, h]
  | west i => by_cases h : i.val = 0 <;> simp [inPort, h]
  | middleFork => simp [inPort]
  | head i => by_cases h : i.val = 0 <;> simp [inPort, h]

/-- `tag` reaches the normalised reset label only from the local reset label. -/
theorem eq_reset_of_tag {p : Parity} {s : State} {b : Bool} {l : LL} {p0 : Parity} {x0 : State}
    (h : tag p s b l = GLab.rdr p0 x0 .reset) : l = .reset := by
  cases l <;> simp_all [R5TravelJ.tag, R5TravelJ.tag']

/-- **The receiving label of an original station entry is never the keyed route's
reset-tail head label.**  `R5StarTrvLabelDir.station_class` splits the receiving
label into the north17 spelling (`n`), the guide spelling (`g`, `e`) and the reset
spelling (`r`); the first two are separated from the route reset start by the
eighth character.  The reset spelling itself is *produced* at the fork's `yp`
face and never received: the original `inOK` clause rejects `.reset`, so its
label cannot be an `inLab`. -/
theorem spellG_tag_ne_resetStart (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (p' : Parity) (k : Key) :
    spellG (tag p s b (inLab en)) ≠ TravelTrvR5Route.resetStart p' k := by
  intro h
  have hF := allShapesT p b (written s b)
  have hin : inOK p b en = true := (hF.ent en hen).1
  have hlab : en.t en.ind = some (inLab en) := inFace_some hin
  have hcanon : R5SpellFaithful2.CanonT (tag p s b (inLab en)) = true :=
    face_canon p s b en hen en.ind (tag p s b (inLab en))
      (by simp only [relabel, hlab, Option.map_some])
  rcases station_class (tag p s b (inLab en)) hcanon with
    ⟨g, hg⟩ | ⟨p0, x0, g, hg⟩ | ⟨-, p0, x0, hg⟩
  · have hne : northPortSpell g = TravelTrvR5Route.resetStart p' k := hg.symm.trans h
    exact absurd (char7_eq (northPort_c7 g) (hne ▸ rst_c7 p' k)) (by decide)
  · have hne : guidePortSpell p0 x0 g = TravelTrvR5Route.resetStart p' k := hg.symm.trans h
    rcases guidePort_c7 p0 x0 g with hc | hc <;>
      exact absurd (char7_eq hc (hne ▸ rst_c7 p' k)) (by decide)
  · have hcanon0 : R5SpellFaithful2.CanonT (GLab.rdr p0 x0 .reset) = true := rfl
    have hge : tag p s b (inLab en) = GLab.rdr p0 x0 .reset :=
      R5SpellFaithful2.trv_spellG_inj R5StarFStationCodebook.trvName
        R5StarFStationCodebook.trvFinal (tag p s b (inLab en)) (GLab.rdr p0 x0 .reset)
        hcanon hcanon0 (hg.trans (by rfl))
    have hreset : inLab en = .reset := eq_reset_of_tag hge
    simp [R5Lift1J.inOK, hreset, R5Lift1J.isPriv] at hin

/-! ## The inverse -/

/-- **The actual TRAVEL station receiver inverse.**  An installed TRAVEL tile `t`
whose `g`-frame image carries, on the receiving face `rot f en.ind` of the
original station entry `en` in the `f`-frame, exactly the entry's receiving label,
is the entry's own station tile in the `f`-frame.

All station entries of all original contexts `(p, s, b)`, arbitrary original
state/bit/parity, the independent frames `f, g`, and every actual TRAVEL stock
variant (`ht`) stay quantified; `ht` is used only through `mem_trv_cases`, so the
keyed-route roles and the reset tails are handled, not erased. -/
theorem travel_station_inverse (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (t : PhysicalTile 3 String)
    (ht : t ∈ TravelTrvR5Family.trvFamily.stock) (f g : Fin 4)
    (face : FrozenFrames.tile g t (rot f en.ind) =
      FrozenFrames.tile f (strTile p s b en) (rot f en.ind)) :
    FrozenFrames.tile g t = FrozenFrames.tile f (strTile p s b en) := by
  have hF := allShapesT p b (written s b)
  have hin : inOK p b en = true := (hF.ent en hen).1
  have hlab : en.t en.ind = some (inLab en) := inFace_some hin
  -- the entry's receiving String label, its canonicity and its receiver
  have hSpell : strTile p s b en en.ind = some (spellG (tag p s b (inLab en))) := by
    rw [strTile_eq]
    simp only [relabel, hlab, Option.map_some]
  have hcanon : R5SpellFaithful2.CanonT (tag p s b (inLab en)) = true :=
    face_canon p s b en hen en.ind (tag p s b (inLab en))
      (by simp only [relabel, hlab, Option.map_some])
  have hdir : dirG (tag p s b (inLab en)) = en.ind := (recv_in p s b hF en hen).2
  have hRecv : RecvDir (spellG (tag p s b (inLab en))) en.ind :=
    Or.inl ⟨tag p s b (inLab en), hcanon, rfl, hdir⟩
  -- every TRAVEL tile is oriented on the input face of its kind
  obtain ⟨i, hOrt, -⟩ := trv_oriented t ht
  -- frames agree, and the candidate carries the entry's receiving label on its input face
  have hface : FrozenFrames.tile g t (rot f en.ind) =
      some (FrozenFrames.label f (spellG (tag p s b (inLab en)))) := by
    rw [face, FrozenFrames.tile_apply]
    simp only [rot, Equiv.symm_apply_apply, hSpell, Option.map_some]
  obtain ⟨hgf, hidx, htface⟩ := input_from_query trv_functional trv_safe (of_trv hOrt)
    (spellG (tag p s b (inLab en))) en.ind hRecv f g hface
  rw [hgf]
  -- the three kinds of actual TRAVEL stock
  rcases mem_trv_cases t ht with ⟨p', s', b', en', hen', hteq⟩
    | ⟨p', k, r, hteq⟩ | ⟨p', k, hteq⟩
  · -- the same kind: the receiving label determines the tagged tile (`recv_in`)
    have hF' := allShapesT p' b' (written s' b')
    have hin' : inOK p' b' en' = true := (hF'.ent en' hen').1
    have hlab' : en'.t en'.ind = some (inLab en') := inFace_some hin'
    have hTface : strTile p' s' b' en' en.ind = some (spellG (tag p s b (inLab en))) := by
      rw [hidx, ← hteq]
      exact htface
    have hind : en.ind = en'.ind := by
      by_contra hne
      have hopp : RecvDir (spellG (tag p s b (inLab en))) en.ind.opposite :=
        (station_oriented p' s' b' en' hen').2 en.ind _ hTface hne
      exact Direction.opposite_ne_self en.ind (recvDir_functional hopp hRecv)
    have hSpell' : strTile p' s' b' en' en'.ind =
        some (spellG (tag p' s' b' (inLab en'))) := by
      rw [strTile_eq]
      simp only [relabel, hlab', Option.map_some]
    have hcanon' : R5SpellFaithful2.CanonT (tag p' s' b' (inLab en')) = true :=
      face_canon p' s' b' en' hen' en'.ind (tag p' s' b' (inLab en'))
        (by simp only [relabel, hlab', Option.map_some])
    have hspell : spellG (tag p s b (inLab en)) = spellG (tag p' s' b' (inLab en')) := by
      have h1 : strTile p' s' b' en' en'.ind = some (spellG (tag p s b (inLab en))) := by
        rw [← hind]
        exact hTface
      rw [hSpell'] at h1
      exact (Option.some.inj h1).symm
    have hγ : tag p s b (inLab en) = tag p' s' b' (inLab en') :=
      R5SpellFaithful2.trv_spellG_inj R5StarFStationCodebook.trvName
        R5StarFStationCodebook.trvFinal _ _ hcanon hcanon' hspell
    have htagged : relabel (tag p s b) en.t = relabel (tag p' s' b') en'.t := by
      have h1 := (recv_in p s b hF en hen).1
      have h2 := (recv_in p' s' b' hF' en' hen').1
      rw [hγ] at h1
      rw [h1] at h2
      exact Option.some.inj h2
    have htile : t = strTile p s b en := by
      rw [hteq, strTile_eq, strTile_eq, htagged]
    rw [htile]
  · -- a keyed-route role: its input label is a keyed port spelling, never a station label
    have hTface : roleTile p' k r en.ind = some (spellG (tag p s b (inLab en))) := by
      rw [hidx, ← hteq]
      exact htface
    have hind : en.ind = inR r := by
      by_contra hne
      have hopp : RecvDir (spellG (tag p s b (inLab en))) en.ind.opposite :=
        (role_oriented p' k r).2 en.ind _ hTface hne
      exact Direction.opposite_ne_self en.ind (recvDir_functional hopp hRecv)
    have hport : spellG (tag p s b (inLab en)) = portSpell p' k (inPort r) := by
      rw [hind, role_in p' k r] at hTface
      exact (Option.some.inj hTface).symm
    exact (not_endsBr_notBr (hport ▸ station_endsBr _ hcanon)
      (port_notBr p' k (inPort r) (inPort_ne_launch r))).elim
  · -- a reset tail: its input label is the route reset start, never a received station label
    have hTface : tail0Tile p' k en.ind = some (spellG (tag p s b (inLab en))) := by
      rw [hidx, ← hteq]
      exact htface
    have hind : en.ind = ym := by
      by_contra hne
      have hopp : RecvDir (spellG (tag p s b (inLab en))) en.ind.opposite :=
        (tail0_oriented p' k).2 en.ind _ hTface hne
      exact Direction.opposite_ne_self en.ind (recvDir_functional hopp hRecv)
    have hrst : spellG (tag p s b (inLab en)) = TravelTrvR5Route.resetStart p' k := by
      rw [hind, tail0_ym p' k] at hTface
      exact (Option.some.inj hTface).symm
    exact (spellG_tag_ne_resetStart p s b en hen p' k hrst).elim

/-- Consumer form: in one fixed frame, an installed TRAVEL tile that carries the
entry's receiving label on the entry's receiving face is the entry's tile. -/
theorem travel_station_inverse_same_frame (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (t : PhysicalTile 3 String)
    (ht : t ∈ TravelTrvR5Family.trvFamily.stock) (f : Fin 4)
    (face : FrozenFrames.tile f t (rot f en.ind) =
      FrozenFrames.tile f (strTile p s b en) (rot f en.ind)) :
    t = strTile p s b en :=
  FrozenFrames.tile_injective f (travel_station_inverse p s b en hen t ht f f face)

end Tile.Section4.Round3.R5StarTrvStationInverse

#print axioms Tile.Section4.Round3.R5StarTrvStationInverse.input_from_query
#print axioms Tile.Section4.Round3.R5StarTrvStationInverse.eq_reset_of_tag
#print axioms Tile.Section4.Round3.R5StarTrvStationInverse.inPort_ne_launch
#print axioms Tile.Section4.Round3.R5StarTrvStationInverse.spellG_tag_ne_resetStart
#print axioms Tile.Section4.Round3.R5StarTrvStationInverse.travel_station_inverse
#print axioms Tile.Section4.Round3.R5StarTrvStationInverse.travel_station_inverse_same_frame

-- Native exact intake type harness.
#check @Tile.Section4.Round3.R5StarTrvStationInverse.travel_station_inverse
#check @Tile.Section4.Round3.R5StarTrvStationInverse.travel_station_inverse_same_frame
