/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverChoice
public import Tile.Checker.RouteTransport

@[expose] public section


/-!
# Transporting the choice-driver pass (the transport plan §0b, rows S1–S2)

`PassDriverChoice.Driver.pass_declared` is proved against one fixed system `S` and index
`index`.  The SELECT engine needs the same pass at a lattice offset (rows for the choice
stations and the Q6SER return) and, separately, carried into the native joint inventory
under a tile renaming together with a position map and a direction map that may rotate
(the `(ρ, σ, f)` generalization `§0b(i)` asks for, verified for one step by the probe
`an earlier draft-logs/Probe02.lean`).  This module proves both transports for `PassDriverChoice`.

## Row S1 — same-system translate

`Driver.offset v` is `D` with every template entry, launch, exit and blocker translated by
`v`; `Obligations.offset` transports the obligations verbatim (translations are injective
and commute, `RouteOKC.translate` is translation invariant).  This is the `Entry`-valued
analogue of `PassDriver.Driver.offset`/`Obligations.offset`
(`Tile/Section4/Round3/PassDriverShift.lean:50-122`).

## Row S2 — renamed and relocated in a joint system, with rotation

`Driver.mapRot ρ σ f L` is `D` with every template entry's cell moved by `ρ`, its tile
renamed by `f`, and its own station pitch `shift` moved by `L`, the *linear part* of `ρ`:
an affine `ρ = R + c` (rotation `R`, translation `c`) satisfies
`ρ (translate u p) = translate (R u) (ρ p)` for every displacement `u`, so the correct
replacement for `shift` is `R D.shift`, not `ρ D.shift` (which would add the constant `c`
an extra time).  `L` and its defining law `hL` are supplied by the caller — this file never
constructs them for a concrete `ρ` (that is row S5's `rotQn_eq_rotatePosition`
job) — and `mapRot_origin` shows `hL` alone is already enough to carry every
origin-indexed obligation field (`exit_nonfinal`, `parent_produced`, `separated`,
`exit_separated`) through the transport, by the same induction that
`Driver.offset_origin`/`TravelTdnTransport.mapTiles_origin` run for a pure translation or a
pure renaming.  So **`separated` under rotation is not missing anything here**: once a
caller exhibits `(L, hL)` for its concrete `(ρ, σ)` (e.g. translation: `ρ := translate v`,
`σ := id`, `L := id`; rotation: `ρ` a quarter turn about a centre, `L` the same turn about
the origin), `Obligations.mapTilesR` discharges every field, `separated` included.

The receiver law is required only off an exception set `X`, `XSafe`-style
(`Tile/Section4/U4/TravelTdnJ.lean:243-266`, `Tile/Section4/U4/TravelTdnTransport.lean`'s
`routeOK_transportX`): at an exception face the neighbour must already be a carried or
parent blocker.  The forcing face of a step is never an exception face, because its
neighbour is freshly placed (`LocalStepC.fresh`), not occupied — `LocalStepC.mapTilesRX`
derives this instead of assuming it, exactly as `localStepOK_transportX` does for the
forced (non-choice) engine.

* `mapEntryR`, `LocalStepC.mapTilesR`: copied from the probe (no exceptions; one step,
  every face's receiver law preserved).
* `LocalStepC.mapTilesRX`, `RouteOKC.mapTilesR`: the exception-safe step and route versions
  used by the obligations transport.
* `Driver.mapRot`, `Driver.mapRot_origin`, `Driver.Obligations.mapTilesR`: the driver, its
  station-origin law, and the full obligations transport.
* `Driver.pass_declaredJ`: the J-form corollary — `pass_declared` applied to the
  transported obligations, the choice-driver analogue of
  `R5Q6serJForm.offset_regionalJ`/`PassDriverQ6serTable.Certified.offset_regionalJ`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverChoice

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {d : ℕ} {La Lb : Type*} [DecidableEq La] [DecidableEq Lb]

/-! ## Renaming and relocating a move or an entry -/

/-- Relocate a move's cell by `ρ` and rename its tile by `f`. -/
def mapMoveR (ρ : Position d → Position d) (f : PhysicalTile d La → PhysicalTile d Lb)
    (m : PhysicalMove d La) : PhysicalMove d Lb :=
  (ρ m.1, f m.2)

/-- An entry carried by a position map and a tile renaming (the alternative is renamed too).
Copied from the probe `an earlier draft-logs/Probe02.lean`. -/
def mapEntryR (ρ : Position d → Position d) (f : PhysicalTile d La → PhysicalTile d Lb)
    (e : Entry d La) : Entry d Lb :=
  ((ρ e.1.1, f e.1.2), e.2.map f)

omit [DecidableEq La] [DecidableEq Lb] in
theorem mapEntryR_fst (ρ : Position d → Position d) (f : PhysicalTile d La → PhysicalTile d Lb)
    (e : Entry d La) : (mapEntryR ρ f e).1 = mapMoveR ρ f e.1 := rfl

theorem mapEntryR_tiles (ρ : Position d → Position d) (f : PhysicalTile d La → PhysicalTile d Lb)
    (e : Entry d La) : (mapEntryR ρ f e).tiles = e.tiles.image f := by
  cases h : e.2 <;> simp [mapEntryR, Entry.tiles, h, Finset.image_insert, Finset.image_singleton]

omit [DecidableEq La] in
/-- Translating twice commutes (the move-valued analogue of `Position.translate_commute`;
`PassDriverShift.lean`'s local copy is not imported here, so restated). -/
theorem translateMove_comm (u v : Position d) (m : PhysicalMove d La) :
    translateMove u (translateMove v m) = translateMove v (translateMove u m) := by
  simp [translateMove, Position.translate_commute]

omit [DecidableEq La] in
/-- A translated move's position is the translate of the move's position. -/
theorem translateMove_fst (v : Position d) (m : PhysicalMove d La) :
    (translateMove v m).1 = Position.translate v m.1 := rfl

/-- **One checked choice step transports** under `(ρ, σ, f)` with the receiver law at every
face of the placed tile.  The pair at a choice station needs no special case.  Copied from
the probe `an earlier draft-logs/Probe02.lean` (warm route, `EXIT=0`, axioms
`[propext, Classical.choice, Quot.sound]`). -/
theorem LocalStepC.mapTilesR {S : System d La} {index : PortIndex d La} (U : System d Lb)
    (ρ : Position d → Position d) (hρ : Function.Injective ρ) (σ : Direction d → Direction d)
    (hσ : Function.Surjective σ)
    (hstep : ∀ p e, ρ (nbr p e) = nbr (ρ p) (σ e))
    (f : PhysicalTile d La → PhysicalTile d Lb) {occupied : Finset (Position d)}
    {current : PhysicalMove d La} {out : Direction d} {next : Entry d La}
    (hex : ExactAt S index current.2)
    (hrecv : ∀ e, incomingTiles U (f current.2) (σ e) = (incomingTiles S current.2 e).image f)
    (h : LocalStepC S index occupied current out next) :
    LocalStepC U (canonicalIndex U.tileSet) (occupied.image ρ) (ρ current.1, f current.2) (σ out)
      (mapEntryR ρ f next) where
  position := by
    show nbr (ρ current.1) (σ out) = ρ next.1.1
    rw [← hstep, h.position]
  fresh := by
    intro hmem
    obtain ⟨a, ha, hae⟩ := Finset.mem_image.1 hmem
    exact h.fresh (hρ hae ▸ ha)
  receivers := by
    have hU := indexedIncoming_eq_incomingTiles U _ (canonicalIndex_checkB U.tileSet)
    show indexedIncoming U (canonicalIndex U.tileSet) (f current.2) (σ out) = _
    rw [hU, hrecv, ← hex out, h.receivers, mapEntryR_tiles]
  other := by
    intro e' he'
    obtain ⟨e, rfl⟩ := hσ e'
    have hne : e ≠ out := fun h' => he' (by rw [h'])
    have hU := indexedIncoming_eq_incomingTiles U _ (canonicalIndex_checkB U.tileSet)
    rcases h.other e hne with hocc | hempty
    · left
      show nbr (ρ current.1) (σ e) ∈ occupied.image ρ
      rw [← hstep]
      exact Finset.mem_image_of_mem ρ hocc
    · right
      show indexedIncoming U (canonicalIndex U.tileSet) (f current.2) (σ e) = ∅
      rw [hU, hrecv, ← hex e, hempty, Finset.image_empty]

/-- **One checked choice step transports, off an exception set `X`.**  Exactly
`LocalStepC.mapTilesR` except that the receiver law is only required at faces outside `X`;
an exception face must instead already look at an occupied cell (`hX`), the `XSafe`
discharge of a seam.  The forcing face itself is never an exception: it points at the fresh
cell `next.1.1` (`h.fresh`), so it cannot be forced occupied by `hX`. -/
theorem LocalStepC.mapTilesRX {S : System d La} {index : PortIndex d La} (U : System d Lb)
    (ρ : Position d → Position d) (hρ : Function.Injective ρ) (σ : Direction d → Direction d)
    (hσ : Function.Surjective σ)
    (hstep : ∀ p e, ρ (nbr p e) = nbr (ρ p) (σ e))
    (f : PhysicalTile d La → PhysicalTile d Lb)
    (X : PhysicalTile d La → Direction d → Prop)
    {occupied : Finset (Position d)} {current : PhysicalMove d La} {out : Direction d}
    {next : Entry d La}
    (hex : ExactAt S index current.2)
    (hrecv : ∀ e, ¬ X current.2 e →
      incomingTiles U (f current.2) (σ e) = (incomingTiles S current.2 e).image f)
    (hX : ∀ e, X current.2 e → nbr current.1 e ∈ occupied)
    (h : LocalStepC S index occupied current out next) :
    LocalStepC U (canonicalIndex U.tileSet) (occupied.image ρ) (ρ current.1, f current.2) (σ out)
      (mapEntryR ρ f next) where
  position := by
    show nbr (ρ current.1) (σ out) = ρ next.1.1
    rw [← hstep, h.position]
  fresh := by
    intro hmem
    obtain ⟨a, ha, hae⟩ := Finset.mem_image.1 hmem
    exact h.fresh (hρ hae ▸ ha)
  receivers := by
    have hU := indexedIncoming_eq_incomingTiles U _ (canonicalIndex_checkB U.tileSet)
    have hout : ¬ X current.2 out := fun hx => h.fresh (h.position ▸ hX out hx)
    show indexedIncoming U (canonicalIndex U.tileSet) (f current.2) (σ out) = _
    rw [hU, hrecv out hout, ← hex out, h.receivers, mapEntryR_tiles]
  other := by
    intro e' he'
    obtain ⟨e, rfl⟩ := hσ e'
    have hne : e ≠ out := fun h' => he' (by rw [h'])
    by_cases hx : X current.2 e
    · left
      show nbr (ρ current.1) (σ e) ∈ occupied.image ρ
      rw [← hstep]
      exact Finset.mem_image_of_mem ρ (hX e hx)
    · have hU := indexedIncoming_eq_incomingTiles U _ (canonicalIndex_checkB U.tileSet)
      rcases h.other e hne with hocc | hempty
      · left
        show nbr (ρ current.1) (σ e) ∈ occupied.image ρ
        rw [← hstep]
        exact Finset.mem_image_of_mem ρ hocc
      · right
        show indexedIncoming U (canonicalIndex U.tileSet) (f current.2) (σ e) = ∅
        rw [hU, hrecv e hx, ← hex e, hempty, Finset.image_empty]

/-- **A checked route of entries transports, off an exception set `X`.**  `LocalStepC.mapTilesRX`
chained along the route (`Tile.Section4.U4.TravelTdnTransport.routeOK_transportX`'s pattern,
adapted to the pair receivers of a choice driver); the occupied set only grows. -/
theorem RouteOKC.mapTilesR {S : System d La} {index : PortIndex d La} (U : System d Lb)
    (ρ : Position d → Position d) (hρ : Function.Injective ρ) (σ : Direction d → Direction d)
    (hσ : Function.Surjective σ)
    (hstep : ∀ p e, ρ (nbr p e) = nbr (ρ p) (σ e))
    (f : PhysicalTile d La → PhysicalTile d Lb)
    (X : PhysicalTile d La → Direction d → Prop) :
    ∀ (route : List (Entry d La)) (occupied : Finset (Position d)),
      (∀ e ∈ route.dropLast, ExactAt S index e.1.2) →
      (∀ e ∈ route.dropLast, ∀ dir, ¬ X e.1.2 dir →
        incomingTiles U (f e.1.2) (σ dir) = (incomingTiles S e.1.2 dir).image f) →
      (∀ e ∈ route.dropLast, ∀ dir, X e.1.2 dir → nbr e.1.1 dir ∈ occupied) →
      RouteOKC S index occupied route →
      RouteOKC U (canonicalIndex U.tileSet) (occupied.image ρ) (route.map (mapEntryR ρ f))
  | [], _, _, _, _, _ => trivial
  | [_], _, _, _, _, _ => trivial
  | current :: next :: rest, occupied, hexact, hinc, hX, h => by
      obtain ⟨⟨out, hstepC⟩, hrest⟩ := h
      have hmem : current ∈ (current :: next :: rest).dropLast := by
        simp [List.dropLast_cons_cons]
      refine ⟨⟨σ out, LocalStepC.mapTilesRX U ρ hρ σ hσ hstep f X
        (hexact current hmem) (hinc current hmem) (hX current hmem) hstepC⟩, ?_⟩
      have hsub : ∀ e ∈ (next :: rest).dropLast, e ∈ (current :: next :: rest).dropLast :=
        fun e he => by rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ he
      have heq : insert (ρ current.1.1) (occupied.image ρ) = (insert current.1.1 occupied).image ρ :=
        (Finset.image_insert ρ current.1.1 occupied).symm
      show RouteOKC U (canonicalIndex U.tileSet) (insert (ρ current.1.1) (occupied.image ρ))
        ((next :: rest).map (mapEntryR ρ f))
      rw [heq]
      exact RouteOKC.mapTilesR U ρ hρ σ hσ hstep f X (next :: rest) (insert current.1.1 occupied)
        (fun e he => hexact e (hsub e he))
        (fun e he dir hx => hinc e (hsub e he) dir hx)
        (fun e he dir hx => Finset.mem_insert_of_mem (hX e (hsub e he) dir hx))
        hrest

/-! ## Row S1 — same-system translate; row S2 — renamed and relocated, with rotation -/

namespace Driver

variable (D : Driver d La)

/-! ### `Driver.offset` (row S1) -/

/-- **The driver `D` placed at offset `v`** — same system, no renaming (the `Entry`-valued
analogue of `PassDriver.Driver.offset`, `Tile/Section4/Round3/PassDriverShift.lean:50-60`). -/
def offset (v : Position d) : Driver d La where
  State := D.State
  Sym := D.Sym
  step := D.step
  shift := D.shift
  template := fun s σ => (D.template s σ).map (translateEntry v)
  first := fun s σ => translateMove v (D.first s σ)
  exit := fun s σ final => translateMove v (D.exit s σ final)
  carried := fun s σ final => (D.carried s σ final).image (Position.translate v)
  parent := fun s σ final => (D.parent s σ final).image (Position.translate v)
  live := D.live

/-! ### `Driver.mapRot` (row S2) -/

/-- **The driver `D` relocated by `ρ`, its tiles renamed by `f`, directions permuted by
`σ`.**  `shift` moves to `L D.shift`, `L` the *linear part* of `ρ` supplied by the caller
(see the module docstring): for an affine `ρ` this is `ρ`'s rotation without its constant
offset, and it is `L`, not `ρ`, that must iterate to give the new row's station pitch. -/
def mapRot (ρ : Position d → Position d) (σ : Direction d → Direction d)
    (f : PhysicalTile d La → PhysicalTile d Lb) (L : Position d → Position d) :
    Driver d Lb where
  State := D.State
  Sym := D.Sym
  step := D.step
  shift := L D.shift
  template := fun s b => (D.template s b).map (mapEntryR ρ f)
  first := fun s b => mapMoveR ρ f (D.first s b)
  exit := fun s b final => mapMoveR ρ f (D.exit s b final)
  carried := fun s b final => (D.carried s b final).image ρ
  parent := fun s b final => (D.parent s b final).image ρ
  live := D.live

omit [DecidableEq La] [DecidableEq Lb] in
/-- The last station of a word is unchanged by `mapRot` (same states, same symbols, same
`step`; only positions and tiles move). -/
theorem mapRot_lastStation (ρ : Position d → Position d) (σ : Direction d → Direction d)
    (f : PhysicalTile d La → PhysicalTile d Lb) (L : Position d → Position d) :
    ∀ (w : List D.Sym) (s : D.State) (σ' : D.Sym),
      (D.mapRot ρ σ f L).lastStation s σ' w = D.lastStation s σ' w
  | [], _, _ => rfl
  | σ'' :: w, s, σ' => mapRot_lastStation ρ σ f L w (D.step s σ') σ''

variable {D}

omit [DecidableEq La] in
/-- The station origins of a translated driver are those of the driver (shift unchanged). -/
theorem offset_origin (v : Position d) (k : ℕ) : (D.offset v).origin k = D.origin k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      show Position.translate D.shift ((D.offset v).origin k) =
        Position.translate D.shift (D.origin k)
      rw [ih]

/-- **The obligations transport to every offset.** -/
theorem Obligations.offset {S : System d La} {index : PortIndex d La}
    (O : D.Obligations S index) (v : Position d) : (D.offset v).Obligations S index where
  head_first := by
    intro s σ
    show ((D.template s σ).map (translateEntry v)).head? = some (translateMove v (D.first s σ), none)
    rw [List.head?_map, O.head_first s σ]
    rfl
  nodup := by
    intro s σ final hlive
    have h := (O.nodup s σ final hlive).map (Position.translate_injective v)
    show ((((D.template s σ).map (translateEntry v)).map fun (e : Entry d La) => e.1.1) ++
      [(translateMove v (D.exit s σ final)).1]).Nodup
    have heq : ((((D.template s σ).map (translateEntry v)).map fun (e : Entry d La) => e.1.1) ++
        [(translateMove v (D.exit s σ final)).1]) =
        ((((D.template s σ).map fun (e : Entry d La) => e.1.1) ++
          [(D.exit s σ final).1])).map (Position.translate v) := by
      simp [translateEntry, translateMove, List.map_map, List.map_append, Function.comp_def]
    rw [heq]
    exact h
  route := by
    intro s σ final hlive
    have h := RouteOKC.translate _ _ (O.route s σ final hlive) v
    show RouteOKC S index ((D.carried s σ final).image (Position.translate v) ∪
        (D.parent s σ final).image (Position.translate v))
      ((D.template s σ).map (translateEntry v) ++ [(translateMove v (D.exit s σ final), none)])
    rw [← Finset.image_union]
    simpa [List.map_append, translateEntry] using h
  exit_nonfinal := by
    intro s σ σ'
    have h := O.exit_nonfinal s σ σ'
    show translateMove v (D.first (D.step s σ) σ') =
      translateMove D.shift (translateMove v (D.exit s σ false))
    rw [h, translateMove_comm]
  parent_produced := by
    intro s σ σ' final p hp
    obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q, hq, hqp⟩ := O.parent_produced s σ σ' final p0 hp0
    refine ⟨translateEntry v q, List.mem_map.mpr ⟨q, hq, rfl⟩, ?_⟩
    show Position.translate v p0 = Position.translate D.shift (Position.translate v q.1.1)
    rw [hqp, Position.translate_commute]
  separated := by
    intro j hj s σ s' σ' q hq q' hq' heq
    obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
    obtain ⟨q0', hq0', rfl⟩ := List.mem_map.mp hq'
    apply O.separated j hj s σ s' σ' q0 hq0 q0' hq0'
    apply Position.translate_injective v
    have horigin : (D.offset v).origin j = D.origin j := offset_origin v j
    simp only [translateEntry, translateMove_fst, horigin] at heq
    rw [← heq, Position.translate_commute]
  exit_separated := by
    intro j hj s σ s' σ' hlive' q hq heq
    obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
    apply O.exit_separated j hj s σ s' σ' hlive' q0 hq0
    apply Position.translate_injective v
    have horigin : (D.offset v).origin j = D.origin j := offset_origin v j
    simp only [translateEntry, translateMove_fst, horigin] at heq
    rw [Position.translate_commute]
    exact heq
  exact := by
    intro s σ q hq
    obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
    exact O.exact s σ q0 hq0

#print axioms Obligations.offset

omit [DecidableEq La] [DecidableEq Lb] in
/-- **Stations relocate by `ρ`'s linear part.**  From `hL` alone (no assumption that `ρ`
itself is linear or that `L` is additive — the induction supplies that), `ρ` applied to a
zero-origin point translated by `D`'s own station origin equals `D.mapRot`'s station origin
applied to `ρ`'s image of that point.  The `offset_origin`/`TravelTdnTransport.mapTiles_origin`
fact, generalized from a pure translation or a pure renaming to an affine `ρ`. -/
theorem mapRot_origin (ρ : Position d → Position d) (σ : Direction d → Direction d)
    (f : PhysicalTile d La → PhysicalTile d Lb) (L : Position d → Position d)
    (hL : ∀ u p, ρ (Position.translate u p) = Position.translate (L u) (ρ p)) :
    ∀ (k : ℕ) (p : Position d),
      ρ (Position.translate (D.origin k) p) =
        Position.translate ((D.mapRot ρ σ f L).origin k) (ρ p) := by
  have h0 : ∀ q : Position d, Position.translate (0 : Position d) q = q := by
    intro q
    funext i
    simp [Position.translate_apply]
  have hassoc : ∀ (u v q : Position d),
      Position.translate (Position.translate u v) q = Position.translate u (Position.translate v q) := by
    intro u v q
    funext i
    simp only [Position.translate_apply]
    ring
  intro k
  induction k with
  | zero =>
      intro p
      show ρ (Position.translate (0 : Position d) p) = Position.translate (0 : Position d) (ρ p)
      rw [h0, h0]
  | succ k ih =>
      intro p
      show ρ (Position.translate (Position.translate D.shift (D.origin k)) p) =
        Position.translate (Position.translate (L D.shift) ((D.mapRot ρ σ f L).origin k)) (ρ p)
      rw [hassoc, hL, ih, hassoc]

/-- **The obligations of a relocated, renamed driver** in the joint system `U`, against the
canonical index of `U`: from the obligations in `S`, the receiver law off the exception
faces `X` (`hinc`) and the `XSafe` discharge of those faces at carried/parent cells (`hX`).
Every origin-indexed field transports by `mapRot_origin`; `separated`/`exit_separated` need
nothing beyond it and the injectivity of `ρ`. -/
theorem Obligations.mapTilesR {S : System d La} {index : PortIndex d La}
    (O : D.Obligations S index) (U : System d Lb)
    (ρ : Position d → Position d) (hρ : Function.Injective ρ) (σ : Direction d → Direction d)
    (hσ : Function.Surjective σ) (hstep : ∀ p e, ρ (nbr p e) = nbr (ρ p) (σ e))
    (f : PhysicalTile d La → PhysicalTile d Lb) (L : Position d → Position d)
    (hL : ∀ u p, ρ (Position.translate u p) = Position.translate (L u) (ρ p))
    (X : PhysicalTile d La → Direction d → Prop)
    (hinc : ∀ s b, ∀ m ∈ D.template s b, ∀ e, ¬ X m.1.2 e →
      incomingTiles U (f m.1.2) (σ e) = (incomingTiles S m.1.2 e).image f)
    (hX : ∀ s b final, ∀ m ∈ D.template s b, ∀ e, X m.1.2 e →
      nbr m.1.1 e ∈ D.carried s b final ∪ D.parent s b final) :
    (D.mapRot ρ σ f L).Obligations U (canonicalIndex U.tileSet) where
  head_first := by
    intro s b
    show ((D.template s b).map (mapEntryR ρ f)).head? = some (mapMoveR ρ f (D.first s b), none)
    rw [List.head?_map, O.head_first s b]
    rfl
  nodup := by
    intro s b final hlive
    have h := (O.nodup s b final hlive).map hρ
    show ((((D.template s b).map (mapEntryR ρ f)).map fun (e : Entry d Lb) => e.1.1) ++
      [(mapMoveR ρ f (D.exit s b final)).1]).Nodup
    have heq : ((((D.template s b).map (mapEntryR ρ f)).map fun (e : Entry d Lb) => e.1.1) ++
        [(mapMoveR ρ f (D.exit s b final)).1]) =
        ((((D.template s b).map fun (e : Entry d La) => e.1.1) ++ [(D.exit s b final).1])).map ρ := by
      simp [mapEntryR, mapMoveR, List.map_map, List.map_append, Function.comp_def]
    rw [heq]
    exact h
  route := by
    intro s b final hlive
    have h := RouteOKC.mapTilesR U ρ hρ σ hσ hstep f X (D.template s b ++ [(D.exit s b final, none)])
      (D.carried s b final ∪ D.parent s b final)
      (by rw [List.dropLast_concat]; exact O.exact s b)
      (by rw [List.dropLast_concat]; exact hinc s b)
      (by rw [List.dropLast_concat]; exact hX s b final)
      (O.route s b final hlive)
    show RouteOKC U (canonicalIndex U.tileSet)
      ((D.carried s b final).image ρ ∪ (D.parent s b final).image ρ)
      ((D.template s b).map (mapEntryR ρ f) ++ [(mapMoveR ρ f (D.exit s b final), none)])
    rw [← Finset.image_union]
    simpa [List.map_append, mapEntryR, mapMoveR] using h
  exit_nonfinal := by
    intro s b b'
    show mapMoveR ρ f (D.first (D.step s b) b') =
      translateMove (L D.shift) (mapMoveR ρ f (D.exit s b false))
    rw [O.exit_nonfinal s b b']
    show (ρ (Position.translate D.shift (D.exit s b false).1), f (D.exit s b false).2) =
      (Position.translate (L D.shift) (ρ (D.exit s b false).1), f (D.exit s b false).2)
    rw [hL]
  parent_produced := by
    intro s b b' final p hp
    obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q, hq, hqp⟩ := O.parent_produced s b b' final p0 hp0
    refine ⟨mapEntryR ρ f q, List.mem_map_of_mem hq, ?_⟩
    show ρ p0 = Position.translate (L D.shift) (mapEntryR ρ f q).1.1
    rw [hqp, hL]
    rfl
  separated := by
    intro j hj s b s' b' q hq q' hq' heq
    obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
    obtain ⟨q0', hq0', rfl⟩ := List.mem_map.mp hq'
    apply O.separated j hj s b s' b' q0 hq0 q0' hq0'
    apply hρ
    rw [mapRot_origin ρ σ f L hL j q0.1.1]
    exact heq
  exit_separated := by
    intro j hj s b s' b' hlive' q hq heq
    obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
    apply O.exit_separated j hj s b s' b' hlive' q0 hq0
    apply hρ
    rw [mapRot_origin ρ σ f L hL j q0.1.1]
    exact heq
  exact := by
    intro s b q _
    exact exactAt_of_checkB U (canonicalIndex U.tileSet) (canonicalIndex_checkB U.tileSet) q.1.2

#print axioms Obligations.mapTilesR

/-! ## The J-form corollary -/

/-- **The J-form**: `pass_declared` applied to the transported choice-driver obligations —
the choice-driver analogue of `R5Q6serJForm.offset_regionalJ`/
`PassDriverQ6serTable.Certified.offset_regionalJ`.  From the obligations of `D` against
`S`, the receiver law off the exception faces `X` and the `XSafe` discharge of those faces,
the relocated, renamed driver `D.mapRot ρ σ f L` has, in `U`, a declared run of its
schedule for every word reaching a live last station, from a `PassCut` of `U`. -/
theorem pass_declaredJ {S : System d La} {index : PortIndex d La}
    (O : D.Obligations S index) (U : System d Lb) (hτ : U.temperature = 1)
    (ρ : Position d → Position d) (hρ : Function.Injective ρ) (σ : Direction d → Direction d)
    (hσ : Function.Surjective σ) (hstep : ∀ p e, ρ (nbr p e) = nbr (ρ p) (σ e))
    (f : PhysicalTile d La → PhysicalTile d Lb) (L : Position d → Position d)
    (hL : ∀ u p, ρ (Position.translate u p) = Position.translate (L u) (ρ p))
    (X : PhysicalTile d La → Direction d → Prop)
    (hinc : ∀ s b, ∀ m ∈ D.template s b, ∀ e, ¬ X m.1.2 e →
      incomingTiles U (f m.1.2) (σ e) = (incomingTiles S m.1.2 e).image f)
    (hX : ∀ s b final, ∀ m ∈ D.template s b, ∀ e, X m.1.2 e →
      nbr m.1.1 e ∈ D.carried s b final ∪ D.parent s b final) :
    ∀ (w : List D.Sym) (s : D.State) (σ' : D.Sym) (st : U.State),
      D.live (D.lastStation s σ' w).1 (D.lastStation s σ' w).2 = true →
      (D.mapRot ρ σ f L).PassCut U st s σ' w →
      ∃ fin, DeclRun U st ((D.mapRot ρ σ f L).passSchedule s (σ' :: w)) fin ∧
        ∃ fr : EnabledFrontier U fin, fr.moves = {(D.mapRot ρ σ f L).finalExit s σ' w} := by
  intro w s σ' st hlive hcut
  have hlive' : (D.mapRot ρ σ f L).live ((D.mapRot ρ σ f L).lastStation s σ' w).1
      ((D.mapRot ρ σ f L).lastStation s σ' w).2 = true := by
    rw [mapRot_lastStation]
    exact hlive
  exact (D.mapRot ρ σ f L).pass_declared U (canonicalIndex U.tileSet)
    (Obligations.mapTilesR O U ρ hρ σ hσ hstep f L hL X hinc hX) hτ w s σ' st hlive' hcut

#print axioms pass_declaredJ

end Driver

end Tile.Section4.Round3.PassDriverChoice
