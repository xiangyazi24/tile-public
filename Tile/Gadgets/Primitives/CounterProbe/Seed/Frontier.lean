/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Gadgets.Primitives.CounterProbe.Seed.Column

@[expose] public section


/-!
# The exact growth front of row zero

The classification theorem of the launch layer: at every canonical stage of row
zero, and at the sentinel stage, **exactly one** position of the whole lattice
admits an attachment, and at that position **exactly one** tile of the whole
inventory attaches.

```text
stage L n,  n ≤ 26 * width   →  the unique candidate is (cellAt L n, tileAt L n)
stage L (26 * width + 1)     →  the unique candidate is the end-of-word head
                                at the sentinel hub's outward door
```

Both quantifiers are the literal ones: an arbitrary position of `Position 3` and
an arbitrary tile of `Inventory.tileSet`. Nothing is decided by a finite table:
the proof runs the temperature-one attachment law backwards to an occupied
neighbouring cell, identifies that cell as a launch-layer site or as a
already-placed canonical cell, and then reads off where its positive faces point
and who may consume the label they carry.

## The three mechanisms, and where each is used

* **Occupancy.** A blocked door is removed because its cell is *filled*, never
  because a glue failed to match: `occupied_doorCell`, `occupied_bumpCell`,
  `occupied_sentinelCell`. Every blocker's face toward the hub is blank, which
  is exactly why `port_positive_occupied` holds for the launch layer.
* **Vacancy.** The free reader door, the hub cells and the sentinel's outward
  door are the cells the seed deliberately does not fill.
* **Label uniqueness.** `west_borrow_unique`, `bodySeam_consumer` and
  `eow_entry_unique` name the single tile of the inventory that reads each of
  the three labels a growth front ever publishes.

**Certified reimplementation, not a transcription.** Meunier et al. §4.2.3 gives
no seed and no candidate table; everything here stands on its own proofs.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Seed

open Tile.ATAM
open Tile.Gadgets.CounterProbe.Inventory
open Tile.Gadgets.CounterProbe.Layout (pt)
open Tile.Gadgets.CounterProbe.Geometry (columnBase sweepPlane signOf)

/-! ## 1. Decoding the placement counter one step forward -/

/-- The phase index of a placement that is not a hub. -/
theorem fin26_one : (⟨1, by omega⟩ : Fin 26) = 1 := rfl

/-- Inside a column, the next placement is the next phase. -/
theorem cellAt_succ_inner (L : Layout.Data) {m : ℕ} (h : m % 26 < 25) :
    cellAt L (m + 1) =
      colCell L (m / 26) (⟨m % 26, h⟩ : Fin 25).succ := by
  rw [cellAt]
  congr 1
  · omega
  · exact Fin.ext (by simp [phaseIdx]; omega)

/-- Inside a column, the next tile is the next phase's tile. -/
theorem tileAt_succ_inner (L : Layout.Data) {m : ℕ} (h : m % 26 < 25) :
    tileAt L (m + 1) =
      colTile L (m / 26) (⟨m % 26, h⟩ : Fin 25).succ := by
  rw [tileAt]
  congr 1
  · omega
  · exact Fin.ext (by simp [phaseIdx]; omega)

/-- After a column's exit, the next placement is the next column's hub. -/
theorem cellAt_succ_exit (L : Layout.Data) {m : ℕ} (h : m % 26 = 25) :
    cellAt L (m + 1) = hubCell L (m / 26 + 1) := by
  rw [cellAt, ← colCell_zero]
  congr 1
  · omega
  · exact Fin.ext (by simp [phaseIdx]; omega)

/-- After a column's exit, the next tile is the hub tile of the borrow that exit
published. -/
theorem tileAt_succ_exit (L : Layout.Data) {m : ℕ} (h : m % 26 = 25) :
    tileAt L (m + 1) = hubTile (borrowIn L (m / 26 + 1)) := by
  rw [tileAt, ← colTile_zero]
  congr 1
  · omega
  · exact Fin.ext (by simp [phaseIdx]; omega)

/-- A placement at a hub, decoded. -/
theorem cellAt_hub (L : Layout.Data) {m : ℕ} (h : m % 26 = 0) :
    cellAt L m = hubCell L (m / 26) := by
  rw [cellAt, ← colCell_zero]
  congr 1
  exact Fin.ext (by simp [phaseIdx]; omega)

/-- A placement at an exit, decoded. -/
theorem cellAt_exit (L : Layout.Data) {m : ℕ} (h : m % 26 = 25) :
    cellAt L m = colCell L (m / 26) 25 := by
  rw [cellAt]
  congr 1
  exact Fin.ext (by simp [phaseIdx]; omega)

/-- A placement inside a column, decoded. -/
theorem cellAt_inner (L : Layout.Data) {m : ℕ} (h : m % 26 < 25) :
    cellAt L m = colCell L (m / 26) (⟨m % 26, h⟩ : Fin 25).castSucc := by
  rw [cellAt]
  congr 1

/-! ## 2. Where the positive faces of a placed cell point

The launch layer's own faces are handled by `seed_face_vacuum`. This section
does the same for a cell of an ordinary column, and then for the sentinel hub.
Each positive face lands either on the next scheduled cell of the canonical
growth — and then the label it carries is recorded — or on a cell that the
stage has already filled. -/

/-- **The face inventory of a placed ordinary column cell, as cells.** A
positive face of phase `m % 26` of column `m / 26` points at the next scheduled
cell of the canonical growth, at an earlier scheduled cell, at that hub's
outward door, at that hub's blocked reader door, or — at column zero only — at
the seed's start tile.

In the growth case the label is named: an intra-column seam of the column's own
history, or the outgoing borrow of its exit. -/
theorem colCell_face_target (L : Layout.Data) {m : ℕ}
    {d : Tile.Geometry.Direction 3} {g : Glue}
    (h : port (colRole L (m / 26) (phaseIdx m)) d = some g) :
    (Tile.Geometry.Position.translate d.step (cellAt L m) = cellAt L (m + 1) ∧
        ((∃ j : Fin 25, (j : ℕ) = m % 26 ∧
            d = phaseStep (bit L (m / 26)) (borrowIn L (m / 26)) j ∧
            g = .bodySeam j (bit L (m / 26)) (borrowIn L (m / 26))) ∨
          (m % 26 = 25 ∧ d = east ∧
            g = .borrow (borrowIn L (m / 26 + 1))))) ∨
      (∃ m', m' < m ∧
        Tile.Geometry.Position.translate d.step (cellAt L m) = cellAt L m') ∨
      (Tile.Geometry.Position.translate d.step (cellAt L m) = doorCell L (m / 26) ∧
        d = outw ∧ g = .eowDoor (borrowIn L (m / 26))) ∨
      Tile.Geometry.Position.translate d.step (cellAt L m) = bumpCell L (m / 26) ∨
      Tile.Geometry.Position.translate d.step (cellAt L m) = sitePos L .start := by
  have hval : ((phaseIdx m : Fin 26) : ℕ) = m % 26 := rfl
  rcases body_port_direction h with ⟨hk0, hcase⟩ | ⟨hk25, hd, hg⟩ | ⟨j, hj, hd, hg⟩ |
      ⟨j, hj, hd, hg⟩
  · -- The hub: three doors and the borrow it read.
    rw [hval] at hk0
    have hcell : cellAt L m = hubCell L (m / 26) := cellAt_hub L hk0
    rcases hcase with ⟨rfl, -⟩ | ⟨rfl, hgdoor⟩ | ⟨rfl, hg⟩ | ⟨rfl, hg⟩
    · -- West: the start tile at column zero, the previous exit afterwards.
      rw [hcell, hubCell_west]
      cases hi : m / 26 with
      | zero => exact Or.inr (Or.inr (Or.inr (Or.inr (westOfHub_zero L))))
      | succ i =>
          refine Or.inr (Or.inl ⟨26 * i + 25, by omega, ?_⟩)
          rw [westOfHub_succ, cellAt_exit L (show (26 * i + 25) % 26 = 25 by omega)]
          congr 1
          omega
    · -- Outward: the end-of-word door, filled by the launch layer's guard at an
      -- ordinary bit and left vacant at the sentinel.
      exact Or.inr (Or.inr (Or.inl
        ⟨by rw [hcell, ← doorCell_eq_translate], rfl, hgdoor⟩))
    · -- The upward reader door.
      cases hb : bit L (m / 26) with
      | true =>
          refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
          rw [hcell, ← hubCell_bumpSide_bit, hb]
          rfl
      | false =>
          refine Or.inl ⟨?_, Or.inl ⟨0, by simp [hk0], ?_, ?_⟩⟩
          · rw [hcell, show up = bumpSide (!bit L (m / 26)) by rw [hb]; rfl,
              hubCell_bumpSide_not_bit, ← colCell_one,
              cellAt_succ_inner L (by omega)]
            congr 1
            exact Fin.ext (by simp [hk0])
          · rw [phaseStep_zero]; rfl
          · exact hg
    · -- The downward reader door.
      cases hb : bit L (m / 26) with
      | false =>
          refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
          rw [hcell, ← hubCell_bumpSide_bit, hb]
          rfl
      | true =>
          refine Or.inl ⟨?_, Or.inl ⟨0, by simp [hk0], ?_, ?_⟩⟩
          · rw [hcell, show dn = bumpSide (!bit L (m / 26)) by rw [hb]; rfl,
              hubCell_bumpSide_not_bit, ← colCell_one,
              cellAt_succ_inner L (by omega)]
            congr 1
            exact Fin.ext (by simp [hk0])
          · rw [phaseStep_zero]; rfl
          · exact hg
  · -- The exit: the borrow chain east, into the next column's hub.
    rw [hval] at hk25
    subst hd
    refine Or.inl ⟨?_, Or.inr ⟨hk25, rfl, ?_⟩⟩
    · rw [cellAt_exit L hk25, colCell_exit_east, cellAt_succ_exit L hk25]
    · rw [hg]
      rfl
  · -- The step to the next phase of the same column.
    rw [hval] at hj
    have hjlt : m % 26 < 25 := by rw [← hj]; exact j.isLt
    have hjeq : j = ⟨m % 26, hjlt⟩ := Fin.ext hj
    refine Or.inl ⟨?_, Or.inl ⟨j, hj, hd, hg⟩⟩
    rw [cellAt_inner L hjlt, cellAt_succ_inner L hjlt, hd, ← hjeq]
    exact colCell_succ L (m / 26) j
  · -- The step back to the previous phase of the same column.
    rw [hval] at hj
    have hjlt : (j : ℕ) < 25 := j.isLt
    have hcell : cellAt L m = colCell L (m / 26) j.succ := by
      rw [cellAt]
      congr 1
      exact Fin.ext (by simp [phaseIdx]; omega)
    refine Or.inr (Or.inl ⟨m - 1, by omega, ?_⟩)
    have hprev : cellAt L (m - 1) = colCell L (m / 26) j.castSucc := by
      rw [cellAt]
      congr 1
      · omega
      · exact Fin.ext (by simp [phaseIdx]; omega)
    rw [hcell, hprev, hd, ← colCell_succ L (m / 26) j,
      Tile.Geometry.Direction.step_opposite, Tile.Geometry.Position.translate_neg]

/-! ## 3. Cells the canonical growth never occupies

The two planes the launch layer lives in are outward of every column cell, so a
door of the launch layer is never claimed by a column. -/

/-- **No canonical cell lies in the plane of the backbone.** Every column cell
sits at or inward of the hub plane, while the seed's guards and connectors sit
one plane outward of it. -/
theorem cellAt_ne_doorCell (L : Layout.Data) (m i : ℕ) :
    cellAt L m ≠ doorCell L i := by
  intro hEq
  have hloc := Frame.frameEmbed_injective L hEq
  have hy := Geometry.columnPath_y_bounds (m / 26) 0 (bit L (m / 26))
    (outDigit L (m / 26))
    (Incidence.columnCell_mem (m / 26) 0 (bit L (m / 26)) (outDigit L (m / 26))
      (phaseIdx m))
  rw [hloc] at hy
  simp only [Layout.pt_one, sweepPlane] at hy
  omega

/-! ## 4. The exact growth front of a canonical stage -/

/-- **The exact candidate set of every canonical stage.** For an arbitrary
position of the lattice and an arbitrary tile of the inventory, the tile
attaches at that position exactly when the position is the next cell of the
canonical row-zero growth and the tile is that cell's canonical tile.

The theorem covers every stage from the bare launch layer up to and including
the one that places the end-of-word hub, so its instances are: the initial
candidate classifier, the reader-branch classifier of every column, and the
serial handoff into every later hub. -/
theorem stage_canAttach_iff (L : Layout.Data) {n : ℕ} (hn : n ≤ 26 * L.width)
    {st : (system L).State} (hst : st.1 = stage L n)
    (p : Tile.Geometry.Position 3) (t : TileType 3 (GluePort Glue)) :
    (system L).CanAttach st p t ↔ p = cellAt L n ∧ t = tileAt L n := by
  constructor
  · intro hattach
    obtain ⟨r, d, u, g, hrt, hvac, hnb, hport, hu⟩ := canAttach_elim L hattach
    rw [hst] at hvac hnb
    -- The supporting neighbour is a cell of the launch layer, or a cell the
    -- canonical growth has already placed.
    rcases stage_occupied L hnb with hseed | ⟨m, hm, hq, hut⟩
    · -- A launch-layer cell: only the start tile faces vacuum, and it faces
      -- hub zero, which is occupied at every later stage.
      have hback : Tile.Geometry.Position.translate d.opposite.step
          (Tile.Geometry.Position.translate d.step p) = p := by
        rw [Tile.Geometry.Direction.step_opposite,
          Tile.Geometry.Position.translate_neg]
      obtain ⟨-, hde, hgb, hp⟩ :=
        seed_face_vacuum L (stage_subconfiguration L (show n ≤ 26 * L.width + 1 by omega))
          hseed hu (by rw [hback]; exact hvac)
      rw [hback] at hp
      have hd : d = west := by
        have := congrArg Tile.Geometry.Direction.opposite hde
        rwa [Tile.Geometry.Direction.opposite_opposite, east_opposite] at this
      have hn0 : n = 0 := by
        by_contra hne
        rw [hp, ← cellAt_hub L (show (0 : ℕ) % 26 = 0 by omega)] at hvac
        rw [stage_apply_cellAt L (show 0 < n by omega)] at hvac
        exact absurd hvac (by simp)
      subst hn0
      subst hd
      refine ⟨by rw [hp, ← cellAt_hub L (show (0 : ℕ) % 26 = 0 by omega)], ?_⟩
      rw [hgb] at hport
      rw [← hrt, west_borrow_unique r true hport]
      rfl
    · -- An already-placed canonical cell: read off where its faces point.
      subst hut
      have hport' : port (colRole L (m / 26) (phaseIdx m)) d.opposite = some g := by
        rw [← hu, tileAt, colTile, roleTile_apply]
      have hq' : Tile.Geometry.Position.translate d.opposite.step (cellAt L m) = p := by
        rw [← hq, Tile.Geometry.Direction.step_opposite,
          Tile.Geometry.Position.translate_neg]
      rcases colCell_face_target L hport' with ⟨htgt, hlab⟩ | ⟨m', hm', htgt⟩ |
          ⟨htgt, -, -⟩ | htgt | htgt
      · -- The growth front: the next scheduled cell, and its unique consumer.
        have hpt : p = cellAt L (m + 1) := hq'.symm.trans htgt
        have hmn : m + 1 = n := by
          by_contra hne
          have hlt : m + 1 < n := by omega
          rw [hpt, stage_apply_cellAt L hlt] at hvac
          exact absurd hvac (by simp)
        subst hmn
        refine ⟨hpt, ?_⟩
        rcases hlab with ⟨j, hjval, hd, hg⟩ | ⟨hexit, hd, hg⟩
        · -- An intra-column seam: only the next phase of that history reads it.
          have hdd : d = (phaseStep (bit L (m / 26)) (borrowIn L (m / 26)) j).opposite := by
            have := congrArg Tile.Geometry.Direction.opposite hd
            rwa [Tile.Geometry.Direction.opposite_opposite] at this
          rw [hdd, hg] at hport
          have hjlt : m % 26 < 25 := by rw [← hjval]; exact j.isLt
          rw [← hrt, bodySeam_consumer hport, tileAt_succ_inner L hjlt, colTile,
            colRole]
          congr 2
          exact Fin.ext (by simpa using hjval)
        · -- The borrow chain: only the hub of that borrow reads it.
          have hdd : d = west := by
            have := congrArg Tile.Geometry.Direction.opposite hd
            rwa [Tile.Geometry.Direction.opposite_opposite, east_opposite] at this
          rw [hdd, hg] at hport
          rw [← hrt, west_borrow_unique r _ hport, tileAt_succ_exit L hexit]
      · -- An earlier cell of the growth: already occupied.
        exfalso
        rw [hq'.symm.trans htgt, stage_apply_cellAt L (show m' < n by omega)] at hvac
        exact absurd hvac (by simp)
      · -- The hub's outward door: filled by the launch layer's guard.
        exfalso
        have hi : m / 26 < L.width := by omega
        rw [hq'.symm.trans htgt, stage_apply_of_ne L
          (fun m'' _ => cellAt_ne_doorCell L m'' (m / 26)),
          occupied_doorCell L hi] at hvac
        exact absurd hvac (by simp)
      · -- The hub's blocked reader door: filled by the launch layer's bump.
        exfalso
        have hi : m / 26 < L.width := by omega
        have hocc : rawSeed L (bumpCell L (m / 26)) =
            some (roleTile (.seedBump (bit L (m / 26)))) := occupied_bumpCell L hi
        rw [hq'.symm.trans htgt,
          (stage_subconfiguration L (show n ≤ 26 * L.width + 1 by omega)) _ _ hocc]
          at hvac
        exact absurd hvac (by simp)
      · -- The seed's start tile.
        exfalso
        have hocc : rawSeed L (sitePos L .start) =
            some (roleTile (role L .start)) := rawSeed_sitePos trivial
        rw [hq'.symm.trans htgt,
          (stage_subconfiguration L (show n ≤ 26 * L.width + 1 by omega)) _ _ hocc]
          at hvac
        exact absurd hvac (by simp)
  · rintro ⟨rfl, rfl⟩
    exact stage_canAttach_next L hn hst

/-- **The growth order of row zero is forced, not assumed.** Since exactly one
placement is enabled at a canonical stage, every one-tile step out of that stage
lands on the next canonical stage. No fairness assumption, no scheduling choice
and no terminality hypothesis enters anywhere: the launch layer leaves the
system with a single legal move at a time. -/
theorem stage_oneStep_unique (L : Layout.Data) {n : ℕ} (hn : n ≤ 26 * L.width)
    {st st' : (system L).State} (hst : st.1 = stage L n)
    (hstep : (system L).OneStep st st') : st'.1 = stage L (n + 1) := by
  obtain ⟨p, t, hattach, rfl⟩ :=
    ((system L).oneStep_iff_exists_canAttach st st').mp hstep
  obtain ⟨hp, ht⟩ := (stage_canAttach_iff L hn hst p t).mp hattach
  rw [System.attachState_val, hst, hp, ht, stage_succ]

/-! ## 5. The sentinel stage

At the sentinel column the launch layer fills **both** micro-`z` reader doors
and leaves the outward door open, so the classification above changes shape: the
hub's two reader branches are occupied, and the only positive face pointing at a
vacant cell is the end-of-word door. -/

/-- The sentinel hub's two micro-`z` neighbours are the launch layer's two
sentinel blockers: the blocked reader door is the blocker of the digit's own
sign. -/
theorem bumpCell_width (L : Layout.Data) :
    bumpCell L L.width = sentinelCell L (bit L L.width) := rfl

/-- …and the cell a reader branch of the sentinel column would need is the other
blocker. This is the occupancy that suppresses both bit branches. -/
theorem colCell_width_one (L : Layout.Data) :
    colCell L L.width 1 = sentinelCell L (!bit L L.width) := by
  rw [colCell_one, freeDoorCell, sentinelCell]
  congr 2
  cases bit L L.width <;> simp [signOf]

/-- The end-of-word door is not a micro-`z` reader door: it lies one plane
outward of the hub, not beside it. -/
theorem doorCell_ne_sentinelCell (L : Layout.Data) (s : Bool) :
    doorCell L L.width ≠ sentinelCell L s := by
  intro hEq
  have hloc := Frame.frameEmbed_injective L hEq
  have := congrFun hloc 1
  simp only [Layout.pt_one] at this
  omega

/-- **The exact candidate set of the sentinel stage.** Once the end-of-word hub
is placed, an arbitrary tile of the inventory attaches at an arbitrary position
exactly when the position is the sentinel hub's outward door and the tile is the
end-of-word head of the borrow that hub received.

Both bit branches are impossible, and not because a glue failed to match: the
two cells they would occupy are the launch layer's sentinel blockers, whose
faces toward the hub are blank. The end-of-word door is the one neighbour of the
sentinel hub the launch layer deliberately left vacant. -/
theorem sentinel_canAttach_iff (L : Layout.Data)
    {st : (system L).State} (hst : st.1 = stage L (26 * L.width + 1))
    (p : Tile.Geometry.Position 3) (t : TileType 3 (GluePort Glue)) :
    (system L).CanAttach st p t ↔
      p = doorCell L L.width ∧
        t = roleTile (.headPhase 0 (borrowIn L L.width)) := by
  have hw := L.one_le_width
  have hhub : cellAt L (26 * L.width) = hubCell L L.width := by
    rw [cellAt_hub L (show (26 * L.width) % 26 = 0 by omega),
      show (26 * L.width) / 26 = L.width by omega]
  have hhubtile : tileAt L (26 * L.width) = hubTile (borrowIn L L.width) := by
    have hval := tileAt_eq L L.width (show 0 < 26 by omega)
    rw [Nat.add_zero] at hval
    rw [hval]
    rfl
  -- The outward door of the sentinel hub is vacant at this stage: it is not a
  -- cell of the launch layer and no column ever leaves the hub planes.
  have hdoorvac : stage L (26 * L.width + 1) (doorCell L L.width) = none := by
    rw [stage_apply_of_ne L (fun m'' _ => cellAt_ne_doorCell L m'' L.width)]
    exact vacant_sentinel_doorCell L
  constructor
  · intro hattach
    obtain ⟨r, d, u, g, hrt, hvac, hnb, hport, hu⟩ := canAttach_elim L hattach
    rw [hst] at hvac hnb
    rcases stage_occupied L hnb with hseed | ⟨m, hm, hq, hut⟩
    · -- The launch layer faces only hub zero, which is long since occupied.
      exfalso
      have hback : Tile.Geometry.Position.translate d.opposite.step
          (Tile.Geometry.Position.translate d.step p) = p := by
        rw [Tile.Geometry.Direction.step_opposite,
          Tile.Geometry.Position.translate_neg]
      obtain ⟨-, -, -, hp⟩ :=
        seed_face_vacuum L (stage_subconfiguration L (le_refl _)) hseed hu
          (by rw [hback]; exact hvac)
      rw [hback] at hp
      rw [hp, ← cellAt_hub L (show (0 : ℕ) % 26 = 0 by omega),
        stage_apply_cellAt L (show 0 < 26 * L.width + 1 by omega)] at hvac
      exact absurd hvac (by simp)
    · subst hut
      have hport' : port (colRole L (m / 26) (phaseIdx m)) d.opposite = some g := by
        rw [← hu, tileAt, colTile, roleTile_apply]
      have hq' : Tile.Geometry.Position.translate d.opposite.step (cellAt L m) = p := by
        rw [← hq, Tile.Geometry.Direction.step_opposite,
          Tile.Geometry.Position.translate_neg]
      rcases colCell_face_target L hport' with ⟨htgt, -⟩ | ⟨m', hm', htgt⟩ |
          ⟨htgt, hd, hg⟩ | htgt | htgt
      · -- The growth front of a column: at an ordinary column that cell is
        -- already placed, and at the sentinel column it is a blocker.
        exfalso
        rcases Nat.lt_or_ge m (26 * L.width) with hlt | hge
        · rw [hq'.symm.trans htgt,
            stage_apply_cellAt L (show m + 1 < 26 * L.width + 1 by omega)] at hvac
          exact absurd hvac (by simp)
        · have hmw : m = 26 * L.width := by omega
          subst hmw
          have hnext : cellAt L (26 * L.width + 1) = sentinelCell L (!bit L L.width) := by
            rw [cellAt]
            have hidx : phaseIdx (26 * L.width + 1) = 1 :=
              Fin.ext (by simp [phaseIdx])
            rw [hidx, show (26 * L.width + 1) / 26 = L.width by omega,
              colCell_width_one]
          rw [hq'.symm.trans htgt, hnext,
            (stage_subconfiguration L (le_refl _)) _ _
              (occupied_sentinelCell L (!bit L L.width))] at hvac
          exact absurd hvac (by simp)
      · -- An earlier cell of the growth.
        exfalso
        rw [hq'.symm.trans htgt,
          stage_apply_cellAt L (show m' < 26 * L.width + 1 by omega)] at hvac
        exact absurd hvac (by simp)
      · -- An outward door: filled by a guard at an ordinary bit, and the
        -- end-of-word continuation at the sentinel.
        rcases Nat.lt_or_ge (m / 26) L.width with hlt | hge
        · exfalso
          rw [hq'.symm.trans htgt, stage_apply_of_ne L
            (fun m'' _ => cellAt_ne_doorCell L m'' (m / 26)),
            occupied_doorCell L hlt] at hvac
          exact absurd hvac (by simp)
        · have hmw : m / 26 = L.width := by omega
          rw [hmw] at htgt hg
          refine ⟨hq'.symm.trans htgt, ?_⟩
          have hdd : d = inw := by
            have := congrArg Tile.Geometry.Direction.opposite hd
            rwa [Tile.Geometry.Direction.opposite_opposite, outw_opposite] at this
          rw [hdd, hg] at hport
          rw [← hrt, eow_entry_unique r _ hport]
      · -- A blocked reader door: filled by a bump or by a sentinel blocker.
        exfalso
        rcases Nat.lt_or_ge (m / 26) L.width with hlt | hge
        · rw [hq'.symm.trans htgt,
            (stage_subconfiguration L (le_refl _)) _ _ (occupied_bumpCell L hlt)] at hvac
          exact absurd hvac (by simp)
        · have hmw : m / 26 = L.width := by omega
          rw [hmw, bumpCell_width] at htgt
          rw [hq'.symm.trans htgt,
            (stage_subconfiguration L (le_refl _)) _ _
              (occupied_sentinelCell L (bit L L.width))] at hvac
          exact absurd hvac (by simp)
      · -- The seed's start tile.
        exfalso
        rw [hq'.symm.trans htgt, (stage_subconfiguration L (le_refl _)) _ _
          (rawSeed_sitePos (s := .start) trivial)] at hvac
        exact absurd hvac (by simp)
  · rintro ⟨rfl, rfl⟩
    refine canAttach_intro L (.headPhase 0 (borrowIn L L.width)) inw
      (u := hubTile (borrowIn L L.width)) (g := .eowDoor (borrowIn L L.width))
      (by rw [hst]; exact hdoorvac) ?_
      (seam_eowDoor false (borrowIn L L.width)).2 ?_
    · rw [doorCell_eq_translate, Tile.Geometry.Position.translate_translate]
      have hstep : inw.step + outw.step = 0 := by
        funext i
        fin_cases i <;> simp [inw_step, outw_step, pt]
      rw [hstep]
      have : Tile.Geometry.Position.translate 0 (hubCell L L.width) =
          hubCell L L.width := by
        funext i; simp [Tile.Geometry.Position.translate_apply]
      rw [this, hst, ← hhub,
        stage_apply_cellAt L (show 26 * L.width < 26 * L.width + 1 by omega),
        hhubtile]
    · rw [inw_opposite, hubTile, roleTile_apply, hubRole]
      exact (seam_eowDoor false (borrowIn L L.width)).1

end Seed
end CounterProbe
end Gadgets
end Tile
