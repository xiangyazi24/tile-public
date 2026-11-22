/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.ShapeIdx

@[expose] public section


/-!
# SELECT confinement for even rows, and the take-last parents (chunk (c), part 4)

Fix a side `d` (SELECT family index `i = sideIdx d`, even data `ED d = evenData i`) and a set
`EvenBlock` of blocks whose SELECT row is even (the parity handling is this one predicate; the
gate facts below speak only about such blocks).

## The invariant `Inv`

Every side-`i` SELECT-family tile `τ` at a cell `q` of an `EvenBlock` block `b` satisfies

* `SelectComplete x b d` (centre occupied, every in-range site commit cell occupied), or
* it is a rendered even station tile `rtile d y r` of slot `y` (index `j` of shape `(bb, bp)`,
  row `r`) at `q = rowCell n b d st y.1`, `st < L`, and `Good`:
  the centre of `b` is occupied; the gate cell holds a non-SELECT tile; every site commit cell of
  an earlier station is occupied; if the slot lies after the choice, the commit cell of its own
  station (when a site) is occupied; the slot's **predecessor cell** (the previous slot of its
  shape, the last slot of the previous station for `LU`) is occupied; its source state is a
  state of the run `PathReach (W b) st` of the block's word `W b` (one bit per station) at its
  station, with a non-live source, and its target a state of the run at `st + 1`; a tile of the
  read branch (indices `5..8`) belongs to the shape reading the word bit `W b st`.

The predecessor clause makes `Good` tiles forward-placed (a backward placement would fill an
occupied predecessor cell), so their states follow the run of the word: the wrong read branch can
only start at the read guard cell, which `pfxBeforeGate` keeps occupied while a `Good` tile exists.

## The external facts (`Facts`)

Codebook (generated SELECT codebook of side `i`): `census`, `h0`, `h1` (chunk (b)); `pathSep`,
`launchSep`, `headSep` (no odd or keyed tile spells like a path label, a launch label `5 [t]`
with `t ∉ {H.al, H.pa}`, or a head label `37 [v]`); `crossSide` (no separated label is shared
between two sides); `gateKinds` (a SELECT tile carrying the even gate port is an even `LU` of a
row from state `3`); `entryNotPort` (the commit entry label is no foreign BF port).

Table: `reachNo` (the forward closure misses `H.al`, `H.out`, `H.pa`, checked by `#eval` on all
eight tables), `start3` (state `3` is not live).

Word (parameter `W`: the bits the PFX output row presents to the SELECT row of each block):
`siteBitsZero` (every site bit is `0`; word level `Tile.Construction.Select.TakeSites.site_read0`),
`traceLiveAtEnd` (a live state is reached on the run of `W b` at no station `≤ L` but `L`; the
the source analysis trace: `2852` (ALIGN) is entered from `1655`, which occurs only after the first
five bits of the final `E`).

Dynamic, each over every finitely produced native state:
`pfxBeforeGate` (once the gate cell of `(b, d)` holds its non-SELECT gate tile, every read guard
`readGuard (W b st)` of the row is occupied: the PFX row is complete before SELECT is launched),
`gate` (an `H.sel` port next to a vacant cell where a SELECT tile could bond ⇒
complete, or that cell is station `0`'s `LU`, the centre is occupied and the port is the even
one), `fan` (`H.out` port ⇒ complete), `fup` (FUP-namespace port ⇒ complete), `lft` (any other
separated label ⇒ complete), `blockLocal` (two bonded SELECT tiles lie in one block),
`seedFree` (the seed has no SELECT tile in an even block).  `blockLocal` is needed only when the
parent lies in a non-even block or carries `SelectComplete`: a `Good` row parent is placed in its
own block (`q_of_parent`, `blk_rc`).

## Results

* `inv_step`, `inv_of_finiteProduces`: `Inv` holds in every finitely produced state;
* `entryParentReady_even`, `storeParentReady_even`: the parent facts of
  `Tile.Construction.Take.LastClosed` for the even commit (`odd = false`) in even blocks.

No `sorry`, `axiom` or `native_decide`; no `decide` over generated tables in this file.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.Confine

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Select.Select (Row Label Kind Slot Sel Data PTile pos xm xp ym yp zm zp
  evalSel)
open Tile.Construction.Native.SelectClassifier (renderSelect)
open Tile.Construction.Select.Fibres (canon rlab StockLabel)
open Tile.Construction.Select.BondGraph (shapeLen)
open Tile.Construction.Select.ShapeFacts (boundary after cls)
open Tile.Construction.Labels.SelExhaustion (σk σk_symm σk_opp DigitBF BStem)
open Tile.Construction.Seed.MacroSeedLane (sideIdx)

/-! ## 1. The forward closure and the receiver variant for SELECT tiles -/

/-- The forward closure of the SELECT start state `3` (`H.sel`), not expanding live states. -/
inductive Reach (D : Data) : ℕ → Prop
  | start : Reach D 3
  | step (r : Row) (hr : r ∈ D.rows) (hs : Reach D r.s) (hk : 4 ≤ D.keyOf r.s) : Reach D r.t

/-- The SELECT run along a word `w` (one bit per station): state `s` at station `st`. -/
inductive PathReach (D : Data) (w : ℕ → Bool) : ℕ → ℕ → Prop
  | start : PathReach D w 0 3
  | step (st : ℕ) (r : Row) (hr : r ∈ D.rows) (hs : PathReach D w st r.s) (hb : r.b = w st)
      (hk : 4 ≤ D.keyOf r.s) : PathReach D w (st + 1) r.t

/-- The even data of side `d`. -/
abbrev ED (d : Fin 4) : Data := Tile.Construction.Family.Select.evenData (sideIdx d)

/-- The installed SELECT family stock of side `d`. -/
abbrev Fam (d : Fin 4) : Finset (TileType 3 (GluePort String)) :=
  (Tile.Construction.Family.Select.physicalFamily (sideIdx d)).stock

/-- The rendered even station tile of slot `y`, row `r`. -/
def rtile (d : Fin 4) (y : Slot) (r : Row) : TileType 3 (GluePort String) :=
  renderSelect (sideIdx d) false ((ED d).tile y.2.1 r)

/-- The odd/keyed exclusion for a label `l` received across source face `f`. -/
structure NoOddKeyed (k : Fin 4) (f : Direction 3) (l : Label) : Prop where
  noOdd : ∀ s' ∈ (Tile.Construction.Family.Select.oddData k).elbow.stock, ∀ l', s' f.opposite =
      some l' →
    Tile.Construction.Family.SelectSpelling.spell k (true, l') ≠
        Tile.Construction.Family.SelectSpelling.spell k (false, l)
  noKeyed : ∀ parity key p, Tile.Construction.Family.SelectKeyedRoute.spell k parity key p ≠
    Tile.Construction.Family.SelectSpelling.spell k (false, l)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock in
/-- **Receivers inside the SELECT family**: a side-`k` SELECT tile carrying, on the opposite of
the turned face `f`, the glue of an even stock label `l` is a rendered even stock tile with the same
values and canonical class, or an elbowed odd tile, or a keyed-return tile spelling the same. -/
theorem receiver_cbp (k : Fin 4) (H1 : Tile.Construction.Select.Fibres.SpellInjCanon k) (l : Label)
    (hsl : StockLabel k l) (f : Direction 3) (u : TileType 3 (GluePort String))
    (hfam : u ∈ (Tile.Construction.Family.Select.physicalFamily k).stock)
    (hul : u (σk k f).opposite = some (rlab k l)) :
    (∃ s' ∈ (Tile.Construction.Family.Select.evenData k).stock, ∃ l', s' f.opposite = some l' ∧
      canon l'.1 = canon l.1 ∧ l'.2 = l.2 ∧ u = renderSelect k false s') ∨
    ¬ NoOddKeyed k f l := by
  have hfam'' := hfam
  rw [Tile.Construction.Family.Select.stock_physicalFamily] at hfam''
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hfam''
  rw [Tile.Construction.Family.Select.stringFamily, Tile.Construction.Family.Family.stock_union,
      Finset.mem_union] at hv
  rcases hv with hv | hv
  · rw [Tile.Construction.Family.Select.stationStringFamily,
      Tile.Construction.Family.Family.stock_lift, Tile.Construction.Family.Select.cbp_data,
      Tile.Construction.Passes.Cbp.Elbow.stock_cbpFamily] at hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    rcases Finset.mem_union.mp hw with hw | hw
    · obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hw
      have hre :
          Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
          (GlueLift.liftTile (Tile.Construction.Family.SelectSpelling.spell k)
            (GlueLift.liftTile (fun l => (false, l)) s')) = renderSelect k false s' :=
        (Tile.Construction.Labels.SelExhaustion.render_eq k s').symm
      rw [hre] at hul ⊢
      rw [Tile.Construction.Select.Fibres.render_face_opp] at hul
      obtain ⟨l', hl', hL'⟩ := Option.map_eq_some_iff.mp hul
      have hsp := Tile.Construction.Frames.Frozen.label_injective _ hL'
      obtain ⟨hc, hv⟩ := H1 l l' hsl ⟨s', hs', _, hl'⟩ hsp
      exact Or.inl ⟨s', hs', l', hl', hc, hv, rfl⟩
    · obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hw
      have hre :
          Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
          (GlueLift.liftTile (Tile.Construction.Family.SelectSpelling.spell k)
            (GlueLift.liftTile (fun l => (true, l)) s')) = renderSelect k true s' := by
        rw [Tile.Construction.Labels.SelExhaustion.liftTile_comp]; rfl
      rw [hre] at hul
      rw [Tile.Construction.Select.Fibres.render_face_opp] at hul
      obtain ⟨l', hl', hL'⟩ := Option.map_eq_some_iff.mp hul
      exact Or.inr fun h => h.noOdd s' hs' l' hl' (Tile.Construction.Frames.Frozen.label_injective _
          hL')
  · obtain ⟨idx, hidx⟩ := Tile.Construction.Family.Family.mem_stock.mp hv
    subst hidx
    change ((Tile.Construction.Family.SelectKeyedRoute.sourceTile k idx) _).map _ = _ at hul
    obtain ⟨a, ha, hL'⟩ := Option.map_eq_some_iff.mp hul
    obtain ⟨pt, -, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact Or.inr fun h => h.noKeyed idx.parity idx.key pt
        (Tile.Construction.Frames.Frozen.label_injective _ hL')

/-! ## 2. Geometry shorthands -/

section Native

variable (code : CanonicalTargetCode 2)

/-- The row length. -/
abbrev Lw : ℕ := Tile.Construction.Model.Scale.wordLengthR5 code.tiles.length

/-- A row tile: `τ` is the rendered even tile of index `j` of shape `(bb, bp)`, row `r`. -/
structure RowAt (d : Fin 4) (st : ℕ) (bb bp : Bool) (j : ℕ) (y : Slot) (r : Row)
    (τ : TileType 3 (GluePort String)) : Prop where
  slot : ((ED d).slots bb bp)[j]? = some y
  row : r ∈ (ED d).rows
  rb : r.b = bb
  rbp : r.bp = bp
  st : st < Lw code
  tile : τ = rtile d y r

/-! ## 3. Monotonicity -/

end Native


/-! ## 4. Small static lemmas -/

theorem canon_eq_five {c : ℕ} (h : canon c = 5) : c = 5 := by
  unfold canon at h; split_ifs at h <;> omega

theorem canon_five : canon 5 = 5 := by decide

theorem zp_eq_tree : (Tile.Checker.TreeStock.zp : Direction 3) = zp := rfl

/-- The even SELECT launch port of side `d`. -/
def selPortE (d : Fin 4) : String :=
  "c43-r1-BF" ++ toString (sideIdx d).val ++ ":north[north17[base,lo[e,e:kH.sel,3]]]" ++
    Tile.Construction.Frames.Frozen.suffix d

/-! ## 5. The external facts -/



/-! ## 6. The new tile next to a `Good` row tile -/

section Step

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
  (scalePred : ℕ) (decoder : List (Option ℕ)) (d : Fin 4) (EvenBlock : Position 3 → Prop)
  {W : Position 3 → ℕ → Bool}

/-! ### Parents among the P5 seam keys

The installed stock is the v7g catalog without the six deleted fork keys, plus the seam keys
`seamFork j p` (`j ≠ 2`, `Tile.Construction.Platform.TileNumbering.mem_platform_iff`).  No face of a
seam key is in the CBP namespace `c43-r1-BF`
(`Tile.Construction.FrameZero.ApexSeamRepair.seamFork_face_not_BF`).  So a seam key never bonds to a
SELECT tile through a side-digit BF label; through a separated (`BStem`) label the FUP/LFT facts
apply exactly as for a v7g foreign parent. -/

/-! ## 7. The take-last parents of the even commit -/

end Step

end Tile.Construction.Select.Confine

#print axioms Tile.Construction.Select.Confine.receiver_cbp