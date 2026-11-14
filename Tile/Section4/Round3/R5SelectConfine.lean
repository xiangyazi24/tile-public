/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5SelectShapeIdx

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
`siteBitsZero` (every site bit is `0`; word level `R5SelectTakeSites.site_read0`),
`traceLiveAtEnd` (a live state is reached on the run of `W b` at no station `≤ L` but `L`; the
the source analysis trace: `2852` (ALIGN) is entered from `1655`, which occurs only after the first five bits
of the final `E`).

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
* `entryParentReady_even`, `storeParentReady_even`: the parent facts of `R5TakeLastClosed` for
  the even commit (`odd = false`) in even blocks.

No `sorry`, `axiom` or `native_decide`; no `decide` over generated tables in this file.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5SelectConfine

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Section4.U4
open Tile.Section4.Round3.PassDriverSelect (Row Label Kind Slot Sel Data PTile pos xm xp ym yp zm zp
  evalSel)
open Tile.Section4.Round3.R5NativeSelectClassifier (renderSelect)
open Tile.Section4.Round3.R5SelectFibres (canon rlab StockLabel)
open Tile.Section4.Round3.R5SelectBondGraph (shapeLen)
open Tile.Section4.Round3.R5SelectShapeFacts (boundary after cls)
open Tile.Section4.Round3.R5SelExhaustion (σk σk_symm σk_opp DigitBF BStem)
open Tile.Section4.Round3.MacroSeedR5Lane (sideIdx)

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

theorem reach_of_pathReach {D : Data} {w : ℕ → Bool} {st s : ℕ} (h : PathReach D w st s) :
    Reach D s := by
  induction h with
  | start => exact Reach.start
  | step st r hr _ _ hk ih => exact Reach.step r hr ih hk

/-- The even data of side `d`. -/
abbrev ED (d : Fin 4) : Data := FamilySelect.evenData (sideIdx d)

/-- The installed SELECT family stock of side `d`. -/
abbrev Fam (d : Fin 4) : Finset (TileType 3 (GluePort String)) :=
  (FamilySelect.physicalFamily (sideIdx d)).stock

/-- The rendered even station tile of slot `y`, row `r`. -/
def rtile (d : Fin 4) (y : Slot) (r : Row) : TileType 3 (GluePort String) :=
  renderSelect (sideIdx d) false ((ED d).tile y.2.1 r)

/-- The odd/keyed exclusion for a label `l` received across source face `f`. -/
structure NoOddKeyed (k : Fin 4) (f : Direction 3) (l : Label) : Prop where
  noOdd : ∀ s' ∈ (FamilySelect.oddData k).elbow.stock, ∀ l', s' f.opposite = some l' →
    FamilySelectSpelling.spell k (true, l') ≠ FamilySelectSpelling.spell k (false, l)
  noKeyed : ∀ parity key p, FamilySelectKeyedRouteStructural.spell k parity key p ≠
    FamilySelectSpelling.spell k (false, l)

attribute [local irreducible] Inventory.stock in
/-- **Receivers inside the SELECT family**: a side-`k` SELECT tile carrying, on the opposite of
the turned face `f`, the glue of an even stock label `l` is a rendered even stock tile with the same
values and canonical class, or an elbowed odd tile, or a keyed-return tile spelling the same. -/
theorem receiver_cbp (k : Fin 4) (H1 : R5SelectFibres.SpellInjCanon k) (l : Label)
    (hsl : StockLabel k l) (f : Direction 3) (u : TileType 3 (GluePort String))
    (hfam : u ∈ (FamilySelect.physicalFamily k).stock)
    (hul : u (σk k f).opposite = some (rlab k l)) :
    (∃ s' ∈ (FamilySelect.evenData k).stock, ∃ l', s' f.opposite = some l' ∧
      canon l'.1 = canon l.1 ∧ l'.2 = l.2 ∧ u = renderSelect k false s') ∨
    ¬ NoOddKeyed k f l := by
  have hfam'' := hfam
  rw [FamilySelect.stock_physicalFamily] at hfam''
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hfam''
  rw [FamilySelect.stringFamily, Family.stock_union, Finset.mem_union] at hv
  rcases hv with hv | hv
  · rw [FamilySelect.stationStringFamily, Family.stock_lift, FamilySelect.cbp_data,
      CBPElbow.stock_cbpFamily] at hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    rcases Finset.mem_union.mp hw with hw | hw
    · obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hw
      have hre : FrozenFrames.tile (CBPElbow.cbpFrameIndex k)
          (GlueLift.liftTile (FamilySelectSpelling.spell k)
            (GlueLift.liftTile (fun l => (false, l)) s')) = renderSelect k false s' :=
        (R5SelExhaustion.render_eq k s').symm
      rw [hre] at hul ⊢
      rw [R5SelectFibres.render_face_opp] at hul
      obtain ⟨l', hl', hL'⟩ := Option.map_eq_some_iff.mp hul
      have hsp := FrozenFrames.label_injective _ hL'
      obtain ⟨hc, hv⟩ := H1 l l' hsl ⟨s', hs', _, hl'⟩ hsp
      exact Or.inl ⟨s', hs', l', hl', hc, hv, rfl⟩
    · obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hw
      have hre : FrozenFrames.tile (CBPElbow.cbpFrameIndex k)
          (GlueLift.liftTile (FamilySelectSpelling.spell k)
            (GlueLift.liftTile (fun l => (true, l)) s')) = renderSelect k true s' := by
        rw [R5SelExhaustion.liftTile_comp]; rfl
      rw [hre] at hul
      rw [R5SelectFibres.render_face_opp] at hul
      obtain ⟨l', hl', hL'⟩ := Option.map_eq_some_iff.mp hul
      exact Or.inr fun h => h.noOdd s' hs' l' hl' (FrozenFrames.label_injective _ hL')
  · obtain ⟨idx, hidx⟩ := Family.mem_stock.mp hv
    subst hidx
    change ((FamilySelectKeyedRouteStructural.sourceTile k idx) _).map _ = _ at hul
    obtain ⟨a, ha, hL'⟩ := Option.map_eq_some_iff.mp hul
    obtain ⟨pt, -, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact Or.inr fun h => h.noKeyed idx.parity idx.key pt (FrozenFrames.label_injective _ hL')

/-! ## 2. Geometry shorthands -/

section Native

variable (code : CanonicalTargetCode 2)

/-- The row length. -/
abbrev Lw : ℕ := ScaleR5.wordLengthR5 code.tiles.length

/-- The site station of site `k`. -/
abbrev sb (k : ℕ) : ℕ :=
  R5SelectSites.siteBit code.tiles.length (ScaleR5.widths code.tiles.length).1 k

/-- The site count. -/
abbrev scnt : ℕ := R5SelectSites.siteCount code.tiles.length

/-- The block of a cell. -/
abbrev blk (q : Position 3) : Position 3 :=
  Blocks.blockIndex (ReprR5.blockScale code.tiles.length) q

/-- Occupancy. -/
def Occ (x : RawAssembly 3 (GluePort String)) (q : Position 3) : Prop := ∃ τ, x q = some τ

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

theorem occ_mono {x x' : RawAssembly 3 (GluePort String)}
    (h : Configuration.IsSubconfiguration x x') {q : Position 3} (hq : Occ x q) : Occ x' q := by
  obtain ⟨τ, hτ⟩ := hq
  exact ⟨τ, h q τ hτ⟩

end Native


/-! ## 4. Small static lemmas -/

theorem face_zm (κ : Kind) : κ.face zm = κ.fzm := by simp [Kind.face, zm, xm, xp, ym, yp]
theorem face_zp (κ : Kind) : κ.face zp = κ.fzp := by simp [Kind.face, zm, zp, xm, xp, ym, yp]
theorem face_yp (κ : Kind) : κ.face yp = κ.fyp := by simp [Kind.face, zm, xm, xp, ym, yp]

theorem canon_eq_five {c : ℕ} (h : canon c = 5) : c = 5 := by
  unfold canon at h; split_ifs at h <;> omega

theorem canon_eq_37 {c : ℕ} (h : canon c = 37) : c = 37 := by
  unfold canon at h; split_ifs at h <;> omega

theorem canon_37 : canon 37 = 37 := by decide
theorem canon_five : canon 5 = 5 := by decide

theorem after_last (bb : Bool) : after bb (shapeLen bb - 1) = true := by
  cases bb <;> decide

theorem after_zero (bb : Bool) : after bb 0 = false := by
  cases bb <;> decide

theorem rot_zm (d : Fin 4) :
    QuarterTurn.rotateDirection (QT.rhoPow d.val) zm = zm := by
  fin_cases d <;> rfl

theorem zp_eq_tree : (Tile.Checker.TreeStock.zp : Direction 3) = zp := rfl

/-- The source face map of side `d` is the row turn. -/
theorem σk_side (d : Fin 4) (f : Direction 3) :
    σk (sideIdx d) f = QuarterTurn.rotateDirection (QT.rhoPow d.val) f :=
  R5SelectRowGeom.framePerm_sideIdx d f

theorem slotPos_of_mem (i : Fin 4) {bb bp : Bool} {j : ℕ} {y : Slot}
    (h : ((FamilySelect.evenData i).slots bb bp)[j]? = some y) :
    R5SelectRowGeom.SlotPos i y.1 :=
  ⟨bb, bp, y, List.mem_of_getElem? h, rfl⟩

theorem inBox_nbr (i : Fin 4) {p : Position 3} (hp : R5SelectRowGeom.SlotPos i p)
    (f : Direction 3) : R5SelectRowGeom.InBox (Tile.ATAM.nbr p f) := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, -⟩ := R5SelectRowGeom.slotPos_range i p hp
  obtain ⟨ax, sg⟩ := f
  unfold R5SelectRowGeom.InBox Tile.ATAM.nbr Position.translate
  fin_cases ax <;> cases sg <;>
    simp [Direction.step, AxisSign.coefficient, Pi.add_apply] <;> omega

/-- Selector lists of the non-last faces. -/
theorem sel_lists (i : Fin 4) {bb bp : Bool} {j : ℕ} {y : Slot} {f : Direction 3} {c : ℕ}
    {A : List Sel} (hy : ((FamilySelect.evenData i).slots bb bp)[j]? = some y)
    (hf : y.2.1.face f = some (c, A)) (hnb : boundary bb j f = false) :
    A = [Sel.s] ∨ A = [Sel.s, Sel.t] ∨ A = [Sel.t] := by
  have h := R5SelectShapeFacts.selAll_eq i
  generalize FamilySelect.evenData i = D at h hy
  unfold R5SelectShapeFacts.selAll at h
  rw [List.all_eq_true] at h
  have h1 := h (bb, bp) (R5SelectShapeFacts.mem_shapes bb bp)
  rw [List.all_eq_true] at h1
  have h2 := h1 (y, j) (R5SelectShapeIdx.mem_zipIdx hy)
  rw [List.all_eq_true] at h2
  have h3 := h2 f (R5SelectShapeIdx.mem_dirs f)
  rw [hf] at h3
  have hb2 : (j == shapeLen bb - 1 && (f == yp || f == zp)) = false := by
    unfold boundary at hnb
    revert hnb
    cases (j == 0 && f == zm) <;> simp
  dsimp only at h3
  rw [hb2, Bool.false_or] at h3
  simp only [Bool.or_eq_true, beq_iff_eq] at h3
  rcases h3 with (h3 | h3) | h3
  · exact Or.inl h3
  · exact Or.inr (Or.inl h3)
  · exact Or.inr (Or.inr h3)

/-- A station tile of a row is in the stock. -/
theorem tile_mem_stock (d : Fin 4) {bb bp : Bool} {j : ℕ} {y : Slot} {r : Row}
    (hy : ((ED d).slots bb bp)[j]? = some y) (hr : r ∈ (ED d).rows) (hb : r.b = bb)
    (hbp : r.bp = bp) : (ED d).tile y.2.1 r ∈ (ED d).stock := by
  rw [Data.mem_stock]
  subst hb hbp
  exact Or.inl ⟨r, hr, y, List.mem_of_getElem? hy, rfl⟩

theorem rtile_mem_fam (d : Fin 4) {bb bp : Bool} {j : ℕ} {y : Slot} {r : Row}
    (hy : ((ED d).slots bb bp)[j]? = some y) (hr : r ∈ (ED d).rows) (hb : r.b = bb)
    (hbp : r.bp = bp) : rtile d y r ∈ Fam d :=
  R5SelExhaustion.render_mem _ _ _ (FamilySelect.cbp_data _) _ (tile_mem_stock d hy hr hb hbp)

/-- The face of a row tile on a turned source face. -/
theorem rtile_face (d : Fin 4) (y : Slot) (r : Row) (f : Direction 3) :
    rtile d y r (σk (sideIdx d) f) =
      (y.2.1.face f).map (fun x => rlab (sideIdx d) (x.1, x.2.map (evalSel (ED d).keyOf r))) := by
  unfold rtile
  rw [R5SelExhaustion.render_face]
  simp only [Data.tile, Option.map_map]
  rfl

theorem bfTails_cases (T : String) (h : T ∈ R5BFNamespaceCensus.bfTails) :
    T ∈ R5BFNamespaceCensus.selTails ∨ T ∈ R5BFNamespaceCensus.outTails := by
  simp only [R5BFNamespaceCensus.bfTails, R5BFNamespaceCensus.selTails,
    R5BFNamespaceCensus.outTails, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  tauto

/-- The even SELECT launch port of side `d`. -/
def selPortE (d : Fin 4) : String :=
  "c43-r1-BF" ++ toString (sideIdx d).val ++ ":north[north17[base,lo[e,e:kH.sel,3]]]" ++
    FrozenFrames.suffix d

/-- The FUP namespace. -/
def FupNs (ℓ : String) : Prop := ("c43-r1-FUP" : String).toList <+: ℓ.toList

theorem lw_pos (code : CanonicalTargetCode 2) : 0 < Lw code := by
  unfold Lw ScaleR5.wordLengthR5 ScaleR5.wordLength; omega

theorem site_lt (code : CanonicalTargetCode 2) {k : ℕ} (hk : k < scnt code) :
    sb code k + 20 ≤ Lw code :=
  R5SelectSites.siteBit_add_le_wordLength _ _ _ k hk

/-! ## 5. The external facts -/



/-! ## 6. The new tile next to a `Good` row tile -/

section Step

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
  (scalePred : ℕ) (decoder : List (Option ℕ)) (d : Fin 4) (EvenBlock : Position 3 → Prop)
  {W : Position 3 → ℕ → Bool}

/-- The value transfer across a forward path bond, along the run of the block's word. -/
theorem vals_forward {w : ℕ → Bool} {st : ℕ} {A : List Sel} {y z : Slot} {r r' : Row} {c c' : ℕ}
    {f : Direction 3}
    (hA : A = [Sel.s] ∨ A = [Sel.s, Sel.t] ∨ A = [Sel.t])
    (hyf : y.2.1.face f = some (c, A)) (hzf : z.2.1.face f.opposite = some (c', A))
    (hvals : A.map (evalSel (ED d).keyOf r') = A.map (evalSel (ED d).keyOf r))
    (hr' : r' ∈ (ED d).rows) (hts : A = [Sel.t] → Sel.s ∉ z.2.1.sels)
    (hbr : A = [Sel.s] → Sel.t ∈ z.2.1.sels → r'.b = w st)
    (hS : Sel.s ∈ y.2.1.sels → PathReach (ED d) w st r.s ∧ 4 ≤ (ED d).keyOf r.s)
    (hT : Sel.t ∈ y.2.1.sels → PathReach (ED d) w (st + 1) r.t) :
    (Sel.s ∈ z.2.1.sels → PathReach (ED d) w st r'.s ∧ 4 ≤ (ED d).keyOf r'.s) ∧
      (Sel.t ∈ z.2.1.sels → PathReach (ED d) w (st + 1) r'.t) := by
  have heq : ∀ a ∈ A, evalSel (ED d).keyOf r' a = evalSel (ED d).keyOf r a :=
    List.map_inj_left.mp hvals
  have hyA : ∀ a ∈ A, a ∈ y.2.1.sels := fun a ha => Kind.sels_of_face _ f c A hyf a ha
  have hsS : Sel.s ∈ A → r'.s = r.s := fun h => heq _ h
  have htT : Sel.t ∈ A → r'.t = r.t := fun h => heq _ h
  rcases hA with rfl | rfl | rfl
  · refine ⟨fun _ => ?_, fun ht => ?_⟩
    · rw [hsS (by simp)]; exact hS (hyA _ (by simp))
    · obtain ⟨h1, h2⟩ := hS (hyA _ (by simp))
      exact PathReach.step st r' hr' (by rw [hsS (by simp)]; exact h1) (hbr rfl ht)
        (by rw [hsS (by simp)]; exact h2)
  · refine ⟨fun _ => ?_, fun _ => ?_⟩
    · rw [hsS (by simp)]; exact hS (hyA _ (by simp))
    · rw [htT (by simp)]; exact hT (hyA _ (by simp))
  · refine ⟨fun h => absurd h (hts rfl), fun _ => ?_⟩
    rw [htT (by simp)]; exact hT (hyA _ (by simp))

theorem first_slot (i : Fin 4) {bb bp : Bool} {y : Slot}
    (hy : ((FamilySelect.evenData i).slots bb bp)[0]? = some y) :
    y.1 = pos (-1) 1 1 ∧ y.2.1.fzm = some (5, [Sel.s]) := by
  have h := R5SelectBondGraph.first_launch i bb bp
  change (((FamilySelect.evenData i).slots bb bp)[0]?).map (fun x => (x.1, x.2.1.fzm)) = _ at h
  rw [hy] at h
  simpa using h

theorem last_slot (i : Fin 4) {bb bp : Bool} {y : Slot}
    (hy : ((FamilySelect.evenData i).slots bb bp)[shapeLen bb - 1]? = some y) :
    y.1 = pos 31 1 0 ∧ y.2.1.fyp = some (37, [Sel.key]) ∧ y.2.1.fzp = some (5, [Sel.t]) := by
  have h := R5SelectBondGraph.last_launch i bb bp
  change (((FamilySelect.evenData i).slots bb bp)[shapeLen bb - 1]?).map
    (fun x => (x.1, x.2.1.fyp, x.2.1.fzp)) = _ at h
  rw [hy] at h
  simpa using h

theorem bfns_of_digit {k : Fin 4} {ℓ : String} (h : DigitBF k ℓ) : R5BFNamespaceCensus.BFNs ℓ :=
  h.BFNs

theorem not_bfns_of_bstem {ℓ : String} (h : BStem ℓ) : ¬ R5BFNamespaceCensus.BFNs ℓ :=
  fun h' => h.not_BFNs h'

/-! ### Parents among the P5 seam keys

The installed stock is the v7g catalog without the six deleted fork keys, plus the seam keys
`seamFork j p` (`j ≠ 2`, `R5Platform.mem_platform_iff`).  No face of a seam key is in the CBP
namespace `c43-r1-BF` (`P5SeamRepair.seamFork_face_not_BF`).  So a seam key never bonds to a
SELECT tile through a side-digit BF label; through a separated (`BStem`) label the FUP/LFT facts
apply exactly as for a v7g foreign parent. -/

/-- No face of a seam key is in the BF namespace. -/
theorem seamFork_not_BFNs {ρ : TileType 3 (GluePort String)} (j : Fin 4) (p : Bool)
    (hρs : ρ = P5SeamRepair.seamFork j p) {g : Direction 3} {ℓ : String}
    (hρℓ : ρ g = some ℓ) : ¬ R5BFNamespaceCensus.BFNs ℓ := by
  subst hρs
  intro hb
  apply P5SeamRepair.seamFork_face_not_BF j p g ℓ hρℓ
  have hs : ("c43-r1-BF" : String).toList = P5SeamRepair.bfChars := by decide +kernel
  rw [← hs]
  exact hb

/-! ## 7. The take-last parents of the even commit -/

end Step

end Tile.Section4.Round3.R5SelectConfine

#print axioms Tile.Section4.Round3.R5SelectConfine.receiver_cbp