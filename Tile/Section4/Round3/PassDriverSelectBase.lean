/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverChoice

@[expose] public section


/-!
# Symbolic station stocks: route checks once per shape, not once per row

The SELECT pass (ROUND3 6.8) runs the B2 bit machine: 812 control states,
1,626 transition rows (two of them with two options), one station of about
125 tiles per row.  Its station stock is far too large for per-row kernel
certificates, but every station is one of four *shapes* (read bit × written
bit): the geometry and the roles depend only on the shape, and every face
label is a finite family value of the row — the source state, the target
state, or the reset key of the target.  This module turns that structure into
proofs.

## Labels and kinds

A label is `(class, values)`.  A `Kind` is a tile type with its face labels
given symbolically: each face is blank or `(class, selectors)`, a selector
naming the row parameter (`s`, `t`, or `key` = reset key of `t`) that fills
the value.  `Data.tile κ r` evaluates a kind at a row.  The generator
`gen_round3_select_lean.py` checks over the whole Python stock that this is an
injective relabelling of the real station labels.

## The stock and foreign tiles

`Data.stock` is every shape tile at every machine row, plus the finitely many
`extras` (the handoff heads and the guard).  The pass theorem is stated for a
system whose tile set contains the stock and whose other tiles are `Foreign`:
they carry no label of a stock class, except launch labels on `+z` faces
(the gates that launch a pass, like `R1_GATE_SUP`).  This is the local-index
hypothesis of `PassDriverChoice`: the obligations hold in every such system.

## Checks and their soundness

The receiver fibre of a face `(c, A)` is determined by the *class sites*: the
table `sites c` of every (shape, direction, kind) carrying class `c`, checked
complete by `Complete`.  Four Boolean checks read only shapes and sites:

* `uniqueB` — the face is received by exactly one kind, with the same
  selectors, whose labels depend only on those selectors: the fibre is one
  tile at every row (`uniqueB_sound`);
* `choiceB` — the face `(c, [s])` is received exactly by the choice-slot kinds
  of the read bit: the fibre is the image of the options of `(s, b)`
  (`choiceB_sound`); at a row with two options this is the declared
  alternative (commit cell `R1_SA` for read bit `0`);
* `emptyB` — no stock tile receives the face (`emptyB_sound`);
* `exitLUB`, `exitHeadB` — the decision fork's exits: the next station's launch
  `LU(t)`, or the handoff head of the reset key.

`routeB` chains them along a shape and `routeB_sound` gives `RouteOKC` of the
evaluated template at every row of that shape.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverSelect

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.PassDriverChoice

/-! ## Physical ABI -/

/-- A label: its class and the values of its row parameters. -/
abbrev Label := ℕ × List ℕ
/-- A physical tile type over `Label`. -/
abbrev PTile := PhysicalTile 3 Label

/-- Every glue has strength one (temperature-one physics). -/
def physics : GluePhysics Label where strength := fun _ => 1

def xm : Direction 3 := ⟨0, .negative⟩
def xp : Direction 3 := ⟨0, .positive⟩
def ym : Direction 3 := ⟨1, .negative⟩
def yp : Direction 3 := ⟨1, .positive⟩
def zm : Direction 3 := ⟨2, .negative⟩
def zp : Direction 3 := ⟨2, .positive⟩

/-- The cell `(x, y, z)`. -/
def pos (x y z : ℤ) : Position 3 := ![x, y, z]

/-- A tile from its six faces in the order `xm xp ym yp zm zp`. -/
def mk (a b c d e f : GluePort Label) : PTile := fun q =>
  if q = xm then a else if q = xp then b else
  if q = ym then c else if q = yp then d else
  if q = zm then e else f

/-- The direction from a cell to an adjacent cell (`xp` if not adjacent). -/
def routeDirection (current next : Position 3) : Direction 3 :=
  ((directions 3).find? fun d => decide (nbr current d = next)).getD xp

/-! ## Symbolic kinds -/

/-- A row parameter a label value may be: the source state, the target state,
or the reset key of the target state. -/
inductive Sel
  | s
  | t
  | key
  deriving DecidableEq, Repr

/-- A symbolic face: blank, or a class with the row parameters filling its
values. -/
abbrev Face := Option (ℕ × List Sel)

/-- A tile type with symbolic faces. -/
structure Kind where
  fxm : Face
  fxp : Face
  fym : Face
  fyp : Face
  fzm : Face
  fzp : Face
  deriving DecidableEq, Repr

/-- The symbolic face of a kind in a direction. -/
def Kind.face (κ : Kind) (q : Direction 3) : Face :=
  if q = xm then κ.fxm else if q = xp then κ.fxp else
  if q = ym then κ.fym else if q = yp then κ.fyp else
  if q = zm then κ.fzm else κ.fzp

/-- All selectors a kind reads. -/
def Kind.sels (κ : Kind) : List Sel :=
  [κ.fxm, κ.fxp, κ.fym, κ.fyp, κ.fzm, κ.fzp].flatMap fun f =>
    match f with
    | none => []
    | some x => x.2

theorem Kind.sels_of_face (κ : Kind) (q : Direction 3) (c : ℕ) (A : List Sel)
    (h : κ.face q = some (c, A)) : ∀ x ∈ A, x ∈ κ.sels := by
  intro x hx
  unfold Kind.face at h
  unfold Kind.sels
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  split_ifs at h
  all_goals
    first
    | exact ⟨_, Or.inl rfl, by rw [h]; exact hx⟩
    | exact ⟨_, Or.inr (Or.inl rfl), by rw [h]; exact hx⟩
    | exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by rw [h]; exact hx⟩
    | exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by rw [h]; exact hx⟩
    | exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by rw [h]; exact hx⟩
    | exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by rw [h]; exact hx⟩

/-- The class of a kind's face in a direction. -/
def Kind.classAt (κ : Kind) (q : Direction 3) : Option ℕ := (κ.face q).map Prod.fst

/-- One transition row of the machine: source, read bit, written bit, target. -/
structure Row where
  s : ℕ
  b : Bool
  bp : Bool
  t : ℕ
  deriving DecidableEq, Repr

/-- The value of a selector at a row. -/
def evalSel (keyOf : ℕ → ℕ) (r : Row) : Sel → ℕ
  | .s => r.s
  | .t => r.t
  | .key => keyOf r.t

/-- Where a slot is entered: an ordinary serial step, or the choice cell
(the first cell whose tile depends on the chosen option). -/
inductive Mode
  | plain
  | choice
  deriving DecidableEq, Repr

/-- A zero-origin cell of a shape with its kind and entry mode. -/
abbrev Slot := Position 3 × Kind × Mode

/-- A class site: shape `(b, bp)`, direction, kind and mode of a slot face
carrying the class. -/
abbrev Site := Bool × Bool × Direction 3 × Kind × Mode

/-! ## The data of a symbolic driver -/

/-- The finite data of a symbolic station stock (generated). -/
structure Data where
  /-- number of machine states (`0, …, n-1`) -/
  n : ℕ
  /-- reset-key id of each state (index = state) -/
  keyTable : List ℕ
  /-- options `(written bit, target)` of each `(state, read bit)`, index `2s + b` -/
  optTable : List (List (Bool × ℕ))
  /-- the four shapes -/
  slots : Bool → Bool → List Slot
  /-- the launch kind `LU` (first slot of every shape) -/
  luKind : Kind
  /-- the kind of the choice slot of each shape -/
  choiceKind : Bool → Bool → Kind
  /-- the non-station tiles of the stock: handoff heads and guard -/
  extras : List PTile
  /-- the handoff head of a live reset key -/
  head : ℕ → PTile
  /-- the live reset keys (ALIGN, OUT, PACE, bterm) -/
  liveKeys : List ℕ
  /-- the class of launch labels (fork `+z`, `LU` `-z`) -/
  launchClass : ℕ
  /-- the class of reset-start labels (fork `+y`, head `-y`) -/
  resetClass : ℕ
  /-- all classes of the stock are `< nClasses` -/
  nClasses : ℕ
  /-- class sites, index = class -/
  sites : List (List Site)
  /-- directions at which some extra tile carries the class, index = class -/
  extraSites : List (List (Direction 3))

namespace Data

variable (D : Data)

def keyOf (t : ℕ) : ℕ := D.keyTable.getD t 0

def opts (s : ℕ) (b : Bool) : List (Bool × ℕ) := D.optTable.getD (2 * s + b.toNat) []

def sitesOf (c : ℕ) : List Site := D.sites.getD c []

def extraDirs (c : ℕ) : List (Direction 3) := D.extraSites.getD c []

/-- A kind evaluated at a row. -/
def tile (κ : Kind) (r : Row) : PTile := fun q =>
  (κ.face q).map fun f => (f.1, f.2.map (evalSel D.keyOf r))

/-- All transition rows. -/
def rows : List Row :=
  (List.range D.n).flatMap fun s => [false, true].flatMap fun b =>
    (D.opts s b).map fun o => ⟨s, b, o.1, o.2⟩

/-- The tiles of the station of a row. -/
def stationTiles (r : Row) : List PTile :=
  (D.slots r.b r.bp).map fun x => D.tile x.2.1 r

/-- **The stock**: every shape tile at every row, and the extras. -/
def stock : Finset PTile :=
  ((D.rows.flatMap D.stationTiles) ++ D.extras).toFinset

/-- The other tiles of a system carry no stock class, except launch labels on
`+z` faces. -/
def Foreign (S : System 3 Label) : Prop :=
  ∀ v ∈ S.tileSet, v ∈ D.stock ∨
    ∀ q L, v q = some L → L.1 < D.nClasses → q = zp ∧ L.1 = D.launchClass

/-- The class sites are complete and every class is below `nClasses`. -/
structure Complete : Prop where
  slots : ∀ b bp, ∀ x ∈ D.slots b bp, ∀ q c, x.2.1.classAt q = some c →
    c < D.nClasses ∧ ((b, bp, q, x.2.1, x.2.2) : Site) ∈ D.sitesOf c
  extras : ∀ v ∈ D.extras, ∀ q L, v q = some L → L.1 < D.nClasses ∧ q ∈ D.extraDirs L.1

/-- The executable form of `Complete`. -/
def completeB : Bool :=
  ([(false, false), (false, true), (true, false), (true, true)] : List (Bool × Bool)).all
    (fun bb => (D.slots bb.1 bb.2).all fun x => (directions 3).all fun q =>
      match x.2.1.classAt q with
      | none => true
      | some c => decide (c < D.nClasses) &&
          decide (((bb.1, bb.2, q, x.2.1, x.2.2) : Site) ∈ D.sitesOf c)) &&
  D.extras.all fun v => (directions 3).all fun q =>
    match v q with
    | none => true
    | some L => decide (L.1 < D.nClasses) && decide (q ∈ D.extraDirs L.1)

theorem complete_of_completeB (h : D.completeB = true) : D.Complete := by
  unfold completeB at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hs, he⟩ := h
  constructor
  · intro b bp x hx q c hc
    have hbb : (b, bp) ∈ ([(false, false), (false, true), (true, false), (true, true)] :
        List (Bool × Bool)) := by cases b <;> cases bp <;> simp
    have := hs _ hbb x hx q (mem_directions q)
    rw [hc] at this
    simpa using this
  · intro v hv q L hL
    have := he v hv q (mem_directions q)
    rw [hL] at this
    simpa using this

theorem tile_apply (κ : Kind) (r : Row) (q : Direction 3) :
    D.tile κ r q = (κ.face q).map fun f => (f.1, f.2.map (evalSel D.keyOf r)) := rfl

theorem mem_rows (r : Row) : r ∈ D.rows ↔ r.s < D.n ∧ (r.bp, r.t) ∈ D.opts r.s r.b := by
  obtain ⟨s, b, bp, t⟩ := r
  simp only [rows, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨s', hs', b', hb', o, ho, heq⟩
    simp only [Row.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    exact ⟨hs', ho⟩
  · rintro ⟨hs, ho⟩
    refine ⟨s, hs, b, by cases b <;> simp, (bp, t), ho, rfl⟩

theorem mem_stock (v : PTile) : v ∈ D.stock ↔
    (∃ r ∈ D.rows, ∃ x ∈ D.slots r.b r.bp, v = D.tile x.2.1 r) ∨ v ∈ D.extras := by
  simp only [stock, List.mem_toFinset, List.mem_append, List.mem_flatMap, stationTiles,
    List.mem_map]
  constructor
  · rintro (⟨r, hr, x, hx, rfl⟩ | h)
    · exact Or.inl ⟨r, hr, x, hx, rfl⟩
    · exact Or.inr h
  · rintro (⟨r, hr, x, hx, rfl⟩ | h)
    · exact Or.inl ⟨r, hr, x, hx, rfl⟩
    · exact Or.inr h

theorem tile_mem_stock (r : Row) (hr : r ∈ D.rows) (x : Slot) (hx : x ∈ D.slots r.b r.bp) :
    D.tile x.2.1 r ∈ D.stock :=
  (D.mem_stock _).2 (Or.inl ⟨r, hr, x, hx, rfl⟩)

/-- Two rows agreeing on every selector a kind reads give the same tile. -/
theorem tile_congr (κ : Kind) (r r' : Row)
    (h : ∀ x ∈ κ.sels, evalSel D.keyOf r' x = evalSel D.keyOf r x) :
    D.tile κ r' = D.tile κ r := by
  funext q
  rw [tile_apply, tile_apply]
  cases hf : κ.face q with
  | none => rfl
  | some f =>
      obtain ⟨c, A⟩ := f
      simp only [Option.map_some]
      exact congrArg (fun l => some (c, l))
        (List.map_congr_left fun x hx => h x (κ.sels_of_face q c A hf x hx))

/-- The selectors of `κ` are determined by the values of `A` (`key` by `t`). -/
def closedB (κ : Kind) (A : List Sel) : Bool :=
  κ.sels.all fun x => decide (x ∈ A) || (decide (x = Sel.key) && decide (Sel.t ∈ A))

theorem closedB_sound (κ : Kind) (A : List Sel) (hc : closedB κ A = true) (r r' : Row)
    (hA : A.map (evalSel D.keyOf r') = A.map (evalSel D.keyOf r)) :
    D.tile κ r' = D.tile κ r := by
  have hpt : ∀ x ∈ A, evalSel D.keyOf r' x = evalSel D.keyOf r x :=
    fun x hx => (List.map_inj_left.mp hA) x hx
  apply D.tile_congr
  intro x hx
  have h := List.all_eq_true.mp hc x hx
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨rfl, ht⟩
  · exact hpt x h
  · have := hpt Sel.t ht
    simp only [evalSel] at this ⊢
    rw [this]

/-! ## The receiver index -/

end Data

/-- The exact port index of a system: its fibres are the real fibres. -/
def selIndex (S : System 3 Label) : PortIndex 3 Label where
  keys := S.tileSet.biUnion fun t => (Finset.univ : Finset (Direction 3)).image fun q => (q, t q)
  fiber := fun key => S.tileSet.filter fun t => t key.1 = key.2

theorem mem_selIndex_lookup (S : System 3 Label) (key : PortKey 3 Label) (v : PTile) :
    v ∈ (selIndex S).lookup key ↔ v ∈ S.tileSet ∧ v key.1 = key.2 := by
  unfold PortIndex.lookup
  split_ifs with hk
  · simp [selIndex]
  · simp only [Finset.notMem_empty, false_iff, not_and]
    intro hv hvk
    apply hk
    simp only [selIndex, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨v, hv, key.1, by rw [hvk]⟩

/-- The receivers through `selIndex` of a labelled face. -/
theorem mem_indexedIncoming (S : System 3 Label) (hS : S.glue = physics) (u : PTile)
    (o : Direction 3) (L : Label) (hu : u o = some L) (v : PTile) :
    v ∈ indexedIncoming S (selIndex S) u o ↔ v ∈ S.tileSet ∧ v o.opposite = some L := by
  unfold indexedIncoming
  rw [hu]
  simp only [hS, physics, Nat.lt_irrefl, zero_lt_one, if_true]
  exact mem_selIndex_lookup S _ v

/-- `selIndex` is exact at every tile. -/
theorem exactAt_selIndex (S : System 3 Label) (hS : S.glue = physics) (u : PTile) :
    ExactAt S (selIndex S) u := by
  intro o
  ext v
  rw [mem_incomingTiles]
  cases hu : u o with
  | none =>
      simp [indexedIncoming, hu, GluePhysics.interactionLaw, GluePhysics.bond]
  | some L =>
      rw [mem_indexedIncoming S hS u o L hu]
      simp only [hS, GluePhysics.interactionLaw, GluePhysics.bond_pos_iff, physics]
      constructor
      · rintro ⟨hv, hvo⟩
        exact ⟨hv, L, hvo, rfl, zero_lt_one⟩
      · rintro ⟨hv, L', h1, h2, -⟩
        cases h2
        exact ⟨hv, h1⟩

namespace Data

variable (D : Data)

/-! ## The fibre of a stock class -/

/-- **Who can receive a stock-class face.**  A tile of the system carrying a
stock class `c` at `q` (not a launch label at `+z`) is a shape tile at some
row whose slot is a site of `c`, or an extra tile with `q` an extra direction
of `c`. -/
theorem fibre_cases (S : System 3 Label) (hfor : D.Foreign S) (hC : D.Complete)
    (v : PTile) (hv : v ∈ S.tileSet) (q : Direction 3) (c : ℕ) (vals : List ℕ)
    (hq : v q = some (c, vals)) (hc : c < D.nClasses) (hnl : ¬ (q = zp ∧ c = D.launchClass)) :
    (∃ r' ∈ D.rows, ∃ x ∈ D.slots r'.b r'.bp, v = D.tile x.2.1 r' ∧
      ((r'.b, r'.bp, q, x.2.1, x.2.2) : Site) ∈ D.sitesOf c ∧
      ∃ A', x.2.1.face q = some (c, A') ∧ A'.map (evalSel D.keyOf r') = vals) ∨
    (v ∈ D.extras ∧ q ∈ D.extraDirs c) := by
  rcases hfor v hv with hs | hf
  · rcases (D.mem_stock v).1 hs with ⟨r', hr', x, hx, rfl⟩ | he
    · left
      rw [tile_apply] at hq
      cases hface : x.2.1.face q with
      | none => rw [hface] at hq; simp at hq
      | some f =>
          obtain ⟨c', A'⟩ := f
          rw [hface] at hq
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hq
          obtain ⟨rfl, hvals⟩ := hq
          have hcl : x.2.1.classAt q = some c' := by simp [Kind.classAt, hface]
          exact ⟨r', hr', x, hx, rfl, (hC.slots _ _ x hx q c' hcl).2, A', hface, hvals⟩
    · right
      exact ⟨he, (hC.extras v he q (c, vals) hq).2⟩
  · exact absurd (hf q (c, vals) hq hc) hnl

/-! ## Unique receivers -/

/-- The face of `κ` at `o` is received by `κ'` alone, with the same selectors,
and `κ'` reads nothing more. -/
def uniqueB (o : Direction 3) (κ κ' : Kind) : Bool :=
  match κ.face o with
  | none => false
  | some (c, A) =>
      decide (c < D.nClasses) && !(decide (o.opposite = zp) && decide (c = D.launchClass)) &&
      decide (κ'.face o.opposite = some (c, A)) &&
      (D.sitesOf c).all (fun z => !(decide (z.2.2.1 = o.opposite)) || decide (z.2.2.2.1 = κ')) &&
      !(decide (o.opposite ∈ D.extraDirs c)) &&
      closedB κ' A

theorem uniqueB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (o : Direction 3) (κ κ' : Kind) (h : D.uniqueB o κ κ' = true)
    (r : Row) (hmem : D.tile κ' r ∈ S.tileSet) :
    indexedIncoming S (selIndex S) (D.tile κ r) o = {D.tile κ' r} := by
  unfold uniqueB at h
  cases hf : κ.face o with
  | none => rw [hf] at h; simp at h
  | some f =>
      obtain ⟨c, A⟩ := f
      rw [hf] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true ] at h
      obtain ⟨⟨⟨⟨⟨hc, hnl⟩, hface'⟩, hsites⟩, hextra⟩, hclosed⟩ := h
      have hu : D.tile κ r o = some (c, A.map (evalSel D.keyOf r)) := by
        rw [tile_apply, hf]; rfl
      ext v
      rw [mem_indexedIncoming S hS _ o _ hu, Finset.mem_singleton]
      constructor
      · rintro ⟨hv, hvo⟩
        have hnl' : ¬ (o.opposite = zp ∧ c = D.launchClass) := by
          rintro ⟨h1, h2⟩; rcases hnl with h | h <;> exact h (by assumption)
        rcases D.fibre_cases S hfor hC v hv o.opposite c _ hvo hc hnl' with
          ⟨r', hr', x, hx, rfl, hsite, A', hA', hvals⟩ | ⟨-, hdir⟩
        · have hk : x.2.1 = κ' := by simpa using hsites _ hsite
          rw [hk] at hA' ⊢
          rw [hface'] at hA'
          simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hA'
          subst hA'
          exact D.closedB_sound κ' A hclosed r r' hvals
        · exact absurd hdir hextra
      · rintro rfl
        refine ⟨hmem, ?_⟩
        rw [tile_apply, hface']
        rfl

/-! ## Unique receivers determined by the row -/

/-- **The options of a source are told apart by the written bit**: for every
`(s, b)` the written bits of the options are distinct.  Then a row is
determined by its source, read bit and written bit. -/
def OptsFun : Prop := ∀ s b, ((D.opts s b).map Prod.fst).Nodup

/-- A row of the table is determined by `(s, b, bp)` when the options are told
apart by the written bit. -/
theorem row_eq_of_opts (hfun : D.OptsFun) (r r' : Row) (hr : r ∈ D.rows) (hr' : r' ∈ D.rows)
    (hs : r'.s = r.s) (hb : r'.b = r.b) (hbp : r'.bp = r.bp) : r' = r := by
  have h1 := ((D.mem_rows r).1 hr).2
  have h2 := ((D.mem_rows r').1 hr').2
  rw [hs, hb] at h2
  have := List.inj_on_of_nodup_map (hfun r.s r.b) h2 h1 (by simpa using hbp)
  simp only [Prod.mk.injEq] at this
  cases r; cases r'
  simp_all

/-- The face of `κ` at `o` carries the source (`Sel.s`) and is received, among
all shape tiles, only by slots of the shape `(b, bp)` of kind `κ'`, with the
same selectors; `κ'` may read more (the target), which the row determines. -/
def uniqueRowB (b bp : Bool) (o : Direction 3) (κ κ' : Kind) : Bool :=
  match κ.face o with
  | none => false
  | some (c, A) =>
      decide (c < D.nClasses) && !(decide (o.opposite = zp) && decide (c = D.launchClass)) &&
      decide (κ'.face o.opposite = some (c, A)) && decide (Sel.s ∈ A) &&
      (D.sitesOf c).all (fun z => !(decide (z.2.2.1 = o.opposite)) ||
        (decide (z.1 = b) && decide (z.2.1 = bp) && decide (z.2.2.2.1 = κ'))) &&
      !(decide (o.opposite ∈ D.extraDirs c))

theorem uniqueRowB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (hfun : D.OptsFun) (b bp : Bool) (o : Direction 3) (κ κ' : Kind)
    (h : D.uniqueRowB b bp o κ κ' = true) (r : Row) (hr : r ∈ D.rows) (hb : r.b = b)
    (hbp : r.bp = bp) (hmem : D.tile κ' r ∈ S.tileSet) :
    indexedIncoming S (selIndex S) (D.tile κ r) o = {D.tile κ' r} := by
  unfold uniqueRowB at h
  cases hf : κ.face o with
  | none => rw [hf] at h; simp at h
  | some f =>
      obtain ⟨c, A⟩ := f
      rw [hf] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
      obtain ⟨⟨⟨⟨⟨hc, hnl⟩, hface'⟩, hsA⟩, hsites⟩, hextra⟩ := h
      have hu : D.tile κ r o = some (c, A.map (evalSel D.keyOf r)) := by
        rw [tile_apply, hf]; rfl
      ext v
      rw [mem_indexedIncoming S hS _ o _ hu, Finset.mem_singleton]
      constructor
      · rintro ⟨hv, hvo⟩
        have hnl' : ¬ (o.opposite = zp ∧ c = D.launchClass) := by
          rintro ⟨h1, h2⟩; rcases hnl with h | h <;> exact h (by assumption)
        rcases D.fibre_cases S hfor hC v hv o.opposite c _ hvo hc hnl' with
          ⟨r', hr', x, hx, rfl, hsite, A', hA', hvals⟩ | ⟨-, hdir⟩
        · rcases hsites _ hsite with hz | ⟨⟨hzb0, hzbp0⟩, hk0⟩
          · exact absurd rfl hz
          have hzb : r'.b = b := hzb0
          have hzbp : r'.bp = bp := hzbp0
          have hk : x.2.1 = κ' := hk0
          rw [hk] at hA' ⊢
          rw [hface'] at hA'
          simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hA'
          subst hA'
          have hsv : evalSel D.keyOf r' Sel.s = evalSel D.keyOf r Sel.s :=
            (List.map_inj_left.mp hvals) Sel.s hsA
          have := D.row_eq_of_opts hfun r r' hr hr' hsv (hzb.trans hb.symm)
            (hzbp.trans hbp.symm)
          rw [this]
        · exact absurd hdir hextra
      · rintro rfl
        refine ⟨hmem, ?_⟩
        rw [tile_apply, hface']
        rfl

/-! ## Empty fibres -/

/-- No stock tile receives the face of `κ` at `d`. -/
def emptyB (d : Direction 3) (κ : Kind) : Bool :=
  match κ.face d with
  | none => true
  | some (c, _) =>
      decide (c < D.nClasses) && !(decide (d.opposite = zp) && decide (c = D.launchClass)) &&
      (D.sitesOf c).all (fun z => !(decide (z.2.2.1 = d.opposite))) &&
      !(decide (d.opposite ∈ D.extraDirs c))

theorem emptyB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (d : Direction 3) (κ : Kind) (h : D.emptyB d κ = true) (r : Row) :
    indexedIncoming S (selIndex S) (D.tile κ r) d = ∅ := by
  unfold emptyB at h
  cases hf : κ.face d with
  | none =>
      have hu : D.tile κ r d = none := by rw [tile_apply, hf]; rfl
      simp [indexedIncoming, hu]
  | some f =>
      obtain ⟨c, A⟩ := f
      rw [hf] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true ] at h
      obtain ⟨⟨⟨hc, hnl⟩, hsites⟩, hextra⟩ := h
      have hu : D.tile κ r d = some (c, A.map (evalSel D.keyOf r)) := by
        rw [tile_apply, hf]; rfl
      ext v
      rw [mem_indexedIncoming S hS _ d _ hu]
      simp only [Finset.notMem_empty, iff_false, not_and]
      intro hv hvo
      have hnl' : ¬ (d.opposite = zp ∧ c = D.launchClass) := by
        rintro ⟨h1, h2⟩; rcases hnl with h | h <;> exact h (by assumption)
      rcases D.fibre_cases S hfor hC v hv d.opposite c _ hvo hc hnl' with
        ⟨r', -, x, -, -, hsite, -⟩ | ⟨-, hdir⟩
      · have hk := hsites _ hsite
        simp at hk
      · exact hextra hdir

/-- Every face other than `o` looks at an occupied cell or has no receiver. -/
def othersB (occ : List (Position 3)) (p : Position 3) (κ : Kind) (o : Direction 3) : Bool :=
  (directions 3).all fun d => decide (d = o) || decide (nbr p d ∈ occ) || D.emptyB d κ

theorem othersB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (occ : List (Position 3)) (p : Position 3) (κ : Kind) (o : Direction 3)
    (h : D.othersB occ p κ o = true) (r : Row) :
    ∀ e, e ≠ o → nbr p e ∈ occ.toFinset ∨
      indexedIncoming S (selIndex S) (D.tile κ r) e = ∅ := by
  intro e he
  have hh := List.all_eq_true.mp h e (mem_directions e)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hh
  rcases hh with (hh | hh) | hh
  · exact absurd hh he
  · exact Or.inl (List.mem_toFinset.mpr hh)
  · exact Or.inr (D.emptyB_sound S hS hfor hC e κ hh r)

/-! ## The choice cell -/

/-- The face `(c, [s])` of `κ` at `o` is received exactly by the choice-slot
kinds of read bit `b`. -/
def choiceB (b : Bool) (o : Direction 3) (κ : Kind) : Bool :=
  match κ.face o with
  | none => false
  | some (c, A) =>
      decide (A = [Sel.s]) && decide (c < D.nClasses) &&
      !(decide (o.opposite = zp) && decide (c = D.launchClass)) &&
      (D.sitesOf c).all (fun z => !(decide (z.2.2.1 = o.opposite)) ||
        (decide (z.1 = b) && decide (z.2.2.2.1 = D.choiceKind z.1 z.2.1))) &&
      !(decide (o.opposite ∈ D.extraDirs c)) &&
      decide ((D.choiceKind b false).face o.opposite = some (c, [Sel.s])) &&
      decide ((D.choiceKind b true).face o.opposite = some (c, [Sel.s]))

/-- The tiles offered at the choice cell of source `s` reading `b`: one per
option. -/
def choiceTiles (s : ℕ) (b : Bool) : Finset PTile :=
  ((D.opts s b).map fun o => D.tile (D.choiceKind b o.1) ⟨s, b, o.1, o.2⟩).toFinset

theorem choiceB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (b : Bool) (o : Direction 3) (κ : Kind) (h : D.choiceB b o κ = true)
    (r : Row) (hr : r ∈ D.rows)
    (hmem : ∀ o' ∈ D.opts r.s b,
      D.tile (D.choiceKind b o'.1) ⟨r.s, b, o'.1, o'.2⟩ ∈ S.tileSet) :
    indexedIncoming S (selIndex S) (D.tile κ r) o = D.choiceTiles r.s b := by
  unfold choiceB at h
  cases hf : κ.face o with
  | none => rw [hf] at h; simp at h
  | some f =>
      obtain ⟨c, A⟩ := f
      rw [hf] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true ] at h
      obtain ⟨⟨⟨⟨⟨⟨hA, hc⟩, hnl⟩, hsites⟩, hextra⟩, hf0⟩, hf1⟩ := h
      subst hA
      have hu : D.tile κ r o = some (c, [r.s]) := by
        rw [tile_apply, hf]; rfl
      ext v
      rw [mem_indexedIncoming S hS _ o _ hu]
      simp only [choiceTiles, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨hv, hvo⟩
        have hnl' : ¬ (o.opposite = zp ∧ c = D.launchClass) := by
          rintro ⟨h1, h2⟩; rcases hnl with h | h <;> exact h (by assumption)
        rcases D.fibre_cases S hfor hC v hv o.opposite c _ hvo hc hnl' with
          ⟨r', hr', x, hx, rfl, hsite, A', hA', hvals⟩ | ⟨-, hdir⟩
        · have hk : r'.b = b ∧ x.2.1 = D.choiceKind r'.b r'.bp := by
            simpa using hsites _ hsite
          obtain ⟨hb, hkind⟩ := hk
          subst hb
          have hface := hA'
          rw [hkind] at hface
          have hcases : A' = [Sel.s] := by
            cases hbp : r'.bp
            · rw [hbp, hf0] at hface
              simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hface
              exact hface.symm
            · rw [hbp, hf1] at hface
              simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hface
              exact hface.symm
          subst hcases
          simp only [List.map_cons, List.map_nil, evalSel, List.cons.injEq, and_true] at hvals
          have hopt := ((D.mem_rows r').1 hr').2
          refine ⟨(r'.bp, r'.t), ?_, ?_⟩
          · rw [← hvals]; exact hopt
          · rw [hkind]
            obtain ⟨s', b', bp', t'⟩ := r'
            simp only at hvals ⊢
            subst hvals
            rfl
        · exact absurd hdir hextra
      · rintro ⟨o', ho', rfl⟩
        refine ⟨hmem o' ho', ?_⟩
        rw [tile_apply]
        cases hbp : o'.1
        · rw [hf0]; rfl
        · rw [hf1]; rfl

/-! ## The exits of the decision fork -/

/-- The launch tile `LU` of state `s`. -/
def luTile (s : ℕ) : PTile := D.tile D.luKind ⟨s, false, false, 0⟩

/-- The fork's `+z` launch face `(launch, [t])` is received exactly by the
launch kind, whose labels read only the source state. -/
def exitLUB (κ : Kind) : Bool :=
  decide (κ.face zp = some (D.launchClass, [Sel.t])) && decide (D.launchClass < D.nClasses) &&
  (D.sitesOf D.launchClass).all (fun z => !(decide (z.2.2.1 = zm)) || decide (z.2.2.2.1 = D.luKind)) &&
  !(decide (zm ∈ D.extraDirs D.launchClass)) &&
  decide (D.luKind.face zm = some (D.launchClass, [Sel.s])) &&
  closedB D.luKind [Sel.s]

theorem zm_eq_opposite_zp : zp.opposite = zm := rfl
theorem ym_eq_opposite_yp : yp.opposite = ym := rfl

theorem exitLUB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (κ : Kind) (h : D.exitLUB κ = true) (r : Row)
    (hmem : D.luTile r.t ∈ S.tileSet) :
    indexedIncoming S (selIndex S) (D.tile κ r) zp = {D.luTile r.t} := by
  unfold exitLUB at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨hf, hc⟩, hsites⟩, hextra⟩, hlu⟩, hclosed⟩ := h
  have hu : D.tile κ r zp = some (D.launchClass, [r.t]) := by
    rw [tile_apply, hf]; rfl
  ext v
  rw [mem_indexedIncoming S hS _ zp _ hu, Finset.mem_singleton, zm_eq_opposite_zp]
  constructor
  · rintro ⟨hv, hvo⟩
    have hnl : ¬ (zm = zp ∧ D.launchClass = D.launchClass) := by
      rintro ⟨h1, -⟩; exact absurd h1 (by decide)
    rcases D.fibre_cases S hfor hC v hv zm D.launchClass _ hvo hc hnl with
      ⟨r', hr', x, hx, rfl, hsite, A', hA', hvals⟩ | ⟨-, hdir⟩
    · have hk : x.2.1 = D.luKind := by simpa using hsites _ hsite
      rw [hk] at hA' ⊢
      rw [hlu] at hA'
      simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hA'
      subst hA'
      unfold luTile
      apply D.closedB_sound D.luKind [Sel.s] hclosed
      simpa [evalSel] using hvals
    · exact absurd hdir hextra
  · rintro rfl
    refine ⟨hmem, ?_⟩
    unfold luTile
    rw [tile_apply, hlu]
    rfl

/-- The fork's `+y` reset face `(reset, [key])` is received by no shape tile, and
for every live key exactly by that key's head among the extras. -/
def exitHeadB (κ : Kind) : Bool :=
  decide (κ.face yp = some (D.resetClass, [Sel.key])) && decide (D.resetClass < D.nClasses) &&
  (D.sitesOf D.resetClass).all (fun z => !(decide (z.2.2.1 = ym))) &&
  D.liveKeys.all fun k =>
    decide ((D.extras.filter fun v => decide (v ym = some (D.resetClass, [k]))) = [D.head k])

theorem exitHeadB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (κ : Kind) (h : D.exitHeadB κ = true) (r : Row)
    (hlive : D.keyOf r.t ∈ D.liveKeys) (hextras : ∀ v ∈ D.extras, v ∈ S.tileSet) :
    indexedIncoming S (selIndex S) (D.tile κ r) yp = {D.head (D.keyOf r.t)} := by
  unfold exitHeadB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨hf, hc⟩, hsites⟩, hheads⟩ := h
  have hk := hheads _ hlive
  have hu : D.tile κ r yp = some (D.resetClass, [D.keyOf r.t]) := by
    rw [tile_apply, hf]; rfl
  ext v
  rw [mem_indexedIncoming S hS _ yp _ hu, Finset.mem_singleton, ym_eq_opposite_yp]
  constructor
  · rintro ⟨hv, hvo⟩
    have hnl : ¬ (ym = zp ∧ D.resetClass = D.launchClass) := by
      rintro ⟨h1, -⟩; exact absurd h1 (by decide)
    rcases D.fibre_cases S hfor hC v hv ym D.resetClass _ hvo hc hnl with
      ⟨r', -, x, -, -, hsite, -⟩ | ⟨hve, -⟩
    · exact absurd rfl (hsites _ hsite)
    · have hmemf : v ∈ D.extras.filter
          fun v => decide (v ym = some (D.resetClass, [D.keyOf r.t])) :=
        List.mem_filter.mpr ⟨hve, by simpa using hvo⟩
      rw [hk] at hmemf
      simpa using hmemf
  · rintro rfl
    have hmemf : D.head (D.keyOf r.t) ∈
        D.extras.filter fun v => decide (v ym = some (D.resetClass, [D.keyOf r.t])) := by
      rw [hk]; simp
    obtain ⟨hve, hvo⟩ := List.mem_filter.mp hmemf
    exact ⟨hextras _ hve, by simpa using hvo⟩

/-! ## Routes along a shape -/

/-- The route entry of a slot at a row; the choice slot carries the declared
alternative. -/
def slotEntry (r : Row) (alt : Option PTile) (x : Slot) : Entry 3 Label :=
  ((x.1, D.tile x.2.1 r), if x.2.2 = Mode.choice then alt else none)

/-- The exit of a station: the next station's launch (`final = false`) or the
handoff head of the reset key (`final = true`), next to the fork at `p`. -/
def exitMove (final : Bool) (p : Position 3) (r : Row) : PhysicalMove 3 Label :=
  if final then (nbr p yp, D.head (D.keyOf r.t)) else (nbr p zp, D.luTile r.t)

/-- **The route check of a shape** from an occupied list: every step is a
unique-receiver step or (into the choice slot) a choice step, every other
face is blocked or unreceived, and the last slot's exit is the launch or the
head. -/
def routeB (b bp final : Bool) : List (Position 3) → List Slot → Bool
  | _, [] => false
  | occ, [x] =>
      let o := if final then yp else zp
      decide (nbr x.1 o ∉ occ) &&
      (if final then D.exitHeadB x.2.1 else D.exitLUB x.2.1) &&
      D.othersB occ x.1 x.2.1 o
  | occ, x :: y :: rest =>
      let o := routeDirection x.1 y.1
      decide (nbr x.1 o = y.1) && decide (y.1 ∉ occ) &&
      (match y.2.2 with
        | Mode.plain => D.uniqueB o x.2.1 y.2.1 || D.uniqueRowB b bp o x.2.1 y.2.1
        | Mode.choice => D.choiceB b o x.2.1) &&
      D.othersB occ x.1 x.2.1 o &&
      routeB b bp final (x.1 :: occ) (y :: rest)

theorem routeB_sound (S : System 3 Label) (hS : S.glue = physics) (hfor : D.Foreign S)
    (hC : D.Complete) (hfun : D.OptsFun) (b bp final : Bool) (r : Row) (hr : r ∈ D.rows)
    (hb : r.b = b) (hbp : r.bp = bp) (alt : Option PTile)
    (hstock : D.stock ⊆ S.tileSet)
    (hmemc : ∀ o' ∈ D.opts r.s b,
      D.tile (D.choiceKind b o'.1) ⟨r.s, b, o'.1, o'.2⟩ ∈ S.tileSet)
    (hexit : final = true → D.keyOf r.t ∈ D.liveKeys)
    (hlu : final = false → D.luTile r.t ∈ S.tileSet) :
    ∀ (l : List Slot) (occ : List (Position 3)),
      (∀ x ∈ l, D.tile x.2.1 r ∈ S.tileSet) →
      (∀ x ∈ l, x.2.2 = Mode.choice →
        Entry.tiles ((x.1, D.tile x.2.1 r), alt) = D.choiceTiles r.s b) →
      D.routeB b bp final occ l = true → ∀ last, l.getLast? = some last →
      RouteOKC S (selIndex S) occ.toFinset
        (l.map (D.slotEntry r alt) ++ [(D.exitMove final last.1 r, none)]) := by
  intro l
  induction l with
  | nil => intro occ _ _ h; simp [routeB] at h
  | cons x rest ih =>
      intro occ hmem hopt h last hlast
      cases rest with
      | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          subst hlast
          simp only [routeB, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨hfresh, hexitB⟩, hothers⟩ := h
          simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, RouteOKC,
            and_true]
          refine ⟨if final then yp else zp, ?_⟩
          refine ⟨?_, ?_, ?_, ?_⟩
          · cases final <;> rfl
          · cases final <;> simpa [exitMove, slotEntry] using hfresh
          · cases final with
            | false =>
                rw [if_neg (by decide)] at hexitB
                exact D.exitLUB_sound S hS hfor hC x.2.1 hexitB r (hlu rfl)
            | true =>
                rw [if_pos rfl] at hexitB
                exact D.exitHeadB_sound S hS hfor hC x.2.1 hexitB r (hexit rfl)
                  (fun v hv => hstock ((D.mem_stock v).2 (Or.inr hv)))
          · exact D.othersB_sound S hS hfor hC occ x.1 x.2.1 _ hothers r
      | cons y rest' =>
          have hlast' : (y :: rest').getLast? = some last := by
            simpa [List.getLast?_cons_cons] using hlast
          simp only [routeB, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨⟨⟨hpos, hfresh⟩, hrecv⟩, hothers⟩, hrest⟩ := h
          simp only [List.map_cons, List.cons_append, RouteOKC]
          refine ⟨⟨routeDirection x.1 y.1, hpos, ?_, ?_, ?_⟩, ?_⟩
          · simpa [slotEntry] using hfresh
          · show indexedIncoming S (selIndex S) (D.tile x.2.1 r) _ =
              Entry.tiles (D.slotEntry r alt y)
            cases hm : y.2.2 with
            | plain =>
                rw [hm, Bool.or_eq_true] at hrecv
                have hy := hmem y (by simp)
                rcases hrecv with hrecv | hrecv
                · rw [D.uniqueB_sound S hS hfor hC _ x.2.1 y.2.1 hrecv r hy]
                  simp [slotEntry, hm, Entry.tiles]
                · rw [D.uniqueRowB_sound S hS hfor hC hfun b bp _ x.2.1 y.2.1 hrecv r hr hb hbp hy]
                  simp [slotEntry, hm, Entry.tiles]
            | choice =>
                rw [hm] at hrecv
                rw [D.choiceB_sound S hS hfor hC b _ x.2.1 hrecv r hr hmemc]
                have := hopt y (by simp) hm
                rw [show D.slotEntry r alt y = ((y.1, D.tile y.2.1 r), alt) by
                  simp [slotEntry, hm]]
                exact this.symm
          · exact D.othersB_sound S hS hfor hC occ x.1 x.2.1 _ hothers r
          · have := ih (x.1 :: occ) (fun z hz => hmem z (List.mem_cons_of_mem _ hz))
              (fun z hz => hopt z (List.mem_cons_of_mem _ hz)) hrest last hlast'
            simpa [List.toFinset_cons, slotEntry] using this

end Data

end Tile.Section4.Round3.PassDriverSelect
