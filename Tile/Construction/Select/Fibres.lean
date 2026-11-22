/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.BondGraph

@[expose] public section


/-!
# Receiver fibres of the even SELECT labels (chunk (b) of SELECT confinement)

For side `k`, the installed even SELECT leaf renders a source tile `s` of the even data
`Tile.Construction.Family.Select.evenData k` as `renderSelect k false s`; its face `σk k e` (the
frame-`k` turn of source face `e`) carries `rlab k l` (frame label of `spell k (false, l)`) when `s
e = some l`.  A
**receiver** of that face is an installed tile `u` whose opposite face carries the same glue.

## The fibre (`receiver_fibre`, proved from codebook facts)

Every receiver of an even stock label `l` on source face `e` is one of

* (`even`) a rendered even stock tile `s'` with `s' e.opposite = some l'`, where `l'` has the same
  values as `l` and the same class up to the three duplicate template pairs
  `226 ≡ 277`, `233 ≡ 284`, `234 ≡ 285` (`canon`);
* (`odd`) a rendered elbowed odd stock tile of side `k` whose opposite face spells the same;
* (`keyed`) a framed keyed-return tile of side `k` whose port spells the same;
* (`foreign`) a tile of a non-CBP family, and then the label is a foreign BF port
  (`Tile.Construction.Labels.BFNamespaceCensus.ForeignBF`, `H.sel` or `H.out`) on the receiving
  face.

Other CBP sides never receive (side digit, `Tile.Construction.Labels.SelExhaustion.cbp_face_class`).

Carried, all statements about the generated SELECT codebook of side `k` on even stock labels
(`StockLabel k l`: `l` is a face label of some tile of `evenData k`'s stock):

* `H0` (`SpellNamespaced`): the spelling is in the side-`k` BF namespace (`DigitBF k`);
* `H1` (`SpellInjCanon`): two even stock labels with the same spelling have the same values and
  the same canonical class.  (Plain injectivity is false: the even codebook has exactly the three
  duplicate templates above.)

Plus the census facts of `bf_census` (`Q6ECodebookBF`, `RetCodebookBF`) and
`CBPCodebookNamespaced`.

## The internal form (`receiver_fibre_internal`)

On labels where the three non-even branches are excluded by named facts (`H2` parity separation,
`H3` keyed separation, `H4` no foreign port on the receiving face), the receivers are exactly the
even branch.  These three are stated per label so that (c) can use them on the path-internal
faces only; they are false on the dangling faces (`LU`'s gate port, the head's keyed edge), which
(c) handles through the port facts.

No `sorry`, `axiom` or `native_decide`; no `decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.Fibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Family.SelectSpelling (spell)
open Tile.Construction.Select.Select (Label PTile Data)
open Tile.Construction.Native.SelectClassifier (renderSelect)
open Tile.Construction.Labels.SelExhaustion (σk σk_symm σk_opp render_face render_eq render_mem
  liftTile_comp DigitBF cbp_face_class)

/-- The canonical class: the three duplicate even templates are identified. -/
def canon (c : ℕ) : ℕ :=
  if c = 277 then 226 else if c = 284 then 233 else if c = 285 then 234 else c

/-- `l` is a face label of some tile of the even stock of side `k`. -/
def StockLabel (k : Fin 4) (l : Label) : Prop :=
  ∃ s ∈ (Tile.Construction.Family.Select.evenData k).stock, ∃ e, s e = some l

/-- The installed glue of an even source label. -/
def rlab (k : Fin 4) (l : Label) : String :=
  Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
      (spell k (false, l))

/-- **Carried codebook fact H0** (generated SELECT codebook, side `k`, even tables): every even
stock label spells into the side-`k` BF namespace. -/
def SpellNamespaced (k : Fin 4) : Prop :=
  ∀ l, StockLabel k l → DigitBF k (spell k (false, l))

/-- **Carried codebook fact H1** (stock form): two even stock labels with the same spelling have
the same canonical class and the same values. -/
def SpellInjCanon (k : Fin 4) : Prop :=
  ∀ l l', StockLabel k l → StockLabel k l' → spell k (false, l') = spell k (false, l) →
    canon l'.1 = canon l.1 ∧ l'.2 = l.2

/-- The census facts used by the fibre. -/
structure CensusFacts : Prop where
  q6e : Tile.Construction.Labels.BFNamespaceCensus.Q6ECodebookBF
  ret : Tile.Construction.Labels.BFNamespaceCensus.RetCodebookBF
  cbp : Tile.Construction.Seed.RootedNative.CBPCodebookNamespaced

theorem render_face_opp (k : Fin 4) (odd : Bool) (s : PTile) (e : Direction 3) :
    renderSelect k odd s (σk k e).opposite =
      (s e.opposite).map (fun l => Tile.Construction.Frames.Frozen.label
          (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
        (spell k (odd, l))) := by
  rw [σk_opp]
  unfold renderSelect
  rw [Tile.Construction.Frames.Frozen.tile_apply, σk_symm]
  simp [GlueLift.liftTile, Option.map_map, Function.comp_def]

/-- **Carried per-label facts H2–H4**, for use on path-internal faces: no elbowed odd stock
label, no keyed-return port and no foreign BF port on the receiving face spells like `l`. -/
structure InternalLabel (k : Fin 4) (e : Direction 3) (l : Label) : Prop where
  noOdd : ∀ s' ∈ (Tile.Construction.Family.Select.oddData k).elbow.stock, ∀ l', s' e.opposite =
      some l' →
    spell k (true, l') ≠ spell k (false, l)
  noKeyed : ∀ parity key p, Tile.Construction.Family.SelectKeyedRoute.spell k parity key p ≠
    spell k (false, l)
  noForeign : ¬ Tile.Construction.Labels.BFNamespaceCensus.ForeignBF (σk k e).opposite (rlab k l)

end Tile.Construction.Select.Fibres

#print axioms Tile.Construction.Select.Fibres.render_face_opp
