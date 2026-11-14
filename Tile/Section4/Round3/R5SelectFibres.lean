/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5SelectBondGraph

@[expose] public section


/-!
# Receiver fibres of the even SELECT labels (chunk (b) of SELECT confinement)

For side `k`, the installed even SELECT leaf renders a source tile `s` of the even data
`FamilySelect.evenData k` as `renderSelect k false s`; its face `σk k e` (the frame-`k` turn of
source face `e`) carries `rlab k l` (frame label of `spell k (false, l)`) when `s e = some l`.  A
**receiver** of that face is an installed tile `u` whose opposite face carries the same glue.

## The fibre (`receiver_fibre`, proved from codebook facts)

Every receiver of an even stock label `l` on source face `e` is one of

* (`even`) a rendered even stock tile `s'` with `s' e.opposite = some l'`, where `l'` has the same
  values as `l` and the same class up to the three duplicate template pairs
  `226 ≡ 277`, `233 ≡ 284`, `234 ≡ 285` (`canon`);
* (`odd`) a rendered elbowed odd stock tile of side `k` whose opposite face spells the same;
* (`keyed`) a framed keyed-return tile of side `k` whose port spells the same;
* (`foreign`) a tile of a non-CBP family, and then the label is a foreign BF port
  (`R5BFNamespaceCensus.ForeignBF`, `H.sel` or `H.out`) on the receiving face.

Other CBP sides never receive (side digit, `R5SelExhaustion.cbp_face_class`).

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

namespace Tile.Section4.Round3.R5SelectFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Section4.U4
open Tile.Section4.U4.FamilySelectSpelling (spell)
open Tile.Section4.Round3.PassDriverSelect (Label PTile Data)
open Tile.Section4.Round3.R5NativeSelectClassifier (renderSelect)
open Tile.Section4.Round3.R5SelExhaustion (σk σk_symm σk_opp render_face render_eq render_mem
  liftTile_comp DigitBF cbp_face_class)

/-- The canonical class: the three duplicate even templates are identified. -/
def canon (c : ℕ) : ℕ :=
  if c = 277 then 226 else if c = 284 then 233 else if c = 285 then 234 else c

/-- `l` is a face label of some tile of the even stock of side `k`. -/
def StockLabel (k : Fin 4) (l : Label) : Prop :=
  ∃ s ∈ (FamilySelect.evenData k).stock, ∃ e, s e = some l

/-- The installed glue of an even source label. -/
def rlab (k : Fin 4) (l : Label) : String :=
  FrozenFrames.label (CBPElbow.cbpFrameIndex k) (spell k (false, l))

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
  q6e : R5BFNamespaceCensus.Q6ECodebookBF
  ret : R5BFNamespaceCensus.RetCodebookBF
  cbp : R5SeedRootedNative.CBPCodebookNamespaced

/-- The four kinds of receiver of an even label `l` on source face `e`. -/
def Receiver (k : Fin 4) (e : Direction 3) (l : Label) (u : TileType 3 (GluePort String)) :
    Prop :=
  (∃ s' ∈ (FamilySelect.evenData k).stock, ∃ l', s' e.opposite = some l' ∧
      canon l'.1 = canon l.1 ∧ l'.2 = l.2 ∧ u = renderSelect k false s') ∨
  (∃ s' ∈ (FamilySelect.oddData k).elbow.stock, ∃ l', s' e.opposite = some l' ∧
      spell k (true, l') = spell k (false, l) ∧ u = renderSelect k true s') ∨
  (∃ (parity : Bool) (key : FamilySelectKeyedRouteStructural.Key)
      (p : FamilySelectKeyedRouteStructural.Port),
      FamilySelectKeyedRouteStructural.spell k parity key p = spell k (false, l) ∧
      u ∈ (FamilySelect.physicalFamily k).stock) ∨
  (∃ f : R5Inventory.Fam, (∀ s, f ≠ .cbp s) ∧ u ∈ (R5Inventory.r5Inventory.family f).stock ∧
      R5BFNamespaceCensus.ForeignBF (σk k e).opposite (rlab k l))

theorem render_face_opp (k : Fin 4) (odd : Bool) (s : PTile) (e : Direction 3) :
    renderSelect k odd s (σk k e).opposite =
      (s e.opposite).map (fun l => FrozenFrames.label (CBPElbow.cbpFrameIndex k)
        (spell k (odd, l))) := by
  rw [σk_opp]
  unfold renderSelect
  rw [FrozenFrames.tile_apply, σk_symm]
  simp [GlueLift.liftTile, Option.map_map, Function.comp_def]

attribute [local irreducible] Inventory.stock in
/-- **The receiver fibre of an even stock label.** -/
theorem receiver_fibre (C : CensusFacts) (k : Fin 4) (H0 : SpellNamespaced k)
    (H1 : SpellInjCanon k) (s : PTile) (hs : s ∈ (FamilySelect.evenData k).stock)
    (e : Direction 3) (l : Label) (hl : s e = some l)
    (u : TileType 3 (GluePort String)) (hu : u ∈ R5Inventory.r5Inventory.stock)
    (hul : u (σk k e).opposite = some (rlab k l)) :
    Receiver k e l u := by
  have hsl : StockLabel k l := ⟨s, hs, e, hl⟩
  have hLd : DigitBF k (rlab k l) := (H0 l hsl).append _
  obtain ⟨fam, hfam⟩ := (Inventory.mem_stock (I := R5Inventory.r5Inventory) (t := u)).1 hu
  by_cases hf : ∃ k', fam = .cbp k'
  · obtain ⟨k', rfl⟩ := hf
    by_cases hk : k' = k
    · subst hk
      have hfam' : u ∈ (FamilySelect.physicalFamily k').stock := hfam
      have hfam'' := hfam'
      rw [FamilySelect.stock_physicalFamily] at hfam''
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hfam''
      rw [FamilySelect.stringFamily, Family.stock_union, Finset.mem_union] at hv
      rcases hv with hv | hv
      · rw [FamilySelect.stationStringFamily, Family.stock_lift, FamilySelect.cbp_data,
          CBPElbow.stock_cbpFamily] at hv
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
        rcases Finset.mem_union.mp hw with hw | hw
        · obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hw
          have hre : FrozenFrames.tile (CBPElbow.cbpFrameIndex k')
              (GlueLift.liftTile (spell k')
                (GlueLift.liftTile (fun l => (false, l)) s')) = renderSelect k' false s' :=
            (render_eq k' s').symm
          rw [hre] at hul ⊢
          rw [render_face_opp] at hul
          obtain ⟨l', hl', hL'⟩ := Option.map_eq_some_iff.mp hul
          have hsp := FrozenFrames.label_injective _ hL'
          obtain ⟨hc, hv⟩ := H1 l l' hsl ⟨s', hs', _, hl'⟩ hsp
          exact Or.inl ⟨s', hs', l', hl', hc, hv, rfl⟩
        · obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hw
          have hre : FrozenFrames.tile (CBPElbow.cbpFrameIndex k')
              (GlueLift.liftTile (spell k')
                (GlueLift.liftTile (fun l => (true, l)) s')) = renderSelect k' true s' := by
            rw [liftTile_comp]; rfl
          rw [hre] at hul ⊢
          rw [render_face_opp] at hul
          obtain ⟨l', hl', hL'⟩ := Option.map_eq_some_iff.mp hul
          exact Or.inr (Or.inl ⟨s', hs', l', hl', FrozenFrames.label_injective _ hL', rfl⟩)
      · obtain ⟨idx, hidx⟩ := Family.mem_stock.mp hv
        subst hidx
        have hul' := hul
        change ((FamilySelectKeyedRouteStructural.sourceTile k' idx) _).map _ = _ at hul'
        obtain ⟨a, ha, hL'⟩ := Option.map_eq_some_iff.mp hul'
        obtain ⟨pt, -, rfl⟩ := Option.map_eq_some_iff.mp ha
        exact Or.inr (Or.inr (Or.inl ⟨idx.parity, idx.key, pt,
          FrozenFrames.label_injective _ hL', hfam'⟩))
    · exfalso
      obtain ⟨i, rfl⟩ := Family.mem_stock.mp hfam
      rcases cbp_face_class C.cbp k' i _ _ hul with h1 | h1
      · exact hk (h1.inj hLd)
      · exact h1.not_BFNs hLd.BFNs
  · have hne : ∀ s, fam ≠ .cbp s := fun s h => hf ⟨s, h⟩
    obtain ⟨i, rfl⟩ := Family.mem_stock.mp hfam
    have hbf : R5BFNamespaceCensus.BFNs (rlab k l) := hLd.BFNs
    exact Or.inr (Or.inr (Or.inr ⟨fam, hne, hfam,
      R5BFNamespaceCensus.bf_census C.q6e C.ret fam hne i _ _ hul hbf⟩))

/-- **Carried per-label facts H2–H4**, for use on path-internal faces: no elbowed odd stock
label, no keyed-return port and no foreign BF port on the receiving face spells like `l`. -/
structure InternalLabel (k : Fin 4) (e : Direction 3) (l : Label) : Prop where
  noOdd : ∀ s' ∈ (FamilySelect.oddData k).elbow.stock, ∀ l', s' e.opposite = some l' →
    spell k (true, l') ≠ spell k (false, l)
  noKeyed : ∀ parity key p, FamilySelectKeyedRouteStructural.spell k parity key p ≠
    spell k (false, l)
  noForeign : ¬ R5BFNamespaceCensus.ForeignBF (σk k e).opposite (rlab k l)

attribute [local irreducible] Inventory.stock in
/-- **The internal fibre**: on an internal label, every receiver is a rendered even stock tile
carrying the same values and canonical class on the opposite face. -/
theorem receiver_fibre_internal (C : CensusFacts) (k : Fin 4) (H0 : SpellNamespaced k)
    (H1 : SpellInjCanon k) (s : PTile) (hs : s ∈ (FamilySelect.evenData k).stock)
    (e : Direction 3) (l : Label) (hl : s e = some l) (hI : InternalLabel k e l)
    (u : TileType 3 (GluePort String)) (hu : u ∈ R5Inventory.r5Inventory.stock)
    (hul : u (σk k e).opposite = some (rlab k l)) :
    ∃ s' ∈ (FamilySelect.evenData k).stock, ∃ l', s' e.opposite = some l' ∧
      canon l'.1 = canon l.1 ∧ l'.2 = l.2 ∧ u = renderSelect k false s' := by
  rcases receiver_fibre C k H0 H1 s hs e l hl u hu hul with h | ⟨s', hs', l', hl', hsp, -⟩ |
      ⟨parity, key, p, hsp, -⟩ | ⟨-, -, -, hfb⟩
  · exact h
  · exact absurd hsp (hI.noOdd s' hs' l' hl')
  · exact absurd hsp (hI.noKeyed parity key p)
  · exact absurd hfb hI.noForeign

attribute [local irreducible] Inventory.stock in
/-- **Conversely**, every rendered even stock tile carrying the label on the opposite face is a
receiver (it is installed, and the glues agree). -/
theorem even_receiver (k : Fin 4) (s' : PTile) (hs' : s' ∈ (FamilySelect.evenData k).stock)
    (e : Direction 3) (l : Label) (hl' : s' e.opposite = some l) :
    renderSelect k false s' ∈ R5Inventory.r5Inventory.stock ∧
      renderSelect k false s' (σk k e).opposite = some (rlab k l) := by
  refine ⟨(Inventory.mem_stock (I := R5Inventory.r5Inventory)).2
    ⟨.cbp k, render_mem k _ _ (FamilySelect.cbp_data k) s' hs'⟩, ?_⟩
  rw [render_face_opp, hl']
  rfl

end Tile.Section4.Round3.R5SelectFibres

#print axioms Tile.Section4.Round3.R5SelectFibres.render_face_opp
#print axioms Tile.Section4.Round3.R5SelectFibres.receiver_fibre
#print axioms Tile.Section4.Round3.R5SelectFibres.receiver_fibre_internal
#print axioms Tile.Section4.Round3.R5SelectFibres.even_receiver
