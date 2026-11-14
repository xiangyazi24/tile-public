/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5SelectSpellInjProved
import Tile.Section4.Round3.R5CodebookPremisesProved

/-!
# Face-sensitive provenance of installed even SELECT receivers

This refines the existing R5SelectFibres classifier, retaining the actual
keyed Index, source face and full physical tile equality. The source family
unions, spelling and frame are the installed definitions. No source stock,
option table or spelling table is evaluated.

actual_receiver_fibre discharges the existing census and codebook facts.
Its conclusion still has even, odd, keyed and foreign alternatives. This
module alone does not claim head-output closure or PaperStatic.Valid.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationSelectKeyedFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open FamilySelectSpelling (spell)
open PassDriverSelect (Label PTile)
open R5NativeSelectClassifier (renderSelect)
open R5SelectFibres
open R5SelExhaustion (σk σk_symm σk_opp render_eq liftTile_comp DigitBF cbp_face_class)

attribute [local irreducible] Inventory.stock Family.stock
  PassDriverSelect.Data.stock PassDriverSelect.Data.rows

/-- The actual keyed supplement renderer, with the installed CBP frame. -/
def renderKeyed (k : Fin 4) (idx : FamilySelectKeyedRouteStructural.Index) :
    PhysicalTile 3 String :=
  FrozenFrames.tile (CBPElbow.cbpFrameIndex k)
    (FamilySelectKeyedRouteStructural.sourceTile k idx)

/-- Exact constructor provenance, not merely membership in the owning family. -/
def KeyedReceiver (k : Fin 4) (e : Direction 3) (l : Label)
    (u : PhysicalTile 3 String) : Prop :=
  ∃ (idx : FamilySelectKeyedRouteStructural.Index)
    (p : FamilySelectKeyedRouteStructural.Port),
    FamilySelectKeyedRouteStructural.sourceFaces idx.role e.opposite = some p ∧
    FamilySelectKeyedRouteStructural.spell k idx.parity idx.key p = spell k (false, l) ∧
    u = renderKeyed k idx

/-- The four source alternatives, with the keyed branch strengthened. -/
def ReceiverRefined (k : Fin 4) (e : Direction 3) (l : Label) (u : TileType 3 (GluePort String)) :
    Prop :=
  (∃ s' ∈ (FamilySelect.evenData k).stock, ∃ l', s' e.opposite = some l' ∧
      canon l'.1 = canon l.1 ∧ l'.2 = l.2 ∧ u = renderSelect k false s') ∨
  (∃ s' ∈ (FamilySelect.oddData k).elbow.stock, ∃ l', s' e.opposite = some l' ∧
      spell k (true, l') = spell k (false, l) ∧ u = renderSelect k true s') ∨
  KeyedReceiver k e l u ∨
  (∃ f : R5Inventory.Fam, (∀ s, f ≠ .cbp s) ∧ u ∈ (R5Inventory.r5Inventory.family f).stock ∧
      R5BFNamespaceCensus.ForeignBF (σk k e).opposite (rlab k l))

/-- Source-faithful refinement of the existing receiver classifier. -/
theorem receiver_fibre_refined (C : CensusFacts) (k : Fin 4) (H0 : SpellNamespaced k)
    (H1 : SpellInjCanon k) (s : PTile) (hs : s ∈ (FamilySelect.evenData k).stock)
    (e : Direction 3) (l : Label) (hl : s e = some l)
    (u : TileType 3 (GluePort String)) (hu : u ∈ R5Inventory.r5Inventory.stock)
    (hul : u (σk k e).opposite = some (rlab k l)) :
    ReceiverRefined k e l u := by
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
            rw [liftTile_comp] <;> rfl
          rw [hre] at hul ⊢
          rw [render_face_opp] at hul
          obtain ⟨l', hl', hL'⟩ := Option.map_eq_some_iff.mp hul
          exact Or.inr (Or.inl ⟨s', hs', l', hl', FrozenFrames.label_injective _ hL', rfl⟩)
      · obtain ⟨idx, hidx⟩ := Family.mem_stock.mp hv
        subst hidx
        rw [σk_opp, FrozenFrames.tile_apply, σk_symm] at hul
        change ((FamilySelectKeyedRouteStructural.sourceFaces idx.role e.opposite).map
          (FamilySelectKeyedRouteStructural.spell k' idx.parity idx.key)).map
          (FrozenFrames.label (CBPElbow.cbpFrameIndex k')) = some (rlab k' l) at hul
        obtain ⟨a, ha, hL'⟩ := Option.map_eq_some_iff.mp hul
        obtain ⟨pt, hpt, rfl⟩ := Option.map_eq_some_iff.mp ha
        exact Or.inr (Or.inr (Or.inl ⟨idx, pt, hpt,
          FrozenFrames.label_injective _ hL', rfl⟩))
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


/-- The classifier for actual installed data: all inherited codebook and
census obligations are supplied by existing theorems, not new hypotheses. -/
theorem actual_receiver_fibre (k : Fin 4) (s : PTile)
    (hs : s ∈ (FamilySelect.evenData k).stock) (e : Direction 3) (l : Label)
    (hl : s e = some l) (u : PhysicalTile 3 String)
    (hu : u ∈ R5Inventory.r5Inventory.stock)
    (hul : u (σk k e).opposite = some (rlab k l)) :
    ReceiverRefined k e l u :=
  receiver_fibre_refined
    ⟨R5CodebookPremisesProved.q6eCodebookBF,
     R5CodebookPremisesProved.retCodebookBF,
     R5CodebookPremisesProved.cbpCodebookNamespaced⟩
    k (R5SelectStaticProved.h0 k) (R5SelectSpellInjProved.h1 k) s hs e l hl u hu hul

/-- Every retained keyed constructor is an actual installed owning-family
member. This follows from the family constructors rather than enumeration. -/
theorem keyed_owning (k : Fin 4) (idx : FamilySelectKeyedRouteStructural.Index) :
    renderKeyed k idx ∈ (FamilySelect.physicalFamily k).stock := by
  rw [FamilySelect.stock_physicalFamily]
  refine Finset.mem_image.mpr ⟨FamilySelectKeyedRouteStructural.sourceTile k idx, ?_, rfl⟩
  rw [FamilySelect.stringFamily, Family.stock_union]
  apply Finset.mem_union_right
  exact Family.mem_stock.mpr ⟨idx, rfl⟩

end Tile.Section4.Round3.R5StarOrientationSelectKeyedFibre

#print axioms Tile.Section4.Round3.R5StarOrientationSelectKeyedFibre.actual_receiver_fibre
#print axioms Tile.Section4.Round3.R5StarOrientationSelectKeyedFibre.keyed_owning
