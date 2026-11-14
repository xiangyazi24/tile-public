/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarColoredOneStep
import Tile.Section4.Round3.R5StarCaseNoHead

/-! # The shared delivery script of `colored_one_step` and M4 CaseNoHead

`docs/r5-colored-one-step-proof.md` §§3.1–3.4. One statement serves both fields:

* M3 §6 (`colored_one_step`) needs the whole colored list: the same-choice CP2
  delivery `pre` from the decoded neighbour `x` toward `y`, the fresh odd HEAD of
  `y` on the side facing `x`, and the M3 receiver continuation `rest` through
  the prime decode of `y` to `t`.
* M4 §2.1 (`R5StarCaseNoHead.DeliveryScriptLocal`, bond-carrying form
  `f97e71277`) needs only `pre ++ [HEAD]`.

`DeliveryWitness` records the list with its HEAD split and all clauses;
`DeliveryScript` asks for one at every Adm₀ certificate, undecoded `y` and binding
neighbour. Both consumers are projections:

* `coloredScript_of_delivery : DeliveryScript → R5StarColoredOneStep.ColoredScript`;
* `deliveryScriptLocal_of : DeliveryScript → R5StarCaseNoHead.DeliveryScriptLocal`.

Hence `colored_one_step_of_delivery` gives the ledger field from `DeliveryScript`.
The finer split into a delivery half and a receiver half (paper §§3.1–3.2) needs
the CP2 role list `deliveryMoves` as a Lean definition; it is not assumed here. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarDeliveryScript
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarAdm0 R5StarFiniteEnvelope R5StarSemantics
open R5StarColoredOneStep R5StarCaseNoHead
noncomputable section

attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] DelayDepositRepairLabels.oldStock
  DelayDepositRepairLabels.oldStrings DelayDepositRepairLabels.oldLengths DelayDepositRepairLabels.M
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData

/-! ## 1. Prefix restriction of parent witnesses -/

section Generic
variable {d : ℕ} {Label : Type*} [DecidableEq Label]

theorem get_append_left (l₁ l₂ : List (Position d × TileType d (GluePort Label)))
    (k : Nat) (hk : k < l₁.length) :
    (l₁ ++ l₂).get ⟨k,by rw [List.length_append]; omega⟩ = l₁.get ⟨k,hk⟩ := by
  simp only [List.get_eq_getElem]
  exact List.getElem_append_left hk

/-- A parent witness of a prefix entry stays inside the prefix. -/
theorem parentAt_prefix (S : System d Label) (X : RawAssembly d (GluePort Label))
    (l₁ l₂ : List (Position d × TileType d (GluePort Label))) (i : Fin l₁.length)
    (h : R5StarFirstMissing.ParentAt S X (l₁ ++ l₂)
      ⟨i.val,by rw [List.length_append]; omega⟩) :
    R5StarFirstMissing.ParentAt S X l₁ i := by
  obtain ⟨e,nb,hb,hsrc⟩ := h
  have hi := get_append_left l₁ l₂ i.val i.isLt
  refine ⟨e,nb,?_,?_⟩
  · rw [hi] at hb
    exact hb
  · rcases hsrc with ⟨j,hj,hpos,htile⟩ | hX
    · left
      have hjl : j.val < l₁.length := by
        have := i.isLt
        simp only at hj
        omega
      have hjget : (l₁ ++ l₂).get j = l₁.get ⟨j.val,hjl⟩ := get_append_left l₁ l₂ j.val hjl
      refine ⟨⟨j.val,hjl⟩,hj,?_,?_⟩
      · have hpos' := hpos
        rw [hjget,hi] at hpos'
        exact hpos'
      · have htile' := htile
        rw [hjget] at htile'
        exact htile'
    · right
      rw [hi] at hX
      exact hX

end Generic

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-! ## 2. The shared statement -/

/-- The HEAD entry of the incoming edge on side `side` of `y`. -/
def headEntry (n : ℕ) (y : Position 2) (side : Fin 4) : Position 3 × TileType 3 (GluePort String) :=
  (headSite n y side,headTile side)

/-- The colored list toward the undecoded `y` from its binding neighbour
`x = y + e`, split at the fresh HEAD (paper §§3.1–3.3, CP2 §§1–9, M3 §§7.2–7.6,
M3 receiver lift §§2–5). `pre` is the same-choice CP2 delivery, `rest` the
receiver continuation through the prime decode. -/
structure DeliveryWitness (G : (simulator code hcode hseed).State) (y : Position 2)
    (e : Direction 2) (t : TileType 2 (GluePort code.Label)) where
  pre : List (Position 3 × TileType 3 (GluePort String))
  side : Fin 4
  rest : List (Position 3 × TileType 3 (GluePort String))
  edge : (R5ServiceInstallLayout.incoming y side).1 = Position.translate e.step y
  head_vacant : G.1 (headSite code.tiles.length y side) = none
  head_cube : InCube code y (headSite code.tiles.length y side)
  stock : ∀ a ∈ (pre ++ [headEntry code.tiles.length y side]) ++ rest,
    a.2 ∈ DelayDepositRepairStock.starInventory.stock
  parent : ∀ i : Fin ((pre ++ [headEntry code.tiles.length y side]) ++ rest).length,
    R5StarFirstMissing.ParentAt (simulator code hcode hseed) G.1
      ((pre ++ [headEntry code.tiles.length y side]) ++ rest) i
  compatible : R5StarFirstMissing.Compatible G.1
    ((pre ++ [headEntry code.tiles.length y side]) ++ rest)
  consistent : SiteConsistent ((pre ++ [headEntry code.tiles.length y side]) ++ rest)
  pre_cube : ∀ a ∈ pre, InCube code (Position.translate e.step y) a.1 ∨ InCube code y a.1
  rest_cube : ∀ a ∈ rest, InCube code y a.1
  decodes : ∀ X : RawAssembly 3 (GluePort String), Configuration.IsSubconfiguration G.1 X →
    (∀ a ∈ (pre ++ [headEntry code.tiles.length y side]) ++ rest, X a.1 = some a.2) →
    (representation code hcode hseed).represented Paper.GridLayout.slice X y = some t

/-- OPEN, shared by `colored_one_step` (M3 §6) and M4 CaseNoHead (§2.1): at every
Adm₀ certificate, every undecoded `y` and every decoded face neighbour `y + e`
whose tile `u` binds the target tile `t` on `e`, the colored list exists. -/
def DeliveryScript (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (G : (simulator code hcode hseed).State) (alpha : (code.system hcode).State),
    LineageCertificate code hcode hseed G alpha →
    ∀ (y : Position 2) (e : Direction 2) (u t : TileType 2 (GluePort code.Label)),
      alpha.1 y = none → alpha.1 (Position.translate e.step y) = some u →
      t ∈ (code.system hcode).tileSet →
      0 < bondStrength (code.system hcode).glue.interactionLaw t u e →
      Nonempty (DeliveryWitness (hcode := hcode) G y e t)

/-! ## 3. The two projections -/

/-- M3: the whole list is a colored script. -/
theorem coloredScript_of_delivery (h : DeliveryScript code hcode hseed) :
    ColoredScript code hcode hseed := by
  intro G alpha cert y e u t hy hx ht hbond
  obtain ⟨w⟩ := h G alpha cert y e u t hy hx ht hbond
  refine ⟨(w.pre ++ [headEntry code.tiles.length y w.side]) ++ w.rest,w.stock,w.parent,
    w.compatible,w.consistent,?_,w.decodes⟩
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · rcases List.mem_append.mp ha with ha | ha
    · exact w.pre_cube a ha
    · rw [List.mem_singleton.mp ha]
      exact Or.inr w.head_cube
  · exact Or.inr (w.rest_cube a ha)

/-- M4 §2.1: the delivery prefix `pre ++ [HEAD]` is the script of D's
bond-carrying `DeliveryScriptLocal`. -/
theorem deliveryScriptLocal_of (h : DeliveryScript code hcode hseed) :
    DeliveryScriptLocal code hcode hseed := by
  intro st placements run raw ancestry _materials y hund _hnr _hnc _hns t ht e u hx hbond
    G alpha cert hext
  have hdec : alpha.1 = (representation code hcode hseed).represented Paper.GridLayout.slice st.1 :=
    hext.1
  obtain ⟨w⟩ := h G alpha cert y e u t (by rw [hdec]; exact hund) (by rw [hdec]; exact hx) ht hbond
  let script := w.pre ++ [headEntry code.tiles.length y w.side]
  have hmem : ∀ a ∈ script, a ∈ script ++ w.rest := fun a ha => List.mem_append_left _ ha
  refine ⟨script,w.side,w.edge,⟨w.pre,rfl⟩,w.head_vacant,
    fun a ha => w.stock a (hmem a ha),?_,fun a ha => w.compatible a (hmem a ha),?_⟩
  · intro i
    exact parentAt_prefix _ _ script w.rest i (w.parent _)
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact w.pre_cube a ha
    · rw [List.mem_singleton.mp ha]
      exact Or.inr w.head_cube

/-- The ledger field `colored_one_step` from the shared `DeliveryScript`. -/
theorem colored_one_step_of_delivery
    (hdelivery : ∀ (certificate : R5StarOutgoingSource.PaperStatic.Certificate),
      R5StarOutgoingSource.PaperStatic.Valid certificate →
      R5StarRawCbp.SourcePrefixCorrect → R5StarCbpInstalledContracts.InstalledHeaderFacts →
      R5StarStaticContracts.InstalledCbp.LiveKeyTables →
      R5StarStaticContracts.InstalledCbp.HeaderClosures →
      R5StarStaticContracts.InstalledCbp.ResidueAbsorption →
      R5StarLftCodebook.Codebook → R5TravelRouteOK.TrvCodebook →
      ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
        (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      DeliveryScript code hcode hseed) :
    ∀ (certificate : R5StarOutgoingSource.PaperStatic.Certificate),
      R5StarOutgoingSource.PaperStatic.Valid certificate →
      R5StarRawCbp.SourcePrefixCorrect → R5StarCbpInstalledContracts.InstalledHeaderFacts →
      R5StarStaticContracts.InstalledCbp.LiveKeyTables →
      R5StarStaticContracts.InstalledCbp.HeaderClosures →
      R5StarStaticContracts.InstalledCbp.ResidueAbsorption →
      R5StarLftCodebook.Codebook → R5TravelRouteOK.TrvCodebook →
      ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
        (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      RelativeExtension code hcode hseed →
      CertifiedSteps.HSE (LineageCertificate code hcode hseed) (@LineageEmb code hcode hseed) →
      CertifiedSteps.Step (LineageCertificate code hcode hseed) (@LineageEmb code hcode hseed) :=
  colored_one_step_field fun certificate valid hprefix hheader hkeys hclosures hresidue hlft htrv
    code hcode h1 hseed =>
      coloredScript_of_delivery
        (hdelivery certificate valid hprefix hheader hkeys hclosures hresidue hlft htrv
          code hcode h1 hseed)

#print axioms get_append_left
#print axioms parentAt_prefix
#print axioms headEntry
#print axioms DeliveryWitness
#print axioms DeliveryScript
#print axioms coloredScript_of_delivery
#print axioms deliveryScriptLocal_of
#print axioms colored_one_step_of_delivery

end
end Tile.Section4.Round3.R5StarDeliveryScript

-- Omit only this namespace from Lean 4.33 optional theorem-suggestion indexing.
-- The recommendation exporter exceeds default recursion; all proof terms stay checked.
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "R5StarDeliveryScript"
