/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5GateFibre4
import Tile.Section4.Round3.R5CodebookPremisesProved
import Tile.Section4.Round3.R5SelectStaticProved

set_option autoImplicit false

namespace Tile.Section4.Round3.GateClosed

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4

attribute [local irreducible] Inventory.stock

private def gateIndex (s : Fin 4) : Fin 4 :=
  MacroSeedR5Lane.sideIdx ((2 : Fin 4) + s)

private def gateLabel (s : Fin 4) : String :=
  FrozenFrames.label (FrozenBgateSideFrames.totalFrame s 2)
    (FrozenBgateFrames.bfLaunch
      (FrozenBgateSideFrames.totalFrame s 2))

private def gateHeader (s : Fin 4) : PhysicalTile 3 String :=
  R5NativeSelectClassifier.renderSelect (gateIndex s) false
    ((R5FamNativeSelected2.evenTable (gateIndex s)).base.data.luTile
      (R5FamNativeSelected2.evenTable (gateIndex s)).selS)

/-! A. Side labels and the foreign-family census. -/

/-- The side-gate query has exactly the BF side digit of the intended SELECT. -/
private theorem gate_digit (s : Fin 4) :
    R5SelExhaustion.DigitBF (gateIndex s) (gateLabel s) := by
  refine ⟨":north[north17[base,lo[e,e:kH.sel,3]]]" ++
    FrozenFrames.suffix (FrozenBgateSideFrames.totalFrame s 2), ?_⟩
  fin_cases s <;> decide +kernel

private theorem gate_bf (s : Fin 4) :
    R5BFNamespaceCensus.BFNs (gateLabel s) := by
  change R5SelExhaustion.BFNs (gateLabel s)
  exact (gate_digit s).BFNs

/-- A foreign H.sel port can only be on +z. A foreign H.out port
    is a different literal, even if its side digit and frame agree. -/
private theorem no_foreign_gate (s : Fin 4) :
    ¬ R5BFNamespaceCensus.ForeignBF CDprimeStructural.zm (gateLabel s) := by
  rintro ⟨d, frame, tail, htail, hlabel, hdir⟩
  simp only [R5BFNamespaceCensus.bfTails, List.mem_cons,
    List.not_mem_nil, or_false] at htail
  rcases htail with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (show CDprimeStructural.zm ≠ Tile.Checker.TreeStock.zp from by decide)
      (hdir (by decide))
  · exact (show CDprimeStructural.zm ≠ Tile.Checker.TreeStock.zp from by decide)
      (hdir (by decide))
  all_goals
    fin_cases s <;> fin_cases d <;> fin_cases frame <;>
      exact absurd hlabel (by decide +kernel)

/-- A proved BF namespace census excludes the gate query on -z. -/
private theorem empty_of_census (s : Fin 4) (F : Family String)
    (h : R5BFNamespaceCensus.BFCensus F) :
    F.fibre CDprimeStructural.zm (some (gateLabel s)) = ∅ := by
  apply Finset.filter_eq_empty_iff.mpr
  intro t ht he
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  exact no_foreign_gate s
    (h i CDprimeStructural.zm (gateLabel s) he (gate_bf s))

/-- Every non-CBP family is excluded, including the generated Q6E,
    RET and RET_SIDE families. The BF census performs the exhaustive
    case split over all 21 semantic family constructors. -/
theorem non_cbp_fibre_empty (s : Fin 4) (f : R5Inventory.Fam)
    (hf : ∀ k : Fin 4, f ≠ .cbp k) :
    (R5Inventory.r5Inventory.family f).fibre
      CDprimeStructural.zm (some (gateLabel s)) = ∅ := by
  exact empty_of_census s _
    (R5BFNamespaceCensus.bf_census
      R5CodebookPremisesProved.q6eCodebookBF
      R5CodebookPremisesProved.retCodebookBF f hf)

/-- A CBP family with a different side digit is excluded by
    the proved CBP codebook namespace grammar. -/
theorem other_cbp_fibre_empty (s k : Fin 4) (hk : k ≠ gateIndex s) :
    (R5Inventory.r5Inventory.family (.cbp k)).fibre
      CDprimeStructural.zm (some (gateLabel s)) = ∅ := by
  apply Finset.filter_eq_empty_iff.mpr
  intro t ht he
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  have hclass :=
    R5SelExhaustion.cbp_face_class
      R5CodebookPremisesProved.cbpCodebookNamespaced
      k i CDprimeStructural.zm (gateLabel s) he
  rcases hclass with hd | hs
  · exact hk (R5SelExhaustion.DigitBF.inj hd (gate_digit s))
  · exact hs.not_BFNs (gate_digit s).BFNs

/-- Exhaustive hrest: all 100 non-owning semantic family entries
    have empty gate fibre, with no unproved codebook premise. -/
theorem other_family_fibre_empty (s : Fin 4) (f : R5Inventory.Fam)
    (hf : f ≠ .cbp (gateIndex s)) :
    (R5Inventory.r5Inventory.family f).fibre
      CDprimeStructural.zm (some (gateLabel s)) = ∅ := by
  by_cases hcb : ∃ k : Fin 4, f = .cbp k
  · obtain ⟨k, rfl⟩ := hcb
    apply other_cbp_fibre_empty s k
    intro hk
    exact hf (congrArg R5Inventory.Fam.cbp hk)
  · exact non_cbp_fibre_empty s f (by
      intro k hk
      exact hcb ⟨k, hk⟩)

/-! B. Owning CBP family's exact LU, using the compiled native
    SELECT gateKinds classification rather than the old B2 machine. -/

private theorem even_wf (k : Fin 4) :
    (FamilySelect.evenData k).WF := by
  -- Preserve the dependent table certificate before eliminating the finite index.
  have h := (R5FamNativeSelected2.evenTable k).base.wf
  fin_cases k <;> exact h

private theorem source_header_mem (k : Fin 4) :
    (R5FamNativeSelected2.evenTable k).base.data.luTile
      (R5FamNativeSelected2.evenTable k).selS ∈
      (FamilySelect.evenData k).stock := by
  have h := (R5FamNativeSelected2.evenTable k).base.wf.luTile_mem
    (R5FamNativeSelected2.evenTable k).selS.val
    (R5FamNativeSelected2.evenTable k).selS.isLt
  fin_cases k <;> exact h

/-- The four INSTALLED even SELECT tables use source state 3,
    not the unrelated legacy B2 state 305. -/
theorem four_source_launch_faces (k : Fin 4) :
    ((R5FamNativeSelected2.evenTable k).base.data.luTile
      (R5FamNativeSelected2.evenTable k).selS)
      PassDriverSelect.zm = some (5, [3]) := by
  fin_cases k <;> rfl

/-- Only the local first slot is inspected here, no generated rows. -/
private theorem first_slot (d : Fin 4) (bb bp : Bool) :
    ((R5SelectConfine.ED d).slots bb bp)[0]? =
      some (PassDriverSelect.pos (-1) 1 1,
        (R5SelectConfine.ED d).luKind, PassDriverSelect.Mode.plain) := by
  fin_cases d <;> cases bb <;> cases bp <;> rfl

private theorem render_header_face (k : Fin 4) :
    R5NativeSelectClassifier.renderSelect k false
      ((R5FamNativeSelected2.evenTable k).base.data.luTile
        (R5FamNativeSelected2.evenTable k).selS)
        CDprimeStructural.zm =
      some (FrozenFrames.label (CBPElbow.cbpFrameIndex k)
        (FamilySelectSpelling.spell k (false, (5, [3])))) := by
  unfold R5NativeSelectClassifier.renderSelect
  rw [FrozenFrames.tile_apply]
  have hz :
      (FrameAction.dirPerm
        (QT.rhoPow (CBPElbow.cbpFrameIndex k).val)).symm
        CDprimeStructural.zm = PassDriverSelect.zm := by
    fin_cases k <;> rfl
  rw [hz, GlueLift.liftTile_apply, four_source_launch_faces k]
  rfl

/-- The actual side gate and the SELECT confinement query agree. -/
private theorem label_eq_selPort (s : Fin 4) :
    gateLabel s = R5SelectConfine.selPortE ((2 : Fin 4) + s) := by
  fin_cases s <;> decide +kernel

private theorem header_face (s : Fin 4) :
    gateHeader s CDprimeStructural.zm = some (gateLabel s) := by
  unfold gateHeader
  rw [render_header_face (gateIndex s)]
  -- The imported equality uses the expanded sideIdx; align that
  -- notation with the local gateIndex without a brittle rewrite.
  have hspell :
      FrozenFrames.label (CBPElbow.cbpFrameIndex (gateIndex s))
        (FamilySelectSpelling.spell (gateIndex s) (false, (5, [3]))) =
      R5SelectConfine.selPortE ((2 : Fin 4) + s) := by
    simpa only [gateIndex] using
      (R5SelectStaticProved.selPortE_eq ((2 : Fin 4) + s)).symm
  exact congrArg some (hspell.trans (label_eq_selPort s).symm)

private theorem header_cbp_stock (s : Fin 4) :
    gateHeader s ∈ (FamilySelect.physicalFamily (gateIndex s)).stock := by
  have h := R5SelExhaustion.render_mem
    (gateIndex s) (FamilySelect.evenData (gateIndex s))
    (FamilySelect.oddData (gateIndex s))
    (FamilySelect.cbp_data (gateIndex s))
    ((R5FamNativeSelected2.evenTable (gateIndex s)).base.data.luTile
      (R5FamNativeSelected2.evenTable (gateIndex s)).selS)
    (source_header_mem (gateIndex s))
  exact h

private theorem header_inventory_stock (s : Fin 4) :
    gateHeader s ∈ R5Inventory.r5Inventory.stock := by
  apply Inventory.mem_stock.mpr
  refine ⟨.cbp (gateIndex s), ?_⟩
  change gateHeader s ∈ (FamilySelect.physicalFamily (gateIndex s)).stock
  exact header_cbp_stock s

/-- A tile of this CBP family with a matching gate face must be
    its unique even LU. The imported gateKinds lemma itself
    rules out odd stations and keyed-return tiles. -/
private theorem header_unique_in_cbp (s : Fin 4)
    (t : PhysicalTile 3 String)
    (hstock : t ∈ (FamilySelect.physicalFamily (gateIndex s)).stock)
    (hface : t CDprimeStructural.zm = some (gateLabel s)) :
    t = gateHeader s := by
  let d : Fin 4 := (2 : Fin 4) + s
  have ht : t ∈ R5SelectConfine.Fam d := hstock
  have hf : t CDprimeStructural.zm =
      some (R5SelectConfine.selPortE d) := by
    rw [label_eq_selPort s] at hface
    exact hface
  obtain ⟨bb, bp, y, r, hy, _hr, _hbb, _hbp, hstate, htile⟩ :=
    R5SelectStaticProved.gateKinds d t ht CDprimeStructural.zm hf
  have hyval : y = (PassDriverSelect.pos (-1) 1 1,
      (R5SelectConfine.ED d).luKind, PassDriverSelect.Mode.plain) :=
    Option.some.inj (hy.symm.trans (first_slot d bb bp))
  have hfirst : t = R5NativeSelectClassifier.renderSelect (gateIndex s) false
      ((R5SelectConfine.ED d).tile (R5SelectConfine.ED d).luKind r) := by
    change t = R5NativeSelectClassifier.renderSelect (gateIndex s) false
      ((R5SelectConfine.ED d).tile y.2.1 r) at htile
    rw [hyval] at htile
    exact htile
  have hLU :
      (R5SelectConfine.ED d).tile (R5SelectConfine.ED d).luKind r =
        (R5SelectConfine.ED d).luTile r.s :=
    (even_wf (gateIndex s)).tile_lu r
  have hsecond : t = R5NativeSelectClassifier.renderSelect (gateIndex s) false
      ((R5SelectConfine.ED d).luTile 3) := by
    rw [hLU, hstate] at hfirst
    exact hfirst
  have htarget :
      R5NativeSelectClassifier.renderSelect (gateIndex s) false
        ((R5SelectConfine.ED d).luTile 3) = gateHeader s := by
    fin_cases s <;> rfl
  exact hsecond.trans htarget

/-- The owning CBP fibre is exactly the singleton, with no extra
    source-table, stock-wide, or physical-model assumption. -/
theorem owning_cbp_fibre (s : Fin 4) :
    (FamilySelect.physicalFamily (gateIndex s)).fibre
      CDprimeStructural.zm (some (gateLabel s)) = {gateHeader s} := by
  apply Finset.ext
  intro t
  constructor
  · intro ht
    obtain ⟨hstock, hface⟩ := Family.mem_fibre.mp ht
    exact Finset.mem_singleton.mpr
      (header_unique_in_cbp s t hstock hface)
  · intro ht
    have heq : t = gateHeader s := Finset.mem_singleton.mp ht
    subst t
    exact Family.mem_fibre.mpr ⟨header_cbp_stock s, header_face s⟩

/-! C. Assemble all four original full-inventory gate clauses. -/

/-- The original gate singleton equation, every one of the four
    installed sides, from explicit owning and nonowning families. -/
theorem gateLaunchSide_all (s : Fin 4) :
    R5GateFibre4.GateLaunchSide s := by
  unfold R5GateFibre4.GateLaunchSide
  change R5Inventory.r5Inventory.fibre CDprimeStructural.zm
    (some (gateLabel s)) = {gateHeader s}
  apply Finset.ext
  intro t
  constructor
  · intro ht
    obtain ⟨hstock, hface⟩ := Inventory.mem_fibre.mp ht
    obtain ⟨f, hf⟩ := Inventory.mem_stock.mp hstock
    have hmem : t ∈ (R5Inventory.r5Inventory.family f).fibre
        CDprimeStructural.zm (some (gateLabel s)) :=
      Family.mem_fibre.mpr ⟨hf, hface⟩
    by_cases hown : f = .cbp (gateIndex s)
    · subst f
      change t ∈ (FamilySelect.physicalFamily (gateIndex s)).fibre
        CDprimeStructural.zm (some (gateLabel s)) at hmem
      rw [owning_cbp_fibre s] at hmem
      exact hmem
    · rw [other_family_fibre_empty s f hown] at hmem
      exact (Finset.notMem_empty t hmem).elim
  · intro ht
    have heq : t = gateHeader s := Finset.mem_singleton.mp ht
    subst t
    exact Inventory.mem_fibre.mpr ⟨header_inventory_stock s, header_face s⟩

/-- Named original clause for each gate side. -/
theorem gate_side0 : R5GateFibre4.GateLaunchSide 0 :=
  gateLaunchSide_all 0
theorem gate_side1 : R5GateFibre4.GateLaunchSide 1 :=
  gateLaunchSide_all 1
theorem gate_side2 : R5GateFibre4.GateLaunchSide 2 :=
  gateLaunchSide_all 2
theorem gate_side3 : R5GateFibre4.GateLaunchSide 3 :=
  gateLaunchSide_all 3

/-- The P5 seam repair preserves each of these four launch fibres. -/
theorem repaired_gate_fibre (s : Fin 4) :
    R5Platform.installedInventory.fibre CDprimeStructural.zm
      (some (gateLabel s)) = {gateHeader s} := by
  calc
    _ = R5Inventory.r5Inventory.fibre CDprimeStructural.zm
          (some (gateLabel s)) :=
      R5CdResidue.launch_fibre_repair_eq 2 s
    _ = {gateHeader s} := gateLaunchSide_all s

#print axioms four_source_launch_faces
#print axioms non_cbp_fibre_empty
#print axioms other_cbp_fibre_empty
#print axioms other_family_fibre_empty
#print axioms owning_cbp_fibre
#print axioms gateLaunchSide_all
#print axioms gate_side0
#print axioms gate_side1
#print axioms gate_side2
#print axioms gate_side3
#print axioms repaired_gate_fibre

end Tile.Section4.Round3.GateClosed
