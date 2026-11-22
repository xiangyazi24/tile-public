/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Native.GateFibre4
import Tile.Construction.Family.CodebookPremisesProved
import Tile.Construction.Select.StaticProved

set_option autoImplicit false

namespace Tile.Construction.Family.GateClosed

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

private def gateIndex (s : Fin 4) : Fin 4 :=
  Tile.Construction.Seed.MacroSeedLane.sideIdx ((2 : Fin 4) + s)

private def gateLabel (s : Fin 4) : String :=
  Tile.Construction.Frames.Frozen.label (Tile.Construction.Frames.FrozenBgateSides.totalFrame s 2)
    (Tile.Construction.Frames.FrozenBgate.bfLaunch
      (Tile.Construction.Frames.FrozenBgateSides.totalFrame s 2))

private def gateHeader (s : Fin 4) : PhysicalTile 3 String :=
  Tile.Construction.Native.SelectClassifier.renderSelect (gateIndex s) false
    ((Tile.Construction.Family.FamNativeSelected2.evenTable (gateIndex s)).base.data.luTile
      (Tile.Construction.Family.FamNativeSelected2.evenTable (gateIndex s)).selS)

/-! A. Side labels and the foreign-family census. -/

/-- The side-gate query has exactly the BF side digit of the intended SELECT. -/
private theorem gate_digit (s : Fin 4) :
    Tile.Construction.Labels.SelExhaustion.DigitBF (gateIndex s) (gateLabel s) := by
  refine ⟨":north[north17[base,lo[e,e:kH.sel,3]]]" ++
    Tile.Construction.Frames.Frozen.suffix (Tile.Construction.Frames.FrozenBgateSides.totalFrame s
        2), ?_⟩
  fin_cases s <;> decide +kernel

private theorem gate_bf (s : Fin 4) :
    Tile.Construction.Labels.BFNamespaceCensus.BFNs (gateLabel s) := by
  change Tile.Construction.Labels.SelExhaustion.BFNs (gateLabel s)
  exact (gate_digit s).BFNs

/-- A foreign H.sel port can only be on +z. A foreign H.out port
    is a different literal, even if its side digit and frame agree. -/
private theorem no_foreign_gate (s : Fin 4) :
    ¬ Tile.Construction.Labels.BFNamespaceCensus.ForeignBF Tile.Construction.Labels.CDprime.zm
        (gateLabel s) := by
  rintro ⟨d, frame, tail, htail, hlabel, hdir⟩
  simp only [Tile.Construction.Labels.BFNamespaceCensus.bfTails, List.mem_cons,
    List.not_mem_nil, or_false] at htail
  rcases htail with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (show Tile.Construction.Labels.CDprime.zm ≠ Tile.Checker.TreeStock.zp from by decide)
      (hdir (by decide))
  · exact (show Tile.Construction.Labels.CDprime.zm ≠ Tile.Checker.TreeStock.zp from by decide)
      (hdir (by decide))
  all_goals
    fin_cases s <;> fin_cases d <;> fin_cases frame <;>
      exact absurd hlabel (by decide +kernel)

/-- A proved BF namespace census excludes the gate query on -z. -/
private theorem empty_of_census (s : Fin 4) (F : Family String)
    (h : Tile.Construction.Labels.BFNamespaceCensus.BFCensus F) :
    F.fibre Tile.Construction.Labels.CDprime.zm (some (gateLabel s)) = ∅ := by
  apply Finset.filter_eq_empty_iff.mpr
  intro t ht he
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  exact no_foreign_gate s
    (h i Tile.Construction.Labels.CDprime.zm (gateLabel s) he (gate_bf s))

/-- Every non-CBP family is excluded, including the generated Q6E,
    RET and RET_SIDE families. The BF census performs the exhaustive
    case split over all 21 semantic family constructors. -/
theorem non_cbp_fibre_empty (s : Fin 4) (f : Tile.Construction.Labels.Inventory.Fam)
    (hf : ∀ k : Fin 4, f ≠ .cbp k) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family f).fibre
      Tile.Construction.Labels.CDprime.zm (some (gateLabel s)) = ∅ := by
  exact empty_of_census s _
    (Tile.Construction.Labels.BFNamespaceCensus.bf_census
      Tile.Construction.Family.CodebookPremisesProved.q6eCodebookBF
      Tile.Construction.Family.CodebookPremisesProved.retCodebookBF f hf)

/-- A CBP family with a different side digit is excluded by
    the proved CBP codebook namespace grammar. -/
theorem other_cbp_fibre_empty (s k : Fin 4) (hk : k ≠ gateIndex s) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.cbp k)).fibre
      Tile.Construction.Labels.CDprime.zm (some (gateLabel s)) = ∅ := by
  apply Finset.filter_eq_empty_iff.mpr
  intro t ht he
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  have hclass :=
    Tile.Construction.Labels.SelExhaustion.cbp_face_class
      Tile.Construction.Family.CodebookPremisesProved.cbpCodebookNamespaced
      k i Tile.Construction.Labels.CDprime.zm (gateLabel s) he
  rcases hclass with hd | hs
  · exact hk (Tile.Construction.Labels.SelExhaustion.DigitBF.inj hd (gate_digit s))
  · exact hs.not_BFNs (gate_digit s).BFNs

/-- Exhaustive hrest: all 100 non-owning semantic family entries
    have empty gate fibre, with no unproved codebook premise. -/
theorem other_family_fibre_empty (s : Fin 4) (f : Tile.Construction.Labels.Inventory.Fam)
    (hf : f ≠ .cbp (gateIndex s)) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family f).fibre
      Tile.Construction.Labels.CDprime.zm (some (gateLabel s)) = ∅ := by
  by_cases hcb : ∃ k : Fin 4, f = .cbp k
  · obtain ⟨k, rfl⟩ := hcb
    apply other_cbp_fibre_empty s k
    intro hk
    exact hf (congrArg Tile.Construction.Labels.Inventory.Fam.cbp hk)
  · exact non_cbp_fibre_empty s f (by
      intro k hk
      exact hcb ⟨k, hk⟩)

/-! B. Owning CBP family's exact LU, using the compiled native
    SELECT gateKinds classification rather than the old B2 machine. -/

private theorem even_wf (k : Fin 4) :
    (Tile.Construction.Family.Select.evenData k).WF := by
  -- Preserve the dependent table certificate before eliminating the finite index.
  have h := (Tile.Construction.Family.FamNativeSelected2.evenTable k).base.wf
  fin_cases k <;> exact h

private theorem source_header_mem (k : Fin 4) :
    (Tile.Construction.Family.FamNativeSelected2.evenTable k).base.data.luTile
      (Tile.Construction.Family.FamNativeSelected2.evenTable k).selS ∈
      (Tile.Construction.Family.Select.evenData k).stock := by
  have h := (Tile.Construction.Family.FamNativeSelected2.evenTable k).base.wf.luTile_mem
    (Tile.Construction.Family.FamNativeSelected2.evenTable k).selS.val
    (Tile.Construction.Family.FamNativeSelected2.evenTable k).selS.isLt
  fin_cases k <;> exact h

/-- The four INSTALLED even SELECT tables use source state 3,
    not the unrelated legacy B2 state 305. -/
theorem four_source_launch_faces (k : Fin 4) :
    ((Tile.Construction.Family.FamNativeSelected2.evenTable k).base.data.luTile
      (Tile.Construction.Family.FamNativeSelected2.evenTable k).selS)
      Tile.Construction.Select.Select.zm = some (5, [3]) := by
  fin_cases k <;> rfl

/-- Only the local first slot is inspected here, no generated rows. -/
private theorem first_slot (d : Fin 4) (bb bp : Bool) :
    ((Tile.Construction.Select.Confine.ED d).slots bb bp)[0]? =
      some (Tile.Construction.Select.Select.pos (-1) 1 1,
        (Tile.Construction.Select.Confine.ED d).luKind,
            Tile.Construction.Select.Select.Mode.plain) := by
  fin_cases d <;> cases bb <;> cases bp <;> rfl

private theorem render_header_face (k : Fin 4) :
    Tile.Construction.Native.SelectClassifier.renderSelect k false
      ((Tile.Construction.Family.FamNativeSelected2.evenTable k).base.data.luTile
        (Tile.Construction.Family.FamNativeSelected2.evenTable k).selS)
        Tile.Construction.Labels.CDprime.zm =
      some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          k)
        (Tile.Construction.Family.SelectSpelling.spell k (false, (5, [3])))) := by
  unfold Tile.Construction.Native.SelectClassifier.renderSelect
  rw [Tile.Construction.Frames.Frozen.tile_apply]
  have hz :
      (FrameAction.dirPerm
        (Tile.Construction.Native.QT.rhoPow (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
            k).val)).symm
        Tile.Construction.Labels.CDprime.zm = Tile.Construction.Select.Select.zm := by
    fin_cases k <;> rfl
  rw [hz, GlueLift.liftTile_apply, four_source_launch_faces k]
  rfl

/-- The actual side gate and the SELECT confinement query agree. -/
private theorem label_eq_selPort (s : Fin 4) :
    gateLabel s = Tile.Construction.Select.Confine.selPortE ((2 : Fin 4) + s) := by
  fin_cases s <;> decide +kernel

private theorem header_face (s : Fin 4) :
    gateHeader s Tile.Construction.Labels.CDprime.zm = some (gateLabel s) := by
  unfold gateHeader
  rw [render_header_face (gateIndex s)]
  -- The imported equality uses the expanded sideIdx; align that
  -- notation with the local gateIndex without a brittle rewrite.
  have hspell :
      Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          (gateIndex s))
        (Tile.Construction.Family.SelectSpelling.spell (gateIndex s) (false, (5, [3]))) =
      Tile.Construction.Select.Confine.selPortE ((2 : Fin 4) + s) := by
    simpa only [gateIndex] using
      (Tile.Construction.Select.StaticProved.selPortE_eq ((2 : Fin 4) + s)).symm
  exact congrArg some (hspell.trans (label_eq_selPort s).symm)

private theorem header_cbp_stock (s : Fin 4) :
    gateHeader s ∈ (Tile.Construction.Family.Select.physicalFamily (gateIndex s)).stock := by
  have h := Tile.Construction.Labels.SelExhaustion.render_mem
    (gateIndex s) (Tile.Construction.Family.Select.evenData (gateIndex s))
    (Tile.Construction.Family.Select.oddData (gateIndex s))
    (Tile.Construction.Family.Select.cbp_data (gateIndex s))
    ((Tile.Construction.Family.FamNativeSelected2.evenTable (gateIndex s)).base.data.luTile
      (Tile.Construction.Family.FamNativeSelected2.evenTable (gateIndex s)).selS)
    (source_header_mem (gateIndex s))
  exact h

private theorem header_inventory_stock (s : Fin 4) :
    gateHeader s ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock := by
  apply Tile.Construction.Family.Inventory.mem_stock.mpr
  refine ⟨.cbp (gateIndex s), ?_⟩
  change gateHeader s ∈ (Tile.Construction.Family.Select.physicalFamily (gateIndex s)).stock
  exact header_cbp_stock s

/-- A tile of this CBP family with a matching gate face must be
    its unique even LU. The imported gateKinds lemma itself
    rules out odd stations and keyed-return tiles. -/
private theorem header_unique_in_cbp (s : Fin 4)
    (t : PhysicalTile 3 String)
    (hstock : t ∈ (Tile.Construction.Family.Select.physicalFamily (gateIndex s)).stock)
    (hface : t Tile.Construction.Labels.CDprime.zm = some (gateLabel s)) :
    t = gateHeader s := by
  let d : Fin 4 := (2 : Fin 4) + s
  have ht : t ∈ Tile.Construction.Select.Confine.Fam d := hstock
  have hf : t Tile.Construction.Labels.CDprime.zm =
      some (Tile.Construction.Select.Confine.selPortE d) := by
    rw [label_eq_selPort s] at hface
    exact hface
  obtain ⟨bb, bp, y, r, hy, _hr, _hbb, _hbp, hstate, htile⟩ :=
    Tile.Construction.Select.StaticProved.gateKinds d t ht Tile.Construction.Labels.CDprime.zm hf
  have hyval : y = (Tile.Construction.Select.Select.pos (-1) 1 1,
      (Tile.Construction.Select.Confine.ED d).luKind, Tile.Construction.Select.Select.Mode.plain) :=
    Option.some.inj (hy.symm.trans (first_slot d bb bp))
  have hfirst : t = Tile.Construction.Native.SelectClassifier.renderSelect (gateIndex s) false
      ((Tile.Construction.Select.Confine.ED d).tile (Tile.Construction.Select.Confine.ED d).luKind
          r) := by
    change t = Tile.Construction.Native.SelectClassifier.renderSelect (gateIndex s) false
      ((Tile.Construction.Select.Confine.ED d).tile y.2.1 r) at htile
    rw [hyval] at htile
    exact htile
  have hLU :
      (Tile.Construction.Select.Confine.ED d).tile (Tile.Construction.Select.Confine.ED d).luKind
          r =
        (Tile.Construction.Select.Confine.ED d).luTile r.s :=
    (even_wf (gateIndex s)).tile_lu r
  have hsecond : t = Tile.Construction.Native.SelectClassifier.renderSelect (gateIndex s) false
      ((Tile.Construction.Select.Confine.ED d).luTile 3) := by
    rw [hLU, hstate] at hfirst
    exact hfirst
  have htarget :
      Tile.Construction.Native.SelectClassifier.renderSelect (gateIndex s) false
        ((Tile.Construction.Select.Confine.ED d).luTile 3) = gateHeader s := by
    fin_cases s <;> rfl
  exact hsecond.trans htarget

/-- The owning CBP fibre is exactly the singleton, with no extra
    source-table, stock-wide, or physical-model assumption. -/
theorem owning_cbp_fibre (s : Fin 4) :
    (Tile.Construction.Family.Select.physicalFamily (gateIndex s)).fibre
      Tile.Construction.Labels.CDprime.zm (some (gateLabel s)) = {gateHeader s} := by
  apply Finset.ext
  intro t
  constructor
  · intro ht
    obtain ⟨hstock, hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    exact Finset.mem_singleton.mpr
      (header_unique_in_cbp s t hstock hface)
  · intro ht
    have heq : t = gateHeader s := Finset.mem_singleton.mp ht
    subst t
    exact Tile.Construction.Family.Family.mem_fibre.mpr ⟨header_cbp_stock s, header_face s⟩

/-! C. Assemble all four original full-inventory gate clauses. -/

/-- The original gate singleton equation, every one of the four
    installed sides, from explicit owning and nonowning families. -/
theorem gateLaunchSide_all (s : Fin 4) :
    Tile.Construction.Native.GateFibre4.GateLaunchSide s := by
  unfold Tile.Construction.Native.GateFibre4.GateLaunchSide
  change Tile.Construction.Labels.Inventory.r5Inventory.fibre Tile.Construction.Labels.CDprime.zm
    (some (gateLabel s)) = {gateHeader s}
  apply Finset.ext
  intro t
  constructor
  · intro ht
    obtain ⟨hstock, hface⟩ := Tile.Construction.Family.Inventory.mem_fibre.mp ht
    obtain ⟨f, hf⟩ := Tile.Construction.Family.Inventory.mem_stock.mp hstock
    have hmem : t ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family f).fibre
        Tile.Construction.Labels.CDprime.zm (some (gateLabel s)) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨hf, hface⟩
    by_cases hown : f = .cbp (gateIndex s)
    · subst f
      change t ∈ (Tile.Construction.Family.Select.physicalFamily (gateIndex s)).fibre
        Tile.Construction.Labels.CDprime.zm (some (gateLabel s)) at hmem
      rw [owning_cbp_fibre s] at hmem
      exact hmem
    · rw [other_family_fibre_empty s f hown] at hmem
      exact (Finset.notMem_empty t hmem).elim
  · intro ht
    have heq : t = gateHeader s := Finset.mem_singleton.mp ht
    subst t
    exact Tile.Construction.Family.Inventory.mem_fibre.mpr ⟨header_inventory_stock s, header_face s⟩

/-- The P5 seam repair preserves each of these four launch fibres. -/
theorem repaired_gate_fibre (s : Fin 4) :
    Tile.Construction.Platform.TileNumbering.installedInventory.fibre
        Tile.Construction.Labels.CDprime.zm
      (some (gateLabel s)) = {gateHeader s} := by
  calc
    _ = Tile.Construction.Labels.Inventory.r5Inventory.fibre Tile.Construction.Labels.CDprime.zm
          (some (gateLabel s)) :=
      Tile.Construction.Return.CdResidue.launch_fibre_repair_eq 2 s
    _ = {gateHeader s} := gateLaunchSide_all s

#print axioms four_source_launch_faces
#print axioms non_cbp_fibre_empty
#print axioms other_cbp_fibre_empty
#print axioms other_family_fibre_empty
#print axioms owning_cbp_fibre
#print axioms gateLaunchSide_all
#print axioms repaired_gate_fibre

end Tile.Construction.Family.GateClosed
