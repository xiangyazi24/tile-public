/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.FrameZero.ApexSeamCatalogProduction
public import Tile.Construction.Family.F0DelayTagged
public import Tile.Construction.Passes.Delay.SpellingFields

@[expose] public section


/-! The post-render fresh namespace of paper §2.17. The old maximum is a
symbolic finite maximum over both complete physical stocks. No catalog
enumeration or numeric bound participates in the encoding or its proofs. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.DepositRepairLabels
open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.SpellingFields

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- Both catalogs, with all installed outer frames already rendered. -/
def oldStock : Finset (PhysicalTile 3 String) :=
  Tile.Construction.Labels.Inventory.r5Inventory.stock ∪
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock

/-- Blank ports contribute the empty String, hence only length zero. -/
def oldStrings : Finset String :=
  oldStock.biUnion fun t => Finset.univ.image fun e : Direction 3 => (t e).getD ""

/-- Zero is explicitly included even if a catalog has no face labels. -/
def oldLengths : Finset Nat := insert 0 (oldStrings.image String.length)

/-- The fixed old-stock maximum remains opaque throughout the new proofs. -/
def M : Nat := oldLengths.sup id

attribute [local irreducible] oldStock oldStrings oldLengths M

theorem old_face_mem (t : PhysicalTile 3 String) (ht : t ∈ oldStock)
    (e : Direction 3) (g : String) (hg : t e = some g) : g ∈ oldStrings := by
  rw [oldStrings]
  apply Finset.mem_biUnion.mpr
  refine ⟨t,ht,Finset.mem_image.mpr ⟨e,Finset.mem_univ _,?_⟩⟩
  simp [hg]

theorem old_length_le (g : String) (hg : g ∈ oldStrings) : g.length ≤ M := by
  rw [M]
  apply Finset.le_sup (f := id)
  rw [oldLengths]
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨g,hg,rfl⟩)

/-- All fields retained by a fresh internal edge, independent of a runtime
word length. The deposit family will restrict these fields to valid keys. -/
structure Fields where
  mode : Mode
  parity : Parity
  phase : Nat
  bit : Bool
  first : Bool
  final : Bool
  edgeIndex : Nat
  deriving DecidableEq

def modeCode : Mode → String | .D => "D" | .T => "T"
def parityCode : Parity → String | .even => "e" | .odd => "o"

/-- Right association exposes the paper's delimiter-separated fields. -/
def fields (a : Fields) : String :=
  modeCode a.mode ++ "|" ++ (parityCode a.parity ++ "|" ++
    (toString a.phase ++ "|" ++ (bitName a.bit ++ "|" ++
      (bitName a.first ++ "|" ++ (bitName a.final ++ "|" ++ toString a.edgeIndex)))))

def bangs : String := String.ofList (List.replicate (M+1) '!')

/-- Exactly the specified base spelling, with no pre-existing frame tag. -/
def freshBase (a : Fields) : String := bangs ++ "DLYFIX|" ++ fields a

/-- Physical framing begins at normalized tag zero. -/
def freshRendered (a : Fields) (j : Fin 4) : String :=
  Tile.Construction.Family.F0DelayTagged.render (freshBase a,j)

theorem modeCode_injective : Function.Injective modeCode := by
  intro a b h; cases a <;> cases b <;> simp_all [modeCode]

theorem parityCode_injective : Function.Injective parityCode := by
  intro a b h; cases a <;> cases b <;> simp_all [parityCode]

theorem bitName_injective : Function.Injective bitName := by
  intro a b h; cases a <;> cases b <;> simp_all [bitName]

theorem modeCode_no (μ : Mode) (c : Char) (hD : c ≠ 'D') (hT : c ≠ 'T') :
    c ∉ (modeCode μ).toList := by cases μ <;> simp [modeCode,hD,hT]

theorem parityCode_no (p : Parity) (c : Char) (he : c ≠ 'e') (ho : c ≠ 'o') :
    c ∉ (parityCode p).toList := by cases p <;> simp [parityCode,he,ho]

theorem bitName_no (b : Bool) (c : Char) (h0 : c ≠ '0') (h1 : c ≠ '1') :
    c ∉ (bitName b).toList := by cases b <;> simp [bitName,h0,h1]

theorem fields_injective : Function.Injective fields := by
  intro a b h
  have hm0 (μ : Mode) : '|' ∉ (modeCode μ).toList := modeCode_no μ _ (by decide) (by decide)
  have hp0 (p : Parity) : '|' ∉ (parityCode p).toList := parityCode_no p _ (by decide) (by decide)
  have hb0 (x : Bool) : '|' ∉ (bitName x).toList := bitName_no x _ (by decide) (by decide)
  unfold fields at h
  obtain ⟨hm,h⟩ := string_separator_inj '|' _ _ _ _ (hm0 _) (hm0 _) h
  obtain ⟨hp,h⟩ := string_separator_inj '|' _ _ _ _ (hp0 _) (hp0 _) h
  obtain ⟨hph,h⟩ := nat_field_inj '|' (by decide) _ _ _ _ h
  obtain ⟨hb,h⟩ := string_separator_inj '|' _ _ _ _ (hb0 _) (hb0 _) h
  obtain ⟨hf,h⟩ := string_separator_inj '|' _ _ _ _ (hb0 _) (hb0 _) h
  obtain ⟨hz,hi⟩ := string_separator_inj '|' _ _ _ _ (hb0 _) (hb0 _) h
  have hm := modeCode_injective hm
  have hp := parityCode_injective hp
  have hb := bitName_injective hb
  have hf := bitName_injective hf
  have hz := bitName_injective hz
  have hi := Nat.repr_injective hi
  cases a; cases b; simp_all

theorem freshBase_injective : Function.Injective freshBase := by
  intro a b h
  apply fields_injective
  exact (String.append_right_inj (bangs ++ "DLYFIX|")).mp h

theorem freshBase_no_at (a : Fields) : '@' ∉ (freshBase a).toList := by
  have hm := modeCode_no a.mode '@' (by decide) (by decide)
  have hp := parityCode_no a.parity '@' (by decide) (by decide)
  have hb (b : Bool) := bitName_no b '@' (by decide) (by decide)
  have hn (n : Nat) := nat_separator_absent n '@' (by decide)
  simp [freshBase,bangs,fields,String.toList_append,String.toList_ofList,
    List.mem_replicate,hm,hp,hb]
  exact ⟨by simpa using hn a.phase, by simpa using hn a.edgeIndex⟩

theorem freshBase_length (a : Fields) : M+1 ≤ (freshBase a).length := by
  simp only [freshBase,bangs,String.length_append,String.length_ofList,List.length_replicate]
  omega

theorem freshRendered_length (a : Fields) (j : Fin 4) :
    M+1 ≤ (freshRendered a j).length := by
  have h := freshBase_length a
  unfold freshRendered Tile.Construction.Family.F0DelayTagged.render
  split_ifs <;> simp only [String.length_append] <;> omega

/-- Freshness holds against every face label after all old renderers. -/
theorem freshRendered_ne_old (a : Fields) (j : Fin 4) (g : String)
    (hg : g ∈ oldStrings) : freshRendered a j ≠ g := by
  intro he
  have hnew := freshRendered_length a j
  have hold := old_length_le g hg
  rw [he] at hnew
  omega

theorem freshRendered_ne_old_face (a : Fields) (j : Fin 4)
    (t : PhysicalTile 3 String) (ht : t ∈ oldStock) (e : Direction 3)
    (g : String) (hg : t e = some g) : freshRendered a j ≠ g :=
  freshRendered_ne_old a j g (old_face_mem t ht e g hg)

/-- The first at-sign determines the normalized outer frame before any
tuple fields are parsed. This proof permits arbitrary decimal edge indices. -/
theorem render_no_at_injective (a b : String) (j k : Fin 4)
    (ha : '@' ∉ a.toList) (hb : '@' ∉ b.toList)
    (h : Tile.Construction.Family.F0DelayTagged.render (a,j) =
        Tile.Construction.Family.F0DelayTagged.render (b,k)) :
    a = b ∧ j = k := by
  by_cases hj : j.val = 0
  · by_cases hk : k.val = 0
    · refine ⟨by simpa [Tile.Construction.Family.F0DelayTagged.render,hj,hk] using h,
        Fin.ext (by omega)⟩
    · have he : a = b ++ "@F" ++ toString k.val := by
        simpa [Tile.Construction.Family.F0DelayTagged.render,hj,hk] using h
      exfalso
      apply ha
      rw [he]
      simp [String.toList_append]
  · by_cases hk : k.val = 0
    · have he : a ++ "@F" ++ toString j.val = b := by
        simpa [Tile.Construction.Family.F0DelayTagged.render,hj,hk] using h
      exfalso
      apply hb
      rw [← he]
      simp [String.toList_append]
    · have hlit : "@F" = String.singleton '@' ++ "F" := by decide
      have he0 : a ++ "@F" ++ toString j.val = b ++ "@F" ++ toString k.val := by
        simpa only [Tile.Construction.Family.F0DelayTagged.render,if_neg hj,if_neg hk] using h
      rw [hlit] at he0
      have he : a ++ String.singleton '@' ++ ("F" ++ toString j.val) =
          b ++ String.singleton '@' ++ ("F" ++ toString k.val) := by
        simpa only [String.append_assoc] using he0
      obtain ⟨hab,hjk⟩ := string_separator_inj '@' _ _ _ _ ha hb he
      refine ⟨hab,Fin.ext ?_⟩
      exact Nat.repr_injective ((String.append_right_inj "F").mp hjk)

/-- Equality of physical fresh labels reflects the complete tuple and frame. -/
theorem freshRendered_injective (a b : Fields) (j k : Fin 4)
    (h : freshRendered a j = freshRendered b k) : a = b ∧ j = k := by
  obtain ⟨hab,hjk⟩ := render_no_at_injective _ _ j k
    (freshBase_no_at a) (freshBase_no_at b) h
  exact ⟨freshBase_injective hab,hjk⟩

/-- Boundary labels use the installed normalized DELAY spelling. In
particular a source gate's tag is one before outer-frame addition. -/
def boundaryRendered (g : Tile.Construction.Passes.Delay.Core.Label) (j : Fin 4) : String :=
  Tile.Construction.Family.F0DelayTagged.render
    ((Tile.Construction.Family.FrameAction.standard String).rotLabel j
        (Tile.Construction.Family.F0DelayTagged.taggedSpell g))

theorem boundary_gate (μ : Mode) (p : Parity) (j : Fin 4) :
    boundaryRendered (.gate μ p) j =
      Tile.Construction.Family.F0DelayTagged.render (Tile.Construction.Family.F0DelayTagged.gateBase
          μ p, (1 : Fin 4)+j) := rfl

#check @freshRendered_ne_old_face
#check @freshRendered_injective
#check @boundary_gate
#print axioms oldStock
#print axioms oldStrings
#print axioms oldLengths
#print axioms M
#print axioms old_face_mem
#print axioms old_length_le
#print axioms Fields
#print axioms instDecidableEqFields
#print axioms modeCode
#print axioms parityCode
#print axioms fields
#print axioms bangs
#print axioms freshBase
#print axioms freshRendered
#print axioms modeCode_injective
#print axioms parityCode_injective
#print axioms bitName_injective
#print axioms modeCode_no
#print axioms parityCode_no
#print axioms bitName_no
#print axioms fields_injective
#print axioms freshBase_injective
#print axioms freshBase_no_at
#print axioms freshBase_length
#print axioms freshRendered_length
#print axioms freshRendered_ne_old
#print axioms freshRendered_ne_old_face
#print axioms render_no_at_injective
#print axioms freshRendered_injective
#print axioms boundaryRendered
#print axioms boundary_gate
end Tile.Construction.Passes.Delay.DepositRepairLabels
