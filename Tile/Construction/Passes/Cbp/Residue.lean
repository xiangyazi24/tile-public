/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Cbp.RawCbp
public import Tile.Construction.Platform.StaticContracts
public import Tile.Construction.Passes.Cbp.RawCbpCorrect
public import Tile.Construction.Select.PhysicalCarriedWord
public import Tile.Construction.Select.BF1eSelect
public import Tile.Construction.Select.BF2eSelect
public import Tile.Construction.Select.BF3eSelect
public import Tile.Construction.Select.PrefixNames
public import Tile.Construction.Select.PrefixEffect
public import Tile.Construction.Select.SpellInj
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Race.Generated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Passes.Tdn.KCells
import Tile.Checker.FiniteSeedCertificate
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Tile.Construction.Seed.ColumnsTdnGenerated
import all Tile.Construction.Family.OriginEProbeData
import all Tile.Construction.Prefix.EvenLabelData

@[expose] public section


/-! C6 on the installed CBP tables. The two dead receipts are identified by
actual SELECT paths, rather than a global inverse of the minimized key table.
The fixed source names are HALT = q518 and BAD = q692.
-/
set_option autoImplicit false
namespace Tile.Construction.Passes.Cbp.Residue
open Tile.Construction.Select.Select
open Tile.Construction.Passes.Out.CarriedWord
open Tile.Construction.Encoding.SelectionAutomaton (Act)
open Tile.Construction.Passes.Out.OutgoingSource (cbpData)
open Tile.Construction.Platform.StaticContracts

/-- The existing SELECT certificate at each even installed table. -/
def evenTable : Fin 4 → BFSelectTable
  | 0 => BF.selTable
  | 1 => BF1e.selTable
  | 2 => BF2e.selTable
  | 3 => BF3e.selTable

theorem evenTable_data (side : Fin 4) :
    (evenTable side).base.data = cbpData side false := by
  fin_cases side <;> rfl

/-- Reuse the already certified balanced view of the installed lists. -/
theorem even_treeOK (side : Fin 4) : Tile.Construction.Select.TraceTable.TreeOK
    (cbpData side false) := by
  fin_cases side
  · exact Tile.Construction.Select.TraceTable.treeOK_BF
  · exact Tile.Construction.Select.TraceTable.treeOK_BF1e
  · exact Tile.Construction.Select.TraceTable.treeOK_BF2e
  · exact Tile.Construction.Select.TraceTable.treeOK_BF3e

/-- A Nat-array point fact is transported before constructing a source name;
no decidable equality on the semantic source-name type is needed. -/
theorem nameFromPositive_some (positive : Array Nat) (state value : Nat)
    (hstate : 5 ≤ state) (hvalue : positive[state-5]? = some value) :
    Tile.Construction.Select.PrefixNames.nameFromPositive positive state =
      some (Tile.Construction.Native.CommonSelectSourceDecoder.StateName.q (value+1)) := by
  rw [Tile.Construction.Select.PrefixNames.nameFromPositive,if_neg (by omega),hvalue]
  rfl

/-- The names are point lookups through the already proved source-array getter. -/
theorem halt_name : InstalledCbp.name 2370 = some (.q 518) := by
  rw [InstalledCbp.name, ← Tile.Construction.Select.PrefixNames.fastName_eq]
  exact nameFromPositive_some Tile.Construction.Family.SelectSpelling.stationPositiveQOrder 2370 517
    (by decide) (by decide +kernel)

theorem bad_name : InstalledCbp.name 2563 = some (.q 692) := by
  rw [InstalledCbp.name, ← Tile.Construction.Select.PrefixNames.fastName_eq]
  exact nameFromPositive_some Tile.Construction.Family.SelectSpelling.stationPositiveQOrder 2563 691
    (by decide) (by decide +kernel)

/-- Concatenation keeps the two actual bit histories. -/
theorem path_append {side : Fin 4} {odd : Bool} :
    ∀ {s m t : Nat} {input output input' output' : List Bool},
      InstalledCbp.Path side odd s input output m → InstalledCbp.Path side odd m input' output' t →
      InstalledCbp.Path side odd s (input ++ input') (output ++ output') t := by
  intro s m t input output input' output' h
  induction h with
  | nil => exact fun h' => h'
  | cons edge tail ih => exact fun h' => InstalledCbp.Path.cons edge (ih h')

/-- A grammar-valid untaken SELECT body: fifteen one-pair counter fields
and one probe bit. The table part is handled by its existing symbol theorem. -/
def minimalContent : Content where
  n := 0
  dig := (false,false)
  cb := List.replicate 15 [(false,false)]
  tab := fun _ _ => []
  probe := [false]

def minimalMarks : Marks := ⟨none,none,none,none,none,none⟩

def minimalBody : List Sym := rowF minimalContent minimalMarks

def minimalOutput : List Sym :=
  rowF minimalContent ⟨none,some 0,none,none,none,none⟩

def untaken : SState := ⟨true,false,false,0,none⟩

def minimalPairs : List (Bool × Bool) :=
  (true,false) :: actBitsF (fun _ => Act.skip) Data.q0 minimalBody

theorem minimal_framed : Framed minimalContent := by
  simp [Framed,minimalContent]

theorem minimal_grammar : PhRun ph0 minimalBody ∧
    minimalBody.foldl phStep ph0 = phFin :=
  render_phRun minimalContent minimal_framed minimalMarks rfl

theorem minimal_alphabet : ∀ s ∈ minimalBody, s ∈ selAlphabetF := by decide

theorem minimal_source :
    scanO (selectStep (fun _ => Act.skip)) Data.q0 minimalBody =
      some (minimalOutput,untaken) := by rfl

/-- A successful semantic scan uses the entire encoding, with its actual
12-bit counter-pair symbols retained. -/
theorem actBitsF_length (acts : Nat → Act) :
    ∀ (body : List Sym) (q : SState) (output : List Sym) (qf : SState),
      scanO (selectStep acts) q body = some (output,qf) →
      (actBitsF acts q body).length = (body.flatMap encF).length := by
  intro body
  induction body with
  | nil => intro q output qf h; rfl
  | cons s body ih =>
    intro q output qf h
    cases hs : selectStep acts q s with
    | none => simp [scanO,hs] at h
    | some pair =>
      cases hr : scanO (selectStep acts) pair.2 body with
      | none => simp [scanO,hs,hr] at h
      | some result =>
        simp only [actBitsF,hs,List.length_append,List.length_map,
          List.flatMap_cons]
        rw [ih pair.2 result.1 result.2 hr]

theorem encoding_mod (body : List Sym) : (body.flatMap encF).length % 6 = 0 := by
  induction body with
  | nil => rfl
  | cons s body ih =>
    have hs : (encF s).length % 6 = 0 := by cases s <;> simp [encF,enc]
    rw [List.flatMap_cons,List.length_append,Nat.add_mod,hs,ih]

theorem minimal_residue : (minimalPairs.map Prod.fst).length % 6 = 1 := by
  have hlen := actBitsF_length (fun _ => Act.skip) minimalBody Data.q0
    minimalOutput untaken minimal_source
  have hmod := encoding_mod minimalBody
  simp only [minimalPairs,List.length_map,List.length_cons]
  rw [hlen]
  omega

/-- A successful optional array lookup is necessarily in range. -/
theorem array_some_lt {α : Type} (array : Array α) (index : Nat) (value : α)
    (someValue : array[index]? = some value) : index < array.size := by
  by_contra h
  have absent : array[index]? = none := Array.getElem?_eq_none_iff.mpr (by omega)
  rw [absent] at someValue
  cases someValue

/-- Source-name equality identifies the actual common array index by the
already proved whole-array injectivity theorem. -/
theorem name_index_injective {a b : Nat} {value : InstalledCbp.Name}
    (ha : InstalledCbp.name a = some value) (hb : InstalledCbp.name b = some value) : a = b := by
  have ha' := array_some_lt Tile.Construction.Family.SelectSpelling.stationStateNames a value ha
  have hb' := array_some_lt Tile.Construction.Family.SelectSpelling.stationStateNames b value hb
  change Tile.Construction.Family.SelectSpelling.stationStateNames[a]? = some value at ha
  change Tile.Construction.Family.SelectSpelling.stationStateNames[b]? = some value at hb
  rw [Array.getElem?_eq_getElem ha'] at ha
  rw [Array.getElem?_eq_getElem hb'] at hb
  have same := Option.some.inj (ha.trans hb.symm)
  apply Tile.Construction.Select.SpellInj.station_inj a b
    (by simpa only [Tile.Construction.Family.SelectSpelling.stationNames,Array.size_map] using ha')
    (by simpa only [Tile.Construction.Family.SelectSpelling.stationNames,Array.size_map] using hb')
  simpa only [Tile.Construction.Family.SelectSpelling.stationNames,Array.getElem_map] using
    congrArg Tile.Construction.Native.CommonSelectSourceDecoder.StateName.text same

/-- The named E states are exactly the three fixed installed indices. -/
theorem eState_iff (live : InstalledCbp.LiveKeyTables) (state : Nat) :
    InstalledCbp.EState state ↔ state = 2370 ∨ state = 2563 ∨ state = 2852 := by
  have alignName := (live 0 false).2.2.2.2.2.1 InstalledCbp.LiveKey.align
  constructor
  · rintro (halt | bad | align)
    · exact Or.inl (name_index_injective halt halt_name)
    · exact Or.inr (Or.inl (name_index_injective bad bad_name))
    · exact Or.inr (Or.inr (name_index_injective align alignName.1))
  · rintro (rfl | rfl | rfl)
    · exact Or.inl halt_name
    · exact Or.inr (Or.inl bad_name)
    · exact Or.inr (Or.inr alignName.1)


/-- A single forced flag in the one LIVE segment is a genuine SELECT TAKE.
All other segments are inactive, so there is no second TAKE action. -/
def takenContent : Content := { minimalContent with n := 1, tab := fun _ _ => [.f] }
def takenMarks : Marks := selInMarks (1,0)
def takenBody : List Sym := rowF takenContent takenMarks
def takenOutput : List Sym := rowF takenContent (selOutMarks (1,0) (some 0))
def takenState : SState := ⟨true,false,false,0,some 0⟩
def takenPairs : List (Bool × Bool) :=
  (true,false) :: actBitsF (fun _ => Act.take) Data.q0 takenBody

theorem taken_framed : Framed takenContent := by
  simp [Framed,takenContent,minimalContent]

theorem taken_grammar : PhRun ph0 takenBody ∧ takenBody.foldl phStep ph0 = phFin :=
  render_phRun takenContent taken_framed takenMarks rfl

theorem taken_alphabet : ∀ symbol ∈ takenBody, symbol ∈ selAlphabetF := by decide

theorem taken_source :
    scanO (selectStep (fun _ => Act.take)) Data.q0 takenBody =
      some (takenOutput,takenState) := by rfl

theorem taken_residue : (takenPairs.map Prod.fst).length % 6 = 1 := by
  have hlen := actBitsF_length (fun _ => Act.take) takenBody Data.q0
    takenOutput takenState taken_source
  have hmod := encoding_mod takenBody
  simp only [takenPairs,List.length_map,List.length_cons]
  rw [hlen]
  omega

/-- A table scan stays in range by its existing option certificate. -/
theorem scan_bound (D : Data) (wf : D.WF) :
    ∀ (pairs : List (Bool × Bool)) (state : Nat), state < D.n →
      (D.tableScan state pairs).1 < D.n := by
  intro pairs
  induction pairs with
  | nil => intro state bound; exact bound
  | cons pair pairs ih =>
    intro state bound
    exact ih _ (wf.pick_lt state bound pair.1 pair.2)

/-- The installed E post-image, written exactly as in C6. -/
def EPost (side : Fin 4) (odd : Bool) (finish : Nat) : Prop :=
  ∃ state output, InstalledCbp.A1 side odd state ∧
    InstalledCbp.Path side odd state InstalledCbp.endBits output finish

/-- An installed copying row yields the entire finite copying path. -/
theorem copy_path {side : Fin 4} {odd : Bool} (state : Nat)
    (copying : ∀ read, (cbpData side odd).opts state read = [(read,state)])
    (input : List Bool) : InstalledCbp.Path side odd state input input state := by
  induction input with
  | nil => exact .nil state
  | cons read input ih =>
    exact .cons (by simp only [InstalledCbp.Edge,copying,List.mem_singleton]) ih

#print axioms evenTable
#print axioms evenTable_data
#print axioms even_treeOK
#print axioms nameFromPositive_some
#print axioms halt_name
#print axioms bad_name
#print axioms path_append
#print axioms minimalContent
#print axioms minimalMarks
#print axioms minimalBody
#print axioms minimalOutput
#print axioms untaken
#print axioms minimalPairs
#print axioms minimal_framed
#print axioms minimal_grammar
#print axioms minimal_alphabet
#print axioms minimal_source
#print axioms actBitsF_length
#print axioms encoding_mod
#print axioms minimal_residue
#print axioms array_some_lt
#print axioms name_index_injective
#print axioms eState_iff
#print axioms takenContent
#print axioms takenMarks
#print axioms takenBody
#print axioms takenOutput
#print axioms takenState
#print axioms takenPairs
#print axioms taken_framed
#print axioms taken_grammar
#print axioms taken_alphabet
#print axioms taken_source
#print axioms taken_residue
#print axioms scan_bound
#print axioms EPost
#print axioms copy_path
end Tile.Construction.Passes.Cbp.Residue
