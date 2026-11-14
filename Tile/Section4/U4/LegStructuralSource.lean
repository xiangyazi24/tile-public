/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FamiliesSmall

@[expose] public section


/-! Constructor provenance for the actual LEG list. The canonical source is
c4_3_arbitrary_word_provider.py: support_masks and role_tiles. LEG retains
nonempty support masks and controller roles through FINAL_COMPLETION.
BLOCKER is already a support mask; subsequent gate/North17 roles are external. -/
set_option autoImplicit false
namespace Tile.Section4.U4.LegStructuralSource
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

inductive Label where
  | support | flow (final : Bool) | branch (bit : Bool) | arm (bit : Bool)
  | join (bit : Bool) | done (bit : Bool) | predecessor
  deriving DecidableEq

def bitText : Bool → String | false => "0" | true => "1"
def spell : Label → String
  | .support => "c43-word-seed-support"
  | .flow false => "c43-word-flow[continue]"
  | .flow true => "c43-word-flow[final]"
  | .branch b => "c43-word-branch[" ++ bitText b ++ "]"
  | .arm b => "c43-word-arm[" ++ bitText b ++ "]"
  | .join b => "c43-word-join[" ++ bitText b ++ "]"
  | .done b => "c43-word-done[" ++ bitText b ++ "]"
  | .predecessor => "c43-word-gate[predecessor]"

inductive Role where
  | support (mask : Fin 63)
  | root | fork | take (bit : Bool) | east (bit : Bool)
  | join (bit : Bool) | done (bit : Bool) | completion

/-- Source direction order is xm,xp,ym,yp,zm,zp. -/
def supportFace (mask : Fin 63) (shift : Nat) : Option Label :=
  if ((mask.val + 1) / 2^shift) % 2 = 1 then some .support else none

def typedFaces : Role → Option Label × Option Label × Option Label ×
    Option Label × Option Label × Option Label
  | .support m => (supportFace m 5,supportFace m 4,supportFace m 3,
      supportFace m 2,supportFace m 1,supportFace m 0)
  | .root => (none,some (.flow false),none,some (.flow true),some .support,none)
  | .fork => (some (.flow false),none,some (.branch false),some (.branch true),none,none)
  | .take false => (none,some (.arm false),none,some (.branch false),none,none)
  | .take true => (none,some (.arm true),some (.branch true),none,none,none)
  | .east false => (some (.arm false),none,none,some (.join false),none,none)
  | .east true => (some (.arm true),none,some (.join true),none,none,none)
  | .join false => (none,some (.done false),some (.join false),none,none,none)
  | .join true => (none,some (.done true),none,some (.join true),none,none)
  | .done b => (some (.done b),some (.flow false),none,some (.flow true),none,none)
  | .completion => (none,some .predecessor,some (.flow true),none,none,none)

def tile (r : Role) : PhysicalTile 3 String :=
  let f := typedFaces r
  FamiliesSmall.mk (f.1.map spell) (f.2.1.map spell) (f.2.2.1.map spell)
    (f.2.2.2.1.map spell) (f.2.2.2.2.1.map spell) (f.2.2.2.2.2.map spell)

def roles : List Role :=
  (List.ofFn Role.support) ++ [.root,.fork,.take false,.take true,.east false,.east true,
    .join false,.join true,.done false,.done true,.completion]

def keys : List (PhysicalTile 3 String) := roles.map tile

/-- One exact serializer boundary preserves the installed list, including its
order. Receiver reasoning below this boundary uses only typed constructors. -/
theorem keys_eq : keys = FamiliesSmall.legKeys := by decide +kernel

/-- Every live constructor face has a label from the finite source grammar. -/
theorem tile_face (r : Role) (e : Direction 3) (s : String)
    (h : tile r e = some s) : ∃ l : Label, s = spell l := by
  unfold tile FamiliesSmall.mk at h
  split_ifs at h <;>
    obtain ⟨l,_,hl⟩ := Option.map_eq_some_iff.mp h <;> exact ⟨l,hl.symm⟩

/-- The source grammar is either the support wire or a closed word-control port. -/
theorem spell_shape (l : Label) :
    spell l = "c43-word-seed-support" ∨ ∃ a, spell l = a ++ "]" := by
  cases l with
  | support => exact Or.inl rfl
  | flow b =>
    cases b
    · exact Or.inr ⟨"c43-word-flow[continue",rfl⟩
    · exact Or.inr ⟨"c43-word-flow[final",rfl⟩
  | branch b => exact Or.inr ⟨_,rfl⟩
  | arm b => exact Or.inr ⟨_,rfl⟩
  | join b => exact Or.inr ⟨_,rfl⟩
  | done b => exact Or.inr ⟨_,rfl⟩
  | predecessor => exact Or.inr ⟨"c43-word-gate[predecessor",rfl⟩

#print axioms keys_eq
#print axioms tile_face
#print axioms spell_shape
end Tile.Section4.U4.LegStructuralSource
