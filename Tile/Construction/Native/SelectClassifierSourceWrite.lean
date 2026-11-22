/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Native.SelectClassifierSpelling
public import Tile.Construction.Native.SelectStateName
public import Tile.Construction.Passes.Delay.SpellingFields
public import Tile.Construction.Labels.SourceSpell

@[expose] public section


/-! The SELECT source store grammar exposes its written bit. Disjointness
uses only comma-free constructor fields, never global String injectivity. -/
set_option autoImplicit false
namespace Tile.Construction.Native.CommonSelectSourceDecoder
open Tile.ATAM
open Tile.Construction.Passes.Delay.SpellingFields
open Tile.Construction.Select.Select (zp)

def bitText (bp : Bool) : String := if bp then "1" else "0"
def stateSpell (p : Tile.Construction.Labels.SourceSpell.Parity) (s : StateName) : String :=
  p.text ++ ":k" ++ s.text

def wrap (d : Fin 4) (raw : String) : String :=
  Tile.Construction.Labels.SourceSpell.pfx ("BF" ++ toString d.val)
    (Tile.Construction.Labels.SourceSpell.rlab "north"
        [Tile.Construction.Labels.SourceSpell.lab "north17" ["base", raw]])

def storeLabel (d : Fin 4) (p : Tile.Construction.Labels.SourceSpell.Parity) (bp : Bool)
    (s t : StateName) : String :=
  wrap d (Tile.Construction.Labels.SourceSpell.lab "store"
    [p.text, stateSpell p s, "0", bitText bp, stateSpell p t,
      match p with | .e => "sa-sb" | .o => "sa-sa2"])

/-- Decimal state names and the four source headers contain no commas. -/
theorem StateName.comma_free (s : StateName) : ',' ∉ s.text.toList := by
  cases s with
  | q n =>
    simpa [StateName.text, String.toList_append] using
      nat_separator_absent n ',' (by decide)
  | sel | al | pa | out => decide

private theorem parity_comma_free (p : Tile.Construction.Labels.SourceSpell.Parity) : ',' ∉
    p.text.toList := by
  cases p <;> decide

private theorem state_comma_free (p : Tile.Construction.Labels.SourceSpell.Parity) (s : StateName) :
    ',' ∉ (stateSpell p s).toList := by
  cases p <;> simp [stateSpell, Tile.Construction.Labels.SourceSpell.Parity.text,
      String.toList_append, s.comma_free]

/-- The source wrappers contribute only their fixed punctuation and side. -/
theorem wrap_eq (d : Fin 4) (raw : String) :
    wrap d raw = "c43-r1-BF" ++ toString d.val ++ ":north[north17[base," ++ raw ++ "]]" := by
  apply String.toList_injective
  simp [wrap, Tile.Construction.Labels.SourceSpell.pfx, Tile.Construction.Labels.SourceSpell.rlab,
      Tile.Construction.Labels.SourceSpell.lab,
    String.startsWith_string_iff, String.toList_append, List.append_assoc]

/-- Recover the written field without identifying either state or parity. -/
theorem storeLabel_bit_unique (d : Fin 4) (p p' : Tile.Construction.Labels.SourceSpell.Parity)
    (bp bp' : Bool) (s t s' t' : StateName)
    (h : storeLabel d p bp s t = storeLabel d p' bp' s' t') : bp = bp' := by
  simp only [storeLabel, wrap_eq, Tile.Construction.Labels.SourceSpell.lab] at h
  simp only [String.intercalate_cons_cons, String.intercalate_singleton,
    String.append_assoc, String.append_right_inj] at h
  obtain ⟨_, hs⟩ := string_separator_inj ',' _ _ _ _
    (parity_comma_free p) (parity_comma_free p')
    (by simpa only [show String.singleton ',' = "," from rfl, String.append_assoc] using h)
  obtain ⟨_, hb⟩ := string_separator_inj ',' _ _ _ _
    (state_comma_free p s) (state_comma_free p' s')
    (by simpa only [show String.singleton ',' = "," from rfl, String.append_assoc] using hs)
  have hn (b : Bool) : ',' ∉ (bitText b).toList := by cases b <;> decide
  obtain ⟨hw, _⟩ := string_separator_inj ',' _ _ _ _ (hn bp) (hn bp')
    (by simpa only [show String.singleton ',' = "," from rfl, String.append_assoc,
            String.append_right_inj] using hb)
  cases bp <;> cases bp' <;> simp_all [bitText]

/-- The actual source store label is present on the physical upward face. -/
def SourceWrite (d : Fin 4) (bp : Bool) (τ : TileType 3 (GluePort String)) : Prop :=
  ∃ (p : Tile.Construction.Labels.SourceSpell.Parity) (s t : StateName),
    τ zp = some (Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex d) (storeLabel d p bp s t))

/-- Take and pass are distinct source write columns at every station index. -/
def IsTake (d : Fin 4) (_k : Nat) (τ : TileType 3 (GluePort String)) : Prop :=
  SourceWrite d true τ

def IsPass (d : Fin 4) (_k : Nat) (τ : TileType 3 (GluePort String)) : Prop :=
  SourceWrite d false τ

/-- A single upward face cannot carry both source written-bit columns. -/
theorem sourceWrite_not_both (d : Fin 4) (τ : TileType 3 (GluePort String)) :
    SourceWrite d true τ → ¬ SourceWrite d false τ := by
  rintro ⟨p,s,t,ht⟩ ⟨p',s',t',hp⟩
  have h := Tile.Construction.Frames.Frozen.label_injective
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex d)
    (Option.some.inj (ht.symm.trans hp))
  exact Bool.false_ne_true (storeLabel_bit_unique d p p' true false s t s' t' h).symm

/-- Direct decoder-table take/pass exclusion, uniform in the geometric index. -/
theorem take_not_pass (d : Fin 4) (k : Nat) (τ : TileType 3 (GluePort String)) :
    IsTake d k τ → ¬ IsPass d k τ := sourceWrite_not_both d τ

end Tile.Construction.Native.CommonSelectSourceDecoder
#print axioms Tile.Construction.Native.CommonSelectSourceDecoder.StateName.comma_free
#print axioms Tile.Construction.Native.CommonSelectSourceDecoder.wrap_eq
#print axioms Tile.Construction.Native.CommonSelectSourceDecoder.storeLabel_bit_unique
#print axioms Tile.Construction.Native.CommonSelectSourceDecoder.sourceWrite_not_both
#print axioms Tile.Construction.Native.CommonSelectSourceDecoder.take_not_pass
