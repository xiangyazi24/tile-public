/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.Z10BStructuralDropFamily
public import Tile.Section4.Round3.Q6StructuralStringLo3

@[expose] public section


/-! DROP7 writers do not receive an odd Q6SER LO3 label on `zm`.

The private writer deliberately preserves the public HEAD launch, so a global
label-namespace argument would be false.  The source inserts that launch only
on `zp`; this file tracks the weaker, direction-specific invariant through the
DRP7 relabel and shear. -/
set_option autoImplicit false

namespace Tile.Section4.U4.Z10BStructuralLo3Drop
open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4 Tile.Section4.Round3
open Q6StructuralDropSource
open Q6StructuralState Q6StructuralSpelling

abbrev query (s : State) : String :=
  labelSpell (.north (.lo true s 3))

private def clean (s : State) (t : TileAt) : Prop :=
  t.2 zm ≠ some (query s)

private def cleanList (s : State) (ts : List TileAt) : Prop :=
  ∀ t ∈ ts, clean s t

private theorem bridge_ne (g : String) (k : Nat) (s : State) :
    bridgeLabel g k ≠ query s := by
  intro he
  have hc := congrArg (fun a : String => a.toList[0]?) he
  dsimp only [bridgeLabel, query, Q6StructuralSpelling.labelSpell, Q6StructuralSpelling.northPortSpell, Q6StructuralSpelling.northBase] at hc ⊢
  simpa [String.toList_append] using hc

private theorem prefix_ne (g : String) (s : State) :
    prefixLabel "DRP7" g ≠ query s := by
  unfold prefixLabel
  split_ifs
  · intro he
    have hc := congrArg (fun a : String => a.toList[7]?) he
    dsimp only [query, Q6StructuralSpelling.labelSpell, Q6StructuralSpelling.northPortSpell, Q6StructuralSpelling.northBase] at hc ⊢
    simpa [String.toList_append] using hc
  · intro he
    have hc := congrArg (fun a : String => a.toList[0]?) he
    dsimp only [query, Q6StructuralSpelling.labelSpell, Q6StructuralSpelling.northPortSpell, Q6StructuralSpelling.northBase] at hc ⊢
    simpa [String.toList_append] using hc

private theorem old_launch_ne (s : State) :
    DRPString.oldLaunch false ≠ query s := by
  intro he
  have hc := congrArg (fun a : String => a.toList[7]?) he
  dsimp only [DRPString.oldLaunch, query, Q6StructuralSpelling.labelSpell, Q6StructuralSpelling.northPortSpell, Q6StructuralSpelling.northBase] at hc ⊢
  simpa [String.toList_append] using hc

private theorem relabel7_clean (s : State) (launch : String)
    (hlaunch : launch ≠ query s) (t : TileAt) :
    clean s (relabel7 launch t) := by
  intro he
  change (t.2 zm).map (fun l => if l = launch then l else prefixLabel "DRP7" l) =
    some (query s) at he
  cases hx : t.2 zm with
  | none => simp [hx] at he
  | some g =>
    simp only [hx, Option.map_some, Option.some.injEq] at he
    split_ifs at he with hg
    · exact hlaunch (hg ▸ he)
    · exact prefix_ne g s he

private theorem relabel7_clean_of_launch_free (s : State) (launch : String)
    (t : TileAt) (hfree : t.2 zm ≠ some launch) :
    clean s (relabel7 launch t) := by
  intro he
  change (t.2 zm).map (fun l => if l = launch then l else prefixLabel "DRP7" l) =
    some (query s) at he
  cases hx : t.2 zm with
  | none => simp [hx] at he
  | some g =>
    simp only [hx, Option.map_some, Option.some.injEq] at he
    split_ifs at he with hg
    · exact hfree (hg ▸ hx)
    · exact prefix_ne g s he

private theorem shearStep_clean (s : State) (y : Int)
    (previous : Option TileAt) (rev : List TileAt) (t : TileAt)
    (out : List TileAt) (hr : cleanList s rev) (ht : clean s t)
    (ho : shearStep y previous rev t = some out) : cleanList s out := by
  have hb (g : String) (k : Nat) : some (bridgeLabel g k) ≠ some (query s) := by
    simpa only [ne_eq, Option.some.injEq] using bridge_ne g k s
  have hi (P Q : Prop) [Decidable P] [Decidable Q] (g : String) (n m : Nat) :
      (if P then some (bridgeLabel g n) else
       if Q then some (bridgeLabel g m) else none) ≠ some (query s) := by
    split_ifs <;> first | exact hb _ _ | simp
  cases previous with
  | none =>
    simp only [shearStep, Option.some.injEq] at ho
    subst out
    simpa [cleanList, clean] using And.intro ht hr
  | some old =>
    cases rev with
    | nil =>
      simp only [shearStep, Option.some.injEq] at ho
      subst out
      simpa [cleanList, clean] using ht
    | cons a rest =>
      dsimp only [shearStep] at ho
      split at ho
      · cases ho
        simpa [cleanList, clean] using And.intro ht hr
      · split at ho
        · contradiction
        · rename_i g hg
          split at ho
          · contradiction
          · split at ho
            · contradiction
            · cases ho
              simp only [cleanList, List.mem_cons, List.mem_append,
                List.mem_reverse, List.mem_map, forall_eq_or_imp,
                forall_exists_index, and_imp]
              constructor
              · simp only [clean, withFace]
                split_ifs <;> first | exact hb _ _ | exact ht | simp
              · intro u hu
                rcases hu with ⟨j, hj, rfl⟩ | rfl | hu
                · exact hi _ _ g _ _
                · simp only [clean, withFace]
                  split_ifs
                  · exact hb _ _
                  · exact hr a (by simp)
                · exact hr u (by simp [hu])

private theorem shearAux_clean (s : State) (y : Int) (ts : List TileAt)
    (previous : Option TileAt) (rev out : List TileAt)
    (ht : cleanList s ts) (hr : cleanList s rev)
    (ho : shearAux y previous rev ts = some out) : cleanList s out := by
  induction ts generalizing previous rev out with
  | nil =>
    simp only [shearAux, Option.some.injEq] at ho
    subst out
    simpa [cleanList] using hr
  | cons t ts ih =>
    simp only [shearAux] at ho
    cases hs : shearStep y previous rev t with
    | none => simp [hs] at ho
    | some next =>
      simp only [hs, Option.bind_some] at ho
      exact ih (some t) next out
        (fun u hu => ht u (by simp [hu]))
        (shearStep_clean s y previous rev t next hr (ht t (by simp)) hs) ho

private theorem drp_prefix_ne_port (g : String) :
    prefixLabel "DRP" g ≠ DRPString.portLabel := by
  unfold prefixLabel
  split_ifs
  · intro he
    have hc := congrArg (fun a : String => a.toList[7]?) he
    dsimp only [DRPString.portLabel] at hc ⊢
    simpa [String.toList_append] using hc
  · intro he
    have hc := congrArg (fun a : String => a.toList[0]?) he
    dsimp only [DRPString.portLabel] at hc ⊢
    simpa [String.toList_append] using hc

private theorem relabel_drp_zm_ne_port (t : TileAt) :
    (relabel "DRP" t).2 zm ≠ some DRPString.portLabel := by
  intro he
  change (t.2 zm).map (prefixLabel "DRP") = some DRPString.portLabel at he
  cases hx : t.2 zm with
  | none => simp [hx] at he
  | some g =>
    simp only [hx, Option.map_some, Option.some.injEq] at he
    exact drp_prefix_ne_port g he

private theorem keyedRoute_zm_launch_free (p : Bool) (ox y : Int) (n : Nat) :
    ∀ t ∈ keyedRoute p ox y n DRPString.portLabel,
      t.2 zm ≠ some DRPString.portLabel := by
  intro t ht
  unfold keyedRoute at ht
  obtain ⟨ti, hti, rfl⟩ := List.mem_map.mp ht
  dsimp only
  split_ifs <;> intro he
  all_goals
    apply relabel_drp_zm_ne_port _
    simpa [withFace, zm, zp] using he

private theorem private_pass_zm_launch_free :
    ∀ t ∈ passTiles Z10BStructuralWords.privateWord
      (Z10BStructuralDrop.sourceOrigin Z10BStructuralWords.privateWord) 0
      DRPString.portLabel,
      t.2 zm ≠ some DRPString.portLabel := by
  intro t ht
  simp only [passTiles, List.mem_append] at ht
  rcases ht with hs | hr
  · obtain ⟨bi, hbi, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
    exact relabel_drp_zm_ne_port _
  · exact keyedRoute_zm_launch_free false _ _ _ t hr

private theorem old_faces (s : State) : ∀ t ∈ Z10BStructuralDrop.oldTiles,
    t.2 zm ≠ some (query s) := by
  have hc : cleanList s ((passTiles Z10BStructuralWords.oldWord
      (Z10BStructuralDrop.sourceOrigin Z10BStructuralWords.oldWord) 0
      (DRPString.oldLaunch false)).map (relabel7 (DRPString.oldLaunch false))) := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact relabel7_clean s _ (old_launch_ne s) u
  have hw := Z10BStructuralDrop.old_writer_eq
  simp only [writer, shear] at hw
  have h := shearAux_clean s 0 _ none [] Z10BStructuralDrop.oldTiles hc
    (by simp [cleanList]) hw
  intro t ht
  exact h t ht

private theorem private_faces (s : State) :
    ∀ t ∈ Z10BStructuralDrop.privateTiles, t.2 zm ≠ some (query s) := by
  have hc : cleanList s ((passTiles Z10BStructuralWords.privateWord
      (Z10BStructuralDrop.sourceOrigin Z10BStructuralWords.privateWord) 0
      DRPString.portLabel).map (relabel7 DRPString.portLabel)) := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact relabel7_clean_of_launch_free s _ u
      (private_pass_zm_launch_free u hu)
  have hw := Z10BStructuralDrop.writer_output_eq
    Z10BStructuralWords.privateWord
    (Z10BStructuralDrop.sourceOrigin Z10BStructuralWords.privateWord) 0
    DRPString.portLabel
  change writer Z10BStructuralWords.privateWord
    (Z10BStructuralDrop.sourceOrigin Z10BStructuralWords.privateWord) 0
    DRPString.portLabel = some Z10BStructuralDrop.privateRawTiles at hw
  simp only [writer, shear] at hw
  have hraw := shearAux_clean s 0 _ none [] Z10BStructuralDrop.privateRawTiles hc
    (by simp [cleanList]) hw
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  intro he
  change (u.2 zm).map (fun l => if l = DRPString.portLabel then l
    else "DRP7_Q6SER_PRIVATE:" ++ l) = some (query s) at he
  cases hf : u.2 zm with
  | none => simp [hf] at he
  | some l =>
    simp only [hf, Option.map_some, Option.some.injEq] at he
    split_ifs at he with hl
    · exact hraw u hu (by rw [hf, he])
    · have hc0 := congrArg (fun a : String => a.toList[0]?) he
      dsimp only [query, Q6StructuralSpelling.labelSpell, Q6StructuralSpelling.northPortSpell, Q6StructuralSpelling.northBase] at hc0 ⊢
      simpa [String.toList_append] using hc0

theorem old_lo3_empty (s : State) :
    Z10BStructuralDrop.oldFamily.fibre zm (some (query s)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs, hf⟩ := Family.mem_fibre.mp ht
  obtain ⟨q, hq⟩ := (Z10BStructuralDrop.mem_old_stock t).mp hs
  exact old_faces s (q, t) hq hf

theorem private_lo3_empty (s : State) :
    Z10BStructuralDrop.privateFamily.fibre zm (some (query s)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs, hf⟩ := Family.mem_fibre.mp ht
  obtain ⟨q, hq⟩ := (Z10BStructuralDrop.mem_private_stock t).mp hs
  exact private_faces s (q, t) hq hf

theorem drop_lo3_empty (s : State) :
    Z10BStructuralDrop.family.fibre zm (some (query s)) = ∅ := by
  simp [Z10BStructuralDrop.family, Family.fibre_union,
    old_lo3_empty, private_lo3_empty]

#print axioms private_pass_zm_launch_free
#print axioms old_lo3_empty
#print axioms private_lo3_empty
#print axioms drop_lo3_empty
end Tile.Section4.U4.Z10BStructuralLo3Drop
