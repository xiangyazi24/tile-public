/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.Z10BStructuralDropFamily
public import Tile.Section4.Round3.Q6StructuralReaderSchedule
public import Tile.Section4.U4.DelayStructuralSpellingFields

@[expose] public section


/-! The two actual DROP7 writers cannot receive a selected reader input.
The proof follows relabelling and shear construction on arbitrary source lists,
then applies the resulting invariant to the installed source writers. -/
set_option autoImplicit false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
namespace Tile.Section4.U4.Z10BStructuralReaderDrop
open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3
open Q6StructuralDropSource Q6StructuralState Q6StructuralSpelling Q6StructuralReaderRoute

private def clean (query : String) (e : Direction 3) (t : TileAt) : Prop :=
  t.2 e ≠ some query
private def cleanList (query : String) (e : Direction 3) (ts : List TileAt) : Prop :=
  ∀ t ∈ ts, clean query e t

private theorem relabel7_clean (query : String) (e : Direction 3)
    (hprefix : ∀ g, prefixLabel "DRP7" g ≠ query)
    (launch : String) (hlaunch : launch ≠ query) (t : TileAt) :
    clean query e (relabel7 launch t) := by
  intro he
  change (t.2 e).map (fun l => if l = launch then l else prefixLabel "DRP7" l) =
    some query at he
  cases hx : t.2 e with
  | none => simp [hx] at he
  | some g =>
    simp only [hx, Option.map_some, Option.some.injEq] at he
    split_ifs at he with hg
    · exact hlaunch (hg ▸ he)
    · exact hprefix g he

private theorem shearStep_clean (query : String) (e : Direction 3)
    (hbridge : ∀ g k, bridgeLabel g k ≠ query) (y : Int)
    (previous : Option TileAt) (rev : List TileAt) (t : TileAt)
    (out : List TileAt) (hr : cleanList query e rev) (ht : clean query e t)
    (ho : shearStep y previous rev t = some out) : cleanList query e out := by
  have hb (g : String) (k : Nat) : some (bridgeLabel g k) ≠ some query := by
    simpa only [ne_eq, Option.some.injEq] using hbridge g k
  have hi (P Q : Prop) [Decidable P] [Decidable Q] (g : String) (n m : Nat) :
      (if P then some (bridgeLabel g n) else
       if Q then some (bridgeLabel g m) else none) ≠ some query := by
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

private theorem shearAux_clean (query : String) (e : Direction 3)
    (hbridge : ∀ g k, bridgeLabel g k ≠ query) (y : Int) (ts : List TileAt)
    (previous : Option TileAt) (rev out : List TileAt)
    (ht : cleanList query e ts) (hr : cleanList query e rev)
    (ho : shearAux y previous rev ts = some out) : cleanList query e out := by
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
        (shearStep_clean query e hbridge y previous rev t next hr (ht t (by simp)) hs) ho

/-- Generic writer exclusion follows relabelling and shear without reducing
any concrete word or executable output. This exposes the source invariant for
namespace-disjoint consumers beyond the selected reader inputs. -/
theorem writer_no_label_of_disjoint (query : String) (e : Direction 3)
    (bits : List Bool) (ox y : Int) (launch : String) (out : List TileAt)
    (hprefix : ∀ g, prefixLabel "DRP7" g ≠ query)
    (hbridge : ∀ g k, bridgeLabel g k ≠ query)
    (hlaunch : launch ≠ query) (hw : writer bits ox y launch = some out) :
    ∀ a ∈ out, a.2 e ≠ some query := by
  have hc : cleanList query e ((passTiles bits ox y launch).map (relabel7 launch)) := by
    intro a ha
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
    exact relabel7_clean query e hprefix launch hlaunch u
  simp only [writer, shear] at hw
  exact shearAux_clean query e hbridge y _ none [] out hc (by simp [cleanList]) hw

/-- The old source writer excludes any query outside its relabel, bridge,
and preserved-launch grammar. No source-list evaluation is required. -/
theorem old_fibre_empty_of_disjoint (query : String) (e : Direction 3)
    (hprefix : ∀ g, prefixLabel "DRP7" g ≠ query)
    (hbridge : ∀ g k, bridgeLabel g k ≠ query)
    (hlaunch : DRPString.oldLaunch false ≠ query) :
    Z10BStructuralDrop.oldFamily.fibre e (some query) = ∅ := by
  have h := writer_no_label_of_disjoint query e Z10BStructuralWords.oldWord
    (Z10BStructuralDrop.sourceOrigin Z10BStructuralWords.oldWord) 0
    (DRPString.oldLaunch false) Z10BStructuralDrop.oldTiles
    hprefix hbridge hlaunch Z10BStructuralDrop.old_writer_eq
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs, hf⟩ := Family.mem_fibre.mp ht
  obtain ⟨q, hq⟩ := (Z10BStructuralDrop.mem_old_stock t).mp hs
  exact h (q, t) hq hf

/-- The private source writer excludes any query distinct from its preserved
launch and its outer namespace. This only inverts the private label map. -/
theorem private_fibre_empty_of_disjoint (query : String) (e : Direction 3)
    (hlaunch : DRPString.portLabel ≠ query)
    (hprivate : ∀ g, "DRP7_Q6SER_PRIVATE:" ++ g ≠ query) :
    Z10BStructuralDrop.privateFamily.fibre e (some query) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs, hf⟩ := Family.mem_fibre.mp ht
  obtain ⟨q, hq⟩ := (Z10BStructuralDrop.mem_private_stock t).mp hs
  obtain ⟨u, _, hu⟩ := List.mem_map.mp hq
  cases hu
  change (u.2 e).map (fun l => if l = DRPString.portLabel then l
    else "DRP7_Q6SER_PRIVATE:" ++ l) = some query at hf
  obtain ⟨g, _, hg⟩ := Option.map_eq_some_iff.mp hf
  split_ifs at hg with he
  · exact hlaunch (he ▸ hg)
  · exact hprivate g hg

private theorem namespace_ne (s : State) (k : Input) (g : String)
    (hc : g.toList[0]? ≠ some 'c') (hz : g.toList[0]? ≠ some 'z') :
    g ≠ Q6StructuralSpelling.labelSpell (inputLabel s k) := by
  intro he
  unfold inputLabel at he
  split_ifs at he
  · apply hz
    have h := congrArg (fun a : String => a.toList[0]?) he
    (try dsimp only [Q6StructuralSpelling.labelSpell] at h ⊢)
    simpa [String.toList_append] using h
  · apply hc
    have h := congrArg (fun a : String => a.toList[0]?) he
    cases k <;> ((try dsimp only [rawInput, Q6StructuralSpelling.labelSpell, Q6StructuralSpelling.northPortSpell, Q6StructuralSpelling.northBase] at h ⊢); simpa [String.toList_append] using h)

private theorem bridge_ne (s : State) (k : Input) (g : String) (i : Nat) :
    bridgeLabel g i ≠ Q6StructuralSpelling.labelSpell (inputLabel s k) := by
  apply namespace_ne <;> ((try dsimp only [bridgeLabel]); try simp [String.toList_append])

private theorem prefix_ne (s : State) (k : Input) (g : String) :
    prefixLabel "DRP7" g ≠ Q6StructuralSpelling.labelSpell (inputLabel s k) := by
  intro he
  unfold prefixLabel inputLabel at he
  split_ifs at he
  all_goals first
    | (have h := congrArg (fun a : String => a.toList[0]?) he
       cases k <;> ((try dsimp only [rawInput, Q6StructuralSpelling.labelSpell, Q6StructuralSpelling.northPortSpell, Q6StructuralSpelling.northBase] at h ⊢); simpa [String.toList_append] using h))
    | (have h := congrArg (fun a : String => a.toList[7]?) he
       cases k <;> ((try dsimp only [rawInput, Q6StructuralSpelling.labelSpell, Q6StructuralSpelling.northPortSpell, Q6StructuralSpelling.northBase] at h ⊢); simpa [String.toList_append] using h))

private theorem old_launch_ne (s : State) (k : Input) :
    DRPString.oldLaunch false ≠ Q6StructuralSpelling.labelSpell (inputLabel s k) := by
  intro he
  unfold inputLabel at he
  split_ifs at he
  all_goals first
    | (have h := congrArg (fun a : String => a.toList[0]?) he
       cases k <;> ((try dsimp only [DRPString.oldLaunch, rawInput, Q6StructuralSpelling.labelSpell, Q6StructuralSpelling.northPortSpell, Q6StructuralSpelling.northBase] at h ⊢); simpa [String.toList_append] using h))
    | (have h := congrArg (fun a : String => a.toList[7]?) he
       cases k <;> ((try dsimp only [DRPString.oldLaunch, rawInput, Q6StructuralSpelling.labelSpell, Q6StructuralSpelling.northPortSpell, Q6StructuralSpelling.northBase] at h ⊢); simpa [String.toList_append] using h))

private theorem public_launch_ne (s : State) (k : Input) :
    DRPString.portLabel ≠ Q6StructuralSpelling.labelSpell (inputLabel s k) := by
  intro he
  unfold inputLabel at he
  split_ifs at he
  all_goals first
    | (have h := congrArg (fun a : String => a.toList[0]?) he
       cases k <;> ((try dsimp only [DRPString.portLabel, rawInput, Q6StructuralSpelling.labelSpell, Q6StructuralSpelling.northPortSpell, Q6StructuralSpelling.northBase] at h ⊢); simpa [String.toList_append] using h))
    | (have h := congrArg (fun a : String => a.toList[26]?) he
       cases k <;> ((try dsimp only [DRPString.portLabel, rawInput, Q6StructuralSpelling.labelSpell, Q6StructuralSpelling.northPortSpell, Q6StructuralSpelling.northBase] at h ⊢); simpa [String.toList_append] using h))

/-- Every face of the old writer excludes selected reader inputs by the
relabel/shear invariant, including the preserved old launch. -/
theorem old_input_empty (s : State) (k : Input) (e : Direction 3) :
    Z10BStructuralDrop.oldFamily.fibre e (some (Q6StructuralSpelling.labelSpell (inputLabel s k))) = ∅ := by
  let query := Q6StructuralSpelling.labelSpell (inputLabel s k)
  have hc : cleanList query e ((passTiles Z10BStructuralWords.oldWord
      (Z10BStructuralDrop.sourceOrigin Z10BStructuralWords.oldWord) 0
      (DRPString.oldLaunch false)).map (relabel7 (DRPString.oldLaunch false))) := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact relabel7_clean query e (prefix_ne s k) _ (old_launch_ne s k) u
  have hw := Z10BStructuralDrop.old_writer_eq
  simp only [writer, shear] at hw
  have h := shearAux_clean query e (bridge_ne s k) 0 _ none []
    Z10BStructuralDrop.oldTiles hc (by simp [cleanList]) hw
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,hf⟩ := Family.mem_fibre.mp ht
  obtain ⟨q,hq⟩ := (Z10BStructuralDrop.mem_old_stock t).mp hs
  exact h (q,t) hq hf

/-- The outer private patch excludes every selected reader input without
needing to inspect the writer's source rows. Its launch exception is LO3. -/
theorem private_input_empty (s : State) (k : Input) (e : Direction 3) :
    Z10BStructuralDrop.privateFamily.fibre e (some (Q6StructuralSpelling.labelSpell (inputLabel s k))) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,hf⟩ := Family.mem_fibre.mp ht
  obtain ⟨q,hq⟩ := (Z10BStructuralDrop.mem_private_stock t).mp hs
  obtain ⟨u,hu,he⟩ := List.mem_map.mp hq
  cases he
  change (u.2 e).map (fun l => if l = DRPString.portLabel then l
    else "DRP7_Q6SER_PRIVATE:" ++ l) = some (Q6StructuralSpelling.labelSpell (inputLabel s k)) at hf
  cases he : u.2 e with
  | none => simp [he] at hf
  | some g =>
    simp only [he, Option.map_some, Option.some.injEq] at hf
    split_ifs at hf with hg
    · exact public_launch_ne s k (hg ▸ hf)
    · exact namespace_ne s k ("DRP7_Q6SER_PRIVATE:" ++ g)
        (by simp [String.toList_append]) (by simp [String.toList_append]) hf

/-- The actual union of both writers has no receiver for any of the five
selected reader input constructors, on any face. -/
theorem drop_input_empty (s : State) (k : Input) (e : Direction 3) :
    Z10BStructuralDrop.family.fibre e (some (Q6StructuralSpelling.labelSpell (inputLabel s k))) = ∅ := by
  simp [Z10BStructuralDrop.family, Family.fibre_union, old_input_empty, private_input_empty]

#print axioms drop_input_empty
end Tile.Section4.U4.Z10BStructuralReaderDrop
