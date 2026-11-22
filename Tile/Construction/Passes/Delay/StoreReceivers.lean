/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.Receivers

@[expose] public section


/-! Source-role classification of the complete typed DELAY store entry. -/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StoreReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.Reader
open Tile.Construction.Passes.Delay.Guide
open Tile.Construction.Passes.Delay.Store
open Tile.Construction.Passes.Delay.Return
open Tile.Construction.Passes.Delay.Station

/-- The reader-to-store source wire. -/
def isSALabel : Tile.Construction.Passes.Delay.Core.Label → Bool
  | .north _ (.sa ..) => true
  | _ => false

/-- A source piece without the store-entry wire on any face. -/
def NoSA (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) : Prop :=
  ∀ (e : Direction 3) (g : Tile.Construction.Passes.Delay.Core.Label),
    isSALabel g = true → t e ≠ some g

private theorem saLabel_ne (l g : Tile.Construction.Passes.Delay.Core.Label)
    (hl : isSALabel l = false) (hg : isSALabel g = true) : l ≠ g := by
  intro he
  rw [← he, hl] at hg
  contradiction

private theorem saLabel_false {l g : Tile.Construction.Passes.Delay.Core.Label}
    (he : some l = some g) (hl : isSALabel l = false)
    (hg : isSALabel g = true) : False :=
  saLabel_ne l g hl hg (Option.some.inj he)

private theorem noSA_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Tile.Construction.Passes.Delay.Core.Label)
    (h₁ : isSALabel g₁ = false) (h₂ : isSALabel g₂ = false) :
    NoSA (tile2 d₁ g₁ d₂ g₂) := by
  intro e g hg he
  simp only [tile2] at he
  split_ifs at he <;> simp_all

theorem noSA_guideTile (μ : Mode) (p : Parity) (s : DState)
    (i : Fin 63) : NoSA (guideTile μ p s i) := by
  intro e g hg
  intro he
  simp only [guideTile] at he
  split_ifs at he <;> first
    | exact saLabel_false he rfl hg
    | contradiction

theorem noSA_guidePiece (μ : Mode) (p : Parity) (s : DState)
    (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ guidePiece μ p s) : NoSA x.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noSA_guideTile μ p s i

private theorem noSA_startSecondTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoSA (startSecondTile μ p s b) := by
  unfold startSecondTile
  apply noSA_tile2 <;> simp [isSALabel]

private theorem noSA_bridgeStartTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoSA (bridgeStartTile μ p s b) := by
  unfold bridgeStartTile
  apply noSA_tile2 <;> simp [isSALabel]

private theorem noSA_northCornerTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoSA (northCornerTile μ p s b) := by
  unfold northCornerTile
  apply noSA_tile2 <;> simp [isSALabel]

private theorem noSA_northRunTile (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (i : Fin (northRunCount b (delta s b).1)) :
    NoSA (northRunTile μ p s b i) := by
  unfold northRunTile
  apply noSA_tile2 <;> simp [isSALabel]

private theorem noSA_evenTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenTerminal μ p s b, NoSA x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals apply noSA_tile2 <;> simp [isSALabel]

private theorem noSA_oddTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddTerminal μ p s b, NoSA x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply noSA_tile2 <;> simp [isSALabel]

private theorem noSA_returnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoSA (returnTile μ p s b i) := by
  intro e g hg
  intro he
  simp only [returnTile] at he
  split_ifs at he <;> first
    | exact saLabel_false he rfl hg
    | contradiction

private theorem noSA_changedReturnTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (i : Fin (returnPoints p (delta s b).1).length) :
    NoSA (changedReturnTile μ p s b i) := by
  intro e g hg
  intro he
  simp only [changedReturnTile] at he
  split_ifs at he <;> try { exact saLabel_false he rfl hg } <;> try contradiction
  exact noSA_returnTile μ p s b i e g hg he

private theorem noSA_changedLoTile (μ : Mode) (p : Parity) (s : DState)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : NoSA t) : NoSA (changedLoTile μ p s b q t) := by
  intro e g hg
  intro he
  simp only [changedLoTile] at he
  split_ifs at he <;> try { exact saLabel_false he rfl hg } <;> try contradiction
  exact ht e g hg he

private theorem noSA_evenLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ evenLoTail μ p s b, NoSA x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals apply noSA_tile2 <;> simp [isSALabel]

private theorem noSA_oddLoTail (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ oddLoTail μ p s b, NoSA x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  apply noSA_tile2 <;> simp [isSALabel]

theorem noSA_nativeReturnPath (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPath μ p s b, NoSA x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (delta s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noSA_changedReturnTile μ p s b i
    · apply noSA_tile2 <;> simp [isSALabel]
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noSA_changedReturnTile μ p s b i

theorem noSA_nativeReturnPiece (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∀ x ∈ nativeReturnPiece μ p s b, NoSA x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noSA_nativeReturnPath μ p s b x hpath
  · obtain ⟨⟨q,t⟩,hraw,rfl⟩ := List.mem_map.mp htail
    have ht : NoSA t := by
      cases p
      · exact noSA_evenLoTail μ .even s b (q,t) (by simpa using hraw)
      · exact noSA_oddLoTail μ .odd s b (q,t) (by simpa using hraw)
    exact noSA_changedLoTile μ p s b q t ht

theorem noSA_forkTile (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    NoSA (forkTile μ p s b) := by
  intro e g hg
  intro he
  simp only [forkTile] at he
  split_ifs at he <;> first
    | exact saLabel_false he rfl hg
    | contradiction

open Tile.Construction.Passes.Delay.StructuralRouteGeometry
open Tile.Construction.Passes.Delay.StructuralRoutePrefix
open Tile.Construction.Passes.Delay.StructuralRouteContinuation
open Tile.Construction.Passes.Delay.StructuralRouteRoles
open Tile.Construction.Passes.Delay.StructuralSerialReceivers
open Tile.Construction.Passes.Delay.Inventory

/-- Keyed route source roles have no store-entry label. -/
theorem noSA_roleTile (μ : Mode) (p : Parity) (k : DKey)
    (r : Tile.Construction.Passes.Delay.StructuralRouteRoles.Role k) : NoSA (roleTile μ p k r) := by
  intro e g hg
  have exclude : ∀ l, isSALabel l = false → l ≠ g := by
    intro l hl he
    subst g
    simp_all
  cases r with
  | «prefix» i =>
    apply serialTile_ne_face
    · exact exclude _ rfl
    · intro n; apply exclude; cases k <;> rfl
    · intro d l hf hd
      cases k with
      | idle phase => simp [prefixFinal] at hf; obtain ⟨rfl, rfl⟩ := hf; exact exclude _ rfl
      | deposit phase bit first final =>
        cases final <;> simp [prefixFinal] at hf <;> obtain ⟨rfl, rfl⟩ := hf <;> exact exclude _ rfl
      | dormant => simp [prefixFinal] at hf
  | tailFork h =>
    intro he
    simp only [roleTile, tailForkTile] at he
    split_ifs at he <;> first
    | exact saLabel_false he rfl hg
    | contradiction
  | middleFork h =>
    intro he
    simp only [roleTile, middleForkTile] at he
    split_ifs at he <;> first
    | exact saLabel_false he rfl hg
    | contradiction
  | lowerFirst h i =>
    exact serialTile_ne_face (lowerPoints 31 0 true) (31,8,5)
      (.route μ p k (.lowerStart true)) (fun n => .route μ p k (.lowerEdge true n))
      (some (xm, .west ⟨μ,p,k,.entrance⟩)) i g e
      (exclude _ rfl) (fun _ => exclude _ rfl)
      (by intro d l hf hd; cases hf; exact exclude _ rfl)
  | lowerMiddle h i =>
    exact serialTile_ne_face (lowerPoints 31 0 false) (31,8,5)
      (.route μ p k (.lowerStart false)) (fun n => .route μ p k (.lowerEdge false n))
      (some (xm, .west ⟨μ,p,k,.entrance⟩)) i g e
      (exclude _ rfl) (fun _ => exclude _ rfl)
      (by intro d l hf hd; cases hf; exact exclude _ rfl)
  | west h i =>
    intro he
    simp only [roleTile, Tile.Construction.Passes.Delay.StructuralRouteContinuation.westTile] at he
    cases hw : Tile.Construction.Passes.Delay.West.westTile μ p k i e with
    | none => simp [hw] at he
    | some w =>
      simp only [hw, Option.map_some] at he
      exact saLabel_false he rfl hg
  | head h i =>
    apply serialTile_ne_face (headPoints (-1) 0) (-1,8,5)
      (.route μ p k .upperStart) (fun n => .route μ p k (.headEdge n))
      (some (zp, nextLaunch μ p k)) i g e
    · exact exclude _ rfl
    · intro n; exact exclude _ rfl
    · intro d l hf hd
      cases hf
      exact exclude _ rfl

/-- The raw store source has one entry occurrence; all other source roles
exclude SA on every face. The position is retained for the north17 patch. -/
theorem rawStore_origin (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ rawStorePiece μ p s b) :
    x = (pos 0 (sourceStartY b) 0, startTile μ p s b) ∨ NoSA x.2 := by
  simp only [rawStorePiece, List.mem_append] at hx
  rcases hx with (hstart | hrun) | hterm
  · rcases hstart with (hfirst | hsecond) | hrest
    · exact Or.inl (by simpa only [List.mem_singleton] using hfirst)
    · right
      cases p
      · simp at hsecond
      · simp only [beq_self_eq_true, ↓reduceIte, List.mem_singleton] at hsecond
        subst x
        exact noSA_startSecondTile μ .odd s b
    · right
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrest
      rcases hrest with rfl | rfl
      · exact noSA_bridgeStartTile μ p s b
      · exact noSA_northCornerTile μ p s b
  · right
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hrun
    exact noSA_northRunTile μ p s b i
  · right
    cases p
    · exact noSA_evenTerminal μ .even s b x (by simpa using hterm)
    · exact noSA_oddTerminal μ .odd s b x (by simpa using hterm)

/-- North17 edits affect only vertical faces, so the SA receiver face is
unchanged at every raw store position. -/
theorem changedStore_xp (μ : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :
    changedStoreTile μ p s b q t xp = t xp := by
  simp [changedStoreTile, xp, yp, ym]

/-- The entry cell lies on layer zero; the north17 store patch acts on
layer two. Thus the entire physical entry tile is preserved. -/
theorem changedStore_entry (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    changedStoreTile μ p s b (pos 0 (sourceStartY b) 0) (startTile μ p s b) =
      startTile μ p s b := by
  have hne (x y : Int) : pos 0 (sourceStartY b) 0 ≠ pos x y 2 := by
    intro he
    have hz := congrFun he 2
    change (0 : Int) = 2 at hz
    omega
  funext e
  simp [changedStoreTile, hne]

/-- The SA source wire retains the complete current station parameters. -/
theorem start_receiver_sa (μ μ' : Mode) (p p' : Parity) (s s' : DState)
    (b b' : Bool)
    (hf : startTile μ' p' s' b' xp = some (.north μ (.sa p s b))) :
    μ' = μ ∧ p' = p ∧ s' = s ∧ b' = b := by
  have h : some (Tile.Construction.Passes.Delay.Core.Label.north μ' (.sa p' s' b')) =
      some (.north μ (.sa p s b)) := by
    cases p' <;> simpa [startTile, tile2, xp] using hf
  simpa using h

/-- Classification of a translated raw member uses the retained layer-zero
position to remove the native patch after the SA face fixes its parameters. -/
theorem translatedStore_receiver_sa (μ μ' : Mode) (p p' : Parity)
    (s s' : DState) (b b' : Bool) (q : Position 3)
    (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hraw : (q,t) ∈ rawStorePiece μ' p' s' b')
    (hf : changedStoreTile μ' p' s' b' q t xp = some (.north μ (.sa p s b))) :
    changedStoreTile μ' p' s' b' q t = startTile μ p s b := by
  rw [changedStore_xp] at hf
  rcases rawStore_origin μ' p' s' b' (q,t) hraw with he | hn
  · have hq := congrArg Prod.fst he
    have ht := congrArg Prod.snd he
    change q = pos 0 (sourceStartY b') 0 at hq
    change t = startTile μ' p' s' b' at ht
    subst q; subst t
    obtain ⟨rfl,rfl,rfl,rfl⟩ := start_receiver_sa μ μ' p p' s s' b b' hf
    exact changedStore_entry _ _ _ _
  · exact False.elim (hn xp (.north μ (.sa p s b)) rfl hf)

/-- Native bridge insertion does not add SA receivers. -/
theorem nativeStore_receiver_sa (μ μ' : Mode) (p p' : Parity)
    (s s' : DState) (b b' : Bool)
    (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ nativeStorePiece μ' p' s' b')
    (hf : x.2 xp = some (.north μ (.sa p s b))) : x.2 = startTile μ p s b := by
  obtain ⟨⟨q,t⟩,hraw,hpart⟩ := List.mem_flatMap.mp hx
  by_cases hbridge : q = pos (storeX p') (sourceStoreY (delta s' b').1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hpart
    rcases hpart with rfl | rfl
    · simp [storeBridge, tile2, xp, ym, yp] at hf
    · exact translatedStore_receiver_sa μ μ' p p' s s' b b' _ t (by simpa only [hbridge] using hraw)
        hf
  · simp only [hbridge, ↓reduceIte, List.mem_singleton] at hpart
    subst x
    exact translatedStore_receiver_sa μ μ' p p' s s' b b' q t hraw hf

/-- Reader SA labels are emitted on xm and never received on xp. -/
theorem reader_noSA_xp (μ μ' : Mode) (p p' : Parity) (s s' : DState)
    (b b' : Bool) (r : Tile.Construction.Passes.Delay.Reader.Role) :
    readerTile μ' p' s' b' r xp ≠ some (.north μ (.sa p s b)) := by
  cases b' <;> cases r <;> simp [readerTile, xp, xm, ym, yp, zp, zm]

/-- Only the native store component of a station receives SA on xp. -/
theorem station_receiver_sa (μ μ' : Mode) (p p' : Parity)
    (s s' : DState) (b b' : Bool)
    (x : Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hx : x ∈ stationPiece μ' p' s' b')
    (hf : x.2 xp = some (.north μ (.sa p s b))) : x.2 = startTile μ p s b := by
  simp only [stationPiece, nativeStationPiece, List.mem_append, List.mem_singleton] at hx
  rcases hx with (((hr | hs) | ht) | hg) | hfork
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp hr
    exact False.elim (reader_noSA_xp μ μ' p p' s s' b b' r hf)
  · exact nativeStore_receiver_sa μ μ' p p' s s' b b' x hs hf
  · exact False.elim (noSA_nativeReturnPiece μ' p' s' b' x ht xp _ rfl hf)
  · exact False.elim (noSA_guidePiece μ' p' (delta s' b').2 x hg xp _ rfl hf)
  · subst x
    exact False.elim (noSA_forkTile μ' p' s' b' xp _ rfl hf)

/-- The unchanged entry tile occurs in the native store path. -/
theorem startTile_mem_nativeStore (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    ∃ q, (q, startTile μ p s b) ∈ nativeStorePiece μ p s b := by
  refine ⟨northShift (sourceStoreY (delta s b).1) (pos 0 (sourceStartY b) 0), ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨(pos 0 (sourceStartY b) 0, startTile μ p s b), ?_, ?_⟩
  · simp [rawStorePiece]
  · simp only [changedStore_entry]
    split_ifs <;> simp

/-- The complete typed joint DELAY family has exactly the source startTile
receiver for the reader-to-store SA wire. -/
theorem delayFamily_store_sa_fibre (μ : Mode) (p : Parity) (s : DState) (b : Bool) :
    delayFamily.fibre xp (some (.north μ (.sa p s b))) = {startTile μ p s b} := by
  ext t
  rw [Tile.Construction.Family.Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    rcases (mem_delayFamily_stock_iff t).mp ht with hs | hr
    · obtain ⟨μ',p',s',b',q,hq⟩ := (mem_stationFamily_stock_iff t).mp hs
      exact Finset.mem_singleton.mpr (station_receiver_sa μ μ' p p' s s' b b' (q,t) hq hf)
    · obtain ⟨⟨⟨μ',p',s'⟩,r⟩,hr⟩ := Tile.Construction.Family.Family.mem_stock.mp hr
      change roleTile μ' p' (keyOf s'.val) r = t at hr
      subst t
      exact False.elim (noSA_roleTile μ' p' (keyOf s'.val) r xp _ rfl hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    refine ⟨(mem_delayFamily_stock_iff _).mpr (Or.inl ?_), ?_⟩
    · apply (mem_stationFamily_stock_iff _).mpr
      obtain ⟨q,hq⟩ := startTile_mem_nativeStore μ p s b
      refine ⟨μ,p,s,b,q,?_⟩
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ hq)))
    · cases p <;> simp [startTile, tile2, xp]

#check delayFamily_store_sa_fibre
#print axioms delayFamily_store_sa_fibre

end Tile.Construction.Passes.Delay.StoreReceivers
