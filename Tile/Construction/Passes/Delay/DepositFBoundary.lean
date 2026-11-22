/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.DepositSignature
public import Tile.Construction.Passes.Delay.DepositTravelBoundary

@[expose] public section


/-! Complete DELAY-component String boundary fibres and deletion signatures,
with generic direction-indexed shear support for the later LFT component.
This module makes no whole-F or whole-catalog classification claim. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.DepositFBoundary
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.DepositProbeTailBoundary
open Tile.Construction.Passes.Delay.DepositCatalogForeign
open Tile.Construction.Passes.Delay.DepositCatalogSources
open Tile.Construction.Passes.Delay.DepositPrefixForeign

/-- Query exclusion on every source face, and TRAVEL-gate exclusion only
on the downward receiver face. All physical query/source frames are retained. -/
def BoundarySafe (e : Direction 3) (s : String) : Prop :=
  (∀ (q : Query) (j k : Fin 4), framedQuery q j ≠ Tile.Construction.Labels.SourceSpell.frame s k) ∧
  (e = zm → ∀ (μ : Mode) (p : Parity) (j k : Fin 4),
    Tile.Construction.Family.F0DelayTagged.render (Tile.Construction.Family.F0DelayTagged.gateBase μ
        p,j) ≠ Tile.Construction.Labels.SourceSpell.frame s k)

theorem boundarySafe_separated (e : Direction 3) (s : String) (hs : Separated s) :
    BoundarySafe e s := ⟨hs.1,fun _ => hs.2⟩

theorem boundarySafe_head (e : Direction 3) (s : String)
    (hs : Tile.Construction.Passes.Delay.DepositPrefixForeign.Head s) :
    BoundarySafe e s := boundarySafe_separated e s (head_separated s hs)

def FaceIn (P : Direction 3 → String → Prop) (t : PhysicalTile 3 String) : Prop :=
  ∀ (e : Direction 3) (s : String), t e = some s → P e s

def MovesIn (P : Direction 3 → String → Prop) (xs :
    List Tile.Construction.Passes.Lift.Lft1Shear.Move) : Prop :=
  ∀ m ∈ xs, FaceIn P m.2

theorem movesIn_nil (P : Direction 3 → String → Prop) : MovesIn P [] := by
  intro m hm
  simp at hm

theorem movesIn_cons (P : Direction 3 → String → Prop)
    (a : Tile.Construction.Passes.Lift.Lft1Shear.Move)
    (xs : List Tile.Construction.Passes.Lift.Lft1Shear.Move) : MovesIn P (a :: xs) ↔ FaceIn P a.2 ∧
        MovesIn P xs := by
  constructor
  · intro h
    exact ⟨h a (by simp),fun m hm => h m (List.mem_cons_of_mem _ hm)⟩
  · rintro ⟨ha,hxs⟩ m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ha
    · exact hxs m hm

theorem movesIn_append (P : Direction 3 → String → Prop)
    (xs ys : List Tile.Construction.Passes.Lift.Lft1Shear.Move) :
    MovesIn P (xs ++ ys) ↔ MovesIn P xs ∧ MovesIn P ys := by
  constructor
  · intro h
    exact ⟨fun m hm => h m (List.mem_append_left _ hm),
      fun m hm => h m (List.mem_append_right _ hm)⟩
  · rintro ⟨hx,hy⟩ m hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hx m hm
    · exact hy m hm

theorem faceIn_setSome (P : Direction 3 → String → Prop) (t : PhysicalTile 3 String)
    (d : Direction 3) (s : String) (ht : FaceIn P t) (hs : P d s) :
    FaceIn P (Tile.Construction.Passes.Lift.Lft1Shear.setFace t d (some s)) := by
  intro e g h
  unfold Tile.Construction.Passes.Lift.Lft1Shear.setFace at h
  split_ifs at h with he
  · subst e
    cases h
    exact hs
  · exact ht e g h

theorem faceIn_setNone (P : Direction 3 → String → Prop) (t : PhysicalTile 3 String)
    (d : Direction 3) (ht : FaceIn P t) :
    FaceIn P (Tile.Construction.Passes.Lift.Lft1Shear.setFace t d none) := by
  intro e g h
  unfold Tile.Construction.Passes.Lift.Lft1Shear.setFace at h
  split at h
  · cases h
  · exact ht e g h

theorem faceIn_beforeBridge (P : Direction 3 → String → Prop)
    (hprivate : ∀ e g k, P e (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel g k))
    (a : Tile.Construction.Passes.Lift.Lft1Shear.Move) (g : String) (up : Bool)
        (ha : FaceIn P a.2) :
    FaceIn P (Tile.Construction.Passes.Lift.Lft1Shear.beforeBridge a g up).2 :=
  faceIn_setSome P a.2 _ _ ha (hprivate _ _ _)

theorem faceIn_afterBridge (P : Direction 3 → String → Prop)
    (hprivate : ∀ e g k, P e (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel g k))
    (a : Tile.Construction.Passes.Lift.Lft1Shear.Move) (g : String) (up : Bool)
        (ha : FaceIn P a.2) :
    FaceIn P (Tile.Construction.Passes.Lift.Lft1Shear.afterBridge a g up).2 :=
  faceIn_setSome P _ _ _ (faceIn_setNone P a.2 _ ha) (hprivate _ _ _)

theorem faceIn_bridgeTile (P : Direction 3 → String → Prop)
    (hprivate : ∀ e g k, P e (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel g k))
    (g : String) (up : Bool) (k : Fin 7) :
        FaceIn P (Tile.Construction.Passes.Lift.Lft1Shear.bridgeTile g up k) := by
  intro e s h
  unfold Tile.Construction.Passes.Lift.Lft1Shear.bridgeTile at h
  split_ifs at h <;> cases h <;> exact hprivate _ _ _

theorem movesIn_bridgeMoves (P : Direction 3 → String → Prop)
    (hprivate : ∀ e g k, P e (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel g k))
    (a b : Tile.Construction.Passes.Lift.Lft1Shear.Move) (g : String) (up : Bool) :
    MovesIn P (Tile.Construction.Passes.Lift.Lft1Shear.bridgeMoves a b g up) := by
  intro m hm
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hm
  exact faceIn_bridgeTile P hprivate g up k

/-- The carried previous tile may already contain an incoming bridge edit.
The invariant therefore concerns that actual tile, not only oldPrev. -/
theorem shearGo_preserves (P : Direction 3 → String → Prop)
    (hprivate : ∀ e g k, P e (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel g k))
    (oldPrev shiftedPrev : Tile.Construction.Passes.Lift.Lft1Shear.Move)
        (xs : List Tile.Construction.Passes.Lift.Lft1Shear.Move)
    (hprev : FaceIn P shiftedPrev.2) (hxs : MovesIn P xs) :
    MovesIn P (Tile.Construction.Passes.Lift.Lft1Shear.shearGo oldPrev shiftedPrev xs) := by
  induction xs generalizing oldPrev shiftedPrev with
  | nil =>
    exact (movesIn_cons P shiftedPrev []).mpr ⟨hprev,movesIn_nil P⟩
  | cons cur rest ih =>
    obtain ⟨hcur,hrest⟩ := (movesIn_cons P cur rest).mp hxs
    simp only [Tile.Construction.Passes.Lift.Lft1Shear.shearGo]
    split_ifs
    · apply (movesIn_cons P _ _).mpr
      refine ⟨faceIn_beforeBridge P hprivate _ _ _ hprev,?_⟩
      apply (movesIn_append P _ _).mpr
      exact ⟨movesIn_bridgeMoves P hprivate _ _ _ _,
        ih _ _ (faceIn_afterBridge P hprivate _ _ _ hcur) hrest⟩
    · apply (movesIn_cons P _ _).mpr
      refine ⟨faceIn_beforeBridge P hprivate _ _ _ hprev,?_⟩
      apply (movesIn_append P _ _).mpr
      exact ⟨movesIn_bridgeMoves P hprivate _ _ _ _,
        ih _ _ (faceIn_afterBridge P hprivate _ _ _ hcur) hrest⟩
    · exact (movesIn_cons P _ _).mpr ⟨hprev,ih _ _ hcur hrest⟩

theorem shearMoves_preserves (P : Direction 3 → String → Prop)
    (hprivate : ∀ e g k, P e (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel g k))
    (xs : List Tile.Construction.Passes.Lift.Lft1Shear.Move) (hxs : MovesIn P xs) :
    MovesIn P (Tile.Construction.Passes.Lift.Lft1Shear.shearMoves xs) := by
  cases xs with
  | nil => exact movesIn_nil P
  | cons a rest =>
    obtain ⟨ha,hr⟩ := (movesIn_cons P a rest).mp hxs
    exact shearGo_preserves P hprivate a (Tile.Construction.Passes.Lift.Lft1Shear.shifted a) rest ha
        hr

theorem setLastLaunch_preserves (P : Direction 3 → String → Prop)
    (xs : List Tile.Construction.Passes.Lift.Lft1Shear.Move) (s : String) (hs : P zp s)
        (hxs : MovesIn P xs) :
    MovesIn P (Tile.Construction.Passes.Lift.CopyFamily.setLastLaunch xs s) := by
  induction xs with
  | nil => exact movesIn_nil P
  | cons a rest ih =>
    obtain ⟨ha,hr⟩ := (movesIn_cons P a rest).mp hxs
    cases rest with
    | nil =>
      exact (movesIn_cons P _ []).mpr
        ⟨faceIn_setSome P a.2 zp s ha hs,movesIn_nil P⟩
    | cons b tail => exact (movesIn_cons P a _).mpr ⟨ha,ih hr⟩

theorem shear_private_safe (e : Direction 3) (g : String) (k : Nat) :
    BoundarySafe e (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel g k) := by
  apply boundarySafe_head
  dsimp only [Tile.Construction.Passes.Lift.Lft1Shear.shearLabel]
  q6foreign_head_tac

theorem boundarySafe_shear (xs : List Tile.Construction.Passes.Lift.Lft1Shear.Move)
    (hxs : MovesIn BoundarySafe xs) :
    MovesIn BoundarySafe (Tile.Construction.Passes.Lift.Lft1Shear.shearMoves xs) :=
  shearMoves_preserves BoundarySafe shear_private_safe xs hxs

theorem typed_prefix_no_dormant (μ ν : Mode) (p q : Parity) (k : DKey) (s : DState)
    (i : Fin (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints 31 0 k).length)
        (e : Direction 3) :
    Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile μ p k 31 0 i e ≠
      some (.resetStart ν q (.dormant s)) := by
  apply Tile.Construction.Passes.Delay.StructuralSerialReceivers.serialTile_ne_label
    (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints 31 0 k) (31,1,0)
    (.resetStart μ p (.live k)) (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge μ p
        k)
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal μ p k) i
        (.resetStart ν q (.dormant s))
  · simp
  · intro n
    cases k <;> simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge]
  · intro d l hf he
    cases k with
    | idle ph => cases hf; cases he
    | dormant => cases hf
    | deposit ph bit first final =>
      cases final <;> simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal]
                          at hf <;>
        cases hf <;> cases he

/-- No dormant token is a live prefix input; the source station's dormant
reset emission is on yp, outside this receiving face. -/
theorem typed_dormant_reset_empty (μ : Mode) (p : Parity) (s : DState) :
    Tile.Construction.Passes.Delay.Inventory.delayFamily.fibre ym
        (some (.resetStart μ p (.dormant s))) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  rcases Tile.Construction.Passes.Delay.ExitReceivers.exit_wire_source t hs ym (Or.inr rfl)
    (.resetStart μ p (.dormant s)) rfl hf with
    ⟨ν,q,u,b,r,rfl⟩ | ⟨ν,q,u,i,rfl⟩
  · cases r <;> simp only [Tile.Construction.Passes.Delay.Reader.readerTile] at hf <;>
      split_ifs at hf <;> simp_all
  · exact typed_prefix_no_dormant ν μ q p (keyOf u.val) s i ym hf

def OtherDly : Tile.Construction.Passes.Delay.Core.Label → Prop
  | .north .. | .guide .. | .excursion .. | .west .. => True
  | .route _ _ _ .tailFork | .route _ _ _ (.excursionEdge _) => False
  | .route .. => True
  | _ => False

theorem dly_state_prefix (s : DState) : SourcePrefix "DLY."
    (Tile.Construction.Passes.Delay.Control.stateName s) := by
  unfold Tile.Construction.Passes.Delay.Control.stateName
  cases hv : s.val <;> source_prefix_tac

theorem dly_lo_head (μ : Mode) (p : Parity) (s : DState) (n : Nat) :
    Head (Tile.Construction.Passes.Delay.NorthSpelling.spell μ (.lo p s n)) := by
  obtain ⟨tail,ht⟩ := sourcePrefix_factor _ _ (dly_state_prefix s)
  have he : (Parity.even == Parity.even) = true := rfl
  have ho : (Parity.odd == Parity.even) = false := rfl
  cases p <;> dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
    Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
        Tile.Construction.Passes.Delay.NorthSpelling.northBase]
  all_goals simp only [Tile.Construction.Passes.Delay.Control.sourceStateName,he,ho,↓reduceIte,ht,
    Tile.Construction.Passes.Delay.WestSpelling.paritySpell]
  all_goals q6foreign_head_tac

theorem dly_north_head (μ : Mode) (port : Tile.Construction.Passes.Delay.Core.NorthPort) :
    Head (Tile.Construction.Passes.Delay.NorthSpelling.spell μ port) := by
  cases port with
  | lo p s n => exact dly_lo_head μ p s n
  | _ => dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
      Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
      Tile.Construction.Passes.Delay.NorthSpelling.northBase]
         q6foreign_head_tac

theorem other_dly_head (g : Tile.Construction.Passes.Delay.Core.Label) (hg : OtherDly g) :
    Head (Tile.Construction.Family.F0DelayTagged.taggedSpell g).1 := by
  cases g with
  | north μ port => exact dly_north_head μ port
  | guide μ p s port =>
    cases port <;> dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell,
      Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell] <;> q6foreign_head_tac
  | excursion μ p s b =>
    change Head "UNUSED-EXCURSION-LABEL"
    q6foreign_head_tac
  | west g =>
    rcases g with ⟨μ,p,k,port⟩
    cases port <;> dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell,
      Tile.Construction.Passes.Delay.WestSpelling.spell,
          Tile.Construction.Passes.Delay.WestSpelling.portSpell] <;> q6foreign_head_tac
  | route μ p k port =>
    cases port <;> try exact False.elim hg
    all_goals dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell,
      Tile.Construction.Passes.Delay.Spelling.routeSpell,
          Tile.Construction.Passes.Delay.Spelling.routePortSpell]
    all_goals q6foreign_head_tac
  | resetStart μ p t => exact False.elim hg
  | gate μ p => exact False.elim hg

theorem dly_boundary_cases (g : Tile.Construction.Passes.Delay.Core.Label) (hg : ¬ OtherDly g) :
    (∃ μ p t, g = .resetStart μ p t) ∨
    (∃ μ p k, g = .route μ p k .tailFork) ∨
    (∃ μ p k n, g = .route μ p k (.excursionEdge n)) ∨
    (∃ μ p, g = .gate μ p) := by
  cases g with
  | resetStart μ p t => exact Or.inl ⟨μ,p,t,rfl⟩
  | gate μ p => exact Or.inr (Or.inr (Or.inr ⟨μ,p,rfl⟩))
  | route μ p k port =>
    cases port with
    | tailFork => exact Or.inr (Or.inl ⟨μ,p,k,rfl⟩)
    | excursionEdge n => exact Or.inr (Or.inr (Or.inl ⟨μ,p,k,n,rfl⟩))
    | _ => exact False.elim (hg trivial)
  | _ => exact False.elim (hg trivial)

theorem reset_chars (μ : Mode) (p : Parity) (t : Tile.Construction.Passes.Delay.Core.ResetToken) :
    (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t).toList[7]? = some 'r' ∧
    (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t).toList[13]? =
        some 's' := by
  constructor <;> dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell]
  all_goals repeat (apply char_append)
  all_goals decide

theorem tail_chars (μ : Mode) (p : Parity) (k : DKey) :
    (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork).toList[7]? = some 'r' ∧
    (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork).toList[13]? =
        some 't' := by
  constructor <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
      Tile.Construction.Passes.Delay.Spelling.routePortSpell]
  all_goals repeat (apply char_append)
  all_goals decide

theorem excursion_char (μ : Mode) (p : Parity) (k : DKey) (n : Nat) :
    (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k (.excursionEdge n)).toList[7]? =
        some 'e' := by
  dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
      Tile.Construction.Passes.Delay.Spelling.routePortSpell]
  repeat (apply char_append)
  decide

theorem dly_reset_live_preimage (g : Tile.Construction.Passes.Delay.Core.Label) (j r : Fin 4)
    (μ : Mode) (p : Parity) (k : DKey) (hk : k.live = true)
    (h : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j =
      framedQuery (.reset μ p (.live k)) r) :
    g = .resetStart μ p (.live k) ∧ j = r := by
  obtain ⟨hb,hj⟩ := Tile.Construction.Passes.Delay.DepositSignature.dly_render_query_reflect g j r
      (.reset μ p (.live k)) h
  by_cases hg : OtherDly g
  · exact False.elim ((other_dly_head g hg).ne_query (query_stem (.reset μ p (.live k))) hb)
  · rcases dly_boundary_cases g hg with ⟨ν,q,t,rfl⟩ | ⟨ν,q,l,rfl⟩ | ⟨ν,q,l,n,rfl⟩ | ⟨ν,q,rfl⟩
    · obtain ⟨hν,hq,ht⟩ :=
        Tile.Construction.Passes.Delay.DepositBoundaryEncoding.resetSpell_live_reflect ν μ q p t k
        hk hb
      subst ν; subst q; subst t
      exact ⟨rfl,by simpa [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd] using hj⟩
    · have hc := congrArg (fun s : String => s.toList[13]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,querySpell] at hc
      rw [(tail_chars ν q l).2,(reset_chars μ p (.live k)).2] at hc
      contradiction
    · have hc := congrArg (fun s : String => s.toList[7]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,querySpell] at hc
      rw [excursion_char ν q l n,(reset_chars μ p (.live k)).1] at hc
      contradiction
    · have hc := congrArg (fun s : String => s.toList[7]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,querySpell] at hc
      rw [gate_namespace ν q,(reset_chars μ p (.live k)).1] at hc
      contradiction

theorem dly_tail_preimage (g : Tile.Construction.Passes.Delay.Core.Label) (j r : Fin 4)
    (μ : Mode) (p : Parity) (k : DKey)
    (h : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j =
        framedQuery (.tail μ p k) r) :
    g = .route μ p k .tailFork ∧ j = r := by
  obtain ⟨hb,hj⟩ := Tile.Construction.Passes.Delay.DepositSignature.dly_render_query_reflect g j r
      (.tail μ p k) h
  by_cases hg : OtherDly g
  · exact False.elim ((other_dly_head g hg).ne_query (query_stem (.tail μ p k)) hb)
  · rcases dly_boundary_cases g hg with ⟨ν,q,t,rfl⟩ | ⟨ν,q,l,rfl⟩ | ⟨ν,q,l,n,rfl⟩ | ⟨ν,q,rfl⟩
    · have hc := congrArg (fun s : String => s.toList[13]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,querySpell] at hc
      rw [(reset_chars ν q t).2,(tail_chars μ p k).2] at hc
      contradiction
    · obtain ⟨hν,hq,hk⟩ := Tile.Construction.Passes.Delay.DepositBoundaryEncoding.tailSpell_reflect
        ν μ q p l k hb
      subst ν; subst q; subst l
      exact ⟨rfl,by simpa [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd] using hj⟩
    · have hc := congrArg (fun s : String => s.toList[7]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,querySpell] at hc
      rw [excursion_char ν q l n,(tail_chars μ p k).1] at hc
      contradiction
    · have hc := congrArg (fun s : String => s.toList[7]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,querySpell] at hc
      rw [gate_namespace ν q,(tail_chars μ p k).1] at hc
      contradiction

theorem dly_excursion_preimage (g : Tile.Construction.Passes.Delay.Core.Label) (j r : Fin 4)
    (μ : Mode) (p : Parity) (ph : Nat) (b f z : Bool) (n : Nat)
    (h : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j =
      framedQuery (.excursion μ p ph b f z n) r) :
    g = .route μ p (.deposit ph b f z) (.excursionEdge n) ∧ j = r := by
  obtain ⟨hb,hj⟩ := Tile.Construction.Passes.Delay.DepositSignature.dly_render_query_reflect g j r
    (.excursion μ p ph b f z n) h
  by_cases hg : OtherDly g
  · exact False.elim ((other_dly_head g hg).ne_query
      (query_stem (.excursion μ p ph b f z n)) hb)
  · rcases dly_boundary_cases g hg with ⟨ν,q,t,rfl⟩ | ⟨ν,q,l,rfl⟩ | ⟨ν,q,l,m,rfl⟩ | ⟨ν,q,rfl⟩
    · have hc := congrArg (fun s : String => s.toList[7]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,querySpell] at hc
      rw [(reset_chars ν q t).1,excursion_char μ p (.deposit ph b f z) n] at hc
      contradiction
    · have hc := congrArg (fun s : String => s.toList[7]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,querySpell] at hc
      rw [(tail_chars ν q l).1,excursion_char μ p (.deposit ph b f z) n] at hc
      contradiction
    · obtain ⟨hν,hq,hm,hl⟩ := Tile.Construction.Passes.Delay.DepositSignature.excursionSpell_reflect
        ν μ q p l (.deposit ph b f z) m n hb
      subst ν; subst q; subst m; subst l
      exact ⟨rfl,by simpa [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd] using hj⟩
    · have hc := congrArg (fun s : String => s.toList[7]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,querySpell] at hc
      rw [gate_namespace ν q,excursion_char μ p (.deposit ph b f z) n] at hc
      contradiction

def dlyRenderedTile (j : Fin 4) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :
    PhysicalTile 3 String := Tile.Construction.Passes.Delay.DepositRepairStock.renderTile j
      (GlueLift.liftTile Tile.Construction.Family.F0DelayTagged.taggedSpell t)

theorem dly_reset_shape (g : Tile.Construction.Passes.Delay.Core.Label) (j r : Fin 4)
    (μ : Mode) (p : Parity) (token : Tile.Construction.Passes.Delay.Core.ResetToken)
    (h : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j =
        framedQuery (.reset μ p token) r) :
    ∃ ν q t, g = .resetStart ν q t ∧ j = r := by
  obtain ⟨hb,hj⟩ := Tile.Construction.Passes.Delay.DepositSignature.dly_render_query_reflect g j r
      (.reset μ p token) h
  by_cases hg : OtherDly g
  · exact False.elim ((other_dly_head g hg).ne_query (query_stem (.reset μ p token)) hb)
  · rcases dly_boundary_cases g hg with ⟨ν,q,t,rfl⟩ | ⟨ν,q,l,rfl⟩ | ⟨ν,q,l,n,rfl⟩ | ⟨ν,q,rfl⟩
    · exact ⟨ν,q,t,rfl,by simpa [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd] using hj⟩
    · have hc := congrArg (fun s : String => s.toList[13]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,querySpell] at hc
      rw [(tail_chars ν q l).2,(reset_chars μ p token).2] at hc
      contradiction
    · have hc := congrArg (fun s : String => s.toList[7]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,querySpell] at hc
      rw [excursion_char ν q l n,(reset_chars μ p token).1] at hc
      contradiction
    · have hc := congrArg (fun s : String => s.toList[7]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,querySpell] at hc
      rw [gate_namespace ν q,(reset_chars μ p token).1] at hc
      contradiction

theorem prefix_reset_key_eq (μ ν : Mode) (p q : Parity) (k target : DKey)
    (i : Fin (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints 31 0 k).length)
        (e : Direction 3)
    (h : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile μ p k 31 0 i e =
      some (.resetStart ν q (.live target))) : k = target := by
  obtain hin | hout | hfinal :=
                          Tile.Construction.Passes.Delay.SerialClassifier.serialTile_face_cases
    (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints 31 0 k) (31,1,0)
        (.resetStart μ p (.live k))
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge μ p k)
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal μ p k)
    i e (.resetStart ν q (.live target)) h
  · obtain ⟨_,hg⟩ := hin
    by_cases hz : i.val = 0
    · simp only [hz,↓reduceIte] at hg
      exact Tile.Construction.Passes.Delay.Core.ResetToken.live.inj
          (Tile.Construction.Passes.Delay.Core.Label.resetStart.inj hg).2.2
    · simp only [hz,↓reduceIte] at hg
      cases k <;> simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge] at hg
  · obtain ⟨_,_,hg⟩ := hout
    cases k <;> simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge] at hg
  · cases k with
    | idle ph => simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hfinal
    | dormant => simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hfinal
    | deposit ph bit first final =>
      cases final <;> simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal]
                          at hfinal

theorem typed_reset_receiver_live (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (ht : t ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.stock)
    (μ : Mode) (p : Parity) (token : Tile.Construction.Passes.Delay.Core.ResetToken)
    (h : t ym = some (.resetStart μ p token)) :
    ∃ k, token = .live k ∧ k.live = true := by
  cases token with
  | dormant s =>
    have hm := Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht,h⟩
    rw [typed_dormant_reset_empty μ p s] at hm
    exact False.elim (Finset.notMem_empty t hm)
  | live k =>
    refine ⟨k,rfl,?_⟩
    rcases Tile.Construction.Passes.Delay.ExitReceivers.exit_wire_source t ht ym (Or.inr rfl)
      (.resetStart μ p (.live k)) rfl h with
      ⟨ν,q,u,b,r,rfl⟩ | ⟨ν,q,u,i,rfl⟩
    · cases r <;> simp only [Tile.Construction.Passes.Delay.Reader.readerTile] at h <;>
        split_ifs at h <;> simp_all
    · have hk := prefix_reset_key_eq ν μ q p (keyOf u.val) k i ym h
      exact hk ▸ u.property

def dlyComponent (j : Fin 4) : Tile.Construction.Family.Family String :=
  (Tile.Construction.Family.F0Four.dlyTagged.frame (Tile.Construction.Family.FrameAction.standard
      String) j).lift
    Tile.Construction.Family.F0TaggedCore.render

theorem dlyComponent_mem (j : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (dlyComponent j).stock ↔ ∃ u ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.stock,
      dlyRenderedTile j u = t := by
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp h
    exact ⟨_,Tile.Construction.Family.Family.gen_mem_stock
        Tile.Construction.Passes.Delay.Inventory.delayFamily i,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨i,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hu
    exact Tile.Construction.Family.Family.gen_mem_stock (dlyComponent j) i

theorem dlyRenderedTile_face (j : Fin 4) (t : PhysicalTile 3
    Tile.Construction.Passes.Delay.Core.Label)
    (e : Direction 3) :
    dlyRenderedTile j t e =
      (t (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e)).map
        (fun g => Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j) := by
  simp only [dlyRenderedTile,Tile.Construction.Passes.Delay.DepositRepairStock.renderTile,
      GlueLift.liftTile_apply,
    Tile.Construction.Family.FrameAction.rotateTile_apply,Option.map_map]
  rfl

/-- A symbolic label preimage transports the complete physical fibre,
including the component frame and the query frame independently. -/
theorem dly_fibre_mem_iff (q : Query) (g : Tile.Construction.Passes.Delay.Core.Label)
    (hpre : ∀ (a : Tile.Construction.Passes.Delay.Core.Label) (j r : Fin 4),
      Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered a j = framedQuery q r →
          a = g ∧ j = r)
    (hlabel : ∀ r, Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g r =
        framedQuery q r)
    (j r : Fin 4) (e : Direction 3) (t : PhysicalTile 3 String) :
    t ∈ (dlyComponent j).fibre ((Tile.Construction.Family.FrameAction.standard String).rotDir r e)
      (some (framedQuery q r)) ↔
    j = r ∧ ∃ u ∈ Tile.Construction.Passes.Delay.Inventory.delayFamily.fibre e (some g),
      dlyRenderedTile j u = t := by
  constructor
  · intro ht
    obtain ⟨hs,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
    obtain ⟨u,hu,rfl⟩ := (dlyComponent_mem j t).mp hs
    rw [dlyRenderedTile_face] at hf
    obtain ⟨a,ha,hspell⟩ := Option.map_eq_some_iff.mp hf
    obtain ⟨rfl,rfl⟩ := hpre a j r hspell
    refine ⟨rfl,u,Tile.Construction.Family.Family.mem_fibre.mpr ⟨hu,?_⟩,rfl⟩
    simpa only [Equiv.symm_apply_apply] using ha
  · rintro ⟨rfl,u,hu,rfl⟩
    obtain ⟨hs,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp hu
    apply Tile.Construction.Family.Family.mem_fibre.mpr
    refine ⟨(dlyComponent_mem j _).mpr ⟨u,hs,rfl⟩,?_⟩
    simp only [dlyRenderedTile_face,Equiv.symm_apply_apply,hf,Option.map_some,hlabel]

theorem dly_reset_live_fibre (j r : Fin 4) (μ : Mode) (p : Parity) (s : DState)
    (hs : (keyOf s).live = true) :
    (dlyComponent j).fibre ((Tile.Construction.Family.FrameAction.standard String).rotDir r ym)
      (some (framedQuery (.reset μ p (.live (keyOf s))) r)) =
    if j = r then
      {dlyRenderedTile r (Tile.Construction.Passes.Delay.Driver.headTile μ p s)} else ∅ := by
  classical
  ext t
  rw [dly_fibre_mem_iff (.reset μ p (.live (keyOf s))) (.resetStart μ p (.live (keyOf s)))
    (fun a j r h => dly_reset_live_preimage a j r μ p (keyOf s) hs h)
    (fun r => Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_reset μ p
        (.live (keyOf s)) r),
    Tile.Construction.Passes.Delay.ExitReceivers.delayFamily_reset_fibre μ p s hs]
  by_cases hj : j = r
  · subst j
    simp only [ite_true,Finset.mem_singleton,exists_eq_left,and_self,true_and]
    exact eq_comm
  · simp only [hj,ite_false,Finset.notMem_empty,false_and]

theorem dly_tail_fibre (j r : Fin 4) (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) :
    (dlyComponent j).fibre ((Tile.Construction.Family.FrameAction.standard String).rotDir r xp)
      (some (framedQuery (.tail μ p (keyOf s)) r)) =
    if j = r then
      {dlyRenderedTile r (Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile μ
          p (keyOf s))} else ∅ := by
  classical
  ext t
  rw [dly_fibre_mem_iff (.tail μ p (keyOf s)) (.route μ p (keyOf s) .tailFork)
    (fun a j r h => dly_tail_preimage a j r μ p (keyOf s) h)
    (fun r => Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_tail μ p (keyOf s) r),
    Tile.Construction.Passes.Delay.TailForkReceivers.delayFamily_tailFork_fibre μ p s hs]
  by_cases hj : j = r
  · subst j
    simp only [ite_true,Finset.mem_singleton,exists_eq_left,and_self,true_and]
    exact eq_comm
  · simp only [hj,ite_false,Finset.notMem_empty,false_and]

/-- Dormant queries remain empty on the reset receiving face even when
the source and query frames are initially unrelated. -/
theorem dly_dormant_reset_empty (j r : Fin 4) (μ : Mode) (p : Parity) (s : DState) :
    (dlyComponent j).fibre ((Tile.Construction.Family.FrameAction.standard String).rotDir r ym)
      (some (framedQuery (.reset μ p (.dormant s)) r)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  obtain ⟨u,hu,rfl⟩ := (dlyComponent_mem j t).mp hs
  rw [dlyRenderedTile_face] at hf
  obtain ⟨g,hg,hspell⟩ := Option.map_eq_some_iff.mp hf
  obtain ⟨ν,q,token,rfl,rfl⟩ := dly_reset_shape g j r μ p (.dormant s) hspell
  simp only [Equiv.symm_apply_apply] at hg
  obtain ⟨k,rfl,hk⟩ := typed_reset_receiver_live u hu ν q token hg
  obtain ⟨hb,_⟩ := Tile.Construction.Passes.Delay.DepositSignature.dly_render_query_reflect
    (.resetStart ν q (.live k)) j j (.reset μ p (.dormant s)) hspell
  obtain ⟨_,_,hbad⟩ :=
      Tile.Construction.Passes.Delay.DepositBoundaryEncoding.resetSpell_live_reflect
    μ ν p q (.dormant s) k hk hb.symm
  cases hbad

theorem dly_gate_preimage (g : Tile.Construction.Passes.Delay.Core.Label) (j r : Fin 4)
    (μ : Mode) (p : Parity)
    (h : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j =
      Tile.Construction.Family.F0DelayTagged.render (Tile.Construction.Family.F0DelayTagged.gateBase
          μ p,r)) :
    g = .gate μ p := by
  have hb : (Tile.Construction.Family.F0DelayTagged.taggedSpell g).1 =
      Tile.Construction.Family.F0DelayTagged.gateBase μ p := by
    exact (Tile.Construction.Passes.Delay.DepositRepairLabels.render_no_at_injective _ _ _ r
      (Tile.Construction.Passes.Delay.DepositSignature.noAt_taggedSpell g)
      (Tile.Construction.Passes.Delay.DepositSignature.noAt_gateBase μ p) h).1
  by_cases hg : OtherDly g
  · exact False.elim ((other_dly_head g hg).ne_query (gate_query μ p) hb)
  · rcases dly_boundary_cases g hg with ⟨ν,q,t,rfl⟩ | ⟨ν,q,l,rfl⟩ | ⟨ν,q,l,n,rfl⟩ | ⟨ν,q,rfl⟩
    · have hc := congrArg (fun s : String => s.toList[7]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell] at hc
      rw [(reset_chars ν q t).1,gate_namespace μ p] at hc
      contradiction
    · have hc := congrArg (fun s : String => s.toList[7]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell] at hc
      rw [(tail_chars ν q l).1,gate_namespace μ p] at hc
      contradiction
    · have hc := congrArg (fun s : String => s.toList[7]?) hb
      dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell] at hc
      rw [excursion_char ν q l n,gate_namespace μ p] at hc
      contradiction
    · have hk : (ν,q) = (μ,p) := Tile.Construction.Family.F0DelayTagged.gateBase_injective hb
      cases hk
      rfl

/-- DELAY's own launch is an outgoing zp port; normalized String equality
cannot turn it into a downward receiver in another outer frame. -/
theorem dly_gate_empty (j r : Fin 4) (μ : Mode) (p : Parity) :
    (dlyComponent j).fibre zm
      (some (Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Family.F0DelayTagged.gateBase μ p,r))) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs,hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  obtain ⟨u,hu,rfl⟩ := (dlyComponent_mem j t).mp hs
  rw [dlyRenderedTile_face] at hf
  obtain ⟨g,hg,hspell⟩ := Option.map_eq_some_iff.mp hf
  obtain rfl := dly_gate_preimage g j r μ p hspell
  have hz : ((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm zm = zm :=
    Tile.Construction.Passes.Delay.DepositTravelBoundary.zm_frame j
  rw [hz] at hg
  have hm := Tile.Construction.Family.Family.mem_fibre.mpr ⟨hu,hg⟩
  rw [Tile.Construction.Passes.Delay.GateTerminal.delayFamily_gate_fibre_empty μ p] at hm
  exact Finset.notMem_empty u hm

theorem dlyRendered_not_E (j : Fin 4) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label)
    (hno : ∀ (e : Direction 3) (μ : Mode) (p : Parity) (ph : Nat) (b f z : Bool) (n : Nat),
      t e ≠ some (.route μ p (.deposit ph b f z) (.excursionEdge n))) :
    dlyRenderedTile j t ∉ Tile.Construction.Passes.Delay.DepositRepairStock.E := by
  intro ht
  obtain ⟨e,μ,p,ph,b,f,z,n,r,he⟩ := Tile.Construction.Passes.Delay.DepositSignature.E_has_dlyx _ ht
  rw [dlyRenderedTile_face] at he
  obtain ⟨g,hg,hspell⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨rfl,_⟩ := dly_excursion_preimage g j r μ p ph b f z n hspell
  exact hno _ μ p ph b f z n hg

theorem tailFork_survives (j : Fin 4) (μ : Mode) (p : Parity) (k : DKey) :
    dlyRenderedTile j (Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile μ p
        k) ∉
      Tile.Construction.Passes.Delay.DepositRepairStock.E := by
  apply dlyRendered_not_E
  intro e ν q ph b f z n h
  simp only [Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile] at h
  split_ifs at h <;> cases h

theorem idle_head_survives (j : Fin 4) (μ : Mode) (p : Parity) (s : DState) (ph : Nat)
    (hk : keyOf s = .idle ph) :
    dlyRenderedTile j (Tile.Construction.Passes.Delay.Driver.headTile μ p s) ∉
      Tile.Construction.Passes.Delay.DepositRepairStock.E := by
  have hlive : (keyOf s).live = true := by simp [hk,DKey.live]
  rw [Tile.Construction.Passes.Delay.ExitReceivers.headTile_eq_first μ p s hlive]
  apply dlyRendered_not_E
  intro e ν q phase b f z n h
  apply Tile.Construction.Passes.Delay.StructuralSerialReceivers.serialTile_ne_label
    (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints 31 0 (keyOf s)) (31,1,0)
    (.resetStart μ p (.live (keyOf s)))
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge μ p (keyOf s))
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal μ p (keyOf s))
    (Tile.Construction.Passes.Delay.StructuralRouteEntry.firstIndex 31 0 (keyOf s) hlive)
    (.route ν q (.deposit phase b f z) (.excursionEdge n))
    (by simp)
        (by intro n; simp [hk,Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge]) ?_ e
        h
  intro d g hf he
  simp only [hk,Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal,Option.some.injEq,
      Prod.mk.injEq] at hf
  obtain ⟨rfl,rfl⟩ := hf
  cases he

#print axioms BoundarySafe
#print axioms boundarySafe_separated
#print axioms boundarySafe_head
#print axioms FaceIn
#print axioms MovesIn
#print axioms movesIn_nil
#print axioms movesIn_cons
#print axioms movesIn_append
#print axioms faceIn_setSome
#print axioms faceIn_setNone
#print axioms faceIn_beforeBridge
#print axioms faceIn_afterBridge
#print axioms faceIn_bridgeTile
#print axioms movesIn_bridgeMoves
#print axioms shearGo_preserves
#print axioms shearMoves_preserves
#print axioms setLastLaunch_preserves
#print axioms shear_private_safe
#print axioms boundarySafe_shear
#print axioms typed_prefix_no_dormant
#print axioms typed_dormant_reset_empty
#print axioms OtherDly
#print axioms dly_state_prefix
#print axioms dly_lo_head
#print axioms dly_north_head
#print axioms other_dly_head
#print axioms dly_boundary_cases
#print axioms reset_chars
#print axioms tail_chars
#print axioms excursion_char
#print axioms dly_reset_live_preimage
#print axioms dly_tail_preimage
#print axioms dly_excursion_preimage
#print axioms dlyRenderedTile
#print axioms dly_reset_shape
#print axioms typed_reset_receiver_live
#print axioms prefix_reset_key_eq
#print axioms dlyComponent
#print axioms dlyComponent_mem
#print axioms dlyRenderedTile_face
#print axioms dly_fibre_mem_iff
#print axioms dly_reset_live_fibre
#print axioms dly_tail_fibre
#print axioms dly_dormant_reset_empty
#print axioms dly_gate_preimage
#print axioms dly_gate_empty
#print axioms dlyRendered_not_E
#print axioms tailFork_survives
#print axioms idle_head_survives
end Tile.Construction.Passes.Delay.DepositFBoundary
