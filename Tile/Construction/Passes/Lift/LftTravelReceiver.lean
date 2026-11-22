/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Original transcription of the reviewed LFT/COPY receiving-face exclusion
(paper §§11.1/12, accepted for transcription, SHA b4f0fcb2…).  Root/runner own every CHECK.

Public target (exact, framed):
  (p) (s) (b) (en) (hen) (u) (hu : u ∈ Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock) (f
  j) :
    Tile.Construction.Frames.Frozen.tile j u (rot f en.ind) ≠
      Tile.Construction.Frames.Frozen.tile f (strTile p s b en) (rot f en.ind)

Internal plan, as briefed:
  (1) the actual incoming label `L = spellG (tag p s b (inLab en))` has Char7 n/g/e, never r;
      the reset class is killed by `inOK` through `eq_reset_of_tag` + `trv_spellG_inj`,
      not by any state-token comparison.  This excludes every LIFT reset spelling
      (accepted `Tile.Construction.Passes.Lift.Lft1LabelDir.reset_c7`) including the dormant alias.
  (2) LIFT branch: `lft_station_marker` / `lft_route_hasL` versus accepted `trv_station_noL`,
      with the marker's reset alternative killed by (1); painted labels by `'~'`.
  (3) COPY branch, part A: the whole-pass shear invariant (S) of §12.2 — every occupied face of
      a `shearMoves` output is either a `shearLabel` or the *same face* label of an original
      input tile; proved by induction on `shearGo` carrying (Hprev) and (Hrem).
  (4) COPY branch, part B: pre-shear `orderedPass` labels are mode-painted (⟹ `'~'`) except the
      final `zp` launch of `setLastLaunch`; a surviving bare TRV launch therefore sits on `zp`,
      while the incoming launch direction is `zm`, and `zm ≠ zp`.
-/
import Mathlib
import Tile.Construction.Family.FReceivingCompat
import Tile.Construction.Travel.TrvStationInverse
import Tile.Construction.Passes.Tdm.CrossOrient
import Tile.Construction.Passes.Lift.LftCopyGrammar
import Tile.Construction.Passes.Lift.Lft1Shear

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.LftTravelReceiver

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (ym yp xm xp zm zp)
open Tile.Construction.Travel.TrvControl (State written)
open Tile.Construction.Travel.TrvSpelling
open Tile.Construction.Travel.TrvKey (Key)
open Tile.Construction.Family.SelectKeyedRoute (Port)
open Tile.Construction.Travel.J (GLab entsT tag dirG spellG allShapesT ShapeFacts)
open Tile.Construction.Passes.Lift.Lift1J (Ent relabel inFace_some inOK inLab)
open Tile.Construction.Travel.TrvStationOrient (strTile strTile_eq face_canon rot in_some)
open Tile.Construction.Travel.TrvComponentOrient (Oriented FrameSafe frame_eq mem_trv_cases
  recvDir_fs fs_append)
open Tile.Construction.Travel.TrvLabelDir (RecvDir char7_eq northPort_c7 guidePort_c7 rst_c7
  station_class)
open Tile.Construction.Travel.TrvStationInverse (eq_reset_of_tag)
open Tile.Construction.Family.FReceivingCompat (lft_station_marker lft_route_hasL trv_station_noL)
open Tile.Construction.Passes.Tdm.CrossOrient (trv_station_avoids)
open Tile.Construction.Passes.Lift.LftCopyGrammar (RecvLft RecvLift RecvCopy lftFamily_oriented
  recvLft_safe StationFace RouteFace StationFace_canon)
open Tile.Construction.Family.FOrientCore (OrientedBy oriented_fs Functional Safe)
open Tile.Construction.Passes.Lift.CopyFamily (lftFamily copyFamily nextLaunch setLastLaunch
    orderedPass
  shearedPass copySpell copyTile copyStationPiece modeSpell sourceBits WordIndex
  Pass Mode)
open Tile.Construction.Passes.Lift.Lft1Shear (lift1Family setFace)
open Tile.Construction.Passes.Lift.Lft1Route (routePieceN)

abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity

/-! ## (1) The actual incoming label is never a reset spelling -/

/-- `Char7` of the actual incoming label is one of `n`, `g`, `e` — in particular never `r`,
because the reset class would force `inLab en = .reset`, which `inOK` rejects. -/
theorem incoming_char7 (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) :
    Tile.Construction.Travel.TrvLabelDir.Char7 'n' (spellG (tag p s b (inLab en))) ∨
      Tile.Construction.Travel.TrvLabelDir.Char7 'g' (spellG (tag p s b (inLab en))) ∨
        Tile.Construction.Travel.TrvLabelDir.Char7 'e' (spellG (tag p s b (inLab en))) := by
  have hF := allShapesT p b (written s b)
  have hin : inOK p b en = true := (hF.ent en hen).1
  have hlab : en.t en.ind = some (inLab en) := inFace_some hin
  have hcanon : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT (tag p s b (inLab en)) =
      true :=
    face_canon p s b en hen en.ind (tag p s b (inLab en))
      (by simp only [relabel, hlab, Option.map_some])
  rcases station_class (tag p s b (inLab en)) hcanon with
      ⟨g, hg⟩ | ⟨p0, x0, g, hg⟩ | ⟨-, p0, x0, hg⟩
  · exact Or.inl (hg.symm ▸ northPort_c7 g)
  · rcases guidePort_c7 p0 x0 g with hc | hc
    · exact Or.inr (Or.inl (hg.symm ▸ hc))
    · exact Or.inr (Or.inr (hg.symm ▸ hc))
  · -- reset class: impossible for an actual receiving label
    have hcanon0 : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT (GLab.rdr p0 x0 .reset) =
        true := rfl
    have hge : tag p s b (inLab en) = GLab.rdr p0 x0 .reset :=
      Tile.Construction.Passes.Delay.SpellFaithful2.trv_spellG_inj
          Tile.Construction.Family.FStationCodebook.trvName
        Tile.Construction.Family.FStationCodebook.trvFinal (tag p s b (inLab en))
            (GLab.rdr p0 x0 .reset)
        hcanon hcanon0 (hg.trans (by rfl))
    have hreset : inLab en = .reset := eq_reset_of_tag hge
    simp [Tile.Construction.Passes.Lift.Lift1J.inOK, hreset,
        Tile.Construction.Passes.Lift.Lift1J.isPriv] at hin

/-- Consequently the incoming label is not any reset start spelling, in particular not a
LIFT one (`Tile.Construction.Passes.Lift.Lft1LabelDir.reset_c7` gives it `Char7 'r'`). -/
theorem incoming_ne_liftReset (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (p' : Parity)
        (s' : Tile.Construction.Passes.Lift.Lft1Control.State) :
    spellG (tag p s b (inLab en)) ≠ Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell p'
        s' := by
  intro h
  have hc := Tile.Construction.Passes.Lift.Lft1LabelDir.reset_c7 p' s'
  rw [← h] at hc
  rcases incoming_char7 p s b en hen with h' | h' | h' <;>
    exact absurd (char7_eq h' hc) (by decide)

/-! ## (2) No LIFT-family label equals the incoming label -/

/-- The LIFT-family label exclusion at the queried face. -/
theorem lft_lift_not_incoming (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b))
    (gamma : Tile.Construction.Passes.Lift.Lift1J.GLab)
        (hcanon : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB gamma = true) :
    Tile.Construction.Passes.Lift.Lift1J.spellG gamma ≠ spellG (tag p s b (inLab en)) := by
  intro h
  have hL : 'L' ∉ (spellG (tag p s b (inLab en))).toList := by
    have hF := allShapesT p b (written s b)
    have hcanon' : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT (tag p s b (inLab en)) =
        true :=
      face_canon p s b en hen en.ind (tag p s b (inLab en))
        (by simp only [relabel, inFace_some (hF.ent en hen).1, Option.map_some])
    exact trv_station_noL _ hcanon'
  rcases lft_station_marker gamma hcanon with hmem | ⟨-, p', s', hs⟩
  · exact hL (h ▸ hmem)
  · exact incoming_ne_liftReset p s b en hen p' s' (h ▸ hs)

theorem lft_route_not_incoming (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b))
    (q : Parity) (c : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
        (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
    (hsh : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l) :
    Tile.Construction.Passes.Lift.Lift1RouteJ.spellR q c l ≠ spellG (tag p s b (inLab en)) := by
  intro h
  have hF := allShapesT p b (written s b)
  have hcanon' : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT (tag p s b (inLab en)) =
      true :=
    face_canon p s b en hen en.ind (tag p s b (inLab en))
      (by simp only [relabel, inFace_some (hF.ent en hen).1, Option.map_some])
  exact trv_station_noL _ hcanon' (h ▸ lft_route_hasL q c l hsh)

/-! ## (3) The whole-pass shear invariant (S) of paper §12.2

A label is *sheared* when it is `Tile.Construction.Passes.Lift.Lft1Shear.shearLabel c k` for some `c
k`. -/

def Sheared (l : String) : Prop := ∃ c k, l = Tile.Construction.Passes.Lift.Lft1Shear.shearLabel c k

/-- **The face property** relative to an origin predicate `Orig`. -/
def FaceGood (Orig : PhysicalTile 3 String → Prop) (T : PhysicalTile 3 String) : Prop :=
  ∀ e l, T e = some l → Sheared l ∨ ∃ T₀, Orig T₀ ∧ T₀ e = some l

theorem FaceGood.mono {Orig Orig' : PhysicalTile 3 String → Prop}
    (h : ∀ T, Orig T → Orig' T) {T} (hT : FaceGood Orig T) : FaceGood Orig' T := by
  intro e l hl
  rcases hT e l hl with hs | ⟨T₀, hO, hface⟩
  · exact Or.inl hs
  · exact Or.inr ⟨T₀, h T₀ hO, hface⟩

/-- Frames are not involved here; the tile component survives `shifted`. -/
theorem shifted_tile (m : Position 3 × PhysicalTile 3 String) :
    (Tile.Construction.Passes.Lift.Lft1Shear.shifted m).2 = m.2 := rfl

theorem FaceGood.of_orig {Orig : PhysicalTile 3 String → Prop} {T : PhysicalTile 3 String}
    (h : Orig T) : FaceGood Orig T :=
  fun e l hl => Or.inr ⟨T, h, hl⟩

/-- `beforeBridge` overwrites exactly one face with `shearLabel crossed 0`, keeps the rest. -/
theorem beforeBridge_faceGood {Orig} {a : Position 3 × PhysicalTile 3 String}
    (ha : FaceGood Orig a.2) (crossed : String) (up : Bool) :
    FaceGood Orig (Tile.Construction.Passes.Lift.Lft1Shear.beforeBridge a crossed up).2 := by
  intro e l hl
  by_cases he : e = if up then yp else ym
  · -- overwritten face
    have ht : (Tile.Construction.Passes.Lift.Lft1Shear.beforeBridge a crossed up).2 e
        = some (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel crossed 0) := by
      simp only [Tile.Construction.Passes.Lift.Lft1Shear.beforeBridge, setFace, he, if_true]
    rw [ht] at hl
    exact Or.inl ⟨crossed, 0, (Option.some.inj hl).symm⟩
  · -- retained face
    have ht : (Tile.Construction.Passes.Lift.Lft1Shear.beforeBridge a crossed up).2 e = a.2 e := by
      simp only [Tile.Construction.Passes.Lift.Lft1Shear.beforeBridge, setFace, he, if_false]
    rw [ht] at hl
    exact ha e l hl

/-- `afterBridge` clears one face and overwrites another with `shearLabel crossed 7`. -/
theorem afterBridge_faceGood {Orig} {b : Position 3 × PhysicalTile 3 String}
    (hb : FaceGood Orig b.2) (crossed : String) (up : Bool) :
    FaceGood Orig (Tile.Construction.Passes.Lift.Lft1Shear.afterBridge b crossed up).2 := by
  intro e l hl
  by_cases hcl : e = if up then ym else yp
  · -- cleared face: `none = some l`
    have ht : (Tile.Construction.Passes.Lift.Lft1Shear.afterBridge b crossed up).2 e = none := by
      have hcross : (if up then ym else yp) ≠ (if up then zm else zp) := by
        cases up <;> decide
      simp only [Tile.Construction.Passes.Lift.Lft1Shear.afterBridge, setFace, hcl, hcross,
          if_false, if_true]
    rw [ht] at hl
    exact absurd hl (by simp)
  · by_cases hov : e = if up then zm else zp
    · -- overwritten face
      have ht : (Tile.Construction.Passes.Lift.Lft1Shear.afterBridge b crossed up).2 e
          = some (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel crossed 7) := by
        simp only [Tile.Construction.Passes.Lift.Lft1Shear.afterBridge, setFace, hcl, hov, if_false,
            if_true]
      rw [ht] at hl
      exact Or.inl ⟨crossed, 7, (Option.some.inj hl).symm⟩
    · -- retained face
      have ht : (Tile.Construction.Passes.Lift.Lft1Shear.afterBridge b crossed up).2 e = b.2 e := by
        simp only [Tile.Construction.Passes.Lift.Lft1Shear.afterBridge, setFace, hcl, hov, if_false]
      rw [ht] at hl
      exact hb e l hl

/-- Every face of a `bridgeTile` carries a `shearLabel`; the witness index is `k.val` on the
incoming face and `k.val+1` on the outgoing one. -/
theorem bridgeTile_faceGood (crossed : String) (up : Bool) (k : Fin 7) :
    FaceGood (fun _ => False) (Tile.Construction.Passes.Lift.Lft1Shear.bridgeTile crossed up
        k) := by
  intro e l hl
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.bridgeTile] at hl
  split_ifs at hl
  all_goals
    first
      | exact Or.inl ⟨crossed, k.val, (Option.some.inj hl).symm⟩
      | exact Or.inl ⟨crossed, k.val + 1, (Option.some.inj hl).symm⟩
      | exact absurd hl (by simp)

theorem bridgeMoves_faceGood {Orig} (crossed : String) (up : Bool)
    (a b : Position 3 × PhysicalTile 3 String) :
    ∀ m ∈ Tile.Construction.Passes.Lift.Lft1Shear.bridgeMoves a b crossed up,
        FaceGood Orig m.2 := by
  intro m hm
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.bridgeMoves, List.mem_map] at hm
  obtain ⟨k, -, rfl⟩ := hm
  exact (bridgeTile_faceGood crossed up k).mono (fun _ h => h.elim)

/-- **The shear invariant, with both induction hypotheses (Hprev) and (Hrem).** -/
theorem shearGo_faceGood (Orig : PhysicalTile 3 String → Prop) :
    ∀ (xs : List (Position 3 × PhysicalTile 3 String)), (∀ m ∈ xs, Orig m.2) →
      ∀ (oldPrev shiftedPrev : Position 3 × PhysicalTile 3 String),
        FaceGood Orig shiftedPrev.2 →
        ∀ m ∈ Tile.Construction.Passes.Lift.Lft1Shear.shearGo oldPrev shiftedPrev xs,
            FaceGood Orig m.2
  | [], _, _, _, hprev, m, hm => by
    rw [Tile.Construction.Passes.Lift.Lft1Shear.shearGo, List.mem_singleton] at hm
    subst hm
    exact hprev
  | cur :: rest, hrem, oldPrev, shiftedPrev, hprev, m, hm => by
    have hcur : Orig cur.2 := hrem cur List.mem_cons_self
    have hrest : ∀ x ∈ rest, Orig x.2 := fun x hx => hrem x (List.mem_cons_of_mem cur hx)
    rw [Tile.Construction.Passes.Lift.Lft1Shear.shearGo] at hm
    split_ifs at hm with hup hdown
    · -- crossing up: beforeBridge :: bridgeMoves ++ shearGo cur (afterBridge …) rest
      simp only [List.mem_cons, List.mem_append] at hm
      rcases hm with (rfl | hm) | hm
      · exact beforeBridge_faceGood hprev _ true
      · exact bridgeMoves_faceGood _ true _ _ m hm
      · refine shearGo_faceGood Orig rest hrest cur
          (Tile.Construction.Passes.Lift.Lft1Shear.afterBridge
              (Tile.Construction.Passes.Lift.Lft1Shear.shifted cur)
            (Tile.Construction.Passes.Lift.Lft1Shear.crossedGlue oldPrev true) true) ?_ m hm
        exact afterBridge_faceGood (FaceGood.of_orig hcur) _ true
    · -- crossing down
      simp only [List.mem_cons, List.mem_append] at hm
      rcases hm with (rfl | hm) | hm
      · exact beforeBridge_faceGood hprev _ false
      · exact bridgeMoves_faceGood _ false _ _ m hm
      · refine shearGo_faceGood Orig rest hrest cur
          (Tile.Construction.Passes.Lift.Lft1Shear.afterBridge
              (Tile.Construction.Passes.Lift.Lft1Shear.shifted cur)
            (Tile.Construction.Passes.Lift.Lft1Shear.crossedGlue oldPrev false) false) ?_ m hm
        exact afterBridge_faceGood (FaceGood.of_orig hcur) _ false
    · -- no crossing
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact hprev
      · refine shearGo_faceGood Orig rest hrest cur (Tile.Construction.Passes.Lift.Lft1Shear.shifted
          cur) ?_ m hm
        rw [shifted_tile]
        exact FaceGood.of_orig hcur

/-- Instantiation at the whole pass: every occupied face of a `shearMoves` output is a
`shearLabel` or the same-face label of an original input tile. -/
theorem shearMoves_faceGood (xs : List (Position 3 × PhysicalTile 3 String)) :
    ∀ m ∈ Tile.Construction.Passes.Lift.Lft1Shear.shearMoves xs,
      FaceGood (fun T => ∃ x ∈ xs, x.2 = T) m.2 := by
  intro m hm
  cases xs with
  | nil => simp [Tile.Construction.Passes.Lift.Lft1Shear.shearMoves] at hm
  | cons first rest =>
    refine shearGo_faceGood (fun T => ∃ x ∈ first :: rest, x.2 = T) rest ?_
      first (Tile.Construction.Passes.Lift.Lft1Shear.shifted first)
              (FaceGood.of_orig ⟨first, List.mem_cons_self, rfl⟩) m ?_
    · intro x hx
      exact ⟨x, List.mem_cons_of_mem first hx, rfl⟩
    · simpa only [Tile.Construction.Passes.Lift.Lft1Shear.shearMoves] using hm

/-! ## (4) Pre-shear `orderedPass` classification and the COPY close -/

theorem copySpell_has_tilde (j : Pass) (mu : Mode) (l : String) :
    '~' ∈ (copySpell j mu l).toList := by
  simp [copySpell, modeSpell]

theorem copyTile_paint {j : Pass} {mu : Mode} {t : PhysicalTile 3 String}
    {d : Direction 3} {l : String} (h : copyTile j mu t d = some l) :
    '~' ∈ l.toList := by
  obtain ⟨l₀, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact copySpell_has_tilde j mu l₀

theorem setLastLaunch_mem : ∀ (xs : List (Position 3 × PhysicalTile 3 String))
    (launch : String) (q : Position 3) (T : PhysicalTile 3 String),
    (q, T) ∈ setLastLaunch xs launch →
      (∃ (q₀ : Position 3) (T₀ : PhysicalTile 3 String), (q₀, T₀) ∈ xs ∧
        ∀ e l, T e = some l → T₀ e = some l) ∨
      (∃ (q₀ : Position 3) (T₀ : PhysicalTile 3 String), (q₀, T₀) ∈ xs ∧
        T = setFace T₀ zp (some launch))
  | [], _, _, _, hm => by simp [setLastLaunch] at hm
  | [m], launch, q, T, hm => by
      simp only [setLastLaunch, List.mem_singleton, Prod.mk.injEq] at hm
      exact Or.inr ⟨m.1, m.2, List.mem_singleton.mpr rfl, hm.2⟩
  | m :: n :: rest, launch, q, T, hm => by
      simp only [setLastLaunch, List.mem_cons] at hm
      rcases hm with heq | hm
      · rw [Prod.mk.injEq] at heq
        obtain ⟨-, rfl⟩ := heq
        exact Or.inl ⟨m.1, m.2, List.mem_cons_self, fun e l hl => hl⟩
      · rcases setLastLaunch_mem (n :: rest) launch q T hm with
          ⟨q₀, T₀, hmem, hface⟩ | ⟨q₀, T₀, hmem, rfl⟩
        · exact Or.inl ⟨q₀, T₀, List.mem_cons_of_mem m hmem, hface⟩
        · exact Or.inr ⟨q₀, T₀, List.mem_cons_of_mem m hmem, rfl⟩

/-- The pre-shear pass: every label is painted, except the final `zp` launch. -/
theorem orderedPass_labels (p : Parity) (j : Pass) (mu : Mode) (bits : List Bool)
    (q : Position 3) (T : PhysicalTile 3 String) (hmem : (q, T) ∈ orderedPass p j mu bits)
    (e : Direction 3) (l : String) (hface : T e = some l) :
    '~' ∈ l.toList ∨ (e = zp ∧ l = nextLaunch p j mu) := by
  simp only [orderedPass, List.mem_append] at hmem
  rcases hmem with hst | hrt
  · -- station cells: every tile is a `copyTile`
    simp only [List.mem_flatMap] at hst
    obtain ⟨⟨b, i⟩, -, hst'⟩ := hst
    -- unwrap the `stations` map, then the `copyStationPiece` map
    simp only [List.mem_map] at hst'
    obtain ⟨⟨q₁, T₁⟩, hpiece, hEq⟩ := hst'
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨-, rfl⟩ := hEq
    simp only [copyStationPiece, List.mem_map] at hpiece
    obtain ⟨⟨q₂, T₂⟩, -, hT₂⟩ := hpiece
    simp only [Prod.mk.injEq] at hT₂
    obtain ⟨-, rfl⟩ := hT₂
    exact Or.inl (copyTile_paint hface)
  · -- keyed-route cells, possibly with the final launch overwrite
    have hrt' : (q, T) ∈ setLastLaunch ((routePieceN p .D bits.length).map
        fun m => (m.1, copyTile j mu m.2)) (nextLaunch p j mu) := by
      simpa only [orderedPass] using hrt
    rcases setLastLaunch_mem _ _ q T hrt' with ⟨q₀, T₀, hmem₀, hkeep⟩ | ⟨q₀, T₀, hmem₀, rfl⟩
    · -- a non-final route tile: still a `copyTile`
      simp only [List.mem_map] at hmem₀
      obtain ⟨⟨q₁, T₁⟩, -, hT₁⟩ := hmem₀
      simp only [Prod.mk.injEq] at hT₁
      obtain ⟨-, hT₁'⟩ := hT₁
      have hface0 := hkeep e l hface
      rw [← hT₁'] at hface0
      exact Or.inl (copyTile_paint hface0)
    · -- the final tile with the `zp` launch
      by_cases hz : e = zp
      · exact Or.inr ⟨hz, by
          rw [hz] at hface
          simp only [setFace, if_true, Option.some.injEq] at hface
          exact hface.symm⟩
      · -- first recover that the overwritten tile `T₀` is a `copyTile` of the route map
        simp only [List.mem_map] at hmem₀
        obtain ⟨⟨q₁, T₁⟩, -, hT₁⟩ := hmem₀
        simp only [Prod.mk.injEq] at hT₁
        obtain ⟨-, rfl⟩ := hT₁
        exact Or.inl (copyTile_paint (by simpa only [setFace, hz, if_false] using hface))

/-- Generic prefix calculation: the suffixes stay variables during list normalization. -/
private theorem shear_prefix_char7 (a b c d : String) :
    Tile.Construction.Travel.TrvLabelDir.Char7 's' ("c43-r1-shear[lft," ++ a ++ b ++ c ++ d) := by
  refine ⟨("hear[lft," ++ a ++ b ++ c ++ d).toList, ?_⟩
  simp only [String.toList_append, List.append_assoc] <;> rfl

/-- `shearLabel` has eighth character `s`, so it is never the incoming station label. -/
theorem shearLabel_char7 (c : String) (k : Nat) :
    Tile.Construction.Travel.TrvLabelDir.Char7 's'
        (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel c k) := by
  exact shear_prefix_char7 c "," (toString k) "]"

/-- The mode marker is independent of every source-state and parity spelling. -/
private theorem modeSpell_has_tilde (mu : Mode) (s : String) :
    '~' ∈ (modeSpell mu s).toList := by
  change '~' ∈ ((s ++ "~") ++ Tile.Construction.Passes.Lift.CopyFamily.modeName mu).toList
  rw [String.toList_append, String.toList_append]
  exact List.mem_append_left _ (List.mem_append_right _ (by decide))

/-- The actual first COPY pass launch is painted, at arbitrary parity and mode. -/
private theorem nextLaunch_zero_has_tilde (p : Parity) (j : Pass) (mu : Mode)
    (hj : j.val = 0) : '~' ∈ (nextLaunch p j mu).toList := by
  unfold nextLaunch
  rw [if_pos hj]
  exact modeSpell_has_tilde mu _

/-- **The incoming label cannot be carried by a COPY tile at its actual receiving face.**
Internal helper: `gamma` is the *actual* entry label (`CanonT`), `L = spellG gamma`, and
`e = dirG gamma` is the actual receiving face — these are proved at the public endpoint from
`face_canon` and `recv_in`, not assumed there. -/
theorem copy_face_ne (p : Parity) (j : Pass) (mu : Mode) (bits : List Bool)
    (q : Position 3) (u : PhysicalTile 3 String) (hmem : (q, u) ∈ shearedPass p j mu bits)
    (gamma : GLab) (hcanon : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT gamma = true)
    (e : Direction 3) (he : e = dirG gamma)
    (hface : u e = some (spellG gamma))
    (hLs : ¬ Tile.Construction.Travel.TrvLabelDir.Char7 's' (spellG gamma))
    (hLt : '~' ∉ (spellG gamma).toList) :
    False := by
  set L := spellG gamma with hL
  -- (S): the label is sheared, or comes from the pre-shear pass at the same face
  have hgood := shearMoves_faceGood (orderedPass p j mu bits) (q, u) hmem
  rcases hgood e L hface with ⟨c, k, hshear⟩ | ⟨T₀, ⟨x, hx, hTx⟩, hface₀⟩
  · apply hLs
    rw [hshear]
    exact shearLabel_char7 c k
  · rw [← hTx] at hface₀
    -- pre-shear classification, now about the original tile `x.2`
    have hcls := orderedPass_labels p j mu bits x.1 x.2 hx e L hface₀
    rcases hcls with htilde | ⟨hezp, hl⟩
    · exact hLt htilde
    · -- the final `zp` launch
      by_cases hj : j.val = 0
      · have hpaint := nextLaunch_zero_has_tilde p j mu hj
        exact hLt (hl.symm ▸ hpaint)
      · -- the bare TRV launch: its actual receiving direction is `zm`, the label sits on `zp`
        have htrv : spellG gamma = Tile.Construction.Travel.TrvRoute.trvLaunch p.flip
            (if mu then .T else .D) := by
          change L = _
          rw [hl]
          simp only [nextLaunch, hj, if_false]
        have hdir := Tile.Construction.Travel.TrvLabelDir.trv_launch_dir gamma hcanon p
            (if mu then .T else .D) htrv
        rw [he, hdir] at hezp
        exact absurd hezp (by decide)

/-! ## Public target -/

theorem lft_travel_receiver_ne (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) (u : PhysicalTile 3 String)
    (hu : u ∈ lftFamily.stock) (f j : Fin 4) :
    Tile.Construction.Frames.Frozen.tile j u (rot f en.ind) ≠
      Tile.Construction.Frames.Frozen.tile f (strTile p s b en) (rot f en.ind) := by
  intro face
  have hF := allShapesT p b (written s b)
  have hin : inOK p b en = true := (hF.ent en hen).1
  have hlab : en.t en.ind = some (inLab en) := inFace_some hin
  have hSpell : strTile p s b en en.ind = some (spellG (tag p s b (inLab en))) := by
    rw [strTile_eq]; simp only [relabel, hlab, Option.map_some]
  have hcanon : Tile.Construction.Passes.Delay.SpellFaithful2.CanonT (tag p s b (inLab en)) =
      true :=
    face_canon p s b en hen en.ind (tag p s b (inLab en))
      (by simp only [relabel, hlab, Option.map_some])
  have hdir : dirG (tag p s b (inLab en)) = en.ind :=
      (Tile.Construction.Travel.J.recv_in p s b hF en hen).2
  have hRecv : RecvDir (spellG (tag p s b (inLab en))) en.ind :=
    Or.inl ⟨tag p s b (inLab en), hcanon, rfl, hdir⟩
  have hFS : FrameSafe (spellG (tag p s b (inLab en))) := recvDir_fs hRecv
  -- the target side is `some (label f …)`; rewrite it before extracting the option equation
  have htarget : Tile.Construction.Frames.Frozen.tile f (strTile p s b en) (rot f en.ind) =
      some (Tile.Construction.Frames.Frozen.label f (spellG (tag p s b (inLab en)))) := by
    rw [Tile.Construction.Frames.Frozen.tile_apply]
    simp only [rot, Equiv.symm_apply_apply, hSpell, Option.map_some]
  rw [htarget] at face
  rw [Tile.Construction.Frames.Frozen.tile_apply] at face
  obtain ⟨a, ha, hlabel⟩ := Option.map_eq_some_iff.mp face
  -- frame safety of the candidate side, then the exact frame/label split
  obtain ⟨i, hOrt, -⟩ := Tile.Construction.Passes.Lift.LftCopyGrammar.lftFamily_oriented u hu
  obtain ⟨hframe, hlab_eq⟩ := frame_eq
    (Tile.Construction.Family.FOrientCore.oriented_fs (R := RecvLft) recvLft_safe hOrt _ a ha) hFS
        hlabel
  rw [hlab_eq] at ha
  rw [hframe] at ha
  simp only [rot, Equiv.symm_apply_apply] at ha
  -- `ha : u en.ind = some (spellG (tag p s b (inLab en)))`; split the actual stock
  rw [lftFamily, Tile.Construction.Family.Family.stock_union, Finset.mem_union] at hu
  rcases hu with hu | hu
  · -- unpainted LIFT family: station and route labels are separated
    obtain ⟨i', hOrt', -⟩ := Tile.Construction.Passes.Lift.LftCopyGrammar.lift1_source_oriented u hu
    -- the receiving label at the queried face, from the orientation at the *actual* face
    have hrec : ∃ d, RecvLift (spellG (tag p s b (inLab en))) d := by
      by_cases hie : en.ind = i'
      · exact ⟨i', hOrt'.1 _ (by simpa only [hie] using ha)⟩
      · exact ⟨en.ind.opposite, hOrt'.2 en.ind _ ha hie⟩
    obtain ⟨d, hrec⟩ := hrec
    rcases hrec with ⟨gamma, hStat, heq, -⟩ | ⟨q, c, l, hRt, heq, -⟩
    · -- real LIFT station witness: derive CanonB from its own source face
      obtain ⟨p₁, s₁, b₁, en₁, hen₁, e₁, he₁⟩ := hStat
      have hcanon₁ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB gamma = true :=
        Tile.Construction.Passes.Lift.Lft1StationOrient.face_canon p₁ s₁ b₁ en₁ hen₁ e₁ gamma he₁
      exact lft_lift_not_incoming p s b en hen gamma hcanon₁ heq
    · -- real route witness: derive `Shallow` from `RouteFace`
      exact lft_route_not_incoming p s b en hen q c l
        (Tile.Construction.Passes.Lift.LftCopyGrammar.RouteFace_shallow hRt) heq
  · -- COPY family: recover the actual indexed pass and descend to the pre-shear tile
    obtain ⟨ix, hix⟩ := Tile.Construction.Family.Family.mem_stock.mp hu
    obtain ⟨⟨p0, j0, mu0, n0, u0, v0⟩, k⟩ := ix
    have hk : k.val < (shearedPass p0 j0 mu0 (sourceBits n0 u0 v0)).length := k.isLt
    -- the indexed move of the actual pass, and its tile is `u`
    have hmem : ((shearedPass p0 j0 mu0 (sourceBits n0 u0 v0))[k.val]'hk) ∈
        shearedPass p0 j0 mu0 (sourceBits n0 u0 v0) := List.getElem_mem hk
    have htile : (((shearedPass p0 j0 mu0 (sourceBits n0 u0 v0))[k.val]'hk).2) = u := by
      have hget := hix
      dsimp only [copyFamily] at hget
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hget
      exact hget
    refine copy_face_ne p0 j0 mu0 (sourceBits n0 u0 v0)
      _ _ hmem (tag p s b (inLab en)) hcanon en.ind hdir.symm ?_ ?_ (trv_station_avoids _ hcanon)
    · exact (congrArg (fun t : PhysicalTile 3 String => t en.ind) htile).trans ha
    · exact fun h => by
        rcases incoming_char7 p s b en hen with h' | h' | h' <;>
          exact absurd (char7_eq h' h) (by decide)

#check @shear_prefix_char7
#print axioms shear_prefix_char7
#check @modeSpell_has_tilde
#print axioms modeSpell_has_tilde
#check @nextLaunch_zero_has_tilde
#print axioms nextLaunch_zero_has_tilde
#check @afterBridge_faceGood
#print axioms afterBridge_faceGood

#check @lft_travel_receiver_ne
#print axioms Tile.Construction.Passes.Lift.LftTravelReceiver.incoming_char7
#print axioms Tile.Construction.Passes.Lift.LftTravelReceiver.incoming_ne_liftReset
#print axioms Tile.Construction.Passes.Lift.LftTravelReceiver.copyTile_paint
#print axioms Tile.Construction.Passes.Lift.LftTravelReceiver.setLastLaunch_mem
#print axioms Tile.Construction.Passes.Lift.LftTravelReceiver.shearLabel_char7
#print axioms Tile.Construction.Passes.Lift.LftTravelReceiver.shearGo_faceGood
#print axioms Tile.Construction.Passes.Lift.LftTravelReceiver.shearMoves_faceGood
#print axioms Tile.Construction.Passes.Lift.LftTravelReceiver.orderedPass_labels
#print axioms Tile.Construction.Passes.Lift.LftTravelReceiver.copy_face_ne
#print axioms Tile.Construction.Passes.Lift.LftTravelReceiver.lft_travel_receiver_ne

end Tile.Construction.Passes.Lift.LftTravelReceiver

#check @Tile.Construction.Passes.Lift.LftTravelReceiver.lft_travel_receiver_ne
