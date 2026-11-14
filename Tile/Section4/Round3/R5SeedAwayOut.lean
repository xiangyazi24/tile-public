/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5SeedStaticFacts
public import Tile.Section4.Round3.R5SelectRowGeom
public import Tile.Section4.Round3.R5ClaimFactsS4
public import Tile.Section4.Round3.R5FanStructuralJ
public import Tile.Section4.Round3.R5ChainFootprint
import all Tile.Section4.Round3.PassDriverRaceGenerated
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Tile.Section4.Round3.PassDriverReturnGenerated
import all Tile.Section4.Round3.PassDriverTDNKGenerated
import all Tile.Section4.Round3.PassDriverTDNPieceGenerated
import all Tile.Section4.Round3.Q6serGenEven.Templates
import all Tile.Section4.Round3.SeedColumnsTdnGenerated
import all Tile.Section4.U4.FamilyOriginEProbeData
import all Tile.Section4.U4.FupSpellingData
import all Tile.Section4.U4.Q6EvenLabelData

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.R5SeedAwayOut

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.ATAM.R5Service (Macro Cell)
open Tile.Section4.Round3.RetentionR5Home (Lz hz Leg vec place)
open Tile.Section4.Round3.RetentionR5Commit (at_)
open Tile.Section4.Round3.ScaleR5 (Pt rot rot1)
open Tile.Section4.Round3.MacroSeedR5Census (rho)
open Tile.Section4.Round3.R5ServiceInstallLayout (slice)
open Tile.Section4.Round3.R5SelectSites (rotQ rotQn)
open Tile.Section4.Round3.R5SelectRowGeom (rowPt)
open Tile.Section4.Round3.R5ChainFootprint
  (ChainLeg kindBox stdBox dlyBox chain0 chain1 chain3 chainLegs
    T1 T31 T32 T33 yF)

universe u

/-! The geometric part of the existing native seed classifier. -/

def SeedShape (n : ℕ) (q : Cell) : Prop :=
  -(32 * Lz n) - 58 ≤ q 0 ∧ q 0 ≤ 0 ∧
    0 ≤ q 1 ∧ q 1 ≤ ReprR5.halfScale n + 122 ∧
    -32 ≤ q 2 ∧ q 2 ≤ 18 ∧
    (q 1 ≤ ReprR5.halfScale n → q 2 ≤ -14)

def SeedCover {α : Type u} (n : ℕ) (y₀ : Macro)
    (A : Cell → Option α) : Prop :=
  ∀ p, A p ≠ none → ∃ (k : Fin 4) (q : Cell),
    p = at_ n (slice.embed y₀) (rho k q 0, rho k q 1, rho k q 2) ∧
      SeedShape n q

def UnitBox (ε : Cell) : Prop :=
  ∀ i, -1 ≤ ε i ∧ ε i ≤ 1

theorem unit_zero : UnitBox (0 : Cell) := by
  intro i
  constructor <;> norm_num

theorem unit_step (f : Direction 3) : UnitBox f.step :=
  R5SeedStaticFacts.step_bound f

def bump (w : Pt) (ε : Cell) : Pt :=
  (w.1 + ε 0, w.2.1 + ε 1, w.2.2 + ε 2)

theorem translate_at_bump (n : ℕ) (b : Position 3) (w : Pt) (ε : Cell) :
    Position.translate ε (at_ n b w) = at_ n b (bump w ε) := by
  funext i
  fin_cases i <;>
    simp [Position.translate, at_, bump, vec] <;> ring

theorem half_ge_671 (n : ℕ) : 671 ≤ ReprR5.halfScale n := by
  have h := MacroSeedR5Lane.half_ge n
  have hL := MacroSeedR5Lane.Lz_nonneg n
  omega

theorem seedShape_bounds {n : ℕ} {q : Cell} (hq : SeedShape n q)
    (k : Fin 4) (i : Fin 3) :
    -(ReprR5.halfScale n + 122) ≤ rho k q i ∧
      rho k q i ≤ ReprR5.halfScale n + 122 := by
  have hH := MacroSeedR5Lane.half_ge n
  have hL := MacroSeedR5Lane.Lz_nonneg n
  obtain ⟨hx0, hx1, hy0, hy1, hz0, hz1, _⟩ := hq
  fin_cases k <;> fin_cases i <;>
    simp [rho, MacroSeedR5Census.pos] <;> constructor <;> omega

/-! Two scalar block-displacement lemmas. -/

theorem deep_delta_zero {H d a v : ℤ} (hH : 671 ≤ H)
    (ha : -(H + 122) ≤ a ∧ a ≤ H + 122)
    (hv : -H + 123 ≤ v ∧ v ≤ H - 123)
    (he : a = v + 2 * H * d) : d = 0 := by
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hv0, hv1⟩ := hv
  apply RetentionR5Commit.eq_zero_of_mul_lt (c := 2 * H) (e := d)
  · omega
  · linarith
  · linarith

theorem enlarged_delta_cases {H d a v : ℤ} (hH : 671 ≤ H)
    (ha : -(H + 122) ≤ a ∧ a ≤ H + 122)
    (hv : -(H + 123) ≤ v ∧ v ≤ H + 123)
    (he : a = v + 2 * H * d) : d = -1 ∨ d = 0 ∨ d = 1 := by
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hv0, hv1⟩ := hv
  have hpos : 0 ≤ 2 * H := by omega
  have hd1 : d ≤ 1 := by
    by_contra hd
    have hd2 : 2 ≤ d := by omega
    have hm : 2 * H * 2 ≤ 2 * H * d :=
      mul_le_mul_of_nonneg_left hd2 hpos
    linarith
  have hd0 : -1 ≤ d := by
    by_contra hd
    have hd2 : d ≤ -2 := by omega
    have hm : 2 * H * d ≤ 2 * H * (-2) :=
      mul_le_mul_of_nonneg_left hd2 hpos
    linarith
  omega

/-! SELECT: a genuine unwrapped endpoint and the 129-cell margin. -/

def Margin (H m : ℤ) (p : Cell) : Prop :=
  ∀ i, -H + m ≤ p i ∧ p i ≤ H - m

theorem margin_rotQ {H m : ℤ} {p : Cell} (hp : Margin H m p) :
    Margin H m (rotQ p) := by
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  intro i
  fin_cases i <;>
    simp [rotQ, PassDriverRaceGenerated.pos] <;> constructor <;> omega

theorem margin_rotQn (j : ℕ) {H m : ℤ} {p : Cell} (hp : Margin H m p) :
    Margin H m (rotQn j p) := by
  unfold rotQn
  induction j % 4 generalizing p with
  | zero => exact hp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (margin_rotQ hp)

theorem row_margin (n st : ℕ) (hst : st < ScaleR5.wordLengthR5 n)
    (p : Cell) (hp : R5SelectRowGeom.InBox p) :
    Margin (ReprR5.halfScale n) 129 (rowPt n st p) := by
  have hH := RetentionR5Home.halfScale_eq n
  have hW := MacroSeedR5Lane.half_ge n
  have hL := MacroSeedR5Lane.Lz_nonneg n
  have ha : (ScaleR5.radiusR5 n : ℤ) = 17 * hz n + 57 := by
    have h := (ScaleR5.scaleR5_closed_form n).1
    unfold hz
    omega
  have hWL : (ScaleR5.wordLengthR5 n : ℤ) = Lz n := rfl
  have hs : (st : ℤ) + 1 ≤ Lz n := by
    unfold Lz
    omega
  have hs0 : (0 : ℤ) ≤ (st : ℤ) := by omega
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hp
  intro i
  fin_cases i <;>
    simp [R5SelectRowGeom.rowPt_apply, hWL, ha] <;>
    constructor <;> omega

def rowOffset (n : ℕ) (d : Fin 4) (st : ℕ) (p : Cell) : Pt :=
  let r := rotQn d.val (rowPt n st p)
  (r 0, r 1, r 2)

def Deep (n : ℕ) (w : Pt) : Prop :=
  -ReprR5.halfScale n + 124 ≤ w.1 ∧ w.1 ≤ ReprR5.halfScale n - 124 ∧
    -ReprR5.halfScale n + 124 ≤ w.2.1 ∧ w.2.1 ≤ ReprR5.halfScale n - 124

theorem rowOffset_deep (n : ℕ) (d : Fin 4) (st : ℕ)
    (hst : st < ScaleR5.wordLengthR5 n) (p : Cell)
    (hp : R5SelectRowGeom.InBox p) : Deep n (rowOffset n d st p) := by
  have hm := margin_rotQn d.val (row_margin n st hst p hp)
  have h0 := hm 0
  have h1 := hm 1
  dsimp only [Deep, rowOffset]
  exact ⟨by omega, by omega, by omega, by omega⟩

/-! OUT: the enlarged cube plus outgoing-half inequalities. -/

def OutEnvelope (n : ℕ) (w : Pt) : Prop :=
  -(ReprR5.halfScale n + 122) ≤ w.1 ∧
    w.1 ≤ ReprR5.halfScale n + 122 ∧
    -(ReprR5.halfScale n + 122) ≤ w.2.1 ∧
    w.2.1 ≤ ReprR5.halfScale n + 122 ∧
    -1 ≤ w.2.2 ∧ w.2.2 ≤ 102 ∧
    (w.1 ≤ -ReprR5.halfScale n + 124 → w.2.1 ≤ -16) ∧
    (ReprR5.halfScale n - 124 ≤ w.1 → 16 ≤ w.2.1) ∧
    (w.2.1 ≤ -ReprR5.halfScale n + 124 → 16 ≤ w.1) ∧
    (ReprR5.halfScale n - 124 ≤ w.2.1 → w.1 ≤ -16)

def LegEnvelope (n : ℕ) (l : ChainLeg) : Prop :=
  ∀ (side : Fin 4) (i : ℤ) (u : Pt),
    l.leg.lo ≤ i → i ≤ l.leg.hi → kindBox n l.kind u →
      OutEnvelope n (rot (l.leg.place i u) side.val)

macro "q22415_leg_envelope " n:term : tactic => `(tactic| (
  intro side i u hlo hhi hu
  obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := R5ChainFootprint.params $n
  have hD := R5ChainFootprint.dlyLast_le $n
  obtain ⟨x, y, z⟩ := u
  fin_cases side <;>
    simp [OutEnvelope, kindBox, stdBox, dlyBox, Leg.place,
      rot, rot1, T1, T31, T32, T33, yF, ScaleR5.px, hH]
      at hlo hhi hu ⊢ <;> omega))

theorem chain0_envelope (n : ℕ) : ∀ l ∈ chain0 n, LegEnvelope n l := by
  simp only [chain0, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> q22415_leg_envelope n

def bayLegs (n : ℕ) : Fin 3 → List ChainLeg
  | 0 => chain0 n
  | 1 => chain1 n
  | 2 => chain3 n

theorem bayLegs_sub (n : ℕ) (j : Fin 3) {l : ChainLeg}
    (hl : l ∈ bayLegs n j) : l ∈ chainLegs n := by
  fin_cases j <;> simp only [bayLegs] at hl
  · exact List.mem_append_left _ (List.mem_append_left _ hl)
  · exact List.mem_append_left _ (List.mem_append_right _ hl)
  · exact List.mem_append_right _ hl

def OutW (n : ℕ) (b : Macro) (j : Fin 3) (side : Fin 4) : Set Cell :=
  {p | ∃ l ∈ bayLegs n j, ∃ i : ℤ,
    l.leg.lo ≤ i ∧ i ≤ l.leg.hi ∧ ∃ u : Pt,
      kindBox n l.kind u ∧
        p = place n (slice.embed b) side.val (l.leg.place i u)}

def firstLeg (n : ℕ) (j : Fin 3) : ChainLeg :=
  ⟨⟨ScaleR5.px (Lz n), yF n - 17, 63 - 21 * (j.val : ℤ),
    0, (0, 0, 0), 0, 0, 0⟩, .std⟩

theorem firstLeg_mem (n : ℕ) (j : Fin 3) : firstLeg n j ∈ bayLegs n j := by
  fin_cases j <;> simp [firstLeg, bayLegs, chain0, chain1, chain3]

def launcherPt (n : ℕ) (j : Fin 3) : Pt :=
  (ScaleR5.px (Lz n) - 1, yF n - 16, 64 - 21 * (j.val : ℤ))

def launcher (n : ℕ) (b : Macro) (j : Fin 3) (side : Fin 4) : Cell :=
  place n (slice.embed b) side.val (launcherPt n j)

theorem firstLeg_launcher (n : ℕ) (j : Fin 3) :
    (firstLeg n j).leg.place 0 (-1, 1, 1) = launcherPt n j := by
  ext <;> simp [firstLeg, launcherPt, Leg.place, rot, rot1] <;> ring

theorem launcher_mem_OutW (n : ℕ) (b : Macro) (j : Fin 3) (side : Fin 4) :
    launcher n b j side ∈ OutW n b j side := by
  refine ⟨firstLeg n j, firstLeg_mem n j, 0,
    by simp [firstLeg], by simp [firstLeg], (-1, 1, 1), ?_, ?_⟩
  · have hL := MacroSeedR5Lane.Lz_nonneg n
    simp [firstLeg, kindBox, stdBox]
    omega
  · unfold launcher
    rw [firstLeg_launcher]

/-- The reference structural FAN head offset before the winner-side turn. -/
def fanPt (n : ℕ) (q : Cell) : Pt :=
  (ScaleR5.px (Lz n) + q 0, yF n - 34 + q 1, 63 + q 2)

/-! The arithmetic exclusion for OUT, independent of seed words and masks. -/

theorem out_separates (n : ℕ) (k : Fin 4) (q : Cell) (w : Pt) (ε : Cell)
    (hq : SeedShape n q) (hw : OutEnvelope n w) (hε : UnitBox ε)
    (d0 d1 : ℤ) (hne : ¬ (d0 = 0 ∧ d1 = 0))
    (e0 : rho k q 0 = w.1 + ε 0 + 2 * ReprR5.halfScale n * d0)
    (e1 : rho k q 1 = w.2.1 + ε 1 + 2 * ReprR5.halfScale n * d1)
    (e2 : rho k q 2 = w.2.2 + ε 2) : False := by
  have hH := half_ge_671 n
  have hW := MacroSeedR5Lane.half_ge n
  have hL := MacroSeedR5Lane.Lz_nonneg n
  have hr0 := seedShape_bounds hq k 0
  have hr1 := seedShape_bounds hq k 1
  obtain ⟨hx0, hx1, hy0, hy1, hz0, hz1, hin⟩ := hq
  obtain ⟨wx0, wx1, wy0, wy1, wz0, wz1, west, east, south, north⟩ := hw
  obtain ⟨u00, u01⟩ := hε 0
  obtain ⟨u10, u11⟩ := hε 1
  obtain ⟨u20, u21⟩ := hε 2
  have hd0 := enlarged_delta_cases hH hr0
    (show -(ReprR5.halfScale n + 123) ≤ w.1 + ε 0 ∧
      w.1 + ε 0 ≤ ReprR5.halfScale n + 123 from ⟨by omega, by omega⟩) e0
  have hd1 := enlarged_delta_cases hH hr1
    (show -(ReprR5.halfScale n + 123) ≤ w.2.1 + ε 1 ∧
      w.2.1 + ε 1 ≤ ReprR5.halfScale n + 123 from ⟨by omega, by omega⟩) e1
  have hzrot : rho k q 2 = q 2 := by fin_cases k <;> rfl
  rw [hzrot] at e2
  by_cases hinside : q 1 ≤ ReprR5.halfScale n
  · have hz := hin hinside
    omega
  · clear hin
    fin_cases k <;> simp [rho, MacroSeedR5Census.pos] at e0 e1 <;>
      rcases hd0 with rfl | rfl | rfl <;>
      rcases hd1 with rfl | rfl | rfl <;>
      first
      | omega
      | (have h := west (by omega); omega)
      | (have h := east (by omega); omega)
      | (have h := south (by omega); omega)
      | (have h := north (by omega); omega)

/-! Applying the geometry to any seed satisfying the classifier. -/

section GenericSeed

variable {α : Type u} {n : ℕ} {y₀ : Macro} {A : Cell → Option α}

theorem seed_hit_add (hA : SeedCover n y₀ A) {b : Macro} {w : Pt} {ε : Cell}
    (hocc : A (Position.translate ε (at_ n (slice.embed b) w)) ≠ none) :
    ∃ (k : Fin 4) (q : Cell), SeedShape n q ∧
      rho k q 0 = w.1 + ε 0 + 2 * ReprR5.halfScale n * (b 0 - y₀ 0) ∧
      rho k q 1 = w.2.1 + ε 1 + 2 * ReprR5.halfScale n * (b 1 - y₀ 1) ∧
      rho k q 2 = w.2.2 + ε 2 := by
  obtain ⟨k, q, hpos, hq⟩ := hA _ hocc
  rw [translate_at_bump] at hpos
  have e0 := MacroSeedR5Lane.at_neighbour_eq hpos 0
  have e1 := MacroSeedR5Lane.at_neighbour_eq hpos 1
  have e2 := MacroSeedR5Lane.at_neighbour_eq hpos 2
  simp only [vec, bump, R5ServiceInstallLayout.slice, Paper.GridLayout.slice,
    SliceEmbedding.plane2In3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk] at e0 e1 e2
  exact ⟨k, q, hq, e0, e1, by simpa using e2⟩

theorem deep_near_vacant (hA : SeedCover n y₀ A) {b : Macro} (hb : b ≠ y₀)
    {w : Pt} (hw : Deep n w) (ε : Cell) (hε : UnitBox ε) :
    A (Position.translate ε (at_ n (slice.embed b) w)) = none := by
  classical
  by_contra hocc
  obtain ⟨k, q, hq, e0, e1, _⟩ := seed_hit_add hA hocc
  obtain ⟨wx0, wx1, wy0, wy1⟩ := hw
  obtain ⟨u00, u01⟩ := hε 0
  obtain ⟨u10, u11⟩ := hε 1
  have h0 := deep_delta_zero (half_ge_671 n) (seedShape_bounds hq k 0)
    (show -ReprR5.halfScale n + 123 ≤ w.1 + ε 0 ∧
      w.1 + ε 0 ≤ ReprR5.halfScale n - 123 from ⟨by omega, by omega⟩) e0
  have h1 := deep_delta_zero (half_ge_671 n) (seedShape_bounds hq k 1)
    (show -ReprR5.halfScale n + 123 ≤ w.2.1 + ε 1 ∧
      w.2.1 + ε 1 ≤ ReprR5.halfScale n - 123 from ⟨by omega, by omega⟩) e1
  apply hb
  funext i
  fin_cases i
  · exact sub_eq_zero.mp h0
  · exact sub_eq_zero.mp h1

theorem out_near_vacant (hA : SeedCover n y₀ A) {b : Macro} (hb : b ≠ y₀)
    {w : Pt} (hw : OutEnvelope n w) (ε : Cell) (hε : UnitBox ε) :
    A (Position.translate ε (at_ n (slice.embed b) w)) = none := by
  classical
  by_contra hocc
  obtain ⟨k, q, hq, e0, e1, e2⟩ := seed_hit_add hA hocc
  have hne : ¬ (b 0 - y₀ 0 = 0 ∧ b 1 - y₀ 1 = 0) := by
    rintro ⟨h0, h1⟩
    apply hb
    funext i
    fin_cases i
    · exact sub_eq_zero.mp h0
    · exact sub_eq_zero.mp h1
  exact out_separates n k q w ε hq hw hε
    (b 0 - y₀ 0) (b 1 - y₀ 1) hne e0 e1 e2

end GenericSeed

/-! Native-seed endpoint integration: no additional spatial assumption. -/

section Native

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)
  (hseed : code.seed.length = 1) (scalePred : ℕ) (decoder : List (Option ℕ))

local notation "n" => code.tiles.length
local notation "Y₀" => R5SeedStaticFacts.Y₀ code hseed
/-- The native seed assembly. -/
noncomputable abbrev seedA :=
  (R5NativeKeysClaims.nD code hcode hseed scalePred decoder).simulator.seedState.1

theorem nativeSeedCover : SeedCover n Y₀ (seedA code hcode hseed scalePred decoder) := by
  intro p hp
  obtain ⟨k, q, hpos, hq, _⟩ :=
    R5SeedStaticFacts.seed_cell_cases code hcode hseed scalePred decoder hp
  obtain ⟨hx0, hx1, hy0, hy1, hz0, hz1, haxis, _⟩ := hq.1
  exact ⟨k, q, hpos, hx0, hx1, hy0, hy1, hz0, hz1,
    fun h => (haxis h).2⟩

end Native

end Tile.Section4.Round3.R5SeedAwayOut
#print axioms Tile.Section4.Round3.R5SeedAwayOut.nativeSeedCover