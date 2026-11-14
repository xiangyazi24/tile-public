/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Successful
import Tile.ATAM.TerminalExtension
import Tile.ATAM.Transitivity

/-!
# MW17: terminal extension of a blocker (TERM1) and the low-terminal contradiction (TERM2)

Plan §7.10 row `MW17/Terminal` (declarations `blocker_terminalExtension` [TERM1],
`lowTerminal_false` [TERM2]; contract: *extend the supplied blocker itself; no hidden
blocker construction*), §3 rows TERM1 ("terminal extension of α_final stays below h"; proof
(F, P); v7: use `TerminalExtension.lean:345` and `Produces.trans`, `Transitivity.lean:814`;
`:828` drops the extension relation to the blocker) and TERM2 ("terminal image forces block
`(N+1, 11)` at `y ≥ h` ⇒ contradiction"; proof (F, P)).  Paper sources: F r01 G6–G7,
P r07 C2.9 (frozen binders and exact cores), D r07 (TERM1/TERM2 READY as conditional
consumers), P r09 rows 47–48 (TERM1: extend the specified blocker, retain its inclusion and
compose seed production; TERM2: derive `EmptyUndefined`, terminal soundness at `(N+1, 11)`).

* **TERM1** (`blocker_terminalExtension_of_seedBelow`, `blocker_terminalExtension`).  At
  temperature one, let `α` be seed-produced and conflict with every h-successful path (a
  *blocker*, supplied by the caller; GB4 is its producer, not this file).  The terminal
  extension `β` **of `α` itself** (`ATAM.System.exists_terminalExtension`) is produced from
  `α`, seed-produced (`ATAM.System.Produces.trans`), terminal, contains `α`, and has every
  tile strictly below `h`: a tile at height `≥ h` would give (H3) an h-successful path all
  of whose nodes are tiles of `β`, while the conflict of `α` with it persists in `β`
  (PATH5).  Generic form under H3's seed-height premise; MW17 form at `h = 10m` under
  `EquivalentProductions` with `T_N` (seed premise from SIM3).  The plan's "α below h" is
  not needed (it follows from the conclusion).
* **TERM2** (`terminal_high_tile`, `lowTerminal_false`).  Under
  `EquivalentProductions R id S T_N`, every seed-produced terminal simulator state has a
  tile at height `≥ 11m`: terminal soundness and W5 make its represented configuration
  `K_∞`, whose support `L_N` contains `(N+1, 11)`; the decoder is empty-undefined
  (`Blocks.Representation.emptyUndefined_of_finite_supports`, from the finite simulator
  seed and SIM2's finite seed image — derived, not assumed), so block `(N+1, 11)` is
  physically occupied, by a cell of height `≥ 11m > 10m = h`.  Hence a produced terminal
  state below `h` is a contradiction.
* `blocker_false` — TERM1 and TERM2 together: under the MW17 setup no blocker exists.

## Exported declarations (plan §7.10 row `MW17/Terminal`)

* `Tile.MW17.blocker_terminalExtension_of_seedBelow` — **TERM1**, generic.
* `Tile.MW17.blocker_terminalExtension` — **TERM1**, MW17 instance.
* `Tile.MW17.terminal_high_tile` — **TERM2** core (positive form).
* `Tile.MW17.lowTerminal_false` — **TERM2**.
* `Tile.MW17.blocker_false` — TERM1 + TERM2.
* Non-vacuity: `Tile.MW17.identity_terminal_high_tile` (TERM2's core on the scale-one
  identity self-simulation of `T_N`: `K_∞` has a tile at height `≥ 11`), and
  `Tile.MW17.CompetitionExample` (TERM1 on a four-tile temperature-one system with a
  nonempty set of h-successful paths at `h = 2` and an actual blocker: the competing tile
  `B` at `(1, 0)` blocks every h-successful path, which must start with `A` at `(1, 0)`).
-/

namespace Tile

open Geometry

namespace MW17

open ATAM ATAM.Paths Simulation

universe u v

/-- **TERM1 (generic)** (plan §7.10 `blocker_terminalExtension`; F r01 G6, P r07 C2.9).  At
temperature one, with every seed cell at height `≤ h − 2` (H3's premise), let `α` be
seed-produced and conflict with every h-successful path.  Then `α` itself has a terminal
extension `β`: produced from `α`, seed-produced, terminal, `α ⊆ β`, and every tile of `β`
strictly below `h`. -/
theorem blocker_terminalExtension_of_seedBelow {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne) {h : ℤ}
    (hseed : ∀ p ∈ S.seed.support, p 1 + 1 < h) {α : S.State} (hα : S.Producible α)
    (hblock : ∀ P : TypedPath 2 S.glue.interactionLaw, HSucc S h P → TypedWord.Conflict α.1 P.nodes) :
    ∃ β : S.State, S.Produces α β ∧ S.Producible β ∧ S.Terminal β ∧
      Configuration.IsSubconfiguration α.1 β.1 ∧
        ∀ (p : Position 2) (t : TileType 2 (GluePort Label)), β.1 p = some t → p 1 < h := by
  obtain ⟨β, hprod, hterm⟩ := S.exists_terminalExtension α
  have hβ : S.Producible β := System.Produces.trans S hα hprod
  refine ⟨β, hprod, hβ, hterm, System.Produces.isSubconfiguration S hprod, fun p t hp => ?_⟩
  by_contra hhigh
  have hhigh' : h ≤ p 1 := by omega
  obtain ⟨P, hP, hplaced⟩ := exists_hsucc_of_high_of_seedBelow S htemp hseed hβ hp hhigh'
  obtain ⟨n, hn, t', ht', hne⟩ := (conflict_mono_of_produces S hprod P (hblock P hP)).1
  rw [hplaced n hn] at ht'
  exact hne (Option.some.inj ht').symm

section Instance

variable {SimulatorLabel : Type v} [DecidableEq SimulatorLabel]
  {S : System 2 SimulatorLabel} {N : ℕ} {scale : ℕ+}
  {R : Blocks.Representation 2 2 scale (TileType 2 (GluePort SimulatorLabel))
    (TileType 2 (GluePort (Witness.FlippedL.Label.{u} N)))}

/-- **TERM1 (MW17 instance).**  At temperature one, under `EquivalentProductions` with the
flipped-L target, a seed-produced blocker `α` of every h-successful path at `h = 10m` has a
seed-produced terminal extension `β ⊇ α` with every tile below `10m`. -/
theorem blocker_terminalExtension (htemp : S.TemperatureOne)
    (heq : EquivalentProductions R (Blocks.SliceEmbedding.sameDimension 2) S
      (Witness.FlippedL.system.{u} N))
    {α : S.State} (hα : S.Producible α)
    (hblock : ∀ P : TypedPath 2 S.glue.interactionLaw,
      HSucc S (height (Blocks.scaleInt scale)) P → TypedWord.Conflict α.1 P.nodes) :
    ∃ β : S.State, S.Produces α β ∧ S.Producible β ∧ S.Terminal β ∧
      Configuration.IsSubconfiguration α.1 β.1 ∧
        ∀ (p : Position 2) (t : TileType 2 (GluePort SimulatorLabel)), β.1 p = some t →
          p 1 < height (Blocks.scaleInt scale) := by
  refine blocker_terminalExtension_of_seedBelow S htemp ?_ hα hblock
  intro p hp
  have hb := ((seed_support_cross heq (Witness.FlippedL.seed_support N)).2 p hp).2.2.2
  have hm := Blocks.scaleInt_pos scale
  simp only [height]
  omega

/-- **TERM2, core (positive form).**  Under `EquivalentProductions` with the flipped-L target,
every seed-produced terminal simulator state has a tile at height `≥ 11m`, inside the
physical block of the target cell `(N+1, 11)`. -/
theorem terminal_high_tile
    (heq : EquivalentProductions R (Blocks.SliceEmbedding.sameDimension 2) S
      (Witness.FlippedL.system.{u} N))
    {β : S.State} (hβ : S.Producible β) (hterm : S.Terminal β) :
    ∃ (p : Position 2) (t : TileType 2 (GluePort SimulatorLabel)), β.1 p = some t ∧
      11 * Blocks.scaleInt scale ≤ p 1 := by
  have : Infinite (Position 2) :=
    Infinite.of_injective (fun z : ℤ => (fun _ => z : Position 2)) (fun a b hab => congrFun hab 0)
  have hraw := heq.terminal_sound hβ hterm
  have hsupp := Witness.FlippedL.rawTerminal_support N hraw
  have hempty : R.EmptyUndefined := by
    refine R.emptyUndefined_of_finite_supports (Blocks.SliceEmbedding.sameDimension 2) S.seed
      S.seed_finite ?_
    rw [represented_seed_eq heq, Witness.FlippedL.seed_support]
    exact Set.finite_singleton _
  have hpos : Witness.FlippedL.pos N (N + 1 + 11) = Witness.FlippedL.point (N + 1) 11 := by
    rw [Witness.FlippedL.pos_of_lt (by omega)]
    congr 1
    push_cast
    ring
  have hq : Witness.FlippedL.point (N + 1) 11 ∈
      (R.represented (Blocks.SliceEmbedding.sameDimension 2) β.1).support := by
    rw [hsupp]
    exact Witness.FlippedL.mem_L_iff.mpr ⟨N + 1 + 11, hpos⟩
  have hocc := R.occupiedBlock_of_mem_represented_support _ β.1 hempty hq
  rw [Blocks.SliceEmbedding.sameDimension_embed] at hocc
  obtain ⟨cell, hcell, hcellS⟩ := (Blocks.occupiedBlock_iff_exists_physical β.1 _).mp hocc
  have hidx := (Blocks.mem_cells_iff scale _ cell).mp hcell
  obtain ⟨h1, -⟩ := Blocks.coordinate_bounds_of_blockIndex_eq scale cell 1 11
    (by rw [hidx]; exact Witness.FlippedL.point_one _ _)
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hcellS
  exact ⟨cell, t, ht, by linarith⟩

/-- **TERM2** (plan §7.10 `lowTerminal_false`; F r01 G7, P r07 C2.9, P r09 row 48).  Under
`EquivalentProductions` with the flipped-L target, a seed-produced terminal simulator state
with every tile below `h = 10m` is a contradiction. -/
theorem lowTerminal_false
    (heq : EquivalentProductions R (Blocks.SliceEmbedding.sameDimension 2) S
      (Witness.FlippedL.system.{u} N))
    {β : S.State} (hβ : S.Producible β) (hterm : S.Terminal β)
    (hlow : ∀ (p : Position 2) (t : TileType 2 (GluePort SimulatorLabel)), β.1 p = some t →
      p 1 < height (Blocks.scaleInt scale)) : False := by
  obtain ⟨p, t, hp, hh⟩ := terminal_high_tile heq hβ hterm
  have h1 := hlow p t hp
  have hm := Blocks.scaleInt_pos scale
  simp only [height] at h1
  omega

/-- **TERM1 + TERM2.**  At temperature one, under `EquivalentProductions` with the flipped-L
target, no seed-produced state conflicts with every h-successful path at `h = 10m`. -/
theorem blocker_false (htemp : S.TemperatureOne)
    (heq : EquivalentProductions R (Blocks.SliceEmbedding.sameDimension 2) S
      (Witness.FlippedL.system.{u} N))
    {α : S.State} (hα : S.Producible α)
    (hblock : ∀ P : TypedPath 2 S.glue.interactionLaw,
      HSucc S (height (Blocks.scaleInt scale)) P → TypedWord.Conflict α.1 P.nodes) : False := by
  obtain ⟨β, -, hβ, hterm, -, hlow⟩ := blocker_terminalExtension htemp heq hα hblock
  exact lowTerminal_false heq hβ hterm hlow

end Instance

/-! ### Non-vacuity -/

/-- **Non-vacuity of TERM2's core.**  For the scale-one identity self-simulation of the
flipped-L target `T_N`, the produced terminal `K_∞` has a tile at height `≥ 11`
(so the low-terminal hypothesis of TERM2 fails there, as it must). -/
theorem identity_terminal_high_tile (N : ℕ) :
    ∃ (p : Position 2) (t : TileType 2 (GluePort (Witness.FlippedL.Label.{u} N))),
      (Witness.FlippedL.full.{u} N).1 p = some t ∧ 11 ≤ p 1 := by
  obtain ⟨p, t, hp, hh⟩ := terminal_high_tile (identity_equivalentProductions _)
    (Witness.FlippedL.full_producible N) (Witness.FlippedL.full_terminal N)
  exact ⟨p, t, hp, by simpa [Blocks.scaleInt] using hh⟩

/-! #### TERM1 on a system with an actual blocker -/

namespace CompetitionExample

open Witness.FlippedL (mkTile point point_zero point_one eq_point)
open Geometry.Planar (east west north south direction_cases)

/-- Glue labels: `false` = `a` (horizontal), `true` = `b` (vertical). -/
abbrev Label := Bool

/-- Every glue has strength one. -/
def physics : GluePhysics Label := ⟨fun _ => 1⟩

/-- The seed type: east glue `a`. -/
def tS : TileType 2 (GluePort Label) := mkTile none (some false) none none
/-- The climbing type: west glue `a`, north glue `b`. -/
def tA : TileType 2 (GluePort Label) := mkTile (some true) none none (some false)
/-- The competing dead end: west glue `a` only. -/
def tB : TileType 2 (GluePort Label) := mkTile none none none (some false)
/-- The column type: south and north glue `b`. -/
def tC : TileType 2 (GluePort Label) := mkTile (some true) none (some true) none

theorem tA_ne_tB : tA ≠ tB := fun h => by simpa [tA, tB, mkTile, north] using congrFun h north

/-- The inventory. -/
def tiles : Finset (TileType 2 (GluePort Label)) := {tS, tA, tB, tC}

/-- The seed: `tS` at the origin. -/
def seed : RawAssembly 2 (GluePort Label) := fun p => if p = Position.origin then some tS else none

theorem seed_origin : seed Position.origin = some tS := by simp [seed]

theorem seed_of_ne {p : Position 2} (h : p ≠ Position.origin) : seed p = none := by
  simp [seed, h]

theorem seed_support : seed.support = {Position.origin} := by
  ext p
  simp only [Configuration.support, Set.mem_ofPred_eq, Set.mem_singleton_iff, seed]
  split_ifs with h <;> simp [h]

/-- The four-tile temperature-one system. -/
def system : System 2 Label where
  glue := physics
  tileSet := tiles
  seed := seed
  temperature := 1
  temperature_pos := by decide
  seed_finite := by rw [seed_support]; exact Set.finite_singleton _
  seed_isAssembly := by
    rw [IsAssembly, seed_support]
    refine ⟨Set.singleton_nonempty _, fun p hp q hq => ?_⟩
    simp only [Set.mem_singleton_iff] at hp hq
    subst p q
    exact Relation.ReflTransGen.refl
  seed_usesOnly := by
    intro p t hp
    by_cases h : p = Position.origin
    · subst p
      rw [seed_origin] at hp
      cases hp
      simp [tiles]
    · rw [seed_of_ne h] at hp
      cases hp
  seed_stable := by
    apply stable_one_of_bindingConnected
    rw [BindingConnected, seed_support]
    intro p hp q hq
    simp only [Set.mem_singleton_iff] at hp hq
    subst p q
    exact Relation.ReflTransGen.refl

theorem temperatureOne : system.TemperatureOne := rfl

theorem bond_pos {x y : GluePort Label} (h : 0 < physics.bond x y) : ∃ a, x = some a ∧ y = some a := by
  cases x <;> cases y <;> simp [GluePhysics.bond] at h
  rename_i a b
  by_cases hab : a = b
  · exact ⟨a, rfl, by rw [hab]⟩
  · simp [hab] at h

theorem bondStrength_eq (t n : TileType 2 (GluePort Label)) (e : Direction 2) :
    bondStrength system.glue.interactionLaw t n e = physics.bond (t e) (n e.opposite) := rfl

theorem coords_of_translate {v p q : Position 2} (h : Position.translate v p = q) :
    p 0 = q 0 - v 0 ∧ p 1 = q 1 - v 1 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Position.translate_apply] at h0 h1
  omega

theorem step_west' : west.step = point (-1) 0 := Witness.FlippedL.step_west
theorem step_east' : east.step = point 1 0 := Witness.FlippedL.step_east
theorem step_south' : south.step = point 0 (-1) := Witness.FlippedL.step_south

/-- The blocker: `tB` attached at `(1, 0)`. -/
theorem canAttach_tB : system.CanAttach system.seedState (point 1 0) tB := by
  refine ⟨by simp [system, tiles], ?_, ?_⟩
  · show seed (point 1 0) = none
    exact seed_of_ne (fun h => by simpa using congrFun h 0)
  · show 1 ≤ attachmentStrength system.glue.interactionLaw seed (point 1 0) tB
    have hc : contribution system.glue.interactionLaw seed (point 1 0) tB west = 1 := by
      have hw : Position.translate west.step (point 1 0) = Position.origin := by
        rw [step_west', Witness.FlippedL.translate_point]
        norm_num [Witness.FlippedL.point_zero_zero]
      unfold contribution
      rw [hw, seed_origin]
      rfl
    unfold attachmentStrength
    rw [← hc]
    exact Finset.single_le_sum (f := fun e => contribution system.glue.interactionLaw seed
      (point 1 0) tB e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ west)

/-- The blocker state `σ + tB@(1,0)`. -/
def blocker : system.State := system.attachState system.seedState (point 1 0) tB canAttach_tB

theorem blocker_producible : system.Producible blocker :=
  Or.inl (Relation.ReflTransGen.single (system.canAttach_oneStep _ _ _ canAttach_tB))

theorem blocker_at : blocker.1 (point 1 0) = some tB := by
  rw [blocker, System.attachState_val]
  exact Configuration.place_same _ _ _

/-- The first node of an h-successful path (`h = 2`) is `tA` at `(1, 0)`. -/
theorem hsucc_head {P : TypedPath 2 system.glue.interactionLaw} (hP : HSucc system 2 P) :
    P.head = (point 1 0, tA) := by
  obtain ⟨⟨parent, hanch⟩, hlast, -⟩ := hP
  -- the parent is the seed tile
  have hpar : parent.1 = Position.origin ∧ parent.2 = tS := by
    have h := hanch.parent_occupied
    change seed parent.1 = some parent.2 at h
    by_cases ho : parent.1 = Position.origin
    · rw [ho, seed_origin] at h
      exact ⟨ho, (Option.some.inj h).symm⟩
    · rw [seed_of_ne ho] at h
      cases h
  obtain ⟨dir, hdir, hbond⟩ := hanch.parent_step
  rw [hpar.2, bondStrength_eq] at hbond
  obtain ⟨a, ha1, ha2⟩ := bond_pos hbond
  -- only the east port of `tS` is non-blank: the step is from the west
  have hdw : dir = west := by
    rcases direction_cases dir with rfl | rfl | rfl | rfl
    · simp [tS, mkTile, west] at ha2
    · rfl
    · simp [tS, mkTile, south] at ha2
    · simp [tS, mkTile, north] at ha2
  subst hdw
  have ha : a = false := by simpa [tS, mkTile, east] using ha2.symm
  subst ha
  have hpos : P.head.1 = point 1 0 := by
    rw [hpar.1] at hdir
    obtain ⟨h0, h1⟩ := coords_of_translate hdir
    rw [eq_point P.head.1, h0, h1, step_west']
    simp
  -- the head type has west glue `a`: `tA` or `tB`
  have hinv := hanch.inventory P.head (List.head_mem _)
  have htype : P.head.2 = tA ∨ P.head.2 = tB := by
    change P.head.2 ∈ tiles at hinv
    simp only [tiles, Finset.mem_insert, Finset.mem_singleton] at hinv
    rcases hinv with h | h | h | h
    · rw [h] at ha1; simp [tS, mkTile, west] at ha1
    · exact Or.inl h
    · exact Or.inr h
    · rw [h] at ha1; simp [tC, mkTile, west] at ha1
  rcases htype with h | h
  · exact Prod.ext hpos h
  · -- `tB` is a dead end: the path cannot reach height `2`
    exfalso
    obtain ⟨x, rest, hx⟩ : ∃ x rest, P.nodes = x :: rest := by
      cases hn : P.nodes with
      | nil => exact absurd hn P.ne_nil
      | cons x rest => exact ⟨x, rest, rfl⟩
    have hxhead : P.head = x := by unfold TypedPath.head; simp [hx]
    cases rest with
    | nil =>
      have hl : P.last = x := by unfold TypedPath.last; simp [hx]
      rw [hl, ← hxhead, hpos] at hlast
      simp at hlast
    | cons y rest =>
      have hch := P.chain
      rw [hx] at hch
      obtain ⟨dir', hdir', hbond'⟩ := (List.isChain_cons_cons.mp hch).1
      rw [← hxhead, h, bondStrength_eq] at hbond'
      obtain ⟨b, -, hb2⟩ := bond_pos hbond'
      have hde : dir' = east := by
        rcases direction_cases dir' with rfl | rfl | rfl | rfl
        · rfl
        · simp [tB, mkTile, east] at hb2
        · simp [tB, mkTile, south] at hb2
        · simp [tB, mkTile, north] at hb2
      subst hde
      rw [← hxhead, hpos] at hdir'
      obtain ⟨h0, h1⟩ := coords_of_translate hdir'
      have hy : y.1 = Position.origin := by
        rw [eq_point y.1, h0, h1, step_east']
        simp [← Witness.FlippedL.point_zero_zero]
      have hvac := hanch.vacant y (by rw [hx]; simp)
      change seed y.1 = none at hvac
      rw [hy, seed_origin] at hvac
      cases hvac

/-- The blocker conflicts with every h-successful path at `h = 2`. -/
theorem blocker_blocks (P : TypedPath 2 system.glue.interactionLaw) (hP : HSucc system 2 P) :
    TypedWord.Conflict blocker.1 P.nodes := by
  refine ⟨P.head, List.head_mem _, tB, ?_, ?_⟩
  · rw [hsucc_head hP]; exact blocker_at
  · rw [hsucc_head hP]; exact tA_ne_tB.symm

/-- An h-successful path at `h = 2`: `tA@(1,0)`, `tC@(1,1)`, `tC@(1,2)`. -/
def climb : TypedPath 2 system.glue.interactionLaw where
  nodes := [(point 1 0, tA), (point 1 1, tC), (point 1 2, tC)]
  ne_nil := by simp
  simple := by
    refine ⟨?_, ?_⟩
    · simp only [TypedWord.positions, List.map_cons, List.map_nil, List.nodup_cons,
        List.mem_cons, Witness.FlippedL.point_eq_point, List.not_mem_nil,
        List.nodup_nil]
      decide
    · refine List.IsChain.cons_cons ⟨south, ?_, ?_⟩
        (List.IsChain.cons_cons ⟨south, ?_, ?_⟩ (List.isChain_singleton _))
      · rw [step_south', Witness.FlippedL.translate_point]; norm_num
      · decide
      · rw [step_south', Witness.FlippedL.translate_point]; norm_num
      · decide

theorem climb_hsucc : HSucc system 2 climb := by
  refine ⟨⟨(Position.origin, tS), ?_⟩, ?_, ?_⟩
  · refine ⟨seed_origin, ⟨west, ?_, ?_⟩, ?_, ?_⟩
    · show Position.translate west.step (point 1 0) = Position.origin
      rw [step_west', Witness.FlippedL.translate_point]
      norm_num [Witness.FlippedL.point_zero_zero]
    · show 0 < bondStrength system.glue.interactionLaw tA tS west
      decide
    · intro n hn
      simp only [climb, List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl <;> simp [system, tiles]
    · intro n hn
      simp only [climb, List.mem_cons, List.not_mem_nil, or_false] at hn
      show seed n.1 = none
      rcases hn with rfl | rfl | rfl <;>
        exact seed_of_ne (fun h => by simpa using congrFun h 0)
  · rfl
  · intro n hn
    simp only [climb, List.dropLast_cons_cons, List.dropLast_singleton, List.mem_cons,
      List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl <;> simp

/-- **Non-vacuity of TERM1.**  In the four-tile system, the set of h-successful paths at
`h = 2` is nonempty (`climb`), the state `blocker = σ + tB@(1,0)` is produced and conflicts
with every h-successful path, and TERM1 gives its terminal extension below `h`. -/
theorem example_blocker_terminalExtension :
    (∃ P, HSucc system 2 P) ∧
      (∀ P, HSucc system 2 P → TypedWord.Conflict blocker.1 P.nodes) ∧
      ∃ β : system.State, system.Produces blocker β ∧ system.Producible β ∧
        system.Terminal β ∧ Configuration.IsSubconfiguration blocker.1 β.1 ∧
          ∀ (p : Position 2) (t : TileType 2 (GluePort Label)), β.1 p = some t → p 1 < 2 := by
  refine ⟨⟨climb, climb_hsucc⟩, blocker_blocks, ?_⟩
  refine blocker_terminalExtension_of_seedBelow system temperatureOne ?_ blocker_producible
    blocker_blocks
  intro p hp
  change p ∈ seed.support at hp
  rw [seed_support, Set.mem_singleton_iff] at hp
  subst hp
  simp

end CompetitionExample

end MW17
end Tile
