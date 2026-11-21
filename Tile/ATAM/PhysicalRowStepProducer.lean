/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.WindowedForcedPrefix
import Tile.ATAM.RowStep


set_option autoImplicit false


namespace Tile.ATAM.RowStep


variable {Label : Type} [DecidableEq Label]
variable {S : System 3 Label}


/-- Raw cut data after one literal placement.  Occupancy and the tile ledger
are extended, the newly occupied position is removed from the live-vacancy
ledger, and existing face facts are retained. -/
def RawSpec.afterPlacement (spec : RawSpec Label) (x : S.Placement) :
    RawSpec Label := by
  classical
  exact
    { occupied := insert x.position spec.occupied
      vacant := spec.vacant.erase x.position
      tiles := spec.tiles ++ [(x.position, x.tile)]
      faces := spec.faces }


end Tile.ATAM.RowStep


namespace Tile.ATAM.PhysicalRowStepProducer


open Tile.Geometry Tile.ATAM.System
open RowRecurrence RowStep WindowedForcedPrefix


variable {Label : Type} [DecidableEq Label]
variable {Control : Type*} {S : System 3 Label}


local instance : DecidableEq Pos :=
  fun p q => Fintype.decidablePiFintype p q


/-! ## Cut specifications and literal raw ledgers -/


/-- A representation-free physical certificate schema for one chronological
cut.  `planned_eq` pins the bundled move to the program's actual i-th move;
`ExactAt` and `OutsideAt` below are predicates on the actual state. -/
structure CutSpec (S : System 3 Label) (Control : Type*)
    (P : Program S Control) (k : ℕ) (c : Control)
    (i : Fin (P.plan k c).length) where
  planned : S.Placement
  planned_eq : planned = (P.plan k c).get i
  window : Finset Pos


/-- Exact finite-window move required at the actual state of this cut. -/
def CutSpec.ExactAt {P : Program S Control} {k : ℕ} {c : Control}
    {i : Fin (P.plan k c).length}
    (Q : CutSpec S Control P k c i) (st : S.State) : Prop :=
  ExactMove S st Q.window Q.planned.position Q.planned.tile


/-- Whole-lattice exterior inertness required at the actual cut state. -/
def CutSpec.OutsideAt {P : Program S Control} {k : ℕ} {c : Control}
    {i : Fin (P.plan k c).length}
    (Q : CutSpec S Control P k c i) (st : S.State) : Prop :=
  OutsideInert S st Q.window


/-- The complete state predicate discharged by a literal cut ledger. -/
def CutSpec.Holds {P : Program S Control} {k : ℕ} {c : Control}
    {i : Fin (P.plan k c).length}
    (Q : CutSpec S Control P k c i) (st : S.State) : Prop :=
  Q.ExactAt st ∧ Q.OutsideAt st


/-- One physical cut certificate for every actual planned move. -/
def CutSpecFamily (P : Program S Control) :=
  ∀ k c (i : Fin (P.plan k c).length), CutSpec S Control P k c i


/-- Raw literal data at every boundary 0,...,plan.length. -/
def RawCutFamily (P : Program S Control) :=
  ∀ k c, Fin ((P.plan k c).length + 1) → RawSpec Label


/-- Every occupied raw position has a recorded tile value. -/
def TileLedgerComplete (spec : RawSpec Label) : Prop :=
  ∀ p ∈ spec.occupied, ∃ t, (p, t) ∈ spec.tiles


/-- The tile ledger records at most one tile value at each position. -/
def TileLedgerFunctional (spec : RawSpec Label) : Prop :=
  ∀ p t u, (p, t) ∈ spec.tiles → (p, u) ∈ spec.tiles → t = u


/-- The raw cut family starts at `P.raw` and advances by exactly the next
planned placement.  This is the representation-independent "prefix ledger"
condition used by the fold. -/
def RawCutFold (P : Program S Control) (rawCut : RawCutFamily P) : Prop :=
  (∀ k c, rawCut k c 0 = P.raw k c) ∧
    ∀ k c (i : Fin (P.plan k c).length),
      rawCut k c i.succ =
        (rawCut k c i.castSucc).afterPlacement ((P.plan k c).get i)


/-- The chronological list recorded by an i-step prefix is exactly the first i
program placements. -/
def RecordedPlanPrefix (P : Program S Control) (k : ℕ) (c : Control)
    {n : ℕ} (fp : ForcedPrefix S n) : Prop :=
  recorded fp = (P.plan k c).take n


/-! ## Raw-core transport -/


/-- An advertised exact move is genuinely attachable. -/
theorem canAttach_of_exactMove {st : S.State} {window : Finset Pos}
    {pos : Pos} {tile : TileType 3 (GluePort Label)}
    (hexact : ExactMove S st window pos tile) :
    S.CanAttach st pos tile := by
  rcases hexact with ⟨hpos, hlocal⟩
  have hfront : (pos, tile) ∈ gridFrontier S st :=
    (hlocal pos tile hpos).2 ⟨rfl, rfl⟩
  simpa [gridFrontier] using hfront


/-- Tile lookup from a complete functional raw ledger. -/
theorem rawCore_tile_eq_of_complete
    (spec : RawSpec Label) (A : RawAssembly 3 (GluePort Label))
    (hcore : RawCore spec A)
    (_hcomplete : TileLedgerComplete spec)
    (_hfunctional : TileLedgerFunctional spec)
    {p : Pos} {t : TileType 3 (GluePort Label)}
    (ht : (p, t) ∈ spec.tiles) :
    A p = some t := by
  exact hcore.2.1 (p, t) ht


/-- At every occupied position a complete functional ledger determines one
unique tile, and `RawCore` gives that exact physical value. -/
theorem rawCore_value_unique
    (spec : RawSpec Label) (A : RawAssembly 3 (GluePort Label))
    (hcore : RawCore spec A)
    (hcomplete : TileLedgerComplete spec)
    (hfunctional : TileLedgerFunctional spec)
    {p : Pos} (hp : p ∈ spec.occupied) :
    ∃! t, (p, t) ∈ spec.tiles ∧ A p = some t := by
  rcases hcomplete p hp with ⟨t, ht⟩
  refine ⟨t, ⟨ht, rawCore_tile_eq_of_complete
    spec A hcore hcomplete hfunctional ht⟩, ?_⟩
  intro u hu
  exact hfunctional p u t hu.1 ht


/-- Placing the exact next move transports `RawCore` to the literal successor
specification.  No enumeration is used. -/
theorem rawCore_afterPlacement
    (spec : RawSpec Label) (st : S.State) (x : S.Placement)
    {window : Finset Pos}
    (hcore : RawCore spec st.1)
    (hexact : ExactMove S st window x.position x.tile) :
    RawCore (spec.afterPlacement x)
      (S.attachState st x.position x.tile
        (canAttach_of_exactMove (S := S) hexact)).1 := by
  have hattach : S.CanAttach st x.position x.tile :=
    canAttach_of_exactMove (S := S) hexact
  have hvac : Configuration.Vacant st.1 x.position := by
    exact hattach.2.1
    -- CHECK: `CanAttach = tileSet-membership ∧ EnabledAt`, and the first
    -- conjunct of `EnabledAt` is `Configuration.Vacant`, as in System.lean.
  unfold Configuration.Vacant at hvac
  rw [S.attachState_val]
  unfold RawCore at hcore ⊢
  refine ⟨?_, ?_, ?_⟩
  · change (st.1.place x.position x.tile).support =
      {p | p ∈ insert x.position spec.occupied}
    ext p
    change (st.1.place x.position x.tile) p ≠ none ↔
      p ∈ insert x.position spec.occupied
    by_cases hp : p = x.position
    · subst p
      simp
    · rw [Configuration.place_of_ne st.1 x.tile hp]
      simp only [Finset.mem_insert, hp, false_or]
      have hsupport : p ∈ st.1.support ↔ p ∈ spec.occupied := by
        rw [hcore.1]
        rfl
      exact hsupport
  · change ∀ v ∈ spec.tiles ++ [(x.position, x.tile)],
      (st.1.place x.position x.tile) v.1 = some v.2
    intro v hv
    rcases List.mem_append.mp hv with hold | hnew
    · have holdValue := hcore.2.1 v hold
      have hne : v.1 ≠ x.position := by
        intro heq
        have hvAt : st.1 x.position = some v.2 := by
          simpa [heq] using holdValue
        rw [hvac] at hvAt
        simp at hvAt
      rw [Configuration.place_of_ne st.1 x.tile hne]
      exact holdValue
    · have hvEq : v = (x.position, x.tile) := by
        simpa using hnew
      subst v
      exact Configuration.place_same st.1 x.position x.tile
  · change ∀ f ∈ spec.faces, ∃ t,
      (st.1.place x.position x.tile) f.1 = some t ∧
        t f.2.1 = f.2.2
    intro f hf
    rcases hcore.2.2 f hf with ⟨t, hvalue, hface⟩
    have hne : f.1 ≠ x.position := by
      intro heq
      have hfAt : st.1 x.position = some t := by
        simpa [heq] using hvalue
      rw [hvac] at hfAt
      simp at hfAt
    refine ⟨t, ?_, hface⟩
    rw [Configuration.place_of_ne st.1 x.tile hne]
    exact hvalue


/-! ## One cut -/


/-- `recorded` respects the generic snoc constructor. -/
theorem recorded_snoc {N : ℕ} (before : ForcedPrefix S N)
    (pos : Pos) (tile : TileType 3 (GluePort Label))
    (frontier : ∀ p t,
      S.CanAttach (before.state (Fin.last N)) p t ↔
        (p = pos ∧ t = tile)) :
    recorded (before.snoc pos tile frontier) =
      recorded before ++ [(⟨pos, tile⟩ : S.Placement)] := by
  -- CHECK: this unfolds the verified `ForcedPrefix.snoc` implementation,
  -- whose `pos` and `tile` fields are `Fin.snoc` of the old fields.
  unfold recorded
  rw [List.ofFn_succ_last]
  simp only [ForcedPrefix.snoc, Fin.snoc_castSucc, Fin.snoc_last]


/-- Extend an already-forced i-prefix by the planned i-th move. -/
theorem forced_step_of_cutSpec
    {P : Program S Control} {k : ℕ} {c : Control}
    (i : Fin (P.plan k c).length)
    (Q : CutSpec S Control P k c i)
    (before : ForcedPrefix S i.1)
    (hspec : Q.Holds (before.state (Fin.last i.1))) :
    ∃ after : ForcedPrefix S (i.1 + 1),
      after.state 0 = before.state 0 ∧
      recorded after =
        recorded before ++ [(P.plan k c).get i] ∧
      (after.state (Fin.last (i.1 + 1))).1 =
        (before.state (Fin.last i.1)).1.place
          ((P.plan k c).get i).position
          ((P.plan k c).get i).tile := by
  have hfront : ∀ p t,
      S.CanAttach (before.state (Fin.last i.1)) p t ↔
        (p = Q.planned.position ∧ t = Q.planned.tile) :=
    one_forced_of_exactMove S Q.planned.position Q.planned.tile
      hspec.1 hspec.2
  let after : ForcedPrefix S (i.1 + 1) :=
    before.snoc Q.planned.position Q.planned.tile hfront
  refine ⟨after, ?_, ?_, ?_⟩
  · -- CHECK: theorem name/signature is the verified snoc-state-zero API.
    simpa [after] using
      (ForcedPrefix.snoc_state_zero before
        Q.planned.position Q.planned.tile hfront)
  · calc
      recorded after =
          recorded before ++
            [(⟨Q.planned.position, Q.planned.tile⟩ : S.Placement)] := by
        simpa [after] using
          recorded_snoc before Q.planned.position Q.planned.tile hfront
      _ = recorded before ++ [Q.planned] := by simp
      _ = recorded before ++ [(P.plan k c).get i] := by
        rw [Q.planned_eq]
  · -- `snoc_state_last_val` is the raw-level handoff supplied by Module 1.
    simpa [after, Q.planned_eq] using
      (ForcedPrefix.snoc_state_last_val before
        Q.planned.position Q.planned.tile hfront)


/-! ## Whole-row cut fold -/


/-- Inductive physical invariant consumed by the row fold: whenever `fp` is
the already-built i-prefix from `start`, its actual last state satisfies the
literal cut-i certificate. -/
def CutStateInvariant (P : Program S Control)
    (cuts : CutSpecFamily P) (rawCut : RawCutFamily P)
    (k : ℕ) (c : Control) (start : S.State) : Prop :=
  ∀ (i : Fin (P.plan k c).length) (fp : ForcedPrefix S i.1),
    fp.state 0 = start →
    RecordedPlanPrefix P k c fp →
    RawCore (rawCut k c i.castSucc)
      (fp.state (Fin.last i.1)).1 →
    (cuts k c i).Holds (fp.state (Fin.last i.1))


/-- Boundary publication/controller decoding is deliberately external to the
cut fold.  This is the Module-9 obligation. -/
def BoundaryObligation (P : Program S Control) : Prop :=
  ∀ k c (start : S.State), Ready P k c start.1 →
    ∀ fp : ForcedPrefix S (P.plan k c).length,
      fp.state 0 = start →
      recorded fp = P.plan k c →
      CoreOutcome P k c
        (fp.state (Fin.last (P.plan k c).length))


/-- Fold exact per-cut certificates into the construction-specific
`PhysicalRowStep`.  The contextual-gate premise of `PhysicalRowStep` is not
used: exact whole-lattice uniqueness is strictly stronger. -/
theorem physicalRowStep_of_cutSpecs
    (P : Program S Control) (C : CutTable P)
    (cuts : CutSpecFamily P)
    (rawCut : RawCutFamily P)
    (hrawFold : RawCutFold P rawCut)
    (hinvariant : ∀ k c, P.active c = true →
      ∀ st : S.State, Ready P k c st.1 →
        CutStateInvariant P cuts rawCut k c st)
    (hboundary : BoundaryObligation P) :
    PhysicalRowStep P C := by
  intro k c hactive _hgates st hready
  have hInv : CutStateInvariant P cuts rawCut k c st :=
    hinvariant k c hactive st hready
  have hraw0 :
      RawCore (rawCut k c 0) st.1 := by
    rw [hrawFold.1 k c]
    exact hready.1.1


  have build : ∀ n (hn : n ≤ (P.plan k c).length),
      ∃ fp : ForcedPrefix S n,
        fp.state 0 = st ∧
        recorded fp = (P.plan k c).take n ∧
        RawCore
          (rawCut k c
            ⟨n, Nat.lt_succ_of_le hn⟩)
          (fp.state (Fin.last n)).1 := by
    intro n
    induction n with
    | zero =>
        intro _hn
        refine ⟨ForcedPrefix.nil st, rfl, ?_, ?_⟩
        · simp [recorded]
        · exact hraw0
    | succ n ih =>
        intro hn
        have hnlt : n < (P.plan k c).length := by omega
        have hnle : n ≤ (P.plan k c).length := by omega
        obtain ⟨before, hzero, hrecorded, hraw⟩ := ih hnle
        let idx : Fin (P.plan k c).length := ⟨n, hnlt⟩
        have hrawBefore :
            RawCore (rawCut k c idx.castSucc)
              (before.state (Fin.last n)).1 := by
          simpa [idx] using hraw
        have hspec :
            (cuts k c idx).Holds (before.state (Fin.last n)) :=
          hInv idx before hzero
            (by simpa [RecordedPlanPrefix, idx] using hrecorded)
            hrawBefore
        obtain ⟨after, hzeroAfter, hrecordAfter, hlast⟩ :=
          forced_step_of_cutSpec (S := S) (P := P)
            (k := k) (c := c) idx (cuts k c idx) before hspec


        have hexact :
            ExactMove S (before.state (Fin.last n))
              (cuts k c idx).window
              ((P.plan k c).get idx).position
              ((P.plan k c).get idx).tile := by
          have hx := hspec.1
          unfold CutSpec.ExactAt at hx
          simpa [(cuts k c idx).planned_eq] using hx


        have hplaced :
            RawCore
              ((rawCut k c idx.castSucc).afterPlacement
                ((P.plan k c).get idx))
              ((before.state (Fin.last n)).1.place
                ((P.plan k c).get idx).position
                ((P.plan k c).get idx).tile) := by
          have h := rawCore_afterPlacement
            (S := S) (spec := rawCut k c idx.castSucc)
            (st := before.state (Fin.last n))
            (x := (P.plan k c).get idx)
            (window := (cuts k c idx).window)
            hrawBefore hexact
          rw [S.attachState_val] at h
          exact h


        have hnextRaw :
            RawCore (rawCut k c idx.succ)
              (after.state (Fin.last (n + 1))).1 := by
          rw [hrawFold.2 k c idx]
          rw [hlast]
          exact hplaced


        refine ⟨after, hzeroAfter.trans hzero, ?_, ?_⟩
        · calc
            recorded after =
                recorded before ++ [(P.plan k c).get idx] := hrecordAfter
            _ = (P.plan k c).take n ++
                [(P.plan k c).get idx] := by rw [hrecorded]
            _ = (P.plan k c).take (n + 1) := by
              simpa [idx] using
                (List.take_succ_eq_append_getElem
                  (l := P.plan k c) hnlt).symm
        · simpa [idx] using hnextRaw


  obtain ⟨fp, hzero, hrecordedTake, _hrawFinal⟩ :=
    build (P.plan k c).length (Nat.le_refl _)
  have hrecorded : recorded fp = P.plan k c := by
    simpa using hrecordedTake
  refine ⟨fp, hzero, hrecorded, ?_⟩
  exact hboundary k c st hready fp hzero hrecorded


end Tile.ATAM.PhysicalRowStepProducer

#print axioms Tile.ATAM.PhysicalRowStepProducer.canAttach_of_exactMove
#print axioms Tile.ATAM.PhysicalRowStepProducer.rawCore_tile_eq_of_complete
#print axioms Tile.ATAM.PhysicalRowStepProducer.rawCore_value_unique
#print axioms Tile.ATAM.PhysicalRowStepProducer.rawCore_afterPlacement
#print axioms Tile.ATAM.PhysicalRowStepProducer.recorded_snoc
#print axioms Tile.ATAM.PhysicalRowStepProducer.forced_step_of_cutSpec
#print axioms Tile.ATAM.PhysicalRowStepProducer.physicalRowStep_of_cutSpecs
