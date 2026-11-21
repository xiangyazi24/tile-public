/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.RowRecurrence
import Tile.ATAM.ForcedPrefixAppend
import Tile.ATAM.InventoryReplayInert
import Tile.ATAM.FiniteStockSystem

/-! # Conditional physical row steps and finite-row composition

Raw specifications contain only finite coordinate masks, tile values, and
face values. A physical row constructor remains an explicit hypothesis.
History windows supply missing vacancy facts, independently of seed and
same-row compatibility. Contextual receiver checks distinguish an occupied
target from a unique receiver at a vacant target; occupancy never selects
between different candidates at one vacant position.
-/

namespace Tile.ATAM.RowStep
open Tile.Geometry Tile.ATAM.System RowRecurrence

variable {Label : Type} {Control : Type*} [DecidableEq Label]
local instance : DecidableEq Pos := fun p q => Fintype.decidablePiFintype p q

/-- Literal raw data, in global coordinates. No execution predicate is stored. -/
structure RawSpec (Label : Type*) where
  occupied : Finset Pos
  vacant : Finset Pos
  tiles : List (Pos × TileType 3 (GluePort Label))
  faces : List (Pos × Direction 3 × GluePort Label)

/-- Exact support and occupied tile/face values, before vacancy is justified. -/
def RawCore (spec : RawSpec Label) (A : RawAssembly 3 (GluePort Label)) : Prop :=
  A.support = {p | p ∈ spec.occupied} ∧
    (∀ v ∈ spec.tiles, A v.1 = some v.2) ∧
    (∀ f ∈ spec.faces, ∃ t, A f.1 = some t ∧ t f.2.1 = f.2.2)

/-- Complete raw entry invariant, including every live reservation. -/
def RowRaw (spec : RawSpec Label) (A : RawAssembly 3 (GluePort Label)) : Prop :=
  RawCore spec A ∧ ∀ p ∈ spec.vacant, Configuration.Vacant A p

/-- A stop boundary is a specified occupied tile publishing a specified port. -/
structure StopEvent (Label : Type*) where
  position : Pos
  tile : TileType 3 (GluePort Label)
  direction : Direction 3
  glue : Label

/-- Physical publication only; absence of a later relaunch is a separate theorem. -/
def StopPublished (event : StopEvent Label) (A : RawAssembly 3 (GluePort Label)) : Prop :=
  A event.position = some event.tile ∧ event.tile event.direction = some event.glue

/-- Literal row plans and controller outputs. `none` means stop. An inactive
controller incurs no obligation to start another nonempty row. -/
structure Program (S : System 3 Label) (Control : Type*) where
  active : Control → Bool
  plan : ℕ → Control → List S.Placement
  next : Control → Option Control
  raw : ℕ → Control → RawSpec Label
  stop : ℕ → Control → StopEvent Label
  controllerSites : ℕ → List Pos
  decodeController : List (Option (TileType 3 (GluePort Label))) → Option Control

variable {S : System 3 Label}

/-- The controller is decoded from actual tile values at the listed sites. -/
def ControllerAt (P : Program S Control) (k : ℕ) (c : Control)
    (A : RawAssembly 3 (GluePort Label)) : Prop :=
  P.decodeController ((P.controllerSites k).map A) = some c

/-- Raw core and controller are tied to one and the same physical assembly. -/
def ControllerCore (P : Program S Control) (k : ℕ) (c : Control)
    (A : RawAssembly 3 (GluePort Label)) : Prop :=
  RawCore (P.raw k c) A ∧ ControllerAt P k c A

/-- Readiness adds live vacancy to the physically decoded controller core. -/
def Ready (P : Program S Control) (k : ℕ) (c : Control)
    (A : RawAssembly 3 (GluePort Label)) : Prop :=
  RowRaw (P.raw k c) A ∧ ControllerAt P k c A

/-- The recorded placements of a forced prefix, without changing its data. -/
def recorded {N : ℕ} (P : ForcedPrefix S N) : List S.Placement :=
  List.ofFn fun i => ⟨P.pos i, P.tile i⟩

/-- Appending forced prefixes concatenates their literal placement lists. -/
theorem recorded_append {M N : ℕ} (P : ForcedPrefix S M) (Q : ForcedPrefix S N)
    (hjoin : P.state (Fin.last M) = Q.state 0) :
    recorded (P.append Q hjoin) = recorded P ++ recorded Q := by
  simp only [recorded, ForcedPrefix.append, List.ofFn_add, Fin.append_right]
  apply congrArg (fun l => l ++ recorded Q)
  apply congrArg List.ofFn
  funext i
  change (⟨Fin.append P.pos Q.pos (Fin.castAdd N i),
    Fin.append P.tile Q.tile (Fin.castAdd N i)⟩ : S.Placement) = _
  simp only [Fin.append_left]

/-- Per-cut literal receiver data. The producer is the planned tile at that
cut, not a role whose membership in a grown assembly is assumed. -/
structure CutTable (P : Program S Control) where
  outgoing : ∀ k c, Fin (P.plan k c).length → Direction 3
  occupied : ∀ k c, Fin (P.plan k c).length → Direction 3 → Bool
  receiver : ∀ k c, Fin (P.plan k c).length → TileType 3 (GluePort Label)

/-- A checked contextual gate blocks the whole target or identifies its one
physical receiver. No global receiver-uniqueness condition is used. -/
def CutChecked {P : Program S Control} (C : CutTable P)
    (k : ℕ) (c : Control) (i : Fin (P.plan k c).length) : Prop :=
  C.occupied k c i (C.outgoing k c i) = true ∨
    UniqueIncomingTile S (C.outgoing k c i).opposite
      (((P.plan k c).get i).tile (C.outgoing k c i)) (C.receiver k c i)

/-- The occupancy bits refer to actual neighbouring cells at the cut. -/
def CutMaskAgrees {P : Program S Control} (C : CutTable P)
    (k : ℕ) (c : Control) (i : Fin (P.plan k c).length)
    (A : RawAssembly 3 (GluePort Label)) : Prop :=
  ∀ d, C.occupied k c i d = true ↔
    ¬ Configuration.Vacant A (nbr ((P.plan k c).get i).position d)

/-- A finite contextual check gives its physical interpretation only when
the literal occupancy mask agrees with the actual cut assembly. -/
theorem cutChecked_at_raw {P : Program S Control} (C : CutTable P)
    (k : ℕ) (c : Control) (i : Fin (P.plan k c).length)
    (A : RawAssembly 3 (GluePort Label)) (hcheck : CutChecked C k c i)
    (hmask : CutMaskAgrees C k c i A) :
    ¬ Configuration.Vacant A (nbr ((P.plan k c).get i).position (C.outgoing k c i)) ∨
      UniqueIncomingTile S (C.outgoing k c i).opposite
        (((P.plan k c).get i).tile (C.outgoing k c i)) (C.receiver k c i) := by
  rcases hcheck with hoccupied | hreceiver
  · exact Or.inl ((hmask _).mp hoccupied)
  · exact Or.inr hreceiver

/-- The row output before the separate history-vacancy argument is supplied. -/
def CoreOutcome (P : Program S Control) (k : ℕ) (c : Control) (finish : S.State) : Prop :=
  match P.next c with
  | some next => ControllerCore P (k + 1) next finish.1
  | none => StopPublished (P.stop (k + 1) c) finish.1

/-- The complete successor-controller or physical stop-boundary conclusion. -/
def Outcome (P : Program S Control) (k : ℕ) (c : Control) (finish : S.State) : Prop :=
  match P.next c with
  | some next => Ready P (k + 1) next finish.1
  | none => StopPublished (P.stop (k + 1) c) finish.1

/-- The construction-specific physical obligation. It must be proved from
local frontier and boundary checks; the generic induction does not prove it.
Contextual gates are inputs, and raw mask agreement is required to use them. -/
def PhysicalRowStep (P : Program S Control) (C : CutTable P) : Prop :=
  ∀ k c, P.active c = true →
    (∀ i A, CutMaskAgrees C k c i A →
      ¬ Configuration.Vacant A (nbr ((P.plan k c).get i).position (C.outgoing k c i)) ∨
        UniqueIncomingTile S (C.outgoing k c i).opposite
          (((P.plan k c).get i).tile (C.outgoing k c i)) (C.receiver k c i)) →
    ∀ st : S.State, Ready P k c st.1 →
      ∃ fp : ForcedPrefix S (P.plan k c).length,
        fp.state 0 = st ∧ recorded fp = P.plan k c ∧
          CoreOutcome P k c (fp.state (Fin.last (P.plan k c).length))

/-- Consume finite contextual checks to invoke the explicit physical constructor. -/
theorem physical_step (P : Program S Control) (C : CutTable P)
    (hphysical : PhysicalRowStep P C) (k : ℕ) (c : Control)
    (hactive : P.active c = true) (hgates : ∀ i, CutChecked C k c i)
    (st : S.State) (hraw : Ready P k c st.1) :
    ∃ fp : ForcedPrefix S (P.plan k c).length,
      fp.state 0 = st ∧ recorded fp = P.plan k c ∧
        CoreOutcome P k c (fp.state (Fin.last (P.plan k c).length)) :=
  hphysical k c hactive (fun i A hm => cutChecked_at_raw C k c i A (hgates i) hm) st hraw

/-- Total number of placements in the first k literal row plans. -/
def rowLength (P : Program S Control) (trace : ℕ → Control) : ℕ → ℕ
  | 0 => 0
  | k + 1 => rowLength P trace k + (P.plan k (trace k)).length

/-- Exact chronological concatenation of the first k plans. -/
def rowPlans (P : Program S Control) (trace : ℕ → Control) : ℕ → List S.Placement
  | 0 => []
  | k + 1 => rowPlans P trace k ++ P.plan k (trace k)

/-- Lower append induction. The complete raw-invariant producer is explicitly
conditional here; the window theorem below constructs it from masks. -/
theorem finite_rows (P : Program S Control) (C : CutTable P)
    (trace : ℕ → Control) (hphysical : PhysicalRowStep P C)
    (hgates : ∀ k i, CutChecked C k (trace k) i)
    (hcomplete : ∀ k A, ControllerCore P k (trace k) A → Ready P k (trace k) A)
    (hseed : ControllerCore P 0 (trace 0) S.seed) (K : ℕ)
    (hactive : ∀ k < K, P.active (trace k) = true)
    (hnext : ∀ k < K, P.next (trace k) = some (trace (k + 1))) :
    ∃ fp : ForcedPrefix S (rowLength P trace K),
      fp.state 0 = S.seedState ∧ recorded fp = rowPlans P trace K ∧
        Ready P K (trace K) (fp.state (Fin.last (rowLength P trace K))).1 := by
  induction K with
  | zero =>
    refine ⟨ForcedPrefix.nil S.seedState, rfl, ?_, hcomplete 0 S.seed hseed⟩
    simp [recorded, rowPlans, rowLength]
  | succ K ih =>
    simp only [rowLength]
    obtain ⟨before, hstart, hplan, hraw⟩ := ih
      (fun k hk => hactive k (Nat.lt_succ_of_lt hk))
      (fun k hk => hnext k (Nat.lt_succ_of_lt hk))
    obtain ⟨row, hrowStart, hrowPlan, hout⟩ := physical_step P C hphysical K (trace K)
      (hactive K (Nat.lt_succ_self K)) (hgates K) _ hraw
    have hcore : ControllerCore P (K + 1) (trace (K + 1))
        (row.state (Fin.last (P.plan K (trace K)).length)).1 := by
      simpa only [CoreOutcome, hnext K (Nat.lt_succ_self K)] using hout
    refine ⟨before.append row hrowStart.symm, ?_, ?_, ?_⟩
    · exact (ForcedPrefix.append_state_zero before row hrowStart.symm).trans hstart
    · rw [recorded_append, hplan, hrowPlan]
      rfl
    · rw [ForcedPrefix.append_state_last]
      exact hcomplete (K + 1) _ hcore

/-! ## Finite-window vacancy producer

At entry k, `pastRows ... k` already includes every completed row below k.
There is no extra same-row term at this boundary. Within-row mask agreement
remains an independent obligation of the physical constructor.
-/

/-- Literal row-plan births, including their global translation, determine
the support of the concatenated plans exactly. -/
theorem plan_history_eq {Case : Type*} (P : Program S Control) (trace : ℕ → Control)
    (caseOf : Control → Case) (delta : ℤ) (born : Case → Finset Pos)
    (hbirth : ∀ k, ((P.plan k (trace k)).map System.Placement.position).toFinset =
      moveY ((k : ℤ) * delta) (born (caseOf (trace k)))) (k : ℕ) :
    ((rowPlans P trace k).map System.Placement.position).toFinset =
      pastRows delta (fun j => born (caseOf (trace j))) k := by
  induction k with
  | zero => simp [rowPlans, pastRows]
  | succ k ih =>
    rw [rowPlans, List.map_append, List.toFinset_append, ih, hbirth k]
    ext p
    simp only [pastRows, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro (⟨j, hj, hp⟩ | hp)
      · exact ⟨j, Nat.lt_succ_of_lt hj, hp⟩
      · exact ⟨k, Nat.lt_succ_self k, hp⟩
    · rintro ⟨j, hj, hp⟩
      by_cases hjk : j < k
      · exact Or.inl ⟨j, hjk, hp⟩
      · have heq : j = k := by omega
        subst j
        exact Or.inr hp

/-- Actual support is covered in the exclusion-useful direction. Old-history
disjointness and seed disjointness then supply the previously missing vacancy. -/
theorem ready_of_history {Case : Type*} (P : Program S Control) (trace : ℕ → Control)
    (caseOf : Control → Case) (delta : ℤ) (born keepFree : Case → Finset Pos)
    (hbirth : ∀ k, ((P.plan k (trace k)).map System.Placement.position).toFinset =
      moveY ((k : ℤ) * delta) (born (caseOf (trace k))))
    (hcover : ∀ k, (P.raw k (trace k)).occupied ⊆
      (P.raw 0 (trace 0)).occupied ∪
        ((rowPlans P trace k).map System.Placement.position).toFinset)
    (hseedFree : ∀ k, Disjoint (P.raw 0 (trace 0)).occupied (P.raw k (trace k)).vacant)
    (hreserved : ∀ k, (P.raw k (trace k)).vacant ⊆
      moveY ((k : ℤ) * delta) (keepFree (caseOf (trace k))))
    (hhistory : ∀ k, Disjoint (pastRows delta (fun j => born (caseOf (trace j))) k)
      (moveY ((k : ℤ) * delta) (keepFree (caseOf (trace k)))))
    (k : ℕ) (A : RawAssembly 3 (GluePort Label))
    (hcore : ControllerCore P k (trace k) A) : Ready P k (trace k) A := by
  refine ⟨⟨hcore.1, ?_⟩, hcore.2⟩
  intro p hp
  by_contra hoccupied
  have hsupport : p ∈ A.support := (Configuration.mem_support A p).mpr hoccupied
  have hmask : p ∈ (P.raw k (trace k)).occupied := by
    rw [hcore.1.1] at hsupport
    exact hsupport
  rcases Finset.mem_union.mp (hcover k hmask) with hseed | hpast
  · exact Finset.disjoint_left.mp (hseedFree k) hseed hp
  · rw [plan_history_eq P trace caseOf delta born hbirth k] at hpast
    exact Finset.disjoint_left.mp (hhistory k) hpast (hreserved k hp)

/-- Main conditional composition theorem. The finite compatibility gate is
applied to the actual physically decoded controller trace. Literal births,
support coverage, seed exclusion, and reservation inclusion are separate
premises, and are all consumed to complete successor readiness. -/
theorem finite_rows_of_window {Case : Type} [Fintype Case] [DecidableEq Case]
    (P : Program S Control) (C : CutTable P) (trace : ℕ → Control)
    (caseOf : Control → Case) (delta lo hi : ℤ) (D : ℕ)
    (born keepFree : Case → Finset Pos)
    (compatible : Fin (D + 1) → Case → Case → Bool)
    (hdelta : 0 < delta) (hband : ∀ a, InBand lo hi (born a ∪ keepFree a))
    (hcut : hi - lo < ((D : ℤ) + 1) * delta)
    (hwindow : WindowGate delta D born keepFree compatible)
    (htrace : ∀ j k (_hjk : j < k) (hsmall : k - j ≤ D),
      compatible ⟨k - j, Nat.lt_succ_of_le hsmall⟩
        (caseOf (trace j)) (caseOf (trace k)) = true)
    (hbirth : ∀ k, ((P.plan k (trace k)).map System.Placement.position).toFinset =
      moveY ((k : ℤ) * delta) (born (caseOf (trace k))))
    (hcover : ∀ k, (P.raw k (trace k)).occupied ⊆
      (P.raw 0 (trace 0)).occupied ∪
        ((rowPlans P trace k).map System.Placement.position).toFinset)
    (hseedFree : ∀ k, Disjoint (P.raw 0 (trace 0)).occupied (P.raw k (trace k)).vacant)
    (hreserved : ∀ k, (P.raw k (trace k)).vacant ⊆
      moveY ((k : ℤ) * delta) (keepFree (caseOf (trace k))))
    (hphysical : PhysicalRowStep P C) (hgates : ∀ k i, CutChecked C k (trace k) i)
    (hseed : ControllerCore P 0 (trace 0) S.seed) (K : ℕ)
    (hactive : ∀ k < K, P.active (trace k) = true)
    (hnext : ∀ k < K, P.next (trace k) = some (trace (k + 1))) :
    ∃ fp : ForcedPrefix S (rowLength P trace K),
      fp.state 0 = S.seedState ∧ recorded fp = rowPlans P trace K ∧
        Ready P K (trace K) (fp.state (Fin.last (rowLength P trace K))).1 := by
  have hhistory := finite_window_excludes_history delta lo hi D born keepFree compatible
    hdelta hband hcut hwindow (fun k => caseOf (trace k)) htrace
  exact finite_rows P C trace hphysical hgates
    (ready_of_history P trace caseOf delta born keepFree hbirth hcover hseedFree hreserved hhistory)
    hseed K hactive hnext

/-! ## Full row output and stopping at a published boundary -/

/-- Once an independent vacancy producer is available, the physical core
constructor has precisely the full successor-or-stop row-step interface. -/
theorem uniform_row_step (P : Program S Control) (C : CutTable P)
    (hphysical : PhysicalRowStep P C)
    (hcomplete : ∀ k c A, ControllerCore P k c A → Ready P k c A)
    (k : ℕ) (c : Control) (hactive : P.active c = true)
    (hgates : ∀ i, CutChecked C k c i) (st : S.State) (hraw : Ready P k c st.1) :
    ∃ fp : ForcedPrefix S (P.plan k c).length,
      fp.state 0 = st ∧ recorded fp = P.plan k c ∧
        Outcome P k c (fp.state (Fin.last (P.plan k c).length)) := by
  obtain ⟨fp, hzero, hplan, hout⟩ := physical_step P C hphysical k c hactive hgates st hraw
  refine ⟨fp, hzero, hplan, ?_⟩
  cases hn : P.next c with
  | none => simpa only [Outcome, hn, CoreOutcome] using hout
  | some next =>
    simp only [Outcome, hn]
    apply hcomplete (k + 1) next
    simpa only [CoreOutcome, hn] using hout

/-- A stop-producing active row can be appended to an already established
seed-rooted prefix. The conclusion is an observed physical stop boundary,
not global terminality and not a claim that the stop tile is newly born. -/
theorem append_stop_row (P : Program S Control) (C : CutTable P)
    (hphysical : PhysicalRowStep P C) {N : ℕ} (before : ForcedPrefix S N)
    (hseed : before.state 0 = S.seedState) (k : ℕ) (c : Control)
    (hactive : P.active c = true) (hstop : P.next c = none)
    (hgates : ∀ i, CutChecked C k c i)
    (hready : Ready P k c (before.state (Fin.last N)).1) :
    ∃ fp : ForcedPrefix S (N + (P.plan k c).length),
      fp.state 0 = S.seedState ∧ recorded fp = recorded before ++ P.plan k c ∧
        StopPublished (P.stop (k + 1) c) (fp.state (Fin.last (N + (P.plan k c).length))).1 := by
  obtain ⟨row, hzero, hplan, hout⟩ := physical_step P C hphysical k c hactive hgates _ hready
  refine ⟨before.append row hzero.symm, ?_, ?_, ?_⟩
  · rw [ForcedPrefix.append_state_zero]
    exact hseed
  · rw [recorded_append, hplan]
  · rw [ForcedPrefix.append_state_last]
    simpa only [CoreOutcome, hstop] using hout

/-! ## Literal factory context and raw-preserving inventory replay -/

/-- The decidable factory predicate is an actual input to the row's physical
contextual gate. Aliases are handled by the factory's extensional receiver test. -/
theorem cutChecked_of_factory {Role : Type}
    (physics : GluePhysics Label) (faces : Role → TileType 3 (GluePort Label))
    (stock : Finset Role) (seed : List (Pos × Role))
    (hseed : FiniteStockSystem.SeedCertificate physics faces stock seed)
    (hsystem : FiniteStockSystem.system physics faces stock seed hseed = S)
    (P : Program S Control) (C : CutTable P) (k : ℕ) (c : Control)
    (i : Fin (P.plan k c).length) (producer receiver : Role)
    (hproducer : faces producer = ((P.plan k c).get i).tile)
    (hreceiver : faces receiver = C.receiver k c i)
    (hcheck : FiniteStockSystem.ContextualReceiver physics faces stock producer
      (C.outgoing k c i) (C.occupied k c i) receiver) : CutChecked C k c i := by
  have h := (FiniteStockSystem.contextualReceiver_iff physics faces stock seed hseed
    producer receiver (C.outgoing k c i) (C.occupied k c i)).mp hcheck
  simpa only [CutChecked, hsystem, hproducer, hreceiver] using h

/-- Inventory replay preserves an established seed-rooted literal row trace
when every target raw state is unchanged and all genuinely new tiles are inert
at recorded pre-states. This theorem does not add historical occupied cells. -/
theorem replay_seed_prefix {T : System 3 Label} {N : ℕ} (P : ForcedPrefix S N)
    (st : Fin (N + 1) → T.State)
    (hlaw : T.glue.interactionLaw = S.glue.interactionLaw)
    (htemperature : T.temperature = S.temperature)
    (hraw : ∀ i, (st i).1 = (P.state i).1)
    (hstock : ∀ i : Fin N, P.tile i ∈ T.tileSet)
    (hinert : ∀ (i : Fin N) p t, t ∈ T.tileSet → t ∉ S.tileSet →
      ¬ T.CanAttach (st i.castSucc) p t)
    (hstart : P.state 0 = S.seedState) (hseed : T.seed = S.seed) :
    ∃ Q : ForcedPrefix T N,
      Q.state 0 = T.seedState ∧
      (∀ i, (Q.state i).1 = (P.state i).1) ∧
      recorded Q = (recorded P).map (System.replayPlacement T) := by
  refine ⟨P.rebuild_of_inert st hlaw htemperature hraw hstock hinert, ?_, hraw, ?_⟩
  · apply Subtype.ext
    change (st 0).1 = T.seed
    rw [hraw 0, hstart]
    exact hseed.symm
  · rw [recorded, recorded, List.map_ofFn]
    rfl

#print axioms recorded_append
#print axioms cutChecked_at_raw
#print axioms physical_step
#print axioms finite_rows
#print axioms plan_history_eq
#print axioms ready_of_history
#print axioms finite_rows_of_window
#print axioms uniform_row_step
#print axioms append_stop_row
#print axioms cutChecked_of_factory
#print axioms replay_seed_prefix
end Tile.ATAM.RowStep
