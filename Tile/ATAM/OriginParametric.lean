/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.TranslationDynamics
public import Tile.ATAM.RegionForcedPrefix

@[expose] public section


/-!
# Origin-parametric region contracts

Generic translation, local contract, port closure and environment interfaces.
Concrete ShiftRow and Transducer applications remain in the Paper layer.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-! ## 1. Moving a legal state

`System.IsLegalAssembly` does not mention the seed, so a translated legal state
is a legal state of the **same** system, and the local threshold test moves
with it. -/

/-- **A legal state translated is a legal state of the same system.** -/
def transState (S : System d Label) (v : Geometry.Position d) (st : S.State) :
    S.State :=
  ⟨st.1.translate v,
    (TranslationDynamics.isLegalAssembly_translate_iff v S st.1).mpr st.2⟩

@[simp]
theorem transState_val (S : System d Label) (v : Geometry.Position d)
    (st : S.State) : (transState S v st).1 = st.1.translate v := rfl

@[simp]
theorem transState_apply (S : System d Label) (v : Geometry.Position d)
    (st : S.State) (p : Geometry.Position d) :
    (transState S v st).1 (Geometry.Position.translate v p) = st.1 p :=
  Configuration.translate_apply v st.1 p

/-- Translating back returns the state. -/
@[simp]
theorem transState_neg (S : System d Label) (v : Geometry.Position d)
    (st : S.State) : transState S v (transState S (-v) st) = st :=
  Subtype.ext (by simp [transState])

/-- Every state is the translate of one. -/
theorem exists_transState (S : System d Label) (v : Geometry.Position d)
    (st : S.State) : ∃ st₀ : S.State, transState S v st₀ = st :=
  ⟨transState S (-v) st, transState_neg S v st⟩

/-- Vacancy moves with the state. -/
theorem vacant_transState (S : System d Label) (v : Geometry.Position d)
    (st : S.State) (p : Geometry.Position d) :
    Configuration.Vacant (transState S v st).1
        (Geometry.Position.translate v p) ↔
      Configuration.Vacant st.1 p := by
  change (transState S v st).1 (Geometry.Position.translate v p) = none ↔
    st.1 p = none
  rw [transState_apply]

/-- The neighbour of a translated cell is the translate of its neighbour. -/
theorem nbr_translate (v q : Geometry.Position d) (e : Geometry.Direction d) :
    nbr (Geometry.Position.translate v q) e =
      Geometry.Position.translate v (nbr q e) :=
  Geometry.Position.translate_commute _ _ _

/-- **Attachability is blind to a common translation.**  This is the whole
reason a local contract can be checked at one origin and used at every other
one: `CanAttach` reads the inventory, the temperature and the glue law, and
none of the three knows where the seed is. -/
theorem canAttach_transState (S : System d Label) (v : Geometry.Position d)
    (st : S.State) (p : Geometry.Position d)
    (t : TileType d (GluePort Label)) :
    S.CanAttach (transState S v st) (Geometry.Position.translate v p) t ↔
      S.CanAttach st p t := by
  unfold System.CanAttach
  rw [transState_val]
  exact and_congr_right fun _ =>
    enabledAt_translate_iff S.temperature S.glue.interactionLaw st.1 v p t

/-! ## 2. Moving a chronology -/

namespace RegionChronology

variable {S : System d Label} {N : ℕ}

/-- **The same chronology at another origin.** -/
def trans (C : RegionChronology S N) (v : Geometry.Position d) :
    RegionChronology S N where
  region := C.region.image (Geometry.Position.translate v)
  pos := fun i => Geometry.Position.translate v (C.pos i)
  tile := C.tile
  pos_mem := fun i => Finset.mem_image_of_mem _ (C.pos_mem i)
  pos_injective := fun _ _ h =>
    C.pos_injective (Geometry.Position.translate_injective v h)

@[simp]
theorem trans_pos (C : RegionChronology S N) (v : Geometry.Position d)
    (i : Fin N) : (C.trans v).pos i =
      Geometry.Position.translate v (C.pos i) := rfl

@[simp]
theorem trans_tile (C : RegionChronology S N) (v : Geometry.Position d)
    (i : Fin N) : (C.trans v).tile i = C.tile i := rfl

@[simp]
theorem mem_trans_region (C : RegionChronology S N) (v q : Geometry.Position d) :
    Geometry.Position.translate v q ∈ (C.trans v).region ↔ q ∈ C.region := by
  constructor
  · intro h
    obtain ⟨r, hr, hrq⟩ := Finset.mem_image.mp h
    rwa [Geometry.Position.translate_injective v hrq] at hr
  · exact fun h => Finset.mem_image_of_mem _ h

/-- Two chronologies with the same footprint, cells and tiles are equal. -/
theorem ext' {C D : RegionChronology S N} (hr : C.region = D.region)
    (hp : C.pos = D.pos) (ht : C.tile = D.tile) : C = D := by
  revert hr hp ht
  obtain ⟨r₁, p₁, t₁, -, -⟩ := C
  obtain ⟨r₂, p₂, t₂, -, -⟩ := D
  intro hr hp ht
  subst hr
  subst hp
  subst ht
  rfl

/-- Every cell of a moved footprint is a moved cell. -/
theorem exists_of_mem_trans_region (C : RegionChronology S N)
    {v q : Geometry.Position d} (h : q ∈ (C.trans v).region) :
    ∃ r ∈ C.region, Geometry.Position.translate v r = q :=
  Finset.mem_image.mp h

/-- **A phase is a phase at any origin.** -/
theorem phase_trans (C : RegionChronology S N) (v : Geometry.Position d)
    (i : Fin (N + 1)) (st : S.State) :
    (C.trans v).Phase i (transState S v st) ↔ C.Phase i st := by
  refine and_congr (forall_congr' fun j => imp_congr_right fun _ => ?_)
    (forall_congr' fun j => imp_congr_right fun _ => ?_)
  · rw [trans_pos, trans_tile, transState_apply]
  · exact vacant_transState S v st (C.pos j)

end RegionChronology

/-- **A clean rim is clean at any origin.** -/
theorem rimClean_trans {S : System d Label} {N : ℕ}
    {C : RegionChronology S N} (v entry : Geometry.Position d) (st : S.State) :
    RimClean S (C.trans v).region (Geometry.Position.translate v entry)
        (transState S v st) ↔ RimClean S C.region entry st := by
  constructor
  · intro h p hp hvac e hout hent t ht
    rw [← contribution_translate S.glue.interactionLaw st.1 v p t e,
      ← transState_val]
    refine h _ ((C.mem_trans_region v p).mpr hp)
      ((vacant_transState S v st p).mpr hvac) e ?_ ?_ t ht
    · rw [nbr_translate, C.mem_trans_region]
      exact hout
    · rw [nbr_translate]
      exact fun hc => hent (Geometry.Position.translate_injective v hc)
  · intro h p hp hvac e hout hent t ht
    obtain ⟨q, hq, rfl⟩ := C.exists_of_mem_trans_region hp
    rw [transState_val, contribution_translate]
    refine h q hq ((vacant_transState S v st q).mp hvac) e ?_ ?_ t ht
    · rw [← C.mem_trans_region v, ← nbr_translate]
      exact hout
    · exact fun hc => hent (by rw [nbr_translate, hc])

/-! ## 3. The local half of the contract -/

/-- **What a gadget owes that no environment can affect.**  These are exactly
the clauses of `RegionForced` that quantify over arbitrary legal states, and
they mention no exit cell: `outside_frozen` is the only clause that does. -/
structure RegionLocal (S : System d Label) {N : ℕ} (C : RegionChronology S N)
    (entry : Geometry.Position d) (Fed : S.State → Prop) : Prop where
  /-- The entry cell feeds the footprint from outside it. -/
  entry_not_mem : entry ∉ C.region
  /-- A fed state has its entry cell occupied. -/
  fed_occupied : ∀ st : S.State, Fed st → ¬Configuration.Vacant st.1 entry
  /-- At phase `i`, with a clean rim and a fed entry, the only attachment
  anywhere in the footprint is the `i`-th chronology cell. -/
  unique_inside : ∀ (i : Fin N) (st : S.State), C.Phase i.castSucc st →
    RimClean S C.region entry st → Fed st →
    ∀ p ∈ C.region, ∀ t, S.CanAttach st p t ↔ (p = C.pos i ∧ t = C.tile i)
  /-- Once the chronology is exhausted the footprint is inert. -/
  done_inside : ∀ st : S.State, C.Phase (Fin.last N) st →
    RimClean S C.region entry st → Fed st →
    ∀ p ∈ C.region, ∀ t, ¬S.CanAttach st p t

namespace RegionLocal

variable {S : System d Label} {N : ℕ} {C : RegionChronology S N}
  {entry : Geometry.Position d} {Fed : S.State → Prop}

/-- **The local contract is origin-parametric.**  Checked once anywhere, it
holds at every translate of the footprint, for the correspondingly translated
feeding predicate. -/
theorem trans (h : RegionLocal S C entry Fed) (v : Geometry.Position d)
    (Fed' : S.State → Prop)
    (hfed : ∀ st : S.State, Fed' (transState S v st) ↔ Fed st) :
    RegionLocal S (C.trans v) (Geometry.Position.translate v entry) Fed' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [C.mem_trans_region]
    exact h.entry_not_mem
  · intro st hst
    obtain ⟨st₀, rfl⟩ := exists_transState S v st
    rw [vacant_transState]
    exact h.fed_occupied st₀ ((hfed st₀).mp hst)
  · intro i st hphase hrim hfd p hp t
    obtain ⟨st₀, rfl⟩ := exists_transState S v st
    obtain ⟨q, hq, rfl⟩ := C.exists_of_mem_trans_region hp
    rw [C.phase_trans v i.castSucc st₀] at hphase
    rw [rimClean_trans] at hrim
    rw [canAttach_transState,
      h.unique_inside i st₀ hphase hrim ((hfed st₀).mp hfd) q hq t]
    refine and_congr_left fun _ => ⟨fun hc => ?_, fun hc => ?_⟩
    · exact congrArg (Geometry.Position.translate v) hc
    · exact Geometry.Position.translate_injective v hc
  · intro st hphase hrim hfd p hp t
    obtain ⟨st₀, rfl⟩ := exists_transState S v st
    obtain ⟨q, hq, rfl⟩ := C.exists_of_mem_trans_region hp
    rw [C.phase_trans v (Fin.last N) st₀] at hphase
    rw [rimClean_trans] at hrim
    rw [canAttach_transState]
    exact h.done_inside st₀ hphase hrim ((hfed st₀).mp hfd) q hq t

end RegionLocal

/-! ## 4. Ports, the environment, and the contract -/

/-- **Away from its declared ports an instance offers nothing.**  For every
chronology cell and every direction leaving the footprint at a cell that is not
a port, the tile placed there bonds with no inventory tile.  This covers a
blank face and a dangling glue alike, and it is a statement about the alphabet:
no state, no producibility, no origin. -/
def PortClosed (S : System d Label) {N : ℕ} (C : RegionChronology S N)
    (ports : Finset (Geometry.Position d)) : Prop :=
  ∀ (i : Fin N) (e : Geometry.Direction d), nbr (C.pos i) e ∉ C.region →
    nbr (C.pos i) e ∉ ports → ∀ t ∈ S.tileSet,
    S.glue.interactionLaw.strength (t e.opposite) (C.tile i e) = 0

/-- **Port closure is origin-parametric.** -/
theorem PortClosed.trans {S : System d Label} {N : ℕ}
    {C : RegionChronology S N} {ports : Finset (Geometry.Position d)}
    (h : PortClosed S C ports) (v : Geometry.Position d) :
    PortClosed S (C.trans v) (ports.image (Geometry.Position.translate v)) := by
  intro i e hout hport t ht
  rw [RegionChronology.trans_pos, nbr_translate] at hout hport
  rw [RegionChronology.trans_tile]
  refine h i e ?_ ?_ t ht
  · rwa [C.mem_trans_region] at hout
  · intro hc
    exact hport (Finset.mem_image_of_mem _ hc)

/-- **An instance's own step is invisible away from its ports.**  Pure
bookkeeping on `Configuration.place`: the placement is seen only along faces
pointing at it, and there `PortClosed` makes the new bond zero. -/
theorem canAttach_attach_of_portClosed {S : System d Label} {N : ℕ}
    {C : RegionChronology S N} {ports : Finset (Geometry.Position d)}
    (hports : PortClosed S C ports) (i : Fin N) (st : S.State)
    (hatt : S.CanAttach st (C.pos i) (C.tile i))
    (p : Geometry.Position d) (hp : p ∉ C.region) (hport : p ∉ ports)
    (t : TileType d (GluePort Label)) :
    S.CanAttach (S.attachState st (C.pos i) (C.tile i) hatt) p t ↔
      S.CanAttach st p t := by
  have hne : p ≠ C.pos i := fun hc => hp (hc ▸ C.pos_mem i)
  have hvac : Configuration.Vacant st.1 (C.pos i) := hatt.2.1
  have hsum : (∀ e : Geometry.Direction d, t ∈ S.tileSet →
      contribution S.glue.interactionLaw
        (S.attachState st (C.pos i) (C.tile i) hatt).1 p t e =
      contribution S.glue.interactionLaw st.1 p t e) := by
    intro e ht
    rw [S.attachState_val]
    by_cases he : nbr p e = C.pos i
    · rw [contribution_place_of_eq S.glue.interactionLaw st.1 (C.pos i) p
        (C.tile i) t he,
        contribution_of_vacant S.glue.interactionLaw st.1 (C.pos i) p t he hvac]
      have hpe : p = nbr (C.pos i) e.opposite := (nbr_eq_iff p _ e).mp he
      have hzero := hports i e.opposite (by rw [← hpe]; exact hp)
        (by rw [← hpe]; exact hport) t ht
      rwa [Geometry.Direction.opposite_opposite] at hzero
    · exact contribution_place_of_ne S.glue.interactionLaw st.1 (C.pos i) p
        (C.tile i) t he
  unfold System.CanAttach EnabledAt
  refine and_congr_right fun ht => and_congr ?_ ?_
  · change (S.attachState st (C.pos i) (C.tile i) hatt).1 p = none ↔
      st.1 p = none
    rw [S.attachState_val, Configuration.place_of_ne st.1 (C.tile i) hne]
  · refine Iff.of_eq (congrArg _ ?_)
    simp only [attachmentStrength]
    exact Finset.sum_congr rfl fun e _ => hsum e ht

/-- **Feeding is a statement about one cell's content**, so an attachment
anywhere else preserves it.  This is `RegionForced.fed_preserved` for every
gadget whose `Fed` predicate names a cell and a tile. -/
theorem fedAt_preserved {S : System d Label} {q : Geometry.Position d}
    {u : TileType d (GluePort Label)} (st : S.State) (p : Geometry.Position d)
    (t : TileType d (GluePort Label)) (h : S.CanAttach st p t)
    (hfed : st.1 q = some u) (hne : p ≠ q) :
    (S.attachState st p t h).1 q = some u := by
  rw [S.attachState_val, Configuration.place_of_ne st.1 t (Ne.symm hne)]
  exact hfed

/-- **The environment an instance is dropped into.**  One hypothesis, about the
real system's producible states, for the whole of the two clauses a translation
cannot carry: the rim stays clean, and every spent port — the row-end cell and
the read cell's designated blocker — is already occupied. -/
structure EnvBlank (S : System d Label) {N : ℕ} (C : RegionChronology S N)
    (entry : Geometry.Position d) (dead : Finset (Geometry.Position d)) :
    Prop where
  /-- No producible state offers a live face into a vacant footprint cell,
  except at the entry. -/
  rim : ∀ st : S.State, S.Producible st → RimClean S C.region entry st
  /-- Every spent port is occupied in every producible state. -/
  occupied : ∀ st : S.State, S.Producible st → ∀ q ∈ dead,
    ¬Configuration.Vacant st.1 q

/-- **The contract, at the origin the instance actually sits at.**  A local
contract, a port closure and one environment hypothesis. -/
theorem forced_at {S : System d Label} {N : ℕ} {C : RegionChronology S N}
    {entry exit : Geometry.Position d} {Fed : S.State → Prop}
    {dead : Finset (Geometry.Position d)}
    (hloc : RegionLocal S C entry Fed)
    (hports : PortClosed S C (insert entry (insert exit dead)))
    (hpres : ∀ st : S.State, S.Producible st → ∀ (p : Geometry.Position d)
      (t : TileType d (GluePort Label)) (h : S.CanAttach st p t), Fed st →
      p ≠ entry → Fed (S.attachState st p t h))
    (henv : EnvBlank S C entry dead) :
    RegionForced S C entry exit Fed where
  entry_not_mem := hloc.entry_not_mem
  fed_occupied := hloc.fed_occupied
  unique_inside := hloc.unique_inside
  done_inside := hloc.done_inside
  outside_frozen := by
    intro i st hprod hatt _ hfed p hp hx t
    have hne : p ≠ C.pos i := fun hc => hp (hc ▸ C.pos_mem i)
    have hkeep : ¬Configuration.Vacant st.1 p →
        (S.CanAttach (S.attachState st (C.pos i) (C.tile i) hatt) p t ↔
          S.CanAttach st p t) := by
      intro hocc
      have hocc' : ¬Configuration.Vacant
          (S.attachState st (C.pos i) (C.tile i) hatt).1 p := by
        intro hv
        exact hocc (vacant_of_attachState hatt hv)
      exact ⟨fun h => absurd h.2.1 hocc', fun h => absurd h.2.1 hocc⟩
    by_cases hent : p = entry
    · subst hent
      exact hkeep (hloc.fed_occupied st hfed)
    · by_cases hdead : p ∈ dead
      · exact hkeep (henv.occupied st hprod p hdead)
      · refine canAttach_attach_of_portClosed hports i st hatt p hp ?_ t
        simp only [Finset.mem_insert]
        exact fun hc => hc.elim hent fun hc => hc.elim hx hdead
  rim_preserved := by
    intro st hprod _ _ p t h _ _
    exact henv.rim _ (producible_attachState h hprod)
  fed_preserved := hpres

end ATAM
end Tile
