/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.RegionForcedPrefix
public import Tile.ATAM.Transitivity

@[expose] public section


/-!
# Region-forced gadgets with a nondeterministic tile choice

`RegionForcedPrefix` packages a gadget whose chronology is a *fixed table*: at
phase `i` the only attachable move inside the footprint is one cell carrying
one tile.  A selection gadget, a competition centre or a probe cannot promise
that — its cells are fixed but the tile each one takes is chosen, and the legal
choices are constrained by what was chosen before.

This file keeps the cells and replaces the tile table by a **prefix-closed
language** of tile words.  A gadget contract now says: at phase `i`, with the
rim clean and the entry fed, the only attachable move inside the footprint is
the `i`-th cell with *some* tile the language allows after the word already
written.  The deterministic contract is the special case of a singleton
language (`ofForced`).

Every clause of the contract that talks about the *environment* — what outside
activity does to the rim, to the feeding condition, and to the attachability
question outside the footprint — is premised on `S.Producible st`.  This is not
cosmetic: quantified over all legal `S.State`, `rim_preserved` is *false* for a
real gadget, because an unreachable legal state may carry a stray tile just
outside the rim.  Producible states are the only ones a run ever visits, and
the invariant theorem below starts from one, so nothing is lost.

`Tile.ATAM.producible_oneStep` and friends, from `RegionForcedPrefix`, are what
carry producibility along a run.

Contents:

* `RegionCells`, `Language`, `RegionCells.Phase` / `Phase'`;
* `RegionLanguageForced`, the seven-field contract;
* `step`, `phase_of_step`, `invariant_of_finiteProduces` — the invariant;
* `run_of_trace` — liveness: every full valid word is realised by a run;
* `ofForced` — the deterministic contract embeds;
* `seq`, `row` — composition.
-/

namespace Tile
namespace ATAM
namespace RegionLanguage

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A word of tile choices: what a nondeterministic gadget has written so far. -/
abbrev Trace (d : ℕ) (Label : Type*) := List (TileType d (GluePort Label))

/-! ## 1. Cells and languages -/

/-- **The cells of a nondeterministic gadget**: a `RegionChronology` with the
tile table removed.  Which cell is filled when is still fixed; *what* it holds
is the language's business. -/
structure RegionCells (S : System d Label) (N : ℕ) where
  /-- The gadget's footprint. -/
  region : Finset (Geometry.Position d)
  /-- Where the `i`-th cell of the gadget sits. -/
  pos : Fin N → Geometry.Position d
  /-- Every gadget cell is inside the footprint. -/
  pos_mem : ∀ i, pos i ∈ region
  /-- A gadget visits each cell once. -/
  pos_injective : Function.Injective pos

/-- **A prefix-closed language of tile choices along the cells.**  `Valid τ`
says the word `τ` is a legal history of the gadget's first `τ.length` cells.
Prefixes of legal words are legal, and no legal word is longer than the number
of cells. -/
structure Language (S : System d Label) (N : ℕ) where
  /-- The legal words. -/
  Valid : Trace d Label → Prop
  /-- The empty history is legal. -/
  valid_nil : Valid []
  /-- A legal word fits in the cells. -/
  valid_length : ∀ l : Trace d Label, Valid l → l.length ≤ N
  /-- Cutting the last letter of a legal word leaves a legal word. -/
  prefix_closed : ∀ (l : Trace d Label) (t : TileType d (GluePort Label)),
    Valid (l ++ [t]) → Valid l

namespace Language

variable {S : System d Label} {N : ℕ}

/-- **Every initial segment of a legal word is legal**, by iterating the
one-letter clause. -/
theorem valid_append_left (L : Language S N) :
    ∀ (r l : Trace d Label), L.Valid (l ++ r) → L.Valid l := by
  intro r
  induction r using List.reverseRecOn with
  | nil => intro l hl; simpa using hl
  | append_singleton r t ih =>
      intro l hl
      refine ih l (L.prefix_closed (l ++ r) t ?_)
      simpa using hl

/-- **Every prefix of a legal word is legal.** -/
theorem valid_take (L : Language S N) (l : Trace d Label) (hl : L.Valid l)
    (k : ℕ) : L.Valid (l.take k) :=
  L.valid_append_left (l.drop k) (l.take k) (by rwa [List.take_append_drop])

end Language

/-! ## 2. Phases -/

namespace RegionCells

variable {S : System d Label} {N : ℕ}

/-- **A gadget cell is never the target of another gadget cell.** -/
theorem pos_ne (C : RegionCells S N) {i j : Fin N} (h : i ≠ j) :
    C.pos i ≠ C.pos j := fun hc => h (C.pos_injective hc)

/-- **Phase `i` with trace `τ`**: `τ` is a legal word of length `i`, the first
`i` cells hold its letters in order, and every later cell is still vacant.
Nothing is said about the rest of the footprint, nor about anything outside. -/
def Phase (C : RegionCells S N) (L : Language S N) (i : Fin (N + 1))
    (st : S.State) (τ : Trace d Label) : Prop :=
  L.Valid τ ∧ τ.length = i.val ∧
    (∀ j : Fin N, j.val < i.val → st.1 (C.pos j) = τ[j.val]?) ∧
    (∀ j : Fin N, i.val ≤ j.val → Configuration.Vacant st.1 (C.pos j))

/-- **Some legal word puts the gadget in phase `i`.** -/
def Phase' (C : RegionCells S N) (L : Language S N) (i : Fin (N + 1))
    (st : S.State) : Prop :=
  ∃ τ : Trace d Label, C.Phase L i st τ

theorem Phase.valid {C : RegionCells S N} {L : Language S N} {i : Fin (N + 1)}
    {st : S.State} {τ : Trace d Label} (h : C.Phase L i st τ) : L.Valid τ := h.1

theorem Phase.length {C : RegionCells S N} {L : Language S N} {i : Fin (N + 1)}
    {st : S.State} {τ : Trace d Label} (h : C.Phase L i st τ) :
    τ.length = i.val := h.2.1

/-- **Placing the `i`-th cell with an allowed tile advances the phase.**  Pure
bookkeeping on `Configuration.place`: the new cell holds the new letter, the
earlier cells are untouched because the cells are injective, and the later ones
stay vacant. -/
theorem phase_attach (C : RegionCells S N) (L : Language S N) (i : Fin N)
    (st : S.State) (τ : Trace d Label) (t : TileType d (GluePort Label))
    (hphase : C.Phase L i.castSucc st τ) (hval : L.Valid (τ ++ [t]))
    (h : S.CanAttach st (C.pos i) t) :
    C.Phase L i.succ (S.attachState st (C.pos i) t h) (τ ++ [t]) := by
  obtain ⟨-, hlen, hocc, hvac⟩ := hphase
  simp only [Fin.val_castSucc] at hlen hocc hvac
  refine ⟨hval, by simp [hlen], ?_, ?_⟩
  · intro j hj
    simp only [Fin.val_succ] at hj
    rw [S.attachState_val]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · have hne : C.pos j ≠ C.pos i := C.pos_ne (Fin.ne_of_val_ne (by omega))
      rw [Configuration.place_of_ne st.1 t hne, hocc j hlt,
        List.getElem?_append, if_pos (show j.val < τ.length by omega)]
    · have hij : j = i := Fin.ext heq
      rw [hij, Configuration.place_same, ← hlen]
      exact List.getElem?_concat_length.symm
  · intro j hj
    simp only [Fin.val_succ] at hj
    have hne : C.pos j ≠ C.pos i := C.pos_ne (Fin.ne_of_val_ne (by omega))
    change (S.attachState st (C.pos i) t h).1 (C.pos j) = none
    rw [S.attachState_val, Configuration.place_of_ne st.1 t hne]
    exact hvac j (by omega)

/-- **An outside placement leaves the phase alone.** -/
theorem phase_outside (C : RegionCells S N) (L : Language S N)
    {i : Fin (N + 1)} {st : S.State} {τ : Trace d Label}
    (hphase : C.Phase L i st τ) {p : Geometry.Position d}
    {t : TileType d (GluePort Label)} (h : S.CanAttach st p t)
    (hp : p ∉ C.region) :
    C.Phase L i (S.attachState st p t h) τ := by
  obtain ⟨hval, hlen, hocc, hvac⟩ := hphase
  have hne : ∀ j : Fin N, C.pos j ≠ p := fun j hc => hp (hc ▸ C.pos_mem j)
  refine ⟨hval, hlen, fun j hj => ?_, fun j hj => ?_⟩
  · rw [S.attachState_val, Configuration.place_of_ne st.1 t (hne j)]
    exact hocc j hj
  · change (S.attachState st p t h).1 (C.pos j) = none
    rw [S.attachState_val, Configuration.place_of_ne st.1 t (hne j)]
    exact hvac j hj

end RegionCells

/-! ## 3. The contract -/

/-- **A nondeterministic gadget contract**: relative uniqueness of the *cell*
inside the footprint, free choice of the *tile* among what the language allows,
frozen outside.

Every environment clause — `allowed_inside`, `done_inside`, `outside_frozen`,
`rim_preserved`, `fed_preserved` — is premised on `S.Producible st`.  Over all
legal states the rim clauses are simply false for real gadgets: an unreachable
legal state can carry a stray tile just outside the rim. -/
structure RegionLanguageForced (S : System d Label) {N : ℕ}
    (C : RegionCells S N) (L : Language S N)
    (entry exit : Geometry.Position d) (Fed : S.State → Prop) : Prop where
  /-- The entry cell feeds the footprint from outside it. -/
  entry_not_mem : entry ∉ C.region
  /-- Being fed is a statement about the entry cell's *content*, so a fed state
  has that cell occupied.  This is what excludes an outside step at the entry. -/
  fed_occupied : ∀ st : S.State, Fed st → ¬Configuration.Vacant st.1 entry
  /-- **The classifier**: at phase `i` with word `τ`, in a producible state with
  a clean rim and a fed entry, the attachable moves inside the footprint are
  exactly the `i`-th cell carrying a tile the language allows after `τ`. -/
  allowed_inside : ∀ (i : Fin N) (st : S.State) (τ : Trace d Label),
    S.Producible st → C.Phase L i.castSucc st τ →
    RimClean S C.region entry st → Fed st →
    ∀ p ∈ C.region, ∀ t, S.CanAttach st p t ↔ (p = C.pos i ∧ L.Valid (τ ++ [t]))
  /-- **And once the cells are exhausted the footprint is inert.** -/
  done_inside : ∀ st : S.State, S.Producible st →
    C.Phase' L (Fin.last N) st → RimClean S C.region entry st → Fed st →
    ∀ p ∈ C.region, ∀ t, ¬S.CanAttach st p t
  /-- **Frozen outside**: the gadget's own placements change what is attachable
  only inside the footprint and at the declared exit cell. -/
  outside_frozen : ∀ (i : Fin N) (st : S.State) (τ : Trace d Label)
    (t : TileType d (GluePort Label)) (h : S.CanAttach st (C.pos i) t),
    S.Producible st → C.Phase L i.castSucc st τ → L.Valid (τ ++ [t]) → Fed st →
    ∀ p, p ∉ C.region → p ≠ exit → ∀ u,
      S.CanAttach (S.attachState st (C.pos i) t h) p u ↔ S.CanAttach st p u
  /-- Outside activity keeps the rim clean, at a producible state the gadget
  is actually in.  The phase premise is what lets a composite split a merged
  rim back into its left half. -/
  rim_preserved : ∀ (st : S.State) (p : Geometry.Position d)
    (t : TileType d (GluePort Label)) (h : S.CanAttach st p t),
    S.Producible st → ∀ i : Fin (N + 1), C.Phase' L i st →
    RimClean S C.region entry st → p ∉ C.region →
    RimClean S C.region entry (S.attachState st p t h)
  /-- Outside activity away from the entry cell keeps the entry fed. -/
  fed_preserved : ∀ (st : S.State) (p : Geometry.Position d)
    (t : TileType d (GluePort Label)) (h : S.CanAttach st p t),
    S.Producible st → Fed st → p ≠ entry → Fed (S.attachState st p t h)

namespace RegionLanguageForced

variable {S : System d Label} {N : ℕ} {C : RegionCells S N} {L : Language S N}
  {entry exit : Geometry.Position d} {Fed : S.State → Prop}

/-! ### 3.1 One allowed step -/

/-- **Every tile the language allows really can attach at the next cell.** -/
theorem step (h : RegionLanguageForced S C L entry exit Fed) (i : Fin N)
    (st : S.State) (τ : Trace d Label) (t : TileType d (GluePort Label))
    (hprod : S.Producible st) (hphase : C.Phase L i.castSucc st τ)
    (hrim : RimClean S C.region entry st) (hfed : Fed st)
    (hval : L.Valid (τ ++ [t])) : S.CanAttach st (C.pos i) t :=
  (h.allowed_inside i st τ hprod hphase hrim hfed (C.pos i) (C.pos_mem i) t).mpr
    ⟨rfl, hval⟩

/-- **And taking it advances the phase, keeping the rim clean, the entry fed
and the state producible.** -/
theorem step_phase (h : RegionLanguageForced S C L entry exit Fed) (i : Fin N)
    (st : S.State) (τ : Trace d Label) (t : TileType d (GluePort Label))
    (hprod : S.Producible st) (hphase : C.Phase L i.castSucc st τ)
    (hrim : RimClean S C.region entry st) (hfed : Fed st)
    (hval : L.Valid (τ ++ [t])) :
    C.Phase L i.succ
        (S.attachState st (C.pos i) t
          (h.step i st τ t hprod hphase hrim hfed hval)) (τ ++ [t]) ∧
      RimClean S C.region entry
        (S.attachState st (C.pos i) t
          (h.step i st τ t hprod hphase hrim hfed hval)) ∧
      Fed (S.attachState st (C.pos i) t
          (h.step i st τ t hprod hphase hrim hfed hval)) ∧
      S.Producible (S.attachState st (C.pos i) t
          (h.step i st τ t hprod hphase hrim hfed hval)) := by
  refine ⟨C.phase_attach L i st τ t hphase hval _,
    hrim.attach_inside (C.pos_mem i) _, ?_, producible_attachState _ hprod⟩
  exact h.fed_preserved st (C.pos i) t _ hprod hfed
    (fun hc => h.entry_not_mem (hc ▸ C.pos_mem i))

/-! ### 3.2 One arbitrary legal step -/

/-- **Every legal step out of a producible phase state is either the next cell
with an allowed tile, or an outside step that preserves the phase**; both keep
the rim clean, the entry fed and the state producible. -/
theorem phase_of_step (h : RegionLanguageForced S C L entry exit Fed)
    {i : Fin (N + 1)} {st st' : S.State} {τ : Trace d Label}
    (hprod : S.Producible st) (hphase : C.Phase L i st τ)
    (hrim : RimClean S C.region entry st) (hfed : Fed st)
    (hstep : S.OneStep st st') :
    (C.Phase L i st' τ ∨ ∃ (j : Fin N) (t : TileType d (GluePort Label)),
        i = j.castSucc ∧ L.Valid (τ ++ [t]) ∧ C.Phase L j.succ st' (τ ++ [t])) ∧
      RimClean S C.region entry st' ∧ Fed st' ∧ S.Producible st' := by
  have hprod' : S.Producible st' := producible_oneStep hprod hstep
  rw [S.oneStep_iff_exists_canAttach] at hstep
  obtain ⟨p, t, hattach, rfl⟩ := hstep
  by_cases hp : p ∈ C.region
  · by_cases hlast : i.val < N
    · have hj : i = (⟨i.val, hlast⟩ : Fin N).castSucc := Fin.ext rfl
      have hphase' : C.Phase L (⟨i.val, hlast⟩ : Fin N).castSucc st τ := hj ▸ hphase
      obtain ⟨hpp, hvv⟩ :=
        (h.allowed_inside ⟨i.val, hlast⟩ st τ hprod hphase' hrim hfed p hp t).mp
          hattach
      subst hpp
      obtain ⟨h1, h2, h3, -⟩ :=
        h.step_phase ⟨i.val, hlast⟩ st τ t hprod hphase' hrim hfed hvv
      have hcongr := S.attachState_congr hattach
        (h.step ⟨i.val, hlast⟩ st τ t hprod hphase' hrim hfed hvv)
      refine ⟨Or.inr ⟨⟨i.val, hlast⟩, t, hj, hvv, ?_⟩, ?_, ?_, hprod'⟩
      · rwa [hcongr]
      · rwa [hcongr]
      · rwa [hcongr]
    · have hi : i = Fin.last N := Fin.ext (by simp only [Fin.val_last]; omega)
      exact absurd hattach
        (h.done_inside st hprod ⟨τ, hi ▸ hphase⟩ hrim hfed p hp t)
  · have hpe : p ≠ entry := by
      intro hc
      exact h.fed_occupied st hfed (hc ▸ hattach.2.1)
    exact ⟨Or.inl (C.phase_outside L hphase hattach hp),
      h.rim_preserved st p t hattach hprod i ⟨τ, hphase⟩ hrim hp,
      h.fed_preserved st p t hattach hprod hfed hpe, hprod'⟩

/-! ### 3.3 The invariant along a whole production -/

/-- **The gadget invariant is preserved by arbitrary finite production.**  From
a producible state in some phase with a clean rim and a fed entry, every state
finitely produced from it is producible, in some phase, with a clean rim and a
fed entry.  This is also the safety statement `trace_of_run`: whatever the
outside does, the gadget's cells always spell a legal word. -/
theorem invariant_of_finiteProduces (h : RegionLanguageForced S C L entry exit Fed)
    {st st' : S.State} (hprod : S.Producible st)
    (hphase : ∃ i, C.Phase' L i st)
    (hrim : RimClean S C.region entry st) (hfed : Fed st)
    (hprodTo : S.FiniteProduces st st') :
    (∃ i', C.Phase' L i' st') ∧ RimClean S C.region entry st' ∧ Fed st' ∧
      S.Producible st' := by
  change Relation.ReflTransGen S.OneStep st st' at hprodTo
  induction hprodTo with
  | refl => exact ⟨hphase, hrim, hfed, hprod⟩
  | @tail middle finish _ hstep ih =>
      obtain ⟨⟨i, τ, hi⟩, hrim', hfed', hprod'⟩ := ih
      obtain ⟨hcase, hrim'', hfed'', hprod''⟩ :=
        h.phase_of_step hprod' hi hrim' hfed' hstep
      refine ⟨?_, hrim'', hfed'', hprod''⟩
      rcases hcase with hstay | ⟨j, t, -, -, hadv⟩
      · exact ⟨i, τ, hstay⟩
      · exact ⟨j.succ, τ ++ [t], hadv⟩

/-- **Safety, in the form the selection row consumes.**  Every state finitely
produced from a producible phase-`0` state spells some legal word. -/
theorem trace_of_run (h : RegionLanguageForced S C L entry exit Fed)
    {st st' : S.State} (hprod : S.Producible st) (hphase : C.Phase L 0 st [])
    (hrim : RimClean S C.region entry st) (hfed : Fed st)
    (hprodTo : S.FiniteProduces st st') :
    ∃ (i' : Fin (N + 1)) (τ : Trace d Label), L.Valid τ ∧ C.Phase L i' st' τ := by
  obtain ⟨⟨i', τ, hi'⟩, -, -, -⟩ :=
    h.invariant_of_finiteProduces hprod ⟨0, [], hphase⟩ hrim hfed hprodTo
  exact ⟨i', τ, hi'.valid, hi'⟩

/-- **The phase index never decreases.** -/
theorem phase_mono {i i' : Fin (N + 1)} {st st' : S.State}
    {τ τ' : Trace d Label} (hphase : C.Phase L i st τ)
    (hphase' : C.Phase L i' st' τ') (hprod : S.FiniteProduces st st') :
    i.val ≤ i'.val := by
  by_contra hcon
  have hlt : i'.val < i.val := Nat.lt_of_not_le hcon
  have hbound : i'.val < N := lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp i.isLt)
  have hocc : st.1 (C.pos ⟨i'.val, hbound⟩) = τ[i'.val]? := hphase.2.2.1 _ hlt
  have hvac := hphase'.2.2.2 ⟨i'.val, hbound⟩ (le_refl _)
  have hlt2 : i'.val < τ.length := by rw [hphase.length]; omega
  obtain ⟨a, ha⟩ : ∃ a, τ[i'.val]? = some a :=
    ⟨τ[i'.val], List.getElem?_eq_getElem hlt2⟩
  rw [ha] at hocc
  have := RegionForced.isSubconfiguration_of_finiteProduces hprod _ _ hocc
  rw [show st'.1 (C.pos ⟨i'.val, hbound⟩) = none from hvac] at this
  simp at this

end RegionLanguageForced

/-! ## 4. Liveness: every full legal word is realised by a run -/

namespace RegionCells

variable {S : System d Label} {N : ℕ}

/-- The gadget's cells from `k` on, paired with the word it writes into them.
The `i`-th entry places `C.pos i` carrying the `i`-th letter, in order. -/
def placements (C : RegionCells S N) (k : ℕ) (rest : Trace d Label) :
    List S.Placement :=
  List.zipWith (fun p t => ({ position := p, tile := t } : S.Placement))
    ((List.ofFn C.pos).drop k) rest

@[simp]
theorem placements_nil (C : RegionCells S N) (k : ℕ) :
    C.placements k [] = [] := by
  simp [placements]

theorem placements_cons (C : RegionCells S N) {k : ℕ} (hk : k < N)
    (t : TileType d (GluePort Label)) (rest : Trace d Label) :
    C.placements k (t :: rest) =
      ({ position := C.pos ⟨k, hk⟩, tile := t } : S.Placement) ::
        C.placements (k + 1) rest := by
  have hlen : k < (List.ofFn C.pos).length := by simpa using hk
  rw [placements, placements, List.drop_eq_getElem_cons hlen,
    List.zipWith_cons_cons]
  simp

@[simp]
theorem length_placements (C : RegionCells S N) (τ : Trace d Label) :
    (C.placements 0 τ).length = min N τ.length := by
  simp [placements]

/-- **The run list is the cells in order, carrying the word in order.** -/
theorem getElem_placements (C : RegionCells S N) (τ : Trace d Label)
    (k : ℕ) (hk : k < N) (hkτ : k < τ.length) :
    (C.placements 0 τ)[k]'(by simp; omega) =
      ({ position := C.pos ⟨k, hk⟩, tile := τ[k] } : S.Placement) := by
  simp [placements, List.getElem_zipWith]

end RegionCells

namespace RegionLanguageForced

variable {S : System d Label} {N : ℕ} {C : RegionCells S N} {L : Language S N}
  {entry exit : Geometry.Position d} {Fed : S.State → Prop}

/-- **The gadget writes any legal continuation.**  From a producible state in
phase `i` with word `pre`, any word `rest` that completes `pre` to a full legal
word is realised by a genuine placement run through the remaining cells. -/
theorem run_from (h : RegionLanguageForced S C L entry exit Fed) :
    ∀ (rest : Trace d Label) (i : Fin (N + 1)) (pre : Trace d Label),
      pre.length + rest.length = N → L.Valid (pre ++ rest) →
      ∀ st : S.State, S.Producible st → C.Phase L i st pre →
        RimClean S C.region entry st → Fed st →
        ∃ finish : S.State,
          S.PlacementRun st (C.placements i.val rest) finish ∧
            S.Producible finish ∧
              C.Phase L (Fin.last N) finish (pre ++ rest) ∧
                RimClean S C.region entry finish ∧ Fed finish := by
  intro rest
  induction rest with
  | nil =>
      intro i pre hsum _ st hprod hphase hrim hfed
      have hi : i = Fin.last N := by
        have hl := hphase.length
        simp only [List.length_nil, Nat.add_zero] at hsum
        exact Fin.ext (by simp only [Fin.val_last]; omega)
      refine ⟨st, ?_, hprod, ?_, hrim, hfed⟩
      · simpa using System.PlacementRun.nil st
      · simpa using hi ▸ hphase
  | cons t rest ih =>
      intro i pre hsum hval st hprod hphase hrim hfed
      have hlen : pre.length = i.val := hphase.length
      have hlt : i.val < N := by simp at hsum; omega
      have hj : i = (⟨i.val, hlt⟩ : Fin N).castSucc := Fin.ext rfl
      have hphase' : C.Phase L (⟨i.val, hlt⟩ : Fin N).castSucc st pre := hj ▸ hphase
      have hstep : pre ++ t :: rest = (pre ++ [t]) ++ rest := by simp
      have hvalt : L.Valid (pre ++ [t]) :=
        L.valid_append_left rest (pre ++ [t]) (by rw [← hstep]; exact hval)
      obtain ⟨h1, h2, h3, h4⟩ :=
        h.step_phase ⟨i.val, hlt⟩ st pre t hprod hphase' hrim hfed hvalt
      obtain ⟨finish, hrun, hrest⟩ :=
        ih (⟨i.val, hlt⟩ : Fin N).succ (pre ++ [t]) (by simp at hsum ⊢; omega)
          (by rw [← hstep]; exact hval) _ h4 h1 h2 h3
      refine ⟨finish, ?_, ?_⟩
      · rw [C.placements_cons hlt t rest]
        refine System.PlacementRun.cons
          (placement := { position := C.pos ⟨i.val, hlt⟩, tile := t })
          (h.step ⟨i.val, hlt⟩ st pre t hprod hphase' hrim hfed hvalt) ?_
        simpa using hrun
      · rw [hstep]
        exact hrest

/-- **Liveness.**  Every full legal word is written, in order, by a genuine
placement run out of a producible phase-`0` state. -/
theorem run_of_trace (h : RegionLanguageForced S C L entry exit Fed)
    (τ : Trace d Label) (hval : L.Valid τ) (hlen : τ.length = N)
    (st : S.State) (hprod : S.Producible st) (hphase : C.Phase L 0 st [])
    (hrim : RimClean S C.region entry st) (hfed : Fed st) :
    ∃ finish : S.State,
      S.PlacementRun st (C.placements 0 τ) finish ∧ S.Producible finish ∧
        C.Phase L (Fin.last N) finish τ ∧
          RimClean S C.region entry finish ∧ Fed finish := by
  obtain ⟨finish, hrun, hprod', hph, hrim', hfed'⟩ :=
    h.run_from τ 0 [] (by simpa using hlen) (by simpa using hval) st hprod
      hphase hrim hfed
  exact ⟨finish, by simpa using hrun, hprod', by simpa using hph, hrim', hfed'⟩

end RegionLanguageForced

/-! ## 5. The deterministic contract embeds -/

namespace RegionCells

variable {S : System d Label} {N : ℕ}

/-- The cells of a deterministic chronology, with its tile table forgotten. -/
def ofChronology (C : RegionChronology S N) : RegionCells S N where
  region := C.region
  pos := C.pos
  pos_mem := C.pos_mem
  pos_injective := C.pos_injective

@[simp]
theorem ofChronology_region (C : RegionChronology S N) :
    (ofChronology C).region = C.region := rfl

@[simp]
theorem ofChronology_pos (C : RegionChronology S N) :
    (ofChronology C).pos = C.pos := rfl

end RegionCells

namespace Language

variable {S : System d Label} {N : ℕ}

/-- **The singleton language of a deterministic chronology**: the legal words
are exactly the prefixes of its tile table. -/
def ofChronology (C : RegionChronology S N) : Language S N where
  Valid l := l.length ≤ N ∧ l = (List.ofFn C.tile).take l.length
  valid_nil := ⟨Nat.zero_le _, by simp⟩
  valid_length := fun _ hl => hl.1
  prefix_closed := by
    intro l t hval
    obtain ⟨hlen, heq⟩ := hval
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen heq
    have hl : (l ++ [t]).take l.length = l := by
      rw [List.take_append_of_le_length (le_refl _), List.take_length]
    refine ⟨by omega, ?_⟩
    conv_lhs => rw [← hl, heq]
    rw [List.take_take]
    congr 1
    omega

/-- The letter the singleton language forces at cell `m`. -/
theorem ofChronology_getElem? (C : RegionChronology S N) {k m : ℕ}
    (hm : m < k) (hmN : m < N) :
    ((List.ofFn C.tile).take k)[m]? = some (C.tile ⟨m, hmN⟩) := by
  have hlt : m < ((List.ofFn C.tile).take k).length := by
    simp only [List.length_take, List.length_ofFn]
    omega
  rw [List.getElem?_eq_getElem hlt]
  congr 1
  simp [List.getElem_take]

/-- A legal word of the singleton language is the tile table's prefix of its
own length. -/
theorem ofChronology_eq (C : RegionChronology S N) {l : Trace d Label}
    (hl : (ofChronology C).Valid l) : l = (List.ofFn C.tile).take l.length := hl.2

end Language

namespace RegionLanguageForced

variable {S : System d Label} {N : ℕ}

/-- **A deterministic phase is a singleton-language phase.** -/
theorem phase_ofChronology {C : RegionChronology S N} {i : Fin (N + 1)}
    {st : S.State} (hphase : C.Phase i st) :
    (RegionCells.ofChronology C).Phase (Language.ofChronology C) i st
      ((List.ofFn C.tile).take i.val) := by
  have hlen : ((List.ofFn C.tile).take i.val).length = i.val := by
    simp only [List.length_take, List.length_ofFn]
    omega
  refine ⟨⟨by omega, by rw [hlen]⟩, hlen, fun j hj => ?_, fun j hj => hphase.2 j hj⟩
  rw [Language.ofChronology_getElem? C hj j.isLt]
  exact hphase.1 j hj

/-- **And conversely.** -/
theorem phase_toChronology {C : RegionChronology S N} {i : Fin (N + 1)}
    {st : S.State} {τ : Trace d Label}
    (hphase : (RegionCells.ofChronology C).Phase (Language.ofChronology C) i st τ) :
    C.Phase i st ∧ τ = (List.ofFn C.tile).take i.val := by
  have hlen : τ.length = i.val := hphase.length
  have heq : τ = (List.ofFn C.tile).take i.val := by
    rw [← hlen]; exact hphase.valid.2
  refine ⟨⟨fun j hj => ?_, fun j hj => hphase.2.2.2 j hj⟩, heq⟩
  have := hphase.2.2.1 j hj
  rw [heq, Language.ofChronology_getElem? C hj j.isLt] at this
  exact this

/-- **The singleton language allows exactly the table's letter.** -/
theorem valid_snoc_iff {C : RegionChronology S N} {i : Fin N}
    {τ : Trace d Label} (hlen : τ.length = i.val)
    (hval : (Language.ofChronology C).Valid τ)
    (t : TileType d (GluePort Label)) :
    (Language.ofChronology C).Valid (τ ++ [t]) ↔ t = C.tile i := by
  have hτ : τ = (List.ofFn C.tile).take i.val := by rw [← hlen]; exact hval.2
  have hsucc : (List.ofFn C.tile).take (i.val + 1) = τ ++ [C.tile i] := by
    rw [hτ, List.take_add_one]
    congr 1
    rw [List.getElem?_eq_getElem (by simp)]
    simp
  constructor
  · rintro ⟨-, heq⟩
    simp only [List.length_append, List.length_cons, List.length_nil, hlen] at heq
    rw [hsucc] at heq
    have := congrArg (fun l => l[i.val]?) heq
    simp only [← hlen] at this
    rw [List.getElem?_concat_length, List.getElem?_concat_length] at this
    exact Option.some.inj this
  · rintro rfl
    refine ⟨by simp [hlen]; omega, ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil, hlen]
    exact hsucc.symm

/-- **A deterministic region-forced gadget is a language gadget** with the
singleton language of its tile table.

The embedding is direct: `RegionForced`'s environment clauses are quantified
over all legal states, which is *stronger* than the producible-only clauses
this contract asks for, so each one is used by simply dropping the extra
`S.Producible` premise.  The converse direction does not hold — a language
contract only constrains producible states. -/
theorem ofForced {C : RegionChronology S N} {entry exit : Geometry.Position d}
    {Fed : S.State → Prop} (hdet : RegionForced S C entry exit Fed) :
    RegionLanguageForced S (RegionCells.ofChronology C) (Language.ofChronology C)
      entry exit Fed where
  entry_not_mem := hdet.entry_not_mem
  fed_occupied := hdet.fed_occupied
  allowed_inside := by
    intro i st τ _ hphase hrim hfed p hp t
    obtain ⟨hph, -⟩ := phase_toChronology hphase
    rw [valid_snoc_iff (C := C) (i := i) hphase.length hphase.valid t]
    exact hdet.unique_inside i st hph hrim hfed p hp t
  done_inside := by
    rintro st - ⟨τ, hphase⟩ hrim hfed p hp t
    exact hdet.done_inside st (phase_toChronology hphase).1 hrim hfed p hp t
  outside_frozen := by
    intro i st τ t hattach hprod hphase hval hfed p hp hexit u
    have ht : t = C.tile i :=
      (valid_snoc_iff (C := C) (i := i) hphase.length hphase.valid t).mp hval
    subst ht
    exact hdet.outside_frozen i st hprod hattach (phase_toChronology hphase).1
      hfed p hp hexit u
  rim_preserved := by
    rintro st p t hattach hprod i ⟨τ, hphase⟩ hrim hp
    exact hdet.rim_preserved st hprod i (phase_toChronology hphase).1 p t
      hattach hrim hp
  fed_preserved := by
    intro st p t hattach hprod hfed hpe
    exact hdet.fed_preserved st hprod p t hattach hfed hpe

end RegionLanguageForced

/-! ## 6. Concatenating two gadgets -/

namespace RegionCells

variable {S : System d Label} {N₁ N₂ : ℕ}

/-- **Two gadgets laid end to end.**  The footprint is the union and the cells
are the concatenation; injectivity of the concatenation is exactly the
disjointness of the two footprints. -/
def append (C₁ : RegionCells S N₁) (C₂ : RegionCells S N₂)
    (hdisj : Disjoint C₁.region C₂.region) : RegionCells S (N₁ + N₂) where
  region := C₁.region ∪ C₂.region
  pos := Fin.append C₁.pos C₂.pos
  pos_mem := by
    intro i
    induction i using Fin.addCases with
    | left j =>
        rw [Fin.append_left]
        exact Finset.mem_union_left _ (C₁.pos_mem j)
    | right j =>
        rw [Fin.append_right]
        exact Finset.mem_union_right _ (C₂.pos_mem j)
  pos_injective := by
    have hcross : ∀ (j : Fin N₁) (j' : Fin N₂), C₁.pos j ≠ C₂.pos j' := by
      intro j j' hc
      exact Finset.disjoint_left.mp hdisj (C₁.pos_mem j)
        (by rw [hc]; exact C₂.pos_mem j')
    intro i i' hii
    induction i using Fin.addCases with
    | left j =>
        induction i' using Fin.addCases with
        | left j' =>
            rw [Fin.append_left, Fin.append_left] at hii
            exact congrArg _ (C₁.pos_injective hii)
        | right j' =>
            rw [Fin.append_left, Fin.append_right] at hii
            exact absurd hii (hcross j j')
    | right j =>
        induction i' using Fin.addCases with
        | left j' =>
            rw [Fin.append_right, Fin.append_left] at hii
            exact absurd hii.symm (hcross j' j)
        | right j' =>
            rw [Fin.append_right, Fin.append_right] at hii
            exact congrArg _ (C₂.pos_injective hii)

@[simp]
theorem append_region (C₁ : RegionCells S N₁) (C₂ : RegionCells S N₂)
    (hdisj : Disjoint C₁.region C₂.region) :
    (C₁.append C₂ hdisj).region = C₁.region ∪ C₂.region := rfl

@[simp]
theorem append_pos_left (C₁ : RegionCells S N₁) (C₂ : RegionCells S N₂)
    (hdisj : Disjoint C₁.region C₂.region) (j : Fin N₁) :
    (C₁.append C₂ hdisj).pos (Fin.castAdd N₂ j) = C₁.pos j :=
  Fin.append_left _ _ _

@[simp]
theorem append_pos_right (C₁ : RegionCells S N₁) (C₂ : RegionCells S N₂)
    (hdisj : Disjoint C₁.region C₂.region) (j : Fin N₂) :
    (C₁.append C₂ hdisj).pos (Fin.natAdd N₁ j) = C₂.pos j :=
  Fin.append_right _ _ _

end RegionCells

namespace Language

variable {S : System d Label} {N₁ N₂ : ℕ}

/-- **Two languages in series.**  A word of the pair is legal when its first
`N₁` letters are a legal word of the first language and the rest is a legal
word of the second.  Below `N₁` this is exactly the first language, because the
tail is then empty and every language admits the empty word. -/
def append (L₁ : Language S N₁) (L₂ : Language S N₂) : Language S (N₁ + N₂) where
  Valid l := L₁.Valid (l.take N₁) ∧ L₂.Valid (l.drop N₁) ∧ l.length ≤ N₁ + N₂
  valid_nil := by
    refine ⟨by simpa using L₁.valid_nil, by simpa using L₂.valid_nil, by simp⟩
  valid_length := fun _ hl => hl.2.2
  prefix_closed := by
    intro l t hval
    obtain ⟨h₁, h₂, hlen⟩ := hval
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    by_cases hle : N₁ ≤ l.length
    · rw [List.take_append_of_le_length hle] at h₁
      rw [List.drop_append_of_le_length hle] at h₂
      exact ⟨h₁, L₂.prefix_closed _ t h₂, by omega⟩
    · have hlt : l.length + 1 ≤ N₁ := by omega
      rw [List.take_of_length_le (by simpa using hlt)] at h₁
      refine ⟨?_, ?_, by omega⟩
      · rw [List.take_of_length_le (by omega)]
        exact L₁.prefix_closed l t h₁
      · rw [List.drop_eq_nil_of_le (by omega)]
        exact L₂.valid_nil

/-- Below the seam the pair's language is the first language. -/
theorem append_valid_of_short (L₁ : Language S N₁) (L₂ : Language S N₂)
    {l : Trace d Label} (hlen : l.length ≤ N₁) :
    (L₁.append L₂).Valid l ↔ L₁.Valid l := by
  constructor
  · rintro ⟨h₁, -, -⟩
    rwa [List.take_of_length_le hlen] at h₁
  · intro h₁
    refine ⟨by rwa [List.take_of_length_le hlen], ?_, by omega⟩
    rw [List.drop_eq_nil_of_le hlen]
    exact L₂.valid_nil

/-- Above the seam the pair's language is the second language on the tail. -/
theorem append_valid_of_long (L₁ : Language S N₁) (L₂ : Language S N₂)
    {l : Trace d Label} (hlen : N₁ ≤ l.length) (h₁ : L₁.Valid (l.take N₁)) :
    (L₁.append L₂).Valid l ↔ L₂.Valid (l.drop N₁) := by
  constructor
  · rintro ⟨-, h₂, -⟩
    exact h₂
  · intro h₂
    have := L₂.valid_length _ h₂
    simp only [List.length_drop] at this
    exact ⟨h₁, h₂, by omega⟩

end Language

namespace RegionCells

variable {S : System d Label} {N₁ N₂ : ℕ}

/-- **A phase of the concatenation below the seam** is a phase of the first
gadget with the second still untouched. -/
theorem append_phase_left (C₁ : RegionCells S N₁) (C₂ : RegionCells S N₂)
    (L₁ : Language S N₁) (L₂ : Language S N₂)
    (hdisj : Disjoint C₁.region C₂.region) {K : Fin (N₁ + N₂ + 1)}
    {i : Fin (N₁ + 1)} (hi : i.val = K.val) {st : S.State} {τ : Trace d Label}
    (h : (C₁.append C₂ hdisj).Phase (L₁.append L₂) K st τ) :
    C₁.Phase L₁ i st τ ∧ C₂.Phase L₂ 0 st [] := by
  obtain ⟨hval, hlen, hocc, hvac⟩ := h
  have hshort : τ.length ≤ N₁ := by omega
  refine ⟨⟨(Language.append_valid_of_short L₁ L₂ hshort).mp hval, by omega,
    fun j hj => ?_, fun j hj => ?_⟩,
    ⟨L₂.valid_nil, rfl, fun j hj => absurd hj (by simp), fun j _ => ?_⟩⟩
  · simpa using hocc (Fin.castAdd N₂ j) (show j.val < K.val by omega)
  · simpa using hvac (Fin.castAdd N₂ j) (show K.val ≤ j.val by omega)
  · simpa using hvac (Fin.natAdd N₁ j) (show K.val ≤ N₁ + j.val by omega)

/-- **A phase of the concatenation at or above the seam** has the first gadget
finished and the second at the residual phase. -/
theorem append_phase_right (C₁ : RegionCells S N₁) (C₂ : RegionCells S N₂)
    (L₁ : Language S N₁) (L₂ : Language S N₂)
    (hdisj : Disjoint C₁.region C₂.region) {K : Fin (N₁ + N₂ + 1)}
    {i : Fin (N₂ + 1)} (hK : N₁ ≤ K.val) (hi : N₁ + i.val = K.val)
    {st : S.State} {τ : Trace d Label}
    (h : (C₁.append C₂ hdisj).Phase (L₁.append L₂) K st τ) :
    C₁.Phase L₁ (Fin.last N₁) st (τ.take N₁) ∧
      C₂.Phase L₂ i st (τ.drop N₁) := by
  obtain ⟨hval, hlen, hocc, hvac⟩ := h
  have hlong : N₁ ≤ τ.length := by omega
  refine ⟨⟨hval.1, by simp only [List.length_take, Fin.val_last]; omega,
    fun j hj => ?_, fun j hj => absurd j.isLt (by simp at hj; omega)⟩,
    ⟨hval.2.1, by simp only [List.length_drop]; omega, fun j hj => ?_,
      fun j hj => ?_⟩⟩
  · rw [List.getElem?_take_of_lt j.isLt]
    simpa using hocc (Fin.castAdd N₂ j) (show j.val < K.val by omega)
  · rw [List.getElem?_drop]
    simpa using hocc (Fin.natAdd N₁ j) (show N₁ + j.val < K.val by omega)
  · simpa using hvac (Fin.natAdd N₁ j) (show K.val ≤ N₁ + j.val by omega)

end RegionCells

/-- **A covered footprint whose word is complete has no vacant cell**, so its
rim asks nothing.  This is how a composite splits a merged rim above the
seam. -/
theorem RimClean.of_full_cells {S : System d Label} {N : ℕ}
    {C : RegionCells S N} {L : Language S N} {entry : Geometry.Position d}
    {st : S.State} (hcovered : ∀ p ∈ C.region, ∃ j : Fin N, C.pos j = p)
    (hphase : C.Phase' L (Fin.last N) st) : RimClean S C.region entry st := by
  intro p hp hvac e _ _ t _
  obtain ⟨τ, -, hlen, hocc, -⟩ := hphase
  obtain ⟨j, hj⟩ := hcovered p hp
  have hj' : j.val < τ.length := by
    rw [hlen]; exact j.isLt
  have hv : st.1 p = none := hvac
  rw [← hj, hocc j j.isLt, List.getElem?_eq_getElem hj'] at hv
  exact absurd hv (by simp)

namespace RegionLanguageForced

variable {S : System d Label}

/-- **Two language gadgets in series are one language gadget.**

The seam hypotheses are those `RegionForced.seq` already consumes, with the
phase hypotheses relativised to a trace: the footprints are disjoint, the
second gadget's entry lies in the first footprint, the first gadget's exit
lies in the second footprint, and the first entry is neither inside nor
adjacent to the second footprint.  `hback` and `hfwd` say the seam is the only
glue interface, `hfed₂` that finishing the first gadget feeds the second, and
`hdormant` that the second gadget cannot start before the first has finished.

The two languages are independent: the pair's legal words are a legal word of
the first followed by a legal word of the second.  A second gadget whose
language depends on the first gadget's output is not this theorem. -/
theorem seq {N₁ N₂ : ℕ} {C₁ : RegionCells S N₁} {C₂ : RegionCells S N₂}
    {L₁ : Language S N₁} {L₂ : Language S N₂}
    {entry₁ exit₁ entry₂ exit₂ : Geometry.Position d}
    {Fed₁ Fed₂ : S.State → Prop}
    (h₁ : RegionLanguageForced S C₁ L₁ entry₁ exit₁ Fed₁)
    (h₂ : RegionLanguageForced S C₂ L₂ entry₂ exit₂ Fed₂)
    (hdisj : Disjoint C₁.region C₂.region)
    (hseam : entry₂ ∈ C₁.region) (hexitCell : ∃ j : Fin N₂, C₂.pos j = exit₁)
    (hcovered₁ : ∀ p ∈ C₁.region, ∃ j : Fin N₁, C₁.pos j = p)
    (hentryMem : entry₁ ∉ C₂.region)
    (hentryFar : ∀ p ∈ C₂.region, ∀ e : Geometry.Direction d, nbr p e ≠ entry₁)
    (hback : ∀ st : S.State, ∀ p ∈ C₁.region, ∀ e : Geometry.Direction d,
      nbr p e ∈ C₂.region → nbr p e ≠ exit₁ → ∀ t ∈ S.tileSet,
      contribution S.glue.interactionLaw st.1 p t e = 0)
    (hfwd : ∀ st : S.State, ∀ p ∈ C₂.region, ∀ e : Geometry.Direction d,
      nbr p e ∈ C₁.region → nbr p e ≠ entry₂ → ∀ t ∈ S.tileSet,
      contribution S.glue.interactionLaw st.1 p t e = 0)
    (hfed₂ : ∀ (st : S.State) (τ : Trace d Label),
      C₁.Phase L₁ (Fin.last N₁) st τ → Fed₂ st)
    (hdormant : ∀ (j : Fin N₁) (st : S.State) (τ : Trace d Label),
      S.Producible st → C₁.Phase L₁ j.castSucc st τ →
      RimClean S C₂.region entry₂ st → C₂.Phase L₂ 0 st [] →
      ∀ p ∈ C₂.region, ∀ t, ¬S.CanAttach st p t) :
    RegionLanguageForced S (C₁.append C₂ hdisj) (L₁.append L₂) entry₁ exit₂
      Fed₁ := by
  have hexitMem : exit₁ ∈ C₂.region := by
    obtain ⟨j, hj⟩ := hexitCell
    exact hj ▸ C₂.pos_mem j
  have hvac0 : ∀ (st : S.State) (τ : Trace d Label), C₂.Phase L₂ 0 st τ →
      Configuration.Vacant st.1 exit₁ := by
    intro st τ hph
    obtain ⟨j, hj⟩ := hexitCell
    exact hj ▸ hph.2.2.2 j (by simp)
  have hleft0 : ∀ (st : S.State) (τ : Trace d Label), C₂.Phase L₂ 0 st τ →
      RimClean S (C₁.region ∪ C₂.region) entry₁ st →
      RimClean S C₁.region entry₁ st :=
    fun st τ hph hr =>
      RimClean.of_union_left (hback st)
        (RimClean.exit_dead_of_vacant (hvac0 st τ hph)) hr
  have hleft1 : ∀ st : S.State, C₁.Phase' L₁ (Fin.last N₁) st →
      RimClean S C₁.region entry₁ st :=
    fun st hph => RimClean.of_full_cells hcovered₁ hph
  have hright : ∀ st : S.State,
      RimClean S (C₁.region ∪ C₂.region) entry₁ st →
      RimClean S C₂.region entry₂ st :=
    fun st hr => RimClean.of_union_right (hfwd st) hentryFar hr
  refine ⟨?_, h₁.fed_occupied, ?_, ?_, ?_, ?_, h₁.fed_preserved⟩
  · rw [RegionCells.append_region]
    exact fun hc => (Finset.mem_union.mp hc).elim h₁.entry_not_mem hentryMem
  · intro I
    induction I using Fin.addCases with
    | left j =>
        intro st τ hprod hphase hrim hfed p hp t
        obtain ⟨hp₁, hp₂⟩ :=
          RegionCells.append_phase_left C₁ C₂ L₁ L₂ hdisj (i := j.castSucc) rfl
            hphase
        have hr₁ := hleft0 st [] hp₂ hrim
        have hr₂ := hright st hrim
        have hshort : (τ ++ [t]).length ≤ N₁ := by
          have hl := hp₁.length
          simp only [Fin.val_castSucc] at hl
          have hjl := j.isLt
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        simp only [RegionCells.append_pos_left,
          Language.append_valid_of_short L₁ L₂ (l := τ ++ [t]) hshort]
        rcases Finset.mem_union.mp hp with hp' | hp'
        · exact h₁.allowed_inside j st τ hprod hp₁ hr₁ hfed p hp' t
        · constructor
          · intro ha
            exact absurd ha (hdormant j st τ hprod hp₁ hr₂ hp₂ p hp' t)
          · rintro ⟨rfl, -⟩
            exact absurd hp' (Finset.disjoint_left.mp hdisj (C₁.pos_mem j))
    | right k =>
        intro st τ hprod hphase hrim hfed p hp t
        obtain ⟨hp₁, hp₂⟩ :=
          RegionCells.append_phase_right C₁ C₂ L₁ L₂ hdisj (i := k.castSucc)
            (by simp) (by simp) hphase
        have hr₁ := hleft1 st ⟨_, hp₁⟩
        have hr₂ := hright st hrim
        have hlong : N₁ ≤ τ.length := by
          have hl := hphase.length; simp at hl; omega
        have hlong' : N₁ ≤ (τ ++ [t]).length := by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        simp only [RegionCells.append_pos_right,
          Language.append_valid_of_long L₁ L₂ (l := τ ++ [t]) hlong'
            (by rw [List.take_append_of_le_length hlong]; exact hp₁.valid),
          List.drop_append_of_le_length hlong]
        rcases Finset.mem_union.mp hp with hp' | hp'
        · constructor
          · intro ha
            exact absurd ha
              (h₁.done_inside st hprod ⟨_, hp₁⟩ hr₁ hfed p hp' t)
          · rintro ⟨rfl, -⟩
            exact absurd (C₂.pos_mem k) (Finset.disjoint_left.mp hdisj hp')
        · exact h₂.allowed_inside k st (τ.drop N₁) hprod hp₂ hr₂
            (hfed₂ st _ hp₁) p hp' t
  · rintro st hprod ⟨τ, hphase⟩ hrim hfed p hp t
    obtain ⟨hp₁, hp₂⟩ :=
      RegionCells.append_phase_right C₁ C₂ L₁ L₂ hdisj (i := Fin.last N₂)
        (by simp) (by simp) hphase
    have hr₁ := hleft1 st ⟨_, hp₁⟩
    have hr₂ := hright st hrim
    rcases Finset.mem_union.mp hp with hp' | hp'
    · exact h₁.done_inside st hprod ⟨_, hp₁⟩ hr₁ hfed p hp' t
    · exact h₂.done_inside st hprod ⟨_, hp₂⟩ hr₂ (hfed₂ st _ hp₁) p hp' t
  · intro I
    induction I using Fin.addCases with
    | left j =>
        intro st τ t hattach hprod hphase hval hfed p hp hexit u
        have hp' : p ∉ C₁.region ∧ p ∉ C₂.region := by
          rw [RegionCells.append_region] at hp
          exact ⟨fun hc => hp (Finset.mem_union_left _ hc),
            fun hc => hp (Finset.mem_union_right _ hc)⟩
        obtain ⟨hp₁, -⟩ :=
          RegionCells.append_phase_left C₁ C₂ L₁ L₂ hdisj (i := j.castSucc) rfl
            hphase
        have hshort : (τ ++ [t]).length ≤ N₁ := by
          have hl := hp₁.length
          simp only [Fin.val_castSucc] at hl
          have hjl := j.isLt
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        rw [Language.append_valid_of_short L₁ L₂ (l := τ ++ [t]) hshort] at hval
        revert hattach
        simp only [RegionCells.append_pos_left]
        intro hattach
        exact h₁.outside_frozen j st τ t hattach hprod hp₁ hval hfed p hp'.1
          (fun hc => hp'.2 (hc ▸ hexitMem)) u
    | right k =>
        intro st τ t hattach hprod hphase hval hfed p hp hexit u
        have hp' : p ∉ C₂.region := by
          rw [RegionCells.append_region] at hp
          exact fun hc => hp (Finset.mem_union_right _ hc)
        obtain ⟨hp₁, hp₂⟩ :=
          RegionCells.append_phase_right C₁ C₂ L₁ L₂ hdisj (i := k.castSucc)
            (by simp) (by simp) hphase
        have hlong : N₁ ≤ τ.length := by
          have hl := hphase.length; simp at hl; omega
        have hlong' : N₁ ≤ (τ ++ [t]).length := by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        rw [Language.append_valid_of_long L₁ L₂ (l := τ ++ [t]) hlong'
          (by rw [List.take_append_of_le_length hlong]; exact hp₁.valid),
          List.drop_append_of_le_length hlong] at hval
        revert hattach
        simp only [RegionCells.append_pos_right]
        intro hattach
        exact h₂.outside_frozen k st (τ.drop N₁) t hattach hprod hp₂ hval
          (hfed₂ st _ hp₁) p hp' hexit u
  · rintro st p t hattach hprod K ⟨τ, hph⟩ hrim hp
    rw [RegionCells.append_region] at hp
    rw [RegionCells.append_region] at hrim ⊢
    have hp₁ : p ∉ C₁.region := fun hc => hp (Finset.mem_union_left _ hc)
    have hp₂ : p ∉ C₂.region := fun hc => hp (Finset.mem_union_right _ hc)
    rcases Nat.lt_or_ge K.val N₁ with hK | hK
    · have hle : K.val < N₁ + 1 := by omega
      obtain ⟨hq₁, hq₂⟩ :=
        RegionCells.append_phase_left C₁ C₂ L₁ L₂ hdisj
          (i := (⟨K.val, hle⟩ : Fin (N₁ + 1))) rfl hph
      exact RimClean.union hseam
        (h₁.rim_preserved st p t hattach hprod _ ⟨_, hq₁⟩
          (hleft0 st [] hq₂ hrim) hp₁)
        (h₂.rim_preserved st p t hattach hprod 0 ⟨_, hq₂⟩ (hright st hrim) hp₂)
    · have hlt : K.val - N₁ < N₂ + 1 := by omega
      obtain ⟨hq₁, hq₂⟩ :=
        RegionCells.append_phase_right C₁ C₂ L₁ L₂ hdisj
          (i := (⟨K.val - N₁, hlt⟩ : Fin (N₂ + 1))) hK (by simp; omega) hph
      exact RimClean.union hseam
        (h₁.rim_preserved st p t hattach hprod (Fin.last N₁) ⟨_, hq₁⟩
          (hleft1 st ⟨_, hq₁⟩) hp₁)
        (h₂.rim_preserved st p t hattach hprod _ ⟨_, hq₂⟩ (hright st hrim) hp₂)

/-- **A deterministic gadget followed by a language gadget**, with the seam
hypotheses phrased in the first gadget's own deterministic terms.  This is the
shape a return-then-selection row needs: `ofForced` on the left, the language
contract on the right, one `seq`. -/
theorem seqAfterForced {N₁ N₂ : ℕ} {C₁ : RegionChronology S N₁}
    {C₂ : RegionCells S N₂} {L₂ : Language S N₂}
    {entry₁ exit₁ entry₂ exit₂ : Geometry.Position d}
    {Fed₁ Fed₂ : S.State → Prop}
    (h₁ : RegionForced S C₁ entry₁ exit₁ Fed₁)
    (h₂ : RegionLanguageForced S C₂ L₂ entry₂ exit₂ Fed₂)
    (hdisj : Disjoint C₁.region C₂.region)
    (hseam : entry₂ ∈ C₁.region) (hexitCell : ∃ j : Fin N₂, C₂.pos j = exit₁)
    (hcovered₁ : ∀ p ∈ C₁.region, ∃ j : Fin N₁, C₁.pos j = p)
    (hentryMem : entry₁ ∉ C₂.region)
    (hentryFar : ∀ p ∈ C₂.region, ∀ e : Geometry.Direction d, nbr p e ≠ entry₁)
    (hback : ∀ st : S.State, ∀ p ∈ C₁.region, ∀ e : Geometry.Direction d,
      nbr p e ∈ C₂.region → nbr p e ≠ exit₁ → ∀ t ∈ S.tileSet,
      contribution S.glue.interactionLaw st.1 p t e = 0)
    (hfwd : ∀ st : S.State, ∀ p ∈ C₂.region, ∀ e : Geometry.Direction d,
      nbr p e ∈ C₁.region → nbr p e ≠ entry₂ → ∀ t ∈ S.tileSet,
      contribution S.glue.interactionLaw st.1 p t e = 0)
    (hfed₂ : ∀ st : S.State, C₁.Phase (Fin.last N₁) st → Fed₂ st)
    (hdormant : ∀ (j : Fin N₁) (st : S.State), S.Producible st →
      C₁.Phase j.castSucc st → RimClean S C₂.region entry₂ st →
      C₂.Phase L₂ 0 st [] → ∀ p ∈ C₂.region, ∀ t, ¬S.CanAttach st p t) :
    RegionLanguageForced S ((RegionCells.ofChronology C₁).append C₂ hdisj)
      ((Language.ofChronology C₁).append L₂) entry₁ exit₂ Fed₁ :=
  seq (ofForced h₁) h₂ hdisj hseam hexitCell hcovered₁ hentryMem hentryFar
    hback hfwd (fun st _ hph => hfed₂ st (phase_toChronology hph).1)
    (fun j st _ hprod hph hrim hph₀ =>
      hdormant j st hprod (phase_toChronology hph).1 hrim hph₀)

end RegionLanguageForced

/-! ## 7. Rows -/

/-- **One link of a row**: cells, language and the interface it advertises. -/
structure Gadget (S : System d Label) where
  /-- How many cells the link fills. -/
  size : ℕ
  /-- The link's cells and footprint. -/
  cells : RegionCells S size
  /-- The words the link may write. -/
  language : Language S size
  /-- The cell that feeds the link, from outside its footprint. -/
  entry : Geometry.Position d
  /-- The one cell outside the footprint that the link may change. -/
  exit : Geometry.Position d
  /-- What it means for the entry cell to be fed. -/
  Fed : S.State → Prop

namespace Gadget

variable {S : System d Label}

/-- The link satisfies the language contract. -/
def Forced (G : Gadget S) : Prop :=
  RegionLanguageForced S G.cells G.language G.entry G.exit G.Fed

/-- **The seam conditions between one link and the next**, exactly the
hypotheses `RegionLanguageForced.seq` consumes. -/
structure Step (A B : Gadget S) : Prop where
  /-- The two footprints do not overlap. -/
  disj : Disjoint A.cells.region B.cells.region
  /-- The next link is fed from a cell of this one. -/
  seam : B.entry ∈ A.cells.region
  /-- This link's exit is one of the next link's cells. -/
  exitCell : ∃ j : Fin B.size, B.cells.pos j = A.exit
  /-- This link's footprint is covered by its own cells. -/
  covered : ∀ p ∈ A.cells.region, ∃ j : Fin A.size, A.cells.pos j = p
  /-- This link's own entry is outside the next footprint … -/
  entryMem : A.entry ∉ B.cells.region
  /-- … and not adjacent to it. -/
  entryFar : ∀ p ∈ B.cells.region, ∀ e : Geometry.Direction d,
    nbr p e ≠ A.entry
  /-- The next link never bonds back into this one, except across the hand-off
  face — dual to `fwd`'s exemption at the seam cell. -/
  back : ∀ st : S.State, ∀ p ∈ A.cells.region, ∀ e : Geometry.Direction d,
    nbr p e ∈ B.cells.region → nbr p e ≠ A.exit → ∀ t ∈ S.tileSet,
    contribution S.glue.interactionLaw st.1 p t e = 0
  /-- This link bonds into the next one only at the seam cell. -/
  fwd : ∀ st : S.State, ∀ p ∈ B.cells.region, ∀ e : Geometry.Direction d,
    nbr p e ∈ A.cells.region → nbr p e ≠ B.entry → ∀ t ∈ S.tileSet,
    contribution S.glue.interactionLaw st.1 p t e = 0
  /-- Finishing this link feeds the next. -/
  fed : ∀ (st : S.State) (τ : Trace d Label),
    A.cells.Phase A.language (Fin.last A.size) st τ → B.Fed st
  /-- And the next link cannot start before this one has finished. -/
  dormant : ∀ (j : Fin A.size) (st : S.State) (τ : Trace d Label),
    S.Producible st → A.cells.Phase A.language j.castSucc st τ →
    RimClean S B.cells.region B.entry st →
    B.cells.Phase B.language 0 st [] →
    ∀ p ∈ B.cells.region, ∀ t, ¬S.CanAttach st p t

/-- Two links welded into one, with the outer interface of the pair. -/
def seq (A B : Gadget S) (h : Step A B) : Gadget S where
  size := A.size + B.size
  cells := A.cells.append B.cells h.disj
  language := A.language.append B.language
  entry := A.entry
  exit := B.exit
  Fed := A.Fed

end Gadget

/-- **A row**: a list of links folded left to right, each welded to the
accumulated prefix. -/
inductive Row (S : System d Label) :
    Gadget S → List (Gadget S) → Gadget S → Prop
  | nil (A : Gadget S) : Row S A [] A
  | cons {A B : Gadget S} {rest : List (Gadget S)} {R : Gadget S}
      (h : Gadget.Step A B) (tail : Row S (A.seq B h) rest R) :
      Row S A (B :: rest) R

namespace RegionLanguageForced

variable {S : System d Label}

/-- **A row of language gadgets is a language gadget.**  The arbitrary-width
induction, done once. -/
theorem row {A R : Gadget S} {l : List (Gadget S)} (hrow : Row S A l R) :
    A.Forced → (∀ B ∈ l, B.Forced) → R.Forced := by
  induction hrow with
  | nil A => exact fun hA _ => hA
  | @cons A B rest R h tail ih =>
      intro hA hl
      refine ih ?_ fun G hG => hl G (List.mem_cons_of_mem _ hG)
      exact seq hA (hl B (by simp)) h.disj h.seam h.exitCell h.covered
        h.entryMem h.entryFar h.back h.fwd h.fed h.dormant

end RegionLanguageForced

/-! ## 9. Axiom audit -/

section Audit

#print axioms RegionLanguageForced.step
#print axioms RegionLanguageForced.step_phase
#print axioms RegionLanguageForced.phase_of_step
#print axioms RegionLanguageForced.invariant_of_finiteProduces
#print axioms RegionLanguageForced.trace_of_run
#print axioms RegionLanguageForced.phase_mono
#print axioms RegionLanguageForced.run_from
#print axioms RegionLanguageForced.run_of_trace
#print axioms RegionLanguageForced.ofForced
#print axioms RegionLanguageForced.seq
#print axioms RegionLanguageForced.seqAfterForced
#print axioms RegionLanguageForced.row

end Audit

end RegionLanguage
end ATAM
end Tile
