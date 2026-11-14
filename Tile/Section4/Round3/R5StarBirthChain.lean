/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarAdm0

/-!
# Birth chain: records on one history from a rank-by-rank local step

`docs/r5-sender-fibre-proof.md` §2.1 (gluing); `docs/r5-transport-proof.md` §4.1 ("The tower
does not carry what the step consumes") and §4.4 ("Consumer change").  The construction of
`BirthAuthentication` records is done on ONE history, rank by rank, with no transport across
histories:

* `EdgeData prev reg`: the declared parent, the seed `Initial` entry when the parent is the
  seed, and the source edge from the parent's prior registration when the parent is a birth.
  It reads only `prev`, so the tower carries it unconditionally.
* `SelectedRootBindingPrior prev root`: `SelectedRootBinding` with the two registration lookups
  (the SELECT TAKE station and the SELECT return) taken from `prev`.  `selectedRootBinding_of_prior`
  turns it into `SelectedRootBinding R c root` for every total `R` agreeing with `prev`;
  `selectedRootBindingPrior_mono` moves it up to a later occurrence.
* `MaterialPrior prev reg target` (review the source analysis §4): all fields of `EntryMaterial`, with the
  entry at or before `c` read by `atLE` and every writer/auxiliary named in `prev` together
  with its decoration (`EarlierPrior`, `RealizedPrior`).  `material_to_total` turns it into
  the `EntryMaterial` of every agreeing ancestry.
* `LocalData raw c prev reg` (a proposition; materials and decorations under `Nonempty`) is
  everything the records must say at the occurrence `c`, given the registrations `prev` of the
  strictly earlier occurrences and the registration `reg` of `c`: the prior root binding at a
  `dispatch` source, `EdgeData`, the parent decoration against the parent's prior registration,
  and a `MaterialPrior` at every stage.  No clause is conditional on a total registration, so
  every clause is available to the local step at later ranks (Lemma M, the material cover).
* `Tower raw n` is a registration of every occurrence of rank `< n` with local data.
* `LocalStep raw`: every tower of height `n` has, at every occurrence of rank `n`, a
  registration with local data.  `extends_of_localStep` turns it into tower extension
  agreeing below `n`.
* `birthAuthentication_of_localStep`: positive-parent existence and the local step give
  `BirthAuthentication`.  The tower chain is `Nat.rec` with `Classical.choose`; the
  registration of `c` is read off the tower of height `rank c + 1` (`coherent`).

`selectedRootBinding_congr` and `entryMaterial_transfer` show that the two clauses of
`AuthenticatedAncestry`/`AuthenticatedMaterials` which mention the whole registration depend
only on ranks `≤ rank c`.
-/
set_option autoImplicit false

attribute [local irreducible] Tile.Section4.U4.DelayDepositRepairStock.starInventory
attribute [local irreducible] Tile.Section4.U4.Inventory.stock Tile.Section4.U4.R5Inventory.r5Inventory
  Tile.Section4.U4.P5SeamRepair.r5InventorySeam Tile.Section4.U4.DelayDepositRepairStock.E
  Tile.Section4.U4.DelayDepositRepairStock.N
attribute [local irreducible] Tile.Section4.U4.DelayDepositRepairLabels.oldStock
  Tile.Section4.U4.DelayDepositRepairLabels.oldStrings
  Tile.Section4.U4.DelayDepositRepairLabels.oldLengths Tile.Section4.U4.DelayDepositRepairLabels.M
attribute [local irreducible] Tile.Section4.Round3.R5StarConstruction.simulator
  Tile.Section4.Round3.R5StarConstruction.codeData

namespace Tile.Section4.Round3.R5StarBirthChain

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarDecoderWitness R5StarSource R5StarAdm0 R5StarAdm0.SourceMaterial

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Registrations of the occurrences strictly earlier than `c`. -/
abbrev Prior (history : SourceHistory code hcode hseed finish)
    (c : history.NonseedOccurrence) : Type :=
  ∀ c' : history.NonseedOccurrence, history.rank c' < history.rank c → AuthRegistration history c'

/-- A total registration function extending `prev` below `c` and `reg` at `c`. -/
def Agrees {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c)
    (R : ∀ c' : history.NonseedOccurrence, AuthRegistration history c') : Prop :=
  (∀ c' (h : history.rank c' < history.rank c), R c' = prev c' h) ∧ R c = reg

/-- Ranks identify occurrences. -/
theorem rank_injective {a b : history.NonseedOccurrence}
    (h : history.rank a = history.rank b) : a = b := by
  cases history with
  | finite placements run =>
    change Fin placements.length at a b
    exact Fin.ext h
  | omega source trace finish_eq =>
    exact h

/-- The edge data of a registration of `c`, split by the parent reference: the declared parent;
the seed `Initial` entry when the parent is the seed; the source edge from the parent's prior
registration when the parent is a birth. -/
def EdgeData {raw : RawSkeleton history} {c : history.NonseedOccurrence}
    (prev : Prior history c) (reg : AuthRegistration history c) : Prop :=
  reg.source.DeclaredParent (raw.parent c).atom.ref ∧
  (∀ a, (raw.parent c).atom.ref = .seed a →
    reg.source.Initial (raw.parent c).atom.ref (.birth (history.rank c))) ∧
  (∀ m, (raw.parent c).atom.ref = .birth m →
    ∃ (parent : history.NonseedOccurrence) (hp : history.rank parent < history.rank c),
      history.rank parent = m ∧
      AuthSourceEdge (.birth (history.rank c)) (prev parent hp).source reg.source)

/-- `SelectedRootBinding` at `c` with the two registration lookups taken from the prior
registrations: the SELECT TAKE station `selected` and the SELECT return `terminal` are
strictly earlier than `c`, and the remaining clauses are those of `SelectedRootBinding`. -/
def SelectedRootBindingPrior {c : history.NonseedOccurrence} (prev : Prior history c)
    (root : R5StarOutgoingSource.Dispatch.Root) : Prop :=
  ∃ (selected terminal : history.NonseedOccurrence) (role : SelectStationRole)
    (final : SelectReturnRole) (lastChoice : R5StarOutgoingSource.EntryRef)
    (hs : history.rank selected < history.rank c) (ht : history.rank terminal < history.rank c),
    root.selected = .birth (history.rank selected) ∧
    (prev selected hs).source = .selectStation role (some root.selected) ∧
    (prev terminal ht).source = .selectReturn final lastChoice ∧
    role.IsTake ∧ role.word = final.word ∧
    role.trace.writtenPrefix ++ [role.trace.row.bp] <+: final.exit.output ∧
    root.word.bits = final.exit.output ∧ final.extra = false ∧
    final.index.val+1 = final.moves.length ∧
    role.word.sender = root.word.sender ∧ role.side = root.side ∧
    role.odd = root.parity ∧ role.frame = root.frame ∧
    final.side = root.side ∧ final.odd = root.parity ∧ final.frame = root.frame

/-- The prior binding gives the binding against every agreeing total registration. -/
theorem selectedRootBinding_of_prior {c : history.NonseedOccurrence} {prev : Prior history c}
    {reg : AuthRegistration history c}
    {R : ∀ c' : history.NonseedOccurrence, AuthRegistration history c'}
    {root : R5StarOutgoingSource.Dispatch.Root}
    (h : SelectedRootBindingPrior prev root) (hR : Agrees prev reg R) :
    SelectedRootBinding R c root := by
  obtain ⟨selected, terminal, role, final, lastChoice, hs, ht, hsel, hrs, hrt, rest⟩ := h
  refine ⟨selected, terminal, role, final, lastChoice, hsel, ?_, ht, ?_, ?_, rest⟩
  · rw [hsel]; exact hs
  · rw [hR.1 selected hs]; exact hrs
  · rw [hR.1 terminal ht]; exact hrt

/-- A prior binding at `p` moves to a later occurrence `c` whose prior family extends `p`'s. -/
theorem selectedRootBindingPrior_mono {p c : history.NonseedOccurrence}
    {prev' : Prior history p} {prev : Prior history c}
    (hp : history.rank p < history.rank c)
    (hagree : ∀ c' (h : history.rank c' < history.rank p), prev' c' h = prev c' (lt_trans h hp))
    {root : R5StarOutgoingSource.Dispatch.Root}
    (h : SelectedRootBindingPrior prev' root) : SelectedRootBindingPrior prev root := by
  obtain ⟨selected, terminal, role, final, lastChoice, hs, ht, hsel, hrs, hrt, rest⟩ := h
  refine ⟨selected, terminal, role, final, lastChoice, lt_trans hs hp, lt_trans ht hp, hsel,
    ?_, ?_, rest⟩
  · rw [← hagree selected hs]; exact hrs
  · rw [← hagree terminal ht]; exact hrt

/-! ### Prior-relative materials (review the source analysis §4) -/

/-- The registration of an occurrence at or before `c`: from `prev` strictly below `c`, and
`reg` at `c` itself (ranks identify occurrences). -/
def atLE {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (a : history.NonseedOccurrence)
    (ha : history.rank a ≤ history.rank c) : AuthRegistration history a :=
  if h : history.rank a < history.rank c then prev a h
  else (rank_injective (le_antisymm ha (not_lt.mp h))).symm ▸ reg

/-- One realized writer or auxiliary source of a material entry, named directly in `prev`:
an occurrence strictly before the entry whose prior registration has that source, with its
owner decoration against the consumer's owner (the fields of `RegisteredEarlier`). -/
structure EarlierPrior {c : history.NonseedOccurrence} (prev : Prior history c)
    (entry : history.NonseedOccurrence) (he : history.rank entry ≤ history.rank c)
    (owner : Position 2) (s : AuthSource code hcode hseed) where
  occurrence : history.NonseedOccurrence
  earlier : history.rank occurrence < history.rank entry
  source_eq : (prev occurrence (lt_of_lt_of_le earlier he)).source = s
  decoration : ParentDecoration history entry s.owner owner

/-- `Realized` with every writer and auxiliary named in `prev`. -/
structure RealizedPrior {c : history.NonseedOccurrence} (prev : Prior history c)
    (entry : history.NonseedOccurrence) (he : history.rank entry ≤ history.rank c)
    (owner : Position 2) {target : Stage code} {need : Need}
    (recipe : Recipe code hcode hseed target need) where
  writer : ∀ s, recipe.writer = some s → EarlierPrior prev entry he owner s
  auxiliary : ∀ s ∈ recipe.auxiliary, EarlierPrior prev entry he owner s

/-- All fields of `EntryMaterial` at `c`, relative to `prev` and `reg`, with no ancestry
parameter: an entry at or before `c` of the same stage, a recipe for every need, and every
writer/auxiliary of every recipe realized strictly before the entry. -/
structure MaterialPrior {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (target : Stage code) where
  entry : history.NonseedOccurrence
  at_or_before : history.rank entry ≤ history.rank c
  sameStage : stage (atLE prev reg entry at_or_before).source = some target
  first : IsEntry (atLE prev reg entry at_or_before).source
  recipe : ∀ i : Fin (needs hcode hseed target).length,
    Recipe code hcode hseed target ((needs hcode hseed target).get i)
  realized : ∀ i, RealizedPrior prev entry at_or_before reg.source.owner (recipe i)

theorem atLE_eq {c : history.NonseedOccurrence} {prev : Prior history c}
    {reg : AuthRegistration history c}
    {R : ∀ c' : history.NonseedOccurrence, AuthRegistration history c'}
    (hR : Agrees prev reg R) (a : history.NonseedOccurrence)
    (ha : history.rank a ≤ history.rank c) : atLE prev reg a ha = R a := by
  unfold atLE
  split_ifs with h
  · exact (hR.1 a h).symm
  · have e : a = c := rank_injective (le_antisymm ha (not_lt.mp h))
    subst e
    exact hR.2.symm

/-- A prior writer is a registered earlier writer of every agreeing ancestry. -/
def earlierPrior_to_total {raw : RawSkeleton history} {ancestry : AuthenticatedAncestry raw}
    {c : history.NonseedOccurrence} {prev : Prior history c} {reg : AuthRegistration history c}
    {entry : history.NonseedOccurrence} {he : history.rank entry ≤ history.rank c}
    {s : AuthSource code hcode hseed}
    (hR : Agrees prev reg ancestry.registration)
    (w : EarlierPrior prev entry he reg.source.owner s) :
    RegisteredEarlier ancestry entry (ancestry.registration c).source.owner s where
  occurrence := w.occurrence
  source_eq := by
    rw [hR.1 w.occurrence (lt_of_lt_of_le w.earlier he)]
    exact w.source_eq
  earlier := w.earlier
  decoration := by rw [hR.2]; exact w.decoration

/-- **A prior material is the `EntryMaterial` of every agreeing ancestry.** -/
def material_to_total {raw : RawSkeleton history} {ancestry : AuthenticatedAncestry raw}
    {c : history.NonseedOccurrence} {prev : Prior history c} {reg : AuthRegistration history c}
    {target : Stage code} (hR : Agrees prev reg ancestry.registration)
    (m : MaterialPrior prev reg target) : EntryMaterial ancestry c target where
  entry := m.entry
  sameStage := by rw [← atLE_eq hR m.entry m.at_or_before]; exact m.sameStage
  first := by rw [← atLE_eq hR m.entry m.at_or_before]; exact m.first
  at_or_before := m.at_or_before
  recipe := m.recipe
  realized i :=
    { writer := fun s hs => earlierPrior_to_total hR ((m.realized i).writer s hs)
      auxiliary := fun s hs => earlierPrior_to_total hR ((m.realized i).auxiliary s hs) }

/-- Everything the records say at `c`, relative to earlier registrations (a proposition;
decorations and materials under `Nonempty`).  No clause mentions a total registration: the
prior root binding at a `dispatch` source, `EdgeData`, the parent decoration against the
parent's prior registration, and a prior-relative material at every stage. -/
def LocalData (raw : RawSkeleton history) (c : history.NonseedOccurrence)
    (prev : Prior history c) (reg : AuthRegistration history c) : Prop :=
  (∀ dispatch, reg.source = .dispatch dispatch →
    SelectedRootBindingPrior prev dispatch.source.root) ∧
  EdgeData (raw := raw) prev reg ∧
  (∀ (parent : history.NonseedOccurrence) (hp : history.rank parent < history.rank c),
    (raw.parent c).atom.ref = .birth (history.rank parent) →
    Nonempty (ParentDecoration history c (prev parent hp).source.owner reg.source.owner)) ∧
  (∀ target, SourceMaterial.stage reg.source = some target →
    Nonempty (MaterialPrior prev reg target))

/-- Restriction of a prior family to an earlier occurrence. -/
def restrict {n : Nat}
    (reg : ∀ c : history.NonseedOccurrence, history.rank c < n → AuthRegistration history c)
    (c : history.NonseedOccurrence) (h : history.rank c < n) : Prior history c :=
  fun c' h' => reg c' (lt_trans h' h)

/-- Registrations of every occurrence of rank `< n`, each with its local data. -/
def Tower (raw : RawSkeleton history) (n : Nat) :=
  {reg : ∀ c : history.NonseedOccurrence, history.rank c < n → AuthRegistration history c //
    ∀ c (h : history.rank c < n), LocalData raw c (restrict reg c h) (reg c h)}

/-- The empty tower. -/
def Tower.zero (raw : RawSkeleton history) : Tower raw 0 :=
  ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩

/-- One-rank extension agreeing below `n`. -/
def Extends (raw : RawSkeleton history) : Prop :=
  ∀ n (T : Tower raw n), ∃ T' : Tower raw (n+1),
    ∀ c (h : history.rank c < n), T'.1 c (Nat.lt_succ_of_lt h) = T.1 c h

/-- The local step: at every occurrence of rank `n`, on top of a tower of height `n`. -/
def LocalStep (raw : RawSkeleton history) : Prop :=
  ∀ n (T : Tower raw n) (c : history.NonseedOccurrence) (hc : history.rank c = n),
    ∃ reg : AuthRegistration history c, LocalData raw c (fun c' h' => T.1 c' (hc ▸ h')) reg

/-- The local step gives tower extension. -/
theorem extends_of_localStep (raw : RawSkeleton history) (hstep : LocalStep raw) :
    Extends raw := by
  classical
  intro n T
  let newReg : ∀ c : history.NonseedOccurrence, history.rank c < n+1 →
      AuthRegistration history c := fun c h =>
    if hlt : history.rank c < n then T.1 c hlt
    else Classical.choose (hstep n T c (by omega))
  have old : ∀ c (h : history.rank c < n), newReg c (Nat.lt_succ_of_lt h) = T.1 c h := by
    intro c h
    simp only [newReg, dif_pos h]
  refine ⟨⟨newReg, fun c h => ?_⟩, old⟩
  by_cases hlt : history.rank c < n
  · have hres : restrict newReg c h = restrict T.1 c hlt := by
      funext c' h'
      exact old c' (lt_trans h' hlt)
    rw [hres, old c hlt]
    exact T.2 c hlt
  · have hc : history.rank c = n := by omega
    have hreg : newReg c h = Classical.choose (hstep n T c hc) := by
      simp only [newReg, dif_neg hlt]
    have hprev : restrict newReg c h = fun c' h' => T.1 c' (hc ▸ h') := by
      funext c' h'
      exact old c' (hc ▸ h')
    rw [hprev, hreg]
    exact Classical.choose_spec (hstep n T c hc)

/-- The tower chain. -/
noncomputable def tower (raw : RawSkeleton history) (hext : Extends raw) :
    ∀ n, Tower raw n
  | 0 => Tower.zero raw
  | n+1 => Classical.choose (hext n (tower raw hext n))

theorem tower_succ (raw : RawSkeleton history) (hext : Extends raw) (n : Nat)
    (c : history.NonseedOccurrence) (h : history.rank c < n) :
    (tower raw hext (n+1)).1 c (Nat.lt_succ_of_lt h) = (tower raw hext n).1 c h :=
  Classical.choose_spec (hext n (tower raw hext n)) c h

/-- Coherence of the chain. -/
theorem coherent (raw : RawSkeleton history) (hext : Extends raw) (m : Nat) :
    ∀ n (hmn : m ≤ n) (c : history.NonseedOccurrence) (h : history.rank c < m),
      (tower raw hext n).1 c (lt_of_lt_of_le h hmn) = (tower raw hext m).1 c h := by
  intro n hmn
  induction n, hmn using Nat.le_induction with
  | base => intro c h; rfl
  | succ n hmn ih =>
    intro c h
    rw [tower_succ raw hext n c (lt_of_lt_of_le h hmn)]
    exact ih c h

/-- The glued registration. -/
noncomputable def glued (raw : RawSkeleton history) (hext : Extends raw)
    (c : history.NonseedOccurrence) : AuthRegistration history c :=
  (tower raw hext (history.rank c + 1)).1 c (Nat.lt_succ_self _)

theorem glued_prior (raw : RawSkeleton history) (hext : Extends raw)
    (c : history.NonseedOccurrence) :
    restrict (tower raw hext (history.rank c + 1)).1 c (Nat.lt_succ_self _) =
      fun c' _ => glued raw hext c' := by
  funext c' h'
  exact coherent raw hext (history.rank c' + 1) (history.rank c + 1) (by omega) c'
    (Nat.lt_succ_self _)

/-- Local data at every occurrence, relative to the glued registration. -/
theorem glued_data (raw : RawSkeleton history) (hext : Extends raw)
    (c : history.NonseedOccurrence) :
    LocalData raw c (fun c' _ => glued raw hext c') (glued raw hext c) := by
  have h := (tower raw hext (history.rank c + 1)).2 c (Nat.lt_succ_self _)
  rw [glued_prior raw hext c] at h
  exact h

theorem agrees_glued (raw : RawSkeleton history) (hext : Extends raw)
    (c : history.NonseedOccurrence) :
    Agrees (fun c' _ => glued raw hext c') (glued raw hext c) (glued raw hext) :=
  ⟨fun _ _ => rfl, rfl⟩

/-- The glued ancestry. -/
noncomputable def gluedAncestry (raw : RawSkeleton history) (hext : Extends raw) :
    AuthenticatedAncestry raw where
  registration := glued raw hext
  selected_root c d hd :=
    selectedRootBinding_of_prior ((glued_data raw hext c).1 d hd) (agrees_glued raw hext c)
  declared_parent c := (glued_data raw hext c).2.1.1
  source_edge c := by
    obtain ⟨-, hseedE, hbirth⟩ := (glued_data raw hext c).2.1
    cases href : (raw.parent c).atom.ref with
    | seed a =>
      have hi := hseedE a href
      rw [href] at hi
      exact Or.inl hi
    | birth m =>
      obtain ⟨parent, hp, hm, hedge⟩ := hbirth m href
      exact Or.inr ⟨parent, by rw [hm], hedge⟩
  represented_parent c p hp :=
    Classical.choice (by
      obtain ⟨parent, hlt, hm, -⟩ := (glued_data raw hext c).2.1.2.2 _ hp
      have heq : parent = p := rank_injective hm
      subst heq
      exact (glued_data raw hext c).2.2.1 parent hlt hp)

/-- The glued materials. -/
noncomputable def gluedMaterials (raw : RawSkeleton history) (hext : Extends raw) :
    SourceMaterial.AuthenticatedMaterials (gluedAncestry raw hext) where
  material c target h :=
    material_to_total (ancestry := gluedAncestry raw hext) (agrees_glued raw hext c)
      (Classical.choice ((glued_data raw hext c).2.2.2 target h))

/-- Every occurrence carries a source alias (the stock membership of its tile). -/
theorem sourceAlias_nonempty (history : SourceHistory code hcode hseed finish)
    (c : history.NonseedOccurrence) :
    Nonempty {a : PhysicalAlias // aliasTile a = (history.placement c).tile} := by
  have ht := history.placement_mem c
  obtain ⟨a, ha⟩ := (mem_stock_iff_alias _).mp ht
  exact ⟨⟨a, ha⟩⟩

noncomputable def sourceAliasOf (history : SourceHistory code hcode hseed finish)
    (c : history.NonseedOccurrence) :
    {a : PhysicalAlias // aliasTile a = (history.placement c).tile} :=
  Classical.choice (sourceAlias_nonempty history c)

/-- **OPEN [OS] PP** (`docs/r5-sender-fibre-proof.md` §2.2 E1): positive-parent existence. -/
def PositiveParentExists (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (source : (simulator code hcode hseed).State)
    (history : SourceHistory code hcode hseed source) (c : history.NonseedOccurrence),
    Nonempty (history.PositiveParent c)

/-- The raw skeleton from positive-parent existence. -/
noncomputable def rawOf (hPP : PositiveParentExists code hcode hseed)
    {source : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed source) : RawSkeleton history where
  sourceAlias := sourceAliasOf history
  parent c := Classical.choice (hPP source history c)

/-- **Gluing from tower extension.** -/
theorem birthAuthentication_of_extends (hPP : PositiveParentExists code hcode hseed)
    (hext : ∀ (source : (simulator code hcode hseed).State)
      (history : SourceHistory code hcode hseed source), Extends (rawOf hPP history)) :
    BirthAuthentication code hcode hseed := by
  intro source history
  exact ⟨rawOf hPP history, gluedAncestry _ (hext source history),
    ⟨gluedMaterials _ (hext source history)⟩⟩

/-- **The gluing theorem.** -/
theorem birthAuthentication_of_localStep (hPP : PositiveParentExists code hcode hseed)
    (hstep : ∀ (source : (simulator code hcode hseed).State)
      (history : SourceHistory code hcode hseed source), LocalStep (rawOf hPP history)) :
    BirthAuthentication code hcode hseed := by
  intro source history
  have hext := extends_of_localStep (rawOf hPP history) (hstep source history)
  exact ⟨rawOf hPP history, gluedAncestry _ hext, ⟨gluedMaterials _ hext⟩⟩

/-! ### Locality of the two clauses that mention the whole registration -/

/-- `SelectedRootBinding` at `c` depends only on registrations strictly earlier than `c`. -/
theorem selectedRootBinding_congr
    {R R' : ∀ c : history.NonseedOccurrence, AuthRegistration history c}
    {c : history.NonseedOccurrence} {root : R5StarOutgoingSource.Dispatch.Root}
    (hagree : ∀ c', history.rank c' < history.rank c → R' c' = R c')
    (h : SelectedRootBinding R c root) : SelectedRootBinding R' c root := by
  obtain ⟨selected, terminal, role, final, lastChoice, hsel, hearly, hterm, hrs, hrt, rest⟩ := h
  have hs : history.rank selected < history.rank c := by
    rw [hsel] at hearly; exact hearly
  refine ⟨selected, terminal, role, final, lastChoice, hsel, hearly, hterm, ?_, ?_, rest⟩
  · rw [hagree selected hs]; exact hrs
  · rw [hagree terminal hterm]; exact hrt

/-- `EntryMaterial` at `c` depends only on registrations of rank `≤ rank c`. -/
noncomputable def entryMaterial_transfer {raw : RawSkeleton history}
    {ancestry ancestry' : AuthenticatedAncestry raw} {c : history.NonseedOccurrence}
    {target : Stage code}
    (hagree : ∀ c', history.rank c' ≤ history.rank c →
      ancestry'.registration c' = ancestry.registration c')
    (m : SourceMaterial.EntryMaterial ancestry c target) :
    SourceMaterial.EntryMaterial ancestry' c target where
  entry := m.entry
  sameStage := by rw [hagree m.entry m.at_or_before]; exact m.sameStage
  first := by rw [hagree m.entry m.at_or_before]; exact m.first
  at_or_before := m.at_or_before
  recipe := m.recipe
  realized index :=
    { writer := fun source hs =>
        let e := (m.realized index).writer source hs
        { occurrence := e.occurrence
          source_eq := by
            rw [hagree e.occurrence (le_trans (le_of_lt e.earlier) m.at_or_before)]
            exact e.source_eq
          earlier := e.earlier
          decoration := by
            rw [hagree c le_rfl]; exact e.decoration }
      auxiliary := fun source hs =>
        let e := (m.realized index).auxiliary source hs
        { occurrence := e.occurrence
          source_eq := by
            rw [hagree e.occurrence (le_trans (le_of_lt e.earlier) m.at_or_before)]
            exact e.source_eq
          earlier := e.earlier
          decoration := by
            rw [hagree c le_rfl]; exact e.decoration } }

#print axioms rank_injective
#print axioms selectedRootBinding_of_prior
#print axioms selectedRootBindingPrior_mono
#print axioms atLE_eq
#print axioms material_to_total
#print axioms extends_of_localStep
#print axioms coherent
#print axioms glued_data
#print axioms birthAuthentication_of_localStep
#print axioms birthAuthentication_of_extends
#print axioms selectedRootBinding_congr
#print axioms entryMaterial_transfer

end Tile.Section4.Round3.R5StarBirthChain
