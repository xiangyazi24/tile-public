/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarTrvStationOrient

/-!
# The receiving direction of a TRAVEL label is a function of its spelling

Every String label of the TRAVEL component (stations and the eleven keyed routes) has a
receiving direction:

* a station label `spellG γ` (`γ` canonical) is received on `dirG γ` (`R5TravelJ`);
* a keyed-route port label `portSpell p k π` is received on `R5OutBtermLiftJ.inDir π`;
* the route's reset start `TravelTrvR5Route.resetStart p k` is received on `ym` (the reset-tail
  head `R5TravelJ.tail0RL`).

`RecvDir L d` says that `L` is one of these labels with receiving direction `d`.
**`recvDir_functional`**: two such readings of the same String give the same direction.
Within one kind this is the injectivity of the spelling (stations: `trv_spellG_inj` with the
proved codebooks; routes: the constructor head `tagsP` and the edge index).  Across kinds it is
a spelling separation:

* every station label and every reset start ends in `]`; every non-launch port label ends in its
  key name (`…#TRV…`), every DELAY/TDM launch in its mode letter;
* the eighth character separates the north labels and launches (`n`) from the guide labels
  (`g`, `e`) and the reset starts (`r`);
* a TRAVEL launch is the station label `lo 3` of the header state (same direction `zm`), a TDN
  launch is never a TRAVEL station label (`…:kTDN.` against `…:kTRV.`), and a station reset
  start has direction `ym`.

No `sorry`, `axiom` or `native_decide`; `decide` only on literal strings and characters.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarTrvLabelDir

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Tile.Section4.U4.TravelTrvR5Control (State StateName renderStateName stateName)
open Tile.Section4.U4.TravelTrvR5Spelling (NorthPort northPortSpell northBase guidePortSpell
  resetStartSpell GuidePort paritySpell)
open Tile.Section4.U4.TravelTrvR5Key (Key keyName)
open Tile.Section4.U4.FamilySelectKeyedRouteStructural (Port)
open Tile.Section4.Round3.R5TravelJ (GLab spellG spellT baseT dirG portSpell spellRL portRL)
open Tile.Section4.Round3.R5Lift1J (LL dirF)
open Tile.Section4.Round3.R5OutBtermLiftJ (inDir)
open Tile.Section4.Round3.R5StarTrvStationOrient (EndsBr endsBr_append endsBr_br endsBr_brbr
  northPort_endsBr guidePort_endsBr reset_endsBr)

abbrev Parity := Tile.Section4.U4.DelayStructuralControl.Parity

/-! ## The eighth character -/

/-- `L` begins `c43-r1-` followed by the character `c`. -/
def Char7 (c : Char) (L : String) : Prop :=
  ∃ rest, L.toList = 'c' :: '4' :: '3' :: '-' :: 'r' :: '1' :: '-' :: c :: rest

theorem char7_eq {c c' : Char} {L : String} (h : Char7 c L) (h' : Char7 c' L) : c = c' := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨r', hr'⟩ := h'
  rw [hr] at hr'
  simp only [List.cons.injEq] at hr'
  exact hr'.2.2.2.2.2.2.2.1

theorem northPort_c7 (g : NorthPort) : Char7 'n' (northPortSpell g) := by
  cases g <;>
    (dsimp only [Char7, northPortSpell, northBase]) <;> simp []

theorem guidePort_c7 (p : Parity) (q : State) (g : GuidePort) :
    Char7 'g' (guidePortSpell p q g) ∨ Char7 'e' (guidePortSpell p q g) := by
  cases g
  · left; dsimp only [Char7, guidePortSpell]; simp []
  · right; dsimp only [Char7, guidePortSpell]; simp []
  · left; dsimp only [Char7, guidePortSpell]; simp []

theorem reset_c7 (p : Parity) (q : State) : Char7 'r' (resetStartSpell p q) := by
  dsimp only [Char7, resetStartSpell]; simp []

theorem rst_c7 (p : Parity) (k : Key) : Char7 'r' (TravelTrvR5Route.resetStart p k) := by
  dsimp only [Char7, TravelTrvR5Route.resetStart]; simp []

theorem rst_endsBr (p : Parity) (k : Key) : EndsBr (TravelTrvR5Route.resetStart p k) := by
  unfold TravelTrvR5Route.resetStart
  apply endsBr_append
  exact endsBr_br

theorem launch_c7 (p : Parity) (k : Key) : Char7 'n' (TravelTrvR5Route.nextLaunch p k) :=
  R5SpellFaithful2.trv_launch_prefix p k

/-! ## Endings -/

/-- `L` does not end in `]`. -/
def NotBr (L : String) : Prop := L.toList.getLast? ≠ some ']'

theorem notBr_append (a c : String) (hc : NotBr c) (hne : c.toList ≠ []) : NotBr (a ++ c) := by
  unfold NotBr at hc ⊢
  rw [String.toList_append, List.getLast?_append]
  cases h : c.toList.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp h) hne
  | some x => rw [h] at hc; simpa using hc

theorem keyName_notBr (k : Key) : NotBr (keyName k) ∧ (keyName k).toList ≠ [] := by
  cases k <;> exact ⟨by unfold NotBr; decide, by decide⟩

theorem keyed_notBr (k : Key) (base : String) : NotBr (TravelTrvR5Route.keyed k base) := by
  unfold TravelTrvR5Route.keyed
  exact notBr_append _ _ (keyName_notBr k).1 (keyName_notBr k).2

theorem not_endsBr_notBr {L : String} (h1 : EndsBr L) (h2 : NotBr L) : False := h2 h1

/-- Every non-launch port label is keyed by its route key. -/
theorem port_keyed (p : Parity) (k : Key) (π : Port) (hπ : π ≠ .launch) :
    ∃ base, portSpell p k π = TravelTrvR5Route.keyed k base := by
  cases π with
  | launch => exact absurd rfl hπ
  | tailEdge i => exact ⟨_, rfl⟩
  | tailFork => exact ⟨_, rfl⟩
  | resetLower f => cases f <;> exact ⟨_, rfl⟩
  | lowerEdge f i => cases f <;> exact ⟨_, rfl⟩
  | resetWestIn => exact ⟨_, rfl⟩
  | westEdge i => exact ⟨_, rfl⟩
  | resetArrive => exact ⟨_, rfl⟩
  | resetUpper => exact ⟨_, rfl⟩
  | headEdge i => exact ⟨_, rfl⟩

theorem port_notBr (p : Parity) (k : Key) (π : Port) (hπ : π ≠ .launch) :
    NotBr (portSpell p k π) := by
  obtain ⟨base, hb⟩ := port_keyed p k π hπ
  rw [hb]
  exact keyed_notBr k base

theorem modeD_notBr : NotBr "D" ∧ ("D" : String).toList ≠ [] := ⟨by unfold NotBr; decide, by decide⟩
theorem modeT_notBr : NotBr "T" ∧ ("T" : String).toList ≠ [] := ⟨by unfold NotBr; decide, by decide⟩
theorem tildeD_notBr : NotBr "~D" ∧ ("~D" : String).toList ≠ [] := ⟨by unfold NotBr; decide, by decide⟩
theorem tildeT_notBr : NotBr "~T" ∧ ("~T" : String).toList ≠ [] := ⟨by unfold NotBr; decide, by decide⟩

theorem delayLaunch_notBr (p : Parity) (μ : TravelTrvR5Key.Mode) :
    NotBr (TravelTrvR5Route.delayLaunch p μ) := by
  cases μ
  · unfold TravelTrvR5Route.delayLaunch DelayStructuralNorthSpelling.spell
    apply notBr_append
    · exact modeD_notBr.1
    · exact modeD_notBr.2
  · unfold TravelTrvR5Route.delayLaunch DelayStructuralNorthSpelling.spell
    apply notBr_append
    · exact modeT_notBr.1
    · exact modeT_notBr.2

theorem tdmLaunch_notBr (p : Parity) (μ : TravelTrvR5Key.Mode) :
    NotBr (TravelTrvR5Route.tdmLaunch p μ) := by
  cases μ
  · unfold TravelTrvR5Route.tdmLaunch TdmStructuralNorth.lo TdmStructuralNorth.localLab
      TdmStructuralNorth.baseLab TdmStructuralCore.modeSpell
    apply notBr_append
    · exact tildeD_notBr.1
    · exact tildeD_notBr.2
  · unfold TravelTrvR5Route.tdmLaunch TdmStructuralNorth.lo TdmStructuralNorth.localLab
      TdmStructuralNorth.baseLab TdmStructuralCore.modeSpell
    apply notBr_append
    · exact tildeT_notBr.1
    · exact tildeT_notBr.2

/-! ## TDN launches are not TRAVEL station labels -/

theorem stateName_trv (n : StateName) : ∃ r, renderStateName n = "TRV." ++ r := by
  rcases n with i | (_ | _) | k
  · exact ⟨"q" ++ toString i, by simp only [renderStateName]; rw [← String.append_assoc]; rfl⟩
  · exact ⟨"HD", rfl⟩
  · exact ⟨"HT", rfl⟩
  · exact ⟨"END." ++ TravelTrvR5Control.renderFinalKey k, by
      simp only [renderStateName]; rw [← String.append_assoc]; rfl⟩

/-- Two literal prefixes of the same length of one label are equal. -/
theorem pre_ne {L : String} (cs ds : List Char) (hl : cs.length = ds.length) (hne : cs ≠ ds)
    (h1 : ∃ r, L.toList = cs ++ r) (h2 : ∃ r, L.toList = ds ++ r) : False := by
  obtain ⟨r, hr⟩ := h1
  obtain ⟨r', hr'⟩ := h2
  rw [hr] at hr'
  exact hne (List.append_inj hr' hl).1

theorem tdn_pre28 (p : Parity) (n : Nat) :
    ∃ r, (TravelTrvR5Route.tdnLaunch p n).toList = "c43-r1-north[north17[base,lo".toList ++ r := by
  dsimp only [TravelTrvR5Route.tdnLaunch]; simp []

theorem tdn_pre (p : Parity) (n : Nat) :
    ∃ (c : Char) (r : List Char), (TravelTrvR5Route.tdnLaunch p n).toList =
      "c43-r1-north[north17[base,lo[".toList ++ c :: ',' :: c :: ':' :: 'k' :: 'T' :: 'D' :: r := by
  cases p
  · refine ⟨'e', ?_⟩
    dsimp only [TravelTrvR5Route.tdnLaunch, paritySpell]; simp []
  · refine ⟨'o', ?_⟩
    dsimp only [TravelTrvR5Route.tdnLaunch, paritySpell]; simp []

theorem lo_pre (p : Parity) (s : State) (m : Nat) :
    ∃ (c : Char) (r : List Char), (northPortSpell (.lo p s m)).toList =
      "c43-r1-north[north17[base,lo[".toList ++ c :: ',' :: c :: ':' :: 'k' :: 'T' :: 'R' :: r := by
  obtain ⟨r, hr⟩ := stateName_trv (stateName s)
  cases p
  · refine ⟨'e', ?_⟩
    dsimp only [northPortSpell, northBase, TravelTrvR5Spelling.sourceStateName,
      TravelTrvR5Control.sourceStateName, paritySpell]
    rw [hr]; simp []
  · refine ⟨'o', ?_⟩
    dsimp only [northPortSpell, northBase, TravelTrvR5Spelling.sourceStateName,
      TravelTrvR5Control.sourceStateName, paritySpell]
    rw [hr]; simp []

theorem north_ne_tdn (g : NorthPort) (p : Parity) (n : Nat) :
    northPortSpell g ≠ TravelTrvR5Route.tdnLaunch p n := by
  intro h
  cases g with
  | lo q s m =>
    obtain ⟨c, r, hr⟩ := lo_pre q s m
    obtain ⟨c', r', hr'⟩ := tdn_pre p n
    rw [← h, hr] at hr'
    have := (List.append_inj hr' rfl).2
    simp only [List.cons.injEq] at this
    exact absurd this.2.2.2.2.2.2.1 (by decide)
  | ln q s e =>
    exact pre_ne (L := TravelTrvR5Route.tdnLaunch p n) ("c43-r1-north[north17[base,ln".toList)
      ("c43-r1-north[north17[base,lo".toList) (by decide) (by decide)
      (by rw [← h]; dsimp only [northPortSpell, northBase]; simp []) (tdn_pre28 p n)
  | bi q s =>
    exact pre_ne (L := TravelTrvR5Route.tdnLaunch p n) ("c43-r1-north[north17[base,bi".toList)
      ("c43-r1-north[north17[base,lo".toList) (by decide) (by decide)
      (by rw [← h]; dsimp only [northPortSpell, northBase]; simp []) (tdn_pre28 p n)
  | cp q s =>
    exact pre_ne (L := TravelTrvR5Route.tdnLaunch p n) ("c43-r1-north[north17[base,cp".toList)
      ("c43-r1-north[north17[base,lo".toList) (by decide) (by decide)
      (by rw [← h]; dsimp only [northPortSpell, northBase]; simp []) (tdn_pre28 p n)
  | branch q s b =>
    exact pre_ne (L := TravelTrvR5Route.tdnLaunch p n) ("c43-r1-north[north17[base,br".toList)
      ("c43-r1-north[north17[base,lo".toList) (by decide) (by decide)
      (by rw [← h]; dsimp only [northPortSpell, northBase]; simp []) (tdn_pre28 p n)
  | q q s b =>
    exact pre_ne (L := TravelTrvR5Route.tdnLaunch p n) ("c43-r1-north[north17[base,q[".toList)
      ("c43-r1-north[north17[base,lo".toList) (by decide) (by decide)
      (by rw [← h]; dsimp only [northPortSpell, northBase]; simp []) (tdn_pre28 p n)
  | d q s b =>
    exact pre_ne (L := TravelTrvR5Route.tdnLaunch p n) ("c43-r1-north[north17[base,d[".toList)
      ("c43-r1-north[north17[base,lo".toList) (by decide) (by decide)
      (by rw [← h]; dsimp only [northPortSpell, northBase]; simp []) (tdn_pre28 p n)
  | sa q s b =>
    exact pre_ne (L := TravelTrvR5Route.tdnLaunch p n) ("c43-r1-north[north17[base,sa".toList)
      ("c43-r1-north[north17[base,lo".toList) (by decide) (by decide)
      (by rw [← h]; dsimp only [northPortSpell, northBase]; simp []) (tdn_pre28 p n)
  | store tr e =>
    exact pre_ne (L := TravelTrvR5Route.tdnLaunch p n) ("c43-r1-north[north17[base,st".toList)
      ("c43-r1-north[north17[base,lo".toList) (by decide) (by decide)
      (by rw [← h]; dsimp only [northPortSpell, northBase]; simp []) (tdn_pre28 p n)
  | northPath tr e =>
    exact pre_ne (L := TravelTrvR5Route.tdnLaunch p n) ("c43-r1-north[north17[base,np".toList)
      ("c43-r1-north[north17[base,lo".toList) (by decide) (by decide)
      (by rw [← h]; dsimp only [northPortSpell, northBase]; simp []) (tdn_pre28 p n)
  | evenJog tr e =>
    exact pre_ne (L := TravelTrvR5Route.tdnLaunch p n) ("c43-r1-north[north17[base,ev".toList)
      ("c43-r1-north[north17[base,lo".toList) (by decide) (by decide)
      (by rw [← h]; dsimp only [northPortSpell, northBase]; simp []) (tdn_pre28 p n)
  | evenDrop tr e =>
    exact pre_ne (L := TravelTrvR5Route.tdnLaunch p n) ("c43-r1-north[north17[base,ev".toList)
      ("c43-r1-north[north17[base,lo".toList) (by decide) (by decide)
      (by rw [← h]; dsimp only [northPortSpell, northBase]; simp []) (tdn_pre28 p n)
  | oddRepair tr e =>
    exact pre_ne (L := TravelTrvR5Route.tdnLaunch p n) ("c43-r1-north[north17[base,od".toList)
      ("c43-r1-north[north17[base,lo".toList) (by decide) (by decide)
      (by rw [← h]; dsimp only [northPortSpell, northBase]; simp []) (tdn_pre28 p n)
  | returnPath tr e =>
    exact pre_ne (L := TravelTrvR5Route.tdnLaunch p n) ("c43-r1-north[north17[base,re".toList)
      ("c43-r1-north[north17[base,lo".toList) (by decide) (by decide)
      (by rw [← h]; dsimp only [northPortSpell, northBase]; simp []) (tdn_pre28 p n)
  | bridge tr k o =>
    exact pre_ne (L := TravelTrvR5Route.tdnLaunch p n) ("c43-r1-north[north17[bridge,".toList)
      ("c43-r1-north[north17[base,lo".toList) (by decide) (by decide)
      (by rw [← h]; dsimp only [northPortSpell, northBase]; simp []) (tdn_pre28 p n)

/-! ## Station labels -/

/-- The three spelling classes of a canonical station label. -/
theorem station_class (γ : GLab) (hγ : R5SpellFaithful2.CanonT γ = true) :
    (∃ g, spellG γ = northPortSpell g) ∨
    (∃ p x g, spellG γ = guidePortSpell p x g) ∨
    (dirG γ = ym ∧ ∃ p x, spellG γ = resetStartSpell p x) := by
  rcases γ with ⟨p, x, l⟩ | ⟨p, s, b, l⟩
  · cases l with
    | lo nxt n => exact Or.inl ⟨.lo p x n, rfl⟩
    | ln e => exact Or.inl ⟨.ln p x e, rfl⟩
    | bi => exact Or.inl ⟨.bi p x, rfl⟩
    | cp => exact Or.inl ⟨.cp p x, rfl⟩
    | branch b' => exact Or.inl ⟨.branch p x b', rfl⟩
    | q b' => exact Or.inl ⟨.q p x b', rfl⟩
    | d b' => exact Or.inl ⟨.d p x b', rfl⟩
    | sa b' => exact Or.inl ⟨.sa p x b', rfl⟩
    | guide g => exact Or.inr (Or.inl ⟨p, x, baseT.guidePortT g, rfl⟩)
    | reset => exact Or.inr (Or.inr ⟨rfl, p, x, rfl⟩)
    | _ => exact absurd hγ (by simp [R5SpellFaithful2.CanonT, R5Lift1J.isCur])
  · cases l with
    | store e => exact Or.inl ⟨.store (TravelTrvR5Spelling.transitionOf p s b) (baseT.storeEdgeT e), rfl⟩
    | northPath n => exact Or.inl ⟨.northPath (TravelTrvR5Spelling.transitionOf p s b) n, rfl⟩
    | evenJog e => exact Or.inl ⟨.evenJog (TravelTrvR5Spelling.transitionOf p s b) e, rfl⟩
    | evenDrop e => exact Or.inl ⟨.evenDrop (TravelTrvR5Spelling.transitionOf p s b) e, rfl⟩
    | oddRepair n => exact Or.inl ⟨.oddRepair (TravelTrvR5Spelling.transitionOf p s b) n, rfl⟩
    | returnPath n => exact Or.inl ⟨.returnPath (TravelTrvR5Spelling.transitionOf p s b) n, rfl⟩
    | bridge k o => exact Or.inl ⟨.bridge (TravelTrvR5Spelling.transitionOf p s b) k o, rfl⟩
    | _ => exact absurd hγ (by simp [R5SpellFaithful2.CanonT, R5SpellFaithful2.privBase])

theorem station_endsBr (γ : GLab) (hγ : R5SpellFaithful2.CanonT γ = true) : EndsBr (spellG γ) := by
  rcases station_class γ hγ with ⟨g, hg⟩ | ⟨p, x, g, hg⟩ | ⟨-, p, x, hg⟩ <;> rw [hg]
  · exact northPort_endsBr g
  · exact guidePort_endsBr p x g
  · exact reset_endsBr p x

/-! ## Ports: the constructor head and the edge index across keys -/

theorem codeP_eq' {p p' : Parity} {k k' : Key} {a b : Port}
    (h : (portSpell p k a).toList = (portSpell p' k' b).toList) :
    R5SpellFaithful2.codeP a = R5SpellFaithful2.codeP b := by
  obtain ⟨r, hr⟩ := R5SpellFaithful2.portSpell_tag p k a
  obtain ⟨r', hr'⟩ := R5SpellFaithful2.portSpell_tag p' k' b
  exact R5SpellFaithful2.sep_of_pairwise R5SpellFaithful2.tagsP_pairwise
    (R5SpellFaithful2.codeP_lt a) (R5SpellFaithful2.codeP_lt b) (hr ▸ hr' ▸ h)

/-- **Equal port spellings have equal receiving directions** (any parities and keys). -/
theorem port_dir {p p' : Parity} {k k' : Key} {a b : Port}
    (h : portSpell p k a = portSpell p' k' b) : inDir a = inDir b := by
  have h' := congrArg String.toList h
  have hc := codeP_eq' h'
  rcases a with i | _ | f | ⟨f, i⟩ | _ | i | _ | _ | i | _ <;>
  rcases b with i' | _ | f' | ⟨f', i'⟩ | _ | i' | _ | _ | i' | _ <;>
  first
    | rfl
    | (dsimp only [R5SpellFaithful2.codeP] at hc; omega)
    | ((try cases f) <;> (try cases f') <;>
       (dsimp only [portSpell, Function.comp, portRL, spellRL,
         TravelTrvR5Route.tailEdge, TravelTrvR5Route.lowerEdge, TravelTrvR5Route.headEdge,
         TravelTrvR5Route.routeLabel, TravelTrvR5Route.keyed,
         R5SpellFaithful.intercalate3, R5SpellFaithful.intercalate4] at h') <;>
       simp (disch := decide) at h' <;>
       first
       | rfl
       | (obtain ⟨-, hi, -⟩ := h'; rw [show i = i' from Fin.ext hi])
       | (obtain ⟨-, hi⟩ := h'; rw [show i = i' from Fin.ext hi])
       | (rw [show i = i' from Fin.ext h'.2.1])
       | (rw [show i = i' from Fin.ext h'.1]))

/-! ## The receiving direction relation -/

/-- `L` is a TRAVEL label received on `d`. -/
def RecvDir (L : String) (d : Direction 3) : Prop :=
  (∃ γ, R5SpellFaithful2.CanonT γ = true ∧ spellG γ = L ∧ dirG γ = d) ∨
  (∃ (p : Parity) (k : Key) (π : Port), portSpell p k π = L ∧ inDir π = d) ∨
  (∃ (p : Parity) (k : Key), TravelTrvR5Route.resetStart p k = L ∧ d = ym)

theorem EndsBr.elim_notBr {L : String} (h1 : EndsBr L) (h2 : NotBr L) : False := h2 h1

/-- A TRAVEL launch read as a station label is the header LU label, received on `zm`. -/
theorem trv_launch_dir (γ : GLab) (hγ : R5SpellFaithful2.CanonT γ = true) (p : Parity)
    (μ : TravelTrvR5Key.Mode)
    (h : spellG γ = TravelTrvR5Route.trvLaunch p.flip μ) : dirG γ = inDir .launch := by
  have hγ0 : spellG γ = spellG (.rdr p.flip (TravelTrvR5Control.initial μ) (.lo false 3)) := h
  rw [R5SpellFaithful2.trv_spellG_inj R5StarFStationCodebook.trvName
    R5StarFStationCodebook.trvFinal _ _ hγ rfl hγ0]
  rfl

/-- A station label against a port label. -/
theorem station_port (γ : GLab) (hγ : R5SpellFaithful2.CanonT γ = true) (p : Parity) (k : Key)
    (π : Port) (h : spellG γ = portSpell p k π) : dirG γ = inDir π := by
  by_cases hπ : π = .launch
  · subst hπ
    rcases station_class γ hγ with ⟨g, hg⟩ | ⟨p', x, g, hg⟩ | ⟨-, p', x, hg⟩
    · -- a north label against a launch
      have hs := station_endsBr γ hγ
      cases k with
      | contD => exact trv_launch_dir γ hγ p .D h
      | contT => exact trv_launch_dir γ hγ p .T h
      | nextD => exact trv_launch_dir γ hγ p .D h
      | nextT => exact trv_launch_dir γ hγ p .T h
      | delayD => rw [h] at hs; exact (not_endsBr_notBr hs (delayLaunch_notBr p.flip .D)).elim
      | delayT => rw [h] at hs; exact (not_endsBr_notBr hs (delayLaunch_notBr p.flip .T)).elim
      | tdmD => rw [h] at hs; exact (not_endsBr_notBr hs (tdmLaunch_notBr p.flip .D)).elim
      | tdmT => rw [h] at hs; exact (not_endsBr_notBr hs (tdmLaunch_notBr p.flip .T)).elim
      | tdn0 => exact (north_ne_tdn g p.flip 1 (hg.symm.trans h)).elim
      | tdn1 => exact (north_ne_tdn g p.flip 4 (hg.symm.trans h)).elim
      | tdn3 => exact (north_ne_tdn g p.flip 10 (hg.symm.trans h)).elim
    · exfalso
      have H := launch_c7 p k
      rw [← show portSpell p k .launch = TravelTrvR5Route.nextLaunch p k from rfl, ← h, hg] at H
      rcases guidePort_c7 p' x g with H' | H' <;> exact absurd (char7_eq H' H) (by decide)
    · exfalso
      have H := launch_c7 p k
      rw [← show portSpell p k .launch = TravelTrvR5Route.nextLaunch p k from rfl, ← h, hg] at H
      exact absurd (char7_eq (reset_c7 p' x) H) (by decide)
  · exfalso
    exact not_endsBr_notBr (station_endsBr γ hγ) (h ▸ port_notBr p k π hπ)

/-- A station label against a reset start. -/
theorem station_rst (γ : GLab) (hγ : R5SpellFaithful2.CanonT γ = true) (p : Parity) (k : Key)
    (h : spellG γ = TravelTrvR5Route.resetStart p k) : dirG γ = ym := by
  have H := rst_c7 p k
  rw [← h] at H
  rcases station_class γ hγ with ⟨g, hg⟩ | ⟨p', x, g, hg⟩ | ⟨hd, -⟩
  · rw [hg] at H; exact absurd (char7_eq (northPort_c7 g) H) (by decide)
  · rw [hg] at H
    rcases guidePort_c7 p' x g with H' | H' <;> exact absurd (char7_eq H' H) (by decide)
  · exact hd

/-- A port label against a reset start. -/
theorem port_rst (p : Parity) (k : Key) (π : Port) (p' : Parity) (k' : Key)
    (h : portSpell p k π = TravelTrvR5Route.resetStart p' k') : False := by
  by_cases hπ : π = .launch
  · subst hπ
    have H := launch_c7 p k
    rw [← show portSpell p k .launch = TravelTrvR5Route.nextLaunch p k from rfl, h] at H
    exact absurd (char7_eq (rst_c7 p' k') H) (by decide)
  · exact not_endsBr_notBr (h ▸ rst_endsBr p' k') (port_notBr p k π hπ)

/-- **The receiving direction of a TRAVEL label is a function of its spelling.** -/
theorem recvDir_functional {L : String} {d d' : Direction 3} (h : RecvDir L d)
    (h' : RecvDir L d') : d = d' := by
  rcases h with ⟨γ, hγ, rfl, rfl⟩ | ⟨p, k, π, rfl, rfl⟩ | ⟨p, k, rfl, rfl⟩ <;>
  rcases h' with ⟨γ', hγ', he, rfl⟩ | ⟨p', k', π', he, rfl⟩ | ⟨p', k', he, rfl⟩
  · rw [R5SpellFaithful2.trv_spellG_inj R5StarFStationCodebook.trvName
      R5StarFStationCodebook.trvFinal _ _ hγ hγ' he.symm]
  · exact station_port γ hγ p' k' π' he.symm
  · exact station_rst γ hγ p' k' he.symm
  · exact (station_port γ' hγ' p k π he).symm
  · exact port_dir he.symm
  · exact (port_rst p k π p' k' he.symm).elim
  · exact (station_rst γ' hγ' p k he).symm
  · exact (port_rst p' k' π' p k he).elim
  · rfl

end Tile.Section4.Round3.R5StarTrvLabelDir

#print axioms Tile.Section4.Round3.R5StarTrvLabelDir.recvDir_functional
#print axioms Tile.Section4.Round3.R5StarTrvLabelDir.port_dir
#print axioms Tile.Section4.Round3.R5StarTrvLabelDir.north_ne_tdn
