/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Travel.TrvLabelDir

/-!
# Every bond inside the TRAVEL component is directed

The tiles of the installed frame-zero TRAVEL family `Tile.Construction.Travel.TrvFamily.trvFamily`
are of three kinds (`mem_trv_cases`):

* station entries `strTile p s b en` (input `en.ind`);
* keyed-route roles `roleTile p k r = relabel (portSpell p k) (sourceFaces r)` (input
  `inR r = inDir (inPort r)`);
* the reset-tail heads `tail0Tile p k` (input `ym`).

Each kind is `Oriented RecvDir` (`station_oriented`, `role_oriented`, `tail0_oriented`): its input
face carries a label received there, and every other labelled face `e` carries a label received
on `e.opposite`.  Since the receiving direction is a function of the spelling
(`Tile.Construction.Travel.TrvLabelDir.recvDir_functional`), **every bond between two TRAVEL tiles,
in any frames, is on the input face of one of them** (`framed_pair`), and the frames agree.

Every role and head tile is installed (`roleTile_mem`, `tail0Tile_mem`); the role coverage of the
fixed reference pieces is one kernel check (`roles_cover`).

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Travel.TrvControl (State written)
open Tile.Construction.Travel.TrvKey (Key keyName)
open Tile.Construction.Family.SelectKeyedRoute (Port Role sourceFaces Phase)
open Tile.Construction.Travel.J (GLab spellG dirG portSpell spellRL portRL tail0RL entsT tag
  outRouteRL trvRoute routePiece_eq_trvRoute stationPiece_eqT entsT_map recv_in allShapesT
  inFace_some)
open Tile.Construction.Passes.Lift.Lift1J (Ent relabel relabelMove relabel_relabel inLab)
open Tile.Construction.Passes.Out.BtermLiftJ (inDir recvR RT tileOf toMove bodyM tailPiece segPiece
  headPiece segsM sh)
open Tile.Construction.Travel.TrvStationOrient (strTile strTile_eq face_out face_canon EndsBr
  endsBr_append rot rot_symm_opposite)
open Tile.Construction.Travel.TrvLabelDir (RecvDir recvDir_functional NotBr)

abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity

/-! ## Oriented tiles and directed bonds -/

/-- The input face carries a label received there; every other labelled face `e` carries a
label received on `e.opposite`. -/
def Oriented (T : PhysicalTile 3 String) (i : Direction 3) : Prop :=
  (∀ L, T i = some L → RecvDir L i) ∧ ∀ e L, T e = some L → e ≠ i → RecvDir L e.opposite

/-! ## Stations -/

theorem station_oriented (p : Parity) (s : State) (b : Bool) (en : Ent)
    (hen : en ∈ entsT p b (written s b)) : Oriented (strTile p s b en) en.ind := by
  constructor
  · intro L h
    rw [strTile_eq] at h
    obtain ⟨γ, hγ, rfl⟩ := Option.map_eq_some_iff.mp h
    have hin := inFace_some ((allShapesT p b (written s b)).ent en hen).1
    have hγ' : γ = tag p s b (inLab en) := by
      simp only [relabel, hin, Option.map_some, Option.some.injEq] at hγ
      exact hγ.symm
    subst hγ'
    exact Or.inl ⟨_, face_canon p s b en hen en.ind _ (by simp only [relabel, hin,
      Option.map_some]), rfl, (recv_in p s b (allShapesT p b (written s b)) en hen).2⟩
  · intro e L h he
    rw [strTile_eq] at h
    obtain ⟨γ, hγ, rfl⟩ := Option.map_eq_some_iff.mp h
    have ho := face_out p s b en hen e γ hγ he
    refine Or.inl ⟨γ, face_canon p s b en hen e γ hγ, rfl, ?_⟩
    rw [ho, Direction.opposite_opposite]

/-! ## Keyed-route roles -/

/-- The port a role receives. -/
def inPort : Role → Port
  | .tailRest i => .tailEdge i
  | .tailFork => .tailFork
  | .lower ph i => if h : i.val = 0 then .resetLower ph else .lowerEdge ph ⟨i.val - 1, by omega⟩
  | .west i => if h : i.val = 0 then .resetWestIn else .westEdge ⟨i.val - 1, by omega⟩
  | .middleFork => .resetArrive
  | .head i => if h : i.val = 0 then .resetUpper else .headEdge ⟨i.val - 1, by omega⟩

/-- The input face of a role. -/
def inR (r : Role) : Direction 3 := inDir (inPort r)

theorem recvR_inPort (π : Port) (r : Role) (h : recvR π = .role r) : π = inPort r := by
  cases π with
  | tailEdge i => simp only [recvR, RT.role.injEq] at h; subst h; rfl
  | tailFork => simp only [recvR, RT.role.injEq] at h; subst h; rfl
  | resetLower ph => simp only [recvR, RT.role.injEq] at h; subst h; rfl
  | lowerEdge ph i =>
    simp only [recvR, RT.role.injEq] at h; subst h
    simp only [inPort, Fin.val_succ, Nat.add_one_ne_zero, dite_false]
    rfl
  | resetWestIn => simp only [recvR, RT.role.injEq] at h; subst h; rfl
  | westEdge i =>
    simp only [recvR, RT.role.injEq] at h; subst h
    simp only [inPort, Fin.val_succ, Nat.add_one_ne_zero, dite_false]
    rfl
  | resetArrive => simp only [recvR, RT.role.injEq] at h; subst h; rfl
  | resetUpper => simp only [recvR, RT.role.injEq] at h; subst h; rfl
  | headEdge i =>
    simp only [recvR, RT.role.injEq] at h; subst h
    simp only [inPort, Fin.val_succ, Nat.add_one_ne_zero, dite_false]
    rfl
  | launch => simp [recvR] at h

theorem recvR_of_inPort (r : Role) : recvR (inPort r) = .role r := by
  cases r with
  | tailRest i => rfl
  | tailFork => rfl
  | lower ph i =>
    by_cases h : i.val = 0
    · simp only [inPort, h, dite_true, recvR]
      congr 2; exact (Fin.ext h).symm
    · simp only [inPort, h, dite_false, recvR]
      congr 2; ext; simp only [Fin.val_succ]; omega
  | west i =>
    by_cases h : i.val = 0
    · simp only [inPort, h, dite_true, recvR]
      congr 2; exact (Fin.ext h).symm
    · simp only [inPort, h, dite_false, recvR]
      congr 2; ext; simp only [Fin.val_succ]; omega
  | middleFork => rfl
  | head i =>
    by_cases h : i.val = 0
    · simp only [inPort, h, dite_true, recvR]
      congr 2; exact (Fin.ext h).symm
    · simp only [inPort, h, dite_false, recvR]
      congr 2; ext; simp only [Fin.val_succ]; omega

/-- The String tile of a keyed-route role. -/
def roleTile (p : Parity) (k : Key) (r : Role) : PhysicalTile 3 String :=
  relabel (portSpell p k) (sourceFaces r)

theorem role_in (p : Parity) (k : Key) (r : Role) :
    roleTile p k r (inR r) = some (portSpell p k (inPort r)) := by
  have h := Tile.Construction.Passes.Out.BtermLiftJ.recv_face (inPort r)
  rw [recvR_of_inPort] at h
  simp only [roleTile, relabel, inR]
  change (sourceFaces r (inDir (inPort r))).map (portSpell p k) = _
  rw [show sourceFaces r (inDir (inPort r)) = some (inPort r) from h]
  rfl

theorem role_oriented (p : Parity) (k : Key) (r : Role) : Oriented (roleTile p k r) (inR r) := by
  constructor
  · intro L h
    rw [role_in] at h
    cases h
    exact Or.inr (Or.inl ⟨p, k, inPort r, rfl, rfl⟩)
  · intro e L h he
    simp only [roleTile, relabel] at h
    obtain ⟨π, hπ, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases Tile.Construction.Passes.Out.BtermLiftJ.face_spec (.role r) e π hπ with ⟨hr, hd⟩ | hd
    · exact absurd (by rw [hd, recvR_inPort π r hr.symm]; rfl) he
    · refine Or.inr (Or.inl ⟨p, k, π, rfl, ?_⟩)
      rw [hd, Direction.opposite_opposite]

/-! ## Reset-tail heads -/

/-- The String reset-tail head of a keyed route. -/
def tail0Tile (p : Parity) (k : Key) : PhysicalTile 3 String := relabel (spellRL p k) tail0RL

theorem tail0_ym (p : Parity) (k : Key) :
    tail0Tile p k ym = some (Tile.Construction.Travel.TrvRoute.resetStart p k) := rfl

theorem tail0_oriented (p : Parity) (k : Key) : Oriented (tail0Tile p k) ym := by
  constructor
  · intro L h
    rw [tail0_ym] at h
    cases h
    exact Or.inr (Or.inr ⟨p, k, rfl, rfl⟩)
  · intro e L h he
    simp only [tail0Tile, relabel, tail0RL] at h
    split_ifs at h with h1 h2
    · exact absurd h1 he
    · subst h2
      cases h
      refine Or.inr (Or.inl ⟨p, k, .tailEdge 0, rfl, rfl⟩)
    · cases h

/-! ## Frames: the frame suffix is recovered from every TRAVEL label -/

/-- `x` ends in `]`, or its second-to-last character is not `F`. -/
def FrameSafe (x : String) : Prop := EndsBr x ∨ x.toList.reverse[1]? ≠ some 'F'

theorem fs_append (a c : String) (hc : c.toList.reverse[1]? ≠ some 'F')
    (hl : 2 ≤ c.toList.length) : FrameSafe (a ++ c) := by
  right
  rw [String.toList_append, List.reverse_append,
    List.getElem?_append_left (by rw [List.length_reverse]; omega)]
  exact hc

theorem keyName_fs (k : Key) :
    (keyName k).toList.reverse[1]? ≠ some 'F' ∧ 2 ≤ (keyName k).toList.length := by
  cases k <;> exact ⟨by decide, by decide⟩

theorem keyed_fs (k : Key) (base : String) : FrameSafe
    (Tile.Construction.Travel.TrvRoute.keyed k base) := by
  unfold Tile.Construction.Travel.TrvRoute.keyed
  exact fs_append _ _ (keyName_fs k).1 (keyName_fs k).2

theorem tilde_fs (m : String) (hm : m = "~D" ∨ m = "~T") :
    m.toList.reverse[1]? ≠ some 'F' ∧ 2 ≤ m.toList.length := by
  rcases hm with rfl | rfl <;> exact ⟨by decide, by decide⟩

theorem launch_fs (p : Parity) (k : Key) : FrameSafe
    (Tile.Construction.Travel.TrvRoute.nextLaunch p k) := by
  cases k
  case contD | nextD => exact Or.inl (Tile.Construction.Travel.TrvStationOrient.northPort_endsBr _)
  case contT | nextT => exact Or.inl (Tile.Construction.Travel.TrvStationOrient.northPort_endsBr _)
  case delayD =>
    show FrameSafe (Tile.Construction.Passes.Delay.NorthSpelling.portSpell _ ++ "~" ++ "D")
    rw [String.append_assoc]
    exact fs_append _ _ (tilde_fs "~D" (Or.inl (by decide))).1
        (tilde_fs "~D" (Or.inl (by decide))).2
  case delayT =>
    show FrameSafe (Tile.Construction.Passes.Delay.NorthSpelling.portSpell _ ++ "~" ++ "T")
    rw [String.append_assoc]
    exact fs_append _ _ (tilde_fs "~T" (Or.inr (by decide))).1
        (tilde_fs "~T" (Or.inr (by decide))).2
  case tdmD =>
    show FrameSafe (_ ++ (if false = true then "~T" else "~D"))
    exact fs_append _ _ (by decide) (by decide)
  case tdmT =>
    show FrameSafe (_ ++ (if true = true then "~T" else "~D"))
    exact fs_append _ _ (by decide) (by decide)
  all_goals
    left
    unfold Tile.Construction.Travel.TrvRoute.nextLaunch Tile.Construction.Travel.TrvRoute.tdnLaunch
    apply endsBr_append
    unfold EndsBr; decide

theorem recvDir_fs {L : String} {d : Direction 3} (h : RecvDir L d) : FrameSafe L := by
  rcases h with ⟨γ, hγ, rfl, -⟩ | ⟨p, k, π, rfl, -⟩ | ⟨p, k, rfl, -⟩
  · exact Or.inl (Tile.Construction.Travel.TrvLabelDir.station_endsBr γ hγ)
  · by_cases hπ : π = .launch
    · subst hπ; exact launch_fs p k
    · obtain ⟨base, hb⟩ := Tile.Construction.Travel.TrvLabelDir.port_keyed p k π hπ
      rw [hb]; exact keyed_fs k base
  · exact Or.inl (Tile.Construction.Travel.TrvLabelDir.rst_endsBr p k)

theorem oriented_fs {T : PhysicalTile 3 String} {i : Direction 3} (hT : Oriented T i)
    (d : Direction 3) (a : String) (h : T d = some a) : FrameSafe a := by
  by_cases hd : d = i
  · subst hd; exact recvDir_fs (hT.1 a h)
  · exact recvDir_fs (hT.2 d a h hd)

theorem suffix_facts (j : Fin 4) (hj : j.val ≠ 0) :
    (Tile.Construction.Frames.Frozen.suffix j).toList.getLast? =
        some (Tile.Construction.Travel.TrvStationOrient.lastChar j) ∧
    (Tile.Construction.Frames.Frozen.suffix j).toList.reverse[1]? = some 'F' ∧
    2 ≤ (Tile.Construction.Frames.Frozen.suffix j).toList.length := by
  fin_cases j
  · exact absurd rfl hj
  all_goals exact ⟨by decide, by decide, by decide⟩

theorem lastChar_ne (j : Fin 4) (hj : j.val ≠ 0) :
    Tile.Construction.Travel.TrvStationOrient.lastChar j ≠ ']' := by
  fin_cases j
  · exact absurd rfl hj
  all_goals decide

theorem label_last_ne0 (j : Fin 4) (hj : j.val ≠ 0) (a : String) :
    (Tile.Construction.Frames.Frozen.label j a).toList.getLast? =
        some (Tile.Construction.Travel.TrvStationOrient.lastChar j) := by
  unfold Tile.Construction.Frames.Frozen.label
  rw [String.toList_append, List.getLast?_append, (suffix_facts j hj).1]
  rfl

theorem label_second_ne0 (j : Fin 4) (hj : j.val ≠ 0) (a : String) :
    (Tile.Construction.Frames.Frozen.label j a).toList.reverse[1]? = some 'F' := by
  unfold Tile.Construction.Frames.Frozen.label
  rw [String.toList_append, List.reverse_append,
    List.getElem?_append_left (by rw [List.length_reverse]; have := (suffix_facts j hj).2.2; omega)]
  exact (suffix_facts j hj).2.1

theorem not_fs_label (j : Fin 4) (hj : j.val ≠ 0) (a : String) :
    ¬ FrameSafe (Tile.Construction.Frames.Frozen.label j a) := by
  rintro (h | h)
  · unfold EndsBr at h
    rw [label_last_ne0 j hj a] at h
    exact lastChar_ne j hj (Option.some.inj h)
  · exact h (label_second_ne0 j hj a)

theorem label_zero_eq (j : Fin 4) (hj : j.val = 0) (a : String) :
    Tile.Construction.Frames.Frozen.label j a = a := by
  have : j = 0 := Fin.ext hj
  subst this
  exact Tile.Construction.Frames.Frozen.label_zero a

/-- A framed label whose base is frame-safe determines its frame and its base. -/
theorem frame_eq {a c : String} {j j' : Fin 4} (ha : FrameSafe a) (hc : FrameSafe c)
    (h : Tile.Construction.Frames.Frozen.label j a = Tile.Construction.Frames.Frozen.label j' c) :
        j = j' ∧ a = c := by
  have hjj : j = j' := by
    by_cases hj : j.val = 0 <;> by_cases hj' : j'.val = 0
    · exact Fin.ext (hj.trans hj'.symm)
    · rw [label_zero_eq j hj] at h
      exact absurd (h ▸ ha) (not_fs_label j' hj' c)
    · rw [label_zero_eq j' hj'] at h
      exact absurd (h ▸ hc) (not_fs_label j hj a)
    · have h1 := label_last_ne0 j hj a
      rw [h, label_last_ne0 j' hj' c] at h1
      have h2 := Option.some.inj h1
      revert h2 hj hj'
      fin_cases j <;> fin_cases j' <;> decide
  subst hjj
  exact ⟨rfl, Tile.Construction.Frames.Frozen.label_injective j h⟩

/-! ## The TRAVEL component: membership and the three kinds -/

/-- The fixed reference pieces of the keyed return. -/
def pieces : List (Tile.Construction.Passes.Out.BtermLiftJ.Pt × RT) :=
  tailPiece ++ segPiece .first ++ segPiece .middle ++ headPiece

/-- Every entry of the fixed reference pieces is a role (one kernel check). -/
theorem pieces_roles_check :
    (pieces.all fun y => match y.2 with | .role _ => true | _ => false) = true := by
  decide +kernel

theorem pieces_role (y : Tile.Construction.Passes.Out.BtermLiftJ.Pt × RT) (hy : y ∈ pieces) : ∃ r,
    y.2 = .role r := by
  have := List.all_eq_true.mp pieces_roles_check y hy
  rcases hr : y.2 with r | _ | _
  · exact ⟨r, rfl⟩
  all_goals (rw [hr] at this; cases this)

theorem segsM_mem (m : ℕ) (x : PhysicalMove 3 Port) (hx : x ∈ segsM m) :
    ∃ y ∈ segPiece .middle, ∃ s, x = toMove s y := by
  induction m with
  | zero => simp [segsM] at hx
  | succ m ih =>
    simp only [segsM, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩ | hx
    · exact ⟨y, hy, _, rfl⟩
    · exact ih hx

theorem bodyM_role (m : ℕ) (x : PhysicalMove 3 Port) (hx : x ∈ bodyM m) :
    ∃ r, x.2 = sourceFaces r := by
  have key : ∀ y ∈ pieces, ∀ s, ∃ r, (toMove s y).2 = sourceFaces r := by
    intro y hy s
    obtain ⟨r, hr⟩ := pieces_role y hy
    exact ⟨r, by simp only [toMove, hr, tileOf]⟩
  simp only [bodyM, List.mem_append, List.mem_map] at hx
  rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | hx | ⟨y, hy, rfl⟩
  · exact key y (by simp [pieces, hy]) _
  · exact key y (by simp [pieces, hy]) _
  · obtain ⟨y, hy, s, rfl⟩ := segsM_mem m x hx
    exact key y (by simp [pieces, hy]) s
  · exact key y (by simp [pieces, hy]) _

theorem roleTile_eq (p : Parity) (k : Key) (r : Role) :
    relabel (spellRL p k) (relabel portRL (sourceFaces r)) = roleTile p k r := by
  rw [relabel_relabel]
  rfl

/-- Every tile of a TRAVEL keyed route piece is a reset-tail head or a role tile. -/
theorem route_mem_cases (p : Parity) (k : Key) (n0 : Fin 5) (q : Position 3)
    (t : PhysicalTile 3 String) (h : (q, t) ∈ Tile.Construction.Travel.TrvRoute.routePiece p k n0) :
    (∃ r, t = roleTile p k r) ∨ t = tail0Tile p k := by
  rw [routePiece_eq_trvRoute] at h
  obtain ⟨y, hy, hxy⟩ := List.mem_map.mp h
  have ht : t = relabel (spellRL p k) y.2 := (congrArg Prod.snd hxy).symm
  rcases List.mem_cons.mp hy with rfl | hy
  · exact Or.inr ht
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨r, hr⟩ := bodyM_role _ z hz
    left
    refine ⟨r, ?_⟩
    rw [ht]
    simp only [relabelMove]
    rw [hr, roleTile_eq]

theorem routeTile_cases (i : Tile.Construction.Travel.TrvRoute.RouteIndex) :
    (∃ p k r, Tile.Construction.Travel.TrvRoute.routeTile i = roleTile p k r) ∨
      (∃ p k, Tile.Construction.Travel.TrvRoute.routeTile i = tail0Tile p k) := by
  obtain ⟨x, j⟩ := i
  have hx : ((Tile.Construction.Travel.TrvRoute.routePiece x.1 x.2.1 x.2.2)[j.val]'j.isLt) ∈
      Tile.Construction.Travel.TrvRoute.routePiece x.1 x.2.1 x.2.2 := List.getElem_mem j.isLt
  rcases route_mem_cases x.1 x.2.1 x.2.2 _ _ hx with ⟨r, hr⟩ | h
  · exact Or.inl ⟨x.1, x.2.1, r, hr⟩
  · exact Or.inr ⟨x.1, x.2.1, h⟩

/-- Every tile of the TRAVEL keyed routes is a reset-tail head or a role tile. -/
theorem route_cases (t : PhysicalTile 3 String) (ht : t ∈
    Tile.Construction.Travel.TrvRoute.routeFamily.stock) :
    (∃ p k r, t = roleTile p k r) ∨ (∃ p k, t = tail0Tile p k) := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  exact routeTile_cases i

/-- **The three kinds of TRAVEL tiles.** -/
theorem mem_trv_cases (t : PhysicalTile 3 String) (ht : t ∈
    Tile.Construction.Travel.TrvFamily.trvFamily.stock) :
    (∃ p s b en, en ∈ entsT p b (written s b) ∧ t = strTile p s b en) ∨
    (∃ p k r, t = roleTile p k r) ∨ (∃ p k, t = tail0Tile p k) := by
  rcases (Tile.Construction.Travel.TrvFamily.mem_trvFamily_stock_iff t).mp ht with hs | hr
  · left
    obtain ⟨p, s, b, q, h⟩ := (Tile.Construction.Travel.TrvStation.mem_stationFamily_stock_iff t).mp
        hs
    rw [stationPiece_eqT, ← entsT_map, List.map_map] at h
    obtain ⟨en, hen, he⟩ := List.mem_map.mp h
    exact ⟨p, s, b, en, hen, (congrArg Prod.snd he).symm⟩
  · exact Or.inr (route_cases t hr)

/-- Every TRAVEL tile is oriented on the input face of its kind. -/
theorem trv_oriented (t : PhysicalTile 3 String) (ht : t ∈
    Tile.Construction.Travel.TrvFamily.trvFamily.stock) :
    ∃ i, Oriented t i ∧ (t i).isSome = true := by
  rcases mem_trv_cases t ht with ⟨p, s, b, en, hen, rfl⟩ | ⟨p, k, r, rfl⟩ | ⟨p, k, rfl⟩
  · exact ⟨en.ind, station_oriented p s b en hen, Tile.Construction.Travel.TrvStationOrient.in_some
      p s b en hen⟩
  · exact ⟨inR r, role_oriented p k r, by rw [role_in]; rfl⟩
  · exact ⟨ym, tail0_oriented p k, by rw [tail0_ym]; rfl⟩

end Tile.Construction.Travel.TrvComponentOrient

#print axioms Tile.Construction.Travel.TrvComponentOrient.station_oriented
#print axioms Tile.Construction.Travel.TrvComponentOrient.role_oriented
#print axioms Tile.Construction.Travel.TrvComponentOrient.tail0_oriented
#print axioms Tile.Construction.Travel.TrvComponentOrient.mem_trv_cases
#print axioms Tile.Construction.Travel.TrvComponentOrient.trv_oriented
