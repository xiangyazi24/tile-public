/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Origin.ContactRun
import Tile.Construction.Orientation.RaceRet

/-!
# Orientation cone, ORIGIN

A block of the cone `Src` of `Tile.Construction.Orientation.Cone` (field `orientation`): the ORIGIN
family of every frame `j` (`Tile.Construction.Family.OriginE`): the 17,842 probe/race rows and the
195 RET/CD′ rows (row numbers `n < 18037`, `Tile.Construction.Origin.Orient.rowAt`), with the input
face computed from the installed rows (`Tile.Construction.Origin.Contact.inp`, turned by the frame),
and the seal `rotate j seal0`, input the turned `ym` (its Q6SEAL face).

A source carries the U* membership of its tile (children get it from the law's hypothesis).

`Case s` is the `ConeLaw` clause of one source, with one kind of child outside the block: the
ORIGIN gate `gateTile j` on its tagged input face (`GateChild`); the gate's own law (its odd
SELECT output) belongs to the odd SELECT family.

* `row_case`: a positive U* bond of a row is its input, or a row of the same frame on that
  row's input, or the gate on its input.  The partner presents an ORIGIN-tagged label, so it is
  an ORIGIN tile (`Tile.Construction.Origin.Ns.origin_owner`); frames and native labels agree
  (`Tile.Construction.Origin.LabelChars.frame_sep`), codes agree
  (`Tile.Construction.Origin.Codebook.E_injective`), and the checked rows give the partner's input
  (`Tile.Construction.Origin.Contact.core`).  The seal sends its port code `cS` only towards a row
  input (`cS_input`), so it is never a partner on a row output.
* `seal_case`: the seal's port face reaches only row inputs (or the gate).
* `hin`, `hinOK`: inputs are nonblank; every ORIGIN-tagged label has byte `7` = `O`, while a
  port label has `n` there, and the seal input is not `zp`.

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Construction.Orientation.Origin

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (TileRow blankRow xm xp ym yp zm zp)
open Tile.Checker.TreeStock.Stock (dir_cases)
open Tile.Construction.Family.OriginE (rotate tag frameLabel seal0 gateTile)
open Tile.Construction.Origin.Codebook (E dp rcRows rcDecode cS cG)
open Tile.Construction.Origin.Orient (rowAt)
open Tile.Construction.Origin.Contact (rowOK inp rowCount)
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.E
    Tile.Construction.Passes.Delay.DepositRepairStock.N starInventory
attribute [local irreducible] Tile.Construction.Family.OriginERetCDData.nativeKeys

/-! ## 1. Frames -/

/-- The face permutation of frame `j`: native face `q` appears at `σ j q`. -/
abbrev σ (j : Fin 4) : Equiv.Perm (Direction 3) :=
    Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)

theorem symm_opposite (j : Fin 4) :
    ∀ e : Direction 3, (σ j).symm e.opposite = ((σ j).symm e).opposite := by
  fin_cases j <;> apply dir_cases <;> decide

theorem symm_zp (j : Fin 4) : (σ j).symm zp = zp := by
  fin_cases j <;> decide

/-! ## 2. Labels -/

/-- The ORIGIN tag namespace. -/
abbrev WNs (l : String) : Prop := Tile.Construction.Origin.Ns.WNs l

theorem wns_frame (j : Fin 4) (x : String) : WNs (frameLabel j (tag x)) := by
  refine ⟨"WRITER_ORIGIN_E:", List.mem_singleton_self _, ?_⟩
  unfold Tile.Construction.Family.OriginE.frameLabel Tile.Construction.Family.OriginE.tag
  split_ifs
  · simp only [String.toList_append]
    exact List.prefix_append _ _
  · simp only [String.toList_append, List.append_assoc]
    exact List.prefix_append _ _

/-- An ORIGIN-tagged label starts with `W`, and has `O` at byte `7`. -/
theorem wns_chars {l : String} (h : WNs l) :
    l.toList[0]? = some 'W' ∧ l.toList[7]? = some 'O' := by
  obtain ⟨p, hp, t, ht⟩ := h
  simp only [Tile.Construction.Origin.FrameZero.wHeads, List.mem_singleton] at hp
  subst hp
  rw [← ht]
  exact ⟨rfl, rfl⟩

theorem frame_char0 (j : Fin 4) (s : String) (c : Char) (h : s.toList[0]? = some c) :
    (frameLabel j s).toList[0]? = some c := by
  have hl : 0 < s.toList.length := by
    by_contra hn
    rw [List.getElem?_eq_none (by omega)] at h
    cases h
  unfold Tile.Construction.Family.OriginE.frameLabel
  split_ifs
  · exact h
  · rw [String.toList_append, String.toList_append, List.append_assoc,
      List.getElem?_append_left hl]
    exact h

/-- A label not starting with `W` stays outside the ORIGIN namespace in every frame. -/
theorem not_wns_frame (j : Fin 4) (s : String) (c : Char) (h : s.toList[0]? = some c)
    (hc : c ≠ 'W') : ¬ WNs (frameLabel j s) := by
  intro hw
  have h0 := (wns_chars hw).1
  rw [frame_char0 j s c h] at h0
  exact hc (Option.some.inj h0)

/-- No ORIGIN-tagged label is a port label. -/
theorem not_port_of_wns {l : String} (h : WNs l) : ¬ Tile.Construction.Seed.RootedNative.portP
    l := by
  rintro ⟨k, rfl⟩
  have h7 := (wns_chars h).2
  rw [Tile.Construction.Seed.RootedNative.port_char k] at h7
  cases h7

/-! ## 3. The ORIGIN tiles -/

/-- The native (frame `0`, untagged) tile of row `n`. -/
def nt (n : Nat) : PhysicalTile 3 String := fun q => dp ((rowAt n).code q)

/-- Row `n` of frame `j`. -/
def rowTile (j : Fin 4) (n : Nat) : PhysicalTile 3 String := rotate j (GlueLift.liftTile tag (nt n))

theorem rowTile_apply (j : Fin 4) (n : Nat) (e : Direction 3) :
    rowTile j n e = ((nt n ((σ j).symm e)).map tag).map (frameLabel j) := rfl

theorem nt_some {n : Nat} {q : Direction 3} {x : String} (h : nt n q = some x) :
    ∃ c, (rowAt n).code q = c + 1 ∧ x = E c := by
  unfold nt at h
  cases hc : (rowAt n).code q with
  | zero => rw [hc] at h; cases h
  | succ c =>
    rw [hc] at h
    exact ⟨c, rfl, (Option.some.inj h).symm⟩

theorem codesLe_code {m : Nat} {r : TileRow} (h : Tile.Construction.Origin.Contact.codesLe m r =
    true) :
    ∀ q : Direction 3, r.code q ≤ m := by
  simp only [Tile.Construction.Origin.Contact.codesLe, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  apply dir_cases <;>
    simp only [Tile.Construction.Origin.Contact.c_xm, Tile.Construction.Origin.Contact.c_xp,
        Tile.Construction.Origin.Contact.c_ym,
      Tile.Construction.Origin.Contact.c_yp, Tile.Construction.Origin.Contact.c_zm,
          Tile.Construction.Origin.Contact.c_zp] <;>
    assumption

theorem originCheck : Tile.Construction.Origin.Contact.originCheck = true :=
  Tile.Construction.Origin.ContactRun.originCheck_true

/-- The installed probe/race tile `i` is row `i`. -/
theorem nativeTile_eq (i : Fin 17842) : Tile.Construction.Family.OriginE.nativeTile i =
    nt i.val := by
  funext q
  have hle := codesLe_code (Tile.Construction.Origin.Contact.row_le originCheck i.val i.isLt) q
  have hrow :
      (Tile.Checker.IndexTree.T.get? Tile.Construction.Family.OriginEProbeData.nativeRowsTree
      i.val).getD
      blankRow = rowAt i.val := by
    rw [Tile.Construction.Origin.Contact.rowAt_native originCheck i.val i.isLt, Option.getD_some]
  unfold Tile.Construction.Family.OriginE.nativeTile nt
  rw [GlueLift.liftTile_apply]
  change (Tile.Checker.TreeStock.decodePort Tile.Construction.Family.OriginEProbeData.labelCount
    (((Tile.Checker.IndexTree.T.get? Tile.Construction.Family.OriginEProbeData.nativeRowsTree
        i.val).getD
      blankRow).code q)).map Tile.Construction.Family.OriginE.nativeLabel = _
  rw [hrow]
  cases hc : (rowAt i.val).code q with
  | zero => rfl
  | succ c =>
    rw [hc] at hle
    have hlt : c < 17931 := by omega
    simp only
        [Tile.Checker.TreeStock.decodePort, Tile.Construction.Family.OriginEProbeData.labelCount,
        hlt,
      ↓reduceDIte, Option.map_some, dp, E, ↓reduceIte]
    rfl

/-- A probe/race tile of frame `j` is a row of frame `j`. -/
theorem probe_mem {j : Fin 4} {u : PhysicalTile 3 String}
    (hu : u ∈ (Tile.Construction.Family.OriginE.probeRace j).stock) : ∃ n, n < 17842 ∧ u =
        rowTile j n := by
  rw [Tile.Construction.Family.OriginE.probeRace_eq, Tile.Construction.Family.Family.stock_map,
      Finset.mem_image] at hu
  obtain ⟨t, ht, rfl⟩ := hu
  unfold Tile.Construction.Family.OriginE.taggedFamily at ht
  rw [Tile.Construction.Family.Family.stock_map, Finset.mem_image] at ht
  obtain ⟨t0, ht0, rfl⟩ := ht
  rw [Tile.Construction.Family.OriginE.nativeFamily_eq] at ht0
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht0
  refine ⟨(i : Fin 17842).val, (i : Fin 17842).isLt, ?_⟩
  change rotate j (GlueLift.liftTile tag (Tile.Construction.Family.OriginE.nativeTile i)) = _
  rw [nativeTile_eq]
  rfl

theorem rcDecode_eq (k : Nat) (hk : k < 195) : rcDecode (rcRows[k]'(by
    rw [Tile.Construction.Origin.Contact.rcRows_length]; exact hk)) = nt (17842 + k) := by
  funext q
  have hrow : rowAt (17842 + k) =
      rcRows[k]'(by rw [Tile.Construction.Origin.Contact.rcRows_length]; exact hk) := by
    simp only [rowAt, show ¬ 17842 + k < 17842 by omega, ↓reduceIte,
      show 17842 + k - 17842 = k by omega]
    exact List.getD_eq_getElem _ _ _
  unfold nt
  rw [hrow]
  unfold rcDecode Tile.Construction.Family.OriginERetCDData.mk Tile.Checker.TreeStock.TileRow.code
  split_ifs <;> rfl

/-- A RET/CD′ tile of frame `j` is a row `17842 + k` of frame `j`. -/
theorem rc_mem {j : Fin 4} {u : PhysicalTile 3 String}
    (hu : u ∈ (Tile.Construction.Family.OriginE.retCd j).stock) : ∃ k, k < 195 ∧ u =
        rowTile j (17842 + k) := by
  rw [Tile.Construction.Family.OriginE.retCd_eq, Tile.Construction.Family.Family.stock_map,
      Finset.mem_image] at hu
  obtain ⟨t, ht, rfl⟩ := hu
  rw [Tile.Construction.Family.Family.stock_map, Finset.mem_image] at ht
  obtain ⟨t0, ht0, rfl⟩ := ht
  unfold Tile.Construction.Family.OriginERetCDData.nativeFamily at ht0
  rw [Tile.Construction.Family.Family.stock_ofList, List.mem_toFinset,
      Tile.Construction.Origin.Codebook.rc_rows, List.mem_map] at ht0
  obtain ⟨r, hr, rfl⟩ := ht0
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
  rw [Tile.Construction.Origin.Contact.rcRows_length] at hk
  exact ⟨k, hk, by rw [rcDecode_eq k hk]; rfl⟩

/-! ## 4. The seal and the gate faces -/

/-- The seal's Q6SEAL input label. -/
abbrev sealIn : String := "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL,head,5]]"

theorem seal_spec : ∀ d : Direction 3, seal0 d =
    if d = ym then some sealIn else if d = zp then some (tag (E cS)) else none := by
  rw [Tile.Construction.Origin.Codebook.E_cS]
  apply dir_cases <;> decide +kernel

theorem seal_face {d : Direction 3} {z : String} (h : seal0 d = some z) :
    (d = ym ∧ z = sealIn) ∨ (d = zp ∧ z = tag (E cS)) := by
  rw [seal_spec d] at h
  split_ifs at h with h1 h2
  · exact Or.inl ⟨h1, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨h2, (Option.some.inj h).symm⟩

theorem sealIn_char0 : sealIn.toList[0]? = some 'c' := by decide +kernel

/-- The gate's input face in frame `j`: its ORIGIN-tagged face (`gateTile` is a literal key,
already turned). -/
def gateIn : Fin 4 → Direction 3
  | ⟨0, _⟩ => yp
  | ⟨1, _⟩ => xp
  | ⟨2, _⟩ => ym
  | ⟨3, _⟩ => xm

/-- The gate faces: the tagged face is the input, the other face is outside the namespace. -/
def gateOK (j : Fin 4) (d : Direction 3) : Bool :=
  match gateTile j d with
  | none => true
  | some l => if d = gateIn j then l == frameLabel j (tag (E cG)) else l.toList[0]? != some 'W'

theorem gateOK_true : ∀ j : Fin 4, ∀ d : Direction 3, gateOK j d = true := by
  intro j d
  unfold gateOK
  rw [Tile.Construction.Origin.Codebook.E_cG]
  revert d
  fin_cases j <;> apply dir_cases <;> decide +kernel

/-- An ORIGIN-tagged face of a gate is its input. -/
theorem gate_face {j : Fin 4} {d : Direction 3} {l : String} (h : gateTile j d = some l)
    (hw : WNs l) : d = gateIn j := by
  have hg := gateOK_true j d
  unfold gateOK at hg
  rw [h] at hg
  dsimp only at hg
  by_contra hd
  rw [if_neg hd] at hg
  rw [(wns_chars hw).1] at hg
  exact absurd hg (by decide)

/-! ## 5. The sources -/

/-- The block sources: the ORIGIN rows and the seal of every frame, with a U* tile. -/
inductive Src where
  | row (j : Fin 4) (n : Nat) (hn : n < rowCount) (hmem : rowTile j n ∈ starInventory.stock)
  | seal (j : Fin 4) (hmem : rotate j seal0 ∈ starInventory.stock)

/-- The physical tile of a source. -/
def tileRaw : Src → PhysicalTile 3 String
  | .row j n _ _ => rowTile j n
  | .seal j _ => rotate j seal0

/-- The designated input face of a source. -/
def input : Src → Direction 3
  | .row j n _ _ => σ j (inp (rowAt n))
  | .seal j _ => σ j ym

theorem tileRaw_row (j : Fin 4) (n : Nat) (hn : n < rowCount)
    (hmem : rowTile j n ∈ starInventory.stock) : tileRaw (.row j n hn hmem) = rowTile j n := rfl

theorem tileRaw_seal (j : Fin 4) (hmem : rotate j seal0 ∈ starInventory.stock) :
    tileRaw (.seal j hmem) = rotate j seal0 := rfl

theorem input_row (j : Fin 4) (n : Nat) (hn : n < rowCount)
    (hmem : rowTile j n ∈ starInventory.stock) :
    input (.row j n hn hmem) = σ j (inp (rowAt n)) := rfl

theorem input_seal (j : Fin 4) (hmem : rotate j seal0 ∈ starInventory.stock) :
    input (.seal j hmem) = σ j ym := rfl

theorem rotate_apply (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    rotate j t e = (t ((σ j).symm e)).map (frameLabel j) := rfl

theorem hin : ∀ s : Src, (tileRaw s (input s)).isSome = true
  | .row j n hn _ => by
      rw [tileRaw_row, input_row, rowTile_apply, Equiv.symm_apply_apply]
      have hi := Tile.Construction.Origin.Contact.inp_in
          (Tile.Construction.Origin.Contact.row_ok originCheck n hn)
      unfold nt
      cases hc : (rowAt n).code (inp (rowAt n)) with
      | zero => rw [hc] at hi; cases hi
      | succ c => rfl
  | .seal j _ => by
      rw [tileRaw_seal, input_seal, rotate_apply, Equiv.symm_apply_apply, seal_spec]
      rfl

theorem hinOK : ∀ s : Src, ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw s) (input s)
  | .row j n _ _ => by
      rintro ⟨-, l, hl, hport⟩
      rw [tileRaw_row, rowTile_apply] at hl
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hl
      obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.mp hy
      exact not_port_of_wns (wns_frame j x) hport
  | .seal j _ => by
      rintro ⟨hz, -⟩
      rw [input_seal] at hz
      have h := congrArg (σ j).symm hz
      rw [Equiv.symm_apply_apply, symm_zp] at h
      exact absurd h (by decide)

theorem star_mem : ∀ s : Src, tileRaw s ∈ starInventory.stock
  | .row _ _ _ hmem => hmem
  | .seal _ hmem => hmem

theorem tile_mem (s : Src) : tileRaw s ∈ nonblankStock := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (hin s)
  rw [Tile.Construction.Orientation.Projection.mem_nonblankStock_iff]
  exact ⟨star_mem s, Tile.Construction.Orientation.Projection.nonblank_of_face _ _ _ hl⟩

/-- The certificate tile of a source. -/
def tile (s : Src) : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile :=
    ⟨tileRaw s, tile_mem s⟩

theorem tile_val (s : Src) : (tile s).val = tileRaw s := rfl

/-! ## 6. The cone cases -/

/-- The child outside the block: the ORIGIN gate of frame `j` on its input. -/
def GateChild (u : PhysicalTile 3 String) (e : Direction 3) : Prop :=
  ∃ j : Fin 4, u = gateTile j ∧ e.opposite = gateIn j

/-- The `ConeLaw` clause of one source, with the gate child. -/
def Case (s : Src) : Prop :=
  ∀ (u : PhysicalTile 3 String) (e : Direction 3), u ∈ starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tileRaw s) u e →
      e = input s ∨ (∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s') ∨ GateChild u e

/-- A row of frame `j'` showing the framed label of code `c` (frame `j`) on face `e'`: the
frames agree and the row carries code `c` on the native face. -/
theorem row_partner {j j' : Fin 4} {n' c : Nat} (hn' : n' < rowCount) (hcl : c < 18125)
    {e' : Direction 3} (hT : rowTile j' n' e' = some (frameLabel j (tag (E c)))) :
    j' = j ∧ (rowAt n').code ((σ j).symm e') = c + 1 := by
  rw [rowTile_apply] at hT
  obtain ⟨y, hy, hyl⟩ := Option.map_eq_some_iff.mp hT
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hy
  obtain ⟨c', hc', rfl⟩ := nt_some hx
  have hcl' := Tile.Construction.Origin.Contact.code_lt
      (Tile.Construction.Origin.Contact.row_ok originCheck n' hn') _ c' hc'
  obtain ⟨hj, hE⟩ := Tile.Construction.Origin.LabelChars.frame_sep
      (Tile.Construction.Origin.Codebook.E_lastC c' hcl')
    (Tile.Construction.Origin.Codebook.E_lastC c hcl) hyl
  have hcc := Tile.Construction.Origin.Codebook.E_injective c' c hcl' hcl hE
  subst hj hcc
  exact ⟨rfl, hc'⟩

/-- A row partner is a row source, entered on the bond face, when the bond code reaches its
input. -/
theorem row_child {j : Fin 4} {n' : Nat} (hn' : n' < rowCount) {u : PhysicalTile 3 String}
    (hu : u ∈ starInventory.stock) (hx : u = rowTile j n') {e : Direction 3}
    (hin : (σ j).symm e.opposite = inp (rowAt n')) :
    ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s' := by
  subst hx
  refine ⟨.row j n' hn' hu, rfl, ?_⟩
  rw [input_row, ← hin, Equiv.apply_symm_apply]

/-- **Rows.** -/
theorem row_case (j : Fin 4) (n : Nat) (hn : n < rowCount)
    (hmem : rowTile j n ∈ starInventory.stock) : Case (.row j n hn hmem) := by
  intro u e hu hpos
  obtain ⟨L, hX, hT⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  rw [tileRaw_row, rowTile_apply] at hX
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hX
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hy
  obtain ⟨c, hcq, rfl⟩ := nt_some hx
  have hA := Tile.Construction.Origin.Contact.row_ok originCheck n hn
  have hcl := Tile.Construction.Origin.Contact.code_lt hA _ c hcq
  by_cases hqi : (σ j).symm e = inp (rowAt n)
  · left
    rw [input_row, ← hqi, Equiv.apply_symm_apply]
  right
  -- the partner's tagged face: an ORIGIN tile of the same frame
  have hrow : ∀ j' n', n' < rowCount → u = rowTile j' n' →
      ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s' := by
    intro j' n' hn' hux
    rw [hux] at hT
    obtain ⟨rfl, hcB⟩ := row_partner hn' hcl hT
    rw [symm_opposite] at hcB
    have hB := Tile.Construction.Origin.Contact.row_ok originCheck n' hn'
    have hcore := Tile.Construction.Origin.Contact.core hA hB _ c hcq hcB hqi
    exact row_child hn' hu (hux.trans rfl) (by rw [symm_opposite]; exact hcore)
  rcases Tile.Construction.Origin.Ns.origin_owner u hu e.opposite _ hT (wns_frame j (E c)) with
    ⟨j', hP | hR | hS | hG⟩
  · obtain ⟨n', hn', rfl⟩ := probe_mem hP
    exact Or.inl (hrow j' n' (by unfold rowCount; omega) rfl)
  · obtain ⟨k, hk, rfl⟩ := rc_mem hR
    exact Or.inl (hrow j' (17842 + k) (by unfold rowCount; omega) rfl)
  · -- the seal sends `cS` towards a row input: impossible on a row output
    exfalso
    subst hS
    rw [rotate_apply] at hT
    obtain ⟨z, hz, hzl⟩ := Option.map_eq_some_iff.mp hT
    rcases seal_face hz with ⟨-, rfl⟩ | ⟨hzp, rfl⟩
    · exact not_wns_frame j' sealIn 'c' sealIn_char0 (by decide) (hzl ▸ wns_frame j (E c))
    · obtain ⟨hj, hE⟩ := Tile.Construction.Origin.LabelChars.frame_sep
        (Tile.Construction.Origin.Codebook.E_lastC cS (by decide))
            (Tile.Construction.Origin.Codebook.E_lastC c hcl) hzl
      have hcc := Tile.Construction.Origin.Codebook.E_injective cS c (by decide) hcl hE
      subst hj hcc
      rw [symm_opposite] at hzp
      have hzm : (σ j').symm e = zm := by
        rw [← Direction.opposite_opposite ((σ j').symm e), hzp]; rfl
      rw [hzm] at hcq hqi
      exact hqi (Tile.Construction.Origin.Contact.cS_input originCheck hA hcq)
  · exact Or.inr ⟨j', hG, gate_face (hG ▸ hT) (wns_frame j (E c))⟩

/-- **The seal.** -/
theorem seal_case (j : Fin 4) (hmem : rotate j seal0 ∈ starInventory.stock) :
    Case (.seal j hmem) := by
  intro u e hu hpos
  obtain ⟨L, hX, hT⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  rw [tileRaw_seal, rotate_apply] at hX
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hX
  rcases seal_face hz with ⟨hym, rfl⟩ | ⟨hzp, rfl⟩
  · left
    rw [input_seal, ← hym, Equiv.apply_symm_apply]
  right
  have hcS : cS < 18125 := by decide
  have hrow : ∀ j' n', n' < rowCount → u = rowTile j' n' →
      ∃ s' : Src, tileRaw s' = u ∧ e.opposite = input s' := by
    intro j' n' hn' hux
    rw [hux] at hT
    obtain ⟨rfl, hcB⟩ := row_partner hn' hcS hT
    rw [symm_opposite, hzp] at hcB
    have hB := Tile.Construction.Origin.Contact.row_ok originCheck n' hn'
    have hin := Tile.Construction.Origin.Contact.cS_input originCheck hB hcB
    exact row_child hn' hu hux (by rw [symm_opposite, hzp]; exact hin)
  rcases Tile.Construction.Origin.Ns.origin_owner u hu e.opposite _ hT (wns_frame j (E cS)) with
    ⟨j', hP | hR | hS | hG⟩
  · obtain ⟨n', hn', rfl⟩ := probe_mem hP
    exact Or.inl (hrow j' n' (by unfold rowCount; omega) rfl)
  · obtain ⟨k, hk, rfl⟩ := rc_mem hR
    exact Or.inl (hrow j' (17842 + k) (by unfold rowCount; omega) rfl)
  · exfalso
    subst hS
    rw [rotate_apply] at hT
    obtain ⟨z, hz', hzl⟩ := Option.map_eq_some_iff.mp hT
    rcases seal_face hz' with ⟨-, rfl⟩ | ⟨hzp', rfl⟩
    · exact not_wns_frame j' sealIn 'c' sealIn_char0 (by decide) (hzl ▸ wns_frame j (E cS))
    · obtain ⟨hj, -⟩ := Tile.Construction.Origin.LabelChars.frame_sep
        (Tile.Construction.Origin.Codebook.E_lastC cS hcS)
            (Tile.Construction.Origin.Codebook.E_lastC cS hcS) hzl
      subst hj
      rw [symm_opposite, hzp] at hzp'
      exact absurd hzp' (by decide)
  · exact Or.inr ⟨j', hG, gate_face (hG ▸ hT) (wns_frame j (E cS))⟩

/-- **Every source of the block satisfies its cone clause.** -/
theorem case : ∀ s : Src, Case s
  | .row j n hn hmem => row_case j n hn hmem
  | .seal j hmem => seal_case j hmem

end

end Tile.Construction.Orientation.Origin

#print axioms Tile.Construction.Orientation.Origin.hin
#print axioms Tile.Construction.Orientation.Origin.hinOK
#print axioms Tile.Construction.Orientation.Origin.tile_mem
#print axioms Tile.Construction.Orientation.Origin.row_case
#print axioms Tile.Construction.Orientation.Origin.seal_case
#print axioms Tile.Construction.Orientation.Origin.case

-- Omit only this namespace from Lean 4.33 optional theorem-suggestion indexing.
-- The recommendation exporter exceeds default recursion; all proof terms stay checked.
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "Origin"
