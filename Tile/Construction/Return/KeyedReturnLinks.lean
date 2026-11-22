/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Intake.DeliveryLinks
public import Tile.Construction.Transport.TrunkTraces
public import Tile.Construction.Labels.StringReplaceCertificate
public import Tile.Construction.Select.SpellInj
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Race.Generated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Passes.Tdn.KCells
import Tile.Checker.FiniteSeedCertificate
import all Tile.Construction.Prefix.ReaderTemplates
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Tile.Construction.Seed.ColumnsTdnGenerated
import all Tile.Construction.Family.OriginEProbeData
import all Tile.Construction.Prefix.EvenLabelData
import all Init.Prelude
import all Init.Data.Repr
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter.Basic
import all Init.Data.String.Iter.Intercalate
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.Pattern.String
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice
import all Mathlib.Data.Finset.Dedup
import all Mathlib.Data.Finset.Insert
import all Init.Data.List.Attach
import all Mathlib.Data.Multiset.AddSub
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Group.Pi.Basic
import all Mathlib.Data.Multiset.FinsetOps
import all Init.Data.UInt.Basic
import all Init.WFExtrinsicFix
import all Init.Control.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Order.Defs.LinearOrder
import all Init.Omega.IntList
import all Init.Data.Bool
import all Init.Data.List.Basic
import all Mathlib.Data.Multiset.Filter
import all Init.Control.Id
import all Init.Data.Zero
import all Mathlib.Algebra.Ring.Defs
import all Init.Data.Array.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Mathlib.Data.Fin.Tuple.Basic
import all Init.WF
import all Mathlib.Logic.Function.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Prod
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Finset.Defs
import all Mathlib.Order.Defs.PartialOrder
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Data.Multiset.Defs
import all Mathlib.Data.Int.Cast.Defs
import all Mathlib.Algebra.Notation.Prod
import all Init.Omega.LinearCombo
import all Init.Data.Cast
import all Mathlib.Algebra.Order.Ring.Nat
import all Mathlib.Data.SProd
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Notation.Pi.Basic
import all Mathlib.Tactic.Abel
import all Init.Data.ByteArray.Bootstrap
import all Mathlib.Logic.Function.Defs
import all Mathlib.Algebra.Ring.Nat
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.Multiset.MapFold
import all Init.Data.Iterators.Consumers.Monadic.Loop
import all Init.Data.Nat.Lemmas
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Fintype.Prod
import all Init.Classical
import all Init.Data.BitVec.Basic
import all Mathlib.Data.Fintype.Sum
import all Init.Data.Ord.Basic
import all Init.Data.Nat.Internal.Linear
import all Mathlib.Data.Set.Defs
import all Init.Data.Vector.Basic
import all Init.Data.Array.DecidableEq
import all Mathlib.Data.Finset.Empty
import all Mathlib.Algebra.Group.Int.Defs
import all Init.Omega.Constraint
import all Init.Data.List.Perm
import all Init.Data.Option.Basic
import all Mathlib.Data.Multiset.ZeroCons
import all Mathlib.Data.Nat.Basic
import all Init.Data.List.FinRange
import all Mathlib.Algebra.Notation.Pi.Defs
import all Mathlib.Data.FunLike.Equiv
import all Init.PropLemmas
import all Init.Data.Iterators.Basic
import all Mathlib.Data.Multiset.Dedup
import all Init.Data.Int.Basic
import all Mathlib.Algebra.Group.Basic
import all Init.Data.List.OfFn
import all Init.Data.UInt.BasicAux
import all Init.Data.Function
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Finset.Filter
import all Mathlib.Data.Fintype.Sigma
import all Mathlib.Algebra.Star.Basic
import all Init.Data.List.BasicAux
import all Init.Omega.Coeffs
import all Mathlib.Algebra.Order.Group.Multiset
import all Mathlib.Data.Multiset.Sum
import all Mathlib.Order.SuccPred.Basic
import all Mathlib.Data.Finset.Sum
import all Mathlib.Data.Nat.Cast.Defs
import all Mathlib.Data.Nat.SuccPred
import all Mathlib.Data.Fintype.Defs
import all Mathlib.Data.Finset.Lattice.Basic
import all Init.Data.Fin.Basic
import all Mathlib.Data.Multiset.Bind
import all Init.Util
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.List.Monad
import all Mathlib.Data.Fintype.OfMap
import all Mathlib.Data.Finset.Image
import all Init.GetElem
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Finset.Sigma
import all Init.Data.Nat.Basic
import all Init.Core

@[expose] public section


/-!
# Positive links of the keyed return of a dispatch phase (transport proof §2.4, item 2)

The exit row of a CBP phase hands off to its extra tile (the key head at `(31,2,0)` of the
last column), which starts the keyed return `CbpExit.returnMoves` (the body of
`Tile.Construction.Passes.Out.BtermLiftJ.routeM`, spelled by
`Tile.Construction.Family.SelectKeyedRoute.spell side odd key`). The return's last head cell
launches the first LU of the next piece.  This module proves the `ScriptParents` links of that
stretch:

* `return_serial`: the placed return body is a `Serial` chain;
* `extra_return_serial`: the extra tile followed by the placed return body is `Serial`
  (head seam: the key head's `+z` face is the spelled `tailEdge 0`);
* `phase_seam`: the last return cell links the LU of column `0` of the next phase (frame shifted
  `(0,17,0)`, parity flipped; the spelled launch is the LU's `-z` label at the next start state);
* `fup_seam`: for the last phase, the same link to the FUP.1 LU of column `0` of FUP pass `0`.

Port source: `Tile.Construction.Passes.Out.BtermLiftJ.good_route` (a good route of the reference
system, whose bonds are port equality).  The spelled head and launch labels are proved for a
symbolic side (section 3); the head face, first slot and LU face are single evaluations per
side/parity/key.
-/

set_option autoImplicit false

namespace Tile.Construction.Return.KeyedReturnLinks

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)
open Tile.Construction.Intake.DeliveryLinks
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin StringMove)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit Root keyId SourcePiece)
open Tile.Construction.Family.SelectKeyedRoute (Port Key Role)
open Tile.Construction.Transport.TrunkTraces (phaseTrace phaseExit)

/-- A list of source moves placed by a native frame. -/
def placed (f : NativeFrame) (l : List StringMove) : List Move :=
  l.map fun m => (f.place m.1, m.2)

/-! ## 1. Port chains of the reference return -/

/-- A port step: `b` is on face `out` of `a`, and the two facing faces carry one port. -/
def PortStep (a b : PhysicalMove 3 Port) : Prop :=
  ∃ (out : Direction 3) (p : Port), nbr a.1 out = b.1 ∧ a.2 out = some p ∧
    b.2 out.opposite = some p

/-- Consecutive entries are port steps. -/
def PortChain (l : List (PhysicalMove 3 Port)) : Prop :=
  ∀ (i : Nat) (h : i + 1 < l.length), PortStep (l[i]'(by omega)) (l[i + 1]'h)

/-- A good step of the reference system is a port step (its bonds are port equality). -/
theorem portStep_of_good {B : Finset (Position 3)} {pred : Position 3}
    {a b : PhysicalMove 3 Port}
    (h : Tile.Construction.Passes.Out.BtermLiftJ.GoodStep
      Tile.Construction.Passes.Out.BtermLiftJ.refSys B pred a b) : PortStep a b := by
  obtain ⟨out, h1, h2, -⟩ := h
  have hm : b.2 ∈ incomingTiles Tile.Construction.Passes.Out.BtermLiftJ.refSys a.2 out := by
    rw [h2]; exact Finset.mem_singleton_self _
  rw [mem_incomingTiles] at hm
  obtain ⟨p, hb, ha, -⟩ :=
    (GluePhysics.bond_pos_iff Tile.Construction.Passes.Out.BtermLiftJ.refPh _ _).mp hm.2
  exact ⟨out, p, h1, ha, hb⟩

theorem portChain_of_good {B : Finset (Position 3)} :
    ∀ (pred : Position 3) (l : List (PhysicalMove 3 Port)),
      Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute
        Tile.Construction.Passes.Out.BtermLiftJ.refSys B pred l → PortChain l
  | _, [], _ => fun _ h => absurd h (by simp)
  | _, [_], _ => fun _ h => absurd h (by simp)
  | _, a :: b :: rest, ⟨hs, hr⟩ => by
    intro i h
    cases i with
    | zero => exact portStep_of_good hs
    | succ i =>
      have := portChain_of_good a.1 (b :: rest) hr i
        (by simp only [List.length_cons] at h ⊢; omega)
      simpa using this

theorem PortChain.left {l r : List (PhysicalMove 3 Port)} (h : PortChain (l ++ r)) :
    PortChain l := by
  intro i hi
  have := h i (by rw [List.length_append]; omega)
  rw [List.getElem_append_left (by omega), List.getElem_append_left hi] at this
  exact this

theorem PortChain.last {l : List (PhysicalMove 3 Port)} {x : PhysicalMove 3 Port}
    (h : PortChain (l ++ [x])) (i : Nat) (hi : i + 1 = l.length) :
    PortStep (l[i]'(by omega)) x := by
  have := h i (by rw [List.length_append, List.length_singleton]; omega)
  rw [List.getElem_append_left (by omega)] at this
  have hx : (l ++ [x])[i + 1]'(by rw [List.length_append, List.length_singleton]; omega) = x := by
    rw [List.getElem_append_right (by omega)]
    simp [hi]
  rw [hx] at this
  exact this

/-- The keyed return with its LU is a port chain. -/
theorem route_chain (m : Nat) : PortChain (Tile.Construction.Passes.Out.BtermLiftJ.routeM m) :=
  portChain_of_good _ _ (Tile.Construction.Passes.Out.BtermLiftJ.good_route m)

/-- The return body is a port chain. -/
theorem body_chain (m : Nat) : PortChain (Tile.Construction.Passes.Out.BtermLiftJ.bodyM m) := by
  have h := route_chain m
  rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq] at h
  exact h.left

/-- The first body cell is the tail cell `(0,2,1)` of the last station. -/
theorem bodyM_cons (m : Nat) : ∃ C, Tile.Construction.Passes.Out.BtermLiftJ.bodyM m =
    Tile.Construction.Passes.Out.BtermLiftJ.toMove (Tile.Construction.Passes.Out.BtermLiftJ.sh
        (m + 1))
      ((0, 2, 1), .role (.tailRest 0)) :: C :=
  ⟨_, by
    rw [Tile.Construction.Passes.Out.BtermLiftJ.bodyM,
        Tile.Construction.Passes.Out.BtermLiftJ.tailPiece_cons]
    rfl⟩

/-- **The last body cell launches the LU**: its `+z` face is `launch`, toward `(-1,18,1)`. -/
theorem body_last (m : Nat) (i : Nat) (hi : i + 1 =
    (Tile.Construction.Passes.Out.BtermLiftJ.bodyM m).length) :
    nbr ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM m)[i]'(by omega)).1
        Tile.Construction.Family.SelectKeyedRoute.zp =
      Tile.Construction.Passes.Out.BtermLiftJ.P ((0, 18, 1) +
          Tile.Construction.Passes.Out.BtermLiftJ.sh 0) ∧
    ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM m)[i]'(by omega)).2
        Tile.Construction.Family.SelectKeyedRoute.zp = some Port.launch := by
  have hr := route_chain m
  rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq] at hr
  obtain ⟨out, p, h1, h2, h3⟩ := hr.last i hi
  have h3' : Tile.Construction.Passes.Out.BtermLiftJ.luTile out.opposite = some p := h3
  unfold Tile.Construction.Passes.Out.BtermLiftJ.luTile at h3'
  split_ifs at h3' with hd
  have hout : out = Tile.Construction.Family.SelectKeyedRoute.zp := by
    rw [← Direction.opposite_opposite out, hd]; rfl
  subst hout
  refine ⟨h1, ?_⟩
  rw [h2, ← Option.some.inj h3']

/-! ## 2. Placed chains -/

/-- **Frame transport of a port chain**: a port chain renamed by `g`, framed by the frozen frame
`T` of the placing frame, is a serial chain. -/
theorem serial_of_chain (f : NativeFrame) (T : Fin 4) (hT : f.turn = T) (g : Port → String)
    (l : List (PhysicalMove 3 Port)) (h : PortChain l) :
    Serial (l.map fun m => (f.place m.1, Tile.Construction.Frames.Frozen.tile T
                            (GlueLift.liftTile g m.2))) := by
  intro i hi
  simp only [List.length_map] at hi
  simp only [List.getElem_map]
  obtain ⟨out, p, h1, h2, h3⟩ := h i hi
  subst hT
  refine frame_sLink f _ _ _ _ out.opposite ?_ (g p) ?_ ?_
  · rw [← h1]; exact nbr_nbr_opposite _ _
  · rw [GlueLift.liftTile_apply, h3]; rfl
  · rw [Direction.opposite_opposite, GlueLift.liftTile_apply, h2]; rfl

theorem placed_returnMoves {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion}
    {side : Fin 4} {odd : Bool} {start : Nat} (exit : CbpExit word side odd start)
        (f : NativeFrame) :
    placed f exit.returnMoves = (Tile.Construction.Passes.Out.BtermLiftJ.bodyM
        (word.bits.length - 1)).map
      fun m => (f.place m.1, Tile.Construction.Frames.Frozen.tile
                  (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
        (GlueLift.liftTile (Tile.Construction.Family.SelectKeyedRoute.spell side odd exit.key)
            m.2)) := by
  simp only [placed, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves,
    List.map_map]
  rfl

/-- **(1) The placed keyed return is a serial chain.** -/
theorem return_serial {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion}
    {side : Fin 4} {odd : Bool} {start : Nat} (exit : CbpExit word side odd start) (f : NativeFrame)
    (hT : f.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) :
        Serial (placed f exit.returnMoves) := by
  rw [placed_returnMoves]
  exact serial_of_chain f _ hT _ _ (body_chain _)

/-! ## 3. Spelled labels

The spelled labels are reduced through the source renderer, for every side at once:

* the template lookup at the class (`tail_template`, `launch_template`: one lookup per parity and
  key in the exporter's template table; the template is `c43-r1-BF0` followed by the structural
  text, `tailText` or `launchHead`);
* the `{0}` substitution and the side substitution `BF0 ↦ BF<side>` by the generic search
  lemmas `Tile.Construction.Select.SpellInj.side_tail` and
  `Tile.Construction.Select.StoreSpelling.spell_one_exact` (side symbolic; their only finite checks
  are on the side-free texts, `tailText_ok`, `launchHead_ok`);
* the comparison with the structural spelling: unfolded, it has the same pieces in the same
  order, so reassociation closes it. -/

section Spell

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

theorem template_of_list (templates : Array (Nat × Bool × String)) (i : Nat)
    (value : Nat × Bool × String) (h : templates.toList[i]? = some value) :
    templates[i]? = some value :=
  (Array.getElem?_toList (xs := templates) (i := i)).symm.trans h

theorem nativeSpell_zero (odd : Bool) (c : Nat) (b : Bool) (T : String)
    (h : (if odd then Tile.Construction.Family.SelectSpelling.oddTemplates
      else Tile.Construction.Family.SelectSpelling.evenTemplates)[c]? = some (0, b, T)) :
    Tile.Construction.Family.SelectSpelling.nativeSpell? odd (c, []) = some T := by
  unfold Tile.Construction.Family.SelectSpelling.nativeSpell?
  dsimp only
  rw [h]
  rfl

theorem stationNames_al : Tile.Construction.Family.SelectSpelling.stationNames[0]? =
    some "H.al" := by
  simp only [Tile.Construction.Family.SelectSpelling.stationNames, Array.getElem?_map]
  change ((#[StateName.al, StateName.out, StateName.pa, StateName.sel, StateName.q 0] ++
    Tile.Construction.Family.SelectSpelling.stationPositiveQOrder.map
        (fun k => StateName.q (k + 1)))[0]?).map
      StateName.text = _
  rw [Array.getElem?_append_left (by simp)]
  rfl

theorem stationNames_pa : Tile.Construction.Family.SelectSpelling.stationNames[2]? =
    some "H.pa" := by
  simp only [Tile.Construction.Family.SelectSpelling.stationNames, Array.getElem?_map]
  change ((#[StateName.al, StateName.out, StateName.pa, StateName.sel, StateName.q 0] ++
    Tile.Construction.Family.SelectSpelling.stationPositiveQOrder.map
        (fun k => StateName.q (k + 1)))[2]?).map
      StateName.text = _
  rw [Array.getElem?_append_left (by simp)]
  rfl

/-- A station-name lookup that succeeds is in range. -/
theorem stationName_at {n : Nat} {x : String}
    (h : Tile.Construction.Family.SelectSpelling.stationNames[n]? = some x) :
    ∃ hn : n < Tile.Construction.Family.SelectSpelling.stationNames.size,
      Tile.Construction.Family.SelectSpelling.stationNames[n]'hn = x := by
  have hn : n < Tile.Construction.Family.SelectSpelling.stationNames.size := by
    by_contra hc
    rw [Array.getElem?_eq_none (Nat.le_of_not_gt hc)] at h
    cases h
  refine ⟨hn, ?_⟩
  rw [Array.getElem?_eq_getElem hn] at h
  exact Option.some.inj h

/-! ### Key heads: the `tailEdge 0` labels -/

/-- The structural `tailEdge 0` text after the side prefix `c43-r1-BF<side>`. -/
def tailText (odd : Bool) (key : Key) : String :=
  ":" ++ Tile.Construction.Family.SelectKeyedRoute.stem odd (.tailEdge 0) ++ "#" ++
    Tile.Construction.Family.SelectKeyedRoute.keyName key

/-- The key-head classes `keyId key` of the exporter's template table: arity zero, the side-`0`
prefix and the structural text (one lookup per parity and key). -/
theorem tail_template (odd : Bool) (key : Key) :
    (if odd then Tile.Construction.Family.SelectSpelling.oddTemplates
      else Tile.Construction.Family.SelectSpelling.evenTemplates)[keyId key]? =
      some (0, false, "c43-r1-BF0" ++ tailText odd key) := by
  cases odd <;> cases key <;> decide +kernel

/-- The side-free string facts of the text: nonempty, no `B`, no `FUP0` inside. -/
theorem tailText_ok (odd : Bool) (key : Key) :
    0 < (tailText odd key).utf8ByteSize ∧
      Tile.Construction.Select.StoreSpelling.NoByte 66 (tailText odd key) ∧
      Tile.Construction.Select.SpellInj.NoOcc (tailText odd key) "FUP0" := by
  cases odd <;> cases key <;> decide +kernel

/-- **The key heads' `+z` labels** are the keyed returns' spelled `tailEdge 0`. -/
theorem spell_head (side : Fin 4) (odd : Bool) (key : Key) :
    Tile.Construction.Family.SelectSpelling.spell side (odd, (keyId key, [])) =
      Tile.Construction.Family.SelectKeyedRoute.spell side odd key (.tailEdge 0) := by
  have htoString : ∀ s : String, toString s = s := fun _ => rfl
  obtain ⟨h0, hB, hF⟩ := tailText_ok odd key
  change Tile.Construction.Family.SelectSpelling.sideSpell side
    ((Tile.Construction.Family.SelectSpelling.nativeSpell? odd (keyId key, [])).getD _) = _
  rw [nativeSpell_zero odd (keyId key) false _ (tail_template odd key), Option.getD_some,
    Tile.Construction.Select.SpellInj.side_tail side _ h0 hB hF]
  unfold Tile.Construction.Family.SelectKeyedRoute.spell
  simp only [htoString]
  rw [← show ("c43-r1-" : String) ++ "BF" = "c43-r1-BF" by decide]
  unfold tailText
  repeat rw [String.append_assoc]

/-! ### Launch labels: class `5` at the ALIGN and PACE start states -/

/-- The structural launch text between the side prefix and the station name. -/
def launchHead (p : Bool) : String :=
  ":" ++ "north[north17[base,lo[" ++ Tile.Construction.Family.SelectKeyedRoute.parityName p ++
      "," ++
    Tile.Construction.Family.SelectKeyedRoute.parityName p ++ ":k"

/-- The LU launch class `5` of the exporter's template table: arity one, the side-`0` prefix,
the structural head, the placeholder and `,3]]]` (one lookup per parity). -/
theorem launch_template (p : Bool) :
    (if p then Tile.Construction.Family.SelectSpelling.oddTemplates else
                Tile.Construction.Family.SelectSpelling.evenTemplates)[5]? =
      some (1, false, ("c43-r1-BF0" ++ launchHead p) ++ ("{0}" ++ ",3]]]")) := by
  cases p <;> decide +kernel

/-- The side-free string facts of the launch head: no `{`, `B`, `F`; nonempty. -/
theorem launchHead_ok (p : Bool) :
    Tile.Construction.Select.StoreSpelling.NoB (launchHead p) ∧
      0 < (launchHead p).utf8ByteSize := by
  cases p <;> decide +kernel

/-- The class-`5` label of parity `p` at station `s`, spelled, for every side. -/
theorem launch_spelled (side : Fin 4) (p : Bool) (s : Nat)
    (hs : s < Tile.Construction.Family.SelectSpelling.stationNames.size) :
    Tile.Construction.Family.SelectSpelling.spell side (p, (5, [s])) =
      "c43-r1-" ++ (("BF" ++ toString side.val) ++
        (launchHead p ++ (Tile.Construction.Family.SelectSpelling.stationNames[s] ++
            ",3]]]"))) := by
  unfold Tile.Construction.Family.SelectSpelling.spell
  rw [Tile.Construction.Select.StoreSpelling.nativeSpell_one_station p 5 s _ (launch_template p) hs,
    Option.getD_some]
  exact Tile.Construction.Select.StoreSpelling.spell_one_exact side (launchHead p) ",3]]]" _
    (launchHead_ok p).1 (by decide) (Tile.Construction.Select.StoreSpelling.stationName_noB s hs)
    (launchHead_ok p).2 (by decide)

/-- **The ALIGN/PACE launch labels**: the `-z` label `(5, [s])` of the LU of parity `p` at the
ALIGN (`s = 0`) / PACE (`s = 2`) start state is the launch of a return of parity `!p`. -/
theorem spell_launch (side : Fin 4) (p : Bool) :
    Tile.Construction.Family.SelectSpelling.spell side (p, (5, [0])) =
        Tile.Construction.Family.SelectKeyedRoute.launchSpell side (!p) .align ∧
      Tile.Construction.Family.SelectSpelling.spell side (p, (5, [2])) =
        Tile.Construction.Family.SelectKeyedRoute.launchSpell side (!p) .pace := by
  have htoString : ∀ s : String, toString s = s := fun _ => rfl
  obtain ⟨h0, hal⟩ := stationName_at stationNames_al
  obtain ⟨h2, hpa⟩ := stationName_at stationNames_pa
  rw [launch_spelled side p 0 h0, launch_spelled side p 2 h2, hal, hpa]
  unfold Tile.Construction.Family.SelectKeyedRoute.launchSpell
  simp only [htoString, Bool.not_not]
  unfold launchHead
  constructor <;> repeat rw [String.append_assoc]

end Spell

/-- The key head's `+z` face is `(key, [])`. -/
theorem head_face (side : Fin 4) (odd : Bool) (key : Key) :
    (cbpData side odd).head (keyId key) Tile.Construction.Family.SelectKeyedRoute.zp =
      some (keyId key, []) := by
  fin_cases side <;> cases odd <;> cases key <;> decide +kernel

/-- The key head's `+z` face is the spelled `tailEdge 0` of the keyed return of that key. -/
theorem head_zp (side : Fin 4) (odd : Bool) (key : Key) :
    ((cbpData side odd).head (keyId key) Tile.Construction.Family.SelectKeyedRoute.zp).map
        (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd, l)) =
      some (Tile.Construction.Family.SelectKeyedRoute.spell side odd key (.tailEdge 0)) := by
  rw [head_face, Option.map_some, spell_head]

/-- The first tail cell receives `tailEdge 0` on `-z`. -/
theorem tail0_zm :
    Tile.Construction.Passes.Out.BtermLiftJ.tileOf (.role (.tailRest 0))
      Tile.Construction.Family.SelectKeyedRoute.zm = some (.tailEdge 0) := by decide

/-- Every shape starts with the LU slot `(-1,1,1)`. -/
theorem slots_head (side : Fin 4) (odd b bp : Bool) :
    ((cbpData side odd).slots b bp).head? =
      some (Tile.Construction.Select.Select.pos (-1) 1 1, (cbpData side odd).luKind,
          Tile.Construction.Select.Select.Mode.plain) := by
  fin_cases side <;> cases odd <;> cases b <;> cases bp <;> decide +kernel

/-- The LU's `-z` face is the launch class at the source state. -/
theorem lu_face (side : Fin 4) (odd : Bool) :
    (cbpData side odd).luKind.face Tile.Construction.Family.SelectKeyedRoute.zm =
      some ((cbpData side odd).launchClass, [Tile.Construction.Select.Select.Sel.s]) := by
  fin_cases side <;> cases odd <;> decide +kernel

theorem launch_data (side : Fin 4) (odd : Bool) :
    (cbpData side odd).launchClass = 5 ∧
      (Tile.Construction.Align.Chain.sideTable side odd).alignStart = 0 ∧
      (Tile.Construction.Align.Chain.sideTable side odd).paceStart = 2 := by
  fin_cases side <;> cases odd <;> exact ⟨rfl, rfl, rfl⟩

/-- The ALIGN launch of a return of parity `odd` is the `-z` label of the opposite-parity LU at
the ALIGN start state. -/
theorem launch_align (side : Fin 4) (odd : Bool) :
    Tile.Construction.Family.SelectSpelling.spell side (!odd, ((cbpData side (!odd)).launchClass,
        [(Tile.Construction.Align.Chain.sideTable side (!odd)).alignStart])) =
      Tile.Construction.Family.SelectKeyedRoute.launchSpell side odd .align := by
  obtain ⟨h1, h2, -⟩ := launch_data side (!odd)
  rw [h1, h2, (spell_launch side (!odd)).1, Bool.not_not]

/-- The PACE launch, at the PACE start state. -/
theorem launch_pace (side : Fin 4) (odd : Bool) :
    Tile.Construction.Family.SelectSpelling.spell side (!odd, ((cbpData side (!odd)).launchClass,
        [(Tile.Construction.Align.Chain.sideTable side (!odd)).paceStart])) =
      Tile.Construction.Family.SelectKeyedRoute.launchSpell side odd .pace := by
  obtain ⟨h1, -, h3⟩ := launch_data side (!odd)
  rw [h1, h3, (spell_launch side (!odd)).2, Bool.not_not]

/-! ## 4. Geometry -/

theorem cbp_origin (side : Fin 4) (odd : Bool) (n : Nat) :
    (cbpData side odd).driver.origin n = Tile.Checker.TreeStock.pos (-32 * (n : Int)) 0 0 := by
  induction n with
  | zero =>
    change (0 : Position 3) = Tile.Checker.TreeStock.pos (-32 * (0 : Int)) 0 0
    funext axis
    fin_cases axis <;> simp [Tile.Checker.TreeStock.pos]
  | succ n ih =>
    change Position.translate (Tile.Construction.Select.Select.pos (-32) 0 0)
      ((cbpData side odd).driver.origin n) = _
    rw [ih]
    funext axis
    fin_cases axis <;>
      simp [Position.translate, Tile.Checker.TreeStock.pos,
          Tile.Construction.Select.Select.pos] <;> omega

theorem origin_val (side : Fin 4) (odd : Bool) (len c : Nat) (hc : c < len) :
    cbpStationOrigin side odd len c = Tile.Checker.TreeStock.pos (32 * (c : Int)) 0 0 := by
  simp only [cbpStationOrigin, cbp_origin]
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos] <;> omega

theorem origin_zero (side : Fin 4) (odd : Bool) (len : Nat) :
    cbpStationOrigin side odd len 0 = 0 := by
  simp only [cbpStationOrigin, Nat.sub_zero]
  funext axis
  simp [Position.translate]

theorem shift_place (f : NativeFrame) (v u : Position 3) :
    (f.shift v).place u = f.place (v + u) := by
  unfold NativeFrame.shift NativeFrame.place
  rw [QuarterTurn.rotatePosition_add]
  simp only [Position.translate]
  abel

theorem getElem_zero_of_eq {α : Type} {l : List α} {y : α} {rest : List α} (h : l = y :: rest)
    (hl : 0 < l.length) : l[0]'hl = y := by
  subst h; rfl

theorem getElem_map_eq {α β : Type} {l' : List β} {l : List α} {g : α → β} (e : l' = l.map g)
    (i : Nat) (h : i < l'.length) :
    l'[i]'h = g (l[i]'(by subst e; simpa using h)) := by
  subst e; simp

/-! ## 5. The head seam -/

/-- **(2) Head seam**: the extra tile (the key head at `(31,2,0)` of the last column) links the
first return cell `(0,2,1) + sh L` on its `+z` face. -/
theorem head_link {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion}
    {side : Fin 4} {odd : Bool} {start : Nat} (exit : CbpExit word side odd start) (f : NativeFrame)
    (hT : f.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) :
    SLink (f.place (Position.translate (cbpStationOrigin side odd word.bits.length exit.column.val)
          (Tile.Checker.TreeStock.pos 31 2 0)),
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd, l))
            ((cbpData side odd).head ((cbpData side odd).keyOf exit.trace.row.t))))
      (f.place (Tile.Construction.Passes.Out.BtermLiftJ.P
          ((0, 2, 1) + Tile.Construction.Passes.Out.BtermLiftJ.sh (word.bits.length - 1 + 1))),
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          (GlueLift.liftTile (Tile.Construction.Family.SelectKeyedRoute.spell side odd exit.key)
            (Tile.Construction.Passes.Out.BtermLiftJ.tileOf (.role (.tailRest 0))))) := by
  rw [← hT]
  refine frame_sLink f _ _ _ _ Tile.Construction.Family.SelectKeyedRoute.zm ?_
    (Tile.Construction.Family.SelectKeyedRoute.spell side odd exit.key (.tailEdge 0)) ?_ ?_
  · have hf := exit.final
    rw [origin_val side odd _ _ exit.column.isLt]
    show nbr (Tile.Construction.Passes.Out.BtermLiftJ.P _)
        Tile.Construction.Family.SelectKeyedRoute.zm = _
    rw [Tile.Construction.Passes.Out.BtermLiftJ.nbr_P]
    funext axis
    fin_cases axis <;>
      simp [Tile.Construction.Passes.Out.BtermLiftJ.P, Tile.Construction.Passes.Out.BtermLiftJ.mv,
        Tile.Construction.Passes.Out.BtermLiftJ.dv, Tile.Construction.Passes.Out.BtermLiftJ.sh,
        Position.translate, Tile.Checker.TreeStock.pos] <;> omega
  · rw [GlueLift.liftTile_apply, tail0_zm]; rfl
  · show ((cbpData side odd).head ((cbpData side odd).keyOf exit.trace.row.t)
      Tile.Construction.Family.SelectKeyedRoute.zp).map _ = _
    rw [exit.live]
    exact head_zp side odd exit.key

/-- **(1)+(2) The extra tile followed by the placed keyed return is a serial chain.** -/
theorem extra_return_serial {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion}
    {side : Fin 4} {odd : Bool} {start : Nat} (exit : CbpExit word side odd start) (f : NativeFrame)
    (hT : f.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) :
    Serial (placed f (exit.extraMoves ++ exit.returnMoves)) := by
  have hsplit : placed f (exit.extraMoves ++ exit.returnMoves) =
      placed f exit.extraMoves ++ placed f exit.returnMoves := List.map_append ..
  rw [hsplit]
  refine Serial.append (serial_singleton _) (return_serial exit f hT) ?_
  intro _ h2
  obtain ⟨C, hC⟩ := bodyM_cons (word.bits.length - 1)
  have hl : placed f exit.returnMoves =
      (f.place (Tile.Construction.Passes.Out.BtermLiftJ.P
          ((0, 2, 1) + Tile.Construction.Passes.Out.BtermLiftJ.sh (word.bits.length - 1 + 1))),
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          (GlueLift.liftTile (Tile.Construction.Family.SelectKeyedRoute.spell side odd exit.key)
            (Tile.Construction.Passes.Out.BtermLiftJ.tileOf (.role (.tailRest 0))))) ::
        C.map fun m => (f.place m.1, Tile.Construction.Frames.Frozen.tile
                        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          (GlueLift.liftTile (Tile.Construction.Family.SelectKeyedRoute.spell side odd exit.key)
              m.2)) := by
    rw [placed_returnMoves, hC]; rfl
  rw [getElem_zero_of_eq hl]
  exact head_link exit f hT

/-! ## 6. The launch seam -/

/-- **The last return cell launches**: for any tile `tb` whose `-z` face is the spelled launch,
the last placed return cell links `tb` at `(-1,18,1)` of the return frame. -/
theorem return_launch {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion}
    {side : Fin 4} {odd : Bool} {start : Nat} (exit : CbpExit word side odd start) (f : NativeFrame)
    (hT : f.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
        (tb : PhysicalTile 3 String)
    (htb : tb Tile.Construction.Family.SelectKeyedRoute.zm =
      some (Tile.Construction.Family.SelectKeyedRoute.launchSpell side odd exit.key))
    (i : Nat) (hi : i + 1 = (placed f exit.returnMoves).length) :
    SLink ((placed f exit.returnMoves)[i]'(by omega))
      (f.place (Tile.Construction.Passes.Out.BtermLiftJ.P
          ((0, 18, 1) + Tile.Construction.Passes.Out.BtermLiftJ.sh 0)),
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
            tb) := by
  have hlen : (placed f exit.returnMoves).length =
      (Tile.Construction.Passes.Out.BtermLiftJ.bodyM (word.bits.length - 1)).length := by
    rw [placed_returnMoves, List.length_map]
  rw [getElem_map_eq (placed_returnMoves exit f) i]
  obtain ⟨h1, h2⟩ := body_last (word.bits.length - 1) i (by omega)
  have := frame_sLink f
    ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM (word.bits.length - 1))[i]'(by omega)).1
    (Tile.Construction.Passes.Out.BtermLiftJ.P ((0, 18, 1) +
        Tile.Construction.Passes.Out.BtermLiftJ.sh 0))
    (GlueLift.liftTile (Tile.Construction.Family.SelectKeyedRoute.spell side odd exit.key)
      ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM (word.bits.length - 1))[i]'(by omega)).2) tb
    Tile.Construction.Family.SelectKeyedRoute.zm
    (by rw [← h1]; exact nbr_nbr_opposite _ Tile.Construction.Family.SelectKeyedRoute.zp)
    (Tile.Construction.Family.SelectKeyedRoute.launchSpell side odd exit.key) htb
    (show (GlueLift.liftTile (Tile.Construction.Family.SelectKeyedRoute.spell side odd exit.key)
      ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM (word.bits.length - 1))[i]'(by omega)).2)
        Tile.Construction.Family.SelectKeyedRoute.zp = _ by rw [GlueLift.liftTile_apply, h2]; rfl)
  rw [hT] at this
  exact this

/-- The next phase's start-state label is the launch of this phase's key. -/
theorem next_launch_label (root : Root) (phase next : Fin (root.content.n + 1))
    (hstep : next.val = phase.val + 1) :
    Tile.Construction.Family.SelectSpelling.spell root.side (root.phaseParity next.val,
        ((cbpData root.side (root.phaseParity next.val)).launchClass, [root.phaseStart next.val])) =
      Tile.Construction.Family.SelectKeyedRoute.launchSpell root.side (root.phaseParity phase.val)
        (root.phaseKey phase.val) := by
  have hn : phase.val + 1 ≤ root.content.n := by have := next.isLt; omega
  rw [hstep]
  have hpar : root.phaseParity (phase.val + 1) = !root.phaseParity phase.val := rfl
  have hT : Tile.Construction.Align.Chain.phaseT root.side root.parity (phase.val + 1) =
      Tile.Construction.Align.Chain.sideTable root.side (!root.phaseParity phase.val) := rfl
  simp only [Root.phaseStart, Root.phaseKey, Tile.Construction.Select.Select.BFTable.phaseStart,
    hT, hpar]
  split_ifs <;>
    first
    | exact launch_align root.side (root.phaseParity phase.val)
    | exact launch_pace root.side (root.phaseParity phase.val)
    | omega

/-- **(3) Phase seam**: the last cell of the keyed return of phase `phase` links the LU
`(-1,1,1)` of column `0` of phase `phase + 1` (frame shifted `(0,17,0)`, parity flipped). -/
theorem phase_seam (root : Root) (phase next : Fin (root.content.n + 1))
    (hstep : next.val = phase.val + 1)
    (c : Fin (root.phaseWord next.val).bits.length) (hc : c.val = 0) (i : Nat)
    (hi : i + 1 = (placed (root.phaseFrame phase.val)
      (SourcePiece.cbpReturn root phase (phaseExit root phase) rfl).moves).length)
    (h0 : 0 < (placed (root.phaseFrame next.val)
      (SourcePiece.cbpStation root next c (phaseTrace root next c)).moves).length) :
    SLink ((placed (root.phaseFrame phase.val)
        (SourcePiece.cbpReturn root phase (phaseExit root phase) rfl).moves)[i]'(by omega))
      ((placed (root.phaseFrame next.val)
        (SourcePiece.cbpStation root next c (phaseTrace root next c)).moves)[0]'h0) := by
  obtain ⟨rest, hslots⟩ := List.head?_eq_some_iff.mp (slots_head root.side
    (root.phaseParity next.val) (phaseTrace root next c).row.b (phaseTrace root next c).row.bp)
  obtain ⟨tl, hl⟩ : ∃ tl, placed (root.phaseFrame next.val)
      (SourcePiece.cbpStation root next c (phaseTrace root next c)).moves =
      ((root.phaseFrame next.val).place (Position.translate
          (cbpStationOrigin root.side (root.phaseParity next.val)
              (root.phaseWord next.val).bits.length
            c.val) (Tile.Construction.Select.Select.pos (-1) 1 1)),
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
            root.side)
          (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell root.side
            (root.phaseParity next.val, l))
            ((cbpData root.side (root.phaseParity next.val)).tile
              (cbpData root.side (root.phaseParity next.val)).luKind
                  (phaseTrace root next c).row))) ::
        tl := by
    refine ⟨?_, ?_⟩
    rotate_left
    show List.map _ (List.map _ _) = _
    rw [hslots]
    rfl
  rw [getElem_zero_of_eq hl]
  have hpos : (root.phaseFrame next.val).place (Position.translate
      (cbpStationOrigin root.side (root.phaseParity next.val) (root.phaseWord next.val).bits.length
        c.val) (Tile.Construction.Select.Select.pos (-1) 1 1)) =
      (root.phaseFrame phase.val).place (Tile.Construction.Passes.Out.BtermLiftJ.P
        ((0, 18, 1) + Tile.Construction.Passes.Out.BtermLiftJ.sh 0)) := by
    rw [hc, origin_zero]
    simp only [Root.phaseFrame, shift_place]
    congr 1
    funext axis
    fin_cases axis <;>
      simp [Tile.Construction.Passes.Out.BtermLiftJ.P, Tile.Construction.Passes.Out.BtermLiftJ.sh,
        Position.translate, Tile.Checker.TreeStock.pos, Tile.Construction.Select.Select.pos,
            hstep] <;> omega
  rw [hpos]
  refine return_launch (phaseExit root phase) (root.phaseFrame phase.val) root.frame_eq _ ?_ i hi
  have hs : (phaseTrace root next c).row.s = root.phaseStart next.val := by
    rw [(phaseTrace root next c).source_eq]
    simp only [phaseTrace, Tile.Construction.Transport.TrunkTraces.scanColumn, hc, List.take_zero]
    rfl
  rw [GlueLift.liftTile_apply, Tile.Construction.Select.Select.Data.tile_apply, lu_face]
  show some (Tile.Construction.Family.SelectSpelling.spell root.side (root.phaseParity next.val,
      ((cbpData root.side (root.phaseParity next.val)).launchClass,
        [(phaseTrace root next c).row.s]))) = _
  rw [hs, next_launch_label root phase next hstep]
  rfl


/-! ## 7. The FUP seam (last phase) -/

theorem parAt_succ : ∀ (p : Bool) (k : Nat),
    Tile.Construction.Passes.Fup.Stage.parAt p (k + 1) =
        !Tile.Construction.Passes.Fup.Stage.parAt p k
  | p, 0 => rfl
  | p, k + 1 => by
    show Tile.Construction.Passes.Fup.Stage.parAt (!p) (k + 1) =
        !Tile.Construction.Passes.Fup.Stage.parAt (!p) k
    exact parAt_succ (!p) k

theorem passParity_eq_parAt (p : Bool) :
    ∀ k : Nat, Tile.Construction.Align.PaceJ.passParity p k =
        Tile.Construction.Passes.Fup.Stage.parAt p (k + 1)
  | 0 => rfl
  | k + 1 => by
    rw [Tile.Construction.Align.PaceJ.passParity_succ, passParity_eq_parAt p k]
    exact (parAt_succ p (k + 1)).symm

/-- The first FUP pass has the parity opposite to the last dispatch phase. -/
theorem fupParity_zero (root : Root) :
    root.fupParity 0 = !root.phaseParity root.content.n := by
  show Tile.Construction.Passes.Fup.Stage.parAt root.parity (root.content.n + 2) = _
  rw [parAt_succ, Root.phaseParity, passParity_eq_parAt]

/-- The first entry of the first FUP station reading `1`: the LU `(-1,1,1)`. -/
theorem fup_first (p : Bool) :
    (Tile.Construction.Passes.Fup.Tables.stationTable 0 p true).head? =
      some ((-1), 1, 1, if p then 433 else 0) := by
  rw [Tile.Construction.Passes.Fup.Tables.stationTable_head 0 p true]
  cases p <;> rfl

/-- The FUP.1 LU's `-z` label is the FUP-key launch of the opposite parity. -/
theorem fup_lu (side : Fin 4) (p : Bool) :
    (GlueLift.liftTile (Tile.Construction.Passes.Fup.String.labelName side)
      (Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt (if p then 433 else 0)))
        Tile.Construction.Family.SelectKeyedRoute.zm =
      some (Tile.Construction.Family.SelectKeyedRoute.launchSpell side (!p) .fup) := by
  rw [GlueLift.liftTile_apply]
  cases p
  · have h : Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt
        (if false = true then 433 else 0) Tile.Construction.Family.SelectKeyedRoute.zm =
          some ⟨3, by decide⟩ :=
      Tile.Construction.Passes.Fup.FanTables.lu_zm .even
    rw [h]
    fin_cases side <;> decide +kernel
  · have h : Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt
        (if true = true then 433 else 0) Tile.Construction.Family.SelectKeyedRoute.zm =
          some ⟨434, by decide⟩ :=
      Tile.Construction.Passes.Fup.FanTables.lu_zm .odd
    rw [h]
    fin_cases side <;> decide +kernel

theorem outerFrame_eq (side : Fin 4) : Tile.Construction.Passes.Fup.String.outerFrame side =
    Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side := by
  fin_cases side <;> rfl

theorem stationOrigin_zero {L : Type} (D : Tile.Construction.Passes.Driver.Driver 3 L) (len : Nat) :
    Tile.Construction.Passes.Out.OutgoingSource.stationOrigin D len 0 = 0 := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.stationOrigin, Nat.sub_zero]
  funext axis
  simp [Position.translate]

/-- **(3') FUP seam**: the last cell of the keyed return of the last phase links the LU
`(-1,1,1)` of column `0` of the first FUP pass (frame shifted `(0,17,0)`, parity flipped; the
FUP-key launch is the FUP.1 LU's `-z` label). -/
theorem fup_seam (root : Root) (phase : Fin (root.content.n + 1))
    (hlast : phase.val = root.content.n)
    (c : Fin (root.fupWord 0).bits.length) (hc : c.val = 0) (i : Nat)
    (hi : i + 1 = (placed (root.phaseFrame phase.val)
      (SourcePiece.cbpReturn root phase (phaseExit root phase) rfl).moves).length)
    (h0 : 0 < (placed (root.fupFrame 0) (SourcePiece.fupStation root 0 c).moves).length) :
    SLink ((placed (root.phaseFrame phase.val)
        (SourcePiece.cbpReturn root phase (phaseExit root phase) rfl).moves)[i]'(by omega))
      ((placed (root.fupFrame 0) (SourcePiece.fupStation root 0 c).moves)[0]'h0) := by
  have hb : ∀ (k : Nat) (hk : k < (root.fupWord 0).bits.length), k = 0 →
      (root.fupWord 0).bits[k]'hk = true := by
    rintro k hk rfl; rfl
  obtain ⟨rest, hrest⟩ := List.head?_eq_some_iff.mp (fup_first (root.fupParity 0))
  obtain ⟨tl, hl⟩ : ∃ tl, placed (root.fupFrame 0) (SourcePiece.fupStation root 0 c).moves =
      ((root.fupFrame 0).place (Position.translate
          (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
            (Tile.Construction.Passes.Fup.All.fupDriver (root.fupParity 0))
                (root.fupWord 0).bits.length c.val)
          (Tile.Construction.Passes.Fup.PieceGenerated.cellPos ((-1), 1, 1))),
        Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupTile root.side
          (Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt
            (if root.fupParity 0 then 433 else 0))) :: tl := by
    refine ⟨?_, ?_⟩
    rotate_left
    show List.map _ (List.map _ (Tile.Construction.Passes.Fup.Tables.stationTable 0
      (root.fupParity 0) ((root.fupWord 0).bits[c.val]'c.isLt))) = _
    rw [hb c.val c.isLt hc, hrest]
    rfl
  rw [getElem_zero_of_eq hl]
  have hpos : (root.fupFrame 0).place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
        (Tile.Construction.Passes.Fup.All.fupDriver (root.fupParity 0)) (root.fupWord 0).bits.length
            c.val)
      (Tile.Construction.Passes.Fup.PieceGenerated.cellPos ((-1), 1, 1))) =
      (root.phaseFrame phase.val).place (Tile.Construction.Passes.Out.BtermLiftJ.P
        ((0, 18, 1) + Tile.Construction.Passes.Out.BtermLiftJ.sh 0)) := by
    rw [hc, stationOrigin_zero]
    simp only [Root.fupFrame, Root.fupFirstFrame, Root.phaseFrame, shift_place]
    congr 1
    funext axis
    fin_cases axis <;>
      simp [Tile.Construction.Passes.Out.BtermLiftJ.P, Tile.Construction.Passes.Out.BtermLiftJ.sh,
        Position.translate, Tile.Checker.TreeStock.pos, Tile.Construction.Passes.Fup.Stage.ofsAt,
            hlast] <;> omega
  rw [hpos]
  unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupTile
  rw [outerFrame_eq]
  refine return_launch (phaseExit root phase) (root.phaseFrame phase.val) root.frame_eq _ ?_ i hi
  have hkey : (phaseExit root phase).key = .fup := by
    show root.phaseKey phase.val = _
    have := root.chosen.isLt
    simp only [Root.phaseKey, hlast]
    split_ifs <;> first | rfl | omega
  rw [fup_lu, hkey, fupParity_zero, Bool.not_not, hlast]

end Tile.Construction.Return.KeyedReturnLinks

#print axioms Tile.Construction.Return.KeyedReturnLinks.return_serial
#print axioms Tile.Construction.Return.KeyedReturnLinks.body_last
#print axioms Tile.Construction.Return.KeyedReturnLinks.spell_head
#print axioms Tile.Construction.Return.KeyedReturnLinks.spell_launch
#print axioms Tile.Construction.Return.KeyedReturnLinks.head_zp
#print axioms Tile.Construction.Return.KeyedReturnLinks.slots_head
#print axioms Tile.Construction.Return.KeyedReturnLinks.launch_align
#print axioms Tile.Construction.Return.KeyedReturnLinks.launch_pace
#print axioms Tile.Construction.Return.KeyedReturnLinks.head_link
#print axioms Tile.Construction.Return.KeyedReturnLinks.extra_return_serial
#print axioms Tile.Construction.Return.KeyedReturnLinks.return_launch
#print axioms Tile.Construction.Return.KeyedReturnLinks.phase_seam
#print axioms Tile.Construction.Return.KeyedReturnLinks.fup_lu
#print axioms Tile.Construction.Return.KeyedReturnLinks.fup_seam
