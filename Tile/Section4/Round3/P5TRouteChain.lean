/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.P5TRouteChainReceiver
import Tile.Section4.Round3.P5TRouteCore
import Tile.Section4.Round3.P5TSim
import Tile.Section4.Round3.PassDriverChain
import Tile.Section4.Round3.ChainRef
import Tile.Section4.Round3.P5LawU

set_option autoImplicit false

namespace Tile.Section4.Round3.P5TRouteChain

-- Definitions over the Q6ser reader templates (proof data, noncomputable).
noncomputable section

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.Q6serGen
open Tile.Section4.Round3.P5TRouteChainWire
open Tile.Section4.Round3.P5TRouteChainTyped
open Tile.Section4.Round3.P5TRouteChainReceiver
open Tile.Section4.Round3.Q6StructuralReturn (xm xp ym yp zm zp)

abbrev NumTile := PhysicalTile 3 Q6serGen.Label
abbrev NumMove := PhysicalMove 3 Q6serGen.Label
abbrev StrMove := PhysicalMove 3 String
abbrev Cell := PassDriverChain.Cell
abbrev Entry := PassDriverChain.Entry

/-- The old numeric tile renamed to its source String spelling.  This is used
only in occurrence correspondence proofs, never as the definition of the
structural route. -/
def liftN (t : NumTile) : PhysicalTile 3 String :=
  GlueLift.liftTile Tile.Section4.U4.Z10BString.labelName t

/-- A structural route occurrence records its cell and semantic node. -/
structure Ann where
  pos : Position 3
  node : Node

/-- Physical move represented by an annotated occurrence. -/
def Ann.move (a : Ann) : StrMove := (a.pos, nodeTile a.node)

/-- One intrinsic structural CHAIN piece. -/
def pmA (x : CKind × ℤ) : List Ann :=
  List.zipWith
    (fun c r =>
      { pos := PassDriverChain.cellPos
          (PassDriverChain.addCell (PassDriverChain.col x.2) c)
        node := .role r })
    ((chainTmpl x.1).map PassDriverChain.Entry.cell)
    (G1P5ChainStock.roles x.1)

/-- Structural annotated route of a piece list. -/
def routeA : List (CKind × ℤ) → List Ann
  | [] => []
  | x :: xs => pmA x ++ routeA xs

/-- The eight source pieces, excluding `X`. -/
def chainPieces (n m : ℕ) : List (CKind × ℤ) :=
  (.P, (n : ℤ) + 2) :: (.F, (n : ℤ) + 1) ::
    (PassDriverChain.mtail n ++
      (PassDriverChain.qtail 2 n ++ PassDriverChain.wtail n m))

/-- The intrinsic source CHAIN walk. -/
def walkA (n m : ℕ) : List Ann := routeA (chainPieces n m)
def walkMovesT (n m : ℕ) : List StrMove := (walkA n m).map Ann.move

/-- First semantic node of each kind. -/
def headNode : CKind → Node
  | .P => .role (.inl (.inl ⟨.tail, ⟨0, by decide⟩⟩))
  | .F => .role (.inl (.inl ⟨.lowerFirst, ⟨0, by decide⟩⟩))
  | .M => .role (.inl (.inl ⟨.lowerMiddle, ⟨0, by decide⟩⟩))
  | .HE => .role (.inl (.inl ⟨.head, ⟨0, by decide⟩⟩))
  | .Q => .role (.inr (.inl (.middle ⟨0, by decide⟩)))
  | .TC => .role (.inr (.inl (.terminal ⟨0, by decide⟩)))
  | .W => .role (.inr (.inr (.west ⟨0, by decide⟩)))
  | .HS => .role (.inr (.inr (.head ⟨0, by decide⟩)))
  | .X => .exit

/-- Annotated first move of a kind at column `c`. -/
def headA (k : CKind) (c : ℤ) : Ann :=
  { pos := PassDriverChain.cellPos
      (PassDriverChain.addCell (PassDriverChain.col c)
        (PassDriverChain.headE k).cell)
    node := headNode k }

/-- Corrected final move. -/
def exitA (n m : ℕ) : Ann := headA .X ((n : ℤ) - m)
def exitT (n m : ℕ) : StrMove := (exitA n m).move

/-- Real external CHAIN blockers. -/
abbrev chainBlockers (n m : ℕ) : Finset (Position 3) :=
  PassDriverChain.blockerSet n m

/-! ## Correct integer-column inequalities -/

theorem west_column_bounds (n m j : ℕ) (hj : j ≤ m) :
    (n : ℤ) - m ≤ (n : ℤ) - j ∧ (n : ℤ) - j ≤ n := by
  omega

theorem mark_column_bounds (n m j : ℕ) (hj : j ≤ m) :
    (n : ℤ) - m + 1 ≤ (n : ℤ) + 1 - j ∧
      (n : ℤ) + 1 - j ≤ n + 1 := by
  omega

theorem west_column_nonnegative_of_valid
    (n m : ℕ) (hm : m ≤ n) : 0 ≤ (n : ℤ) - m := by
  omega

/-! ## Occurrence alignment -/

/-- A numeric walk occurrence and an annotated source occurrence arise from
one entry and one source role of a non-`X` template. -/
def WalkRel (u : NumMove) (a : Ann) : Prop :=
  ∃ k c e r,
    k ≠ .X ∧ e ∈ chainTmpl k ∧
    u = PassDriverChain.dec
      (PassDriverChain.atE (PassDriverChain.col c) e) ∧
    a.pos = u.1 ∧ a.node = .role r ∧
    liftN (PassDriverChain.dec e).2 = G1P5ChainStock.faces r

/-- Relation needed for a possible next occurrence. -/
def NodeRel (u : NumMove) (a : Ann) : Prop :=
  a.pos = u.1 ∧ liftN u.2 = nodeTile a.node

private theorem forall₂_append
    {α β : Type} {R : α → β → Prop}
    {as cs : List α} {bs ds : List β}
    (h₁ : List.Forall₂ R as bs) (h₂ : List.Forall₂ R cs ds) :
    List.Forall₂ R (as ++ cs) (bs ++ ds) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons h hs ih => exact List.Forall₂.cons h ih

/-- Pointwise alignment of one non-`X` piece. -/
private theorem piece_alignment_aux (k : CKind) (c : ℤ) (hk : k ≠ .X) :
    ∀ (es : List Entry) (rs : List G1P5ChainStock.Role),
      es.map (fun e => liftN (PassDriverChain.dec e).2) =
        rs.map G1P5ChainStock.faces →
      (∀ e ∈ es, e ∈ chainTmpl k) →
      List.Forall₂ WalkRel
        (PassDriverChain.mv
          (PassDriverChain.atL (PassDriverChain.col c) es))
        (List.zipWith
          (fun x r =>
            { pos := PassDriverChain.cellPos
                (PassDriverChain.addCell (PassDriverChain.col c) x)
              node := .role r })
          (es.map PassDriverChain.Entry.cell) rs)
  | [], [], _, _ => List.Forall₂.nil
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | e :: es, r :: rs, h, hmem => by
      simp only [List.map_cons, List.cons.injEq] at h
      change List.Forall₂ WalkRel
        (PassDriverChain.dec
            (PassDriverChain.atE (PassDriverChain.col c) e) ::
          PassDriverChain.mv
            (PassDriverChain.atL (PassDriverChain.col c) es))
        ({ pos := PassDriverChain.cellPos
              (PassDriverChain.addCell (PassDriverChain.col c) e.cell)
           node := .role r } ::
          List.zipWith
            (fun x r =>
              { pos := PassDriverChain.cellPos
                  (PassDriverChain.addCell (PassDriverChain.col c) x)
                node := .role r })
            (es.map PassDriverChain.Entry.cell) rs)
      apply List.Forall₂.cons
      · exact ⟨k, c, e, r, hk, hmem e (by simp), rfl, rfl, rfl, h.1⟩
      · exact piece_alignment_aux k c hk es rs h.2
          (fun x hx => hmem x (List.mem_cons_of_mem _ hx))

/-- One complete source piece is aligned with the numeric piece. -/
theorem piece_alignment (x : CKind × ℤ) (hx : x.1 ≠ .X) :
    List.Forall₂ WalkRel (PassDriverChain.pm x) (pmA x) := by
  unfold PassDriverChain.pm pmA
  apply piece_alignment_aux x.1 x.2 hx
  · exact G1P5ChainStock.chain_source x.1 hx
  · intro e he
    exact he

private theorem mtail_ne_X (n : ℕ) :
    ∀ x ∈ PassDriverChain.mtail n, x.1 ≠ .X := by
  induction n with
  | zero => simp [PassDriverChain.mtail]
  | succ n ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact ih x hx

private theorem qtail_ne_X (n : ℕ) (c : ℤ) :
    ∀ x ∈ PassDriverChain.qtail c n, x.1 ≠ .X := by
  induction n generalizing c with
  | zero => simp [PassDriverChain.qtail]
  | succ n ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact ih (c + 1) x hx

private theorem wtail_ne_X (n : ℕ) (c : ℤ) :
    ∀ x ∈ PassDriverChain.wtail c n, x.1 ≠ .X := by
  induction n generalizing c with
  | zero => simp [PassDriverChain.wtail]
  | succ n ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact ih (c - 1) x hx

theorem chainPieces_ne_X (n m : ℕ) :
    ∀ x ∈ chainPieces n m, x.1 ≠ .X := by
  intro x hx
  simp only [chainPieces, List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | rfl | hx | hx | hx
  · simp
  · simp
  · exact mtail_ne_X n x hx
  · exact qtail_ne_X n 2 x hx
  · exact wtail_ne_X m n x hx

/-- Alignment concatenates over a source piece list. -/
theorem route_alignment : ∀ pieces : List (CKind × ℤ),
    (∀ x ∈ pieces, x.1 ≠ .X) →
    List.Forall₂ WalkRel
      (PassDriverChain.route pieces) (routeA pieces)
  | [], _ => List.Forall₂.nil
  | x :: xs, h => by
      change List.Forall₂ WalkRel
        (PassDriverChain.pm x ++ PassDriverChain.route xs)
        (pmA x ++ routeA xs)
      exact forall₂_append
        (piece_alignment x (h x List.mem_cons_self))
        (route_alignment xs
          (fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-- Whole exit-free walk alignment. -/
theorem walk_alignment (n m : ℕ) :
    List.Forall₂ WalkRel
      (PassDriverChain.walkMoves n m) (walkA n m) := by
  exact route_alignment (chainPieces n m) (chainPieces_ne_X n m)

/-- A walk relation contains the simpler next-node relation. -/
theorem WalkRel.nodeRel {u : NumMove} {a : Ann} (h : WalkRel u a) : NodeRel u a := by
  obtain ⟨k, c, e, r, -, -, rfl, hpos, hnode, htile⟩ := h
  refine ⟨hpos, ?_⟩
  rw [hnode]
  change liftN
      (PassDriverChain.dec
        (PassDriverChain.atE (PassDriverChain.col c) e)).2 =
    G1P5ChainStock.faces r
  rw [PassDriverChain.dec_atE]
  exact htile

/-- The first role of each source piece is the source spelling of its numeric
head.  The eight non-`X` cases use `chain_source`; the ninth is the exact LU
bridge `initial_lu_spell`. -/
theorem head_rel (k : CKind) (c : ℤ) :
    NodeRel
      (PassDriverChain.dec
        (PassDriverChain.atE (PassDriverChain.col c)
          (PassDriverChain.headE k)))
      (headA k c) := by
  constructor
  · rfl
  · rw [PassDriverChain.dec_atE]
    change liftN (PassDriverChain.dec (PassDriverChain.headE k)).2 =
      nodeTile (headNode k)
    cases k with
    | X =>
        rw [PassDriverChain.headE_X]
        simpa [headNode, nodeTile, liftN, exitTileT,
          ProbeLu.sourceParity, PassDriverChain.dec,
          Tile.Checker.TreeStock.Stock.decode,
          PassDriverChain.ent, PassDriverProbe.luTile, PassDriverQ6ser.tileOf] using
          ProbeLu.initial_lu_spell .even false
    | P =>
        have h := congrArg List.head?
          (G1P5ChainStock.chain_source .P (by decide))
        simpa [headNode, nodeTile, liftN, PassDriverChain.headE, chainTmpl] using
          Option.some.inj h
    | F =>
        have h := congrArg List.head?
          (G1P5ChainStock.chain_source .F (by decide))
        simpa [headNode, nodeTile, liftN, PassDriverChain.headE, chainTmpl] using
          Option.some.inj h
    | M =>
        have h := congrArg List.head?
          (G1P5ChainStock.chain_source .M (by decide))
        simpa [headNode, nodeTile, liftN, PassDriverChain.headE, chainTmpl] using
          Option.some.inj h
    | HE =>
        have h := congrArg List.head?
          (G1P5ChainStock.chain_source .HE (by decide))
        simpa [headNode, nodeTile, liftN, PassDriverChain.headE, chainTmpl] using
          Option.some.inj h
    | Q =>
        have h := congrArg List.head?
          (G1P5ChainStock.chain_source .Q (by decide))
        simpa [headNode, nodeTile, liftN, PassDriverChain.headE, chainTmpl] using
          Option.some.inj h
    | TC =>
        have h := congrArg List.head?
          (G1P5ChainStock.chain_source .TC (by decide))
        simpa [headNode, nodeTile, liftN, PassDriverChain.headE, chainTmpl] using
          Option.some.inj h
    | W =>
        have h := congrArg List.head?
          (G1P5ChainStock.chain_source .W (by decide))
        simpa [headNode, nodeTile, liftN, PassDriverChain.headE, chainTmpl] using
          Option.some.inj h
    | HS =>
        have h := congrArg List.head?
          (G1P5ChainStock.chain_source .HS (by decide))
        simpa [headNode, nodeTile, liftN, PassDriverChain.headE, chainTmpl] using
          Option.some.inj h

/-- Numeric/source relation of the appended exit. -/
theorem exit_rel (n m : ℕ) :
    NodeRel (PassDriverChain.exitMove n m) (exitA n m) := by
  unfold PassDriverChain.exitMove exitA
  exact head_rel .X ((n : ℤ) - m)

/-! ## A numeric empty lateral fibre forces a blank source face -/

private theorem code_ne_zero_of_face
    {e : Entry} {d : Direction 3} {g : Q6serGen.Label}
    (h : (PassDriverChain.dec e).2 d = some g) :
    (Q6serGen.stock.rowAt e.2.2.2).code d ≠ 0 := by
  intro hz
  change Q6serGen.stock.tileAt (N := Q6serGen.labelCount)
      e.2.2.2 d = some g at h
  unfold Tile.Checker.TreeStock.Stock.tileAt
    Tile.Checker.TreeStock.TileRow.toPhysical at h
  rw [hz] at h
  simp [Tile.Checker.TreeStock.decodePort] at h

/-- This is where the numeric whole-stock certificate is used only negatively:
if its indexed fibre is empty, a CHAIN source occurrence has no label there. -/
theorem numeric_face_none_of_empty
    {u : NumMove} {a : Ann} {d : Direction 3}
    (hrel : WalkRel u a)
    (hempty : indexedIncoming P5LawU.refP5 PassDriverChain.idx u.2 d = ∅) :
    u.2 d = none := by
  cases hu : u.2 d with
  | none => rfl
  | some g =>
      obtain ⟨k, c, e, r, hk, he, huDef, -, -, -⟩ := hrel
      have hsnd :
          (PassDriverChain.dec
            (PassDriverChain.atE (PassDriverChain.col c) e)).2 =
            (PassDriverChain.dec e).2 := by
        rw [PassDriverChain.dec_atE]
        rfl
      have hbase : (PassDriverChain.dec e).2 d = some g := by
        rw [huDef, hsnd] at hu
        exact hu
      have hcode := code_ne_zero_of_face hbase
      obtain ⟨t, ht⟩ :=
        ChainRef.chain_nonblank_reference_receiver
          k e he d hcode
      have ht' : t ∈ incomingTiles P5LawU.refP5 u.2 d := by
        rw [huDef, hsnd]
        simpa [PassDriverChain.dec, PassDriverChain.ent,
          PassDriverQ6ser.tileOf,
          Tile.Checker.TreeStock.Stock.decode] using ht
      have hempty' : incomingTiles P5LawU.refP5 u.2 d = ∅ := by
        rw [← indexedIncoming_eq_incomingTiles
          P5LawU.refP5 PassDriverChain.idx P5LawU.idx_checkRef]
        exact hempty
      rw [hempty'] at ht'
      simp at ht'

/-! ## Lift one checked local step -/

/-- Lift one numeric local row to the exact structural receiver stock.  The
input-side neighbour is the one piece-entry blocker (initially) or the previous
route cell (recursively). -/
theorem lift_local
    (S : System 3 String)
    (hstock : S.tileSet = chainExitStock)
    (hstrength : ∀ l, 0 < S.glue.strength l)
    {occ : Finset (Position 3)}
    {curN nextN : NumMove} {curA nextA : Ann}
    {out : Direction 3}
    (hcur : WalkRel curN curA)
    (hnext : NodeRel nextN nextA)
    (hinput : nbr curA.pos (nodeInF curA.node) ∈ occ)
    (hN : LocalStepOK P5LawU.refP5 PassDriverChain.idx occ
      ⟨curN, out, nextN⟩) :
    LocalStepOK S (canonicalIndex S.tileSet) occ
      ⟨curA.move, out, nextA.move⟩ ∧
      nodeInF nextA.node = out.opposite := by
  have hcurRel := hcur
  obtain ⟨k, c, e, r, hk, he, hcurN, hcurPos, hcurNode, htile0⟩ := hcur
  obtain ⟨hnextPos, hnextTile⟩ := hnext
  obtain ⟨hadj, hfresh, hforward, hlateral⟩ := hN
  have hcurTile : liftN curN.2 = G1P5ChainStock.faces r := by
    rw [hcurN, PassDriverChain.dec_atE]
    exact htile0
  have hmemI : nextN.2 ∈ indexedIncoming P5LawU.refP5
      PassDriverChain.idx curN.2 out := by
    rw [hforward]
    exact Finset.mem_singleton_self _
  have hmem : nextN.2 ∈ incomingTiles P5LawU.refP5 curN.2 out := by
    rw [← indexedIncoming_eq_incomingTiles
      P5LawU.refP5 PassDriverChain.idx P5LawU.idx_checkRef]
    exact hmemI
  obtain ⟨-, hb⟩ := mem_incomingTiles.mp hmem
  obtain ⟨g, hnextG, hcurG, -⟩ :=
    (GluePhysics.bond_pos_iff P5LawU.refP5.glue _ _).mp hb
  have hcurS : G1P5ChainStock.faces r out =
      some (Tile.Section4.U4.Z10BString.labelName g) := by
    rw [← hcurTile]
    change (curN.2 out).map Tile.Section4.U4.Z10BString.labelName = _
    rw [hcurG]
    rfl
  rw [faces_eq] at hcurS
  change (TW r out).map spellW = some (Tile.Section4.U4.Z10BString.labelName g) at hcurS
  obtain ⟨w, hwface, hspell⟩ := Option.map_eq_some_iff.mp hcurS
  have hnotInput : ¬ (out = inF r ∧ w = inW r) := by
    rintro ⟨hout, -⟩
    apply hfresh
    rw [← hadj, ← hcurPos, hout]
    simpa [hcurNode, nodeInF] using hinput
  have hout : (out, w) ∈ outs r := by
    rcases ioT_cases (inF r) (inW r) (outs r) out w hwface with h | h
    · exact False.elim (hnotInput h)
    · exact h
  obtain ⟨q, hrecv, hwire, hface⟩ := output_target hout
  have hnextS : nodeTile nextA.node out.opposite =
      some (Tile.Section4.U4.Z10BString.labelName g) := by
    rw [← hnextTile]
    change (nextN.2 out.opposite).map Tile.Section4.U4.Z10BString.labelName = _
    rw [hnextG]
    rfl
  have hnextW : nodeTile nextA.node (nodeInF q) = some (spellW w) := by
    rw [hface]
    simpa [hspell] using hnextS
  have hnodeNext : nextA.node = q :=
    node_eq_of_receiver_face hrecv hnextW
  have hprod : G1P5ChainStock.faces r out = some (spellW w) := by
    rw [faces_eq]
    change (TW r out).map spellW = _
    rw [hwface]
    rfl
  have hsingleton := indexedIncoming_eq_node S hstock hstrength
    hprod hrecv hwire hface
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [Ann.move, hcurPos, hnextPos] using hadj
    · simpa [Ann.move, hnextPos] using hfresh
    · change indexedIncoming S (canonicalIndex S.tileSet)
        (nodeTile curA.node) out = {nodeTile nextA.node}
      rw [hcurNode, hnodeNext]
      exact hsingleton
    · intro d hd
      rcases hlateral d hd with hblocked | hempty
      · left
        simpa [Ann.move, hcurPos] using hblocked
      · right
        have hnoneN := numeric_face_none_of_empty hcurRel hempty
        have hnoneS : G1P5ChainStock.faces r d = none := by
          rw [← hcurTile]
          change (curN.2 d).map Tile.Section4.U4.Z10BString.labelName = none
          rw [hnoneN]
          rfl
        change indexedIncoming S (canonicalIndex S.tileSet)
          (nodeTile curA.node) d = ∅
        rw [hcurNode]
        exact P5TRouteCore.indexed_eq_empty S (canonicalIndex S.tileSet)
          (G1P5ChainStock.faces r) d hnoneS
  · rw [hnodeNext]
    exact hface

/-! ## Lift an aligned route -/

/-- The input-side occupied condition for the first annotated occurrence. -/
def EntryBlocked (occ : Finset (Position 3)) : List Ann → Prop
  | [] => True
  | a :: _ => nbr a.pos (nodeInF a.node) ∈ occ

/-- Generic route induction.  The input blocker is propagated exactly by
`nbr_nbr_opposite` after each successful local step. -/
theorem lift_route
    (S : System 3 String)
    (hstock : S.tileSet = chainExitStock)
    (hstrength : ∀ l, 0 < S.glue.strength l)
    (exitN : NumMove) (exitA : Ann)
    (hexit : NodeRel exitN exitA) :
    ∀ (nums : List NumMove) (anns : List Ann)
      (occ : Finset (Position 3)),
      List.Forall₂ WalkRel nums anns →
      RouteOK P5LawU.refP5 PassDriverChain.idx occ (nums ++ [exitN]) →
      EntryBlocked occ anns →
      RouteOK S (canonicalIndex S.tileSet) occ
        (anns.map Ann.move ++ [exitA.move])
  | [], [], _, _, _, _ => trivial
  | [], _ :: _, _, h, _, _ => by cases h
  | _ :: _, [], _, h, _, _ => by cases h
  | curN :: restN, curA :: restA, occ, hrel, hroute, hentry => by
      cases restN with
      | nil =>
          cases restA with
          | nil =>
              obtain ⟨hcur, -⟩ := List.forall₂_cons.mp hrel
              obtain ⟨⟨out, hlocalN⟩, -⟩ := hroute
              have hinput : nbr curA.pos (nodeInF curA.node) ∈ occ := hentry
              obtain ⟨hlocalS, -⟩ :=
                lift_local S hstock hstrength hcur hexit hinput hlocalN
              exact ⟨⟨out, hlocalS⟩, trivial⟩
          | cons a as =>
              obtain ⟨-, htail⟩ := List.forall₂_cons.mp hrel
              cases htail
      | cons nextN tailN =>
          cases restA with
          | nil =>
              obtain ⟨-, htail⟩ := List.forall₂_cons.mp hrel
              cases htail
          | cons nextA tailA =>
              obtain ⟨hcur, htail⟩ := List.forall₂_cons.mp hrel
              obtain ⟨hnext, -⟩ := List.forall₂_cons.mp htail
              obtain ⟨⟨out, hlocalN⟩, hrouteTail⟩ := hroute
              have hinput : nbr curA.pos (nodeInF curA.node) ∈ occ := hentry
              obtain ⟨hlocalS, hnextFace⟩ :=
                lift_local S hstock hstrength hcur hnext.nodeRel hinput hlocalN
              refine ⟨⟨out, hlocalS⟩, ?_⟩
              have hpos : curA.pos = curN.1 := hcur.nodeRel.1
              rw [← hpos] at hrouteTail
              apply lift_route S hstock hstrength exitN exitA hexit
                (nextN :: tailN) (nextA :: tailA) (insert curA.pos occ)
                htail hrouteTail
              change nbr nextA.pos (nodeInF nextA.node) ∈ insert curA.pos occ
              have hforwardS : nbr curA.pos out = nextA.pos := hlocalS.1
              rw [hnextFace, ← hforwardS, nbr_nbr_opposite]
              exact Finset.mem_insert_self _ _

/-! ## The actual entry blocker and full theorem -/

/-- The first P role receives from the real qfork blocker. -/
theorem walk_entry_blocked (n m : ℕ) :
    EntryBlocked (chainBlockers n m) (walkA n m) := by
  change nbr
      (PassDriverChain.cellPos
        (PassDriverChain.addCell
          (PassDriverChain.col ((n : ℤ) + 2)) (-1, 2, 0)))
      ym ∈ PassDriverChain.blockerSet n m
  have hq : PassDriverChain.cp ((n : ℤ) + 2)
      (PassDriverChain.bCell .qfork) ∈ PassDriverChain.blockerSet n m :=
    PassDriverChain.mem_blockerSet List.mem_cons_self
  change PassDriverChain.cp ((n : ℤ) + 2) (-1, 1, 0) ∈ _ at hq
  have hpos :
      nbr
        (PassDriverChain.cellPos
          (PassDriverChain.addCell
            (PassDriverChain.col ((n : ℤ) + 2)) (-1, 2, 0))) ym =
      PassDriverChain.cp ((n : ℤ) + 2) (-1, 1, 0) := by
    funext axis
    fin_cases axis <;>
      simp [PassDriverChain.cp, PassDriverChain.cellPos,
        PassDriverChain.addCell, PassDriverChain.col, Tile.Checker.TreeStock.pos, nbr,
        ym, Direction.step, AxisSign.coefficient,
        Position.translate_apply, Pi.single_apply] <;> omega
  rw [hpos]
  exact hq

/-- **Intrinsic CHAIN route, including the actual PROBE LU exit.** -/
theorem chain_routeOK_source_with_exit
    (S : System 3 String)
    (hstock : S.tileSet = chainExitStock)
    (hstrength : ∀ l, 0 < S.glue.strength l)
    (n m : ℕ) :
    RouteOK S (canonicalIndex S.tileSet) (chainBlockers n m)
      (walkMovesT n m ++ [exitT n m]) := by
  have hnum := PassDriverChain.chain_routeOK
    P5LawU.refP5 P5LawU.refP5_glue n m
  rw [PassDriverChain.route_full] at hnum
  exact lift_route S hstock hstrength
    (PassDriverChain.exitMove n m) (exitA n m) (exit_rel n m)
    (PassDriverChain.walkMoves n m) (walkA n m)
    (chainBlockers n m) (walk_alignment n m) hnum
    (walk_entry_blocked n m)

/-! ## The eleven named multi-column certificates -/

inductive Pair where
  | PF | FM | MM | MHE | HEQ | QQ | QTC | TCW | WW | WHS | HSX
  deriving DecidableEq

def Pair.left : Pair → CKind
  | .PF => .P | .FM => .F | .MM => .M | .MHE => .M
  | .HEQ => .HE | .QQ => .Q | .QTC => .Q | .TCW => .TC
  | .WW => .W | .WHS => .W | .HSX => .HS

def Pair.right : Pair → CKind
  | .PF => .F | .FM => .M | .MM => .M | .MHE => .HE
  | .HEQ => .Q | .QQ => .Q | .QTC => .TC | .TCW => .W
  | .WW => .W | .WHS => .HS | .HSX => .X

@[simp] theorem Pair.left_ne_X (p : Pair) : p.left ≠ .X := by
  cases p <;> decide

/-- The already-pinned eleven local checks; no new Boolean certificate. -/
theorem Pair.check (p : Pair) :
    PassDriverChain.stepChk p.left p.right = true := by
  cases p with
  | PF => exact PassDriverChain.chk_PF
  | FM => exact PassDriverChain.chk_FM
  | MM => exact PassDriverChain.chk_MM
  | MHE => exact PassDriverChain.chk_MHE
  | HEQ => exact PassDriverChain.chk_HEQ
  | QQ => exact PassDriverChain.chk_QQ
  | QTC => exact PassDriverChain.chk_QTC
  | TCW => exact PassDriverChain.chk_TCW
  | WW => exact PassDriverChain.chk_WW
  | WHS => exact PassDriverChain.chk_WHS
  | HSX => exact PassDriverChain.chk_HSX

/-- Local blockers translated to the current column. -/
def localOcc (c : ℤ) (p : Pair) : Finset (Position 3) :=
  ((PassDriverChain.blkOf p.left p.right).map
    (fun b => PassDriverChain.cellPos
      (PassDriverChain.addCell (PassDriverChain.col c) b))).toFinset

/-- Numeric local piece followed by the first move of the successor. -/
def localNum (c : ℤ) (p : Pair) : List NumMove :=
  PassDriverChain.pm (p.left, c) ++
    [PassDriverChain.dec
      (PassDriverChain.atE
        (PassDriverChain.col (c + PassDriverChain.dOf p.left p.right))
        (PassDriverChain.headE p.right))]

/-- Structural local piece followed by the first source node of the successor. -/
def localAnn (c : ℤ) (p : Pair) : List Ann :=
  pmA (p.left, c) ++
    [headA p.right (c + PassDriverChain.dOf p.left p.right)]

/-- The pinned numeric local certificate in the convenient normal form. -/
theorem numeric_pair_routeOK (c : ℤ) (p : Pair) :
    RouteOK P5LawU.refP5 PassDriverChain.idx (localOcc c p)
      (localNum c p) := by
  have h := PassDriverChain.local_at
    P5LawU.refP5 P5LawU.refP5_glue (PassDriverChain.col c)
    (PassDriverChain.blkOf p.left p.right)
    (chainTmpl p.left ++
      [PassDriverChain.nxRel p.left p.right]) p.check
  have he : PassDriverChain.mv
      (PassDriverChain.atL (PassDriverChain.col c)
        (chainTmpl p.left ++
          [PassDriverChain.nxRel p.left p.right])) = localNum c p := by
    simp only [localNum, PassDriverChain.pm, PassDriverChain.mv,
      PassDriverChain.atL, List.map_append, List.map_cons, List.map_nil,
      PassDriverChain.nxRel, PassDriverChain.atE_atE,
      PassDriverChain.addCell_col]
  rw [he] at h
  simpa [localOcc] using h

/-- The first input predecessor is one of the actual `blkOf` cells. -/
private theorem pmA_cons_head (k : CKind) (hk : k ≠ .X) (c : ℤ) :
    ∃ tail, pmA (k, c) = headA k c :: tail := by
  have hh : (pmA (k, c)).head? = some (headA k c) := by
    cases k <;> first | contradiction | rfl
  cases hpm : pmA (k, c) with
  | nil => simp only [hpm, List.head?_nil, reduceCtorEq] at hh
  | cons a tail =>
      simp only [hpm, List.head?_cons, Option.some.injEq] at hh
      subst a
      exact ⟨tail, by simp only [hpm]⟩

/-- The predecessor cell of a source piece's first role. -/
private def headPred : CKind → Cell
  | .P => (-1, 1, 0)
  | .F | .M => (31, 8, 5)
  | .HE => (-33, 8, 5)
  | .Q => (-32, 19, -1)
  | .TC => (32, 19, -1)
  | .W => (30, 18, -16)
  | .HS => (-2, 18, -16)
  | .X => (-1, 18, -14)

private def headDir : CKind → Direction 3
  | .P => ym
  | .F | .M => zp
  | .HE => zm
  | .Q => yp
  | .TC => xp
  | .W => zm
  | .HS => xp
  | .X => zm

private theorem head_input_face (k : CKind) (hk : k ≠ .X) :
    nodeInF (headNode k) = headDir k := by
  cases k <;> first | contradiction | rfl

private theorem head_input_pred (k : CKind) (hk : k ≠ .X) (c : ℤ) :
    nbr (headA k c).pos (nodeInF (headA k c).node) =
      PassDriverChain.cp c (headPred k) := by
  change nbr (headA k c).pos (nodeInF (headNode k)) = _
  rw [head_input_face k hk]
  cases k <;> first | contradiction | (funext axis; fin_cases axis <;>
    simp [headA, headPred, headDir, PassDriverChain.headE, chainTmpl,
      PassDriverChain.Entry.cell,
      PassDriverChain.cp, PassDriverChain.cellPos, PassDriverChain.addCell,
      PassDriverChain.col, Tile.Checker.TreeStock.pos, nbr,
      Direction.step, AxisSign.coefficient, Position.translate_apply,
      Q6StructuralReturn.xp, Q6StructuralReturn.ym, Q6StructuralReturn.yp,
      Q6StructuralReturn.zm, Q6StructuralReturn.zp] <;> omega)

/-- The first input predecessor is one of the actual `blkOf` cells. -/
theorem pair_entry_blocked (c : ℤ) (p : Pair) :
    EntryBlocked (localOcc c p) (pmA (p.left, c)) := by
  obtain ⟨tail, htail⟩ := pmA_cons_head p.left (Pair.left_ne_X p) c
  rw [htail]
  change nbr (headA p.left c).pos (nodeInF (headA p.left c).node) ∈ localOcc c p
  rw [head_input_pred p.left (Pair.left_ne_X p) c]
  cases p <;> simp [headPred, localOcc, PassDriverChain.blkOf,
    Pair.left, Pair.right, PassDriverChain.cp]

/-- All eleven certificates are instances of the same source lifting theorem. -/
theorem pair_routeOK
    (S : System 3 String)
    (hstock : S.tileSet = chainExitStock)
    (hstrength : ∀ l, 0 < S.glue.strength l)
    (c : ℤ) (p : Pair) :
    RouteOK S (canonicalIndex S.tileSet) (localOcc c p)
      ((localAnn c p).map Ann.move) := by
  simp only [localAnn, List.map_append, List.map_cons, List.map_nil]
  exact lift_route S hstock hstrength
    (PassDriverChain.dec
      (PassDriverChain.atE
        (PassDriverChain.col
          (c + PassDriverChain.dOf p.left p.right))
        (PassDriverChain.headE p.right)))
    (headA p.right (c + PassDriverChain.dOf p.left p.right))
    (head_rel p.right (c + PassDriverChain.dOf p.left p.right))
    (PassDriverChain.pm (p.left, c)) (pmA (p.left, c))
    (localOcc c p) (piece_alignment (p.left, c) p.left_ne_X)
    (numeric_pair_routeOK c p) (pair_entry_blocked c p)

-- The requested eleven names.
theorem local_PF (S : System 3 String)
    (hs : S.tileSet = chainExitStock)
    (hg : ∀ l, 0 < S.glue.strength l) (c : ℤ) :
    RouteOK S (canonicalIndex S.tileSet) (localOcc c .PF)
      ((localAnn c .PF).map Ann.move) :=
  pair_routeOK S hs hg c .PF
theorem local_FM (S : System 3 String)
    (hs : S.tileSet = chainExitStock)
    (hg : ∀ l, 0 < S.glue.strength l) (c : ℤ) :
    RouteOK S (canonicalIndex S.tileSet) (localOcc c .FM)
      ((localAnn c .FM).map Ann.move) :=
  pair_routeOK S hs hg c .FM
theorem local_MM (S : System 3 String)
    (hs : S.tileSet = chainExitStock)
    (hg : ∀ l, 0 < S.glue.strength l) (c : ℤ) :
    RouteOK S (canonicalIndex S.tileSet) (localOcc c .MM)
      ((localAnn c .MM).map Ann.move) :=
  pair_routeOK S hs hg c .MM
theorem local_MHE (S : System 3 String)
    (hs : S.tileSet = chainExitStock)
    (hg : ∀ l, 0 < S.glue.strength l) (c : ℤ) :
    RouteOK S (canonicalIndex S.tileSet) (localOcc c .MHE)
      ((localAnn c .MHE).map Ann.move) :=
  pair_routeOK S hs hg c .MHE
theorem local_HEQ (S : System 3 String)
    (hs : S.tileSet = chainExitStock)
    (hg : ∀ l, 0 < S.glue.strength l) (c : ℤ) :
    RouteOK S (canonicalIndex S.tileSet) (localOcc c .HEQ)
      ((localAnn c .HEQ).map Ann.move) :=
  pair_routeOK S hs hg c .HEQ
theorem local_QQ (S : System 3 String)
    (hs : S.tileSet = chainExitStock)
    (hg : ∀ l, 0 < S.glue.strength l) (c : ℤ) :
    RouteOK S (canonicalIndex S.tileSet) (localOcc c .QQ)
      ((localAnn c .QQ).map Ann.move) :=
  pair_routeOK S hs hg c .QQ
theorem local_QTC (S : System 3 String)
    (hs : S.tileSet = chainExitStock)
    (hg : ∀ l, 0 < S.glue.strength l) (c : ℤ) :
    RouteOK S (canonicalIndex S.tileSet) (localOcc c .QTC)
      ((localAnn c .QTC).map Ann.move) :=
  pair_routeOK S hs hg c .QTC
theorem local_TCW (S : System 3 String)
    (hs : S.tileSet = chainExitStock)
    (hg : ∀ l, 0 < S.glue.strength l) (c : ℤ) :
    RouteOK S (canonicalIndex S.tileSet) (localOcc c .TCW)
      ((localAnn c .TCW).map Ann.move) :=
  pair_routeOK S hs hg c .TCW
theorem local_WW (S : System 3 String)
    (hs : S.tileSet = chainExitStock)
    (hg : ∀ l, 0 < S.glue.strength l) (c : ℤ) :
    RouteOK S (canonicalIndex S.tileSet) (localOcc c .WW)
      ((localAnn c .WW).map Ann.move) :=
  pair_routeOK S hs hg c .WW
theorem local_WHS (S : System 3 String)
    (hs : S.tileSet = chainExitStock)
    (hg : ∀ l, 0 < S.glue.strength l) (c : ℤ) :
    RouteOK S (canonicalIndex S.tileSet) (localOcc c .WHS)
      ((localAnn c .WHS).map Ann.move) :=
  pair_routeOK S hs hg c .WHS
theorem local_HSX (S : System 3 String)
    (hs : S.tileSet = chainExitStock)
    (hg : ∀ l, 0 < S.glue.strength l) (c : ℤ) :
    RouteOK S (canonicalIndex S.tileSet) (localOcc c .HSX)
      ((localAnn c .HSX).map Ann.move) :=
  pair_routeOK S hs hg c .HSX

end

end Tile.Section4.Round3.P5TRouteChain

#print axioms Tile.Section4.Round3.P5TRouteChain.chain_routeOK_source_with_exit
#print axioms Tile.Section4.Round3.P5TRouteChain.local_PF
#print axioms Tile.Section4.Round3.P5TRouteChain.local_HSX
