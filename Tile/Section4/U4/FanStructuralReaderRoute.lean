/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralReceivers

@[expose] public section


/-! Reader edges are classified by their seven source ports.  The receiver
classification quantifies over every reader's control and bit; consequently
shared pre-decision tiles are identified by physical tile equality. -/

set_option autoImplicit false
namespace Tile.Section4.U4.FanStructuralReaderRoute
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore Tile.Section4.U4.FanStructuralReader

set_option backward.isDefEq.respectTransparency false in
/-- Seven internal reader edges; the eighth tile hands off to the store. -/
inductive Edge where
  | ln0 | ln1 | bi | cp | branch | q | d
  deriving DecidableEq, Fintype

def source : Edge → Role
  | .ln0 => .lu | .ln1 => .ln | .bi => .pb | .cp => .bl
  | .branch => .en | .q => .branch | .d => .branchBack

def target : Edge → Role
  | .ln0 => .ln | .ln1 => .pb | .bi => .bl | .cp => .en
  | .branch => .branch | .q => .branchBack | .d => .branchLow

def out (b : Bool) : Edge → Direction 3
  | .ln0 | .ln1 | .cp => xp
  | .bi => zm
  | .branch | .d => if b then yp else ym
  | .q => xm

def port (p : Parity) (s : State) (b : Bool) : Edge → NorthPort
  | .ln0 => .ln p s 0 | .ln1 => .ln p s 1
  | .bi => .bi p s | .cp => .cp p s | .branch => .branch p s b
  | .q => .q p s b | .d => .d p s b

/-- Each edge uses the advertised source port. -/
theorem source_face (p : Parity) (s : State) (b : Bool) (k : Edge) :
    readerTile p s b (source k) (out b k) = some (.north (port p s b k)) := by
  cases k <;> cases b <;> simp [readerTile, source, out, port, xp,xm,yp,ym,zp,zm]

/-- Reader receiver decoding is independent of how a physical reader type
was generated.  The three post-decision edges additionally recover its bit. -/
theorem receiver_unique (p q : Parity) (s u : State) (b c : Bool)
    (k : Edge) (r : Role)
    (h : readerTile q u c r (out b k).opposite = some (.north (port p s b k))) :
    readerTile q u c r = readerTile p s b (target k) := by
  cases k <;> cases r <;> cases b <;> cases c <;>
    simp_all [readerTile, port, out, target, xp,xm,yp,ym,zp,zm,Direction.opposite,AxisSign.opposite] <;> rfl

/-- The next reader tile receives the source port on the opposite face. -/
theorem target_face (p : Parity) (s : State) (b : Bool) (k : Edge) :
    readerTile p s b (target k) (out b k).opposite = some (.north (port p s b k)) := by
  cases k <;> cases b <;>
    simp [readerTile, target, out, port, xp,xm,yp,ym,zp,zm,Direction.opposite,AxisSign.opposite]

/-- Exact local fibre, with receiver uniqueness already proved against all
reader parameters rather than just the supplied local family. -/
theorem reader_fibre (p : Parity) (s : State) (b : Bool) (k : Edge) :
    (readerFamily p s b).fibre (out b k).opposite (some (.north (port p s b k))) =
      {readerTile p s b (target k)} := by
  ext t
  rw [Family.mem_fibre]
  constructor
  · rintro ⟨ht,hf⟩
    obtain ⟨r,hr⟩ := Family.mem_stock.mp ht
    change readerTile p s b r = t at hr
    subst t
    exact Finset.mem_singleton.mpr (receiver_unique p p s s b b k r hf)
  · intro ht
    have he := Finset.mem_singleton.mp ht
    subst t
    exact ⟨Family.gen_mem_stock (readerFamily p s b) (target k), target_face p s b k⟩

/-- The source coordinates match every selected internal reader edge. -/
theorem adjacent (b : Bool) (k : Edge) :
    nbr (readerPos b (source k)) (out b k) = readerPos b (target k) := by
  cases b <;> cases k <;> decide

#print axioms receiver_unique
#print axioms reader_fibre
#print axioms adjacent
end Tile.Section4.U4.FanStructuralReaderRoute
