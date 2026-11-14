/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5TravelRouteOK

@[expose] public section


/-! The fixed paper TRAVEL map and its direct source-symbol correspondence.
Witness: `docs/r5-paper-proof.md:580–612`; required contract:
`docs/r5-m1m2-proof.md:99–101`. The installed controller and Reach are unchanged.
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarTrvCodebook
open R5TravelRouteOK
open Tile.Section4.U4.TravelTrvR5Key
open Tile.Section4.U4.TravelTrvR5Control (State written step finalKey initial)

/-- Final rows use the paper's explicit key order, which differs from the
source Key constructor order at next/delay. -/
def finalRow : Key → State
  | .contD => 0 | .contT => 1
  | .delayD => 2 | .delayT => 3
  | .nextD => 4 | .nextT => 5
  | .tdmD => 6 | .tdmT => 7
  | .tdn0 => 8 | .tdn1 => 9 | .tdn3 => 10

def postRow : Key → State
  | .contD => 451 | .contT => 445
  | .delayD => 284 | .delayT => 167
  | .nextD => 303 | .nextT => 285
  | .tdmD => 222 | .tdmT => 209
  | .tdn0 => 29 | .tdn1 => 72 | .tdn3 => 544

/-- These are exactly the two printed sixteen-entry source prefix maps.
The default only makes the map total outside the proved reachable bound. -/
def preRow (mode : Mode) (count : Nat) : State :=
  match mode with
  | .D => ([469,470,472,495,79,577,390,590,497,135,50,375,471,336,180,441] :
      List State).getD count 11
  | .T => ([33,66,524,121,561,130,249,213,233,120,515,17,182,512,509,441] :
      List State).getD count 11

def decRow : Bool → Bool → Bool → State
  | false,false,false => 183 | false,false,true => 105
  | false,true,false => 454 | false,true,true => 498
  | true,false,false => 63 | true,false,true => 56
  | true,true,false => 461 | true,true,true => 625

def termRow (program : Option PK) (position : Bool) : State :=
  match program with
  | some .n => if position then 271 else 352
  | some .tdn0 => if position then 212 else 54
  | some .dly => if position then 320 else 97
  | some .tdm => if position then 310 else 188
  | some .tdn1 => if position then 587 else 388
  | some .tdn3 => if position then 371 else 624
  | none => if position then 611 else 156

def scanRow : PK → Bool → Bool → State
  | .n,false,false => 527 | .n,false,true => 568
  | .n,true,false => 621 | .n,true,true => 413
  | .dly,false,false => 214 | .dly,false,true => 159
  | .dly,true,false => 368 | .dly,true,true => 118
  | .tdm,false,false => 57 | .tdm,false,true => 189
  | .tdm,true,false => 348 | .tdm,true,true => 316
  | _,_,_ => 11

/-- The paper map on Reach, with an arbitrary total extension elsewhere.
Decrement ignores its counter index because its source rule never consults
it; termination retains exactly prog(index). No injectivity or
intermediate-bit-state interpretation is claimed. -/
def phi : Q → State
  | .d .D false => 416 | .d .D true => 528
  | .d .T false => 513 | .d .T true => 593
  | .pre mode count => preRow mode count
  | .dec _ borrow position nonzero => decRow borrow position nonzero
  | .term index position => termRow (prog index) position
  | .scan program position nonzero => scanRow program position nonzero
  | .post key => postRow key
  | .fin key => finalRow key
  | .bad => 11

/-- Literal symbol-kind grammar; this uses only the six fixed Bool fields. -/
theorem kind_bit_eq (symbol : Sym) (h : kind symbol = .bit) :
    symbol = bitS symbol.a4 := by
  cases symbol with
  | mk a b c d e f =>
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
      simp_all [kind,b2kind,bitS]

theorem kind_separator_eq (symbol : Sym) (h : kind symbol = .S) :
    symbol = sS symbol.a4 := by
  cases symbol with
  | mk a b c d e f =>
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
      simp_all [kind,b2kind,sS]

theorem kind_d_eq (symbol : Sym) (h : kind symbol = .D) :
    symbol = dS symbol.a4 := by
  cases symbol with
  | mk a b c d e f =>
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
      simp_all [kind,b2kind,dS]

/-- Two actual header row calculations. -/
theorem header (mode : Mode) :
    written (initial mode) true = true ∧ step (initial mode) true = phi (.d mode false) := by
  cases mode <;> constructor <;> rfl

/-- The eleven final rows echo one bit and retain the same row. -/
theorem final_written (key : Key) (bit : Bool) : written (finalRow key) bit = bit := by
  cases key <;> cases bit <;> rfl

theorem final_step (key : Key) (bit : Bool) : step (finalRow key) bit = finalRow key := by
  cases key <;> cases bit <;> rfl

theorem final_key (key : Key) : finalKey (phi (.fin key)) = some (.live key) := by
  cases key <;> rfl

/-- Absorbing source finals commute for arbitrary bit lists. This derives
all final-symbol equations from the one-bit row facts, without a symbol census. -/
theorem final_run (key : Key) (bits : List Bool) :
    tRun (finalRow key) bits = (bits,finalRow key) := by
  induction bits with
  | nil => rfl
  | cons bit bits ih => simp only [tRun,final_written,final_step,ih]

/-- The D-prefix source accepts exactly D symbols; the flag is the only
source control retained between the two D inputs. -/
theorem d_symbol (mode : Mode) (seen : Bool) (symbol : Sym)
    (good : (stepQ (.d mode seen) symbol).2 ≠ .bad) :
    tRun (phi (.d mode seen)) symbol.bits =
      ((stepQ (.d mode seen) symbol).1.bits,phi (stepQ (.d mode seen) symbol).2) := by
  have hd : kind symbol = .D := by
    by_contra h
    simp [stepQ,h] at good
  have hs := kind_d_eq symbol hd
  rw [hs]
  cases mode <;> cases seen <;> cases symbol.a4 <;> rfl

/-- The exact source reachability domain of the printed map. This is
proved from Reach; it neither replaces nor restricts the codebook's Reach. -/
def Domain : Q → Prop
  | .d .. => True
  | .pre _ count => count ≤ 15
  | .dec index .. | .term index _ => 1 ≤ index ∧ index ≤ 15
  | .scan program .. => program = .n ∨ program = .dly ∨ program = .tdm
  | .post .. | .fin .. => True
  | .bad => False

/-- Nonfailing source steps preserve the finite counter bounds and the
three actual scan programs. No table row is used in this induction step. -/
theorem domain_step (state : Q) (symbol : Sym) (domain : Domain state)
    (good : (stepQ state symbol).2 ≠ .bad) : Domain (stepQ state symbol).2 := by
  cases state with
  | d mode seen =>
    cases seen <;> by_cases hk : kind symbol = .D <;>
      simp_all [Domain,stepQ,hk]
  | pre mode count =>
    cases mode <;> cases hk : kind symbol <;> cases hb : symbol.a4 <;>
      simp_all [Domain,stepQ,hk,hb]
    all_goals (try split_ifs at *) <;> simp_all [Domain] <;> omega
  | dec index borrow position nonzero =>
    cases borrow <;> cases position <;> cases nonzero <;>
      cases hk : kind symbol <;> cases hb : symbol.a4 <;>
      simp_all [Domain,stepQ,hk,hb]
  | term index position =>
    cases hp : prog index with
    | none =>
      cases position <;> cases hk : kind symbol <;> cases hb : symbol.a4 <;>
        simp_all [Domain,stepQ,hp,hk,hb]
    | some program =>
      cases program <;> cases position <;> cases hk : kind symbol <;> cases hb : symbol.a4 <;>
        simp_all [Domain,stepQ,hp,hk,hb,PK.isTdn]
  | scan program position nonzero =>
    cases program <;> cases position <;> cases nonzero <;>
      cases hk : kind symbol <;> cases hb : symbol.a4 <;>
      simp_all [Domain,stepQ,hk,hb]
  | post key =>
    cases hk : kind symbol <;> cases hb : symbol.a4 <;> simp_all [Domain,stepQ,hk,hb]
  | fin key => trivial
  | bad => exact domain.elim

theorem reach_domain {state : Q} (reachable : Reach state) : Domain state := by
  induction reachable with
  | start mode => trivial
  | next symbol reachable good ih => exact domain_step _ symbol ih good

/-- A good prefix-state input is a BIT or separator. The sixteen source
counts select exactly the printed pre-map entries; no installed state
space is enumerated. The overflow separator has no good successor. -/
theorem pre_symbol (mode : Mode) (count : Nat) (bound : count ≤ 15) (symbol : Sym)
    (good : (stepQ (.pre mode count) symbol).2 ≠ .bad) :
    tRun (phi (.pre mode count)) symbol.bits =
      ((stepQ (.pre mode count) symbol).1.bits,phi (stepQ (.pre mode count) symbol).2) := by
  have kinds : kind symbol = .bit ∨ kind symbol = .S := by
    cases hk : kind symbol <;> simp_all [stepQ,hk]
  rcases kinds with bit | separator
  · have hs := kind_bit_eq symbol bit
    rw [hs]
    interval_cases count <;> cases mode <;> cases symbol.a4 <;> rfl
  · have hs := kind_separator_eq symbol separator
    rw [hs] at good ⊢
    interval_cases count <;> cases mode <;> cases hb : symbol.a4 <;>
      first | rfl | simp [stepQ,hb] at good

/-- The decrement table image is independent of index. Only the stored
borrow, pair position, nonzero flag, and canonical input bit are consulted. -/
theorem dec_symbol (index : Nat) (borrow position nonzero : Bool) (symbol : Sym)
    (good : (stepQ (.dec index borrow position nonzero) symbol).2 ≠ .bad) :
    tRun (phi (.dec index borrow position nonzero)) symbol.bits =
      ((stepQ (.dec index borrow position nonzero) symbol).1.bits,
        phi (stepQ (.dec index borrow position nonzero) symbol).2) := by
  have kinds : kind symbol = .bit ∨ kind symbol = .S := by
    cases hk : kind symbol <;> simp_all [stepQ,hk]
  rcases kinds with bit | separator
  · have hs := kind_bit_eq symbol bit
    rw [hs]
    cases borrow <;> cases position <;> cases nonzero <;> cases symbol.a4 <;>
      simp only [stepQ,kind_bitS,bitS_a4,phi,decRow,Bool.not_false,Bool.not_true,
        Bool.false_and,Bool.true_and,Bool.and_false,Bool.and_true,
        Bool.false_or,Bool.true_or,Bool.or_false,Bool.or_true,↓reduceIte] <;> rfl
  · have hs := kind_separator_eq symbol separator
    rw [hs] at good ⊢
    cases borrow <;> cases position <;> cases nonzero <;> cases hb : symbol.a4 <;>
      simp [stepQ,hb] at good
    all_goals
      simp only [stepQ,kind_sS,sS_a4,hb,phi,decRow,postRow,
        Bool.false_or,Bool.true_or,Bool.or_false,Bool.or_true,↓reduceIte]
      rfl

/-- Termination consults prog(index), rather than the index itself.
The seven program cases are the printed program-dependent row pairs. -/
theorem term_symbol (index : Nat) (position : Bool) (symbol : Sym)
    (good : (stepQ (.term index position) symbol).2 ≠ .bad) :
    tRun (phi (.term index position)) symbol.bits =
      ((stepQ (.term index position) symbol).1.bits,
        phi (stepQ (.term index position) symbol).2) := by
  have kinds : kind symbol = .bit ∨ kind symbol = .S := by
    cases hk : kind symbol <;> simp_all [stepQ,hk]
  rcases kinds with bit | separator
  · have hs := kind_bit_eq symbol bit
    rw [hs] at good ⊢
    have zero : (position && symbol.a4) = false := by
      cases position <;> cases hb : symbol.a4 <;>
        first | rfl | exact False.elim (good (by rw [hb]; rfl))
    have sourceStep : stepQ (.term index position) (bitS symbol.a4) =
        (bitS symbol.a4,.term index (!position)) := by simp [stepQ,zero]
    rw [sourceStep]
    change tRun (termRow (prog index) position) (bitS symbol.a4).bits =
      ((bitS symbol.a4).bits,termRow (prog index) (!position))
    cases hp : prog index with
    | none =>
      cases position <;> cases hb : symbol.a4 <;> simp [hb] at zero <;>
        simp only [termRow,Bool.not_false,Bool.not_true] <;> rfl
    | some program =>
      cases program <;> cases position <;> cases hb : symbol.a4 <;> simp [hb] at zero <;>
        simp only [termRow,Bool.not_false,Bool.not_true] <;> rfl
  · have hs := kind_separator_eq symbol separator
    rw [hs] at good ⊢
    cases position <;> cases hb : symbol.a4 <;> simp [stepQ,hb] at good
    all_goals
      simp only [stepQ,kind_sS,sS_a4,hb,phi,Bool.false_or,↓reduceIte]
      cases hp : prog index with
      | none => simp [hp] at good
      | some program =>
        cases program <;> simp only [PK.isTdn,exitKey,phi,scanRow,postRow,termRow,↓reduceIte] <;> rfl

/-- Only n/dly/tdm are actual scan programs. Each valid input is a
canonical BIT or separator, with all source flag values retained. -/
theorem scan_symbol (program : PK) (position nonzero : Bool)
    (live : program = .n ∨ program = .dly ∨ program = .tdm) (symbol : Sym)
    (good : (stepQ (.scan program position nonzero) symbol).2 ≠ .bad) :
    tRun (phi (.scan program position nonzero)) symbol.bits =
      ((stepQ (.scan program position nonzero) symbol).1.bits,
        phi (stepQ (.scan program position nonzero) symbol).2) := by
  have kinds : kind symbol = .bit ∨ kind symbol = .S := by
    cases hk : kind symbol <;> simp_all [stepQ,hk]
  rcases kinds with bit | separator
  · have hs := kind_bit_eq symbol bit
    rw [hs]
    rcases live with rfl | rfl | rfl <;>
      cases position <;> cases nonzero <;> cases symbol.a4 <;>
      simp only [stepQ,kind_bitS,bitS_a4,phi,scanRow,Bool.not_false,Bool.not_true,
        Bool.false_and,Bool.true_and,Bool.and_false,Bool.and_true,
        Bool.false_or,Bool.true_or,Bool.or_false,Bool.or_true,↓reduceIte] <;> rfl
  · have hs := kind_separator_eq symbol separator
    rw [hs] at good ⊢
    rcases live with rfl | rfl | rfl <;>
      cases position <;> cases nonzero <;> cases hb : symbol.a4 <;>
      simp [stepQ,hb] at good
    all_goals
      simp only [stepQ,kind_sS,sS_a4,hb,phi,scanRow,exitKey,postRow,↓reduceIte]
      rfl

/-- The copied suffix accepts every nonbad source-symbol pattern, including
flags with arbitrary payload bits. These are fixed Bool grammar cases at
one source post constructor, never cases over installed controller states. -/
theorem post_symbol (key : Key) (symbol : Sym)
    (good : (stepQ (.post key) symbol).2 ≠ .bad) :
    tRun (phi (.post key)) symbol.bits =
      ((stepQ (.post key) symbol).1.bits,phi (stepQ (.post key) symbol).2) := by
  cases symbol with
  | mk a b c d e f =>
    cases key <;> cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
      simp [stepQ,kind,b2kind] at good <;> rfl

/-- Activation audit for the termination working-bit branch. The actual
source prefix from the T header is D,D,S*,BIT0. Working zero is nonbad,
working one is bad, and the mapped literal row performs the nonbad step.
This is a witness in the original Reach, not a restriction of that predicate. -/
theorem term_activation :
    Reach (.term 1 true) ∧
    (stepQ (.term 1 true) (bitS false)).2 ≠ .bad ∧
    (stepQ (.term 1 true) (bitS true)).2 = .bad ∧
    tRun (phi (.term 1 true)) (bitS false).bits =
      ((bitS false).bits,phi (.term 1 false)) := by
  have firstD : Reach (.d .T true) :=
    Reach.next (dS false) (Reach.start .T) (by intro h; cases h)
  have secondD : Reach (.pre .T 0) :=
    Reach.next (dS false) firstD (by intro h; cases h)
  have starred : Reach (.term 1 false) :=
    Reach.next (sS true) secondD (by intro h; cases h)
  have working : Reach (.term 1 true) :=
    Reach.next (bitS false) starred (by intro h; cases h)
  exact ⟨working,(by intro h; cases h),rfl,(by rfl)⟩

#print axioms term_activation

/-- The exact existing Reach quantifier is discharged by its source
invariant; only the printed map and direct source-family equations enter. -/
theorem symbol (state : Q) (input : Sym) (reachable : Reach state)
    (good : (stepQ state input).2 ≠ .bad) :
    tRun (phi state) input.bits = ((stepQ state input).1.bits,phi (stepQ state input).2) := by
  have domain := reach_domain reachable
  cases state with
  | d mode seen => exact d_symbol mode seen input good
  | pre mode count => exact pre_symbol mode count domain input good
  | dec index borrow position nonzero => exact dec_symbol index borrow position nonzero input good
  | term index position => exact term_symbol index position input good
  | scan program position nonzero => exact scan_symbol program position nonzero domain input good
  | post key => exact post_symbol key input good
  | fin key => exact final_run key input.bits
  | bad => exact domain.elim

/-- C13(c), with the paper's fixed witness and the unchanged installed
controller. No codebook premise, activation restriction or fresh data remain. -/
theorem codebook : TrvCodebook := ⟨phi,header,symbol,final_key⟩

#print axioms dec_symbol
#print axioms term_symbol
#print axioms scan_symbol
#print axioms post_symbol
#print axioms symbol
#print axioms codebook
#check @codebook

#print axioms Domain
#print axioms domain_step
#print axioms reach_domain
#print axioms pre_symbol

#print axioms finalRow
#print axioms postRow
#print axioms preRow
#print axioms decRow
#print axioms termRow
#print axioms scanRow
#print axioms phi
#print axioms kind_bit_eq
#print axioms kind_separator_eq
#print axioms kind_d_eq
#print axioms header
#print axioms final_written
#print axioms final_step
#print axioms final_key
#print axioms final_run
#print axioms d_symbol
#check @phi
#check @d_symbol
end Tile.Section4.Round3.R5StarTrvCodebook
