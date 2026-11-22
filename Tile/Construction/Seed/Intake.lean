/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Seed.Interior
import Tile.Construction.Intake.OwnIntakeRet
import Tile.Construction.Seed.ResidueKeys
import Tile.Construction.Intake.LaneExtra

/-! # M4 §2.2: the native seed is vacant on every intake site (`SeedIntake`)

`docs/r5-m4-proof.md` §2.2 lines 113, 117 ("the nonseed interior excludes initial
residue"; "Literal seed residue has its corresponding active/fed and other-face
comparison"). Every intake role of an actual receiver context `c` with an undecoded
block is a lane point `c.place q` of `c`'s own incoming lane, and the native seed is
vacant there.

* `lane_seed_arith` (pure integers): a native seed cell
  (`Tile.Construction.Seed.StaticFacts.seed_hit`, `SideOK` bounds) equal to a lane point of a
  nonseed block forces the *fed* configuration: the lane is served by an emitted seed branch, and
  the lane point is a residue coordinate of that branch's word, at depth `≤ 122` (lane `y ≤ 8`).
* `lane_seed`: a lane point is seed-vacant unless it is a residue cell of the fed
  branch word.
* Shallow fed comparisons: Q6 against the residue of its *own* word
  (`q6_not_resCell`, the column check `Tile.Construction.Seed.LaneVacant.odd_colOK`); CHAIN and the
  P5 rows word-free (`Tile.Construction.Intake.LaneExtra.chain_not_resCell`, rows have `y ≥ 16`);
  APEX/claim deep.
* `fed_word`: a fed context reads the literal branch word. Its Q6 stage material
  (`AuthenticatedMaterials`) has a recipe for the launch-parent need `(-1,1,0)`; the
  seed occupies that gate cell (`Tile.Construction.Seed.ResidueKeys.res_gate`), so the recipe is the
  literal seed recipe, which fixes the word. An `incoming` recipe would place an actual
  nonseed occurrence on a seed cell.
* `seedIntake : SeedIntake code hcode hseed`. -/
set_option autoImplicit false
namespace Tile.Construction.Seed.Intake
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Progress.CaseHeadNoClaim
open Tile.Construction.Model.ServiceInstallLayout (opp rotSide gX gY incoming sideStep)
open Tile.Construction.Chain.RetentionCommit (InCube at_ dirOf)
open Tile.Construction.Chain.RetentionHome (Lz hz)
open Tile.Construction.Seed.LaneVacant (ResCell)
noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-! ## 1. Seed cells on a lane -/

/-- **The arithmetic core.** A seed-frame cell `ρ_k q` of branch shape, equal to a lane
point `(x₀,x₁,x₂)` of side `s` of a block at nonzero offset `d ∈ {-1,0,1}²` from the seed
block, forces the fed configuration and the residue coordinates. -/
theorem lane_seed_arith (s k : Fin 4) {H L h q0 q1 q2 x0 x1 x2 d0 d1 X Y Z : ℤ}
    (hH : 32 * L + 671 ≤ H) (hHh : H = 17 * h + 170) (hL : 0 ≤ L)
    (hx0 : -(32 * L) - 58 ≤ q0) (hx1 : q0 ≤ 0) (hy0 : 0 ≤ q1) (hy1 : q1 ≤ H + 122)
    (hin : q1 ≤ H → q0 = 0)
    (b0 : -100 ≤ x0) (b1 : x0 ≤ 32 * L + 60) (b2 : -1 ≤ x1) (b3 : x1 ≤ 17 * h + 100)
    (hd0c : d0 = -1 ∨ d0 = 0 ∨ d0 = 1) (hd1c : d1 = -1 ∨ d1 = 0 ∨ d1 = 1)
    (hd : ¬(d0 = 0 ∧ d1 = 0))
    (hX : X = -32 * L - 17 + x0) (hY : Y = -17 * h - 56 + x1) (hZ : Z = x2)
    (e0 : Tile.Construction.Seed.MacroSeedCensus.rho k
        (Tile.Construction.Seed.MacroSeedCensus.pos q0 q1 q2) 0 =
      (rotSide (opp s) (X, Y, Z)).1 + 2 * H * d0)
    (e1 : Tile.Construction.Seed.MacroSeedCensus.rho k
        (Tile.Construction.Seed.MacroSeedCensus.pos q0 q1 q2) 1 =
      (rotSide (opp s) (X, Y, Z)).2.1 + 2 * H * d1)
    (e2 : Tile.Construction.Seed.MacroSeedCensus.rho k
        (Tile.Construction.Seed.MacroSeedCensus.pos q0 q1 q2) 2 =
      (rotSide (opp s) (X, Y, Z)).2.2) :
    k = Tile.Construction.Seed.MacroSeedLane.sideIdx (opp s) ∧ d0 = -(dirOf s).1 ∧ d1 =
        -(dirOf s).2.1 ∧
      H < q1 ∧ q0 + 32 * L + 17 = x0 ∧ q1 - H = x1 + 114 ∧ q2 = x2 := by
  subst hX hY hZ
  fin_cases s <;> fin_cases k <;>
    simp [Tile.Construction.Seed.MacroSeedCensus.rho, Tile.Construction.Seed.MacroSeedCensus.pos,
        rotSide, opp, dirOf,
      Tile.Construction.Seed.MacroSeedLane.sideIdx] at e0 e1 e2 ⊢ <;>
    rcases hd0c with rfl | rfl | rfl <;> rcases hd1c with rfl | rfl | rfl <;> omega

/-- The context's lane is served by an emitted branch of the native seed. -/
def Fed (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
    (c : ReceiverContext code) : Prop :=
  (incoming c.receiver c.side).1 = (nativeSeedInput code hseed).origin ∧
    (nativeSeedInput code hseed).mask hcode (Tile.Construction.Seed.MacroSeedLane.sideIdx
        (opp c.side)) = true

/-- The literal word of the branch serving the context's lane. -/
def fedWord (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
    (c : ReceiverContext code) : List Bool :=
  (nativeSeedInput code hseed).words hcode (Tile.Construction.Seed.MacroSeedLane.sideIdx
      (opp c.side))

/-- **A lane point of a nonseed block is seed-vacant** unless it is a residue cell of
the fed branch word at lane depth `y ≤ 8`. -/
theorem lane_seed (c : ReceiverContext code)
    (hb : c.receiver ≠ (nativeSeedInput code hseed).origin) (q : Position 3)
    (b0 : -100 ≤ q 0) (b1 : q 0 ≤ 32 * Lz code.tiles.length + 60)
    (b2 : -1 ≤ q 1) (b3 : q 1 ≤ 17 * hz code.tiles.length + 100)
    (b4 : -100 ≤ q 2) (b5 : q 2 ≤ 100)
    (hfed : Fed code hcode hseed c → q 1 ≤ 8 →
      ¬ResCell (fedWord code hcode hseed c) (q 0) (q 1 + 114) (q 2)) :
    (simulator code hcode hseed).seed (c.place q) = none := by
  by_contra hne
  have hne' : (Tile.Construction.Native.KeysClaims.nD code hcode hseed 0 []).simulator.seedState.1
      (c.place q) ≠ none := by
    rw [Tile.Construction.Platform.Construction.simulator_seed_eq_native] at hne
    exact hne
  have hsc := Tile.Construction.Chain.RegionOwned.scale_facts code.tiles.length
  have hpw : c.place q =
      at_ code.tiles.length (Tile.Construction.Model.ServiceInstallLayout.slice.embed c.receiver)
      (Tile.Construction.Intake.Lane.lanePt code.tiles.length (incoming c.receiver c.side).2
          q) := by
    unfold ReceiverContext.place Tile.Construction.Intake.Lane.laneCell
    rw [(Tile.Construction.Model.ServiceInstallLayout.destination_incoming _ _).1]
  have hcube : InCube (Tile.Construction.Model.Repr.halfScale code.tiles.length)
      (Tile.Construction.Intake.Lane.lanePt code.tiles.length (incoming c.receiver c.side).2
          q) := by
    unfold Tile.Construction.Intake.Lane.lanePt
    apply Tile.Construction.Intake.Lane.inCube_rotSide_of_bounds <;> (try simp only [gX, gY]) <;> constructor <;> omega
  obtain ⟨k, q', d0, d1, hQ, hm, hd0, hd1, hd0c, hd1c, e0, e1, e2⟩ :=
    Tile.Construction.Seed.StaticFacts.seed_hit code hcode hseed 0 [] hne' c.receiver _ hcube hpw
  have hdne : ¬(d0 = 0 ∧ d1 = 0) := by
    rintro ⟨h0, h1⟩
    apply hb
    funext i
    fin_cases i
    · show c.receiver 0 = (nativeSeedInput code hseed).origin 0
      have : c.receiver 0 - Tile.Construction.Seed.StaticFacts.Y₀ code hseed 0 = 0 := by
          rw [← hd0]; exact h0
      exact sub_eq_zero.mp this
    · show c.receiver 1 = (nativeSeedInput code hseed).origin 1
      have : c.receiver 1 - Tile.Construction.Seed.StaticFacts.Y₀ code hseed 1 = 0 := by
          rw [← hd1]; exact h1
      exact sub_eq_zero.mp this
  have hqpos : q' = Tile.Construction.Seed.MacroSeedCensus.pos (q' 0) (q' 1) (q' 2) := by
    funext i; fin_cases i <;> rfl
  obtain ⟨⟨hx0, hx1, hy0, hy1, -, -, hin, hres⟩, -⟩ := hQ
  rw [hqpos] at e0 e1 e2
  have hlp : Tile.Construction.Intake.Lane.lanePt code.tiles.length (incoming c.receiver c.side).2
      q =
      rotSide (opp c.side) (-32 * Lz code.tiles.length - 17 + q 0,
        -17 * hz code.tiles.length - 56 + q 1, q 2) := by
    show rotSide (opp c.side) (gX code.tiles.length + q 0 + 1, gY code.tiles.length + q 1 - 1,
      q 2) = _
    congr 1
    simp only [gX, gY]
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only <;> ring
  rw [hlp] at e0 e1 e2
  obtain ⟨hk, hd0', hd1', hq1, ex, ey, ez⟩ := lane_seed_arith c.side k
      (Tile.Construction.Seed.MacroSeedLane.half_ge _)
    hsc.1 hsc.2.2.1 hx0 hx1 hy0 hy1 (fun h => (hin h).1) b0 b1 b2 b3 hd0c hd1c hdne rfl rfl rfl
    e0 e1 e2
  have hfed' : Fed code hcode hseed c := by
    refine ⟨?_, ?_⟩
    · show Position.translate (sideStep c.side) c.receiver = (nativeSeedInput code hseed).origin
      have h0 : d0 = c.receiver 0 - (nativeSeedInput code hseed).origin 0 := hd0
      have h1 : d1 = c.receiver 1 - (nativeSeedInput code hseed).origin 1 := hd1
      funext i
      fin_cases i
      · simp [Position.translate, sideStep]
        linarith
      · simp [Position.translate, sideStep]
        linarith
    · rw [← hk]; exact hm hq1
  rcases hres (le_of_lt hq1) with hlt | hcell
  · omega
  · apply hfed hfed' (by omega)
    unfold fedWord
    rw [← hk]
    rw [ex, ey, ez] at hcell
    exact hcell

/-! ## 2. The fed gate cell is a seed cell -/

/-- **On a fed lane the seed occupies the launch parent `(-1,1,0)`** (the literal TDN gate,
`Tile.Construction.Seed.ResidueKeys.res_gate`). -/
theorem fed_gate_occupied (c : ReceiverContext code) (hf : Fed code hcode hseed c) :
    (simulator code hcode hseed).seed (c.place (Tile.Checker.TreeStock.pos (-1) 1 0)) ≠ none := by
  have hgate : c.place (Tile.Checker.TreeStock.pos (-1) 1 0) =
      Tile.Construction.Model.ServiceInstallLayout.gateCell code.tiles.length
          (nativeSeedInput code hseed).origin
        (Tile.Construction.Seed.MacroSeedLane.sideIdx (Tile.Construction.Seed.MacroSeedLane.sideIdx
            (opp c.side))) := by
    unfold ReceiverContext.place
    rw [Tile.Construction.Intake.Lane.laneCell_gate _ _ rfl rfl rfl, hf.1,
        Tile.Construction.Seed.Input.sideIdx_sideIdx]
    rfl
  rw [hgate, Tile.Construction.Platform.Construction.simulator_seed_eq_native]
  have hraw := Tile.Construction.Seed.InputsNative.nativeSeed_raw code hcode hseed 0 []
  have hocc := Tile.Construction.Seed.ResidueKeys.res_gate
    ((nativeSeedInput code hseed).words_length hcode) hf.2
    (y₀ := (nativeSeedInput code hseed).origin)
  intro hnone
  change (Tile.Construction.Native.KeysClaims.nD code hcode hseed 0 []).simulator.seedState.1 _ =
      none at hnone
  rw [hraw] at hnone
  rw [hocc] at hnone
  cases hnone

/-! ## 3. Q6 on its own word meets no residue cell -/

/-- A typed odd Q6 station piece cell lies on the generated geometry of its bit. -/
theorem q6_geom {d0 d1 mark : Bool} {cc : List (Bool × Bool)}
    {fs : List (Bool × List (Bool × Bool))}
        {body : List Tile.Construction.Prefix.ReaderTriggerWord.BodySymbol}
    {ds : List Bool} (word : List Bool)
    (hword : word = Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord d0 d1 mark cc fs body
        ds)
    (hfs : fs.length = 14) (j : ℕ) (hj : j < word.length)
    {m : Position 3 × TileType 3 (GluePort String)}
    (hm : m ∈ q6SourcePiece true (q6StateBefore word j) (word.get ⟨j,hj⟩)) :
    ∃ S : Tile.Construction.Prefix.Q6serGen.QState, m.1 ∈
        Tile.Construction.Prefix.Q6serGen.qgeom (Tile.Construction.Prefix.Q6serGen.qgeoOf S
        (word.get ⟨j,hj⟩)) := by
  subst hword
  have hst := Tile.Construction.Intake.ReceiverCube.mem_stations_get
      Tile.Construction.Prefix.PrefixReader.q6serDriver Tile.Construction.Prefix.Q6serGen.qInitial
    _ j hj
  have hpos := Tile.Construction.Passes.Lift.SemanticDeliveredGeometry.delivered_station_positions
    d0 d1 mark cc fs body ds hfs _ hst
  dsimp only at hpos
  have hstate : q6StateBefore (Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord d0 d1 mark
      cc fs body ds) j =
      Tile.Construction.Prefix.Q6serGen.sourceState (List.foldl
          Tile.Construction.Prefix.PrefixReader.q6serDriver.step
          Tile.Construction.Prefix.Q6serGen.qInitial
        ((Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord d0 d1 mark cc fs body ds).take
            j)) := by
    unfold q6StateBefore
    rw [← Tile.Construction.Intake.ReceiverCube.sourceState_qInitial]
    exact Tile.Construction.Intake.ReceiverCube.q6Run_sourceState _ _
  rw [hstate] at hm
  unfold q6SourcePiece at hm
  rw [if_pos rfl] at hm
  obtain ⟨qt,hqt,rfl⟩ := List.mem_map.mp hm
  have hmem : qt.1 ∈ (Tile.Construction.Prefix.Station.stationPiece true
      (Tile.Construction.Prefix.Q6serGen.sourceState (List.foldl
          Tile.Construction.Prefix.PrefixReader.q6serDriver.step
          Tile.Construction.Prefix.Q6serGen.qInitial
        ((Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord d0 d1 mark cc fs body ds).take
            j)))
      ((Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord d0 d1 mark cc fs body ds).get
          ⟨j,hj⟩)).map Prod.fst :=
    List.mem_map_of_mem hqt
  exact ⟨_, (congrArg (fun l => qt.1 ∈ l) hpos).mp hmem⟩

/-- **A Q6 cell of column `j` on the delivered word `w` is no residue cell of `w`**
(`Tile.Construction.Seed.LaneVacant.odd_colOK`: equal columns carry one bit, column `0` is left of
every station, and no station meets the end residue). -/
theorem q6_not_resCell {d0 d1 mark : Bool} {cc : List (Bool × Bool)}
    {fs : List (Bool × List (Bool × Bool))}
        {body : List Tile.Construction.Prefix.ReaderTriggerWord.BodySymbol}
    {ds : List Bool} (word : List Bool)
    (hword : word = Tile.Construction.Prefix.ReaderTriggerWord.deliveredWord d0 d1 mark cc fs body
        ds)
    (hfs : fs.length = 14) (j : ℕ) (hj : j < word.length)
    {m : Position 3 × TileType 3 (GluePort String)}
    (hm : m ∈ q6SourcePiece true (q6StateBefore word j) (word.get ⟨j,hj⟩)) :
    ¬ResCell word (m.1 0 + 32 * j) (m.1 1 + 114) (m.1 2) := by
  obtain ⟨S, hp⟩ := q6_geom word hword hfs j hj hm
  have hg := Tile.Construction.Seed.LaneVacant.odd_geoOf_bit S (word.get ⟨j,hj⟩)
  rintro (⟨j', hj', hmem⟩ | hend)
  · have h := Tile.Construction.Seed.LaneVacant.pairOK_imp (d := (j' : ℤ) - j)
      (Tile.Construction.Seed.LaneVacant.colOK_pair Tile.Construction.Seed.LaneVacant.odd_colOK hg
          hp word[j']
        (decide (j' = 0)) hmem) rfl rfl (by simp only; ring)
    rcases h with ⟨hji, hbit⟩ | ⟨hj0, hpos⟩
    · have hjj : j' = j := by omega
      subst hjj
      exact hbit (by rw [List.get_eq_getElem])
    · simp only [decide_eq_true_eq] at hj0
      omega
  · have h := Tile.Construction.Seed.LaneVacant.endOK_imp (d := (word.length : ℤ) - j)
      (Tile.Construction.Seed.LaneVacant.colOK_end Tile.Construction.Seed.LaneVacant.odd_colOK hg hp
          hend) rfl rfl
      (by simp only; ring)
    omega

/-! ## 4. A fed context reads the literal branch word -/

/-- **The fed lane's word is the seed word.** The Q6 stage material of `c`'s actual HEAD
has a recipe for the launch parent need `(-1,1,0)`. That cell is a seed cell
(`fed_gate_occupied`), so an `incoming` recipe would put an actual nonseed occurrence on
it; a receiver recipe has no Q6 writer; the remaining `seed` recipe fixes the word. -/
theorem fed_word {st : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    {run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      placements st}
    {raw : RawSkeleton (SourceHistory.finite placements run)}
    (ancestry : AuthenticatedAncestry raw)
    (materials : Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.AuthenticatedMaterials ancestry)
    {child : (SourceHistory.finite placements run).NonseedOccurrence}
    {c : ReceiverContext code} {role : ReceiverRole hcode hseed c}
    (hreg : (ancestry.registration child).source = .receiver c role)
    (hf : Fed code hcode hseed c) : c.original.bits = fedWord code hcode hseed c := by
  classical
  obtain ⟨h, -, ⟨col, idx, hq, -, -⟩, -⟩ :=
      Tile.Construction.Progress.ReceiverIdentity.receiver_head_root ancestry hreg
  obtain ⟨entry, -, -, -, recipe, realized⟩ :=
    materials.material h (.receiver c .q6) (by rw [hq]; rfl)
  have hmem : (⟨.cut, c.place Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.initialGate⟩ :
      Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.Need) ∈
      Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.needs hcode hseed (.receiver c .q6) := by
    unfold Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.needs
        Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.receiverNeeds
    refine List.mem_map.mpr ⟨Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.initialGate,
        Finset.mem_toList.mpr ?_, rfl⟩
    simp [Tile.Construction.Passes.Tdn.Tdn12PrefixReaderJoin.entryOcc]
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
  have hr := realized i
  generalize recipe i = r at hr
  generalize hn : (Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.needs hcode hseed
      (.receiver c .q6)).get i = need
    at r hr
  rw [hi] at hn
  subst hn
  cases r with
  | receiver context phase need writer allowed site =>
    cases writer <;> simp [Tile.Construction.Passes.Cbp.Adm0.SourceMaterial.receiverWriter]
                        at allowed
  | incoming context phase need allowed gate writer target last gateRef sameSource frame site =>
    exfalso
    obtain ⟨o, hsrc, -, -⟩ := hr.writer (.outgoing writer) rfl
    have hnode := (ancestry.registration o).node_eq
    rw [hsrc] at hnode
    have hpos : ((SourceHistory.finite placements run).placement o).position =
        c.place (Tile.Checker.TreeStock.pos (-1) 1 0) := by
      have h1 := congrArg Prod.fst hnode
      simp only [AuthSource.move] at h1
      rw [← h1, site]
      rfl
    obtain ⟨τ, hτ⟩ := Option.ne_none_iff_exists'.mp (fed_gate_occupied c hf)
    have hval : (simulator code hcode hseed).seedState.1
        (c.place (Tile.Checker.TreeStock.pos (-1) 1 0)) = some τ := by
      rw [Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.seedState_raw]; exact hτ
    exact run.position_ne_of_start_value _ hval (List.get_mem placements o) hpos
  | seed context phase need allowed anchor word receiver side frame gate tile present =>
    unfold fedWord
    rw [word, side, Tile.Construction.Model.ServiceInstallLayout.opp_opp,
        Tile.Construction.Seed.Input.sideIdx_sideIdx]
    rfl

/-! ## 5. Every intake role -/

theorem n_facts (n : ℕ) :
    (Tile.Construction.Model.PayloadScale.r5C n : ℤ) + 2 = Lz n := by
  have hC := Tile.Construction.Model.PayloadScale.r5C_add_two n
  unfold Lz; omega

theorem fedWord_length (c : ReceiverContext code) :
    (fedWord code hcode hseed c).length = Tile.Construction.Model.PayloadScale.r5C
        code.tiles.length + 2 := by
  unfold fedWord
  rw [(nativeSeedInput code hseed).words_length hcode,
      Tile.Construction.Model.PayloadScale.r5C_add_two]

theorem q6_seed (c : ReceiverContext code) (hb : c.receiver ≠ (nativeSeedInput code hseed).origin)
    (hword : Fed code hcode hseed c → c.original.bits = fedWord code hcode hseed c)
    (column : Fin c.original.bits.length) (index : Fin (c.q6Moves column).length) :
    (simulator code hcode hseed).seed
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c)
        (.q6 column index)).1 = none := by
  show (simulator code hcode hseed).seed ((c.q6Moves column).get index).1 = none
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ c.q6Moves column, m = (c.q6Moves column).get index :=
    ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.q6Moves at hm
  dsimp only at hm
  obtain ⟨mv,hmv,rfl⟩ := List.mem_map.mp hm
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩,⟨z0,z1⟩⟩ := Tile.Construction.Intake.ReceiverCube.q6Piece_bounds
      c.original.bits
    c.word_eq c.fields.fields_length column.val column.isLt hmv
  obtain ⟨c0,c1,c2⟩ := Tile.Construction.Intake.ReceiverCube.q6_station_coords
      c.original.bits.length column.val
    column.isLt mv.1
  have hlen : c.original.bits.length = Tile.Construction.Model.PayloadScale.r5C code.tiles.length +
      2 := by
    rw [c.word_eq, ← Tile.Construction.Intake.ReceiverCube.receiverC_eq]
    exact c.fields.full_length
  have hcol := column.isLt
  have hCL := n_facts code.tiles.length
  obtain ⟨-, -, hL, hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts code.tiles.length
  show (simulator code hcode hseed).seed (c.place (Position.translate
    (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
        Tile.Construction.Prefix.PrefixReader.q6serDriver c.original.bits.length
      column.val) mv.1)) = none
  apply lane_seed c hb
  · rw [c0]; omega
  · rw [c0]; omega
  · rw [c1]; omega
  · rw [c1]; omega
  · rw [c2]; omega
  · rw [c2]; omega
  · intro hf _
    rw [c0, c1, c2, ← hword hf]
    exact q6_not_resCell c.original.bits c.word_eq c.fields.fields_length column.val
      column.isLt hmv

theorem chain_seed (c : ReceiverContext code)
    (hb : c.receiver ≠ (nativeSeedInput code hseed).origin)
    (index : Fin c.chainMoves.length) :
    (simulator code hcode hseed).seed
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c)
        (.chain index)).1 = none := by
  show (simulator code hcode hseed).seed (c.chainMoves.get index).1 = none
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ c.chainMoves, m = c.chainMoves.get index :=
    ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.chainMoves at hm
  obtain ⟨mv,hmv,rfl⟩ := List.mem_map.mp hm
  simp only [ReceiverContext.C,ReceiverContext.M,Tile.Construction.Intake.ReceiverCube.receiverC_eq,
    Tile.Construction.Intake.ReceiverCube.receiverM_eq] at hmv
  have hpos : mv.1 ∈ (Tile.Construction.Prefix.ProbeTailDrivers.walkMovesS c.side
      (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
      (Tile.Construction.Model.PayloadScale.r5M code.tiles.length)).map Prod.fst :=
          List.mem_map_of_mem hmv
  rw [Tile.Construction.Probe.TailSim.walkMovesS_pos] at hpos
  obtain ⟨mv',hmv',heq⟩ := List.mem_map.mp hpos
  obtain ⟨e,he,hk⟩ := Tile.Construction.Probe.RegionBounds.walk_key hmv'
  obtain ⟨hbox, hy2⟩ := Tile.Construction.Native.Writers.chain_inBox he
  have hpt : mv.1 = Tile.Construction.Intake.LaneExtra.keyPos e.1 := by
    rw [← hk, ← heq]
    funext i
    fin_cases i <;> rfl
  have hCL := n_facts code.tiles.length
  show (simulator code hcode hseed).seed (c.place mv.1) = none
  rw [hpt]
  apply lane_seed c hb
  · exact hbox.x_lo
  · have := hbox.x_hi; omega
  · omega
  · have := hbox.y_hi; have := hbox.hK; omega
  · have := hbox.z_lo; omega
  · have := hbox.z_hi; omega
  · intro _ _
    simpa only [Tile.Construction.Intake.LaneExtra.keyPos_0,
        Tile.Construction.Intake.LaneExtra.keyPos_1, Tile.Construction.Intake.LaneExtra.keyPos_2]
        using
      Tile.Construction.Intake.LaneExtra.chain_not_resCell
          (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
        (Tile.Construction.Model.PayloadScale.r5M code.tiles.length) (fedWord_length c) e he

/-- A complete P5 chronology cell (CHAIN, PROBE rows, resets) is seed-vacant on a nonseed lane. -/
theorem complete_seed (c : ReceiverContext code)
    (hb : c.receiver ≠ (nativeSeedInput code hseed).origin)
    {pl : (simulator code hcode hseed).Placement}
    (hmem : pl ∈ Tile.Construction.Probe.TailSchedule.completeScheduleS (simulator code hcode hseed)
        c.side
      (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
          (Tile.Construction.Model.PayloadScale.r5M code.tiles.length)
      (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)) :
    (simulator code hcode hseed).seed (c.place pl.position) = none := by
  have hp : pl.position ∈ (Tile.Construction.Probe.TailSchedule.completeScheduleS
      (simulator code hcode hseed) c.side
      (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
          (Tile.Construction.Model.PayloadScale.r5M code.tiles.length)
      (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)).map (·.position) :=
          List.mem_map_of_mem hmem
  obtain ⟨hx,hy,hz⟩ := Tile.Construction.Intake.ReceiverCube.completeS_bounds _ _ _ hp
  rw [Tile.Construction.Probe.TailSchedule.completeScheduleS_positions _
      Tile.Construction.Probe.Instance.probeSystem] at hp
  obtain ⟨pl', hpl', hpe⟩ := List.mem_map.mp hp
  have hcell := Tile.Construction.Intake.ProbeTailInTailNative.schedCell_of_complete_mem _ _ _ _
      hpl'
  obtain ⟨e, he, hek⟩ := List.mem_map.mp hcell
  have h0 : e.1.1 = pl.position 0 := by rw [hek, ← hpe]; rfl
  have h1 : e.1.2.1 = pl.position 1 := by rw [hek, ← hpe]; rfl
  have h2 : e.1.2.2 = pl.position 2 := by rw [hek, ← hpe]; rfl
  have hCL := n_facts code.tiles.length
  rcases Tile.Construction.Intake.LaneExtra.completeSchedule_cases _ _ _ e he with
      hc | ⟨k, hk, hy0, hy1, hz0, hz1⟩
  · have hyz := Tile.Construction.Intake.ProbeTailInTailNative.chainIdx_yz _ _ e hc
    apply lane_seed c hb
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · intro _ _
      rw [← h0, ← h1, ← h2]
      exact Tile.Construction.Intake.LaneExtra.chain_not_resCell _ _ (fedWord_length c) e hc
  · apply lane_seed c hb
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · intro _ h8
      omega

theorem probe_seed (c : ReceiverContext code)
    (hb : c.receiver ≠ (nativeSeedInput code hseed).origin)
    (row : Fin (c.height+1)) (index : Fin (c.probeMoves hcode hseed row).length) :
    (simulator code hcode hseed).seed
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c)
        (.probe row index)).1 = none := by
  show (simulator code hcode hseed).seed ((c.probeMoves hcode hseed row).get index).1 = none
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ c.probeMoves hcode hseed row,
      m = (c.probeMoves hcode hseed row).get index := ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.probeMoves at hm
  obtain ⟨pl,hpl,rfl⟩ := List.mem_map.mp hm
  have hrow : row.val < Tile.Construction.Probe.Word.val c.fields.ds + 1 := by
    have h := row.isLt
    simp only [ReceiverContext.height, Tile.Construction.Intake.ReceiverCube.receiverHeight_eq] at h
    rw [c.probe_eq, Tile.Construction.Intake.ReceiverCube.receiverProbe_eq,
        Tile.Construction.Intake.TailRuns.val_seedProbe]
    exact h
  have hmem : pl ∈ Tile.Construction.Probe.TailSchedule.completeScheduleS
      (simulator code hcode hseed) c.side
      c.C c.M c.fields.ds :=
    Tile.Construction.Intake.ReceiverCube.probe_mem_completeS _ _ _ _ _ row.val hrow pl hpl
  rw [show c.C = Tile.Construction.Model.PayloadScale.r5C _ from
      Tile.Construction.Intake.ReceiverCube.receiverC_eq _,
    show c.M = Tile.Construction.Model.PayloadScale.r5M _ from
        Tile.Construction.Intake.ReceiverCube.receiverM_eq _, c.probe_eq,
    Tile.Construction.Intake.ReceiverCube.receiverProbe_eq] at hmem
  exact complete_seed c hb hmem

theorem reset_seed (c : ReceiverContext code)
    (hb : c.receiver ≠ (nativeSeedInput code hseed).origin)
    (row : Fin c.height) (index : Fin (c.resetMoves hcode hseed row).length) :
    (simulator code hcode hseed).seed
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c)
        (.reset row index)).1 = none := by
  show (simulator code hcode hseed).seed ((c.resetMoves hcode hseed row).get index).1 = none
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ c.resetMoves hcode hseed row,
      m = (c.resetMoves hcode hseed row).get index := ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.resetMoves at hm
  obtain ⟨pl,hpl,rfl⟩ := List.mem_map.mp hm
  have hrow := row.isLt
  simp only
      [ReceiverContext.C, ReceiverContext.M, Tile.Construction.Intake.ReceiverCube.receiverC_eq,
    Tile.Construction.Intake.ReceiverCube.receiverM_eq, c.probe_eq,
        Tile.Construction.Intake.ReceiverCube.receiverProbe_eq] at hpl
  simp only [ReceiverContext.height, Tile.Construction.Intake.ReceiverCube.receiverHeight_eq]
      at hrow
  rw [← Tile.Construction.Intake.TailRuns.val_seedProbe] at hrow
  exact complete_seed c hb (Tile.Construction.Intake.ReceiverCube.reset_mem_completeS _ _ _ _ _ _
      hrow pl hpl)

theorem apex_seed (c : ReceiverContext code)
    (hb : c.receiver ≠ (nativeSeedInput code hseed).origin) (index : Fin 55) :
    (simulator code hcode hseed).seed
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c)
        (.apex index)).1 = none := by
  rw [Tile.Construction.Intake.OwnIntakeRet.apex_lane]
  have hoff := Tile.Construction.Native.ZoneTable.apexOff_bounds index
  obtain ⟨-, -, hL, hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts code.tiles.length
  apply lane_seed c hb <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] <;> (try intro _ _) <;> omega

theorem claim_seed (c : ReceiverContext code)
    (hb : c.receiver ≠ (nativeSeedInput code hseed).origin) :
    (simulator code hcode hseed).seed
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) .claim).1 = none := by
  rw [Tile.Construction.Intake.OwnIntakeRet.claim_lane]
  obtain ⟨-, -, hL, hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts code.tiles.length
  apply lane_seed c hb <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] <;> (try intro _ _) <;> omega

/-! ## 6. `SeedIntake` -/

/-- **`SeedIntake`**: every `I(c)` site is vacant in the native seed. -/
theorem seedIntake : SeedIntake code hcode hseed := by
  intro st placements run raw ancestry materials child c role hreg _ _ hund r hr
  left
  have hb := Tile.Construction.Seed.Interior.ne_origin_of_undecoded
    (SourceHistory.finite placements run).producible hund
  have hword : Fed code hcode hseed c → c.original.bits = fedWord code hcode hseed c :=
    fed_word ancestry materials hreg
  have hi := Tile.Construction.Intake.Bands.isIntake_of_mem c r hr
  cases r with
  | q6 column index => exact q6_seed c hb hword column index
  | chain index => exact chain_seed c hb index
  | probe row index => exact probe_seed c hb row index
  | reset row index => exact reset_seed c hb row index
  | apex index => exact apex_seed c hb index
  | claim => exact claim_seed c hb
  | ret index => exact hi.elim
  | cd index => exact hi.elim

#print axioms lane_seed_arith
#print axioms lane_seed
#print axioms fed_gate_occupied
#print axioms q6_not_resCell
#print axioms fed_word
#print axioms complete_seed
#print axioms seedIntake

end
end Tile.Construction.Seed.Intake
