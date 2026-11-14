/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- GENERATED Q6SER STOCK CHECK. DO NOT EDIT BY HAND. -/
module
public import Tile.Section4.Round3.Q6serGen.Check.Base
public import Tile.Section4.Round3.Q6serGen.Check.Ym.sound00
public import Tile.Section4.Round3.Q6serGen.Check.Ym.sound01
public import Tile.Section4.Round3.Q6serGen.Check.Ym.sound02
public import Tile.Section4.Round3.Q6serGen.Check.Ym.sound03
public import Tile.Section4.Round3.Q6serGen.Check.Ym.complete00
public import Tile.Section4.Round3.Q6serGen.Check.Ym.complete01
public import Tile.Section4.Round3.Q6serGen.Check.Ym.complete02
public import Tile.Section4.Round3.Q6serGen.Check.Ym.complete03
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT007
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT000
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT001
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT002
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT003
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT004
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT005
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT006
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT007

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.Q6serGen

open Tile.Checker.IndexTree Tile.Checker.TreeStock

theorem stock_bucket_wf_Ym : (stock.bucket ym).wfB = true := by decide +kernel

theorem stock_bucket_size_Ym : (stock.bucket ym).size ≤ labelCount := by decide +kernel

theorem stock_sound_Ym :
    ∀ c i, i ∈ stock.bucketAt ym c → i < stock.count ∧ (stock.rowAt i).code ym = c + 1 :=
  Stock.sound_of_chunks stock ym 4096 27 stock_bucket_wf_Ym
    (le_trans stock_bucket_size_Ym (by decide)) fun k hk =>
    match k, hk with
    | 0, _ => stock_sound_Ym_0
    | 1, _ => stock_sound_Ym_1
    | 2, _ => stock_sound_Ym_2
    | 3, _ => stock_sound_Ym_3
    | 4, _ => stock_sound_Ym_4
    | 5, _ => stock_sound_Ym_5
    | 6, _ => stock_sound_Ym_6
    | 7, _ => stock_sound_Ym_7
    | 8, _ => stock_sound_Ym_8
    | 9, _ => stock_sound_Ym_9
    | 10, _ => stock_sound_Ym_10
    | 11, _ => stock_sound_Ym_11
    | 12, _ => stock_sound_Ym_12
    | 13, _ => stock_sound_Ym_13
    | 14, _ => stock_sound_Ym_14
    | 15, _ => stock_sound_Ym_15
    | 16, _ => stock_sound_Ym_16
    | 17, _ => stock_sound_Ym_17
    | 18, _ => stock_sound_Ym_18
    | 19, _ => stock_sound_Ym_19
    | 20, _ => stock_sound_Ym_20
    | 21, _ => stock_sound_Ym_21
    | 22, _ => stock_sound_Ym_22
    | 23, _ => stock_sound_Ym_23
    | 24, _ => stock_sound_Ym_24
    | 25, _ => stock_sound_Ym_25
    | 26, _ => stock_sound_Ym_26
    | _ + 27, hk => absurd hk (by omega)

theorem stock_complete_Ym :
    ∀ i, i < stock.count → ∀ c, (stock.rowAt i).code ym = c + 1 → i ∈ stock.bucketAt ym c :=
  Stock.complete_of_chunks stock ym 4096 27 (by rw [stock_count]; decide)
    fun k hk =>
    match k, hk with
    | 0, _ => stock_complete_Ym_0
    | 1, _ => stock_complete_Ym_1
    | 2, _ => stock_complete_Ym_2
    | 3, _ => stock_complete_Ym_3
    | 4, _ => stock_complete_Ym_4
    | 5, _ => stock_complete_Ym_5
    | 6, _ => stock_complete_Ym_6
    | 7, _ => stock_complete_Ym_7
    | 8, _ => stock_complete_Ym_8
    | 9, _ => stock_complete_Ym_9
    | 10, _ => stock_complete_Ym_10
    | 11, _ => stock_complete_Ym_11
    | 12, _ => stock_complete_Ym_12
    | 13, _ => stock_complete_Ym_13
    | 14, _ => stock_complete_Ym_14
    | 15, _ => stock_complete_Ym_15
    | 16, _ => stock_complete_Ym_16
    | 17, _ => stock_complete_Ym_17
    | 18, _ => stock_complete_Ym_18
    | 19, _ => stock_complete_Ym_19
    | 20, _ => stock_complete_Ym_20
    | 21, _ => stock_complete_Ym_21
    | 22, _ => stock_complete_Ym_22
    | 23, _ => stock_complete_Ym_23
    | 24, _ => stock_complete_Ym_24
    | 25, _ => stock_complete_Ym_25
    | 26, _ => stock_complete_Ym_26
    | _ + 27, hk => absurd hk (by omega)

end Tile.Section4.Round3.Q6serGen
