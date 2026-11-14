/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- GENERATED PROBE6 STATION CERTIFICATE. DO NOT EDIT BY HAND. -/
module
public import Tile.Section4.Round3.Q6serGen.ProbeChecks.P000
public import Tile.Section4.Round3.Q6serGen.ProbeChecks.P001
public import Tile.Section4.Round3.Q6serGen.ProbeChecks.P002
public import Tile.Section4.Round3.Q6serGen.ProbeChecks.P003
public import Tile.Section4.Round3.Q6serGen.ProbeChecks.P004
public import Tile.Section4.Round3.Q6serGen.ProbeChecks.P005
public import Tile.Section4.Round3.Q6serGen.ProbeChecks.P006
public import Tile.Section4.Round3.Q6serGen.ProbeChecks.P007
public import Tile.Section4.Round3.Q6serGen.ProbeChecks.P008
public import Tile.Section4.Round3.Q6serGen.ProbeChecks.P009
public import Tile.Section4.Round3.Q6serGen.ProbeChecks.P010
public import Tile.Section4.Round3.Q6serGen.ProbeChecks.P011
public import Tile.Section4.Round3.Q6serGen.ProbeChecks.P012
public import Tile.Section4.Round3.Q6serGen.ProbeChecks.P013
public import Tile.Section4.Round3.Q6serGen.ProbeChecks.P014
public import Tile.Section4.Round3.Q6serGen.ProbeChecks.P015

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.Q6serGen

/-- **Every PROBE6 station template checks**, at both parities. -/
theorem pstationOK_all (p : Parity) (s : PState) : ∀ b, pstationOK p s b = true := by
  cases p <;> cases s
  · exact pstationOK_even_p_BAD
  · exact pstationOK_even_p_DONE_b0_seen1_p
  · exact pstationOK_even_p_DONE_b1_seen1_p
  · exact pstationOK_even_p_E_b0_seen1_p
  · exact pstationOK_even_p_E_b0_seen1_p0
  · exact pstationOK_even_p_E_b0_seen1_p00
  · exact pstationOK_even_p_E_b0_seen1_p001
  · exact pstationOK_even_p_E_b0_seen1_p0010
  · exact pstationOK_even_p_E_b0_seen1_p00100
  · exact pstationOK_even_p_E_b1_seen1_p
  · exact pstationOK_even_p_E_b1_seen1_p0
  · exact pstationOK_even_p_E_b1_seen1_p00
  · exact pstationOK_even_p_E_b1_seen1_p001
  · exact pstationOK_even_p_E_b1_seen1_p0010
  · exact pstationOK_even_p_E_b1_seen1_p00100
  · exact pstationOK_even_p_HEAD
  · exact pstationOK_even_p_P_b0_seen1_p
  · exact pstationOK_even_p_P_b0_seen1_p0
  · exact pstationOK_even_p_P_b0_seen1_p00
  · exact pstationOK_even_p_P_b0_seen1_p000
  · exact pstationOK_even_p_P_b0_seen1_p0000
  · exact pstationOK_even_p_P_b0_seen1_p00000
  · exact pstationOK_even_p_P_b0_seen1_p00001
  · exact pstationOK_even_p_P_b0_seen1_p0001
  · exact pstationOK_even_p_P_b0_seen1_p00010
  · exact pstationOK_even_p_P_b1_seen0_p
  · exact pstationOK_even_p_P_b1_seen0_p0
  · exact pstationOK_even_p_P_b1_seen0_p00
  · exact pstationOK_even_p_P_b1_seen0_p000
  · exact pstationOK_even_p_P_b1_seen0_p0000
  · exact pstationOK_even_p_P_b1_seen0_p00000
  · exact pstationOK_even_p_P_b1_seen0_p00001
  · exact pstationOK_even_p_P_b1_seen1_p
  · exact pstationOK_even_p_P_b1_seen1_p0
  · exact pstationOK_even_p_P_b1_seen1_p00
  · exact pstationOK_even_p_P_b1_seen1_p000
  · exact pstationOK_even_p_P_b1_seen1_p0000
  · exact pstationOK_even_p_P_b1_seen1_p00000
  · exact pstationOK_even_p_P_b1_seen1_p00001
  · exact pstationOK_even_p_P_b1_seen1_p0001
  · exact pstationOK_even_p_P_b1_seen1_p00010
  · exact pstationOK_even_p_S_b1_seen0_p
  · exact pstationOK_even_p_S_b1_seen0_p0
  · exact pstationOK_even_p_S_b1_seen0_p00
  · exact pstationOK_even_p_S_b1_seen0_p000
  · exact pstationOK_even_p_S_b1_seen0_p0001
  · exact pstationOK_even_p_S_b1_seen0_p00010
  · exact pstationOK_odd_p_BAD
  · exact pstationOK_odd_p_DONE_b0_seen1_p
  · exact pstationOK_odd_p_DONE_b1_seen1_p
  · exact pstationOK_odd_p_E_b0_seen1_p
  · exact pstationOK_odd_p_E_b0_seen1_p0
  · exact pstationOK_odd_p_E_b0_seen1_p00
  · exact pstationOK_odd_p_E_b0_seen1_p001
  · exact pstationOK_odd_p_E_b0_seen1_p0010
  · exact pstationOK_odd_p_E_b0_seen1_p00100
  · exact pstationOK_odd_p_E_b1_seen1_p
  · exact pstationOK_odd_p_E_b1_seen1_p0
  · exact pstationOK_odd_p_E_b1_seen1_p00
  · exact pstationOK_odd_p_E_b1_seen1_p001
  · exact pstationOK_odd_p_E_b1_seen1_p0010
  · exact pstationOK_odd_p_E_b1_seen1_p00100
  · exact pstationOK_odd_p_HEAD
  · exact pstationOK_odd_p_P_b0_seen1_p
  · exact pstationOK_odd_p_P_b0_seen1_p0
  · exact pstationOK_odd_p_P_b0_seen1_p00
  · exact pstationOK_odd_p_P_b0_seen1_p000
  · exact pstationOK_odd_p_P_b0_seen1_p0000
  · exact pstationOK_odd_p_P_b0_seen1_p00000
  · exact pstationOK_odd_p_P_b0_seen1_p00001
  · exact pstationOK_odd_p_P_b0_seen1_p0001
  · exact pstationOK_odd_p_P_b0_seen1_p00010
  · exact pstationOK_odd_p_P_b1_seen0_p
  · exact pstationOK_odd_p_P_b1_seen0_p0
  · exact pstationOK_odd_p_P_b1_seen0_p00
  · exact pstationOK_odd_p_P_b1_seen0_p000
  · exact pstationOK_odd_p_P_b1_seen0_p0000
  · exact pstationOK_odd_p_P_b1_seen0_p00000
  · exact pstationOK_odd_p_P_b1_seen0_p00001
  · exact pstationOK_odd_p_P_b1_seen1_p
  · exact pstationOK_odd_p_P_b1_seen1_p0
  · exact pstationOK_odd_p_P_b1_seen1_p00
  · exact pstationOK_odd_p_P_b1_seen1_p000
  · exact pstationOK_odd_p_P_b1_seen1_p0000
  · exact pstationOK_odd_p_P_b1_seen1_p00000
  · exact pstationOK_odd_p_P_b1_seen1_p00001
  · exact pstationOK_odd_p_P_b1_seen1_p0001
  · exact pstationOK_odd_p_P_b1_seen1_p00010
  · exact pstationOK_odd_p_S_b1_seen0_p
  · exact pstationOK_odd_p_S_b1_seen0_p0
  · exact pstationOK_odd_p_S_b1_seen0_p00
  · exact pstationOK_odd_p_S_b1_seen0_p000
  · exact pstationOK_odd_p_S_b1_seen0_p0001
  · exact pstationOK_odd_p_S_b1_seen0_p00010

#print axioms pstationOK_all

end Tile.Section4.Round3.Q6serGen
