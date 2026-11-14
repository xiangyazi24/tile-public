/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.OwnedFamFHeadsL

/-!
# Family `f`: separation of the literal stems 0..46 from `ln0H :: Hrest`

Each `sep_k` is the prefix-incomparability of the literal stem `k` of `OwnedFamF.fStems`
with the 54 literal heads: the stem is decoded once to its character list, and the comparison
with the head character lists `HL` is decided.  No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.OwnedFamF

open Tile.Section4.Round3.OwnedCore

theorem sep_0 : Sep "c43-r1-north[north17[base,lo[e" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','l','o','[','e'])
    (by decide +kernel) (by decide +kernel)
theorem sep_1 : Sep "c43-r1-north[north17[base,ln[e" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','l','n','[','e'])
    (by decide +kernel) (by decide +kernel)
theorem sep_2 : Sep "c43-r1-north[north17[base,bi[e" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','b','i','[','e'])
    (by decide +kernel) (by decide +kernel)
theorem sep_3 : Sep "c43-r1-north[north17[base,cp[e" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','c','p','[','e'])
    (by decide +kernel) (by decide +kernel)
theorem sep_4 : Sep "c43-r1-north[north17[base,branch[e" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','b','r','a','n','c','h','[','e'])
    (by decide +kernel) (by decide +kernel)
theorem sep_5 : Sep "c43-r1-north[north17[base,q[e" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','q','[','e'])
    (by decide +kernel) (by decide +kernel)
theorem sep_6 : Sep "c43-r1-north[north17[base,d[e" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','d','[','e'])
    (by decide +kernel) (by decide +kernel)
theorem sep_7 : Sep "c43-r1-north[north17[base,sa[e" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','s','a','[','e'])
    (by decide +kernel) (by decide +kernel)
theorem sep_8 : Sep "c43-r1-north[north17[base,store[e" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','s','t','o','r','e','[','e'])
    (by decide +kernel) (by decide +kernel)
theorem sep_9 : Sep "c43-r1-north[north17[base,np[e" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','n','p','[','e'])
    (by decide +kernel) (by decide +kernel)
theorem sep_10 : Sep "c43-r1-north[north17[base,even-jog[e" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','e','v','e','n','-','j','o','g','[','e'])
    (by decide +kernel) (by decide +kernel)
theorem sep_11 : Sep "c43-r1-north[north17[base,even-drop[e" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','e','v','e','n','-','d','r','o','p','[','e'])
    (by decide +kernel) (by decide +kernel)
theorem sep_12 : Sep "c43-r1-north[north17[base,odd-repair[e" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','o','d','d','-','r','e','p','a','i','r','[','e'])
    (by decide +kernel) (by decide +kernel)
theorem sep_13 : Sep "c43-r1-north[north17[base,return[e" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','r','e','t','u','r','n','[','e'])
    (by decide +kernel) (by decide +kernel)
theorem sep_14 : Sep "c43-r1-north[north17[bridge,e" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','r','i','d','g','e',',','e'])
    (by decide +kernel) (by decide +kernel)
theorem sep_15 : Sep "c43-r1-guide-in[e" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','g','u','i','d','e','-','i','n','[','e'])
    (by decide +kernel) (by decide +kernel)
theorem sep_16 : Sep "c43-r1-edge[guide,e" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','e','d','g','e','[','g','u','i','d','e',',','e'])
    (by decide +kernel) (by decide +kernel)
theorem sep_17 : Sep "c43-r1-guide-fork[e" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','g','u','i','d','e','-','f','o','r','k','[','e'])
    (by decide +kernel) (by decide +kernel)
theorem sep_18 : Sep "c43-r1-reset-start[e" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','r','e','s','e','t','-','s','t','a','r','t','[','e'])
    (by decide +kernel) (by decide +kernel)
theorem sep_19 : Sep "c43-r1-north[north17[base,lo[o,o:kT" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','l','o','[','o',',','o',':','k','T'])
    (by decide +kernel) (by decide +kernel)
theorem sep_20 : Sep "c43-r1-north[north17[base,ln[o,o:kT" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','l','n','[','o',',','o',':','k','T'])
    (by decide +kernel) (by decide +kernel)
theorem sep_21 : Sep "c43-r1-north[north17[base,bi[o,o:kT" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','b','i','[','o',',','o',':','k','T'])
    (by decide +kernel) (by decide +kernel)
theorem sep_22 : Sep "c43-r1-north[north17[base,cp[o,o:kT" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','c','p','[','o',',','o',':','k','T'])
    (by decide +kernel) (by decide +kernel)
theorem sep_23 : Sep "c43-r1-north[north17[base,branch[o,o:kT" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','b','r','a','n','c','h','[','o',',','o',':','k','T'])
    (by decide +kernel) (by decide +kernel)
theorem sep_24 : Sep "c43-r1-north[north17[base,q[o,o:kT" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','q','[','o',',','o',':','k','T'])
    (by decide +kernel) (by decide +kernel)
theorem sep_25 : Sep "c43-r1-north[north17[base,d[o,o:kT" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','d','[','o',',','o',':','k','T'])
    (by decide +kernel) (by decide +kernel)
theorem sep_26 : Sep "c43-r1-north[north17[base,sa[o,o:kT" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','s','a','[','o',',','o',':','k','T'])
    (by decide +kernel) (by decide +kernel)
theorem sep_27 : Sep "c43-r1-north[north17[base,store[o,o:kT" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','s','t','o','r','e','[','o',',','o',':','k','T'])
    (by decide +kernel) (by decide +kernel)
theorem sep_28 : Sep "c43-r1-north[north17[base,np[o,o:kT" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','n','p','[','o',',','o',':','k','T'])
    (by decide +kernel) (by decide +kernel)
theorem sep_29 : Sep "c43-r1-north[north17[base,even-jog[o,o:kT" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','e','v','e','n','-','j','o','g','[','o',',','o',':','k','T'])
    (by decide +kernel) (by decide +kernel)
theorem sep_30 : Sep "c43-r1-north[north17[base,even-drop[o,o:kT" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','e','v','e','n','-','d','r','o','p','[','o',',','o',':','k','T'])
    (by decide +kernel) (by decide +kernel)
theorem sep_31 : Sep "c43-r1-north[north17[base,odd-repair[o,o:kT" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','o','d','d','-','r','e','p','a','i','r','[','o',',','o',':','k','T'])
    (by decide +kernel) (by decide +kernel)
theorem sep_32 : Sep "c43-r1-north[north17[base,return[o,o:kT" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','r','e','t','u','r','n','[','o',',','o',':','k','T'])
    (by decide +kernel) (by decide +kernel)
theorem sep_33 : Sep "c43-r1-north[north17[bridge,o,o:kT" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','r','i','d','g','e',',','o',',','o',':','k','T'])
    (by decide +kernel) (by decide +kernel)
theorem sep_34 : Sep "c43-r1-guide-in[o,T" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','g','u','i','d','e','-','i','n','[','o',',','T'])
    (by decide +kernel) (by decide +kernel)
theorem sep_35 : Sep "c43-r1-edge[guide,o,T" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','e','d','g','e','[','g','u','i','d','e',',','o',',','T'])
    (by decide +kernel) (by decide +kernel)
theorem sep_36 : Sep "c43-r1-guide-fork[o,T" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','g','u','i','d','e','-','f','o','r','k','[','o',',','T'])
    (by decide +kernel) (by decide +kernel)
theorem sep_37 : Sep "c43-r1-north[north17[base,lo[o,o:kD" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','l','o','[','o',',','o',':','k','D'])
    (by decide +kernel) (by decide +kernel)
theorem sep_38 : Sep "c43-r1-north[north17[base,ln[o,o:kD" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','l','n','[','o',',','o',':','k','D'])
    (by decide +kernel) (by decide +kernel)
theorem sep_39 : Sep "c43-r1-north[north17[base,bi[o,o:kD" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','b','i','[','o',',','o',':','k','D'])
    (by decide +kernel) (by decide +kernel)
theorem sep_40 : Sep "c43-r1-north[north17[base,cp[o,o:kD" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','c','p','[','o',',','o',':','k','D'])
    (by decide +kernel) (by decide +kernel)
theorem sep_41 : Sep "c43-r1-north[north17[base,branch[o,o:kD" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','b','r','a','n','c','h','[','o',',','o',':','k','D'])
    (by decide +kernel) (by decide +kernel)
theorem sep_42 : Sep "c43-r1-north[north17[base,q[o,o:kD" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','q','[','o',',','o',':','k','D'])
    (by decide +kernel) (by decide +kernel)
theorem sep_43 : Sep "c43-r1-north[north17[base,d[o,o:kD" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','d','[','o',',','o',':','k','D'])
    (by decide +kernel) (by decide +kernel)
theorem sep_44 : Sep "c43-r1-north[north17[base,sa[o,o:kD" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','s','a','[','o',',','o',':','k','D'])
    (by decide +kernel) (by decide +kernel)
theorem sep_45 : Sep "c43-r1-north[north17[base,store[o,o:kD" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','s','t','o','r','e','[','o',',','o',':','k','D'])
    (by decide +kernel) (by decide +kernel)
theorem sep_46 : Sep "c43-r1-north[north17[base,np[o,o:kD" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','n','p','[','o',',','o',':','k','D'])
    (by decide +kernel) (by decide +kernel)

end Tile.Section4.Round3.OwnedFamF

#print axioms Tile.Section4.Round3.OwnedFamF.sep_0
#print axioms Tile.Section4.Round3.OwnedFamF.sep_46
