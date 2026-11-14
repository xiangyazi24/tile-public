/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.OwnedFamFHeadsL

/-!
# Family `f`: separation of the literal stems 47..93 from `ln0H :: Hrest`

Each `sep_k` is the prefix-incomparability of the literal stem `k` of `OwnedFamF.fStems`
with the 54 literal heads: the stem is decoded once to its character list, and the comparison
with the head character lists `HL` is decided.  No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.OwnedFamF

open Tile.Section4.Round3.OwnedCore

theorem sep_47 : Sep "c43-r1-north[north17[base,even-jog[o,o:kD" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','e','v','e','n','-','j','o','g','[','o',',','o',':','k','D'])
    (by decide +kernel) (by decide +kernel)
theorem sep_48 : Sep "c43-r1-north[north17[base,even-drop[o,o:kD" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','e','v','e','n','-','d','r','o','p','[','o',',','o',':','k','D'])
    (by decide +kernel) (by decide +kernel)
theorem sep_49 : Sep "c43-r1-north[north17[base,odd-repair[o,o:kD" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','o','d','d','-','r','e','p','a','i','r','[','o',',','o',':','k','D'])
    (by decide +kernel) (by decide +kernel)
theorem sep_50 : Sep "c43-r1-north[north17[base,return[o,o:kD" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','r','e','t','u','r','n','[','o',',','o',':','k','D'])
    (by decide +kernel) (by decide +kernel)
theorem sep_51 : Sep "c43-r1-north[north17[bridge,o,o:kD" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','r','i','d','g','e',',','o',',','o',':','k','D'])
    (by decide +kernel) (by decide +kernel)
theorem sep_52 : Sep "c43-r1-guide-in[o,D" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','g','u','i','d','e','-','i','n','[','o',',','D'])
    (by decide +kernel) (by decide +kernel)
theorem sep_53 : Sep "c43-r1-edge[guide,o,D" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','e','d','g','e','[','g','u','i','d','e',',','o',',','D'])
    (by decide +kernel) (by decide +kernel)
theorem sep_54 : Sep "c43-r1-guide-fork[o,D" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','g','u','i','d','e','-','f','o','r','k','[','o',',','D'])
    (by decide +kernel) (by decide +kernel)
theorem sep_55 : Sep "c43-r1-north[north17[base,lo[o,o:kL" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','l','o','[','o',',','o',':','k','L'])
    (by decide +kernel) (by decide +kernel)
theorem sep_56 : Sep "c43-r1-north[north17[base,ln[o,o:kL" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','l','n','[','o',',','o',':','k','L'])
    (by decide +kernel) (by decide +kernel)
theorem sep_57 : Sep "c43-r1-north[north17[base,bi[o,o:kL" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','b','i','[','o',',','o',':','k','L'])
    (by decide +kernel) (by decide +kernel)
theorem sep_58 : Sep "c43-r1-north[north17[base,cp[o,o:kL" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','c','p','[','o',',','o',':','k','L'])
    (by decide +kernel) (by decide +kernel)
theorem sep_59 : Sep "c43-r1-north[north17[base,branch[o,o:kL" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','b','r','a','n','c','h','[','o',',','o',':','k','L'])
    (by decide +kernel) (by decide +kernel)
theorem sep_60 : Sep "c43-r1-north[north17[base,q[o,o:kL" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','q','[','o',',','o',':','k','L'])
    (by decide +kernel) (by decide +kernel)
theorem sep_61 : Sep "c43-r1-north[north17[base,d[o,o:kL" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','d','[','o',',','o',':','k','L'])
    (by decide +kernel) (by decide +kernel)
theorem sep_62 : Sep "c43-r1-north[north17[base,sa[o,o:kL" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','s','a','[','o',',','o',':','k','L'])
    (by decide +kernel) (by decide +kernel)
theorem sep_63 : Sep "c43-r1-north[north17[base,store[o,o:kL" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','s','t','o','r','e','[','o',',','o',':','k','L'])
    (by decide +kernel) (by decide +kernel)
theorem sep_64 : Sep "c43-r1-north[north17[base,np[o,o:kL" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','n','p','[','o',',','o',':','k','L'])
    (by decide +kernel) (by decide +kernel)
theorem sep_65 : Sep "c43-r1-north[north17[base,even-jog[o,o:kL" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','e','v','e','n','-','j','o','g','[','o',',','o',':','k','L'])
    (by decide +kernel) (by decide +kernel)
theorem sep_66 : Sep "c43-r1-north[north17[base,even-drop[o,o:kL" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','e','v','e','n','-','d','r','o','p','[','o',',','o',':','k','L'])
    (by decide +kernel) (by decide +kernel)
theorem sep_67 : Sep "c43-r1-north[north17[base,odd-repair[o,o:kL" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','o','d','d','-','r','e','p','a','i','r','[','o',',','o',':','k','L'])
    (by decide +kernel) (by decide +kernel)
theorem sep_68 : Sep "c43-r1-north[north17[base,return[o,o:kL" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','r','e','t','u','r','n','[','o',',','o',':','k','L'])
    (by decide +kernel) (by decide +kernel)
theorem sep_69 : Sep "c43-r1-north[north17[bridge,o,o:kL" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','r','i','d','g','e',',','o',',','o',':','k','L'])
    (by decide +kernel) (by decide +kernel)
theorem sep_70 : Sep "c43-r1-guide-in[o,L" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','g','u','i','d','e','-','i','n','[','o',',','L'])
    (by decide +kernel) (by decide +kernel)
theorem sep_71 : Sep "c43-r1-edge[guide,o,L" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','e','d','g','e','[','g','u','i','d','e',',','o',',','L'])
    (by decide +kernel) (by decide +kernel)
theorem sep_72 : Sep "c43-r1-guide-fork[o,L" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','g','u','i','d','e','-','f','o','r','k','[','o',',','L'])
    (by decide +kernel) (by decide +kernel)
theorem sep_73 : Sep "c43-r1-reset-start[o,T" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','r','e','s','e','t','-','s','t','a','r','t','[','o',',','T'])
    (by decide +kernel) (by decide +kernel)
theorem sep_74 : Sep "c43-r1-reset-start[o,D" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','r','e','s','e','t','-','s','t','a','r','t','[','o',',','D'])
    (by decide +kernel) (by decide +kernel)
theorem sep_75 : Sep "c43-r1-reset-start[o,L" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','r','e','s','e','t','-','s','t','a','r','t','[','o',',','L'])
    (by decide +kernel) (by decide +kernel)
theorem sep_76 : Sep "c43-r1-reset-start[o,I" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','r','e','s','e','t','-','s','t','a','r','t','[','o',',','I'])
    (by decide +kernel) (by decide +kernel)
theorem sep_77 : Sep "c43-r1-reset-start[o,Q6SER-l" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','r','e','s','e','t','-','s','t','a','r','t','[','o',',','Q','6','S','E','R','-','l'])
    (by decide +kernel) (by decide +kernel)
theorem sep_78 : Sep "c43-r1-reset-start[o,dormant-b" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','r','e','s','e','t','-','s','t','a','r','t','[','o',',','d','o','r','m','a','n','t','-','b'])
    (by decide +kernel) (by decide +kernel)
theorem sep_79 : Sep "c43-r1-reset-start[o,dormant-T" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','r','e','s','e','t','-','s','t','a','r','t','[','o',',','d','o','r','m','a','n','t','-','T'])
    (by decide +kernel) (by decide +kernel)
theorem sep_80 : Sep "c43-r1-reset-start[o,dormant-L" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','r','e','s','e','t','-','s','t','a','r','t','[','o',',','d','o','r','m','a','n','t','-','L'])
    (by decide +kernel) (by decide +kernel)
theorem sep_81 : Sep "c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD," H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','n','o','r','t','h','[','n','o','r','t','h','1','7','[','b','a','s','e',',','l','o','[','o',',','o',':','k','Q','6','S','E','R','.','H','E','A','D',','])
    (by decide +kernel) (by decide +kernel)
theorem sep_82 : Sep "c43-r1-edge[t" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','e','d','g','e','[','t'])
    (by decide +kernel) (by decide +kernel)
theorem sep_83 : Sep "c43-r1-edge[l" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','e','d','g','e','[','l'])
    (by decide +kernel) (by decide +kernel)
theorem sep_84 : Sep "c43-r1-edge[w" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','e','d','g','e','[','w'])
    (by decide +kernel) (by decide +kernel)
theorem sep_85 : Sep "c43-r1-edge[h" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','e','d','g','e','[','h'])
    (by decide +kernel) (by decide +kernel)
theorem sep_86 : Sep "c43-r1-edge[d" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','e','d','g','e','[','d'])
    (by decide +kernel) (by decide +kernel)
theorem sep_87 : Sep "c43-r1-reset-t" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','r','e','s','e','t','-','t'])
    (by decide +kernel) (by decide +kernel)
theorem sep_88 : Sep "c43-r1-reset-l" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','r','e','s','e','t','-','l'])
    (by decide +kernel) (by decide +kernel)
theorem sep_89 : Sep "c43-r1-reset-w" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','r','e','s','e','t','-','w'])
    (by decide +kernel) (by decide +kernel)
theorem sep_90 : Sep "c43-r1-reset-a" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','r','e','s','e','t','-','a'])
    (by decide +kernel) (by decide +kernel)
theorem sep_91 : Sep "c43-r1-reset-u" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','r','e','s','e','t','-','u'])
    (by decide +kernel) (by decide +kernel)
theorem sep_92 : Sep "c43-r1-shear[" H :=
  sep_of_list (a := ['c','4','3','-','r','1','-','s','h','e','a','r','['])
    (by decide +kernel) (by decide +kernel)
theorem sep_93 : Sep "UNUSED-EXCURSION-LABEL" H :=
  sep_of_list (a := ['U','N','U','S','E','D','-','E','X','C','U','R','S','I','O','N','-','L','A','B','E','L'])
    (by decide +kernel) (by decide +kernel)

end Tile.Section4.Round3.OwnedFamF

#print axioms Tile.Section4.Round3.OwnedFamF.sep_47
#print axioms Tile.Section4.Round3.OwnedFamF.sep_93
