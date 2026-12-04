import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part093
noncomputable def c114M : Machine 4 := unpackMachine4 14784688677
noncomputable def c114tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5d1a39ce7a1746ce739e85d1a000e7800458e7abd0011739eaf4174680739e800098bb97100006aee890011601e2e60002000058c00000000601664800018000018bba2400026aee5c4
noncomputable def c114tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x22e839e9b7c8ba4e7a6df22cc000120c0458f17a3a01173d5e8e88ba00786df22e939cf4d48ba0073d3522e839cf4d40020f1772d000177448048b30003c2500093d5dcb40458000302
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9cf439e803c4f571e2f39cc7398073d5dd8bb80018000), (unpackWindows 5 3 5 0x1174011645980020000), c114t⟩
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tl.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tr.values = true := by
  decide +kernel
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 2) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 16064688677
noncomputable def c115tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc30730c1cc004033c30cf000c1000f03330cccc33030000c0c03000cc0c03c
noncomputable def c115tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03f30cff3cc2cc3083cc2300cc3002cc0080ccdcf304c0cd3333430c2
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c115t⟩
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tl.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tr.values = true := by
  decide +kernel
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 2) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 17344688677
noncomputable def c116tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30334033c003040cc10ccc33330000c3303000cc0003c
noncomputable def c116tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cff3cc2300ccc03f0c30b30c2333343002cc0083cc2
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c116t⟩
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tl.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tr.values = true := by
  decide +kernel
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 2) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 18624688677
noncomputable def c117tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0c33cfccc0003c3c0f03330cccc0f030000c3303000cc0f330
noncomputable def c117tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330cd03334c0cdf033430cdfccf000c10ccf3333c3ccf00cc1
noncomputable def c117tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246588) c117tll c117tlr
noncomputable def c117trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3083cc20c30b30c23c30bfccd0c00b3ccdf33343ccd3f337f002
noncomputable def c117trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33ff0cff3cf3300ffc03ff00cf30333f30bfcc2300cf30f3
noncomputable def c117tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212162) c117trl c117trr
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c117t⟩
theorem c117tll_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tll.values = true := by
  decide +kernel
theorem c117tlr_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tlr.values = true := by
  decide +kernel
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246588) c117tll c117tlr (by decide +kernel) c117tll_closed c117tlr_closed
theorem c117trl_closed : every (GhostNGram.checkLocal c117M c117S 2) c117trl.values = true := by
  decide +kernel
theorem c117trr_closed : every (GhostNGram.checkLocal c117M c117S 2) c117trr.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212162) c117trl c117trr (by decide +kernel) c117trl_closed c117trr_closed
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 2) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 21184688677
noncomputable def c118tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0cd003040cc100cf03ff0000f00f3c0f3c00f300c3c00330000c330300ccc033f0
noncomputable def c118tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff333fcc3ff33cfcc03f30cfcc0ff0ff083cc20cf08300200f340fcd0c308c033
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c118t⟩
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 2) c118tl.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 2) c118tr.values = true := by
  decide +kernel
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 2) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 22464688677
noncomputable def c119tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330c10330400c100cf0c33c0c3073330000f00330000c330300ccc0c03c
noncomputable def c119tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03f30cff3cc2cc3083cc2300cc3002cc0080ccdcf304c0cd3333430c2
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c119t⟩
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tl.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tr.values = true := by
  decide +kernel
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 2) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 23744688677
noncomputable def c120t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cfcc033300fc30c20333430020f3080cc100cf000c10ccc00030cc0c00330000f0c0cd
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c120t⟩
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 2) c120t.values = true := by
  decide +kernel
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 25024688677
noncomputable def c121tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0003c3c0f3f03c0ccc0f330000c3303000cc3f330
noncomputable def c121tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfccdf03340ccd0f3340cc13ccf3f33c00304c0cd
noncomputable def c121tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c121tll c121tlr
noncomputable def c121trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00ccfcc2ff308c0333c30bf0c20c00bf0020c3083cc2
noncomputable def c121trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33f300ffc03f30cfcfcf33c3cff0f30f3cffcf3
noncomputable def c121tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c121trl c121trr
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261325) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcf0fc300), c121t⟩
theorem c121tll_closed : every (GhostNGram.checkLocal c121M c121S 2) c121tll.values = true := by
  decide +kernel
theorem c121tlr_closed : every (GhostNGram.checkLocal c121M c121S 2) c121tlr.values = true := by
  decide +kernel
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 2) c121tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c121tll c121tlr (by decide +kernel) c121tll_closed c121tlr_closed
theorem c121trl_closed : every (GhostNGram.checkLocal c121M c121S 2) c121trl.values = true := by
  decide +kernel
theorem c121trr_closed : every (GhostNGram.checkLocal c121M c121S 2) c121trr.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 2) c121tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c121trl c121trr (by decide +kernel) c121trl_closed c121trr_closed
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 2) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261325) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 707896677
noncomputable def c122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x301cc0703c03f30fc03c30f000c303030c003c
noncomputable def c122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec0cc0cdc334c020f073c103070c13304fc1
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c122t⟩
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tl.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tr.values = true := by
  decide +kernel
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 711096677
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc070fcc004301c3c003c00c0c3003c00fc
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf0cd3008c0ecf04fc103070c10f040cd
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 714296677
noncomputable def c124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0103070fc0c07301c3c003c00c0c3003c00fc
noncomputable def c124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc02303803303370cd0f073c13f07002
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c124t⟩
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tl.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tr.values = true := by
  decide +kernel
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 717496677
noncomputable def c125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c070fc0c07301c3c003c00c0c3003c00fc
noncomputable def c125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c334c023038fc1c3043c1cf040cd
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c125t⟩
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tl.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tr.values = true := by
  decide +kernel
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 723896677
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc040fcc3f0301c3c003c00c0c3003c303c
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf0cd3008c0ecf04fc103070c10f040cd
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 727096677
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc07301c0070fc0004c01c0f30f000f0c3000c303003c00fc
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ec0cf0cdc0340cd300b3c13f04cc103070c10f0400d
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 730296677
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3070c10c073013c0403c03f00f000c0c30c3c30fc
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf033003b00e3038002c0080cdcf04fc1c334c02
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 743096677
noncomputable def c129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33013c07c0103f30fc0c070f000f0c3000c303003c303c
noncomputable def c129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ec0cf0cdff040cd30083c1cf04cc103070c1f304fc1
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c129t⟩
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tl.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tr.values = true := by
  decide +kernel
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 746296677
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf01fc070fc0c07301c3c003c00c0c3003c00fc
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ec0cf0cd300bc023f07fc1c3043c1cf040cd
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 749496677
noncomputable def c131tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2eb800035cc22e03e6a6e2eb80f9a9b822e0000d730002000058c0000000060166480001805b52000060174b800058c
noncomputable def c131tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbacc000f896975807cc1922cc000f8940000003201bae03e697308bc00039f0baf0000e7c0045807cc19
noncomputable def c131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 599164298700) c131tll c131tlr
noncomputable def c131trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x11601ce184045f353841a5d7cd4e104045f34e84122e03e69cb6eb80f9a72d5c1601f34d6975f34e841
noncomputable def c131trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x82e8000efceeb3000048382da000120d705807ca6a01160000c0a97580003025c160001a388b30000483
noncomputable def c131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2849040185441) c131trl c131trr
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2248012742181) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf83e680018000), (unpackWindows 12 3 5 0x5d2f05d2eb8117082db4bad705808bbacc45980020000), c131t⟩
theorem c131tll_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tll.values = true := by
  decide +kernel
theorem c131tlr_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tlr.values = true := by
  decide +kernel
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 599164298700) c131tll c131tlr (by decide +kernel) c131tll_closed c131tlr_closed
theorem c131trl_closed : every (GhostNGram.checkLocal c131M c131S 2) c131trl.values = true := by
  decide +kernel
theorem c131trr_closed : every (GhostNGram.checkLocal c131M c131S 2) c131trr.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2849040185441) c131trl c131trr (by decide +kernel) c131trl_closed c131trr_closed
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 2) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2248012742181) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 755896677
noncomputable def c132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c070fc0c07301c3c003c00c0c3003c00fc
noncomputable def c132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c334c0230f8fc1c3043c1cf040cd
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c132t⟩
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tl.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tr.values = true := by
  decide +kernel
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 759096677
noncomputable def c133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c070fc0c07301c3c003c00c0c3003c00fc
noncomputable def c133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c334c0230f8fc1c3043c1cf040cd
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c133t⟩
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tl.values = true := by
  decide +kernel
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tr.values = true := by
  decide +kernel
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 704704677
noncomputable def c134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370c10334c3c00c0c3000f00c1
noncomputable def c134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccf02f008302cc0bf02
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c134t⟩
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tl.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tr.values = true := by
  decide +kernel
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 10944712677
noncomputable def c135t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3c333303ccc0c0203f343002300ccc0cd000f000c10cfc00030cc0c0f0f00ffc033cd
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c135t⟩
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 2) c135t.values = true := by
  decide +kernel
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 23744712677
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccc0f3f0c0080cc2300cc00c130334f0f0000c33030000f033cd
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 2) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 707968677
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fc03070fcc0f00fc0ff33f03fc0c3000c30300fc003c
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcec0ccc0ecff4c0233380fdc3f73c133043c13f043fd
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 711168677
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300103043fc03f30fccff33f03fc0cf000c0c300fc003c
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcec0ccc0ecff4c0233380fdc3f4fc10f073c1c0f43fd
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 714368677
noncomputable def c139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f73c13f070c1cff00c10f070fc00f00fccfc003030c03f03fc03fc
noncomputable def c139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccfce00cc3cec338ccecf38c0e003b00ec0083fdcff400230080ce
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c139t⟩
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tl.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 1) c139tr.values = true := by
  decide +kernel
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 727168677
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc80400041af201000908356f00024e0d5bc000959b56f00004e0d790000159b5e40002000058c00000000601664800018000010835e400458075998
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x458eb383622cc000120c045c210836011738420d8045d670836000959c1ab40020eb36ad22cc000ea9400242106ad00093841ab40458000302
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81457665) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3a8eb3ace13842108566d9c1b08340018000), (unpackWindows 4 3 5 0x11645980020000), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 2) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81457665) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 730368677
noncomputable def c141tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f04c0fd00ff00ffc003040ff00ffc030f0000c330300cfc0003c
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33303ccc33ce0ff38c03300c380f0e03ff430020300830ce
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0x3300), c141t⟩
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tl.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 2) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 739968677
noncomputable def c142tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3fc3ff000f03f000c0c30f0c33f0
noncomputable def c142tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1fff00c1c3073fcc3f3cfc0ff0ffc
noncomputable def c142tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c142tll c142tlr
noncomputable def c142trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf3f43fdcff70fd3f07fc103f4cfd
noncomputable def c142trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f3f8ffefffbc3e300bc0230f8cfe
noncomputable def c142tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c142trl c142trr
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c142t⟩
theorem c142tll_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tll.values = true := by
  decide +kernel
theorem c142tlr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tlr.values = true := by
  decide +kernel
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c142tll c142tlr (by decide +kernel) c142tll_closed c142tlr_closed
theorem c142trl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142trl.values = true := by
  decide +kernel
theorem c142trr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142trr.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c142trl c142trr (by decide +kernel) c142trl_closed c142trr_closed
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 743168677
noncomputable def c143tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3ff000f303c0fc33f000c303030c0ff0
noncomputable def c143tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3307c0103070c1cff0ffc33f3cfc0ff3ffc
noncomputable def c143tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c143tll c143tlr
noncomputable def c143trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff70fdf3f43fdff07c3d0f073c13f040fd
noncomputable def c143trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f3f8ffefffbc3efff4c0230f8cfe
noncomputable def c143tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c143trl c143trr
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c143t⟩
theorem c143tll_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tll.values = true := by
  decide +kernel
theorem c143tlr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tlr.values = true := by
  decide +kernel
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c143tll c143tlr (by decide +kernel) c143tll_closed c143tlr_closed
theorem c143trl_closed : every (GhostNGram.checkLocal c143M c143S 1) c143trl.values = true := by
  decide +kernel
theorem c143trr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143trr.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c143trl c143trr (by decide +kernel) c143trl_closed c143trr_closed
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 746368677
noncomputable def c144tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3ff000f33f000c0c300fc0ff0
noncomputable def c144tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f07ffc0ff33fc3ff00c1
noncomputable def c144tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c144tll c144tlr
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccffefff8cfe30fbc3ef3f8c023ff7ffd0ff7fc103f70fdcff7c02
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c144t⟩
theorem c144tll_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tll.values = true := by
  decide +kernel
theorem c144tlr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tlr.values = true := by
  decide +kernel
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c144tll c144tlr (by decide +kernel) c144tll_closed c144tlr_closed
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 755968677
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3070c1c3f03fccff0ff000f03f000c0c30cfc00fc
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffec0ccc0230f8cfec3f43fdcf04fc103f73fd
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 759168677
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3070c1c3f03fccff0ff000f03f000c0c30cfc00fc
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffec0ccc0230f8cfec3f43fdcf04fc103f73fd
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 707976677
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c103f30fc030403c00c303030c303c
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0230380fd0f073c13f070fd
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 711176677
noncomputable def c148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc0230380fdcf04fc1c3f70c1c0040c103f003030c003cc3f03c1
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c148t⟩
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  decide +kernel
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 714376677
noncomputable def c149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c3040fc00c0c3000f30fc
noncomputable def c149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0e00cf0023f040fdc3f4c02
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c149t⟩
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tl.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tr.values = true := by
  decide +kernel
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 717576677
noncomputable def c150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30333008c0e03f73c13f070fdc3070fc030403c00c0c3003f03c1
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c150t⟩
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  decide +kernel
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 723976677
noncomputable def c151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc0230380fdcf04fc1c3f70c1c3f00c1c0f003030c003c03f03c1
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c151t⟩
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  decide +kernel
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 727176677
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1c3f00c1c30703c00c0c3000f00fc
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c3f4c02303b03dcf04fc100f40fd
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 730376677
noncomputable def c153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c103f30fc00c0c3000f00c1
noncomputable def c153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c038c0e00ccc02c3f4002c00800e
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c153t⟩
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tl.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tr.values = true := by
  decide +kernel
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 739976677
noncomputable def c154tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f00fcc3f003c00c0c30f0c3c3c
noncomputable def c154tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff073c13f070c1cff3ffc03043c1
noncomputable def c154tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c154tll c154tlr
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccffefff8cfe30fbc3ef3f8c023ff7ffd0ff70fd33f7cfdcff7c02
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c154t⟩
theorem c154tll_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tll.values = true := by
  decide +kernel
theorem c154tlr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tlr.values = true := by
  decide +kernel
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c154tll c154tlr (by decide +kernel) c154tll_closed c154tlr_closed
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 743176677
noncomputable def c155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3070fcf0040c100f303c00c303030c00fc
noncomputable def c155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf0fd3008c3e3f07fc1f3043c1cf040fd
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c155t⟩
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tl.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tr.values = true := by
  decide +kernel
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 746376677
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c3040fc00c0c3000f30fc
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc0230fb0fd3f07fc103f4c02
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 755976677
noncomputable def c157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30333008c3e03f73c13f070fdc3070fc030403c00c0c3003f03c1
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c157t⟩
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  decide +kernel
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 759176677
noncomputable def c158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30333008c3e03f73c13f070fdc3070fc030403c00c0c3003f03c1
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c158t⟩
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  decide +kernel
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 1984784677
noncomputable def c159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf3f083c2cf0b033c3f70c103f403c00c0c300304c02
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c159t⟩
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  decide +kernel
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 3264784677
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc30403d03f400100c0c3000f00c1
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc0cc00f033f3c2030b0c20f08fc2
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 5824784677
noncomputable def c161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33c00f033c033cf08fc2c0ccc0203f70fd030403030c003cc3043c2
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c161t⟩
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  decide +kernel
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 8384784677
noncomputable def c162tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x92655eb48b30003ca50008c655eb4000000320101172632ba00458e4cae8000159548040458072ad80008cac97500024ab25d40000cacab00000000018059920000600002000058c00012acab00045b18cae8
noncomputable def c162tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x22ec000e59c8bd0e4c65722f401c995c8bd318c657002126564fc0080e5593f22f5263195c8b30000483011726575280458e55d4a011601e6c6804580003020000cabe0480004aaf8120116c657528008319593f
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 551901101) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x39564cab1959564cac80390e4c9318c6300018000), (unpackWindows 4 3 5 0x11645980020000), c162t⟩
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tl.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tr.values = true := by
  decide +kernel
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 2) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 551901101) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 10944784677
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c020c080fdc3f4c0230f00c100c0c3000f30c1
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33f03303cf0f3cf08fc23c0bf020f0bfc2
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 14784784677
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70c103f4c3c00c0c3000f00c1
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03303fcfc2f0083c2cf0bfc2
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 23744784677
noncomputable def c165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff3f083c2cf0b033c3f70c103f403c00c0c300304c02
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c165t⟩
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  decide +kernel
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 707992677
noncomputable def c166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3307cfc03070c100f303c00c303030c0cfc
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcfc0e03f70fd300b033
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c166t⟩
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tl.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 711192677
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3070010304cfc00c0c3000f3cfc
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf033c3f4c02f0383f3
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 714392677
noncomputable def c168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f4cfc00c0c3000f3cfc
noncomputable def c168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf033300bc0e00cc3f3
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c168t⟩
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tl.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tr.values = true := by
  decide +kernel
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 717592677
noncomputable def c169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcf033300bc0e0fcc0fd03070c133f003030c003cf3f30fd
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c169t⟩
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  decide +kernel
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 723992677
noncomputable def c170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c133f3cfc0304c3c00c0c3000f3c3c
noncomputable def c170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcfc0ec3f4c02f00b033
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c170t⟩
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tl.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 1) c170tr.values = true := by
  decide +kernel
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 730392677
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x2c00b0c103f70fd33f3cfc00c0c3000f00c1
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcf0330fcf3f3303bc0ef00800ec038033
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 743192677
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc307cfcf0040c100f303c00c303030c0cfc
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3300bc3ef3040fdc3f7033
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 746392677
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c304cfc00c0c3000f3cfc
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf033300bc02f0f83f3
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 755992677
noncomputable def c174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcf033300bc3e0fcc0fd03070c133f003030c003cf3f30fd
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c174t⟩
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  decide +kernel
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 1027848677
noncomputable def c175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303b033cf34cc10f34c02030703c03f0cf000c303000f30c1
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c175t⟩
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  decide +kernel
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 1031048677
noncomputable def c176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303b0330f373cd300b001030403c00c0cf003f30c1
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c176t⟩
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  decide +kernel
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 1034248677
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c103f30fc0304cf000c00f0c3c003c
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333008c0e00cf3cdcf04fc10f37002
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 1037448677
noncomputable def c178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330f34c0230380fc00c0cf000f00c1
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c178t⟩
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  decide +kernel
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 1043848677
noncomputable def c179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330f34c0230380fc00c0cf000f00c1
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c179t⟩
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  decide +kernel
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 1047048677
noncomputable def c180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc3cd3008c0e03f00c100c0cf000f000d
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c180t⟩
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  decide +kernel
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 1050248677
noncomputable def c181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf03300380023008c0e0f040fc0304cf000c00f000f03cd
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c181t⟩
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  decide +kernel
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 1059848677
noncomputable def c182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fb033cf34ccd0f34c02030703c03f0cf000c3c3000f30c1
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c182t⟩
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  decide +kernel
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 1063048677
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3040fcc3f3c01f3c003c00c303033c303c
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033ff34c0230fb3cd3307cc10f34fcd
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 1066248677
noncomputable def c184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfc0230fbfcdcf34fcd300b0c1c3f00c100f003033c3cf003f03cd
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c184t⟩
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  decide +kernel
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 1069448677
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1c3f0cfcf3f003c00c0cf0f3c00fc
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330fbc3ec0cffcd0f373cd3f34c02
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 1075848677
noncomputable def c186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330f34c0230f80fc00c0cf000f00c1
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c186t⟩
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  decide +kernel
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 1079048677
noncomputable def c187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc3cd3008c3e03f00c100c0cf000f00cd
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c187t⟩
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  decide +kernel
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 1024656677
noncomputable def c188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc0cd0f34c0200040c100c0cf000f000d
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c188t⟩
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  decide +kernel
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 1027864677
noncomputable def c189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0203380c100c0cf000f03cd
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c189t⟩
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  decide +kernel
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 1031064677
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c10f070fcc0040c133c003c00c00f0c3c00fc
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc0e0338033cf340023f0400d0f34c02
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 1034264677
noncomputable def c191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf070fc03070c133c003c00c00f0c3c00fc
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc0e0338033c008c020f373cd000800e
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c191t⟩
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tl.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 1047064677
noncomputable def c192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc0ce00ccc020f3400230383c10c040c100f003003c0cf003f000d
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c192t⟩
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  decide +kernel
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 1050264677
noncomputable def c193tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffc033f003fc030f03ff0000f000fc0cfc03cf000fc030f0000c000f0033c00ff0
noncomputable def c193tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x38300e03c0803020cc083f020300800020c00803cd00f040fc103f343c02
noncomputable def c193tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c193tll c193tlr
noncomputable def c193trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3800330cf383cce00f380fce0c3383f0e00338330e0f038030e03c380cce
noncomputable def c193trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcccff300fcc0cf3333ccc3f3003cc0f3333ccc0333030cccc3330cccc0f3
noncomputable def c193tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c193trl c193trr
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3086) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c193t⟩
theorem c193tll_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tll.values = true := by
  decide +kernel
theorem c193tlr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tlr.values = true := by
  decide +kernel
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c193tll c193tlr (by decide +kernel) c193tll_closed c193tlr_closed
theorem c193trl_closed : every (GhostNGram.checkLocal c193M c193S 2) c193trl.values = true := by
  decide +kernel
theorem c193trr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193trr.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c193trl c193trr (by decide +kernel) c193trl_closed c193trr_closed
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 2) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3086) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 1059864677
noncomputable def c194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc0fec3f8c023f37fcdf0083cd03070c100f003033c3cf030f33cd
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c194t⟩
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  decide +kernel
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 1063064677
noncomputable def c195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc1c304cc1f0040fcc3f00c100f0cf0f3c00f000c3030c3c303c
noncomputable def c195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033c3f803330fb00230080fe3f343cdcf37fc1cf04fc13037fcd
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c195t⟩
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tl.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tr.values = true := by
  decide +kernel
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 1066264677
noncomputable def c196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc0fec3fbc02ff34c0230fb3cdc3043cd00f003033c3cf00304fcd
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c196t⟩
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  decide +kernel
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 1075864677
noncomputable def c197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc3fe3ff80fe3008c3e33f83c10ff00c100f003033c03f003f03cd
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c197t⟩
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  decide +kernel
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 1079064677
noncomputable def c198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfec0cc03e0f34c0230f80c10f0403c00c0cf003f00cd
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c198t⟩
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  decide +kernel
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 2304672677
noncomputable def c199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc02c0cc0c100c0cf000f03cd
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c199t⟩
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  decide +kernel
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 8704672677
noncomputable def c200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc023c080cd0cf00c10f34cf03fc033000c0c303cc003c
noncomputable def c200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cf0c3f30fc33f3f3003f3333f0b033c3cf00f
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c200t⟩
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tl.values = true := by
  decide +kernel
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tr.values = true := by
  decide +kernel
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 15104672677
noncomputable def c201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03303fcc023f37fcdf0083cd03070c100f003033c3cf030f33cd
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c201t⟩
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  decide +kernel
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 16384672677
noncomputable def c202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f34c02c0cc0c100c0cf000f0c0d
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c202t⟩
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  decide +kernel
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 24064672677
noncomputable def c203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30083c2c0cc0c100c0cf000f03cd
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c203t⟩
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  decide +kernel
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 2304688677
noncomputable def c204tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb2ec9ab97b00000003201b2e49abb6c000226ae5c422ec9ab97b24cc8009a985c98000329000026ae89000000000600002000058c01160026a608b926aedb0
noncomputable def c204tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x22e4002595ecb900096575d9604d64e88b30000483664c000120c045800030293320000c09765d5dbb49000804d5cb4045d5dbb495c9804d5d94045813593a
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89985537) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26a9ab80048000), (unpackWindows 10 3 5 0x24ccd97622ed65c88b92e4c5d96022c0020000), c204t⟩
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tl.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tr.values = true := by
  decide +kernel
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 2) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89985537) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 8704688677
noncomputable def c205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd0f3403c0cf00c13cc0cf000c0c300cc0ff0
noncomputable def c205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f3f3c03f30fc0cf3333c08cc23f0b0f3
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c205t⟩
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tl.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tr.values = true := by
  decide +kernel
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 11264688677
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c080c10f34c023fc003c00c033033c033c
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33f0f33f0b033cccf3f3
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 15104688677
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc80400055d120122e49abb2d259926aecb400089ab97124db8009a985c9a0002e9000026ae89000000000600002000058c01160026a633268000ba4
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x8b900096d796640025b5f32c813593a22cc000120db730000483936e0000c08045813593a5c9a04d5d77326813575d01160000c0972c813593a
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 538138413) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26a9ab80048000), (unpackWindows 10 3 5 0x332cae59936f2cc88b9664d5c9a022c0020000), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 2) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 538138413) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 21504688677
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c080c10f34c023fc003c00c033033c033c
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3ff0f33f0b033cccf3f3
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 24064688677
noncomputable def c209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c080c10f34c023fc003c00c033033c033c
noncomputable def c209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3ff0f33f0b033cccf3f3
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c209t⟩
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tl.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tr.values = true := by
  decide +kernel
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 1027896677
noncomputable def c210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff0301c3f303c03f03fccfc0cf00fc00f000c3030c3c003c
noncomputable def c210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3b033303b3cd3008cce3f043c1cf070c13c040c133043cd
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c210t⟩
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tl.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tr.values = true := by
  decide +kernel
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 1031096677
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0700130043fc03f30fccff003c0fc33f0c3c0030c0c00f033c303c
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cccce3f38c020f373cd303b00dcf04fc13304f0103070c10f070cd
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 1034296677
noncomputable def c212tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f33f000f0cf000c00f0c3c03f0
noncomputable def c212tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c3073010ff33fc0c04f01
noncomputable def c212tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c212tll c212tlr
noncomputable def c212trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc038c0200380023f043cdcf37002
noncomputable def c212trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccfce00cc3ce033b0ce333b3ce
noncomputable def c212tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c212trl c212trr
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c212t⟩
theorem c212tll_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tll.values = true := by
  decide +kernel
theorem c212tlr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tlr.values = true := by
  decide +kernel
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c212tll c212tlr (by decide +kernel) c212tll_closed c212tlr_closed
theorem c212trl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212trl.values = true := by
  decide +kernel
theorem c212trr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212trr.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c212trl c212trr (by decide +kernel) c212trl_closed c212trr_closed
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 1050296677
noncomputable def c213tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f000fc03fc03ff0000f03cf000fc030f0000c000f0033c033f0
noncomputable def c213tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30083c0203f3400020c00803c103f040f0100ff00ffc0030403cd
noncomputable def c213tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3324) c213tll c213tlr
noncomputable def c213trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf33833ce03c383f0e0c3383c0e00c38300e0fc08000e03038330e
noncomputable def c213trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fcccff333cccc0f3333cc033330ccc0c33000ccc033330cc0f33
noncomputable def c213tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c213trl c213trr
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c213t⟩
theorem c213tll_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tll.values = true := by
  decide +kernel
theorem c213tlr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tlr.values = true := by
  decide +kernel
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3324) c213tll c213tlr (by decide +kernel) c213tll_closed c213tlr_closed
theorem c213trl_closed : every (GhostNGram.checkLocal c213M c213S 2) c213trl.values = true := by
  decide +kernel
theorem c213trr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213trr.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c213trl c213trr (by decide +kernel) c213trl_closed c213trr_closed
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 2) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 1059896677
noncomputable def c214tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x21976a6e000869da9b8002004e66e000866f99b80021abe66e3ade8009c9882da0003a900458009c9800000000600002000058c5b7a0027261bd68000ea4
noncomputable def c214tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x416ed5f3416debb57cd004177cdf3416dedf37cd0eb7b7cdf340105a737cd05b7a9cdf34000865da5cc00219be57300086af95cc0021a769733adea737cd0
noncomputable def c214tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2148767180) c214tlll c214tllr
noncomputable def c214tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc804000272e8116f5b976bb720b6e9daedc6f5ba76bb720b6eaf9edc6f5babe7b720b6e6f9edc82da04e7b71bd68139edc6f5b9be7b720b6e5daedc
noncomputable def c214tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x416ed3b4d56debb4ed3504177cbb4d56dedf2ed35eb7b7cbb4d4105a72ed355b7a9cbb4d400865da72d00219be5cb40086af972d0021a769cb7adea72ed35
noncomputable def c214tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 538154797) c214tlrl c214tlrr
noncomputable def c214tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4045518765264) c214tll c214tlr
noncomputable def c214trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6f5babe5dd60b6e5da77582db9be5dd5bd6e6f977582dbabe5dd40003b5384182da04e5dd4000273384100017cba1040003b4e84100017cce105bd68139775
noncomputable def c214trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xeb7a9cddb98105df376e6eb7a0025b98105a7376e65b7a9cddb9bade800030204160025b98045800030282dba769dd5bd6e9da7755b7a0000c096de80096e6
noncomputable def c214trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1913112078197) c214trll c214trlr
noncomputable def c214trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x416ed3a9a96debb4ea6a04177cba9a96dedf2ea6aeb7b7cba9a8105a72ea6a5b7a9cba9a96debb576e6eb7b7cddb98105bb576e6eb7aed5db9badea72ea6a
noncomputable def c214trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x82e9a76aeedbda69dabbb6f69abe6eee0ba65dabbb6f69976aeee0ba66f9bbb6f699be6eee0ba0139bbb22cc000120dbd300004836f6804e6eee0ba6af9bbb
noncomputable def c214trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4045518727786) c214trrl c214trrr
noncomputable def c214tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1571655218918) c214trl c214trr
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4045518728501) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x69dacbb5abe737c813976af7cdd39bbb4ebe5c9cb80048000), (unpackWindows 9 3 5 0x75bd5b7a0041bd6c16d0416022c0020000), c214t⟩
theorem c214tlll_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tlll.values = true := by
  decide +kernel
theorem c214tllr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tllr.values = true := by
  decide +kernel
theorem c214tll_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2148767180) c214tlll c214tllr (by decide +kernel) c214tlll_closed c214tllr_closed
theorem c214tlrl_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tlrl.values = true := by
  decide +kernel
theorem c214tlrr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tlrr.values = true := by
  decide +kernel
theorem c214tlr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 538154797) c214tlrl c214tlrr (by decide +kernel) c214tlrl_closed c214tlrr_closed
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4045518765264) c214tll c214tlr (by decide +kernel) c214tll_closed c214tlr_closed
theorem c214trll_closed : every (GhostNGram.checkLocal c214M c214S 2) c214trll.values = true := by
  decide +kernel
theorem c214trlr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214trlr.values = true := by
  decide +kernel
theorem c214trl_closed : every (GhostNGram.checkLocal c214M c214S 2) c214trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1913112078197) c214trll c214trlr (by decide +kernel) c214trll_closed c214trlr_closed
theorem c214trrl_closed : every (GhostNGram.checkLocal c214M c214S 2) c214trrl.values = true := by
  decide +kernel
theorem c214trrr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214trrr.values = true := by
  decide +kernel
theorem c214trr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4045518727786) c214trrl c214trrr (by decide +kernel) c214trrl_closed c214trrr_closed
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1571655218918) c214trl c214trr (by decide +kernel) c214trl_closed c214trr_closed
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 2) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4045518728501) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 1063096677
noncomputable def c215t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300cc30020c3f8f00d00034300d00f3400c1000040f01000f000300c3c003f000ff00fc1
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c215t⟩
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 2) c215t.values = true := by
  decide +kernel
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 1066296677
noncomputable def c216tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x147cfbeb7081f3efadc00818a1f6c0209a87db0082fadf6c5d10093c6003093db480000000c00010000b0c10b0093c6005093df6c
noncomputable def c216tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x310040818a1b880209a86e20082fadb8851faefadc207ebbeb7051fa2fadc207e8beb7096da2fadc25b6bbeb70
noncomputable def c216tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 161950198640) c216tlll c216tllr
noncomputable def c216tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x518a227d02062889f547cf6285d81f3d8a1765b4f6285db5724f611400288a05100424f48b4000f6d4317d724f6114002b8a051
noncomputable def c216tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x96da26a254002b8a08151fa26a25607e89a895000a1b8204002b6e0810209a889f4052fae27d020beb89f400288a081
noncomputable def c216tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 1382687357) c216tlrl c216tlrr
noncomputable def c216tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 16026641) c216tll c216tlr
noncomputable def c216trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x17440006027d70004499f96fae6b5b65beb9ad442c000602b656289ad5f966a26b581fae6a2565b6b9a8957e56289ad6d966a26b5
noncomputable def c216trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x96d3ef96ba07eb99ca296dae6728a07cfbe5ae96d3d8728a07e899ca251f0095cfa5b402573e81f3d8728a5b6899ca2
noncomputable def c216trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 194817036582) c216trll c216trlr
noncomputable def c216trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x7e5bebb6fad958a2dbe7e59a8b6fad966a2dbe7e524fb6fad9493edbe96da2f96ba07ebbe5ae96daef96b9f958a2dbe
noncomputable def c216trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0xb5cbebbe6df726a2f9bb5c9a8be6df72faef9bb5c24fbd8df718a2f9b2c6000240d1180009037dc24fbd8ed718a2f9b
noncomputable def c216trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 195806555582) c216trrl c216trrr
noncomputable def c216tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 139562050990) c216trl c216trr
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 88025442453) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 2 6 0xaefa2f3efbeb9a8628ae6a263d824f009000), (unpackWindows 13 2 6 0x96db657e502081f51fb577d70145d110b004000), c216t⟩
theorem c216tlll_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tlll.values = true := by
  decide +kernel
theorem c216tllr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tllr.values = true := by
  decide +kernel
theorem c216tll_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 161950198640) c216tlll c216tllr (by decide +kernel) c216tlll_closed c216tllr_closed
theorem c216tlrl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tlrl.values = true := by
  decide +kernel
theorem c216tlrr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tlrr.values = true := by
  decide +kernel
theorem c216tlr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 1382687357) c216tlrl c216tlrr (by decide +kernel) c216tlrl_closed c216tlrr_closed
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 16026641) c216tll c216tlr (by decide +kernel) c216tll_closed c216tlr_closed
theorem c216trll_closed : every (GhostNGram.checkLocal c216M c216S 1) c216trll.values = true := by
  decide +kernel
theorem c216trlr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216trlr.values = true := by
  decide +kernel
theorem c216trl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 194817036582) c216trll c216trlr (by decide +kernel) c216trll_closed c216trlr_closed
theorem c216trrl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216trrl.values = true := by
  decide +kernel
theorem c216trrr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216trrr.values = true := by
  decide +kernel
theorem c216trr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 195806555582) c216trrl c216trrr (by decide +kernel) c216trrl_closed c216trrr_closed
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 139562050990) c216trl c216trr (by decide +kernel) c216trl_closed c216trr_closed
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 88025442453) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 1075896677
noncomputable def c217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cccfe3ff8c020f043cd30f830103f03fc0fc003003c0cf000f00c1
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c217t⟩
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  decide +kernel
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 1079096677
noncomputable def c218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc040fc0ff03f000c00f033c003c
noncomputable def c218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccfe3ff8c020f040cd0f34c3e
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c218t⟩
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tl.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tr.values = true := by
  decide +kernel
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 1027904677
noncomputable def c219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf070c133073fcc3f03fc030703c3fc003c0fc0030c0c0cf0cfc00fc
noncomputable def c219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3c3cc3f3c0cccce3f380f33c08302cc0b3cd3f043cd3008c0e
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c219t⟩
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tl.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tr.values = true := by
  decide +kernel
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part093
