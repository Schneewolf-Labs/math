import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c843M : Machine 4 := unpackMachine4 4268933557
noncomputable def c843tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x72ead8b62b2abab62d8ac72dcd8b62b2ab7362d8ac2a6ad8b62b0002b62d8a4000b28b6290000362d180000000006000001a2d180000a001a290a97362d8ac
noncomputable def c843tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaaea004a2b00000003281aadc004a2b0a9a80128ac72ea004a2b2abaca2d8ac2a5c004a2b0a9aca2d8ac72dd28b62b2ab74a2d8ac72eb28b62b1cb700128ac
noncomputable def c843tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727806302380) c843tlll c843tllr
noncomputable def c843tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4d560946ae57558251ab901520946ae52e58251ab95b960946ae56e5c5b1ab94d5716c6ae4054c5b1ab900000345a5400045b16954b9716c6ae5755c5b1ab9
noncomputable def c843tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800048e000a68b52396e582516d54d560945b5575582516d55d5716c5b5405482516d54b9716c5b556e5c5b16d54d5716c5b552e582516d5
noncomputable def c843tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22755874517) c843tlrl c843tlrr
noncomputable def c843tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73020033) c843tll c843tlr
noncomputable def c843trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a5cd8b5719cb7362d5c62a6a68b5719cba9a2d5c6aaea68b5718a971a2d5c672dc68b5719cb700065c6000b28b5238a9700065c6aadc001971aab71a2d5c6
noncomputable def c843trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x72dc004971aab700125c672eb28b571aabaca2d5c62a5c0049719cb74a2d5c6aadd28b571aabab62d5c62a6ad8b5719cbab62d5c62a5d28b5718a9aca2d5c6
noncomputable def c843trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2935398520262) c843trll c843trlr
noncomputable def c843trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15316c5cdd2e5c5b17375b960345cdd35580d17375d560345cdd6e5800091b01520345cdc054800030372ea004971aaba80125c64b96000246d2e580d1737
noncomputable def c843trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1355800094b5d56000252d75582517374b96000252d6e5800094b4b960945cdd6e582517374d5716c5cdd755c5b173701520945cdd3558251737
noncomputable def c843trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1573507503927) c843trrl c843trrr
noncomputable def c843tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728668120518) c843trl c843trr
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727897230) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x1204a316c4068ca2d6c5a68b40030000), (unpackWindows 13 3 5 0x557572ea54d6ab7396e2a5cbaad355adcb4b9602a40028000), c843t⟩
theorem c843tlll_closed : every (GhostNGram.checkLocal c843M c843S 2) c843tlll.values = true := by
  decide +kernel
theorem c843tllr_closed : every (GhostNGram.checkLocal c843M c843S 2) c843tllr.values = true := by
  decide +kernel
theorem c843tll_closed : every (GhostNGram.checkLocal c843M c843S 2) c843tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727806302380) c843tlll c843tllr (by decide +kernel) c843tlll_closed c843tllr_closed
theorem c843tlrl_closed : every (GhostNGram.checkLocal c843M c843S 2) c843tlrl.values = true := by
  decide +kernel
theorem c843tlrr_closed : every (GhostNGram.checkLocal c843M c843S 2) c843tlrr.values = true := by
  decide +kernel
theorem c843tlr_closed : every (GhostNGram.checkLocal c843M c843S 2) c843tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22755874517) c843tlrl c843tlrr (by decide +kernel) c843tlrl_closed c843tlrr_closed
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 2) c843tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73020033) c843tll c843tlr (by decide +kernel) c843tll_closed c843tlr_closed
theorem c843trll_closed : every (GhostNGram.checkLocal c843M c843S 2) c843trll.values = true := by
  decide +kernel
theorem c843trlr_closed : every (GhostNGram.checkLocal c843M c843S 2) c843trlr.values = true := by
  decide +kernel
theorem c843trl_closed : every (GhostNGram.checkLocal c843M c843S 2) c843trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2935398520262) c843trll c843trlr (by decide +kernel) c843trll_closed c843trlr_closed
theorem c843trrl_closed : every (GhostNGram.checkLocal c843M c843S 2) c843trrl.values = true := by
  decide +kernel
theorem c843trrr_closed : every (GhostNGram.checkLocal c843M c843S 2) c843trrr.values = true := by
  decide +kernel
theorem c843trr_closed : every (GhostNGram.checkLocal c843M c843S 2) c843trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1573507503927) c843trrl c843trrr (by decide +kernel) c843trrl_closed c843trrr_closed
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 2) c843tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728668120518) c843trl c843trr (by decide +kernel) c843trl_closed c843trr_closed
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 2) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727897230) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 15788933557
noncomputable def c844tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03d003f4fffc003c40ff13c3f0f3fc000c003f00c0f00ffc
noncomputable def c844tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffc3ffe3c00cf0ffffff4303e0cff7f3fd0fff433fe
noncomputable def c844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c844tl c844tr
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c844t⟩
theorem c844tl_closed : every (GhostNGram.checkLocal c844M c844S 2) c844tl.values = true := by
  decide +kernel
theorem c844tr_closed : every (GhostNGram.checkLocal c844M c844S 2) c844tr.values = true := by
  decide +kernel
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 2) c844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c844tl c844tr (by decide +kernel) c844tl_closed c844tr_closed
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 17068933557
noncomputable def c845tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7adf28d62b0a9780128ac7ade004a2b0a97ca358ac000a001a290002ca358a4000000006000001a2d180000158b4600002d6358a4
noncomputable def c845tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x54c6b1abd01520946af52f58251abd5bd60946af400000d16957adf58d62b000000032810001168ca0400046b1695
noncomputable def c845tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727953135788) c845tll c845tlr
noncomputable def c845trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa97d6355c67ade0049718a97ca355c67adf28d5718002d62d48e5bd71ac6af4002800048e000a68b5238a9780065c6
noncomputable def c845trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16f5c6b17d74bd60945f5d6f582517d74bd71ac5f5c054c6b17b701520000c0d2f5800091b01520345edd6f5800094b
noncomputable def c845tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2110932604358) c845trl c845trr
noncomputable def c845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1302925613757) c845tl c845tr
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b1aca3500251ac412880d1ac5a68b40030000), (unpackWindows 7 3 5 0xf5bca97adeb4bd602a40028000), c845t⟩
theorem c845tll_closed : every (GhostNGram.checkLocal c845M c845S 2) c845tll.values = true := by
  decide +kernel
theorem c845tlr_closed : every (GhostNGram.checkLocal c845M c845S 2) c845tlr.values = true := by
  decide +kernel
theorem c845tl_closed : every (GhostNGram.checkLocal c845M c845S 2) c845tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727953135788) c845tll c845tlr (by decide +kernel) c845tll_closed c845tlr_closed
theorem c845trl_closed : every (GhostNGram.checkLocal c845M c845S 2) c845trl.values = true := by
  decide +kernel
theorem c845trr_closed : every (GhostNGram.checkLocal c845M c845S 2) c845trr.values = true := by
  decide +kernel
theorem c845tr_closed : every (GhostNGram.checkLocal c845M c845S 2) c845tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2110932604358) c845trl c845trr (by decide +kernel) c845trl_closed c845trr_closed
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 2) c845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1302925613757) c845tl c845tr (by decide +kernel) c845tl_closed c845tr_closed
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 429269557
noncomputable def c846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c030f08c3e03c403030f00fd
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c846t⟩
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  decide +kernel
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 429909557
noncomputable def c847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3ff0fc0330f8f3efc0c0f103f4c3c00c03303cf03c2
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c847t⟩
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  decide +kernel
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 430069557
noncomputable def c848tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30833d03f433100c0c3c3cf00f1
noncomputable def c848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ff03f30cf3e0f08fc230fbc03
noncomputable def c848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c848tl c848tr
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c848t⟩
theorem c848tl_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tl.values = true := by
  decide +kernel
theorem c848tr_closed : every (GhostNGram.checkLocal c848M c848S 1) c848tr.values = true := by
  decide +kernel
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c848tl c848tr (by decide +kernel) c848tl_closed c848tr_closed
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 430229557
noncomputable def c849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30ffc3f00cc3e3cfbf030c080fd0008f3c00c0c3c03c43c2
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c849t⟩
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  decide +kernel
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 430389557
noncomputable def c850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3ff0c3033cfbc03fc0c0fd0f08f3c00c0c3c03c4c3e
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c850t⟩
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  decide +kernel
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 430709557
noncomputable def c851t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c3fd0fc8c3e3ff00f100c0c3c33f00fd
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c851t⟩
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  decide +kernel
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 431829557
noncomputable def c852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c030fc8c3e03c403030f00fd
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c852t⟩
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  decide +kernel
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 431989557
noncomputable def c853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0ffc3fc0cf3ef00fcc30fc80f103f4c3c00c03303cf0c3e
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c853t⟩
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  decide +kernel
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 428957557
noncomputable def c854t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ff0ff033cfbc03f30c0f103f4c3c00c03303cf0c3e
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c854t⟩
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  decide +kernel
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 1708805577
noncomputable def c855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff00cc0f33fbc3e03fbcfef3c40f133c4c3c00c3030f0f0c3e
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c855t⟩
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  decide +kernel
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 2989125577
noncomputable def c856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03303cc3e03fb0fe03c70f100c0c3cc0c4c02
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c856t⟩
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  decide +kernel
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 2989765577
noncomputable def c857tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf0033c30cf0303c000c00330300f3303c
noncomputable def c857tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30b30020c3080cf1300c400f1303c4ccf1
noncomputable def c857tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209724) c857tll c857tlr
noncomputable def c857trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303fb333e003fb303e0f30b3cc20c0f8333e
noncomputable def c857trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc3f300f0cc3cfcc3333f8f0033c30c300f
noncomputable def c857tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3326) c857trl c857trr
noncomputable def c857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c857tl c857tr
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c857t⟩
theorem c857tll_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tll.values = true := by
  decide +kernel
theorem c857tlr_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tlr.values = true := by
  decide +kernel
theorem c857tl_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209724) c857tll c857tlr (by decide +kernel) c857tll_closed c857tlr_closed
theorem c857trl_closed : every (GhostNGram.checkLocal c857M c857S 2) c857trl.values = true := by
  decide +kernel
theorem c857trr_closed : every (GhostNGram.checkLocal c857M c857S 2) c857trr.values = true := by
  decide +kernel
theorem c857tr_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3326) c857trl c857trr (by decide +kernel) c857trl_closed c857trr_closed
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 2) c857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c857tl c857tr (by decide +kernel) c857tl_closed c857tr_closed
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 2990085577
noncomputable def c858tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3331ccf0f3cc0c4c3c00c003cc0f033c
noncomputable def c858tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30b3023c08c02c3c4002c008302
noncomputable def c858tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c858tll c858tlr
noncomputable def c858trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fb33e3cf8c3e330803ec0f833e
noncomputable def c858trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3fcc3303ff03300fc033c0ccc3
noncomputable def c858tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c858trl c858trr
noncomputable def c858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c858tl c858tr
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c858t⟩
theorem c858tll_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tll.values = true := by
  decide +kernel
theorem c858tlr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tlr.values = true := by
  decide +kernel
theorem c858tl_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c858tll c858tlr (by decide +kernel) c858tll_closed c858tlr_closed
theorem c858trl_closed : every (GhostNGram.checkLocal c858M c858S 1) c858trl.values = true := by
  decide +kernel
theorem c858trr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858trr.values = true := by
  decide +kernel
theorem c858tr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c858trl c858trr (by decide +kernel) c858trl_closed c858trr_closed
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c858tl c858tr (by decide +kernel) c858tl_closed c858tr_closed
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 2990245577
noncomputable def c859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc03cc0ff00c0fec3f800f30080f1c3c403100c0c3cc0c4c3e
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c859t⟩
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  decide +kernel
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 2990725577
noncomputable def c860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80f1c3c703100c0c3cf0f3c31
noncomputable def c860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc03303ccfe30f80fec3fbcfe
noncomputable def c860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c860tl c860tr
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c860t⟩
theorem c860tl_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tl.values = true := by
  decide +kernel
theorem c860tr_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tr.values = true := by
  decide +kernel
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c860tl c860tr (by decide +kernel) c860tl_closed c860tr_closed
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 2991685577
noncomputable def c861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03303cc3e03fb0fe03c70f100c0c3cc0c4c32
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c861t⟩
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  decide +kernel
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 4269125577
noncomputable def c862t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03303c0fe3008c3ec3f80f1c3c403100c0c3cc0c7002
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c862t⟩
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  decide +kernel
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 4269445577
noncomputable def c863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c3c4cf1f3c7c3c00c303030f00f1
noncomputable def c863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f000fc03303ccfef0f80fec3fbcfe
noncomputable def c863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c863tl c863tr
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c863t⟩
theorem c863tl_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tl.values = true := by
  decide +kernel
theorem c863tr_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tr.values = true := by
  decide +kernel
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c863tl c863tr (by decide +kernel) c863tl_closed c863tr_closed
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 4270245577
noncomputable def c864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fb302030b0c23cf00f100c003c30f3002
noncomputable def c864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0ffc0fcc3303c30303f8c03f00cf03
noncomputable def c864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c864tl c864tr
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c864t⟩
theorem c864tl_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tl.values = true := by
  decide +kernel
theorem c864tr_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tr.values = true := by
  decide +kernel
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c864tl c864tr (by decide +kernel) c864tl_closed c864tr_closed
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 4270725577
noncomputable def c865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80f1c3c4c3100c0c3cf0f3c31
noncomputable def c865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc03303ccfe30f80fec3fbcfe
noncomputable def c865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c865tl c865tr
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c865t⟩
theorem c865tl_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tl.values = true := by
  decide +kernel
theorem c865tr_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tr.values = true := by
  decide +kernel
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c865tl c865tr (by decide +kernel) c865tl_closed c865tr_closed
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 4271525577
noncomputable def c866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff00cc0f33fbc3e03fbcfec0c8cf1f3c7c3c00c0c3c03c4c3e
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c866t⟩
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  decide +kernel
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 4271845577
noncomputable def c867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f2cfcb032ccc80f20cf0f3c00c033030f00f1
noncomputable def c867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3c3c33f0ffc3fc0ccc33cf80fef00fcc3
noncomputable def c867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c867tl c867tr
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c867t⟩
theorem c867tl_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tl.values = true := by
  decide +kernel
theorem c867tr_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tr.values = true := by
  decide +kernel
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c867tl c867tr (by decide +kernel) c867tl_closed c867tr_closed
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 5548837577
noncomputable def c868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f000f003f00c0cd30f8c3c00c0c3003c40fe
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c868t⟩
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  decide +kernel
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 5548853577
noncomputable def c869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e3cf00f10334f3000c0c300cc0c3c
noncomputable def c869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fc30fcc3303f30303fb003f00ff03
noncomputable def c869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c869tl c869tr
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c869t⟩
theorem c869tl_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tl.values = true := by
  decide +kernel
theorem c869tr_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tr.values = true := by
  decide +kernel
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c869tl c869tr (by decide +kernel) c869tl_closed c869tr_closed
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 5548877577
noncomputable def c870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e03c40cd30f8c3c00c0c303cc0f3c
noncomputable def c870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fc30fcc3303f303c00fc030c0ff03
noncomputable def c870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c870tl c870tr
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c870t⟩
theorem c870tl_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tl.values = true := by
  decide +kernel
theorem c870tr_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tr.values = true := by
  decide +kernel
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c870tl c870tr (by decide +kernel) c870tl_closed c870tr_closed
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 5548893577
noncomputable def c871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fec00fc0303c40fd00c0c3030f0c3e
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c871t⟩
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  decide +kernel
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 5548909577
noncomputable def c872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fec00fc0303c40fd00c0c3030f0c3e
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c872t⟩
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  decide +kernel
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 5548917577
noncomputable def c873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fec00fc0303c40fd00c0c3030f0c3e
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c873t⟩
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  decide +kernel
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 5548933577
noncomputable def c874tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a776cd669369ddb359a482b75cd6691ecdd7359a4000b6cd6690002d7359a42a775cd66900005b35180000000006000005735180000a001a69369dd7359a4
noncomputable def c874tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa985b35ca8da616cd72a36985735ca882a15cd72a1ec85735ca882b6005a691ecd80169a47b376cd6690a9d80169a4da76005a690a985735ca8
noncomputable def c874tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245692447140) c874tllll c874tlllr
noncomputable def c874tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ec7d735cb0001f6cd72c0a97d735cb0da5f5cd72c20a7d735cb082a0005b2a1ec80016ca87b216cd72a0a980016ca8da60005b2a0007d735cb0
noncomputable def c874tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x66a328100019ae6af60a78016cb07b1e005b2c00000003281001e005b2c0a978016cb0da5f6cd72c20a7db35cb07b1f6cd72c36978016cb0
noncomputable def c874tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727958379696) c874tllrl c874tllrr
noncomputable def c874tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244216052904) c874tlll c874tllr
noncomputable def c874tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x18f666b9abd00000b66af40f666b9abd4bd99ae6af54f666b9abd4c159ae6af550566b9abd4ed39ae6af55b4e6b9abd66d39ae6af590566b9abd
noncomputable def c874tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x18f602d9abd01539ae77040f602d9abd4bd80b66af54f602d9abd4c140b66af550502d9abd4ed20b66af55b482d9abd66d20b66af590502d9abd
noncomputable def c874tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22685784765) c874tlrll c874tlrlr
noncomputable def c874tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5482d9dc14ed20b677052f666b9dc153d99ae77058f666b9dc154159ae770590566b9dc156d39ae77059b4e6b9dc14c159ae77040f666b9dc1
noncomputable def c874tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2d73548e000b6cd52394f602d9dc163d80b67704002800048e64140b677040f602d9dc166d20b6770530502d9dc154140b677052f602d9dc1
noncomputable def c874tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1491564600769) c874tlrrl c874tlrrr
noncomputable def c874tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1354230373825) c874tlrl c874tlrr
noncomputable def c874tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22790511293) c874tll c874tlr
noncomputable def c874trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa9d80164e6da76005939b69ddb354e682b76cd5399ecddb354e682b75cd5399ecdd7354e600019acde58a9dd7354e6da775cd5398a9ddb354e6
noncomputable def c874trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x12f666b37ee53d99acdfb950566b37ee64159acdfb80f666b37ee56d39acdfb99b4e6b37ee7b360059398054e6b37ee4ed39acdfb930566b37ee
noncomputable def c874trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245596898534) c874trlll c874trllr
noncomputable def c874trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x14f602d37ee63d80b4dfb990502d37ee03d80b4dfb92f602d37ee66d20b4dfb930502d37ee01520b4dfb93b482d37ee56d20b4dfb950502d37ee
noncomputable def c874trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3697db3564f829f6cd593dec7d73564f001f6cd593ca97db3564f2a5f5cd593f697d73564f03d80002c6c007800664f001f5cd593e0a7d73564f
noncomputable def c874trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682796803) c874trlrl c874trlrr
noncomputable def c874trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1715410253806) c874trll c874trlr
noncomputable def c874trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x150566b985764159ae615d5b4e6b985766d39ae615d30566b98577b1e005993c054e6b98572a5e005993f697801664f829e005993d3b4e6b9857
noncomputable def c874trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x190502d985703d80b6615d9b482d98574c140b6615d50502d985701520b6615d3b482d98574bd99ae615d4f666b985763d99ae615d5b482d9857
noncomputable def c874trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66142836823) c874trrll c874trrlr
noncomputable def c874trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x14f60000b5b63d80002d6d5050000b5b64140002d6d2f60000b5b56d20002d6d9b48000b5b53d80b6615d8f602d98574ed20002d6d3050000b5b
noncomputable def c874trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20a800165677b20005959dec85b355672a60005959f69800165672a616cd559f6985b35567da615cd559e0a857355677b215cd559e0a85b35567
noncomputable def c874trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728088401255) c874trrrl c874trrrr
noncomputable def c874trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1302988691543) c874trrl c874trrr
noncomputable def c874tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2115232814671) c874trl c874trr
noncomputable def c874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 866198) c874tl c874tr
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xb6735c8016b66b5cd40030000), (unpackWindows 26 3 5 0x1ecdc15bda7654edec84150da6054c1ec7c14fda5e54bc007b1ec53d897b00f6320a541498299b4ab694ed202a40028000), c874t⟩
theorem c874tllll_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tllll.values = true := by
  decide +kernel
theorem c874tlllr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tlllr.values = true := by
  decide +kernel
theorem c874tlll_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245692447140) c874tllll c874tlllr (by decide +kernel) c874tllll_closed c874tlllr_closed
theorem c874tllrl_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tllrl.values = true := by
  decide +kernel
theorem c874tllrr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tllrr.values = true := by
  decide +kernel
theorem c874tllr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727958379696) c874tllrl c874tllrr (by decide +kernel) c874tllrl_closed c874tllrr_closed
theorem c874tll_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244216052904) c874tlll c874tllr (by decide +kernel) c874tlll_closed c874tllr_closed
theorem c874tlrll_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tlrll.values = true := by
  decide +kernel
theorem c874tlrlr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tlrlr.values = true := by
  decide +kernel
theorem c874tlrl_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22685784765) c874tlrll c874tlrlr (by decide +kernel) c874tlrll_closed c874tlrlr_closed
theorem c874tlrrl_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tlrrl.values = true := by
  decide +kernel
theorem c874tlrrr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tlrrr.values = true := by
  decide +kernel
theorem c874tlrr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1491564600769) c874tlrrl c874tlrrr (by decide +kernel) c874tlrrl_closed c874tlrrr_closed
theorem c874tlr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1354230373825) c874tlrl c874tlrr (by decide +kernel) c874tlrl_closed c874tlrr_closed
theorem c874tl_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22790511293) c874tll c874tlr (by decide +kernel) c874tll_closed c874tlr_closed
theorem c874trlll_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trlll.values = true := by
  decide +kernel
theorem c874trllr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trllr.values = true := by
  decide +kernel
theorem c874trll_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245596898534) c874trlll c874trllr (by decide +kernel) c874trlll_closed c874trllr_closed
theorem c874trlrl_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trlrl.values = true := by
  decide +kernel
theorem c874trlrr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trlrr.values = true := by
  decide +kernel
theorem c874trlr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682796803) c874trlrl c874trlrr (by decide +kernel) c874trlrl_closed c874trlrr_closed
theorem c874trl_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1715410253806) c874trll c874trlr (by decide +kernel) c874trll_closed c874trlr_closed
theorem c874trrll_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trrll.values = true := by
  decide +kernel
theorem c874trrlr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trrlr.values = true := by
  decide +kernel
theorem c874trrl_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66142836823) c874trrll c874trrlr (by decide +kernel) c874trrll_closed c874trrlr_closed
theorem c874trrrl_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trrrl.values = true := by
  decide +kernel
theorem c874trrrr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trrrr.values = true := by
  decide +kernel
theorem c874trrr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728088401255) c874trrrl c874trrrr (by decide +kernel) c874trrrl_closed c874trrrr_closed
theorem c874trr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1302988691543) c874trrl c874trrr (by decide +kernel) c874trrl_closed c874trrr_closed
theorem c874tr_closed : every (GhostNGram.checkLocal c874M c874S 2) c874tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2115232814671) c874trl c874trr (by decide +kernel) c874trl_closed c874trr_closed
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 2) c874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 866198) c874tl c874tr (by decide +kernel) c874tl_closed c874tr_closed
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 5548941577
noncomputable def c875tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf1f0c0c3c00c303030c3c3c
noncomputable def c875tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7cfd0ff73fd03f70fdcfc4ff1ffc4cfd
noncomputable def c875tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c875tll c875tlr
noncomputable def c875trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cffefff8003c3f8cfe30fbc3e03fbcfe
noncomputable def c875trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3f3cff03c0cf003f00f303f0cf
noncomputable def c875tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c875trl c875trr
noncomputable def c875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c875tl c875tr
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c875t⟩
theorem c875tll_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tll.values = true := by
  decide +kernel
theorem c875tlr_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tlr.values = true := by
  decide +kernel
theorem c875tl_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c875tll c875tlr (by decide +kernel) c875tll_closed c875tlr_closed
theorem c875trl_closed : every (GhostNGram.checkLocal c875M c875S 1) c875trl.values = true := by
  decide +kernel
theorem c875trr_closed : every (GhostNGram.checkLocal c875M c875S 1) c875trr.values = true := by
  decide +kernel
theorem c875tr_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c875trl c875trr (by decide +kernel) c875trl_closed c875trr_closed
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c875tl c875tr (by decide +kernel) c875tl_closed c875tr_closed
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 5548957577
noncomputable def c876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e03f80f103f4c3e3cc0c3c00c0c300cc0f3c
noncomputable def c876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3f3c3ff0cc0fc30fcc3f00f303fc0c3c3
noncomputable def c876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c876tl c876tr
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c876t⟩
theorem c876tl_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tl.values = true := by
  decide +kernel
theorem c876tr_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tr.values = true := by
  decide +kernel
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 1) c876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c876tl c876tr (by decide +kernel) c876tl_closed c876tr_closed
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 8109445577
noncomputable def c877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fef00c00f03c40c200c003c30f0c3e
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c877t⟩
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  decide +kernel
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 8109765577
noncomputable def c878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0ff30cc0ff00cf3e03fbf030308f3c03c403c00c033030f0c3e
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c878t⟩
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 1) c878t.values = true := by
  decide +kernel
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 8110245577
noncomputable def c879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0ff30cc0f0c0c0fef00ff0330f80f10308c3c00c003c3cf0f3e
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c879t⟩
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  decide +kernel
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 8111365577
noncomputable def c880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e03f83f103c8c3e30f0f3c00c03f000f00f1
noncomputable def c880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0ff30ffc33ffbc03fc0cc0f
noncomputable def c880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c880tl c880tr
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c880t⟩
theorem c880tl_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tl.values = true := by
  decide +kernel
theorem c880tr_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tr.values = true := by
  decide +kernel
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c880tl c880tr (by decide +kernel) c880tl_closed c880tr_closed
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 8111525577
noncomputable def c881t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f03f8cfef00c3f103c8c3c00c003c03c4c3e
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c881t⟩
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  decide +kernel
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 8111845577
noncomputable def c882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f80f103c8c3c00c033000f0f3c
noncomputable def c882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3ffc3303fcc303fbc03fc0c3c3
noncomputable def c882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c882tl c882tr
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c882t⟩
theorem c882tl_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tl.values = true := by
  decide +kernel
theorem c882tr_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tr.values = true := by
  decide +kernel
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c882tl c882tr (by decide +kernel) c882tl_closed c882tr_closed
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 9388813577
noncomputable def c883t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fef00c00d00c0c3c03c4c3e
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c883t⟩
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  decide +kernel
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 9388837577
noncomputable def c884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f8003f00c00d00c0c3c03c4c3e
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c884t⟩
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  decide +kernel
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 9388853577
noncomputable def c885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fef00c00d00c0c3c03c4c3e
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c885t⟩
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  decide +kernel
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 9388877577
noncomputable def c886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f8003f00c00d00c0c3c03c4c3e
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c886t⟩
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  decide +kernel
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 9388893577
noncomputable def c887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc3e03fbc0303c403d00c0c3030f00fd
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c887t⟩
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  decide +kernel
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 9388941577
noncomputable def c888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fef00c03d00c0c3c03c4c3e
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c888t⟩
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  decide +kernel
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 9388957577
noncomputable def c889t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0ff30cc0ffc0c0fef00c0c330f80f100f4c3c00c03303cf0f3e
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c889t⟩
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  decide +kernel
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 10669445577
noncomputable def c890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0f300c0fe000fc0300f80020308c3c00c003c03c4c3e
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c890t⟩
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 1) c890t.values = true := by
  decide +kernel
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 10669765577
noncomputable def c891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e03c40c200f8c3c00c033000f0f3c
noncomputable def c891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3fcc3303cf0303f8c03f00ff03
noncomputable def c891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c891tl c891tr
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c891t⟩
theorem c891tl_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tl.values = true := by
  decide +kernel
theorem c891tr_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tr.values = true := by
  decide +kernel
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c891tl c891tr (by decide +kernel) c891tl_closed c891tr_closed
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 10670245577
noncomputable def c892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e030803e30f8f3c00c003c30f00f1
noncomputable def c892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3fcc3303cf03300fc030c0ff03
noncomputable def c892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c892tl c892tr
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c892t⟩
theorem c892tl_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tl.values = true := by
  decide +kernel
theorem c892tr_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tr.values = true := by
  decide +kernel
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c892tl c892tr (by decide +kernel) c892tl_closed c892tr_closed
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 10671365577
noncomputable def c893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe33f8c3e03c803e3cf8f3c03c403c00c03f030f03f1
noncomputable def c893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcff03cf0ffc3fcc3ff0cf03300fc03fc0cc0f
noncomputable def c893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c893tl c893tr
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c893t⟩
theorem c893tl_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tl.values = true := by
  decide +kernel
theorem c893tr_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tr.values = true := by
  decide +kernel
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c893tl c893tr (by decide +kernel) c893tl_closed c893tr_closed
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 10671525577
noncomputable def c894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f300c0fe33fbc0300f83f103c8c3c00c003c03c4c3e
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c894t⟩
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  decide +kernel
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 10671845577
noncomputable def c895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf80f200f8c3e30f0f3c00c033000f00f1
noncomputable def c895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f0f0ffc3303ff03300fc033c0fcc3
noncomputable def c895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c895tl c895tr
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c895t⟩
theorem c895tl_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tl.values = true := by
  decide +kernel
theorem c895tr_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tr.values = true := by
  decide +kernel
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c895tl c895tr (by decide +kernel) c895tl_closed c895tr_closed
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 11948805577
noncomputable def c896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f000fc03003cc3e00c0c3c03c40fe
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c896t⟩
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 1) c896t.values = true := by
  decide +kernel
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 14508837577
noncomputable def c897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc03fc0ff0fe30f80fef00f0cdc3c40cd30f003030c3c3003c4ccd
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c897t⟩
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 1) c897t.values = true := by
  decide +kernel
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 14508877577
noncomputable def c898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33343cd30f0f3c03c7cf03fc3f3000c3c3033c3ff0
noncomputable def c898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cffcc3ff0cc3ff00c30330f8f3e03fbf03
noncomputable def c898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c898tl c898tr
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c898t⟩
theorem c898tl_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tl.values = true := by
  decide +kernel
theorem c898tr_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tr.values = true := by
  decide +kernel
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c898tl c898tr (by decide +kernel) c898tl_closed c898tr_closed
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 14508893577
noncomputable def c899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff3f80fe33fbc03f3f40f133f4c3c00c3c30f0f0c3e
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c899t⟩
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  decide +kernel
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 14508909577
noncomputable def c900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff00cc3f33fbc3e03fbcfef3f40f133f4c3c00c3c30f0f0c3e
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c900t⟩
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  decide +kernel
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 14508917577
noncomputable def c901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff3f80fe33fbc03f3f40f133f4c3c00c3c30f0f0c3e
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c901t⟩
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  decide +kernel
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 14508941577
noncomputable def c902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd0fc4cfdf3f7cfcfff0c3c00c3c30f0f00f1
noncomputable def c902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffc0330ffc3ff3f8ffe30f80fe33fbffe
noncomputable def c902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c902tl c902tr
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c902t⟩
theorem c902tl_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tl.values = true := by
  decide +kernel
theorem c902tr_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tr.values = true := by
  decide +kernel
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c902tl c902tr (by decide +kernel) c902tl_closed c902tr_closed
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 14508949577
noncomputable def c903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe33f7cfd30fbc3c00c3c3030f00f1
noncomputable def c903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffffef3f83fe3ffbc03
noncomputable def c903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c903tl c903tr
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c903t⟩
theorem c903tl_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tl.values = true := by
  decide +kernel
theorem c903tr_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tr.values = true := by
  decide +kernel
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c903tl c903tr (by decide +kernel) c903tl_closed c903tr_closed
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 14508957577
noncomputable def c904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f8cfe33f7cfd30f8cfcf3f0c3c00c3c30f0f00f1
noncomputable def c904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff00cc3f0ff8ffefffbc3f
noncomputable def c904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c904tl c904tr
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c904t⟩
theorem c904tl_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tl.values = true := by
  decide +kernel
theorem c904tr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tr.values = true := by
  decide +kernel
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c904tl c904tr (by decide +kernel) c904tl_closed c904tr_closed
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 15789125577
noncomputable def c905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30080f1c3c703100c0c3cf0f3c31
noncomputable def c905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc0330fccfe30f80fec3fbcfe
noncomputable def c905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c905tl c905tr
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c905t⟩
theorem c905tl_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tl.values = true := by
  decide +kernel
theorem c905tr_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tr.values = true := by
  decide +kernel
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c905tl c905tr (by decide +kernel) c905tl_closed c905tr_closed
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 15789765577
noncomputable def c906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcfe03f8cfef00c0f1f00bc3c00c0c3cf0c4c3e
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c906t⟩
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  decide +kernel
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 15790085577
noncomputable def c907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff3f80fe33fbc0330f80f1f00bc3c00c0c3cf0c7c3e
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c907t⟩
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  decide +kernel
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 15790245577
noncomputable def c908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcfe03f8cfef00c0f1f00bc3c00c0c3cf0c4c3e
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c908t⟩
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  decide +kernel
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 15790725577
noncomputable def c909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcfe03f8cfef00c0f1f0cbc3c00c0c3cf0c4c3e
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c909t⟩
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  decide +kernel
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 15791685577
noncomputable def c910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcfe03f8cfef00c0f1f0cbc3c00c0c3cf0c4c3e
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c910t⟩
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  decide +kernel
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 17069125577
noncomputable def c911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc0330fccfe03fb0fef3fbc02c3c4c02c0c403030f3c3c03c4c3e
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c911t⟩
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  decide +kernel
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 17069765577
noncomputable def c912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fef00fc0200c0c3c03c4c3e
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c912t⟩
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  decide +kernel
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 17070245577
noncomputable def c913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fef00fc0200c0c3c03c4c3e
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c913t⟩
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  decide +kernel
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 17070725577
noncomputable def c914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcfe03f8cfef00c0f1f0cbc3c00c0c3cf0c4c3e
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c914t⟩
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  decide +kernel
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 17071365577
noncomputable def c915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbc3230fbc3e33f3cfc00c0c3cf0f00f1
noncomputable def c915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffffef3f83fe3ffbc03
noncomputable def c915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c915tl c915tr
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c915t⟩
theorem c915tl_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tl.values = true := by
  decide +kernel
theorem c915tr_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tr.values = true := by
  decide +kernel
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c915tl c915tr (by decide +kernel) c915tl_closed c915tr_closed
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 17071845577
noncomputable def c916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfff00ccfef3f8c3ff0fbc3230fbc3c00c0c3c03c40fe
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c916t⟩
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  decide +kernel
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 18348805577
noncomputable def c917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03fbc0303c403030f0c3e
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c917t⟩
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  decide +kernel
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 20909445577
noncomputable def c918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f80fe03c43f10f08cfc0ff0c3c00c03f003f0ffc
noncomputable def c918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f0ff8ffef00c0ff
noncomputable def c918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c918tl c918tr
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c918t⟩
theorem c918tl_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tl.values = true := by
  decide +kernel
theorem c918tr_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tr.values = true := by
  decide +kernel
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c918tl c918tr (by decide +kernel) c918tl_closed c918tr_closed
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 20909765577
noncomputable def c919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfffc330fff0303fbc03f30cc3e03c43c23cf00300cc0c3c03f0f3e
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c919t⟩
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  decide +kernel
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 20910245577
noncomputable def c920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfffc330fff03f00c303f30cf3e0f08c3e03f003030f0f3c03c40fe
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c920t⟩
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 1) c920t.values = true := by
  decide +kernel
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 20911365577
noncomputable def c921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f230f8ffc03c43f103f0cfc00c03f030f03fc
noncomputable def c921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff00cc3f33f83fe3ffbc3f
noncomputable def c921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c921tl c921tr
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c921t⟩
theorem c921tl_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tl.values = true := by
  decide +kernel
theorem c921tr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tr.values = true := by
  decide +kernel
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c921tl c921tr (by decide +kernel) c921tl_closed c921tr_closed
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 20911525577
noncomputable def c922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f80f10fc43f233f03fc00c0c3c03f0ffc
noncomputable def c922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff00cc3f33f83fe3ffbc3f
noncomputable def c922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c922tl c922tr
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c922t⟩
theorem c922tl_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tl.values = true := by
  decide +kernel
theorem c922tr_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tr.values = true := by
  decide +kernel
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c922tl c922tr (by decide +kernel) c922tl_closed c922tr_closed
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 20911845577
noncomputable def c923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f80f10fc8f3c00c033030f00fc
noncomputable def c923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfffc330ffcc303fbc03fc0c3c3
noncomputable def c923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c923tl c923tr
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c923t⟩
theorem c923tl_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tl.values = true := by
  decide +kernel
theorem c923tr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tr.values = true := by
  decide +kernel
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c923tl c923tr (by decide +kernel) c923tl_closed c923tr_closed
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 22188837577
noncomputable def c924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03fbc0300fc0cd00c0c3c03c4c3e
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c924t⟩
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 1) c924t.values = true := by
  decide +kernel
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 22188853577
noncomputable def c925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ffc0c0fef00fcc330f80f10334c3c00c03303cf0f3e
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c925t⟩
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  decide +kernel
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 22188877577
noncomputable def c926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ffc0fc030c0fcc33cf80cd30f8f3c00c0c3c03c40fe
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c926t⟩
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  decide +kernel
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 22188893577
noncomputable def c927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fef00c0fd00c0c3c03c4c3e
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c927t⟩
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  decide +kernel
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 22188909577
noncomputable def c928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fef00c0fd00c0c3c03c4c3e
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c928t⟩
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  decide +kernel
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 22188917577
noncomputable def c929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fef00c0fd00c0c3c03c4c3e
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c929t⟩
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  decide +kernel
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 22188941577
noncomputable def c930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfd0ff43f100c0c3c03c40fd
noncomputable def c930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3ffc0303f8cfe3ff8c3f
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c930t⟩
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tl.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tr.values = true := by
  decide +kernel
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 22188957577
noncomputable def c931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfffc330ffcc3f00ff030f0cf3e03f4c3e3cf00300cc0c3c03c40fe
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c931t⟩
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  decide +kernel
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 23468805577
noncomputable def c932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03fbc0303c403030f0c3e
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c932t⟩
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  decide +kernel
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 24748805577
noncomputable def c933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfc3c3fc0fcc3ff0c0fe30f8f3e3cf00300cc0c3c03c7c03
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c933t⟩
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  decide +kernel
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 1708805597
noncomputable def c934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30c0cffc0cf3ef00c0c303c433c3cf003c00c033030f0c3e
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c934t⟩
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  decide +kernel
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 2988813597
noncomputable def c935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30fbc0303c403030f000d
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c935t⟩
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  decide +kernel
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 2988837597
noncomputable def c936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c003f00c00d00c0c3c03c4c3e
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c936t⟩
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  decide +kernel
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 2988853597
noncomputable def c937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30fbc0303c403030f000d
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c937t⟩
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  decide +kernel
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 2988877597
noncomputable def c938t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c003f00c00d00c0c3c03c4c3e
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c938t⟩
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  decide +kernel
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 2988893597
noncomputable def c939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03f4c3ef00c0f100c0c3030f003d
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c939t⟩
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  decide +kernel
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 2988917597
noncomputable def c940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d3cf00f100f4c3c00c033000f033c
noncomputable def c940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf030ccc3f30cf033cf8c03f00ff03
noncomputable def c940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c940tl c940tr
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c940t⟩
theorem c940tl_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tl.values = true := by
  decide +kernel
theorem c940tr_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tr.values = true := by
  decide +kernel
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c940tl c940tr (by decide +kernel) c940tl_closed c940tr_closed
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 2988941597
noncomputable def c941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30fbc0303c403030f003d
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c941t⟩
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  decide +kernel
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 2988957597
noncomputable def c942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30c0cffc0cf3ef00c0c30cf40f100f4c3c00c03303cf0c3e
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c942t⟩
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  decide +kernel
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 4268805597
noncomputable def c943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e3cf00f100f8c3c00c033000f033c
noncomputable def c943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf030ccc3f30cf033cf8c03f00ff03
noncomputable def c943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c943tl c943tr
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c943t⟩
theorem c943tl_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tl.values = true := by
  decide +kernel
theorem c943tr_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tr.values = true := by
  decide +kernel
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c943tl c943tr (by decide +kernel) c943tl_closed c943tr_closed
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 5548805597
noncomputable def c944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc03003cc3e00c0c3c03c4003
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c944t⟩
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  decide +kernel
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 8108805597
noncomputable def c945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3033cf3ef00ff033cf00f100c033030f0c3e
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c945t⟩
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  decide +kernel
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 9388965597
noncomputable def c946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ccf0f3c0cc4c3c00c0330c0f033c
noncomputable def c946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc3f30ff0330f8f3ef00c0c3
noncomputable def c946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c946tl c946tr
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c946t⟩
theorem c946tl_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tl.values = true := by
  decide +kernel
theorem c946tr_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tr.values = true := by
  decide +kernel
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c946tl c946tr (by decide +kernel) c946tl_closed c946tr_closed
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 9389285597
noncomputable def c947tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc2300f80cf100cc400f10c308033c30cf0c03c000c003300c0f0333c
noncomputable def c947tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf0333f3cc30330c3cc33f30c30c3cc30f300330cf8333e3c00cf0c3
noncomputable def c947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c947tl c947tr
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c947t⟩
theorem c947tl_closed : every (GhostNGram.checkLocal c947M c947S 2) c947tl.values = true := by
  decide +kernel
theorem c947tr_closed : every (GhostNGram.checkLocal c947M c947S 2) c947tr.values = true := by
  decide +kernel
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 2) c947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c947tl c947tr (by decide +kernel) c947tl_closed c947tr_closed
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 9389765597
noncomputable def c948t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf030fcc3f00cc3e3cfbf0303c4f3c0cc4c3c00c03300cf0cc2
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c948t⟩
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  decide +kernel
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 9390085597
noncomputable def c949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330833103c433c00c033030f0f3c
noncomputable def c949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc3f30ff030cf8f3ef00c0c3
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c949t⟩
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tl.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tr.values = true := by
  decide +kernel
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 9390245597
noncomputable def c950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c080f1300803100c0c3c3cf0331
noncomputable def c950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00f0c3ff0330f8f3ef00fcc3
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c950t⟩
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tl.values = true := by
  decide +kernel
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tr.values = true := by
  decide +kernel
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 9391365597
noncomputable def c951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c833103c4f3c00c033030f03fc
noncomputable def c951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3c3ff0ff0330f8f3ef00fcc3
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c951t⟩
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tl.values = true := by
  decide +kernel
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tr.values = true := by
  decide +kernel
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 9391845597
noncomputable def c952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc3ef00c0cf03c4cf200c0c3c0cc4ff2
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c952t⟩
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  decide +kernel
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 10668965597
noncomputable def c953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0f033cc3e33fbc0303c43f100c00f030f0302
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c953t⟩
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  decide +kernel
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 10669125597
noncomputable def c954t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30fbc0303c403030f0302
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c954t⟩
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  decide +kernel
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 10669285597
noncomputable def c955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf80f10c080c230f033c00c033000f0f3c
noncomputable def c955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0c3330fcc3f00cf030cf8f3e300ff03
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c955t⟩
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tl.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tr.values = true := by
  decide +kernel
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 10669445597
noncomputable def c956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3033ff033cfbc03030c0f10c08c3c00c03303cf0c3e
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c956t⟩
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  decide +kernel
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 10669765597
noncomputable def c957t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3033cf3ef00ff0303c430200c0c3c3cf0c3e
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c957t⟩
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  decide +kernel
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 10670085597
noncomputable def c958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30c0cf3cfbc03fc0c0020c08f3c00c0c3c03c4c3e
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c958t⟩
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  decide +kernel
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 10670245597
noncomputable def c959t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30c0cf000fc03fc0c30230f8f3c00c0c3c03c4f3e
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c959t⟩
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  decide +kernel
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 10670725597
noncomputable def c960tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33230fbf3c03c4cf1f0f033c00c033030f0f3c
noncomputable def c960tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ccc3f30c0cff00ff030cf8f3efcf80c3
noncomputable def c960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c960tl c960tr
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c960t⟩
theorem c960tl_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tl.values = true := by
  decide +kernel
theorem c960tr_closed : every (GhostNGram.checkLocal c960M c960S 1) c960tr.values = true := by
  decide +kernel
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c960tl c960tr (by decide +kernel) c960tl_closed c960tr_closed
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 10670885597
noncomputable def c961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf230fbf3c03c4332f0f033c00c033030f0f3c
noncomputable def c961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ccc3f30c0cff00ff030cf8f3efcf80c3
noncomputable def c961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c961tl c961tr
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c961t⟩
theorem c961tl_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tl.values = true := by
  decide +kernel
theorem c961tr_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tr.values = true := by
  decide +kernel
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c961tl c961tr (by decide +kernel) c961tl_closed c961tr_closed
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 10671045597
noncomputable def c962t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf330fcc3fc0cf3ef00c0c30cc8f3c03c4c3c00c03300cf0c3e
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c962t⟩
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  decide +kernel
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 10671365597
noncomputable def c963t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fc0ffc3ff0333fbc03f30cc3e0fc43323cf003003c0c3c03c4f3e
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c963t⟩
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  decide +kernel
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 10671525597
noncomputable def c964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3033cf3ef00ff0303c433200c0c3c3cf0c3e
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c964t⟩
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  decide +kernel
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 10671685597
noncomputable def c965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff0c0cffc0cf3ef00fcc30fc833203c8f3c00c0c3c03c4c3e
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c965t⟩
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  decide +kernel
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 10671845597
noncomputable def c966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3033ff033cfbc03030c0f10cc8c3c00c03303cf0c3e
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c966t⟩
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  decide +kernel
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 11948805597
noncomputable def c967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3033fc030c0ff0303c4c3e00c0c3c3cf0f3e
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c967t⟩
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  decide +kernel
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 14508805597
noncomputable def c968t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf00c0ff03c403030f0c3e
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c968t⟩
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 1) c968t.values = true := by
  decide +kernel
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 15788813597
noncomputable def c969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccfff0fbc0d30fbc03f3c40f133c4c3c00c3030f0f0c0d
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c969t⟩
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 1) c969t.values = true := by
  decide +kernel
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 15788853597
noncomputable def c970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff030fcc3f00cc3e3cfbf033034f3c03c403c00c033030f0f0d
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c970t⟩
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  decide +kernel
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 15788869597
noncomputable def c971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e03c4c0d3c34c3c00c033000f0f3c
noncomputable def c971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0c3f30cf033cf8c03f00ff03
noncomputable def c971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c971tl c971tr
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c971t⟩
theorem c971tl_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tl.values = true := by
  decide +kernel
theorem c971tr_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tr.values = true := by
  decide +kernel
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c971tl c971tr (by decide +kernel) c971tl_closed c971tr_closed
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 15788893597
noncomputable def c972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff00fcfd30f80fff0f40f130f4c3c00c3c30f0f0cfd
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c972t⟩
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  decide +kernel
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 15788917597
noncomputable def c973t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30fbc0303c403030f0c3d
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c973t⟩
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  decide +kernel
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 15788933597
noncomputable def c974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc3c3ff0ff033cfbc03f30cf3d03c4c3d3cf00300cc0c3c03f0c3e
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c974t⟩
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  decide +kernel
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 15788957597
noncomputable def c975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30fbc0303c403030f0c3d
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c975t⟩
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  decide +kernel
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 17068805597
noncomputable def c976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf00c0ff03c403030f0c3e
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c976t⟩
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  decide +kernel
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 18348805597
noncomputable def c977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xfff00cc3f03c403030f0c3e
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c977t⟩
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  decide +kernel
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 20908805597
noncomputable def c978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff0fffc3f3ffbc0303fcc3e03c43f133f00300fc0c3c3ff0cfe
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c978t⟩
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  decide +kernel
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 22188869597
noncomputable def c979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf83f13334c3e0cf0f3c00c033030f00f1
noncomputable def c979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fc3ffcfc0c333fbc03fc0ccc3
noncomputable def c979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c979tl c979tr
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c979t⟩
theorem c979tl_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tl.values = true := by
  decide +kernel
theorem c979tr_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tr.values = true := by
  decide +kernel
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c979tl c979tr (by decide +kernel) c979tl_closed c979tr_closed
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 23468965597
noncomputable def c980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc3c3ff0ff033cfbc03f30c3c20ff00f13cf00300cc0c3c03f0c3e
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c980t⟩
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  decide +kernel
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 23469285597
noncomputable def c981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03fbc0330fc3c200c0c3c03c4c3e
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c981t⟩
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  decide +kernel
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 23469445597
noncomputable def c982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30fbc0303c403030f03c2
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c982t⟩
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  decide +kernel
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 23469765597
noncomputable def c983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc303fff033cfbc03f30c0f10f08c3c00c03303cf0c3e
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c983t⟩
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  decide +kernel
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 23470085597
noncomputable def c984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff0c0fffc0cf3ef00fcc30f080020c08f3c00c0c3c03c4c3e
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c984t⟩
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  decide +kernel
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 23470245597
noncomputable def c985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc303fff03f00c303f30c3c230f8f3c00c0c3c03c4f3e
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c985t⟩
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  decide +kernel
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 23470565597
noncomputable def c986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3ef00c0ff3ff00f100c0c3c33f03f2
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c986t⟩
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  decide +kernel
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 23470885597
noncomputable def c987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33fbc03f0fc3f200c0c3c03c4c3e
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c987t⟩
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  decide +kernel
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 23471045597
noncomputable def c988t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0ffbc0303fc3f200c0c3c03c4c3e
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c988t⟩
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  decide +kernel
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 23471365597
noncomputable def c989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fcffef00c0ff30f83f10fc8c3c00c03f003c4cfe
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c989t⟩
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  decide +kernel
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 23471525597
noncomputable def c990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f3ffbc0303fc3f230f80f100c0c3c0fc4cfe
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c990t⟩
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  decide +kernel
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 23471685597
noncomputable def c991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30fbc0303c403030f03f2
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c991t⟩
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  decide +kernel
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 23471845597
noncomputable def c992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff0c0fff30fc03fc0c3c330f80f10fc8c3c00c03303cf0f3e
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c992t⟩
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  decide +kernel
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
