import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part076
noncomputable def c0M : Machine 4 := unpackMachine4 584199227
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300340f2033803100030003030c31
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 1032199227
noncomputable def c1tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc73c03030f0c03030c00003000cc003c0
noncomputable def c1tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0330ccc0f30c340f20cc4f3100340ce
noncomputable def c1t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1tl c1tr
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1t⟩
theorem c1tl_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tl.values = true := by
  decide +kernel
theorem c1tr_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tr.values = true := by
  decide +kernel
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1tl c1tr (by decide +kernel) c1tl_closed c1tr_closed
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 1096199227
noncomputable def c2tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c400df0c703130c40f1f333c0c333300c00030003030031
noncomputable def c2tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cce00cf0ceffc80ce33383f2cfc8cf203cb0f2f3c8ff2
noncomputable def c2t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2tl c2tr
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2t⟩
theorem c2tl_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tl.values = true := by
  decide +kernel
theorem c2tr_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tr.values = true := by
  decide +kernel
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2tl c2tr (by decide +kernel) c2tl_closed c2tr_closed
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 1224199227
noncomputable def c3t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcc0f2033803300c4c310003000303000d
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 200239227
noncomputable def c4t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce000c00d00c80f2303003100030003000c31
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c4t⟩
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  decide +kernel
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 392239227
noncomputable def c5t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300340f2033803100030003030c31
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c5t⟩
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  decide +kernel
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 456239227
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300340f2033803100030003030c31
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 520239227
noncomputable def c7t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce000c00d00c80f2303003100030003000c31
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c7t⟩
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  decide +kernel
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 584239227
noncomputable def c8t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300340f2033803100030003030c31
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c8t⟩
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  decide +kernel
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 712239227
noncomputable def c9t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc00d03c80ce303003100030003000c31
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c9t⟩
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  decide +kernel
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 1032239227
noncomputable def c10t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc0f2033800d0cc4f310c340313030f0c0300000c003300c300c31
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c10t⟩
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  decide +kernel
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 1096239227
noncomputable def c11tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0c0c3303c300c0c00c300c03030c0033000c000000030000f0003cc00
noncomputable def c11tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc4c0313cc3030cc0f3303c0c3f030f00c30030300c33030c30c
noncomputable def c11tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249024) c11tll c11tlr
noncomputable def c11trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3034cc0d033c4000d30034c3313ccc43c313c0c4cc313f0c400f1
noncomputable def c11trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0cc03330f33800330c0cc03f20033830f20033400f20f3c830ce
noncomputable def c11tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c11trl c11trr
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0x3c3300), c11t⟩
theorem c11tll_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tll.values = true := by
  decide +kernel
theorem c11tlr_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tlr.values = true := by
  decide +kernel
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249024) c11tll c11tlr (by decide +kernel) c11tll_closed c11tlr_closed
theorem c11trl_closed : every (GhostNGram.checkLocal c11M c11S 2) c11trl.values = true := by
  decide +kernel
theorem c11trr_closed : every (GhostNGram.checkLocal c11M c11S 2) c11trr.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 2) c11tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c11trl c11trr (by decide +kernel) c11trl_closed c11trr_closed
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 2) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 1224239227
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcc0f2033803300c4c310003000303000d
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 392319227
noncomputable def c13t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc303c80ce00f4c313cc433d3c330c030303000003000cc00031
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c13t⟩
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  decide +kernel
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 456319227
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc303c80ce00f43313cc433d00c4c0c3c333000003000c300c31
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 520319227
noncomputable def c15t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c0f2033833d3cc403d0cc80313030f0cc300000c0033003300c31
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c15t⟩
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  decide +kernel
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 584319227
noncomputable def c16t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c0030c0c0f200f433d0338c313c30031c300000c0033003030f31
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 1032319227
noncomputable def c17tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c333c030330c00003000cc003c0
noncomputable def c17tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0f2033803d30c43313cc433d
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c17t⟩
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tl.values = true := by
  decide +kernel
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tr.values = true := by
  decide +kernel
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 1096319227
noncomputable def c18tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3126800872c3b9a88ddcb0ee6800872c7624000108258900004206b9a0021cb0003de37714735c00010800038002714000000004000770000408000e88ddc524d70000420
noncomputable def c18tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1aec5e37944c4b178de51312c22379443bb088de511aec22379443bb178de510eec00089446bb00022511ae6de3772cc49a88ddcb0ee6de3772cc49b78ddcb312c0008944
noncomputable def c18tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1848616646444) c18tlll c18tllr
noncomputable def c18tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5e37281002800222b4000000228176251bc717258946f1c5c000088dca0407746f1c5c735d1bc7171d890111c5c735c04471724d70111c5c962404471724d746f1c5c
noncomputable def c18tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe00216e4ee680085b93ba978de2b5aea5e378adc4a978de2b5aea22378adc4a888de2b400a22378ad6ba800222b712a00088ad3ba888de2b400a5e378ad
noncomputable def c18tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1024886605997) c18tlrl c18tlrr
noncomputable def c18tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31944940636) c18tll c18tlr
noncomputable def c18trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x312c00085c93bb088dd724eec00085c96b9b78dd6e7126de375b96bb00021727126a2375b9000f78dd6e4ee6a2375b9c49a00216e4003a2375b96b9a88dd6e4ee6de375b9
noncomputable def c18trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d89010ba369624042e8d9cd7010ba3600011bae878077010ba36935c042e8d8000004538200011b94e09aec5e375c9c4b088dd724eec5e375c9c4b178dd724000010ba1e
noncomputable def c18trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1850093041097) c18trll c18trlr
noncomputable def c18trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x24d746eb6e276251badb8807746eb6e27624042db8a589010b6e2735d1badb88077010b6e2735c042db89d8946eba36735d1bae8da4d746eba3696251bae8da4d7010b6e2
noncomputable def c18trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x76251bc6f4e58946f1bd301dd1bc6f4dcd746f1bd3935d1bc6f4dd890111bd396240446f4dcd70111bd300000446f4c0770111bd3935c0446f4c00046f1bd3
noncomputable def c18trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2579470661346) c18trrl c18trrr
noncomputable def c18tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32018184758) c18trl c18trr
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1848580801977) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x178dd11bc6f1022200200010000), (unpackWindows 13 3 5 0x62586bb077625893b12935ce6b8077624d6b9a77340038000), c18t⟩
theorem c18tlll_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tlll.values = true := by
  decide +kernel
theorem c18tllr_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tllr.values = true := by
  decide +kernel
theorem c18tll_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1848616646444) c18tlll c18tllr (by decide +kernel) c18tlll_closed c18tllr_closed
theorem c18tlrl_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tlrl.values = true := by
  decide +kernel
theorem c18tlrr_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tlrr.values = true := by
  decide +kernel
theorem c18tlr_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1024886605997) c18tlrl c18tlrr (by decide +kernel) c18tlrl_closed c18tlrr_closed
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31944940636) c18tll c18tlr (by decide +kernel) c18tll_closed c18tlr_closed
theorem c18trll_closed : every (GhostNGram.checkLocal c18M c18S 2) c18trll.values = true := by
  decide +kernel
theorem c18trlr_closed : every (GhostNGram.checkLocal c18M c18S 2) c18trlr.values = true := by
  decide +kernel
theorem c18trl_closed : every (GhostNGram.checkLocal c18M c18S 2) c18trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1850093041097) c18trll c18trlr (by decide +kernel) c18trll_closed c18trlr_closed
theorem c18trrl_closed : every (GhostNGram.checkLocal c18M c18S 2) c18trrl.values = true := by
  decide +kernel
theorem c18trrr_closed : every (GhostNGram.checkLocal c18M c18S 2) c18trrr.values = true := by
  decide +kernel
theorem c18trr_closed : every (GhostNGram.checkLocal c18M c18S 2) c18trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2579470661346) c18trrl c18trrr (by decide +kernel) c18trrl_closed c18trrr_closed
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32018184758) c18trl c18trr (by decide +kernel) c18trl_closed c18trr_closed
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 2) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1848580801977) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 1224319227
noncomputable def c19t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0f203380f300c4c310003000303003d
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c19t⟩
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  decide +kernel
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 587399227
noncomputable def c20t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33800300c80f2003803130c4c000003000303000d
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c20t⟩
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  decide +kernel
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 1227399227
noncomputable def c21t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f303380f20038033003403130c4c0000030003030032
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c21t⟩
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  decide +kernel
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 75439227
noncomputable def c22t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33800300c80f2003803130c4c000003000303000d
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c22t⟩
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  decide +kernel
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 139439227
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33800300c80f2003803130c4c000003000303000d
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 203439227
noncomputable def c24t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33800300c80f2003803130c4c000003000303000d
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c24t⟩
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  decide +kernel
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 267439227
noncomputable def c25t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33800300c80f2003803130c4c000003000303000d
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c25t⟩
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  decide +kernel
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 395439227
noncomputable def c26t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33800300c80f2003803130c4c000003000303000d
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c26t⟩
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  decide +kernel
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 459439227
noncomputable def c27t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33800300c80f2003803130c4c000003000303000d
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c27t⟩
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  decide +kernel
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 523439227
noncomputable def c28t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33800300c80f2003803130c4c000003000303000d
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c28t⟩
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  decide +kernel
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 587439227
noncomputable def c29t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33800300c80f2003803130c4c000003000303000d
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c29t⟩
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  decide +kernel
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 715439227
noncomputable def c30t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33803300c80f2003803130c4c000003000303000d
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c30t⟩
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  decide +kernel
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 779439227
noncomputable def c31t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33803300c80f2003803130c4c000003000303000d
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c31t⟩
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  decide +kernel
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 907439227
noncomputable def c32tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3203c800d30c7c31c037c0c00c4c0000030003033031
noncomputable def c32tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33f338033c0cc0cec33800e33cbcf2c038cce
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c32t⟩
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tl.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tr.values = true := by
  decide +kernel
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 1035439227
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c00c70c03300c0ccc00f00000300030000c0
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce00cc0f2003830e0c340320cc4f310034332
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 1099439227
noncomputable def c34tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300c30033c00c0c033c000000030000300003000
noncomputable def c34tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c40031c00c4f0ccfc03030cccc333f0cc
noncomputable def c34tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61452) c34tlll c34tllr
noncomputable def c34tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f1c03c4c0f1f03c7f0310c0c730313c0c400f1
noncomputable def c34tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03cb0032003cb000d3c3c7f0f1000340032
noncomputable def c34tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c34tlrl c34tlrr
noncomputable def c34tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245809) c34tll c34tlr
noncomputable def c34trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f200fcb03f230fc8f0f2f03c830f2cc3cbf0f2
noncomputable def c34trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x338c00ef0038000eccfc8f3f2fcfcb000e
noncomputable def c34trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c34trll c34trlr
noncomputable def c34trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3cefc33803cec0f3b30ce3033bc0ce0c338f0ce
noncomputable def c34trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00cf0033300cff3ce0cf3b33ce3cf380033
noncomputable def c34trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246734) c34trrl c34trrr
noncomputable def c34tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c34trl c34trr
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c34t⟩
theorem c34tlll_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tlll.values = true := by
  decide +kernel
theorem c34tllr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tllr.values = true := by
  decide +kernel
theorem c34tll_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61452) c34tlll c34tllr (by decide +kernel) c34tlll_closed c34tllr_closed
theorem c34tlrl_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tlrl.values = true := by
  decide +kernel
theorem c34tlrr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tlrr.values = true := by
  decide +kernel
theorem c34tlr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c34tlrl c34tlrr (by decide +kernel) c34tlrl_closed c34tlrr_closed
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245809) c34tll c34tlr (by decide +kernel) c34tll_closed c34tlr_closed
theorem c34trll_closed : every (GhostNGram.checkLocal c34M c34S 2) c34trll.values = true := by
  decide +kernel
theorem c34trlr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34trlr.values = true := by
  decide +kernel
theorem c34trl_closed : every (GhostNGram.checkLocal c34M c34S 2) c34trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c34trll c34trlr (by decide +kernel) c34trll_closed c34trlr_closed
theorem c34trrl_closed : every (GhostNGram.checkLocal c34M c34S 2) c34trrl.values = true := by
  decide +kernel
theorem c34trrr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34trrr.values = true := by
  decide +kernel
theorem c34trr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246734) c34trrl c34trrr (by decide +kernel) c34trrl_closed c34trrr_closed
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 2) c34tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c34trl c34trr (by decide +kernel) c34trl_closed c34trr_closed
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 2) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 1163439227
noncomputable def c35t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33803300c80f2003803130c4c000003000303000d
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c35t⟩
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  decide +kernel
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 1227439227
noncomputable def c36t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f303380f20038033003403130c4c0000030003030032
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c36t⟩
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  decide +kernel
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 75519227
noncomputable def c37t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce030c0f200f40320038c0c00c4c0000030000030c31
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c37t⟩
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  decide +kernel
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 139519227
noncomputable def c38t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3380c300c80f2003803130c4c000003000303003d
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c38t⟩
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  decide +kernel
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 203519227
noncomputable def c39t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3380c300c80f2003803130c4c000003000303003d
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c39t⟩
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  decide +kernel
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 395519227
noncomputable def c40tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c00c70c03300c0c0c0330000030003000f00
noncomputable def c40tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c00e0c380ce00c83323cc403d0cf40f2
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c40t⟩
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  decide +kernel
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 459519227
noncomputable def c41tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130c4cc03030f0ccc00f00000300030030c0
noncomputable def c41tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c00e0c380ce00c83323cc403d0cf40f2
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c41t⟩
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tl.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tr.values = true := by
  decide +kernel
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 523519227
noncomputable def c42tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4cc03030f0ccc00f00000300030030c0
noncomputable def c42tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c00e0c380ce00c83323cc403d0cf40f2
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c42t⟩
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tl.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tr.values = true := by
  decide +kernel
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 587519227
noncomputable def c43tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130c4cc03030f0ccc00f00000300030030c0
noncomputable def c43tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303030c30e03380030cc80f200f433d00c800e
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c43t⟩
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tl.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tr.values = true := by
  decide +kernel
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 715519227
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3380f300c80f2003803130c4c000003000303003d
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 843519227
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c80f2c0f7c3100f4032c0c7c0c00c4c0000030003030c31
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf303ccccef33b0f30338c0ef03800e33cbcf2c03b0ce
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 1035519227
noncomputable def c46tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0303c030f03c3c0f000030000000300003000003c0
noncomputable def c46tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc30cf0c0fc333f0ccc030f00c00030c00c0c0300f0c
noncomputable def c46tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209856) c46tlll c46tllr
noncomputable def c46tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00c703cc30f300031c33303cccc033030cc0333003cc
noncomputable def c46tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3133cc43f31cfcc40f310c0c730313c0c70f31
noncomputable def c46tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c46tlrl c46tlrr
noncomputable def c46tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c46tll c46tlr
noncomputable def c46trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c800f2c03c8c0f233cf40032c00f40f3dc3cf70032
noncomputable def c46trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003b03f20003b000e0f3cb3cf2033cb0cf2333c803f2
noncomputable def c46trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c46trll c46trlr
noncomputable def c46trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333b30ce0333b0ccec0338c0cec3c38cf0e0033830ce
noncomputable def c46trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf3c33ccccf30f3ccc0f3cf33800f3c03cc0cf3
noncomputable def c46trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c46trrl c46trrr
noncomputable def c46tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c46trl c46trr
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 6 3 2 0x3f30ccc00), c46t⟩
theorem c46tlll_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tlll.values = true := by
  decide +kernel
theorem c46tllr_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tllr.values = true := by
  decide +kernel
theorem c46tll_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209856) c46tlll c46tllr (by decide +kernel) c46tlll_closed c46tllr_closed
theorem c46tlrl_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tlrl.values = true := by
  decide +kernel
theorem c46tlrr_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tlrr.values = true := by
  decide +kernel
theorem c46tlr_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c46tlrl c46tlrr (by decide +kernel) c46tlrl_closed c46tlrr_closed
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c46tll c46tlr (by decide +kernel) c46tll_closed c46tlr_closed
theorem c46trll_closed : every (GhostNGram.checkLocal c46M c46S 2) c46trll.values = true := by
  decide +kernel
theorem c46trlr_closed : every (GhostNGram.checkLocal c46M c46S 2) c46trlr.values = true := by
  decide +kernel
theorem c46trl_closed : every (GhostNGram.checkLocal c46M c46S 2) c46trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c46trll c46trlr (by decide +kernel) c46trll_closed c46trlr_closed
theorem c46trrl_closed : every (GhostNGram.checkLocal c46M c46S 2) c46trrl.values = true := by
  decide +kernel
theorem c46trrr_closed : every (GhostNGram.checkLocal c46M c46S 2) c46trrr.values = true := by
  decide +kernel
theorem c46trr_closed : every (GhostNGram.checkLocal c46M c46S 2) c46trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c46trrl c46trrr (by decide +kernel) c46trrl_closed c46trrr_closed
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 2) c46tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c46trl c46trr (by decide +kernel) c46trl_closed c46trr_closed
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 2) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 1099519227
noncomputable def c47tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3031000c700313cf3033ccccf33f3cc30330300ccc030300000000c000c0033c0cc
noncomputable def c47tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c8c0f2000c8003dc00f400f23cfc433f1ccfc4c3f100fc703f1f0fc7f3f1
noncomputable def c47tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c47tll c47tlr
noncomputable def c47trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ce3033bc0ce00338000ec003b00ce3ffc83ff2cffc8cff203fcb0ff2f3fcbfff2
noncomputable def c47trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303cfc0f3003ccffcefff3b00f30ff38cfcef3f380fce30f3bc3cec3f3b3fce
noncomputable def c47tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197582) c47trl c47trr
noncomputable def c47t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c47tl c47tr
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c47t⟩
theorem c47tll_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tll.values = true := by
  decide +kernel
theorem c47tlr_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tlr.values = true := by
  decide +kernel
theorem c47tl_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c47tll c47tlr (by decide +kernel) c47tll_closed c47tlr_closed
theorem c47trl_closed : every (GhostNGram.checkLocal c47M c47S 2) c47trl.values = true := by
  decide +kernel
theorem c47trr_closed : every (GhostNGram.checkLocal c47M c47S 2) c47trr.values = true := by
  decide +kernel
theorem c47tr_closed : every (GhostNGram.checkLocal c47M c47S 2) c47tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197582) c47trl c47trr (by decide +kernel) c47trl_closed c47trr_closed
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 2) c47t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c47tl c47tr (by decide +kernel) c47tl_closed c47tr_closed
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 1163519227
noncomputable def c48tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f030cccf33300c00030003000c0c
noncomputable def c48tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c80f2c3cb03d30c7c3100f4032
noncomputable def c48tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c48tll c48tlr
noncomputable def c48trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccec0380cec33bff20fcb3f23fc800e
noncomputable def c48trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cffce0f3b3ce3f380f3
noncomputable def c48tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c48trl c48trr
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c48t⟩
theorem c48tll_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tll.values = true := by
  decide +kernel
theorem c48tlr_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tlr.values = true := by
  decide +kernel
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c48tll c48tlr (by decide +kernel) c48tll_closed c48tlr_closed
theorem c48trl_closed : every (GhostNGram.checkLocal c48M c48S 1) c48trl.values = true := by
  decide +kernel
theorem c48trr_closed : every (GhostNGram.checkLocal c48M c48S 1) c48trr.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c48trl c48trr (by decide +kernel) c48trl_closed c48trr_closed
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 1227519227
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc00e00c80f2033803130c4c000003000303003d
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 3854631227
noncomputable def c50t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce003c00d00c80f2303003100030003000c31
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c50t⟩
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  decide +kernel
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 3854695227
noncomputable def c51tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c00c70c03300c0ccc00f00000300030000c0
noncomputable def c51tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c0f2033800f0cf40320cc4f3100f4332
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c51t⟩
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tl.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tr.values = true := by
  decide +kernel
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 3854703227
noncomputable def c52tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc330f0ccfc033300c3c03030ccf0030300030030c000000030000f0000300c
noncomputable def c52tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf7003d303c400f1c03c7c0f13c0c43031cc0c4c031000c70031f00c7f031
noncomputable def c52tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c52tll c52tlr
noncomputable def c52trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0fc833f2c0fcbf0f200fc8c3f2cc3cbc0f20c3cb00f2c00c800f2303c8f0f2
noncomputable def c52trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3003fc00f0003cf0cefc33b000f0c338c0cef033800ce3cfcbf3f2c033b30ce
noncomputable def c52tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c52trl c52trr
noncomputable def c52t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c52tl c52tr
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c52t⟩
theorem c52tll_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tll.values = true := by
  decide +kernel
theorem c52tlr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tlr.values = true := by
  decide +kernel
theorem c52tl_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c52tll c52tlr (by decide +kernel) c52tll_closed c52tlr_closed
theorem c52trl_closed : every (GhostNGram.checkLocal c52M c52S 2) c52trl.values = true := by
  decide +kernel
theorem c52trr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52trr.values = true := by
  decide +kernel
theorem c52tr_closed : every (GhostNGram.checkLocal c52M c52S 2) c52tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c52trl c52trr (by decide +kernel) c52trl_closed c52trr_closed
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 2) c52t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c52tl c52tr (by decide +kernel) c52tl_closed c52tr_closed
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 5518567227
noncomputable def c53t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c80ce000c03100030003030c31
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c53t⟩
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  decide +kernel
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 6158567227
noncomputable def c54tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc73c03030f0c03030c00003000cc003c0
noncomputable def c54tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c0f30fcc00f03380330cc4f3103c8333
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c54t⟩
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tl.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tr.values = true := by
  decide +kernel
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 7694567227
noncomputable def c55t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0f2033803100030003030c31
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c55t⟩
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  decide +kernel
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 10254631227
noncomputable def c56t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce003c00d00c80f2303003100030003000c31
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c56t⟩
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  decide +kernel
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 11918567227
noncomputable def c57t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c80ce000c03100030003030c31
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c57t⟩
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  decide +kernel
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 11982567227
noncomputable def c58t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c80ce000c03100030003030c31
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c58t⟩
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  decide +kernel
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 12558567227
noncomputable def c59t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c033003c0f20cc4f3103380313030f0c0300000c003300c300c31
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c59t⟩
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  decide +kernel
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 14094631227
noncomputable def c60t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce00fc00d00c80f2303003100030003000c31
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c60t⟩
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  decide +kernel
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 16654639227
noncomputable def c61t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce00fcc0d30c80f230300310003000f000c31
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c61t⟩
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  decide +kernel
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 16654695227
noncomputable def c62t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce00fcc3230c4c3d03c8c0c0333c0000030000030031
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c62t⟩
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  decide +kernel
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 16654703227
noncomputable def c63tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0c700310c0c7f3ccccf30f3cc000c7c0cccc030c0ccc0030000030000f0000c03033cc
noncomputable def c63tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33032f03f43032c03f7303d003f4c0fdfcfc733f13cfc7c3f1c0fc4c3f10cfc4303d
noncomputable def c63tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c63tll c63tlr
noncomputable def c63trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc338c0cef033800ce3ffcbfff2c03383ff233fcbcff203fcb00f2303cbc0f2c3fcb3ff2
noncomputable def c63trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3ffc0ffcc3ff300fc003fc00fc03ff3ff383fcecff38cfce03f3b0fcef3f3bffce
noncomputable def c63tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c63trl c63trr
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c63t⟩
theorem c63tll_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tll.values = true := by
  decide +kernel
theorem c63tlr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tlr.values = true := by
  decide +kernel
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c63tll c63tlr (by decide +kernel) c63tll_closed c63tlr_closed
theorem c63trl_closed : every (GhostNGram.checkLocal c63M c63S 2) c63trl.values = true := by
  decide +kernel
theorem c63trr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63trr.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c63trl c63trr (by decide +kernel) c63trl_closed c63trr_closed
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 2) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 20494567227
noncomputable def c64t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f033803f3cc4c310cc40f23c330c0303330000030000300031
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c64t⟩
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  decide +kernel
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 24718567227
noncomputable def c65t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030c03f03c8c313cc40ce3c330c030303000003000cc00031
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c65t⟩
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  decide +kernel
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 24782567227
noncomputable def c66t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030c03f03c83313cc40ce00c4c0c3c333000003000c300c31
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c66t⟩
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  decide +kernel
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 25358567227
noncomputable def c67tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c333c030330c00003000cc003c0
noncomputable def c67tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0f300fc0f230c43313cc40ce
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c67t⟩
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tl.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tr.values = true := by
  decide +kernel
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 25422567227
noncomputable def c68tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2d86800872c3b9a88d5cb0ee6800872c75b0000108316c00004206b9a0021cb0003d635714735c00010800038002714000000004000770000408000e88d5c530d70000420
noncomputable def c68tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1aeb5635c44b62d58d7112d8b2235c443bac88d7111aeb2235c443bad58d7110eeb0008c446bac0023111ae6d63572cb61a88d5cb0ee6d63572cb61b58d5cb2d8b0008c44
noncomputable def c68tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1848616638252) c68tlll c68tllr
noncomputable def c68tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5635281000e00216e4000000228175b11ac6d5316c46b1b54000088d4a0407746b1b54735d1ac6d51d6c0111b54735c0446d530d70111b54c5b00446d530d746b1b54
noncomputable def c68tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3bac0021785aeb00085e13b9b58d56e5ae6d6355b9b61b58d56e5ae6a2355b9b61a88d56e4003a2355b96b9a00216e6d8680085b93b9a88d56e4003d6355b9
noncomputable def c68tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023947081145) c68tlrl c68tlrr
noncomputable def c68tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31944940372) c68tll c68tlr
noncomputable def c68trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1cd7010b936c35c042e4d800046ab91e00011a94e08000010b91e01dc042e4d9aeb56355e1b62d58d5786d8b22355e13bac88d5785aeb22355e13bad58d57840000045382
noncomputable def c68trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7746ab6da735d1aadb69d6c010b6da735c042db6b0d7010b6dac5b0042db69d6c46ab936c5b11aae4d9cd746ab936c5b0042e4d807746ab936c35d1aae4d8077010b6da
noncomputable def c68trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2021856950582) c68trll c68trlr
noncomputable def c68trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xee956358af6ba558d62bed8922358af3ba488d62bdae922358af002558d62bdae900088afb62400222bc00900088af75b11aadb6b16c46ab6da3ba400222bc00922358af
noncomputable def c68trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x75b11ac6b2f16c46b1acb01dd1ac6b2dcd746b1acbc35d1ac6b2dd6c0111acbc5b00446b2dcd70111acb00000446b2c0770111acbc35c0446b2c00046b1acb
noncomputable def c68trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3129242507439) c68trrl c68trrr
noncomputable def c68tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3356322608858) c68trl c68trr
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3129689015777) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x158d511ac6b1022200200010000), (unpackWindows 13 3 5 0x62d875b16c59aeb1dd6c35ce6b80775b0d6b9a77340038000), c68t⟩
theorem c68tlll_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tlll.values = true := by
  decide +kernel
theorem c68tllr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tllr.values = true := by
  decide +kernel
theorem c68tll_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1848616638252) c68tlll c68tllr (by decide +kernel) c68tlll_closed c68tllr_closed
theorem c68tlrl_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tlrl.values = true := by
  decide +kernel
theorem c68tlrr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tlrr.values = true := by
  decide +kernel
theorem c68tlr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023947081145) c68tlrl c68tlrr (by decide +kernel) c68tlrl_closed c68tlrr_closed
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31944940372) c68tll c68tlr (by decide +kernel) c68tll_closed c68tlr_closed
theorem c68trll_closed : every (GhostNGram.checkLocal c68M c68S 2) c68trll.values = true := by
  decide +kernel
theorem c68trlr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68trlr.values = true := by
  decide +kernel
theorem c68trl_closed : every (GhostNGram.checkLocal c68M c68S 2) c68trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2021856950582) c68trll c68trlr (by decide +kernel) c68trll_closed c68trlr_closed
theorem c68trrl_closed : every (GhostNGram.checkLocal c68M c68S 2) c68trrl.values = true := by
  decide +kernel
theorem c68trrr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68trrr.values = true := by
  decide +kernel
theorem c68trr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3129242507439) c68trrl c68trrr (by decide +kernel) c68trrl_closed c68trrr_closed
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3356322608858) c68trl c68trr (by decide +kernel) c68trl_closed c68trr_closed
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 2) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3129689015777) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 20967227
noncomputable def c69t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c80ce00c4c313cc70c030303000003000cc00f0c
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c69t⟩
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  decide +kernel
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 24167227
noncomputable def c70t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c80ce30c43313cc4c0c3c333000003000c300031
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c70t⟩
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  decide +kernel
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 155399227
noncomputable def c71t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030c0f20c34332033803130c4cc00003000303000d
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c71t⟩
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  decide +kernel
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 603399227
noncomputable def c72tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4c0c3c330c00003000cc00cc0
noncomputable def c72tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c0030c0c0f23cc430d0cc80ce
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c72t⟩
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tl.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tr.values = true := by
  decide +kernel
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 795399227
noncomputable def c73tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300d00c343031cc0c4300d3c300300c00000c0000c3000031
noncomputable def c73tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303ccc0ce300cc00f3cccc800f2ccc3403320ccc800ce
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c73t⟩
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tl.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tr.values = true := by
  decide +kernel
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 2) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 1243399227
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc0f20c343320338c0c00c4cc000030003f00c31
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 91439227
noncomputable def c75t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0f2033830d30c4f310cc8f0c3300c0ccc00000c000300c300031
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c75t⟩
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  decide +kernel
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 155439227
noncomputable def c76t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0f2033830d0cc4f310cc80313030f0cc300000c0033003300c31
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c76t⟩
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  decide +kernel
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 219439227
noncomputable def c77tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cc300cc0303330000030003000f00
noncomputable def c77tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cc80f2033830d30c4f310034032
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c77t⟩
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tl.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tr.values = true := by
  decide +kernel
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 411439227
noncomputable def c78t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303c80ce0c34c313cc43323c30cc030333000003000c300031
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c78t⟩
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  decide +kernel
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 475439227
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303c80ce0c34c313cc43323c30cc030333000003000c300031
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 539439227
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cc300cc0303330000030003000f00
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cc80f2033830d30c4f310034032
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 603439227
noncomputable def c81t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303c80ce0c34c313cc43323c30cc030333000003000c300031
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c81t⟩
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  decide +kernel
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 731439227
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cc300cc0303330000030003000f00
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0f2033830d30c4f310034332
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 795439227
noncomputable def c83t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3303c80ce0c34c313cc43323c30cc030333000003000c300031
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c83t⟩
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  decide +kernel
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 1051439227
noncomputable def c84tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30cc030300c00003000cc030c0
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0f2033830d30c43313cc4332
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c84t⟩
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tl.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 1115439227
noncomputable def c85tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30033003cc00c0c03c000000030000300030c00
noncomputable def c85tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cc330303c0c3f030300c0cc0030c030030f00c
noncomputable def c85tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246528) c85tll c85tlr
noncomputable def c85trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30d3f0c400f103034cc31300c430313c0c43c31
noncomputable def c85trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc330033830ce000cc03f200cc800f20c3c8030e
noncomputable def c85tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c85trl c85trr
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0x3c3300), c85t⟩
theorem c85tll_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tll.values = true := by
  decide +kernel
theorem c85tlr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tlr.values = true := by
  decide +kernel
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246528) c85tll c85tlr (by decide +kernel) c85tll_closed c85tlr_closed
theorem c85trl_closed : every (GhostNGram.checkLocal c85M c85S 2) c85trl.values = true := by
  decide +kernel
theorem c85trr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85trr.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c85trl c85trr (by decide +kernel) c85trl_closed c85trr_closed
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 2) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 1179439227
noncomputable def c86t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3303c80ce0c34c313cc43323c30cc030333000003000c300031
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c86t⟩
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  decide +kernel
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 1243439227
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0ccf00fc030330c00003000cc00cc0
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3033803303cc33230c4f310c340f2
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 1) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 155479227
noncomputable def c88tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc033003c03c0000030003000300
noncomputable def c88tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c33c0ccc3300cc300cc0f300c0c
noncomputable def c88tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 192) c88tlll c88tllr
noncomputable def c88tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccf7c3d0cf703dc3c403d30f4f310cc733130c7ccc00c7031f0c7f31
noncomputable def c88tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c88tll c88tlr
noncomputable def c88trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x38ff2ffc8cf203cb0f2f3c8f320ccb33230cbf3d00cb032f0cbf32
noncomputable def c88trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30ff03330fc03f338c033c0f0cefc380cecc38c0ef03830e3c38cce
noncomputable def c88tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c88trl c88trr
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c88t⟩
theorem c88tlll_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tlll.values = true := by
  decide +kernel
theorem c88tllr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tllr.values = true := by
  decide +kernel
theorem c88tll_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 192) c88tlll c88tllr (by decide +kernel) c88tlll_closed c88tllr_closed
theorem c88tlr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tlr.values = true := by
  decide +kernel
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c88tll c88tlr (by decide +kernel) c88tll_closed c88tlr_closed
theorem c88trl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88trl.values = true := by
  decide +kernel
theorem c88trr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88trr.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c88trl c88trr (by decide +kernel) c88trl_closed c88trr_closed
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 795479227
noncomputable def c89tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2281000fbdf3120003810dc585c560000a04003f25cc48000000004000770000408000e0009c50003cb7cc48
noncomputable def c89tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x557bdef7c4155f25bdf105572def7c400380086b900012e62a740006f98a9d055600222d41559792df1
noncomputable def c89tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 35359389) c89tll c89tlr
noncomputable def c89trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaef7be2e002a5e4b8b800af25be2e002b2def8b8000010db1e00012e48e080006f92382000086d8e0aab88005e2e
noncomputable def c89trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2bbdf178c00af25c5e3002b2df178eab880005a30001c9725580004b7c9560001bdf255800a810d5e3
noncomputable def c89tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91671480646) c89trl c89trr
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283522) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x6f7c96f9c97005e6f7b96f7c96cbc9010d001000140010000), (unpackWindows 5 3 5 0x15aae20aac0038000), c89t⟩
theorem c89tll_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tll.values = true := by
  decide +kernel
theorem c89tlr_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tlr.values = true := by
  decide +kernel
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 35359389) c89tll c89tlr (by decide +kernel) c89tll_closed c89tlr_closed
theorem c89trl_closed : every (GhostNGram.checkLocal c89M c89S 2) c89trl.values = true := by
  decide +kernel
theorem c89trr_closed : every (GhostNGram.checkLocal c89M c89S 2) c89trr.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91671480646) c89trl c89trr (by decide +kernel) c89trl_closed c89trr_closed
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 2) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283522) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 91519227
noncomputable def c90tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30cc00030c0ccc000c000030000c030c0
noncomputable def c90tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30cc80f20338f3100c4c310cc433d
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c90t⟩
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tl.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 1) c90tr.values = true := by
  decide +kernel
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 155519227
noncomputable def c91t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c0f2033833d3cc403d0cc80313030f0cc300000c0033003300c31
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c91t⟩
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  decide +kernel
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 219519227
noncomputable def c92tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4cc03030f0ccc00f00000300030030c0
noncomputable def c92tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c00e0c380ce00c83323cc403d0cf40f2
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c92t⟩
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tl.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tr.values = true := by
  decide +kernel
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 411519227
noncomputable def c93t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c0f2033833d30c4f310cc8f0c3300c0ccc00000c000300c300031
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c93t⟩
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  decide +kernel
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 475519227
noncomputable def c94t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c0f2033833d0cc4f310cc80313030f0cc300000c0033003300c31
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c94t⟩
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  decide +kernel
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 539519227
noncomputable def c95t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc303c80ce0cf4c313cc43323c30cc030333000003000c300031
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c95t⟩
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  decide +kernel
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 603519227
noncomputable def c96tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4c0c3c330c00003000cc00cc0
noncomputable def c96tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c0030c0c0f23cc433d0cc80ce
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c96t⟩
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tl.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tr.values = true := by
  decide +kernel
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 731519227
noncomputable def c97t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf303c80ce0cf4c313cc43323c30cc030333000003000c300031
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c97t⟩
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  decide +kernel
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 859519227
noncomputable def c98tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130c4cc03030f0ccc00f00000300030030c0
noncomputable def c98tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc0e3c380ce0cc80f200f433d00c800e
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c98t⟩
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tl.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tr.values = true := by
  decide +kernel
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 1051519227
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0c0f033c03f030c00003000cc00cc0
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30cc80f20338f3100c4c310cc433d
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 1179519227
noncomputable def c100tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0300c0c0c00c300f0c030c0033000c000000030000f0003cc00
noncomputable def c100tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c30f30c330303c0c3f030c00c0c033ccc00c3030cc00f300f00c
noncomputable def c100tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245952) c100tll c100tlr
noncomputable def c100trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f4033d3f0c4c3313ccc4f031330c4c0310f33000310c0c43c31
noncomputable def c100trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3033cc00ce0c3383cce0f3c803f200cc800f20c3c8030e
noncomputable def c100tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c100trl c100trr
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0x3c3300), c100t⟩
theorem c100tll_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tll.values = true := by
  decide +kernel
theorem c100tlr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tlr.values = true := by
  decide +kernel
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245952) c100tll c100tlr (by decide +kernel) c100tll_closed c100tlr_closed
theorem c100trl_closed : every (GhostNGram.checkLocal c100M c100S 2) c100trl.values = true := by
  decide +kernel
theorem c100trr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100trr.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c100trl c100trr (by decide +kernel) c100trl_closed c100trr_closed
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 2) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 1243519227
noncomputable def c101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0ccf00fc030330c00003000cc00cc0
noncomputable def c101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0ce03cc33230c4f310cf40f2
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c101t⟩
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tl.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tr.values = true := by
  decide +kernel
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 94567227
noncomputable def c102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3383033cc4c310cc40f23c330c0303330000030000300031
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c102t⟩
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  decide +kernel
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 3998567227
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c80f2c3c80f130c7c31c3c40313333ccc3030000c00300cf033031
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3f30f3c3ff03cc0cf030c3fccec338cceffc83f2cfc8ff20338303
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 7838567227
noncomputable def c104tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf030f00c33030c00c30c03c3000c033cc00c3000cc00f00000000c0000c000030030300
noncomputable def c104tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3c30ce00c0c03f2003c830f200338fc31330c43c310c0c430cc000c4c0313c0c400f1
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64524) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0x3c3300), c104t⟩
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tl.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tr.values = true := by
  decide +kernel
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 2) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64524) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 9118567227
noncomputable def c105tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f030cc0c0f030300cf0c00c00c3c033030033003cc00f00000000c0000c000c3000c300
noncomputable def c105tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3c30ce00c0c03f2003c830f200338fc31330c43c313c0c40031300c43031030c400f1
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0x3c3300), c105t⟩
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tl.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tr.values = true := by
  decide +kernel
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 2) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 16798567227
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c80f2c3c80f130c7c31c3c40313333ccc3030000c00300cf033031
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cfff03cc0cf030cffccec338cceffc83f2cfc8ff20338303
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 20638567227
noncomputable def c107tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33303c0c0033030cc0f000300c000003000030000c0c0
noncomputable def c107tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x313cc3030cc0f330c30c30030300c3c030330c
noncomputable def c107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249024) c107tll c107tlr
noncomputable def c107trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf23ccc400f1033c4c3310c0c4f03100cc43331
noncomputable def c107trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f033383cce00c0c00ce033c83cf200fc830ce
noncomputable def c107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c107trl c107trr
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c107t⟩
theorem c107tll_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tll.values = true := by
  decide +kernel
theorem c107tlr_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tlr.values = true := by
  decide +kernel
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249024) c107tll c107tlr (by decide +kernel) c107tll_closed c107tlr_closed
theorem c107trl_closed : every (GhostNGram.checkLocal c107M c107S 2) c107trl.values = true := by
  decide +kernel
theorem c107trr_closed : every (GhostNGram.checkLocal c107M c107S 2) c107trr.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c107trl c107trr (by decide +kernel) c107trl_closed c107trr_closed
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 2) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 21918567227
noncomputable def c108tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc430cc0f330c30c0c030f00c3cc33ccc0f03030cc0f00000000c0000c000c0300c00c
noncomputable def c108tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0f3380303003383cf200fc830ce003c800f1033c4c3310c0c4f0313ccc430f2
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c108t⟩
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tl.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tr.values = true := by
  decide +kernel
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 2) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 222567227
noncomputable def c109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0f2033803100030003030c31
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c109t⟩
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  decide +kernel
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 2846567227
noncomputable def c110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0ce0c0c0c300c4c31000300030300f2
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c110t⟩
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  decide +kernel
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 7966567227
noncomputable def c111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0ce0c0c0c300c4c31000300030300f2
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c111t⟩
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  decide +kernel
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 9246567227
noncomputable def c112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0ce0c0c0c300c4c31000300030300f2
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c112t⟩
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  decide +kernel
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 15646567227
noncomputable def c113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0ce0c0c0c300c4c31000300030300f2
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c113t⟩
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  decide +kernel
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part076
