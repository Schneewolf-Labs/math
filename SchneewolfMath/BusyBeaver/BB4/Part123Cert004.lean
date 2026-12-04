import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part123
noncomputable def c397M : Machine 4 := unpackMachine4 4347889217
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303340ccd03304c00d003343330cccc33030000c0303000cc000c1
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f330fcc00c300fcc03cccf2000f8c0f2300c800f2033c8033e
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 2) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 4603905217
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3cb3cf2303cbc0f2033cb30cd300c800c1000c0f0300c33400f2
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30ffcc3c300fcc03c330f30cfbc33eff3c8003e00cfb3033
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 2) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 4603913217
noncomputable def c399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fcc3cc33c3c803e303cccdc0c80c100c3c30c3040f2
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c399t⟩
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  decide +kernel
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 4603945217
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf8ff2ffc83f233cbcf2cfc80f2f3f7032c304030f0c00c133f70f2
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03cc33303cccf3ff83fecff8cfef0fb0fef3fbffe
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 4603977217
noncomputable def c401tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdcf04fc1ff070c100c3c3003043c1
noncomputable def c401tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c80f2c3cbffd0ff73fd3ff7032
noncomputable def c401tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c401tll c401tlr
noncomputable def c401trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fb03e03fbff20fcb3f23fc803e
noncomputable def c401trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0fcff8c33303cccf
noncomputable def c401tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c401trl c401trr
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c401t⟩
theorem c401tll_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tll.values = true := by
  decide +kernel
theorem c401tlr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tlr.values = true := by
  decide +kernel
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c401tll c401tlr (by decide +kernel) c401tll_closed c401tlr_closed
theorem c401trl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401trl.values = true := by
  decide +kernel
theorem c401trr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401trr.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c401trl c401trr (by decide +kernel) c401trl_closed c401trr_closed
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 4603985217
noncomputable def c402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc8ff2f3cb0f233c83f2c0c8cfdf3f40c100c3c30c3040f2
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333cc0ff03fccffffb3fe3ffb0fe00fb03e0ff8c33
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c402t⟩
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tl.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 4603993217
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc8ff2f3cb0f233c83f2c0c8cfdf3f40c100c3c30c3040f2
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3cc33303c0fe00fb03ec3fbc0f
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 4923841357
noncomputable def c404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc0fc3cb03203c803e03073013c070cc00c00cc0c070c1
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c404t⟩
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  decide +kernel
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 4923841397
noncomputable def c405tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1fba261d834a37000260730dc000981c002498760d00fa000981c0000000060000076091800001d8746024dc000981c
noncomputable def c405tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7f61d86ca371d8760d30dc761d834000098760f1fba761d834a37098760d30dc261d8340025d8760d24dc761d834
noncomputable def c405tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2532996929588) c405tlll c405tllr
noncomputable def c405tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2761d58e00080001638002760958e0008987563a8dc00003820001048c80400043a320103e80000e0b0dc0000382
noncomputable def c405tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1fba261d6c2a3700025b0b0dc00096c200249875b09fba00096c2000104ade4800043ab79203e90ec2e9a4dc00096c2
noncomputable def c405tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 46994) c405tlrl c405tlrr
noncomputable def c405tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c405tll c405tlr
noncomputable def c405trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7f617dd2a371d875b0b0dc761d6c2001e985f749fba761d6c2a3709875b0b0dc261d6c20025d875b0a4dc761d6c2
noncomputable def c405trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7a61da2f6e1a000309c0078000a2f001fd8268bc00043b048303e90ec2fd9f4380004836e0e000120f7468000c27
noncomputable def c405trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67110112246) c405trll c405trlr
noncomputable def c405trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b868130ee303f70ec297c1268130ee3dd1a04c3b8c0fdc3b0ed300010ec24fc00043b0ecb001e04c3b4c0fd8130a5f
noncomputable def c405trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6e1b0ec31dc126c3b0c77dd1b0ec31df7468130c77dd1b0ec3b8db86c3b0ee3049a04c31ddb868130c77
noncomputable def c405trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79125221091) c405trrl c405trrr
noncomputable def c405tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2137119279) c405trl c405trr
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2532996929218) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1d87530ec3b00261d8240048000), (unpackWindows 12 3 5 0x3f786e28dc49b87ee807d0009000f6e1bba341268000), c405t⟩
theorem c405tlll_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tlll.values = true := by
  decide +kernel
theorem c405tllr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tllr.values = true := by
  decide +kernel
theorem c405tll_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2532996929588) c405tlll c405tllr (by decide +kernel) c405tlll_closed c405tllr_closed
theorem c405tlrl_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tlrl.values = true := by
  decide +kernel
theorem c405tlrr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tlrr.values = true := by
  decide +kernel
theorem c405tlr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 46994) c405tlrl c405tlrr (by decide +kernel) c405tlrl_closed c405tlrr_closed
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c405tll c405tlr (by decide +kernel) c405tll_closed c405tlr_closed
theorem c405trll_closed : every (GhostNGram.checkLocal c405M c405S 2) c405trll.values = true := by
  decide +kernel
theorem c405trlr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405trlr.values = true := by
  decide +kernel
theorem c405trl_closed : every (GhostNGram.checkLocal c405M c405S 2) c405trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67110112246) c405trll c405trlr (by decide +kernel) c405trll_closed c405trlr_closed
theorem c405trrl_closed : every (GhostNGram.checkLocal c405M c405S 2) c405trrl.values = true := by
  decide +kernel
theorem c405trrr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405trrr.values = true := by
  decide +kernel
theorem c405trr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79125221091) c405trrl c405trrr (by decide +kernel) c405trrl_closed c405trrr_closed
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2137119279) c405trl c405trr (by decide +kernel) c405trl_closed c405trr_closed
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 2) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2532996929218) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 4923841557
noncomputable def c406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f233cb0323f07fc103cb0c10f070fc00c00fc03073c1
noncomputable def c406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0fc3f8c33f03c03ec0f8ff20fcb3f2ffc80fe
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c406t⟩
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tl.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tr.values = true := by
  decide +kernel
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 4923841597
noncomputable def c407tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300cbc032ffff000c103f040ffc0fff0c0fc000c00ff0f03f0fffc
noncomputable def c407tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ef00f83ff23ffcbfff23cfcbf3f23c3cbf0f20cfc80ff2
noncomputable def c407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c407tll c407tlr
noncomputable def c407trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f3fcfcfcffecc0cc33f3f0ff80ffef03f803fe30ff8cffe
noncomputable def c407trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcffff3ff3cf03f3c3fcffc33c33cf0c03ff00f3c33cf3cf
noncomputable def c407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c407trl c407trr
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c407t⟩
theorem c407tll_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tll.values = true := by
  decide +kernel
theorem c407tlr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tlr.values = true := by
  decide +kernel
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c407tll c407tlr (by decide +kernel) c407tll_closed c407tlr_closed
theorem c407trl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407trl.values = true := by
  decide +kernel
theorem c407trr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407trr.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c407trl c407trr (by decide +kernel) c407trl_closed c407trr_closed
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 2) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 4987889217
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c8c0cd03334cccdcccc000c1000c003300ccc00cc1
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc3c300fcc03c330f000f8033e303c80cf2333cb3033
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 2) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 5563889217
noncomputable def c409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0fcc0c33ec00f0c303c80c1033433000c0c303cc003e
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c409t⟩
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  decide +kernel
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 5563897217
noncomputable def c410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03c803ec00c0c100c0c300c040cd
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c410t⟩
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  decide +kernel
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 5563913217
noncomputable def c411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0fcc0f0030c0f0c300f80cd03c8f3000c0c30030433e
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c411t⟩
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  decide +kernel
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 5563969217
noncomputable def c412tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ca6c6f1bc86c9b1bc6f200068006bc8729c0052ea1b270014ba8001b1bc6f21b2746f1ba8729d4bc6ea000046f1180000000006000001af1180729d1bc6ea1b2752f1ba8
noncomputable def c412tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x14d95e378b5936578de2d64e55e378b5000178de2d54e55e378b5036578de2d400000032010001788c805ca68014bc8729b4bc6f21b26d2f1bc86c9a0052f2000000d78b5
noncomputable def c412tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1831803848) c412tlll c412tllr
noncomputable def c412tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xd90297c3953640a5f0e54e50297c39536578df0e64d95e37c3993940a5f0e54e55e37c39939578df0e54d902978b593940a5e2d40d902978b593640a5e2d40d95e37c39
noncomputable def c412tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b2c52f14de72b00051379b2c46f14de6cb06bc5379cac46f14de72b14bc53780000009692000178a5a4800246f148e000800012380021af148e00094bc5239cac1af14de
noncomputable def c412tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2532154375225) c412tlrl c412tlrr
noncomputable def c412tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1435863972021) c412tll c412tlr
noncomputable def c412trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x14e50000a1b9394000286e4d902896e203640a25b894d902896e203640000c0e4d95e296e253940a25b880d95e296e2539578a5b8a4e55e296e2536578a5b8a4e502896e2
noncomputable def c412trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x14e500d77479394035dd1dca68014927729b4bc649db26d2f19276c9a005249dca6c6f19276c9b1bc649db269af1927001a6bc649dca69af1927001b1bc649c006d2f1927
noncomputable def c412trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1744832807) c412trll c412trlr
noncomputable def c412trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x24d902977475394000294c0d9029774753940a5dd1e4e5029774753640a5dd1c0d95e37747536578ddd1d4e55e377475364035dd1e4d900d7747939578ddd1e4d95e37747
noncomputable def c412trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x729c005157db27001455f6c9d1bc557dca752f155f6c9d4bc557dca71af155f6c9c6bc557dca7000655f5364000294e4d90000a536c9c001957dca746f155f
noncomputable def c412trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2535372884563) c412trrl c412trrr
noncomputable def c412tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58251376455) c412trl c412trr
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1867237115102) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x297bc6e035c00a52f18de26bc40030000), (unpackWindows 11 3 5 0x126c94d901b26c9ce539b26b94d001b27294e50000), c412t⟩
theorem c412tlll_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tlll.values = true := by
  decide +kernel
theorem c412tllr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tllr.values = true := by
  decide +kernel
theorem c412tll_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1831803848) c412tlll c412tllr (by decide +kernel) c412tlll_closed c412tllr_closed
theorem c412tlrl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tlrl.values = true := by
  decide +kernel
theorem c412tlrr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tlrr.values = true := by
  decide +kernel
theorem c412tlr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2532154375225) c412tlrl c412tlrr (by decide +kernel) c412tlrl_closed c412tlrr_closed
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1435863972021) c412tll c412tlr (by decide +kernel) c412tll_closed c412tlr_closed
theorem c412trll_closed : every (GhostNGram.checkLocal c412M c412S 2) c412trll.values = true := by
  decide +kernel
theorem c412trlr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412trlr.values = true := by
  decide +kernel
theorem c412trl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1744832807) c412trll c412trlr (by decide +kernel) c412trll_closed c412trlr_closed
theorem c412trrl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412trrl.values = true := by
  decide +kernel
theorem c412trrr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412trrr.values = true := by
  decide +kernel
theorem c412trr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2535372884563) c412trrl c412trrr (by decide +kernel) c412trrl_closed c412trrr_closed
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58251376455) c412trl c412trr (by decide +kernel) c412trl_closed c412trr_closed
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 2) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1867237115102) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 5563993217
noncomputable def c413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3f3c3303f0c3c00f3030f0c03e03f40f23cc003030c0330030433e
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c413t⟩
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  decide +kernel
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 5627889217
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333400cd303340cc1ccc0400c1300373001cccc0300100cc000300c0c330300ccc03301
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330fcc03c330f3330f30033030c300f00cf8ccf2000f8c0f2300c800f2033c8c003
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 2) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 5627969217
noncomputable def c415tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3e80063505efa0018d41000069b66f400036632017d2069b74a69050018d4183e8034dba00fa00d36e87be8034dba290500d36e8000000006000004db3180001e034dba00000003201
noncomputable def c415tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd9a5e480fd0000b9a000936cd239f4d00069dd00080001238000000979282b4001a7760f79a6dd51a41e69b75440f79a6dd51001e001b5440079a6dd517bde69b75440fd00069dd
noncomputable def c415tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2266132221249) c415tll c415tlr
noncomputable def c415trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x56ae0000c0dfab80003037d2069a5faa0f79a697eaa41e69a5fa80fa000030303de69a5fa9f4d0000be2001e69a5faa90d00d34b67bf4034d2da0fd00d34b682b40002f89ef79a697ea
noncomputable def c415trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x20fa000684f03e869b613e905000684f001f36ce89df4800d35377be8001a13def780d3a2783de034e89c0078000a2782a0000306df480000c1b03de034e89e90780d3a27
noncomputable def c415tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2863535227651) c415trl c415trr
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67915035830) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x4db301a669b40030000), (unpackWindows 14 3 5 0x1f4d01fa82b507d1efa01f47d21483e0f7bdef03de003e9050000), c415t⟩
theorem c415tll_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tll.values = true := by
  decide +kernel
theorem c415tlr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tlr.values = true := by
  decide +kernel
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2266132221249) c415tll c415tlr (by decide +kernel) c415tll_closed c415tlr_closed
theorem c415trl_closed : every (GhostNGram.checkLocal c415M c415S 2) c415trl.values = true := by
  decide +kernel
theorem c415trr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415trr.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2863535227651) c415trl c415trr (by decide +kernel) c415trl_closed c415trr_closed
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 2) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67915035830) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 5883897217
noncomputable def c416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0ccc0fc3cb0cd03c803ec304f01030430100c0c30cc040cd
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c416t⟩
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  decide +kernel
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 5883945217
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc80f2c3c83f2c3040fd00c0c3003070fd
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33f00f303cccfc3f803300f8c3e03fb033
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 5883969217
noncomputable def c418tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x6c6f1bc8729b1bc6f21ca70075ba8729d5bc6ea1b2756f1ba86c9c01d6ea000056f1180729d1bc6ea1b23800018000000000601ca3800018000011bc4601b2746f1ba8
noncomputable def c418tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x364000ea754d90003a9d0001788c8054e50003a9d9394000ea75ca68075bc86c9a01d6f21b26d6f1bc8001b5bc6f21ca6d6f1bc8001a01d6f200000003201
noncomputable def c418tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1865835027400) c418tlll c418tllr
noncomputable def c418tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x53643ade2d64d90eb78b553943ade2d64e50eb78b503643ade2d54d95e378b5936578de2d64e55e378b5000178de2d54e55e378b5036578de2d40000eb78b5
noncomputable def c418tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x91bc523800256f148e53643adf0e64d90eb7c39000800012394e50eb7c3993943adf0e54d95e37c39939578df0e40d95e37c39936578df0e40d90eb7c39
noncomputable def c418tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1435960048697) c418tlrl c418tlrr
noncomputable def c418tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2532151671453) c418tll c418tlr
noncomputable def c418trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x536578a5b8a4d95e296e2539578a5b8a4e55e296e2036578a5b89b2c56f14de72b001d5379b2c46f14de000178a5a49cac46f14de72b15bc5379b2c00754de
noncomputable def c418trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1b1bc649dca6c6f1927729c000143db27000050f001a000249d4e5000038393940000e0d4d90ea96e293943aa5b880d90ea96e293643aa5b880d90000383
noncomputable def c418trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1435876628194) c418trll c418trlr
noncomputable def c418trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x53943addd1e4e50eb7747036578ddd1d4d95e37747936578ddd1db268075927539578ddd1db26d6f1927001b5bc649dca6d6f1927729a01d649e4e55e37747
noncomputable def c418trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x729c01d557db27007555f6c9d1bc557dca756f155f6c9d5bc557d4d900037579364000dd5d4e5000375753643addd1e4d90eb77479394000dd5dca746f155f
noncomputable def c418trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58265925447) c418trrl c418trrr
noncomputable def c418tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1865835026727) c418trl c418trr
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 38546) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3adef1b8075ade31bc40018000), (unpackWindows 11 3 5 0x126c94d901b26c9ce539b26b94d001b27294e50000), c418t⟩
theorem c418tlll_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tlll.values = true := by
  decide +kernel
theorem c418tllr_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tllr.values = true := by
  decide +kernel
theorem c418tll_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1865835027400) c418tlll c418tllr (by decide +kernel) c418tlll_closed c418tllr_closed
theorem c418tlrl_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tlrl.values = true := by
  decide +kernel
theorem c418tlrr_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tlrr.values = true := by
  decide +kernel
theorem c418tlr_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1435960048697) c418tlrl c418tlrr (by decide +kernel) c418tlrl_closed c418tlrr_closed
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2532151671453) c418tll c418tlr (by decide +kernel) c418tll_closed c418tlr_closed
theorem c418trll_closed : every (GhostNGram.checkLocal c418M c418S 2) c418trll.values = true := by
  decide +kernel
theorem c418trlr_closed : every (GhostNGram.checkLocal c418M c418S 2) c418trlr.values = true := by
  decide +kernel
theorem c418trl_closed : every (GhostNGram.checkLocal c418M c418S 2) c418trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1435876628194) c418trll c418trlr (by decide +kernel) c418trll_closed c418trlr_closed
theorem c418trrl_closed : every (GhostNGram.checkLocal c418M c418S 2) c418trrl.values = true := by
  decide +kernel
theorem c418trrr_closed : every (GhostNGram.checkLocal c418M c418S 2) c418trrr.values = true := by
  decide +kernel
theorem c418trr_closed : every (GhostNGram.checkLocal c418M c418S 2) c418trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58265925447) c418trrl c418trrr (by decide +kernel) c418trrl_closed c418trrr_closed
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1865835026727) c418trl c418trr (by decide +kernel) c418trl_closed c418trr_closed
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 2) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 38546) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 5883977217
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2ff040fdc3f43c1cf040c100c0c30c304fc1
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfc0cf00f303c0fec3fbff2cfc8ff200f8033
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 5883985217
noncomputable def c420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3f40f2c3cb0c100c0c3003040fd
noncomputable def c420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc03cc0f333c0333fcbff200fb033
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c420t⟩
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tl.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tr.values = true := by
  decide +kernel
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 6203889217
noncomputable def c421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0fcfccc0fcccc33ec0cf0f303c80c10f34cf000c03303fc003e
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c421t⟩
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  decide +kernel
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 6203897217
noncomputable def c422tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f20cfc803cd3cf07f3c1003c80f0100307c0f0000c0c0f00c3c033c1
noncomputable def c422tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cff003c300f0c33f0033300ccc0fefcfc8003ef03f8c00f
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c422t⟩
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tl.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tr.values = true := by
  decide +kernel
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 2) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 6203913217
noncomputable def c423tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x35a03df12400000f7835001a03df12400040e3201a3647bbef4000000032016ca803df0a40d91eefbd06b64001ef428d90007bd09514001ef4000000001800001781c6000068007bc80364001ef41ad91eefbd0
noncomputable def c423tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3707bbd37a8dc00074de9530001d3780dc00074de00000025a4800040e96926b70001d378002000048ea35b77df126546ddf7c49035b77df1268d680f7c49951a03df124006ddf7c496b5b77df1240025e0748e
noncomputable def c423tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844286815305) c423tll c423tlr
noncomputable def c423trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7bc0e0e8aa00003836ca80000e0e546dde96e26b5b77a5b8a8d6dde96e203640000e0c006dde96e2951a03a5b89b2a00e96e26b5a03a5b8a8dc1eef4de001a03a5b880d680e96e2a35a03a5b880d6dde96e2
noncomputable def c423trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1b2a000755f6b6403de8fdb2a00f77c36b5a7bbe49c006de07927035a7bbe49e8d69eef927a35a001e49c0d680079276b5a001e49c0d91ef0a1f6b64000287e8d90000a1f001a000249e5468007927
noncomputable def c423tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2561142688287) c423trl c423trr
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1845794632926) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7b9ef03ddf781c0038000), (unpackWindows 11 3 5 0xd9528d935b203652a368d6b5ad035a00365450000), c423t⟩
theorem c423tll_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tll.values = true := by
  decide +kernel
theorem c423tlr_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tlr.values = true := by
  decide +kernel
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844286815305) c423tll c423tlr (by decide +kernel) c423tll_closed c423tlr_closed
theorem c423trl_closed : every (GhostNGram.checkLocal c423M c423S 2) c423trl.values = true := by
  decide +kernel
theorem c423trr_closed : every (GhostNGram.checkLocal c423M c423S 2) c423trr.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2561142688287) c423trl c423trr (by decide +kernel) c423trl_closed c423trr_closed
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 2) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1845794632926) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 6203969217
noncomputable def c424tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b2700f7c29000003de2d5cd90007bd00000000c8040005e232019394001ef400d90007bd0000000006000001ef1180001a001ef21ad90007bd0
noncomputable def c424tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6b70001d3780000009692000178a5a480dc00074de939a03df124002000048e035a03df125ad680f7c49735a03df1240021ef148e
noncomputable def c424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1745845321) c424tll c424tlr
noncomputable def c424trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6ca80000e0db2700e96e203640000e0dcaa00003836b5a03a5b89cd680e96e293b0001d37800680e96e2035a03a5b8a4e680e96e2
noncomputable def c424trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6c9c001d57e4e68007927001a7bc649c0d900f7747035a001e49dad680079276b64000287dcd90000a1f001a000249dcd68007927
noncomputable def c424tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2535372884511) c424trl c424trr
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1983201178846) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ee7bc40038000), (unpackWindows 11 3 5 0xe6c9ad901b26c9d2735cd6b5ad035a00364e50000), c424t⟩
theorem c424tll_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tll.values = true := by
  decide +kernel
theorem c424tlr_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tlr.values = true := by
  decide +kernel
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1745845321) c424tll c424tlr (by decide +kernel) c424tll_closed c424tlr_closed
theorem c424trl_closed : every (GhostNGram.checkLocal c424M c424S 2) c424trl.values = true := by
  decide +kernel
theorem c424trr_closed : every (GhostNGram.checkLocal c424M c424S 2) c424trr.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 2) c424tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2535372884511) c424trl c424trr (by decide +kernel) c424trl_closed c424trr_closed
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 2) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1983201178846) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 6203993217
noncomputable def c425tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x254700f7c29000003de2d5cd90007bd00000000c80400044e3201a394001ef400d90007bd0000000006000005e27180001a001ef21ad90007bd0
noncomputable def c425tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1adc00074de7370001d3780000009692000113a5a480dc00074dea39a03df124002000048e035a03df125ad680f7c49735a03df1240025e2748e
noncomputable def c425tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1745845321) c425tll c425tlr
noncomputable def c425trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ef1383a394000287c0d9000038372a80000e0db2a0000383735a03a5b8a8e680e96e2001a03a5b880d680e96e26b5a03a5b8a54700e96e2
noncomputable def c425trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x951c001d57e8e68007927001b789e49db2a00f7747035a001e49dad680079277364000287c0d91ef1a1f001a000249dcd68007927
noncomputable def c425tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844956891679) c425trl c425trr
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2812129866974) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf73de3789c0038000), (unpackWindows 12 3 5 0x6ca8e6c9ad901b2951d4735cd6b5ad035a00368e50000), c425t⟩
theorem c425tll_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tll.values = true := by
  decide +kernel
theorem c425tlr_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tlr.values = true := by
  decide +kernel
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1745845321) c425tll c425tlr (by decide +kernel) c425tll_closed c425tlr_closed
theorem c425trl_closed : every (GhostNGram.checkLocal c425M c425S 2) c425trl.values = true := by
  decide +kernel
theorem c425trr_closed : every (GhostNGram.checkLocal c425M c425S 2) c425trr.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844956891679) c425trl c425trr (by decide +kernel) c425trl_closed c425trr_closed
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 2) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2812129866974) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 7739897437
noncomputable def c426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03340f200f830100c0c3000f00c1
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c426t⟩
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  decide +kernel
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 8315841477
noncomputable def c427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03ef00cc3200c003c03040f2
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c427t⟩
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  decide +kernel
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 8955841477
noncomputable def c428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323cf3f3c0307c3c00c003c30f033c
noncomputable def c428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf303fc0f333c03e03c8cf2f3cbc33
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c428t⟩
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tl.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tr.values = true := by
  decide +kernel
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 8187841597
noncomputable def c429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03e030c0c100c003c0c040f2
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c429t⟩
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  decide +kernel
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 9083905217
noncomputable def c430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0fc0f8cf200f8c0300c800d30340c100c303033040f2
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c430t⟩
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  decide +kernel
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 9723905217
noncomputable def c431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340c10037cf000c3c30fcc3ff0
noncomputable def c431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cf33303c33e00c80f200f8c33
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c431t⟩
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tl.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tr.values = true := by
  decide +kernel
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 9019929597
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f033c0fd03c803e0c040c100c0c3030f003d
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 9723945217
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c80f233c8c3233f7cfdf0c8f3df0f433d00f4030f0c00c130f7f3d
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0ff0ccc0f333cffef3f83fef0f8ff2ffc803e33fbffe
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 12283897217
noncomputable def c434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03e00cc00f03040cd00c0c300c040f2
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c434t⟩
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  decide +kernel
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 14651857217
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c034ccdf3340c100c3c3000070c1
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc0330fc03ec3c8cf2f3cb03e
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 14139889257
noncomputable def c436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f200f80c100c3c300c30ccd
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c436t⟩
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  decide +kernel
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 14139889277
noncomputable def c437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f200f80c100c3c300c30ccd
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c437t⟩
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  decide +kernel
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 14139889457
noncomputable def c438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3040c13304f3c00c3c300cf3f3c
noncomputable def c438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff03e30ffcf2f3340f233c803e
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c438t⟩
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tl.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tr.values = true := by
  decide +kernel
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 14139889477
noncomputable def c439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff3c80f233c803e3337f3c030433c00c3c303cf3ccd
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c439t⟩
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  decide +kernel
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 14267897217
noncomputable def c440tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3030d30034030d003043c01cf00700c1c3007300103004c001000c0f0300c004cc01
noncomputable def c440tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303f0c30f30c30c00f00f2000fb300330cc80332c0ccb00320c33730cd300c800f2
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c440t⟩
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tl.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tr.values = true := by
  decide +kernel
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 2) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 14331897217
noncomputable def c441tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x83d4a4f40006a525117c1e000f494000007a9357e6a00006000000003201000000006020f48000180036a00006000000f52201
noncomputable def c441tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x47807a965b3f2000f5540a7ea525597a9fa9495640068003d5553e001ea4f40a78f52b417a9e3d4ad048fc8003d55
noncomputable def c441tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1441782901053) c441tll c441tlr
noncomputable def c441trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2007a7ca7d9e001f3080050f527ca53d43d49f28000000769200080000e388f8000038eb3e00000e380478007cc2
noncomputable def c441trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f67800386b029e01ea12dea7807a84b011e000e1ac8fc8000a9f53e0000dfa9f07800048f001a0002a7ecfc8000a9f
noncomputable def c441tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1441767335882) c441trl c441trr
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2158087350629) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf43d480018000), (unpackWindows 14 3 5 0x2cfc91f953eca7c1f67be0f7a9e053c047800d53d400280020000), c441t⟩
theorem c441tll_closed : every (GhostNGram.checkLocal c441M c441S 2) c441tll.values = true := by
  decide +kernel
theorem c441tlr_closed : every (GhostNGram.checkLocal c441M c441S 2) c441tlr.values = true := by
  decide +kernel
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 2) c441tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1441782901053) c441tll c441tlr (by decide +kernel) c441tll_closed c441tlr_closed
theorem c441trl_closed : every (GhostNGram.checkLocal c441M c441S 2) c441trl.values = true := by
  decide +kernel
theorem c441trr_closed : every (GhostNGram.checkLocal c441M c441S 2) c441trr.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 2) c441tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1441767335882) c441trl c441trr (by decide +kernel) c441trl_closed c441trr_closed
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 2) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2158087350629) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 14395897217
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c34c0cdccc0400c100c343c01cf004f030000c33030030043301
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303fcc0fc30c3cc30cc03f003c8c0f2cc334033230cc8003e
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 2) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 14587897217
noncomputable def c443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd3f340c1003430df3c3ff000c3c30fcc0001
noncomputable def c443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfccc33f0cc3f0cf8c030cc80f200f8f03
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c443t⟩
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tl.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tr.values = true := by
  decide +kernel
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 14651897217
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340c10c34ccdf3c3ff000c3c30fcc0001
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfccc33f0cc3f0cf8c030cc80f200f8f03
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 14907897217
noncomputable def c445tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00d00c34300d00037c00dcc0340c013f0040001000c0f0303c00400c1
noncomputable def c445tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f30c0ff3033000f830330c3cc0332f0cc800320c33730cdf00c800f2
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c445t⟩
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tl.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tr.values = true := by
  decide +kernel
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 2) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 15035897217
noncomputable def c446tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8f88003c2500003c488040005ad251100018b494440da800018000000000601f1480001808c5200006000000003201
noncomputable def c446tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x562d693d00096b5a4f40055ad693d00098b5a4f400062d25297c62000f0963188003c2500016b494a40000078935
noncomputable def c446tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1441095760933) c446tlll c446tllr
noncomputable def c446tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa7e2d6b457c636b5ad16318dad6b45011f8b5ad148f8dad6b4500143c5a4f4047dad6b45029f6b5ad154f8dad6b45
noncomputable def c446tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7c623c5ad148f88f16b4553e23c5ad140478f16b4553e38b5ad15f18e2d6b458c638b5ad140a78f16b45
noncomputable def c446tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 616565664581) c446tlrl c446tlrr
noncomputable def c446tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 552692029) c446tll c446tlr
noncomputable def c446trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x76928c6201e2d140068003c5500080000e394f88078b45011e01e2d140a78078b4523e201e2d15f188078b45
noncomputable def c446trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x29f6b5a36e318800048f001a0002a7c8f8800048f00158b59f280050f167ca000801e1f29f18800048f
noncomputable def c446trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1437427658) c446trll c446trlr
noncomputable def c446trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f188f168db8c638b5a36c0a78f168db53e23c5a36d4f8e2d68db7c636b5a36e318dad68db029f8b5a36df18e2d68db
noncomputable def c446trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8c62000e38d4f880038e37c62000e38e31880788db029e01e236d4f880788db7c6201e236c04780038e3
noncomputable def c446trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411774175451) c446trrl c446trrr
noncomputable def c446tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1441190996187) c446trl c446trr
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411774176069) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3c0f16c5ad6b580018000), (unpackWindows 10 3 5 0x2318be3153e247c40a7808f001a00280020000), c446t⟩
theorem c446tlll_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tlll.values = true := by
  decide +kernel
theorem c446tllr_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tllr.values = true := by
  decide +kernel
theorem c446tll_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1441095760933) c446tlll c446tllr (by decide +kernel) c446tlll_closed c446tllr_closed
theorem c446tlrl_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tlrl.values = true := by
  decide +kernel
theorem c446tlrr_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tlrr.values = true := by
  decide +kernel
theorem c446tlr_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 616565664581) c446tlrl c446tlrr (by decide +kernel) c446tlrl_closed c446tlrr_closed
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 552692029) c446tll c446tlr (by decide +kernel) c446tll_closed c446tlr_closed
theorem c446trll_closed : every (GhostNGram.checkLocal c446M c446S 2) c446trll.values = true := by
  decide +kernel
theorem c446trlr_closed : every (GhostNGram.checkLocal c446M c446S 2) c446trlr.values = true := by
  decide +kernel
theorem c446trl_closed : every (GhostNGram.checkLocal c446M c446S 2) c446trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1437427658) c446trll c446trlr (by decide +kernel) c446trll_closed c446trlr_closed
theorem c446trrl_closed : every (GhostNGram.checkLocal c446M c446S 2) c446trrl.values = true := by
  decide +kernel
theorem c446trrr_closed : every (GhostNGram.checkLocal c446M c446S 2) c446trrr.values = true := by
  decide +kernel
theorem c446trr_closed : every (GhostNGram.checkLocal c446M c446S 2) c446trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411774175451) c446trrl c446trrr (by decide +kernel) c446trrl_closed c446trrr_closed
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1441190996187) c446trl c446trr (by decide +kernel) c446trl_closed c446trr_closed
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 2) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411774176069) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 14139905217
noncomputable def c447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc03e3f340f20cfbff00307f3000c3c30f3c0ccd
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c447t⟩
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  decide +kernel
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 14523913217
noncomputable def c448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3fc3ff00304cf000c3c30fcc3cf0
noncomputable def c448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcc3f0cfc33e3f340f200f8303
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c448t⟩
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tl.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tr.values = true := by
  decide +kernel
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 14587913217
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf34fcd0c340c10034ccdffc3cf03fc3f3000c3c3033c0001
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f3cfcfc33c0ccc330fc003300c03e0cc80f20cf8303
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 14651913217
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf37ff00304ccd33c3cf000c3c30fcc0ff0
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfcf0330fc33f0cf8c0300c80f200f8303
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 15227913217
noncomputable def c451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3fc3ff00304cf000c3c30fcc3cf0
noncomputable def c451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcc3f0cfc33e3f340f200f8333
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c451t⟩
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tl.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tr.values = true := by
  decide +kernel
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 15291913217
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3fc3ff00304cf000c3c30fcc3cf0
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcc3f0cfc33e3f340f200f8333
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 15355913217
noncomputable def c453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf37ff00304ccd33c3cf000c3c30fcc0ff0
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0fccc3f0cfc33303c803e0cf80f3
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c453t⟩
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 14651937217
noncomputable def c454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032f0f4cfdf3f40c100c3c30f0070c1
noncomputable def c454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc0330fc03ec3c8cf2f3cb03e
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c454t⟩
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tl.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tr.values = true := by
  decide +kernel
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 14139945277
noncomputable def c455tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4771382001a000f37400025f13823dd6000f376ebbc77196c0000000c8057758003cddbaee97c65b2ebb800993c01ee97c65b00db800018000000000602ebb800018001ee00264f007bc77196c
noncomputable def c455tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf79012fac6baefb8ee2b8000012f8b6baeef8ee2baebb812f8ae01eef8ee2b807bee3b8ae5de40002a980006e3b89e3de40002a980000009692baf200012380dc800048e0000f8ee27807b812f8ae
noncomputable def c455tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872078) c455tll c455tlr
noncomputable def c455trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf75c771dde5dd697c7778003c771dde000e97c777807bc7755cabaef1dd5728f75a5f1dde01ee97d572807b80155cabaee0055728f796e3bac63de4f8eeb197793e3bac65de5b8eeb1aebba5f55ca
noncomputable def c455trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1775ee3bbd75dd6f8eef5cf75ee3bbd75dd604bef5d7758000bd73dd604bef5cf75be3bbd7000fb8eef1c003812fbc7000ef8eef1c00680097e63dd60025f9977580097e6001a0002e9cf758000bd7
noncomputable def c455tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1612164046302) c455trl c455trr
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1613029898950) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1b8edf1dc7714be204bc0048000), (unpackWindows 7 3 5 0x175dc07b800d5dd67bac0038000), c455t⟩
theorem c455tll_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tll.values = true := by
  decide +kernel
theorem c455tlr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tlr.values = true := by
  decide +kernel
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872078) c455tll c455tlr (by decide +kernel) c455tll_closed c455tlr_closed
theorem c455trl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455trl.values = true := by
  decide +kernel
theorem c455trr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455trr.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1612164046302) c455trl c455trr (by decide +kernel) c455trl_closed c455trr_closed
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 2) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1613029898950) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part123
