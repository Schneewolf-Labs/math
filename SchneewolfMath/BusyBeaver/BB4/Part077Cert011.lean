import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part077
noncomputable def c836M : Machine 4 := unpackMachine4 20510831527
noncomputable def c836tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff00fc00000c00f00cfc
noncomputable def c836tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf4c3df0f7cf1f0c4331fcc7ff1
noncomputable def c836tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c836tll c836tlr
noncomputable def c836trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ef3cbff2f03bf32f3f7ffdf0c80f2
noncomputable def c836trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff338fceff3bc3f
noncomputable def c836tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c836trl c836trr
noncomputable def c836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c836tl c836tr
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c836t⟩
theorem c836tll_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tll.values = true := by
  decide +kernel
theorem c836tlr_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tlr.values = true := by
  decide +kernel
theorem c836tl_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c836tll c836tlr (by decide +kernel) c836tll_closed c836tlr_closed
theorem c836trl_closed : every (GhostNGram.checkLocal c836M c836S 1) c836trl.values = true := by
  decide +kernel
theorem c836trr_closed : every (GhostNGram.checkLocal c836M c836S 1) c836trr.values = true := by
  decide +kernel
theorem c836tr_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c836trl c836trr (by decide +kernel) c836trl_closed c836trr_closed
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c836tl c836tr (by decide +kernel) c836tl_closed c836tr_closed
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 20510831547
noncomputable def c837tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3100c7c310cc4cfc00000c003f3cfc
noncomputable def c837tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdfcf4cfdf3f7c3d0fc7ff130f4f3d
noncomputable def c837tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c837tll c837tlr
noncomputable def c837trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0e0fcbff2f0380f2fff7c32fccbcf2
noncomputable def c837trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff338fceff3bc3f
noncomputable def c837tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c837trl c837trr
noncomputable def c837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c837tl c837tr
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c837t⟩
theorem c837tll_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tll.values = true := by
  decide +kernel
theorem c837tlr_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tlr.values = true := by
  decide +kernel
theorem c837tl_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c837tll c837tlr (by decide +kernel) c837tll_closed c837tlr_closed
theorem c837trl_closed : every (GhostNGram.checkLocal c837M c837S 1) c837trl.values = true := by
  decide +kernel
theorem c837trr_closed : every (GhostNGram.checkLocal c837M c837S 1) c837trr.values = true := by
  decide +kernel
theorem c837tr_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c837trl c837trr (by decide +kernel) c837trl_closed c837trr_closed
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c837tl c837tr (by decide +kernel) c837tl_closed c837tr_closed
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 20510831567
noncomputable def c838tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc7fc31fccc400310000000fc033f3f031
noncomputable def c838tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c830fd0f3f4303dff3c7f3f1fffc43c3d
noncomputable def c838tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c838tll c838tlr
noncomputable def c838tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfc3c3f0ccfcffce3f338f3ce0c0fcff0e3f038f30e00fc8f3323fcc800f23c038f0ce
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c838t⟩
theorem c838tll_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tll.values = true := by
  decide +kernel
theorem c838tlr_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tlr.values = true := by
  decide +kernel
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c838tll c838tlr (by decide +kernel) c838tll_closed c838tlr_closed
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tr.values = true := by
  decide +kernel
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 2) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 21790831207
noncomputable def c839tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3c7ff130f7f310000031f0c40f1
noncomputable def c839tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccbffdf0cbcfdfcf40fd33f4ffd
noncomputable def c839tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c839tll c839tlr
noncomputable def c839trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3338f0efc38c0ef3c83f2ffcbc0e
noncomputable def c839trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f3f3bfce00ffc3f
noncomputable def c839tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c839trl c839trr
noncomputable def c839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c839tl c839tr
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c839t⟩
theorem c839tll_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tll.values = true := by
  decide +kernel
theorem c839tlr_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tlr.values = true := by
  decide +kernel
theorem c839tl_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c839tll c839tlr (by decide +kernel) c839tll_closed c839tlr_closed
theorem c839trl_closed : every (GhostNGram.checkLocal c839M c839S 1) c839trl.values = true := by
  decide +kernel
theorem c839trr_closed : every (GhostNGram.checkLocal c839M c839S 1) c839trr.values = true := by
  decide +kernel
theorem c839tr_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c839trl c839trr (by decide +kernel) c839trl_closed c839trr_closed
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c839tl c839tr (by decide +kernel) c839tl_closed c839tr_closed
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 23454831207
noncomputable def c840tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf2f0cbf32f3f4f3dfcf7ffd30f7cf1ffc7c310000031fcc7c3d
noncomputable def c840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0fc30330fc33f3f38ccef33bf0effcbc0e033bfce
noncomputable def c840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c840tl c840tr
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c840t⟩
theorem c840tl_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tl.values = true := by
  decide +kernel
theorem c840tr_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tr.values = true := by
  decide +kernel
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c840tl c840tr (by decide +kernel) c840tl_closed c840tr_closed
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 24094831207
noncomputable def c841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccbffdf0cbf3df0f4f3df3f7ff1fcc7cf1f0c400003000310cc4c3d
noncomputable def c841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f30fffce0ccfc3ff3380ce333bc0ef3cbff2fc38fce
noncomputable def c841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c841tl c841tr
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c841t⟩
theorem c841tl_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tl.values = true := by
  decide +kernel
theorem c841tr_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tr.values = true := by
  decide +kernel
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c841tl c841tr (by decide +kernel) c841tl_closed c841tr_closed
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 24734831207
noncomputable def c842tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3c7ff130f7c31000030000c7f31
noncomputable def c842tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc80f2f3cbc32fcf7cfdfff7f32
noncomputable def c842tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c842tll c842tlr
noncomputable def c842trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f030c3c330fcfcefc38ccef33bfce
noncomputable def c842trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c842tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c842trl c842trr
noncomputable def c842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c842tl c842tr
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c842t⟩
theorem c842tll_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tll.values = true := by
  decide +kernel
theorem c842tlr_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tlr.values = true := by
  decide +kernel
theorem c842tl_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c842tll c842tlr (by decide +kernel) c842tll_closed c842tlr_closed
theorem c842trl_closed : every (GhostNGram.checkLocal c842M c842S 1) c842trl.values = true := by
  decide +kernel
theorem c842trr_closed : every (GhostNGram.checkLocal c842M c842S 1) c842trr.values = true := by
  decide +kernel
theorem c842tr_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c842trl c842trr (by decide +kernel) c842trl_closed c842trr_closed
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c842tl c842tr (by decide +kernel) c842tl_closed c842tr_closed
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 25374831207
noncomputable def c843tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dfcc7cf1ffc7c3100003c000c4331
noncomputable def c843tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff2fcc80f2f3cbffd3cf7f3df3f7c32
noncomputable def c843tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c843tll c843tlr
noncomputable def c843trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f03cc3f330fcfcefc38ccef33bfce
noncomputable def c843trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c843tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c843trl c843trr
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c843t⟩
theorem c843tll_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tll.values = true := by
  decide +kernel
theorem c843tlr_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tlr.values = true := by
  decide +kernel
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c843tll c843tlr (by decide +kernel) c843tll_closed c843tlr_closed
theorem c843trl_closed : every (GhostNGram.checkLocal c843M c843S 1) c843trl.values = true := by
  decide +kernel
theorem c843trr_closed : every (GhostNGram.checkLocal c843M c843S 1) c843trr.values = true := by
  decide +kernel
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c843trl c843trr (by decide +kernel) c843trl_closed c843trr_closed
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 1061231287
noncomputable def c844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33df0c4c3df0f7c0c0000cc0f300031
noncomputable def c844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccfef3f8cf2fcf7c3203cbcf2
noncomputable def c844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c844tl c844tr
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c844t⟩
theorem c844tl_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tl.values = true := by
  decide +kernel
theorem c844tr_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tr.values = true := by
  decide +kernel
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c844tl c844tr (by decide +kernel) c844tl_closed c844tr_closed
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 7717231387
noncomputable def c845t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c03cf032003c8f0fe000c7f03100000300cfc030303d
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c845t⟩
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 2) c845t.values = true := by
  decide +kernel
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 20517231387
noncomputable def c846tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1395de158645e577856191795d6158643bd35856191395d6158643bd378561917998000614000f58560f00005e151000000000040000056151003be60001850003819783c
noncomputable def c846tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3bd2cbc3355395b2f0cd53bd30ac3355395c2b0cd55e570ac335400042a2281000e0009e5579580002815e56065e190ef4800028100000008a04003c2a2795
noncomputable def c846tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1345802827876) c846tll c846tlr
noncomputable def c846trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7a73585570b2bcd6155c201de001669b2bc80059aecaf200016c8077800048a01df585522800000453824e560033375795800ccdd00015114e08077de1548a
noncomputable def c846trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1de0032f3f2bc800cbcfcaf30ac2abde9cb2f0aafcaf2cbc2abc00032f0a9f01df0ac2a9f2bc81975c2caf37855709e9c81975c200010ac2a7de9cc2b0aaf
noncomputable def c846tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2103693104578) c846trl c846trr
noncomputable def c846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1620732480725) c846tl c846tr
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x197bc2b585597842b000190a880010000), (unpackWindows 8 3 5 0xcaf2f4e4077af2b4e5677a40038000), c846t⟩
theorem c846tll_closed : every (GhostNGram.checkLocal c846M c846S 2) c846tll.values = true := by
  decide +kernel
theorem c846tlr_closed : every (GhostNGram.checkLocal c846M c846S 2) c846tlr.values = true := by
  decide +kernel
theorem c846tl_closed : every (GhostNGram.checkLocal c846M c846S 2) c846tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1345802827876) c846tll c846tlr (by decide +kernel) c846tll_closed c846tlr_closed
theorem c846trl_closed : every (GhostNGram.checkLocal c846M c846S 2) c846trl.values = true := by
  decide +kernel
theorem c846trr_closed : every (GhostNGram.checkLocal c846M c846S 2) c846trr.values = true := by
  decide +kernel
theorem c846tr_closed : every (GhostNGram.checkLocal c846M c846S 2) c846tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2103693104578) c846trl c846trr (by decide +kernel) c846trl_closed c846trr_closed
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 2) c846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1620732480725) c846tl c846tr (by decide +kernel) c846tl_closed c846tr_closed
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 7717231587
noncomputable def c847tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fcfccf03f3cffcf3fc3c000000300fc0f0333c
noncomputable def c847tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f1ff0c7f331ffcc7f031fcff3fffc000c40c31
noncomputable def c847tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261372) c847tll c847tlr
noncomputable def c847trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf23f0c8f3323fcc83c3dfcfc7fff10c0f4f032
noncomputable def c847trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cfccf3cf3cf0cf3f3f8f3fe3fff80ccf
noncomputable def c847tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c847trl c847trr
noncomputable def c847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c847tl c847tr
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c847t⟩
theorem c847tll_closed : every (GhostNGram.checkLocal c847M c847S 2) c847tll.values = true := by
  decide +kernel
theorem c847tlr_closed : every (GhostNGram.checkLocal c847M c847S 2) c847tlr.values = true := by
  decide +kernel
theorem c847tl_closed : every (GhostNGram.checkLocal c847M c847S 2) c847tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261372) c847tll c847tlr (by decide +kernel) c847tll_closed c847tlr_closed
theorem c847trl_closed : every (GhostNGram.checkLocal c847M c847S 2) c847trl.values = true := by
  decide +kernel
theorem c847trr_closed : every (GhostNGram.checkLocal c847M c847S 2) c847trr.values = true := by
  decide +kernel
theorem c847tr_closed : every (GhostNGram.checkLocal c847M c847S 2) c847tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c847trl c847trr (by decide +kernel) c847trl_closed c847trr_closed
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 2) c847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c847tl c847tr (by decide +kernel) c847tl_closed c847tr_closed
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 20517231587
noncomputable def c848tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4ed606e73713b5d639cdc4ed6dbc73513b5e6f1cd44ed60037370003de358bc000e06de2f00005e351000000000040000056351003be60001a513b5c6b1cd4
noncomputable def c848tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38002795000f1a89e54ef4800028100000008a0400046a22813bd2dcde3b0ef4c7378ec4ed6dce73713b5c739cdc4ed79ce7370ef4e7378ec
noncomputable def c848tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1354489896156) c848tll c848tlr
noncomputable def c848trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7a7606dd719e9db7375c601de0016699e9dd6355c67a7778d5718077800048a01df58d522800000453823bd2dbc7754ef4e6f1dd500015114e08077de3548a
noncomputable def c848trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1e9de739baf01de0036f3de9dde39baf7a76dce6ebde9dc739baf01df9bc6a9de9d81b9baf7a779cdd71800046b1a9f0000dbc6a7de9dd639baf
noncomputable def c848tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2103937562054) c848trl c848trr
noncomputable def c848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1027779272149) c848tl c848tr
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x19ce639cb739bc7358e40dce7378e6edcdc0dbde35ac6b9bc5b78c6b1001b1a880010000), (unpackWindows 5 3 5 0x3d3b01de77a40038000), c848t⟩
theorem c848tll_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tll.values = true := by
  decide +kernel
theorem c848tlr_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tlr.values = true := by
  decide +kernel
theorem c848tl_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1354489896156) c848tll c848tlr (by decide +kernel) c848tll_closed c848tlr_closed
theorem c848trl_closed : every (GhostNGram.checkLocal c848M c848S 2) c848trl.values = true := by
  decide +kernel
theorem c848trr_closed : every (GhostNGram.checkLocal c848M c848S 2) c848trr.values = true := by
  decide +kernel
theorem c848tr_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2103937562054) c848trl c848trr (by decide +kernel) c848trl_closed c848trr_closed
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 2) c848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1027779272149) c848tl c848tr (by decide +kernel) c848tl_closed c848tr_closed
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 6190831207
noncomputable def c849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d30f7c3d0cf40310000cc0f303c31
noncomputable def c849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcfec0cfcf2f0c80f233c8cfe
noncomputable def c849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c849tl c849tr
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c849t⟩
theorem c849tl_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tl.values = true := by
  decide +kernel
theorem c849tr_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tr.values = true := by
  decide +kernel
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c849tl c849tr (by decide +kernel) c849tl_closed c849tr_closed
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 7726831527
noncomputable def c850tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8a57273b6d2295d5cedb43c53276eab0f14d5dbaac8a56e73b6d00004b75b9c01e2edd6e900006eb7100000000004000005eb710000015bd6e70f14b9dbaac
noncomputable def c850tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3d6e28953c535bd5774000000228100015b88a040038002895000e096eb100788012de48a577abb6d2295eeaedb4000fbadeb10f148000281
noncomputable def c850tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2376595729844) c850tll c850tlr
noncomputable def c850trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8a57276db5a295d5db6d68a577addb5a295eeb76d68a56e76db58078deb748a01e3badd2280005c453823c532dd5774000004538201e200012280788005ca6
noncomputable def c850trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x12b6eeae76f4ada0049dbd2b6d5ce76f4ada0939dbd2b6deae76f4adb2dd5d7d2b6b9ce76f3c72000245d2b6d6f575f4adaedd5d7d2b6c9ce76f
noncomputable def c850tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2376595781334) c850trl c850trr
noncomputable def c850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036357424605) c850tl c850tr
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x96eaedc9db73b7badef5bcb7576eb5bd40096eaebd5c093aae749ce739d5b880010000), (unpackWindows 5 3 5 0xf18a5678a40038000), c850t⟩
theorem c850tll_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tll.values = true := by
  decide +kernel
theorem c850tlr_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tlr.values = true := by
  decide +kernel
theorem c850tl_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2376595729844) c850tll c850tlr (by decide +kernel) c850tll_closed c850tlr_closed
theorem c850trl_closed : every (GhostNGram.checkLocal c850M c850S 2) c850trl.values = true := by
  decide +kernel
theorem c850trr_closed : every (GhostNGram.checkLocal c850M c850S 2) c850trr.values = true := by
  decide +kernel
theorem c850tr_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2376595781334) c850trl c850trr (by decide +kernel) c850trl_closed c850trr_closed
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 2) c850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036357424605) c850tl c850tr (by decide +kernel) c850tl_closed c850tr_closed
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 11950831207
noncomputable def c851t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff3f8003003fc3203cbc31000003130f4cfe
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c851t⟩
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  decide +kernel
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 12590831207
noncomputable def c852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c32fcc8f3d30f7c3dfcf4331fcc403100000c0f0c7cf1
noncomputable def c852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3fccf303fc0f3c3fffe00cfcfef3c8cfe3ff800f
noncomputable def c852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c852tl c852tr
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c852t⟩
theorem c852tl_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tl.values = true := by
  decide +kernel
theorem c852tr_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tr.values = true := by
  decide +kernel
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c852tl c852tr (by decide +kernel) c852tl_closed c852tr_closed
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 20526831287
noncomputable def c853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf7c3130f7c3d3333ccc0000cc0f300031
noncomputable def c853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33fbcfec0fccf2fcf7c3203cbcf2
noncomputable def c853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c853tl c853tr
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c853t⟩
theorem c853tl_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tl.values = true := by
  decide +kernel
theorem c853tr_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tr.values = true := by
  decide +kernel
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c853tl c853tr (by decide +kernel) c853tl_closed c853tr_closed
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 20526831327
noncomputable def c854tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x313f330f3cc3ff303f0c000000c0c0cc30f0cc
noncomputable def c854tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f7f3f1fffc7f0f1ff0c7f331ffcc7fcf1
noncomputable def c854tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c854tll c854tlr
noncomputable def c854trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cff8f0fe3f3f8ff323c0c8fc323ccc800f2
noncomputable def c854trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffffcfffcfffff3ffc0fffc3ffccfff0ff
noncomputable def c854tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65534) c854trl c854trr
noncomputable def c854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15421) c854tl c854tr
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c854t⟩
theorem c854tll_closed : every (GhostNGram.checkLocal c854M c854S 2) c854tll.values = true := by
  decide +kernel
theorem c854tlr_closed : every (GhostNGram.checkLocal c854M c854S 2) c854tlr.values = true := by
  decide +kernel
theorem c854tl_closed : every (GhostNGram.checkLocal c854M c854S 2) c854tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c854tll c854tlr (by decide +kernel) c854tll_closed c854tlr_closed
theorem c854trl_closed : every (GhostNGram.checkLocal c854M c854S 2) c854trl.values = true := by
  decide +kernel
theorem c854trr_closed : every (GhostNGram.checkLocal c854M c854S 2) c854trr.values = true := by
  decide +kernel
theorem c854tr_closed : every (GhostNGram.checkLocal c854M c854S 2) c854tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65534) c854trl c854trr (by decide +kernel) c854trl_closed c854trr_closed
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 2) c854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15421) c854tl c854tr (by decide +kernel) c854tl_closed c854tr_closed
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 20526831347
noncomputable def c855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf4c3df0f40310000cccf333c31
noncomputable def c855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccfef3f8cf2fcf7c3203cbcf2
noncomputable def c855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c855tl c855tr
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c855t⟩
theorem c855tl_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tl.values = true := by
  decide +kernel
theorem c855tr_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tr.values = true := by
  decide +kernel
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c855tl c855tr (by decide +kernel) c855tl_closed c855tr_closed
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 20526831527
noncomputable def c856tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8a5737bf6d2295d5efdb43c5337eeab0f14d5fbaac8a56f7bf6d00004f75b9c01e2fdd6e900006eb7100000000004000005eb710000015bd6e70f14bdfbaac
noncomputable def c856tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3d6e28953c535bd5774000000228100015b88a040038002895000e09eeb100788013de48a577abf6d2295eeafdb4000fbadeb10f148000281
noncomputable def c856tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2376595865012) c856tll c856tlr
noncomputable def c856trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8a5737edb5a295d5fb6d68a577addb5a295eeb76d68a56f7edb58078deb748a01e3badd2280005c453823c533dd5774000004538201e200012280788005ca6
noncomputable def c856trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x12b6eeaf7ef4ada004dfbd2b6d5ef7ef4ada09bdfbd2b6deaf7ef4adb3dd5f7d2b6bdef7ef3c72000265d2b6d6f57df4adafdd5f7d2b6cdef7ef
noncomputable def c856tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2376595912406) c856trl c856trr
noncomputable def c856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036361618909) c856tl c856tr
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x9eeafdcdfb7bf7badef5bcf757eeb5bd4009eeafbd5e09beaf7cdef7bdf5b880010000), (unpackWindows 5 3 5 0xf18a5678a40038000), c856t⟩
theorem c856tll_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tll.values = true := by
  decide +kernel
theorem c856tlr_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tlr.values = true := by
  decide +kernel
theorem c856tl_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2376595865012) c856tll c856tlr (by decide +kernel) c856tll_closed c856tlr_closed
theorem c856trl_closed : every (GhostNGram.checkLocal c856M c856S 2) c856trl.values = true := by
  decide +kernel
theorem c856trr_closed : every (GhostNGram.checkLocal c856M c856S 2) c856trr.values = true := by
  decide +kernel
theorem c856tr_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2376595912406) c856trl c856trr (by decide +kernel) c856trl_closed c856trr_closed
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 2) c856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036361618909) c856tl c856tr (by decide +kernel) c856tl_closed c856tr_closed
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 20526831547
noncomputable def c857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3f03cbffdf0c8cfe0ff7c3130f7cfc0000cfc00c4ffd
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c857t⟩
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  decide +kernel
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 20526831567
noncomputable def c858tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff23c0c800f20cff7f0310c0f43ffd3fff00ffc0fff033fc00000f0fc3cff00031
noncomputable def c858tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fffffffffcffc33ff3cffc3fff3c3fcfffefc0fc0ffe0cff8f3fe0fffbf0ff
noncomputable def c858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c858tl c858tr
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c858t⟩
theorem c858tl_closed : every (GhostNGram.checkLocal c858M c858S 2) c858tl.values = true := by
  decide +kernel
theorem c858tr_closed : every (GhostNGram.checkLocal c858M c858S 2) c858tr.values = true := by
  decide +kernel
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 2) c858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c858tl c858tr (by decide +kernel) c858tl_closed c858tr_closed
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 24750831207
noncomputable def c859tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf23f0c8ff320f0f7fff10c0f4f032ffcc40c31ff0c40031000000f00fc0c7f3f1
noncomputable def c859tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffffffff03ffc33fffcffc3fff3c3fffc3fffcfc0fc33f3f8fffefc0fcfcff
noncomputable def c859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c859tl c859tr
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c859t⟩
theorem c859tl_closed : every (GhostNGram.checkLocal c859M c859S 2) c859tl.values = true := by
  decide +kernel
theorem c859tr_closed : every (GhostNGram.checkLocal c859M c859S 2) c859tr.values = true := by
  decide +kernel
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 2) c859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c859tl c859tr (by decide +kernel) c859tl_closed c859tr_closed
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 25390831207
noncomputable def c860tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xed5de35ca5000e0009a54003d5226953b5758d729400000022810000000040000046a91003b560000a040005522281
noncomputable def c860tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x158d520dabcbef1dd66af3dbc775807680059ae00009114e08076800058a01db1aa5629abcc6b1dd6
noncomputable def c860tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283522) c860tll c860tlr
noncomputable def c860trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5e7778d7b1c00381f78b75e7758d7b1c076f6f1aaf3b660001e5c00046b1a9f0000fbc6a7c003de358b7
noncomputable def c860trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6af3dbf6fbdabcc6bdbef6af2fbf6fbced5d7b78e75e775edfb1d79ddfb7ec701da003ef3ced5dfb78e7
noncomputable def c860tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1622828613319) c860trl c860trr
noncomputable def c860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98784387) c860tl c860tr
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xedfafbf635edfb7af6e07def1ad635ede2fbc6358800f8d5354880010000), (unpackWindows 5 3 5 0x357901da76ac0038000), c860t⟩
theorem c860tll_closed : every (GhostNGram.checkLocal c860M c860S 2) c860tll.values = true := by
  decide +kernel
theorem c860tlr_closed : every (GhostNGram.checkLocal c860M c860S 2) c860tlr.values = true := by
  decide +kernel
theorem c860tl_closed : every (GhostNGram.checkLocal c860M c860S 2) c860tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283522) c860tll c860tlr (by decide +kernel) c860tll_closed c860tlr_closed
theorem c860trl_closed : every (GhostNGram.checkLocal c860M c860S 2) c860trl.values = true := by
  decide +kernel
theorem c860trr_closed : every (GhostNGram.checkLocal c860M c860S 2) c860trr.values = true := by
  decide +kernel
theorem c860tr_closed : every (GhostNGram.checkLocal c860M c860S 2) c860tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1622828613319) c860trl c860trr (by decide +kernel) c860trl_closed c860trr_closed
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 2) c860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98784387) c860tl c860tr (by decide +kernel) c860tl_closed c860tr_closed
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 2613231387
noncomputable def c861t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f80f0f3c0c800f203fc803f10c0f400310000033ccfc0c433fd
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c861t⟩
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 2) c861t.values = true := by
  decide +kernel
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 3893231387
noncomputable def c862t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c0f0f3c0f800f200fc8f0fe0c3f7f0310c0f433cc0000030cc000c4f032
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c862t⟩
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 2) c862t.values = true := by
  decide +kernel
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 7733231387
noncomputable def c863tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc7fc31ffcc7f3f10ff300031000000c000cf33f031
noncomputable def c863tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f3c3f8fcfe3fff8ff320f0f4f0323f0c800f2
noncomputable def c863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c863tl c863tr
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c863t⟩
theorem c863tl_closed : every (GhostNGram.checkLocal c863M c863S 2) c863tl.values = true := by
  decide +kernel
theorem c863tr_closed : every (GhostNGram.checkLocal c863M c863S 2) c863tr.values = true := by
  decide +kernel
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 2) c863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c863tl c863tr (by decide +kernel) c863tl_closed c863tr_closed
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 9013231387
noncomputable def c864tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc7fc31ffcc7f3f1000c7f0310000033cc0ff300c31
noncomputable def c864tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f3c3f8fcfe3fff8ff320f0f4f0323f0c800f2
noncomputable def c864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c864tl c864tr
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c864t⟩
theorem c864tl_closed : every (GhostNGram.checkLocal c864M c864S 2) c864tl.values = true := by
  decide +kernel
theorem c864tr_closed : every (GhostNGram.checkLocal c864M c864S 2) c864tr.values = true := by
  decide +kernel
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 2) c864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c864tl c864tr (by decide +kernel) c864tl_closed c864tr_closed
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 14133231387
noncomputable def c865tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf30f0ccfc33033cc0cf00f3c000000f0c0fc303f3c0
noncomputable def c865tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcf7f33d03cf43f3dfc0f4333d000c7f0310c0f4f33d
noncomputable def c865tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c865tll c865tlr
noncomputable def c865trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfcbf0f20cfc8f3f2fc0c800f23c3f7f0fd3c0c8f0f2
noncomputable def c865trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff3f03cfc3f3f3fcfcf33f3c3fbf0fe0ccfff33f
noncomputable def c865tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c865trl c865trr
noncomputable def c865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261949) c865tl c865tr
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c865t⟩
theorem c865tll_closed : every (GhostNGram.checkLocal c865M c865S 2) c865tll.values = true := by
  decide +kernel
theorem c865tlr_closed : every (GhostNGram.checkLocal c865M c865S 2) c865tlr.values = true := by
  decide +kernel
theorem c865tl_closed : every (GhostNGram.checkLocal c865M c865S 2) c865tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c865tll c865tlr (by decide +kernel) c865tll_closed c865tlr_closed
theorem c865trl_closed : every (GhostNGram.checkLocal c865M c865S 2) c865trl.values = true := by
  decide +kernel
theorem c865trr_closed : every (GhostNGram.checkLocal c865M c865S 2) c865trr.values = true := by
  decide +kernel
theorem c865tr_closed : every (GhostNGram.checkLocal c865M c865S 2) c865tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c865trl c865trr (by decide +kernel) c865trl_closed c865trr_closed
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 2) c865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261949) c865tl c865tr (by decide +kernel) c865tl_closed c865tr_closed
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 15413231387
noncomputable def c866tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22810000bc88a04ed4af2f85c3b5397be170ed4966f85c3b520000a04003bd798343b52f7be1700006579100000000004000004d79100000e02ce0d0ed4cdef85c
noncomputable def c866tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xed4cdebbe53b5397aef9400ae5795c1002af5e570400acd795c13b52f7aef94eda966f5c13b6abcbd704edacdef5c1000ebc89a54edabdef5c13b6b97bd70400a80b35c1
noncomputable def c866tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939533973) c866tll c866tlr
noncomputable def c866trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1a9b966f7ae6a6ebcbdeb9a9bcdef7ae01da0016699a9bbdef7ae6a6f97bdeb8076bd7948a01db35e522800064453823b52bcaef94000004538201da0001228076e57948a
noncomputable def c866trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x76cdf0aa701db97c2a9c0002f30a9f0000bcaf3580001670a9f01daf7c2a9c076cdebcd601db97af359a9be5797ae6a6ef5e5eb9a9bcd797ae01daf7af358000166bcd6
noncomputable def c866tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1828448843694) c866trl c866trr
noncomputable def c866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019138718693) c866tl c866tr
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x32bccd797af202cd797966fcbdf37bdef7af2b2cd797ae6f5bdeb000abc880010000), (unpackWindows 4 3 5 0x1da76a40038000), c866t⟩
theorem c866tll_closed : every (GhostNGram.checkLocal c866M c866S 2) c866tll.values = true := by
  decide +kernel
theorem c866tlr_closed : every (GhostNGram.checkLocal c866M c866S 2) c866tlr.values = true := by
  decide +kernel
theorem c866tl_closed : every (GhostNGram.checkLocal c866M c866S 2) c866tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939533973) c866tll c866tlr (by decide +kernel) c866tll_closed c866tlr_closed
theorem c866trl_closed : every (GhostNGram.checkLocal c866M c866S 2) c866trl.values = true := by
  decide +kernel
theorem c866trr_closed : every (GhostNGram.checkLocal c866M c866S 2) c866trr.values = true := by
  decide +kernel
theorem c866tr_closed : every (GhostNGram.checkLocal c866M c866S 2) c866tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1828448843694) c866trl c866trr (by decide +kernel) c866trl_closed c866trr_closed
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 2) c866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019138718693) c866tl c866tr (by decide +kernel) c866tl_closed c866tr_closed
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 16693231387
noncomputable def c867tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf23c0cbf0323c3f4303dfc0f7f0fd000c4f3ccfcf33f0cc00000f0cc0cf33f031
noncomputable def c867tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcffff3f03cfcf33ffccfc3f3ffc3fbf03e3c3f8f3f2fc3c833f2fcfc8333f
noncomputable def c867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c867tl c867tr
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c867t⟩
theorem c867tl_closed : every (GhostNGram.checkLocal c867M c867S 2) c867tl.values = true := by
  decide +kernel
theorem c867tr_closed : every (GhostNGram.checkLocal c867M c867S 2) c867tr.values = true := by
  decide +kernel
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 2) c867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c867tl c867tr (by decide +kernel) c867tl_closed c867tr_closed
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 20533231387
noncomputable def c868tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3b535856191395ce158645e573856191795be158643b52f856191395be158643b53385619139580b385c4e56003e171795800f85c000e02ce0d00000000100000138544000005615100000f58560d179580b385c
noncomputable def c868tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4e5659c335579581f0cd53b5259c3354ed481f0cd54e560016f357958005bcd4e5607c33553958000bbd000e0009a54003c2a269500000008a05795d6158645dce0000a04ed4800028100010a88a057958000bbd
noncomputable def c868tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1345891424356) c868tll c868tlr
noncomputable def c868trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6a7202cd709a9c800f5c2caf2003d70b2bb800599e01db585522b2bb800079601da0016698076be1548a00015114e08076800048acaee0000e08ed4c2b0cd54e570ac3355795c2b0cd500000114e08076ce1548a
noncomputable def c868trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x32bcc2b0aafcaf259c2abda9cc2b0aafcaf207c2abc076c2b0aa76a7207c2abda9c9670aaf000059c2a7da9cd6155c2caf35855709a9cce155c26a72f85570b2bcbe155c2caf3385570800042b0a9f
noncomputable def c868tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3486574654914) c868trl c868trr
noncomputable def c868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1620702596309) c868tl c868tr
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xac2b3855f0a80b3856059c00f8000f000b0a880010000), (unpackWindows 9 3 5 0x65796a7395dc076af2b4e5676a40038000), c868t⟩
theorem c868tll_closed : every (GhostNGram.checkLocal c868M c868S 2) c868tll.values = true := by
  decide +kernel
theorem c868tlr_closed : every (GhostNGram.checkLocal c868M c868S 2) c868tlr.values = true := by
  decide +kernel
theorem c868tl_closed : every (GhostNGram.checkLocal c868M c868S 2) c868tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1345891424356) c868tll c868tlr (by decide +kernel) c868tll_closed c868tlr_closed
theorem c868trl_closed : every (GhostNGram.checkLocal c868M c868S 2) c868trl.values = true := by
  decide +kernel
theorem c868trr_closed : every (GhostNGram.checkLocal c868M c868S 2) c868trr.values = true := by
  decide +kernel
theorem c868tr_closed : every (GhostNGram.checkLocal c868M c868S 2) c868tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3486574654914) c868trl c868trr (by decide +kernel) c868trl_closed c868trr_closed
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 2) c868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1620702596309) c868tl c868tr (by decide +kernel) c868tl_closed c868tr_closed
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 21813231387
noncomputable def c869tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fdfc0c40cf10c0f433cc0000030cc0f3300031
noncomputable def c869tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f3fcf8f0fe00cfcf03e3c0c800f200fc8f33e
noncomputable def c869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c869tl c869tr
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c869t⟩
theorem c869tl_closed : every (GhostNGram.checkLocal c869M c869S 2) c869tl.values = true := by
  decide +kernel
theorem c869tr_closed : every (GhostNGram.checkLocal c869M c869S 2) c869tr.values = true := by
  decide +kernel
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 2) c869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c869tl c869tr (by decide +kernel) c869tl_closed c869tr_closed
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 3893231587
noncomputable def c870tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcff0fffc0cff0f0fcfc3f0f3fc3ff000fc00ff00f3c00000033c0fcf03ffc0
noncomputable def c870tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fff7fffd3cff4f0fdfc3f7f3fd3fcf40f3d0fcf40f31000c7f0310c0f7ff3d
noncomputable def c870tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c870tll c870tlr
noncomputable def c870trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3f803fef03fbf03e303f8f0fe3ffcbf3f20ffc833f2003c80cf23cfcbfff2
noncomputable def c870trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffcffff3c0fcf3cf3ff3cf0ff3fcffeffff80ffef0ffbf3fe33ff833cf
noncomputable def c870tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c870trl c870trr
noncomputable def c870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c870tl c870tr
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c870t⟩
theorem c870tll_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tll.values = true := by
  decide +kernel
theorem c870tlr_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tlr.values = true := by
  decide +kernel
theorem c870tl_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c870tll c870tlr (by decide +kernel) c870tll_closed c870tlr_closed
theorem c870trl_closed : every (GhostNGram.checkLocal c870M c870S 2) c870trl.values = true := by
  decide +kernel
theorem c870trr_closed : every (GhostNGram.checkLocal c870M c870S 2) c870trr.values = true := by
  decide +kernel
theorem c870tr_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c870trl c870trr (by decide +kernel) c870trl_closed c870trr_closed
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 2) c870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c870tl c870tr (by decide +kernel) c870tl_closed c870tr_closed
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 7733231587
noncomputable def c871tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc40c31ff0c7ff310fff00031000000f000cff3f031
noncomputable def c871tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3cf0fe3f3f8fffe3f0c8ff320c0f43c3d3c0c800f2
noncomputable def c871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c871tl c871tr
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c871t⟩
theorem c871tl_closed : every (GhostNGram.checkLocal c871M c871S 2) c871tl.values = true := by
  decide +kernel
theorem c871tr_closed : every (GhostNGram.checkLocal c871M c871S 2) c871tr.values = true := by
  decide +kernel
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 2) c871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c871tl c871tr (by decide +kernel) c871tl_closed c871tr_closed
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 9013231587
noncomputable def c872tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c4fffcffff000310cff0f3fc00000f0fcfc3f3f3fc
noncomputable def c872tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fff7f0fd3cff7f3fd3fcf7ff3d0c0f40f3d0fcf4f0fd
noncomputable def c872tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c872tll c872tlr
noncomputable def c872trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0f83ff23ffcbfff20cfc8f3f23c0c800f2033cbf3f2
noncomputable def c872trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3c0fcf0ff3cffcf0cf3cf3cffc3fbf3feffffbf3cf
noncomputable def c872tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c872trl c872trr
noncomputable def c872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c872tl c872tr
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c872t⟩
theorem c872tll_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tll.values = true := by
  decide +kernel
theorem c872tlr_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tlr.values = true := by
  decide +kernel
theorem c872tl_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c872tll c872tlr (by decide +kernel) c872tll_closed c872tlr_closed
theorem c872trl_closed : every (GhostNGram.checkLocal c872M c872S 2) c872trl.values = true := by
  decide +kernel
theorem c872trr_closed : every (GhostNGram.checkLocal c872M c872S 2) c872trr.values = true := by
  decide +kernel
theorem c872tr_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c872trl c872trr (by decide +kernel) c872trl_closed c872trr_closed
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 2) c872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c872tl c872tr (by decide +kernel) c872tl_closed c872tr_closed
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 14133231587
noncomputable def c873t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff3c0c800f23c3fbf0310000033fc000c4303d
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c873t⟩
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 2) c873t.values = true := by
  decide +kernel
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 15413231587
noncomputable def c874t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcf032003c8f0fefc0c4303d0000033fc000c433fd
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c874t⟩
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 2) c874t.values = true := by
  decide +kernel
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 20533231587
noncomputable def c875tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b52f9adf50ed4c56b7d43b5335adf50ed4962b7d4000e02c5ed0003adf37b40000000040000045f3100000137cc400ed4ad6b7d4
noncomputable def c875tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xed4be6facd3b5315beb34ed4cd6facd3b5258beb34003be6269500000008a040003e62281000e0009a54ed4ad6facd
noncomputable def c875tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019115209345) c875tll c875tlr
noncomputable def c875trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6a6a58ad6f9a9aad6b5be6a6b15ad6f9a9acd6b5be01db17cd228076cdf348a00013114e08076800048a01dab7cd22807680058a6
noncomputable def c875trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x76cd6f9a70000f9be67c076ad6f9a701db15be69da9acdf35be6a6a02c56f9a9aadf35be6a6b17cd6f8000162f99f
noncomputable def c875tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1828245124542) c875trl c875trr
noncomputable def c875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283522) c875tl c875tr
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x26f9c5f35be602c5f37962f9adf15bd6b7be6b2c5735ae2b5ad6b000af9880010000), (unpackWindows 4 3 5 0x1da76a40038000), c875t⟩
theorem c875tll_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tll.values = true := by
  decide +kernel
theorem c875tlr_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tlr.values = true := by
  decide +kernel
theorem c875tl_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019115209345) c875tll c875tlr (by decide +kernel) c875tll_closed c875tlr_closed
theorem c875trl_closed : every (GhostNGram.checkLocal c875M c875S 2) c875trl.values = true := by
  decide +kernel
theorem c875trr_closed : every (GhostNGram.checkLocal c875M c875S 2) c875trr.values = true := by
  decide +kernel
theorem c875tr_closed : every (GhostNGram.checkLocal c875M c875S 2) c875tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1828245124542) c875trl c875trr (by decide +kernel) c875trl_closed c875trr_closed
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 2) c875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283522) c875tl c875tr (by decide +kernel) c875tl_closed c875tr_closed
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 21813231587
noncomputable def c876t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ffcf3fe3fff80ff23c0c800f23c3f833fd03fc4303d000c400000cff03ffcfc0c43ffd
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c876t⟩
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 2) c876t.values = true := by
  decide +kernel
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 23093231587
noncomputable def c877t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff3cff8fffe03fc8f032003c8f0fe0cff7f0310c0f43ffc0000033fc000c43ffd
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c877t⟩
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 2) c877t.values = true := by
  decide +kernel
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 1342831227
noncomputable def c878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc3130f7c3dc330031000000c0333031
noncomputable def c878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3ccfec3c8cf2f3cbcfe
noncomputable def c878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c878tl c878tr
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c878t⟩
theorem c878tl_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tl.values = true := by
  decide +kernel
theorem c878tr_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tr.values = true := by
  decide +kernel
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 1) c878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c878tl c878tr (by decide +kernel) c878tl_closed c878tr_closed
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 1342831247
noncomputable def c879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c803d30f7c3d00c703100000ccc333c31
noncomputable def c879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcff3c8cfe03cb0f233cbcfe
noncomputable def c879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c879tl c879tr
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c879t⟩
theorem c879tl_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tl.values = true := by
  decide +kernel
theorem c879tr_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tr.values = true := by
  decide +kernel
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c879tl c879tr (by decide +kernel) c879tl_closed c879tr_closed
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 1342831287
noncomputable def c880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8c3df0f7c3200c703100000ccc333c31
noncomputable def c880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3fcfe33cbcf233f800f
noncomputable def c880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c880tl c880tr
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c880t⟩
theorem c880tl_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tl.values = true := by
  decide +kernel
theorem c880tr_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tr.values = true := by
  decide +kernel
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c880tl c880tr (by decide +kernel) c880tl_closed c880tr_closed
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 1342831327
noncomputable def c881tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33300ccc300cc0c00f000000c00f003f00
noncomputable def c881tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf403d30f7c3dfcc7cf1cf30031f0c7ff1
noncomputable def c881tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c881tll c881tlr
noncomputable def c881trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f80f2f3cbff2f0c8f32f3f7ffd30cbf32
noncomputable def c881trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3fffe33fbcfe3ff8ccf
noncomputable def c881tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c881trl c881trr
noncomputable def c881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c881tl c881tr
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c881t⟩
theorem c881tll_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tll.values = true := by
  decide +kernel
theorem c881tlr_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tlr.values = true := by
  decide +kernel
theorem c881tl_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c881tll c881tlr (by decide +kernel) c881tll_closed c881tlr_closed
theorem c881trl_closed : every (GhostNGram.checkLocal c881M c881S 1) c881trl.values = true := by
  decide +kernel
theorem c881trr_closed : every (GhostNGram.checkLocal c881M c881S 1) c881trr.values = true := by
  decide +kernel
theorem c881tr_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c881trl c881trr (by decide +kernel) c881trl_closed c881trr_closed
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c881tl c881tr (by decide +kernel) c881tl_closed c881tr_closed
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 1342831427
noncomputable def c882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7031f0c4c3d03f30fc0003c0030f0031
noncomputable def c882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcff3c8cfe03cb0f233cbcfe
noncomputable def c882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c882tl c882tr
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c882t⟩
theorem c882tl_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tl.values = true := by
  decide +kernel
theorem c882tr_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tr.values = true := by
  decide +kernel
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c882tl c882tr (by decide +kernel) c882tl_closed c882tr_closed
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 1342831447
noncomputable def c883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f0c4c3df0f403100000fcc3f3031
noncomputable def c883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3ccfec3c8cf2f3cbcfe
noncomputable def c883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c883tl c883tr
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c883t⟩
theorem c883tl_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tl.values = true := by
  decide +kernel
theorem c883tr_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tr.values = true := by
  decide +kernel
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c883tl c883tr (by decide +kernel) c883tl_closed c883tr_closed
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 1342831467
noncomputable def c884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c80f230f7c3d30c8031c0c40fc000003cc3f3c31
noncomputable def c884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf0f3f3cf33fbcfe33cbcf230f80cf
noncomputable def c884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c884tl c884tr
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c884t⟩
theorem c884tl_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tl.values = true := by
  decide +kernel
theorem c884tr_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tr.values = true := by
  decide +kernel
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c884tl c884tr (by decide +kernel) c884tl_closed c884tr_closed
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 1342831527
noncomputable def c885tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f303cccf00fc0f00fc00000cc0f303fc0
noncomputable def c885tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf7ff130f7c3d0cc7f31cff0031f0c7cf1
noncomputable def c885tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c885tll c885tlr
noncomputable def c885trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc8cf2f3c8ff2f0cbf32fcf7cfdfff40f2
noncomputable def c885trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcf3ffbffefcf8cfef3f8ccf
noncomputable def c885tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c885trl c885trr
noncomputable def c885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c885tl c885tr
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c885t⟩
theorem c885tll_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tll.values = true := by
  decide +kernel
theorem c885tlr_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tlr.values = true := by
  decide +kernel
theorem c885tl_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c885tll c885tlr (by decide +kernel) c885tll_closed c885tlr_closed
theorem c885trl_closed : every (GhostNGram.checkLocal c885M c885S 1) c885trl.values = true := by
  decide +kernel
theorem c885trr_closed : every (GhostNGram.checkLocal c885M c885S 1) c885trr.values = true := by
  decide +kernel
theorem c885tr_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c885trl c885trr (by decide +kernel) c885trl_closed c885trr_closed
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c885tl c885tr (by decide +kernel) c885tl_closed c885tr_closed
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 1342831567
noncomputable def c886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c80f2f0f4cfdf3f4031f0c40fc000303cc3f0c3d
noncomputable def c886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3fc3e33f8ff2f3c83f2ffcbcfe
noncomputable def c886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c886tl c886tr
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c886t⟩
theorem c886tl_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tl.values = true := by
  decide +kernel
theorem c886tr_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tr.values = true := by
  decide +kernel
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c886tl c886tr (by decide +kernel) c886tl_closed c886tr_closed
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 2622831207
noncomputable def c887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c80f203f70fd30c803d30f70310000031f0c7c3d
noncomputable def c887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf0f3f3cf33fbcfe33cbcf230f80cf
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c887t⟩
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tl.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 1) c887tr.values = true := by
  decide +kernel
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 5246831207
noncomputable def c888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbc3203cb0f2f0c4c3d0000031c0c7c3d
noncomputable def c888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf003c0cf33fbcfe000f0cf
noncomputable def c888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c888tl c888tr
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c888t⟩
theorem c888tl_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tl.values = true := by
  decide +kernel
theorem c888tr_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tr.values = true := by
  decide +kernel
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c888tl c888tr (by decide +kernel) c888tl_closed c888tr_closed
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 5566831207
noncomputable def c889tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f2fc0c800f2fc0f7303d3c0f4f032fc0c4c031f00c40031000030000c00c4303d
noncomputable def c889tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cfccf3cf3cff033f000f3033c33cffc3fbf0f23c3fb30f2f03c830f23c3c80003
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c889t⟩
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tl.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tr.values = true := by
  decide +kernel
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 2) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 5886831207
noncomputable def c890tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c80f230f7c3d30cbc3100f40310000c00c0c703d
noncomputable def c890tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3c033003ccfe33cbcf2f3f80cf
noncomputable def c890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c890tl c890tr
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c890t⟩
theorem c890tl_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tl.values = true := by
  decide +kernel
theorem c890tr_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tr.values = true := by
  decide +kernel
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 1) c890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c890tl c890tr (by decide +kernel) c890tl_closed c890tr_closed
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 6206831207
noncomputable def c891tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cc40331c0cc4c331000c700310000000c0c0303f031
noncomputable def c891tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c8f032fc0c800f2cccf4f33dcc0f7f03d0ccf7f33d
noncomputable def c891tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c891tll c891tlr
noncomputable def c891trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3cbccf20f3cb3cf2033cb0cf2f03c8f0f2fc3c8ccf2
noncomputable def c891trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3c33cfccf3cf3cfc003cc0cf3c3fbf0fe000cfc0cf
noncomputable def c891tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c891trl c891trr
noncomputable def c891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c891tl c891tr
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c891t⟩
theorem c891tll_closed : every (GhostNGram.checkLocal c891M c891S 2) c891tll.values = true := by
  decide +kernel
theorem c891tlr_closed : every (GhostNGram.checkLocal c891M c891S 2) c891tlr.values = true := by
  decide +kernel
theorem c891tl_closed : every (GhostNGram.checkLocal c891M c891S 2) c891tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c891tll c891tlr (by decide +kernel) c891tll_closed c891tlr_closed
theorem c891trl_closed : every (GhostNGram.checkLocal c891M c891S 2) c891trl.values = true := by
  decide +kernel
theorem c891trr_closed : every (GhostNGram.checkLocal c891M c891S 2) c891trr.values = true := by
  decide +kernel
theorem c891tr_closed : every (GhostNGram.checkLocal c891M c891S 2) c891tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c891trl c891trr (by decide +kernel) c891trl_closed c891trr_closed
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 2) c891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c891tl c891tr (by decide +kernel) c891tl_closed c891tr_closed
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part077
