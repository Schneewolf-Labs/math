import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c310M : Machine 4 := unpackMachine4 151180677
noncomputable def c310tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d28f9c4000af8be710002b28f9c4000b1a3e71166c80039c400000000600c828000180000a0001630abb818f9c4
noncomputable def c310tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xab30071ca100011a3e254000528f8950156c7c6e6566400038950000000ca0400045f1281000147c4a040003e2f895
noncomputable def c310tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1538672034433) c310tll c310tlr
noncomputable def c310trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x558000302000b4a51f34055b28f8dd2acc063e394002b2947cd59b20031f34abb81947cd000af8d1f34002c6947cd
noncomputable def c310trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2acc000100c059c694a3e01674a528f8059be34a3e5de600328f8059d1f1a3e016606528f8059b294a3e
noncomputable def c310tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 934558041614) c310trl c310trr
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 757012397) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x294a46946528f8d00ca51f1a51f1a3d947be2f031e00300018000), (unpackWindows 7 3 5 0xb364abb80ab599055980028000), c310t⟩
theorem c310tll_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tll.values = true := by
  decide +kernel
theorem c310tlr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tlr.values = true := by
  decide +kernel
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1538672034433) c310tll c310tlr (by decide +kernel) c310tll_closed c310tlr_closed
theorem c310trl_closed : every (GhostNGram.checkLocal c310M c310S 2) c310trl.values = true := by
  decide +kernel
theorem c310trr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310trr.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 934558041614) c310trl c310trr (by decide +kernel) c310trl_closed c310trr_closed
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 2) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 757012397) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 154380677
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff1c3c43f1cfc7cfc00c4c3c00c0c3033f00f1
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c00f00e303bc0e300bc02c3f4002c00800e
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 163980677
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc73f103c7ffc00c70f1f3f3c3c33f3c3000c0c3030f0ffc
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffb003f0fbffdf00bcfecff7cfd0ff70fdffc40fd33f4ffd
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 167180677
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff10fc73f103c4031f0c70f13ff0cfcf3f3c3000c0c3030f3ffc
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffb003f0fbffdf00bcfecff7cfd0ff70fdf0f40fd33f4ffd
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 170380677
noncomputable def c314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4cfc00c0c3030f3cfc
noncomputable def c314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc02f0f80fdcfc4ff1ffc70fd
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c314t⟩
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tl.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tr.values = true := by
  decide +kernel
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 173580677
noncomputable def c315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4cfc00c0c3030f3cfc
noncomputable def c315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f00bc3ec00c0fdcfc4ff1ffc70fd
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c315t⟩
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tl.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tr.values = true := by
  decide +kernel
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 179980677
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4cfc00c0c3030f3cfc
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc02f0f80fdcfc4ff1ffc70fd
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 183180677
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f13fc70f100c40f10fc7cfc3ff0c3c00c0c3033f3ffc
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffec00fc3efff7c02f3f83fdcff4cfd03f70fdf3f4ffd
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 1408788677
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f4c3c00c0c3000f0031
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f003033cfc2f0083c2cf0bfc2
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 2688788677
noncomputable def c319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00803d03f70fd00c40f100c0c3030f30f1
noncomputable def c319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc00c00f033cfc2c3083c2cf0bfc2
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c319t⟩
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tl.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tr.values = true := by
  decide +kernel
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 5248788677
noncomputable def c320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02c3c40fdc3f403100c0c3030f00f1
noncomputable def c320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033c003cf08fc2ff0b003
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c320t⟩
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tl.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tr.values = true := by
  decide +kernel
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 10368788677
noncomputable def c321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0b302c00b0fd000bc0200f40f1c3c4c3c00c0c3000c40fd
noncomputable def c321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfc30f003030c00fff0b3c23f0b0c2fc080c20f08003
noncomputable def c321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c321tl c321tr
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c321t⟩
theorem c321tl_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tl.values = true := by
  decide +kernel
theorem c321tr_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tr.values = true := by
  decide +kernel
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c321tl c321tr (by decide +kernel) c321tl_closed c321tr_closed
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 11648788677
noncomputable def c322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf080fdc3f7c0200c40f100c0c3030f30f1
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf3c0ff03033c3033f0bfc2c00f303
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c322t⟩
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tl.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 14208788677
noncomputable def c323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff00303fcfc20f0b3c2ff0b0fdc3c40fd00c403030c0c3c03c7c02
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c323t⟩
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  decide +kernel
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 18048788677
noncomputable def c324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f403100c0c3030f3031
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff00cc3f03fffc20f0b3c23f0b003
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c324t⟩
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tl.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 23168788677
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff00303fcfc20f0b3c2ff0b0fdc3c40fd00c403030c0c3c03c7c02
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 24448788677
noncomputable def c326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf080fdc3f7c0200c40f100c0c3030f30f1
noncomputable def c326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff3f0ffc303fc3c33f0bfc2c00f3c3
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c326t⟩
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tl.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tr.values = true := by
  decide +kernel
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 128796677
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0ffc30f0fc02c00f3c303f40f1c3c4c3c00c0c3000c70fd
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 435868677
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc7ffc03c7cfc30f0cfc3ff0ff0f3c03f003c003030c3c3033c3ff0
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00f3fefffbcfe03fb0fe0ffb03ef00803e3f34ccdf3343cdff37c3e
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 24704676677
noncomputable def c329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccd03c4f3cfcf00cd30f0f30fcc3c3000c0c300cc033c
noncomputable def c329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfc03f330fcc3c0ff303030fcc2fc08cc2c00f0c3
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c329t⟩
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tl.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tr.values = true := by
  decide +kernel
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 1664692677
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3003f30c2f000cf0020c33730cd0c30800f100cf0c33c0c0f00030c00c0f030cc0f0c0f1
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3300), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 2) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 2944692677
noncomputable def c331tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0c330f0cc0303cfc0c00330000c030303c0c30330
noncomputable def c331tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c70031003c700f1cccf0f33c30cf3c33c0ccf3f33c
noncomputable def c331tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197436) c331tll c331tlr
noncomputable def c331trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33400cdc033430cdcf3c4fcf1333c7ccf10f3c7fcf1
noncomputable def c331trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00ffc30bc0033003f30c2fc334f0020c308f0c2
noncomputable def c331tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c331trl c331trr
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c331t⟩
theorem c331tll_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tll.values = true := by
  decide +kernel
theorem c331tlr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tlr.values = true := by
  decide +kernel
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197436) c331tll c331tlr (by decide +kernel) c331tll_closed c331tlr_closed
theorem c331trl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331trl.values = true := by
  decide +kernel
theorem c331trr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331trr.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c331trl c331trr (by decide +kernel) c331trl_closed c331trr_closed
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 2) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 4224692677
noncomputable def c332tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cccc0f30fcc3c3000c303030c0330
noncomputable def c332tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc3c4cf1f3c7f3c0cf333c3cf00f1
noncomputable def c332tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c332tll c332tlr
noncomputable def c332trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc2fc080c2330bc023337ccd0008302
noncomputable def c332trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f003f00f0c3c0c3c00c303cc0f0c3
noncomputable def c332tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c332trl c332trr
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c332t⟩
theorem c332tll_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tll.values = true := by
  decide +kernel
theorem c332tlr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tlr.values = true := by
  decide +kernel
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c332tll c332tlr (by decide +kernel) c332tll_closed c332tlr_closed
theorem c332trl_closed : every (GhostNGram.checkLocal c332M c332S 1) c332trl.values = true := by
  decide +kernel
theorem c332trr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332trr.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c332trl c332trr (by decide +kernel) c332trl_closed c332trr_closed
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 5504692677
noncomputable def c333tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cc3c3000c303030c0330
noncomputable def c333tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c4f3cf0f033cccf3f3c
noncomputable def c333tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c333tll c333tlr
noncomputable def c333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3f0c3c03f303c00c303030fcc2fc08cc2f3340cdc334ccdf008003
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c333t⟩
theorem c333tll_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tll.values = true := by
  decide +kernel
theorem c333tlr_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tlr.values = true := by
  decide +kernel
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c333tll c333tlr (by decide +kernel) c333tll_closed c333tlr_closed
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tr.values = true := by
  decide +kernel
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 8064692677
noncomputable def c334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c03c4c3c0cf0f3c0cc0f3000c0c30f0c3f30
noncomputable def c334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fcc3f003cc0f0c3fc08cc23337ccdf00bcc2
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c334t⟩
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tl.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tr.values = true := by
  decide +kernel
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 9344692677
noncomputable def c335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c7c310cf0f3cfcf0f30fcc3c3000c0c300cc0c3c
noncomputable def c335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f30fc00f303c30ff02330bccd0334ccdf00bcc2
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c335t⟩
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tl.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tr.values = true := by
  decide +kernel
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 10624692677
noncomputable def c336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c40cd0cf0f3cfcf0f30fcc3c3000c0c300cc0c3c
noncomputable def c336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fcc3f003cc0f0c3fc08cc2f334c02f00bcc2
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c336t⟩
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tl.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tr.values = true := by
  decide +kernel
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 11904692677
noncomputable def c337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c40cd3cf3c3c0cf3f3c00f0f30fcc3c3000c0c300cc0c3c
noncomputable def c337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc03f30fcc0cc03f00f0c3f30bf02330bc02f334c023c0b003
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c337t⟩
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tl.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tr.values = true := by
  decide +kernel
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 14464692677
noncomputable def c338tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15799eaf40008e67abd08d1a0003280055ce7abd0002339eaf4000022ee8940001abba250002800058c000000006000006aee180000babb96300558008b98
noncomputable def c338tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5dc3281000a045dcb574680199e88d1a00667a000000032818d1b99ce7a174683339e85d1b39ce7a2346ce739e85d1b99ce7a234683339e8
noncomputable def c338tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2285087696) c338tll c338tlr
noncomputable def c338trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5580003020022045e8e811a0019d3500013d5dd140006757745046999cf4d4aba0333d352ae939cf4d411a4e73d352ae999cf4d411a0333d35
noncomputable def c338trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaba033a6df04680ce9b7c11a4e7a6df2ae999e9b7c11a667a6df2acc000100c11a00086df00233d5e8e8055e757a3a00239d5e8e8aba4e7a6df
noncomputable def c338tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23034427962) c338trl c338trr
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 754284333) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x33accf539e800ce7579eae045c199e6739ce7abb80040000), (unpackWindows 6 3 5 0x11a1574002202ac0028000), c338t⟩
theorem c338tll_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tll.values = true := by
  decide +kernel
theorem c338tlr_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tlr.values = true := by
  decide +kernel
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2285087696) c338tll c338tlr (by decide +kernel) c338tll_closed c338tlr_closed
theorem c338trl_closed : every (GhostNGram.checkLocal c338M c338S 2) c338trl.values = true := by
  decide +kernel
theorem c338trr_closed : every (GhostNGram.checkLocal c338M c338S 2) c338trr.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23034427962) c338trl c338trr (by decide +kernel) c338trl_closed c338trr_closed
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 2) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 754284333) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 15744692677
noncomputable def c339t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf000cc03f0c30b30cd3c00b30c2003c4c33ccc0c4303c000c0f03000cf030cd
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3300), c339t⟩
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 2) c339t.values = true := by
  decide +kernel
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 17024692677
noncomputable def c340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c40f1c3c4f3c0cf333cfcf0c3c3cc3f300cc003030c3c30ccc3c3c
noncomputable def c340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333fc30f03fc00ccc2f30b3033c08c02f008ccd03370cdf337f02
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c340t⟩
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tl.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tr.values = true := by
  decide +kernel
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 18304692677
noncomputable def c341tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303c3cc3f3000f033000c0c30f0c3330
noncomputable def c341tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c4f3cf0f033cccf3f3c
noncomputable def c341tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c341tll c341tlr
noncomputable def c341trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc2f008f02fc0bccd03370cd3334c02
noncomputable def c341trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfccc3c0fcf03c00cc03cc0f0c3
noncomputable def c341tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c341trl c341trr
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c341t⟩
theorem c341tll_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tll.values = true := by
  decide +kernel
theorem c341tlr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tlr.values = true := by
  decide +kernel
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c341tll c341tlr (by decide +kernel) c341tll_closed c341tlr_closed
theorem c341trl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341trl.values = true := by
  decide +kernel
theorem c341trr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341trr.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c341trl c341trr (by decide +kernel) c341trl_closed c341trr_closed
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 20864692677
noncomputable def c342tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3033c033000c0c30f0c0f30
noncomputable def c342tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f10334f3cffc0c3c0cf3f3c
noncomputable def c342tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c342tll c342tlr
noncomputable def c342trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f08cc2f30bc020f34fcdff37f02
noncomputable def c342trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff33fc3ff3c3c00f303c30f03f
noncomputable def c342tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c342trl c342trr
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c342t⟩
theorem c342tll_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tll.values = true := by
  decide +kernel
theorem c342tlr_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tlr.values = true := by
  decide +kernel
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c342tll c342tlr (by decide +kernel) c342tll_closed c342tlr_closed
theorem c342trl_closed : every (GhostNGram.checkLocal c342M c342S 1) c342trl.values = true := by
  decide +kernel
theorem c342trr_closed : every (GhostNGram.checkLocal c342M c342S 1) c342trr.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c342trl c342trr (by decide +kernel) c342trl_closed c342trr_closed
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 22144692677
noncomputable def c343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf133c4f3cf0f033cfcf0f30fcc3c3000c0c300cc0c3c
noncomputable def c343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0ff33fc00f303c30ff02330bccd0334ccdf00bcc2
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c343t⟩
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tl.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tr.values = true := by
  decide +kernel
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 23424692677
noncomputable def c344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c03c4c3c0cf0f3c0cc0f3000c0c30f0c3f30
noncomputable def c344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303fccff003cc0f0c3fc08cc23337ccdf00bcc2
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c344t⟩
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tl.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tr.values = true := by
  decide +kernel
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 24704692677
noncomputable def c345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c40cd0cf0f3cfcf0f30fcc3c3000c0c300cc0c3c
noncomputable def c345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0ff33fc30ccc3f30fcc2c00ff02f337c02330b303
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c345t⟩
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tl.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tr.values = true := by
  decide +kernel
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 387908677
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f1003c4f0f13c3f3f03c0c3f3f0fcf03c000f0303c0f030000c3c030fc0c0303c
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0033cc3bf30e00c38f00efc038330e3c008f0cdfc337f3f10cfc4f3f10c337f002
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 2) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 2) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 2) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 391108677
noncomputable def c347t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf000cf00200c3800f1000c0f0300c0f030cd
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c347t⟩
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 2) c347t.values = true := by
  decide +kernel
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 403908677
noncomputable def c348tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd0c0f03c3c003c4fc30000c0f030030c0f330
noncomputable def c348tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccc3f300fc303f030c030e3c008fc023cc0bc003
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c348t⟩
theorem c348tl_closed : every (GhostNGram.checkLocal c348M c348S 2) c348tl.values = true := by
  decide +kernel
theorem c348tr_closed : every (GhostNGram.checkLocal c348M c348S 2) c348tr.values = true := by
  decide +kernel
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 2) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 410308677
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3343c3c003c430cd3f0c0f330000c0f030030c0303c
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf330c0303f0c0fc0c300c3bc00303008fc023cc0bcc03
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 2) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 2) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 2) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 413508677
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccd0f0f000f10c334f330000c0f0303f0c0303c
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccc3f300fc303f030fc0033f008f30200c380c03
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 2) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 423108677
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c400f10c3c4f0f10c0f0f03c000c0f030fc0c3f03c
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0030ccf8f33efccfbf0023c337f0cd3c008033e
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 2) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 435908677
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfbc0033c0f830cd3c008033e003c430fc0f3f00cf0000c0f0300c0f003f1
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 2) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 2944716677
noncomputable def c353t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3cf002f000c00f1000c0f0300c0f030cd
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c353t⟩
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 2) c353t.values = true := by
  decide +kernel
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 4224716677
noncomputable def c354tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303c30f0f30fcc003cf0c033000c303030c3330
noncomputable def c354tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdc3c4cf13cf3f3c03c7cf1
noncomputable def c354tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c354tll c354tlr
noncomputable def c354trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30030c0f0c2f3080033c0bf02300bc020c080c2
noncomputable def c354trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0fc30c00f3c0ff03030f00f
noncomputable def c354tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c354trl c354trr
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c354t⟩
theorem c354tll_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tll.values = true := by
  decide +kernel
theorem c354tlr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tlr.values = true := by
  decide +kernel
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c354tll c354tlr (by decide +kernel) c354tll_closed c354tlr_closed
theorem c354trl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354trl.values = true := by
  decide +kernel
theorem c354trr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354trr.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c354trl c354trr (by decide +kernel) c354trl_closed c354trr_closed
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 5504716677
noncomputable def c355tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f0f30fcc003cf0c033000c303030c3330
noncomputable def c355tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd33c7cf103340f1f0f0f3cfcf30f1
noncomputable def c355tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c355tll c355tlr
noncomputable def c355trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f308003c00cf02f334c02f00bf02
noncomputable def c355trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3f0c33c0ff03030f00f
noncomputable def c355tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c355trl c355trr
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c355t⟩
theorem c355tll_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tll.values = true := by
  decide +kernel
theorem c355tlr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tlr.values = true := by
  decide +kernel
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c355tll c355tlr (by decide +kernel) c355tll_closed c355tlr_closed
theorem c355trl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355trl.values = true := by
  decide +kernel
theorem c355trr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355trr.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c355trl c355trr (by decide +kernel) c355trl_closed c355trr_closed
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 8064716677
noncomputable def c356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccdf3340f1f0f0f3c0337f3000f3c3000c0c303cc0c3c
noncomputable def c356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30fc30f00fcc3f0030c0ff02f008f02f30b303
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c356t⟩
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tl.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tr.values = true := by
  decide +kernel
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 9344716677
noncomputable def c357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3337c0d033400df0c40f1303403130f0f3c3cc003030c3c30fcc0c31
noncomputable def c357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3f30f3c3fc0fc03cc0f0c3f0c30c0f303000fc02fc0bcc2c00c00f
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c357t⟩
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tl.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tr.values = true := by
  decide +kernel
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 10624716677
noncomputable def c358tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3343c3c003c430cd3f0c0f330000c0f030030c0303c
noncomputable def c358tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fc303f030fccc3f000fcc0303008fc023cc080303
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c358t⟩
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tl.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tr.values = true := by
  decide +kernel
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 2) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 11904716677
noncomputable def c359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c08c02f008ccd03c40cdf337c3c00f0c3c3cc003030c3c30fcc0f3c
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3f30f3c3fc0fc03cc0f0c3f0c30c0f303300fcc2000f003f00c00f
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c359t⟩
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tl.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 14464716677
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf10c3343cf00c0f03c3c3f0c0ff30000c0f030030c030f0
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc0f03f3c0fc3c33fc0bc00300f34f0023f00bcc03
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 2) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 15744716677
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c400f10c3c4f0f10c0f0f03c000c0f030fc0c3f03c
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33f00cfc333f3ccfff0023c337f0cd3c00bc003
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 2) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 17024716677
noncomputable def c362tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cfcc003cc0f3c3000c303030c0f30
noncomputable def c362tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc337cf103370f13cf3f3c03c4cf1
noncomputable def c362tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c362tll c362tlr
noncomputable def c362trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303330bcc2c00cf02f334c02f00bf02
noncomputable def c362trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cff03f3c0ff03c30c33f
noncomputable def c362tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c362trl c362trr
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c362t⟩
theorem c362tll_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tll.values = true := by
  decide +kernel
theorem c362tlr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tlr.values = true := by
  decide +kernel
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c362tll c362tlr (by decide +kernel) c362tll_closed c362tlr_closed
theorem c362trl_closed : every (GhostNGram.checkLocal c362M c362S 1) c362trl.values = true := by
  decide +kernel
theorem c362trr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362trr.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c362trl c362trr (by decide +kernel) c362trl_closed c362trr_closed
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 18304716677
noncomputable def c363tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f003cc0f0c3cf0c0f3000c303030c3f30
noncomputable def c363tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337cf103370cd03c70f1ccf0f3cfcf0cf1
noncomputable def c363tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c363tll c363tlr
noncomputable def c363trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0f003300c303fc08cc2300bc023c0bcc2
noncomputable def c363trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cffcc3fc0f0c3330f03f
noncomputable def c363tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c363trl c363trr
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c363t⟩
theorem c363tll_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tll.values = true := by
  decide +kernel
theorem c363tlr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tlr.values = true := by
  decide +kernel
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c363tll c363tlr (by decide +kernel) c363tll_closed c363tlr_closed
theorem c363trl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363trl.values = true := by
  decide +kernel
theorem c363trr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363trr.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c363trl c363trr (by decide +kernel) c363trl_closed c363trr_closed
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 22144716677
noncomputable def c364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf103340f13cf3f3c33c7f3030f3c3000c0c303cc3c3c
noncomputable def c364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33fc30f03fccff0030c0ff02f337c02f30b303
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c364t⟩
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tl.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tr.values = true := by
  decide +kernel
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 23424716677
noncomputable def c365t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f3c0080cc2f000c00f1000c0f0300c0f030cd
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c365t⟩
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 2) c365t.values = true := by
  decide +kernel
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 24704716677
noncomputable def c366tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c03c4c3c0cf0f3c0cc0f3000c0c30f0c3f30
noncomputable def c366tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfc2ff0b003fc08cc23337ccdf00bcc2
noncomputable def c366tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c366tll c366tlr
noncomputable def c366trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcfc3ff0f03ff30c3c3030f0c3330f3c3
noncomputable def c366trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccff3cfff3f03ffcff
noncomputable def c366tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13119) c366trl c366trr
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c366t⟩
theorem c366tll_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tll.values = true := by
  decide +kernel
theorem c366tlr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tlr.values = true := by
  decide +kernel
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c366tll c366tlr (by decide +kernel) c366tll_closed c366tlr_closed
theorem c366trl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366trl.values = true := by
  decide +kernel
theorem c366trr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366trr.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13119) c366trl c366trr (by decide +kernel) c366trl_closed c366trr_closed
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 24704756677
noncomputable def c367tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3c0cf0f3c0cc0f3000c0c30f0c3f30
noncomputable def c367tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00fcc23f0bfc2f00bf0203f4cfdf3f4cc2
noncomputable def c367tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c367tll c367tlr
noncomputable def c367trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fffc3c0fcc3f0f0f3c3c30ccc3f30cfc3
noncomputable def c367trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccff3cfff3f03ffcff
noncomputable def c367tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13119) c367trl c367trr
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c367t⟩
theorem c367tll_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tll.values = true := by
  decide +kernel
theorem c367tlr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tlr.values = true := by
  decide +kernel
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c367tll c367tlr (by decide +kernel) c367tll_closed c367tlr_closed
theorem c367trl_closed : every (GhostNGram.checkLocal c367M c367S 1) c367trl.values = true := by
  decide +kernel
theorem c367trr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367trr.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13119) c367trl c367trr (by decide +kernel) c367trl_closed c367trr_closed
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 387972677
noncomputable def c368tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f0ff0ffc303cf0c03f000c303030c33f0
noncomputable def c368tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c7ffc03c70f10ff33fcc3f0cfcf3f0ffc
noncomputable def c368tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c368tll c368tlr
noncomputable def c368trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff4cfdf3f43fdffc40fd0fc73f13fc70fd
noncomputable def c368trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00fcce3f3bfce303bc0efff4c02f008cce
noncomputable def c368tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c368trl c368trr
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c368t⟩
theorem c368tll_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tll.values = true := by
  decide +kernel
theorem c368tlr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tlr.values = true := by
  decide +kernel
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c368tll c368tlr (by decide +kernel) c368tll_closed c368tlr_closed
theorem c368trl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368trl.values = true := by
  decide +kernel
theorem c368trr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368trr.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c368trl c368trr (by decide +kernel) c368trl_closed c368trr_closed
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 391172677
noncomputable def c369tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0cf000c0c30f0c3cf0
noncomputable def c369tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1fff303103c73fc33f3cfc0ff0ffc
noncomputable def c369tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c369tll c369tlr
noncomputable def c369trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3f4cfdf3f703dcfc4ff1ffc40fd
noncomputable def c369trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003f338fceff3bc0e3ff7ffdf008cce
noncomputable def c369tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c369trl c369trr
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c369t⟩
theorem c369tll_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tll.values = true := by
  decide +kernel
theorem c369tlr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tlr.values = true := by
  decide +kernel
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c369tll c369tlr (by decide +kernel) c369tll_closed c369tlr_closed
theorem c369trl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369trl.values = true := by
  decide +kernel
theorem c369trr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369trr.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c369trl c369trr (by decide +kernel) c369trl_closed c369trr_closed
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 394372677
noncomputable def c370tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f3cfcffc0c3cf0f03f0cfc0c3000c3030f0c0ff0
noncomputable def c370tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc7cf10fc73f103c70f1cff0ffcfff0cf1
noncomputable def c370tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c370tll c370tlr
noncomputable def c370trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c02003bffd000b0020ff73fdc3f4cfdf3f4ffd
noncomputable def c370trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c00f3ce3f3bfce333bccef0380cec3383ce
noncomputable def c370tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c370trl c370trr
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c370t⟩
theorem c370tll_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tll.values = true := by
  decide +kernel
theorem c370tlr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tlr.values = true := by
  decide +kernel
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c370tll c370tlr (by decide +kernel) c370tll_closed c370tlr_closed
theorem c370trl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370trl.values = true := by
  decide +kernel
theorem c370trr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370trr.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c370trl c370trr (by decide +kernel) c370trl_closed c370trr_closed
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 407172677
noncomputable def c371tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f00cf00c0f0f330000c0f0303f0c000f0
noncomputable def c371tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f4003d0c0f400f10c3f03cfc00ff003f1
noncomputable def c371tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c371tll c371tlr
noncomputable def c371trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf038300e3c038fc020c3f43cfd3c008f302
noncomputable def c371trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf330fc303f030fc0033cc3830ce0f33bcc03
noncomputable def c371tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64526) c371trl c371trr
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c371t⟩
theorem c371tll_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tll.values = true := by
  decide +kernel
theorem c371tlr_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tlr.values = true := by
  decide +kernel
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c371tll c371tlr (by decide +kernel) c371tll_closed c371tlr_closed
theorem c371trl_closed : every (GhostNGram.checkLocal c371M c371S 2) c371trl.values = true := by
  decide +kernel
theorem c371trr_closed : every (GhostNGram.checkLocal c371M c371S 2) c371trr.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64526) c371trl c371trr (by decide +kernel) c371trl_closed c371trr_closed
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 2) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 410372677
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3f4f00200ff000f10c3f4f3300c0f00c30000c0f0303f0c03c3c
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0c3f330fcc0300c0fc3030c3383cce3f008f30200c3bc003
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3074) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 2) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3074) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 419972677
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc0fc0c3c00c0c30f0c3c3c
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffec00ccfef3f8ffef3f7c020fc40fd33f7c3e
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 423172677
noncomputable def c374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c40f10ff0ffcfff0c3c33f3c3000c0c300fc3cfc
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffb00333fbcfe3ffbffdf008cfdf0f40fdf3f7c3e
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c374t⟩
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tl.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 426372677
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffc0fc0c3c00c0c30f0c0cfc
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00fcfe3ffbffef00bc3e03f4cfdf3f4cfe
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 435972677
noncomputable def c376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffc0fc0c3c00c0c30f0c0cfc
noncomputable def c376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00fcfe3ffbffef00bc3e03f4cfdf3f4cfe
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c376t⟩
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tl.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tr.values = true := by
  decide +kernel
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 439172677
noncomputable def c377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc40fd3ff3ffc03c4c3c33f3c3000c0c300fc03fc
noncomputable def c377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffec00ccfef3f8ffefff7c02f3f43fd3ff7c3e
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c377t⟩
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  decide +kernel
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 387980677
noncomputable def c378tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc30f3c3cc3f3c3000c303030c303c
noncomputable def c378tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f133c7cf10fc40f1cff0ffcfff30f1
noncomputable def c378tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c378tll c378tlr
noncomputable def c378trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff4cfdffc40fdc3f7cfd
noncomputable def c378trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cfceff38ccef008c0ef03bcce
noncomputable def c378tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c378trl c378trr
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c378t⟩
theorem c378tll_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tll.values = true := by
  decide +kernel
theorem c378tlr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tlr.values = true := by
  decide +kernel
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c378tll c378tlr (by decide +kernel) c378tll_closed c378tlr_closed
theorem c378trl_closed : every (GhostNGram.checkLocal c378M c378S 1) c378trl.values = true := by
  decide +kernel
theorem c378trr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378trr.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c378trl c378trr (by decide +kernel) c378trl_closed c378trr_closed
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 391180677
noncomputable def c379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc7cf10fc70f1c0c40f133c4ffc33f3cfc30f003030c3c30f0f3ffc
noncomputable def c379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003f33bfcef008ffdfff7c0e0ff4cfdf3f40fdffc703dc3f73fd
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c379t⟩
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tl.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tr.values = true := by
  decide +kernel
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 394380677
noncomputable def c380tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff0cfcf3f0ffcf0c0c3c00c303030c3c3c
noncomputable def c380tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd3fc7ff103f43f1c3c4cf1f3c73f1
noncomputable def c380tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c380tll c380tlr
noncomputable def c380trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe000b002f008ffdf3f43fdcff7ffd
noncomputable def c380trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003cf3bfce000fccef0380cec3383ce
noncomputable def c380tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c380trl c380trr
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c380t⟩
theorem c380tll_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tll.values = true := by
  decide +kernel
theorem c380tlr_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tlr.values = true := by
  decide +kernel
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c380tll c380tlr (by decide +kernel) c380tll_closed c380tlr_closed
theorem c380trl_closed : every (GhostNGram.checkLocal c380M c380S 1) c380trl.values = true := by
  decide +kernel
theorem c380trr_closed : every (GhostNGram.checkLocal c380M c380S 1) c380trr.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c380trl c380trr (by decide +kernel) c380trl_closed c380trr_closed
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 407180677
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f43c3d0ccf40ff1003c403f10c0f43cfc0f0f030fc3ccc000303c0c0fc300c0f033fc
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf330fc303f030fc0033c338fccef300cfc0e3cc08f00e3c0080cfd0f3f403fd3f008f30e
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 2) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 410380677
noncomputable def c382tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fd0000830fd003c40ff10f3f4303c0f0f0fc30000c0f0303ccc033fc
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0c3f330fcc03f000c0c03f0c0cf0ce3f3380c0e3f008f3020cc380003
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c382t⟩
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tl.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 2) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 419980677
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc7cfc3ff3ffc30f3c3c00c0c30f0c0cfc
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00fc3ef3fbffe3ff7ffd33f7cfd0ff7c02
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 423180677
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7c3103c43f130f0cfc00c0c30f0c0ffc
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00fc3ef3fbffe3ff7ffd33f7cfd0ff7c02
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 426380677
noncomputable def c385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3ff00f10fc4c3c00c0c30f0c0cfc
noncomputable def c385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003f0fbcfefffbffdf3f43fd3ff7c02
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c385t⟩
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tl.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tr.values = true := by
  decide +kernel
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 435980677
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffcfff00f130f0cfc00c0c30f0c3cfc
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00fc3ef3fbffe3ff7ffd33f7cfd0ff7c02
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 439180677
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3ff00f10fc4c3c00c0c30f0c0cfc
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003f0fbcfefffbffdf3f43fd3ff7c02
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 387988677
noncomputable def c388tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30fd0c3c730f1003c4c0fcf03f300f1003f0303c3c0f0f030000c0c030fc0c300fc
noncomputable def c388tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0033cf3bf3ce0cf38c3cef0f3b33ce00f38300ecc038f0023c3f7f0fdfc00b03ce
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c388t⟩
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tl.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tr.values = true := by
  decide +kernel
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 2) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 394388677
noncomputable def c389t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0030003800ce00f3830fd00008303c000c0f030003c4f002
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c389t⟩
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 2) c389t.values = true := by
  decide +kernel
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 413588677
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fd0c0f03c3c003c4fc30000c0f030030c0ff30
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3c3f300c0f03f3c0c03ce3c008fc023fc0bc003
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 2) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 419988677
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fd3c3f3f0fc003c4303c000c0f030fc0c030fc
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0030cff8f3fefcffbf03efc3f4f0023c0f803fe
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 2) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 423188677
noncomputable def c392t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf000cf00200ff800f1000c0f0300c0f030fd
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c392t⟩
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 2) c392t.values = true := by
  decide +kernel
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 426388677
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc008f0fdfc3f4f0020c0f000f1000c0f030fc0c030fd
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0030cff8f3fefcffbf0fefc0f830fe3c3f803fe
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 2) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 435988677
noncomputable def c394t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0033cff8fffe3c3f830fd3c00803fe003c433fc0fff00ff0000c0f0300c0f00ff1
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c394t⟩
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 2) c394t.values = true := by
  decide +kernel
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 439188677
noncomputable def c395tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f400f103fc433fc000c0f0300c0f03ffc
noncomputable def c395tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf000c0ffe3fff803fe0fff4f0023c3f8f3fe
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c395t⟩
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 2) c395tl.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 2) c395tr.values = true := by
  decide +kernel
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 2) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 2944796677
noncomputable def c396tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x20dd5e6f578a00086dd000add5deb40004f43281000a045deb400801179bd0157a6eaf800558008b98015686eaf80002800058c000000006000005e7a180000b79e96300000003281
noncomputable def c396tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xabc010dd532af0dd3754cabc0117a4f00008bcf50c0006af3d432af0dd5e93cab3000040300008bbe05c055a2f3c6a5e29a6e9b7405580003020157abcf1a80006aef817
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1617627424477) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x179eb4dd21ba6eae045f579a2f36e9a04340040000), (unpackWindows 4 3 5 0x2af002ac0028000), c396t⟩
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tl.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tr.values = true := by
  decide +kernel
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 2) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1617627424477) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 5504796677
noncomputable def c397tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf333cfcc0c3cf0f0330ccc0c3000c3030f0c0f30
noncomputable def c397tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c02fc0b0fd33f7cfd33c7cf1fcf00f1c3c40fd
noncomputable def c397tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c397tll c397tlr
noncomputable def c397trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3cf0f303030f0c3000f003f308fc2ff08303
noncomputable def c397trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf0f3f3cf0c3f30fff0c00fc03c0cf
noncomputable def c397tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4035) c397trl c397trr
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c397t⟩
theorem c397tll_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tll.values = true := by
  decide +kernel
theorem c397tlr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tlr.values = true := by
  decide +kernel
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c397tll c397tlr (by decide +kernel) c397tll_closed c397tlr_closed
theorem c397trl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397trl.values = true := by
  decide +kernel
theorem c397trr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397trr.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4035) c397trl c397trr (by decide +kernel) c397trl_closed c397trr_closed
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 8064796677
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0bcfdf0080fdfcf00f133f433cfcc0c3c0cc003030c3c303cc0f3c
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcfc33f00fcc3c3cf0f0f303c30ffc2f308fc2c00f3c3
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 9344796677
noncomputable def c399tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff030f0cf0f3c0ff00cc0f3000c0c30f0c3f30
noncomputable def c399tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f433d3cf7f3d3cc7f3130c7c310cc40f1
noncomputable def c399tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c399tll c399tlr
noncomputable def c399trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c30ffc2c00f303f00bf020ff4ffdfff7cc2
noncomputable def c399trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cf033f0cfcf0f00fcc3cccf
noncomputable def c399tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c399trl c399trr
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c399t⟩
theorem c399tll_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tll.values = true := by
  decide +kernel
theorem c399tlr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tlr.values = true := by
  decide +kernel
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c399tll c399tlr (by decide +kernel) c399tll_closed c399tlr_closed
theorem c399trl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399trl.values = true := by
  decide +kernel
theorem c399trr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399trr.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c399trl c399trr (by decide +kernel) c399trl_closed c399trr_closed
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 10624796677
noncomputable def c400tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c3fcc0303c0f0f0f330000c0f0303f0c00f30
noncomputable def c400tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c08fc023cc083cfd003c40cf10c3f4f002
noncomputable def c400tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16188) c400tll c400tlr
noncomputable def c400trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccc3f0c0fcf03f030fc0033c308fcc23cf0bcc03
noncomputable def c400trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fc0cff333fc30ff0f0fc00ff303fcf0f
noncomputable def c400tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 963) c400trl c400trr
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65282) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c400t⟩
theorem c400tll_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tll.values = true := by
  decide +kernel
theorem c400tlr_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tlr.values = true := by
  decide +kernel
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16188) c400tll c400tlr (by decide +kernel) c400tll_closed c400tlr_closed
theorem c400trl_closed : every (GhostNGram.checkLocal c400M c400S 2) c400trl.values = true := by
  decide +kernel
theorem c400trr_closed : every (GhostNGram.checkLocal c400M c400S 2) c400trr.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 963) c400trl c400trr (by decide +kernel) c400trl_closed c400trr_closed
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 2) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65282) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 11904796677
noncomputable def c401tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c03c403c30f3c3c0cc0f3000c0c30f0c3f30
noncomputable def c401tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00fcc2ff08003f008f0233f7cfd300bf02
noncomputable def c401tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c401tll c401tlr
noncomputable def c401trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c3c3cf0c00f3c0ff03f00c303cc0f0c3
noncomputable def c401trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf3c3ff0ff03c30fcc3f0cf
noncomputable def c401tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c401trl c401trr
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c401t⟩
theorem c401tll_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tll.values = true := by
  decide +kernel
theorem c401tlr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tlr.values = true := by
  decide +kernel
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c401tll c401tlr (by decide +kernel) c401tll_closed c401tlr_closed
theorem c401trl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401trl.values = true := by
  decide +kernel
theorem c401trr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401trr.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c401trl c401trr (by decide +kernel) c401trl_closed c401trr_closed
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 15744796677
noncomputable def c402t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcf002f000c00f1000c0f0300c0f030fd
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c402t⟩
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 2) c402t.values = true := by
  decide +kernel
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 18304796677
noncomputable def c403tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccf0f3cf0f303c30f033cfcc33303cc3c3000c0c300cc003c
noncomputable def c403tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f02330bc02f3f4c023c080fdc3f4cf103c70f1f3c4cfd
noncomputable def c403tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c403tll c403tlr
noncomputable def c403trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3f30f0c3330c3c33c0fc03cc0f0033f0bfc2300ff03
noncomputable def c403trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcffcf3ffcffc3fc0fcc3fccff0ff
noncomputable def c403tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16323) c403trl c403trr
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c403t⟩
theorem c403tll_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tll.values = true := by
  decide +kernel
theorem c403tlr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tlr.values = true := by
  decide +kernel
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c403tll c403tlr (by decide +kernel) c403tll_closed c403tlr_closed
theorem c403trl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403trl.values = true := by
  decide +kernel
theorem c403trr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403trr.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16323) c403trl c403trr (by decide +kernel) c403trl_closed c403trr_closed
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 23424796677
noncomputable def c404t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff3c0080fc2f000c00f1000c0f0300c0f030fd
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c404t⟩
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 2) c404t.values = true := by
  decide +kernel
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 24704796677
noncomputable def c405tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cfcc0c3c0cf033000c0c30f0c0f30
noncomputable def c405tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30bf02330bcfd03c40fd33f7c02
noncomputable def c405tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c405tll c405tlr
noncomputable def c405trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0fcc30f0f0c3ff0b003cc0ccc3
noncomputable def c405trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff0ffff0f03fccfc3ff
noncomputable def c405tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4035) c405trl c405trr
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c405t⟩
theorem c405tll_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tll.values = true := by
  decide +kernel
theorem c405tlr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tlr.values = true := by
  decide +kernel
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c405tll c405tlr (by decide +kernel) c405tll_closed c405tlr_closed
theorem c405trl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405trl.values = true := by
  decide +kernel
theorem c405trr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405trr.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4035) c405trl c405trr (by decide +kernel) c405trl_closed c405trr_closed
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 499868677
noncomputable def c406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf130c7c313ff0cfcf3f3ffcffc03f03fc0cf000c3c30f3c0c3c
noncomputable def c406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003cffbffef3f80fec3f83fec0fbfcdf0083cd3337ccd3f37c3e
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c406t⟩
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tl.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tr.values = true := by
  decide +kernel
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 1728692677
noncomputable def c407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c313cf3f3c30c433c00c3c3030f333c
noncomputable def c407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fcc2c00fc02c3c4ccdf334cc2
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c407t⟩
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tl.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tr.values = true := by
  decide +kernel
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 3008692677
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf13c0c7f031fccf3333c3ccf300310c0f30330f0cc3f030000c0303000cc0333c
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf000fc00f3c30bf0cd3c00bf0c2c0337fcf100337ccf1033c70cf13f3c4f0cd
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 2) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 4288692677
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c4f031fc0c400313ccf3f33cc00c4333cf0cc0303c00cc000300c0c3f030c0cc3333c
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf003c0003f000cf0c2c0008f002fc308f0cd0033700cd3f3c40cf1c33c7ccf1ff3c7f0cd
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 2) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151
