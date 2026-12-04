import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c2870M : Machine 4 := unpackMachine4 17708957357
noncomputable def c2870tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5aad6b9442a6eb5ae51005a9d6b9442a6e75ae510007ad6b944000a001e490a9b80eb9440000000060000049a718000012c9c6000079d6b944
noncomputable def c2870tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2cb2748e2a6e03ca2d8054ad72cdd000a0001238002c9a748e0000b5cb2f4002ad72cd50000d38ca0400064e3281000003c9a540549d72cdd
noncomputable def c2870tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2870tll c2870tlr
noncomputable def c2870trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x549e4db9f0152b966e7c0001e4d3830000b964e0c0002e59797016ab5ca398a9bad728e6016a75ca398a9b9d728e6001eb5ca3980548000383
noncomputable def c2870trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4de2b5ad72d3789d6b5cb03e2b5ad72cb58ad6b5cb4de203ad72c0f89d6b5cb4de2001d72c0f880eb5cb2d6203ad72cb589d6b5cb
noncomputable def c2870tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 719690407) c2870trl c2870trr
noncomputable def c2870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2044143846) c2870tl c2870tr
noncomputable def c2870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x5cb2b5c8eb900f23c9ab5aceb580eb964f269c0038000), (unpackWindows 6 3 5 0xa9b80b5001e02a40028000), c2870t⟩
theorem c2870tll_closed : every (GhostNGram.checkLocal c2870M c2870S 2) c2870tll.values = true := by
  decide +kernel
theorem c2870tlr_closed : every (GhostNGram.checkLocal c2870M c2870S 2) c2870tlr.values = true := by
  decide +kernel
theorem c2870tl_closed : every (GhostNGram.checkLocal c2870M c2870S 2) c2870tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2870tll c2870tlr (by decide +kernel) c2870tll_closed c2870tlr_closed
theorem c2870trl_closed : every (GhostNGram.checkLocal c2870M c2870S 2) c2870trl.values = true := by
  decide +kernel
theorem c2870trr_closed : every (GhostNGram.checkLocal c2870M c2870S 2) c2870trr.values = true := by
  decide +kernel
theorem c2870tr_closed : every (GhostNGram.checkLocal c2870M c2870S 2) c2870tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 719690407) c2870trl c2870trr (by decide +kernel) c2870trl_closed c2870trr_closed
theorem c2870t_closed : every (GhostNGram.checkLocal c2870M c2870S 2) c2870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2044143846) c2870tl c2870tr (by decide +kernel) c2870tl_closed c2870tr_closed
noncomputable def c2870 : VerifiedNonhalting4 := ⟨c2870M,
  GhostNGram.check_neverHalts c2870M c2870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2870t_closed)⟩
noncomputable def c2871M : Machine 4 := unpackMachine4 18988957357
noncomputable def c2871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf8cfefcf433d3cf4c3e03c4fccff30ccc00c03f0f3303f1
noncomputable def c2871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffc0ff3cfff3f33ffff330fc0f3f0cff33f3cfc3f
noncomputable def c2871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2871tl c2871tr
noncomputable def c2871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2871t⟩
theorem c2871tl_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871tl.values = true := by
  decide +kernel
theorem c2871tr_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871tr.values = true := by
  decide +kernel
theorem c2871t_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2871tl c2871tr (by decide +kernel) c2871tl_closed c2871tr_closed
noncomputable def c2871 : VerifiedNonhalting4 := ⟨c2871M,
  GhostNGram.check_neverHalts c2871M c2871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2871t_closed)⟩
noncomputable def c2872M : Machine 4 := unpackMachine4 21548957357
noncomputable def c2872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f833d30f8f3e3f300f100c03f033303f1
noncomputable def c2872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3ffcf3f0cff3303cfff3
noncomputable def c2872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2872tl c2872tr
noncomputable def c2872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2872t⟩
theorem c2872tl_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872tl.values = true := by
  decide +kernel
theorem c2872tr_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872tr.values = true := by
  decide +kernel
theorem c2872t_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2872tl c2872tr (by decide +kernel) c2872tl_closed c2872tr_closed
noncomputable def c2872 : VerifiedNonhalting4 := ⟨c2872M,
  GhostNGram.check_neverHalts c2872M c2872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2872t_closed)⟩
noncomputable def c2873M : Machine 4 := unpackMachine4 22828957357
noncomputable def c2873tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e3cf833d33f4ffd3f300f100c03f033303f1
noncomputable def c2873tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffffffc3ffcffcff03cfcf33ffbc33fccfff3
noncomputable def c2873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2873tl c2873tr
noncomputable def c2873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2873t⟩
theorem c2873tl_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873tl.values = true := by
  decide +kernel
theorem c2873tr_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873tr.values = true := by
  decide +kernel
theorem c2873t_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2873tl c2873tr (by decide +kernel) c2873tl_closed c2873tr_closed
noncomputable def c2873 : VerifiedNonhalting4 := ⟨c2873M,
  GhostNGram.check_neverHalts c2873M c2873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2873t_closed)⟩
noncomputable def c2874M : Machine 4 := unpackMachine4 24108957357
noncomputable def c2874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f833d30f8f3e3f300f100c03f033303f1
noncomputable def c2874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3ffcf3f0cff3303cfff3
noncomputable def c2874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2874tl c2874tr
noncomputable def c2874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2874t⟩
theorem c2874tl_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874tl.values = true := by
  decide +kernel
theorem c2874tr_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874tr.values = true := by
  decide +kernel
theorem c2874t_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2874tl c2874tr (by decide +kernel) c2874tl_closed c2874tr_closed
noncomputable def c2874 : VerifiedNonhalting4 := ⟨c2874M,
  GhostNGram.check_neverHalts c2874M c2874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2874t_closed)⟩
noncomputable def c2875M : Machine 4 := unpackMachine4 25388957357
noncomputable def c2875tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffbc3330f8f3e33f80f10fc4ccc00c03f03f3033d
noncomputable def c2875tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ffffcfc3f03cfcf30fcff3f
noncomputable def c2875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2875tl c2875tr
noncomputable def c2875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2875t⟩
theorem c2875tl_closed : every (GhostNGram.checkLocal c2875M c2875S 1) c2875tl.values = true := by
  decide +kernel
theorem c2875tr_closed : every (GhostNGram.checkLocal c2875M c2875S 1) c2875tr.values = true := by
  decide +kernel
theorem c2875t_closed : every (GhostNGram.checkLocal c2875M c2875S 1) c2875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2875tl c2875tr (by decide +kernel) c2875tl_closed c2875tr_closed
noncomputable def c2875 : VerifiedNonhalting4 := ⟨c2875M,
  GhostNGram.check_neverHalts c2875M c2875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2875t_closed)⟩
noncomputable def c2876M : Machine 4 := unpackMachine4 12588965377
noncomputable def c2876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f8ffe0cf830230f8f3e03c43cc3f303f000c00f033303f1
noncomputable def c2876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3cf0f303fc0ffc3cff3ffcccf3f0cff33f3cc00f
noncomputable def c2876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2876tl c2876tr
noncomputable def c2876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2876t⟩
theorem c2876tl_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876tl.values = true := by
  decide +kernel
theorem c2876tr_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876tr.values = true := by
  decide +kernel
theorem c2876t_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2876tl c2876tr (by decide +kernel) c2876tl_closed c2876tr_closed
noncomputable def c2876 : VerifiedNonhalting4 := ⟨c2876M,
  GhostNGram.check_neverHalts c2876M c2876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2876t_closed)⟩
noncomputable def c2877M : Machine 4 := unpackMachine4 15148965377
noncomputable def c2877tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf33f0cc00f3033ccfc03030cc000c003f003fc0f0cc
noncomputable def c2877tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf80f020c0f8f03efff3000f103f303fcc3ff300ff1
noncomputable def c2877tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c2877tll c2877tlr
noncomputable def c2877trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3ccf033fc0cc30f33fcf833fe3ccf80f3e0fcf83ffe
noncomputable def c2877trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfffffffccf0ff3cffc3ff30cfccf3f3fcfccfff3
noncomputable def c2877tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258291) c2877trl c2877trr
noncomputable def c2877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c2877tl c2877tr
noncomputable def c2877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2877t⟩
theorem c2877tll_closed : every (GhostNGram.checkLocal c2877M c2877S 2) c2877tll.values = true := by
  decide +kernel
theorem c2877tlr_closed : every (GhostNGram.checkLocal c2877M c2877S 2) c2877tlr.values = true := by
  decide +kernel
theorem c2877tl_closed : every (GhostNGram.checkLocal c2877M c2877S 2) c2877tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c2877tll c2877tlr (by decide +kernel) c2877tll_closed c2877tlr_closed
theorem c2877trl_closed : every (GhostNGram.checkLocal c2877M c2877S 2) c2877trl.values = true := by
  decide +kernel
theorem c2877trr_closed : every (GhostNGram.checkLocal c2877M c2877S 2) c2877trr.values = true := by
  decide +kernel
theorem c2877tr_closed : every (GhostNGram.checkLocal c2877M c2877S 2) c2877tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258291) c2877trl c2877trr (by decide +kernel) c2877trl_closed c2877trr_closed
theorem c2877t_closed : every (GhostNGram.checkLocal c2877M c2877S 2) c2877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c2877tl c2877tr (by decide +kernel) c2877tl_closed c2877tr_closed
noncomputable def c2877 : VerifiedNonhalting4 := ⟨c2877M,
  GhostNGram.check_neverHalts c2877M c2877S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2877t_closed)⟩
noncomputable def c2878M : Machine 4 := unpackMachine4 25388965377
noncomputable def c2878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e33f83f10c08c3e33303cc00c00f00fc00f1
noncomputable def c2878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3fcfc3ff0cccf30fcccff
noncomputable def c2878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2878tl c2878tr
noncomputable def c2878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2878t⟩
theorem c2878tl_closed : every (GhostNGram.checkLocal c2878M c2878S 1) c2878tl.values = true := by
  decide +kernel
theorem c2878tr_closed : every (GhostNGram.checkLocal c2878M c2878S 1) c2878tr.values = true := by
  decide +kernel
theorem c2878t_closed : every (GhostNGram.checkLocal c2878M c2878S 1) c2878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2878tl c2878tr (by decide +kernel) c2878tl_closed c2878tr_closed
noncomputable def c2878 : VerifiedNonhalting4 := ⟨c2878M,
  GhostNGram.check_neverHalts c2878M c2878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2878t_closed)⟩
noncomputable def c2879M : Machine 4 := unpackMachine4 2349125377
noncomputable def c2879tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccf3303cccf330cc00c3030c030ccc
noncomputable def c2879tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c020fc73f13008cf1c0c40f1c3c7cf1
noncomputable def c2879tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2879tll c2879tlr
noncomputable def c2879trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e0cfb33e3cf8c3ecc08f02fc0bc3e
noncomputable def c2879trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcfffcfc0ff33fcf33ffbc3333ccff3
noncomputable def c2879tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2879trl c2879trr
noncomputable def c2879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2879tl c2879tr
noncomputable def c2879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2879t⟩
theorem c2879tll_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879tll.values = true := by
  decide +kernel
theorem c2879tlr_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879tlr.values = true := by
  decide +kernel
theorem c2879tl_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2879tll c2879tlr (by decide +kernel) c2879tll_closed c2879tlr_closed
theorem c2879trl_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879trl.values = true := by
  decide +kernel
theorem c2879trr_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879trr.values = true := by
  decide +kernel
theorem c2879tr_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2879trl c2879trr (by decide +kernel) c2879trl_closed c2879trr_closed
theorem c2879t_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2879tl c2879tr (by decide +kernel) c2879tl_closed c2879tr_closed
noncomputable def c2879 : VerifiedNonhalting4 := ⟨c2879M,
  GhostNGram.check_neverHalts c2879M c2879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2879t_closed)⟩
noncomputable def c2880M : Machine 4 := unpackMachine4 3629125377
noncomputable def c2880tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3f1cc00803f1f00c400f130fc4c3ccf0f3330cc000c030cc00f30c031
noncomputable def c2880tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f33c03cf0330c3fb30fe0c3cc033e30cf8ff020fc0b3f020c0fbc33e
noncomputable def c2880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c2880tl c2880tr
noncomputable def c2880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c2880t⟩
theorem c2880tl_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880tl.values = true := by
  decide +kernel
theorem c2880tr_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880tr.values = true := by
  decide +kernel
theorem c2880t_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c2880tl c2880tr (by decide +kernel) c2880tl_closed c2880tr_closed
noncomputable def c2880 : VerifiedNonhalting4 := ⟨c2880M,
  GhostNGram.check_neverHalts c2880M c2880S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2880t_closed)⟩
noncomputable def c2881M : Machine 4 := unpackMachine4 4909125377
noncomputable def c2881tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc73cc3f33fcc3333ccc00c00ccc3303cc
noncomputable def c2881tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc08302cc08f02cfc700203c70f10fc4c02
noncomputable def c2881tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c2881tll c2881tlr
noncomputable def c2881trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cccfecff8ffe3cfbf3e30f833eccfb0fe
noncomputable def c2881trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfffccc0f33cfcf33fcfc0f
noncomputable def c2881tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2881trl c2881trr
noncomputable def c2881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2881tl c2881tr
noncomputable def c2881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2881t⟩
theorem c2881tll_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881tll.values = true := by
  decide +kernel
theorem c2881tlr_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881tlr.values = true := by
  decide +kernel
theorem c2881tl_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c2881tll c2881tlr (by decide +kernel) c2881tll_closed c2881tlr_closed
theorem c2881trl_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881trl.values = true := by
  decide +kernel
theorem c2881trr_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881trr.values = true := by
  decide +kernel
theorem c2881tr_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2881trl c2881trr (by decide +kernel) c2881trl_closed c2881trr_closed
theorem c2881t_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2881tl c2881tr (by decide +kernel) c2881tl_closed c2881tr_closed
noncomputable def c2881 : VerifiedNonhalting4 := ⟨c2881M,
  GhostNGram.check_neverHalts c2881M c2881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2881t_closed)⟩
noncomputable def c2882M : Machine 4 := unpackMachine4 8749125377
noncomputable def c2882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf8f3e00f83f10c08c3e3f30ccc0f30f0c00c0c0c03300f1
noncomputable def c2882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f3fcfff3fc3ff3333cfc333ff8c333ccfcf3
noncomputable def c2882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2882tl c2882tr
noncomputable def c2882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2882t⟩
theorem c2882tl_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882tl.values = true := by
  decide +kernel
theorem c2882tr_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882tr.values = true := by
  decide +kernel
theorem c2882t_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2882tl c2882tr (by decide +kernel) c2882tl_closed c2882tr_closed
noncomputable def c2882 : VerifiedNonhalting4 := ⟨c2882M,
  GhostNGram.check_neverHalts c2882M c2882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2882t_closed)⟩
noncomputable def c2883M : Machine 4 := unpackMachine4 11309125377
noncomputable def c2883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf830230f833e3f300f100c0ccc0f303f1
noncomputable def c2883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcfffcfc0ff33fcf33ffbc3333ccff3
noncomputable def c2883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2883tl c2883tr
noncomputable def c2883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2883t⟩
theorem c2883tl_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883tl.values = true := by
  decide +kernel
theorem c2883tr_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883tr.values = true := by
  decide +kernel
theorem c2883t_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2883tl c2883tr (by decide +kernel) c2883tl_closed c2883tr_closed
noncomputable def c2883 : VerifiedNonhalting4 := ⟨c2883M,
  GhostNGram.check_neverHalts c2883M c2883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2883t_closed)⟩
noncomputable def c2884M : Machine 4 := unpackMachine4 12589125377
noncomputable def c2884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe3ff833e0c08c3e3cf8fcc03c4ccc00c00f00f303f1
noncomputable def c2884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3cf0f303fc0ffc3cff3ffcccf3f0cff33f3cc00f
noncomputable def c2884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2884tl c2884tr
noncomputable def c2884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2884t⟩
theorem c2884tl_closed : every (GhostNGram.checkLocal c2884M c2884S 1) c2884tl.values = true := by
  decide +kernel
theorem c2884tr_closed : every (GhostNGram.checkLocal c2884M c2884S 1) c2884tr.values = true := by
  decide +kernel
theorem c2884t_closed : every (GhostNGram.checkLocal c2884M c2884S 1) c2884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2884tl c2884tr (by decide +kernel) c2884tl_closed c2884tr_closed
noncomputable def c2884 : VerifiedNonhalting4 := ⟨c2884M,
  GhostNGram.check_neverHalts c2884M c2884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2884t_closed)⟩
noncomputable def c2885M : Machine 4 := unpackMachine4 16429125377
noncomputable def c2885tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f002f0fc7300200fc7f031003c4c3f1300c4c3ccf0f3330cc000c030cc00f33c031
noncomputable def c2885tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3ccf03f3c0cc30fecc3f830f330cf8303e00cf8ff020fc0b3f02ffc0bc33e
noncomputable def c2885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c2885tl c2885tr
noncomputable def c2885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2885t⟩
theorem c2885tl_closed : every (GhostNGram.checkLocal c2885M c2885S 2) c2885tl.values = true := by
  decide +kernel
theorem c2885tr_closed : every (GhostNGram.checkLocal c2885M c2885S 2) c2885tr.values = true := by
  decide +kernel
theorem c2885t_closed : every (GhostNGram.checkLocal c2885M c2885S 2) c2885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c2885tl c2885tr (by decide +kernel) c2885tl_closed c2885tr_closed
noncomputable def c2885 : VerifiedNonhalting4 := ⟨c2885M,
  GhostNGram.check_neverHalts c2885M c2885S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2885t_closed)⟩
noncomputable def c2886M : Machine 4 := unpackMachine4 17709125377
noncomputable def c2886tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13f33fccc0c43cc00c0cccf3333cc
noncomputable def c2886tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0b3023c0bc020fc73f13008302
noncomputable def c2886tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2886tll c2886tlr
noncomputable def c2886trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff8cfef3f8f3ef0f833eccfbf3e
noncomputable def c2886trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fcff3f0cccf3f3cfff3
noncomputable def c2886tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2886trl c2886trr
noncomputable def c2886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2886tl c2886tr
noncomputable def c2886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2886t⟩
theorem c2886tll_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886tll.values = true := by
  decide +kernel
theorem c2886tlr_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886tlr.values = true := by
  decide +kernel
theorem c2886tl_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2886tll c2886tlr (by decide +kernel) c2886tll_closed c2886tlr_closed
theorem c2886trl_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886trl.values = true := by
  decide +kernel
theorem c2886trr_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886trr.values = true := by
  decide +kernel
theorem c2886tr_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2886trl c2886trr (by decide +kernel) c2886trl_closed c2886trr_closed
theorem c2886t_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2886tl c2886tr (by decide +kernel) c2886tl_closed c2886tr_closed
noncomputable def c2886 : VerifiedNonhalting4 := ⟨c2886M,
  GhostNGram.check_neverHalts c2886M c2886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2886t_closed)⟩
noncomputable def c2887M : Machine 4 := unpackMachine4 18989125377
noncomputable def c2887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e0cf80f10fc43020f30fcc00c0cccf333fcc
noncomputable def c2887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcff3ffcfc3ff0cccf3fcf8cfe3ffbcf3
noncomputable def c2887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2887tl c2887tr
noncomputable def c2887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2887t⟩
theorem c2887tl_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887tl.values = true := by
  decide +kernel
theorem c2887tr_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887tr.values = true := by
  decide +kernel
theorem c2887t_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2887tl c2887tr (by decide +kernel) c2887tl_closed c2887tr_closed
noncomputable def c2887 : VerifiedNonhalting4 := ⟨c2887M,
  GhostNGram.check_neverHalts c2887M c2887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2887t_closed)⟩
noncomputable def c2888M : Machine 4 := unpackMachine4 21549125377
noncomputable def c2888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f83f10c08fcc00c0ccc0f300f1
noncomputable def c2888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccf333f8ffef0ccff3
noncomputable def c2888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2888tl c2888tr
noncomputable def c2888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2888t⟩
theorem c2888tl_closed : every (GhostNGram.checkLocal c2888M c2888S 1) c2888tl.values = true := by
  decide +kernel
theorem c2888tr_closed : every (GhostNGram.checkLocal c2888M c2888S 1) c2888tr.values = true := by
  decide +kernel
theorem c2888t_closed : every (GhostNGram.checkLocal c2888M c2888S 1) c2888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2888tl c2888tr (by decide +kernel) c2888tl_closed c2888tr_closed
noncomputable def c2888 : VerifiedNonhalting4 := ⟨c2888M,
  GhostNGram.check_neverHalts c2888M c2888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2888t_closed)⟩
noncomputable def c2889M : Machine 4 := unpackMachine4 24109125377
noncomputable def c2889t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fccf33ffbc333fcc33e0c08c3e03c403033303cc0fc4cfe
noncomputable def c2889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2889t⟩
theorem c2889t_closed : every (GhostNGram.checkLocal c2889M c2889S 1) c2889t.values = true := by
  decide +kernel
noncomputable def c2889 : VerifiedNonhalting4 := ⟨c2889M,
  GhostNGram.check_neverHalts c2889M c2889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2889t_closed)⟩
noncomputable def c2890M : Machine 4 := unpackMachine4 25389125377
noncomputable def c2890tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f830230f833e0f300f100c03f033303f1
noncomputable def c2890tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3fcfc3ff0cccf30fcccff
noncomputable def c2890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2890tl c2890tr
noncomputable def c2890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2890t⟩
theorem c2890tl_closed : every (GhostNGram.checkLocal c2890M c2890S 1) c2890tl.values = true := by
  decide +kernel
theorem c2890tr_closed : every (GhostNGram.checkLocal c2890M c2890S 1) c2890tr.values = true := by
  decide +kernel
theorem c2890t_closed : every (GhostNGram.checkLocal c2890M c2890S 1) c2890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2890tl c2890tr (by decide +kernel) c2890tl_closed c2890tr_closed
noncomputable def c2890 : VerifiedNonhalting4 := ⟨c2890M,
  GhostNGram.check_neverHalts c2890M c2890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2890t_closed)⟩
noncomputable def c2891M : Machine 4 := unpackMachine4 3629285377
noncomputable def c2891tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f02cc0080f02c000b00f100008c002300c703cc30f3330cc000c030cc00f3000f1
noncomputable def c2891tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f0c3cf30f3c03f8c33e003f8f03300cf8c3c20c0f803c20fc0b3f02c0f0b033e
noncomputable def c2891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52994) c2891tl c2891tr
noncomputable def c2891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c2891t⟩
theorem c2891tl_closed : every (GhostNGram.checkLocal c2891M c2891S 2) c2891tl.values = true := by
  decide +kernel
theorem c2891tr_closed : every (GhostNGram.checkLocal c2891M c2891S 2) c2891tr.values = true := by
  decide +kernel
theorem c2891t_closed : every (GhostNGram.checkLocal c2891M c2891S 2) c2891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52994) c2891tl c2891tr (by decide +kernel) c2891tl_closed c2891tr_closed
noncomputable def c2891 : VerifiedNonhalting4 := ⟨c2891M,
  GhostNGram.check_neverHalts c2891M c2891S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2891t_closed)⟩
noncomputable def c2892M : Machine 4 := unpackMachine4 12589285377
noncomputable def c2892tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3023f300f10fc4ccc00c00f003303cc
noncomputable def c2892tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffe03f8cfe0ff833e0f0803e30f8f3e
noncomputable def c2892tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2892tll c2892tlr
noncomputable def c2892trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3ccff3ffcff3330cfc333ccccf3
noncomputable def c2892trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0ff03c30f3c3cccf
noncomputable def c2892tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c2892trl c2892trr
noncomputable def c2892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2892tl c2892tr
noncomputable def c2892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2892t⟩
theorem c2892tll_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892tll.values = true := by
  decide +kernel
theorem c2892tlr_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892tlr.values = true := by
  decide +kernel
theorem c2892tl_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2892tll c2892tlr (by decide +kernel) c2892tll_closed c2892tlr_closed
theorem c2892trl_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892trl.values = true := by
  decide +kernel
theorem c2892trr_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892trr.values = true := by
  decide +kernel
theorem c2892tr_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c2892trl c2892trr (by decide +kernel) c2892trl_closed c2892trr_closed
theorem c2892t_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2892tl c2892tr (by decide +kernel) c2892tl_closed c2892tr_closed
noncomputable def c2892 : VerifiedNonhalting4 := ⟨c2892M,
  GhostNGram.check_neverHalts c2892M c2892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2892t_closed)⟩
noncomputable def c2893M : Machine 4 := unpackMachine4 16429285377
noncomputable def c2893tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c002fc00b00f10000b0002c0f30f031000c030cc00f3000f1
noncomputable def c2893tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f30c0ff033e003f8f033c0f08303ec3c0bcf0200f08033e
noncomputable def c2893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c2893tl c2893tr
noncomputable def c2893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fcc00), c2893t⟩
theorem c2893tl_closed : every (GhostNGram.checkLocal c2893M c2893S 2) c2893tl.values = true := by
  decide +kernel
theorem c2893tr_closed : every (GhostNGram.checkLocal c2893M c2893S 2) c2893tr.values = true := by
  decide +kernel
theorem c2893t_closed : every (GhostNGram.checkLocal c2893M c2893S 2) c2893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c2893tl c2893tr (by decide +kernel) c2893tl_closed c2893tr_closed
noncomputable def c2893 : VerifiedNonhalting4 := ⟨c2893M,
  GhostNGram.check_neverHalts c2893M c2893S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2893t_closed)⟩
noncomputable def c2894M : Machine 4 := unpackMachine4 25389285377
noncomputable def c2894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfe0cf80fe00f80c20f08c3e0fc43cc03c40cc00c03f03330302
noncomputable def c2894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30fc3f33fcfc333ff8c3333cfc3f
noncomputable def c2894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2894tl c2894tr
noncomputable def c2894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2894t⟩
theorem c2894tl_closed : every (GhostNGram.checkLocal c2894M c2894S 1) c2894tl.values = true := by
  decide +kernel
theorem c2894tr_closed : every (GhostNGram.checkLocal c2894M c2894S 1) c2894tr.values = true := by
  decide +kernel
theorem c2894t_closed : every (GhostNGram.checkLocal c2894M c2894S 1) c2894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2894tl c2894tr (by decide +kernel) c2894tl_closed c2894tr_closed
noncomputable def c2894 : VerifiedNonhalting4 := ⟨c2894M,
  GhostNGram.check_neverHalts c2894M c2894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2894t_closed)⟩
noncomputable def c2895M : Machine 4 := unpackMachine4 4909445377
noncomputable def c2895tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x96c8c0b2bb0000302b56c0000c0ab958131cd9015604c73657958131cd95daa04c73640000003281000a00264b0000012d93cb56c002626000000001802aec00262632bb0009898000096b626000035b1281
noncomputable def c2895tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3012d6cb015604b6cdc00780096cbae560002c9c05580004835e560002c9d76a8000b275d8c000120ed5c80095c6000a96b5718abc80095c6000004c9e58abb0009ab6caf2002571ab630000483
noncomputable def c2895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c2895tl c2895tr
noncomputable def c2895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x4b5a04b40048000), (unpackWindows 12 3 5 0xb57395e4abcdab6caec55d976ad72b5e5602ac0028000), c2895t⟩
theorem c2895tl_closed : every (GhostNGram.checkLocal c2895M c2895S 2) c2895tl.values = true := by
  decide +kernel
theorem c2895tr_closed : every (GhostNGram.checkLocal c2895M c2895S 2) c2895tr.values = true := by
  decide +kernel
theorem c2895t_closed : every (GhostNGram.checkLocal c2895M c2895S 2) c2895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c2895tl c2895tr (by decide +kernel) c2895tl_closed c2895tr_closed
noncomputable def c2895 : VerifiedNonhalting4 := ⟨c2895M,
  GhostNGram.check_neverHalts c2895M c2895S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2895t_closed)⟩
noncomputable def c2896M : Machine 4 := unpackMachine4 8749445377
noncomputable def c2896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3e30f833e0c080f10fc403e0f300cc3330c0c00c03f03c30fcc
noncomputable def c2896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccfffcc3f33fcfc0f33cff3303cfc333ff8c333ccfcf3
noncomputable def c2896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2896tl c2896tr
noncomputable def c2896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2896t⟩
theorem c2896tl_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896tl.values = true := by
  decide +kernel
theorem c2896tr_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896tr.values = true := by
  decide +kernel
theorem c2896t_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2896tl c2896tr (by decide +kernel) c2896tl_closed c2896tr_closed
noncomputable def c2896 : VerifiedNonhalting4 := ⟨c2896M,
  GhostNGram.check_neverHalts c2896M c2896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2896t_closed)⟩
noncomputable def c2897M : Machine 4 := unpackMachine4 11309445377
noncomputable def c2897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e3cf83f10c08c3e0f30fcc00c03f033300f1
noncomputable def c2897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3cff3ffcfc0f33cfcf33ffbc3303cc3f3
noncomputable def c2897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2897tl c2897tr
noncomputable def c2897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2897t⟩
theorem c2897tl_closed : every (GhostNGram.checkLocal c2897M c2897S 1) c2897tl.values = true := by
  decide +kernel
theorem c2897tr_closed : every (GhostNGram.checkLocal c2897M c2897S 1) c2897tr.values = true := by
  decide +kernel
theorem c2897t_closed : every (GhostNGram.checkLocal c2897M c2897S 1) c2897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2897tl c2897tr (by decide +kernel) c2897tl_closed c2897tr_closed
noncomputable def c2897 : VerifiedNonhalting4 := ⟨c2897M,
  GhostNGram.check_neverHalts c2897M c2897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2897t_closed)⟩
noncomputable def c2898M : Machine 4 := unpackMachine4 12589445377
noncomputable def c2898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3333f8ffe0cf830230f8f3e03c43cc3f303f000c00f033303f1
noncomputable def c2898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcf3c3cc0ff03ff0fffcc3f33fcccf3fccc0f3f3cc00f
noncomputable def c2898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2898tl c2898tr
noncomputable def c2898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2898t⟩
theorem c2898tl_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898tl.values = true := by
  decide +kernel
theorem c2898tr_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898tr.values = true := by
  decide +kernel
theorem c2898t_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2898tl c2898tr (by decide +kernel) c2898tl_closed c2898tr_closed
noncomputable def c2898 : VerifiedNonhalting4 := ⟨c2898M,
  GhostNGram.check_neverHalts c2898M c2898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2898t_closed)⟩
noncomputable def c2899M : Machine 4 := unpackMachine4 15149445377
noncomputable def c2899tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3003cc0cf30f3cc0c330f0cc000c00ff0fc033f0cc
noncomputable def c2899tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf8303e3c0f8033e003c40ff10ff30ffccfff300f02
noncomputable def c2899tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c2899tll c2899tlr
noncomputable def c2899trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3cff0330c3ccf0f30cff83ffe03cf83f3e3fcf8f033
noncomputable def c2899trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffffff33c3fcf3ff03fcc3ff30cfccf3f3fcfccfff3
noncomputable def c2899tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c2899trl c2899trr
noncomputable def c2899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c2899tl c2899tr
noncomputable def c2899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2899t⟩
theorem c2899tll_closed : every (GhostNGram.checkLocal c2899M c2899S 2) c2899tll.values = true := by
  decide +kernel
theorem c2899tlr_closed : every (GhostNGram.checkLocal c2899M c2899S 2) c2899tlr.values = true := by
  decide +kernel
theorem c2899tl_closed : every (GhostNGram.checkLocal c2899M c2899S 2) c2899tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c2899tll c2899tlr (by decide +kernel) c2899tll_closed c2899tlr_closed
theorem c2899trl_closed : every (GhostNGram.checkLocal c2899M c2899S 2) c2899trl.values = true := by
  decide +kernel
theorem c2899trr_closed : every (GhostNGram.checkLocal c2899M c2899S 2) c2899trr.values = true := by
  decide +kernel
theorem c2899tr_closed : every (GhostNGram.checkLocal c2899M c2899S 2) c2899tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c2899trl c2899trr (by decide +kernel) c2899trl_closed c2899trr_closed
theorem c2899t_closed : every (GhostNGram.checkLocal c2899M c2899S 2) c2899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c2899tl c2899tr (by decide +kernel) c2899tl_closed c2899tr_closed
noncomputable def c2899 : VerifiedNonhalting4 := ⟨c2899M,
  GhostNGram.check_neverHalts c2899M c2899S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2899t_closed)⟩
noncomputable def c2900M : Machine 4 := unpackMachine4 18989445377
noncomputable def c2900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e3cf830203c43f130f83cc3f30ccc00c03f0f333fcc
noncomputable def c2900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff3fcfff3f0fccf3f3cfc3333f8ffe03cc3f3
noncomputable def c2900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2900tl c2900tr
noncomputable def c2900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2900t⟩
theorem c2900tl_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900tl.values = true := by
  decide +kernel
theorem c2900tr_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900tr.values = true := by
  decide +kernel
theorem c2900t_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2900tl c2900tr (by decide +kernel) c2900tl_closed c2900tr_closed
noncomputable def c2900 : VerifiedNonhalting4 := ⟨c2900M,
  GhostNGram.check_neverHalts c2900M c2900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2900t_closed)⟩
noncomputable def c2901M : Machine 4 := unpackMachine4 21549445377
noncomputable def c2901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf83f10c08c3e0f30fcc00c03f033300f1
noncomputable def c2901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3fcfc3ff3fccf33ffbc3303cc3f3
noncomputable def c2901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2901tl c2901tr
noncomputable def c2901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2901t⟩
theorem c2901tl_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tl.values = true := by
  decide +kernel
theorem c2901tr_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tr.values = true := by
  decide +kernel
theorem c2901t_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2901tl c2901tr (by decide +kernel) c2901tl_closed c2901tr_closed
noncomputable def c2901 : VerifiedNonhalting4 := ⟨c2901M,
  GhostNGram.check_neverHalts c2901M c2901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2901t_closed)⟩
noncomputable def c2902M : Machine 4 := unpackMachine4 24109445377
noncomputable def c2902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e0fc430230f83cc00c03f033300f1
noncomputable def c2902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3fcfc3ff3fccf33ffbc3303cc3f3
noncomputable def c2902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2902tl c2902tr
noncomputable def c2902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2902t⟩
theorem c2902tl_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902tl.values = true := by
  decide +kernel
theorem c2902tr_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902tr.values = true := by
  decide +kernel
theorem c2902t_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2902tl c2902tr (by decide +kernel) c2902tl_closed c2902tr_closed
noncomputable def c2902 : VerifiedNonhalting4 := ⟨c2902M,
  GhostNGram.check_neverHalts c2902M c2902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2902t_closed)⟩
noncomputable def c2903M : Machine 4 := unpackMachine4 25389445377
noncomputable def c2903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe3ff830230f833e0f300f100c03f033303f1
noncomputable def c2903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3fcfc3f03cccf30fcccff
noncomputable def c2903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2903tl c2903tr
noncomputable def c2903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2903t⟩
theorem c2903tl_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903tl.values = true := by
  decide +kernel
theorem c2903tr_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903tr.values = true := by
  decide +kernel
theorem c2903t_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2903tl c2903tr (by decide +kernel) c2903tl_closed c2903tr_closed
noncomputable def c2903 : VerifiedNonhalting4 := ⟨c2903M,
  GhostNGram.check_neverHalts c2903M c2903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2903t_closed)⟩
noncomputable def c2904M : Machine 4 := unpackMachine4 1069765377
noncomputable def c2904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff3fcccf3ef0cccf330f80f10c083cc00c0ccc3f3033e
noncomputable def c2904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2904t⟩
theorem c2904t_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904t.values = true := by
  decide +kernel
noncomputable def c2904 : VerifiedNonhalting4 := ⟨c2904M,
  GhostNGram.check_neverHalts c2904M c2904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2904t_closed)⟩
noncomputable def c2905M : Machine 4 := unpackMachine4 1069933377
noncomputable def c2905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc080f10034c020f30fcc00c03303330031
noncomputable def c2905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcfc3330f833e3cfbf33
noncomputable def c2905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2905tl c2905tr
noncomputable def c2905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2905t⟩
theorem c2905tl_closed : every (GhostNGram.checkLocal c2905M c2905S 1) c2905tl.values = true := by
  decide +kernel
theorem c2905tr_closed : every (GhostNGram.checkLocal c2905M c2905S 1) c2905tr.values = true := by
  decide +kernel
theorem c2905t_closed : every (GhostNGram.checkLocal c2905M c2905S 1) c2905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2905tl c2905tr (by decide +kernel) c2905tl_closed c2905tr_closed
noncomputable def c2905 : VerifiedNonhalting4 := ⟨c2905M,
  GhostNGram.check_neverHalts c2905M c2905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2905t_closed)⟩
noncomputable def c2906M : Machine 4 := unpackMachine4 1069973377
noncomputable def c2906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30203c400d3008fcc00c0ccc0f30031
noncomputable def c2906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcfc3330f833e3cfbf33
noncomputable def c2906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2906tl c2906tr
noncomputable def c2906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2906t⟩
theorem c2906tl_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906tl.values = true := by
  decide +kernel
theorem c2906tr_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906tr.values = true := by
  decide +kernel
theorem c2906t_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2906tl c2906tr (by decide +kernel) c2906tl_closed c2906tr_closed
noncomputable def c2906 : VerifiedNonhalting4 := ⟨c2906M,
  GhostNGram.check_neverHalts c2906M c2906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2906t_closed)⟩
noncomputable def c2907M : Machine 4 := unpackMachine4 1070061377
noncomputable def c2907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30203c403d3008fcc00c0ccc0f30031
noncomputable def c2907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcfc3330f833e3cfbf33
noncomputable def c2907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2907tl c2907tr
noncomputable def c2907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2907t⟩
theorem c2907tl_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907tl.values = true := by
  decide +kernel
theorem c2907tr_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907tr.values = true := by
  decide +kernel
theorem c2907t_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2907tl c2907tr (by decide +kernel) c2907tl_closed c2907tr_closed
noncomputable def c2907 : VerifiedNonhalting4 := ⟨c2907M,
  GhostNGram.check_neverHalts c2907M c2907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2907t_closed)⟩
noncomputable def c2908M : Machine 4 := unpackMachine4 1070069377
noncomputable def c2908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc08f0200f433d30080310cc43cc00c0ccc3f300f1
noncomputable def c2908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcff3333cfcf30cf8f3e3308fc230fbc33
noncomputable def c2908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2908tl c2908tr
noncomputable def c2908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2908t⟩
theorem c2908tl_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908tl.values = true := by
  decide +kernel
theorem c2908tr_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908tr.values = true := by
  decide +kernel
theorem c2908t_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2908tl c2908tr (by decide +kernel) c2908tl_closed c2908tr_closed
noncomputable def c2908 : VerifiedNonhalting4 := ⟨c2908M,
  GhostNGram.check_neverHalts c2908M c2908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2908t_closed)⟩
noncomputable def c2909M : Machine 4 := unpackMachine4 2350245377
noncomputable def c2909tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3333cccc03330cc3300f0c3c033000c3030ccc33f0
noncomputable def c2909tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f0083f13fc7ff103c4cf1cf30fccff33cf1
noncomputable def c2909tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2909tll c2909tlr
noncomputable def c2909trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff803333fbcfe3ff833e3cf8c3e3c0bf02f0fbf3e
noncomputable def c2909trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3cc0ff03ff0f3fcfff3fccccf3f3cc00f
noncomputable def c2909tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2909trl c2909trr
noncomputable def c2909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2909tl c2909tr
noncomputable def c2909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2909t⟩
theorem c2909tll_closed : every (GhostNGram.checkLocal c2909M c2909S 1) c2909tll.values = true := by
  decide +kernel
theorem c2909tlr_closed : every (GhostNGram.checkLocal c2909M c2909S 1) c2909tlr.values = true := by
  decide +kernel
theorem c2909tl_closed : every (GhostNGram.checkLocal c2909M c2909S 1) c2909tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2909tll c2909tlr (by decide +kernel) c2909tll_closed c2909tlr_closed
theorem c2909trl_closed : every (GhostNGram.checkLocal c2909M c2909S 1) c2909trl.values = true := by
  decide +kernel
theorem c2909trr_closed : every (GhostNGram.checkLocal c2909M c2909S 1) c2909trr.values = true := by
  decide +kernel
theorem c2909tr_closed : every (GhostNGram.checkLocal c2909M c2909S 1) c2909tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2909trl c2909trr (by decide +kernel) c2909trl_closed c2909trr_closed
theorem c2909t_closed : every (GhostNGram.checkLocal c2909M c2909S 1) c2909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2909tl c2909tr (by decide +kernel) c2909tl_closed c2909tr_closed
noncomputable def c2909 : VerifiedNonhalting4 := ⟨c2909M,
  GhostNGram.check_neverHalts c2909M c2909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2909t_closed)⟩
noncomputable def c2910M : Machine 4 := unpackMachine4 3630245377
noncomputable def c2910tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x97d8c0a52a8000302d4aa0000c097a9012fab1cea40002a64abd25f6a99ce8a0000c0a5290000a990000000ca040001923281000004bed100000000180000163246000028009b2cae740000a075290000a99
noncomputable def c2910tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x880097dbcea4001a55cabd25ec957d4a4001a55c055bec6d2794a4001a55d7a90006957ae74001a45c05580004830000fb1920f52a8009cbe000b632563800001368965eaa04bd96a55c8000d27
noncomputable def c2910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c2910tl c2910tr
noncomputable def c2910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x12fb012fb1920025f630000), (unpackWindows 11 3 5 0x15ce8abd4ab9d4ab9d497a96a5294a402ac0028000), c2910t⟩
theorem c2910tl_closed : every (GhostNGram.checkLocal c2910M c2910S 2) c2910tl.values = true := by
  decide +kernel
theorem c2910tr_closed : every (GhostNGram.checkLocal c2910M c2910S 2) c2910tr.values = true := by
  decide +kernel
theorem c2910t_closed : every (GhostNGram.checkLocal c2910M c2910S 2) c2910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c2910tl c2910tr (by decide +kernel) c2910tl_closed c2910tr_closed
noncomputable def c2910 : VerifiedNonhalting4 := ⟨c2910M,
  GhostNGram.check_neverHalts c2910M c2910S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2910t_closed)⟩
noncomputable def c2911M : Machine 4 := unpackMachine4 4910245377
noncomputable def c2911tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3c20c0f80f02f000bcc02f3c0803cc003c430cc000c000f00f33003f1
noncomputable def c2911tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f03cff0f0c3cc3cf33c03c0c333f0cc3cfe00cf830fe3c0ccff33
noncomputable def c2911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15422) c2911tl c2911tr
noncomputable def c2911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2911t⟩
theorem c2911tl_closed : every (GhostNGram.checkLocal c2911M c2911S 2) c2911tl.values = true := by
  decide +kernel
theorem c2911tr_closed : every (GhostNGram.checkLocal c2911M c2911S 2) c2911tr.values = true := by
  decide +kernel
theorem c2911t_closed : every (GhostNGram.checkLocal c2911M c2911S 2) c2911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15422) c2911tl c2911tr (by decide +kernel) c2911tl_closed c2911tr_closed
noncomputable def c2911 : VerifiedNonhalting4 := ⟨c2911M,
  GhostNGram.check_neverHalts c2911M c2911S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2911t_closed)⟩
noncomputable def c2912M : Machine 4 := unpackMachine4 8750245377
noncomputable def c2912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3e30f833e0c080f10fc403e0f300cc3330c0c00c00f03c30fcc
noncomputable def c2912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03cff3ffcff0f33ccf33fcccc333ff8033f0cfcf3
noncomputable def c2912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2912tl c2912tr
noncomputable def c2912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2912t⟩
theorem c2912tl_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912tl.values = true := by
  decide +kernel
theorem c2912tr_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912tr.values = true := by
  decide +kernel
theorem c2912t_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2912tl c2912tr (by decide +kernel) c2912tl_closed c2912tr_closed
noncomputable def c2912 : VerifiedNonhalting4 := ⟨c2912M,
  GhostNGram.check_neverHalts c2912M c2912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2912t_closed)⟩
noncomputable def c2913M : Machine 4 := unpackMachine4 11310245377
noncomputable def c2913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf8cfe0c08c3e0cf8fcc03c4ccc00c00f00f303f1
noncomputable def c2913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fff3f03ff0f33cfcf300cfc33fcccff3
noncomputable def c2913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2913tl c2913tr
noncomputable def c2913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2913t⟩
theorem c2913tl_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913tl.values = true := by
  decide +kernel
theorem c2913tr_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913tr.values = true := by
  decide +kernel
theorem c2913t_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2913tl c2913tr (by decide +kernel) c2913tl_closed c2913tr_closed
noncomputable def c2913 : VerifiedNonhalting4 := ⟨c2913M,
  GhostNGram.check_neverHalts c2913M c2913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2913t_closed)⟩
noncomputable def c2914M : Machine 4 := unpackMachine4 12590245377
noncomputable def c2914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe3ff833e0c08c3e3cf8fcc03c4ccc00c00f00f303f1
noncomputable def c2914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3cf0f303fc0ffc3cff3ffcccf3f0cff33f3cc00f
noncomputable def c2914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2914tl c2914tr
noncomputable def c2914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2914t⟩
theorem c2914tl_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914tl.values = true := by
  decide +kernel
theorem c2914tr_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914tr.values = true := by
  decide +kernel
theorem c2914t_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2914tl c2914tr (by decide +kernel) c2914tl_closed c2914tr_closed
noncomputable def c2914 : VerifiedNonhalting4 := ⟨c2914M,
  GhostNGram.check_neverHalts c2914M c2914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2914t_closed)⟩
noncomputable def c2915M : Machine 4 := unpackMachine4 16430245377
noncomputable def c2915tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc7f031ff0c43ccc000c000f00c33003cc
noncomputable def c2915tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fbff02fcf0bfc0200fc7f3f1fc0080f02
noncomputable def c2915tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2915tll c2915tlr
noncomputable def c2915trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0ccf033030cc3cfe00cf830fefc3fbfcfe
noncomputable def c2915trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcfffc3f3fcfff03f0c3cc3cf33c0fcfc3f
noncomputable def c2915tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65331) c2915trl c2915trr
noncomputable def c2915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15422) c2915tl c2915tr
noncomputable def c2915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 4 3 2 0xfcf0c0), c2915t⟩
theorem c2915tll_closed : every (GhostNGram.checkLocal c2915M c2915S 2) c2915tll.values = true := by
  decide +kernel
theorem c2915tlr_closed : every (GhostNGram.checkLocal c2915M c2915S 2) c2915tlr.values = true := by
  decide +kernel
theorem c2915tl_closed : every (GhostNGram.checkLocal c2915M c2915S 2) c2915tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2915tll c2915tlr (by decide +kernel) c2915tll_closed c2915tlr_closed
theorem c2915trl_closed : every (GhostNGram.checkLocal c2915M c2915S 2) c2915trl.values = true := by
  decide +kernel
theorem c2915trr_closed : every (GhostNGram.checkLocal c2915M c2915S 2) c2915trr.values = true := by
  decide +kernel
theorem c2915tr_closed : every (GhostNGram.checkLocal c2915M c2915S 2) c2915tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65331) c2915trl c2915trr (by decide +kernel) c2915trl_closed c2915trr_closed
theorem c2915t_closed : every (GhostNGram.checkLocal c2915M c2915S 2) c2915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15422) c2915tl c2915tr (by decide +kernel) c2915tl_closed c2915tr_closed
noncomputable def c2915 : VerifiedNonhalting4 := ⟨c2915M,
  GhostNGram.check_neverHalts c2915M c2915S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2915t_closed)⟩
noncomputable def c2916M : Machine 4 := unpackMachine4 17710245377
noncomputable def c2916tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13f33fcc03c7ccc00c00f033303cc
noncomputable def c2916tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfbc3e0cfbfc20c0bf02f308c3e
noncomputable def c2916tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2916tll c2916tlr
noncomputable def c2916trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cfc33fccfffe33fbcfe3ff8033
noncomputable def c2916trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3f3fcfff330fcf3f
noncomputable def c2916tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2916trl c2916trr
noncomputable def c2916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2916tl c2916tr
noncomputable def c2916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2916t⟩
theorem c2916tll_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916tll.values = true := by
  decide +kernel
theorem c2916tlr_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916tlr.values = true := by
  decide +kernel
theorem c2916tl_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2916tll c2916tlr (by decide +kernel) c2916tll_closed c2916tlr_closed
theorem c2916trl_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916trl.values = true := by
  decide +kernel
theorem c2916trr_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916trr.values = true := by
  decide +kernel
theorem c2916tr_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2916trl c2916trr (by decide +kernel) c2916trl_closed c2916trr_closed
theorem c2916t_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2916tl c2916tr (by decide +kernel) c2916tl_closed c2916tr_closed
noncomputable def c2916 : VerifiedNonhalting4 := ⟨c2916M,
  GhostNGram.check_neverHalts c2916M c2916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2916t_closed)⟩
noncomputable def c2917M : Machine 4 := unpackMachine4 18990245377
noncomputable def c2917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e3cf830203c43f130f83cc3f30ccc00c00f0f333fcc
noncomputable def c2917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f3fcfff3fcfff3333cc03333f8ffef0cfcf3
noncomputable def c2917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2917tl c2917tr
noncomputable def c2917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2917t⟩
theorem c2917tl_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917tl.values = true := by
  decide +kernel
theorem c2917tr_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917tr.values = true := by
  decide +kernel
theorem c2917t_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2917tl c2917tr (by decide +kernel) c2917tl_closed c2917tr_closed
noncomputable def c2917 : VerifiedNonhalting4 := ⟨c2917M,
  GhostNGram.check_neverHalts c2917M c2917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2917t_closed)⟩
noncomputable def c2918M : Machine 4 := unpackMachine4 21550245377
noncomputable def c2918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf8cfe0c08c3e0cf8fcc03c4ccc00c00f00f303f1
noncomputable def c2918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffff3f0fff3f33cfcf300cfc33fcccff3
noncomputable def c2918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2918tl c2918tr
noncomputable def c2918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2918t⟩
theorem c2918tl_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918tl.values = true := by
  decide +kernel
theorem c2918tr_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918tr.values = true := by
  decide +kernel
theorem c2918t_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2918tl c2918tr (by decide +kernel) c2918tl_closed c2918tr_closed
noncomputable def c2918 : VerifiedNonhalting4 := ⟨c2918M,
  GhostNGram.check_neverHalts c2918M c2918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2918t_closed)⟩
noncomputable def c2919M : Machine 4 := unpackMachine4 24110245377
noncomputable def c2919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf8cfe0c08c3e0cf8fcc03c4ccc00c00f00f303f1
noncomputable def c2919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffff3f0fff3f33cfcf300cfc33fcccff3
noncomputable def c2919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2919tl c2919tr
noncomputable def c2919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2919t⟩
theorem c2919tl_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919tl.values = true := by
  decide +kernel
theorem c2919tr_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919tr.values = true := by
  decide +kernel
theorem c2919t_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2919tl c2919tr (by decide +kernel) c2919tl_closed c2919tr_closed
noncomputable def c2919 : VerifiedNonhalting4 := ⟨c2919M,
  GhostNGram.check_neverHalts c2919M c2919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2919t_closed)⟩
noncomputable def c2920M : Machine 4 := unpackMachine4 25390245377
noncomputable def c2920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f8ffe0cf830230f8f3e03c43cc3f303f000c00f033303f1
noncomputable def c2920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fff3f33fc3ffffcc3f33fcccf3f0cff33f3cfc3f
noncomputable def c2920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2920tl c2920tr
noncomputable def c2920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2920t⟩
theorem c2920tl_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920tl.values = true := by
  decide +kernel
theorem c2920tr_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920tr.values = true := by
  decide +kernel
theorem c2920t_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2920tl c2920tr (by decide +kernel) c2920tl_closed c2920tr_closed
noncomputable def c2920 : VerifiedNonhalting4 := ⟨c2920M,
  GhostNGram.check_neverHalts c2920M c2920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2920t_closed)⟩
noncomputable def c2921M : Machine 4 := unpackMachine4 1070581377
noncomputable def c2921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcd003700d03c73cc00c70f13330ff0ffc0cf000c3c30f3c03cc
noncomputable def c2921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3ccf8c3e0cfbc33ccc8c320ccb3cd33343cd3f34f32
noncomputable def c2921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2921tl c2921tr
noncomputable def c2921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2921t⟩
theorem c2921tl_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921tl.values = true := by
  decide +kernel
theorem c2921tr_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921tr.values = true := by
  decide +kernel
theorem c2921t_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2921tl c2921tr (by decide +kernel) c2921tl_closed c2921tr_closed
noncomputable def c2921 : VerifiedNonhalting4 := ⟨c2921M,
  GhostNGram.check_neverHalts c2921M c2921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2921t_closed)⟩
noncomputable def c2922M : Machine 4 := unpackMachine4 1070613377
noncomputable def c2922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0f30fcc03c4ff000c033033c0ccc
noncomputable def c2922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcfc3330f833e3cfbf33
noncomputable def c2922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2922tl c2922tr
noncomputable def c2922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2922t⟩
theorem c2922tl_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922tl.values = true := by
  decide +kernel
theorem c2922tr_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922tr.values = true := by
  decide +kernel
theorem c2922t_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2922tl c2922tr (by decide +kernel) c2922tl_closed c2922tr_closed
noncomputable def c2922 : VerifiedNonhalting4 := ⟨c2922M,
  GhostNGram.check_neverHalts c2922M c2922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2922t_closed)⟩
noncomputable def c2923M : Machine 4 := unpackMachine4 1070661377
noncomputable def c2923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd03c7fccf0c7c3d0f30cccf330cf000c3c303fc0fcc
noncomputable def c2923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcccf3fcfbc33f3ccc3e0cfbc323ff7ffd0cc8f3e
noncomputable def c2923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2923tl c2923tr
noncomputable def c2923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2923t⟩
theorem c2923tl_closed : every (GhostNGram.checkLocal c2923M c2923S 1) c2923tl.values = true := by
  decide +kernel
theorem c2923tr_closed : every (GhostNGram.checkLocal c2923M c2923S 1) c2923tr.values = true := by
  decide +kernel
theorem c2923t_closed : every (GhostNGram.checkLocal c2923M c2923S 1) c2923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2923tl c2923tr (by decide +kernel) c2923tl_closed c2923tr_closed
noncomputable def c2923 : VerifiedNonhalting4 := ⟨c2923M,
  GhostNGram.check_neverHalts c2923M c2923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2923t_closed)⟩
noncomputable def c2924M : Machine 4 := unpackMachine4 1070709377
noncomputable def c2924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3f0cccf330f83320fc833e03c43cc3f30ff000c0cf033303fd
noncomputable def c2924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2924t⟩
theorem c2924t_closed : every (GhostNGram.checkLocal c2924M c2924S 1) c2924t.values = true := by
  decide +kernel
noncomputable def c2924 : VerifiedNonhalting4 := ⟨c2924M,
  GhostNGram.check_neverHalts c2924M c2924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2924t_closed)⟩
noncomputable def c2925M : Machine 4 := unpackMachine4 2350725377
noncomputable def c2925tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccf3303cccf330cc00c3030c030ccc
noncomputable def c2925tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbff130cbcf1f0c40f133c4ff1
noncomputable def c2925tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2925tll c2925tlr
noncomputable def c2925trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f8f3efcfbc3e3ccbf3230f833e
noncomputable def c2925trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fc0ff33cff3f0cccf3f3cfff3
noncomputable def c2925tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2925trl c2925trr
noncomputable def c2925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2925tl c2925tr
noncomputable def c2925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2925t⟩
theorem c2925tll_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925tll.values = true := by
  decide +kernel
theorem c2925tlr_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925tlr.values = true := by
  decide +kernel
theorem c2925tl_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2925tll c2925tlr (by decide +kernel) c2925tll_closed c2925tlr_closed
theorem c2925trl_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925trl.values = true := by
  decide +kernel
theorem c2925trr_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925trr.values = true := by
  decide +kernel
theorem c2925tr_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2925trl c2925trr (by decide +kernel) c2925trl_closed c2925trr_closed
theorem c2925t_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2925tl c2925tr (by decide +kernel) c2925tl_closed c2925tr_closed
noncomputable def c2925 : VerifiedNonhalting4 := ⟨c2925M,
  GhostNGram.check_neverHalts c2925M c2925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2925t_closed)⟩
noncomputable def c2926M : Machine 4 := unpackMachine4 3630725377
noncomputable def c2926tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfc73032fc0c400f10cfc7c3ccf00c730cc000c030cc00f30f031
noncomputable def c2926tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3cff00ffc3f8f0330c3cc033ef0cfbff3203cc8ff320c0f8f0fe
noncomputable def c2926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2926tl c2926tr
noncomputable def c2926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2926t⟩
theorem c2926tl_closed : every (GhostNGram.checkLocal c2926M c2926S 2) c2926tl.values = true := by
  decide +kernel
theorem c2926tr_closed : every (GhostNGram.checkLocal c2926M c2926S 2) c2926tr.values = true := by
  decide +kernel
theorem c2926t_closed : every (GhostNGram.checkLocal c2926M c2926S 2) c2926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2926tl c2926tr (by decide +kernel) c2926tl_closed c2926tr_closed
noncomputable def c2926 : VerifiedNonhalting4 := ⟨c2926M,
  GhostNGram.check_neverHalts c2926M c2926S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2926t_closed)⟩
noncomputable def c2927M : Machine 4 := unpackMachine4 4910725377
noncomputable def c2927tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc31f0c73cc3f33fcc3333ccc00c00ccc3303cc
noncomputable def c2927tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccbc320ccb3323fc7ff1c3c4cf1f3c7032
noncomputable def c2927tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2927tll c2927tlr
noncomputable def c2927trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe30cf0fef3fb3feccf8f3e30fbc3e0cfbf3e
noncomputable def c2927trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfffccc0f33cfcf33fcfc0f
noncomputable def c2927tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2927trl c2927trr
noncomputable def c2927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2927tl c2927tr
noncomputable def c2927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2927t⟩
theorem c2927tll_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927tll.values = true := by
  decide +kernel
theorem c2927tlr_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927tlr.values = true := by
  decide +kernel
theorem c2927tl_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2927tll c2927tlr (by decide +kernel) c2927tll_closed c2927tlr_closed
theorem c2927trl_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927trl.values = true := by
  decide +kernel
theorem c2927trr_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927trr.values = true := by
  decide +kernel
theorem c2927tr_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2927trl c2927trr (by decide +kernel) c2927trl_closed c2927trr_closed
theorem c2927t_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2927tl c2927tr (by decide +kernel) c2927tl_closed c2927tr_closed
noncomputable def c2927 : VerifiedNonhalting4 := ⟨c2927M,
  GhostNGram.check_neverHalts c2927M c2927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2927t_closed)⟩
noncomputable def c2928M : Machine 4 := unpackMachine4 8750725377
noncomputable def c2928tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3300cc3330f0c00c0c0cf033f0c
noncomputable def c2928tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f833200f8cf13f33fcc03c4ff1
noncomputable def c2928tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2928tll c2928tlr
noncomputable def c2928trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccc33f0cfcfe0cf8f3efcfbffe
noncomputable def c2928trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fff333cfcf33fcfc0f
noncomputable def c2928tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2928trl c2928trr
noncomputable def c2928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2928tl c2928tr
noncomputable def c2928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2928t⟩
theorem c2928tll_closed : every (GhostNGram.checkLocal c2928M c2928S 1) c2928tll.values = true := by
  decide +kernel
theorem c2928tlr_closed : every (GhostNGram.checkLocal c2928M c2928S 1) c2928tlr.values = true := by
  decide +kernel
theorem c2928tl_closed : every (GhostNGram.checkLocal c2928M c2928S 1) c2928tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2928tll c2928tlr (by decide +kernel) c2928tll_closed c2928tlr_closed
theorem c2928trl_closed : every (GhostNGram.checkLocal c2928M c2928S 1) c2928trl.values = true := by
  decide +kernel
theorem c2928trr_closed : every (GhostNGram.checkLocal c2928M c2928S 1) c2928trr.values = true := by
  decide +kernel
theorem c2928tr_closed : every (GhostNGram.checkLocal c2928M c2928S 1) c2928tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2928trl c2928trr (by decide +kernel) c2928trl_closed c2928trr_closed
theorem c2928t_closed : every (GhostNGram.checkLocal c2928M c2928S 1) c2928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2928tl c2928tr (by decide +kernel) c2928tl_closed c2928tr_closed
noncomputable def c2928 : VerifiedNonhalting4 := ⟨c2928M,
  GhostNGram.check_neverHalts c2928M c2928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2928t_closed)⟩
noncomputable def c2929M : Machine 4 := unpackMachine4 11310725377
noncomputable def c2929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e33c4ff10cc8fccff33ccc00c0ccc0f300f1
noncomputable def c2929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcf3fcfff3f03fc3333cfcfe3cfbf3efffbcf3
noncomputable def c2929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2929tl c2929tr
noncomputable def c2929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2929t⟩
theorem c2929tl_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929tl.values = true := by
  decide +kernel
theorem c2929tr_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929tr.values = true := by
  decide +kernel
theorem c2929t_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2929tl c2929tr (by decide +kernel) c2929tl_closed c2929tr_closed
noncomputable def c2929 : VerifiedNonhalting4 := ⟨c2929M,
  GhostNGram.check_neverHalts c2929M c2929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2929t_closed)⟩
noncomputable def c2930M : Machine 4 := unpackMachine4 12590725377
noncomputable def c2930tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4fccff33ccc00c00f033303cc
noncomputable def c2930tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf833e3cf8c3e0fc4ff10ccbc3e
noncomputable def c2930tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2930tll c2930tlr
noncomputable def c2930trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3333cc033f3f8ffefffbc33
noncomputable def c2930trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0fffcc00f303cf0f
noncomputable def c2930tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2930trl c2930trr
noncomputable def c2930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2930tl c2930tr
noncomputable def c2930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2930t⟩
theorem c2930tll_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930tll.values = true := by
  decide +kernel
theorem c2930tlr_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930tlr.values = true := by
  decide +kernel
theorem c2930tl_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2930tll c2930tlr (by decide +kernel) c2930tll_closed c2930tlr_closed
theorem c2930trl_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930trl.values = true := by
  decide +kernel
theorem c2930trr_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930trr.values = true := by
  decide +kernel
theorem c2930tr_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2930trl c2930trr (by decide +kernel) c2930trl_closed c2930trr_closed
theorem c2930t_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2930tl c2930tr (by decide +kernel) c2930tl_closed c2930tr_closed
noncomputable def c2930 : VerifiedNonhalting4 := ⟨c2930M,
  GhostNGram.check_neverHalts c2930M c2930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2930t_closed)⟩
noncomputable def c2931M : Machine 4 := unpackMachine4 16430725377
noncomputable def c2931t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3cff03f3c3f8303e00cf8f033fc0c800f10cfc403cc000c030ccfc0c40f32
noncomputable def c2931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2931t⟩
theorem c2931t_closed : every (GhostNGram.checkLocal c2931M c2931S 2) c2931t.values = true := by
  decide +kernel
noncomputable def c2931 : VerifiedNonhalting4 := ⟨c2931M,
  GhostNGram.check_neverHalts c2931M c2931S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2931t_closed)⟩
noncomputable def c2932M : Machine 4 := unpackMachine4 17710725377
noncomputable def c2932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33230f8ff103c4cf1f0c8fccff33ccc00c0ccc0f33c31
noncomputable def c2932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffff3f3ccff3f0ffffef0cff3e0cf8f3ef3f8cf3
noncomputable def c2932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2932tl c2932tr
noncomputable def c2932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2932t⟩
theorem c2932tl_closed : every (GhostNGram.checkLocal c2932M c2932S 1) c2932tl.values = true := by
  decide +kernel
theorem c2932tr_closed : every (GhostNGram.checkLocal c2932M c2932S 1) c2932tr.values = true := by
  decide +kernel
theorem c2932t_closed : every (GhostNGram.checkLocal c2932M c2932S 1) c2932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2932tl c2932tr (by decide +kernel) c2932tl_closed c2932tr_closed
noncomputable def c2932 : VerifiedNonhalting4 := ⟨c2932M,
  GhostNGram.check_neverHalts c2932M c2932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2932t_closed)⟩
noncomputable def c2933M : Machine 4 := unpackMachine4 18990725377
noncomputable def c2933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e33c4ff10cc8fccff33ccc00c0ccc0f300f1
noncomputable def c2933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff3fcfff3f0ffc3333cfcfe3cfbf3efffbcf3
noncomputable def c2933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2933tl c2933tr
noncomputable def c2933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2933t⟩
theorem c2933tl_closed : every (GhostNGram.checkLocal c2933M c2933S 1) c2933tl.values = true := by
  decide +kernel
theorem c2933tr_closed : every (GhostNGram.checkLocal c2933M c2933S 1) c2933tr.values = true := by
  decide +kernel
theorem c2933t_closed : every (GhostNGram.checkLocal c2933M c2933S 1) c2933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2933tl c2933tr (by decide +kernel) c2933tl_closed c2933tr_closed
noncomputable def c2933 : VerifiedNonhalting4 := ⟨c2933M,
  GhostNGram.check_neverHalts c2933M c2933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2933t_closed)⟩
noncomputable def c2934M : Machine 4 := unpackMachine4 21550725377
noncomputable def c2934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e33c4ff10cc8fccff33ccc00c0ccc0f300f1
noncomputable def c2934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff3fcfff3f0ffc3333cfcfe3cfbf3efffbcf3
noncomputable def c2934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2934tl c2934tr
noncomputable def c2934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2934t⟩
theorem c2934tl_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934tl.values = true := by
  decide +kernel
theorem c2934tr_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934tr.values = true := by
  decide +kernel
theorem c2934t_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2934tl c2934tr (by decide +kernel) c2934tl_closed c2934tr_closed
noncomputable def c2934 : VerifiedNonhalting4 := ⟨c2934M,
  GhostNGram.check_neverHalts c2934M c2934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2934t_closed)⟩
noncomputable def c2935M : Machine 4 := unpackMachine4 24110725377
noncomputable def c2935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3e0cf833233c4ff130f8fccff33ccc00c0ccc0f300f1
noncomputable def c2935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffff3f3ccff3f0ffffef0cfcfefcf8cfe3ff8cf3
noncomputable def c2935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2935tl c2935tr
noncomputable def c2935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2935t⟩
theorem c2935tl_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935tl.values = true := by
  decide +kernel
theorem c2935tr_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935tr.values = true := by
  decide +kernel
theorem c2935t_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2935tl c2935tr (by decide +kernel) c2935tl_closed c2935tr_closed
noncomputable def c2935 : VerifiedNonhalting4 := ⟨c2935M,
  GhostNGram.check_neverHalts c2935M c2935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2935t_closed)⟩
noncomputable def c2936M : Machine 4 := unpackMachine4 25390725377
noncomputable def c2936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfbc3e0cf83320fc4ff130f80f13f33fccf3300300fc0ccc0f30cf1
noncomputable def c2936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccffffcfc3ff3fc3f333cfcf3fff8cfef3f8ffef0ccff3
noncomputable def c2936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2936tl c2936tr
noncomputable def c2936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2936t⟩
theorem c2936tl_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936tl.values = true := by
  decide +kernel
theorem c2936tr_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936tr.values = true := by
  decide +kernel
theorem c2936t_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2936tl c2936tr (by decide +kernel) c2936tl_closed c2936tr_closed
noncomputable def c2936 : VerifiedNonhalting4 := ⟨c2936M,
  GhostNGram.check_neverHalts c2936M c2936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2936t_closed)⟩
noncomputable def c2937M : Machine 4 := unpackMachine4 3630885377
noncomputable def c2937tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc8ff32cc0c8f032fc0cbc3ccf00c730cc000c030cc00f3000f1
noncomputable def c2937tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f3fc03ff0fe3c0cc30f300cfbc33e0cfcbf3f20c0f8f0fe
noncomputable def c2937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261938) c2937tl c2937tr
noncomputable def c2937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2937t⟩
theorem c2937tl_closed : every (GhostNGram.checkLocal c2937M c2937S 2) c2937tl.values = true := by
  decide +kernel
theorem c2937tr_closed : every (GhostNGram.checkLocal c2937M c2937S 2) c2937tr.values = true := by
  decide +kernel
theorem c2937t_closed : every (GhostNGram.checkLocal c2937M c2937S 2) c2937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261938) c2937tl c2937tr (by decide +kernel) c2937tl_closed c2937tr_closed
noncomputable def c2937 : VerifiedNonhalting4 := ⟨c2937M,
  GhostNGram.check_neverHalts c2937M c2937S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2937t_closed)⟩
noncomputable def c2938M : Machine 4 := unpackMachine4 12590885377
noncomputable def c2938tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4fccff33ccc00c00f033303cc
noncomputable def c2938tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf833e3cf8c3e0cc8cf23fcbc3e
noncomputable def c2938tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2938tll c2938tlr
noncomputable def c2938trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3333cc033f3f8ffefffbc33
noncomputable def c2938trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0fffcc00f303cf0f
noncomputable def c2938tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2938trl c2938trr
noncomputable def c2938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2938tl c2938tr
noncomputable def c2938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2938t⟩
theorem c2938tll_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938tll.values = true := by
  decide +kernel
theorem c2938tlr_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938tlr.values = true := by
  decide +kernel
theorem c2938tl_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2938tll c2938tlr (by decide +kernel) c2938tll_closed c2938tlr_closed
theorem c2938trl_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938trl.values = true := by
  decide +kernel
theorem c2938trr_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938trr.values = true := by
  decide +kernel
theorem c2938tr_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2938trl c2938trr (by decide +kernel) c2938trl_closed c2938trr_closed
theorem c2938t_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2938tl c2938tr (by decide +kernel) c2938tl_closed c2938tr_closed
noncomputable def c2938 : VerifiedNonhalting4 := ⟨c2938M,
  GhostNGram.check_neverHalts c2938M c2938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2938t_closed)⟩
noncomputable def c2939M : Machine 4 := unpackMachine4 16430885377
noncomputable def c2939t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3cff03f3c3f8303e00cf8f03303cc800f1fc0c803cc000c030ccfc0c433f2
noncomputable def c2939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2939t⟩
theorem c2939t_closed : every (GhostNGram.checkLocal c2939M c2939S 2) c2939t.values = true := by
  decide +kernel
noncomputable def c2939 : VerifiedNonhalting4 := ⟨c2939M,
  GhostNGram.check_neverHalts c2939M c2939S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2939t_closed)⟩
noncomputable def c2940M : Machine 4 := unpackMachine4 25390885377
noncomputable def c2940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfbc3e0cf8ff20cc8cf230f80f13f33fccf3300300fc0ccc0f303f1
noncomputable def c2940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccffffcfc3ff3fc3f333cfcf3fff8cfef3f8ffef0ccff3
noncomputable def c2940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2940tl c2940tr
noncomputable def c2940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2940t⟩
theorem c2940tl_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940tl.values = true := by
  decide +kernel
theorem c2940tr_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940tr.values = true := by
  decide +kernel
theorem c2940t_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2940tl c2940tr (by decide +kernel) c2940tl_closed c2940tr_closed
noncomputable def c2940 : VerifiedNonhalting4 := ⟨c2940M,
  GhostNGram.check_neverHalts c2940M c2940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2940t_closed)⟩
noncomputable def c2941M : Machine 4 := unpackMachine4 2351365377
noncomputable def c2941tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cc333300ccc300cc03c30f000c3030ccc33f0
noncomputable def c2941tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff130cbcf10fc4ff1ff300f10f333cc3f30cf1
noncomputable def c2941tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2941tll c2941tlr
noncomputable def c2941trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe3ff8f3efcf8cfe30fbc3e0cc8f32fcc833e
noncomputable def c2941trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccff3ccff3f0cff3333cfff3
noncomputable def c2941tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2941trl c2941trr
noncomputable def c2941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2941tl c2941tr
noncomputable def c2941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2941t⟩
theorem c2941tll_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941tll.values = true := by
  decide +kernel
theorem c2941tlr_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941tlr.values = true := by
  decide +kernel
theorem c2941tl_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2941tll c2941tlr (by decide +kernel) c2941tll_closed c2941tlr_closed
theorem c2941trl_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941trl.values = true := by
  decide +kernel
theorem c2941trr_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941trr.values = true := by
  decide +kernel
theorem c2941tr_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2941trl c2941trr (by decide +kernel) c2941trl_closed c2941trr_closed
theorem c2941t_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2941tl c2941tr (by decide +kernel) c2941tl_closed c2941tr_closed
noncomputable def c2941 : VerifiedNonhalting4 := ⟨c2941M,
  GhostNGram.check_neverHalts c2941M c2941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2941t_closed)⟩
noncomputable def c2942M : Machine 4 := unpackMachine4 3631365377
noncomputable def c2942tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6eec04bf130000012fc4c2aec04bf1300028009c2c000000006000003f071806ef8001e050002bf1fc2c
noncomputable def c2942tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdd9a787f1b37668009c545d9a787f1b1bbb63efc4c6eed0fbf13000063efc4c2aed8fbf1317668009c54
noncomputable def c2942tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737463434316) c2942tlll c2942tllr
noncomputable def c2942tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2aed0fbdb84abb012f6e16eec04bdb8400060e3281dd9afc7f1b1bbe00002810000000ca05bbb00076c1
noncomputable def c2942tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4e2658002800058e000afc1d63800025f83822aed8fbdb85bbb63ef6e1df0a0000e080007df8382
noncomputable def c2942tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1905694537441) c2942tlrl c2942tlrr
noncomputable def c2942tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1608128789612) c2942tll c2942tlr
noncomputable def c2942trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5d9a00276f8abb63f89b66eed8fe26d8abb43f89b6dd9a0002a78abb01389b66eec04e26d9bbb43f89b6
noncomputable def c2942trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb377f7e3f6acdda5f8fda0157f7e3f6b766bf1fdbe5d9a787f6fb7669e1fdbe5d9afc7f6f8055a5f8fda
noncomputable def c2942trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3807085895102) c2942trll c2942trlr
noncomputable def c2942trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb377f7e2dfecdd80f0b7fb37697e2dfd769bf1f7e3dda6787df8c009bf1f7e3dda6fc7df8f76980097e300260025f8d76980097e30157f7e2c7c0558000483b36a000120c055a5f8b1fb376000389d7699e1f7e3
noncomputable def c2942tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3083116417010) c2942trl c2942trr
noncomputable def c2942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 104827286) c2942tl c2942tr
noncomputable def c2942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x7e3e787fefc25f801e18fbe1f7812f0012fc1c0038000), (unpackWindows 9 3 5 0x377cb376ddd8abb6ecd5d9a02ac0028000), c2942t⟩
theorem c2942tlll_closed : every (GhostNGram.checkLocal c2942M c2942S 2) c2942tlll.values = true := by
  decide +kernel
theorem c2942tllr_closed : every (GhostNGram.checkLocal c2942M c2942S 2) c2942tllr.values = true := by
  decide +kernel
theorem c2942tll_closed : every (GhostNGram.checkLocal c2942M c2942S 2) c2942tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737463434316) c2942tlll c2942tllr (by decide +kernel) c2942tlll_closed c2942tllr_closed
theorem c2942tlrl_closed : every (GhostNGram.checkLocal c2942M c2942S 2) c2942tlrl.values = true := by
  decide +kernel
theorem c2942tlrr_closed : every (GhostNGram.checkLocal c2942M c2942S 2) c2942tlrr.values = true := by
  decide +kernel
theorem c2942tlr_closed : every (GhostNGram.checkLocal c2942M c2942S 2) c2942tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1905694537441) c2942tlrl c2942tlrr (by decide +kernel) c2942tlrl_closed c2942tlrr_closed
theorem c2942tl_closed : every (GhostNGram.checkLocal c2942M c2942S 2) c2942tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1608128789612) c2942tll c2942tlr (by decide +kernel) c2942tll_closed c2942tlr_closed
theorem c2942trll_closed : every (GhostNGram.checkLocal c2942M c2942S 2) c2942trll.values = true := by
  decide +kernel
theorem c2942trlr_closed : every (GhostNGram.checkLocal c2942M c2942S 2) c2942trlr.values = true := by
  decide +kernel
theorem c2942trl_closed : every (GhostNGram.checkLocal c2942M c2942S 2) c2942trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3807085895102) c2942trll c2942trlr (by decide +kernel) c2942trll_closed c2942trlr_closed
theorem c2942trr_closed : every (GhostNGram.checkLocal c2942M c2942S 2) c2942trr.values = true := by
  decide +kernel
theorem c2942tr_closed : every (GhostNGram.checkLocal c2942M c2942S 2) c2942tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3083116417010) c2942trl c2942trr (by decide +kernel) c2942trl_closed c2942trr_closed
theorem c2942t_closed : every (GhostNGram.checkLocal c2942M c2942S 2) c2942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 104827286) c2942tl c2942tr (by decide +kernel) c2942tl_closed c2942tr_closed
noncomputable def c2942 : VerifiedNonhalting4 := ⟨c2942M,
  GhostNGram.check_neverHalts c2942M c2942S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2942t_closed)⟩
noncomputable def c2943M : Machine 4 := unpackMachine4 8751365377
noncomputable def c2943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f833e0cc80f10fc403e0f300cc3330c0c00c00f03c30fcc
noncomputable def c2943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03cff3ffcff0f33ccf33fcccc3333f8ffef0cfcf3
noncomputable def c2943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2943tl c2943tr
noncomputable def c2943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2943t⟩
theorem c2943tl_closed : every (GhostNGram.checkLocal c2943M c2943S 1) c2943tl.values = true := by
  decide +kernel
theorem c2943tr_closed : every (GhostNGram.checkLocal c2943M c2943S 1) c2943tr.values = true := by
  decide +kernel
theorem c2943t_closed : every (GhostNGram.checkLocal c2943M c2943S 1) c2943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2943tl c2943tr (by decide +kernel) c2943tl_closed c2943tr_closed
noncomputable def c2943 : VerifiedNonhalting4 := ⟨c2943M,
  GhostNGram.check_neverHalts c2943M c2943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2943t_closed)⟩
noncomputable def c2944M : Machine 4 := unpackMachine4 11311365377
noncomputable def c2944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e3cf83f10cc8c3e0f30fcc00c00f033300f1
noncomputable def c2944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fff3f03ff0f33cfcf33ffbc33fcccff3
noncomputable def c2944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2944tl c2944tr
noncomputable def c2944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2944t⟩
theorem c2944tl_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944tl.values = true := by
  decide +kernel
theorem c2944tr_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944tr.values = true := by
  decide +kernel
theorem c2944t_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2944tl c2944tr (by decide +kernel) c2944tl_closed c2944tr_closed
noncomputable def c2944 : VerifiedNonhalting4 := ⟨c2944M,
  GhostNGram.check_neverHalts c2944M c2944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2944t_closed)⟩
noncomputable def c2945M : Machine 4 := unpackMachine4 12591365377
noncomputable def c2945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe3ff833e0cc8c3e3cf8fcc03c4ccc00c00f00f303f1
noncomputable def c2945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3cf0f303fc0ffc3cff3ffcccf3f0cff33f3cc00f
noncomputable def c2945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2945tl c2945tr
noncomputable def c2945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2945t⟩
theorem c2945tl_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945tl.values = true := by
  decide +kernel
theorem c2945tr_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945tr.values = true := by
  decide +kernel
theorem c2945t_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2945tl c2945tr (by decide +kernel) c2945tl_closed c2945tr_closed
noncomputable def c2945 : VerifiedNonhalting4 := ⟨c2945M,
  GhostNGram.check_neverHalts c2945M c2945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2945t_closed)⟩
noncomputable def c2946M : Machine 4 := unpackMachine4 17711365377
noncomputable def c2946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fbff230fbf32f0c8332f3c80f13f33fccf33003003c0ccc0f303f1
noncomputable def c2946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3ffff3f3ccff3f0fff33fffbc33f3f8f3efcf8cfe3ff8cf3
noncomputable def c2946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2946tl c2946tr
noncomputable def c2946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2946t⟩
theorem c2946tl_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946tl.values = true := by
  decide +kernel
theorem c2946tr_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946tr.values = true := by
  decide +kernel
theorem c2946t_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2946tl c2946tr (by decide +kernel) c2946tl_closed c2946tr_closed
noncomputable def c2946 : VerifiedNonhalting4 := ⟨c2946M,
  GhostNGram.check_neverHalts c2946M c2946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2946t_closed)⟩
noncomputable def c2947M : Machine 4 := unpackMachine4 18991365377
noncomputable def c2947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e3cf833203c43f130f83cc3f30ccc00c00f0f333fcc
noncomputable def c2947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffffffcfc3ffcfccf3f3cfc3333f8ffefcccff3
noncomputable def c2947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2947tl c2947tr
noncomputable def c2947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2947t⟩
theorem c2947tl_closed : every (GhostNGram.checkLocal c2947M c2947S 1) c2947tl.values = true := by
  decide +kernel
theorem c2947tr_closed : every (GhostNGram.checkLocal c2947M c2947S 1) c2947tr.values = true := by
  decide +kernel
theorem c2947t_closed : every (GhostNGram.checkLocal c2947M c2947S 1) c2947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2947tl c2947tr (by decide +kernel) c2947tl_closed c2947tr_closed
noncomputable def c2947 : VerifiedNonhalting4 := ⟨c2947M,
  GhostNGram.check_neverHalts c2947M c2947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2947t_closed)⟩
noncomputable def c2948M : Machine 4 := unpackMachine4 21551365377
noncomputable def c2948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e3cf83f10cc8c3e0f30fcc00c00f033300f1
noncomputable def c2948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffff3f0fff3f33cfcf33ffbc33fcccff3
noncomputable def c2948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2948tl c2948tr
noncomputable def c2948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2948t⟩
theorem c2948tl_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948tl.values = true := by
  decide +kernel
theorem c2948tr_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948tr.values = true := by
  decide +kernel
theorem c2948t_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2948tl c2948tr (by decide +kernel) c2948tl_closed c2948tr_closed
noncomputable def c2948 : VerifiedNonhalting4 := ⟨c2948M,
  GhostNGram.check_neverHalts c2948M c2948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2948t_closed)⟩
noncomputable def c2949M : Machine 4 := unpackMachine4 24111365377
noncomputable def c2949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e3cf83f10cc8c3e0f30fcc00c00f033300f1
noncomputable def c2949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffff3f0fff3f33cfcf33ffbc33fcccff3
noncomputable def c2949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2949tl c2949tr
noncomputable def c2949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2949t⟩
theorem c2949tl_closed : every (GhostNGram.checkLocal c2949M c2949S 1) c2949tl.values = true := by
  decide +kernel
theorem c2949tr_closed : every (GhostNGram.checkLocal c2949M c2949S 1) c2949tr.values = true := by
  decide +kernel
theorem c2949t_closed : every (GhostNGram.checkLocal c2949M c2949S 1) c2949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2949tl c2949tr (by decide +kernel) c2949tl_closed c2949tr_closed
noncomputable def c2949 : VerifiedNonhalting4 := ⟨c2949M,
  GhostNGram.check_neverHalts c2949M c2949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2949t_closed)⟩
noncomputable def c2950M : Machine 4 := unpackMachine4 25391365377
noncomputable def c2950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f8ffe0cf833230f8f3e03c43cc3f303f000c00f033303f1
noncomputable def c2950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffcfccff0ffcff3ffcfcf3fccccf30fcfc3f
noncomputable def c2950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2950tl c2950tr
noncomputable def c2950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2950t⟩
theorem c2950tl_closed : every (GhostNGram.checkLocal c2950M c2950S 1) c2950tl.values = true := by
  decide +kernel
theorem c2950tr_closed : every (GhostNGram.checkLocal c2950M c2950S 1) c2950tr.values = true := by
  decide +kernel
theorem c2950t_closed : every (GhostNGram.checkLocal c2950M c2950S 1) c2950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2950tl c2950tr (by decide +kernel) c2950tl_closed c2950tr_closed
noncomputable def c2950 : VerifiedNonhalting4 := ⟨c2950M,
  GhostNGram.check_neverHalts c2950M c2950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2950t_closed)⟩
noncomputable def c2951M : Machine 4 := unpackMachine4 1071525377
noncomputable def c2951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff3fcccf3ef0cccf330f80f10cc83cc00c0ccc3f3033e
noncomputable def c2951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2951t⟩
theorem c2951t_closed : every (GhostNGram.checkLocal c2951M c2951S 1) c2951t.values = true := by
  decide +kernel
noncomputable def c2951 : VerifiedNonhalting4 := ⟨c2951M,
  GhostNGram.check_neverHalts c2951M c2951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2951t_closed)⟩
noncomputable def c2952M : Machine 4 := unpackMachine4 1071685377
noncomputable def c2952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc833203c8fcc00c0ccc0f300f1
noncomputable def c2952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcff330cf8f3ef0cccf3
noncomputable def c2952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2952tl c2952tr
noncomputable def c2952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2952t⟩
theorem c2952tl_closed : every (GhostNGram.checkLocal c2952M c2952S 1) c2952tl.values = true := by
  decide +kernel
theorem c2952tr_closed : every (GhostNGram.checkLocal c2952M c2952S 1) c2952tr.values = true := by
  decide +kernel
theorem c2952t_closed : every (GhostNGram.checkLocal c2952M c2952S 1) c2952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2952tl c2952tr (by decide +kernel) c2952tl_closed c2952tr_closed
noncomputable def c2952 : VerifiedNonhalting4 := ⟨c2952M,
  GhostNGram.check_neverHalts c2952M c2952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2952t_closed)⟩
noncomputable def c2953M : Machine 4 := unpackMachine4 2351845377
noncomputable def c2953tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc330cccc03030ccc303f0cfc333000c3030c3c000c
noncomputable def c2953tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc8c320fc4ff1ffc40f133c4fcc0f333ccff33cf1
noncomputable def c2953tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2953tll c2953tlr
noncomputable def c2953trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffbffefcf8cfef3fbc3e0cfbf320cc8f3230f8f3e
noncomputable def c2953trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcffc3c0cf333cff3ffcccf3fccc0f3f3cfc0f
noncomputable def c2953tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2953trl c2953trr
noncomputable def c2953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2953tl c2953tr
noncomputable def c2953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2953t⟩
theorem c2953tll_closed : every (GhostNGram.checkLocal c2953M c2953S 1) c2953tll.values = true := by
  decide +kernel
theorem c2953tlr_closed : every (GhostNGram.checkLocal c2953M c2953S 1) c2953tlr.values = true := by
  decide +kernel
theorem c2953tl_closed : every (GhostNGram.checkLocal c2953M c2953S 1) c2953tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2953tll c2953tlr (by decide +kernel) c2953tll_closed c2953tlr_closed
theorem c2953trl_closed : every (GhostNGram.checkLocal c2953M c2953S 1) c2953trl.values = true := by
  decide +kernel
theorem c2953trr_closed : every (GhostNGram.checkLocal c2953M c2953S 1) c2953trr.values = true := by
  decide +kernel
theorem c2953tr_closed : every (GhostNGram.checkLocal c2953M c2953S 1) c2953tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2953trl c2953trr (by decide +kernel) c2953trl_closed c2953trr_closed
theorem c2953t_closed : every (GhostNGram.checkLocal c2953M c2953S 1) c2953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2953tl c2953tr (by decide +kernel) c2953tl_closed c2953tr_closed
noncomputable def c2953 : VerifiedNonhalting4 := ⟨c2953M,
  GhostNGram.check_neverHalts c2953M c2953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2953t_closed)⟩
noncomputable def c2954M : Machine 4 := unpackMachine4 4911845377
noncomputable def c2954tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5b35ada4c2af0d6b693005b25ada4c2af096b693000835ada4c000a00268b0000012da3c0000000060000050e918000014da460000825ada4c
noncomputable def c2954tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x35b4dc2000ad6d376800001347962af096d2678abc35b499e000a0001638002d0e958e0000748ca040006d23281000096d0e08002d36958e
noncomputable def c2954tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2954tll c2954tlr
noncomputable def c2954trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x369b8170156da1f09c05580004830000da1d20c000369b4830020d6d27b805b35b49ee002096d27b805b25b49ee2af096d27b8abc35b49ee
noncomputable def c2954trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb69b5ad6d35e26d6b5b4cb69a5ad6d35e2696b5b4c109b5ad6d32da604b5b4d789812d6d3000ada6ecbc00780096d3042604b5b4c109a5ad6d3
noncomputable def c2954tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23008492583) c2954trl c2954trr
noncomputable def c2954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23007546850) c2954tl c2954tr
noncomputable def c2954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xda6dada25b46b5a96b4096d369a1d20025b438000), (unpackWindows 6 3 5 0xabc00b6002002ac0028000), c2954t⟩
theorem c2954tll_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954tll.values = true := by
  decide +kernel
theorem c2954tlr_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954tlr.values = true := by
  decide +kernel
theorem c2954tl_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2954tll c2954tlr (by decide +kernel) c2954tll_closed c2954tlr_closed
theorem c2954trl_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954trl.values = true := by
  decide +kernel
theorem c2954trr_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954trr.values = true := by
  decide +kernel
theorem c2954tr_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23008492583) c2954trl c2954trr (by decide +kernel) c2954trl_closed c2954trr_closed
theorem c2954t_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23007546850) c2954tl c2954tr (by decide +kernel) c2954tl_closed c2954tr_closed
noncomputable def c2954 : VerifiedNonhalting4 := ⟨c2954M,
  GhostNGram.check_neverHalts c2954M c2954S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2954t_closed)⟩
noncomputable def c2955M : Machine 4 := unpackMachine4 8751845377
noncomputable def c2955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3e30f833e0cc80f10fc403e0f300cc3330c0c00c03f03c30fcc
noncomputable def c2955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03cff3ffcff0f33cff3303cfc333ff8c333ccfcf3
noncomputable def c2955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2955tl c2955tr
noncomputable def c2955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2955t⟩
theorem c2955tl_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955tl.values = true := by
  decide +kernel
theorem c2955tr_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955tr.values = true := by
  decide +kernel
theorem c2955t_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2955tl c2955tr (by decide +kernel) c2955tl_closed c2955tr_closed
noncomputable def c2955 : VerifiedNonhalting4 := ⟨c2955M,
  GhostNGram.check_neverHalts c2955M c2955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2955t_closed)⟩
noncomputable def c2956M : Machine 4 := unpackMachine4 11311845377
noncomputable def c2956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf8cfe0cc8c3e0cf8fcc03c4ccc00c03f00f303f1
noncomputable def c2956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fff3f03ff0f33cfcf3f0cff3303ccff3
noncomputable def c2956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2956tl c2956tr
noncomputable def c2956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2956t⟩
theorem c2956tl_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956tl.values = true := by
  decide +kernel
theorem c2956tr_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956tr.values = true := by
  decide +kernel
theorem c2956t_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2956tl c2956tr (by decide +kernel) c2956tl_closed c2956tr_closed
noncomputable def c2956 : VerifiedNonhalting4 := ⟨c2956M,
  GhostNGram.check_neverHalts c2956M c2956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2956t_closed)⟩
noncomputable def c2957M : Machine 4 := unpackMachine4 12591845377
noncomputable def c2957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f8ffe0cf833230f8f3e03c43cc3f303f000c00f033303f1
noncomputable def c2957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcf3c3cc0ff03ff0fffcfcf33fcc0f3f0cff3333cc00f
noncomputable def c2957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2957tl c2957tr
noncomputable def c2957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2957t⟩
theorem c2957tl_closed : every (GhostNGram.checkLocal c2957M c2957S 1) c2957tl.values = true := by
  decide +kernel
theorem c2957tr_closed : every (GhostNGram.checkLocal c2957M c2957S 1) c2957tr.values = true := by
  decide +kernel
theorem c2957t_closed : every (GhostNGram.checkLocal c2957M c2957S 1) c2957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2957tl c2957tr (by decide +kernel) c2957tl_closed c2957tr_closed
noncomputable def c2957 : VerifiedNonhalting4 := ⟨c2957M,
  GhostNGram.check_neverHalts c2957M c2957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2957t_closed)⟩
noncomputable def c2958M : Machine 4 := unpackMachine4 15151845377
noncomputable def c2958tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf30f3cc3f333fccc00f3030cc3c333f00c000c003f0ffc33f0cc
noncomputable def c2958tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf8333e0c0f8f03e3f0f800f103fc4ffcc03f303fccfff300f32
noncomputable def c2958tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c2958tll c2958tlr
noncomputable def c2958trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3cc0cf3ffccc30f33c3cc3ffe3c0ccff3e03cf83f3e0cffbf033
noncomputable def c2958trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffcfffffffccf0ff3f3fff3f30ffcc33f33f3cffcf33cfccfff3
noncomputable def c2958tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15603) c2958trl c2958trr
noncomputable def c2958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c2958tl c2958tr
noncomputable def c2958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2958t⟩
theorem c2958tll_closed : every (GhostNGram.checkLocal c2958M c2958S 2) c2958tll.values = true := by
  decide +kernel
theorem c2958tlr_closed : every (GhostNGram.checkLocal c2958M c2958S 2) c2958tlr.values = true := by
  decide +kernel
theorem c2958tl_closed : every (GhostNGram.checkLocal c2958M c2958S 2) c2958tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c2958tll c2958tlr (by decide +kernel) c2958tll_closed c2958tlr_closed
theorem c2958trl_closed : every (GhostNGram.checkLocal c2958M c2958S 2) c2958trl.values = true := by
  decide +kernel
theorem c2958trr_closed : every (GhostNGram.checkLocal c2958M c2958S 2) c2958trr.values = true := by
  decide +kernel
theorem c2958tr_closed : every (GhostNGram.checkLocal c2958M c2958S 2) c2958tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15603) c2958trl c2958trr (by decide +kernel) c2958trl_closed c2958trr_closed
theorem c2958t_closed : every (GhostNGram.checkLocal c2958M c2958S 2) c2958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c2958tl c2958tr (by decide +kernel) c2958tl_closed c2958tr_closed
noncomputable def c2958 : VerifiedNonhalting4 := ⟨c2958M,
  GhostNGram.check_neverHalts c2958M c2958S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2958t_closed)⟩
noncomputable def c2959M : Machine 4 := unpackMachine4 17711845377
noncomputable def c2959tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13f33fcc03c7ccc00c03f033303cc
noncomputable def c2959tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfbc3e0cfbff20ccbf32f3c8c3e
noncomputable def c2959tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2959tll c2959tlr
noncomputable def c2959trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cff3303cfffe33fbcfe3ffbc33
noncomputable def c2959trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f3fcfff3f0fccff
noncomputable def c2959tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2959trl c2959trr
noncomputable def c2959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2959tl c2959tr
noncomputable def c2959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2959t⟩
theorem c2959tll_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959tll.values = true := by
  decide +kernel
theorem c2959tlr_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959tlr.values = true := by
  decide +kernel
theorem c2959tl_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2959tll c2959tlr (by decide +kernel) c2959tll_closed c2959tlr_closed
theorem c2959trl_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959trl.values = true := by
  decide +kernel
theorem c2959trr_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959trr.values = true := by
  decide +kernel
theorem c2959tr_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2959trl c2959trr (by decide +kernel) c2959trl_closed c2959trr_closed
theorem c2959t_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2959tl c2959tr (by decide +kernel) c2959tl_closed c2959tr_closed
noncomputable def c2959 : VerifiedNonhalting4 := ⟨c2959M,
  GhostNGram.check_neverHalts c2959M c2959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2959t_closed)⟩
noncomputable def c2960M : Machine 4 := unpackMachine4 18991845377
noncomputable def c2960tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e3cf833203c43f130f83cc3f30ccc00c03f0f333fcc
noncomputable def c2960tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f3fcfff3fcfc0f333cfc3333f8ffefccfcf3
noncomputable def c2960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2960tl c2960tr
noncomputable def c2960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2960t⟩
theorem c2960tl_closed : every (GhostNGram.checkLocal c2960M c2960S 1) c2960tl.values = true := by
  decide +kernel
theorem c2960tr_closed : every (GhostNGram.checkLocal c2960M c2960S 1) c2960tr.values = true := by
  decide +kernel
theorem c2960t_closed : every (GhostNGram.checkLocal c2960M c2960S 1) c2960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2960tl c2960tr (by decide +kernel) c2960tl_closed c2960tr_closed
noncomputable def c2960 : VerifiedNonhalting4 := ⟨c2960M,
  GhostNGram.check_neverHalts c2960M c2960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2960t_closed)⟩
noncomputable def c2961M : Machine 4 := unpackMachine4 21551845377
noncomputable def c2961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf8cfe0cc8c3e0cf8fcc03c4ccc00c03f00f303f1
noncomputable def c2961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffff3f0fff3f33cfcf3f0cff3303ccff3
noncomputable def c2961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2961tl c2961tr
noncomputable def c2961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2961t⟩
theorem c2961tl_closed : every (GhostNGram.checkLocal c2961M c2961S 1) c2961tl.values = true := by
  decide +kernel
theorem c2961tr_closed : every (GhostNGram.checkLocal c2961M c2961S 1) c2961tr.values = true := by
  decide +kernel
theorem c2961t_closed : every (GhostNGram.checkLocal c2961M c2961S 1) c2961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2961tl c2961tr (by decide +kernel) c2961tl_closed c2961tr_closed
noncomputable def c2961 : VerifiedNonhalting4 := ⟨c2961M,
  GhostNGram.check_neverHalts c2961M c2961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2961t_closed)⟩
noncomputable def c2962M : Machine 4 := unpackMachine4 24111845377
noncomputable def c2962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf8cfe0cc8c3e0cf8fcc03c4ccc00c03f00f303f1
noncomputable def c2962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffff3f0fff3f33cfcf3f0cff3303ccff3
noncomputable def c2962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2962tl c2962tr
noncomputable def c2962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2962t⟩
theorem c2962tl_closed : every (GhostNGram.checkLocal c2962M c2962S 1) c2962tl.values = true := by
  decide +kernel
theorem c2962tr_closed : every (GhostNGram.checkLocal c2962M c2962S 1) c2962tr.values = true := by
  decide +kernel
theorem c2962t_closed : every (GhostNGram.checkLocal c2962M c2962S 1) c2962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2962tl c2962tr (by decide +kernel) c2962tl_closed c2962tr_closed
noncomputable def c2962 : VerifiedNonhalting4 := ⟨c2962M,
  GhostNGram.check_neverHalts c2962M c2962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2962t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
