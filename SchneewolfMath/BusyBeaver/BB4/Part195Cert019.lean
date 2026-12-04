import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part195
noncomputable def c2881M : Machine 4 := unpackMachine4 14143015297
noncomputable def c2881tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8c9355d56e12e480755b88c9201d56e12e4d5755b8000155d46000088003934000000006012e480001808c920000600008aea3934
noncomputable def c2881tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x925c000ea9400000032810000ba8ca05c970003aa58c923aadd512e4aeab754002355d57212e480037544b923aadd52324aeab754
noncomputable def c2881tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2282182088) c2881tll c2881tlr
noncomputable def c2881trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15194e080000eabac50000baaeb140000065382725cbaaea964972eabaa5725c3aaea964970eabaa504643aaea941192eabaa5
noncomputable def c2881trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x925d55d52bdc9700754af925c01d52bdc9755754af046555d523c000006d89f000eba8da59c97000048f0464000123c000546d89f
noncomputable def c2881tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538070) c2881trl c2881trr
noncomputable def c2881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75430378149) c2881tl c2881tr
noncomputable def c2881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x155d403aaeab1d56ba8c0018000), (unpackWindows 7 3 5 0x8c8008c92e725d19252e48000), c2881t⟩
theorem c2881tll_closed : every (GhostNGram.checkLocal c2881M c2881S 2) c2881tll.values = true := by
  decide +kernel
theorem c2881tlr_closed : every (GhostNGram.checkLocal c2881M c2881S 2) c2881tlr.values = true := by
  decide +kernel
theorem c2881tl_closed : every (GhostNGram.checkLocal c2881M c2881S 2) c2881tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2282182088) c2881tll c2881tlr (by decide +kernel) c2881tll_closed c2881tlr_closed
theorem c2881trl_closed : every (GhostNGram.checkLocal c2881M c2881S 2) c2881trl.values = true := by
  decide +kernel
theorem c2881trr_closed : every (GhostNGram.checkLocal c2881M c2881S 2) c2881trr.values = true := by
  decide +kernel
theorem c2881tr_closed : every (GhostNGram.checkLocal c2881M c2881S 2) c2881tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538070) c2881trl c2881trr (by decide +kernel) c2881trl_closed c2881trr_closed
theorem c2881t_closed : every (GhostNGram.checkLocal c2881M c2881S 2) c2881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75430378149) c2881tl c2881tr (by decide +kernel) c2881tl_closed c2881tr_closed
noncomputable def c2881 : VerifiedNonhalting4 := ⟨c2881M,
  GhostNGram.check_neverHalts c2881M c2881S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2881t_closed)⟩
noncomputable def c2882M : Machine 4 := unpackMachine4 14143031297
noncomputable def c2882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3c40fdc3f7ccc00c0c3033300f1
noncomputable def c2882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3fffcfe3fcbff233fb03f
noncomputable def c2882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2882tl c2882tr
noncomputable def c2882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2882t⟩
theorem c2882tl_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882tl.values = true := by
  decide +kernel
theorem c2882tr_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882tr.values = true := by
  decide +kernel
theorem c2882t_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2882tl c2882tr (by decide +kernel) c2882tl_closed c2882tr_closed
noncomputable def c2882 : VerifiedNonhalting4 := ⟨c2882M,
  GhostNGram.check_neverHalts c2882M c2882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2882t_closed)⟩
noncomputable def c2883M : Machine 4 := unpackMachine4 14142951357
noncomputable def c2883tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x16f5800038200000194e09673800038200014b52d34e7380003827ace0000e08000000328101de0052d340098003a3400000000600ef98000a2400260a5a9100000074b4d
noncomputable def c2883tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x52d199f01de00266bc003d2d47da3bd60051f6800380747da000001b667deb780005d201de000d748003800369600016a58e08ef5800048e000e0a5a2f807782965d2
noncomputable def c2883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15295362) c2883tl c2883tr
noncomputable def c2883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x14b52d400e800500018000), (unpackWindows 9 3 5 0x3d6f01deb7acef5bd6759ce739c0038000), c2883t⟩
theorem c2883tl_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883tl.values = true := by
  decide +kernel
theorem c2883tr_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883tr.values = true := by
  decide +kernel
theorem c2883t_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15295362) c2883tl c2883tr (by decide +kernel) c2883tl_closed c2883tr_closed
noncomputable def c2883 : VerifiedNonhalting4 := ⟨c2883M,
  GhostNGram.check_neverHalts c2883M c2883S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2883t_closed)⟩
noncomputable def c2884M : Machine 4 := unpackMachine4 14142983397
noncomputable def c2884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff40f1f0f4cfd3333ccc00c0cf0f3c3c31
noncomputable def c2884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffff3f0ffcffff3f833ffff43f233f8f3f
noncomputable def c2884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2884tl c2884tr
noncomputable def c2884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2884t⟩
theorem c2884tl_closed : every (GhostNGram.checkLocal c2884M c2884S 1) c2884tl.values = true := by
  decide +kernel
theorem c2884tr_closed : every (GhostNGram.checkLocal c2884M c2884S 1) c2884tr.values = true := by
  decide +kernel
theorem c2884t_closed : every (GhostNGram.checkLocal c2884M c2884S 1) c2884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2884tl c2884tr (by decide +kernel) c2884tl_closed c2884tr_closed
noncomputable def c2884 : VerifiedNonhalting4 := ⟨c2884M,
  GhostNGram.check_neverHalts c2884M c2884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2884t_closed)⟩
noncomputable def c2885M : Machine 4 := unpackMachine4 14142935437
noncomputable def c2885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3c33f033cffc3c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c2885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83ffff343f233fbccd0f340f13ff3ffc3334fcd
noncomputable def c2885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2885tl c2885tr
noncomputable def c2885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2885t⟩
theorem c2885tl_closed : every (GhostNGram.checkLocal c2885M c2885S 1) c2885tl.values = true := by
  decide +kernel
theorem c2885tr_closed : every (GhostNGram.checkLocal c2885M c2885S 1) c2885tr.values = true := by
  decide +kernel
theorem c2885t_closed : every (GhostNGram.checkLocal c2885M c2885S 1) c2885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2885tl c2885tr (by decide +kernel) c2885tl_closed c2885tr_closed
noncomputable def c2885 : VerifiedNonhalting4 := ⟨c2885M,
  GhostNGram.check_neverHalts c2885M c2885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2885t_closed)⟩
noncomputable def c2886M : Machine 4 := unpackMachine4 14142943437
noncomputable def c2886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3403103c4ffc33f3cfcfff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c2886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcffe03fcf3e0fc8c3e33fbfcdf334fcdfc37c0d0c34f0d33340f2
noncomputable def c2886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2886tl c2886tr
noncomputable def c2886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2886t⟩
theorem c2886tl_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886tl.values = true := by
  decide +kernel
theorem c2886tr_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886tr.values = true := by
  decide +kernel
theorem c2886t_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2886tl c2886tr (by decide +kernel) c2886tl_closed c2886tr_closed
noncomputable def c2886 : VerifiedNonhalting4 := ⟨c2886M,
  GhostNGram.check_neverHalts c2886M c2886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2886t_closed)⟩
noncomputable def c2887M : Machine 4 := unpackMachine4 14142983437
noncomputable def c2887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfef3f43f2f3fbc3df0c40f133f0030f0c3c3cf3f0cfd
noncomputable def c2887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2887t⟩
theorem c2887t_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887t.values = true := by
  decide +kernel
noncomputable def c2887 : VerifiedNonhalting4 := ⟨c2887M,
  GhostNGram.check_neverHalts c2887M c2887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2887t_closed)⟩
noncomputable def c2888M : Machine 4 := unpackMachine4 14143015437
noncomputable def c2888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f83fff3f40f133f43f23ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c2888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2888t⟩
theorem c2888t_closed : every (GhostNGram.checkLocal c2888M c2888S 1) c2888t.values = true := by
  decide +kernel
noncomputable def c2888 : VerifiedNonhalting4 := ⟨c2888M,
  GhostNGram.check_neverHalts c2888M c2888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2888t_closed)⟩
noncomputable def c2889M : Machine 4 := unpackMachine4 14143023437
noncomputable def c2889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c2889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfe3ffbffdf3f43fd3ff43f2
noncomputable def c2889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2889tl c2889tr
noncomputable def c2889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2889t⟩
theorem c2889tl_closed : every (GhostNGram.checkLocal c2889M c2889S 1) c2889tl.values = true := by
  decide +kernel
theorem c2889tr_closed : every (GhostNGram.checkLocal c2889M c2889S 1) c2889tr.values = true := by
  decide +kernel
theorem c2889t_closed : every (GhostNGram.checkLocal c2889M c2889S 1) c2889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2889tl c2889tr (by decide +kernel) c2889tl_closed c2889tr_closed
noncomputable def c2889 : VerifiedNonhalting4 := ⟨c2889M,
  GhostNGram.check_neverHalts c2889M c2889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2889t_closed)⟩
noncomputable def c2890M : Machine 4 := unpackMachine4 14143031437
noncomputable def c2890tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3fc003c7f0fc0cff0f3fcfc0f030fc000c3f0303c0f0f0fc
noncomputable def c2890tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffc03ff03ffc3fff0cff8f3fefc3f403f20c3fbf3fe
noncomputable def c2890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2890tl c2890tr
noncomputable def c2890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2890t⟩
theorem c2890tl_closed : every (GhostNGram.checkLocal c2890M c2890S 2) c2890tl.values = true := by
  decide +kernel
theorem c2890tr_closed : every (GhostNGram.checkLocal c2890M c2890S 2) c2890tr.values = true := by
  decide +kernel
theorem c2890t_closed : every (GhostNGram.checkLocal c2890M c2890S 2) c2890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2890tl c2890tr (by decide +kernel) c2890tl_closed c2890tr_closed
noncomputable def c2890 : VerifiedNonhalting4 := ⟨c2890M,
  GhostNGram.check_neverHalts c2890M c2890S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2890t_closed)⟩
noncomputable def c2891M : Machine 4 := unpackMachine4 14143039437
noncomputable def c2891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfef3f43f20fffcfc03c7c3c00c3c3033f0cfd
noncomputable def c2891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2891t⟩
theorem c2891t_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891t.values = true := by
  decide +kernel
noncomputable def c2891 : VerifiedNonhalting4 := ⟨c2891M,
  GhostNGram.check_neverHalts c2891M c2891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2891t_closed)⟩
noncomputable def c2892M : Machine 4 := unpackMachine4 14142903457
noncomputable def c2892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2f0c40f1f037cfc00c3c3c33f3031
noncomputable def c2892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffcfe0fcbc3e33f8cff
noncomputable def c2892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2892tl c2892tr
noncomputable def c2892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2892t⟩
theorem c2892tl_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892tl.values = true := by
  decide +kernel
theorem c2892tr_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892tr.values = true := by
  decide +kernel
theorem c2892t_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2892tl c2892tr (by decide +kernel) c2892tl_closed c2892tr_closed
noncomputable def c2892 : VerifiedNonhalting4 := ⟨c2892M,
  GhostNGram.check_neverHalts c2892M c2892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2892t_closed)⟩
noncomputable def c2893M : Machine 4 := unpackMachine4 14142911457
noncomputable def c2893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f03703230c80f100c0cfcf3f30f1
noncomputable def c2893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfecfc8ff2ffcbcfe
noncomputable def c2893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2893tl c2893tr
noncomputable def c2893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2893t⟩
theorem c2893tl_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893tl.values = true := by
  decide +kernel
theorem c2893tr_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893tr.values = true := by
  decide +kernel
theorem c2893t_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2893tl c2893tr (by decide +kernel) c2893tl_closed c2893tr_closed
noncomputable def c2893 : VerifiedNonhalting4 := ⟨c2893M,
  GhostNGram.check_neverHalts c2893M c2893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2893t_closed)⟩
noncomputable def c2894M : Machine 4 := unpackMachine4 14142935457
noncomputable def c2894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0343f233fbc3100c0c3c33f00f1
noncomputable def c2894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2894t⟩
theorem c2894t_closed : every (GhostNGram.checkLocal c2894M c2894S 1) c2894t.values = true := by
  decide +kernel
noncomputable def c2894 : VerifiedNonhalting4 := ⟨c2894M,
  GhostNGram.check_neverHalts c2894M c2894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2894t_closed)⟩
noncomputable def c2895M : Machine 4 := unpackMachine4 14142943457
noncomputable def c2895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff33f80ff0fcbc0d03c8c3e0037c3103c4cfc00c0c3c00c4c0d
noncomputable def c2895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2895t⟩
theorem c2895t_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895t.values = true := by
  decide +kernel
noncomputable def c2895 : VerifiedNonhalting4 := ⟨c2895M,
  GhostNGram.check_neverHalts c2895M c2895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2895t_closed)⟩
noncomputable def c2896M : Machine 4 := unpackMachine4 14142951457
noncomputable def c2896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3f230f8cfef0c40f100c0c3c33f3c0d
noncomputable def c2896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2896t⟩
theorem c2896t_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896t.values = true := by
  decide +kernel
noncomputable def c2896 : VerifiedNonhalting4 := ⟨c2896M,
  GhostNGram.check_neverHalts c2896M c2896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2896t_closed)⟩
noncomputable def c2897M : Machine 4 := unpackMachine4 14142975457
noncomputable def c2897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfef3f43f2f3fbc3df0c40f133f0030f0c3c3cf3f0cfd
noncomputable def c2897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2897t⟩
theorem c2897t_closed : every (GhostNGram.checkLocal c2897M c2897S 1) c2897t.values = true := by
  decide +kernel
noncomputable def c2897 : VerifiedNonhalting4 := ⟨c2897M,
  GhostNGram.check_neverHalts c2897M c2897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2897t_closed)⟩
noncomputable def c2898M : Machine 4 := unpackMachine4 14142983457
noncomputable def c2898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33fbcfe0ffc0f1f0f7cfc00c0cfcf0c43f2
noncomputable def c2898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2898t⟩
theorem c2898t_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898t.values = true := by
  decide +kernel
noncomputable def c2898 : VerifiedNonhalting4 := ⟨c2898M,
  GhostNGram.check_neverHalts c2898M c2898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2898t_closed)⟩
noncomputable def c2899M : Machine 4 := unpackMachine4 14142991457
noncomputable def c2899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f233fbc3d00c0cfc03c7c32
noncomputable def c2899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2899t⟩
theorem c2899t_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899t.values = true := by
  decide +kernel
noncomputable def c2899 : VerifiedNonhalting4 := ⟨c2899M,
  GhostNGram.check_neverHalts c2899M c2899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2899t_closed)⟩
noncomputable def c2900M : Machine 4 := unpackMachine4 14143015457
noncomputable def c2900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff0fc8cfe03c403033f3c3d
noncomputable def c2900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2900t⟩
theorem c2900t_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900t.values = true := by
  decide +kernel
noncomputable def c2900 : VerifiedNonhalting4 := ⟨c2900M,
  GhostNGram.check_neverHalts c2900M c2900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2900t_closed)⟩
noncomputable def c2901M : Machine 4 := unpackMachine4 14143023457
noncomputable def c2901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff33f8ffefff43fd3ff43f233f43f1f0f4ffc00c0cfc03c7cfd
noncomputable def c2901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2901t⟩
theorem c2901t_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901t.values = true := by
  decide +kernel
noncomputable def c2901 : VerifiedNonhalting4 := ⟨c2901M,
  GhostNGram.check_neverHalts c2901M c2901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2901t_closed)⟩
noncomputable def c2902M : Machine 4 := unpackMachine4 14143031457
noncomputable def c2902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff0fc8cfe03c403033f3c3d
noncomputable def c2902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2902t⟩
theorem c2902t_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902t.values = true := by
  decide +kernel
noncomputable def c2902 : VerifiedNonhalting4 := ⟨c2902M,
  GhostNGram.check_neverHalts c2902M c2902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2902t_closed)⟩
noncomputable def c2903M : Machine 4 := unpackMachine4 14143039457
noncomputable def c2903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fccfef3fbcfff0f7c3103c4cfc00c3c3cf3f03f2
noncomputable def c2903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2903t⟩
theorem c2903t_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903t.values = true := by
  decide +kernel
noncomputable def c2903 : VerifiedNonhalting4 := ⟨c2903M,
  GhostNGram.check_neverHalts c2903M c2903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2903t_closed)⟩
noncomputable def c2904M : Machine 4 := unpackMachine4 14142919497
noncomputable def c2904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3343f203370cd3337cfc03c7c3000c0c3033f30f1
noncomputable def c2904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f0fff3fff3f803f3fcbff233fb03f
noncomputable def c2904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2904tl c2904tr
noncomputable def c2904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2904t⟩
theorem c2904tl_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904tl.values = true := by
  decide +kernel
theorem c2904tr_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904tr.values = true := by
  decide +kernel
theorem c2904t_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2904tl c2904tr (by decide +kernel) c2904tl_closed c2904tr_closed
noncomputable def c2904 : VerifiedNonhalting4 := ⟨c2904M,
  GhostNGram.check_neverHalts c2904M c2904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2904t_closed)⟩
noncomputable def c2905M : Machine 4 := unpackMachine4 14142983497
noncomputable def c2905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3fffcfe0fc8cfef0fccfd03c7c3df3f0030f0c0cfcf0c7cfd
noncomputable def c2905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2905t⟩
theorem c2905t_closed : every (GhostNGram.checkLocal c2905M c2905S 1) c2905t.values = true := by
  decide +kernel
noncomputable def c2905 : VerifiedNonhalting4 := ⟨c2905M,
  GhostNGram.check_neverHalts c2905M c2905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2905t_closed)⟩
noncomputable def c2906M : Machine 4 := unpackMachine4 14142999497
noncomputable def c2906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3f233fbc3f03c4cfd00c3c3033f3cfd
noncomputable def c2906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2906t⟩
theorem c2906t_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906t.values = true := by
  decide +kernel
noncomputable def c2906 : VerifiedNonhalting4 := ⟨c2906M,
  GhostNGram.check_neverHalts c2906M c2906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2906t_closed)⟩
noncomputable def c2907M : Machine 4 := unpackMachine4 14143039497
noncomputable def c2907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3f0fc8cfe0ffc0f133f4cfc00c3c30f3f3cfd
noncomputable def c2907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2907t⟩
theorem c2907t_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907t.values = true := by
  decide +kernel
noncomputable def c2907 : VerifiedNonhalting4 := ⟨c2907M,
  GhostNGram.check_neverHalts c2907M c2907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2907t_closed)⟩
noncomputable def c2908M : Machine 4 := unpackMachine4 14142983557
noncomputable def c2908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f7c3100c0cfcf3f00f1
noncomputable def c2908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfe3ff7ffd0fcbcfe
noncomputable def c2908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2908tl c2908tr
noncomputable def c2908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2908t⟩
theorem c2908tl_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908tl.values = true := by
  decide +kernel
theorem c2908tr_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908tr.values = true := by
  decide +kernel
theorem c2908t_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2908tl c2908tr (by decide +kernel) c2908tl_closed c2908tr_closed
noncomputable def c2908 : VerifiedNonhalting4 := ⟨c2908M,
  GhostNGram.check_neverHalts c2908M c2908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2908t_closed)⟩
noncomputable def c2909M : Machine 4 := unpackMachine4 14398887577
noncomputable def c2909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcffe33f83fe0f0c0f10fc8cfc00c0c3c3ff00fe
noncomputable def c2909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2909t⟩
theorem c2909t_closed : every (GhostNGram.checkLocal c2909M c2909S 1) c2909t.values = true := by
  decide +kernel
noncomputable def c2909 : VerifiedNonhalting4 := ⟨c2909M,
  GhostNGram.check_neverHalts c2909M c2909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2909t_closed)⟩
noncomputable def c2910M : Machine 4 := unpackMachine4 15038887577
noncomputable def c2910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff3ff8cfe0ff83f303c4ffcfff0cfc00c3c3cf3f03f2
noncomputable def c2910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2910t⟩
theorem c2910t_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910t.values = true := by
  decide +kernel
noncomputable def c2910 : VerifiedNonhalting4 := ⟨c2910M,
  GhostNGram.check_neverHalts c2910M c2910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2910t_closed)⟩
noncomputable def c2911M : Machine 4 := unpackMachine4 15422895237
noncomputable def c2911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcfeffc8cfe0fff3f2f3343f2c3c4030c0300f13334ff2
noncomputable def c2911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2911t⟩
theorem c2911t_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911t.values = true := by
  decide +kernel
noncomputable def c2911 : VerifiedNonhalting4 := ⟨c2911M,
  GhostNGram.check_neverHalts c2911M c2911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2911t_closed)⟩
noncomputable def c2912M : Machine 4 := unpackMachine4 15422895277
noncomputable def c2912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f33403230cb0f100c300c03c4ccd
noncomputable def c2912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfecfc8ff2ffcbcfe
noncomputable def c2912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2912tl c2912tr
noncomputable def c2912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2912t⟩
theorem c2912tl_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912tl.values = true := by
  decide +kernel
theorem c2912tr_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912tr.values = true := by
  decide +kernel
theorem c2912t_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2912tl c2912tr (by decide +kernel) c2912tl_closed c2912tr_closed
noncomputable def c2912 : VerifiedNonhalting4 := ⟨c2912M,
  GhostNGram.check_neverHalts c2912M c2912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2912t_closed)⟩
noncomputable def c2913M : Machine 4 := unpackMachine4 15422895337
noncomputable def c2913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccd0fc8cfec0300f100c0c3000300cd
noncomputable def c2913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2913t⟩
theorem c2913t_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913t.values = true := by
  decide +kernel
noncomputable def c2913 : VerifiedNonhalting4 := ⟨c2913M,
  GhostNGram.check_neverHalts c2913M c2913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2913t_closed)⟩
noncomputable def c2914M : Machine 4 := unpackMachine4 15422895377
noncomputable def c2914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0c83f233f8ccd00c300c03c4c32
noncomputable def c2914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2914t⟩
theorem c2914t_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914t.values = true := by
  decide +kernel
noncomputable def c2914 : VerifiedNonhalting4 := ⟨c2914M,
  GhostNGram.check_neverHalts c2914M c2914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2914t_closed)⟩
noncomputable def c2915M : Machine 4 := unpackMachine4 15422895437
noncomputable def c2915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdc0f00f100c0c3000f30f1
noncomputable def c2915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfecfc8ff2ffcbcfe
noncomputable def c2915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2915tl c2915tr
noncomputable def c2915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2915t⟩
theorem c2915tl_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915tl.values = true := by
  decide +kernel
theorem c2915tr_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915tr.values = true := by
  decide +kernel
theorem c2915t_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2915tl c2915tr (by decide +kernel) c2915tl_closed c2915tr_closed
noncomputable def c2915 : VerifiedNonhalting4 := ⟨c2915M,
  GhostNGram.check_neverHalts c2915M c2915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2915t_closed)⟩
noncomputable def c2916M : Machine 4 := unpackMachine4 15422895477
noncomputable def c2916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f334c32f0cb0f100c303c03c4ccd
noncomputable def c2916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcfe3fcbff233f83ff
noncomputable def c2916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2916tl c2916tr
noncomputable def c2916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2916t⟩
theorem c2916tl_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916tl.values = true := by
  decide +kernel
theorem c2916tr_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916tr.values = true := by
  decide +kernel
theorem c2916t_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2916tl c2916tr (by decide +kernel) c2916tl_closed c2916tr_closed
noncomputable def c2916 : VerifiedNonhalting4 := ⟨c2916M,
  GhostNGram.check_neverHalts c2916M c2916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2916t_closed)⟩
noncomputable def c2917M : Machine 4 := unpackMachine4 15422895537
noncomputable def c2917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc03f30fc0ff0ff000c0cf00fc303c
noncomputable def c2917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfe3ff8fcd0fc4ccd0f343f2
noncomputable def c2917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2917tl c2917tr
noncomputable def c2917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2917t⟩
theorem c2917tl_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917tl.values = true := by
  decide +kernel
theorem c2917tr_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917tr.values = true := by
  decide +kernel
theorem c2917t_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2917tl c2917tr (by decide +kernel) c2917tl_closed c2917tr_closed
noncomputable def c2917 : VerifiedNonhalting4 := ⟨c2917M,
  GhostNGram.check_neverHalts c2917M c2917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2917t_closed)⟩
noncomputable def c2918M : Machine 4 := unpackMachine4 15422895577
noncomputable def c2918tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03400f13c3c7f0f1f00f0c0fc000c3c030300f3c0fc
noncomputable def c2918tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc830f23c3cbf0f20cf34f3cd0c334f0cdfc337f3cd
noncomputable def c2918tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c2918tll c2918tlr
noncomputable def c2918trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcffbf0fe0cff8f3fefc0f830fe3cfcbf3f23c0f8f0fe
noncomputable def c2918trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcffff0cffcf3ff3c3fff0ff00ffff3ff
noncomputable def c2918tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12543) c2918trl c2918trr
noncomputable def c2918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2918tl c2918tr
noncomputable def c2918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2918t⟩
theorem c2918tll_closed : every (GhostNGram.checkLocal c2918M c2918S 2) c2918tll.values = true := by
  decide +kernel
theorem c2918tlr_closed : every (GhostNGram.checkLocal c2918M c2918S 2) c2918tlr.values = true := by
  decide +kernel
theorem c2918tl_closed : every (GhostNGram.checkLocal c2918M c2918S 2) c2918tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c2918tll c2918tlr (by decide +kernel) c2918tll_closed c2918tlr_closed
theorem c2918trl_closed : every (GhostNGram.checkLocal c2918M c2918S 2) c2918trl.values = true := by
  decide +kernel
theorem c2918trr_closed : every (GhostNGram.checkLocal c2918M c2918S 2) c2918trr.values = true := by
  decide +kernel
theorem c2918tr_closed : every (GhostNGram.checkLocal c2918M c2918S 2) c2918tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12543) c2918trl c2918trr (by decide +kernel) c2918trl_closed c2918trr_closed
theorem c2918t_closed : every (GhostNGram.checkLocal c2918M c2918S 2) c2918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2918tl c2918tr (by decide +kernel) c2918tl_closed c2918tr_closed
noncomputable def c2918 : VerifiedNonhalting4 := ⟨c2918M,
  GhostNGram.check_neverHalts c2918M c2918S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2918t_closed)⟩
noncomputable def c2919M : Machine 4 := unpackMachine4 15422935377
noncomputable def c2919tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1eb7800038200000194e09e73800038200260a5a914e7380003825bce0000e0800000032813ae600028940000074b4c000000006000758014b4c00014b52d300098003a35
noncomputable def c2919tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x52d199f01d600266fc003d2d45da3ade005176800380745da000001b667d6f580007d201d6000df48003800369600016a58e08eb7800048e000e0a5a2b807582967d2
noncomputable def c2919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15295362) c2919tl c2919tr
noncomputable def c2919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x14b52d400e800500018000), (unpackWindows 9 3 5 0x3d6f3adeb7ac075ade779ce739c0038000), c2919t⟩
theorem c2919tl_closed : every (GhostNGram.checkLocal c2919M c2919S 2) c2919tl.values = true := by
  decide +kernel
theorem c2919tr_closed : every (GhostNGram.checkLocal c2919M c2919S 2) c2919tr.values = true := by
  decide +kernel
theorem c2919t_closed : every (GhostNGram.checkLocal c2919M c2919S 2) c2919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15295362) c2919tl c2919tr (by decide +kernel) c2919tl_closed c2919tr_closed
noncomputable def c2919 : VerifiedNonhalting4 := ⟨c2919M,
  GhostNGram.check_neverHalts c2919M c2919S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2919t_closed)⟩
noncomputable def c2920M : Machine 4 := unpackMachine4 15422975237
noncomputable def c2920tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cff7f0fd0cff7f0f1f03c4f0f10c3f7f0ccfc030f0ccf00300030c00c3c0303c03000f1
noncomputable def c2920tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcfffffcffc03ff3cffc0fff3cffbf0fe0cffbf3f200fc8f3f20c3fbf3fe
noncomputable def c2920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c2920tl c2920tr
noncomputable def c2920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2920t⟩
theorem c2920tl_closed : every (GhostNGram.checkLocal c2920M c2920S 2) c2920tl.values = true := by
  decide +kernel
theorem c2920tr_closed : every (GhostNGram.checkLocal c2920M c2920S 2) c2920tr.values = true := by
  decide +kernel
theorem c2920t_closed : every (GhostNGram.checkLocal c2920M c2920S 2) c2920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c2920tl c2920tr (by decide +kernel) c2920tl_closed c2920tr_closed
noncomputable def c2920 : VerifiedNonhalting4 := ⟨c2920M,
  GhostNGram.check_neverHalts c2920M c2920S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2920t_closed)⟩
noncomputable def c2921M : Machine 4 := unpackMachine4 15422975277
noncomputable def c2921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f3f703230cb0f100c3c0c03c4cfd
noncomputable def c2921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfecfc8ff2ffcbcfe
noncomputable def c2921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2921tl c2921tr
noncomputable def c2921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2921t⟩
theorem c2921tl_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921tl.values = true := by
  decide +kernel
theorem c2921tr_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921tr.values = true := by
  decide +kernel
theorem c2921t_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2921tl c2921tr (by decide +kernel) c2921tl_closed c2921tr_closed
noncomputable def c2921 : VerifiedNonhalting4 := ⟨c2921M,
  GhostNGram.check_neverHalts c2921M c2921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2921t_closed)⟩
noncomputable def c2922M : Machine 4 := unpackMachine4 15422975337
noncomputable def c2922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f43f233fbc0c00c000c30300f1
noncomputable def c2922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2922t⟩
theorem c2922t_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922t.values = true := by
  decide +kernel
noncomputable def c2922 : VerifiedNonhalting4 := ⟨c2922M,
  GhostNGram.check_neverHalts c2922M c2922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2922t_closed)⟩
noncomputable def c2923M : Machine 4 := unpackMachine4 15422975377
noncomputable def c2923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3f230f8cfe03c4c3d00c3c30f030cfd
noncomputable def c2923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2923t⟩
theorem c2923t_closed : every (GhostNGram.checkLocal c2923M c2923S 1) c2923t.values = true := by
  decide +kernel
noncomputable def c2923 : VerifiedNonhalting4 := ⟨c2923M,
  GhostNGram.check_neverHalts c2923M c2923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2923t_closed)⟩
noncomputable def c2924M : Machine 4 := unpackMachine4 15422975397
noncomputable def c2924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0fc8cfe30fc0f100c3c0cf0c4cfd
noncomputable def c2924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2924t⟩
theorem c2924t_closed : every (GhostNGram.checkLocal c2924M c2924S 1) c2924t.values = true := by
  decide +kernel
noncomputable def c2924 : VerifiedNonhalting4 := ⟨c2924M,
  GhostNGram.check_neverHalts c2924M c2924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2924t_closed)⟩
noncomputable def c2925M : Machine 4 := unpackMachine4 15422975457
noncomputable def c2925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33fbcfe0ffccfdf3f7c3100c3c3c03c43f2
noncomputable def c2925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2925t⟩
theorem c2925t_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925t.values = true := by
  decide +kernel
noncomputable def c2925 : VerifiedNonhalting4 := ⟨c2925M,
  GhostNGram.check_neverHalts c2925M c2925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2925t_closed)⟩
noncomputable def c2926M : Machine 4 := unpackMachine4 15422975537
noncomputable def c2926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffccfe3ff8ffd0fc4cfd0fcbffc0ff0ffc33f00300fc3c3cf3f00f1
noncomputable def c2926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2926t⟩
theorem c2926t_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926t.values = true := by
  decide +kernel
noncomputable def c2926 : VerifiedNonhalting4 := ⟨c2926M,
  GhostNGram.check_neverHalts c2926M c2926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2926t_closed)⟩
noncomputable def c2927M : Machine 4 := unpackMachine4 15422975577
noncomputable def c2927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff0fc8cfe03c4030f0f0cfd
noncomputable def c2927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2927t⟩
theorem c2927t_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927t.values = true := by
  decide +kernel
noncomputable def c2927 : VerifiedNonhalting4 := ⟨c2927M,
  GhostNGram.check_neverHalts c2927M c2927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2927t_closed)⟩
noncomputable def c2928M : Machine 4 := unpackMachine4 15422983217
noncomputable def c2928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33fbcfe0ffccfdf3f40f100c3c31f0f43f2
noncomputable def c2928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2928t⟩
theorem c2928t_closed : every (GhostNGram.checkLocal c2928M c2928S 1) c2928t.values = true := by
  decide +kernel
noncomputable def c2928 : VerifiedNonhalting4 := ⟨c2928M,
  GhostNGram.check_neverHalts c2928M c2928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2928t_closed)⟩
noncomputable def c2929M : Machine 4 := unpackMachine4 15422999217
noncomputable def c2929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fbc3f0fffcfd0fc80f100c3c3133f4cfe
noncomputable def c2929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2929t⟩
theorem c2929t_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929t.values = true := by
  decide +kernel
noncomputable def c2929 : VerifiedNonhalting4 := ⟨c2929M,
  GhostNGram.check_neverHalts c2929M c2929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2929t_closed)⟩
noncomputable def c2930M : Machine 4 := unpackMachine4 15423015437
noncomputable def c2930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f83fff3f40f133f43f23ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c2930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2930t⟩
theorem c2930t_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930t.values = true := by
  decide +kernel
noncomputable def c2930 : VerifiedNonhalting4 := ⟨c2930M,
  GhostNGram.check_neverHalts c2930M c2930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2930t_closed)⟩
noncomputable def c2931M : Machine 4 := unpackMachine4 15423015497
noncomputable def c2931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7c3103c7c3d0ff0ffc00c0cfcf3f3ffc
noncomputable def c2931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f0fc8cfef3f8cff
noncomputable def c2931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2931tl c2931tr
noncomputable def c2931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2931t⟩
theorem c2931tl_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931tl.values = true := by
  decide +kernel
theorem c2931tr_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931tr.values = true := by
  decide +kernel
theorem c2931t_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2931tl c2931tr (by decide +kernel) c2931tl_closed c2931tr_closed
noncomputable def c2931 : VerifiedNonhalting4 := ⟨c2931M,
  GhostNGram.check_neverHalts c2931M c2931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2931t_closed)⟩
noncomputable def c2932M : Machine 4 := unpackMachine4 18046887217
noncomputable def c2932tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc00cf03f0cff8f3fefcffbf0f100fc800f1000c3c0303c3c430fe
noncomputable def c2932tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3fff00ffc33ff0c3fcf0fffc3fcf3ff
noncomputable def c2932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c2932tl c2932tr
noncomputable def c2932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2932t⟩
theorem c2932tl_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932tl.values = true := by
  decide +kernel
theorem c2932tr_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932tr.values = true := by
  decide +kernel
theorem c2932t_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c2932tl c2932tr (by decide +kernel) c2932tl_closed c2932tr_closed
noncomputable def c2932 : VerifiedNonhalting4 := ⟨c2932M,
  GhostNGram.check_neverHalts c2932M c2932S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2932t_closed)⟩
noncomputable def c2933M : Machine 4 := unpackMachine4 18110887217
noncomputable def c2933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cff0fffc3f33fbc0333ffcf20fc80f100c303133cbc3e
noncomputable def c2933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2933t⟩
theorem c2933t_closed : every (GhostNGram.checkLocal c2933M c2933S 1) c2933t.values = true := by
  decide +kernel
noncomputable def c2933 : VerifiedNonhalting4 := ⟨c2933M,
  GhostNGram.check_neverHalts c2933M c2933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2933t_closed)⟩
noncomputable def c2934M : Machine 4 := unpackMachine4 18366887237
noncomputable def c2934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc8ff1ffc4cf1fc300f1f3c7c0ccfc0c0cccc0030c0c0330c3c0f0c
noncomputable def c2934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3ffcffcff0f0ff03f30fffe0ff8ffef00ffc3
noncomputable def c2934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2934tl c2934tr
noncomputable def c2934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2934t⟩
theorem c2934tl_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934tl.values = true := by
  decide +kernel
theorem c2934tr_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934tr.values = true := by
  decide +kernel
theorem c2934t_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2934tl c2934tr (by decide +kernel) c2934tl_closed c2934tr_closed
noncomputable def c2934 : VerifiedNonhalting4 := ⟨c2934M,
  GhostNGram.check_neverHalts c2934M c2934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2934t_closed)⟩
noncomputable def c2935M : Machine 4 := unpackMachine4 18366887337
noncomputable def c2935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff0ffccfef00fc3ff0300f100c000c30303f2
noncomputable def c2935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2935t⟩
theorem c2935t_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935t.values = true := by
  decide +kernel
noncomputable def c2935 : VerifiedNonhalting4 := ⟨c2935M,
  GhostNGram.check_neverHalts c2935M c2935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2935t_closed)⟩
noncomputable def c2936M : Machine 4 := unpackMachine4 18366887377
noncomputable def c2936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f8cfe0fc803e30f8f0cfc30c0c00c0330f0300f1
noncomputable def c2936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cff0ffff3f03fccff30ffc3ffc0c0c3f30cf3f
noncomputable def c2936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c2936tl c2936tr
noncomputable def c2936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2936t⟩
theorem c2936tl_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936tl.values = true := by
  decide +kernel
theorem c2936tr_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936tr.values = true := by
  decide +kernel
theorem c2936t_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c2936tl c2936tr (by decide +kernel) c2936tl_closed c2936tr_closed
noncomputable def c2936 : VerifiedNonhalting4 := ⟨c2936M,
  GhostNGram.check_neverHalts c2936M c2936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2936t_closed)⟩
noncomputable def c2937M : Machine 4 := unpackMachine4 18366887397
noncomputable def c2937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0fccff00fcc03f00cc3f33f80f10fc8c0c00c000cf030003
noncomputable def c2937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2937t⟩
theorem c2937t_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937t.values = true := by
  decide +kernel
noncomputable def c2937 : VerifiedNonhalting4 := ⟨c2937M,
  GhostNGram.check_neverHalts c2937M c2937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2937t_closed)⟩
noncomputable def c2938M : Machine 4 := unpackMachine4 18366887457
noncomputable def c2938t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc03f0ffcff33f80f10fcbc3c00c0c3cf0c7cfe
noncomputable def c2938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2938t⟩
theorem c2938t_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938t.values = true := by
  decide +kernel
noncomputable def c2938 : VerifiedNonhalting4 := ⟨c2938M,
  GhostNGram.check_neverHalts c2938M c2938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2938t_closed)⟩
noncomputable def c2939M : Machine 4 := unpackMachine4 18366887537
noncomputable def c2939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf0f00fc00c03f030f0cfc
noncomputable def c2939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff00fc3f0fc8cfe3ff8cff
noncomputable def c2939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2939tl c2939tr
noncomputable def c2939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2939t⟩
theorem c2939tl_closed : every (GhostNGram.checkLocal c2939M c2939S 1) c2939tl.values = true := by
  decide +kernel
theorem c2939tr_closed : every (GhostNGram.checkLocal c2939M c2939S 1) c2939tr.values = true := by
  decide +kernel
theorem c2939t_closed : every (GhostNGram.checkLocal c2939M c2939S 1) c2939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2939tl c2939tr (by decide +kernel) c2939tl_closed c2939tr_closed
noncomputable def c2939 : VerifiedNonhalting4 := ⟨c2939M,
  GhostNGram.check_neverHalts c2939M c2939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2939t_closed)⟩
noncomputable def c2940M : Machine 4 := unpackMachine4 18366887577
noncomputable def c2940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f8ffe0fc80fe33f8f3cfcf0c3c00c0330f0f00f1
noncomputable def c2940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ffff0fc3ffc0fcc30f0ff3f
noncomputable def c2940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c2940tl c2940tr
noncomputable def c2940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2940t⟩
theorem c2940tl_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940tl.values = true := by
  decide +kernel
theorem c2940tr_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940tr.values = true := by
  decide +kernel
theorem c2940t_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c2940tl c2940tr (by decide +kernel) c2940tl_closed c2940tr_closed
noncomputable def c2940 : VerifiedNonhalting4 := ⟨c2940M,
  GhostNGram.check_neverHalts c2940M c2940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2940t_closed)⟩
noncomputable def c2941M : Machine 4 := unpackMachine4 18366887597
noncomputable def c2941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cff0ffc0ff30ffc3f33fc3f233fbc3c00c0c3c03c7c03
noncomputable def c2941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2941t⟩
theorem c2941t_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941t.values = true := by
  decide +kernel
noncomputable def c2941 : VerifiedNonhalting4 := ⟨c2941M,
  GhostNGram.check_neverHalts c2941M c2941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2941t_closed)⟩
noncomputable def c2942M : Machine 4 := unpackMachine4 18686903217
noncomputable def c2942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcbff20fc80f2c3cb3f233370f1c03403100c3c3003c7ccd
noncomputable def c2942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffc3f03ffc3333fbcfe30ff0ff
noncomputable def c2942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2942tl c2942tr
noncomputable def c2942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2942t⟩
theorem c2942tl_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942tl.values = true := by
  decide +kernel
theorem c2942tr_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942tr.values = true := by
  decide +kernel
theorem c2942t_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2942tl c2942tr (by decide +kernel) c2942tl_closed c2942tr_closed
noncomputable def c2942 : VerifiedNonhalting4 := ⟨c2942M,
  GhostNGram.check_neverHalts c2942M c2942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2942t_closed)⟩
noncomputable def c2943M : Machine 4 := unpackMachine4 18686919217
noncomputable def c2943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff233f83f2cfc8ff2c3c4ccd00c3c3003c7ccd
noncomputable def c2943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff0fccff30cfc33c0ffcff
noncomputable def c2943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2943tl c2943tr
noncomputable def c2943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2943t⟩
theorem c2943tl_closed : every (GhostNGram.checkLocal c2943M c2943S 1) c2943tl.values = true := by
  decide +kernel
theorem c2943tr_closed : every (GhostNGram.checkLocal c2943M c2943S 1) c2943tr.values = true := by
  decide +kernel
theorem c2943t_closed : every (GhostNGram.checkLocal c2943M c2943S 1) c2943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2943tl c2943tr (by decide +kernel) c2943tl_closed c2943tr_closed
noncomputable def c2943 : VerifiedNonhalting4 := ⟨c2943M,
  GhostNGram.check_neverHalts c2943M c2943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2943t_closed)⟩
noncomputable def c2944M : Machine 4 := unpackMachine4 18686943217
noncomputable def c2944tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2758e3187e09d623b61f82758bed87e09d636c61f82758d9f67e000000000602ab480001809d6201d9f82758e1f67e0
noncomputable def c2944tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3ed8c4d04eafb3ed1413adb0fb4504eb8c3ed1413a8076c2d00016c60a0400063182819d56000ec9413a8ecfb45
noncomputable def c2944tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2944tll c2944tlr
noncomputable def c2944trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x27558000483000e000da58003db18696000f8c61a580000065382002767db154009e1f6c5500263b631540006305382
noncomputable def c2944trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x13ae3188e304ea3b6238c13abed88e304eb6c6238c009db18ab7000001b667c000630d99f0026000eadc009e318ab7
noncomputable def c2944tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 84422952335) c2944trl c2944trr
noncomputable def c2944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 95521869) c2944tl c2944tr
noncomputable def c2944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x6318b630fb6076c61f6b3ec01db187db0f7d9e3b3c0018000), (unpackWindows 4 3 5 0x4ea004e7558000), c2944t⟩
theorem c2944tll_closed : every (GhostNGram.checkLocal c2944M c2944S 2) c2944tll.values = true := by
  decide +kernel
theorem c2944tlr_closed : every (GhostNGram.checkLocal c2944M c2944S 2) c2944tlr.values = true := by
  decide +kernel
theorem c2944tl_closed : every (GhostNGram.checkLocal c2944M c2944S 2) c2944tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2944tll c2944tlr (by decide +kernel) c2944tll_closed c2944tlr_closed
theorem c2944trl_closed : every (GhostNGram.checkLocal c2944M c2944S 2) c2944trl.values = true := by
  decide +kernel
theorem c2944trr_closed : every (GhostNGram.checkLocal c2944M c2944S 2) c2944trr.values = true := by
  decide +kernel
theorem c2944tr_closed : every (GhostNGram.checkLocal c2944M c2944S 2) c2944tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 84422952335) c2944trl c2944trr (by decide +kernel) c2944trl_closed c2944trr_closed
theorem c2944t_closed : every (GhostNGram.checkLocal c2944M c2944S 2) c2944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 95521869) c2944tl c2944tr (by decide +kernel) c2944tl_closed c2944tr_closed
noncomputable def c2944 : VerifiedNonhalting4 := ⟨c2944M,
  GhostNGram.check_neverHalts c2944M c2944S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2944t_closed)⟩
noncomputable def c2945M : Machine 4 := unpackMachine4 18686983217
noncomputable def c2945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8cfdf3f40f100c3c30f0c7c3d
noncomputable def c2945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3fbc33f0ffcff
noncomputable def c2945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2945tl c2945tr
noncomputable def c2945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2945t⟩
theorem c2945tl_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945tl.values = true := by
  decide +kernel
theorem c2945tr_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945tr.values = true := by
  decide +kernel
theorem c2945t_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2945tl c2945tr (by decide +kernel) c2945tl_closed c2945tr_closed
noncomputable def c2945 : VerifiedNonhalting4 := ⟨c2945M,
  GhostNGram.check_neverHalts c2945M c2945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2945t_closed)⟩
noncomputable def c2946M : Machine 4 := unpackMachine4 18686991217
noncomputable def c2946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cff0fffc3f33fbc3333ffcfd0fc80f100c3c3033f7c3e
noncomputable def c2946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2946t⟩
theorem c2946t_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946t.values = true := by
  decide +kernel
noncomputable def c2946 : VerifiedNonhalting4 := ⟨c2946M,
  GhostNGram.check_neverHalts c2946M c2946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2946t_closed)⟩
noncomputable def c2947M : Machine 4 := unpackMachine4 18686999217
noncomputable def c2947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff0ffccfef0cfc3f33f7cfd00c3c3003c43f2
noncomputable def c2947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2947t⟩
theorem c2947t_closed : every (GhostNGram.checkLocal c2947M c2947S 1) c2947t.values = true := by
  decide +kernel
noncomputable def c2947 : VerifiedNonhalting4 := ⟨c2947M,
  GhostNGram.check_neverHalts c2947M c2947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2947t_closed)⟩
noncomputable def c2948M : Machine 4 := unpackMachine4 18687023217
noncomputable def c2948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf3f43fd3ff43f100c3c3003c4cfd
noncomputable def c2948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f33f8ffef0cccff
noncomputable def c2948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2948tl c2948tr
noncomputable def c2948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2948t⟩
theorem c2948tl_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948tl.values = true := by
  decide +kernel
theorem c2948tr_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948tr.values = true := by
  decide +kernel
theorem c2948t_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2948tl c2948tr (by decide +kernel) c2948tl_closed c2948tr_closed
noncomputable def c2948 : VerifiedNonhalting4 := ⟨c2948M,
  GhostNGram.check_neverHalts c2948M c2948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2948t_closed)⟩
noncomputable def c2949M : Machine 4 := unpackMachine4 18687031217
noncomputable def c2949tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0ccf03f0cff8f3fefcffbf0fd00fc800f1000c3f0303c3f430fe
noncomputable def c2949tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3fff00ffc33ff0c3fcf0fffc3fcf3ff
noncomputable def c2949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c2949tl c2949tr
noncomputable def c2949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2949t⟩
theorem c2949tl_closed : every (GhostNGram.checkLocal c2949M c2949S 2) c2949tl.values = true := by
  decide +kernel
theorem c2949tr_closed : every (GhostNGram.checkLocal c2949M c2949S 2) c2949tr.values = true := by
  decide +kernel
theorem c2949t_closed : every (GhostNGram.checkLocal c2949M c2949S 2) c2949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c2949tl c2949tr (by decide +kernel) c2949tl_closed c2949tr_closed
noncomputable def c2949 : VerifiedNonhalting4 := ⟨c2949M,
  GhostNGram.check_neverHalts c2949M c2949S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2949t_closed)⟩
noncomputable def c2950M : Machine 4 := unpackMachine4 18687039217
noncomputable def c2950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff33fbcfd0fc80f100c3c3033f7c33
noncomputable def c2950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2950t⟩
theorem c2950t_closed : every (GhostNGram.checkLocal c2950M c2950S 1) c2950t.values = true := by
  decide +kernel
noncomputable def c2950 : VerifiedNonhalting4 := ⟨c2950M,
  GhostNGram.check_neverHalts c2950M c2950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2950t_closed)⟩
noncomputable def c2951M : Machine 4 := unpackMachine4 18750887217
noncomputable def c2951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0ffccfef3f80f100c3c310fcbc33
noncomputable def c2951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2951t⟩
theorem c2951t_closed : every (GhostNGram.checkLocal c2951M c2951S 1) c2951t.values = true := by
  decide +kernel
noncomputable def c2951 : VerifiedNonhalting4 := ⟨c2951M,
  GhostNGram.check_neverHalts c2951M c2951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2951t_closed)⟩
noncomputable def c2952M : Machine 4 := unpackMachine4 19006887237
noncomputable def c2952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff2f3300f100c300c33330f1
noncomputable def c2952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff3fbc33f0ffcff
noncomputable def c2952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2952tl c2952tr
noncomputable def c2952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2952t⟩
theorem c2952tl_closed : every (GhostNGram.checkLocal c2952M c2952S 1) c2952tl.values = true := by
  decide +kernel
theorem c2952tr_closed : every (GhostNGram.checkLocal c2952M c2952S 1) c2952tr.values = true := by
  decide +kernel
theorem c2952t_closed : every (GhostNGram.checkLocal c2952M c2952S 1) c2952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2952tl c2952tr (by decide +kernel) c2952tl_closed c2952tr_closed
noncomputable def c2952 : VerifiedNonhalting4 := ⟨c2952M,
  GhostNGram.check_neverHalts c2952M c2952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2952t_closed)⟩
noncomputable def c2953M : Machine 4 := unpackMachine4 19006887277
noncomputable def c2953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f8cfec0f83f10fc80feff303cc3f30ccc00c03f0f3300f1
noncomputable def c2953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff3fcfcf30fcfc33cff8ffe33cfff3
noncomputable def c2953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2953tl c2953tr
noncomputable def c2953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2953t⟩
theorem c2953tl_closed : every (GhostNGram.checkLocal c2953M c2953S 1) c2953tl.values = true := by
  decide +kernel
theorem c2953tr_closed : every (GhostNGram.checkLocal c2953M c2953S 1) c2953tr.values = true := by
  decide +kernel
theorem c2953t_closed : every (GhostNGram.checkLocal c2953M c2953S 1) c2953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2953tl c2953tr (by decide +kernel) c2953tl_closed c2953tr_closed
noncomputable def c2953 : VerifiedNonhalting4 := ⟨c2953M,
  GhostNGram.check_neverHalts c2953M c2953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2953t_closed)⟩
noncomputable def c2954M : Machine 4 := unpackMachine4 19006887337
noncomputable def c2954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10fc8fcc3333cccff3030c3c30c0c00c000cf033f0c
noncomputable def c2954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffff3f0fff333ffbc33f3cff3f
noncomputable def c2954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2954tl c2954tr
noncomputable def c2954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2954t⟩
theorem c2954tl_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954tl.values = true := by
  decide +kernel
theorem c2954tr_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954tr.values = true := by
  decide +kernel
theorem c2954t_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2954tl c2954tr (by decide +kernel) c2954tl_closed c2954tr_closed
noncomputable def c2954 : VerifiedNonhalting4 := ⟨c2954M,
  GhostNGram.check_neverHalts c2954M c2954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2954t_closed)⟩
noncomputable def c2955M : Machine 4 := unpackMachine4 19006887377
noncomputable def c2955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f8ffe3cf83f20cfbf3e03c4fccff30ccc00c03f0f3303f1
noncomputable def c2955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff3cfcc3ff0ffcf3fccc0f3ffcff3f
noncomputable def c2955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2955tl c2955tr
noncomputable def c2955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2955t⟩
theorem c2955tl_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955tl.values = true := by
  decide +kernel
theorem c2955tr_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955tr.values = true := by
  decide +kernel
theorem c2955t_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2955tl c2955tr (by decide +kernel) c2955tl_closed c2955tr_closed
noncomputable def c2955 : VerifiedNonhalting4 := ⟨c2955M,
  GhostNGram.check_neverHalts c2955M c2955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2955t_closed)⟩
noncomputable def c2956M : Machine 4 := unpackMachine4 19006887397
noncomputable def c2956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cc33333f83f10fc8ffeff303cc3f30ccc00c00f0f3300f1
noncomputable def c2956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffcfccff0fffc3f0cfcff333cfcf3ffccf3f
noncomputable def c2956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2956tl c2956tr
noncomputable def c2956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2956t⟩
theorem c2956tl_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956tl.values = true := by
  decide +kernel
theorem c2956tr_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956tr.values = true := by
  decide +kernel
theorem c2956t_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2956tl c2956tr (by decide +kernel) c2956tl_closed c2956tr_closed
noncomputable def c2956 : VerifiedNonhalting4 := ⟨c2956M,
  GhostNGram.check_neverHalts c2956M c2956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2956t_closed)⟩
noncomputable def c2957M : Machine 4 := unpackMachine4 19006887537
noncomputable def c2957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c7cfc00c03f033f03fc
noncomputable def c2957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f33f8ffef0cccff
noncomputable def c2957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2957tl c2957tr
noncomputable def c2957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2957t⟩
theorem c2957tl_closed : every (GhostNGram.checkLocal c2957M c2957S 1) c2957tl.values = true := by
  decide +kernel
theorem c2957tr_closed : every (GhostNGram.checkLocal c2957M c2957S 1) c2957tr.values = true := by
  decide +kernel
theorem c2957t_closed : every (GhostNGram.checkLocal c2957M c2957S 1) c2957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2957tl c2957tr (by decide +kernel) c2957tl_closed c2957tr_closed
noncomputable def c2957 : VerifiedNonhalting4 := ⟨c2957M,
  GhostNGram.check_neverHalts c2957M c2957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2957t_closed)⟩
noncomputable def c2958M : Machine 4 := unpackMachine4 19006887577
noncomputable def c2958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe0fc43f233fbcfc00c03f033f00f1
noncomputable def c2958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ffffbc330fcccff
noncomputable def c2958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2958tl c2958tr
noncomputable def c2958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2958t⟩
theorem c2958tl_closed : every (GhostNGram.checkLocal c2958M c2958S 1) c2958tl.values = true := by
  decide +kernel
theorem c2958tr_closed : every (GhostNGram.checkLocal c2958M c2958S 1) c2958tr.values = true := by
  decide +kernel
theorem c2958t_closed : every (GhostNGram.checkLocal c2958M c2958S 1) c2958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2958tl c2958tr (by decide +kernel) c2958tl_closed c2958tr_closed
noncomputable def c2958 : VerifiedNonhalting4 := ⟨c2958M,
  GhostNGram.check_neverHalts c2958M c2958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2958t_closed)⟩
noncomputable def c2959M : Machine 4 := unpackMachine4 19006887597
noncomputable def c2959t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0ffc3f233fbcfc00c0cfc03c7c33
noncomputable def c2959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2959t⟩
theorem c2959t_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959t.values = true := by
  decide +kernel
noncomputable def c2959 : VerifiedNonhalting4 := ⟨c2959M,
  GhostNGram.check_neverHalts c2959M c2959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2959t_closed)⟩
noncomputable def c2960M : Machine 4 := unpackMachine4 25086887497
noncomputable def c2960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff3ff83f233f8ffc00c0cfc03c43f3
noncomputable def c2960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2960t⟩
theorem c2960t_closed : every (GhostNGram.checkLocal c2960M c2960S 1) c2960t.values = true := by
  decide +kernel
noncomputable def c2960 : VerifiedNonhalting4 := ⟨c2960M,
  GhostNGram.check_neverHalts c2960M c2960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2960t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part195
