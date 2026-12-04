import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part036
noncomputable def c932M : Machine 4 := unpackMachine4 21327915207
noncomputable def c932tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f32cfcc80c32000cb3032cf0c8000103c0433c00000003c00ff000f0d
noncomputable def c932tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333fccfff003ccc0ff033fc0c33330cc3c0ecffc8300e300cccf33
noncomputable def c932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c932tl c932tr
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c932t⟩
theorem c932tl_closed : every (GhostNGram.checkLocal c932M c932S 2) c932tl.values = true := by
  decide +kernel
theorem c932tr_closed : every (GhostNGram.checkLocal c932M c932S 2) c932tr.values = true := by
  decide +kernel
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 2) c932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c932tl c932tr (by decide +kernel) c932tl_closed c932tr_closed
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 21327931207
noncomputable def c933t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303fc300e300cc00f303cf400320000033c0000073032
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c933t⟩
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 2) c933t.values = true := by
  decide +kernel
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 21327939207
noncomputable def c934tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x320cf04033d03cf400010000030c00cf0030c1
noncomputable def c934tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ff003cc03f3300fc30ce0c038030e03c38c033
noncomputable def c934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c934tl c934tr
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c934t⟩
theorem c934tl_closed : every (GhostNGram.checkLocal c934M c934S 2) c934tl.values = true := by
  decide +kernel
theorem c934tr_closed : every (GhostNGram.checkLocal c934M c934S 2) c934tr.values = true := by
  decide +kernel
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 2) c934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c934tl c934tr (by decide +kernel) c934tl_closed c934tr_closed
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 21327947207
noncomputable def c935tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f320cfc80c32000cb3032cf0c8000103c040fc00000033c00ff000f3d
noncomputable def c935tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffccfff003ccc0ff333fcc033330cc300e0ffcb3ff20f038cf33
noncomputable def c935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c935tl c935tr
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c935t⟩
theorem c935tl_closed : every (GhostNGram.checkLocal c935M c935S 2) c935tl.values = true := by
  decide +kernel
theorem c935tr_closed : every (GhostNGram.checkLocal c935M c935S 2) c935tr.values = true := by
  decide +kernel
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 2) c935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c935tl c935tr (by decide +kernel) c935tl_closed c935tr_closed
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 21327955207
noncomputable def c936tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x323fcf7ff3d03cf4f33dfccf43f3d00004f3c0fcf03f0c000000f0c00cf00333d
noncomputable def c936tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0fff00fcc0ff3cfcff0f30cfcff3f3003ccc033f00ccf0ce0c03bf00efc338f0f3
noncomputable def c936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c936tl c936tr
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c936t⟩
theorem c936tl_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tl.values = true := by
  decide +kernel
theorem c936tr_closed : every (GhostNGram.checkLocal c936M c936S 2) c936tr.values = true := by
  decide +kernel
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 2) c936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c936tl c936tr (by decide +kernel) c936tl_closed c936tr_closed
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 21327971207
noncomputable def c937tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfccb30f2cf0cb3032030cb333203cf4000100c0433c0000000cc00ff000032
noncomputable def c937tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ff33ffcc0ff33ccc00f3333fcc033330cc300eccfcb3ff20f038c333
noncomputable def c937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c937tl c937tr
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c937t⟩
theorem c937tl_closed : every (GhostNGram.checkLocal c937M c937S 2) c937tl.values = true := by
  decide +kernel
theorem c937tr_closed : every (GhostNGram.checkLocal c937M c937S 2) c937tr.values = true := by
  decide +kernel
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 2) c937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c937tl c937tr (by decide +kernel) c937tl_closed c937tr_closed
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 21327979207
noncomputable def c938tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x948f7d66d84149c3d559b6105c70f5566d84170f4077d66cd5c3d001559b3548f4077d66cd4948f5566d84100000b7d66c9400000000840100001f59b1004f40d000556800000000000800000900b7d6483d03401df5a0123d001559b35
noncomputable def c938tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x2523c055641b9270f0155906e71c7166d870f8949c59b61c3e49c7166d870f8f40d000020560002566c44878948f00000b0a000240084487800000021070271c3df59b6104d809000007020000166c41c08025259b61c3e
noncomputable def c938tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 324422458595393) c938tll c938tlr
noncomputable def c938trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x103600000151f00949559b3c4c02527d66cf1300001b107240d036000000903000002107240c025200008f133d034000781f9270f2df5906e71c3cb7d641b9c70f1df5906e2523c77d641b9270f1df5906e2523cb7d641b8f40d0002e07e
noncomputable def c938trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x49c71f59b3d8dc71c7d66cf6371c71559b3d8c949c5566cf6349c71559b3d8c949c7d66cf6348f4002df356d23d00077cd5b70f4001df356d23d000054d5b40d80000054bc02520002df3f70f400015356dc3d000b7cd5b
noncomputable def c938tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 285185828577063) c938trl c938trr
noncomputable def c938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 500342237532270) c938tl c938tr
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 6 0xb7c01df7d66d559b2df5877d60155800150002c000759b100084000080000), (unpackWindows 13 3 6 0x1036071c71271c25270025270f4123d071c3d270f2523cf40d000240000), c938t⟩
theorem c938tll_closed : every (GhostNGram.checkLocal c938M c938S 2) c938tll.values = true := by
  decide +kernel
theorem c938tlr_closed : every (GhostNGram.checkLocal c938M c938S 2) c938tlr.values = true := by
  decide +kernel
theorem c938tl_closed : every (GhostNGram.checkLocal c938M c938S 2) c938tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 324422458595393) c938tll c938tlr (by decide +kernel) c938tll_closed c938tlr_closed
theorem c938trl_closed : every (GhostNGram.checkLocal c938M c938S 2) c938trl.values = true := by
  decide +kernel
theorem c938trr_closed : every (GhostNGram.checkLocal c938M c938S 2) c938trr.values = true := by
  decide +kernel
theorem c938tr_closed : every (GhostNGram.checkLocal c938M c938S 2) c938tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 285185828577063) c938trl c938trr (by decide +kernel) c938trl_closed c938trr_closed
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 2) c938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 500342237532270) c938tl c938tr (by decide +kernel) c938tl_closed c938tr_closed
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 21327987207
noncomputable def c939tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c80f3d000cb30320cf0000010000030c00f300033d
noncomputable def c939tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ff300fcc33f33cfc00f30c3383cce300cc03f3
noncomputable def c939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c939tl c939tr
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c939t⟩
theorem c939tl_closed : every (GhostNGram.checkLocal c939M c939S 2) c939tl.values = true := by
  decide +kernel
theorem c939tr_closed : every (GhostNGram.checkLocal c939M c939S 2) c939tr.values = true := by
  decide +kernel
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 2) c939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c939tl c939tr (by decide +kernel) c939tl_closed c939tr_closed
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 21327995207
noncomputable def c940tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4e607edb6d73981fb6db5ce600adb6d409802b6db54e600adb6d40981fb6db50000000880530680fdb78cc1a03f6de13068015b7800000000400004817db48cc1a0056de00002fb6da5
noncomputable def c940tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x272beda1b939cafb686ece727eda1b809c9fb686e4e727eda1b8004afb686ece720ada1b809c82b686e4e720ada1b8004804491e00000110e09327800058acc1a0003d580049fb686e
noncomputable def c940tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1916763374466) c940tll c940tlr
noncomputable def c940trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x135b6f30c09cd6dbcc3837c0002abe0df0000a9f837c001fa9c099000bebf0001db6d20e0df00004830000221d20d306800bf764c1a001fddb3068007f76cc1a002fdd80990002793
noncomputable def c940trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1398017d6dbce6005f5b6f39800fd6db026003f5b6d39800fd6db026005f5b6f39cf6dbcc34e600055b6c09cf6dbcc3ce735b6f30c004f6dbcc34e73db6f30f39800156db
noncomputable def c940tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1347771284675) c940trl c940trr
noncomputable def c940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3546753493102) c940tl c940tr
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x5f407eafb63f6c0ad800a800b000e01100010000), (unpackWindows 12 3 5 0x837d9ce539c813902659cc13980130cc1a98340048000), c940t⟩
theorem c940tll_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tll.values = true := by
  decide +kernel
theorem c940tlr_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tlr.values = true := by
  decide +kernel
theorem c940tl_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1916763374466) c940tll c940tlr (by decide +kernel) c940tll_closed c940tlr_closed
theorem c940trl_closed : every (GhostNGram.checkLocal c940M c940S 2) c940trl.values = true := by
  decide +kernel
theorem c940trr_closed : every (GhostNGram.checkLocal c940M c940S 2) c940trr.values = true := by
  decide +kernel
theorem c940tr_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1347771284675) c940trl c940trr (by decide +kernel) c940trl_closed c940trr_closed
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 2) c940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3546753493102) c940tl c940tr (by decide +kernel) c940tl_closed c940tr_closed
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 22607843207
noncomputable def c941t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0ff00fccc03f300cc0f0e0c33800f30c0380032cc0c830c10000000010cf04030e
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c941t⟩
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 2) c941t.values = true := by
  decide +kernel
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 8534243487
noncomputable def c942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x323cf3f3c0007c3c000003c30f033c
noncomputable def c942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf33cfcf3333fc33303bc0e30cc0f3
noncomputable def c942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c942tl c942tr
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c942t⟩
theorem c942tl_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tl.values = true := by
  decide +kernel
theorem c942tr_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tr.values = true := by
  decide +kernel
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c942tl c942tr (by decide +kernel) c942tl_closed c942tr_closed
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 11094243487
noncomputable def c943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c0f3333cc330c38f0e3ccfff2fccbcf200c800000f0001f0c8c0e
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c943t⟩
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  decide +kernel
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 21334243487
noncomputable def c944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc0e30cc0f30004032000003c0ff3c32
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c944t⟩
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  decide +kernel
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 23894243487
noncomputable def c945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbc32fcc8001000030000f0032
noncomputable def c945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0f333fcc333038f0e0f38f33
noncomputable def c945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c945tl c945tr
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c945t⟩
theorem c945tl_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tl.values = true := by
  decide +kernel
theorem c945tr_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tr.values = true := by
  decide +kernel
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c945tl c945tr (by decide +kernel) c945tl_closed c945tr_closed
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 870251207
noncomputable def c946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f80f3303403200f80013004c000003000f00000d
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c946t⟩
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  decide +kernel
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 8550259207
noncomputable def c947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c10007001cc07f000003c000c03cc0
noncomputable def c947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3e03ccf323c3403230c8c3e
noncomputable def c947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c947tl c947tr
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c947t⟩
theorem c947tl_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tl.values = true := by
  decide +kernel
theorem c947tr_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tr.values = true := by
  decide +kernel
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c947tl c947tr (by decide +kernel) c947tl_closed c947tr_closed
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 9830259207
noncomputable def c948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c004301cc07cc00003c00fc00001
noncomputable def c948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3e03ccf323c3403230c8c3e
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c948t⟩
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tl.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tr.values = true := by
  decide +kernel
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 11110259207
noncomputable def c949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dc007301c307cc00003c00fc00001
noncomputable def c949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3e03ccf3200c8c320cc8c3e
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c949t⟩
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tl.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tr.values = true := by
  decide +kernel
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 21350259207
noncomputable def c950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc04001c004301f3003c00003c00fc03fc0
noncomputable def c950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3e3cf80f300c8c32cf04c0d3c34f32
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c950t⟩
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tl.values = true := by
  decide +kernel
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tr.values = true := by
  decide +kernel
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 22630259207
noncomputable def c951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf07001cc070c1f303fc00003c00fc00001
noncomputable def c951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3e3cf80f330c83323034f0d00c8f32
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c951t⟩
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tl.values = true := by
  decide +kernel
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tr.values = true := by
  decide +kernel
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 8550275207
noncomputable def c952tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30043f003fc0000010cc00f30000000f0003f0000f00
noncomputable def c952tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f2ccccb3f320c3cb3032030343c0d000cb3c32
noncomputable def c952tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c952tll c952tlr
noncomputable def c952trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc3c3e300cccc330ffcb3ff2cf3c833f2ccfc8303e
noncomputable def c952trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf00f3cc3cf03f3cc0cf03ccccf33003cccccf
noncomputable def c952tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49971) c952trl c952trr
noncomputable def c952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c952tl c952tr
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c952t⟩
theorem c952tll_closed : every (GhostNGram.checkLocal c952M c952S 2) c952tll.values = true := by
  decide +kernel
theorem c952tlr_closed : every (GhostNGram.checkLocal c952M c952S 2) c952tlr.values = true := by
  decide +kernel
theorem c952tl_closed : every (GhostNGram.checkLocal c952M c952S 2) c952tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c952tll c952tlr (by decide +kernel) c952tll_closed c952tlr_closed
theorem c952trl_closed : every (GhostNGram.checkLocal c952M c952S 2) c952trl.values = true := by
  decide +kernel
theorem c952trr_closed : every (GhostNGram.checkLocal c952M c952S 2) c952trr.values = true := by
  decide +kernel
theorem c952tr_closed : every (GhostNGram.checkLocal c952M c952S 2) c952tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49971) c952trl c952trr (by decide +kernel) c952trl_closed c952trr_closed
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 2) c952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c952tl c952tr (by decide +kernel) c952tl_closed c952tr_closed
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 9830275207
noncomputable def c953tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf010fc04ff000000433010cc00f30000000f0003f0003f00
noncomputable def c953tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3cb3332cfcc830f2cc0c80c32030343c0d000cb3c32
noncomputable def c953tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c953tll c953tlr
noncomputable def c953trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330cc0c3e0f0f8c0330ffcb3ff2cf3c833f2ccfc8303e
noncomputable def c953trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f3c03cf30f3c0fcf003ccc0cf30ccc0f3333ccccccf
noncomputable def c953tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c953trl c953trr
noncomputable def c953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c953tl c953tr
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c953t⟩
theorem c953tll_closed : every (GhostNGram.checkLocal c953M c953S 2) c953tll.values = true := by
  decide +kernel
theorem c953tlr_closed : every (GhostNGram.checkLocal c953M c953S 2) c953tlr.values = true := by
  decide +kernel
theorem c953tl_closed : every (GhostNGram.checkLocal c953M c953S 2) c953tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c953tll c953tlr (by decide +kernel) c953tll_closed c953tlr_closed
theorem c953trl_closed : every (GhostNGram.checkLocal c953M c953S 2) c953trl.values = true := by
  decide +kernel
theorem c953trr_closed : every (GhostNGram.checkLocal c953M c953S 2) c953trr.values = true := by
  decide +kernel
theorem c953tr_closed : every (GhostNGram.checkLocal c953M c953S 2) c953tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c953trl c953trr (by decide +kernel) c953trl_closed c953trr_closed
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 2) c953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c953tl c953tr (by decide +kernel) c953tl_closed c953tr_closed
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 11110275207
noncomputable def c954tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3320ccc800320cc37330dcc0c800010c034f0c000000f0003f303300d
noncomputable def c954tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333ccccf033ccccf33033cc033003cc333e0c0fb303ecccf8c0f3
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c954t⟩
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tl.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tr.values = true := by
  decide +kernel
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 2) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 870291227
noncomputable def c955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03230f80010003c000030c0d
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c955t⟩
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  decide +kernel
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 870291247
noncomputable def c956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03230f80010003c000030c0d
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c956t⟩
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  decide +kernel
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 870291267
noncomputable def c957t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03230f80010003c000030c0d
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c957t⟩
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  decide +kernel
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 870291327
noncomputable def c958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03230f80010003c000030c0d
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c958t⟩
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  decide +kernel
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 870291347
noncomputable def c959t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03230f80010003c000030c0d
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c959t⟩
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  decide +kernel
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 870291367
noncomputable def c960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03230f80010003c000030c0d
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c960t⟩
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  decide +kernel
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 870291427
noncomputable def c961t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc0d00c8c3e00f00010000c00f00000d
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c961t⟩
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  decide +kernel
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 870291447
noncomputable def c962t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f80f3303403200f80013007c000000c0000f000d
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c962t⟩
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  decide +kernel
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 870291527
noncomputable def c963t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80f300c8c0d3c34c3e0007cc000f3f000003c000300301
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c963t⟩
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  decide +kernel
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 870291547
noncomputable def c964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80f30cc8f0d00c8c3e030403c0007f000003c00f300c0d
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c964t⟩
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  decide +kernel
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 870291567
noncomputable def c965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f303c8c3e33f8001303403c0003c00f0f0032
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c965t⟩
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  decide +kernel
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 870291587
noncomputable def c966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03230f80010003c0000f0c0d
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c966t⟩
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  decide +kernel
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 870299207
noncomputable def c967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03230f800d0003c000004c0d
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c967t⟩
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  decide +kernel
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 870307207
noncomputable def c968t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc03200f8c3e000400d0000c00f000c0d
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c968t⟩
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 1) c968t.values = true := by
  decide +kernel
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 2150315207
noncomputable def c969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3e03ccc0d0003c000004032
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c969t⟩
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 1) c969t.values = true := by
  decide +kernel
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 8550315207
noncomputable def c970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3e03ccc0d0003c000004032
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c970t⟩
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  decide +kernel
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 9830315207
noncomputable def c971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3e03ccc0d0003c000004032
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c971t⟩
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  decide +kernel
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 11110315207
noncomputable def c972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3e03ccc0d0003c000004032
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c972t⟩
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  decide +kernel
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 21350315207
noncomputable def c973t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc03f30f8f0d00c8f3e0c07cc00007f000003c000300c0d
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c973t⟩
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  decide +kernel
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 22630315207
noncomputable def c974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc03f30f80320cc8f3e30340010307f000003c00f300f0d
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c974t⟩
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  decide +kernel
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 25190315207
noncomputable def c975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3e03ccc0d0003c000004032
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c975t⟩
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  decide +kernel
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 9830347207
noncomputable def c976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3d00c830130f433df303fc00003c00fc00001
noncomputable def c976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3cf3e03ccccf3fcbff2fcc8cf2f3c8c3e
noncomputable def c976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c976tl c976tr
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c976t⟩
theorem c976tl_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tl.values = true := by
  decide +kernel
theorem c976tr_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tr.values = true := by
  decide +kernel
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c976tl c976tr (by decide +kernel) c976tl_closed c976tr_closed
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 11110347207
noncomputable def c977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32f0c833d0004c3d3cf7cc03f03f000003c003303fc0
noncomputable def c977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf3cf80f3333fff230fbcf2fcc8cf23fc833e
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c977t⟩
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tl.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tr.values = true := by
  decide +kernel
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 9830355207
noncomputable def c978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320cf4f3dfcf4c3d0003c000007c3d
noncomputable def c978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcf3333c0f330fbc3ef0cccf3
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c978t⟩
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tl.values = true := by
  decide +kernel
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tr.values = true := by
  decide +kernel
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 11110355207
noncomputable def c979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3d00cbc3d0cf4f3df3000010003c003300c3d
noncomputable def c979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c0f333cfcf33cfbf3e30fbc3e0cfbc33
noncomputable def c979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c979tl c979tr
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c979t⟩
theorem c979tl_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tl.values = true := by
  decide +kernel
theorem c979tr_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tr.values = true := by
  decide +kernel
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c979tl c979tr (by decide +kernel) c979tl_closed c979tr_closed
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 22630355207
noncomputable def c980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03cccff30f8032f0cbc333ff7c3d0ff40010003c0030f7ffd
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c980t⟩
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  decide +kernel
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 870371227
noncomputable def c981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf330f403230f80cc0003c000030001
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c981t⟩
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  decide +kernel
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 870371247
noncomputable def c982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc3e3cf8f3d30f433d00c830103300010300000f003f00f30003d
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c982t⟩
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  decide +kernel
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 870371267
noncomputable def c983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x4cc0f3000cc3c03f000000c00f0000c0
noncomputable def c983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc3e0cf8f3e3cf403200f4c3d0cf403e
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c983t⟩
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tl.values = true := by
  decide +kernel
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tr.values = true := by
  decide +kernel
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 870371327
noncomputable def c984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e03cc03230f4f3d30fbcc003303000003c00fc00001
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c984t⟩
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  decide +kernel
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 870371347
noncomputable def c985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e03cc03230f4f3d30f80cc0007f000003c00f300301
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c985t⟩
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  decide +kernel
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 870371367
noncomputable def c986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e03cc3323cf403230f80cc0007f000003c00f300c3d
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c986t⟩
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  decide +kernel
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 870371427
noncomputable def c987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf330f403230f80fc0003c0030f0001
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c987t⟩
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  decide +kernel
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 870371447
noncomputable def c988t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03230f80010003c0003f0c3d
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c988t⟩
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  decide +kernel
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 870371467
noncomputable def c989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03230f80010003c0003f0c3d
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c989t⟩
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  decide +kernel
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 870371527
noncomputable def c990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf330f8f3e3cf430130f403203f03c0ff03f000003c00f300001
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c990t⟩
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  decide +kernel
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 870371547
noncomputable def c991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf330f8f3e00c8c3d3cf43320007fc003f3f000003c00f3003c1
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c991t⟩
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  decide +kernel
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 870371567
noncomputable def c992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ff80f330f80320fc8cfe0007cfcfff3c3c0003c0003f0c3d
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c992t⟩
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  decide +kernel
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 870379207
noncomputable def c993t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf330f8f3e00c8f3d03f43320f07fc00007f000003c00f300c3d
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c993t⟩
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  decide +kernel
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 870387227
noncomputable def c994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d30f40013007c01f000c0c00030003003c0c
noncomputable def c994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfef3f80f330fbc3e00c80f200f80fe
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c994t⟩
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tl.values = true := by
  decide +kernel
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tr.values = true := by
  decide +kernel
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 870387267
noncomputable def c995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8c3df0f7c0c0003c003030001
noncomputable def c995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc0f333cccfe30fbc3e03fbcfe
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c995t⟩
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tl.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tr.values = true := by
  decide +kernel
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 870387327
noncomputable def c996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc03230f80fe30300010003c000030c3d
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c996t⟩
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  decide +kernel
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 870387347
noncomputable def c997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f303f80f230f8cfe30f400100f4c0c0003c00f030032
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c997t⟩
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  decide +kernel
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 870387367
noncomputable def c998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcccfe03ccc3e03c803e03f8c3d000403d30300003003c00f030032
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c998t⟩
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  decide +kernel
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 870387427
noncomputable def c999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300c8c3e03f80010003c0030f0c3d
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c999t⟩
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  decide +kernel
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 870387447
noncomputable def c1000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc03230f80fe0007c010003c0030f0c3d
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1000t⟩
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  decide +kernel
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 870387527
noncomputable def c1001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff00c3c3cf3cc00003c00fc003c0
noncomputable def c1001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf3e03f80320c04c3d3cf4c3e
noncomputable def c1001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c1001tl c1001tr
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1001t⟩
theorem c1001tl_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tl.values = true := by
  decide +kernel
theorem c1001tr_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tr.values = true := by
  decide +kernel
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c1001tl c1001tr (by decide +kernel) c1001tl_closed c1001tr_closed
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 870387547
noncomputable def c1002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d03f4ffcfff0001f0f0cfc0003c0030f3cfc
noncomputable def c1002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcccfe0ff8ffe0fc8c3e0ff4ffd00c80fe
noncomputable def c1002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1002tl c1002tr
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1002t⟩
theorem c1002tl_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tl.values = true := by
  decide +kernel
theorem c1002tr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tr.values = true := by
  decide +kernel
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1002tl c1002tr (by decide +kernel) c1002tl_closed c1002tr_closed
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 870387567
noncomputable def c1003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300c8c3e03f80010003c0030f0c3d
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1003t⟩
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  decide +kernel
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 8550395207
noncomputable def c1004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033cc3e3cf40323cfbcc000043000003c00fc00c3d
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1004t⟩
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  decide +kernel
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 9830395207
noncomputable def c1005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033cc3e3cf40323cf80010c07f000003c00f300c3d
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1005t⟩
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  decide +kernel
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 11110395207
noncomputable def c1006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033cc3e00c83323cf800130f7f000003c00f300f3d
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1006t⟩
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  decide +kernel
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 21350395207
noncomputable def c1007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3cf80f300c8c3d3cf4c3e00043c0ff03f000003c00f300301
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1007t⟩
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  decide +kernel
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 22630395207
noncomputable def c1008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3cf80f30cc8f3d00c8c3e0f07fc00007f000003c00f300c3d
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1008t⟩
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  decide +kernel
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 3436691207
noncomputable def c1009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333fc3230f80f3003700d0000c000004032
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1009t⟩
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  decide +kernel
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 3436771207
noncomputable def c1010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f703d0cf733d3f0000100000c03300301
noncomputable def c1010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cf3e03ccccff3cbff200cbc32fcc8c3e
noncomputable def c1010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1010tl c1010tr
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1010t⟩
theorem c1010tl_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tl.values = true := by
  decide +kernel
theorem c1010tr_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tr.values = true := by
  decide +kernel
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1010tl c1010tr (by decide +kernel) c1010tl_closed c1010tr_closed
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 8556643227
noncomputable def c1011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c0f3333cc3ef3cbff23cfbc320c040320c3000003003c00007f32
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1011t⟩
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  decide +kernel
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 8556643247
noncomputable def c1012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c0f3333cc3ef3cbff23cf833200cbc3203040000c300010f07f32
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1012t⟩
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  decide +kernel
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 8556643267
noncomputable def c1013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f200cbc3203cbf0c000030c3c30001
noncomputable def c1013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf3fcfff3333c0f3f0f8cfef3f83f3
noncomputable def c1013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1013tl c1013tr
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1013t⟩
theorem c1013tl_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tl.values = true := by
  decide +kernel
theorem c1013tr_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tr.values = true := by
  decide +kernel
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1013tl c1013tr (by decide +kernel) c1013tl_closed c1013tr_closed
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 8556643287
noncomputable def c1014t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc3e03cc032000030c0007c32
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1014t⟩
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  decide +kernel
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 8556643327
noncomputable def c1015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cf3effc8c3e03cfc32fcc8001000030c00cbcf2
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1015t⟩
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  decide +kernel
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 8556643347
noncomputable def c1016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cf3effc8c3e03cfc32fcc8001000030c00cbcf2
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1016t⟩
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016t.values = true := by
  decide +kernel
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 8556643367
noncomputable def c1017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cf3effc8c3e03cfc32fcc8001000030c00cbcf2
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1017t⟩
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  decide +kernel
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 8556643387
noncomputable def c1018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3230cbc323cc800100003000c30032
noncomputable def c1018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c0cf333c033ffc8c3e3cf80f3
noncomputable def c1018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1018tl c1018tr
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1018t⟩
theorem c1018tl_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tl.values = true := by
  decide +kernel
theorem c1018tr_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tr.values = true := by
  decide +kernel
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1018tl c1018tr (by decide +kernel) c1018tl_closed c1018tr_closed
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 8556643447
noncomputable def c1019tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8032f0cbf320004cc100003000cf0fc1
noncomputable def c1019tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf03ccccf0f3c33e3fcbff230f8f3e
noncomputable def c1019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1019tl c1019tr
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1019t⟩
theorem c1019tl_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tl.values = true := by
  decide +kernel
theorem c1019tr_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tr.values = true := by
  decide +kernel
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1019tl c1019tr (by decide +kernel) c1019tl_closed c1019tr_closed
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 8556643467
noncomputable def c1020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cbc32fcc800100003000cf0032
noncomputable def c1020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3cf3e3fcbff230f80f3
noncomputable def c1020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1020tl c1020tr
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1020t⟩
theorem c1020tl_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tl.values = true := by
  decide +kernel
theorem c1020tr_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tr.values = true := by
  decide +kernel
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1020tl c1020tr (by decide +kernel) c1020tl_closed c1020tr_closed
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 8556643487
noncomputable def c1021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf33cfc3e03cfcf3f0c800100c8f3c000033cfcf0c3e
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1021t⟩
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  decide +kernel
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 8556643527
noncomputable def c1022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf03ccccf30fbcf2ffc8f3ef0c830100c833c00000c00007f32
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1022t⟩
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022t.values = true := by
  decide +kernel
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 8556643547
noncomputable def c1023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf03ccccf30fbcf2ffc8f3e0cc8032f0c8001000033c0307f32
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1023t⟩
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  decide +kernel
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 8556643567
noncomputable def c1024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0fbcf2fcc80f2ffc800100c8f3c000033cfcf3c32
noncomputable def c1024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf0fccccff33cffefff8cfefcf80fef3f80f3
noncomputable def c1024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1024tl c1024tr
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1024t⟩
theorem c1024tl_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tl.values = true := by
  decide +kernel
theorem c1024tr_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tr.values = true := by
  decide +kernel
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1024tl c1024tr (by decide +kernel) c1024tl_closed c1024tr_closed
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 8556643587
noncomputable def c1025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cf3effc8c3e03cfc32fcc8001000033c00cbcf2
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1025t⟩
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  decide +kernel
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 9836691207
noncomputable def c1026t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cf3effc8c3e03cfc32fcc830d000000100cbcf2
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1026t⟩
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  decide +kernel
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 9836771207
noncomputable def c1027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf03ccccf30fbcf2ffc8f3ef0c833d00c800100000c00c07f32
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1027t⟩
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  decide +kernel
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 14956643327
noncomputable def c1028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc3230f80f3f030001000000c3030032
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1028t⟩
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028t.values = true := by
  decide +kernel
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 14956643527
noncomputable def c1029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x43fc3ff3ffcfcf0cfc00003c0f0f3cfc
noncomputable def c1029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcf3e03cccfff3cbff200cbc32fcc8c3e
noncomputable def c1029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1029tl c1029tr
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1029t⟩
theorem c1029tl_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tl.values = true := by
  decide +kernel
theorem c1029tr_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tr.values = true := by
  decide +kernel
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1029tl c1029tr (by decide +kernel) c1029tl_closed c1029tr_closed
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 21356643227
noncomputable def c1030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc3230f80f30f30001000000c0330032
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1030t⟩
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  decide +kernel
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 21356643267
noncomputable def c1031t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30f80fe03cc03200003cc0007c32
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1031t⟩
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  decide +kernel
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 21356643287
noncomputable def c1032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc8032f0c800100003c00f30301
noncomputable def c1032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc0f3ffc8c3e3cf80ff
noncomputable def c1032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1032tl c1032tr
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1032t⟩
theorem c1032tl_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tl.values = true := by
  decide +kernel
theorem c1032tr_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tr.values = true := by
  decide +kernel
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1032tl c1032tr (by decide +kernel) c1032tl_closed c1032tr_closed
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 21356643327
noncomputable def c1033t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3cfbff230f80f3fcc8032f0c83cc00003000007cf2
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1033t⟩
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  decide +kernel
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 21356643347
noncomputable def c1034t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3cfbff230f80f3fcc8032f0c800100003cc0c07cf2
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1034t⟩
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034t.values = true := by
  decide +kernel
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 21356643367
noncomputable def c1035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3cfbff230f80f3fccbc320cc800100003cc00cbcf2
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1035t⟩
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  decide +kernel
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 21356643387
noncomputable def c1036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf200cbc32fcc800100003c00f30301
noncomputable def c1036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03cccff0ffcf3e3fcbff230f8333
noncomputable def c1036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1036tl c1036tr
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1036t⟩
theorem c1036tl_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tl.values = true := by
  decide +kernel
theorem c1036tr_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tr.values = true := by
  decide +kernel
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1036tl c1036tr (by decide +kernel) c1036tl_closed c1036tr_closed
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 21356643467
noncomputable def c1037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff3fbc3e33f80f3f0c800100c8ffc00003fcfff0c3e
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1037t⟩
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  decide +kernel
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 21356643487
noncomputable def c1038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3e03cc03200003fc0007c32
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1038t⟩
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  decide +kernel
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 21356643527
noncomputable def c1039t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff03cccff30fbcf2ffc8f3ef0c830100c83fc00003c00007f32
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1039t⟩
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  decide +kernel
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 21356643547
noncomputable def c1040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff03cccff30fbcf2ffc8f3e0cc8032f0c800100003fc0f07f32
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1040t⟩
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  decide +kernel
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 21356643567
noncomputable def c1041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e00cbc320fcbffc00003fc3ff0001
noncomputable def c1041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03cc3f333fcffe33fbcfe0ffbffe
noncomputable def c1041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1041tl c1041tr
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1041t⟩
theorem c1041tl_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tl.values = true := by
  decide +kernel
theorem c1041tr_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tr.values = true := by
  decide +kernel
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1041tl c1041tr (by decide +kernel) c1041tl_closed c1041tr_closed
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 21356643587
noncomputable def c1042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff230fbf3200cbc32f3cbffc00043fc00003c03ff0301
noncomputable def c1042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff0fcccff0ffcffefff8cfe3cfbf3ef3f80f3
noncomputable def c1042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1042tl c1042tr
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1042t⟩
theorem c1042tl_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tl.values = true := by
  decide +kernel
theorem c1042tr_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tr.values = true := by
  decide +kernel
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1042tl c1042tr (by decide +kernel) c1042tl_closed c1042tr_closed
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 22636691207
noncomputable def c1043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3cfbff230f80f3fcc8032f0c800100003000f37cf2
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1043t⟩
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043t.values = true := by
  decide +kernel
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 22636771207
noncomputable def c1044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff03cccff30fbcf2ffc8f3ef0c83fd00c800100003c00c07f32
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1044t⟩
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  decide +kernel
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 8559843227
noncomputable def c1045tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc333c03033c0c03030c00003000cc003c0
noncomputable def c1045tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccbf0100cbc32f004301fc300013004f01
noncomputable def c1045tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c1045tll c1045tlr
noncomputable def c1045trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfcfefff8c33f0f8f3effc803e30fbf3e
noncomputable def c1045trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfffcfc0ffccc0f3f3cff0f
noncomputable def c1045tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c1045trl c1045trr
noncomputable def c1045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1045tl c1045tr
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1045t⟩
theorem c1045tll_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tll.values = true := by
  decide +kernel
theorem c1045tlr_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tlr.values = true := by
  decide +kernel
theorem c1045tl_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c1045tll c1045tlr (by decide +kernel) c1045tll_closed c1045tlr_closed
theorem c1045trl_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045trl.values = true := by
  decide +kernel
theorem c1045trr_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045trr.values = true := by
  decide +kernel
theorem c1045tr_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c1045trl c1045trr (by decide +kernel) c1045trl_closed c1045trr_closed
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1045tl c1045tr (by decide +kernel) c1045tl_closed c1045tr_closed
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 8559843247
noncomputable def c1046tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc07f0c0007001f03030c00003003030f0c
noncomputable def c1046tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f32f0c83323cc8032c3043c1cf04c32
noncomputable def c1046tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1046tll c1046tlr
noncomputable def c1046trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33f3fbffef0ccf3effc8c3ef0fbf3e
noncomputable def c1046trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3ff0ff3cfff3f03c0cf
noncomputable def c1046tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1046trl c1046trr
noncomputable def c1046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1046tl c1046tr
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1046t⟩
theorem c1046tll_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tll.values = true := by
  decide +kernel
theorem c1046tlr_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tlr.values = true := by
  decide +kernel
theorem c1046tl_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1046tll c1046tlr (by decide +kernel) c1046tll_closed c1046tlr_closed
theorem c1046trl_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046trl.values = true := by
  decide +kernel
theorem c1046trr_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046trr.values = true := by
  decide +kernel
theorem c1046tr_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1046trl c1046trr (by decide +kernel) c1046trl_closed c1046trr_closed
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1046tl c1046tr (by decide +kernel) c1046tl_closed c1046tr_closed
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 8559843267
noncomputable def c1047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f230fbc3200cb03203c8f0cfc33c0c0000c0c0c30001
noncomputable def c1047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3fcfff3f03ccf3f3cfc3333fbcfe03cc3f3
noncomputable def c1047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1047tl c1047tr
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1047t⟩
theorem c1047tl_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tl.values = true := by
  decide +kernel
theorem c1047tr_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tr.values = true := by
  decide +kernel
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1047tl c1047tr (by decide +kernel) c1047tl_closed c1047tr_closed
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 8559843287
noncomputable def c1048t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303ccf0cfcc0f8f033003cc0032fc0cb330c00000330c00004303e
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3300), c1048t⟩
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048t.values = true := by
  decide +kernel
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 8559843327
noncomputable def c1049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3effc8c3efcc8032f0cbcf2fc3030c3c30c0c000000cf030001
noncomputable def c1049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fc0ffc3fccff3cff3303cfffefcfbcfef0cfff3
noncomputable def c1049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1049tl c1049tr
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1049t⟩
theorem c1049tl_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tl.values = true := by
  decide +kernel
theorem c1049tr_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tr.values = true := by
  decide +kernel
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1049tl c1049tr (by decide +kernel) c1049tl_closed c1049tr_closed
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 8559843367
noncomputable def c1050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf8c3ef0fbff2fccbcf200f8032fc300010c300003033c0c3c33c32
noncomputable def c1050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcffc3fff3f03cccf03ccf33fcccc33f3fbffef0cfcf3
noncomputable def c1050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1050tl c1050tr
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1050t⟩
theorem c1050tl_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tl.values = true := by
  decide +kernel
theorem c1050tr_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tr.values = true := by
  decide +kernel
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1050tl c1050tr (by decide +kernel) c1050tl_closed c1050tr_closed
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 8559843387
noncomputable def c1051tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x10c30f0cfc30c0c00003000033c0c
noncomputable def c1051tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbff230fbf3230cbc323ccbcf2
noncomputable def c1051tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1051tll c1051tlr
noncomputable def c1051trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3fccc0f3f3cc033fcfbcfefffbc33
noncomputable def c1051trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3c0cf303fc0ffc3cccf
noncomputable def c1051tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1051trl c1051trr
noncomputable def c1051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1051tl c1051tr
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1051t⟩
theorem c1051tll_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tll.values = true := by
  decide +kernel
theorem c1051tlr_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tlr.values = true := by
  decide +kernel
theorem c1051tl_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1051tll c1051tlr (by decide +kernel) c1051tll_closed c1051tlr_closed
theorem c1051trl_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051trl.values = true := by
  decide +kernel
theorem c1051trr_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051trr.values = true := by
  decide +kernel
theorem c1051tr_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1051trl c1051trr (by decide +kernel) c1051trl_closed c1051trr_closed
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1051tl c1051tr (by decide +kernel) c1051tl_closed c1051tr_closed
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 8559843447
noncomputable def c1052tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbcc100cbc32fcf0001000033c3cf0cc1
noncomputable def c1052tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf33cfcf3333fc330cf8f3efcf80f3
noncomputable def c1052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1052tl c1052tr
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1052t⟩
theorem c1052tl_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tl.values = true := by
  decide +kernel
theorem c1052tr_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tr.values = true := by
  decide +kernel
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1052tl c1052tr (by decide +kernel) c1052tl_closed c1052tr_closed
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 8559843467
noncomputable def c1053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f8ff2ffc8cf2f0cbf32f3c80013cf3f3cf0f00000c00c3c0cf0032
noncomputable def c1053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccff03ff0ff33fcf3fccc0f3fff8f3efcfbcfef0cfff3
noncomputable def c1053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1053tl c1053tr
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1053t⟩
theorem c1053tl_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tl.values = true := by
  decide +kernel
theorem c1053tr_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tr.values = true := by
  decide +kernel
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1053tl c1053tr (by decide +kernel) c1053tl_closed c1053tr_closed
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 8559843487
noncomputable def c1054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff3ccccf03cfc3ef0cccf3f0c800100c8f3c000033cfcf0c3e
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1054t⟩
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  decide +kernel
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 8559843527
noncomputable def c1055tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc0cf0f3cfcf0c3c00000c00f03c3c
noncomputable def c1055tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320c04032f0cbffcf3f03fc3ff0001
noncomputable def c1055tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1055tll c1055tlr
noncomputable def c1055trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33f3fbffef0ccf3effc8c3ef0fbf3e
noncomputable def c1055trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0ff3cfff3f03cccf
noncomputable def c1055tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1055trl c1055trr
noncomputable def c1055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1055tl c1055tr
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1055t⟩
theorem c1055tll_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tll.values = true := by
  decide +kernel
theorem c1055tlr_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tlr.values = true := by
  decide +kernel
theorem c1055tl_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1055tll c1055tlr (by decide +kernel) c1055tll_closed c1055tlr_closed
theorem c1055trl_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055trl.values = true := by
  decide +kernel
theorem c1055trr_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055trr.values = true := by
  decide +kernel
theorem c1055tr_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1055trl c1055trr (by decide +kernel) c1055trl_closed c1055trr_closed
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1055tl c1055tr (by decide +kernel) c1055tl_closed c1055tr_closed
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 8559843567
noncomputable def c1056tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x323cf3f3c0007c3c000003c30f033c
noncomputable def c1056tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfbc3e3cfbff2fcc80f2f3c8c3e
noncomputable def c1056tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1056tll c1056tlr
noncomputable def c1056trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fccc0f3f3cfffe33fbcfe3ffbc33
noncomputable def c1056trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0f303fc0f3c3cccf
noncomputable def c1056tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1056trl c1056trr
noncomputable def c1056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1056tl c1056tr
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1056t⟩
theorem c1056tll_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tll.values = true := by
  decide +kernel
theorem c1056tlr_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tlr.values = true := by
  decide +kernel
theorem c1056tl_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1056tll c1056tlr (by decide +kernel) c1056tll_closed c1056tlr_closed
theorem c1056trl_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056trl.values = true := by
  decide +kernel
theorem c1056trr_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056trr.values = true := by
  decide +kernel
theorem c1056tr_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1056trl c1056trr (by decide +kernel) c1056trl_closed c1056trr_closed
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1056tl c1056tr (by decide +kernel) c1056tl_closed c1056tr_closed
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 8559843587
noncomputable def c1057tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3effc8c3efcc8032f0cbcf2fcf033c3cf0c3c0000300f0f0001
noncomputable def c1057tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcf033fc0ffc3cccff3cff3303cfffefcfbcfef0cfff3
noncomputable def c1057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1057tl c1057tr
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1057t⟩
theorem c1057tl_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057tl.values = true := by
  decide +kernel
theorem c1057tr_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057tr.values = true := by
  decide +kernel
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1057tl c1057tr (by decide +kernel) c1057tl_closed c1057tr_closed
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 14959843327
noncomputable def c1058t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30fbc3303cc00100c8c0c000000cf033c32
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1058t⟩
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058t.values = true := by
  decide +kernel
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 14959843527
noncomputable def c1059tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf01ffff000010fff3f3fc03ff0fffc3f3f3ff3c3c3f3f03c000000fc0ff0f033fc
noncomputable def c1059tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffff3c3fcfcff3fcccf0333f0cc00f30c0fbf3f2fffcbfc32fc0c80c32ffcc83c3e
noncomputable def c1059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1059tl c1059tr
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1059t⟩
theorem c1059tl_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tl.values = true := by
  decide +kernel
theorem c1059tr_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tr.values = true := by
  decide +kernel
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1059tl c1059tr (by decide +kernel) c1059tl_closed c1059tr_closed
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 21359843227
noncomputable def c1060tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f032300cbc032000c80001c000700323cf3033ccccf30c0cc00003000cf0333f3cc
noncomputable def c1060tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0fffc3ccf0ffcc3cfc0f30c3ccf0f3c03cff033003cff03ecc0f8f03e3c0ccc0f3
noncomputable def c1060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1060tl c1060tr
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1060t⟩
theorem c1060tl_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060tl.values = true := by
  decide +kernel
theorem c1060tr_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060tr.values = true := by
  decide +kernel
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1060tl c1060tr (by decide +kernel) c1060tl_closed c1060tr_closed
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 21359843267
noncomputable def c1061tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf30f3cc30f33c3cc0cf33c0cc00f3300cc0000000cc3033303cc
noncomputable def c1061tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003e0c0f8f032fc0c8003ec00c8c032000070001000cbc032
noncomputable def c1061tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c1061tll c1061tlr
noncomputable def c1061trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c03cc30333c0cff033c03f8c0fe3c0fbf03e003fbc0fe
noncomputable def c1061trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3ff303f0c3ff30ff3c3cff0f3f03cc30f3cc3cc303f
noncomputable def c1061tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c1061trl c1061trr
noncomputable def c1061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208958) c1061tl c1061tr
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1061t⟩
theorem c1061tll_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tll.values = true := by
  decide +kernel
theorem c1061tlr_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tlr.values = true := by
  decide +kernel
theorem c1061tl_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c1061tll c1061tlr (by decide +kernel) c1061tll_closed c1061tlr_closed
theorem c1061trl_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061trl.values = true := by
  decide +kernel
theorem c1061trr_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061trr.values = true := by
  decide +kernel
theorem c1061tr_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c1061trl c1061trr (by decide +kernel) c1061trl_closed c1061trr_closed
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208958) c1061tl c1061tr (by decide +kernel) c1061tl_closed c1061tr_closed
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 21359843327
noncomputable def c1062tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccc0c30f0cfc30c0c00003000033c0c
noncomputable def c1062tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbc32fcc80010f30fccff30032
noncomputable def c1062tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1062tll c1062tlr
noncomputable def c1062trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfffef0cff3e30fbc3e3cfbcfe
noncomputable def c1062trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff3cfff3f0fccff
noncomputable def c1062tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1062trl c1062trr
noncomputable def c1062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1062tl c1062tr
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1062t⟩
theorem c1062tll_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tll.values = true := by
  decide +kernel
theorem c1062tlr_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tlr.values = true := by
  decide +kernel
theorem c1062tl_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1062tll c1062tlr (by decide +kernel) c1062tll_closed c1062tlr_closed
theorem c1062trl_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062trl.values = true := by
  decide +kernel
theorem c1062trr_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062trr.values = true := by
  decide +kernel
theorem c1062tr_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1062trl c1062trr (by decide +kernel) c1062trl_closed c1062trr_closed
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1062tl c1062tr (by decide +kernel) c1062tl_closed c1062tr_closed
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 21359843367
noncomputable def c1063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf8c3ef0fbcf20ccbf32ffc8032ff300010f300003333ccc3f33c32
noncomputable def c1063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3fffcfc3f33ffcf303cccf3f0cff3ef3fbffefcccff3
noncomputable def c1063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1063tl c1063tr
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1063t⟩
theorem c1063tl_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tl.values = true := by
  decide +kernel
theorem c1063tr_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tr.values = true := by
  decide +kernel
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1063tl c1063tr (by decide +kernel) c1063tl_closed c1063tr_closed
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 21359843387
noncomputable def c1064tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf3303cc3f300cc00000c00f00ccc
noncomputable def c1064tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef3c8ff2ffcbf320c04032f0c8cf2
noncomputable def c1064tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c1064tll c1064tlr
noncomputable def c1064trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf30ccff3303cfffe3cfbf3ef3fbc33
noncomputable def c1064trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffff3ff0fc33f3cfccff
noncomputable def c1064tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1064trl c1064trr
noncomputable def c1064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1064tl c1064tr
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1064t⟩
theorem c1064tll_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tll.values = true := by
  decide +kernel
theorem c1064tlr_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tlr.values = true := by
  decide +kernel
theorem c1064tl_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c1064tll c1064tlr (by decide +kernel) c1064tll_closed c1064tlr_closed
theorem c1064trl_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064trl.values = true := by
  decide +kernel
theorem c1064trr_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064trr.values = true := by
  decide +kernel
theorem c1064tr_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1064trl c1064trr (by decide +kernel) c1064trl_closed c1064trr_closed
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1064tl c1064tr (by decide +kernel) c1064tl_closed c1064tr_closed
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 21359843467
noncomputable def c1065tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32fff000100c83fc0000cfcf3f0ffc
noncomputable def c1065tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc33f0f8cfef3f80f3
noncomputable def c1065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1065tl c1065tr
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1065t⟩
theorem c1065tl_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tl.values = true := by
  decide +kernel
theorem c1065tr_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tr.values = true := by
  decide +kernel
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1065tl c1065tr (by decide +kernel) c1065tl_closed c1065tr_closed
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 21359843487
noncomputable def c1066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30fbc3303cc00100c8ffc00003fcfff3c32
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1066t⟩
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066t.values = true := by
  decide +kernel
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 21359843527
noncomputable def c1067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3ef3cbff2f0c830100cbf32fff03fc3ff0cfc00003c0f3f0001
noncomputable def c1067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcffff3f0fccff03cfc33fccfcfe3cfbf3efffbcf3
noncomputable def c1067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1067tl c1067tr
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1067t⟩
theorem c1067tl_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tl.values = true := by
  decide +kernel
theorem c1067tr_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tr.values = true := by
  decide +kernel
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1067tl c1067tr (by decide +kernel) c1067tl_closed c1067tr_closed
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 21359843567
noncomputable def c1068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f230f800100cbc320ff0ffc0000cfcf3f3ffc
noncomputable def c1068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcfff0cc0f30ff8ffefff83f3
noncomputable def c1068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1068tl c1068tr
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1068t⟩
theorem c1068tl_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tl.values = true := by
  decide +kernel
theorem c1068tr_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tr.values = true := by
  decide +kernel
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1068tl c1068tr (by decide +kernel) c1068tl_closed c1068tr_closed
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 21359843587
noncomputable def c1069tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x4ffcfff3cfc00003c033f03fc
noncomputable def c1069tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf8c3ef0fbcf200cbc32fccbff2
noncomputable def c1069tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1069tll c1069tlr
noncomputable def c1069trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3303cfffe33fbcfe3ffbc33
noncomputable def c1069trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccffffcfc3ffcffcff
noncomputable def c1069tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1069trl c1069trr
noncomputable def c1069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1069tl c1069tr
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1069t⟩
theorem c1069tll_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tll.values = true := by
  decide +kernel
theorem c1069tlr_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tlr.values = true := by
  decide +kernel
theorem c1069tl_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1069tll c1069tlr (by decide +kernel) c1069tll_closed c1069tlr_closed
theorem c1069trl_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069trl.values = true := by
  decide +kernel
theorem c1069trr_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069trr.values = true := by
  decide +kernel
theorem c1069tr_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1069trl c1069trr (by decide +kernel) c1069trl_closed c1069trr_closed
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1069tl c1069tr (by decide +kernel) c1069tl_closed c1069tr_closed
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 886339247
noncomputable def c1070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc33e3cf803e0cf403230f8cc10c04f01000400003000cc300403d
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1070t⟩
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  decide +kernel
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 16246243287
noncomputable def c1071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0f300fc33e00f8c3e3cf8cc10c04f01000400003000cc3004032
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1071t⟩
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  decide +kernel
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 886251427
noncomputable def c1072tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c03f30c0f300c3ccc03f000003000f0000c0
noncomputable def c1072tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc03e30f8f3e3034f0d30043013c04032
noncomputable def c1072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c1072tl c1072tr
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1072t⟩
theorem c1072tl_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tl.values = true := by
  decide +kernel
theorem c1072tr_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tr.values = true := by
  decide +kernel
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c1072tl c1072tr (by decide +kernel) c1072tl_closed c1072tr_closed
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 886291427
noncomputable def c1073t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f80f30034c0d00c8c3c03f3c000000c0000f0001
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1073t⟩
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  decide +kernel
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 886299427
noncomputable def c1074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc0d00c8c3e03f00010003c0030f000d
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1074t⟩
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  decide +kernel
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 886307427
noncomputable def c1075tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf00c00003c00fc03cc0
noncomputable def c1075tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc3e3cf80320c04c0d3c3403e
noncomputable def c1075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c1075tl c1075tr
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1075t⟩
theorem c1075tl_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tl.values = true := by
  decide +kernel
theorem c1075tr_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tr.values = true := by
  decide +kernel
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c1075tl c1075tr (by decide +kernel) c1075tl_closed c1075tr_closed
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 886339427
noncomputable def c1076t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc3d00c8c3e03f00010003c0030f3c01
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1076t⟩
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076t.values = true := by
  decide +kernel
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 886371427
noncomputable def c1077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf330f403230f80fc0003c0030f0001
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1077t⟩
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077t.values = true := by
  decide +kernel
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 886379427
noncomputable def c1078tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x130f0f3c03f3cc00003c00fc03fc0
noncomputable def c1078tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc3e3cf803230f4f3d03f4332
noncomputable def c1078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1078tl c1078tr
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1078t⟩
theorem c1078tl_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tl.values = true := by
  decide +kernel
theorem c1078tr_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tr.values = true := by
  decide +kernel
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1078tl c1078tr (by decide +kernel) c1078tl_closed c1078tr_closed
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 886387427
noncomputable def c1079tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff00c3c3cf3cc00003c00fc003c0
noncomputable def c1079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf3e03f80320c04c3d3cf4c3e
noncomputable def c1079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c1079tl c1079tr
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1079t⟩
theorem c1079tl_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tl.values = true := by
  decide +kernel
theorem c1079tr_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tr.values = true := by
  decide +kernel
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c1079tl c1079tr (by decide +kernel) c1079tl_closed c1079tr_closed
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 886251447
noncomputable def c1080tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30040fc00040c00003000cc030c0
noncomputable def c1080tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc3e3cf80323c04c0d3c3403e
noncomputable def c1080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1080tl c1080tr
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1080t⟩
theorem c1080tl_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tl.values = true := by
  decide +kernel
theorem c1080tr_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tr.values = true := by
  decide +kernel
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1080tl c1080tr (by decide +kernel) c1080tl_closed c1080tr_closed
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 886339447
noncomputable def c1081t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03230fbc0100000fc0004c3d
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1081t⟩
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  decide +kernel
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 2166243487
noncomputable def c1082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30040fc00040c00003000cc030c0
noncomputable def c1082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c0f3303cc3e3c0403200f8f3e
noncomputable def c1082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1082tl c1082tr
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1082t⟩
theorem c1082tl_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tl.values = true := by
  decide +kernel
theorem c1082tr_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tr.values = true := by
  decide +kernel
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1082tl c1082tr (by decide +kernel) c1082tl_closed c1082tr_closed
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 8566243487
noncomputable def c1083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x403203f0cfcf3f033c3cf0c3c000003cf0f3f3c
noncomputable def c1083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcf3303fc0ff0cc0f330fbc3e30cccf3
noncomputable def c1083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1083tl c1083tr
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1083t⟩
theorem c1083tl_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tl.values = true := by
  decide +kernel
theorem c1083tr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tr.values = true := by
  decide +kernel
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1083tl c1083tr (by decide +kernel) c1083tl_closed c1083tr_closed
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 16246243487
noncomputable def c1084t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3e03cfc0100000fc0004032
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1084t⟩
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084t.values = true := by
  decide +kernel
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 889451447
noncomputable def c1085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc33e3cf803e00c833230f8cc13c040c1000400000f033c30040cd
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1085t⟩
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  decide +kernel
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 889531227
noncomputable def c1086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3004f0c00070c00003000cc00c0c
noncomputable def c1086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc3e3cf833203040fd00c803e
noncomputable def c1086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1086tl c1086tr
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1086t⟩
theorem c1086tl_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tl.values = true := by
  decide +kernel
theorem c1086tr_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tr.values = true := by
  decide +kernel
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1086tl c1086tr (by decide +kernel) c1086tl_closed c1086tr_closed
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 889531447
noncomputable def c1087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03230fbc010000c3c00040fd
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1087t⟩
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  decide +kernel
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 889539207
noncomputable def c1088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03230f8c3d0000001f0040fd
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1088t⟩
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  decide +kernel
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 2169555207
noncomputable def c1089tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304c013c070c00003000cc00001
noncomputable def c1089tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c0f3303cc3e00c833200f8f3e
noncomputable def c1089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1089tl c1089tr
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1089t⟩
theorem c1089tl_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tl.values = true := by
  decide +kernel
theorem c1089tr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tr.values = true := by
  decide +kernel
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1089tl c1089tr (by decide +kernel) c1089tl_closed c1089tr_closed
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 2182243207
noncomputable def c1090t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00e03ccc0100030000004032
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1090t⟩
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090t.values = true := by
  decide +kernel
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 2185443207
noncomputable def c1091t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00e03ccc0100030000004032
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1091t⟩
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  decide +kernel
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 2188643207
noncomputable def c1092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00e03ccc0100030000004032
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1092t⟩
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092t.values = true := by
  decide +kernel
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 2191843207
noncomputable def c1093t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc300f0c0ccf033fc0cc003200038000100000c0000c0040033
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c1093t⟩
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093t.values = true := by
  decide +kernel
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 2198243207
noncomputable def c1094t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00e03ccc0100030000004032
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1094t⟩
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  decide +kernel
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 2201443207
noncomputable def c1095t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00e03ccc0100030000004032
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1095t⟩
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  decide +kernel
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 2204643207
noncomputable def c1096t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00e03ccc0100030000004032
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1096t⟩
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  decide +kernel
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 2207843207
noncomputable def c1097t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303fc3300ccc3303ccc0e00c800e3004000c000001f007c0e
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1097t⟩
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  decide +kernel
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 2214251207
noncomputable def c1098t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03200f80f30004c010003000300000d
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1098t⟩
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  decide +kernel
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 2214259207
noncomputable def c1099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03200f80f30004c010003000300000d
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1099t⟩
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  decide +kernel
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 2214267207
noncomputable def c1100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03200f80f30004c010003000300000d
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1100t⟩
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100t.values = true := by
  decide +kernel
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 2214275207
noncomputable def c1101t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc300f3c0cc00330c0cff033000c8300100034300000000c00000004003e
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c1101t⟩
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101t.values = true := by
  decide +kernel
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 2214291207
noncomputable def c1102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03200f80f30004c010003000300000d
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1102t⟩
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102t.values = true := by
  decide +kernel
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 2214299207
noncomputable def c1103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03200f80f30004c010003000300000d
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1103t⟩
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103t.values = true := by
  decide +kernel
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part036
