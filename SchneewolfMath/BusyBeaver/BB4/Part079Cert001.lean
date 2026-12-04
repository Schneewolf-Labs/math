import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c136M : Machine 4 := unpackMachine4 2399047467
noncomputable def c136tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x25b56e900ee6015ba400024056e900ee66d5ba40cddc00014a3377015b52800000000400077000050801dcadc32933776d5b528
noncomputable def c136tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x766eadab6e4003800adb9766e002b6e4003ab6adb900000008a040006e092813f5c056d5400776d5b5503f5db56d5400772b74db1
noncomputable def c136tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31945241936) c136tll c136tlr
noncomputable def c136trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3bb2056e178003ee9beba3bb2056ef08eeced5bbc20001ba6ce08000015b81e0000add3724000004538200010494e080006d5b81e
noncomputable def c136trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1faadd1dbdd9b800a76f766eada9dbc003ab7476f000fb825c5c0002b7091f000fb56e1d80002b70483000e0009c5c0772b70667
noncomputable def c136tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1025672329310) c136trl c136trr
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34002611641) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x6d5b02b6add15b82b6a0015b8240010000), (unpackWindows 6 3 5 0x7e9dd9766e03b80038000), c136t⟩
theorem c136tll_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tll.values = true := by
  decide +kernel
theorem c136tlr_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tlr.values = true := by
  decide +kernel
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31945241936) c136tll c136tlr (by decide +kernel) c136tll_closed c136tlr_closed
theorem c136trl_closed : every (GhostNGram.checkLocal c136M c136S 2) c136trl.values = true := by
  decide +kernel
theorem c136trr_closed : every (GhostNGram.checkLocal c136M c136S 2) c136trr.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1025672329310) c136trl c136trr (by decide +kernel) c136trl_closed c136trr_closed
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 2) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34002611641) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 2399047547
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c4f31c3f33fc00c73c0c0f33000003000c30333c
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c333303cf0f0fc80ce33c4ff103c83ce
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 2399047567
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc40f10cc4c31f0c4f31ccf30c0c0f330000030000300031
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0f333c30f303fc0f3c3cccef3383f233cbcf20338333
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 2463047207
noncomputable def c139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f03c80ce0ccc03130c73000003000c300f31
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c139t⟩
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  decide +kernel
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 2527047207
noncomputable def c140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f0fccc0f0ccc0f203380f330c73c000c73000003000c300f31
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c140t⟩
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  decide +kernel
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 1317447327
noncomputable def c141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30c40f203f8c0c00030000030031
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c141t⟩
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  decide +kernel
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 1317495367
noncomputable def c142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe303c00d03c803e303003100030003000c31
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c142t⟩
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  decide +kernel
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 1317575367
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c03030c0303330000030003000f00
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f00f80fe303c03d30c43313cc40f2
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 1317519427
noncomputable def c144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303cc0d03c80fe30f00310003000f000c31
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c144t⟩
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  decide +kernel
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 1317447527
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf33c030f30c00003000cc003c0
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c0fe303cf3100c4c310cc40f2
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 1701447587
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c00f0c3c0cf330000030000c030c0
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0f3c3c0fe30c4f3103c80c3
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 1765447587
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3130f033c3cf30c00003000cc0003c
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0f3c3c0fe0cc4f3103c80c3
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 2341447587
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf003c30f033cc3003c00003000cc033c0
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03ccc0f3c3c0f230c43313cc40fe
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 2344679207
noncomputable def c149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc4f313f0003130c4cc00f033000003000c3033c0
noncomputable def c149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0fc3cc3f3cfcf033cccc0f20c34f0d03f80f3
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c149t⟩
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tl.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tr.values = true := by
  decide +kernel
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 2408679207
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cb0f23334c0df037ccd33c4c31f0c40310003000c0c7cf1
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03f0333ffbffec03fcfe0ffb0fef3c80fe33fb3fe
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 1320783267
noncomputable def c151tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00c4cfccf3f300031f0330c3cc00000c00030333c3cc
noncomputable def c151tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc733f13cfc7f3f130fc7c3f1cc0c403f1c0fc433f1
noncomputable def c151tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c151tlll c151tllr
noncomputable def c151tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03f4303dcc0f400fdcffc4fff133fc7cff10ffc7fff1
noncomputable def c151tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffdccff4f3fdfcff703fdf03f430fd00ff433fd
noncomputable def c151tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c151tlrl c151tlrr
noncomputable def c151tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200689) c151tll c151tlr
noncomputable def c151trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03c800f2c03c8c0f2cfff4fffd33ff7cffd0fff7fffd
noncomputable def c151trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03fbfff2c00f800fe0ffcb3ff2c3fc8cff2f3fc8fff2
noncomputable def c151trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c151trll c151trlr
noncomputable def c151trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffff83ffecfff8fffec3ff8cffef03fb03fe03ffbcffe
noncomputable def c151trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcf0ff3f3fcf3ff3cf3cfcc03c33cfccf3ff3cf
noncomputable def c151trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12303) c151trrl c151trrr
noncomputable def c151tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c151trl c151trr
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200701) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c151t⟩
theorem c151tlll_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tlll.values = true := by
  decide +kernel
theorem c151tllr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tllr.values = true := by
  decide +kernel
theorem c151tll_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c151tlll c151tllr (by decide +kernel) c151tlll_closed c151tllr_closed
theorem c151tlrl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tlrl.values = true := by
  decide +kernel
theorem c151tlrr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tlrr.values = true := by
  decide +kernel
theorem c151tlr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c151tlrl c151tlrr (by decide +kernel) c151tlrl_closed c151tlrr_closed
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200689) c151tll c151tlr (by decide +kernel) c151tll_closed c151tlr_closed
theorem c151trll_closed : every (GhostNGram.checkLocal c151M c151S 2) c151trll.values = true := by
  decide +kernel
theorem c151trlr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151trlr.values = true := by
  decide +kernel
theorem c151trl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c151trll c151trlr (by decide +kernel) c151trll_closed c151trlr_closed
theorem c151trrl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151trrl.values = true := by
  decide +kernel
theorem c151trrr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151trrr.values = true := by
  decide +kernel
theorem c151trr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12303) c151trrl c151trrr (by decide +kernel) c151trrl_closed c151trrr_closed
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c151trl c151trr (by decide +kernel) c151trl_closed c151trr_closed
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 2) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200701) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 1320783287
noncomputable def c152tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7736ed85c72dcdbb6171d09010d85c72dc04361724b7010d85c94240436171d09000042094240001081cb7000042000000000400077000040892dc0001080077010d85c
noncomputable def c152tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x16e5a1b7cb9849686df2e4003a1b7cb95b9600232e61258008cb93b9686df2e40005db7281000e00232e400000022817424dbb617250936ed85c000086dca04ee58008cb9
noncomputable def c152tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2523082446940) c152tlll c152tllr
noncomputable def c152tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x21285db7cc900000436f54ee85db7cc95ba086df32612821b7cc95ba176df3256e80008cc984a00023326125ddb7cb93b9776df2e56e5ddb7cb93ba00023324ee821b7cc9
noncomputable def c152tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a0021b94eea80086e592dcdbb6f55d0936edbd59424dbb6f5400036edbd501dcdbb6f55d09010dbd572dc0436f564b7010dbd594240436f55cb736edbd5
noncomputable def c152tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31944924117) c152tlrl c152tlrr
noncomputable def c152tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1037794489) c152tll c152tlr
noncomputable def c152trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x119a9e0000dbe6a7800000453825bab76ddb9612addb76e50000db94e0a12aa1b76e5002b76ddb94eeaa1b76e584aa0021b9400aa1b76e55baa86ddb94eeaddb76e5
noncomputable def c152trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x24b701195c27424046570807701195c27424dbe6aba50936f9aae72dc046570807736f9aae72dcdbe6ab9d090119aae72dc0466aba4b70119aae94240466aba4b736f9aae
noncomputable def c152trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31944972974) c152trll c152trlr
noncomputable def c152trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xee821b79375ba086de4dd6e80008937000f76ddc5cee8000893784a000224de50936f95c2000e0009c5e4b736f95c201dcdbe5709cb736f95c27424dbe5708003a1b7717
noncomputable def c152trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5b9776ddd9e125ddb77675b9686ddd9e125a1b77673b9776ddd9d6e5800876784960021d9e1285db79373ba176de4dd6e85db79373b960021d9cee5a1b7767
noncomputable def c152trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2278515505463) c152trrl c152trrr
noncomputable def c152tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2545037710786) c152trl c152trr
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1574776637157) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x176dd0dbb6ed021a00200010000), (unpackWindows 13 3 5 0x4a12742509416e81dd092dce5b8077424b5b96772c0038000), c152t⟩
theorem c152tlll_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tlll.values = true := by
  decide +kernel
theorem c152tllr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tllr.values = true := by
  decide +kernel
theorem c152tll_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2523082446940) c152tlll c152tllr (by decide +kernel) c152tlll_closed c152tllr_closed
theorem c152tlrl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tlrl.values = true := by
  decide +kernel
theorem c152tlrr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tlrr.values = true := by
  decide +kernel
theorem c152tlr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31944924117) c152tlrl c152tlrr (by decide +kernel) c152tlrl_closed c152tlrr_closed
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1037794489) c152tll c152tlr (by decide +kernel) c152tll_closed c152tlr_closed
theorem c152trll_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trll.values = true := by
  decide +kernel
theorem c152trlr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trlr.values = true := by
  decide +kernel
theorem c152trl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31944972974) c152trll c152trlr (by decide +kernel) c152trll_closed c152trlr_closed
theorem c152trrl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trrl.values = true := by
  decide +kernel
theorem c152trrr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trrr.values = true := by
  decide +kernel
theorem c152trr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2278515505463) c152trrl c152trrr (by decide +kernel) c152trrl_closed c152trrr_closed
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2545037710786) c152trl c152trr (by decide +kernel) c152trl_closed c152trr_closed
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 2) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1574776637157) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 1320783467
noncomputable def c153tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f10cfc43031cc0c4f03130ff0cffc00000c000303f00031
noncomputable def c153tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fd3c3f400fd303f430fd0c0f7303d03fc43ff1cffc4f03d
noncomputable def c153tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c153tll c153tlr
noncomputable def c153trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf203fc83ffdcfff4fffd3cff40ffd30ff433fdccff4cffd
noncomputable def c153trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3ccffecfff8300fcc3fb33fe003f8c0fe0c3f80ffe
noncomputable def c153tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208958) c153trl c153trr
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c153t⟩
theorem c153tll_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tll.values = true := by
  decide +kernel
theorem c153tlr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tlr.values = true := by
  decide +kernel
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c153tll c153tlr (by decide +kernel) c153tll_closed c153tlr_closed
theorem c153trl_closed : every (GhostNGram.checkLocal c153M c153S 2) c153trl.values = true := by
  decide +kernel
theorem c153trr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153trr.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208958) c153trl c153trr (by decide +kernel) c153trl_closed c153trr_closed
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 2) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 1320783487
noncomputable def c154tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x176dca04077010dbad00000008a05d1936ed8dc9464dbb637000021b728194640436370077010d8dc74640436371d1900004200000000040007700004089464000108007736ed8dc
noncomputable def c154tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8ca376df324000010dbd58ca286df3263288008cc93ba286df324ee8ddb7cc9000f76df2e40038008cb9000e86df2e5d1936edbad94640436eb407736edbad9464dbb6eb4ee88008cc9
noncomputable def c154tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1999576816557) c154tll c154tlr
noncomputable def c154trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdbe6a7807701195c60000db94e0800addb76e500000114e080000119a9e3b9776ddb96325a1b76e5002a86ddb9400a80086e53b960021b9632580086e53b9686ddb96325ddb76e5
noncomputable def c154trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xee8ddb79378ca376de4dcee8a1b79373ba200224de32880089378ca286de4dc0038002717000e86ddc5dd1936f95c69464046571807736f95c69464dbe5718003ddb7717
noncomputable def c154tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1999576864198) c154trl c154trr
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57596885) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x176dd0dbb6ed021a00200010000), (unpackWindows 7 3 5 0x128c9d1946513ba203b80038000), c154t⟩
theorem c154tll_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tll.values = true := by
  decide +kernel
theorem c154tlr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tlr.values = true := by
  decide +kernel
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1999576816557) c154tll c154tlr (by decide +kernel) c154tll_closed c154tlr_closed
theorem c154trl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trl.values = true := by
  decide +kernel
theorem c154trr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154trr.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1999576864198) c154trl c154trr (by decide +kernel) c154trl_closed c154trr_closed
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 2) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57596885) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 1320799327
noncomputable def c155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0f203f8c0f00c4c3100030000030c3d
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c155t⟩
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  decide +kernel
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 1320799527
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3100f033c00c40c00003000cc030c0
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0f3c3c0f23cc4c3d3cf40fe
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 1707847327
noncomputable def c157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c403130c4c0c00030000033c0c
noncomputable def c157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fcfef00c0fe03c8c3ef0f8cfe
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c157t⟩
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tl.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tr.values = true := by
  decide +kernel
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 1707847387
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf230c7c31f0cbc0c00030003030031
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303fcfef0f80fe33fbc03
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 1707847587
noncomputable def c159tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf303c30f3c3ccc030c000030000c0003c
noncomputable def c159tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f323cc7f31f0c8c313cf3f3c00c7c31
noncomputable def c159tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c159tll c159tlr
noncomputable def c159trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0ccfef3fbc033cfbf3ef3c8c3ef0f80fe
noncomputable def c159trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffc3c0cf333fc0f330fcc3303cf0f
noncomputable def c159tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c159trl c159trr
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c159t⟩
theorem c159tll_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tll.values = true := by
  decide +kernel
theorem c159tlr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tlr.values = true := by
  decide +kernel
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c159tll c159tlr (by decide +kernel) c159tll_closed c159tlr_closed
theorem c159trl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159trl.values = true := by
  decide +kernel
theorem c159trr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159trr.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c159trl c159trr (by decide +kernel) c159trl_closed c159trr_closed
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 2347847327
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0c830310f0c4ffcc3f330f3cc000c43f0c03030330c30c00000030000cc0033c00f0cc
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03ffff30c03ffcf3ffccff0f3fcfcffc33003fbf0330c0f8f3323fcc800f20f0fbf333
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 2) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 2347847387
noncomputable def c161tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc330cccc03330c03330c00f03300000300003033c0
noncomputable def c161tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c32fcc83313cc7f3100c4c31cf30fccff33c31
noncomputable def c161tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c161tll c161tlr
noncomputable def c161trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cc0fe33fbcfef0f8f3ef3cbff230fbf3e
noncomputable def c161trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3c30f3c3ff0fffccc0f3ccff33f3cfc0f
noncomputable def c161tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c161trl c161trr
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c161t⟩
theorem c161tll_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tll.values = true := by
  decide +kernel
theorem c161tlr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tlr.values = true := by
  decide +kernel
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c161tll c161tlr (by decide +kernel) c161tll_closed c161tlr_closed
theorem c161trl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161trl.values = true := by
  decide +kernel
theorem c161trr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161trr.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c161trl c161trr (by decide +kernel) c161trl_closed c161trr_closed
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 2347847587
noncomputable def c162tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f3cfcccf00fcc3f03c0cf033000003000c30303c
noncomputable def c162tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c32fcc83313cc7f3100c4c31cff0ffcfff3c31
noncomputable def c162tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c162tll c162tlr
noncomputable def c162trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccccf333fbcfef0ccf3efcf8c3ef3cbff2f0f80fe
noncomputable def c162trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0ff33c3cf303fc0f0fccff3ffccf0f
noncomputable def c162tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c162trl c162trr
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c162t⟩
theorem c162tll_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tll.values = true := by
  decide +kernel
theorem c162tlr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tlr.values = true := by
  decide +kernel
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c162tll c162tlr (by decide +kernel) c162tll_closed c162tlr_closed
theorem c162trl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162trl.values = true := by
  decide +kernel
theorem c162trr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162trr.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c162trl c162trr (by decide +kernel) c162trl_closed c162trr_closed
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 2411903207
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0c8f3cd3ff34f0cd0cc343f0d3f3343c31000c4303130c00000030000cc0033c000c0d
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03ffff30c03ffcf3ffccff0f3fcfcffc33003fbf0330c0f8f3323fcc800f20f0fbf333
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 2) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 2411911207
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3cbccdf0c80f230c7c31000300000c4ccd
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fcfef0ccc0ffcf80fef0f833e3cf8cfe
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 2411919207
noncomputable def c165tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f031000c430313c0c4c0c000000c000f0003c0c0
noncomputable def c165tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f2fc0c800f23c3cbf0cd3ccc7f3313c334f032
noncomputable def c165tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c165tll c165tlr
noncomputable def c165trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fe003f830fe3c3f8f33e3c0fbf03e0ccfbf33e
noncomputable def c165trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30ffc03c330f3cc3ff0330f3f8fcfeff3f8300f
noncomputable def c165tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3326) c165trl c165trr
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c165t⟩
theorem c165tll_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tll.values = true := by
  decide +kernel
theorem c165tlr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tlr.values = true := by
  decide +kernel
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c165tll c165tlr (by decide +kernel) c165tll_closed c165tlr_closed
theorem c165trl_closed : every (GhostNGram.checkLocal c165M c165S 2) c165trl.values = true := by
  decide +kernel
theorem c165trr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165trr.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3326) c165trl c165trr (by decide +kernel) c165trl_closed c165trr_closed
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 2) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 2411991207
noncomputable def c166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf233f7cfdf0c8c31000300000c7c31
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f3ffbffef0cfcfef0f80fe33f83fe
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c166t⟩
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tl.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 1333447207
noncomputable def c167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f03c83313cc40fe00c43c0cf033000003000c300c31
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c167t⟩
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  decide +kernel
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 1336647227
noncomputable def c168tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7360045e931d470117a4c851c045e9300780117a4c851c0001081cd80000420000000004000780000408751c00010820d80000420
noncomputable def c168tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3c288bcdd70f0a000875c6c280021d728ea22f375c736179de9320d85e77a4c751d79de9321475e77a4c01e179de9328ea000875c
noncomputable def c168tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2257006459468) c168tlll c168tllr
noncomputable def c168tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa3a88bcd6e68ea00085b93c2800216e5b0a00085b900000008a0400022f3281a3a93bcdd70f0a4ef375c6c293bcdd700004ef3281
noncomputable def c168tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3a2f3bc1a39a0022f04f068008bc16c1a0022f05b0a4ef35b96c288bcd6e68ea4ef35b93c293bcd6e40038008bc1
noncomputable def c168tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1033513153977) c168tlrl c168tlrr
noncomputable def c168tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1858146875228) c168tll c168tlr
noncomputable def c168trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x179de678000004538200017994e08000011799ea39b3bcef04f06cef3bc13c1a8bcef05b06a2f3bc1000f3bcef05b06cef3bc1
noncomputable def c168trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x751c042db480785e779b6736179de6da0d85e779b68360045e6d9d475e779b6851c045e6d807801179b67360045e6da1475e779b6
noncomputable def c168trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2011924887990) c168trll c168trlr
noncomputable def c168trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe8bce05dcd85e6b6d2836179adb480038002817751d79adb4a1475e6b6d201e0042db49cd8010b6d28360042db480785e6b6d2
noncomputable def c168trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b06cef382f6c1a8bce0be8e6cef382f3c1b3bce0be8e6a2f382fa39a00220bcf06800882f6c1a00220bcf06a2f382f
noncomputable def c168trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1022310423) c168trrl c168trrr
noncomputable def c168tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2286802745042) c168trl c168trr
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2810690091969) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x179dc08bcef345e600200010000), (unpackWindows 13 3 5 0x36143c2947520d839b001e10a39d47360d3c1b47340038000), c168t⟩
theorem c168tlll_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tlll.values = true := by
  decide +kernel
theorem c168tllr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tllr.values = true := by
  decide +kernel
theorem c168tll_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2257006459468) c168tlll c168tllr (by decide +kernel) c168tlll_closed c168tllr_closed
theorem c168tlrl_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tlrl.values = true := by
  decide +kernel
theorem c168tlrr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tlrr.values = true := by
  decide +kernel
theorem c168tlr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1033513153977) c168tlrl c168tlrr (by decide +kernel) c168tlrl_closed c168tlrr_closed
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1858146875228) c168tll c168tlr (by decide +kernel) c168tll_closed c168tlr_closed
theorem c168trll_closed : every (GhostNGram.checkLocal c168M c168S 2) c168trll.values = true := by
  decide +kernel
theorem c168trlr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168trlr.values = true := by
  decide +kernel
theorem c168trl_closed : every (GhostNGram.checkLocal c168M c168S 2) c168trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2011924887990) c168trll c168trlr (by decide +kernel) c168trll_closed c168trlr_closed
theorem c168trrl_closed : every (GhostNGram.checkLocal c168M c168S 2) c168trrl.values = true := by
  decide +kernel
theorem c168trrr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168trrr.values = true := by
  decide +kernel
theorem c168trr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1022310423) c168trrl c168trrr (by decide +kernel) c168trrl_closed c168trrr_closed
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2286802745042) c168trl c168trr (by decide +kernel) c168trl_closed c168trr_closed
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 2) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2810690091969) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 1400647267
noncomputable def c169tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b75281ef640166d50079015bb5400000008a07bd90002b4400000000402cd4000010001e40001420fd9000ab44
noncomputable def c169tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3b2b000068aef642cd5f6400000453820001ba94e0807901517d9000e002b724fd900517d9ef640145f64fd90b357d9
noncomputable def c169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2570135284897) c169tll c169tlr
noncomputable def c169trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3bdee6afeca000ea8bfb2807ee6afeca3f7b9abfb28fde8a2fecaecac0001aabb2b0059ab601fa28bfb2bbde8a2feca
noncomputable def c169trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3bde8b3593fef7a01464fc07e815193f3f7a2cd64fc003ab759173cac002a3ba5668000403000e000a45cfde805193f
noncomputable def c169tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4065991862502) c169trl c169trr
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1424030) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x15b00b2add459a815100a200280010000), (unpackWindows 10 3 5 0x3bde9fbd01fbd95bbd91fb201e52b340038000), c169t⟩
theorem c169tll_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tll.values = true := by
  decide +kernel
theorem c169tlr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tlr.values = true := by
  decide +kernel
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2570135284897) c169tll c169tlr (by decide +kernel) c169tll_closed c169tlr_closed
theorem c169trl_closed : every (GhostNGram.checkLocal c169M c169S 2) c169trl.values = true := by
  decide +kernel
theorem c169trr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169trr.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4065991862502) c169trl c169trr (by decide +kernel) c169trl_closed c169trr_closed
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 2) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1424030) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 1528647267
noncomputable def c170tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2cd4000038200000114e08003800acc901e40545f65074000038201e40566d5000000022810000000040007900005083ee4002ad100002b35281
noncomputable def c170tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1f605464fe5668000403000e000a45c003ab359173cac002a398e83800040300000566a7b72b00006aa000ea8bf729a838000403
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107631490) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xacab3502a200280010000), (unpackWindows 11 3 5 0x3ef72b1f7201e52b36cd420e86a0e741c0038000), c170t⟩
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tl.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tr.values = true := by
  decide +kernel
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 2) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107631490) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 1592647267
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x19a94e08003800acc901e40545f64000004538201e40566d5000000022810000000040007900005083ee4002ad100002b35281
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1f605464fe5668000403000e000a45c003ab359174210000100da840000403dcac0001aa8003aa2fdca3cac002a39acd40000403
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1415838) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xacab3502a200280010000), (unpackWindows 10 3 5 0x7dee563ee403ca566d9a86a1084200038000), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 2) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1415838) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 1720647267
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7901517e100000114e080002bb7281962800229b00000002281000e002bb24079015dc5ca52800229b3f2c0008a340000000040007900005083fe4002b11314a0008a6c
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3abb791701fe05464ff14d8000403961a000100e94d8000403000e000a45ff2c00006aa000ea8bff2b14a0000da200000576e7a94a0000da296280003688f2c000a8f6
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 124670850) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xaeabb702a200280010000), (unpackWindows 9 3 5 0xfffcb12c5314a52943fe403c80038000), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 2) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 124670850) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 1848647267
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3b2b0000ca20001ba94e08000015ba9eef640455f6407901517d93f640455f6400000453820000add4a04079015bb5400000008a04fd9000ab44000000004000790000508ef640022d50003800adc9
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3f7a04564ffbde811593f000eadd645e56c8000403000e000a45c07e815193f3cac002a3bbbdea2afecaecac0022b9807ea2afecaecac0022ad8003aa2feca3f7a8abfb2a5668000403
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4065991853738) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x2b6add408a8151001400200010000), (unpackWindows 9 3 5 0x77bd3f7a03f7b2b77b23f6403c80038000), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 2) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4065991853738) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 2168647267
noncomputable def c174tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2cd4800038200000114e08003800acc901e40545f65274800038201e40566d5000000022810000000040007900005083ee4002ad100002b35281
noncomputable def c174tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1f605464fe5668000483000e000a45c003ab359173cac002a398e93800048300000566a7b72b00006aa000ea8bf729a938000483
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107631490) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xacab3502a200280010000), (unpackWindows 11 3 5 0x3ef72b1f7201e52b36cd4a4e96a4e749c0038000), c174t⟩
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tl.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tr.values = true := by
  decide +kernel
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 2) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107631490) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 2232647267
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x19a94e08003800acc901e40545f64000004538201e40566d5000000022810000000040007900005083ee4002ad100002b35281
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1f605464fe5668000483000e000a45c003ab359174a52000120da948000483dcac0001aa8003aa2fdca3cac002a39acd48000483
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1415838) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xacab3502a200280010000), (unpackWindows 10 3 5 0x7dee563ee403ca566d9a96a5294a40038000), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 2) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1415838) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 2360647267
noncomputable def c176tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x4546800001c0a151a00074f590075002933da4000700029f510000000021404000029f6450145468001d3d6401d400a7da6485468000958d0785400029a4c85468000958700000000002000075000002821151a0002561c45468000958d1445400001a74
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x215110007543f00784029350fd15110007543f0001c0002505d46870000090351a340000240c000729f654171e150074f45a800072933e15251150074f45a9469600001d2600001f6451c08000000a7d91e85468000034a8751a0002937e
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2180866) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x29f00074a7d900a4c000a000080000), (unpackWindows 10 3 6 0x786151a4546878545115001d48544515110001c0000), c176t⟩
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tl.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 2) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2180866) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 2488647267
noncomputable def c177tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3800adc9ef640002d9000000022810000add4a07bd90009b540000000040007900005083f64002ad10079015bb54
noncomputable def c177tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15ba9e00000114e080006ea5382ecac0026a7bbd900197d93f6404d5f67bd901357d93f640065f67b2b0000382
noncomputable def c177tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32482072537) c177tll c177tlr
noncomputable def c177trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3bde832fecaef7a9abfb2807e832feca3f7a0cbfb2807ea6afecaecac0001aabb2b0009ab6000ea8bfb28fdea6afeca
noncomputable def c177trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3bde801993f3f7a04d64ffbde813593f3f7a00664fc003ab75917958e000120e5668000483000e000a45c07e815193f
noncomputable def c177tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1042334918894) c177trl c177trr
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4065991855270) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x15b0032add409a8151001400240010000), (unpackWindows 9 3 5 0x77bd3f7a03f7b2b77b23f6403c80038000), c177t⟩
theorem c177tll_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tll.values = true := by
  decide +kernel
theorem c177tlr_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tlr.values = true := by
  decide +kernel
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32482072537) c177tll c177tlr (by decide +kernel) c177tll_closed c177tlr_closed
theorem c177trl_closed : every (GhostNGram.checkLocal c177M c177S 2) c177trl.values = true := by
  decide +kernel
theorem c177trr_closed : every (GhostNGram.checkLocal c177M c177S 2) c177trr.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1042334918894) c177trl c177trr (by decide +kernel) c177trl_closed c177trr_closed
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 2) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4065991855270) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 2552647267
noncomputable def c178tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x356d000038200000114e0807901517e10000aed4a04003800aec9c5b40000e08ff9000ac4401e4057715258b0000d24000000004000790000508b6ac00034900000002281
noncomputable def c178tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xfcb00026cdc07f815193f000eaed645f16d0009b1fd5b40026c7eda38000483961a000120c003aa2ffca00000576a7bf2c00006aa3cb0002a3d80038002917
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 124408706) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xaeabb502a200280010000), (unpackWindows 10 3 5 0x7feadac5b5f962dab4b163fe403c80038000), c178t⟩
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tl.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tr.values = true := by
  decide +kernel
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 2) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 124408706) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 1336647287
noncomputable def c179tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1d937ce0f18b6011383c6418044e0f1906000042000000000400076000040862d80001080076011383c
noncomputable def c179tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x831600226c4ec580089b15b1600226c40003e6f281641937ce0f00000002281000089bca0400380089b1
noncomputable def c179tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1698204432444) c179tlll c179tllr
noncomputable def c179tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5b2089be6c60c5a26f9b13b2089be6c4ec5a26f9b15b2000226c60c800089b1000e89be6c56c5a26f9b1
noncomputable def c179tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x114e096c83e6f9b18320f9be6c60c5be6f9b1000ef9be6c4ec5be6f9b15b16f9be6c4ec83e6f9b1
noncomputable def c179tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2252746455473) c179tlrl c179tlrr
noncomputable def c179tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015759800753) c179tll c179tlr
noncomputable def c179trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x641937cdeb80764df37ae62d937cdeb98b601137ae0000044de780004df379e01d8044deb990601137ae
noncomputable def c179trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xef9bd85c0038002617000e89bd85d8b64df35c262d8044d70990601135c201d937cd7099064df35c2
noncomputable def c179trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31676511682) c179trll c179trlr
noncomputable def c179trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x831689bd93cec5a26f64f5b1689bd93d6c8000864f5b16002193e0c5800864f3b20002193e0c8000864f
noncomputable def c179trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8320f9bd93cec83e6f64f5b20f9bd93d6c5be6f64f5b2089bd93e0c8226f64f3b16f9bd93e0c5be6f64f
noncomputable def c179trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015795873359) c179trrl c179trrr
noncomputable def c179tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015088711247) c179trl c179trr
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81679234) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x137cc089be6f44de00200010000), (unpackWindows 11 3 5 0x106416c81d906418c5b0076418b5b16762c0038000), c179t⟩
theorem c179tlll_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tlll.values = true := by
  decide +kernel
theorem c179tllr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tllr.values = true := by
  decide +kernel
theorem c179tll_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1698204432444) c179tlll c179tllr (by decide +kernel) c179tlll_closed c179tllr_closed
theorem c179tlrl_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tlrl.values = true := by
  decide +kernel
theorem c179tlrr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tlrr.values = true := by
  decide +kernel
theorem c179tlr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2252746455473) c179tlrl c179tlrr (by decide +kernel) c179tlrl_closed c179tlrr_closed
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015759800753) c179tll c179tlr (by decide +kernel) c179tll_closed c179tlr_closed
theorem c179trll_closed : every (GhostNGram.checkLocal c179M c179S 2) c179trll.values = true := by
  decide +kernel
theorem c179trlr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179trlr.values = true := by
  decide +kernel
theorem c179trl_closed : every (GhostNGram.checkLocal c179M c179S 2) c179trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31676511682) c179trll c179trlr (by decide +kernel) c179trll_closed c179trlr_closed
theorem c179trrl_closed : every (GhostNGram.checkLocal c179M c179S 2) c179trrl.values = true := by
  decide +kernel
theorem c179trrr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179trrr.values = true := by
  decide +kernel
theorem c179trr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015795873359) c179trrl c179trrr (by decide +kernel) c179trrl_closed c179trrr_closed
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015088711247) c179trl c179trr (by decide +kernel) c179trl_closed c179trr_closed
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 2) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81679234) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 1336647347
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc730cc3333ccc3033c00003000cc0300c
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333c3f23cc43f103c80fe
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 1720647367
noncomputable def c181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf130c4f31cf30f0cc33003130333c0c0333000003000c30330c
noncomputable def c181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf303fcc3ff0cf0ff00c03e03f80f230c8f320fcbf03
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c181t⟩
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tl.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tr.values = true := by
  decide +kernel
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 1912647367
noncomputable def c182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf310fc4031c3333cc30c73c0c0333000003000c30330c
noncomputable def c182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfff0cc0f3c3fc03fc0c3f23cc80f203fbcc3
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c182t⟩
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tl.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tr.values = true := by
  decide +kernel
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 2360647367
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf130c4f313f30ccccf30031cc333c0c0333000003000c3030cc
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf303fcf3ffccf0ff0cc33e03f80f230c8f320fcbf33
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 2552647367
noncomputable def c184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3200c4c310fc70cc0003000c0333cc
noncomputable def c184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfffccc0f333fc3303c83f203fbcf3
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c184t⟩
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  decide +kernel
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 1400647387
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130c730cc3333ccc3033c00003000cc0300c
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccf03f8c030fc40f20fc8f03
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 1528647387
noncomputable def c186tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303133f3000310c0c4c0cc00000c00030030c3cc
noncomputable def c186tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f2300c800f2303c83ff10cfc733f103fc73ff1
noncomputable def c186tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c186tll c186tlr
noncomputable def c186trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333030c00f30030cc0c0ffe33fc800fe303f8cffe
noncomputable def c186trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3f33cf0ff3f30cfcfc0c300fcc03c33cf
noncomputable def c186tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16131) c186trl c186trr
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c186t⟩
theorem c186tll_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tll.values = true := by
  decide +kernel
theorem c186tlr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tlr.values = true := by
  decide +kernel
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c186tll c186tlr (by decide +kernel) c186tll_closed c186tlr_closed
theorem c186trl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trl.values = true := by
  decide +kernel
theorem c186trr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trr.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16131) c186trl c186trr (by decide +kernel) c186trl_closed c186trr_closed
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 2) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079
