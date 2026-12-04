import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c1134M : Machine 4 := unpackMachine4 24449236477
noncomputable def c1134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffc3f0f0cc3f03fc3fd03f4cfd30c4030f0c0c0c03c7002
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1134t⟩
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  decide +kernel
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 24705236477
noncomputable def c1135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4cfd3c30c313cc7cf0ffc033000c3c30fcc0c0c
noncomputable def c1135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3c3f0ff0c2c00b302cf0bf3f
noncomputable def c1135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1135tl c1135tr
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1135t⟩
theorem c1135tl_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tl.values = true := by
  decide +kernel
theorem c1135tr_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tr.values = true := by
  decide +kernel
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1135tl c1135tr (by decide +kernel) c1135tl_closed c1135tr_closed
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 24833236477
noncomputable def c1136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff40fd33f4f3100c4c3103c4c0cf3c3ff03cc003030c3c30fcc0f0c
noncomputable def c1136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcfff0fc3c330ff0c20c0b302cf08f3f
noncomputable def c1136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1136tl c1136tr
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1136t⟩
theorem c1136tl_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tl.values = true := by
  decide +kernel
theorem c1136tr_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tr.values = true := by
  decide +kernel
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1136tl c1136tr (by decide +kernel) c1136tl_closed c1136tr_closed
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 25089236477
noncomputable def c1137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcff3ff40f133f4c0c00c3c3030c7002
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1137t⟩
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137t.values = true := by
  decide +kernel
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 25473236477
noncomputable def c1138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c310cc4ff000c3c3033c0c0c
noncomputable def c1138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f30ff70020f0bc3f
noncomputable def c1138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1138tl c1138tr
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1138t⟩
theorem c1138tl_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tl.values = true := by
  decide +kernel
theorem c1138tr_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tr.values = true := by
  decide +kernel
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1138tl c1138tr (by decide +kernel) c1138tl_closed c1138tr_closed
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 1294052477
noncomputable def c1139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccfdc0080ce0f30c3100c3c3030300f1
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1139t⟩
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139t.values = true := by
  decide +kernel
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 2574052477
noncomputable def c1140tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f33c3f00c03003cc00fc303f0000c030303c0c0c3f0
noncomputable def c1140tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1000c43031cc0c4f3ccf0f3033ccccf33f3cc
noncomputable def c1140tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c1140tll c1140tlr
noncomputable def c1140trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfdcffc4fff1fffc7cff103fc70ff133fc43ff1
noncomputable def c1140trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000f3033bc0ce0003c00ce0c3f730fd3000b00ce
noncomputable def c1140tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c1140trl c1140trr
noncomputable def c1140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1140tl c1140tr
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1140t⟩
theorem c1140tll_closed : every (GhostNGram.checkLocal c1140M c1140S 2) c1140tll.values = true := by
  decide +kernel
theorem c1140tlr_closed : every (GhostNGram.checkLocal c1140M c1140S 2) c1140tlr.values = true := by
  decide +kernel
theorem c1140tl_closed : every (GhostNGram.checkLocal c1140M c1140S 2) c1140tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c1140tll c1140tlr (by decide +kernel) c1140tll_closed c1140tlr_closed
theorem c1140trl_closed : every (GhostNGram.checkLocal c1140M c1140S 2) c1140trl.values = true := by
  decide +kernel
theorem c1140trr_closed : every (GhostNGram.checkLocal c1140M c1140S 2) c1140trr.values = true := by
  decide +kernel
theorem c1140tr_closed : every (GhostNGram.checkLocal c1140M c1140S 2) c1140tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c1140trl c1140trr (by decide +kernel) c1140trl_closed c1140trr_closed
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 2) c1140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1140tl c1140tr (by decide +kernel) c1140tl_closed c1140tr_closed
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 3854052477
noncomputable def c1141tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f33c3f00c03003cc00fc303f0000c030303c0c0c3f0
noncomputable def c1141tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c700310c0c730313cf33f3ccf0f3033ccccf300031
noncomputable def c1141tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c1141tll c1141tlr
noncomputable def c1141trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03f4fff1fffc400fdf3fc43ff103fc70ff133fc73ff1
noncomputable def c1141trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000f3033bc0ce0003c00cecc3f400023000b00ce
noncomputable def c1141tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1141trl c1141trr
noncomputable def c1141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1141tl c1141tr
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1141t⟩
theorem c1141tll_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141tll.values = true := by
  decide +kernel
theorem c1141tlr_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141tlr.values = true := by
  decide +kernel
theorem c1141tl_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c1141tll c1141tlr (by decide +kernel) c1141tll_closed c1141tlr_closed
theorem c1141trl_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141trl.values = true := by
  decide +kernel
theorem c1141trr_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141trr.values = true := by
  decide +kernel
theorem c1141tr_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1141trl c1141trr (by decide +kernel) c1141trl_closed c1141trr_closed
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1141tl c1141tr (by decide +kernel) c1141tl_closed c1141tr_closed
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 7694052477
noncomputable def c1142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccfdc0080ce0f30c3100c3c3030300f1
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1142t⟩
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  decide +kernel
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 8974052477
noncomputable def c1143tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff000fc033f0ccfc0f030000c03030cc0c330f0
noncomputable def c1143tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc331000c4c0310c0c433cccffc0300c00f303fcc
noncomputable def c1143tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c1143tll c1143tlr
noncomputable def c1143trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00230ff40ffd33ff4c0fd003c40ff1003f430fd
noncomputable def c1143trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f3f00cfc0f3c000f30338c3ce33f3b000f
noncomputable def c1143tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c1143trl c1143trr
noncomputable def c1143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c1143tl c1143tr
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1143t⟩
theorem c1143tll_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tll.values = true := by
  decide +kernel
theorem c1143tlr_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tlr.values = true := by
  decide +kernel
theorem c1143tl_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c1143tll c1143tlr (by decide +kernel) c1143tll_closed c1143tlr_closed
theorem c1143trl_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143trl.values = true := by
  decide +kernel
theorem c1143trr_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143trr.values = true := by
  decide +kernel
theorem c1143tr_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c1143trl c1143trr (by decide +kernel) c1143trl_closed c1143trr_closed
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c1143tl c1143tr (by decide +kernel) c1143tl_closed c1143tr_closed
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 10254052477
noncomputable def c1144tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303100f3033cc000c403f0000c030303c0c0300c
noncomputable def c1144tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000f00338c0ce0003c000203fc400fd0c3f4c002
noncomputable def c1144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1144tl c1144tr
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1144t⟩
theorem c1144tl_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144tl.values = true := by
  decide +kernel
theorem c1144tr_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144tr.values = true := by
  decide +kernel
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1144tl c1144tr (by decide +kernel) c1144tl_closed c1144tr_closed
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 14094052477
noncomputable def c1145tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc30fc3c3f00c03003f0000c030303c0c303f0
noncomputable def c1145tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1fcf303031cc0c733cc30f33c3cc0cf30f3cc
noncomputable def c1145tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197580) c1145tll c1145tlr
noncomputable def c1145trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfdcffc4fff1fffc7cff103fc70ff133fc43ff1
noncomputable def c1145trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003f3033bc0ce000fc00ce0c3f730fd3000b00ce
noncomputable def c1145tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c1145trl c1145trr
noncomputable def c1145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1145tl c1145tr
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1145t⟩
theorem c1145tll_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tll.values = true := by
  decide +kernel
theorem c1145tlr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tlr.values = true := by
  decide +kernel
theorem c1145tl_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197580) c1145tll c1145tlr (by decide +kernel) c1145tll_closed c1145tlr_closed
theorem c1145trl_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145trl.values = true := by
  decide +kernel
theorem c1145trr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145trr.values = true := by
  decide +kernel
theorem c1145tr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c1145trl c1145trr (by decide +kernel) c1145trl_closed c1145trr_closed
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1145tl c1145tr (by decide +kernel) c1145tl_closed c1145tr_closed
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 15374052477
noncomputable def c1146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccfdc0080ce0f30c3100c3c3030300f1
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1146t⟩
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146t.values = true := by
  decide +kernel
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 21774052477
noncomputable def c1147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccfdc0080ce0f30c3100c3c3030300f1
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1147t⟩
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147t.values = true := by
  decide +kernel
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 23054052477
noncomputable def c1148tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300c00f300ff00ffc0fff03c3c033f0000c0f0300c3c0f3f0
noncomputable def c1148tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fd00ff43f31003c40ff100cc4333103f303fcc0c0c40f31
noncomputable def c1148tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c1148tll c1148tlr
noncomputable def c1148trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xce30338c3c203f08cfc200308c0c203ff43ffd3000803c2
noncomputable def c1148trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfffc3fff00ff00fff03ff000ff003f30f380fce33f3800ff
noncomputable def c1148tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c1148trl c1148trr
noncomputable def c1148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1148tl c1148tr
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1148t⟩
theorem c1148tll_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148tll.values = true := by
  decide +kernel
theorem c1148tlr_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148tlr.values = true := by
  decide +kernel
theorem c1148tl_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c1148tll c1148tlr (by decide +kernel) c1148tll_closed c1148tlr_closed
theorem c1148trl_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148trl.values = true := by
  decide +kernel
theorem c1148trr_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148trr.values = true := by
  decide +kernel
theorem c1148tr_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c1148trl c1148trr (by decide +kernel) c1148trl_closed c1148trr_closed
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1148tl c1148tr (by decide +kernel) c1148tl_closed c1148tr_closed
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 542052477
noncomputable def c1149tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0cf3c03f0ffc0f3000c0c30f0c3f30
noncomputable def c1149tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4f3103c403133303cc3f30c31
noncomputable def c1149tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c1149tll c1149tlr
noncomputable def c1149trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ec30b3c2003b00233f4ffd000b302
noncomputable def c1149trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0cc030c0f3ce033b0ce0f38003
noncomputable def c1149tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c1149trl c1149trr
noncomputable def c1149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1149tl c1149tr
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1149t⟩
theorem c1149tll_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tll.values = true := by
  decide +kernel
theorem c1149tlr_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tlr.values = true := by
  decide +kernel
theorem c1149tl_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c1149tll c1149tlr (by decide +kernel) c1149tll_closed c1149tlr_closed
theorem c1149trl_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149trl.values = true := by
  decide +kernel
theorem c1149trr_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149trr.values = true := by
  decide +kernel
theorem c1149tr_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c1149trl c1149trr (by decide +kernel) c1149trl_closed c1149trr_closed
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1149tl c1149tr (by decide +kernel) c1149tl_closed c1149tr_closed
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 606052477
noncomputable def c1150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc4f0c0f30c31f3c3ff000c3c30fcc0c0c
noncomputable def c1150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c0ce0f38003cc0b0c233f4ffdc00b3c2
noncomputable def c1150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1150tl c1150tr
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1150t⟩
theorem c1150tl_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150tl.values = true := by
  decide +kernel
theorem c1150tr_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150tr.values = true := by
  decide +kernel
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1150tl c1150tr (by decide +kernel) c1150tl_closed c1150tr_closed
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 1182052477
noncomputable def c1151tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc0cf000c3c30fcc3cf0
noncomputable def c1151tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c43313cc4fcc3c30ccc0f30c31
noncomputable def c1151tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c1151tll c1151tlr
noncomputable def c1151trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf080c2c30b00233f43fd3ff7302
noncomputable def c1151trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccc330ccc3cecc380cec33b3ce
noncomputable def c1151tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1151trl c1151trr
noncomputable def c1151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1151tl c1151tr
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1151t⟩
theorem c1151tll_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tll.values = true := by
  decide +kernel
theorem c1151tlr_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tlr.values = true := by
  decide +kernel
theorem c1151tl_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c1151tll c1151tlr (by decide +kernel) c1151tll_closed c1151tlr_closed
theorem c1151trl_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151trl.values = true := by
  decide +kernel
theorem c1151trr_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151trr.values = true := by
  decide +kernel
theorem c1151tr_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1151trl c1151trr (by decide +kernel) c1151trl_closed c1151trr_closed
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1151tl c1151tr (by decide +kernel) c1151tl_closed c1151tr_closed
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 1246052477
noncomputable def c1152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3103c4f0c0f30c31f3c3ff000c3c30fcc0c0c
noncomputable def c1152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3ce0ccc0f3c30b3c23ff7002cc080ce
noncomputable def c1152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1152tl c1152tr
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1152t⟩
theorem c1152tl_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tl.values = true := by
  decide +kernel
theorem c1152tr_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tr.values = true := by
  decide +kernel
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1152tl c1152tr (by decide +kernel) c1152tl_closed c1152tr_closed
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 1326052477
noncomputable def c1153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c73cc3f33fcc3033c0c00c3030f0c03cc
noncomputable def c1153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303f00203fb0fef3c4cfd03c70f133c7cfd
noncomputable def c1153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1153tl c1153tr
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1153t⟩
theorem c1153tl_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tl.values = true := by
  decide +kernel
theorem c1153tr_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tr.values = true := by
  decide +kernel
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1153tl c1153tr (by decide +kernel) c1153tl_closed c1153tr_closed
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 2606052477
noncomputable def c1154tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc333f03cfc3f3f00c3c330f0000c330303c0c033f0
noncomputable def c1154tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f30300c00f3303cccffc0fff033fc3cff00ffc3fff0
noncomputable def c1154tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200688) c1154tlll c1154tllr
noncomputable def c1154tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff30cfccf3f303fccfcf300fcc0cf3333cc3cf330fcc
noncomputable def c1154tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff1c03c40ff1c3fc73031fff30c0310c0c400f1
noncomputable def c1154tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65484) c1154tlrl c1154tlrr
noncomputable def c1154tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246732) c1154tll c1154tlr
noncomputable def c1154trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff7c0fd0c3f730fdfffc4c03d0ffc73ff13ffc4c0fd
noncomputable def c1154trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffff43ffdcfff4fffdc3ff4cffd30ff7c3fd03ff7cffd
noncomputable def c1154trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197629) c1154trll c1154trlr
noncomputable def c1154trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3ff8c3fef0ff80ffef03f803fe003fb00fe303fb03fe
noncomputable def c1154trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcf0cf3f33cf0ff3c30cff3ff8300fcc03f30cf
noncomputable def c1154trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c1154trrl c1154trrr
noncomputable def c1154tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c1154trl c1154trr
noncomputable def c1154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c1154tl c1154tr
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1154t⟩
theorem c1154tlll_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154tlll.values = true := by
  decide +kernel
theorem c1154tllr_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154tllr.values = true := by
  decide +kernel
theorem c1154tll_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200688) c1154tlll c1154tllr (by decide +kernel) c1154tlll_closed c1154tllr_closed
theorem c1154tlrl_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154tlrl.values = true := by
  decide +kernel
theorem c1154tlrr_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154tlrr.values = true := by
  decide +kernel
theorem c1154tlr_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65484) c1154tlrl c1154tlrr (by decide +kernel) c1154tlrl_closed c1154tlrr_closed
theorem c1154tl_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246732) c1154tll c1154tlr (by decide +kernel) c1154tll_closed c1154tlr_closed
theorem c1154trll_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154trll.values = true := by
  decide +kernel
theorem c1154trlr_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154trlr.values = true := by
  decide +kernel
theorem c1154trl_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197629) c1154trll c1154trlr (by decide +kernel) c1154trll_closed c1154trlr_closed
theorem c1154trrl_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154trrl.values = true := by
  decide +kernel
theorem c1154trrr_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154trrr.values = true := by
  decide +kernel
theorem c1154trr_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c1154trrl c1154trrr (by decide +kernel) c1154trrl_closed c1154trrr_closed
theorem c1154tr_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c1154trl c1154trr (by decide +kernel) c1154trl_closed c1154trr_closed
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c1154tl c1154tr (by decide +kernel) c1154tl_closed c1154tr_closed
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 3886052477
noncomputable def c1155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303ccfdc0080fe0f30c3100c3c3030300f1
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1155t⟩
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155t.values = true := by
  decide +kernel
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 7726052477
noncomputable def c1156tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff0cffc033f0ccfc00ff03c0c330f0000c03030cc0c003f0
noncomputable def c1156tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303130cc43fcc000c4c03133c3003cc30030300c30c3033cc
noncomputable def c1156tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12) c1156tll c1156tlr
noncomputable def c1156trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30002300080ffd33ff40002303f430fd003c40ff1003f4c3fd
noncomputable def c1156trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333cfcff3c300fcc03f30cf303f8c3fec0f0b0fc2003f8cffe
noncomputable def c1156tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196802) c1156trl c1156trr
noncomputable def c1156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c1156tl c1156tr
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1156t⟩
theorem c1156tll_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156tll.values = true := by
  decide +kernel
theorem c1156tlr_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156tlr.values = true := by
  decide +kernel
theorem c1156tl_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12) c1156tll c1156tlr (by decide +kernel) c1156tll_closed c1156tlr_closed
theorem c1156trl_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156trl.values = true := by
  decide +kernel
theorem c1156trr_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156trr.values = true := by
  decide +kernel
theorem c1156tr_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196802) c1156trl c1156trr (by decide +kernel) c1156trl_closed c1156trr_closed
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c1156tl c1156tr (by decide +kernel) c1156tl_closed c1156tr_closed
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 14126052477
noncomputable def c1157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fccfdc0080fe0f30c3100c3c3030300f1
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1157t⟩
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157t.values = true := by
  decide +kernel
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 15406052477
noncomputable def c1158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4fccff303cc00c3c3030333cc
noncomputable def c1158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fec3fbcfd03c70f133f7002
noncomputable def c1158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1158tl c1158tr
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1158t⟩
theorem c1158tl_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158tl.values = true := by
  decide +kernel
theorem c1158tr_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158tr.values = true := by
  decide +kernel
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1158tl c1158tr (by decide +kernel) c1158tl_closed c1158tr_closed
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 21806052477
noncomputable def c1159tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc400fd0c0c433cc0ff3000f10c0300ff00ffc003f0000c0f0300cfc003cc
noncomputable def c1159tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccfff3fffcc0fccffe0c0ff30ff303f8c002003f80ffd0c3f4c3fd33ff4c3fe
noncomputable def c1159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1159tl c1159tr
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1159t⟩
theorem c1159tl_closed : every (GhostNGram.checkLocal c1159M c1159S 2) c1159tl.values = true := by
  decide +kernel
theorem c1159tr_closed : every (GhostNGram.checkLocal c1159M c1159S 2) c1159tr.values = true := by
  decide +kernel
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 2) c1159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1159tl c1159tr (by decide +kernel) c1159tl_closed c1159tr_closed
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 23086052477
noncomputable def c1160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fccfdc0080fe0f30c3100c3c3030300f1
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1160t⟩
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160t.values = true := by
  decide +kernel
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 574052477
noncomputable def c1161tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0cf3c03f0ffc0f3000c0c30f0c3f30
noncomputable def c1161tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4f3103c403133303cc3f30c31
noncomputable def c1161tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c1161tll c1161tlr
noncomputable def c1161trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ec30b3c2c0f830233f4ffdc00b302
noncomputable def c1161trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ccc30f0f3fe03fb0fe0ff80c3
noncomputable def c1161tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1161trl c1161trr
noncomputable def c1161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1161tl c1161tr
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1161t⟩
theorem c1161tll_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161tll.values = true := by
  decide +kernel
theorem c1161tlr_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161tlr.values = true := by
  decide +kernel
theorem c1161tl_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c1161tll c1161tlr (by decide +kernel) c1161tll_closed c1161tlr_closed
theorem c1161trl_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161trl.values = true := by
  decide +kernel
theorem c1161trr_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161trr.values = true := by
  decide +kernel
theorem c1161tr_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1161trl c1161trr (by decide +kernel) c1161trl_closed c1161trr_closed
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1161tl c1161tr (by decide +kernel) c1161tl_closed c1161tr_closed
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 638052477
noncomputable def c1162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3103c4f0c0f30c31f3c3ff000c3c30fcc0c0c
noncomputable def c1162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3fe000c303c30b3c23ff7002cc080fe
noncomputable def c1162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1162tl c1162tr
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1162t⟩
theorem c1162tl_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tl.values = true := by
  decide +kernel
theorem c1162tr_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tr.values = true := by
  decide +kernel
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1162tl c1162tr (by decide +kernel) c1162tl_closed c1162tr_closed
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 1214052477
noncomputable def c1163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc40f10f30fcc30c4ff03030cf000c3c300fc0ccc
noncomputable def c1163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccff30ffb3fe33cf03e03fb00233f43fd0f0b0fe
noncomputable def c1163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1163tl c1163tr
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1163t⟩
theorem c1163tl_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tl.values = true := by
  decide +kernel
theorem c1163tr_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tr.values = true := by
  decide +kernel
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1163tl c1163tr (by decide +kernel) c1163tl_closed c1163tr_closed
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 1278052477
noncomputable def c1164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe0fcccfdc0080fe0f30c3100c3c3030300f1
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1164t⟩
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164t.values = true := by
  decide +kernel
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 1294060477
noncomputable def c1165tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3fc4cff1c03c73031003c40ff1fcf3333cc3cf30300c000c0f0300cf303031
noncomputable def c1165tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf033b000f30008c3fdf0ff4c0ce00ff430fdcc3f4fff10ffc73ff1fffc703fd
noncomputable def c1165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c1165tl c1165tr
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1165t⟩
theorem c1165tl_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tl.values = true := by
  decide +kernel
theorem c1165tr_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tr.values = true := by
  decide +kernel
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c1165tl c1165tr (by decide +kernel) c1165tl_closed c1165tr_closed
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 7694060477
noncomputable def c1166tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc033f0f0fcfc3fff0fc0c0c330000c0c0303c0c0cf30
noncomputable def c1166tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c4f3313fcc400f10ff3030313cc30ff0c0cf30f031
noncomputable def c1166tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61452) c1166tll c1166tlr
noncomputable def c1166trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300080ffd0fff4fffd00ff433fd03fc430fd3c3f4f3fd
noncomputable def c1166trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f3f000fc033f03cf30338c3cef030bc3c2f3f08cfce
noncomputable def c1166tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c1166trl c1166trr
noncomputable def c1166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c1166tl c1166tr
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0x3c3300), c1166t⟩
theorem c1166tll_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166tll.values = true := by
  decide +kernel
theorem c1166tlr_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166tlr.values = true := by
  decide +kernel
theorem c1166tl_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61452) c1166tll c1166tlr (by decide +kernel) c1166tll_closed c1166tlr_closed
theorem c1166trl_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166trl.values = true := by
  decide +kernel
theorem c1166trr_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166trr.values = true := by
  decide +kernel
theorem c1166tr_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c1166trl c1166trr (by decide +kernel) c1166trl_closed c1166trr_closed
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c1166tl c1166tr (by decide +kernel) c1166tl_closed c1166tr_closed
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 10254060477
noncomputable def c1167t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033b000f0c3f403fd300083031003c4300c000c0f0300cf300ff1
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1167t⟩
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167t.values = true := by
  decide +kernel
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 15374060477
noncomputable def c1168tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3fc4cff1c03c73031003c40ff1fcf3333cc3cf30300c000c0f0300cf303031
noncomputable def c1168tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf033b003f30008c3fdf0ff4c0ce00ff430fdcc3f4fff10ffc73ff1fffc703fd
noncomputable def c1168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c1168tl c1168tr
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1168t⟩
theorem c1168tl_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168tl.values = true := by
  decide +kernel
theorem c1168tr_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168tr.values = true := by
  decide +kernel
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c1168tl c1168tr (by decide +kernel) c1168tl_closed c1168tr_closed
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 16654060477
noncomputable def c1169tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3333cc3cf33300c000c0f0300c03033cc
noncomputable def c1169tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc40ff1c3fc4c0f1cc0c400f1c03c7c0f1
noncomputable def c1169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c1169tll c1169tlr
noncomputable def c1169trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3f7003d0c3f7fff10ffc73ff13ffc4003d
noncomputable def c1169trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00fcc0cef0338c002c0ff4c3fdf0ff43002
noncomputable def c1169tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1169trl c1169trr
noncomputable def c1169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c1169tl c1169tr
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1169t⟩
theorem c1169tll_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tll.values = true := by
  decide +kernel
theorem c1169tlr_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tlr.values = true := by
  decide +kernel
theorem c1169tl_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c1169tll c1169tlr (by decide +kernel) c1169tll_closed c1169tlr_closed
theorem c1169trl_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169trl.values = true := by
  decide +kernel
theorem c1169trr_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169trr.values = true := by
  decide +kernel
theorem c1169tr_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1169trl c1169trr (by decide +kernel) c1169trl_closed c1169trr_closed
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c1169tl c1169tr (by decide +kernel) c1169tl_closed c1169tr_closed
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 21774060477
noncomputable def c1170tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0f103fc400f10c0c73031303c433cc3cf30300c000c0f030cc033f3cc
noncomputable def c1170tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf033b003ff0ff4c0023033b30fd00ff7fff1cffc4fff10c3f4c3fd
noncomputable def c1170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1170tl c1170tr
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1170t⟩
theorem c1170tl_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170tl.values = true := by
  decide +kernel
theorem c1170tr_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170tr.values = true := by
  decide +kernel
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1170tl c1170tr (by decide +kernel) c1170tl_closed c1170tr_closed
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 23054060477
noncomputable def c1171tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc430fd0fcc430310ccc400f10cf30fff00c030f0f0000c0f0303cfc03fcc
noncomputable def c1171tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0fff0fffc00fcc3ce33f3b00ff33f08c0c230f083ffd0cff40ffd30008c0ce
noncomputable def c1171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1171tl c1171tr
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1171t⟩
theorem c1171tl_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tl.values = true := by
  decide +kernel
theorem c1171tr_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tr.values = true := by
  decide +kernel
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1171tl c1171tr (by decide +kernel) c1171tl_closed c1171tr_closed
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 542060477
noncomputable def c1172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc4f3103c40313330fcc30c4c0cf3c3ff03cc003030c3c30fcc0f0c
noncomputable def c1172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c003300f0cec03b30ecf3b3c2cc0b0c20008cfd0ff4ffdc00800e
noncomputable def c1172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1172tl c1172tr
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1172t⟩
theorem c1172tl_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tl.values = true := by
  decide +kernel
theorem c1172tr_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tr.values = true := by
  decide +kernel
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1172tl c1172tr (by decide +kernel) c1172tl_closed c1172tr_closed
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 1182060477
noncomputable def c1173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc4f3103c4c313330fcc0cc4c0c3fc3ff033c0030f0c3f30f3c0f0c
noncomputable def c1173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3330cc333c33b30e033b3cecf080c2c30b0020ff4ffdcc0b00e
noncomputable def c1173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1173tl c1173tr
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1173t⟩
theorem c1173tl_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173tl.values = true := by
  decide +kernel
theorem c1173tr_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173tr.values = true := by
  decide +kernel
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1173tl c1173tr (by decide +kernel) c1173tl_closed c1173tr_closed
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 3886060477
noncomputable def c1174tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff10ffc43031cc0c400f10cf30f3cc000c0f0300c033f3cc
noncomputable def c1174tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0fecc03fc3fd30008c0fecc3f403fd3ffc7fff10c3f4c3fd
noncomputable def c1174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c1174tl c1174tr
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1174t⟩
theorem c1174tl_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tl.values = true := by
  decide +kernel
theorem c1174tr_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tr.values = true := by
  decide +kernel
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c1174tl c1174tr (by decide +kernel) c1174tl_closed c1174tr_closed
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 9006060477
noncomputable def c1175tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc30300c3c030f30cfc3c3f3f0000c0f030fc0c3fff0
noncomputable def c1175tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f430f10f3c40ff13ccc4ff310ff3030313c0c400f1
noncomputable def c1175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c1175tll c1175tlr
noncomputable def c1175trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300080ffd0fff4fffd00ff433fd33cf430fd3c3f4f3fd
noncomputable def c1175trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff3f300fcc33f33cf303f8c3fef030bc3c2f3f08cffe
noncomputable def c1175tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c1175trl c1175trr
noncomputable def c1175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c1175tl c1175tr
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0x3c3300), c1175t⟩
theorem c1175tll_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tll.values = true := by
  decide +kernel
theorem c1175tlr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tlr.values = true := by
  decide +kernel
theorem c1175tl_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c1175tll c1175tlr (by decide +kernel) c1175tll_closed c1175tlr_closed
theorem c1175trl_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175trl.values = true := by
  decide +kernel
theorem c1175trr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175trr.values = true := by
  decide +kernel
theorem c1175tr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c1175trl c1175trr (by decide +kernel) c1175trl_closed c1175trr_closed
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c1175tl c1175tr (by decide +kernel) c1175tl_closed c1175tr_closed
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 14126060477
noncomputable def c1176tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff10ffc43031cc0c400f10cf30f3cc000c0f0300c033f3cc
noncomputable def c1176tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0fecc0ffc3fd30008c0fecc3f403fd3ffc7fff10c3f4c3fd
noncomputable def c1176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c1176tl c1176tr
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1176t⟩
theorem c1176tl_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176tl.values = true := by
  decide +kernel
theorem c1176tr_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176tr.values = true := by
  decide +kernel
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c1176tl c1176tr (by decide +kernel) c1176tl_closed c1176tr_closed
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 15406060477
noncomputable def c1177tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c730310ff30ffccfff3033cc3cf33f030000c0f0300c033f3cc
noncomputable def c1177tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fdfc3f4f03d0c3f730fdcffc4fff1003c40ff10ffc7fff1
noncomputable def c1177tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c1177tll c1177tlr
noncomputable def c1177trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfff4fffd33ff7cffd0fff4f3fdfcff433fd30ff7c3fdccff40ffd
noncomputable def c1177trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333ffcffffcffecc0ff30ff30ffbc3fe30008c0fef03f8cffe
noncomputable def c1177tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c1177trl c1177trr
noncomputable def c1177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1177tl c1177tr
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1177t⟩
theorem c1177tll_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tll.values = true := by
  decide +kernel
theorem c1177tlr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tlr.values = true := by
  decide +kernel
theorem c1177tl_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c1177tll c1177tlr (by decide +kernel) c1177tll_closed c1177tlr_closed
theorem c1177trl_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177trl.values = true := by
  decide +kernel
theorem c1177trr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177trr.values = true := by
  decide +kernel
theorem c1177tr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c1177trl c1177trr (by decide +kernel) c1177trl_closed c1177trr_closed
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1177tl c1177tr (by decide +kernel) c1177tl_closed c1177tr_closed
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 23086060477
noncomputable def c1178t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303fb303f0c3f403fd300083031003c4300c000c0f0300cf300ff1
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1178t⟩
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178t.values = true := by
  decide +kernel
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 574060477
noncomputable def c1179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc4f3103c40313330fcc30c4c0cf3c3ff03cc003030c3c30fcc0f0c
noncomputable def c1179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c0c3330f0fe0cfb33ecffb3c2cc0b0c2c008cfd0ff4ffd0c0b03e
noncomputable def c1179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1179tl c1179tr
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1179t⟩
theorem c1179tl_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tl.values = true := by
  decide +kernel
theorem c1179tr_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tr.values = true := by
  decide +kernel
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1179tl c1179tr (by decide +kernel) c1179tl_closed c1179tr_closed
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 1214060477
noncomputable def c1180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4fcc30c43313fc0c0c00c3c3033c0ccc
noncomputable def c1180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcf3fe33cc3f3c0fb0fe0ff70020f083fe
noncomputable def c1180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1180tl c1180tr
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1180t⟩
theorem c1180tl_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tl.values = true := by
  decide +kernel
theorem c1180tr_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tr.values = true := by
  decide +kernel
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1180tl c1180tr (by decide +kernel) c1180tl_closed c1180tr_closed
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 1294068477
noncomputable def c1181tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc4300c000c430310cfc03ff0000c030303c0c0000c
noncomputable def c1181tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf00f080fc200f380002003f430fd03ff4c002
noncomputable def c1181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1181tl c1181tr
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1181t⟩
theorem c1181tl_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tl.values = true := by
  decide +kernel
theorem c1181tr_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tr.values = true := by
  decide +kernel
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1181tl c1181tr (by decide +kernel) c1181tl_closed c1181tr_closed
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 2574068477
noncomputable def c1182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d30c433103c4ff000c3c3033c0c0c
noncomputable def c1182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3ce033c0c233f43fdc0083c2
noncomputable def c1182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1182tl c1182tr
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1182t⟩
theorem c1182tl_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tl.values = true := by
  decide +kernel
theorem c1182tr_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tr.values = true := by
  decide +kernel
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1182tl c1182tr (by decide +kernel) c1182tl_closed c1182tr_closed
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 7694068477
noncomputable def c1183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc4c0c3c30c31fcc3cf000c3c300cc3ff0
noncomputable def c1183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcf083ce033f30233f4ffdc00b0c2
noncomputable def c1183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1183tl c1183tr
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1183t⟩
theorem c1183tl_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183tl.values = true := by
  decide +kernel
theorem c1183tr_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183tr.values = true := by
  decide +kernel
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1183tl c1183tr (by decide +kernel) c1183tl_closed c1183tr_closed
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 14094068477
noncomputable def c1184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33f70020f38c3100c3c3030300f1
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1184t⟩
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184t.values = true := by
  decide +kernel
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 15374068477
noncomputable def c1185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ffc0080ce0f380f130f4c0c00c3c3030c4cfd
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1185t⟩
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185t.values = true := by
  decide +kernel
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 158068477
noncomputable def c1186tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0c3c33cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1186tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f10cf40f1c3c43f10cc73313f3303130c4f31
noncomputable def c1186tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1186tll c1186tlr
noncomputable def c1186trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c2330b002cc080c20ff73fd03f70fd33f4ffd
noncomputable def c1186trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0f3ce300c303cc3b0cecf08fc2c0383ce
noncomputable def c1186tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1186trl c1186trr
noncomputable def c1186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c1186tl c1186tr
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1186t⟩
theorem c1186tll_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tll.values = true := by
  decide +kernel
theorem c1186tlr_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tlr.values = true := by
  decide +kernel
theorem c1186tl_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1186tll c1186tlr (by decide +kernel) c1186tll_closed c1186tlr_closed
theorem c1186trl_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186trl.values = true := by
  decide +kernel
theorem c1186trr_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186trr.values = true := by
  decide +kernel
theorem c1186tr_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1186trl c1186trr (by decide +kernel) c1186trl_closed c1186trr_closed
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c1186tl c1186tr (by decide +kernel) c1186tl_closed c1186tr_closed
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 222068477
noncomputable def c1187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3030f083cec008cfd0ff40c20cc4c0c30c4cf000c3c303fc00f1
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1187t⟩
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187t.values = true := by
  decide +kernel
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 414068477
noncomputable def c1188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf313030f0c30c7cf000c3c30fcc3ff0
noncomputable def c1188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f3c20f3b30233f4ffdc00b0c2
noncomputable def c1188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1188tl c1188tr
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1188t⟩
theorem c1188tl_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tl.values = true := by
  decide +kernel
theorem c1188tr_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tr.values = true := by
  decide +kernel
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1188tl c1188tr (by decide +kernel) c1188tl_closed c1188tr_closed
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 478068477
noncomputable def c1189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3130c4c0c3fc3ff03c33f3033c3c3000c0c303cc3cf0
noncomputable def c1189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce0c0c3c2cc0b0c2cf083fd3ff40fd3cc40f133f7002
noncomputable def c1189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1189tl c1189tr
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1189t⟩
theorem c1189tl_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189tl.values = true := by
  decide +kernel
theorem c1189tr_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189tr.values = true := by
  decide +kernel
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1189tl c1189tr (by decide +kernel) c1189tl_closed c1189tr_closed
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 542068477
noncomputable def c1190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c43313c33ff03030031f3c3f3033c3c3000c0c303cc0ff0
noncomputable def c1190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce0c0c3c2cc0b0c2cf08ffd0008cfd03c40fd0ff7002
noncomputable def c1190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1190tl c1190tr
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1190t⟩
theorem c1190tl_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190tl.values = true := by
  decide +kernel
theorem c1190tr_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190tr.values = true := by
  decide +kernel
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1190tl c1190tr (by decide +kernel) c1190tl_closed c1190tr_closed
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 606068477
noncomputable def c1191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf313030f0c30c7cf000c3c30fcc3ff0
noncomputable def c1191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303cf083ce000f30233f4ffdc00b0c2
noncomputable def c1191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1191tl c1191tr
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1191t⟩
theorem c1191tl_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191tl.values = true := by
  decide +kernel
theorem c1191tr_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191tr.values = true := by
  decide +kernel
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1191tl c1191tr (by decide +kernel) c1191tl_closed c1191tr_closed
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 734068477
noncomputable def c1192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf38333c008cfd0ff43c20cc4c0c30c4cf000c3c303fc00f1
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1192t⟩
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192t.values = true := by
  decide +kernel
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 862068477
noncomputable def c1193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3103c4c313030f0c0cc7cf03fc3f3000c3c3033c3ff0
noncomputable def c1193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce0ccf3c233083c23f0b3020308ffd33f43fdc00b0c2
noncomputable def c1193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1193tl c1193tr
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1193t⟩
theorem c1193tl_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tl.values = true := by
  decide +kernel
theorem c1193tr_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tr.values = true := by
  decide +kernel
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1193tl c1193tr (by decide +kernel) c1193tl_closed c1193tr_closed
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 1054068477
noncomputable def c1194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f40f10fc4c313330fcc3cc4f0cffc0c0c03c0030f0c3f30f3c00cc
noncomputable def c1194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3330cc333cf3b0ce0f380330c3800ec03b0c2c00b302cf0b30e
noncomputable def c1194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1194tl c1194tr
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1194t⟩
theorem c1194tl_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194tl.values = true := by
  decide +kernel
theorem c1194tr_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194tr.values = true := by
  decide +kernel
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1194tl c1194tr (by decide +kernel) c1194tl_closed c1194tr_closed
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 1118068477
noncomputable def c1195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf313030f0c30c7cf000c3c30fcc3ff0
noncomputable def c1195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf3c20f3b30233f4ffdc00b0c2
noncomputable def c1195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1195tl c1195tr
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1195t⟩
theorem c1195tl_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tl.values = true := by
  decide +kernel
theorem c1195tr_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tr.values = true := by
  decide +kernel
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1195tl c1195tr (by decide +kernel) c1195tl_closed c1195tr_closed
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 1182068477
noncomputable def c1196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc4f313030f0c30c7cf03fc3f3000c3c3033c3ff0
noncomputable def c1196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce0ccf0c20f0b3c2c00b30233f43fd3ff40c2
noncomputable def c1196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1196tl c1196tr
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1196t⟩
theorem c1196tl_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tl.values = true := by
  decide +kernel
theorem c1196tr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tr.values = true := by
  decide +kernel
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1196tl c1196tr (by decide +kernel) c1196tl_closed c1196tr_closed
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 1246068477
noncomputable def c1197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f0c30c4f31f3c3ff000c3c30fcc0c0c
noncomputable def c1197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f3833303cf0c23ff7002cc0b3c2
noncomputable def c1197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1197tl c1197tr
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1197t⟩
theorem c1197tl_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tl.values = true := by
  decide +kernel
theorem c1197tr_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tr.values = true := by
  decide +kernel
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1197tl c1197tr (by decide +kernel) c1197tl_closed c1197tr_closed
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 1326068477
noncomputable def c1198tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc033f0ccfc030f0000c330303c0c03cf0
noncomputable def c1198tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc4033103cc4c03130030300c33c303031
noncomputable def c1198tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c1198tll c1198tlr
noncomputable def c1198trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30008cffdc000803fd03cf4c0fd0c3f40ffd
noncomputable def c1198trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c03fe0c33f0fc2c0f0833c203f083fc2
noncomputable def c1198tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c1198trl c1198trr
noncomputable def c1198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1198tl c1198tr
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1198t⟩
theorem c1198tll_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198tll.values = true := by
  decide +kernel
theorem c1198tlr_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198tlr.values = true := by
  decide +kernel
theorem c1198tl_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c1198tll c1198tlr (by decide +kernel) c1198tll_closed c1198tlr_closed
theorem c1198trl_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198trl.values = true := by
  decide +kernel
theorem c1198trr_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198trr.values = true := by
  decide +kernel
theorem c1198tr_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c1198trl c1198trr (by decide +kernel) c1198trl_closed c1198trr_closed
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1198tl c1198tr (by decide +kernel) c1198tl_closed c1198tr_closed
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 2606068477
noncomputable def c1199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccf703d0cf4f3130c433103c4c0c3fc3ff033c0030f0c3f30f3c0f0c
noncomputable def c1199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0ff8ccfcf08cc20f08fc2030b002cc0b3fd33f43fd3ff70c2
noncomputable def c1199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1199tl c1199tr
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1199t⟩
theorem c1199tl_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tl.values = true := by
  decide +kernel
theorem c1199tr_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tr.values = true := by
  decide +kernel
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1199tl c1199tr (by decide +kernel) c1199tl_closed c1199tr_closed
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 14126068477
noncomputable def c1200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffff8cff0ffbcfdc008ffe03c4c31f0c4c0c00c3c30f030cfd
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1200t⟩
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200t.values = true := by
  decide +kernel
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 15406068477
noncomputable def c1201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c7c3d33f4c3100c3c303033c31
noncomputable def c1201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fcffe33fbcfe0ffbffe
noncomputable def c1201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1201tl c1201tr
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1201t⟩
theorem c1201tl_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tl.values = true := by
  decide +kernel
theorem c1201tr_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tr.values = true := by
  decide +kernel
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1201tl c1201tr (by decide +kernel) c1201tl_closed c1201tr_closed
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 126068477
noncomputable def c1202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c433103303cc00c4ff00033c3000c0c3033c0c0c
noncomputable def c1202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30f0c03e03f83fe000b00203f4cfd0ff43c2
noncomputable def c1202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1202tl c1202tr
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1202t⟩
theorem c1202tl_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tl.values = true := by
  decide +kernel
theorem c1202tr_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tr.values = true := by
  decide +kernel
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1202tl c1202tr (by decide +kernel) c1202tl_closed c1202tr_closed
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 190068477
noncomputable def c1203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c30f083fe0ff40fd33f70020cc4c0c30c4cf000c3c303fc00f1
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1203t⟩
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203t.values = true := by
  decide +kernel
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 254068477
noncomputable def c1204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f00203f83fe30c40f100c3c303030cfd
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1204t⟩
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204t.values = true := by
  decide +kernel
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 446068477
noncomputable def c1205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31ffc0c0c3c33f3000c3c300cc3cf0
noncomputable def c1205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c30b3c20ffb00203c4cfd3ff7302
noncomputable def c1205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1205tl c1205tr
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1205t⟩
theorem c1205tl_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tl.values = true := by
  decide +kernel
theorem c1205tr_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tr.values = true := by
  decide +kernel
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1205tl c1205tr (by decide +kernel) c1205tl_closed c1205tr_closed
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 510068477
noncomputable def c1206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff83c3c008cfd0ff43c20cc4c0c30c4cf000c3c303fc00f1
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1206t⟩
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206t.values = true := by
  decide +kernel
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 574068477
noncomputable def c1207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c43313c33ff03030031f3c3f3033c3c3000c0c303cc0ff0
noncomputable def c1207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe0f0c3c2cc0b0c2cf08ffdc008cfd03c40fd0ff4302
noncomputable def c1207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1207tl c1207tr
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1207t⟩
theorem c1207tl_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tl.values = true := by
  decide +kernel
theorem c1207tr_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tr.values = true := by
  decide +kernel
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1207tl c1207tr (by decide +kernel) c1207tl_closed c1207tr_closed
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 638068477
noncomputable def c1208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f0c30c4f31f3c3ff000c3c30fcc0c0c
noncomputable def c1208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30ff80030c0f0c23ff7002cc0b3c2
noncomputable def c1208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1208tl c1208tr
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1208t⟩
theorem c1208tl_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208tl.values = true := by
  decide +kernel
theorem c1208tr_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208tr.values = true := by
  decide +kernel
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1208tl c1208tr (by decide +kernel) c1208tl_closed c1208tr_closed
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 830068477
noncomputable def c1209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccffdc0083fe30c40f100c3c303030cfd
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1209t⟩
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209t.values = true := by
  decide +kernel
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 1086068477
noncomputable def c1210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4fcc30c40f13030ccc00c3c300fc03cc
noncomputable def c1210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cff8cf30fcf0fec00b03e03f83fe
noncomputable def c1210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1210tl c1210tr
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1210t⟩
theorem c1210tl_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tl.values = true := by
  decide +kernel
theorem c1210tr_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tr.values = true := by
  decide +kernel
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1210tl c1210tr (by decide +kernel) c1210tl_closed c1210tr_closed
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 1150068477
noncomputable def c1211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4fcc30c43313fc0c0c00c3c3033c0ccc
noncomputable def c1211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcf3fe33cc3f3c0fb0fe0ff70020f083fe
noncomputable def c1211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1211tl c1211tr
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1211t⟩
theorem c1211tl_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tl.values = true := by
  decide +kernel
theorem c1211tr_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tr.values = true := by
  decide +kernel
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1211tl c1211tr (by decide +kernel) c1211tl_closed c1211tr_closed
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 1214068477
noncomputable def c1212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff83f3c008cfd0ff43c20cc4c0c30c4cf000c3c303fc00f1
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1212t⟩
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212t.values = true := by
  decide +kernel
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 1278068477
noncomputable def c1213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333f70020ff8c3100c3c3030300f1
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1213t⟩
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213t.values = true := by
  decide +kernel
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 1284476477
noncomputable def c1214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccfdc00800e0330c3100c3c3030300f1
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1214t⟩
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214t.values = true := by
  decide +kernel
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 1300476477
noncomputable def c1215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccfdc00800e0330c3100c3c3030300f1
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1215t⟩
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215t.values = true := by
  decide +kernel
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 1319676477
noncomputable def c1216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccfdc00803e0330c3100c3c3030300f1
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1216t⟩
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216t.values = true := by
  decide +kernel
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 1335676477
noncomputable def c1217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccfdc00803e0330c3100c3c3030300f1
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1217t⟩
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217t.values = true := by
  decide +kernel
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 2817276477
noncomputable def c1218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c0c333f70020f0c03d30c40f1303003030c3c3000c40fd
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1218t⟩
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218t.values = true := by
  decide +kernel
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 2945276477
noncomputable def c1219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc4c0c3c30c31fcc3cf000c3c300cc3ff0
noncomputable def c1219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f0c2cf083c33ff700203f4cfd0ff7302
noncomputable def c1219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1219tl c1219tr
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1219t⟩
theorem c1219tl_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tl.values = true := by
  decide +kernel
theorem c1219tr_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tr.values = true := by
  decide +kernel
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1219tl c1219tr (by decide +kernel) c1219tl_closed c1219tr_closed
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 3073276477
noncomputable def c1220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c4f313030f0c00c7f30f3c3c3000c0c303cc3ff0
noncomputable def c1220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30f3f302c30b3c23ff700203f4cfd0ff4302
noncomputable def c1220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1220tl c1220tr
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1220t⟩
theorem c1220tl_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tl.values = true := by
  decide +kernel
theorem c1220tr_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tr.values = true := by
  decide +kernel
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1220tl c1220tr (by decide +kernel) c1220tl_closed c1220tr_closed
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 3137276477
noncomputable def c1221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf103f4f0c30c4f31f3c3ff000c3c30fcc0c0c
noncomputable def c1221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c0030c0c3c3cc0b0c20ff4ffdc00b3c2
noncomputable def c1221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1221tl c1221tr
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1221t⟩
theorem c1221tl_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tl.values = true := by
  decide +kernel
theorem c1221tr_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tr.values = true := by
  decide +kernel
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1221tl c1221tr (by decide +kernel) c1221tl_closed c1221tr_closed
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 3457276477
noncomputable def c1222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd03f70f1c0f70fdf0c703130c7c3000c0c3030300f1
noncomputable def c1222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3cff3ffcc3f333cfcf3cfcfc0f
noncomputable def c1222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1222tl c1222tr
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1222t⟩
theorem c1222tl_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tl.values = true := by
  decide +kernel
theorem c1222tr_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tr.values = true := by
  decide +kernel
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1222tl c1222tr (by decide +kernel) c1222tl_closed c1222tr_closed
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 3713276477
noncomputable def c1223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0f083f30ff40fd33f70020cc4c0c30c4cf000c3c303fc00f1
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1223t⟩
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223t.values = true := by
  decide +kernel
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 3860476477
noncomputable def c1224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc4c0c3c30c31fcc3cf000c3c300cc3ff0
noncomputable def c1224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcf080ce0f3b30233f4ffdc00b0c2
noncomputable def c1224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1224tl c1224tr
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1224t⟩
theorem c1224tl_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tl.values = true := by
  decide +kernel
theorem c1224tr_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tr.values = true := by
  decide +kernel
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1224tl c1224tr (by decide +kernel) c1224tl_closed c1224tr_closed
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 3876476477
noncomputable def c1225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f700203f8c3100c3c3030300f1
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1225t⟩
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225t.values = true := by
  decide +kernel
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 3879676477
noncomputable def c1226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cfc00803e03f80f130f4c0c00c3c3030c4cfd
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1226t⟩
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226t.values = true := by
  decide +kernel
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 3886076477
noncomputable def c1227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f00203f8c0f30c40f100c3c303030cfd
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1227t⟩
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227t.values = true := by
  decide +kernel
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 3895676477
noncomputable def c1228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c4c31f0c40f1f030ccc00c3c303033ccc
noncomputable def c1228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3c0fec3f83cff3f70023fc7ff133f703e
noncomputable def c1228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1228tl c1228tr
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1228t⟩
theorem c1228tl_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tl.values = true := by
  decide +kernel
theorem c1228tr_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tr.values = true := by
  decide +kernel
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1228tl c1228tr (by decide +kernel) c1228tl_closed c1228tr_closed
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 5185276477
noncomputable def c1229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3f002000c00f30c40f100c3c303030cfd
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1229t⟩
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229t.values = true := by
  decide +kernel
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 5249276477
noncomputable def c1230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf000ccfdc0083c303c403130c7c3000c0c3030300fd
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1230t⟩
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230t.values = true := by
  decide +kernel
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 5505276477
noncomputable def c1231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3f002000c00f30c40f100c3c303030cfd
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1231t⟩
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231t.values = true := by
  decide +kernel
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 5633276477
noncomputable def c1232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd03c40fd30c4f0c00c4f31ffc3f30f3c3c3000c0c303cc0c0c
noncomputable def c1232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf003c0c30f0c30f000f0c2cf08302000b002cc08303
noncomputable def c1232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1232tl c1232tr
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1232t⟩
theorem c1232tl_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tl.values = true := by
  decide +kernel
theorem c1232tr_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tr.values = true := by
  decide +kernel
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1232tl c1232tr (by decide +kernel) c1232tl_closed c1232tr_closed
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 5889276477
noncomputable def c1233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3f00200cc00f30c40f100c3c303030cfd
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1233t⟩
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233t.values = true := by
  decide +kernel
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 6209276477
noncomputable def c1234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3f00200cc00f30c40f100c3c303030cfd
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1234t⟩
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  decide +kernel
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 6273276477
noncomputable def c1235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30c433103c4ff000c3c3033c0c0c
noncomputable def c1235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c033c0080c20f083f3
noncomputable def c1235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1235tl c1235tr
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1235t⟩
theorem c1235tl_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tl.values = true := by
  decide +kernel
theorem c1235tr_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tr.values = true := by
  decide +kernel
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1235tl c1235tr (by decide +kernel) c1235tl_closed c1235tr_closed
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 7681276477
noncomputable def c1236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31ffc0c0c3c33f3000c3c300cc3cf0
noncomputable def c1236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f0c2cf0b00203c4cfd3ff7302
noncomputable def c1236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1236tl c1236tr
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1236t⟩
theorem c1236tl_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tl.values = true := by
  decide +kernel
theorem c1236tr_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tr.values = true := by
  decide +kernel
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1236tl c1236tr (by decide +kernel) c1236tl_closed c1236tr_closed
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 9345276477
noncomputable def c1237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c30c4ff0ffc0c0cfcc0cf000c3c300cc3cf0
noncomputable def c1237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30f3f302c30b3c20ff4ffd3cc40f133f7002
noncomputable def c1237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1237tl c1237tr
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1237t⟩
theorem c1237tl_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tl.values = true := by
  decide +kernel
theorem c1237tr_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tr.values = true := by
  decide +kernel
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1237tl c1237tr (by decide +kernel) c1237tl_closed c1237tr_closed
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 9473276477
noncomputable def c1238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3130c4c0c3fc3ff03c33f3033c3c3000c0c303cc3cf0
noncomputable def c1238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c30f3f0c20c0b302cf083fd3ff40fd3cc40f133f7002
noncomputable def c1238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1238tl c1238tr
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1238t⟩
theorem c1238tl_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tl.values = true := by
  decide +kernel
theorem c1238tr_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tr.values = true := by
  decide +kernel
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1238tl c1238tr (by decide +kernel) c1238tl_closed c1238tr_closed
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 10113276477
noncomputable def c1239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3cfc008cfd0ff43c20cc4c0c30c4cf000c3c303fc00f1
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1239t⟩
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239t.values = true := by
  decide +kernel
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 10369276477
noncomputable def c1240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c4f313030f0c00c7f30f3c3c3000c0c303cc3ff0
noncomputable def c1240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30f3f302c30b3c23ff700203f4cfd0ff4302
noncomputable def c1240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1240tl c1240tr
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1240t⟩
theorem c1240tl_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tl.values = true := by
  decide +kernel
theorem c1240tr_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tr.values = true := by
  decide +kernel
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1240tl c1240tr (by decide +kernel) c1240tl_closed c1240tr_closed
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 10497276477
noncomputable def c1241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c4f313030f0c00c7f30f3c3c3000c0c303cc3ff0
noncomputable def c1241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3f0c2cf083c3c00830203f4cfd3ff7302
noncomputable def c1241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1241tl c1241tr
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1241t⟩
theorem c1241tl_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tl.values = true := by
  decide +kernel
theorem c1241tr_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tr.values = true := by
  decide +kernel
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1241tl c1241tr (by decide +kernel) c1241tl_closed c1241tr_closed
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 10625276477
noncomputable def c1242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc4c31ffc0c0c3c30f30fcc3c3000c0c300cc3cf0
noncomputable def c1242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30f3f302c30b3c23ff700203c40fd33f4302
noncomputable def c1242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1242tl c1242tr
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1242t⟩
theorem c1242tl_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tl.values = true := by
  decide +kernel
theorem c1242tr_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tr.values = true := by
  decide +kernel
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1242tl c1242tr (by decide +kernel) c1242tl_closed c1242tr_closed
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 10689276477
noncomputable def c1243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3130c4c0c3fc3ff03c33f3033c3c3000c0c303cc3cf0
noncomputable def c1243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c30f3f0c20c0b302cf083fd3ff40fd3cc40f133f7002
noncomputable def c1243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1243tl c1243tr
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1243t⟩
theorem c1243tl_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tl.values = true := by
  decide +kernel
theorem c1243tr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tr.values = true := by
  decide +kernel
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1243tl c1243tr (by decide +kernel) c1243tl_closed c1243tr_closed
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 10753276477
noncomputable def c1244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130c7ff03030f0c3cc3f3000c0c30f0c3cf0
noncomputable def c1244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30f3f302c30b3c23ff700203c40fd33f4302
noncomputable def c1244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1244tl c1244tr
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1244t⟩
theorem c1244tl_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tl.values = true := by
  decide +kernel
theorem c1244tr_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tr.values = true := by
  decide +kernel
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1244tl c1244tr (by decide +kernel) c1244tl_closed c1244tr_closed
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 10817276477
noncomputable def c1245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c4f313030f0c00c7f30f3c3c3000c0c303cc3ff0
noncomputable def c1245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c3cfcf080030c0c302cc08ffd03f4cfdc00b0c2
noncomputable def c1245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1245tl c1245tr
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1245t⟩
theorem c1245tl_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tl.values = true := by
  decide +kernel
theorem c1245tr_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tr.values = true := by
  decide +kernel
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1245tl c1245tr (by decide +kernel) c1245tl_closed c1245tr_closed
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 11009276477
noncomputable def c1246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130c7ff03030f0c3cc3f3000c0c30f0c3cf0
noncomputable def c1246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30f3f302c30b3c23ff700203c40fd33f4302
noncomputable def c1246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1246tl c1246tr
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1246t⟩
theorem c1246tl_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tl.values = true := by
  decide +kernel
theorem c1246tr_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tr.values = true := by
  decide +kernel
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1246tl c1246tr (by decide +kernel) c1246tl_closed c1246tr_closed
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 11393276477
noncomputable def c1247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c43313c33ff03030031f3c3f3033c3c3000c0c303cc0ff0
noncomputable def c1247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30f3c3c2cc0b0c2cf08ffdc008cfd03c40fd0ff4302
noncomputable def c1247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1247tl c1247tr
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1247t⟩
theorem c1247tl_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tl.values = true := by
  decide +kernel
theorem c1247tr_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tr.values = true := by
  decide +kernel
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1247tl c1247tr (by decide +kernel) c1247tl_closed c1247tr_closed
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 11457276477
noncomputable def c1248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130c7ff03030f0c3cc3f3000c0c30f0c3cf0
noncomputable def c1248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30f3f302c30b3c23ff700203c40fd33f4302
noncomputable def c1248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1248tl c1248tr
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1248t⟩
theorem c1248tl_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tl.values = true := by
  decide +kernel
theorem c1248tr_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tr.values = true := by
  decide +kernel
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1248tl c1248tr (by decide +kernel) c1248tl_closed c1248tr_closed
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 11905276477
noncomputable def c1249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf313030f0c30c7cf000c3c30fcc3ff0
noncomputable def c1249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3c20c0f30233f4ffdc00b0c2
noncomputable def c1249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1249tl c1249tr
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1249t⟩
theorem c1249tl_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tl.values = true := by
  decide +kernel
theorem c1249tr_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tr.values = true := by
  decide +kernel
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1249tl c1249tr (by decide +kernel) c1249tl_closed c1249tr_closed
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 12033276477
noncomputable def c1250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c4f313030f0c00c7f30f3c3c3000c0c303cc3ff0
noncomputable def c1250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c3cfc30b3c20c0f0020c08ffd03f4cfd000b302
noncomputable def c1250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1250tl c1250tr
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1250t⟩
theorem c1250tl_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tl.values = true := by
  decide +kernel
theorem c1250tr_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tr.values = true := by
  decide +kernel
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1250tl c1250tr (by decide +kernel) c1250tl_closed c1250tr_closed
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 12609276477
noncomputable def c1251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf313030f0c30c7cf000c3c30fcc3ff0
noncomputable def c1251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3c20ccf30233f4ffdc00b0c2
noncomputable def c1251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1251tl c1251tr
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1251t⟩
theorem c1251tl_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tl.values = true := by
  decide +kernel
theorem c1251tr_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tr.values = true := by
  decide +kernel
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1251tl c1251tr (by decide +kernel) c1251tl_closed c1251tr_closed
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 12673276477
noncomputable def c1252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc4f313030f0c30c7cf03fc3f3000c3c3033c3ff0
noncomputable def c1252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3cf0f0b3c20ccf3020308ffd33f43fdc00b0c2
noncomputable def c1252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1252tl c1252tr
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1252t⟩
theorem c1252tl_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tl.values = true := by
  decide +kernel
theorem c1252tr_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tr.values = true := by
  decide +kernel
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1252tl c1252tr (by decide +kernel) c1252tl_closed c1252tr_closed
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 14084476477
noncomputable def c1253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff33f7002c038c3103c4c0c00c3c3033330f1
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1253t⟩
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253t.values = true := by
  decide +kernel
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 14103676477
noncomputable def c1254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccfdc00b00e3330c3100c3c3030300f1
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1254t⟩
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254t.values = true := by
  decide +kernel
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 14119676477
noncomputable def c1255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff33f7002c0f8c3103c4c0c00c3c3033330f1
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1255t⟩
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255t.values = true := by
  decide +kernel
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 14135676477
noncomputable def c1256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f330c31f0c7c0c00c3c303030ccc
noncomputable def c1256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fff002f3c4cfdf3f703e
noncomputable def c1256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1256tl c1256tr
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1256t⟩
theorem c1256tl_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256tl.values = true := by
  decide +kernel
theorem c1256tr_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256tr.values = true := by
  decide +kernel
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1256tl c1256tr (by decide +kernel) c1256tl_closed c1256tr_closed
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 15361276477
noncomputable def c1257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfdc008c3100c3c3030300f1
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1257t⟩
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257t.values = true := by
  decide +kernel
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 16676476477
noncomputable def c1258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fbcfdc00bcfe03c4c31f0c4c0c00c3c30f030cfd
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1258t⟩
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258t.values = true := by
  decide +kernel
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 16679676477
noncomputable def c1259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c7c3d33f4c3100c3c303033c31
noncomputable def c1259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0f8cfef3fbcff
noncomputable def c1259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1259tl c1259tr
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1259t⟩
theorem c1259tl_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tl.values = true := by
  decide +kernel
theorem c1259tr_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tr.values = true := by
  decide +kernel
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1259tl c1259tr (by decide +kernel) c1259tl_closed c1259tr_closed
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 16682876477
noncomputable def c1260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdc008c3df0f4cfd30c7c3100c3c3030300f1
noncomputable def c1260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff3f80ff30fbc3e33f8cff
noncomputable def c1260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1260tl c1260tr
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1260t⟩
theorem c1260tl_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tl.values = true := by
  decide +kernel
theorem c1260tr_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tr.values = true := by
  decide +kernel
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1260tl c1260tr (by decide +kernel) c1260tl_closed c1260tr_closed
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 16702076477
noncomputable def c1261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f700233f8c3100c3c3030300f1
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1261t⟩
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261t.values = true := by
  decide +kernel
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 17985276477
noncomputable def c1262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7c3103c4cf13033c0c00c3030f0c0c31
noncomputable def c1262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ff3f7002f00ccff
noncomputable def c1262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1262tl c1262tr
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1262t⟩
theorem c1262tl_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tl.values = true := by
  decide +kernel
theorem c1262tr_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tr.values = true := by
  decide +kernel
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1262tl c1262tr (by decide +kernel) c1262tl_closed c1262tr_closed
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 18049276477
noncomputable def c1263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40fd03c70f1c3f703130c7c3000c0c303033c31
noncomputable def c1263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffffc3f0ff3c3f00c3c33f0ccff
noncomputable def c1263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1263tl c1263tr
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1263t⟩
theorem c1263tl_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tl.values = true := by
  decide +kernel
theorem c1263tr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tr.values = true := by
  decide +kernel
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1263tl c1263tr (by decide +kernel) c1263tl_closed c1263tr_closed
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 18113276477
noncomputable def c1264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff00fc3ff3ffcfd03c4cfd30c4030f0c0c0cf0c7002
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1264t⟩
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264t.values = true := by
  decide +kernel
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 18305276477
noncomputable def c1265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7c3103c7c0c00c3c303030c31
noncomputable def c1265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccffc00bc03f0ffcff
noncomputable def c1265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1265tl c1265tr
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1265t⟩
theorem c1265tl_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tl.values = true := by
  decide +kernel
theorem c1265tr_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tr.values = true := by
  decide +kernel
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1265tl c1265tr (by decide +kernel) c1265tl_closed c1265tr_closed
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 18625276477
noncomputable def c1266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0cfc3ff3ffcfd03c4cfd30c4030f0c0c0cf0c7002
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1266t⟩
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266t.values = true := by
  decide +kernel
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 18689276477
noncomputable def c1267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0cfc3ff3ffcfd03c4cfd30c4030f0c0c0cf0c7002
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1267t⟩
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267t.values = true := by
  decide +kernel
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 18753276477
noncomputable def c1268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4c3df0f4cfd30c7c3100c3c3030300f1
noncomputable def c1268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff00bc3330fccff
noncomputable def c1268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1268tl c1268tr
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1268t⟩
theorem c1268tl_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tl.values = true := by
  decide +kernel
theorem c1268tr_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tr.values = true := by
  decide +kernel
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1268tl c1268tr (by decide +kernel) c1268tl_closed c1268tr_closed
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 19009276477
noncomputable def c1269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0cfc3ff3ffcfd03c4cfd30c4030f0c0c0cf0c7002
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1269t⟩
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269t.values = true := by
  decide +kernel
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
