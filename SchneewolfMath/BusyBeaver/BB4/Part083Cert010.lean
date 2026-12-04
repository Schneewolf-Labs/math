import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part083
noncomputable def c1263M : Machine 4 := unpackMachine4 9724647267
noncomputable def c1263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3cfc3fb03eccfb3fe33c833103c8fcc0000ccc00c4ff2
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1263t⟩
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  decide +kernel
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 21244647267
noncomputable def c1264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcff83f3ccf8ff2c0fb0fe03c80310cc4ccc00003c03f30cf2
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1264t⟩
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264t.values = true := by
  decide +kernel
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 22524647267
noncomputable def c1265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3ffc3f8ff2c0fb3fe33c83f103c8fcc0000ccc00c43f2
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1265t⟩
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265t.values = true := by
  decide +kernel
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 1987047287
noncomputable def c1266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb03103cb0f23333ccc00000ccc330031
noncomputable def c1266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfffcc00f0fcf3f33fcf00f
noncomputable def c1266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1266tl c1266tr
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1266t⟩
theorem c1266tl_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tl.values = true := by
  decide +kernel
theorem c1266tr_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tr.values = true := by
  decide +kernel
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1266tl c1266tr (by decide +kernel) c1266tl_closed c1266tr_closed
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 3267047287
noncomputable def c1267t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c00ffcfccc00f0cfcfc0f200fccf3f3003c80031c00c4f0cc0000030ccfc330c0f2
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1267t⟩
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267t.values = true := by
  decide +kernel
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 4547063287
noncomputable def c1268tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00c800f2c00c4c00df0034f0ccfc333300c0000330000c3300031
noncomputable def c1268tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00ff003f33f33cfcff3f3f03cc03f3f03c8c033303cc33f3
noncomputable def c1268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1268tl c1268tr
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c1268t⟩
theorem c1268tl_closed : every (GhostNGram.checkLocal c1268M c1268S 2) c1268tl.values = true := by
  decide +kernel
theorem c1268tr_closed : every (GhostNGram.checkLocal c1268M c1268S 2) c1268tr.values = true := by
  decide +kernel
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 2) c1268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1268tl c1268tr (by decide +kernel) c1268tl_closed c1268tr_closed
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 4547071287
noncomputable def c1269t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccc00f003c8c033303cc003130037300c0000330000c3330032
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c1269t⟩
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 2) c1269t.values = true := by
  decide +kernel
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 4547079287
noncomputable def c1270tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33330cc3c333300c000003000cc00030cc
noncomputable def c1270tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03cb0032003c8c00dc00c4000dc0037c00d
noncomputable def c1270tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1270tll c1270tlr
noncomputable def c1270tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf003ff3f33003f33f3f0fcc33f33cfcf03f3f03cc03f3300cfc0f2000cf0033303ccc3f3
noncomputable def c1270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1270tl c1270tr
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1270t⟩
theorem c1270tll_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tll.values = true := by
  decide +kernel
theorem c1270tlr_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tlr.values = true := by
  decide +kernel
theorem c1270tl_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1270tll c1270tlr (by decide +kernel) c1270tll_closed c1270tlr_closed
theorem c1270tr_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tr.values = true := by
  decide +kernel
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1270tl c1270tr (by decide +kernel) c1270tl_closed c1270tr_closed
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 4547095287
noncomputable def c1271t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccc00f300cf0032003c8c0f30003430cc000c73000000003000cc030c00d
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c1271t⟩
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271t.values = true := by
  decide +kernel
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 4547119287
noncomputable def c1272tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc034003130034300d0c033300c0000330003c00030cc
noncomputable def c1272tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003cc0f300fcc000f0c0cf3033c00c800f2300cc00f3
noncomputable def c1272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1272tl c1272tr
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c1272t⟩
theorem c1272tl_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272tl.values = true := by
  decide +kernel
theorem c1272tr_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272tr.values = true := by
  decide +kernel
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1272tl c1272tr (by decide +kernel) c1272tl_closed c1272tr_closed
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 4547135287
noncomputable def c1273t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccc00f003c8c033303cc0031300f7300c0000330000c3330032
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c1273t⟩
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273t.values = true := by
  decide +kernel
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 4547159287
noncomputable def c1274tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0f40031300f4303dfc003300c0000330003c00030cc
noncomputable def c1274tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003ff033303cc03f3300cf3033fc0f70032003c8f033
noncomputable def c1274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1274tl c1274tr
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3300), c1274t⟩
theorem c1274tl_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274tl.values = true := by
  decide +kernel
theorem c1274tr_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274tr.values = true := by
  decide +kernel
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 2) c1274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1274tl c1274tr (by decide +kernel) c1274tl_closed c1274tr_closed
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 4547175287
noncomputable def c1275tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc403310f33030cccc3333ccccf3000cc00f30030c0000033000cc303300c
noncomputable def c1275tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00f30c3c03f3300ccc0f330fcf00f2033cb003200cf4c33d003cb0cf2
noncomputable def c1275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1275tl c1275tr
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1275t⟩
theorem c1275tl_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275tl.values = true := by
  decide +kernel
theorem c1275tr_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275tr.values = true := by
  decide +kernel
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1275tl c1275tr (by decide +kernel) c1275tl_closed c1275tr_closed
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 4547199287
noncomputable def c1276tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00c80031300f7c03d3c033f00c000033000cc03030cc
noncomputable def c1276tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003cf0f3fc3cc03f3f03cc30f3300cfc033303cf30f3
noncomputable def c1276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1276tl c1276tr
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c1276t⟩
theorem c1276tl_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tl.values = true := by
  decide +kernel
theorem c1276tr_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tr.values = true := by
  decide +kernel
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1276tl c1276tr (by decide +kernel) c1276tl_closed c1276tr_closed
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 5827055287
noncomputable def c1277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf2c0340f2c3c8031c0c4ccc0000c00f33000d
noncomputable def c1277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3c00fc03cff30fcf3f3ffcc0cf
noncomputable def c1277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1277tl c1277tr
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1277t⟩
theorem c1277tl_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277tl.values = true := by
  decide +kernel
theorem c1277tr_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277tr.values = true := by
  decide +kernel
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1277tl c1277tr (by decide +kernel) c1277tl_closed c1277tr_closed
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 5827103287
noncomputable def c1278tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c031000340031c00c4c031cc330f0cc0000030000c333f0cc
noncomputable def c1278tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003300fccf0f2fc3c80033f03c830f2003cb00f2303cb30f2
noncomputable def c1278tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196621) c1278tll c1278tlr
noncomputable def c1278trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c00f0033c000fc003cc00fccfccf3f330fcfc3f30cfcff3f3
noncomputable def c1278trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3c33cfccf3cf3cfc0f3cc3cf3033fc0cf00f3fc3cf
noncomputable def c1278tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196815) c1278trl c1278trr
noncomputable def c1278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197619) c1278tl c1278tr
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1278t⟩
theorem c1278tll_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tll.values = true := by
  decide +kernel
theorem c1278tlr_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tlr.values = true := by
  decide +kernel
theorem c1278tl_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196621) c1278tll c1278tlr (by decide +kernel) c1278tll_closed c1278tlr_closed
theorem c1278trl_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278trl.values = true := by
  decide +kernel
theorem c1278trr_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278trr.values = true := by
  decide +kernel
theorem c1278tr_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196815) c1278trl c1278trr (by decide +kernel) c1278trl_closed c1278trr_closed
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 2) c1278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197619) c1278tl c1278tr (by decide +kernel) c1278tl_closed c1278tr_closed
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 5827111287
noncomputable def c1279tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xdf330031c0c7c0c0000c003030ccc
noncomputable def c1279tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3c8cf2f3cbc3200cb03230c80f2
noncomputable def c1279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1279tll c1279tlr
noncomputable def c1279trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfccff3ffcfcf303cf0f333cc3f3
noncomputable def c1279trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c1279tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c1279trl c1279trr
noncomputable def c1279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1279tl c1279tr
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1279t⟩
theorem c1279tll_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tll.values = true := by
  decide +kernel
theorem c1279tlr_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tlr.values = true := by
  decide +kernel
theorem c1279tl_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1279tll c1279tlr (by decide +kernel) c1279tll_closed c1279tlr_closed
theorem c1279trl_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279trl.values = true := by
  decide +kernel
theorem c1279trr_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279trr.values = true := by
  decide +kernel
theorem c1279tr_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c1279trl c1279trr (by decide +kernel) c1279trl_closed c1279trr_closed
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1279tl c1279tr (by decide +kernel) c1279tl_closed c1279tr_closed
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 5827183287
noncomputable def c1280tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf33f0cc0cf3330cc0000030000c330f0cc
noncomputable def c1280tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf4c0f1f03c400f1fcf300031c00c700f1
noncomputable def c1280tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c1280tlll c1280tllr
noncomputable def c1280tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0fcf003300fcff3f2ccfc8f3f2000cfc3f2c0fc8c3f2f03c800f2c03c8c0f200fc833f2
noncomputable def c1280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c1280tll c1280tlr
noncomputable def c1280trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3003c000fc003cfff30ffcf3ff3fffcccff303fcf0ff33cfcfc3f30cfcf33f3fcfcfcff3
noncomputable def c1280trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfff3f3fcf3ff3fcfcfc3f3ccfcf0ff3fc3cfc0f3cc3cff033c00cfc033cc0cf00f3c0fcf
noncomputable def c1280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245775) c1280trl c1280trr
noncomputable def c1280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c1280tl c1280tr
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1280t⟩
theorem c1280tlll_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280tlll.values = true := by
  decide +kernel
theorem c1280tllr_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280tllr.values = true := by
  decide +kernel
theorem c1280tll_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c1280tlll c1280tllr (by decide +kernel) c1280tlll_closed c1280tllr_closed
theorem c1280tlr_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280tlr.values = true := by
  decide +kernel
theorem c1280tl_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c1280tll c1280tlr (by decide +kernel) c1280tll_closed c1280tlr_closed
theorem c1280trl_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280trl.values = true := by
  decide +kernel
theorem c1280trr_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280trr.values = true := by
  decide +kernel
theorem c1280tr_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245775) c1280trl c1280trr (by decide +kernel) c1280trl_closed c1280trr_closed
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c1280tl c1280tr (by decide +kernel) c1280tl_closed c1280tr_closed
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 5827191287
noncomputable def c1281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf2c0f40f2c3c8031c0c4ccc0000c00f33003d
noncomputable def c1281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3c00fc03cff30fcf3f3ffcc0cf
noncomputable def c1281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1281tl c1281tr
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1281t⟩
theorem c1281tl_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tl.values = true := by
  decide +kernel
theorem c1281tr_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tr.values = true := by
  decide +kernel
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1281tl c1281tr (by decide +kernel) c1281tl_closed c1281tr_closed
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 8387055287
noncomputable def c1282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c0f20fcc0310000c00333000d
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1282t⟩
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282t.values = true := by
  decide +kernel
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 8387063287
noncomputable def c1283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c0f20fcc0310000c00333000d
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1283t⟩
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283t.values = true := by
  decide +kernel
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 8387071287
noncomputable def c1284tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3430cc000c4300c000003000cc003300c
noncomputable def c1284tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003cc0f300fccc033000cb0032003c800f3
noncomputable def c1284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c1284tl c1284tr
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c1284t⟩
theorem c1284tl_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284tl.values = true := by
  decide +kernel
theorem c1284tr_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284tr.values = true := by
  decide +kernel
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c1284tl c1284tr (by decide +kernel) c1284tl_closed c1284tr_closed
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 8387079287
noncomputable def c1285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f03c80330fcc0310000c00333000d
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1285t⟩
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285t.values = true := by
  decide +kernel
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 8387095287
noncomputable def c1286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c0f20fcc0310000c00333000d
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1286t⟩
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286t.values = true := by
  decide +kernel
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 8387103287
noncomputable def c1287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c0f20fcc0310000c00333000d
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1287t⟩
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287t.values = true := by
  decide +kernel
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 8387111287
noncomputable def c1288tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x34c00d000c43c0c0c3300c31cc3000300ccc033000000003000cf000300c
noncomputable def c1288tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc0f0033c03f330ccc00f33003c00f2300cc303230c3400320f0c8cc33
noncomputable def c1288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c1288tl c1288tr
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c1288t⟩
theorem c1288tl_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tl.values = true := by
  decide +kernel
theorem c1288tr_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tr.values = true := by
  decide +kernel
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c1288tl c1288tr (by decide +kernel) c1288tl_closed c1288tr_closed
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 8387119287
noncomputable def c1289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f03c80330fcc0310000c00333000d
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1289t⟩
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289t.values = true := by
  decide +kernel
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 8387135287
noncomputable def c1290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c0f20fcc0310000c00333003d
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1290t⟩
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290t.values = true := by
  decide +kernel
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 8387151287
noncomputable def c1291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330f033c3f33cc80f2c03c03100f43000000c003330c32
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1291t⟩
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291t.values = true := by
  decide +kernel
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 8387159287
noncomputable def c1292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3c03cc33f0f40f2f0cc03100f7c000000c003330c3d
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1292t⟩
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292t.values = true := by
  decide +kernel
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 8387175287
noncomputable def c1293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fcc3c03d03c83f333300310000c000300331
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1293t⟩
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293t.values = true := by
  decide +kernel
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 8387183287
noncomputable def c1294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf0fcc0f20fcb00f03c4fcc00c4f000000c00333003d
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1294t⟩
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294t.values = true := by
  decide +kernel
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 8387191287
noncomputable def c1295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c0f20fcc0310000c00333003d
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1295t⟩
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295t.values = true := by
  decide +kernel
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 8387199287
noncomputable def c1296tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f430cc000c4003d0c030f00c000003000cc003f00c
noncomputable def c1296tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00f3c3cff0f300fcc00f3003c8c033f00cc30f3
noncomputable def c1296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c1296tl c1296tr
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1296t⟩
theorem c1296tl_closed : every (GhostNGram.checkLocal c1296M c1296S 2) c1296tl.values = true := by
  decide +kernel
theorem c1296tr_closed : every (GhostNGram.checkLocal c1296M c1296S 2) c1296tr.values = true := by
  decide +kernel
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 2) c1296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c1296tl c1296tr (by decide +kernel) c1296tl_closed c1296tr_closed
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 9679847287
noncomputable def c1297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f03383f3003cc310000ccc00c40f2
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1297t⟩
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297t.values = true := by
  decide +kernel
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 9686247287
noncomputable def c1298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3c0ce0fcf00f00c4c31000030033300f2
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1298t⟩
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298t.values = true := by
  decide +kernel
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 9689447287
noncomputable def c1299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3c0ce0fcf00f30c43310000ccc00c40f2
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1299t⟩
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299t.values = true := by
  decide +kernel
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 9718247287
noncomputable def c1300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf0fcc0f203fb00f0cc403130c4ccc00003c03f30f31
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1300t⟩
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300t.values = true := by
  decide +kernel
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 9721447287
noncomputable def c1301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf0fcc3f203fb00f0fc4c313cc4fcc0000ccc00c40f2
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1301t⟩
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301t.values = true := by
  decide +kernel
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 9724647287
noncomputable def c1302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03c0fe0fcf30f03c8c313cc4fcc0000ccc00c43f2
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1302t⟩
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302t.values = true := by
  decide +kernel
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 9727847287
noncomputable def c1303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c0fe0fccc310000ccc00c40f2
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1303t⟩
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303t.values = true := by
  decide +kernel
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 10947055287
noncomputable def c1304tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c030300ccc030c00000030000cc0033c00
noncomputable def c1304tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf03333c0cc0333cc0c030330c0c330303c0
noncomputable def c1304tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212736) c1304tlll c1304tllr
noncomputable def c1304tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c34cc0d30c34cf31330c4c3313003400310f3333ccc0c333330c0fc333f0ccc330c031
noncomputable def c1304tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c1304tll c1304tlr
noncomputable def c1304trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330cf3cf2300cf30f2003c830f20f3c83f32cccc80f3200ccb30320f0cb3c320cccb3f32
noncomputable def c1304trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30f3ccccf00f3cc0cf33c3c00cf0333ccc0f30fccc00f333cccf33303cc0cf300fccc30f
noncomputable def c1304tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49971) c1304trl c1304trr
noncomputable def c1304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1304tl c1304tr
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1304t⟩
theorem c1304tlll_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tlll.values = true := by
  decide +kernel
theorem c1304tllr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tllr.values = true := by
  decide +kernel
theorem c1304tll_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212736) c1304tlll c1304tllr (by decide +kernel) c1304tlll_closed c1304tllr_closed
theorem c1304tlr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tlr.values = true := by
  decide +kernel
theorem c1304tl_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c1304tll c1304tlr (by decide +kernel) c1304tll_closed c1304tlr_closed
theorem c1304trl_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304trl.values = true := by
  decide +kernel
theorem c1304trr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304trr.values = true := by
  decide +kernel
theorem c1304tr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49971) c1304trl c1304trr (by decide +kernel) c1304trl_closed c1304trr_closed
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1304tl c1304tr (by decide +kernel) c1304tl_closed c1304tr_closed
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 10947071287
noncomputable def c1305tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3330c0c333300ccf030330cccc0330c0000033000cf0033cc0
noncomputable def c1305tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c320f0cb00320c0cb303230034cc0d0f3333ccc000c4c30d
noncomputable def c1305tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c1305tll c1305tlr
noncomputable def c1305trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc333303cf0cf2300cccc33cccc800f200ccb03320cccb00f2
noncomputable def c1305trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333c00cf3033c0ccf3003ccc0f333cc03f330fccc30f
noncomputable def c1305tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c1305trl c1305trr
noncomputable def c1305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c1305tl c1305tr
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c1305t⟩
theorem c1305tll_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305tll.values = true := by
  decide +kernel
theorem c1305tlr_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305tlr.values = true := by
  decide +kernel
theorem c1305tl_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c1305tll c1305tlr (by decide +kernel) c1305tll_closed c1305tlr_closed
theorem c1305trl_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305trl.values = true := by
  decide +kernel
theorem c1305trr_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305trr.values = true := by
  decide +kernel
theorem c1305tr_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c1305trl c1305trr (by decide +kernel) c1305trl_closed c1305trr_closed
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c1305tl c1305tr (by decide +kernel) c1305tl_closed c1305tr_closed
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 10947079287
noncomputable def c1306tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa528000a8d6599000aa6500000008a0732a0002a359528000a8d4004804591c001307da4729468000100000000004025468000100ccb2000142132c805093c
noncomputable def c1306tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x25990002cc30264283f36c09900028170000283ec9f32a00006ab0000fb1d20e54a000068b000107d8e0800480507ca0000229d20e94a000068b
noncomputable def c1306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283522) c1306tl c1306tr
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x20fb0050141e01140010000), (unpackWindows 8 3 5 0x4cb34a5254a6654966404c80048000), c1306t⟩
theorem c1306tl_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tl.values = true := by
  decide +kernel
theorem c1306tr_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tr.values = true := by
  decide +kernel
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283522) c1306tl c1306tr (by decide +kernel) c1306tl_closed c1306tr_closed
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 10947095287
noncomputable def c1307tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf03330c0cf303300c0f0033c00000003000cc0033300
noncomputable def c1307tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303230034cc0d30c340031ccc3030cc0f330000d
noncomputable def c1307tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c1307tll c1307tlr
noncomputable def c1307trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303ccc033330ccc3330cccb33320f0cb3c3200cc800f2
noncomputable def c1307trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccf0033cc0cf0333ccc0f333cc03f33003cc30f
noncomputable def c1307tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c1307trl c1307trr
noncomputable def c1307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1307tl c1307tr
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c1307t⟩
theorem c1307tll_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tll.values = true := by
  decide +kernel
theorem c1307tlr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tlr.values = true := by
  decide +kernel
theorem c1307tl_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c1307tll c1307tlr (by decide +kernel) c1307tll_closed c1307tlr_closed
theorem c1307trl_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307trl.values = true := by
  decide +kernel
theorem c1307trr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307trr.values = true := by
  decide +kernel
theorem c1307tr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c1307trl c1307trr (by decide +kernel) c1307trl_closed c1307trr_closed
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1307tl c1307tr (by decide +kernel) c1307tl_closed c1307tr_closed
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 10947111287
noncomputable def c1308tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330ccf303300ccf0333300000033000cf00330c0
noncomputable def c1308tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3230c343032cc0c8c00d0c3303ccc000c4cc0d
noncomputable def c1308tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c1308tll c1308tlr
noncomputable def c1308trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3330ccc333303cc00f200cc83332cccc8c033
noncomputable def c1308trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3333cc0cf0333cc30f00fccc00f3303c00cf
noncomputable def c1308tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c1308trl c1308trr
noncomputable def c1308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c1308tl c1308tr
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c1308t⟩
theorem c1308tll_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tll.values = true := by
  decide +kernel
theorem c1308tlr_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tlr.values = true := by
  decide +kernel
theorem c1308tl_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c1308tll c1308tlr (by decide +kernel) c1308tll_closed c1308tlr_closed
theorem c1308trl_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308trl.values = true := by
  decide +kernel
theorem c1308trr_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308trr.values = true := by
  decide +kernel
theorem c1308tr_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c1308trl c1308trr (by decide +kernel) c1308trl_closed c1308trr_closed
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c1308tl c1308tr (by decide +kernel) c1308tl_closed c1308tr_closed
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 10947119287
noncomputable def c1309tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0ccf030300ccc3033cc0cc030fc00ccc00f000000033000cf000f300
noncomputable def c1309tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x320c0cb3c0d330343c0d30c34c00d0c0343cccccc3030cc000c7300d
noncomputable def c1309tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c1309tll c1309tlr
noncomputable def c1309trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c3330ccccc330c0cf30330f0cf3332003c803320f0cb3c320ccc8c033
noncomputable def c1309trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333ccccf30c3c00cf3033c000f3003cccf3303cc0cf300fcccc0f
noncomputable def c1309tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c1309trl c1309trr
noncomputable def c1309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1309tl c1309tr
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c1309t⟩
theorem c1309tll_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309tll.values = true := by
  decide +kernel
theorem c1309tlr_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309tlr.values = true := by
  decide +kernel
theorem c1309tl_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c1309tll c1309tlr (by decide +kernel) c1309tll_closed c1309tlr_closed
theorem c1309trl_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309trl.values = true := by
  decide +kernel
theorem c1309trr_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309trr.values = true := by
  decide +kernel
theorem c1309tr_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c1309trl c1309trr (by decide +kernel) c1309trl_closed c1309trr_closed
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1309tl c1309tr (by decide +kernel) c1309tl_closed c1309tr_closed
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 10947135287
noncomputable def c1310tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330ccf303300ccf0333300000033000cf00330c0
noncomputable def c1310tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3230cf43032cc0c8c03d0c3303ccc000c4cc3d
noncomputable def c1310tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c1310tll c1310tlr
noncomputable def c1310trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3330ccc333303cc00f200cc83332cccc8c033
noncomputable def c1310trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3333cc0cf0333cc30f00fccc00f3303c00cf
noncomputable def c1310tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c1310trl c1310trr
noncomputable def c1310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c1310tl c1310tr
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c1310t⟩
theorem c1310tll_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tll.values = true := by
  decide +kernel
theorem c1310tlr_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tlr.values = true := by
  decide +kernel
theorem c1310tl_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c1310tll c1310tlr (by decide +kernel) c1310tll_closed c1310tlr_closed
theorem c1310trl_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310trl.values = true := by
  decide +kernel
theorem c1310trr_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310trr.values = true := by
  decide +kernel
theorem c1310tr_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c1310trl c1310trr (by decide +kernel) c1310trl_closed c1310trr_closed
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c1310tl c1310tr (by decide +kernel) c1310tl_closed c1310tr_closed
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 10947151287
noncomputable def c1311tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0cccc303f0ccf0333fc0cc030330ccf3033f00cc3033c00000033000ccc0333c0
noncomputable def c1311tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0cb3c320c0c8c33d33cf73032300f73fcc000c73ccccc3303cccccf30cc3d
noncomputable def c1311tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c1311tll c1311tlr
noncomputable def c1311trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cccc0f3330cf3ff2300ccc333cf3c800f2cc3c83f320cccb3332cfccb33f2
noncomputable def c1311trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f3ccfcf0333c00cf3033ccccf30c3cc00f3303cc3f3333cc03f333fcccf0f
noncomputable def c1311tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c1311trl c1311trr
noncomputable def c1311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1311tl c1311tr
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1311t⟩
theorem c1311tll_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tll.values = true := by
  decide +kernel
theorem c1311tlr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tlr.values = true := by
  decide +kernel
theorem c1311tl_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c1311tll c1311tlr (by decide +kernel) c1311tll_closed c1311tlr_closed
theorem c1311trl_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311trl.values = true := by
  decide +kernel
theorem c1311trr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311trr.values = true := by
  decide +kernel
theorem c1311tr_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c1311trl c1311trr (by decide +kernel) c1311trl_closed c1311trr_closed
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 2) c1311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1311tl c1311tr (by decide +kernel) c1311tl_closed c1311tr_closed
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
noncomputable def c1312M : Machine 4 := unpackMachine4 10947159287
noncomputable def c1312tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xad6a000aad6599000aae500000008a0732a8002ab5956a000aad4004804591c001307da472b568000100000000004025568000100ccb2000142132c805093c
noncomputable def c1312tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x25990002cc30264283f36c09900028170000283ec9f32a80006ab0000fb1d20e55a800068b000107d8e0800480507ca0000229d20eb5a800068b
noncomputable def c1312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283522) c1312tl c1312tr
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x20fb0050141e01140010000), (unpackWindows 8 3 5 0x4cb35ad655ae655966404c80048000), c1312t⟩
theorem c1312tl_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312tl.values = true := by
  decide +kernel
theorem c1312tr_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312tr.values = true := by
  decide +kernel
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 2) c1312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283522) c1312tl c1312tr (by decide +kernel) c1312tl_closed c1312tr_closed
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 10947175287
noncomputable def c1313tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300ccf0300cc00f3033cc0ccc0030c0000033000cf00330c0
noncomputable def c1313tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c8cc3d00cf4c33d000c40331ccc3030cc0f330c03d
noncomputable def c1313tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c1313tll c1313tlr
noncomputable def c1313trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ccc0cf2300cccc330cccb33320f0cb3c3200cc800f2
noncomputable def c1313trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333c00cf3033c0ccf3003ccc0f033ccccf300fccc30f
noncomputable def c1313tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c1313trl c1313trr
noncomputable def c1313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1313tl c1313tr
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c1313t⟩
theorem c1313tll_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313tll.values = true := by
  decide +kernel
theorem c1313tlr_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313tlr.values = true := by
  decide +kernel
theorem c1313tl_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c1313tll c1313tlr (by decide +kernel) c1313tll_closed c1313tlr_closed
theorem c1313trl_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313trl.values = true := by
  decide +kernel
theorem c1313trr_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313trr.values = true := by
  decide +kernel
theorem c1313tr_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c1313trl c1313trr (by decide +kernel) c1313trl_closed c1313trr_closed
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1313tl c1313tr (by decide +kernel) c1313tl_closed c1313tr_closed
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 10947191287
noncomputable def c1314tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc333f0c0cc33300ccf033330ccf3033f00cc3033c00000033000ccc0333c0
noncomputable def c1314tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c3200ccb303233cf430320f0c8c03d330f73ccccc3303ccc000c4c33d
noncomputable def c1314tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c1314tll c1314tlr
noncomputable def c1314trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cccc0f3330cf3cf2300ccc333cc3c800f20c3c83f32cccc80f32cfcc83cf2
noncomputable def c1314trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf30f3c0ccf0033cc0cf3333ccc0f30c3cc3f3333cc03f33003ccf0f
noncomputable def c1314tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c1314trl c1314trr
noncomputable def c1314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1314tl c1314tr
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1314t⟩
theorem c1314tll_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314tll.values = true := by
  decide +kernel
theorem c1314tlr_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314tlr.values = true := by
  decide +kernel
theorem c1314tl_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c1314tll c1314tlr (by decide +kernel) c1314tll_closed c1314tlr_closed
theorem c1314trl_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314trl.values = true := by
  decide +kernel
theorem c1314trr_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314trr.values = true := by
  decide +kernel
theorem c1314tr_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c1314trl c1314trr (by decide +kernel) c1314trl_closed c1314trr_closed
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1314tl c1314tr (by decide +kernel) c1314tl_closed c1314tr_closed
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
noncomputable def c1315M : Machine 4 := unpackMachine4 10947199287
noncomputable def c1315tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb76c002b3d400000453828c68000b2d6dd8800aa6400000008a07b1a0002cb58c62000a990004c9fab1c4dba014acf3b6e800050800000000402346800010000120116c73b188002a64
noncomputable def c1315tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x136e81598db026c293fbafb1880598d3b76c000bb2e31880598d3b762016634c09b00029170000293f49c0003f4748300120149f6800008a74838c680001a2fb1a00006ab
noncomputable def c1315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77570946) c1315tl c1315tr
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x127e80290a4f001401140010000), (unpackWindows 10 3 5 0x136edbb6026dd8d231a5bb1ec6318c40048000), c1315t⟩
theorem c1315tl_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tl.values = true := by
  decide +kernel
theorem c1315tr_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tr.values = true := by
  decide +kernel
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77570946) c1315tl c1315tr (by decide +kernel) c1315tl_closed c1315tr_closed
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 12227095287
noncomputable def c1316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3c03c03330340f230ccccc00c7c000000c00003000d
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1316t⟩
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316t.values = true := by
  decide +kernel
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 12227103287
noncomputable def c1317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c0f230cc3f300c400d0003c003330c0d
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1317t⟩
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317t.values = true := by
  decide +kernel
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 12227175287
noncomputable def c1318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc40cc33300313c03f000000c00f0000c0
noncomputable def c1318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f003f00f0c3cc3330f40f200cc3f3
noncomputable def c1318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1318tl c1318tr
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1318t⟩
theorem c1318tl_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tl.values = true := by
  decide +kernel
theorem c1318tr_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tr.values = true := by
  decide +kernel
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1318tl c1318tr (by decide +kernel) c1318tl_closed c1318tr_closed
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 12227183287
noncomputable def c1319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4fcc00c43f1f303fc00003c00fc00ccc
noncomputable def c1319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cf30ccf3303f40f20fc83f3
noncomputable def c1319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1319tl c1319tr
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1319t⟩
theorem c1319tl_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319tl.values = true := by
  decide +kernel
theorem c1319tr_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319tr.values = true := by
  decide +kernel
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1319tl c1319tr (by decide +kernel) c1319tl_closed c1319tr_closed
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 14787055287
noncomputable def c1320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c800dc0340f2f3300310000c003333031
noncomputable def c1320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfff3fcfff3f3c83f3cfcf03f
noncomputable def c1320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1320tl c1320tr
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1320t⟩
theorem c1320tl_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320tl.values = true := by
  decide +kernel
theorem c1320tr_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320tr.values = true := by
  decide +kernel
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1320tl c1320tr (by decide +kernel) c1320tl_closed c1320tr_closed
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
noncomputable def c1321M : Machine 4 := unpackMachine4 14787095287
noncomputable def c1321t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300fcc00d003c803f30c3300031000003000cc000000d
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1321t⟩
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321t.values = true := by
  decide +kernel
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
noncomputable def c1322M : Machine 4 := unpackMachine4 14787111287
noncomputable def c1322tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xdf330031c0c7c0c0000c003030ccc
noncomputable def c1322tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cb0f233cbc3200cb03230c80f2
noncomputable def c1322tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1322tll c1322tlr
noncomputable def c1322trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcf303cf0f333cc3f3
noncomputable def c1322trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c1322tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c1322trl c1322trr
noncomputable def c1322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1322tl c1322tr
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1322t⟩
theorem c1322tll_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tll.values = true := by
  decide +kernel
theorem c1322tlr_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tlr.values = true := by
  decide +kernel
theorem c1322tl_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1322tll c1322tlr (by decide +kernel) c1322tll_closed c1322tlr_closed
theorem c1322trl_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322trl.values = true := by
  decide +kernel
theorem c1322trr_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322trr.values = true := by
  decide +kernel
theorem c1322tr_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c1322trl c1322trr (by decide +kernel) c1322trl_closed c1322trr_closed
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1322tl c1322tr (by decide +kernel) c1322tl_closed c1322tr_closed
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 14787175287
noncomputable def c1323tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccc0f3033cc00c33330c00000330000c3000cc0
noncomputable def c1323tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33f033c803f3300fcc33d00cc4c03d00cf400f2
noncomputable def c1323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1323tl c1323tr
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1323t⟩
theorem c1323tl_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323tl.values = true := by
  decide +kernel
theorem c1323tr_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323tr.values = true := by
  decide +kernel
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1323tl c1323tr (by decide +kernel) c1323tl_closed c1323tr_closed
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 14787191287
noncomputable def c1324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c803dc0f40f2f3300310000c003333031
noncomputable def c1324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfff3fcfff3f3c83f3cfcf03f
noncomputable def c1324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1324tl c1324tr
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1324t⟩
theorem c1324tl_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tl.values = true := by
  decide +kernel
theorem c1324tr_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tr.values = true := by
  decide +kernel
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1324tl c1324tr (by decide +kernel) c1324tl_closed c1324tr_closed
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 16079847287
noncomputable def c1325tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf03c800cec03cb3031003c8c0f2c00c7f0cc000c730cc0000030cc3c3303031
noncomputable def c1325tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300ffc03f000fcf3f3fcfcf003f0cfccc3f3f0fcc03f33033bc0cec0fcf33f3
noncomputable def c1325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c1325tl c1325tr
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1325t⟩
theorem c1325tl_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325tl.values = true := by
  decide +kernel
theorem c1325tr_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325tr.values = true := by
  decide +kernel
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c1325tl c1325tr (by decide +kernel) c1325tl_closed c1325tr_closed
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 16089447287
noncomputable def c1326tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf1ccfc433310fcc730f1000c730310000030cc0f3300331
noncomputable def c1326tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cfc03f3300fcc33f03338c3ce003c80cf230338cfce
noncomputable def c1326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c1326tl c1326tr
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1326t⟩
theorem c1326tl_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326tl.values = true := by
  decide +kernel
theorem c1326tr_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326tr.values = true := by
  decide +kernel
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c1326tl c1326tr (by decide +kernel) c1326tl_closed c1326tr_closed
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 16111847287
noncomputable def c1327tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303fbf031003cb30310000030cc000c4f031
noncomputable def c1327tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0ff303f3c0fc03f3cc3f8f0fefc3f8c03f
noncomputable def c1327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c1327tl c1327tr
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3300), c1327t⟩
theorem c1327tl_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327tl.values = true := by
  decide +kernel
theorem c1327tr_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327tr.values = true := by
  decide +kernel
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c1327tl c1327tr (by decide +kernel) c1327tl_closed c1327tr_closed
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 16127847287
noncomputable def c1328t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c03ffcfccc03f0cfcfc0fe00fccf3f3003c80031cc0c4f0cc0000030ccfc330c0fe
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1328t⟩
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328t.values = true := by
  decide +kernel
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 17375847287
noncomputable def c1329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3383f33038cf2f3c8cce03cb03130cbccc0000ccc00c70f2
noncomputable def c1329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffc0ffc3ff3ff3cfc33fccfc03f3fcfff3c0fff3f
noncomputable def c1329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c1329tl c1329tr
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1329t⟩
theorem c1329tl_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tl.values = true := by
  decide +kernel
theorem c1329tr_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tr.values = true := by
  decide +kernel
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c1329tl c1329tr (by decide +kernel) c1329tl_closed c1329tr_closed
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 17388647287
noncomputable def c1330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f8cfef3cb0f233c8c3ef0cb03130cbccc0000ccc00c40f2
noncomputable def c1330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfff03f03fcff30fcf3f3ffcf0ff
noncomputable def c1330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1330tl c1330tr
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1330t⟩
theorem c1330tl_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330tl.values = true := by
  decide +kernel
theorem c1330tr_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330tr.values = true := by
  decide +kernel
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1330tl c1330tr (by decide +kernel) c1330tl_closed c1330tr_closed
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 17398247287
noncomputable def c1331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf203cb0f2c0c7fcc00c4c32cf33ccc0f330cc00000cc3330fcc
noncomputable def c1331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcfffc3ff03f03fc3ffffcf3f33fcfcfe30f8cfe0fcc03f
noncomputable def c1331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1331tl c1331tr
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1331t⟩
theorem c1331tl_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tl.values = true := by
  decide +kernel
theorem c1331tr_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tr.values = true := by
  decide +kernel
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1331tl c1331tr (by decide +kernel) c1331tl_closed c1331tr_closed
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 17404647287
noncomputable def c1332tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf200c703130c8fcc0000cccf333fcc
noncomputable def c1332tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fbff230fb3f233cbcf20fc8ff2
noncomputable def c1332tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1332tll c1332tlr
noncomputable def c1332trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcfffe0fcf3fe33fbcfe0ff8ffe
noncomputable def c1332trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff0ffffcf03f03fc3ff
noncomputable def c1332tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1332trl c1332trr
noncomputable def c1332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1332tl c1332tr
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1332t⟩
theorem c1332tll_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tll.values = true := by
  decide +kernel
theorem c1332tlr_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tlr.values = true := by
  decide +kernel
theorem c1332tl_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1332tll c1332tlr (by decide +kernel) c1332tll_closed c1332tlr_closed
theorem c1332trl_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332trl.values = true := by
  decide +kernel
theorem c1332trr_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332trr.values = true := by
  decide +kernel
theorem c1332tr_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1332trl c1332trr (by decide +kernel) c1332trl_closed c1332trr_closed
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1332tl c1332tr (by decide +kernel) c1332tl_closed c1332tr_closed
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 17407847287
noncomputable def c1333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f8cfec3c8cf2f3cb03130cbccc0000ccc00c40f2
noncomputable def c1333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffff0ff0fff3ffffcf03f0fcf3f33fcc0ff
noncomputable def c1333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1333tl c1333tr
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1333t⟩
theorem c1333tl_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333tl.values = true := by
  decide +kernel
theorem c1333tr_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333tr.values = true := by
  decide +kernel
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1333tl c1333tr (by decide +kernel) c1333tl_closed c1333tr_closed
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 18627175287
noncomputable def c1334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf203c8c3df0f70f200c4cccf3300cc0003c00c333031
noncomputable def c1334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ffc0ffff300ff3f3f0cc3f33fcfc3f
noncomputable def c1334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1334tl c1334tr
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1334t⟩
theorem c1334tl_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334tl.values = true := by
  decide +kernel
theorem c1334tr_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334tr.values = true := by
  decide +kernel
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1334tl c1334tr (by decide +kernel) c1334tl_closed c1334tr_closed
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 21187055287
noncomputable def c1335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303fccfc30d03c83f3333003100000c03300331
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1335t⟩
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335t.values = true := by
  decide +kernel
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 21187063287
noncomputable def c1336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff0fc830d03c83f303c4fcc00c4fc00000cc033303f1
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1336t⟩
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336t.values = true := by
  decide +kernel
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 21187071287
noncomputable def c1337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc0f20fcc0310000cc0333030d
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1337t⟩
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337t.values = true := by
  decide +kernel
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 21187079287
noncomputable def c1338tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cc3c300300ccc03030c0000003000cc00330c0
noncomputable def c1338tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c34c00d00c34000d3c3300031c00c7000d
noncomputable def c1338tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c1338tll c1338tlr
noncomputable def c1338trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3000cf0033300cf00f20cc37330d003c8c0f2
noncomputable def c1338trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00ff33f3300fcc3f3303cc03f3c0fcc33f3
noncomputable def c1338tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c1338trl c1338trr
noncomputable def c1338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c1338tl c1338tr
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30ccc00), c1338t⟩
theorem c1338tll_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tll.values = true := by
  decide +kernel
theorem c1338tlr_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tlr.values = true := by
  decide +kernel
theorem c1338tl_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c1338tll c1338tlr (by decide +kernel) c1338tll_closed c1338tlr_closed
theorem c1338trl_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338trl.values = true := by
  decide +kernel
theorem c1338trr_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338trr.values = true := by
  decide +kernel
theorem c1338tr_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c1338trl c1338trr (by decide +kernel) c1338trl_closed c1338trr_closed
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c1338tl c1338tr (by decide +kernel) c1338tl_closed c1338tr_closed
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 21187095287
noncomputable def c1339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f03c83f3c0fc0310000cc0333030d
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1339t⟩
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339t.values = true := by
  decide +kernel
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
noncomputable def c1340M : Machine 4 := unpackMachine4 21187103287
noncomputable def c1340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f03c83f3c0fc0310000cc0333030d
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1340t⟩
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340t.values = true := by
  decide +kernel
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 21187111287
noncomputable def c1341tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc00c30330c00f3033300000033000cf0033f00
noncomputable def c1341tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc0d000c40f313003430ccccf00300c0f0303ccc
noncomputable def c1341tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 960) c1341tll c1341tlr
noncomputable def c1341trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc33003c80cf2300cc0c3230c34cf0d0c0c83c32
noncomputable def c1341trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc33f33cfcc03f33ccc00f300fcccc3f
noncomputable def c1341tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49971) c1341trl c1341trr
noncomputable def c1341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c1341tl c1341tr
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1341t⟩
theorem c1341tll_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341tll.values = true := by
  decide +kernel
theorem c1341tlr_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341tlr.values = true := by
  decide +kernel
theorem c1341tl_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 960) c1341tll c1341tlr (by decide +kernel) c1341tll_closed c1341tlr_closed
theorem c1341trl_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341trl.values = true := by
  decide +kernel
theorem c1341trr_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341trr.values = true := by
  decide +kernel
theorem c1341tr_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49971) c1341trl c1341trr (by decide +kernel) c1341trl_closed c1341trr_closed
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c1341tl c1341tr (by decide +kernel) c1341tl_closed c1341tr_closed
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 21187119287
noncomputable def c1342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303fccfc0330c340f20fccccc00c4f000000c00330000d
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1342t⟩
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342t.values = true := by
  decide +kernel
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 21187135287
noncomputable def c1343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc0f20fcc0310000cc0333033d
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1343t⟩
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343t.values = true := by
  decide +kernel
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 21187151287
noncomputable def c1344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d3f300310cc4fc00000cc00f00ccc
noncomputable def c1344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f33c8ff20fcf33f
noncomputable def c1344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1344tl c1344tr
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1344t⟩
theorem c1344tl_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344tl.values = true := by
  decide +kernel
theorem c1344tr_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344tr.values = true := by
  decide +kernel
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1344tl c1344tr (by decide +kernel) c1344tl_closed c1344tr_closed
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 21187159287
noncomputable def c1345tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f7303d0c3300031f00f430c0cc300f000000033000fc000f00c
noncomputable def c1345tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccc03ffc0cc30f3cc3cfc033cc0cfc33dfc0f4033d003c8f033
noncomputable def c1345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1345tl c1345tr
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c1345t⟩
theorem c1345tl_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345tl.values = true := by
  decide +kernel
theorem c1345tr_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345tr.values = true := by
  decide +kernel
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1345tl c1345tr (by decide +kernel) c1345tl_closed c1345tr_closed
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 21187175287
noncomputable def c1346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303fccfc33d03c83f3333003100000c03300331
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1346t⟩
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346t.values = true := by
  decide +kernel
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 21187183287
noncomputable def c1347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffccff0ff0fcc0f20fcb03f03c4fcc00c4fc00000cc0333033d
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1347t⟩
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347t.values = true := by
  decide +kernel
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 21187191287
noncomputable def c1348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f03c83f3c0fc0310000cc0333033d
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1348t⟩
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348t.values = true := by
  decide +kernel
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 21187199287
noncomputable def c1349tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cf7c03d00cf40031fcc3030cc300f4330c3c033f00ccc3000000cc00030c0cc030f30c
noncomputable def c1349tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300fffcf300fcf3cf3033cc3cf33f3ccf0f30c3cf30f3303cc00f2300cfc033f03cff0f3
noncomputable def c1349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246589) c1349tl c1349tr
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1349t⟩
theorem c1349tl_closed : every (GhostNGram.checkLocal c1349M c1349S 2) c1349tl.values = true := by
  decide +kernel
theorem c1349tr_closed : every (GhostNGram.checkLocal c1349M c1349S 2) c1349tr.values = true := by
  decide +kernel
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 2) c1349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246589) c1349tl c1349tr (by decide +kernel) c1349tl_closed c1349tr_closed
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 22470247287
noncomputable def c1350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40f133c43f10f30fcc00000cc3330031
noncomputable def c1350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f0fc83ce0fcf03f
noncomputable def c1350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1350tl c1350tr
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1350t⟩
theorem c1350tl_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tl.values = true := by
  decide +kernel
theorem c1350tr_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tr.values = true := by
  decide +kernel
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1350tl c1350tr (by decide +kernel) c1350tl_closed c1350tr_closed
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
noncomputable def c1351M : Machine 4 := unpackMachine4 22479847287
noncomputable def c1351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03f0f383f303fc0f20fc4ff100c40003330fcc33c43f2
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1351t⟩
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351t.values = true := by
  decide +kernel
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 22486247287
noncomputable def c1352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0fc3ce0fcf33f3fc403133c4ccc00003003f300f2
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1352t⟩
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352t.values = true := by
  decide +kernel
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 22489447287
noncomputable def c1353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0fc3ce0fcf33f3fc433133c4fcc0000ccc00c40f2
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1353t⟩
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353t.values = true := by
  decide +kernel
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 22492647287
noncomputable def c1354tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff3033ccccf303fcccc3303ccc000003f0c0c3333ccc
noncomputable def c1354tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff10cfc733f10ffc73cf10c3c730f10f3c403f1
noncomputable def c1354tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1354tll c1354tlr
noncomputable def c1354trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc0fce33f380cf303fc803ce0fccb3f32003c8c3ce
noncomputable def c1354trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff033fcccff30ffccf3f03fcccff3300fcc0ff
noncomputable def c1354tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c1354trl c1354trr
noncomputable def c1354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c1354tl c1354tr
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1354t⟩
theorem c1354tll_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354tll.values = true := by
  decide +kernel
theorem c1354tlr_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354tlr.values = true := by
  decide +kernel
theorem c1354tl_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1354tll c1354tlr (by decide +kernel) c1354tll_closed c1354tlr_closed
theorem c1354trl_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354trl.values = true := by
  decide +kernel
theorem c1354trr_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354trr.values = true := by
  decide +kernel
theorem c1354tr_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c1354trl c1354trr (by decide +kernel) c1354trl_closed c1354trr_closed
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c1354tl c1354tr (by decide +kernel) c1354tl_closed c1354tr_closed
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 22502247287
noncomputable def c1355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc3fe0fcccf10000ccc00c40f2
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1355t⟩
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355t.values = true := by
  decide +kernel
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
noncomputable def c1356M : Machine 4 := unpackMachine4 22518247287
noncomputable def c1356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffccff0ff0fcc0f20ffb03f33c40310cc4ccc00003c03f30ff1
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1356t⟩
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356t.values = true := by
  decide +kernel
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 22521447287
noncomputable def c1357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff0fcc3f20ffb03f3fc4cf10fc4fcc0000ccc00c40f2
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1357t⟩
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357t.values = true := by
  decide +kernel
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 22524647287
noncomputable def c1358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffc3f30fc83fec0fccf13fc4fcc0000ccc00c40f2
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1358t⟩
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358t.values = true := by
  decide +kernel
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 22527847287
noncomputable def c1359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff0ff83f3c0fccf13fc4fcc0000ccc00c40f2
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1359t⟩
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359t.values = true := by
  decide +kernel
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 23747047287
noncomputable def c1360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcfff03f3fc83f3c3fc0f233c8fcc0000ccc00c43f2
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1360t⟩
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360t.values = true := by
  decide +kernel
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 25027055287
noncomputable def c1361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c8cf2c03703100340f2ff33ccc3f33c0c0000c003330031
noncomputable def c1361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ffc0ff0ffcfff3f33fcfcf3c0cccf30fcfff3
noncomputable def c1361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1361tl c1361tr
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1361t⟩
theorem c1361tl_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tl.values = true := by
  decide +kernel
theorem c1361tr_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tr.values = true := by
  decide +kernel
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1361tl c1361tr (by decide +kernel) c1361tl_closed c1361tr_closed
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 25027095287
noncomputable def c1362tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc4f00c0c330f000000003000cc000000c
noncomputable def c1362tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fc30f300fcc0033f0034300d003cbc033
noncomputable def c1362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c1362tl c1362tr
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c1362t⟩
theorem c1362tl_closed : every (GhostNGram.checkLocal c1362M c1362S 2) c1362tl.values = true := by
  decide +kernel
theorem c1362tr_closed : every (GhostNGram.checkLocal c1362M c1362S 2) c1362tr.values = true := by
  decide +kernel
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 2) c1362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c1362tl c1362tr (by decide +kernel) c1362tl_closed c1362tr_closed
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 25027111287
noncomputable def c1363tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f330fccff33c0c0000c003030ccc
noncomputable def c1363tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2f0c80f2c3cb032003700d00c8c32
noncomputable def c1363tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1363tll c1363tlr
noncomputable def c1363trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf3c0cc0f3c3cfcf3
noncomputable def c1363trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c1363tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c1363trl c1363trr
noncomputable def c1363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1363tl c1363tr
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1363t⟩
theorem c1363tll_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tll.values = true := by
  decide +kernel
theorem c1363tlr_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tlr.values = true := by
  decide +kernel
theorem c1363tl_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1363tll c1363tlr (by decide +kernel) c1363tll_closed c1363tlr_closed
theorem c1363trl_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363trl.values = true := by
  decide +kernel
theorem c1363trr_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363trr.values = true := by
  decide +kernel
theorem c1363tr_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c1363trl c1363trr (by decide +kernel) c1363trl_closed c1363trr_closed
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1363tl c1363tr (by decide +kernel) c1363tl_closed c1363tr_closed
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 25027175287
noncomputable def c1364tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300c3c0303cc0cf300fcc0cc300f0c00000330000c3000cc0
noncomputable def c1364tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03df00f43ccc000c4033103330ccccccc30f30c0c333cccc
noncomputable def c1364tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c1364tll c1364tlr
noncomputable def c1364trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0f30c3ccc033f00ccc0f3cccf400f230cf7c33d0ccf40cf2
noncomputable def c1364trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cfcc03f00cff033f0f3cf3cf3033ccccf3f33cc03f3
noncomputable def c1364tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c1364trl c1364trr
noncomputable def c1364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c1364tl c1364tr
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3f30fc300), c1364t⟩
theorem c1364tll_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364tll.values = true := by
  decide +kernel
theorem c1364tlr_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364tlr.values = true := by
  decide +kernel
theorem c1364tl_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c1364tll c1364tlr (by decide +kernel) c1364tll_closed c1364tlr_closed
theorem c1364trl_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364trl.values = true := by
  decide +kernel
theorem c1364trr_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364trr.values = true := by
  decide +kernel
theorem c1364tr_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c1364trl c1364trr (by decide +kernel) c1364trl_closed c1364trr_closed
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c1364tl c1364tr (by decide +kernel) c1364tl_closed c1364tr_closed
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 25027191287
noncomputable def c1365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c8cf2c0f703100f40f2ff33ccc3f33c0c0000c003330031
noncomputable def c1365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ffc0ff0ffcfff3f33fcfcf3c0cccf30fcfff3
noncomputable def c1365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1365tl c1365tr
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1365t⟩
theorem c1365tl_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tl.values = true := by
  decide +kernel
theorem c1365tr_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tr.values = true := by
  decide +kernel
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1365tl c1365tr (by decide +kernel) c1365tl_closed c1365tr_closed
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part083
