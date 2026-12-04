import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c1269M : Machine 4 := unpackMachine4 3880303297
noncomputable def c1269tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ff30c3103c7ccc00c0c303330fcc
noncomputable def c1269tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70fd33f4c3dcfc4ff1ffc40fd
noncomputable def c1269tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1269tll c1269tlr
noncomputable def c1269trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ecfc8ff2ffc8032cff4ffdfff43f2
noncomputable def c1269trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f00fc33cffec3f83fecffbffe
noncomputable def c1269tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1269trl c1269trr
noncomputable def c1269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1269tl c1269tr
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1269t⟩
theorem c1269tll_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269tll.values = true := by
  decide +kernel
theorem c1269tlr_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269tlr.values = true := by
  decide +kernel
theorem c1269tl_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1269tll c1269tlr (by decide +kernel) c1269tll_closed c1269tlr_closed
theorem c1269trl_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269trl.values = true := by
  decide +kernel
theorem c1269trr_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269trr.values = true := by
  decide +kernel
theorem c1269tr_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1269trl c1269trr (by decide +kernel) c1269trl_closed c1269trr_closed
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1269tl c1269tr (by decide +kernel) c1269tl_closed c1269tr_closed
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 3883503297
noncomputable def c1270tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7fcc03c70f13333ccc00c0c30f0c0fcc
noncomputable def c1270tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf3f43fdcff70fd3fc7ff103f4cfd
noncomputable def c1270tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1270tll c1270tlr
noncomputable def c1270trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbff200f8c3e0fcb3f200c8c32f0c8ff2
noncomputable def c1270trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cffffb00fc33f3fe33fbcfe0ff8ffe
noncomputable def c1270tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1270trl c1270trr
noncomputable def c1270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1270tl c1270tr
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1270t⟩
theorem c1270tll_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tll.values = true := by
  decide +kernel
theorem c1270tlr_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tlr.values = true := by
  decide +kernel
theorem c1270tl_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1270tll c1270tlr (by decide +kernel) c1270tll_closed c1270tlr_closed
theorem c1270trl_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270trl.values = true := by
  decide +kernel
theorem c1270trr_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270trr.values = true := by
  decide +kernel
theorem c1270tr_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1270trl c1270trr (by decide +kernel) c1270trl_closed c1270trr_closed
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1270tl c1270tr (by decide +kernel) c1270tl_closed c1270tr_closed
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 3893103297
noncomputable def c1271tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf330ff0ffc0cccc3c03f000c0c3003c33f0
noncomputable def c1271tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f73f13fc7ff103c70f1cf30fccff303f1
noncomputable def c1271tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1271tll c1271tlr
noncomputable def c1271trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfb3f23fcbff2fff40320ff73fd3ff43f2
noncomputable def c1271trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3fffe0ffb3fe3ffb00f
noncomputable def c1271tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1271trl c1271trr
noncomputable def c1271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1271tl c1271tr
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1271t⟩
theorem c1271tll_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271tll.values = true := by
  decide +kernel
theorem c1271tlr_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271tlr.values = true := by
  decide +kernel
theorem c1271tl_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1271tll c1271tlr (by decide +kernel) c1271tll_closed c1271tlr_closed
theorem c1271trl_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271trl.values = true := by
  decide +kernel
theorem c1271trr_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271trr.values = true := by
  decide +kernel
theorem c1271tr_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1271trl c1271trr (by decide +kernel) c1271trl_closed c1271trr_closed
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1271tl c1271tr (by decide +kernel) c1271tl_closed c1271tr_closed
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 3896303297
noncomputable def c1272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff70fd0ff7ff1cfc4ff103f70f1ff300f1f33003030c0ccc3f303f1
noncomputable def c1272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc03f0cf3ff83fecffbffe00f8ff2ffc83f2fff4032cfc80fe
noncomputable def c1272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1272tl c1272tr
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1272t⟩
theorem c1272tl_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tl.values = true := by
  decide +kernel
theorem c1272tr_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tr.values = true := by
  decide +kernel
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1272tl c1272tr (by decide +kernel) c1272tl_closed c1272tr_closed
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 3841911297
noncomputable def c1273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcb00fcfc80320fc8ff203f40f1c3c4ccc00c0c30f3330fd
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1273t⟩
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273t.values = true := by
  decide +kernel
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 3905919297
noncomputable def c1274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40f1c3c40fdc330ccc00c0c300333ccc
noncomputable def c1274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cfc3ff0c00fffc83c30fcb3f23fcb3c3
noncomputable def c1274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1274tl c1274tr
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1274t⟩
theorem c1274tl_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tl.values = true := by
  decide +kernel
theorem c1274tr_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tr.values = true := by
  decide +kernel
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1274tl c1274tr (by decide +kernel) c1274tl_closed c1274tr_closed
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 3969919297
noncomputable def c1275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c40fdc3f7ccc00c0c3033300f1
noncomputable def c1275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cfc3ff0c3c3cfc8ff2ffcb3c3
noncomputable def c1275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1275tl c1275tr
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1275t⟩
theorem c1275tl_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tl.values = true := by
  decide +kernel
theorem c1275tr_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tr.values = true := by
  decide +kernel
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1275tl c1275tr (by decide +kernel) c1275tl_closed c1275tr_closed
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 4225919297
noncomputable def c1276tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1caa8e766c0000f340dc500038e766b8000ed9d9ae0000366818000000000601ca38000180828e00006000038003714
noncomputable def c1276tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b05000399d0000000ca040004d032813b94000e675caacecd84c72aad9d9b020aab6766c082aa000e1320aacecd84c
noncomputable def c1276tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244806665920) c1276tll c1276tlr
noncomputable def c1276trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b0559b3ada00008194e08ee559b3aa2ac1401ceb6ab0500003823b953b36756b054ecd9d53b940000e080000065382
noncomputable def c1276trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1558367653701dd66cecad55859b3b2b556039d94dc0770073b2b01dc000143d558000050f01dcd9a143d5580073b2b
noncomputable def c1276tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94057475) c1276trl c1276trr
noncomputable def c1276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82631069) c1276tl c1276tr
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x36761ced66cc039cecd6cd1340c0018000), (unpackWindows 8 3 5 0x82aae55555800eeac1477280038000), c1276t⟩
theorem c1276tll_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tll.values = true := by
  decide +kernel
theorem c1276tlr_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tlr.values = true := by
  decide +kernel
theorem c1276tl_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244806665920) c1276tll c1276tlr (by decide +kernel) c1276tll_closed c1276tlr_closed
theorem c1276trl_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276trl.values = true := by
  decide +kernel
theorem c1276trr_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276trr.values = true := by
  decide +kernel
theorem c1276tr_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94057475) c1276trl c1276trr (by decide +kernel) c1276trl_closed c1276trr_closed
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82631069) c1276tl c1276tr (by decide +kernel) c1276tl_closed c1276tr_closed
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 4417919297
noncomputable def c1277tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xee5000038200000194e08ee5000389d002438d637400956358dd04ae01c6b8012bc6b1ae000000000601ca38000180000e000dc500000003281
noncomputable def c1277tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x11ac712c000470c91f01dc01c70ac0038e3863b00011c2100c0005638403002558e2ec800021084030001842100c077000050f
noncomputable def c1277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2430831538) c1277tl c1277tr
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x158e071c56351c6b1ac4038c708c21084200018000), (unpackWindows 5 3 5 0x1201dc77280038000), c1277t⟩
theorem c1277tl_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277tl.values = true := by
  decide +kernel
theorem c1277tr_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277tr.values = true := by
  decide +kernel
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2430831538) c1277tl c1277tr (by decide +kernel) c1277tl_closed c1277tr_closed
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 4545919297
noncomputable def c1278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c40fdc3f7ccc00c0c3033300f1
noncomputable def c1278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cff3ffcc3f3cfc8ff2ffcb3f3
noncomputable def c1278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1278tl c1278tr
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1278t⟩
theorem c1278tl_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tl.values = true := by
  decide +kernel
theorem c1278tr_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tr.values = true := by
  decide +kernel
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1278tl c1278tr (by decide +kernel) c1278tl_closed c1278tr_closed
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 5185767297
noncomputable def c1279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f3f23fcbff203c70f100c0cccf3303f2
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1279t⟩
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279t.values = true := by
  decide +kernel
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 5249767297
noncomputable def c1280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03c003c00cff20fcb3f2ffc80f203c70f1f3300303030ccc00c70f2
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1280t⟩
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280t.values = true := by
  decide +kernel
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 5313775297
noncomputable def c1281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fff2000f3f200c83f23fc80cd03c70f1333003030c000cf3330cd
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1281t⟩
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281t.values = true := by
  decide +kernel
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 5313783297
noncomputable def c1282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c3c400d3333ccc00c0c303030031
noncomputable def c1282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fff2000f0030fcb3f200c80f2c3c8ff2
noncomputable def c1282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1282tl c1282tr
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1282t⟩
theorem c1282tl_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tl.values = true := by
  decide +kernel
theorem c1282tr_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tr.values = true := by
  decide +kernel
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1282tl c1282tr (by decide +kernel) c1282tl_closed c1282tr_closed
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 5313799297
noncomputable def c1283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03c003003cff20fcb3f2ffcb0cdc3c40cdf33003030c0ccc03c4032
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1283t⟩
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283t.values = true := by
  decide +kernel
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 5313839297
noncomputable def c1284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3203cb0f103370cd3333ccc00c0c3030300f1
noncomputable def c1284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03c03c303cc0cf03ffc80030fcb3f23fcb003
noncomputable def c1284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1284tl c1284tr
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1284t⟩
theorem c1284tl_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284tl.values = true := by
  decide +kernel
theorem c1284tr_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284tr.values = true := by
  decide +kernel
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1284tl c1284tr (by decide +kernel) c1284tl_closed c1284tr_closed
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 5313855297
noncomputable def c1285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c4ccc00c0c303033ccc
noncomputable def c1285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c003c00cff200c83f2cfcbff2
noncomputable def c1285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1285tl c1285tr
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1285t⟩
theorem c1285tl_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tl.values = true := by
  decide +kernel
theorem c1285tr_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tr.values = true := by
  decide +kernel
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1285tl c1285tr (by decide +kernel) c1285tl_closed c1285tr_closed
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 5313879297
noncomputable def c1286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f7ccc00c0c3033300f1
noncomputable def c1286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f003c03fff20fcb3f23fc8003
noncomputable def c1286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1286tl c1286tr
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1286t⟩
theorem c1286tl_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tl.values = true := by
  decide +kernel
theorem c1286tr_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tr.values = true := by
  decide +kernel
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1286tl c1286tr (by decide +kernel) c1286tl_closed c1286tr_closed
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 5313895297
noncomputable def c1287tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ad68e7575ccb5a39d5d715050073aa001da39d5d70ed68e7575c3b9401cea81ae50073aa0000000006014838000180000e000dc532e50073aa0
noncomputable def c1287tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x72a039d6ea5ad70e75ba9cb5c39d6ea55970e75ba98290000e6740770e75ba972b239d5d7000000032817290000e674ed70e75ba9
noncomputable def c1287tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1483523708764) c1287tll c1287tlr
noncomputable def c1287trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xee54eb7cc26b953adf30b2d6ceb76ba565b3addae9cacceb76ba01db3addae8ed6ceb76ba82900000e080000065382000f3addae9ad6ceb76ba
noncomputable def c1287trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x565c01cd55ced700735576b5c01cd55f2d7007355772a0000143dae5000384f3b94000100d505000040301dc000143f2e5000384f
noncomputable def c1287tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3497528097986) c1287trl c1287trr
noncomputable def c1287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1968168764290) c1287tl c1287tr
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1cea01cc0018000), (unpackWindows 20 3 5 0x72b2e54159765ae6b5c76b80772b2dcb5ad6b4ed680ed54159729ae51dca8290e5200038000), c1287t⟩
theorem c1287tll_closed : every (GhostNGram.checkLocal c1287M c1287S 2) c1287tll.values = true := by
  decide +kernel
theorem c1287tlr_closed : every (GhostNGram.checkLocal c1287M c1287S 2) c1287tlr.values = true := by
  decide +kernel
theorem c1287tl_closed : every (GhostNGram.checkLocal c1287M c1287S 2) c1287tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1483523708764) c1287tll c1287tlr (by decide +kernel) c1287tll_closed c1287tlr_closed
theorem c1287trl_closed : every (GhostNGram.checkLocal c1287M c1287S 2) c1287trl.values = true := by
  decide +kernel
theorem c1287trr_closed : every (GhostNGram.checkLocal c1287M c1287S 2) c1287trr.values = true := by
  decide +kernel
theorem c1287tr_closed : every (GhostNGram.checkLocal c1287M c1287S 2) c1287tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3497528097986) c1287trl c1287trr (by decide +kernel) c1287trl_closed c1287trr_closed
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 2) c1287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1968168764290) c1287tl c1287tr (by decide +kernel) c1287tl_closed c1287tr_closed
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 5313903297
noncomputable def c1288tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3333cc3cf3330cc000c030300c33033cc
noncomputable def c1288tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc800fdc03f4c3f1c03c403f1c0fc7c3f1
noncomputable def c1288tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1288tll c1288tlr
noncomputable def c1288trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc8cff2f3fc80ff2c0fc8c3f2f0fcb0ff2
noncomputable def c1288trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033cc00f3033f00033ffcbfff20000f000f
noncomputable def c1288tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c1288trl c1288trr
noncomputable def c1288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1288tl c1288tr
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1288t⟩
theorem c1288tll_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tll.values = true := by
  decide +kernel
theorem c1288tlr_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tlr.values = true := by
  decide +kernel
theorem c1288tl_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1288tll c1288tlr (by decide +kernel) c1288tll_closed c1288tlr_closed
theorem c1288trl_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288trl.values = true := by
  decide +kernel
theorem c1288trr_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288trr.values = true := by
  decide +kernel
theorem c1288tr_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c1288trl c1288trr (by decide +kernel) c1288trl_closed c1288trr_closed
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1288tl c1288tr (by decide +kernel) c1288tl_closed c1288tr_closed
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 5313911297
noncomputable def c1289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fffc8003cfc80320fc8ff203f40f1c3c4ccc00c0c30f3330fd
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1289t⟩
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289t.values = true := by
  decide +kernel
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 5508967297
noncomputable def c1290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf1c330ccc00c30300333ccc
noncomputable def c1290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03ffce000c00f0f3b3cecfc8ff2ffc8fce
noncomputable def c1290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1290tl c1290tr
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1290t⟩
theorem c1290tl_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tl.values = true := by
  decide +kernel
theorem c1290tr_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tr.values = true := by
  decide +kernel
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1290tl c1290tr (by decide +kernel) c1290tl_closed c1290tr_closed
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 5518567297
noncomputable def c1291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cf1f3c43f2f3300f100c303033330f1
noncomputable def c1291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33c00fc03c0cf3f3bfceffc83cecf38003
noncomputable def c1291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1291tl c1291tr
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1291t⟩
theorem c1291tl_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291tl.values = true := by
  decide +kernel
theorem c1291tr_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291tr.values = true := by
  decide +kernel
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1291tl c1291tr (by decide +kernel) c1291tl_closed c1291tr_closed
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 5524967297
noncomputable def c1292t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c3f03c33003c03ce0f3c403f2c000c30f10f33000f133cc00030300c00f300c3300cf1
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c1292t⟩
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 2) c1292t.values = true := by
  decide +kernel
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 5534567297
noncomputable def c1293t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc0fc3c0cc00fc300c03cec000c0f030c3c430cc003c40c30000c0c030330c003f2
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c1293t⟩
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293t.values = true := by
  decide +kernel
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 5540967297
noncomputable def c1294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3c4cf1f3c7ccc00c303033300f1
noncomputable def c1294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fffe000f3fe3fcbff20ff8ffe
noncomputable def c1294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1294tl c1294tr
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1294t⟩
theorem c1294tl_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tl.values = true := by
  decide +kernel
theorem c1294tr_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tr.values = true := by
  decide +kernel
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1294tl c1294tr (by decide +kernel) c1294tl_closed c1294tr_closed
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 5550567297
noncomputable def c1295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cf1f3c43f2f3300f100c303033330f1
noncomputable def c1295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf000f00f333cffeffc83fecffbffe
noncomputable def c1295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1295tl c1295tr
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1295t⟩
theorem c1295tl_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tl.values = true := by
  decide +kernel
theorem c1295tr_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tr.values = true := by
  decide +kernel
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1295tl c1295tr (by decide +kernel) c1295tl_closed c1295tr_closed
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 5556967297
noncomputable def c1296tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x552196cf2a007765b3ca8575d96cf2a0003b6637140000000060000065b3180000e000dc500770008ca8
noncomputable def c1296tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe0465ae400000032810000d98ca05cae82d976c5520005b2a1caeb67976c82bad9e5db20ae82d976c
noncomputable def c1296tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1500822727848) c1296tlll c1296tllr
noncomputable def c1296tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3b956cefb4bae54f3bed2a4153cefb480004f2d99e00013194e08000232d99e3b953cefb4a0aa02d9dc182a8d9e7705caa02d9dc182ba0b65ae5caeb6796b982bad9e5ae5cae82d96b972a8d9e77040000065382
noncomputable def c1296tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 996644537) c1296tll c1296tlr
noncomputable def c1296trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x72a80b660ddcaa367983782a8d9e60ddcaa011983701dd96cd43e9050000b2382a804660dcee50000403eb956cb67da9055b2d9f6a4153cb67da9055b3bed23b953cb67dbae54f2d9f63b956cb67d8077000050f
noncomputable def c1296trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5520005959d54865b3567575c005959d5480008567eb940002d6e9050000b5b575d96cd59fae55b2da4fa4153cb693cee55b2da4f3b953cb693cee5232da4feb948cb693e905232da4feb953cb693e9055b2da4f
noncomputable def c1296tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244660271159) c1296trl c1296trr
noncomputable def c1296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4047297035986) c1296tl c1296tr
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x5b2d9e408c8016cb676cb6796a32d0010d98c0018000), (unpackWindows 12 3 5 0x82bae5760aa39545520aeb8077520aeb9477280038000), c1296t⟩
theorem c1296tlll_closed : every (GhostNGram.checkLocal c1296M c1296S 2) c1296tlll.values = true := by
  decide +kernel
theorem c1296tllr_closed : every (GhostNGram.checkLocal c1296M c1296S 2) c1296tllr.values = true := by
  decide +kernel
theorem c1296tll_closed : every (GhostNGram.checkLocal c1296M c1296S 2) c1296tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1500822727848) c1296tlll c1296tllr (by decide +kernel) c1296tlll_closed c1296tllr_closed
theorem c1296tlr_closed : every (GhostNGram.checkLocal c1296M c1296S 2) c1296tlr.values = true := by
  decide +kernel
theorem c1296tl_closed : every (GhostNGram.checkLocal c1296M c1296S 2) c1296tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 996644537) c1296tll c1296tlr (by decide +kernel) c1296tll_closed c1296tlr_closed
theorem c1296trl_closed : every (GhostNGram.checkLocal c1296M c1296S 2) c1296trl.values = true := by
  decide +kernel
theorem c1296trr_closed : every (GhostNGram.checkLocal c1296M c1296S 2) c1296trr.values = true := by
  decide +kernel
theorem c1296tr_closed : every (GhostNGram.checkLocal c1296M c1296S 2) c1296tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244660271159) c1296trl c1296trr (by decide +kernel) c1296trl_closed c1296trr_closed
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 2) c1296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4047297035986) c1296tl c1296tr (by decide +kernel) c1296tl_closed c1296tr_closed
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 5560167297
noncomputable def c1297tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x290ecdb376c3bbb96cddb0eeecdb376c7520005b2a21480016ca8ebbb36cddb00770008ca8775c005b2a0003cdb3714000000006000038003714000f96cdc521d70016ca8
noncomputable def c1297tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa43b36cdae4003e5b36b9000f36cdae4eeecdb36b9ebbb36cdae40000003281000136cca07aee82d976ca43b96cddb0eee82d976ca43a0b65db000065b3281
noncomputable def c1297tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4049858148204) c1297tlll c1297tllr
noncomputable def c1297tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xeba996cf70690a65b3dc1eba936cf70690a4db3dc13ba996cf707aee82d96b9a43a0b65ae400381196b9ebbb96cdae690ee5b36b93bba0b65ae4eea4db3dc1
noncomputable def c1297tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8520d9efb480775b3bed2775cd9efb4a1d7367bed27520d9efb48000366d99e00008cb66780000065382eba80b6770690a02d9dc10000d994e08077367bed2
noncomputable def c1297tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1024889560513) c1297tlrl c1297tlrr
noncomputable def c1297tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1026201171641) c1297tll c1297tlr
noncomputable def c1297trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x875d6cb67d9d485b2d9f68520d9b67d80775b2d9f6775d6cb67d9dd7366d9f6875cd9b67da1485b3bed2875d6cefb49d485b3bed201dcd9b67d9d48366d9f6
noncomputable def c1297trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xeba804660de90a0119837eba996ce0de90a65b38373ba804660dfaea4db3837a42936ce0de9050000b233b94000100c077000050f3ba936ce0dceea65b3837
noncomputable def c1297trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2287165692406) c1297trll c1297trlr
noncomputable def c1297trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x75208cb693e148232da4f01dc8cb693ddd7232da4f875c8cb693e1d7366da4f7520d9b693c077366da4feba80b660de90a02d9837775cd9b693e148366da4f
noncomputable def c1297trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7520005959e14800165678520002159ddd70016567875c005959fae50000b5ba4140002d6dd485b2da4f775d6cb693e1d75b2da4f85216cb693dd480008567
noncomputable def c1297trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32039426639) c1297trrl c1297trrr
noncomputable def c1297tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1024889559095) c1297trl c1297trr
noncomputable def c1297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2050674114258) c1297tl c1297tr
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xb6408c8016cb6736ced96a32d6cda00200018000), (unpackWindows 13 3 5 0x521debba777690a75d43ba90a41d4843ae775c03b80038000), c1297t⟩
theorem c1297tlll_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tlll.values = true := by
  decide +kernel
theorem c1297tllr_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tllr.values = true := by
  decide +kernel
theorem c1297tll_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4049858148204) c1297tlll c1297tllr (by decide +kernel) c1297tlll_closed c1297tllr_closed
theorem c1297tlrl_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tlrl.values = true := by
  decide +kernel
theorem c1297tlrr_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tlrr.values = true := by
  decide +kernel
theorem c1297tlr_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1024889560513) c1297tlrl c1297tlrr (by decide +kernel) c1297tlrl_closed c1297tlrr_closed
theorem c1297tl_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1026201171641) c1297tll c1297tlr (by decide +kernel) c1297tll_closed c1297tlr_closed
theorem c1297trll_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297trll.values = true := by
  decide +kernel
theorem c1297trlr_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297trlr.values = true := by
  decide +kernel
theorem c1297trl_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2287165692406) c1297trll c1297trlr (by decide +kernel) c1297trll_closed c1297trlr_closed
theorem c1297trrl_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297trrl.values = true := by
  decide +kernel
theorem c1297trrr_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297trrr.values = true := by
  decide +kernel
theorem c1297trr_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32039426639) c1297trrl c1297trrr (by decide +kernel) c1297trrl_closed c1297trrr_closed
theorem c1297tr_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1024889559095) c1297trl c1297trr (by decide +kernel) c1297trl_closed c1297trr_closed
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2050674114258) c1297tl c1297tr (by decide +kernel) c1297tl_closed c1297tr_closed
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 5563367297
noncomputable def c1298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f2c3c4cf1f3c4fccff30ccc00c3030f3300f1
noncomputable def c1298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfc03c0cfc33fffe000f3feffc83fe3ff800f
noncomputable def c1298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1298tl c1298tr
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1298t⟩
theorem c1298tl_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tl.values = true := by
  decide +kernel
theorem c1298tr_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tr.values = true := by
  decide +kernel
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1298tl c1298tr (by decide +kernel) c1298tl_closed c1298tr_closed
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 5566567297
noncomputable def c1299tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf10f33000f10c3c4cf30000c0c03003cc030cc
noncomputable def c1299tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c3f0fc33003f03c300fc803fec000c0fc3
noncomputable def c1299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c1299tl c1299tr
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1299t⟩
theorem c1299tl_closed : every (GhostNGram.checkLocal c1299M c1299S 2) c1299tl.values = true := by
  decide +kernel
theorem c1299tr_closed : every (GhostNGram.checkLocal c1299M c1299S 2) c1299tr.values = true := by
  decide +kernel
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 2) c1299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c1299tl c1299tr (by decide +kernel) c1299tl_closed c1299tr_closed
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 5588967297
noncomputable def c1300tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf330f30c0c330030c000c003303c030330c
noncomputable def c1300tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c800f1033c433313c0c4033130cc4f331
noncomputable def c1300tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1300tll c1300tlr
noncomputable def c1300trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f0003f000c0cce0f3c803f20c3383cce
noncomputable def c1300trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c3fccc33003f0cc33030fc0c30330cccc3
noncomputable def c1300tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196803) c1300trl c1300trr
noncomputable def c1300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c1300tl c1300tr
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c1300t⟩
theorem c1300tll_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300tll.values = true := by
  decide +kernel
theorem c1300tlr_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300tlr.values = true := by
  decide +kernel
theorem c1300tl_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1300tll c1300tlr (by decide +kernel) c1300tll_closed c1300tlr_closed
theorem c1300trl_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300trl.values = true := by
  decide +kernel
theorem c1300trr_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300trr.values = true := by
  decide +kernel
theorem c1300tr_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196803) c1300trl c1300trr (by decide +kernel) c1300trl_closed c1300trr_closed
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c1300tl c1300tr (by decide +kernel) c1300tl_closed c1300tr_closed
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 5598567297
noncomputable def c1301tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf031030c4c0310c3303ccc0c0c4fc0c0cc30f00c000c0300c0f030f30c
noncomputable def c1301tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c803f2003c830f2033c833313ccc403310f0c4fc3130cc400f1
noncomputable def c1301tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c1301tll c1301tlr
noncomputable def c1301trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c0cc3033300fcc0300c0cc003f000c3cce0c3380ccec000f0c03
noncomputable def c1301trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cc30ff330cc00f3303c0cc3c330cc0c30030f00c3f030cccc3
noncomputable def c1301tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246531) c1301trl c1301trr
noncomputable def c1301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c1301tl c1301tr
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0x3c3300), c1301t⟩
theorem c1301tll_closed : every (GhostNGram.checkLocal c1301M c1301S 2) c1301tll.values = true := by
  decide +kernel
theorem c1301tlr_closed : every (GhostNGram.checkLocal c1301M c1301S 2) c1301tlr.values = true := by
  decide +kernel
theorem c1301tl_closed : every (GhostNGram.checkLocal c1301M c1301S 2) c1301tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c1301tll c1301tlr (by decide +kernel) c1301tll_closed c1301tlr_closed
theorem c1301trl_closed : every (GhostNGram.checkLocal c1301M c1301S 2) c1301trl.values = true := by
  decide +kernel
theorem c1301trr_closed : every (GhostNGram.checkLocal c1301M c1301S 2) c1301trr.values = true := by
  decide +kernel
theorem c1301tr_closed : every (GhostNGram.checkLocal c1301M c1301S 2) c1301tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246531) c1301trl c1301trr (by decide +kernel) c1301trl_closed c1301trr_closed
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 2) c1301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c1301tl c1301tr (by decide +kernel) c1301tl_closed c1301tr_closed
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 5620967297
noncomputable def c1302tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x749f3d97ca001d270f65f282a349c3d97ca0a69470f65f280001cf643485000073d9352140000000000c0000007cf643000001c00034850000070f6561c
noncomputable def c1302tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xc5010168c001c4a1122a33d97d28450a8cf65f4a1122a30007128429a51f3d97ca0000070f64d580074400084a1142a300071284
noncomputable def c1302tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 185621993119528) c1302tlll c1302tllr
noncomputable def c1302tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x48a68001c854400073d97cf4948a8cf65f3d2542a33d97cf4948a8c001c3d2542a300070f4900000f64d140401d20002212900744001c3d2405a300070f49
noncomputable def c1302tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x70088514a0000193451c08000065f3d91e0001c070f651800000031470201668001c8545229a3d97e15150a68f65f8544000064314702
noncomputable def c1302tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 354704169574737) c1302tlrl c1302tlrr
noncomputable def c1302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1032897793) c1302tll c1302tlr
noncomputable def c1302trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x58070f6638748a01c3d98e8d228070f6639a50a01c3d98e1d22997e18daa348a65f8636a8d22807218da9a50a01c8636a0005807218da9a50a65f8636a
noncomputable def c1302trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1d27cf64a3700749f3d9283c745200001c2300749c3d928dc01d200000a0f8d22997cf6639a50a65f3d98e1d2280000200c01d270f64a0f
noncomputable def c1302trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128137764788622) c1302trll c1302trlr
noncomputable def c1302trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x748a65f3da678d228070f699da50a01c3da6700058070f699d429a3d97d43f50a68001c50fc059a0007143f48a68f65f50fc748a01c3da67
noncomputable def c1302trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xa6947cf64a7f2a349c3d929fca69470f64a7f2a349f3d929fca69400001c736942997cf699ca8d200001c735a348000071cd669400001c73
noncomputable def c1302trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 620718974032487) c1302trrl c1302trrr
noncomputable def c1302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 319519797482559) c1302trl c1302trr
noncomputable def c1302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128136084218730) c1302tl c1302tr
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 6 0xf65f00071f3d970f6597cf01c3cf64d00020f6430000c0000), (unpackWindows 16 3 6 0x168d42a348a8c059a50a69229a00058a6942a34801d200745a50a8d228748a0001c0000), c1302t⟩
theorem c1302tlll_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302tlll.values = true := by
  decide +kernel
theorem c1302tllr_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302tllr.values = true := by
  decide +kernel
theorem c1302tll_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 185621993119528) c1302tlll c1302tllr (by decide +kernel) c1302tlll_closed c1302tllr_closed
theorem c1302tlrl_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302tlrl.values = true := by
  decide +kernel
theorem c1302tlrr_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302tlrr.values = true := by
  decide +kernel
theorem c1302tlr_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 354704169574737) c1302tlrl c1302tlrr (by decide +kernel) c1302tlrl_closed c1302tlrr_closed
theorem c1302tl_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1032897793) c1302tll c1302tlr (by decide +kernel) c1302tll_closed c1302tlr_closed
theorem c1302trll_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302trll.values = true := by
  decide +kernel
theorem c1302trlr_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302trlr.values = true := by
  decide +kernel
theorem c1302trl_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128137764788622) c1302trll c1302trlr (by decide +kernel) c1302trll_closed c1302trlr_closed
theorem c1302trrl_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302trrl.values = true := by
  decide +kernel
theorem c1302trrr_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302trrr.values = true := by
  decide +kernel
theorem c1302trr_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 620718974032487) c1302trrl c1302trrr (by decide +kernel) c1302trrl_closed c1302trrr_closed
theorem c1302tr_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 319519797482559) c1302trl c1302trr (by decide +kernel) c1302trl_closed c1302trr_closed
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128136084218730) c1302tl c1302tr (by decide +kernel) c1302tl_closed c1302tr_closed
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 5630567297
noncomputable def c1303tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c43ccc000c4c0310fc30ff0c000c0300c3c03030cc
noncomputable def c1303tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf2003c830f2033c8ff3103cc4cf310fcc400f1
noncomputable def c1303tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c1303tll c1303tlr
noncomputable def c1303trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3c000cc003f000c3cfe003f830fe033f80003
noncomputable def c1303trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf33c3c00cf0333cc00f30f0fc3c30003c0f0f
noncomputable def c1303tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197571) c1303trl c1303trr
noncomputable def c1303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1303tl c1303tr
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0x3c3300), c1303t⟩
theorem c1303tll_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tll.values = true := by
  decide +kernel
theorem c1303tlr_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tlr.values = true := by
  decide +kernel
theorem c1303tl_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c1303tll c1303tlr (by decide +kernel) c1303tll_closed c1303tlr_closed
theorem c1303trl_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303trl.values = true := by
  decide +kernel
theorem c1303trr_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303trr.values = true := by
  decide +kernel
theorem c1303tr_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197571) c1303trl c1303trr (by decide +kernel) c1303trl_closed c1303trr_closed
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1303tl c1303tr (by decide +kernel) c1303tl_closed c1303tr_closed
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 5633815297
noncomputable def c1304tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c4c0cd0f3333ff00c33000f1cf3c03f30cc3c00330000c330300ccc333f0
noncomputable def c1304tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c3ccf0fc3f0f0cc3c0f0cc00fc000ccf3200fc8c03230f34cfcd30ccb00c3
noncomputable def c1304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1304tl c1304tr
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1304t⟩
theorem c1304tl_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tl.values = true := by
  decide +kernel
theorem c1304tr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tr.values = true := by
  decide +kernel
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1304tl c1304tr (by decide +kernel) c1304tl_closed c1304tr_closed
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 5633895297
noncomputable def c1305tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3af7deb986c3bdf7ae61b1ef7deb986c54940bd7321f0502f5cc8ec140bd7320077deb986c000e0bd5b00f0e8000ba054ba0002e8000380038140000000060000055b5180000eda8e050f0502f5cc8
noncomputable def c1305tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x24a90017af501e0005ebd60a90017af582a57ae76a7af85eb9da957617ae76a64a95eb9da93be17ae76a40005eada9d01e17ae76a4000000328182bb7ae61b24aedeb986c0000da8ca05ef85eb9da9
noncomputable def c1305tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1501056178284) c1305tll c1305tlr
noncomputable def c1305trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3b05573beca3c155cefb29f05573beca82bb5cedf0baf7d73b7c2575f5cedf0a4aed73b7c23bdf5cedf08003d73b7c201df5cedf0a0a90008eaa00015194e080780008eaa92a40023aa9ef7d73b7c2
noncomputable def c1305trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x15d802f55677be00bd559faf802f556792a4000157d525001795782a4000157cef802f55677c14005e55e0a902f55373c157ab655c078000050f3c14000100d525000040301e156d543fb050017957
noncomputable def c1305tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453132594890) c1305trl c1305trr
noncomputable def c1305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c1305tl c1305tr
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbd72005c17ad5b5bd5ada8c0018000), (unpackWindows 20 3 5 0x92bb05764a941525761d7c1ef81df001e0aebfaf7bdef3bde03bd525760a7c1478280038000), c1305t⟩
theorem c1305tll_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305tll.values = true := by
  decide +kernel
theorem c1305tlr_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305tlr.values = true := by
  decide +kernel
theorem c1305tl_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1501056178284) c1305tll c1305tlr (by decide +kernel) c1305tll_closed c1305tlr_closed
theorem c1305trl_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305trl.values = true := by
  decide +kernel
theorem c1305trr_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305trr.values = true := by
  decide +kernel
theorem c1305tr_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453132594890) c1305trl c1305trr (by decide +kernel) c1305trl_closed c1305trr_closed
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c1305tl c1305tr (by decide +kernel) c1305tl_closed c1305tr_closed
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 5633911297
noncomputable def c1306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fff2000f3f2c0c83f23fcb0fdc3c40fdf33003030c0ccc03c4032
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1306t⟩
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306t.values = true := by
  decide +kernel
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 5825903297
noncomputable def c1307tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3333cc3cf3330cc000c030300c33033cc
noncomputable def c1307tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc800fdc03f4c3f1c03c403f1c0fc7c3f1
noncomputable def c1307tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1307tll c1307tlr
noncomputable def c1307tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf033cc00f3033f0033fffc80033c003f3ff2f3fc83ff2c3fc8c3f2f0fc80ff233fc8fff2
noncomputable def c1307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1307tl c1307tr
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1307t⟩
theorem c1307tll_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tll.values = true := by
  decide +kernel
theorem c1307tlr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tlr.values = true := by
  decide +kernel
theorem c1307tl_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1307tll c1307tlr (by decide +kernel) c1307tll_closed c1307tlr_closed
theorem c1307tr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tr.values = true := by
  decide +kernel
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1307tl c1307tr (by decide +kernel) c1307tl_closed c1307tr_closed
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 5825911297
noncomputable def c1308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf00f3fc83f2cfcbff203f40f1c3c4ccc00c0c30f3330fd
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1308t⟩
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308t.values = true := by
  decide +kernel
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 5892967297
noncomputable def c1309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fc338033ffcb3f23fc80cec3c4c3103c4ccc00c000cf3303f2
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1309t⟩
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309t.values = true := by
  decide +kernel
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 5902567297
noncomputable def c1310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f00cc00f0338ff2ffcb0ce0fc80f1c3c7ccc00c0ccc30c73f2
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1310t⟩
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310t.values = true := by
  decide +kernel
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 5924967297
noncomputable def c1311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03c033c0cc0fe3fcbff2c3f83f203c70f1f3300303030ccc30c73f2
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1311t⟩
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311t.values = true := by
  decide +kernel
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
noncomputable def c1312M : Machine 4 := unpackMachine4 5934567297
noncomputable def c1312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f033c03f0feffc80fe00cf3f2c3c43f230c40303333ccc03c4ff2
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1312t⟩
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312t.values = true := by
  decide +kernel
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 5940967297
noncomputable def c1313tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x875dd016f976c5521d016f976ca4154000b7cc001ddd016f976c775dd016f976c000ee000b7ca83b954000b7cc00000700003714000000000018000000be5b318000007cb663714eb954000b7cc0
noncomputable def c1313tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x6cc65382000002df2d99e875ca016f9dd15520a016f9dd1000000006538200007016f96b901dca016f9dd15520900000281000000000328100000cb663281775ca016f9dd1
noncomputable def c1313tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1048148113883777) c1313tll c1313tlr
noncomputable def c1313trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x82a9000000483000ee0000050f82a902df3beaa01dca0000048372a9000000483ebbae2df3beaaa43ae2df3beaa000ee2df3beaa72a9000005ba682a9000005ba63bbae2df3beaa72a902df3beaa
noncomputable def c1313trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xa43ae000b756772a90000b75675520a00005a5f3bbae000b7567ebbae000b756701dca2df2da4f775ca00005a5feb95400000817a4154000008173b954016f9837875ca00005a5f
noncomputable def c1313tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1025395864847) c1313trl c1313trr
noncomputable def c1313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32753420622758) c1313tl c1313tr
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0x16f9000b7be5b32df2d00005cb6630000300000), (unpackWindows 19 4 5 0x5521d875dd775dd01ddda4154eb9543b95482a9072a90a43aeebbae3bbae000ee5520a875ca775ca01dca0000700000), c1313t⟩
theorem c1313tll_closed : every (GhostNGram.checkLocal c1313M c1313S 3) c1313tll.values = true := by
  decide +kernel
theorem c1313tlr_closed : every (GhostNGram.checkLocal c1313M c1313S 3) c1313tlr.values = true := by
  decide +kernel
theorem c1313tl_closed : every (GhostNGram.checkLocal c1313M c1313S 3) c1313tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1048148113883777) c1313tll c1313tlr (by decide +kernel) c1313tll_closed c1313tlr_closed
theorem c1313trl_closed : every (GhostNGram.checkLocal c1313M c1313S 3) c1313trl.values = true := by
  decide +kernel
theorem c1313trr_closed : every (GhostNGram.checkLocal c1313M c1313S 3) c1313trr.values = true := by
  decide +kernel
theorem c1313tr_closed : every (GhostNGram.checkLocal c1313M c1313S 3) c1313tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1025395864847) c1313trl c1313trr (by decide +kernel) c1313trl_closed c1313trr_closed
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 3) c1313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32753420622758) c1313tl c1313tr (by decide +kernel) c1313tl_closed c1313tr_closed
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 5944167297
noncomputable def c1314tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c4f3ccfcf3033cc000c030cccc33333cc
noncomputable def c1314tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc803f2c0fc8c3f1c03c403f1c0fc7c3f1
noncomputable def c1314tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1314tll c1314tlr
noncomputable def c1314tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf033cc00f3033f0033c03f80033c003ffff2cffc8fff2f3fc80ff2c3fc8cff20ffc800fe
noncomputable def c1314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1314tl c1314tr
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1314t⟩
theorem c1314tll_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314tll.values = true := by
  decide +kernel
theorem c1314tlr_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314tlr.values = true := by
  decide +kernel
theorem c1314tl_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1314tll c1314tlr (by decide +kernel) c1314tll_closed c1314tlr_closed
theorem c1314tr_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314tr.values = true := by
  decide +kernel
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 2) c1314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1314tl c1314tr (by decide +kernel) c1314tl_closed c1314tr_closed
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
noncomputable def c1315M : Machine 4 := unpackMachine4 5947367297
noncomputable def c1315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf00f03f8ff2ffcb0fe0fc80f1c3c7ccc00c0ccc30c73f2
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1315t⟩
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315t.values = true := by
  decide +kernel
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 5953775297
noncomputable def c1316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fff200cf3f230c83f23fc8ccd03c70f13330030f0c300cf333ccd
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1316t⟩
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316t.values = true := by
  decide +kernel
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 5953783297
noncomputable def c1317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f1c3c700d3333ccc00c3c303030031
noncomputable def c1317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fff200cf0330fcb3f230c80f2c3c8ff2
noncomputable def c1317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1317tl c1317tr
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1317t⟩
theorem c1317tl_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tl.values = true := by
  decide +kernel
theorem c1317tr_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tr.values = true := by
  decide +kernel
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1317tl c1317tr (by decide +kernel) c1317tl_closed c1317tr_closed
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
