import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c1270M : Machine 4 := unpackMachine4 20484476477
noncomputable def c1270tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x32812a3578cdb4328d5e336d02a34005e910a8cde33434ca3378cd0d328d0017a44015e0002e6354c800040c000b78cd0300005e33180000000006035450000180000a00010329978000b98
noncomputable def c1270tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbc665d1aa02f19e746500bc753a994000030201500bc75391aa000055e465119b73a754c80178bd015119b73a51aa0003ca9000a0019e8754c80067a1000a005e2f40540000302
noncomputable def c1270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73806465) c1270tl c1270tr
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x2f78cc1788000), (unpackWindows 10 3 5 0x328d151ad5339464a8ca354465002a00028000), c1270t⟩
theorem c1270tl_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tl.values = true := by
  decide +kernel
theorem c1270tr_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tr.values = true := by
  decide +kernel
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73806465) c1270tl c1270tr (by decide +kernel) c1270tl_closed c1270tr_closed
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 20503676477
noncomputable def c1271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc313030ccc3f303f000c3c30f3c3ff0
noncomputable def c1271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc03b0cecf38ffd03c43f133f7002
noncomputable def c1271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1271tl c1271tr
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1271t⟩
theorem c1271tl_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271tl.values = true := by
  decide +kernel
theorem c1271tr_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271tr.values = true := by
  decide +kernel
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1271tl c1271tr (by decide +kernel) c1271tl_closed c1271tr_closed
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 20535676477
noncomputable def c1272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c4cf130c4fccff33c31f333c0c33303f000c3c3030303cc
noncomputable def c1272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffffcffb0fe0ff83ffc0fbcfdc00bff10fc4ff133f40fe
noncomputable def c1272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1272tl c1272tr
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1272t⟩
theorem c1272tl_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tl.values = true := by
  decide +kernel
theorem c1272tr_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tr.values = true := by
  decide +kernel
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1272tl c1272tr (by decide +kernel) c1272tl_closed c1272tr_closed
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 21774076477
noncomputable def c1273tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0f103fc400f10c0c73031303c433cc3cf30300c000c0f030cc033f3cc
noncomputable def c1273tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fffc3fff033b003f00fff30fd3000bfff1cffc4fff10c3f4c0ce
noncomputable def c1273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1273tl c1273tr
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1273t⟩
theorem c1273tl_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273tl.values = true := by
  decide +kernel
theorem c1273tr_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273tr.values = true := by
  decide +kernel
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1273tl c1273tr (by decide +kernel) c1273tl_closed c1273tr_closed
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 21783676477
noncomputable def c1274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf313330fcc30c7ff000c3c30f3c0c0c
noncomputable def c1274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff0cecf3b0020fc4cfd3ff700e
noncomputable def c1274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1274tl c1274tr
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1274t⟩
theorem c1274tl_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tl.values = true := by
  decide +kernel
theorem c1274tr_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tr.values = true := by
  decide +kernel
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1274tl c1274tr (by decide +kernel) c1274tl_closed c1274tr_closed
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 21796476477
noncomputable def c1275tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf103fc7f3cc0c0c73031cc03033cc000c0f0300c030f3cc
noncomputable def c1275tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fff0ffcc0fef03f803ff0c3f730fdcffc4fff1fffc4c002
noncomputable def c1275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1275tl c1275tr
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1275t⟩
theorem c1275tl_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275tl.values = true := by
  decide +kernel
theorem c1275tr_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275tr.values = true := by
  decide +kernel
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 2) c1275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1275tl c1275tr (by decide +kernel) c1275tl_closed c1275tr_closed
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 21799676477
noncomputable def c1276tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc4f3f1fcfc433f1cc0c400f1ccfc7f3cc0cf30f3cc3c33000303c0c0300cfc3303031
noncomputable def c1276tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3ff00ffcc3ff303fcc0fef03fbc0ff3000830fdcc3f7fff1cffc4fff1cc0f7c03e
noncomputable def c1276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1276tl c1276tr
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1276t⟩
theorem c1276tl_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tl.values = true := by
  decide +kernel
theorem c1276tr_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276tr.values = true := by
  decide +kernel
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1276tl c1276tr (by decide +kernel) c1276tl_closed c1276tr_closed
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 21815676477
noncomputable def c1277tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x7e336781b2d8cd9e06c15f9e9719057c035c648ed00d71923b67a5c647e30009130014d5502c005a6b40b053c000d180000000c0001400080c8d70003462d8c00244c
noncomputable def c1277tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x23b404e37115f9db8dc6d8c03675d005a597d05f8c03675d15f0138dc4014018f2100500d54f400152c501b63a6781b000000c501000acb1404014d65f41
noncomputable def c1277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 135536435308) c1277tll c1277tlr
noncomputable def c1277trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x1f70001336b5c0004cd85200006027e39e99ed6d8e7a67b58e4000180ad8e966d817e30065e46d8cd66d810059e9adf5f8cd66d817e3a59b606d8c019791
noncomputable def c1277trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x57e99e98f8eda67a63c57cd9e98f0003552c5c0029acb178ed367a63df7299dba6b5ca676e99f70d9dba68e000d667a3827a599eb5c3676e985427a59ae
noncomputable def c1277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 22548797782) c1277trl c1277trr
noncomputable def c1277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 153385100145) c1277tl c1277tr
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 2 6 0xa6b9e9a6736735500d000), (unpackWindows 6 2 6 0x8edb637e315f005000), c1277t⟩
theorem c1277tll_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277tll.values = true := by
  decide +kernel
theorem c1277tlr_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277tlr.values = true := by
  decide +kernel
theorem c1277tl_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 135536435308) c1277tll c1277tlr (by decide +kernel) c1277tll_closed c1277tlr_closed
theorem c1277trl_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277trl.values = true := by
  decide +kernel
theorem c1277trr_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277trr.values = true := by
  decide +kernel
theorem c1277tr_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 22548797782) c1277trl c1277trr (by decide +kernel) c1277trl_closed c1277trr_closed
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 153385100145) c1277tl c1277tr (by decide +kernel) c1277tl_closed c1277tr_closed
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 23169276477
noncomputable def c1278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f083c30ff40fd33f70020cc4c0c30c4cf000c3c303fc00f1
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1278t⟩
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278t.values = true := by
  decide +kernel
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 23297276477
noncomputable def c1279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f0c0ffc008cfd0ff43c20cc4c0c30c4cf000c3c303fc00f1
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1279t⟩
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279t.values = true := by
  decide +kernel
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 23425276477
noncomputable def c1280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c4331ffc0c0c3c30cf0f3c033000c3c30fcc0ff0
noncomputable def c1280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30fff0c20f0b3c23ff700203c4cfd0ff7302
noncomputable def c1280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1280tl c1280tr
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1280t⟩
theorem c1280tl_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tl.values = true := by
  decide +kernel
theorem c1280tr_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tr.values = true := by
  decide +kernel
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1280tl c1280tr (by decide +kernel) c1280tl_closed c1280tr_closed
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 23489276477
noncomputable def c1281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c3ffc008cfd0ff43c20cc4c0c30c4cf000c3c303fc00f1
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1281t⟩
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281t.values = true := by
  decide +kernel
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 23553276477
noncomputable def c1282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c43313c33ff03030031f3c3f3033c3c3000c0c303cc0ff0
noncomputable def c1282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c30ffc3c2cc0b0c2cf08ffdc008cfd03c40fd0ff4302
noncomputable def c1282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1282tl c1282tr
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1282t⟩
theorem c1282tl_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tl.values = true := by
  decide +kernel
theorem c1282tr_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tr.values = true := by
  decide +kernel
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1282tl c1282tr (by decide +kernel) c1282tl_closed c1282tr_closed
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 23617276477
noncomputable def c1283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc4f313030f0c30c7cf03fc3f3000c3c3033c3ff0
noncomputable def c1283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c3ffcf080030c0f302c308ffd33f43fdc0083c2
noncomputable def c1283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1283tl c1283tr
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1283t⟩
theorem c1283tl_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tl.values = true := by
  decide +kernel
theorem c1283tr_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tr.values = true := by
  decide +kernel
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1283tl c1283tr (by decide +kernel) c1283tl_closed c1283tr_closed
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 23809276477
noncomputable def c1284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f083f33ff4cfd0ff70020cc4c0c30c4cf000c3c303fc00f1
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1284t⟩
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284t.values = true := by
  decide +kernel
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 24193276477
noncomputable def c1285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3ffc008cfd0ff43c20cc4c0c30c4cf000c3c303fc00f1
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1285t⟩
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285t.values = true := by
  decide +kernel
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 24257276477
noncomputable def c1286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3ffc008cfd0ff43c20cc4c0c30c4cf000c3c303fc00f1
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1286t⟩
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286t.values = true := by
  decide +kernel
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 24705276477
noncomputable def c1287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31ffc0c0c3c33f3000c3c300cc3cf0
noncomputable def c1287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc30b3c20f0f00203c4cfd3ff7302
noncomputable def c1287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1287tl c1287tr
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1287t⟩
theorem c1287tl_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tl.values = true := by
  decide +kernel
theorem c1287tr_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tr.values = true := by
  decide +kernel
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1287tl c1287tr (by decide +kernel) c1287tl_closed c1287tr_closed
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 24833276477
noncomputable def c1288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130c7ff03030f0c3cc3f3000c0c30f0c3cf0
noncomputable def c1288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30fff302c30b3c23ff700203c40fd33f4302
noncomputable def c1288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1288tl c1288tr
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1288t⟩
theorem c1288tl_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288tl.values = true := by
  decide +kernel
theorem c1288tr_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288tr.values = true := by
  decide +kernel
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1288tl c1288tr (by decide +kernel) c1288tl_closed c1288tr_closed
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 25473276477
noncomputable def c1289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3ffc008cfd0ff43c20cc4c0c30c4cf000c3c303fc00f1
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1289t⟩
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289t.values = true := by
  decide +kernel
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 20487716477
noncomputable def c1290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c43f100c703103c4c0c33300f000c0c30c3c3ccc
noncomputable def c1290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03803f003b00e303b00230080cd3fc7ff1c337c02
noncomputable def c1290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1290tl c1290tr
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1290t⟩
theorem c1290tl_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tl.values = true := by
  decide +kernel
theorem c1290tr_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tr.values = true := by
  decide +kernel
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1290tl c1290tr (by decide +kernel) c1290tl_closed c1290tr_closed
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 23047716477
noncomputable def c1291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cd00080f100c43310334ff03030f3000c0c3033c0f0c
noncomputable def c1291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc03fcf0800e0cfc0c2c30b30230083023c083c2
noncomputable def c1291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1291tl c1291tr
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1291t⟩
theorem c1291tl_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291tl.values = true := by
  decide +kernel
theorem c1291tr_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291tr.values = true := by
  decide +kernel
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1291tl c1291tr (by decide +kernel) c1291tl_closed c1291tr_closed
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 71756477
noncomputable def c1292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc4ff1c3c703103c43f1f330c0c33300f000c0c30c3c0031
noncomputable def c1292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf03fc0c303303bc0ecc0fc02003b00203370cd300b00e
noncomputable def c1292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1292tl c1292tr
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1292t⟩
theorem c1292tl_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tl.values = true := by
  decide +kernel
theorem c1292tr_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tr.values = true := by
  decide +kernel
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1292tl c1292tr (by decide +kernel) c1292tl_closed c1292tr_closed
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 135756477
noncomputable def c1293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f002300800e00c40f100c0c3030300cd
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1293t⟩
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293t.values = true := by
  decide +kernel
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 199756477
noncomputable def c1294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3343cd00c433103c4ff03030f3000c0c3033c0f0c
noncomputable def c1294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe0c0f0c20f0b3c2cc08f02c008c020c080c2
noncomputable def c1294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1294tl c1294tr
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1294t⟩
theorem c1294tl_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tl.values = true := by
  decide +kernel
theorem c1294tr_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tr.values = true := by
  decide +kernel
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1294tl c1294tr (by decide +kernel) c1294tl_closed c1294tr_closed
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 391756477
noncomputable def c1295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f0c00c433133c0ff000c0c303cc0c0c
noncomputable def c1295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303c30b3c2003b3020f370023008f02
noncomputable def c1295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1295tl c1295tr
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1295t⟩
theorem c1295tl_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tl.values = true := by
  decide +kernel
theorem c1295tr_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tr.values = true := by
  decide +kernel
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1295tl c1295tr (by decide +kernel) c1295tl_closed c1295tr_closed
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 455756477
noncomputable def c1296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f0c00c433133c0ff000c0c303cc0c0c
noncomputable def c1296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303c30b3c2003b3020f370023008f02
noncomputable def c1296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1296tl c1296tr
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1296t⟩
theorem c1296tl_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tl.values = true := by
  decide +kernel
theorem c1296tr_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tr.values = true := by
  decide +kernel
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1296tl c1296tr (by decide +kernel) c1296tl_closed c1296tr_closed
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 519756477
noncomputable def c1297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f0c00c433133c0ff000c0c303cc0c0c
noncomputable def c1297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f0c2cf0800e300b3020f34002c008f02
noncomputable def c1297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1297tl c1297tr
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1297t⟩
theorem c1297tl_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297tl.values = true := by
  decide +kernel
theorem c1297tr_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297tr.values = true := by
  decide +kernel
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1297tl c1297tr (by decide +kernel) c1297tl_closed c1297tr_closed
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 583756477
noncomputable def c1298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f0c00c433133c0ff000c0c303cc0c0c
noncomputable def c1298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f3c20038003cc08f020f37002300b0c2
noncomputable def c1298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1298tl c1298tr
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1298t⟩
theorem c1298tl_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tl.values = true := by
  decide +kernel
theorem c1298tr_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tr.values = true := by
  decide +kernel
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1298tl c1298tr (by decide +kernel) c1298tl_closed c1298tr_closed
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 711756477
noncomputable def c1299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe0ccf00203343cd3008c0c00c4cf000c0c303fc00f1
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1299t⟩
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299t.values = true := by
  decide +kernel
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 775756477
noncomputable def c1300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf103340f1c3c4cf1f03003100c0c303033031
noncomputable def c1300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccfc0e0ccf333003b00ec008c02f008c0e
noncomputable def c1300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1300tl c1300tr
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1300t⟩
theorem c1300tl_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tl.values = true := by
  decide +kernel
theorem c1300tr_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tr.values = true := by
  decide +kernel
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1300tl c1300tr (by decide +kernel) c1300tl_closed c1300tr_closed
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 839756477
noncomputable def c1301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc383333008cc200380f10334c0c00c0c3000c7002
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1301t⟩
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301t.values = true := by
  decide +kernel
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 1031756477
noncomputable def c1302tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xab5d5db464e42e0002a611c980004540157576d190002d5db40c0000000060000055db180000a000103010b8000a98
noncomputable def c1302tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16b5bb795a1000aede5684055bb795a12ad6ede568400000032810151576f3c0ab455dbcf05ad1576f3c00003b63281
noncomputable def c1302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1560639550564) c1302tll c1302tlr
noncomputable def c1302trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2800662201500000c0b934000030200000332058008001575d4720001aec4a8e00159b95a3800566e51c8001575d
noncomputable def c1302trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5a380abb70c00002aedc32a380abb70cab402aee6e2a38033213968e00cc84e01500abb9b96b402aee6e
noncomputable def c1302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1222320875042) c1302trl c1302trr
noncomputable def c1302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2147511217) c1302tl c1302tr
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x55db002a0ab80030000), (unpackWindows 13 3 5 0x2d1c2a388e4d1c800105ad655ac055ad682ad002a00028000), c1302t⟩
theorem c1302tll_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302tll.values = true := by
  decide +kernel
theorem c1302tlr_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302tlr.values = true := by
  decide +kernel
theorem c1302tl_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1560639550564) c1302tll c1302tlr (by decide +kernel) c1302tll_closed c1302tlr_closed
theorem c1302trl_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302trl.values = true := by
  decide +kernel
theorem c1302trr_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302trr.values = true := by
  decide +kernel
theorem c1302tr_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1222320875042) c1302trl c1302trr (by decide +kernel) c1302trl_closed c1302trr_closed
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2147511217) c1302tl c1302tr (by decide +kernel) c1302tl_closed c1302tr_closed
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 1095756477
noncomputable def c1303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f0c00c433133c0ff000c0c303cc0c0c
noncomputable def c1303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c30b3c2003b3020f370023008f02
noncomputable def c1303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1303tl c1303tr
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1303t⟩
theorem c1303tl_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303tl.values = true := by
  decide +kernel
theorem c1303tr_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303tr.values = true := by
  decide +kernel
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1303tl c1303tr (by decide +kernel) c1303tl_closed c1303tr_closed
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 1159756477
noncomputable def c1304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10334f0c00c433133c0ff000c0c303cc0c0c
noncomputable def c1304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe0ccc0c2c30b3c20c0b302000b0023008f02
noncomputable def c1304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1304tl c1304tr
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1304t⟩
theorem c1304tl_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tl.values = true := by
  decide +kernel
theorem c1304tr_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tr.values = true := by
  decide +kernel
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1304tl c1304tr (by decide +kernel) c1304tl_closed c1304tr_closed
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 1223756477
noncomputable def c1305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10334f0c00c433133c0ff000c0c303cc0c0c
noncomputable def c1305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc00e0ccc0f33c0b0c2c008c02cc0b3c2
noncomputable def c1305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1305tl c1305tr
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1305t⟩
theorem c1305tl_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tl.values = true := by
  decide +kernel
theorem c1305tr_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tr.values = true := by
  decide +kernel
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1305tl c1305tr (by decide +kernel) c1305tl_closed c1305tr_closed
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 71836477
noncomputable def c1306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe0f0c0fdc008c02033003100c0c3030300f1
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1306t⟩
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306t.values = true := by
  decide +kernel
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 135836477
noncomputable def c1307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f002300800e00c40f100c0c3030300fd
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1307t⟩
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307t.values = true := by
  decide +kernel
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 199836477
noncomputable def c1308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30f0c00ec008c0203380f100f4c0c00c0c3000c40fd
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1308t⟩
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308t.values = true := by
  decide +kernel
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 391836477
noncomputable def c1309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4c0c3c300313cc0cf000c0c300cc0ff0
noncomputable def c1309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f0c2cf0800e300b30203f43fdc008f02
noncomputable def c1309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1309tl c1309tr
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1309t⟩
theorem c1309tl_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tl.values = true := by
  decide +kernel
theorem c1309tr_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tr.values = true := by
  decide +kernel
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1309tl c1309tr (by decide +kernel) c1309tl_closed c1309tr_closed
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 455836477
noncomputable def c1310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x383c3c0080fd0ff4c020cc4c0c00c4cf000c0c303fc00f1
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1310t⟩
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310t.values = true := by
  decide +kernel
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 519836477
noncomputable def c1311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf103f4f0c00c433133c0ff000c0c303cc0c0c
noncomputable def c1311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f0c2cf0800e0c0b302000b0023008f02
noncomputable def c1311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1311tl c1311tr
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1311t⟩
theorem c1311tl_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311tl.values = true := by
  decide +kernel
theorem c1311tr_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311tr.values = true := by
  decide +kernel
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1311tl c1311tr (by decide +kernel) c1311tl_closed c1311tr_closed
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
noncomputable def c1312M : Machine 4 := unpackMachine4 583836477
noncomputable def c1312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf103f4f0c00c433133c0ff000c0c303cc0c0c
noncomputable def c1312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c00e000c3033c0b0c2c008c02cc0b3c2
noncomputable def c1312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1312tl c1312tr
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1312t⟩
theorem c1312tl_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tl.values = true := by
  decide +kernel
theorem c1312tr_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tr.values = true := by
  decide +kernel
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1312tl c1312tr (by decide +kernel) c1312tl_closed c1312tr_closed
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 711836477
noncomputable def c1313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f703103c70f13333ccc00c0c303030031
noncomputable def c1313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c038c0e300bc02003bc0e
noncomputable def c1313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1313tl c1313tr
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1313t⟩
theorem c1313tl_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tl.values = true := by
  decide +kernel
theorem c1313tr_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tr.values = true := by
  decide +kernel
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1313tl c1313tr (by decide +kernel) c1313tl_closed c1313tr_closed
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 839836477
noncomputable def c1314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc008c02c0f40fdc3f703103c4c0c00c0c3000c70f1
noncomputable def c1314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3f3cc3f3cfccccef338c0e003b00ef038cf3
noncomputable def c1314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1314tl c1314tr
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1314t⟩
theorem c1314tl_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tl.values = true := by
  decide +kernel
theorem c1314tr_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tr.values = true := by
  decide +kernel
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1314tl c1314tr (by decide +kernel) c1314tl_closed c1314tr_closed
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
noncomputable def c1315M : Machine 4 := unpackMachine4 1031836477
noncomputable def c1315tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f700fd03fc40031003c7003d0cf303ff00c03033f0000c0303003fc03fcc
noncomputable def c1315tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff333fcc03f333f38c0f330fcc000e30338c00203ff70ffd0c008c3ce
noncomputable def c1315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197629) c1315tl c1315tr
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1315t⟩
theorem c1315tl_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tl.values = true := by
  decide +kernel
theorem c1315tr_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tr.values = true := by
  decide +kernel
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197629) c1315tl c1315tr (by decide +kernel) c1315tl_closed c1315tr_closed
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 1095836477
noncomputable def c1316tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc733cc3cf33f3cc3c333f0cc000c030300c03033cc
noncomputable def c1316tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fc40ff1c3fc4cff1ccfc4f3f1003c700f10cfc7f3f1
noncomputable def c1316tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c1316tll c1316tlr
noncomputable def c1316trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x38c0020c00b3002c00f400fdcffc4fff1fffc700fd
noncomputable def c1316trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fcc03f3c0fccc3f3f0338c0f33003bc00e3033bc0f3
noncomputable def c1316tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c1316trl c1316trr
noncomputable def c1316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1316tl c1316tr
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1316t⟩
theorem c1316tll_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316tll.values = true := by
  decide +kernel
theorem c1316tlr_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316tlr.values = true := by
  decide +kernel
theorem c1316tl_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c1316tll c1316tlr (by decide +kernel) c1316tll_closed c1316tlr_closed
theorem c1316trl_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316trl.values = true := by
  decide +kernel
theorem c1316trr_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316trr.values = true := by
  decide +kernel
theorem c1316tr_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c1316trl c1316trr (by decide +kernel) c1316trl_closed c1316trr_closed
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1316tl c1316tr (by decide +kernel) c1316tl_closed c1316tr_closed
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 1159836477
noncomputable def c1317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf103f4f0c00c433133c0ff000c0c303cc0c0c
noncomputable def c1317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe0fcf0c20f0b3c20c0b302000b0023008f02
noncomputable def c1317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1317tl c1317tr
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1317t⟩
theorem c1317tl_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tl.values = true := by
  decide +kernel
theorem c1317tr_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tr.values = true := by
  decide +kernel
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1317tl c1317tr (by decide +kernel) c1317tl_closed c1317tr_closed
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 1223836477
noncomputable def c1318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf002300800e00c40f100c0c3030300fd
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1318t⟩
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318t.values = true := by
  decide +kernel
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 142132477
noncomputable def c1319tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c40031003c4300c000c0303000cc0330c
noncomputable def c1319tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c0c0e0000cc0c23000830020cc08000e
noncomputable def c1319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1319tl c1319tr
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1319t⟩
theorem c1319tl_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319tl.values = true := by
  decide +kernel
theorem c1319tr_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319tr.values = true := by
  decide +kernel
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1319tl c1319tr (by decide +kernel) c1319tl_closed c1319tr_closed
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 142148477
noncomputable def c1320tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c4033103cc400310c0303c0c030c433f00c3c03cf00ccc000300c0c03c300fcc03ff0
noncomputable def c1320tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300c000e0000c0f0200c08c30233c08cc020c0080c02000080ccd00f340fcd300083c02
noncomputable def c1320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1320tl c1320tr
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1320t⟩
theorem c1320tl_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tl.values = true := by
  decide +kernel
theorem c1320tr_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tr.values = true := by
  decide +kernel
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1320tl c1320tr (by decide +kernel) c1320tl_closed c1320tr_closed
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
noncomputable def c1321M : Machine 4 := unpackMachine4 142156477
noncomputable def c1321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c0f002300800e00c40f100c0c3030300cd
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1321t⟩
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321t.values = true := by
  decide +kernel
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
noncomputable def c1322M : Machine 4 := unpackMachine4 142220477
noncomputable def c1322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc40f1c3c43f13333ccc00c0c303030031
noncomputable def c1322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c00f00e303bc0e300bc0203f70fdc00800e
noncomputable def c1322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1322tl c1322tr
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1322t⟩
theorem c1322tl_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tl.values = true := by
  decide +kernel
theorem c1322tr_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tr.values = true := by
  decide +kernel
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1322tl c1322tr (by decide +kernel) c1322tl_closed c1322tr_closed
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 142228477
noncomputable def c1323tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f40cfd03cc40031030c400f10c03033f00ffc03c30000c030300fcc03c0c
noncomputable def c1323tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30300c0fc233c0803c200038cc020f008300200008c002030080f02
noncomputable def c1323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1323tl c1323tr
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1323t⟩
theorem c1323tl_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323tl.values = true := by
  decide +kernel
theorem c1323tr_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323tr.values = true := by
  decide +kernel
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 2) c1323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1323tl c1323tr (by decide +kernel) c1323tl_closed c1323tr_closed
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 142236477
noncomputable def c1324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f0f002300800e00c40f100c0c3030300fd
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1324t⟩
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324t.values = true := by
  decide +kernel
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 398084477
noncomputable def c1325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3300800e03c40303033002
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1325t⟩
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325t.values = true := by
  decide +kernel
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 462132477
noncomputable def c1326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f0c00c4f3000c0c300cc0c0c
noncomputable def c1326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c00e000cf02c008c02cc0b0c2
noncomputable def c1326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1326tl c1326tr
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1326t⟩
theorem c1326tl_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326tl.values = true := by
  decide +kernel
theorem c1326tr_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326tr.values = true := by
  decide +kernel
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1326tl c1326tr (by decide +kernel) c1326tl_closed c1326tr_closed
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 462156477
noncomputable def c1327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c00e000cf02300b302c3080cd00c40f1303003030c0f303c33002
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1327t⟩
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327t.values = true := by
  decide +kernel
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 462220477
noncomputable def c1328tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c403f1000c4c031f00c430cc3c3333030000c030300c033f0cc
noncomputable def c1328tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf000300038c00ef003bc0fd3000800fd3cfc7f3f1303f43002
noncomputable def c1328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c1328tl c1328tr
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1328t⟩
theorem c1328tl_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328tl.values = true := by
  decide +kernel
theorem c1328tr_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328tr.values = true := by
  decide +kernel
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 2) c1328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c1328tl c1328tr (by decide +kernel) c1328tl_closed c1328tr_closed
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 462228477
noncomputable def c1329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0080f103f40023030f0c00c0c303cc0031
noncomputable def c1329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303cf0800e000f0c20c0b3023c083c2
noncomputable def c1329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1329tl c1329tr
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1329t⟩
theorem c1329tl_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tl.values = true := by
  decide +kernel
theorem c1329tr_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tr.values = true := by
  decide +kernel
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1329tl c1329tr (by decide +kernel) c1329tl_closed c1329tr_closed
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 462236477
noncomputable def c1330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c30038003c0080fd0ff4c020cc4c0c00c4cf000c0c303fc00f1
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1330t⟩
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330t.values = true := by
  decide +kernel
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 590084477
noncomputable def c1331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3300800e03c40303033002
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1331t⟩
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331t.values = true := by
  decide +kernel
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 718132477
noncomputable def c1332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334c0c3c300f13cc0cf000c0c300cc0ff0
noncomputable def c1332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333cf0800e00ccf02c008c02cc0b0c2
noncomputable def c1332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1332tl c1332tr
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1332t⟩
theorem c1332tl_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tl.values = true := by
  decide +kernel
theorem c1332tr_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tr.values = true := by
  decide +kernel
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1332tl c1332tr (by decide +kernel) c1332tl_closed c1332tr_closed
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 718148477
noncomputable def c1333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf34f0c03c40cd33c0ff000c0c303cc0c0c
noncomputable def c1333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf3c20038033cc08f02c008c020c0b0c2
noncomputable def c1333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1333tl c1333tr
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1333t⟩
theorem c1333tl_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333tl.values = true := by
  decide +kernel
theorem c1333tr_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333tr.values = true := by
  decide +kernel
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1333tl c1333tr (by decide +kernel) c1333tl_closed c1333tr_closed
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 718156477
noncomputable def c1334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330cccc020f370020038c0c03c4cf000c0c303fc00cd
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1334t⟩
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334t.values = true := by
  decide +kernel
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 718220477
noncomputable def c1335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc70f10fc73f13333ccc00c0c3030300f1
noncomputable def c1335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc0ef038033f00800ec3f7002300b00e
noncomputable def c1335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1335tl c1335tr
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1335t⟩
theorem c1335tl_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tl.values = true := by
  decide +kernel
theorem c1335tr_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tr.values = true := by
  decide +kernel
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1335tl c1335tr (by decide +kernel) c1335tl_closed c1335tr_closed
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 718228477
noncomputable def c1336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd0008f0c03c40fd33c0ff000c0c303cc0c0c
noncomputable def c1336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf3c200380333c0b0c23008302cc083c2
noncomputable def c1336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1336tl c1336tr
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1336t⟩
theorem c1336tl_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tl.values = true := by
  decide +kernel
theorem c1336tr_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tr.values = true := by
  decide +kernel
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1336tl c1336tr (by decide +kernel) c1336tl_closed c1336tr_closed
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 718236477
noncomputable def c1337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3002300b0f103f70fd3333ccc00c0c3030300f1
noncomputable def c1337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3f038033003b00e303b033
noncomputable def c1337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1337tl c1337tr
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1337t⟩
theorem c1337tl_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tl.values = true := by
  decide +kernel
theorem c1337tr_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tr.values = true := by
  decide +kernel
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1337tl c1337tr (by decide +kernel) c1337tl_closed c1337tr_closed
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 782132477
noncomputable def c1338tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff03c3c0fcf03cfc0f330000c0f0303f0c0ff30
noncomputable def c1338tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd0ccc43f31003c430310f030030c03c303c31
noncomputable def c1338tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c1338tll c1338tlr
noncomputable def c1338trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30203008cc020f008c0020cf343fcd000083002
noncomputable def c1338trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3303f08000e000cc0cc203c08cf020030803c2
noncomputable def c1338tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49922) c1338trl c1338trr
noncomputable def c1338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1338tl c1338tr
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1338t⟩
theorem c1338tll_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tll.values = true := by
  decide +kernel
theorem c1338tlr_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tlr.values = true := by
  decide +kernel
theorem c1338tl_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c1338tll c1338tlr (by decide +kernel) c1338tll_closed c1338tlr_closed
theorem c1338trl_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338trl.values = true := by
  decide +kernel
theorem c1338trr_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338trr.values = true := by
  decide +kernel
theorem c1338tr_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49922) c1338trl c1338trr (by decide +kernel) c1338trl_closed c1338trr_closed
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 2) c1338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1338tl c1338tr (by decide +kernel) c1338tl_closed c1338tr_closed
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 782148477
noncomputable def c1339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3303cc00ec008c020c380f13034c0c00c3c3030c4ccd
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1339t⟩
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339t.values = true := by
  decide +kernel
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
noncomputable def c1340M : Machine 4 := unpackMachine4 1038084477
noncomputable def c1340tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc4f0ccfc33000f1f03c0300c000c000f0303c030cc
noncomputable def c1340tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300333003bc00e000cc30023cfc7f3f130008000e
noncomputable def c1340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c1340tl c1340tr
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1340t⟩
theorem c1340tl_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tl.values = true := by
  decide +kernel
theorem c1340tr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tr.values = true := by
  decide +kernel
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c1340tl c1340tr (by decide +kernel) c1340tl_closed c1340tr_closed
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 1230084477
noncomputable def c1341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3003803303cf00200c0c0c03c4c02
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1341t⟩
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341t.values = true := by
  decide +kernel
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 20484477
noncomputable def c1342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x300800e03c40303033002
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1342t⟩
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342t.values = true := by
  decide +kernel
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 1303716477
noncomputable def c1343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f002300800e00c40f100c0c3030300cd
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1343t⟩
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343t.values = true := by
  decide +kernel
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 2583716477
noncomputable def c1344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f002300800e00c40f100c0c3030300cd
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1344t⟩
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344t.values = true := by
  decide +kernel
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 3863716477
noncomputable def c1345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe003c002c008c0200c40f100c0c3030300cd
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1345t⟩
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345t.values = true := by
  decide +kernel
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 7703716477
noncomputable def c1346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f002300800e00c40f100c0c3030300cd
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1346t⟩
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346t.values = true := by
  decide +kernel
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 8983716477
noncomputable def c1347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f002300800e00c40f100c0c3030300cd
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1347t⟩
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347t.values = true := by
  decide +kernel
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 10263716477
noncomputable def c1348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe003c002c008c0200c40f100c0c3030300cd
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1348t⟩
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348t.values = true := by
  decide +kernel
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 14103716477
noncomputable def c1349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff002300800e00c40f100c0c3030300cd
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1349t⟩
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349t.values = true := by
  decide +kernel
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 15383716477
noncomputable def c1350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1c0c4c3103c4c0c00c0c30f0c0031
noncomputable def c1350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff00e00fcc02c334ccdc00800e
noncomputable def c1350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1350tl c1350tr
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1350t⟩
theorem c1350tl_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tl.values = true := by
  decide +kernel
theorem c1350tr_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tr.values = true := by
  decide +kernel
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1350tl c1350tr (by decide +kernel) c1350tl_closed c1350tr_closed
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
noncomputable def c1351M : Machine 4 := unpackMachine4 16663716477
noncomputable def c1351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff002300800e00c40f100c0c3030300cd
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1351t⟩
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351t.values = true := by
  decide +kernel
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 20503716477
noncomputable def c1352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c4c313cc4fcc3030ccc00c4ff0f3c03f003c003030c3c3033c3ff0
noncomputable def c1352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03fcf3803f03ff00e300800e3f340cd33343cdc00b0ce
noncomputable def c1352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1352tl c1352tr
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1352t⟩
theorem c1352tl_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tl.values = true := by
  decide +kernel
theorem c1352tr_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tr.values = true := by
  decide +kernel
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1352tl c1352tr (by decide +kernel) c1352tl_closed c1352tr_closed
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 21783716477
noncomputable def c1353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff002300800e00c40f100c0c3030300cd
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1353t⟩
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353t.values = true := by
  decide +kernel
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 23063716477
noncomputable def c1354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x200c40f10334c0c00c0c303cc0f0c
noncomputable def c1354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc30800e00fcf023008302cc080c2
noncomputable def c1354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1354tl c1354tr
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1354t⟩
theorem c1354tl_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354tl.values = true := by
  decide +kernel
theorem c1354tr_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354tr.values = true := by
  decide +kernel
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1354tl c1354tr (by decide +kernel) c1354tl_closed c1354tr_closed
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 151756477
noncomputable def c1355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f002300800e00c40f100c0c3030300cd
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1355t⟩
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355t.values = true := by
  decide +kernel
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
noncomputable def c1356M : Machine 4 := unpackMachine4 215756477
noncomputable def c1356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x200c40f10334c0c00c0c303cc0f0c
noncomputable def c1356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f0c20038f023008302cc080c2
noncomputable def c1356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1356tl c1356tr
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1356t⟩
theorem c1356tl_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tl.values = true := by
  decide +kernel
theorem c1356tr_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tr.values = true := by
  decide +kernel
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1356tl c1356tr (by decide +kernel) c1356tl_closed c1356tr_closed
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 407756477
noncomputable def c1357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303c30800ecc0b0023008f0203c4f0c00c4f3000c0c3030300cd
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1357t⟩
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357t.values = true := by
  decide +kernel
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 471756477
noncomputable def c1358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303c30800ecc0b0023008f0203c4f0c00c4f3000c0c3030300cd
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1358t⟩
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358t.values = true := by
  decide +kernel
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 535756477
noncomputable def c1359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0f0c2003b302c008c023c080cd00c40f1303003030c0f303c30002
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1359t⟩
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359t.values = true := by
  decide +kernel
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 599756477
noncomputable def c1360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c00e000cf02300b302c3080cd00c40f1303003030c0f303c33002
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1360t⟩
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360t.values = true := by
  decide +kernel
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 727756477
noncomputable def c1361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe0ccf00203343cd3008c0c00c4cf000c0c303fc00f1
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1361t⟩
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361t.values = true := by
  decide +kernel
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 855756477
noncomputable def c1362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33403103c4c0c00c0c303cc0f0c
noncomputable def c1362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc00e0c3b0c2300b3023c08cc2
noncomputable def c1362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1362tl c1362tr
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1362t⟩
theorem c1362tl_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tl.values = true := by
  decide +kernel
theorem c1362tr_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tr.values = true := by
  decide +kernel
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1362tl c1362tr (by decide +kernel) c1362tl_closed c1362tr_closed
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 1111756477
noncomputable def c1363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333c30800ecc0b0023008f0203c4f0c00c4f3000c0c3030300cd
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1363t⟩
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363t.values = true := by
  decide +kernel
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 1175756477
noncomputable def c1364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x200c40f10334c0c00c0c303cc0f0c
noncomputable def c1364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf0c20038f023008302cc080c2
noncomputable def c1364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1364tl c1364tr
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1364t⟩
theorem c1364tl_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tl.values = true := by
  decide +kernel
theorem c1364tr_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tr.values = true := by
  decide +kernel
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1364tl c1364tr (by decide +kernel) c1364tl_closed c1364tr_closed
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 1239756477
noncomputable def c1365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300200c40f10334c0c00c0c303cc0f0c
noncomputable def c1365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cf3c2cc08f02c30800e
noncomputable def c1365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1365tl c1365tr
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1365t⟩
theorem c1365tl_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tl.values = true := by
  decide +kernel
theorem c1365tr_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tr.values = true := by
  decide +kernel
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1365tl c1365tr (by decide +kernel) c1365tl_closed c1365tr_closed
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 2583796477
noncomputable def c1366tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfdfc0c400f1cc0c7c0310c0c4f031000c7f0300c0333030000c030303c0c0c031
noncomputable def c1366tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f00fcc03cf00ff0038000e30038300f0c00bf0fd3000b30fdf03f430fd3c3f73002
noncomputable def c1366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1366tl c1366tr
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c1366t⟩
theorem c1366tl_closed : every (GhostNGram.checkLocal c1366M c1366S 2) c1366tl.values = true := by
  decide +kernel
theorem c1366tr_closed : every (GhostNGram.checkLocal c1366M c1366S 2) c1366tr.values = true := by
  decide +kernel
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 2) c1366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1366tl c1366tr (by decide +kernel) c1366tl_closed c1366tr_closed
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 3863796477
noncomputable def c1367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303f002300800e00c40f100c0c3030300fd
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1367t⟩
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367t.values = true := by
  decide +kernel
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 7703796477
noncomputable def c1368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x38c0f000b002300803103c400c00c0c3030300fd
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1368t⟩
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368t.values = true := by
  decide +kernel
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 10263796477
noncomputable def c1369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303f002300800e00c40f100c0c3030300fd
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1369t⟩
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369t.values = true := by
  decide +kernel
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 14103796477
noncomputable def c1370tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f40031003c7f030000c030303c0c0300c
noncomputable def c1370tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0fc303f3c0fc30023c3f7f0fd30008000e
noncomputable def c1370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1370tl c1370tr
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c1370t⟩
theorem c1370tl_closed : every (GhostNGram.checkLocal c1370M c1370S 2) c1370tl.values = true := by
  decide +kernel
theorem c1370tr_closed : every (GhostNGram.checkLocal c1370M c1370S 2) c1370tr.values = true := by
  decide +kernel
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 2) c1370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1370tl c1370tr (by decide +kernel) c1370tl_closed c1370tr_closed
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 15383796477
noncomputable def c1371t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0fc000e0c0fcc0023c3f7f0fd0c00800f13c0c7f0310c03000300c0c3f030000c400fd
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c1371t⟩
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 2) c1371t.values = true := by
  decide +kernel
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 20503796477
noncomputable def c1372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe30fc0fdc008c02033003100c0c3030300f1
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1372t⟩
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372t.values = true := by
  decide +kernel
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 21783796477
noncomputable def c1373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ff002300800e00c40f100c0c3030300fd
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1373t⟩
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373t.values = true := by
  decide +kernel
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 23063796477
noncomputable def c1374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00c433103c4ff000c0c3033c0c0c
noncomputable def c1374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc0cec008c0200383ce
noncomputable def c1374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1374tl c1374tr
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1374t⟩
theorem c1374tl_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tl.values = true := by
  decide +kernel
theorem c1374tr_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tr.values = true := by
  decide +kernel
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1374tl c1374tr (by decide +kernel) c1374tl_closed c1374tr_closed
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 87836477
noncomputable def c1375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe0f0c0fdc008c02033003100c0c3030300f1
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1375t⟩
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375t.values = true := by
  decide +kernel
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 151836477
noncomputable def c1376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f002300800e00c40f100c0c3030300fd
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1376t⟩
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376t.values = true := by
  decide +kernel
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 215836477
noncomputable def c1377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c0ce0f38c020ff700200380f100c43313fc003030c0cf030300fd
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1377t⟩
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377t.values = true := by
  decide +kernel
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 407836477
noncomputable def c1378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f0c00c4f3000c0c300cc0c0c
noncomputable def c1378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3c20038f02c008c02cc0b0c2
noncomputable def c1378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1378tl c1378tr
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1378t⟩
theorem c1378tl_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tl.values = true := by
  decide +kernel
theorem c1378tr_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tr.values = true := by
  decide +kernel
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1378tl c1378tr (by decide +kernel) c1378tl_closed c1378tr_closed
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 471836477
noncomputable def c1379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x383c3c0080fd0ff4c020cc4c0c00c4cf000c0c303fc00f1
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1379t⟩
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379t.values = true := by
  decide +kernel
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 535836477
noncomputable def c1380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x200c40f103f4c0c00c0c303cc0f0c
noncomputable def c1380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3c20038f023008302cc0b0c2
noncomputable def c1380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1380tl c1380tr
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1380t⟩
theorem c1380tl_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380tl.values = true := by
  decide +kernel
theorem c1380tr_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380tr.values = true := by
  decide +kernel
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1380tl c1380tr (by decide +kernel) c1380tl_closed c1380tr_closed
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 599836477
noncomputable def c1381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300200c40f103f4c0c00c0c303cc0f0c
noncomputable def c1381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0030c0f3c2cc08f02c30800e
noncomputable def c1381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1381tl c1381tr
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1381t⟩
theorem c1381tl_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tl.values = true := by
  decide +kernel
theorem c1381tr_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tr.values = true := by
  decide +kernel
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1381tl c1381tr (by decide +kernel) c1381tl_closed c1381tr_closed
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 855836477
noncomputable def c1382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f100f433d3030f0c00c0c303cc0031
noncomputable def c1382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccf0e33380f3c30800e300b3023c08c0e
noncomputable def c1382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1382tl c1382tr
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1382t⟩
theorem c1382tl_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tl.values = true := by
  decide +kernel
theorem c1382tr_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tr.values = true := by
  decide +kernel
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1382tl c1382tr (by decide +kernel) c1382tl_closed c1382tr_closed
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 1175836477
noncomputable def c1383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x200c40f103f4c0c00c0c303cc0f0c
noncomputable def c1383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f0b3c20038f023008302cc0b0c2
noncomputable def c1383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1383tl c1383tr
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1383t⟩
theorem c1383tl_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tl.values = true := by
  decide +kernel
theorem c1383tr_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tr.values = true := by
  decide +kernel
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1383tl c1383tr (by decide +kernel) c1383tl_closed c1383tr_closed
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 1239836477
noncomputable def c1384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf002300800e00c40f100c0c3030300fd
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1384t⟩
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384t.values = true := by
  decide +kernel
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 94084477
noncomputable def c1385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3300800e03c40303033002
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1385t⟩
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385t.values = true := by
  decide +kernel
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 158092477
noncomputable def c1386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x38003000b002300803103c400c00c0c3030300cd
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1386t⟩
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386t.values = true := by
  decide +kernel
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 158100477
noncomputable def c1387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe000c0cdc008c0200c40f100c0c30303000d
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1387t⟩
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387t.values = true := by
  decide +kernel
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 158108477
noncomputable def c1388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf002300800e00c40f100c0c3030300cd
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1388t⟩
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388t.values = true := by
  decide +kernel
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 158132477
noncomputable def c1389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4c0c3c300313cc0cf000c0c300cc0ff0
noncomputable def c1389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c2cf0800e300b30203343cdc008f02
noncomputable def c1389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1389tl c1389tr
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1389t⟩
theorem c1389tl_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389tl.values = true := by
  decide +kernel
theorem c1389tr_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389tr.values = true := by
  decide +kernel
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1389tl c1389tr (by decide +kernel) c1389tl_closed c1389tr_closed
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 158140477
noncomputable def c1390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x38003c0080cd0f34c020cc4c0c00c4cf000c0c303fc00f1
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1390t⟩
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390t.values = true := by
  decide +kernel
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 158148477
noncomputable def c1391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10334f0c00c433133c0ff000c0c303cc0c0c
noncomputable def c1391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c2cf0800e0c0b302000b0023008f02
noncomputable def c1391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1391tl c1391tr
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1391t⟩
theorem c1391tl_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tl.values = true := by
  decide +kernel
theorem c1391tr_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tr.values = true := by
  decide +kernel
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1391tl c1391tr (by decide +kernel) c1391tl_closed c1391tr_closed
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 158156477
noncomputable def c1392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c0f002300800e00c40f100c0c3030300cd
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1392t⟩
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392t.values = true := by
  decide +kernel
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 158172477
noncomputable def c1393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf002300800e00c40f100c0c3030300fd
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1393t⟩
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393t.values = true := by
  decide +kernel
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 158180477
noncomputable def c1394tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4f031fc0c4300c000c03030fc0c00031
noncomputable def c1394tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30020003bf0fdfc0f400fd3c3f4c002
noncomputable def c1394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1394tl c1394tr
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c1394t⟩
theorem c1394tl_closed : every (GhostNGram.checkLocal c1394M c1394S 2) c1394tl.values = true := by
  decide +kernel
theorem c1394tr_closed : every (GhostNGram.checkLocal c1394M c1394S 2) c1394tr.values = true := by
  decide +kernel
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 2) c1394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1394tl c1394tr (by decide +kernel) c1394tl_closed c1394tr_closed
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 158212477
noncomputable def c1395tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0300ff00ffc33ff000fc033f0000c03030cc0c333f0
noncomputable def c1395tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fc4c031003c4c0f10ff333fcccc33033ccccf300031
noncomputable def c1395tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208908) c1395tll c1395tlr
noncomputable def c1395trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300383002cc008000e03ff4cffd33fc400fd303f4c002
noncomputable def c1395trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f030cc0f33030fc0c300330f38cfce0000f3003
noncomputable def c1395tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c1395trl c1395trr
noncomputable def c1395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1395tl c1395tr
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1395t⟩
theorem c1395tll_closed : every (GhostNGram.checkLocal c1395M c1395S 2) c1395tll.values = true := by
  decide +kernel
theorem c1395tlr_closed : every (GhostNGram.checkLocal c1395M c1395S 2) c1395tlr.values = true := by
  decide +kernel
theorem c1395tl_closed : every (GhostNGram.checkLocal c1395M c1395S 2) c1395tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208908) c1395tll c1395tlr (by decide +kernel) c1395tll_closed c1395tlr_closed
theorem c1395trl_closed : every (GhostNGram.checkLocal c1395M c1395S 2) c1395trl.values = true := by
  decide +kernel
theorem c1395trr_closed : every (GhostNGram.checkLocal c1395M c1395S 2) c1395trr.values = true := by
  decide +kernel
theorem c1395tr_closed : every (GhostNGram.checkLocal c1395M c1395S 2) c1395tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c1395trl c1395trr (by decide +kernel) c1395trl_closed c1395trr_closed
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 2) c1395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1395tl c1395tr (by decide +kernel) c1395tl_closed c1395tr_closed
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 158220477
noncomputable def c1396tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f10cfc7c031000c4c031003c430cc3c3333030000c030300c033f0cc
noncomputable def c1396tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf003fc00c00033003bc00e0c00cc0020c008c0fdfcfc400fdf03f4000e
noncomputable def c1396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c1396tl c1396tr
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1396t⟩
theorem c1396tl_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396tl.values = true := by
  decide +kernel
theorem c1396tr_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396tr.values = true := by
  decide +kernel
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c1396tl c1396tr (by decide +kernel) c1396tl_closed c1396tr_closed
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 158228477
noncomputable def c1397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf103f4f0c00c433133c0ff000c0c303cc0c0c
noncomputable def c1397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe000f0c20f0b3c20c0b302000b0023008f02
noncomputable def c1397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1397tl c1397tr
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1397t⟩
theorem c1397tl_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tl.values = true := by
  decide +kernel
theorem c1397tr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tr.values = true := by
  decide +kernel
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1397tl c1397tr (by decide +kernel) c1397tl_closed c1397tr_closed
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 158236477
noncomputable def c1398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f0f002300800e00c40f100c0c3030300fd
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1398t⟩
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398t.values = true := by
  decide +kernel
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 222084477
noncomputable def c1399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc02003800200c0c0c03c7002
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1399t⟩
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399t.values = true := by
  decide +kernel
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 286084477
noncomputable def c1400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3300800e03c40303033002
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1400t⟩
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400t.values = true := by
  decide +kernel
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 414084477
noncomputable def c1401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3300800e03c40303033002
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1401t⟩
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  decide +kernel
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 478092477
noncomputable def c1402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x38003000b002300803103c400c00c0c3030300cd
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1402t⟩
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402t.values = true := by
  decide +kernel
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 478100477
noncomputable def c1403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe000c0cdc008c0200c40f100c0c30303000d
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1403t⟩
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403t.values = true := by
  decide +kernel
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 478108477
noncomputable def c1404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf002300800e00c40f100c0c3030300cd
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1404t⟩
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404t.values = true := by
  decide +kernel
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 478132477
noncomputable def c1405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c2003b302c008c023c080f13c300313cc003030c033030300cd
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1405t⟩
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405t.values = true := by
  decide +kernel
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 478140477
noncomputable def c1406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x38003c0080cd0f34c020cc4c0c00c4cf000c0c303fc00f1
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1406t⟩
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406t.values = true := by
  decide +kernel
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 478148477
noncomputable def c1407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33403103c4c0c00c0c303cc0f0c
noncomputable def c1407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c2003b302c008c020c08f02
noncomputable def c1407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1407tl c1407tr
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1407t⟩
theorem c1407tl_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tl.values = true := by
  decide +kernel
theorem c1407tr_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tr.values = true := by
  decide +kernel
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1407tl c1407tr (by decide +kernel) c1407tl_closed c1407tr_closed
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 478156477
noncomputable def c1408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c00e000cf02300b302c3080cd00c40f1303003030c0f303c33002
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1408t⟩
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408t.values = true := by
  decide +kernel
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 478172477
noncomputable def c1409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf002300800e00c40f100c0c3030300fd
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1409t⟩
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409t.values = true := by
  decide +kernel
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 478180477
noncomputable def c1410tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4f031fc0c4300c000c03030fc0c00031
noncomputable def c1410tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30020003bf0fdfc0f400fd3c3f4c002
noncomputable def c1410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1410tl c1410tr
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c1410t⟩
theorem c1410tl_closed : every (GhostNGram.checkLocal c1410M c1410S 2) c1410tl.values = true := by
  decide +kernel
theorem c1410tr_closed : every (GhostNGram.checkLocal c1410M c1410S 2) c1410tr.values = true := by
  decide +kernel
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 2) c1410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1410tl c1410tr (by decide +kernel) c1410tl_closed c1410tr_closed
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 478212477
noncomputable def c1411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf40fd03c4fcc00c43f13c303f03030f3000c0c3003c0ccc
noncomputable def c1411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc033c0f3cecc3b0ce000f3c20038f02300b302c30b00e
noncomputable def c1411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1411tl c1411tr
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1411t⟩
theorem c1411tl_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tl.values = true := by
  decide +kernel
theorem c1411tr_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tr.values = true := by
  decide +kernel
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1411tl c1411tr (by decide +kernel) c1411tl_closed c1411tr_closed
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 478220477
noncomputable def c1412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc03c03800330080fdc00800e0fc403103c4c0c00c0c30333003d
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1412t⟩
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412t.values = true := by
  decide +kernel
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 478228477
noncomputable def c1413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x200c40f103f4c0c00c0c303cc0f0c
noncomputable def c1413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f0b3c20038f023008302cc0b0c2
noncomputable def c1413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1413tl c1413tr
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1413t⟩
theorem c1413tl_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tl.values = true := by
  decide +kernel
theorem c1413tr_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tr.values = true := by
  decide +kernel
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1413tl c1413tr (by decide +kernel) c1413tl_closed c1413tr_closed
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 478236477
noncomputable def c1414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c30038003c0080fd0ff4c020cc4c0c00c4cf000c0c303fc00f1
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1414t⟩
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414t.values = true := by
  decide +kernel
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 542084477
noncomputable def c1415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc02003800200c0c0c03c7002
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1415t⟩
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415t.values = true := by
  decide +kernel
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
noncomputable def c1416M : Machine 4 := unpackMachine4 606084477
noncomputable def c1416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3300800e03c40303033002
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1416t⟩
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416t.values = true := by
  decide +kernel
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 734092477
noncomputable def c1417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc002c008c0230300f100c0c3000300cd
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1417t⟩
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417t.values = true := by
  decide +kernel
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 734100477
noncomputable def c1418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc0cdc008c0200c40f100c0c30303000d
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1418t⟩
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418t.values = true := by
  decide +kernel
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 734108477
noncomputable def c1419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c008c0200380f100c0c3030300cd
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1419t⟩
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419t.values = true := by
  decide +kernel
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 734132477
noncomputable def c1420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c30800ecc0b0023008f0203c4c0c3c3033000c0c303cc00cd
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1420t⟩
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420t.values = true := by
  decide +kernel
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 734140477
noncomputable def c1421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe00cf00203343cd3008c0c0cc4cf000c0c303fc00f1
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1421t⟩
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421t.values = true := by
  decide +kernel
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 734148477
noncomputable def c1422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0c2003b30230083023c0800203c40cd303003030c0f303c33002
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1422t⟩
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422t.values = true := by
  decide +kernel
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
noncomputable def c1423M : Machine 4 := unpackMachine4 734156477
noncomputable def c1423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330cccc020f370020038c0c03c4cf000c0c303fc00cd
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1423t⟩
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423t.values = true := by
  decide +kernel
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 734172477
noncomputable def c1424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c008c0200380f100c0c3030300fd
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1424t⟩
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424t.values = true := by
  decide +kernel
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 734180477
noncomputable def c1425t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc30020003bf0fd003f4f0fd30008303dfc0c400f10c03000300c0c3f0303c0c7f03d
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c1425t⟩
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425t.values = true := by
  decide +kernel
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 734212477
noncomputable def c1426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfd03c43f10f30c0c3330fcc3fc3cf00fc3c3000c0c3033c3ff0
noncomputable def c1426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcccf3300cc3cecf38c33033800ec03b0020ff4ffd300b0ce
noncomputable def c1426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1426tl c1426tr
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1426t⟩
theorem c1426tl_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426tl.values = true := by
  decide +kernel
theorem c1426tr_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426tr.values = true := by
  decide +kernel
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1426tl c1426tr (by decide +kernel) c1426tl_closed c1426tr_closed
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 734220477
noncomputable def c1427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f103f4ccc3f300f1f3c3ff000c0c30f0c0c0c
noncomputable def c1427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc333ccf0cecf38033300800e0ff4ffdc00b00e
noncomputable def c1427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1427tl c1427tr
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1427t⟩
theorem c1427tl_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tl.values = true := by
  decide +kernel
theorem c1427tr_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tr.values = true := by
  decide +kernel
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1427tl c1427tr (by decide +kernel) c1427tl_closed c1427tr_closed
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 734228477
noncomputable def c1428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203c40fd0008c0c00c0c303cc0f0c
noncomputable def c1428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3c2003b0c20c0b3023c083c2
noncomputable def c1428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1428tl c1428tr
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1428t⟩
theorem c1428tl_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tl.values = true := by
  decide +kernel
theorem c1428tr_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tr.values = true := by
  decide +kernel
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1428tl c1428tr (by decide +kernel) c1428tl_closed c1428tr_closed
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 798092477
noncomputable def c1429t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x380033c0008c0020c0083031003c4c00c000c0f0300c03030cd
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c1429t⟩
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 2) c1429t.values = true := by
  decide +kernel
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 798100477
noncomputable def c1430tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33031000c700310c0c7f030000c030303c0c0300c
noncomputable def c1430tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0337c00d00334000dfc0c400f1c03c4c00d
noncomputable def c1430tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c1430tll c1430tlr
noncomputable def c1430trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00ecc008000ec0038c002cc334f0cdfc3343002
noncomputable def c1430trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0cf30333c0cfc033000cf0033300cc3033
noncomputable def c1430tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245774) c1430trl c1430trr
noncomputable def c1430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1430tl c1430tr
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1430t⟩
theorem c1430tll_closed : every (GhostNGram.checkLocal c1430M c1430S 2) c1430tll.values = true := by
  decide +kernel
theorem c1430tlr_closed : every (GhostNGram.checkLocal c1430M c1430S 2) c1430tlr.values = true := by
  decide +kernel
theorem c1430tl_closed : every (GhostNGram.checkLocal c1430M c1430S 2) c1430tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c1430tll c1430tlr (by decide +kernel) c1430tll_closed c1430tlr_closed
theorem c1430trl_closed : every (GhostNGram.checkLocal c1430M c1430S 2) c1430trl.values = true := by
  decide +kernel
theorem c1430trr_closed : every (GhostNGram.checkLocal c1430M c1430S 2) c1430trr.values = true := by
  decide +kernel
theorem c1430tr_closed : every (GhostNGram.checkLocal c1430M c1430S 2) c1430tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245774) c1430trl c1430trr (by decide +kernel) c1430trl_closed c1430trr_closed
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 2) c1430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1430tl c1430tr (by decide +kernel) c1430tl_closed c1430tr_closed
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 798108477
noncomputable def c1431tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c337f031003c430cd0c0303031000c0f030fc0c0f031
noncomputable def c1431tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f033000cc30333c0ccc00e3000830020003bc00e
noncomputable def c1431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1431tl c1431tr
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c1431t⟩
theorem c1431tl_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431tl.values = true := by
  decide +kernel
theorem c1431tr_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431tr.values = true := by
  decide +kernel
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1431tl c1431tr (by decide +kernel) c1431tl_closed c1431tr_closed
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 798132477
noncomputable def c1432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4ccd3c30c313cc7ff03033f3000c3c30f3c030c
noncomputable def c1432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x38033c3083c2cf0b3023c08c02000b0020c080c2
noncomputable def c1432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1432tl c1432tr
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1432t⟩
theorem c1432tl_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tl.values = true := by
  decide +kernel
theorem c1432tr_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tr.values = true := by
  decide +kernel
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1432tl c1432tr (by decide +kernel) c1432tl_closed c1432tr_closed
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 798140477
noncomputable def c1433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c43313c33ff03030031f3c3f3033c3c3000c0c303cc0ff0
noncomputable def c1433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x38033c30b3023c0b3c2c0083cd3f340cd03c430d3334c02
noncomputable def c1433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1433tl c1433tr
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1433t⟩
theorem c1433tl_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433tl.values = true := by
  decide +kernel
theorem c1433tr_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433tr.values = true := by
  decide +kernel
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1433tl c1433tr (by decide +kernel) c1433tl_closed c1433tr_closed
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 798148477
noncomputable def c1434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f0c30c4f31f3c3ff000c3c30fcc0c0c
noncomputable def c1434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c2003830ecc08f023f37002300b0c2
noncomputable def c1434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1434tl c1434tr
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1434t⟩
theorem c1434tl_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tl.values = true := by
  decide +kernel
theorem c1434tr_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tr.values = true := by
  decide +kernel
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1434tl c1434tr (by decide +kernel) c1434tl_closed c1434tr_closed
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 798180477
noncomputable def c1435t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc30020003bf0fd0c3f4f0fd30008f03dfc0c400f10c03000303c0c3f0300c0c7f03d
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c1435t⟩
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435t.values = true := by
  decide +kernel
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 862084477
noncomputable def c1436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x33300800e03c40303033002
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1436t⟩
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436t.values = true := by
  decide +kernel
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 926084477
noncomputable def c1437t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0cc00330c0ccf033300083002000c0300c003c4000e
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c1437t⟩
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 2) c1437t.values = true := by
  decide +kernel
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 1054084477
noncomputable def c1438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330cc00ec008c02c038ccc03c4c0c00c00f003303f1
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1438t⟩
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438t.values = true := by
  decide +kernel
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 1118084477
noncomputable def c1439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x33300800e03c40303033002
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1439t⟩
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439t.values = true := by
  decide +kernel
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 1182084477
noncomputable def c1440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x38033030b3023c0b0c23008002c008f0c00c0c0c03c4302
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1440t⟩
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440t.values = true := by
  decide +kernel
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 1246084477
noncomputable def c1441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3003803303cf00200c0c0c03c4c02
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1441t⟩
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441t.values = true := by
  decide +kernel
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 100556477
noncomputable def c1442tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f10cfc7f0cc0c330f0cc003c4c0f0f03c33030000c03030003c0300c
noncomputable def c1442tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf303fcc0c0303300fbc03e0cc0cc0020c008c0cdfcfc400cdf0334003e
noncomputable def c1442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c1442tl c1442tr
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1442t⟩
theorem c1442tl_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442tl.values = true := by
  decide +kernel
theorem c1442tr_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442tr.values = true := by
  decide +kernel
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c1442tl c1442tr (by decide +kernel) c1442tl_closed c1442tr_closed
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 164556477
noncomputable def c1443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303c008c0200f80f100c0c3030300cd
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1443t⟩
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443t.values = true := by
  decide +kernel
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 228556477
noncomputable def c1444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80f10334c0c00c0c303cc0f0c
noncomputable def c1444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f0c200f8f023008302cc080c2
noncomputable def c1444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1444tl c1444tr
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1444t⟩
theorem c1444tl_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tl.values = true := by
  decide +kernel
theorem c1444tr_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tr.values = true := by
  decide +kernel
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1444tl c1444tr (by decide +kernel) c1444tl_closed c1444tr_closed
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 420556477
noncomputable def c1445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf83033c08c02cc0b0c20334f0c03c4f3000c0c303033002
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1445t⟩
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445t.values = true := by
  decide +kernel
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 484556477
noncomputable def c1446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303c30803ecc0b0023008f0203c4f0c00c4f3000c0c3030300cd
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1446t⟩
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446t.values = true := by
  decide +kernel
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 548556477
noncomputable def c1447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303c30803ecc0b0023008f020334f0c03c4f3000c0c303030002
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1447t⟩
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447t.values = true := by
  decide +kernel
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 612556477
noncomputable def c1448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30300f80033c08c02cc0b0c20334f0c03c4f3000c0c303033002
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1448t⟩
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448t.values = true := by
  decide +kernel
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 740556477
noncomputable def c1449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf83330f370023008c0c03c4cf000c0c303fc00cd
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1449t⟩
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449t.values = true := by
  decide +kernel
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 868556477
noncomputable def c1450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33300f833e330b0023008fc20334c0c03c4cf000c0c303fc03cd
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1450t⟩
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450t.values = true := by
  decide +kernel
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 1060556477
noncomputable def c1451tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0033c03cf0cf3c030f0000c03030cc0c330f0
noncomputable def c1451tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc43ccc003c430cc0ffc33ff00c0300ccc
noncomputable def c1451tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c1451tll c1451tlr
noncomputable def c1451trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf8c0020c0080fcd3033403cd30f34cfcd
noncomputable def c1451trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc333303ccccf3e00cf8c33e03cf80333
noncomputable def c1451tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c1451trl c1451trr
noncomputable def c1451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1451tl c1451tr
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1451t⟩
theorem c1451tll_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451tll.values = true := by
  decide +kernel
theorem c1451tlr_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451tlr.values = true := by
  decide +kernel
theorem c1451tl_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c1451tll c1451tlr (by decide +kernel) c1451tll_closed c1451tlr_closed
theorem c1451trl_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451trl.values = true := by
  decide +kernel
theorem c1451trr_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451trr.values = true := by
  decide +kernel
theorem c1451tr_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c1451trl c1451trr (by decide +kernel) c1451trl_closed c1451trr_closed
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1451tl c1451tr (by decide +kernel) c1451tl_closed c1451tr_closed
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 1124556477
noncomputable def c1452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf83333c08c02cc0b0c20334f0c03c4f3000c0c303033002
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1452t⟩
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452t.values = true := by
  decide +kernel
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 1188556477
noncomputable def c1453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80f10334c0c00c0c303cc0f0c
noncomputable def c1453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf0c200f8f023008302cc080c2
noncomputable def c1453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1453tl c1453tr
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1453t⟩
theorem c1453tl_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tl.values = true := by
  decide +kernel
theorem c1453tr_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tr.values = true := by
  decide +kernel
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1453tl c1453tr (by decide +kernel) c1453tl_closed c1453tr_closed
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 1252556477
noncomputable def c1454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0080f10334c0c00c0c303cc0f0c
noncomputable def c1454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cf3c2cc08f02c30803e
noncomputable def c1454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1454tl c1454tr
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1454t⟩
theorem c1454tl_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tl.values = true := by
  decide +kernel
theorem c1454tr_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tr.values = true := by
  decide +kernel
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1454tl c1454tr (by decide +kernel) c1454tl_closed c1454tr_closed
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 100636477
noncomputable def c1455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f002300803e03300f100c0c3030300fd
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1455t⟩
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455t.values = true := by
  decide +kernel
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
noncomputable def c1456M : Machine 4 := unpackMachine4 164636477
noncomputable def c1456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c008c0200f80f100c0c3030300fd
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1456t⟩
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456t.values = true := by
  decide +kernel
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
