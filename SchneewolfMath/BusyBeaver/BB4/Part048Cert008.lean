import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part048
noncomputable def c897M : Machine 4 := unpackMachine4 1336468487
noncomputable def c897tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8520043e932f48010fa4cbd2e0001080002810fa4c2d20043e932f4800004202d2e0001080b4800004200000000040000280004088520000108214b8000420
noncomputable def c897tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2281000087cca04b4bbe6fa4c852ef9be932f4bbe6fa4c2d20f9be9321483e6fa4c852e043e932f4b810fa4c000af9be932f483e6fa4c
noncomputable def c897tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 776182233676) c897tlll c897tllr
noncomputable def c897tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa5d687cded4003cdf37b5000e87cded4055a1f37b5a41687cded405580087b5a4160021ed40004df369500000021a5400021f3695000e0021ed697580087b5
noncomputable def c897tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x290a4df3bc1a5e937cef0690a21f3bc1a5e887cef0405a4df3bc1a4280022f0697a0008bc1a41737cded6975cdf37b501680022f0405a21f3bc1
noncomputable def c897tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23032969141) c897tlrl c897tlrr
noncomputable def c897tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81736321) c897tll c897tlr
noncomputable def c897trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x43e6780003e6f99ea5e937cdb74000010d3820000f9b4e0a97a21f36dd016937cdb7405a21f36dda4280021b7697a00086dda42887cdb7690a4df36dd
noncomputable def c897trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f483e6f9ae2d2ef9be6b8002be6f9ae2d20f9be6ba1483e6f9ae2d2e043e6ba14b810f9ae2d20043e6ba148010f9aebd20043e6baf4b810f9ae
noncomputable def c897trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672201134) c897trll c897trlr
noncomputable def c897trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8520f9b574af483e6d5d2bd2e0435748002be6d5d22d20f9b574af48010d5d22d2e0435748b48010d5d2bd2ef9be6b8002810d5d28520043574a14b810d5d2
noncomputable def c897trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x290a4df383fa5e937ce0fe90a21f383fa5e887ce0fc05a4df383fa42800220fe97a000883f852ef9b574af4bbe6d5d2016800220fc05a21f383f
noncomputable def c897trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 776246580690) c897trrl c897trrr
noncomputable def c897tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2288075078062) c897trl c897trr
noncomputable def c897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24159225565) c897tl c897tr
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26f9a1f37cde043c0040000), (unpackWindows 11 3 5 0x17a5e14b9697a5e9485005a5e9085205a400028000), c897t⟩
theorem c897tlll_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tlll.values = true := by
  decide +kernel
theorem c897tllr_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tllr.values = true := by
  decide +kernel
theorem c897tll_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 776182233676) c897tlll c897tllr (by decide +kernel) c897tlll_closed c897tllr_closed
theorem c897tlrl_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tlrl.values = true := by
  decide +kernel
theorem c897tlrr_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tlrr.values = true := by
  decide +kernel
theorem c897tlr_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23032969141) c897tlrl c897tlrr (by decide +kernel) c897tlrl_closed c897tlrr_closed
theorem c897tl_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81736321) c897tll c897tlr (by decide +kernel) c897tll_closed c897tlr_closed
theorem c897trll_closed : every (GhostNGram.checkLocal c897M c897S 2) c897trll.values = true := by
  decide +kernel
theorem c897trlr_closed : every (GhostNGram.checkLocal c897M c897S 2) c897trlr.values = true := by
  decide +kernel
theorem c897trl_closed : every (GhostNGram.checkLocal c897M c897S 2) c897trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672201134) c897trll c897trlr (by decide +kernel) c897trll_closed c897trlr_closed
theorem c897trrl_closed : every (GhostNGram.checkLocal c897M c897S 2) c897trrl.values = true := by
  decide +kernel
theorem c897trrr_closed : every (GhostNGram.checkLocal c897M c897S 2) c897trrr.values = true := by
  decide +kernel
theorem c897trr_closed : every (GhostNGram.checkLocal c897M c897S 2) c897trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 776246580690) c897trrl c897trrr (by decide +kernel) c897trrl_closed c897trrr_closed
theorem c897tr_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2288075078062) c897trl c897trr (by decide +kernel) c897trl_closed c897trr_closed
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 2) c897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24159225565) c897tl c897tr (by decide +kernel) c897tl_closed c897tr_closed
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 2616468487
noncomputable def c898tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc4031c0c43f1f330fcc0000c003333fcc
noncomputable def c898tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff4cfdf3f43fd30f7c3dffc403dc0f40fd
noncomputable def c898tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c898tll c898tlr
noncomputable def c898trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fb3f23fcbff233cbcf2fff40f2c3c83f2
noncomputable def c898trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cffffb00fc33f3fe33fbcfe0ff8ffe
noncomputable def c898tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c898trl c898trr
noncomputable def c898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c898tl c898tr
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c898t⟩
theorem c898tll_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tll.values = true := by
  decide +kernel
theorem c898tlr_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tlr.values = true := by
  decide +kernel
theorem c898tl_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c898tll c898tlr (by decide +kernel) c898tll_closed c898tlr_closed
theorem c898trl_closed : every (GhostNGram.checkLocal c898M c898S 1) c898trl.values = true := by
  decide +kernel
theorem c898trr_closed : every (GhostNGram.checkLocal c898M c898S 1) c898trr.values = true := by
  decide +kernel
theorem c898tr_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c898trl c898trr (by decide +kernel) c898trl_closed c898trr_closed
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c898tl c898tr (by decide +kernel) c898tl_closed c898tr_closed
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 3896468487
noncomputable def c899tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccfc7c3f10cfc703f10c0c403f130fc400313c333f0cc0c33000000c000f000cc3330031
noncomputable def c899tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf003fc0fe3003f00fef03c800fe303fb00f2c00c800f20c0f7f3f1000f7003dcc0f4c0f2
noncomputable def c899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c899tl c899tr
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c899t⟩
theorem c899tl_closed : every (GhostNGram.checkLocal c899M c899S 2) c899tl.values = true := by
  decide +kernel
theorem c899tr_closed : every (GhostNGram.checkLocal c899M c899S 2) c899tr.values = true := by
  decide +kernel
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 2) c899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c899tl c899tr (by decide +kernel) c899tl_closed c899tr_closed
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 7736468487
noncomputable def c900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc3d03c80fe00c43f10000c00333003d
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c900t⟩
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  decide +kernel
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 9016468487
noncomputable def c901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fb00f00f4c3d03c803130c7c000000c0033303f1
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c901t⟩
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  decide +kernel
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 10296468487
noncomputable def c902tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x21f3281000137cca04002b66fa4cbaeed9b6930002810fa4c00000008a04abb810da4cbaee0436930abb8000420000000004000028000408baee0001080abbb66da4c
noncomputable def c902tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5dd736cef0405580086dd015686cef05775a1b3bc1015736cef04003cdb37b501560022f0400380087b5000086cda540004db3695000e86cded57758008bc1
noncomputable def c902tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34453) c902tll c902tlr
noncomputable def c902trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b66d9ae2aeed9b66b8abb810d9ae0000d9be678002810d9aebaee04366b8000010d3820000d9b4e08055cdb36dd015686cdb75775a1b36dd5dd736cdb74000010f99e
noncomputable def c902trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16886ce0fc05a4db383f5de886ce0dd77a4db3837016800220fcabbb6705d2baeed9c174aebb81105d2000a0441748abb81105d2000ad9c174977a0008837
noncomputable def c902tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3211484649902) c902trl c902trr
noncomputable def c902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1612089165533) c902tl c902tr
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9b6686cdb37810f6cda04340040000), (unpackWindows 6 3 5 0x2ebb95775dd602ac0028000), c902t⟩
theorem c902tll_closed : every (GhostNGram.checkLocal c902M c902S 2) c902tll.values = true := by
  decide +kernel
theorem c902tlr_closed : every (GhostNGram.checkLocal c902M c902S 2) c902tlr.values = true := by
  decide +kernel
theorem c902tl_closed : every (GhostNGram.checkLocal c902M c902S 2) c902tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34453) c902tll c902tlr (by decide +kernel) c902tll_closed c902tlr_closed
theorem c902trl_closed : every (GhostNGram.checkLocal c902M c902S 2) c902trl.values = true := by
  decide +kernel
theorem c902trr_closed : every (GhostNGram.checkLocal c902M c902S 2) c902trr.values = true := by
  decide +kernel
theorem c902tr_closed : every (GhostNGram.checkLocal c902M c902S 2) c902tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3211484649902) c902trl c902trr (by decide +kernel) c902trl_closed c902trr_closed
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 2) c902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1612089165533) c902tl c902tr (by decide +kernel) c902tl_closed c902tr_closed
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 14136468487
noncomputable def c903tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x21f3281000137cca06348be6fa4c000af9be930b48be6fa4c00000008a04002810fa4c2d22043e930b4880004200000000040000280004088d220001082348810fa4c
noncomputable def c903tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa46937cef1405580087dd016887cef1691a21f3bc5016937cef14003cdf37b501680022f1400380087b5000087cda540004df3695000e87cded691a0008bc5
noncomputable def c903tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34453) c903tll c903tlr
noncomputable def c903trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2be6f9ae2d22f9be6b8b48810f9ae0000f9be678002810f9ae8d22043e6b8000010d3820000f9b4e08055cdf37dd015687cdf76915a1f37dda45737cdf74000010f99e
noncomputable def c903trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16937ce2fe91a4df38bfa46800222fc05a21f38bfa46887ce2fcb48be775d28d22f9dd74a34881175d2000a045d748b4881175d2000af9dd74805a00088bf
noncomputable def c903tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2424708725166) c903trl c903trr
noncomputable def c903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2823269943261) c903tl c903tr
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26f9a1f37cde043c0040000), (unpackWindows 6 3 5 0x291a00b48d225a440028000), c903t⟩
theorem c903tll_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tll.values = true := by
  decide +kernel
theorem c903tlr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tlr.values = true := by
  decide +kernel
theorem c903tl_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34453) c903tll c903tlr (by decide +kernel) c903tll_closed c903tlr_closed
theorem c903trl_closed : every (GhostNGram.checkLocal c903M c903S 2) c903trl.values = true := by
  decide +kernel
theorem c903trr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903trr.values = true := by
  decide +kernel
theorem c903tr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2424708725166) c903trl c903trr (by decide +kernel) c903trl_closed c903trr_closed
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 2) c903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2823269943261) c903tl c903tr (by decide +kernel) c903tl_closed c903tr_closed
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 15416468487
noncomputable def c904tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c7fcc00c70313333ccc0000c00f000fcc
noncomputable def c904tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7c3d33f7cfd00f703dcfc4ff1ffc4c3d
noncomputable def c904tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c904tll c904tlr
noncomputable def c904trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff2c3c8cf23ff7ffd03cbcf2
noncomputable def c904trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfffffec0ff0ff0ffb3fec3f8cfef3f8ffe
noncomputable def c904tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c904trl c904trr
noncomputable def c904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c904tl c904tr
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c904t⟩
theorem c904tll_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tll.values = true := by
  decide +kernel
theorem c904tlr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tlr.values = true := by
  decide +kernel
theorem c904tl_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c904tll c904tlr (by decide +kernel) c904tll_closed c904tlr_closed
theorem c904trl_closed : every (GhostNGram.checkLocal c904M c904S 1) c904trl.values = true := by
  decide +kernel
theorem c904trr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904trr.values = true := by
  decide +kernel
theorem c904tr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c904trl c904trr (by decide +kernel) c904trl_closed c904trr_closed
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c904tl c904tr (by decide +kernel) c904tl_closed c904tr_closed
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 16696468487
noncomputable def c905tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c310fc7fcc00c70313333ccc0000c00f000fcc
noncomputable def c905tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff40fdc3f4cfdc0f4c3d3fc7ff100f7c3d
noncomputable def c905tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c905tll c905tlr
noncomputable def c905trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffcbcf20fcb3f203cb0f23ff7ffd30c8cf2
noncomputable def c905trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffcffefffb03ff3f83fe03fb0fe33fb3fe
noncomputable def c905tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c905trl c905trr
noncomputable def c905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c905tl c905tr
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c905t⟩
theorem c905tll_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tll.values = true := by
  decide +kernel
theorem c905tlr_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tlr.values = true := by
  decide +kernel
theorem c905tl_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c905tll c905tlr (by decide +kernel) c905tll_closed c905tlr_closed
theorem c905trl_closed : every (GhostNGram.checkLocal c905M c905S 1) c905trl.values = true := by
  decide +kernel
theorem c905trr_closed : every (GhostNGram.checkLocal c905M c905S 1) c905trr.values = true := by
  decide +kernel
theorem c905tr_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c905trl c905trr (by decide +kernel) c905trl_closed c905trr_closed
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c905tl c905tr (by decide +kernel) c905tl_closed c905tr_closed
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 20536468487
noncomputable def c906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333f03fb03f3cf4c3d0cf40f20fc4ccc00c4f000000c00330003d
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c906t⟩
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  decide +kernel
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 23096468487
noncomputable def c907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd30f7c3d33f40310fc4ccc0000c003f3003d
noncomputable def c907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff0ff8ffec0fcff203f8cf2fff40f20fc8cfe
noncomputable def c907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c907tl c907tr
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c907t⟩
theorem c907tl_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tl.values = true := by
  decide +kernel
theorem c907tr_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tr.values = true := by
  decide +kernel
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c907tl c907tr (by decide +kernel) c907tl_closed c907tr_closed
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 1336468687
noncomputable def c908tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb58010daac2d6e000108215b8000420bd6e000108215800004200000000040000280004082d600001082f580000420
noncomputable def c908tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x215bb56daac8560d5b6ab2f58356daac2d6ed5b6ab2f5b810daacbd600436ab0b5b810daac856e0436ab0b58356daac
noncomputable def c908tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2291366156972) c908tlll c908tllr
noncomputable def c908tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x380087b500000021a5400021ab6950000b6ada5400021f3281000a043eb30002b56facc00000008a040002df3281
noncomputable def c908tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16ab6aef06b0aa1abbc1adea86aef06b7a8008bc1000eb6aded405a8008bc1ac2a0022f0405aa1abbc1
noncomputable def c908tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 974829493) c908tlrl c908tlrr
noncomputable def c908tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3254433274540) c908tll c908tlr
noncomputable def c908trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b0aadab6ddac2a86adb76b7aa1ab6dd016ab6adb76b7a80086ddadeab6aef0405a80086ddac2a0021b7405aa1ab6dd
noncomputable def c908trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbd600435758b58010d5d685600435758000356f99e00000434e08000356d3820000043e678002810d5d6
noncomputable def c908trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2987868731101) c908trll c908trlr
noncomputable def c908trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f5bb56d5d6bd60d5b5758b5bb56d5d6856ed5b5758b58356d5d6856e043575af5b810d5d6000ad5b575a158356d5d6
noncomputable def c908trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16ab6ae0fc05a800883f016a86ae0feb0aadab837adea00220deb0aa1ab837adea86ae0deb7aadab837
noncomputable def c908trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2957756106807) c908trrl c908trrr
noncomputable def c908tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780477191638) c908trl c908trr
noncomputable def c908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2957803961281) c908tl c908tr
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x6ade043dab6810d5b5686ac0040000), (unpackWindows 11 3 5 0x17ade15b96b7adeb585405adeb085605ac00028000), c908t⟩
theorem c908tlll_closed : every (GhostNGram.checkLocal c908M c908S 2) c908tlll.values = true := by
  decide +kernel
theorem c908tllr_closed : every (GhostNGram.checkLocal c908M c908S 2) c908tllr.values = true := by
  decide +kernel
theorem c908tll_closed : every (GhostNGram.checkLocal c908M c908S 2) c908tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2291366156972) c908tlll c908tllr (by decide +kernel) c908tlll_closed c908tllr_closed
theorem c908tlrl_closed : every (GhostNGram.checkLocal c908M c908S 2) c908tlrl.values = true := by
  decide +kernel
theorem c908tlrr_closed : every (GhostNGram.checkLocal c908M c908S 2) c908tlrr.values = true := by
  decide +kernel
theorem c908tlr_closed : every (GhostNGram.checkLocal c908M c908S 2) c908tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 974829493) c908tlrl c908tlrr (by decide +kernel) c908tlrl_closed c908tlrr_closed
theorem c908tl_closed : every (GhostNGram.checkLocal c908M c908S 2) c908tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3254433274540) c908tll c908tlr (by decide +kernel) c908tll_closed c908tlr_closed
theorem c908trll_closed : every (GhostNGram.checkLocal c908M c908S 2) c908trll.values = true := by
  decide +kernel
theorem c908trlr_closed : every (GhostNGram.checkLocal c908M c908S 2) c908trlr.values = true := by
  decide +kernel
theorem c908trl_closed : every (GhostNGram.checkLocal c908M c908S 2) c908trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2987868731101) c908trll c908trlr (by decide +kernel) c908trll_closed c908trlr_closed
theorem c908trrl_closed : every (GhostNGram.checkLocal c908M c908S 2) c908trrl.values = true := by
  decide +kernel
theorem c908trrr_closed : every (GhostNGram.checkLocal c908M c908S 2) c908trrr.values = true := by
  decide +kernel
theorem c908trr_closed : every (GhostNGram.checkLocal c908M c908S 2) c908trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2957756106807) c908trrl c908trrr (by decide +kernel) c908trrl_closed c908trrr_closed
theorem c908tr_closed : every (GhostNGram.checkLocal c908M c908S 2) c908tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780477191638) c908trl c908trr (by decide +kernel) c908trl_closed c908trr_closed
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 2) c908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2957803961281) c908tl c908tr (by decide +kernel) c908tl_closed c908tr_closed
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 2616468687
noncomputable def c909tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc4031c0c43f1f3f0ffc0000c0033f3ffc
noncomputable def c909tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff4cfdf3f43fd30f7c3dffc403dc0f70fd
noncomputable def c909tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c909tll c909tlr
noncomputable def c909trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fb3f23fcbff233cbcf2fff40f2c3c83f2
noncomputable def c909trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffffbc0ff33f3fe33fbcfe0ff8ffe
noncomputable def c909tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c909trl c909trr
noncomputable def c909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c909tl c909tr
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c909t⟩
theorem c909tll_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tll.values = true := by
  decide +kernel
theorem c909tlr_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tlr.values = true := by
  decide +kernel
theorem c909tl_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c909tll c909tlr (by decide +kernel) c909tll_closed c909tlr_closed
theorem c909trl_closed : every (GhostNGram.checkLocal c909M c909S 1) c909trl.values = true := by
  decide +kernel
theorem c909trr_closed : every (GhostNGram.checkLocal c909M c909S 1) c909trr.values = true := by
  decide +kernel
theorem c909tr_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c909trl c909trr (by decide +kernel) c909trl_closed c909trr_closed
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c909tl c909tr (by decide +kernel) c909tl_closed c909tr_closed
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 3896468687
noncomputable def c910tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f1000c7303100fc430fc0000030003c003f0fc
noncomputable def c910tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00f003fbc0fe3c03fc032000f4303dcc0f400f2
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c910t⟩
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 2) c910tl.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 2) c910tr.values = true := by
  decide +kernel
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 2) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 9016468687
noncomputable def c911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc3d03c80fe00c43f10000c0033f003d
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c911t⟩
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  decide +kernel
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 10296468687
noncomputable def c912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3d03f43f100f4c3d33f0ffc0000c003c00031
noncomputable def c912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3c3fef03ff0f30f8f3e3ff40f20fc80fe
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c912t⟩
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tl.values = true := by
  decide +kernel
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tr.values = true := by
  decide +kernel
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 14136468687
noncomputable def c913tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb75beb30b58dd77aac8d6375deab0002810facc8d620001080b588117aac0000000040000280004082d6200010823588117aac
noncomputable def c913tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5a8008bc5000e0021ed4003a2eb7b5000ebbaded400022eb695000087cca040002df328100000021a540002eeb695
noncomputable def c913tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c913tll c913tlr
noncomputable def c913trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2d62045d758000010f99e000175be67800281175d6ac6abbaef14000010d382016a8baef16b1aa2ebbc5016abbaef140005d6d382
noncomputable def c913trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b1aaeeb8df016abbae2feb1a80088dfac6a8bae37c05a80088bf000b75dd758b58dd775d68d6375dd75805aa2eb8bf
noncomputable def c913tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2428939367894) c913trl c913trr
noncomputable def c913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2962051075013) c913tl c913tr
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbaee045eeb7810f5dd68bac0040000), (unpackWindows 6 3 5 0x2b1a80b58d625ac40028000), c913t⟩
theorem c913tll_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tll.values = true := by
  decide +kernel
theorem c913tlr_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tlr.values = true := by
  decide +kernel
theorem c913tl_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c913tll c913tlr (by decide +kernel) c913tll_closed c913tlr_closed
theorem c913trl_closed : every (GhostNGram.checkLocal c913M c913S 2) c913trl.values = true := by
  decide +kernel
theorem c913trr_closed : every (GhostNGram.checkLocal c913M c913S 2) c913trr.values = true := by
  decide +kernel
theorem c913tr_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2428939367894) c913trl c913trr (by decide +kernel) c913trl_closed c913trr_closed
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 2) c913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2962051075013) c913tl c913tr (by decide +kernel) c913tl_closed c913tr_closed
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 15416468687
noncomputable def c914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f4c3d0fc403df0f4ffc00c7c000000c0033f3c31
noncomputable def c914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffffe0ff8ffef0fc0fe33f80f23ff7ffd0fcbcfe
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c914t⟩
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tl.values = true := by
  decide +kernel
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tr.values = true := by
  decide +kernel
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 16696468687
noncomputable def c915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdf0f403d30f4cfdf0c4ffc00c7c000000c0033f03f1
noncomputable def c915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffffff83fe3ffbc3f33fbc3e03f80f2fff7c320fcbcfe
noncomputable def c915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c915tl c915tr
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c915t⟩
theorem c915tl_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tl.values = true := by
  decide +kernel
theorem c915tr_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tr.values = true := by
  decide +kernel
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c915tl c915tr (by decide +kernel) c915tl_closed c915tr_closed
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 20536468687
noncomputable def c916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcc3d03c80fe00c43f10000c0033f003d
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c916t⟩
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  decide +kernel
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 21816468687
noncomputable def c917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fc0fe3ff40f20ff8c3d0fc403d3ff00003000cfc00c4cfd
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c917t⟩
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  decide +kernel
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 23096468687
noncomputable def c918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff403d30f4cfd3ff00310000c0033f03f1
noncomputable def c918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3ffbc3ff3fccfe03c83f203f83fe
noncomputable def c918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c918tl c918tr
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c918t⟩
theorem c918tl_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tl.values = true := by
  decide +kernel
theorem c918tr_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tr.values = true := by
  decide +kernel
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c918tl c918tr (by decide +kernel) c918tl_closed c918tr_closed
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 126868447
noncomputable def c919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330f40f203f80310000c00033003d
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c919t⟩
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  decide +kernel
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 126868467
noncomputable def c920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c303f80c303c8c3d00c803e30c40cc00c7c000000c00003003d
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c920t⟩
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 1) c920t.values = true := by
  decide +kernel
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 126868627
noncomputable def c921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0f0c03d30f40f230f00fc0000c00f000031
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c921t⟩
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  decide +kernel
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 126868647
noncomputable def c922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330f40f203f80310000c0003f003d
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c922t⟩
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  decide +kernel
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 2878868407
noncomputable def c923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03c80fe0f0c03d0000c0000c4c3d
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c923t⟩
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  decide +kernel
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 4158868407
noncomputable def c924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf0f0c00f03f80f200f80c330f4c3100f7c000000c0000c4032
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c924t⟩
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 1) c924t.values = true := by
  decide +kernel
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 15678868407
noncomputable def c925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03c80fe0f0c03d0000c0000c4c3d
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c925t⟩
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  decide +kernel
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 16958868407
noncomputable def c926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3e03f83c300f4c3d0000c0000c40f2
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c926t⟩
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  decide +kernel
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 574868527
noncomputable def c927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff30f0cfc33ccc0030c0c0000c003c03c0c
noncomputable def c927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30cc80f203f8c3d33c4ff100f4f3d
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c927t⟩
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tl.values = true := by
  decide +kernel
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tr.values = true := by
  decide +kernel
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 574868547
noncomputable def c928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc7cccff33c0c0000c003c03f0c
noncomputable def c928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f203f8f3d3fc403d30f4332
noncomputable def c928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c928tl c928tr
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c928t⟩
theorem c928tl_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tl.values = true := by
  decide +kernel
theorem c928tr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tr.values = true := by
  decide +kernel
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c928tl c928tr (by decide +kernel) c928tl_closed c928tr_closed
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 574868727
noncomputable def c929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff0ffcfcf0cfcf3f03c03f00f000000c003303c3c
noncomputable def c929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f83c33cf433203c803d30f4cf100c43313fc433d
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c929t⟩
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tl.values = true := by
  decide +kernel
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tr.values = true := by
  decide +kernel
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 574868747
noncomputable def c930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc403133c7cfc0000c00f0f3ffc
noncomputable def c930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0fe0ff833230f4cfd3ff40f2
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c930t⟩
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tl.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tr.values = true := by
  decide +kernel
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 766868467
noncomputable def c931tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f7303d000c73031000f7f00c0c330f0000000030003c033f0cc
noncomputable def c931tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfcff3f33c3cff0f300fcfc0fe0c3cfc03e003c8c03e003fb30f3
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c931t⟩
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 2) c931tl.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 2) c931tr.values = true := by
  decide +kernel
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 2) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 6014868407
noncomputable def c932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf2c3c8cf230c8c3df0f40f200f7031f0c7c000000c0000c703d
noncomputable def c932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcfc33c00f033c3cf3fcc3f3cfcfcfec3f8cfe00cfff3
noncomputable def c932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c932tl c932tr
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c932t⟩
theorem c932tl_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tl.values = true := by
  decide +kernel
theorem c932tr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tr.values = true := by
  decide +kernel
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c932tl c932tr (by decide +kernel) c932tl_closed c932tr_closed
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 12414868407
noncomputable def c933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff7c3df3f403d0000c0000c4c3d
noncomputable def c933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3330fcccfe33c8ff203f8ffe
noncomputable def c933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c933tl c933tr
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c933t⟩
theorem c933tl_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tl.values = true := by
  decide +kernel
theorem c933tr_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tr.values = true := by
  decide +kernel
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c933tl c933tr (by decide +kernel) c933tl_closed c933tr_closed
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 18814868407
noncomputable def c934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8c3df0f7c3200c7c310000c00f00003d
noncomputable def c934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3f33fbcfef0cccff
noncomputable def c934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c934tl c934tr
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c934t⟩
theorem c934tl_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tl.values = true := by
  decide +kernel
theorem c934tr_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tr.values = true := by
  decide +kernel
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c934tl c934tr (by decide +kernel) c934tl_closed c934tr_closed
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 3518868407
noncomputable def c935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff4cfd03f70fdf3f703d30f40310000c0000f7c3d
noncomputable def c935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f3c3f30ff8ffe333cff203f8cf2fff40f20fc8cfe
noncomputable def c935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c935tl c935tr
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c935t⟩
theorem c935tl_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tl.values = true := by
  decide +kernel
theorem c935tr_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tr.values = true := by
  decide +kernel
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c935tl c935tr (by decide +kernel) c935tl_closed c935tr_closed
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 4798868407
noncomputable def c936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0f8cf2f3c80f2f0f7032c3cb03d30c403d00c40003003c00c0c4c3d
noncomputable def c936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccff03cccf0f3cff30fcf3f333cf0fe33fbcfef3cfff3
noncomputable def c936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c936tl c936tr
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c936t⟩
theorem c936tl_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tl.values = true := by
  decide +kernel
theorem c936tr_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tr.values = true := by
  decide +kernel
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c936tl c936tr (by decide +kernel) c936tl_closed c936tr_closed
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 16318868407
noncomputable def c937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf0f4cfdf3f403d0000c0000c4c3d
noncomputable def c937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fcccff0ffc3fe03c80fe33f8ffe
noncomputable def c937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c937tl c937tr
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c937t⟩
theorem c937tl_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tl.values = true := by
  decide +kernel
theorem c937tr_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tr.values = true := by
  decide +kernel
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c937tl c937tr (by decide +kernel) c937tl_closed c937tr_closed
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 17598868407
noncomputable def c938t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc3e03f83f300f4c3d0000c0000c40f2
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c938t⟩
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  decide +kernel
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 1150868427
noncomputable def c939tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe6a8abe79139aa0000528e69aabe7910002c6f9e24000000004000028000508000aabe78939a68000528
noncomputable def c939tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x178055f591bcd5f31a5ca7357cc69729cd000aa5ce6a91be7910bcd000aa5c6f34002a970bcd5f31a5c
noncomputable def c939tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3961779101252) c939tlll c939tllr
noncomputable def c939tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x17cc66540005f292810000002a65754e6637d64d538055f59005e6637d64d37998df5900000002281
noncomputable def c939tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6f1e002af34003800abcd2f1e002af35bcd5f319b56f34002a6d69cd000a9b52f357cc66d69cd5f319b5
noncomputable def c939tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 810943556021) c939tlrl c939tlrr
noncomputable def c939tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3633006869860) c939tll c939tlr
noncomputable def c939trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2f357cc5b45bcd000a6d1a7340029b469c7df31bcd000f7cc6f34bc7df31bcd6f1f7cc6f34bcd000a6d1
noncomputable def c939trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd538055f2f805e0157cbed378055f2f80000157c9ea7357cc5b440000153382000198cce080006637c9e
noncomputable def c939trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1910554957521) c939trll c939trlr
noncomputable def c939trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xe6a91be63cc002c6f98f3e69b1be63cf9a6aaf98f300011be520c002aaf98f3e6a8abe63cf54e66337ea017998cdfab4de66337ead378054dfab4de6637cbed53998df2f805e01537ead538054dfa80002af9483
noncomputable def c939tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25340116158) c939trl c939trr
noncomputable def c939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2871051463629) c939tl c939tr
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x11be557ce63702af7cc40050000), (unpackWindows 10 3 5 0x354e69bc01794e69bcd179ae6a9cd340028000), c939t⟩
theorem c939tlll_closed : every (GhostNGram.checkLocal c939M c939S 2) c939tlll.values = true := by
  decide +kernel
theorem c939tllr_closed : every (GhostNGram.checkLocal c939M c939S 2) c939tllr.values = true := by
  decide +kernel
theorem c939tll_closed : every (GhostNGram.checkLocal c939M c939S 2) c939tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3961779101252) c939tlll c939tllr (by decide +kernel) c939tlll_closed c939tllr_closed
theorem c939tlrl_closed : every (GhostNGram.checkLocal c939M c939S 2) c939tlrl.values = true := by
  decide +kernel
theorem c939tlrr_closed : every (GhostNGram.checkLocal c939M c939S 2) c939tlrr.values = true := by
  decide +kernel
theorem c939tlr_closed : every (GhostNGram.checkLocal c939M c939S 2) c939tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 810943556021) c939tlrl c939tlrr (by decide +kernel) c939tlrl_closed c939tlrr_closed
theorem c939tl_closed : every (GhostNGram.checkLocal c939M c939S 2) c939tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3633006869860) c939tll c939tlr (by decide +kernel) c939tll_closed c939tlr_closed
theorem c939trll_closed : every (GhostNGram.checkLocal c939M c939S 2) c939trll.values = true := by
  decide +kernel
theorem c939trlr_closed : every (GhostNGram.checkLocal c939M c939S 2) c939trlr.values = true := by
  decide +kernel
theorem c939trl_closed : every (GhostNGram.checkLocal c939M c939S 2) c939trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1910554957521) c939trll c939trlr (by decide +kernel) c939trll_closed c939trlr_closed
theorem c939trr_closed : every (GhostNGram.checkLocal c939M c939S 2) c939trr.values = true := by
  decide +kernel
theorem c939tr_closed : every (GhostNGram.checkLocal c939M c939S 2) c939tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25340116158) c939trl c939trr (by decide +kernel) c939trl_closed c939trr_closed
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 2) c939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2871051463629) c939tl c939tr (by decide +kernel) c939tl_closed c939tr_closed
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 1150868467
noncomputable def c940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff403d30f4cfd3f300310000c0033303f1
noncomputable def c940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcf3fe33cc3f303fb0fe03c83f2c0f83fe
noncomputable def c940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c940tl c940tr
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c940t⟩
theorem c940tl_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tl.values = true := by
  decide +kernel
theorem c940tr_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tr.values = true := by
  decide +kernel
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c940tl c940tr (by decide +kernel) c940tl_closed c940tr_closed
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 581428487
noncomputable def c941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce000c0f200f4c3d303800c00c4c000003000f000c31
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c941t⟩
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  decide +kernel
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 1029428487
noncomputable def c942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc0ff003c03303cc0cf000c03c03f00f000000c000c00cc030c0
noncomputable def c942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc33303cc0ce3038f0e00ccf3d30f433d3cc403130c433100f40f2
noncomputable def c942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c942tl c942tr
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c942t⟩
theorem c942tl_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tl.values = true := by
  decide +kernel
theorem c942tr_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tr.values = true := by
  decide +kernel
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c942tl c942tr (by decide +kernel) c942tl_closed c942tr_closed
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 1221428487
noncomputable def c943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f300cc0f33038c3d03c80ce30c400c00c4c000003000f00003d
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c943t⟩
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  decide +kernel
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 389428587
noncomputable def c944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce000c0f200f4c3d303800c00c4c000003000f000c31
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c944t⟩
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  decide +kernel
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 581428587
noncomputable def c945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce000c0f200f4c3d303800c00c4c000003000f000c31
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c945t⟩
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  decide +kernel
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 1029428587
noncomputable def c946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0c30cc003030c0f3033003c00c000003000f003f00
noncomputable def c946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33803303c8c0e3c38c3d0cf4f3130c433100f4f3d
noncomputable def c946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c946tl c946tr
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c946t⟩
theorem c946tl_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tl.values = true := by
  decide +kernel
theorem c946tr_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tr.values = true := by
  decide +kernel
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c946tl c946tr (by decide +kernel) c946tl_closed c946tr_closed
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 1221428587
noncomputable def c947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f300cc0f33038c3d03c80ce30c400c00c4c000003000f00003d
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c947t⟩
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  decide +kernel
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 1093428687
noncomputable def c948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfd30f7c3d00f4c31f0c703d00c403cc0f0c000003000f003031
noncomputable def c948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33333bcce0338c0ef03b0ce3fc83f2cfc8cf203cb0f2f3cbff2
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c948t⟩
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tl.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tr.values = true := by
  decide +kernel
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 389428787
noncomputable def c949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc000f0f00fc030c0f00030000030003003300
noncomputable def c949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce030c0f23038f0e00f4c3d00c4c313cc4f3d
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c949t⟩
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tl.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tr.values = true := by
  decide +kernel
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 581428787
noncomputable def c950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0031c303cc000f33003c00c000003000f003f00
noncomputable def c950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303030cf0e03380033cf40f23cc403d30f4c0e
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c950t⟩
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tl.values = true := by
  decide +kernel
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tr.values = true := by
  decide +kernel
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 1029428787
noncomputable def c951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f03fc00f00cc0f3033c0fc033003c00c000003000f0030c0
noncomputable def c951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3380f33038f3d03c8f0e30f4f3100f4c310cf00310cc433d
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c951t⟩
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tl.values = true := by
  decide +kernel
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tr.values = true := by
  decide +kernel
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 1221428787
noncomputable def c952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f33038c3d03c80ce30c403c00c4c000003000f00003d
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c952t⟩
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  decide +kernel
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 79028407
noncomputable def c953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ec00fcf2c3c8cf2303803dc0f40310000c00c0c40f2
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c953t⟩
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  decide +kernel
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 143028407
noncomputable def c954t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ec00fcf2c3c8cf2303803dc0f40310000c00c0c40f2
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c954t⟩
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  decide +kernel
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 399028407
noncomputable def c955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300303c8c0e00c4000300003d
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c955t⟩
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  decide +kernel
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 8271028407
noncomputable def c956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303b003300c03d0000c0000c40f2
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c956t⟩
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  decide +kernel
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 21071028407
noncomputable def c957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d00c433100f40c00000c003c00cc0
noncomputable def c957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf03c30cc033038f0ec00f303
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c957t⟩
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tl.values = true := by
  decide +kernel
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tr.values = true := by
  decide +kernel
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 719028407
noncomputable def c958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ec0cfcf2c3c8cf2303803dc0f40310000c00c0c40f2
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c958t⟩
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  decide +kernel
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 21263028407
noncomputable def c959tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccc00c300f0c00330000c00000030003c000c0c0
noncomputable def c959tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f73331000f403313f3000031cc0c43331
noncomputable def c959tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15552) c959tll c959tlr
noncomputable def c959trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ce0c038330e0033800f200cf4333dcccf40cf2
noncomputable def c959trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0cff003f00cfcccf333338c033303cc003f
noncomputable def c959tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c959trl c959trr
noncomputable def c959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c959tl c959tr
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c959t⟩
theorem c959tll_closed : every (GhostNGram.checkLocal c959M c959S 2) c959tll.values = true := by
  decide +kernel
theorem c959tlr_closed : every (GhostNGram.checkLocal c959M c959S 2) c959tlr.values = true := by
  decide +kernel
theorem c959tl_closed : every (GhostNGram.checkLocal c959M c959S 2) c959tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15552) c959tll c959tlr (by decide +kernel) c959tll_closed c959tlr_closed
theorem c959trl_closed : every (GhostNGram.checkLocal c959M c959S 2) c959trl.values = true := by
  decide +kernel
theorem c959trr_closed : every (GhostNGram.checkLocal c959M c959S 2) c959trr.values = true := by
  decide +kernel
theorem c959tr_closed : every (GhostNGram.checkLocal c959M c959S 2) c959tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c959trl c959trr (by decide +kernel) c959trl_closed c959trr_closed
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 2) c959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c959tl c959tr (by decide +kernel) c959tl_closed c959tr_closed
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 1039028407
noncomputable def c960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f33c380f2303b03300f4fc000c4f000000c00330033d
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c960t⟩
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  decide +kernel
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 1103028447
noncomputable def c961t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc0ef038cf203cb0f2f3c803d33c7cf100c40003003c0cc0c703d
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c961t⟩
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  decide +kernel
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 1103028527
noncomputable def c962t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec0cccf100f40f23033c0c0000c000030031
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c962t⟩
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  decide +kernel
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 1103028727
noncomputable def c963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff3cfcfcf0cfc0ff03c03f00f000000c003303c3c
noncomputable def c963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cf3f33c3b033cccc33d03c8ff10cc4cf100f4c0e
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c963t⟩
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tl.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tr.values = true := by
  decide +kernel
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 3791028407
noncomputable def c964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcb3f233c80f2c3cbcf203f403dc0f40310000c00c0c70fd
noncomputable def c964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cff3cf00fcf3fccec0cfc0effc8c0e3338cf3
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c964t⟩
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tl.values = true := by
  decide +kernel
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tr.values = true := by
  decide +kernel
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 8911028407
noncomputable def c965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f3f33fcf0f3c0cf33333ccc0e00f40f23c00000300030000c4f0e
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c965t⟩
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  decide +kernel
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 16591028407
noncomputable def c966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f403d30f40310000c00f000c31
noncomputable def c966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03ff03330380ce0f38cf3
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c966t⟩
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tl.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tr.values = true := by
  decide +kernel
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 21711028407
noncomputable def c967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf40310cc403d33003c00000c003c00fc0
noncomputable def c967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33cf3f33fcf3333038f0ec0cf0f3
noncomputable def c967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c967tl c967tr
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c967t⟩
theorem c967tl_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tl.values = true := by
  decide +kernel
theorem c967tr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tr.values = true := by
  decide +kernel
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c967tl c967tr (by decide +kernel) c967tl_closed c967tr_closed
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 789428487
noncomputable def c968tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c3033f00f30000c0c033000000c00f000f00
noncomputable def c968tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf100f4c31f0c4f31fc300310c3330c3c33031
noncomputable def c968tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c968tll c968tlr
noncomputable def c968trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e3c38cf2f3c8c0efcf40f230f7c3d3cf70f2
noncomputable def c968trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc333cccc0f3f338033033b0ce333b033
noncomputable def c968tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c968trl c968trr
noncomputable def c968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c968tl c968tr
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c968t⟩
theorem c968tll_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tll.values = true := by
  decide +kernel
theorem c968tlr_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tlr.values = true := by
  decide +kernel
theorem c968tl_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c968tll c968tlr (by decide +kernel) c968tll_closed c968tlr_closed
theorem c968trl_closed : every (GhostNGram.checkLocal c968M c968S 1) c968trl.values = true := by
  decide +kernel
theorem c968trr_closed : every (GhostNGram.checkLocal c968M c968S 1) c968trr.values = true := by
  decide +kernel
theorem c968tr_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c968trl c968trr (by decide +kernel) c968trl_closed c968trr_closed
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 1) c968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c968tl c968tr (by decide +kernel) c968tl_closed c968tr_closed
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 789428587
noncomputable def c969tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31fc03cc000303000000c00f000f00
noncomputable def c969tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333038f0e0338f3d3cc403d30f40f2
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c969t⟩
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tl.values = true := by
  decide +kernel
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tr.values = true := by
  decide +kernel
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 1) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 85428687
noncomputable def c970tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc000f0f00fc030c0f00030000030003003300
noncomputable def c970tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc033c0cc0e3c380ce30f4f3d30c4f3100f40f2
noncomputable def c970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c970tl c970tr
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c970t⟩
theorem c970tl_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tl.values = true := by
  decide +kernel
theorem c970tr_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tr.values = true := by
  decide +kernel
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c970tl c970tr (by decide +kernel) c970tl_closed c970tr_closed
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 149428687
noncomputable def c971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3df0f0031c0c703c0000c0000f0c3c
noncomputable def c971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc0e300fcf203cb0f233c8c0e
noncomputable def c971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c971tl c971tr
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c971t⟩
theorem c971tl_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tl.values = true := by
  decide +kernel
theorem c971tr_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tr.values = true := by
  decide +kernel
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c971tl c971tr (by decide +kernel) c971tl_closed c971tr_closed
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 725428687
noncomputable def c972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31fc03cc000f03000000c00f000f00
noncomputable def c972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc0ce30ccc0e30f4f3d03c8f0e
noncomputable def c972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c972tl c972tr
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c972t⟩
theorem c972tl_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tl.values = true := by
  decide +kernel
theorem c972tr_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tr.values = true := by
  decide +kernel
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c972tl c972tr (by decide +kernel) c972tl_closed c972tr_closed
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 789428687
noncomputable def c973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c7c31fcc7f3c0cf0f3c00c403cfc03cc00c000003003c003c03c3c
noncomputable def c973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cff3333cfc33f338c333ccc0ce3038f0efcf4c3df0f4f3d03c8cce
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c973t⟩
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tl.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tr.values = true := by
  decide +kernel
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 15455028407
noncomputable def c974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc310cc4cc0f3000313c03f000000c00f0000c0
noncomputable def c974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0e03383033cf40f200f4c3d0cf4c0e
noncomputable def c974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c974tl c974tr
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c974t⟩
theorem c974tl_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tl.values = true := by
  decide +kernel
theorem c974tr_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tr.values = true := by
  decide +kernel
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c974tl c974tr (by decide +kernel) c974tl_closed c974tr_closed
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 15583028407
noncomputable def c975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c03f03c8c0e0338c3100f7c000000c0000c4c3d
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c975t⟩
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  decide +kernel
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 15647028407
noncomputable def c976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc300fc0ce03c8c0e0c0cc3100f7c000000c0000c4c3d
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c976t⟩
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  decide +kernel
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 15775028407
noncomputable def c977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf31f30003130c4f000000c00f003f00
noncomputable def c977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0ce0c0cc0e30f4f3d03c8f0e
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c977t⟩
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tl.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tr.values = true := by
  decide +kernel
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 15839028407
noncomputable def c978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf31f30003130c4f000000c00f003f00
noncomputable def c978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0ce0c0cc0e30f4f3d03c8f0e
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c978t⟩
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tl.values = true := by
  decide +kernel
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tr.values = true := by
  decide +kernel
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 15967028407
noncomputable def c979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf31f30003130c4f000000c00f003f00
noncomputable def c979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03380030c0cc0e30f4f3d03c8f0e
noncomputable def c979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c979tl c979tr
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c979t⟩
theorem c979tl_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tl.values = true := by
  decide +kernel
theorem c979tr_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tr.values = true := by
  decide +kernel
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c979tl c979tr (by decide +kernel) c979tl_closed c979tr_closed
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 16095028407
noncomputable def c980tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc7cc000c4c313c03f000000c00f000cc0
noncomputable def c980tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c380ce0ccc0f230f433d3cf4c0e
noncomputable def c980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c980tl c980tr
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c980t⟩
theorem c980tl_closed : every (GhostNGram.checkLocal c980M c980S 1) c980tl.values = true := by
  decide +kernel
theorem c980tr_closed : every (GhostNGram.checkLocal c980M c980S 1) c980tr.values = true := by
  decide +kernel
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c980tl c980tr (by decide +kernel) c980tl_closed c980tr_closed
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 16415028407
noncomputable def c981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc310cc4cc0f3000313c03f000000c00f0000c0
noncomputable def c981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0e03383333cf40f200f4c3d0cf4c0e
noncomputable def c981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c981tl c981tr
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c981t⟩
theorem c981tl_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tl.values = true := by
  decide +kernel
theorem c981tr_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tr.values = true := by
  decide +kernel
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c981tl c981tr (by decide +kernel) c981tl_closed c981tr_closed
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 16543028407
noncomputable def c982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf31f30003130c4f000000c00f003f00
noncomputable def c982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0ce0cccc0e30f4f3d03c8f0e
noncomputable def c982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c982tl c982tr
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c982t⟩
theorem c982tl_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tl.values = true := by
  decide +kernel
theorem c982tr_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tr.values = true := by
  decide +kernel
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c982tl c982tr (by decide +kernel) c982tl_closed c982tr_closed
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 16607028407
noncomputable def c983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc7fc000c4c313c03f000000c00f003cc0
noncomputable def c983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc33303cc3f33038f0e30f4f3d03c80ce
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c983t⟩
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tl.values = true := by
  decide +kernel
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tr.values = true := by
  decide +kernel
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 18015028407
noncomputable def c984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3130c4cc003030c0f3033003c00c000003000f003f00
noncomputable def c984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0300fcc033c380ce0c0cf3d03c8c3d3cc403d0cf4c0e
noncomputable def c984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c984tl c984tr
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c984t⟩
theorem c984tl_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tl.values = true := by
  decide +kernel
theorem c984tr_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tr.values = true := by
  decide +kernel
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c984tl c984tr (by decide +kernel) c984tl_closed c984tr_closed
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 18079028407
noncomputable def c985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2c0f40f2c3cb0310000c0000c403d
noncomputable def c985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff03f30ffc03303bc0e300c03f
noncomputable def c985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c985tl c985tr
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c985t⟩
theorem c985tl_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tl.values = true := by
  decide +kernel
theorem c985tr_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tr.values = true := by
  decide +kernel
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c985tl c985tr (by decide +kernel) c985tl_closed c985tr_closed
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 18655028407
noncomputable def c986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7cc000c403d3c03f000000c00f000cc0
noncomputable def c986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30cc3333cccf0e3cf40f230380ce
noncomputable def c986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c986tl c986tr
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c986t⟩
theorem c986tl_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tl.values = true := by
  decide +kernel
theorem c986tr_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tr.values = true := by
  decide +kernel
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c986tl c986tr (by decide +kernel) c986tl_closed c986tr_closed
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 18719028407
noncomputable def c987t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc033f0c0cc300e0c33830f33c0f4f031000f7f000000003000000c400f2
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c987t⟩
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 2) c987t.values = true := by
  decide +kernel
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 21791028447
noncomputable def c988tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0310cc33330c000c4300c000003000cc003300c
noncomputable def c988tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f400fd303f4003d303c40cf1333c4c03d
noncomputable def c988tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c988tll c988tlr
noncomputable def c988trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ceccfc8300e3c03803f2003c830f2cc3c833f2
noncomputable def c988trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccfc033f0ccfc303f0f338fcce000ff303f
noncomputable def c988tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c988trl c988trr
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c988t⟩
theorem c988tll_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tll.values = true := by
  decide +kernel
theorem c988tlr_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tlr.values = true := by
  decide +kernel
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c988tll c988tlr (by decide +kernel) c988tll_closed c988tlr_closed
theorem c988trl_closed : every (GhostNGram.checkLocal c988M c988S 2) c988trl.values = true := by
  decide +kernel
theorem c988trr_closed : every (GhostNGram.checkLocal c988M c988S 2) c988trr.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c988trl c988trr (by decide +kernel) c988trl_closed c988trr_closed
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 2) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 1061428487
noncomputable def c989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c300313f03fc03033f003303c000000c003c03cc0
noncomputable def c989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f3cfcc0fec0cf33303c8c3e30f433d3cf4f3e
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c989t⟩
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tl.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tr.values = true := by
  decide +kernel
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 7717428587
noncomputable def c990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe003cc3d03c8c3e30300310000c00f00003d
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c990t⟩
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  decide +kernel
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 20517428587
noncomputable def c991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c30cc0f300c0c3c03f000000c00f0000c0
noncomputable def c991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3e3cf80fe0cf4f3d0cc403d30f40f2
noncomputable def c991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c991tl c991tr
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c991t⟩
theorem c991tl_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tl.values = true := by
  decide +kernel
theorem c991tr_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tr.values = true := by
  decide +kernel
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c991tl c991tr (by decide +kernel) c991tl_closed c991tr_closed
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 7717428787
noncomputable def c992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cfc03cc030f03000000c00f000f00
noncomputable def c992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3e03f80f200f4c3d3cf4c3e
noncomputable def c992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c992tl c992tr
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c992t⟩
theorem c992tl_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tl.values = true := by
  decide +kernel
theorem c992tr_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tr.values = true := by
  decide +kernel
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c992tl c992tr (by decide +kernel) c992tl_closed c992tr_closed
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 20517428787
noncomputable def c993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc030f3cc00f00fc03c03f000000c00f000cc0
noncomputable def c993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe03fc0f230f8f3e30f433d00c433100f4f3d
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c993t⟩
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tl.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tr.values = true := by
  decide +kernel
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 21871028407
noncomputable def c994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff43fd3ff4cfdf0f40fdf3f403d30c7c31f000000c000c0000c4c3d
noncomputable def c994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffff0ffc0330fccff3ffbcfe0ff80fe0fc8c3e33fbffe
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c994t⟩
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tl.values = true := by
  decide +kernel
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tr.values = true := by
  decide +kernel
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 175028407
noncomputable def c995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef00fcf2c3c8cf230f803dc0f40310000c00c0c40f2
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c995t⟩
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  decide +kernel
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 431028447
noncomputable def c996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0330fbc3e33c80f2c3cbcf200f4031c0c4c0c0000c00f03303d
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c996t⟩
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  decide +kernel
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 431028487
noncomputable def c997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0303c8c3ec00c0310000c00303003d
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c997t⟩
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  decide +kernel
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 431028527
noncomputable def c998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0300f40f230f8c0c0000c000030031
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c998t⟩
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  decide +kernel
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 431028547
noncomputable def c999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c0f230f80310000c00303003d
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c999t⟩
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  decide +kernel
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 431028727
noncomputable def c1000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4c3c3cf00fc33003c00000c003c00fc0
noncomputable def c1000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3f00ff03f30cc3e00f433d03c8f3e
noncomputable def c1000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1000tl c1000tr
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1000t⟩
theorem c1000tl_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tl.values = true := by
  decide +kernel
theorem c1000tr_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tr.values = true := by
  decide +kernel
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1000tl c1000tr (by decide +kernel) c1000tl_closed c1000tr_closed
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 22383028407
noncomputable def c1001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc83fd3ff40f200f40fd0000c0000c4cfd
noncomputable def c1001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff00cc3f33f83fe3ffbc3f
noncomputable def c1001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1001tl c1001tr
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1001t⟩
theorem c1001tl_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tl.values = true := by
  decide +kernel
theorem c1001tr_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tr.values = true := by
  decide +kernel
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1001tl c1001tr (by decide +kernel) c1001tl_closed c1001tr_closed
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 22511028407
noncomputable def c1002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff40f20ff4cfdf3f4ffdf0f403d30f7c000000c0000c40fd
noncomputable def c1002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcc3ff0ffcfffff83fe3ff8cfe30f80fef3fbc33
noncomputable def c1002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1002tl c1002tr
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1002t⟩
theorem c1002tl_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tl.values = true := by
  decide +kernel
theorem c1002tr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tr.values = true := by
  decide +kernel
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1002tl c1002tr (by decide +kernel) c1002tl_closed c1002tr_closed
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 22575028407
noncomputable def c1003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf23ff7ffdf3f40fd33f43fd30f7c3100f7c000000c0000c7c3d
noncomputable def c1003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcc3ff0ffcfffff83fe3ff8cfe30f80fef3fbc33
noncomputable def c1003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1003tl c1003tr
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1003t⟩
theorem c1003tl_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tl.values = true := by
  decide +kernel
theorem c1003tr_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tr.values = true := by
  decide +kernel
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1003tl c1003tr (by decide +kernel) c1003tl_closed c1003tr_closed
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 1071028427
noncomputable def c1004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccc3ef0f8cf203cb0f2f3c803d00c70313330000300300cf33303d
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1004t⟩
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  decide +kernel
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 1071028527
noncomputable def c1005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33cf80f230fbc3300c4ccc3f30f000000c000c3003d
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1005t⟩
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  decide +kernel
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 1071028547
noncomputable def c1006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33cf80f230fbc3300f4fcc00c4f000000c00333033d
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1006t⟩
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  decide +kernel
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 1071028727
noncomputable def c1007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4cfc0ff0ffc33003c00000c003c00fc0
noncomputable def c1007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3ccc3e00f433d03c8f3e
noncomputable def c1007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1007tl c1007tr
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1007t⟩
theorem c1007tl_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tl.values = true := by
  decide +kernel
theorem c1007tr_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tr.values = true := by
  decide +kernel
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1007tl c1007tr (by decide +kernel) c1007tl_closed c1007tr_closed
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 3695028407
noncomputable def c1008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf233f7cfd03c803d0000c0000c703d
noncomputable def c1008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333cffe30fbc3e0ffbffe
noncomputable def c1008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1008tl c1008tr
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1008t⟩
theorem c1008tl_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tl.values = true := by
  decide +kernel
theorem c1008tr_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tr.values = true := by
  decide +kernel
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1008tl c1008tr (by decide +kernel) c1008tl_closed c1008tr_closed
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 16495028407
noncomputable def c1009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd03c8c3df0f4cfd00c7c310000c00f00003d
noncomputable def c1009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc3330ffc3f0ff8ffe03f8cfef3fbffe
noncomputable def c1009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1009tl c1009tr
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1009t⟩
theorem c1009tl_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009tl.values = true := by
  decide +kernel
theorem c1009tr_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009tr.values = true := by
  decide +kernel
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1009tl c1009tr (by decide +kernel) c1009tl_closed c1009tr_closed
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 23023028407
noncomputable def c1010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20ff4ffd03c803d0000c0000c4cfd
noncomputable def c1010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc3333f83fe3ffbc3f
noncomputable def c1010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1010tl c1010tr
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1010t⟩
theorem c1010tl_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tl.values = true := by
  decide +kernel
theorem c1010tr_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tr.values = true := by
  decide +kernel
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1010tl c1010tr (by decide +kernel) c1010tl_closed c1010tr_closed
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 15413428487
noncomputable def c1011tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c330f3c00033003c00000030003c00033c0
noncomputable def c1011tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf433f1ccfc730313f33000310c0c40f31
noncomputable def c1011tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3276) c1011tll c1011tlr
noncomputable def c1011tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3cffc03f03cffccfef03f80cfe000fc3f3e033c8303ecfcf7303d03cf43f3d003c800fe
noncomputable def c1011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1011tl c1011tr
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 5 3 2 0xfcc3f00), c1011t⟩
theorem c1011tll_closed : every (GhostNGram.checkLocal c1011M c1011S 2) c1011tll.values = true := by
  decide +kernel
theorem c1011tlr_closed : every (GhostNGram.checkLocal c1011M c1011S 2) c1011tlr.values = true := by
  decide +kernel
theorem c1011tl_closed : every (GhostNGram.checkLocal c1011M c1011S 2) c1011tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3276) c1011tll c1011tlr (by decide +kernel) c1011tll_closed c1011tlr_closed
theorem c1011tr_closed : every (GhostNGram.checkLocal c1011M c1011S 2) c1011tr.values = true := by
  decide +kernel
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 2) c1011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1011tl c1011tr (by decide +kernel) c1011tl_closed c1011tr_closed
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 245428587
noncomputable def c1012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0f230f80310000c00033003d
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1012t⟩
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  decide +kernel
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 1333428687
noncomputable def c1013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f03fc00f00cc0f3033c0fc033003c00c000003000f0030c0
noncomputable def c1013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f3cf80f230f80fe0cf403d30f433100c4c313cc4f3d
noncomputable def c1013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1013tl c1013tr
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1013t⟩
theorem c1013tl_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tl.values = true := by
  decide +kernel
theorem c1013tr_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tr.values = true := by
  decide +kernel
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1013tl c1013tr (by decide +kernel) c1013tl_closed c1013tr_closed
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 2613428687
noncomputable def c1014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3df3f0031c0c70fc0000c0003f0cfc
noncomputable def c1014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc3e303fcf203cb0f233c8c3e
noncomputable def c1014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1014tl c1014tr
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1014t⟩
theorem c1014tl_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tl.values = true := by
  decide +kernel
theorem c1014tr_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tr.values = true := by
  decide +kernel
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1014tl c1014tr (by decide +kernel) c1014tl_closed c1014tr_closed
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 14133428687
noncomputable def c1015tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc003f3cc00f00fc03c03f000000c00f000cc0
noncomputable def c1015tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfcc3e3cf80fe0cf4f3d0cc403d30f40f2
noncomputable def c1015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1015tl c1015tr
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1015t⟩
theorem c1015tl_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tl.values = true := by
  decide +kernel
theorem c1015tr_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tr.values = true := by
  decide +kernel
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1015tl c1015tr (by decide +kernel) c1015tl_closed c1015tr_closed
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 15413428687
noncomputable def c1016t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0fc30ff0c0f8f03d003c830fe3c0c403fc000c7f000000003000003f0003d
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1016t⟩
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016t.values = true := by
  decide +kernel
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 5951028407
noncomputable def c1017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f403d30f40310000c00f000c31
noncomputable def c1017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3f3003c3fe03c8c3e03f8033
noncomputable def c1017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1017tl c1017tr
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1017t⟩
theorem c1017tl_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tl.values = true := by
  decide +kernel
theorem c1017tr_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tr.values = true := by
  decide +kernel
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1017tl c1017tr (by decide +kernel) c1017tl_closed c1017tr_closed
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 10687028407
noncomputable def c1018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c803d0cc8f000000c000c00031
noncomputable def c1018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0c3033cf3e30fbc3e0cfbf3e
noncomputable def c1018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1018tl c1018tr
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1018t⟩
theorem c1018tl_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tl.values = true := by
  decide +kernel
theorem c1018tr_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tr.values = true := by
  decide +kernel
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1018tl c1018tr (by decide +kernel) c1018tl_closed c1018tr_closed
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 11327028407
noncomputable def c1019tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc80f20cc403d0cf43c03f00f000000c003300031
noncomputable def c1019tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcffff80f3033cf3efcfbc3e3fc8c3e0cfbcfe
noncomputable def c1019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1019tl c1019tr
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1019t⟩
theorem c1019tl_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tl.values = true := by
  decide +kernel
theorem c1019tr_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tr.values = true := by
  decide +kernel
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1019tl c1019tr (by decide +kernel) c1019tl_closed c1019tr_closed
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 14143028447
noncomputable def c1020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2c0c403dc0f7c0c0000c003030031
noncomputable def c1020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0ff33ffc3e33cbcf230f80ff
noncomputable def c1020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1020tl c1020tr
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1020t⟩
theorem c1020tl_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tl.values = true := by
  decide +kernel
theorem c1020tr_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tr.values = true := by
  decide +kernel
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1020tl c1020tr (by decide +kernel) c1020tl_closed c1020tr_closed
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 14143028647
noncomputable def c1021t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc03ff0c0f8f03d003c830fe3c0c430fc000c7f0000000030000c0f0003d
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1021t⟩
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 2) c1021t.values = true := by
  decide +kernel
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 15679028407
noncomputable def c1022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3e03f83c300f4c3d0000c0000c40f2
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1022t⟩
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022t.values = true := by
  decide +kernel
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part048
