import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part150
noncomputable def c723M : Machine 4 := unpackMachine4 23101188657
noncomputable def c723tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2358b16faac04a201b2ab2358806caac04a2c5beab0002800048c00000000600a9280001808a4a0000602358800048c
noncomputable def c723tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4a365daab0128bd76aac8d62f5daab0128b176aac8d62f5beab0128d96faac8d6365beab2358b176aac
noncomputable def c723tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79655533228) c723tlll c723tllr
noncomputable def c723tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc362ecf651a80038b1ac6a000e2c4054800361501520000a06b1480002810000000ca06b148003615
noncomputable def c723tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x24362e36651aaecbb3dac6abb2ecf6b1aadebb3dac6a362ecf40092debb3d946ab7aecf40092ecbb3d
noncomputable def c723tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2549748382525) c723tlrl c723tlrr
noncomputable def c723tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2429032032940) c723tll c723tlr
noncomputable def c723trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x317691a946abb2e366b1aaecb8d90000c5bcc0ab1aadeb8d9ac6a362e3640092deb8d9946ab7ae3640092ecb8d9
noncomputable def c723trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4a2f5bd758128b16f5d68d62c5bd7580003d7694a8d6201b16980003d6f94a000165be528000597694a
noncomputable def c723trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671532454) c723trll c723trlr
noncomputable def c723trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8d6365d975a358bd765d604a365d975a358b1765d604a365bd75a358d96f5d604a2c5d9758128bd765d6
noncomputable def c723trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xac6abb2df1c0092ecb7c7946abb2df1e51aadeb7c7946a362df1eb1a8d8b7c70024b7adf1eb1aadeb7c7
noncomputable def c723trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14202775) c723trrl c723trrr
noncomputable def c723tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2429002642902) c723trl c723trr
noncomputable def c723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2549748381913) c723tl c723tr
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb2ecf5d98bb596f7adec5bc0362ecb5bd6362c0018000), (unpackWindows 9 3 5 0x5635946a004a3588251ac5202a40028000), c723t⟩
theorem c723tlll_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tlll.values = true := by
  decide +kernel
theorem c723tllr_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tllr.values = true := by
  decide +kernel
theorem c723tll_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79655533228) c723tlll c723tllr (by decide +kernel) c723tlll_closed c723tllr_closed
theorem c723tlrl_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tlrl.values = true := by
  decide +kernel
theorem c723tlrr_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tlrr.values = true := by
  decide +kernel
theorem c723tlr_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2549748382525) c723tlrl c723tlrr (by decide +kernel) c723tlrl_closed c723tlrr_closed
theorem c723tl_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2429032032940) c723tll c723tlr (by decide +kernel) c723tll_closed c723tlr_closed
theorem c723trll_closed : every (GhostNGram.checkLocal c723M c723S 2) c723trll.values = true := by
  decide +kernel
theorem c723trlr_closed : every (GhostNGram.checkLocal c723M c723S 2) c723trlr.values = true := by
  decide +kernel
theorem c723trl_closed : every (GhostNGram.checkLocal c723M c723S 2) c723trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671532454) c723trll c723trlr (by decide +kernel) c723trll_closed c723trlr_closed
theorem c723trrl_closed : every (GhostNGram.checkLocal c723M c723S 2) c723trrl.values = true := by
  decide +kernel
theorem c723trrr_closed : every (GhostNGram.checkLocal c723M c723S 2) c723trrr.values = true := by
  decide +kernel
theorem c723trr_closed : every (GhostNGram.checkLocal c723M c723S 2) c723trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14202775) c723trrl c723trrr (by decide +kernel) c723trrl_closed c723trrr_closed
theorem c723tr_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2429002642902) c723trl c723trr (by decide +kernel) c723trl_closed c723trr_closed
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 2) c723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2549748381913) c723tl c723tr (by decide +kernel) c723tl_closed c723tr_closed
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 23101508657
noncomputable def c724t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc03c20ccf800ff3c0c400f1000c3f0300c0f0f0cd
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c724t⟩
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 2) c724t.values = true := by
  decide +kernel
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 23101828657
noncomputable def c725tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a63292eaf0a98adebabc2a62c92eaf0a98be4babc000a0001230002ade648c00000000600a9280001800000b798600a988d8babc
noncomputable def c725tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x131abd6f92d015325be26531a806c92d4c6ac5be4b4054b16f8990000000ca040003cc32810152000d854054bd6f899
noncomputable def c725tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682796673) c725tll c725tlr
noncomputable def c725trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2c96f5a60000c5bcc080003d6f302000a01b169931abe5292d4c6a364a4b531aadf292d4c6ac94a4b531aca5292d
noncomputable def c725trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x54ca4b7c70000b7ade5c054b24b7c70152f92df1ca98ca525d62a62b7c9758a98b2525d62a62f9497580000d8b797
noncomputable def c725tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728145405398) c725trl c725trr
noncomputable def c725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1312860600621) c725tl c725tr
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x4a527ca4c9496f90d9292def5bd8b7806c9496f92d925adeb1b16b7980018000), (unpackWindows 4 3 5 0x2a6202a40028000), c725t⟩
theorem c725tll_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tll.values = true := by
  decide +kernel
theorem c725tlr_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tlr.values = true := by
  decide +kernel
theorem c725tl_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682796673) c725tll c725tlr (by decide +kernel) c725tll_closed c725tlr_closed
theorem c725trl_closed : every (GhostNGram.checkLocal c725M c725S 2) c725trl.values = true := by
  decide +kernel
theorem c725trr_closed : every (GhostNGram.checkLocal c725M c725S 2) c725trr.values = true := by
  decide +kernel
theorem c725tr_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728145405398) c725trl c725trr (by decide +kernel) c725trl_closed c725trr_closed
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 2) c725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1312860600621) c725tl c725tr (by decide +kernel) c725tl_closed c725tr_closed
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 23101988657
noncomputable def c726tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc310ffc0303c3c0c43f30000c3f0300ccc033f0
noncomputable def c726tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff03c0803c20ccf80fcd003c4f0cd033340302
noncomputable def c726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c726tl c726tr
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c726t⟩
theorem c726tl_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tl.values = true := by
  decide +kernel
theorem c726tr_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tr.values = true := by
  decide +kernel
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 2) c726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c726tl c726tr (by decide +kernel) c726tl_closed c726tr_closed
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 23102148657
noncomputable def c727tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0313f0c4303cfcfc3fff00f0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c727tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3e033fc03c2030080f020ccf8f3cd3ff34f0cd3fcc400f13f3340002
noncomputable def c727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c727tl c727tr
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c727t⟩
theorem c727tl_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tl.values = true := by
  decide +kernel
theorem c727tr_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tr.values = true := by
  decide +kernel
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 2) c727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c727tl c727tr (by decide +kernel) c727tl_closed c727tr_closed
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 23102628657
noncomputable def c728tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ccc4f0313f0c430fc0c0f03c3c0f3f3f3f0fc3c3fcf0fccc00030fc0c3fc30ffcc3fff0
noncomputable def c728tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fc3f3e003fc3c3e00fc8303e0ccf8f3cd3c334fccd3cc3400f13c034fc0d3fc34ffcd
noncomputable def c728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c728tl c728tr
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c728t⟩
theorem c728tl_closed : every (GhostNGram.checkLocal c728M c728S 2) c728tl.values = true := by
  decide +kernel
theorem c728tr_closed : every (GhostNGram.checkLocal c728M c728S 2) c728tr.values = true := by
  decide +kernel
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 2) c728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c728tl c728tr (by decide +kernel) c728tl_closed c728tr_closed
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 23102948657
noncomputable def c729t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ffc0cff00ffc33fe0c3f83cfe0fff80ff23c33403f23c0c40030fc0c0303c003c4333e
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c729t⟩
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 2) c729t.values = true := by
  decide +kernel
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 23103428657
noncomputable def c730tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c43ffc3c0c4303c000c3f03003fc033fc
noncomputable def c730tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc333e0fcf8ffcd3c334fccd3cf3403f2
noncomputable def c730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c730tl c730tr
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c730t⟩
theorem c730tl_closed : every (GhostNGram.checkLocal c730M c730S 2) c730tl.values = true := by
  decide +kernel
theorem c730tr_closed : every (GhostNGram.checkLocal c730M c730S 2) c730tr.values = true := by
  decide +kernel
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 2) c730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c730tl c730tr (by decide +kernel) c730tl_closed c730tr_closed
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 23103588657
noncomputable def c731t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf80cff3c334fccd00fc8f031003c4303c000c3f0300cff00ff1
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c731t⟩
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 2) c731t.values = true := by
  decide +kernel
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 23103748657
noncomputable def c732t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc03f203fc8333e3c0c400f1000c3f0300c0f0f0cd
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c732t⟩
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 2) c732t.values = true := by
  decide +kernel
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 24444868657
noncomputable def c733tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3cfcf0c3cf0f033cf3c3ff000c3c30fcc003c
noncomputable def c733tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf13fc7f3103c4cf130c7c31f3f03fcfff0f31
noncomputable def c733tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c733tll c733tlr
noncomputable def c733trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f8fcdff3403efc34ccd3037c0d3c37ccd
noncomputable def c733trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0f0c0ff3cfbf3e030ccff
noncomputable def c733tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c733trl c733trr
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c733t⟩
theorem c733tll_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tll.values = true := by
  decide +kernel
theorem c733tlr_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tlr.values = true := by
  decide +kernel
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c733tll c733tlr (by decide +kernel) c733tll_closed c733tlr_closed
theorem c733trl_closed : every (GhostNGram.checkLocal c733M c733S 1) c733trl.values = true := by
  decide +kernel
theorem c733trr_closed : every (GhostNGram.checkLocal c733M c733S 1) c733trr.values = true := by
  decide +kernel
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c733trl c733trr (by decide +kernel) c733trl_closed c733trr_closed
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 1) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 24572868657
noncomputable def c734tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c734tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdffc7c0dfc340f1fff3c31fcc7cf1
noncomputable def c734tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c734tll c734tlr
noncomputable def c734trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe0cf8f3efcf8c3e3f37fcd00fbc3e
noncomputable def c734trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff030c3c303ffcff
noncomputable def c734tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c734trl c734trr
noncomputable def c734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c734tl c734tr
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c734t⟩
theorem c734tll_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tll.values = true := by
  decide +kernel
theorem c734tlr_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tlr.values = true := by
  decide +kernel
theorem c734tl_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c734tll c734tlr (by decide +kernel) c734tll_closed c734tlr_closed
theorem c734trl_closed : every (GhostNGram.checkLocal c734M c734S 1) c734trl.values = true := by
  decide +kernel
theorem c734trr_closed : every (GhostNGram.checkLocal c734M c734S 1) c734trr.values = true := by
  decide +kernel
theorem c734tr_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c734trl c734trr (by decide +kernel) c734trl_closed c734trr_closed
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c734tl c734tr (by decide +kernel) c734tl_closed c734tr_closed
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 24636868657
noncomputable def c735tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c735tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc37ff1f0340f1fff3c31fcc7cf1
noncomputable def c735tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c735tll c735tlr
noncomputable def c735trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30cf8f3efcf8c3ef334fcdff37c3e
noncomputable def c735trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff00fc33f03ffcff
noncomputable def c735tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c735trl c735trr
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c735t⟩
theorem c735tll_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tll.values = true := by
  decide +kernel
theorem c735tlr_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tlr.values = true := by
  decide +kernel
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c735tll c735tlr (by decide +kernel) c735tll_closed c735tlr_closed
theorem c735trl_closed : every (GhostNGram.checkLocal c735M c735S 1) c735trl.values = true := by
  decide +kernel
theorem c735trr_closed : every (GhostNGram.checkLocal c735M c735S 1) c735trr.values = true := by
  decide +kernel
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c735trl c735trr (by decide +kernel) c735trl_closed c735trr_closed
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 1) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 24764868657
noncomputable def c736tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f3f3000c3c300cc3cf0
noncomputable def c736tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf037cf1ffc7f31f3f3ffcf0c40f1
noncomputable def c736tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c736tll c736tlr
noncomputable def c736trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfbc3e0cfbfcd3337ccd3f34c3e
noncomputable def c736trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff030c3c303ffcff
noncomputable def c736tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c736trl c736trr
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c736t⟩
theorem c736tll_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tll.values = true := by
  decide +kernel
theorem c736tlr_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tlr.values = true := by
  decide +kernel
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c736tll c736tlr (by decide +kernel) c736tll_closed c736tlr_closed
theorem c736trl_closed : every (GhostNGram.checkLocal c736M c736S 1) c736trl.values = true := by
  decide +kernel
theorem c736trr_closed : every (GhostNGram.checkLocal c736M c736S 1) c736trr.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c736trl c736trr (by decide +kernel) c736trl_closed c736trr_closed
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 24956868657
noncomputable def c737tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c737tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc37ff1f0340f1fff3c31fcc7cf1
noncomputable def c737tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c737tll c737tlr
noncomputable def c737trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf8f3efcf8c3ef334fcdff37c3e
noncomputable def c737trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff030c3c303ffcff
noncomputable def c737tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c737trl c737trr
noncomputable def c737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c737tl c737tr
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c737t⟩
theorem c737tll_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tll.values = true := by
  decide +kernel
theorem c737tlr_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tlr.values = true := by
  decide +kernel
theorem c737tl_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c737tll c737tlr (by decide +kernel) c737tll_closed c737tlr_closed
theorem c737trl_closed : every (GhostNGram.checkLocal c737M c737S 1) c737trl.values = true := by
  decide +kernel
theorem c737trr_closed : every (GhostNGram.checkLocal c737M c737S 1) c737trr.values = true := by
  decide +kernel
theorem c737tr_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c737trl c737trr (by decide +kernel) c737trl_closed c737trr_closed
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 1) c737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c737tl c737tr (by decide +kernel) c737tl_closed c737tr_closed
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 25084868657
noncomputable def c738tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c738tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc40f1f3c7c31f3f0ffcfff3f31
noncomputable def c738tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c738tll c738tlr
noncomputable def c738trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e30fbc3e0cf8fcdfc34ccdf337fcd
noncomputable def c738trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff03cc3f303ffcff
noncomputable def c738tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c738trl c738trr
noncomputable def c738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c738tl c738tr
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c738t⟩
theorem c738tll_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tll.values = true := by
  decide +kernel
theorem c738tlr_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tlr.values = true := by
  decide +kernel
theorem c738tl_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c738tll c738tlr (by decide +kernel) c738tll_closed c738tlr_closed
theorem c738trl_closed : every (GhostNGram.checkLocal c738M c738S 1) c738trl.values = true := by
  decide +kernel
theorem c738trr_closed : every (GhostNGram.checkLocal c738M c738S 1) c738trr.values = true := by
  decide +kernel
theorem c738tr_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c738trl c738trr (by decide +kernel) c738trl_closed c738trr_closed
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c738tl c738tr (by decide +kernel) c738tl_closed c738tr_closed
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 25148868657
noncomputable def c739tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c739tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0dffc4c0df0340f1fff3c31fcc7cf1
noncomputable def c739tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c739tll c739tlr
noncomputable def c739trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e30fbc3e0cfbfcd3337ccd3f3403e
noncomputable def c739trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff03cc3f303ffcff
noncomputable def c739tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c739trl c739trr
noncomputable def c739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c739tl c739tr
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c739t⟩
theorem c739tll_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tll.values = true := by
  decide +kernel
theorem c739tlr_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tlr.values = true := by
  decide +kernel
theorem c739tl_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c739tll c739tlr (by decide +kernel) c739tll_closed c739tlr_closed
theorem c739trl_closed : every (GhostNGram.checkLocal c739M c739S 1) c739trl.values = true := by
  decide +kernel
theorem c739trr_closed : every (GhostNGram.checkLocal c739M c739S 1) c739trr.values = true := by
  decide +kernel
theorem c739tr_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c739trl c739trr (by decide +kernel) c739trl_closed c739trr_closed
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 1) c739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c739tl c739tr (by decide +kernel) c739tl_closed c739tr_closed
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 25212868657
noncomputable def c740tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c740tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc37ff1f0340f1fff3c31fcc7cf1
noncomputable def c740tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c740tll c740tlr
noncomputable def c740trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe0cf8f3efcf8c3ef334fcdff37c3e
noncomputable def c740trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff03cc3f303ffcff
noncomputable def c740tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c740trl c740trr
noncomputable def c740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c740tl c740tr
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c740t⟩
theorem c740tll_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tll.values = true := by
  decide +kernel
theorem c740tlr_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tlr.values = true := by
  decide +kernel
theorem c740tl_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c740tll c740tlr (by decide +kernel) c740tll_closed c740tlr_closed
theorem c740trl_closed : every (GhostNGram.checkLocal c740M c740S 1) c740trl.values = true := by
  decide +kernel
theorem c740trr_closed : every (GhostNGram.checkLocal c740M c740S 1) c740trr.values = true := by
  decide +kernel
theorem c740tr_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c740trl c740trr (by decide +kernel) c740trl_closed c740trr_closed
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c740tl c740tr (by decide +kernel) c740tl_closed c740tr_closed
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 25276868657
noncomputable def c741tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c741tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc37ff1f0340f1fff3c31fcc7cf1
noncomputable def c741tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c741tll c741tlr
noncomputable def c741trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30cf8f3efcf8c3ef334fcdff37c3e
noncomputable def c741trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30fcf3f03ffcff
noncomputable def c741tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c741trl c741trr
noncomputable def c741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c741tl c741tr
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c741t⟩
theorem c741tll_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tll.values = true := by
  decide +kernel
theorem c741tlr_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tlr.values = true := by
  decide +kernel
theorem c741tl_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c741tll c741tlr (by decide +kernel) c741tll_closed c741tlr_closed
theorem c741trl_closed : every (GhostNGram.checkLocal c741M c741S 1) c741trl.values = true := by
  decide +kernel
theorem c741trr_closed : every (GhostNGram.checkLocal c741M c741S 1) c741trr.values = true := by
  decide +kernel
theorem c741tr_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c741trl c741trr (by decide +kernel) c741trl_closed c741trr_closed
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c741tl c741tr (by decide +kernel) c741tl_closed c741tr_closed
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 25404868657
noncomputable def c742tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f3cf000c3c30fcc03f0
noncomputable def c742tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1fcc40f1f3c7ffc33f3cfc3ff3c31
noncomputable def c742tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c742tll c742tlr
noncomputable def c742trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33eff34c3ef0fbccdf037f0d3334fcd
noncomputable def c742trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fffcf80f30fcccff
noncomputable def c742tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c742trl c742trr
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c742t⟩
theorem c742tll_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tll.values = true := by
  decide +kernel
theorem c742tlr_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tlr.values = true := by
  decide +kernel
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c742tll c742tlr (by decide +kernel) c742tll_closed c742tlr_closed
theorem c742trl_closed : every (GhostNGram.checkLocal c742M c742S 1) c742trl.values = true := by
  decide +kernel
theorem c742trr_closed : every (GhostNGram.checkLocal c742M c742S 1) c742trr.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c742trl c742trr (by decide +kernel) c742trl_closed c742trr_closed
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 25468868657
noncomputable def c743tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c743tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff103c7cf10fc7c31f3f0ffcfff3f31
noncomputable def c743tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c743tll c743tlr
noncomputable def c743trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e30fbc3e0cf8fcdfc34ccdf337fcd
noncomputable def c743trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff03cc3f303ffcff
noncomputable def c743tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c743trl c743trr
noncomputable def c743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c743tl c743tr
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c743t⟩
theorem c743tll_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tll.values = true := by
  decide +kernel
theorem c743tlr_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tlr.values = true := by
  decide +kernel
theorem c743tl_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c743tll c743tlr (by decide +kernel) c743tll_closed c743tlr_closed
theorem c743trl_closed : every (GhostNGram.checkLocal c743M c743S 1) c743trl.values = true := by
  decide +kernel
theorem c743trr_closed : every (GhostNGram.checkLocal c743M c743S 1) c743trr.values = true := by
  decide +kernel
theorem c743tr_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c743trl c743trr (by decide +kernel) c743trl_closed c743trr_closed
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c743tl c743tr (by decide +kernel) c743tl_closed c743tr_closed
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 25596868657
noncomputable def c744tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c744tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf037cf1ffc7f31f3f3ffcf0c40f1
noncomputable def c744tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c744tll c744tlr
noncomputable def c744trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfbc3e0cfbfcd3337ccd3f34c3e
noncomputable def c744trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff03cc3f303ffcff
noncomputable def c744tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c744trl c744trr
noncomputable def c744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c744tl c744tr
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c744t⟩
theorem c744tll_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tll.values = true := by
  decide +kernel
theorem c744tlr_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tlr.values = true := by
  decide +kernel
theorem c744tl_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c744tll c744tlr (by decide +kernel) c744tll_closed c744tlr_closed
theorem c744trl_closed : every (GhostNGram.checkLocal c744M c744S 1) c744trl.values = true := by
  decide +kernel
theorem c744trr_closed : every (GhostNGram.checkLocal c744M c744S 1) c744trr.values = true := by
  decide +kernel
theorem c744tr_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c744trl c744trr (by decide +kernel) c744trl_closed c744trr_closed
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 1) c744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c744tl c744tr (by decide +kernel) c744tl_closed c744tr_closed
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 1034348657
noncomputable def c745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc73f13fc70f1f0c40f10fc4cfcf3c0c3cc3c0030f0c00f033c3cfc
noncomputable def c745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f338033f03bc02c038cce0008ffdfff43fd33f7cfdcff7002
noncomputable def c745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c745tl c745tr
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c745t⟩
theorem c745tl_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tl.values = true := by
  decide +kernel
theorem c745tr_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tr.values = true := by
  decide +kernel
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c745tl c745tr (by decide +kernel) c745tl_closed c745tr_closed
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 523148657
noncomputable def c746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03000cc03303b002003bc0ef3f40f133f4c3c00c3c30f0c4002
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c746t⟩
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  decide +kernel
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 396748657
noncomputable def c747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4f3cfcf3c3c00c3c3030f033c
noncomputable def c747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc0e330fcfd33c7cf133f7032
noncomputable def c747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c747tl c747tr
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c747t⟩
theorem c747tl_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tl.values = true := by
  decide +kernel
theorem c747tr_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tr.values = true := by
  decide +kernel
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 1) c747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c747tl c747tr (by decide +kernel) c747tl_closed c747tr_closed
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 524748657
noncomputable def c748tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3323c3f7f0fdf00c8f031000c3f0300c0f000f1
noncomputable def c748tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff230fcbc3f203fcbccf2303cbc0f2333c803f2
noncomputable def c748tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c748tll c748tlr
noncomputable def c748trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0c30fc38ff0effc3bf30efc038330e3cc380f0e
noncomputable def c748trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff0c3fc33ff0ff3c30330c33c33cf0c0fc3
noncomputable def c748tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258243) c748trl c748trr
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249842) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c748t⟩
theorem c748tll_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tll.values = true := by
  decide +kernel
theorem c748tlr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tlr.values = true := by
  decide +kernel
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c748tll c748tlr (by decide +kernel) c748tll_closed c748tlr_closed
theorem c748trl_closed : every (GhostNGram.checkLocal c748M c748S 2) c748trl.values = true := by
  decide +kernel
theorem c748trr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748trr.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258243) c748trl c748trr (by decide +kernel) c748trl_closed c748trr_closed
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 2) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249842) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 1036748657
noncomputable def c749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3c0c8cfdf3f7c0ef0c4ffcfff0c3c00c3c300ff00f1
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c749t⟩
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  decide +kernel
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 1164748657
noncomputable def c750tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x174e0000b1e2ae200018380006f3b9160001b3a4e0adcb0000382000093a4e080006f3b3825c580000e0800000032810156000e254002800058c00000000600ab2800018001560000a069cb0000382
noncomputable def c750tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15c7de79b80091f79e6e972c001f9b8aba0007e6e772c001f9badcb0007e6e04b9bceed9b96e00fbb662bb9bceed98aee00fbb66000bbcedcb805580fba4604b803eed9b96e6f3bb66
noncomputable def c750tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3946538076958) c750tll c750tlr
noncomputable def c750trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x25cb6f3bcf20025bcef3c9dcb6f3bcf2b72c03ef3c9dcb00fbcf2972c03ef3c80576f3bcf2b72d9de79b9dcb6779e6e972d9de79b80576779e6e972c7de79badcb1f79e6e00259de79b8aba00fbcf2
noncomputable def c750trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4b99de776f96e6779ddbe5b87de776caee1f79ddb04b87de776caee6779ddb5d38001f76c0006779dcb01567de774cab88007db30000749d20c0006767483000b9de76ef96e0007ddb
noncomputable def c750tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3146985487602) c750trl c750trr
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2047390228078) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x379d80fbcef27de7674a4e9cece749c0038000), (unpackWindows 14 3 5 0x396e2e9c04b85772dcb4b96772c55d00091571015c02ac0028000), c750t⟩
theorem c750tll_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tll.values = true := by
  decide +kernel
theorem c750tlr_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tlr.values = true := by
  decide +kernel
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3946538076958) c750tll c750tlr (by decide +kernel) c750tll_closed c750tlr_closed
theorem c750trl_closed : every (GhostNGram.checkLocal c750M c750S 2) c750trl.values = true := by
  decide +kernel
theorem c750trr_closed : every (GhostNGram.checkLocal c750M c750S 2) c750trr.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3146985487602) c750trl c750trr (by decide +kernel) c750trl_closed c750trr_closed
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 2) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2047390228078) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 207468657
noncomputable def c751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7cfcf0c40f1c3c0c3c00c3c3003c0cfc
noncomputable def c751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c032f0cbc0ef0f4cfdcfc4ff1ffc7cfd
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c751t⟩
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tl.values = true := by
  decide +kernel
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tr.values = true := by
  decide +kernel
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 527468657
noncomputable def c752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00fc32f03bcfdf0f4cfd30c80f1f3f3c3103f0030f0c0c3c33f0c3d
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c752t⟩
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  decide +kernel
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 2316908657
noncomputable def c753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1c3c7cf000c3c3033c0c3c
noncomputable def c753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bccec0cfffd0ff73fd3ff7c0e
noncomputable def c753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c753tl c753tr
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c753t⟩
theorem c753tl_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tl.values = true := by
  decide +kernel
theorem c753tr_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tr.values = true := by
  decide +kernel
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c753tl c753tr (by decide +kernel) c753tl_closed c753tr_closed
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 3596908657
noncomputable def c754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdf0c40f1c3c7cf030f3c3000c0c3033c0031
noncomputable def c754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03fc0e333bcce3ff7ffdf3f43fdcff4c0e
noncomputable def c754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c754tl c754tr
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c754t⟩
theorem c754tl_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tl.values = true := by
  decide +kernel
theorem c754tr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tr.values = true := by
  decide +kernel
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c754tl c754tr (by decide +kernel) c754tl_closed c754tr_closed
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 8716908657
noncomputable def c755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7c3103c40fd33c3cf000c0c30f0c0c3c
noncomputable def c755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bccec0ccc0e0ff4ffdfff7c0e
noncomputable def c755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c755tl c755tr
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c755t⟩
theorem c755tl_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tl.values = true := by
  decide +kernel
theorem c755tr_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tr.values = true := by
  decide +kernel
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c755tl c755tr (by decide +kernel) c755tl_closed c755tr_closed
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 9996908657
noncomputable def c756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30c7c3103c7cf000c3c3033c0c3c
noncomputable def c756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fccec0cfc0e0ff4ffdfff4cce
noncomputable def c756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c756tl c756tr
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c756t⟩
theorem c756tl_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tl.values = true := by
  decide +kernel
theorem c756tr_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tr.values = true := by
  decide +kernel
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c756tl c756tr (by decide +kernel) c756tl_closed c756tr_closed
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 15116908657
noncomputable def c757tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7c3103c70f133c3cf000c0c30f0c0c3c
noncomputable def c757tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c0ffc0e333bcce3ff7ffdf3f43fdcff4c0e
noncomputable def c757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c757tl c757tr
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c757t⟩
theorem c757tl_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tl.values = true := by
  decide +kernel
theorem c757tr_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tr.values = true := by
  decide +kernel
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c757tl c757tr (by decide +kernel) c757tl_closed c757tr_closed
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 16396908657
noncomputable def c758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7c3103c70f1f3c0c3c00c3c3033c0c31
noncomputable def c758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bccec0cfffd0ff73fd3ff7c0e
noncomputable def c758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c758tl c758tr
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c758t⟩
theorem c758tl_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tl.values = true := by
  decide +kernel
theorem c758tr_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tr.values = true := by
  decide +kernel
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c758tl c758tr (by decide +kernel) c758tl_closed c758tr_closed
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 21516908657
noncomputable def c759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7c3103c7cf000c3c3033c0c3c
noncomputable def c759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffccec0cfc0e0ff4ffdfff4cce
noncomputable def c759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c759tl c759tr
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c759t⟩
theorem c759tl_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tl.values = true := by
  decide +kernel
theorem c759tr_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tr.values = true := by
  decide +kernel
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c759tl c759tr (by decide +kernel) c759tl_closed c759tr_closed
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 22796908657
noncomputable def c760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7c3103c4cf1f3c0c3c00c3c3033c3c3c
noncomputable def c760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bccec0cfffdf3f43fd3ff7c0e
noncomputable def c760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c760tl c760tr
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c760t⟩
theorem c760tl_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tl.values = true := by
  decide +kernel
theorem c760tr_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tr.values = true := by
  decide +kernel
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c760tl c760tr (by decide +kernel) c760tl_closed c760tr_closed
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 25356908657
noncomputable def c761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133f4ffcfff3c31f3c0c3c00c3c3033c03fc
noncomputable def c761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ff03333cfcf3f038cce0ff4ffdfff7cce
noncomputable def c761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c761tl c761tr
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c761t⟩
theorem c761tl_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tl.values = true := by
  decide +kernel
theorem c761tr_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tr.values = true := by
  decide +kernel
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c761tl c761tr (by decide +kernel) c761tl_closed c761tr_closed
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 1165868657
noncomputable def c762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4f3cfcf3c3c00c3c3030f033c
noncomputable def c762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfcc2f03bcfd33c7cf133f4cc2
noncomputable def c762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c762tl c762tr
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c762t⟩
theorem c762tl_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tl.values = true := by
  decide +kernel
theorem c762tr_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tr.values = true := by
  decide +kernel
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c762tl c762tr (by decide +kernel) c762tl_closed c762tr_closed
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 1166028657
noncomputable def c763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03b0333308cfdf3f7cc23cf40f10cf4c3c00c3c30f0c7f3d
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c763t⟩
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  decide +kernel
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 1167468657
noncomputable def c764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03b03333c8cfdf3f7cf2f0c4ffcfff0c3c00c3c300ff00f1
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c764t⟩
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  decide +kernel
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 3788908657
noncomputable def c765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c40fdc3f7c3100c3c3030f00f1
noncomputable def c765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3ccf3303bc0ec0cfcf3
noncomputable def c765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c765tl c765tr
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c765t⟩
theorem c765tl_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tl.values = true := by
  decide +kernel
theorem c765tr_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tr.values = true := by
  decide +kernel
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c765tl c765tr (by decide +kernel) c765tl_closed c765tr_closed
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 16588908657
noncomputable def c766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3cf03333cc3fff3f40f133f4c3c00c3c30f0c7c0e
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c766t⟩
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  decide +kernel
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 21708908657
noncomputable def c767tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fdfc3f4f0313fff3fffc003c4303c03ff0f0f0000c3f030fc3c03ffc
noncomputable def c767tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffff3fffc3cfc03f0cffff0cef00cff00e3cff7f3fd3c338f0f3
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c767t⟩
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tl.values = true := by
  decide +kernel
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tr.values = true := by
  decide +kernel
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 2) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 602348657
noncomputable def c768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf038003000800e30380f133f4c3c00c3c30f0c7cfd
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c768t⟩
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  decide +kernel
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 1050348657
noncomputable def c769tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x54aa8ceed0152adde7d4000337728101520000a0400000032810152000de54002d19b4dc2a7a056ef80002800048c00000000600a9280001800001466ee60a9eed5bbe0
noncomputable def c769tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x13dc000add34f70adab74ca99ed5b55e0152adaa938a99815b55e000caa3370ca9e8154c322a7bb5530c800281546262a5e00014380002a8c816000bb551898054800aa3e
noncomputable def c769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 85525250) c769tl c769tr
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x519bdab6056f6aa01545518ada80050000), (unpackWindows 4 3 5 0x2a7a02a40028000), c769t⟩
theorem c769tl_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tl.values = true := by
  decide +kernel
theorem c769tr_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tr.values = true := by
  decide +kernel
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 2) c769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 85525250) c769tl c769tr (by decide +kernel) c769tl_closed c769tr_closed
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 1242348657
noncomputable def c770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f3f03800e3038033f3f40f133f4c3c00c3c30f0c4002
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c770t⟩
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  decide +kernel
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 91148657
noncomputable def c771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf038003000800e30380f133f4c3c00c3c30f0c7cfd
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c771t⟩
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  decide +kernel
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 155148657
noncomputable def c772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3303bc0e0008cfdf3f400e03c4031f0c7c3000c0c3030f00fd
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c772t⟩
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  decide +kernel
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 219148657
noncomputable def c773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf038003000800e30380f133f4c3c00c3c30f0c7cfd
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c773t⟩
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 1) c773t.values = true := by
  decide +kernel
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 283148657
noncomputable def c774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf038003000800e30380f133f4c3c00c3c30f0c7cfd
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c774t⟩
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  decide +kernel
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 411148657
noncomputable def c775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf038003000800e30380f133f4c3c00c3c30f0c7cfd
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c775t⟩
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  decide +kernel
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 475148657
noncomputable def c776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3303bc0e0008cfdf3f400e03c4031f0c7c3000c0c3030f00fd
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c776t⟩
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  decide +kernel
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 539148657
noncomputable def c777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf038003000800e30380f133f4c3c00c3c30f0c7cfd
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c777t⟩
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  decide +kernel
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 603148657
noncomputable def c778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf038003000800e30380f133f4c3c00c3c30f0c7cfd
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c778t⟩
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 1) c778t.values = true := by
  decide +kernel
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 731148657
noncomputable def c779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf038033003bcfd0008c0e03f7c3103c7c3000c0c3030f0cfd
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c779t⟩
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  decide +kernel
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 795148657
noncomputable def c780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0e00cc00ef3f4002303bc3103c4c3c00c3c3030c4cfd
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c780t⟩
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  decide +kernel
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 923148657
noncomputable def c781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc33f03800e3038033f3f40f133f4c3c00c3c30f0c4002
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c781t⟩
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 1) c781t.values = true := by
  decide +kernel
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 1115148657
noncomputable def c782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf038033000800e30380f133f4c3c00c3c30f0c7cfd
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c782t⟩
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  decide +kernel
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 1179148657
noncomputable def c783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf133f7f31fcf3c3103c4c3cf0f3f3000c3c30f3c0f3c
noncomputable def c783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc3333c3bf0ef33800e30380023ff7ffd030bc0e
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c783t⟩
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tl.values = true := by
  decide +kernel
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tr.values = true := by
  decide +kernel
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 1243148657
noncomputable def c784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f3f03800e3038033f3f40f133f4c3c00c3c30f0c4002
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c784t⟩
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  decide +kernel
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 92748657
noncomputable def c785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0380c3003bcfd00c8c0e03c4c31f0c403c00c3c3030f0cfd
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c785t⟩
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  decide +kernel
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 220748657
noncomputable def c786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0380c300c800e30380f133f4c3c00c3c30f0c7cfd
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c786t⟩
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  decide +kernel
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 412748657
noncomputable def c787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc40f13cf3f3cf0c7cf030f033000c3c30fcc3c3c
noncomputable def c787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3380c3f038f0efc380320038ffd33f7cfdfff4c0e
noncomputable def c787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c787tl c787tr
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c787t⟩
theorem c787tl_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tl.values = true := by
  decide +kernel
theorem c787tr_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tr.values = true := by
  decide +kernel
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c787tl c787tr (by decide +kernel) c787tl_closed c787tr_closed
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 476748657
noncomputable def c788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c7cf10cc7f3cf0c7f31f0f3cf030f3f3000c3c3033c0f3c
noncomputable def c788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3380c3fc3830e3c38cce30380320038ffdf3f43fdfff7c0e
noncomputable def c788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c788tl c788tr
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c788t⟩
theorem c788tl_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tl.values = true := by
  decide +kernel
theorem c788tr_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tr.values = true := by
  decide +kernel
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c788tl c788tr (by decide +kernel) c788tl_closed c788tr_closed
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 540748657
noncomputable def c789tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c7cf1fcf3c31fcc4c3cf0f3f3000c3c30f3c0f3c
noncomputable def c789tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3380c3f038f0efc38332003bffdf3f4ffd00c8c0e
noncomputable def c789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c789tl c789tr
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c789t⟩
theorem c789tl_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tl.values = true := by
  decide +kernel
theorem c789tr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tr.values = true := by
  decide +kernel
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c789tl c789tr (by decide +kernel) c789tl_closed c789tr_closed
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 604748657
noncomputable def c790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf133f7f31fcf3c3103c4c3cf0f3f3000c3c30f3c0f3c
noncomputable def c790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c0c3fc3bcce000cc0ef0380323ff7ffd0038f0e
noncomputable def c790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c790tl c790tr
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c790t⟩
theorem c790tl_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tl.values = true := by
  decide +kernel
theorem c790tr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tr.values = true := by
  decide +kernel
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c790tl c790tr (by decide +kernel) c790tl_closed c790tr_closed
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 732748657
noncomputable def c791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0380f300c800e30380f133f4c3c00c3c30f0c7cfd
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c791t⟩
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  decide +kernel
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 860748657
noncomputable def c792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0380f300c800e30380f133f4c3c00c3c30f0c7cfd
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c792t⟩
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  decide +kernel
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 1052748657
noncomputable def c793t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf33c03bf00e00038f0fd000c8300e003c433fc3c0c403f0000c3f0300c0f00ff1
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c793t⟩
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 2) c793t.values = true := by
  decide +kernel
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 1180748657
noncomputable def c794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f330383f2003bc0ef3f40f133f4c3c00c3c30f0c4032
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c794t⟩
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  decide +kernel
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 1244748657
noncomputable def c795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fccc0e00c800ef0380f133f4c3c00c3c30f0c7cfd
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c795t⟩
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  decide +kernel
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 3870188657
noncomputable def c796t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3c03c300ef0008f002fc03800f13c3f4303c000c3f0303c0c40002
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c796t⟩
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 2) c796t.values = true := by
  decide +kernel
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 3871788657
noncomputable def c797t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c03c0f0ffc03803f203fc833cef00c800f13c3f4303c000c3f0303c0c4f0f2
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c797t⟩
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 2) c797t.values = true := by
  decide +kernel
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 6172908657
noncomputable def c798tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fc0fff03ff03ffc0303c0cfc0f3f0000c3f0303c3c00ff0
noncomputable def c798tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3383ffd3fff7f00e0cff4f3fd003c40ff13c3f40ffd
noncomputable def c798tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c798tll c798tlr
noncomputable def c798trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc033303cfc0f30ff38ffce0cf38f3cefcf3bffce
noncomputable def c798trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc3cf30f03c3c3f0ff3fccf00ff0fcc0ff333fcc330f
noncomputable def c798tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c798trl c798trr
noncomputable def c798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c798tl c798tr
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c798t⟩
theorem c798tll_closed : every (GhostNGram.checkLocal c798M c798S 2) c798tll.values = true := by
  decide +kernel
theorem c798tlr_closed : every (GhostNGram.checkLocal c798M c798S 2) c798tlr.values = true := by
  decide +kernel
theorem c798tl_closed : every (GhostNGram.checkLocal c798M c798S 2) c798tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c798tll c798tlr (by decide +kernel) c798tll_closed c798tlr_closed
theorem c798trl_closed : every (GhostNGram.checkLocal c798M c798S 2) c798trl.values = true := by
  decide +kernel
theorem c798trr_closed : every (GhostNGram.checkLocal c798M c798S 2) c798trr.values = true := by
  decide +kernel
theorem c798tr_closed : every (GhostNGram.checkLocal c798M c798S 2) c798tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c798trl c798trr (by decide +kernel) c798trl_closed c798trr_closed
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 2) c798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c798tl c798tr (by decide +kernel) c798tl_closed c798tr_closed
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 8990188657
noncomputable def c799t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf00ffc038000f3c00800fd3c3f4300e003c400313c0c7f030000c030300c0f0303d
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c799t⟩
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 2) c799t.values = true := by
  decide +kernel
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 8991788657
noncomputable def c800tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f3f330fc3c3fcf00f0c3fc30000c03030fc0c03330
noncomputable def c800tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f4303d0f0f400fd3f0c4f331000c4f031030c400f1
noncomputable def c800tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15420) c800tll c800tlr
noncomputable def c800trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3bf00e0f03bfc0e3f0c8f3323f3f4f3fd3c0c8300e
noncomputable def c800trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc3c0c0f3f03c030fff338000f0c33bf0ce0f338f00f
noncomputable def c800tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258830) c800trl c800trr
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c800t⟩
theorem c800tll_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tll.values = true := by
  decide +kernel
theorem c800tlr_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tlr.values = true := by
  decide +kernel
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15420) c800tll c800tlr (by decide +kernel) c800tll_closed c800tlr_closed
theorem c800trl_closed : every (GhostNGram.checkLocal c800M c800S 2) c800trl.values = true := by
  decide +kernel
theorem c800trr_closed : every (GhostNGram.checkLocal c800M c800S 2) c800trr.values = true := by
  decide +kernel
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 2) c800tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258830) c800trl c800trr (by decide +kernel) c800trl_closed c800trr_closed
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 2) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 10269068657
noncomputable def c801t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c03c00020c03bf00e3c0c400f1000c3f0300c0f0f0fd
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c801t⟩
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 2) c801t.values = true := by
  decide +kernel
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 10269228657
noncomputable def c802t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf00f0c038f0fd0000bf00e003c400313c0c7f030000c030300c0f000fd
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c802t⟩
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 2) c802t.values = true := by
  decide +kernel
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 10269388657
noncomputable def c803t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c03c00020c03bf00e3c0c400f1000c3f0300c0f0f0fd
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c803t⟩
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 2) c803t.values = true := by
  decide +kernel
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 10269868657
noncomputable def c804t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c03c00020c03bf00e3c0c400f1000c3f0300c0f0f0fd
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c804t⟩
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 2) c804t.values = true := by
  decide +kernel
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 10270028657
noncomputable def c805t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf00f0c038f0fd0000bf00e003c400313c0c7f030000c030300c0f000fd
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c805t⟩
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 2) c805t.values = true := by
  decide +kernel
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 10270188657
noncomputable def c806t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c03c00020c03bf00e3c0c400f1000c3f0300c0f0f0fd
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c806t⟩
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 2) c806t.values = true := by
  decide +kernel
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 10270668657
noncomputable def c807t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3c03c300e3c3f40032fc038f031003c7f030000c030300c0f000fd
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c807t⟩
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 2) c807t.values = true := by
  decide +kernel
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 10270988657
noncomputable def c808tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f5380003820152000de54e738000382a9ce0000e08054800028100000000600a928000180000a00012300000003281
noncomputable def c808tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x54800a93f000ea932f08f7a800abca0000a93205ef5b8000aaa00012640e08a97800050e000a054989807b8152ab2
noncomputable def c808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2987820843906) c808tl c808tr
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x2a4a9300050000), (unpackWindows 11 3 5 0x17adc07bd6f53dea02a6f53d4e739ce001c0028000), c808t⟩
theorem c808tl_closed : every (GhostNGram.checkLocal c808M c808S 2) c808tl.values = true := by
  decide +kernel
theorem c808tr_closed : every (GhostNGram.checkLocal c808M c808S 2) c808tr.values = true := by
  decide +kernel
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 2) c808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2987820843906) c808tl c808tr (by decide +kernel) c808tl_closed c808tr_closed
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 10271468657
noncomputable def c809tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1038ca0405480002810000000ca06739815b9dc2a66aa66771339815b9dc0153466e77133980199dc4ce6001e77273980079dc000a000123000000001802a4a00006000003207180000ac81d23273980199dc
noncomputable def c809tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x152002a8fe73b800add20000aa3205d33b8154cb2000a055189a73b8000caa2a6eaa3370800051903822a66aa32fb673b80003824ce60552f967398000b9d01534642e767398000be59ce6002afb4a97800050e
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682810261) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xaa5190551800299038000), (unpackWindows 6 3 5 0x2739a6732a6602a40028000), c809t⟩
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tl.values = true := by
  decide +kernel
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tr.values = true := by
  decide +kernel
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 2) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682810261) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 10271628657
noncomputable def c810t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c03c00320c03bf00e3c0c400f1000c3f0300c0f0f0fd
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c810t⟩
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 2) c810t.values = true := by
  decide +kernel
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 10271788657
noncomputable def c811t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf00f0c03803f203fcbf00e000c800f13c3f4303c000c3f0303c0c400f2
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c811t⟩
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 2) c811t.values = true := by
  decide +kernel
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 11996908657
noncomputable def c812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303fc0ef3f4c0e000c0fdf0c40f130f003030c3c3000c4cfd
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c812t⟩
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  decide +kernel
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 20509388657
noncomputable def c813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7cfcf0c40f103f30fc00c3c3030f0cfc
noncomputable def c813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff00bc0e30fc002f0f4cfdf3f7002
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c813t⟩
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tl.values = true := by
  decide +kernel
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tr.values = true := by
  decide +kernel
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 20510188657
noncomputable def c814tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7cfcf0c40f130f00fc00c3c3003c0cfc
noncomputable def c814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff03803f30ffc02f0f4cfdf3f4c0e
noncomputable def c814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c814tl c814tr
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c814t⟩
theorem c814tl_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tl.values = true := by
  decide +kernel
theorem c814tr_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tr.values = true := by
  decide +kernel
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c814tl c814tr (by decide +kernel) c814tl_closed c814tr_closed
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 20511788657
noncomputable def c815tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c03f0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c815tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7cf10fc7ff1f0c7f31f3f0ffcfff00f1
noncomputable def c815tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c815tll c815tlr
noncomputable def c815trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcbc32fccbcf2f3f4ffd3cf7f3d33f7ffd
noncomputable def c815trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f3f3bfcefc38ccef338c3f
noncomputable def c815tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c815trl c815trr
noncomputable def c815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c815tl c815tr
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c815t⟩
theorem c815tll_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tll.values = true := by
  decide +kernel
theorem c815tlr_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tlr.values = true := by
  decide +kernel
theorem c815tl_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c815tll c815tlr (by decide +kernel) c815tll_closed c815tlr_closed
theorem c815trl_closed : every (GhostNGram.checkLocal c815M c815S 1) c815trl.values = true := by
  decide +kernel
theorem c815trr_closed : every (GhostNGram.checkLocal c815M c815S 1) c815trr.values = true := by
  decide +kernel
theorem c815tr_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c815trl c815trr (by decide +kernel) c815trl_closed c815trr_closed
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c815tl c815tr (by decide +kernel) c815tl_closed c815tr_closed
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 23069228657
noncomputable def c816tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fdcc008c33d300f4033d303f4c0313c0c7f030000c330300c0f000f1
noncomputable def c816tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc33fcc338c03f3c0ff300efc0383cc2cc3080cc2cf30830ce
noncomputable def c816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c816tl c816tr
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3300), c816t⟩
theorem c816tl_closed : every (GhostNGram.checkLocal c816M c816S 2) c816tl.values = true := by
  decide +kernel
theorem c816tr_closed : every (GhostNGram.checkLocal c816M c816S 2) c816tr.values = true := by
  decide +kernel
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 2) c816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c816tl c816tr (by decide +kernel) c816tl_closed c816tr_closed
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 23069548657
noncomputable def c817t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03f00cfc0cc2fc03830ce3c0c400f1000c3f0300c0f0f0fd
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c817t⟩
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 2) c817t.values = true := by
  decide +kernel
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 23069868657
noncomputable def c818tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xae6ea9b3312f9baa6ccc4ae6ec8b3312f9bb22ccc42a6aa9b3310002800048c000ac899232f9b800018000000000600a9280001800000c898600a9ab22ccc4
noncomputable def c818tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4d733646ec737ccd91bb1cdf20002ea535cc591bb1cdf31646ec4054800379501531646a640000003281be6e002b33005480002810001130ca04054cd91a99
noncomputable def c818tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2996679257292) c818tll c818tlr
noncomputable def c818trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbe6f1645998a9acd91666000a054d898a9ac591666ae6f1645998a97800050ebe5e00014380004591302cdf2054eec737c80037dd00013644c08002c591626
noncomputable def c818trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4d72a9b237f37caa6c8df0152c8b235d35cb22c8dfcdf2c8b237c0002a6c8970152002a6fef9b8153666be6f364599ab9b81536660000c8b225f37c800a9bf
noncomputable def c818tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2996760548966) c818trl c818trr
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1330501729201) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x2a736462c8aa6c645800299130000), (unpackWindows 8 3 5 0xcdf29ae6f9bd7372a6a02a40028000), c818t⟩
theorem c818tll_closed : every (GhostNGram.checkLocal c818M c818S 2) c818tll.values = true := by
  decide +kernel
theorem c818tlr_closed : every (GhostNGram.checkLocal c818M c818S 2) c818tlr.values = true := by
  decide +kernel
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 2) c818tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2996679257292) c818tll c818tlr (by decide +kernel) c818tll_closed c818tlr_closed
theorem c818trl_closed : every (GhostNGram.checkLocal c818M c818S 2) c818trl.values = true := by
  decide +kernel
theorem c818trr_closed : every (GhostNGram.checkLocal c818M c818S 2) c818trr.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 2) c818tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2996760548966) c818trl c818trr (by decide +kernel) c818trl_closed c818trr_closed
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 2) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1330501729201) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 23070028657
noncomputable def c819t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfc3cce3c0fff00e00ff40cc20c33800f13c0c403310f3c00030fc0c030f00c0f0f0fd
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c819t⟩
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 2) c819t.values = true := by
  decide +kernel
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 23070188657
noncomputable def c820tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3fd3c3f4fcfd3ccc4f0313f0c400f10c0f3f0f0ff3c3fc30000c3f030fccc03c3c
noncomputable def c820tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcf33f3c0fc3cceff338fc3f0c33bfc0efcc380cc2030080302fc03bf0ce
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c820t⟩
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tl.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tr.values = true := by
  decide +kernel
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 2) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 23070668657
noncomputable def c821tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf9b800acccbe6e002b330003aa6ccc43e6ea9b3312f9baa6ccc4000a0001230f9bb22ccc400000000600a928000180be6e0000602f9bb22ccc4
noncomputable def c821tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcdf2054eec407ccd91bb1cdf33646ec407c8153bb1cdf20002ea407cc591bb101520000a0400000032810152000de5737cc591bb1
noncomputable def c821tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 992136404) c821tll c821tlr
noncomputable def c821trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3e6f3645998f9bc591666be6f1645998003cd91666be5e0001438002815362600013644e0800045953822a5e0001438003c591666
noncomputable def c821trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcdf2a9b237c07cb22c8dfcdf2c8b237c07caa6c8df0000c8b2a7c054800a9bf3e6e054d99af9b81536660000a9b225f37c800a9bf
noncomputable def c821tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3271638455910) c821trl c821trr
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3538113542109) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x54e6c8c59154d8c8b00050000), (unpackWindows 8 3 5 0xcdf203e6f9b9f370152001c0028000), c821t⟩
theorem c821tll_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tll.values = true := by
  decide +kernel
theorem c821tlr_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tlr.values = true := by
  decide +kernel
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 992136404) c821tll c821tlr (by decide +kernel) c821tll_closed c821tlr_closed
theorem c821trl_closed : every (GhostNGram.checkLocal c821M c821S 2) c821trl.values = true := by
  decide +kernel
theorem c821trr_closed : every (GhostNGram.checkLocal c821M c821S 2) c821trr.values = true := by
  decide +kernel
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3271638455910) c821trl c821trr (by decide +kernel) c821trl_closed c821trr_closed
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 2) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3538113542109) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 23070988657
noncomputable def c822tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c8fcfd3cff400f13f0c4f3313c3f43c3cff3c0303cfccc00030fc0c3fc30fc3c0f031
noncomputable def c822tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ccfcfc3f00cfcf03fff338003f030fff0cefcc3830ceff038300efc0383c0e0cc383cce
noncomputable def c822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c822tl c822tr
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c822t⟩
theorem c822tl_closed : every (GhostNGram.checkLocal c822M c822S 2) c822tl.values = true := by
  decide +kernel
theorem c822tr_closed : every (GhostNGram.checkLocal c822M c822S 2) c822tr.values = true := by
  decide +kernel
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 2) c822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c822tl c822tr (by decide +kernel) c822tl_closed c822tr_closed
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 23071468657
noncomputable def c823tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff13ccc400f13c0c43c3c0cff0fc3100fc3f0f0ff3c3fc30000c3f030fccc0303c
noncomputable def c823tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcf33f3c0fc3cceff338fc3f0c33bfc0efcc380cf23f3f4f3fdfc03bf0ce
noncomputable def c823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c823tl c823tr
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c823t⟩
theorem c823tl_closed : every (GhostNGram.checkLocal c823M c823S 2) c823tl.values = true := by
  decide +kernel
theorem c823tr_closed : every (GhostNGram.checkLocal c823M c823S 2) c823tr.values = true := by
  decide +kernel
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 2) c823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c823tl c823tr (by decide +kernel) c823tl_closed c823tr_closed
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part150
