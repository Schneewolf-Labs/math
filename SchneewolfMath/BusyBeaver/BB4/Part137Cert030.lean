import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c2076M : Machine 4 := unpackMachine4 16677411297
noncomputable def c2076tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40c1c304cfdcf30fcc00c3c300f33fcc
noncomputable def c2076tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30fbc3e03fccf2ccc8f32fccbcf2
noncomputable def c2076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2076tl c2076tr
noncomputable def c2076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2076t⟩
theorem c2076tl_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076tl.values = true := by
  decide +kernel
theorem c2076tr_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076tr.values = true := by
  decide +kernel
theorem c2076t_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2076tl c2076tr (by decide +kernel) c2076tl_closed c2076tr_closed
noncomputable def c2076 : VerifiedNonhalting4 := ⟨c2076M,
  GhostNGram.check_neverHalts c2076M c2076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2076t_closed)⟩
noncomputable def c2077M : Machine 4 := unpackMachine4 20517411297
noncomputable def c2077tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32010000db8c804ef48e6d85c000e01cdb40003adb36d03bd2d9b6170003adb9a3c3bd239adb000004db718000000000600ef48000180000e01e68f0ef4b66b6c0
noncomputable def c2077tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7a00039e701e935b679de9800735b7000e000de48003b6e37927a60b6cd6dc0005c6438201de0001238077cd6dca50000d9b6e740778003ca500000190e08077cdb748e
noncomputable def c2077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15129501) c2077tl c2077tr
noncomputable def c2077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x136dd6d980736cda39b66b6b66b1cd6db8c0018000), (unpackWindows 4 3 5 0x1de77a40038000), c2077t⟩
theorem c2077tl_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077tl.values = true := by
  decide +kernel
theorem c2077tr_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077tr.values = true := by
  decide +kernel
theorem c2077t_closed : every (GhostNGram.checkLocal c2077M c2077S 2) c2077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15129501) c2077tl c2077tr (by decide +kernel) c2077tl_closed c2077tr_closed
noncomputable def c2077 : VerifiedNonhalting4 := ⟨c2077M,
  GhostNGram.check_neverHalts c2077M c2077S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2077t_closed)⟩
noncomputable def c2078M : Machine 4 := unpackMachine4 21797411297
noncomputable def c2078tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe01eed1000c80757b00032b7d5ec0f1e8eab7b000000000600f148000180000157ec600f1ebeab7b0
noncomputable def c2078tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe01d5964f148eab6493c52faad9240003f632013c523abe5b0f14beaf96c0000000c8040788003da5
noncomputable def c2078tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 987740996) c2078tll c2078tlr
noncomputable def c2078tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1ed55bebbe2992df55bf01ec000ebbc078d56cea600003ab32780003eacc9e8a6401d56fc003800389201e20001238078d5fb48e00000190e080000eafde50000fabf794078d56fdf50001b190e08003bf63892
noncomputable def c2078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 987715161) c2078tl c2078tr
noncomputable def c2078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x157ed6fa80757d5e3abeab7beab1d56fd8c0018000), (unpackWindows 4 3 5 0x1e278a40038000), c2078t⟩
theorem c2078tll_closed : every (GhostNGram.checkLocal c2078M c2078S 2) c2078tll.values = true := by
  decide +kernel
theorem c2078tlr_closed : every (GhostNGram.checkLocal c2078M c2078S 2) c2078tlr.values = true := by
  decide +kernel
theorem c2078tl_closed : every (GhostNGram.checkLocal c2078M c2078S 2) c2078tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 987740996) c2078tll c2078tlr (by decide +kernel) c2078tll_closed c2078tlr_closed
theorem c2078tr_closed : every (GhostNGram.checkLocal c2078M c2078S 2) c2078tr.values = true := by
  decide +kernel
theorem c2078t_closed : every (GhostNGram.checkLocal c2078M c2078S 2) c2078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 987715161) c2078tl c2078tr (by decide +kernel) c2078tl_closed c2078tr_closed
noncomputable def c2078 : VerifiedNonhalting4 := ⟨c2078M,
  GhostNGram.check_neverHalts c2078M c2078S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2078t_closed)⟩
noncomputable def c2079M : Machine 4 := unpackMachine4 2597411397
noncomputable def c2079tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc8f032fc0c8f0fd30f07c3c1fc3f400c1fcf33c0010cf300030fc0c3f00c3cf3003c1
noncomputable def c2079tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffc3c3f0f3fc3ff00ffc3f8f00f03c3cf03e3cfcbf3f20c3c83f323fccbff320cfc8f0fe
noncomputable def c2079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c2079tl c2079tr
noncomputable def c2079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2079t⟩
theorem c2079tl_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079tl.values = true := by
  decide +kernel
theorem c2079tr_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079tr.values = true := by
  decide +kernel
theorem c2079t_closed : every (GhostNGram.checkLocal c2079M c2079S 2) c2079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c2079tl c2079tr (by decide +kernel) c2079tl_closed c2079tr_closed
noncomputable def c2079 : VerifiedNonhalting4 := ⟨c2079M,
  GhostNGram.check_neverHalts c2079M c2079S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2079t_closed)⟩
noncomputable def c2080M : Machine 4 := unpackMachine4 3877411397
noncomputable def c2080tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c13cf33f3cc0030433cc000c3f0303c03333cc
noncomputable def c2080tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33200ccb033230cc8f032fc3f4c032cc0cbf032
noncomputable def c2080tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2080tll c2080tlr
noncomputable def c2080trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f3c0f830fecc3f8c3f2cc3c803f2c0fcbc3f2
noncomputable def c2080trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc3f3f0f3fc3fcf0f03c3f0f0f33c3c3f0f
noncomputable def c2080tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208911) c2080trl c2080trr
noncomputable def c2080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2080tl c2080tr
noncomputable def c2080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2080t⟩
theorem c2080tll_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080tll.values = true := by
  decide +kernel
theorem c2080tlr_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080tlr.values = true := by
  decide +kernel
theorem c2080tl_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2080tll c2080tlr (by decide +kernel) c2080tll_closed c2080tlr_closed
theorem c2080trl_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080trl.values = true := by
  decide +kernel
theorem c2080trr_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080trr.values = true := by
  decide +kernel
theorem c2080tr_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208911) c2080trl c2080trr (by decide +kernel) c2080trl_closed c2080trr_closed
theorem c2080t_closed : every (GhostNGram.checkLocal c2080M c2080S 2) c2080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2080tl c2080tr (by decide +kernel) c2080tl_closed c2080tr_closed
noncomputable def c2080 : VerifiedNonhalting4 := ⟨c2080M,
  GhostNGram.check_neverHalts c2080M c2080S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2080t_closed)⟩
noncomputable def c2081M : Machine 4 := unpackMachine4 7717411397
noncomputable def c2081tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x307fff00cf303fccff0c3ff30000c3f030030c3f3f0
noncomputable def c2081tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f3c0f8fc3e3fcf830f23f3f4fffd00cc83cf2
noncomputable def c2081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2081tl c2081tr
noncomputable def c2081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2081t⟩
theorem c2081tl_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081tl.values = true := by
  decide +kernel
theorem c2081tr_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081tr.values = true := by
  decide +kernel
theorem c2081t_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2081tl c2081tr (by decide +kernel) c2081tl_closed c2081tr_closed
noncomputable def c2081 : VerifiedNonhalting4 := ⟨c2081M,
  GhostNGram.check_neverHalts c2081M c2081S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2081t_closed)⟩
noncomputable def c2082M : Machine 4 := unpackMachine4 10277411397
noncomputable def c2082tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x190e0807f811dcd501fe84773540000003201fb6284211d0003a3b997c01de000f2b7ed880084743fea0423ba0ffaa108ee8000e01e64f000000001803bd60000603ed8800040c3fea0023ba3ed88108474
noncomputable def c2082tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3fda842351cff68008d473fda042351c0000f32b1f3fda0476398ff6a11d8e60001dccac7c003f732fda01fe8ee5b280038f32fda01fe846aad8077800058e000e000de4807f811aab601fe01e5b28ff680038e6
noncomputable def c2082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107307906) c2082tl c2082tr
noncomputable def c2082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x847408ea3b900f3dcc87992108021000200018000), (unpackWindows 5 3 5 0xff01de7fb40038000), c2082t⟩
theorem c2082tl_closed : every (GhostNGram.checkLocal c2082M c2082S 2) c2082tl.values = true := by
  decide +kernel
theorem c2082tr_closed : every (GhostNGram.checkLocal c2082M c2082S 2) c2082tr.values = true := by
  decide +kernel
theorem c2082t_closed : every (GhostNGram.checkLocal c2082M c2082S 2) c2082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107307906) c2082tl c2082tr (by decide +kernel) c2082tl_closed c2082tr_closed
noncomputable def c2082 : VerifiedNonhalting4 := ⟨c2082M,
  GhostNGram.check_neverHalts c2082M c2082S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2082t_closed)⟩
noncomputable def c2083M : Machine 4 := unpackMachine4 14117411397
noncomputable def c2083tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f07ffcc00307f3ccfc33033cc0ff33fff003fc03ff00cfc00030fc0c3f0f0fcfc3f00c
noncomputable def c2083tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcfcf33f03cfcfffe3c3f8f3fe3c0fc3ff20c3c833f200cc8f3fd03ff4fffd03cc8f03e
noncomputable def c2083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2083tl c2083tr
noncomputable def c2083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2083t⟩
theorem c2083tl_closed : every (GhostNGram.checkLocal c2083M c2083S 2) c2083tl.values = true := by
  decide +kernel
theorem c2083tr_closed : every (GhostNGram.checkLocal c2083M c2083S 2) c2083tr.values = true := by
  decide +kernel
theorem c2083t_closed : every (GhostNGram.checkLocal c2083M c2083S 2) c2083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2083tl c2083tr (by decide +kernel) c2083tl_closed c2083tr_closed
noncomputable def c2083 : VerifiedNonhalting4 := ⟨c2083M,
  GhostNGram.check_neverHalts c2083M c2083S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2083t_closed)⟩
noncomputable def c2084M : Machine 4 := unpackMachine4 15397411397
noncomputable def c2084tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3303ff0fffc3f00c0cfc3f3f0000c3f030fc3c00ff0
noncomputable def c2084tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0433c1fcf040fc1fc00400c1fcf303fccfff33f0c1
noncomputable def c2084tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c2084tll c2084tlr
noncomputable def c2084trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0f830f20cfc83ff23fff403323c3f4f3fd03ff40f32
noncomputable def c2084trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3f3c0fcf33f03cfcf3fe03cf8ff3e3c3f8fffe
noncomputable def c2084tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c2084trl c2084trr
noncomputable def c2084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262081) c2084tl c2084tr
noncomputable def c2084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2084t⟩
theorem c2084tll_closed : every (GhostNGram.checkLocal c2084M c2084S 2) c2084tll.values = true := by
  decide +kernel
theorem c2084tlr_closed : every (GhostNGram.checkLocal c2084M c2084S 2) c2084tlr.values = true := by
  decide +kernel
theorem c2084tl_closed : every (GhostNGram.checkLocal c2084M c2084S 2) c2084tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c2084tll c2084tlr (by decide +kernel) c2084tll_closed c2084tlr_closed
theorem c2084trl_closed : every (GhostNGram.checkLocal c2084M c2084S 2) c2084trl.values = true := by
  decide +kernel
theorem c2084trr_closed : every (GhostNGram.checkLocal c2084M c2084S 2) c2084trr.values = true := by
  decide +kernel
theorem c2084tr_closed : every (GhostNGram.checkLocal c2084M c2084S 2) c2084tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c2084trl c2084trr (by decide +kernel) c2084trl_closed c2084trr_closed
theorem c2084t_closed : every (GhostNGram.checkLocal c2084M c2084S 2) c2084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262081) c2084tl c2084tr (by decide +kernel) c2084tl_closed c2084tr_closed
noncomputable def c2084 : VerifiedNonhalting4 := ⟨c2084M,
  GhostNGram.check_neverHalts c2084M c2084S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2084t_closed)⟩
noncomputable def c2085M : Machine 4 := unpackMachine4 16677411397
noncomputable def c2085tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc830f23c3f7f0fdfc0c8f3ccfcf33f00c000c3f0300cf3000c1
noncomputable def c2085tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3fffcfff03f03cfc3f3f3c3fbf0fe3cfcbf3f23c0f8f03f
noncomputable def c2085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2085tl c2085tr
noncomputable def c2085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2085t⟩
theorem c2085tl_closed : every (GhostNGram.checkLocal c2085M c2085S 2) c2085tl.values = true := by
  decide +kernel
theorem c2085tr_closed : every (GhostNGram.checkLocal c2085M c2085S 2) c2085tr.values = true := by
  decide +kernel
theorem c2085t_closed : every (GhostNGram.checkLocal c2085M c2085S 2) c2085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2085tl c2085tr (by decide +kernel) c2085tl_closed c2085tr_closed
noncomputable def c2085 : VerifiedNonhalting4 := ⟨c2085M,
  GhostNGram.check_neverHalts c2085M c2085S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2085t_closed)⟩
noncomputable def c2086M : Machine 4 := unpackMachine4 20517411397
noncomputable def c2086tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc033fc0cff3c3f3f0fffc3ff30fc3c3fc30000c3f030fccc00cf0
noncomputable def c2086tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc100f07f3cc0ff33ffcc0f333fcccffc3030ccfc33033cc
noncomputable def c2086tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c2086tll c2086tlr
noncomputable def c2086trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03e3f0f83cf20cfc83ff200cc80f323f3f4f3fd3fff430f2
noncomputable def c2086trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f3fcfcfc3f00cfcf33f3cff8fffe3fcf8f0fe3f3f8f03f
noncomputable def c2086tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c2086trl c2086trr
noncomputable def c2086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2086tl c2086tr
noncomputable def c2086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2086t⟩
theorem c2086tll_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086tll.values = true := by
  decide +kernel
theorem c2086tlr_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086tlr.values = true := by
  decide +kernel
theorem c2086tl_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c2086tll c2086tlr (by decide +kernel) c2086tll_closed c2086tlr_closed
theorem c2086trl_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086trl.values = true := by
  decide +kernel
theorem c2086trr_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086trr.values = true := by
  decide +kernel
theorem c2086tr_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c2086trl c2086trr (by decide +kernel) c2086trl_closed c2086trr_closed
theorem c2086t_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2086tl c2086tr (by decide +kernel) c2086tl_closed c2086tr_closed
noncomputable def c2086 : VerifiedNonhalting4 := ⟨c2086M,
  GhostNGram.check_neverHalts c2086M c2086S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2086t_closed)⟩
noncomputable def c2087M : Machine 4 := unpackMachine4 21797411397
noncomputable def c2087t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfcf03e3fcf830f23fff403320f3c80cc10ff3000c1fffc00030fc0c3f3f00cf30f0fd
noncomputable def c2087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2087t⟩
theorem c2087t_closed : every (GhostNGram.checkLocal c2087M c2087S 2) c2087t.values = true := by
  decide +kernel
noncomputable def c2087 : VerifiedNonhalting4 := ⟨c2087M,
  GhostNGram.check_neverHalts c2087M c2087S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2087t_closed)⟩
noncomputable def c2088M : Machine 4 := unpackMachine4 2597411497
noncomputable def c2088tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8ae69ad7ec22b9d6b5fb08ae694d7ec22b9d535fb08ae60ad7ec0078d7efdac8ae60057ec000027ef18000000000600f15800018000009fbf2722b98135fb0
noncomputable def c2088tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xcd529fd801f354a7f6007c8129fd8003294a7f6007ca529fd8000e01f731007c8009fd83c5694fe6f0f15d53f9bc000e9fbf31000c8129fd8
noncomputable def c2088tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036564822460) c2088tlll c2088tllr
noncomputable def c2088tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x17365529aa55cd80aa6a957360009aa55cd804a6a957362529aa50001f78c804f9b000048d3c769aa7f60f1dd6a9fd80000000c8057360000aa5
noncomputable def c2088tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf1582bf7cd3c569afdf3573626b5aa55cd95ad6a940788003ead5cd894d6a957365535aa55cd95aa6a957360015aa55cd804d6a9573602b5aa5
noncomputable def c2088tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1595084020389) c2088tlrl c2088tlrr
noncomputable def c2088tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1038713790424) c2088tll c2088tlr
noncomputable def c2088trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x66d54a53f4f9b55294fd3e6c04a53f419b25294fd3e6c94a53f419b00094fd3e6c00253f4003a53f7e5000e04fdf94000253f7e501e354fdfb419b01294fd
noncomputable def c2088trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x23bb02b54fd8eec9ad53f63bb01354fd8eec94d53f63bb55354fd066d5aa53f4f9b56a94fd3e6c0aa53f419b26a94fd3e6c9aa53f63bb00154fd
noncomputable def c2088trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 110329763069) c2088trll c2088trlr
noncomputable def c2088trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7ca53fb3f003354fecfc00c813fb3f01f204fecfc00ca53fb3f01e29fbd638003800389200000190e080003c6438201e20001638003fde3892
noncomputable def c2088trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22b9a6a967f8ae75aa59fe2b9a52967f8ae754a59fe2b982a967f01f2000edde2b9800967f3c760afecfcf1da6bfb3f3c775afecfe2b9812967f
noncomputable def c2088trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33509604159) c2088trrl c2088trrr
noncomputable def c2088tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2455470036221) c2088trl c2088trr
noncomputable def c2088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036654475213) c2088tl c2088tr
noncomputable def c2088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 24 3 5 0xad7e9afc15fd53f4a7e04feb5aa6b5056b54d529a8135002a9fbeb54a6a9055354a529481290013f78c0018000), (unpackWindows 8 3 5 0x3c7603e400cc57301e278ac0038000), c2088t⟩
theorem c2088tlll_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tlll.values = true := by
  decide +kernel
theorem c2088tllr_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tllr.values = true := by
  decide +kernel
theorem c2088tll_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036564822460) c2088tlll c2088tllr (by decide +kernel) c2088tlll_closed c2088tllr_closed
theorem c2088tlrl_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tlrl.values = true := by
  decide +kernel
theorem c2088tlrr_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tlrr.values = true := by
  decide +kernel
theorem c2088tlr_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1595084020389) c2088tlrl c2088tlrr (by decide +kernel) c2088tlrl_closed c2088tlrr_closed
theorem c2088tl_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1038713790424) c2088tll c2088tlr (by decide +kernel) c2088tll_closed c2088tlr_closed
theorem c2088trll_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088trll.values = true := by
  decide +kernel
theorem c2088trlr_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088trlr.values = true := by
  decide +kernel
theorem c2088trl_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 110329763069) c2088trll c2088trlr (by decide +kernel) c2088trll_closed c2088trlr_closed
theorem c2088trrl_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088trrl.values = true := by
  decide +kernel
theorem c2088trrr_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088trrr.values = true := by
  decide +kernel
theorem c2088trr_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33509604159) c2088trrl c2088trrr (by decide +kernel) c2088trrl_closed c2088trrr_closed
theorem c2088tr_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2455470036221) c2088trl c2088trr (by decide +kernel) c2088trl_closed c2088trr_closed
theorem c2088t_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036654475213) c2088tl c2088tr (by decide +kernel) c2088tl_closed c2088tr_closed
noncomputable def c2088 : VerifiedNonhalting4 := ⟨c2088M,
  GhostNGram.check_neverHalts c2088M c2088S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2088t_closed)⟩
noncomputable def c2089M : Machine 4 := unpackMachine4 3877411497
noncomputable def c2089tl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x700ef96d539ce7000003820000000003201000ef00003ba501eb200003ba50000700077abc000f500077cc83d64900000180000000000018001de900000180000001df2da9c05649000038dc
noncomputable def c2089tr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x1500ef9937000f50000395f0000700003792002b2000774e6ac9310000050f0000000064382000ef0000048e8a8e7000003824c547000003829262a0000038201eb20000048e
noncomputable def c2089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1439153346577282) c2089tl c2089tr
noncomputable def c2089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 4 5 0xef9000770000300000), (unpackWindows 14 4 5 0xf50001501eb2002b2ac931000ef9262a056494c5478a8e751ce739ce70000700000), c2089t⟩
theorem c2089tl_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tl.values = true := by
  decide +kernel
theorem c2089tr_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089tr.values = true := by
  decide +kernel
theorem c2089t_closed : every (GhostNGram.checkLocal c2089M c2089S 3) c2089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1439153346577282) c2089tl c2089tr (by decide +kernel) c2089tl_closed c2089tr_closed
noncomputable def c2089 : VerifiedNonhalting4 := ⟨c2089M,
  GhostNGram.check_neverHalts c2089M c2089S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2089t_closed)⟩
noncomputable def c2090M : Machine 4 := unpackMachine4 10277411497
noncomputable def c2090tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x768003dc8001a01ef7200038079abc7a5a3def6a1e96ef7bda8000fbde6af00006f79a9c01dfbde6e900006f7918000000000600ef4800018000003de6a71e96807bda8
noncomputable def c2090tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf7bcb53bd23def2d40778003ca50000000c8040006f23201000e01ef2d4ef6ef7bdc83bd23dee390006ef7bdc801da3def720ef68f7bdc801dbbdef720ef4ef7b8e4
noncomputable def c2090tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1761066440) c2090tll c2090tlr
noncomputable def c2090trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x380726d600003dc9b58ef48f6a6c6000e000de48003ef237923bd3bda9b18000646438201de0001238077ef7bcb5000fbdef2d4ef4ef7bcb500000190e08077ef7948e
noncomputable def c2090trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1e988f7b56f7a63bded5bcefbef7b967002bbdee59c07aef7b9677a6201ed5bc00a8f7b96701ea3dee59c07a8003967000fbdc9b58077ef726de002a01ee59cefb8f7b967
noncomputable def c2090tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 116860630) c2090trl c2090trr
noncomputable def c2090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 116898997) c2090tl c2090tr
noncomputable def c2090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1bdec7bd807bdef3bc8c0018000), (unpackWindows 4 3 5 0x1de77a40038000), c2090t⟩
theorem c2090tll_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090tll.values = true := by
  decide +kernel
theorem c2090tlr_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090tlr.values = true := by
  decide +kernel
theorem c2090tl_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1761066440) c2090tll c2090tlr (by decide +kernel) c2090tll_closed c2090tlr_closed
theorem c2090trl_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090trl.values = true := by
  decide +kernel
theorem c2090trr_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090trr.values = true := by
  decide +kernel
theorem c2090tr_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 116860630) c2090trl c2090trr (by decide +kernel) c2090trl_closed c2090trr_closed
theorem c2090t_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 116898997) c2090tl c2090tr (by decide +kernel) c2090tl_closed c2090tr_closed
noncomputable def c2090 : VerifiedNonhalting4 := ⟨c2090M,
  GhostNGram.check_neverHalts c2090M c2090S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2090t_closed)⟩
noncomputable def c2091M : Machine 4 := unpackMachine4 15397411497
noncomputable def c2091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13ff3ffcf007cfc00c3c3033f03fc
noncomputable def c2091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0fbc3f33fccf233f7cfd0cc8c3e
noncomputable def c2091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2091tl c2091tr
noncomputable def c2091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2091t⟩
theorem c2091tl_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091tl.values = true := by
  decide +kernel
theorem c2091tr_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091tr.values = true := by
  decide +kernel
theorem c2091t_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2091tl c2091tr (by decide +kernel) c2091tl_closed c2091tr_closed
noncomputable def c2091 : VerifiedNonhalting4 := ⟨c2091M,
  GhostNGram.check_neverHalts c2091M c2091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2091t_closed)⟩
noncomputable def c2092M : Machine 4 := unpackMachine4 16677411497
noncomputable def c2092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fccf2f3f4332f0fbffc03043fc00c3c303ff0cfd
noncomputable def c2092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2092t⟩
theorem c2092t_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092t.values = true := by
  decide +kernel
noncomputable def c2092 : VerifiedNonhalting4 := ⟨c2092M,
  GhostNGram.check_neverHalts c2092M c2092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2092t_closed)⟩
noncomputable def c2093M : Machine 4 := unpackMachine4 20517411497
noncomputable def c2093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fccf2f3f4332f0fbffc03043fc00c3c303ff0cfd
noncomputable def c2093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2093t⟩
theorem c2093t_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093t.values = true := by
  decide +kernel
noncomputable def c2093 : VerifiedNonhalting4 := ⟨c2093M,
  GhostNGram.check_neverHalts c2093M c2093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2093t_closed)⟩
noncomputable def c2094M : Machine 4 := unpackMachine4 21797411497
noncomputable def c2094tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf98ae6d0ed48e317ac3b5318c5eb0ed4e6317ac000038ae670000462b99c00000000600ed48000180000118ac600076c72baa4
noncomputable def c2094tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf98c573400380715cd000038c573400046315cd3b5238e56f4ed4c6395bd0000000c804000456320101da000ee94ed4e6395bd
noncomputable def c2094tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940014004) c2094tll c2094tlr
noncomputable def c2094trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2798c62bc00980718af002638c62bc009c6318af01db18ad238003800369200000190e080002c6438201da0001238003c563692
noncomputable def c2094trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7980038df6a5f18c731da97e631cc76a5f1cc731da978071cc73b6a38e62bcedac6398af3b6b98e62bda978e31cc7
noncomputable def c2094tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32689559727) c2094trl c2094trr
noncomputable def c2094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31884252629) c2094tl c2094tr
noncomputable def c2094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xcc7318e471cc731cc6318c471880718c57158c0018000), (unpackWindows 4 3 5 0x1da76a40038000), c2094t⟩
theorem c2094tll_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094tll.values = true := by
  decide +kernel
theorem c2094tlr_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094tlr.values = true := by
  decide +kernel
theorem c2094tl_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940014004) c2094tll c2094tlr (by decide +kernel) c2094tll_closed c2094tlr_closed
theorem c2094trl_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094trl.values = true := by
  decide +kernel
theorem c2094trr_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094trr.values = true := by
  decide +kernel
theorem c2094tr_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32689559727) c2094trl c2094trr (by decide +kernel) c2094trl_closed c2094trr_closed
theorem c2094t_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31884252629) c2094tl c2094tr (by decide +kernel) c2094tl_closed c2094tr_closed
noncomputable def c2094 : VerifiedNonhalting4 := ⟨c2094M,
  GhostNGram.check_neverHalts c2094M c2094S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2094t_closed)⟩
noncomputable def c2095M : Machine 4 := unpackMachine4 7717411597
noncomputable def c2095tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30433fc0fff3f3f0000c3f03003cc3fff0
noncomputable def c2095tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3cf03e3fcf830f23c3f4fffd00cc83cf2
noncomputable def c2095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c2095tl c2095tr
noncomputable def c2095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2095t⟩
theorem c2095tl_closed : every (GhostNGram.checkLocal c2095M c2095S 2) c2095tl.values = true := by
  decide +kernel
theorem c2095tr_closed : every (GhostNGram.checkLocal c2095M c2095S 2) c2095tr.values = true := by
  decide +kernel
theorem c2095t_closed : every (GhostNGram.checkLocal c2095M c2095S 2) c2095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c2095tl c2095tr (by decide +kernel) c2095tl_closed c2095tr_closed
noncomputable def c2095 : VerifiedNonhalting4 := ⟨c2095M,
  GhostNGram.check_neverHalts c2095M c2095S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2095t_closed)⟩
noncomputable def c2096M : Machine 4 := unpackMachine4 8997411597
noncomputable def c2096tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x768df89ed01db87e27b40005e342010000000c8040004e3420101da000ee95bb58df87cc6ed787e1f30003bf138b400000000600ed48000180000e01de2d1bb580037dc
noncomputable def c2096tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xedd806fc2f3b76fc3f0bc0006271a1f01db89c77480768ef1dd200003bc687c003de346923b76fc4d718003800369200011a10e08076800048e000f38d1a48edd80775c6
noncomputable def c2096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c2096tl c2096tr
noncomputable def c2096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xc3f037e003bde349c68fc4c778e2717e1e01bc0018000), (unpackWindows 4 3 5 0x3b7603b40038000), c2096t⟩
theorem c2096tl_closed : every (GhostNGram.checkLocal c2096M c2096S 2) c2096tl.values = true := by
  decide +kernel
theorem c2096tr_closed : every (GhostNGram.checkLocal c2096M c2096S 2) c2096tr.values = true := by
  decide +kernel
theorem c2096t_closed : every (GhostNGram.checkLocal c2096M c2096S 2) c2096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c2096tl c2096tr (by decide +kernel) c2096tl_closed c2096tr_closed
noncomputable def c2096 : VerifiedNonhalting4 := ⟨c2096M,
  GhostNGram.check_neverHalts c2096M c2096S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2096t_closed)⟩
noncomputable def c2097M : Machine 4 := unpackMachine4 14117411597
noncomputable def c2097t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff00cc830f23c0f800c1000c3f0300cff0f0fd
noncomputable def c2097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2097t⟩
theorem c2097t_closed : every (GhostNGram.checkLocal c2097M c2097S 2) c2097t.values = true := by
  decide +kernel
noncomputable def c2097 : VerifiedNonhalting4 := ⟨c2097M,
  GhostNGram.check_neverHalts c2097M c2097S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2097t_closed)⟩
noncomputable def c2098M : Machine 4 := unpackMachine4 16677411597
noncomputable def c2098tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c8f03efc3f400c13c3f403323cff3f0fc0cff3f03c000c3f0303c3f3f3fc
noncomputable def c2098tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffffffff03ffcf3fffcffc3ffffc3fff3fe3c3fc33fe3c3fbf0fe3cff833ff
noncomputable def c2098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c2098tl c2098tr
noncomputable def c2098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2098t⟩
theorem c2098tl_closed : every (GhostNGram.checkLocal c2098M c2098S 2) c2098tl.values = true := by
  decide +kernel
theorem c2098tr_closed : every (GhostNGram.checkLocal c2098M c2098S 2) c2098tr.values = true := by
  decide +kernel
theorem c2098t_closed : every (GhostNGram.checkLocal c2098M c2098S 2) c2098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c2098tl c2098tr (by decide +kernel) c2098tl_closed c2098tr_closed
noncomputable def c2098 : VerifiedNonhalting4 := ⟨c2098M,
  GhostNGram.check_neverHalts c2098M c2098S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2098t_closed)⟩
noncomputable def c2099M : Machine 4 := unpackMachine4 20517411597
noncomputable def c2099tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f04f0fd0fff3fffc00307f0fc0cff00ff0000c3f030fc0f3f3fc
noncomputable def c2099tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff3fff8f0ff3cffcf03e3c3f833f203cc830f20ffc8f3fe
noncomputable def c2099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2099tl c2099tr
noncomputable def c2099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2099t⟩
theorem c2099tl_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099tl.values = true := by
  decide +kernel
theorem c2099tr_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099tr.values = true := by
  decide +kernel
theorem c2099t_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2099tl c2099tr (by decide +kernel) c2099tl_closed c2099tr_closed
noncomputable def c2099 : VerifiedNonhalting4 := ⟨c2099M,
  GhostNGram.check_neverHalts c2099M c2099S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2099t_closed)⟩
noncomputable def c2100M : Machine 4 := unpackMachine4 23077411597
noncomputable def c2100tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fd0fff0fffc0030433fc000c3f0303c3f0f3fc
noncomputable def c2100tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fff833ff03ffc33fe0c3c80ff23c0f80ffe
noncomputable def c2100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2100tl c2100tr
noncomputable def c2100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2100t⟩
theorem c2100tl_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100tl.values = true := by
  decide +kernel
theorem c2100tr_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100tr.values = true := by
  decide +kernel
theorem c2100t_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2100tl c2100tr (by decide +kernel) c2100tl_closed c2100tr_closed
noncomputable def c2100 : VerifiedNonhalting4 := ⟨c2100M,
  GhostNGram.check_neverHalts c2100M c2100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2100t_closed)⟩
noncomputable def c2101M : Machine 4 := unpackMachine4 2597419297
noncomputable def c2101tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b0b000048d00003de7275afae73b8640000000c8040006f392013bea01ee191afa807b86400000000600ef580001806bea0000600efae73b864
noncomputable def c2101tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ad78003dd501dfbce7755f56807bcbd000f9cef2f5f56e73bcbd3beb9de72d5afae779cb501de000f6b4efa8f79cb56bea3de72d4003807bcbd
noncomputable def c2101tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 108502173) c2101tll c2101tlr
noncomputable def c2101trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ad78000aa63bea04f1b08077800058e000e000de48003ef39792ac2d9de679400000643827d600027965f586f33e59ac2c3de67940006724382
noncomputable def c2101trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7d61bce6dbdf5680097f27d5bbccdfc9f580003b6fab5f9de6b380778f79ae63beb99f1b09afae67c6c2ab5e3de6b38077e779ae6
noncomputable def c2101tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1853950772930) c2101trl c2101trr
noncomputable def c2101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2944182492629) c2101tl c2101tr
noncomputable def c2101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x673b00f79de47bcef39de6600240018000), (unpackWindows 8 3 5 0x6bea77d5f5855af01defab40038000), c2101t⟩
theorem c2101tll_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tll.values = true := by
  decide +kernel
theorem c2101tlr_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tlr.values = true := by
  decide +kernel
theorem c2101tl_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 108502173) c2101tll c2101tlr (by decide +kernel) c2101tll_closed c2101tlr_closed
theorem c2101trl_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101trl.values = true := by
  decide +kernel
theorem c2101trr_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101trr.values = true := by
  decide +kernel
theorem c2101tr_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1853950772930) c2101trl c2101trr (by decide +kernel) c2101trl_closed c2101trr_closed
theorem c2101t_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2944182492629) c2101tl c2101tr (by decide +kernel) c2101tl_closed c2101tr_closed
noncomputable def c2101 : VerifiedNonhalting4 := ⟨c2101M,
  GhostNGram.check_neverHalts c2101M c2101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2101t_closed)⟩
noncomputable def c2102M : Machine 4 := unpackMachine4 7717419297
noncomputable def c2102tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1da000ee940038077ab500017ad48040000ef5a9d0000bbd6a74ed880777543b6325ddd50ed880725b800000000600ed480001803b6325c96e00000003201
noncomputable def c2102tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6c5c392e57db172e4b95f01da3bd6358076aef58d66c5c000e57c076800048e000e000da48000006438201da392ef14076ae4bbc500015a90e08003deb5692
noncomputable def c2102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1016560309) c2102tl c2102tr
noncomputable def c2102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x125dc03baef51deb7ad64b900725c96392c0018000), (unpackWindows 4 3 5 0x3b6203b40038000), c2102t⟩
theorem c2102tl_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102tl.values = true := by
  decide +kernel
theorem c2102tr_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102tr.values = true := by
  decide +kernel
theorem c2102t_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1016560309) c2102tl c2102tr (by decide +kernel) c2102tl_closed c2102tr_closed
noncomputable def c2102 : VerifiedNonhalting4 := ⟨c2102M,
  GhostNGram.check_neverHalts c2102M c2102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2102t_closed)⟩
noncomputable def c2103M : Machine 4 := unpackMachine4 8997419297
noncomputable def c2103tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf46e6ef4ef9807454101de000f2940000f37b9d0000dcdee740038079bbd0000000c804ef9807985c3be746e6170efd80746a800000000600ef480001803bf746d1aa000066f7201
noncomputable def c2103tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7ce03a3699df38368da6701dedcde778077b68adce01de3cde779f380003a67000f9bdde48077800048e000e000de48000006438201de3a373b4077b68dced00017b90e080778e8adce
noncomputable def c2103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1029132993857) c2103tl c2103tr
noncomputable def c2103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x146e403cb7371e6f9bde8da00746d1a3a340018000), (unpackWindows 4 3 5 0x3be603bc0038000), c2103t⟩
theorem c2103tl_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103tl.values = true := by
  decide +kernel
theorem c2103tr_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103tr.values = true := by
  decide +kernel
theorem c2103t_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1029132993857) c2103tl c2103tr (by decide +kernel) c2103tl_closed c2103tr_closed
noncomputable def c2103 : VerifiedNonhalting4 := ⟨c2103M,
  GhostNGram.check_neverHalts c2103M c2103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2103t_closed)⟩
noncomputable def c2104M : Machine 4 := unpackMachine4 10277419297
noncomputable def c2104tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xef5a9d00015bd6a75798d6b77540000000c8040005eb52013b6201ddd51798807775400000000600ed480001805e520000600ed8d6b7754
noncomputable def c2104tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b158077ae5cc5601deb94003d6b7ab501db7ad6f162bcdeb5bc53b635bd6ab5798d6f5aad8af2000ee94ed88ef5aad5e623bd6ab40038077ab5
noncomputable def c2104tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31809616805) c2104tll c2104tlr
noncomputable def c2104trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xed8d6b25ba5e635ac96e8003deb56923b6201c96e979880725ba01da000123a2bc800048ecc575adeb94000006438200015a90e080038003692
noncomputable def c2104trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b175eb595fcc5d7ad657e2bcd6f58d66c5c000e57f317000395f01da3bd635a2bc8ef58d6cc56000f329b15deb5ccacc577ad7328076d6f58d6
noncomputable def c2104tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1861197249738) c2104trl c2104trr
noncomputable def c2104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1861288164069) c2104tl c2104tr
noncomputable def c2104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x15adc03bd6f51deb7ad40018000), (unpackWindows 8 3 5 0x8af2bcc4ed880edcc56d8ac0038000), c2104t⟩
theorem c2104tll_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104tll.values = true := by
  decide +kernel
theorem c2104tlr_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104tlr.values = true := by
  decide +kernel
theorem c2104tl_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31809616805) c2104tll c2104tlr (by decide +kernel) c2104tll_closed c2104tlr_closed
theorem c2104trl_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104trl.values = true := by
  decide +kernel
theorem c2104trr_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104trr.values = true := by
  decide +kernel
theorem c2104tr_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1861197249738) c2104trl c2104trr (by decide +kernel) c2104trl_closed c2104trr_closed
theorem c2104t_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1861288164069) c2104tl c2104tr (by decide +kernel) c2104tl_closed c2104tr_closed
noncomputable def c2104 : VerifiedNonhalting4 := ⟨c2104M,
  GhostNGram.check_neverHalts c2104M c2104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2104t_closed)⟩
noncomputable def c2105M : Machine 4 := unpackMachine4 15397419297
noncomputable def c2105tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3807bcc5acae04fd2f6b2bfd3f4bd0000fde7276b2b800048d00003de72740788003dad0000000c804f1a807b9643c6bf7ee590f1e813f7b000000000600f1580001803c7bf4fdec00006f39201
noncomputable def c2105tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x235927efbef01e2fde6b9a3590003bef01e29fb3b580038003892000fbce62480788f79ae600019c90e08078a7efdf500000190e0a3590009fdd3c6a04fd924f1afd3f6498d649fa7f74078800058e
noncomputable def c2105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1071627461) c2105tl c2105tr
noncomputable def c2105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xfa7e04ffefd807b7ef23de779ca7ef4fd200240018000), (unpackWindows 5 3 5 0x1e358d6403c40038000), c2105t⟩
theorem c2105tl_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tl.values = true := by
  decide +kernel
theorem c2105tr_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tr.values = true := by
  decide +kernel
theorem c2105t_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1071627461) c2105tl c2105tr (by decide +kernel) c2105tl_closed c2105tr_closed
noncomputable def c2105 : VerifiedNonhalting4 := ⟨c2105M,
  GhostNGram.check_neverHalts c2105M c2105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2105t_closed)⟩
noncomputable def c2106M : Machine 4 := unpackMachine4 16677419297
noncomputable def c2106tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8553d6e61d000000032013be601e6170ef9f5b985c855201e61d215d8f3d6a83bf6dcf5aa2154800018000000000600ef480001803bf63cf5aa215db73d6a8
noncomputable def c2106tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3be6dcf5506a980079ed585523cf5504ef98f3d5418552dcf550670a8003ca5000e01e6ef40778003ca500003cdee740003737b9d4c2a000f294003f5b9bbd
noncomputable def c2106tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107966977) c2106tll c2106tlr
noncomputable def c2106trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe000de48003e6f779201de000123930a800048e9c2a000123a70ae7adced00000190e08077e7adcedaa61d6e7b55f3875b9ed54c2b9eb73b40005ee4382
noncomputable def c2106trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaa619eb6b9df3867adae701dedcde77aa980003ae77ce0000eb9e70ab73d4b601df9eab73a70a8f3d4b69c2b9eab69930a8f3d4b64c2adcf52d80778f379de
noncomputable def c2106tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1308597333414) c2106trl c2106trr
noncomputable def c2106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2145336663765) c2106tl c2106tr
noncomputable def c2106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1b9e8f3deb7201e5b9b8f37cdef9eb40018000), (unpackWindows 9 3 5 0x4e154c2a77cdf38553001df0aa40038000), c2106t⟩
theorem c2106tll_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106tll.values = true := by
  decide +kernel
theorem c2106tlr_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106tlr.values = true := by
  decide +kernel
theorem c2106tl_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107966977) c2106tll c2106tlr (by decide +kernel) c2106tll_closed c2106tlr_closed
theorem c2106trl_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106trl.values = true := by
  decide +kernel
theorem c2106trr_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106trr.values = true := by
  decide +kernel
theorem c2106tr_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1308597333414) c2106trl c2106trr (by decide +kernel) c2106trl_closed c2106trr_closed
theorem c2106t_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2145336663765) c2106tl c2106tr (by decide +kernel) c2106tl_closed c2106tr_closed
noncomputable def c2106 : VerifiedNonhalting4 := ⟨c2106M,
  GhostNGram.check_neverHalts c2106M c2106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2106t_closed)⟩
noncomputable def c2107M : Machine 4 := unpackMachine4 20517419297
noncomputable def c2107tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1da000ee940038077ab500017ad48040000ef5a9d0000bbd6a74ed880777543b6335ddd50ed880735b800000000600ed480001803b6335cd6e00000003201
noncomputable def c2107tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6c5c39ae77db172e6b9df01da3bd6358076aef58d66c5c000e77c076800048e000e000da48000006438201da39aef14076ae6bbc500015a90e08003deb5692
noncomputable def c2107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1020754613) c2107tl c2107tr
noncomputable def c2107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x135dc03baef51deb7ad66b980735cd639ac0018000), (unpackWindows 4 3 5 0x3b6203b40038000), c2107t⟩
theorem c2107tl_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107tl.values = true := by
  decide +kernel
theorem c2107tr_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107tr.values = true := by
  decide +kernel
theorem c2107t_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1020754613) c2107tl c2107tr (by decide +kernel) c2107tl_closed c2107tr_closed
noncomputable def c2107 : VerifiedNonhalting4 := ⟨c2107M,
  GhostNGram.check_neverHalts c2107M c2107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2107t_closed)⟩
noncomputable def c2108M : Machine 4 := unpackMachine4 21797419297
noncomputable def c2108tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf56e6ef4ef9807554101de000f2940000f37b9d0000dcdee740038079bbd0000000c804ef9807985c3be756e6170efd80756a800000000600ef480001803bf756d5aa000066f7201
noncomputable def c2108tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7ce03ab6b9df3836adae701dedcde778077b6aadce01de3cde779f380003ae7000f9bdde48077800048e000e000de48000006438201de3ab73b4077b6adced00017b90e080778eaadce
noncomputable def c2108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1029137192257) c2108tl c2108tr
noncomputable def c2108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x156e403cb7371e6f9bdeada80756d5a3ab40018000), (unpackWindows 4 3 5 0x3be603bc0038000), c2108t⟩
theorem c2108tl_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108tl.values = true := by
  decide +kernel
theorem c2108tr_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108tr.values = true := by
  decide +kernel
theorem c2108t_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1029137192257) c2108tl c2108tr (by decide +kernel) c2108tl_closed c2108tr_closed
noncomputable def c2108 : VerifiedNonhalting4 := ⟨c2108M,
  GhostNGram.check_neverHalts c2108M c2108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2108t_closed)⟩
noncomputable def c2109M : Machine 4 := unpackMachine4 7717419397
noncomputable def c2109tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300cfc033fcf0fcfc3fff0fccc3ff30000c3f030ff0c3f0f0
noncomputable def c2109tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fd3f3f7ffcc003040fc1fc333fcccff033f30cffc33f3cc
noncomputable def c2109tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c2109tll c2109tlr
noncomputable def c2109trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff23c0f830f20f3c833f23fff403323cff40ffd0fff40f32
noncomputable def c2109trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30f3fc3c000f3c03cfc0f3f3f8f3fe3ccf8ff3e3c3f8fffe
noncomputable def c2109tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64574) c2109trl c2109trr
noncomputable def c2109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c2109tl c2109tr
noncomputable def c2109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2109t⟩
theorem c2109tll_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109tll.values = true := by
  decide +kernel
theorem c2109tlr_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109tlr.values = true := by
  decide +kernel
theorem c2109tl_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c2109tll c2109tlr (by decide +kernel) c2109tll_closed c2109tlr_closed
theorem c2109trl_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109trl.values = true := by
  decide +kernel
theorem c2109trr_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109trr.values = true := by
  decide +kernel
theorem c2109tr_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64574) c2109trl c2109trr (by decide +kernel) c2109trl_closed c2109trr_closed
theorem c2109t_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c2109tl c2109tr (by decide +kernel) c2109tl_closed c2109tr_closed
noncomputable def c2109 : VerifiedNonhalting4 := ⟨c2109M,
  GhostNGram.check_neverHalts c2109M c2109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2109t_closed)⟩
noncomputable def c2110M : Machine 4 := unpackMachine4 20517419397
noncomputable def c2110tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc033fc0cff3c3f3f0fffc3ff30fc3c3fc30000c3f030fccc00cf0
noncomputable def c2110tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc13c3f7ffcc0030403c10f333fcccffc3030ccfc333f3cc
noncomputable def c2110tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c2110tll c2110tlr
noncomputable def c2110trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc8f03e0c3c83cf20cfc8fffd00cc80ffd0cff4f3fd0fff40f32
noncomputable def c2110trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33f3fcfcf03f3f0fc033f3f3f8f3fe3ccf8ff3e3c3f8fffe
noncomputable def c2110tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64574) c2110trl c2110trr
noncomputable def c2110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64765) c2110tl c2110tr
noncomputable def c2110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2110t⟩
theorem c2110tll_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110tll.values = true := by
  decide +kernel
theorem c2110tlr_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110tlr.values = true := by
  decide +kernel
theorem c2110tl_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c2110tll c2110tlr (by decide +kernel) c2110tll_closed c2110tlr_closed
theorem c2110trl_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110trl.values = true := by
  decide +kernel
theorem c2110trr_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110trr.values = true := by
  decide +kernel
theorem c2110tr_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64574) c2110trl c2110trr (by decide +kernel) c2110trl_closed c2110trr_closed
theorem c2110t_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64765) c2110tl c2110tr (by decide +kernel) c2110tl_closed c2110tr_closed
noncomputable def c2110 : VerifiedNonhalting4 := ⟨c2110M,
  GhostNGram.check_neverHalts c2110M c2110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2110t_closed)⟩
noncomputable def c2111M : Machine 4 := unpackMachine4 2597419497
noncomputable def c2111tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x777b2018dda97d5fe2376d5f57f80000000c804f1bbfbd9ec00000000600f1580001803c6e01f67b237680097f8
noncomputable def c2111tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e297f7b74003807ddc5000efef7714f1b812feb500003eef67400077bbd9d01e2000fab4f1bbeafeb5
noncomputable def c2111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3245921535117) c2111tll c2111tlr
noncomputable def c2111trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e2000163800000643820001bd90e0af3c012faf58de60027d86379a5f5f618de757d7d86f3c3eafaf5
noncomputable def c2111trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8de757f71de3798003c778de697f71dc0788fbbbee000fddee248f1b813e6ce3c6efaf9b38078f7bbbee
noncomputable def c2111tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538578) c2111trl c2111trr
noncomputable def c2111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32436641501) c2111tl c2111tr
noncomputable def c2111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x1fded5fd4bfa01f7bdd8fbbeef757d52fabeaf025e00240018000), (unpackWindows 5 3 5 0x1e378de603c40038000), c2111t⟩
theorem c2111tll_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111tll.values = true := by
  decide +kernel
theorem c2111tlr_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111tlr.values = true := by
  decide +kernel
theorem c2111tl_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3245921535117) c2111tll c2111tlr (by decide +kernel) c2111tll_closed c2111tlr_closed
theorem c2111trl_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111trl.values = true := by
  decide +kernel
theorem c2111trr_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111trr.values = true := by
  decide +kernel
theorem c2111tr_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538578) c2111trl c2111trr (by decide +kernel) c2111trl_closed c2111trr_closed
theorem c2111t_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32436641501) c2111tl c2111tr (by decide +kernel) c2111tl_closed c2111tr_closed
noncomputable def c2111 : VerifiedNonhalting4 := ⟨c2111M,
  GhostNGram.check_neverHalts c2111M c2111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2111t_closed)⟩
noncomputable def c2112M : Machine 4 := unpackMachine4 3877419497
noncomputable def c2112tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8d5afdedfc2d56bf7b7f08d5a01edfc0f1a807b9e43c6afdee792d56807b7f04daafded2f136a807b4bc9daa01ed2f1365800018000000000600f1580001809d96000060276abf7b4bc
noncomputable def c2112tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe01ef314003bf7bcc54dabbdbf6d676a8f6fdb53c6bbdbf6d676aef6fdb53c6a3dbf6d6a9b0003dadacec000f6b40006f79c9d0001bce48040000f79c9d01e2000f6b536a8f6fdb5
noncomputable def c2112tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c2112tll c2112tlr
noncomputable def c2112trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xfbce624936a8f7c6a6acec0001638078800058eaa6c0001638003800389200000190e0ad54bf7be598d66fdef966d54807be59aa6db7ef756b3b6dfbdd58d6601ef9640006724382
noncomputable def c2112trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb553b7eedbe359edfbb6fb552000edbea9b6f6faeeacedbdbebba3598003b6faa6c3dbebb80788f79ae601e3bde6b98f1a8f7c6ce4dabbdf1a9a76aef7c6a63c6bbdf1b3ab3b0f6faee
noncomputable def c2112tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2708664207014) c2112trl c2112trr
noncomputable def c2112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32461798869) c2112tl c2112tr
noncomputable def c2112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1fbdedfb00f7bde47bcef39dede3dbc0018000), (unpackWindows 10 3 5 0x2b3b55369daa9b54f1ac6b301e36aa40038000), c2112t⟩
theorem c2112tll_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112tll.values = true := by
  decide +kernel
theorem c2112tlr_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112tlr.values = true := by
  decide +kernel
theorem c2112tl_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c2112tll c2112tlr (by decide +kernel) c2112tll_closed c2112tlr_closed
theorem c2112trl_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112trl.values = true := by
  decide +kernel
theorem c2112trr_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112trr.values = true := by
  decide +kernel
theorem c2112tr_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2708664207014) c2112trl c2112trr (by decide +kernel) c2112trl_closed c2112trr_closed
theorem c2112t_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32461798869) c2112tl c2112tr (by decide +kernel) c2112tl_closed c2112tr_closed
noncomputable def c2112 : VerifiedNonhalting4 := ⟨c2112M,
  GhostNGram.check_neverHalts c2112M c2112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2112t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
