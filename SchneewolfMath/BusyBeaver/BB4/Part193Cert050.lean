import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c5287M : Machine 4 := unpackMachine4 15892967497
noncomputable def c5287tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcbf3f1fffc7f0f1ffcc400f1ff3c7fc310f3f3f0310fcf00030030f0333c0c3f3f331
noncomputable def c5287tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcfcfc3f3ccfcffc33f30cf3c33c0fc3f033ff3833033f338330e0fc38f0ce3cf38f0c3
noncomputable def c5287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3086) c5287tl c5287tr
noncomputable def c5287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c5287t⟩
theorem c5287tl_closed : every (GhostNGram.checkLocal c5287M c5287S 2) c5287tl.values = true := by
  decide +kernel
theorem c5287tr_closed : every (GhostNGram.checkLocal c5287M c5287S 2) c5287tr.values = true := by
  decide +kernel
theorem c5287t_closed : every (GhostNGram.checkLocal c5287M c5287S 2) c5287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3086) c5287tl c5287tr (by decide +kernel) c5287tl_closed c5287tr_closed
noncomputable def c5287 : VerifiedNonhalting4 := ⟨c5287M,
  GhostNGram.check_neverHalts c5287M c5287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5287t_closed)⟩
noncomputable def c5288M : Machine 4 := unpackMachine4 15956967497
noncomputable def c5288tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0c430fc0f3f00f3c000c00f300ccf03f3c
noncomputable def c5288tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc7f3f10ffc433f13c3c40cf13f3c4f3f1
noncomputable def c5288tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c5288tll c5288tlr
noncomputable def c5288trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f30cffce3c30c0fce00fc8f0ce0cf383fce
noncomputable def c5288trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcfc0f3f0fcfcf03f3cf0c3fc33ff0c333f
noncomputable def c5288tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13251) c5288trl c5288trr
noncomputable def c5288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c5288tl c5288tr
noncomputable def c5288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c5288t⟩
theorem c5288tll_closed : every (GhostNGram.checkLocal c5288M c5288S 2) c5288tll.values = true := by
  decide +kernel
theorem c5288tlr_closed : every (GhostNGram.checkLocal c5288M c5288S 2) c5288tlr.values = true := by
  decide +kernel
theorem c5288tl_closed : every (GhostNGram.checkLocal c5288M c5288S 2) c5288tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c5288tll c5288tlr (by decide +kernel) c5288tll_closed c5288tlr_closed
theorem c5288trl_closed : every (GhostNGram.checkLocal c5288M c5288S 2) c5288trl.values = true := by
  decide +kernel
theorem c5288trr_closed : every (GhostNGram.checkLocal c5288M c5288S 2) c5288trr.values = true := by
  decide +kernel
theorem c5288tr_closed : every (GhostNGram.checkLocal c5288M c5288S 2) c5288tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13251) c5288trl c5288trr (by decide +kernel) c5288trl_closed c5288trr_closed
theorem c5288t_closed : every (GhostNGram.checkLocal c5288M c5288S 2) c5288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c5288tl c5288tr (by decide +kernel) c5288tl_closed c5288tr_closed
noncomputable def c5288 : VerifiedNonhalting4 := ⟨c5288M,
  GhostNGram.check_neverHalts c5288M c5288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5288t_closed)⟩
noncomputable def c5289M : Machine 4 := unpackMachine4 16276967497
noncomputable def c5289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f0ffcce0fc8cce33cccfcf0c4f3c00c033cfcf00f1
noncomputable def c5289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5289t⟩
theorem c5289t_closed : every (GhostNGram.checkLocal c5289M c5289S 1) c5289t.values = true := by
  decide +kernel
noncomputable def c5289 : VerifiedNonhalting4 := ⟨c5289M,
  GhostNGram.check_neverHalts c5289M c5289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5289t_closed)⟩
noncomputable def c5290M : Machine 4 := unpackMachine4 16532967497
noncomputable def c5290tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fff100fc80cf1fc0c400f1fcfc43f3c0c3f0333c000c00f3003cf03cfc
noncomputable def c5290tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0fcff3f3cfcc3ff33ffccf0f33f3cc3fce0cf380fce3ff3833f3
noncomputable def c5290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c5290tl c5290tr
noncomputable def c5290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c5290t⟩
theorem c5290tl_closed : every (GhostNGram.checkLocal c5290M c5290S 2) c5290tl.values = true := by
  decide +kernel
theorem c5290tr_closed : every (GhostNGram.checkLocal c5290M c5290S 2) c5290tr.values = true := by
  decide +kernel
theorem c5290t_closed : every (GhostNGram.checkLocal c5290M c5290S 2) c5290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c5290tl c5290tr (by decide +kernel) c5290tl_closed c5290tr_closed
noncomputable def c5290 : VerifiedNonhalting4 := ⟨c5290M,
  GhostNGram.check_neverHalts c5290M c5290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5290t_closed)⟩
noncomputable def c5291M : Machine 4 := unpackMachine4 15384183497
noncomputable def c5291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f333bcce3fcbf0d0fcbff20c340f1c3c7cfc00c0cfcf0c4f0d
noncomputable def c5291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5291t⟩
theorem c5291t_closed : every (GhostNGram.checkLocal c5291M c5291S 1) c5291t.values = true := by
  decide +kernel
noncomputable def c5291 : VerifiedNonhalting4 := ⟨c5291M,
  GhostNGram.check_neverHalts c5291M c5291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5291t_closed)⟩
noncomputable def c5292M : Machine 4 := unpackMachine4 15384255497
noncomputable def c5292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf7c3103c4cfc00c0cf0f3c3cfc
noncomputable def c5292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcccef33bffdfcf43fd3ff43f2
noncomputable def c5292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c5292tl c5292tr
noncomputable def c5292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5292t⟩
theorem c5292tl_closed : every (GhostNGram.checkLocal c5292M c5292S 1) c5292tl.values = true := by
  decide +kernel
theorem c5292tr_closed : every (GhostNGram.checkLocal c5292M c5292S 1) c5292tr.values = true := by
  decide +kernel
theorem c5292t_closed : every (GhostNGram.checkLocal c5292M c5292S 1) c5292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c5292tl c5292tr (by decide +kernel) c5292tl_closed c5292tr_closed
noncomputable def c5292 : VerifiedNonhalting4 := ⟨c5292M,
  GhostNGram.check_neverHalts c5292M c5292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5292t_closed)⟩
noncomputable def c5293M : Machine 4 := unpackMachine4 15384295497
noncomputable def c5293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33dffc7c3df3c7f3103c43f1fff3cfc3ff00fc00c00f033f3c31
noncomputable def c5293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cfcc3ff0fff3f3f38ccef33bffdfcf7cfd0fcbfce
noncomputable def c5293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c5293tl c5293tr
noncomputable def c5293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5293t⟩
theorem c5293tl_closed : every (GhostNGram.checkLocal c5293M c5293S 1) c5293tl.values = true := by
  decide +kernel
theorem c5293tr_closed : every (GhostNGram.checkLocal c5293M c5293S 1) c5293tr.values = true := by
  decide +kernel
theorem c5293t_closed : every (GhostNGram.checkLocal c5293M c5293S 1) c5293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c5293tl c5293tr (by decide +kernel) c5293tl_closed c5293tr_closed
noncomputable def c5293 : VerifiedNonhalting4 := ⟨c5293M,
  GhostNGram.check_neverHalts c5293M c5293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5293t_closed)⟩
noncomputable def c5294M : Machine 4 := unpackMachine4 15384303497
noncomputable def c5294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf40fd0cf7ff1f0f4f3df3c7f3103c4ffc00c0cfcf0c43f1
noncomputable def c5294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f3f3bfcefcfc3f23338ffdf3f43fdfff7cce
noncomputable def c5294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c5294tl c5294tr
noncomputable def c5294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5294t⟩
theorem c5294tl_closed : every (GhostNGram.checkLocal c5294M c5294S 1) c5294tl.values = true := by
  decide +kernel
theorem c5294tr_closed : every (GhostNGram.checkLocal c5294M c5294S 1) c5294tr.values = true := by
  decide +kernel
theorem c5294t_closed : every (GhostNGram.checkLocal c5294M c5294S 1) c5294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c5294tl c5294tr (by decide +kernel) c5294tl_closed c5294tr_closed
noncomputable def c5294 : VerifiedNonhalting4 := ⟨c5294M,
  GhostNGram.check_neverHalts c5294M c5294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5294t_closed)⟩
noncomputable def c5295M : Machine 4 := unpackMachine4 15384319497
noncomputable def c5295t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff00fc8f0ce3c0fc00f1000c030fcfc0c4333d
noncomputable def c5295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c5295t⟩
theorem c5295t_closed : every (GhostNGram.checkLocal c5295M c5295S 2) c5295t.values = true := by
  decide +kernel
noncomputable def c5295 : VerifiedNonhalting4 := ⟨c5295M,
  GhostNGram.check_neverHalts c5295M c5295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5295t_closed)⟩
noncomputable def c5296M : Machine 4 := unpackMachine4 15387391497
noncomputable def c5296tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfc7fff1fc3c7ff31003c7fcf1ff0c43cfcfc0c43c30000c030300c3f3f331
noncomputable def c5296tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfcff3f3c0fcf3ce3ff38fc3f3c338330e0fc38000e000c803f203038fcce
noncomputable def c5296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c5296tl c5296tr
noncomputable def c5296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c5296t⟩
theorem c5296tl_closed : every (GhostNGram.checkLocal c5296M c5296S 2) c5296tl.values = true := by
  decide +kernel
theorem c5296tr_closed : every (GhostNGram.checkLocal c5296M c5296S 2) c5296tr.values = true := by
  decide +kernel
theorem c5296t_closed : every (GhostNGram.checkLocal c5296M c5296S 2) c5296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c5296tl c5296tr (by decide +kernel) c5296tl_closed c5296tr_closed
noncomputable def c5296 : VerifiedNonhalting4 := ⟨c5296M,
  GhostNGram.check_neverHalts c5296M c5296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5296t_closed)⟩
noncomputable def c5297M : Machine 4 := unpackMachine4 15387415497
noncomputable def c5297tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f1033c7fcf1003c7f331ffcc7f0f1fc0c430fc0f3f03c30000c0303000cc3fc31
noncomputable def c5297tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfcff3f3c0fcf3ce3ff38fc3f3c338330e0fc3803f200334003203038fcce
noncomputable def c5297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c5297tl c5297tr
noncomputable def c5297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c5297t⟩
theorem c5297tl_closed : every (GhostNGram.checkLocal c5297M c5297S 2) c5297tl.values = true := by
  decide +kernel
theorem c5297tr_closed : every (GhostNGram.checkLocal c5297M c5297S 2) c5297tr.values = true := by
  decide +kernel
theorem c5297t_closed : every (GhostNGram.checkLocal c5297M c5297S 2) c5297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c5297tl c5297tr (by decide +kernel) c5297tl_closed c5297tr_closed
noncomputable def c5297 : VerifiedNonhalting4 := ⟨c5297M,
  GhostNGram.check_neverHalts c5297M c5297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5297t_closed)⟩
noncomputable def c5298M : Machine 4 := unpackMachine4 15387431497
noncomputable def c5298tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4cfc3ff0cf000c0c303cc0ff0
noncomputable def c5298tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf340cdf337c0d03c7cf1ffc7f0d
noncomputable def c5298tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c5298tll c5298tlr
noncomputable def c5298trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3bc0e0c3800e00c83320fc8c0e
noncomputable def c5298trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fffce333bcce3f3bc3f
noncomputable def c5298tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c5298trl c5298trr
noncomputable def c5298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c5298tl c5298tr
noncomputable def c5298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5298t⟩
theorem c5298tll_closed : every (GhostNGram.checkLocal c5298M c5298S 1) c5298tll.values = true := by
  decide +kernel
theorem c5298tlr_closed : every (GhostNGram.checkLocal c5298M c5298S 1) c5298tlr.values = true := by
  decide +kernel
theorem c5298tl_closed : every (GhostNGram.checkLocal c5298M c5298S 1) c5298tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c5298tll c5298tlr (by decide +kernel) c5298tll_closed c5298tlr_closed
theorem c5298trl_closed : every (GhostNGram.checkLocal c5298M c5298S 1) c5298trl.values = true := by
  decide +kernel
theorem c5298trr_closed : every (GhostNGram.checkLocal c5298M c5298S 1) c5298trr.values = true := by
  decide +kernel
theorem c5298tr_closed : every (GhostNGram.checkLocal c5298M c5298S 1) c5298tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c5298trl c5298trr (by decide +kernel) c5298trl_closed c5298trr_closed
theorem c5298t_closed : every (GhostNGram.checkLocal c5298M c5298S 1) c5298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c5298tl c5298tr (by decide +kernel) c5298tl_closed c5298tr_closed
noncomputable def c5298 : VerifiedNonhalting4 := ⟨c5298M,
  GhostNGram.check_neverHalts c5298M c5298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5298t_closed)⟩
noncomputable def c5299M : Machine 4 := unpackMachine4 15387463497
noncomputable def c5299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f7f3d03f7c3dffc4c3d3cf40f1f0c7f3133f003030c0f303ff3cf1
noncomputable def c5299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fffcef338fcef0fff0e0c38f0e30380320fc800ef038cce
noncomputable def c5299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c5299tl c5299tr
noncomputable def c5299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5299t⟩
theorem c5299tl_closed : every (GhostNGram.checkLocal c5299M c5299S 1) c5299tl.values = true := by
  decide +kernel
theorem c5299tr_closed : every (GhostNGram.checkLocal c5299M c5299S 1) c5299tr.values = true := by
  decide +kernel
theorem c5299t_closed : every (GhostNGram.checkLocal c5299M c5299S 1) c5299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c5299tl c5299tr (by decide +kernel) c5299tl_closed c5299tr_closed
noncomputable def c5299 : VerifiedNonhalting4 := ⟨c5299M,
  GhostNGram.check_neverHalts c5299M c5299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5299t_closed)⟩
noncomputable def c5300M : Machine 4 := unpackMachine4 15387471497
noncomputable def c5300tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfdfcfc7fff1fc3c7ff31003c7fcf1ff0c43cfcfc0c43c30000c030300c3f3f331
noncomputable def c5300tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3f3f0fcf33f3ff38fcce3cf38f03f0fc383c0e0cc38300e00fc8000e03038f0ce
noncomputable def c5300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c5300tl c5300tr
noncomputable def c5300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c5300t⟩
theorem c5300tl_closed : every (GhostNGram.checkLocal c5300M c5300S 2) c5300tl.values = true := by
  decide +kernel
theorem c5300tr_closed : every (GhostNGram.checkLocal c5300M c5300S 2) c5300tr.values = true := by
  decide +kernel
theorem c5300t_closed : every (GhostNGram.checkLocal c5300M c5300S 2) c5300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c5300tl c5300tr (by decide +kernel) c5300tl_closed c5300tr_closed
noncomputable def c5300 : VerifiedNonhalting4 := ⟨c5300M,
  GhostNGram.check_neverHalts c5300M c5300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5300t_closed)⟩
noncomputable def c5301M : Machine 4 := unpackMachine4 15387479497
noncomputable def c5301tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff0c4f3313c0c7f0313f0c43f300c3f03c30000c030300ccc03cfc
noncomputable def c5301tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfffc400fd3cfc7f3f13ffc7f0f13f3c400f13fcc7ff313c3c7fcf1
noncomputable def c5301tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c5301tll c5301tlr
noncomputable def c5301trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf338fcce0fc3830ce3c338030e0cc3803f2000c80c32030380f0e
noncomputable def c5301trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f3fcfcfc3f0ccfcf33f0c0fcf03f3cf383fce3ff383c3f
noncomputable def c5301tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c5301trl c5301trr
noncomputable def c5301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c5301tl c5301tr
noncomputable def c5301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c5301t⟩
theorem c5301tll_closed : every (GhostNGram.checkLocal c5301M c5301S 2) c5301tll.values = true := by
  decide +kernel
theorem c5301tlr_closed : every (GhostNGram.checkLocal c5301M c5301S 2) c5301tlr.values = true := by
  decide +kernel
theorem c5301tl_closed : every (GhostNGram.checkLocal c5301M c5301S 2) c5301tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c5301tll c5301tlr (by decide +kernel) c5301tll_closed c5301tlr_closed
theorem c5301trl_closed : every (GhostNGram.checkLocal c5301M c5301S 2) c5301trl.values = true := by
  decide +kernel
theorem c5301trr_closed : every (GhostNGram.checkLocal c5301M c5301S 2) c5301trr.values = true := by
  decide +kernel
theorem c5301tr_closed : every (GhostNGram.checkLocal c5301M c5301S 2) c5301tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c5301trl c5301trr (by decide +kernel) c5301trl_closed c5301trr_closed
theorem c5301t_closed : every (GhostNGram.checkLocal c5301M c5301S 2) c5301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c5301tl c5301tr (by decide +kernel) c5301tl_closed c5301tr_closed
noncomputable def c5301 : VerifiedNonhalting4 := ⟨c5301M,
  GhostNGram.check_neverHalts c5301M c5301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5301t_closed)⟩
noncomputable def c5302M : Machine 4 := unpackMachine4 15387495497
noncomputable def c5302tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff3cfc3ff03f000c0c303cc0cfc
noncomputable def c5302tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f7c3dfcf43f1fcc40f1f3c7ff1
noncomputable def c5302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c5302tll c5302tlr
noncomputable def c5302trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3bc0e0c3800efff40320fc8c0e
noncomputable def c5302trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fffce333bcce3f3bc3f
noncomputable def c5302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c5302trl c5302trr
noncomputable def c5302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c5302tl c5302tr
noncomputable def c5302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5302t⟩
theorem c5302tll_closed : every (GhostNGram.checkLocal c5302M c5302S 1) c5302tll.values = true := by
  decide +kernel
theorem c5302tlr_closed : every (GhostNGram.checkLocal c5302M c5302S 1) c5302tlr.values = true := by
  decide +kernel
theorem c5302tl_closed : every (GhostNGram.checkLocal c5302M c5302S 1) c5302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c5302tll c5302tlr (by decide +kernel) c5302tll_closed c5302tlr_closed
theorem c5302trl_closed : every (GhostNGram.checkLocal c5302M c5302S 1) c5302trl.values = true := by
  decide +kernel
theorem c5302trr_closed : every (GhostNGram.checkLocal c5302M c5302S 1) c5302trr.values = true := by
  decide +kernel
theorem c5302tr_closed : every (GhostNGram.checkLocal c5302M c5302S 1) c5302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c5302trl c5302trr (by decide +kernel) c5302trl_closed c5302trr_closed
theorem c5302t_closed : every (GhostNGram.checkLocal c5302M c5302S 1) c5302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c5302tl c5302tr (by decide +kernel) c5302tl_closed c5302tr_closed
noncomputable def c5302 : VerifiedNonhalting4 := ⟨c5302M,
  GhostNGram.check_neverHalts c5302M c5302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5302t_closed)⟩
noncomputable def c5303M : Machine 4 := unpackMachine4 15387503497
noncomputable def c5303tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c31fcc4cfc00c0c303cc0ffc
noncomputable def c5303tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f7f3d0fc7ff1f0f40fd
noncomputable def c5303tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c5303tll c5303tlr
noncomputable def c5303trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3bc0e0c3800efff40320fc8c0e
noncomputable def c5303trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fffce333bcce3f3bc3f
noncomputable def c5303tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c5303trl c5303trr
noncomputable def c5303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c5303tl c5303tr
noncomputable def c5303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5303t⟩
theorem c5303tll_closed : every (GhostNGram.checkLocal c5303M c5303S 1) c5303tll.values = true := by
  decide +kernel
theorem c5303tlr_closed : every (GhostNGram.checkLocal c5303M c5303S 1) c5303tlr.values = true := by
  decide +kernel
theorem c5303tl_closed : every (GhostNGram.checkLocal c5303M c5303S 1) c5303tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c5303tll c5303tlr (by decide +kernel) c5303tll_closed c5303tlr_closed
theorem c5303trl_closed : every (GhostNGram.checkLocal c5303M c5303S 1) c5303trl.values = true := by
  decide +kernel
theorem c5303trr_closed : every (GhostNGram.checkLocal c5303M c5303S 1) c5303trr.values = true := by
  decide +kernel
theorem c5303tr_closed : every (GhostNGram.checkLocal c5303M c5303S 1) c5303tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c5303trl c5303trr (by decide +kernel) c5303trl_closed c5303trr_closed
theorem c5303t_closed : every (GhostNGram.checkLocal c5303M c5303S 1) c5303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c5303tl c5303tr (by decide +kernel) c5303tl_closed c5303tr_closed
noncomputable def c5303 : VerifiedNonhalting4 := ⟨c5303M,
  GhostNGram.check_neverHalts c5303M c5303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5303t_closed)⟩
noncomputable def c5304M : Machine 4 := unpackMachine4 15387511497
noncomputable def c5304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffd03f7cfdf0f7cf1ffc7f3dfcc4ffcf0c4f3000c0c3033f00f1
noncomputable def c5304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcffff3bcce3f3bc3ffc3830e3c38c0e0fc800ef038cce
noncomputable def c5304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c5304tl c5304tr
noncomputable def c5304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5304t⟩
theorem c5304tl_closed : every (GhostNGram.checkLocal c5304M c5304S 1) c5304tl.values = true := by
  decide +kernel
theorem c5304tr_closed : every (GhostNGram.checkLocal c5304M c5304S 1) c5304tr.values = true := by
  decide +kernel
theorem c5304t_closed : every (GhostNGram.checkLocal c5304M c5304S 1) c5304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c5304tl c5304tr (by decide +kernel) c5304tl_closed c5304tr_closed
noncomputable def c5304 : VerifiedNonhalting4 := ⟨c5304M,
  GhostNGram.check_neverHalts c5304M c5304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5304t_closed)⟩
noncomputable def c5305M : Machine 4 := unpackMachine4 15774567497
noncomputable def c5305tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff1fcfc43ff10cfc4f0f13f3c4f3f1ffcc7f031ff0c430fc000c00c300f3f000f1
noncomputable def c5305tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfcff3f0ccfcf03f3f0fc0f3f3ff380fce0ff38fcce00fc8f0ce0cf380f03
noncomputable def c5305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c5305tl c5305tr
noncomputable def c5305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c5305t⟩
theorem c5305tl_closed : every (GhostNGram.checkLocal c5305M c5305S 2) c5305tl.values = true := by
  decide +kernel
theorem c5305tr_closed : every (GhostNGram.checkLocal c5305M c5305S 2) c5305tr.values = true := by
  decide +kernel
theorem c5305t_closed : every (GhostNGram.checkLocal c5305M c5305S 2) c5305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c5305tl c5305tr (by decide +kernel) c5305tl_closed c5305tr_closed
noncomputable def c5305 : VerifiedNonhalting4 := ⟨c5305M,
  GhostNGram.check_neverHalts c5305M c5305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5305t_closed)⟩
noncomputable def c5306M : Machine 4 := unpackMachine4 15966567497
noncomputable def c5306tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff10ffc4fff13cfc4fcf10cfc7f3f1003c7fc31ffcc43cfc000c030fcfc0c4f0f1
noncomputable def c5306tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3f03cfc3f3f3f0fc0f033c0fc333f0000c3fce3ff3833ce3c338fcce03f380c03
noncomputable def c5306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c5306tl c5306tr
noncomputable def c5306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c5306t⟩
theorem c5306tl_closed : every (GhostNGram.checkLocal c5306M c5306S 2) c5306tl.values = true := by
  decide +kernel
theorem c5306tr_closed : every (GhostNGram.checkLocal c5306M c5306S 2) c5306tr.values = true := by
  decide +kernel
theorem c5306t_closed : every (GhostNGram.checkLocal c5306M c5306S 2) c5306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c5306tl c5306tr (by decide +kernel) c5306tl_closed c5306tr_closed
noncomputable def c5306 : VerifiedNonhalting4 := ⟨c5306M,
  GhostNGram.check_neverHalts c5306M c5306S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5306t_closed)⟩
noncomputable def c5307M : Machine 4 := unpackMachine4 16158567497
noncomputable def c5307t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f3c0fc333f03f38f0ce0cf380f330ffc4f0f10cfc7f031000c030fc003c403f2
noncomputable def c5307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c5307t⟩
theorem c5307t_closed : every (GhostNGram.checkLocal c5307M c5307S 2) c5307t.values = true := by
  decide +kernel
noncomputable def c5307 : VerifiedNonhalting4 := ⟨c5307M,
  GhostNGram.check_neverHalts c5307M c5307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5307t_closed)⟩
noncomputable def c5308M : Machine 4 := unpackMachine4 16478567497
noncomputable def c5308tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff13ffc4f3f13f3c433f1fcfc400f13c3c43cfc000c030fcfc0c40cf1
noncomputable def c5308tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfcff3f3c0fc333f03cfc3fce3ff3833ce00fc8f0ce03f380f33
noncomputable def c5308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c5308tl c5308tr
noncomputable def c5308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c5308t⟩
theorem c5308tl_closed : every (GhostNGram.checkLocal c5308M c5308S 2) c5308tl.values = true := by
  decide +kernel
theorem c5308tr_closed : every (GhostNGram.checkLocal c5308M c5308S 2) c5308tr.values = true := by
  decide +kernel
theorem c5308t_closed : every (GhostNGram.checkLocal c5308M c5308S 2) c5308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c5308tl c5308tr (by decide +kernel) c5308tl_closed c5308tr_closed
noncomputable def c5308 : VerifiedNonhalting4 := ⟨c5308M,
  GhostNGram.check_neverHalts c5308M c5308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5308t_closed)⟩
noncomputable def c5309M : Machine 4 := unpackMachine4 16542567497
noncomputable def c5309tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc833f10ffc40cf2fc0c400f1000c03f3c0c3f0f0f1
noncomputable def c5309tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f3ffccf03f0ccfc0f330cf380fce0ff38f3f3
noncomputable def c5309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c5309tl c5309tr
noncomputable def c5309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c5309t⟩
theorem c5309tl_closed : every (GhostNGram.checkLocal c5309M c5309S 2) c5309tl.values = true := by
  decide +kernel
theorem c5309tr_closed : every (GhostNGram.checkLocal c5309M c5309S 2) c5309tr.values = true := by
  decide +kernel
theorem c5309t_closed : every (GhostNGram.checkLocal c5309M c5309S 2) c5309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c5309tl c5309tr (by decide +kernel) c5309tl_closed c5309tr_closed
noncomputable def c5309 : VerifiedNonhalting4 := ⟨c5309M,
  GhostNGram.check_neverHalts c5309M c5309S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5309t_closed)⟩
noncomputable def c5310M : Machine 4 := unpackMachine4 16606567497
noncomputable def c5310tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfffc403f20ffc4f3f1fcfc4fff13f3c400f13c3c43cfc000c030fcfc0c433f1
noncomputable def c5310tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3f3fcfc333f03fccf03f03cfc0f33033cc3fce0cf380fce3ff3803f3
noncomputable def c5310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c5310tl c5310tr
noncomputable def c5310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c5310t⟩
theorem c5310tl_closed : every (GhostNGram.checkLocal c5310M c5310S 2) c5310tl.values = true := by
  decide +kernel
theorem c5310tr_closed : every (GhostNGram.checkLocal c5310M c5310S 2) c5310tr.values = true := by
  decide +kernel
theorem c5310t_closed : every (GhostNGram.checkLocal c5310M c5310S 2) c5310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c5310tl c5310tr (by decide +kernel) c5310tl_closed c5310tr_closed
noncomputable def c5310 : VerifiedNonhalting4 := ⟨c5310M,
  GhostNGram.check_neverHalts c5310M c5310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5310t_closed)⟩
noncomputable def c5311M : Machine 4 := unpackMachine4 15460967497
noncomputable def c5311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7c3103c4cfc00c3030f0f3cfc
noncomputable def c5311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffffef00c3fe0fc8cfef3f8ffe
noncomputable def c5311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c5311tl c5311tr
noncomputable def c5311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5311t⟩
theorem c5311tl_closed : every (GhostNGram.checkLocal c5311M c5311S 1) c5311tl.values = true := by
  decide +kernel
theorem c5311tr_closed : every (GhostNGram.checkLocal c5311M c5311S 1) c5311tr.values = true := by
  decide +kernel
theorem c5311t_closed : every (GhostNGram.checkLocal c5311M c5311S 1) c5311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c5311tl c5311tr (by decide +kernel) c5311tl_closed c5311tr_closed
noncomputable def c5311 : VerifiedNonhalting4 := ⟨c5311M,
  GhostNGram.check_neverHalts c5311M c5311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5311t_closed)⟩
noncomputable def c5312M : Machine 4 := unpackMachine4 15524967497
noncomputable def c5312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03f0fccfef3c83f2f3fbc3103c4cfc00c3c3cc0c4cf2
noncomputable def c5312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5312t⟩
theorem c5312t_closed : every (GhostNGram.checkLocal c5312M c5312S 1) c5312t.values = true := by
  decide +kernel
noncomputable def c5312 : VerifiedNonhalting4 := ⟨c5312M,
  GhostNGram.check_neverHalts c5312M c5312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5312t_closed)⟩
noncomputable def c5313M : Machine 4 := unpackMachine4 15652967497
noncomputable def c5313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f1c3c7cfc00c3c3c33f3c31
noncomputable def c5313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff003f00fcfe3fcbff233f8003
noncomputable def c5313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c5313tl c5313tr
noncomputable def c5313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5313t⟩
theorem c5313tl_closed : every (GhostNGram.checkLocal c5313M c5313S 1) c5313tl.values = true := by
  decide +kernel
theorem c5313tr_closed : every (GhostNGram.checkLocal c5313M c5313S 1) c5313tr.values = true := by
  decide +kernel
theorem c5313t_closed : every (GhostNGram.checkLocal c5313M c5313S 1) c5313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c5313tl c5313tr (by decide +kernel) c5313tl_closed c5313tr_closed
noncomputable def c5313 : VerifiedNonhalting4 := ⟨c5313M,
  GhostNGram.check_neverHalts c5313M c5313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5313t_closed)⟩
noncomputable def c5314M : Machine 4 := unpackMachine4 15780967497
noncomputable def c5314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f0fc3f233fbcfe33f3c3100c0c3cf0f00f1
noncomputable def c5314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5314t⟩
theorem c5314t_closed : every (GhostNGram.checkLocal c5314M c5314S 1) c5314t.values = true := by
  decide +kernel
noncomputable def c5314 : VerifiedNonhalting4 := ⟨c5314M,
  GhostNGram.check_neverHalts c5314M c5314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5314t_closed)⟩
noncomputable def c5315M : Machine 4 := unpackMachine4 15972967497
noncomputable def c5315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fccfef3fbc03f0c40f100c3c3c33f03f2
noncomputable def c5315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5315t⟩
theorem c5315t_closed : every (GhostNGram.checkLocal c5315M c5315S 1) c5315t.values = true := by
  decide +kernel
noncomputable def c5315 : VerifiedNonhalting4 := ⟨c5315M,
  GhostNGram.check_neverHalts c5315M c5315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5315t_closed)⟩
noncomputable def c5316M : Machine 4 := unpackMachine4 16164967497
noncomputable def c5316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccfef3fbc33f0c40f100c3c3c33f03f2
noncomputable def c5316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5316t⟩
theorem c5316t_closed : every (GhostNGram.checkLocal c5316M c5316S 1) c5316t.values = true := by
  decide +kernel
noncomputable def c5316 : VerifiedNonhalting4 := ⟨c5316M,
  GhostNGram.check_neverHalts c5316M c5316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5316t_closed)⟩
noncomputable def c5317M : Machine 4 := unpackMachine4 16292967497
noncomputable def c5317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccfef3fbc33f0c40f100c3c3c33f03f2
noncomputable def c5317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5317t⟩
theorem c5317t_closed : every (GhostNGram.checkLocal c5317M c5317S 1) c5317t.values = true := by
  decide +kernel
noncomputable def c5317 : VerifiedNonhalting4 := ⟨c5317M,
  GhostNGram.check_neverHalts c5317M c5317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5317t_closed)⟩
noncomputable def c5318M : Machine 4 := unpackMachine4 16420967497
noncomputable def c5318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0fc3f233fbcfef3f3c3100c3c3c33f00f1
noncomputable def c5318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5318t⟩
theorem c5318t_closed : every (GhostNGram.checkLocal c5318M c5318S 1) c5318t.values = true := by
  decide +kernel
noncomputable def c5318 : VerifiedNonhalting4 := ⟨c5318M,
  GhostNGram.check_neverHalts c5318M c5318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5318t_closed)⟩
noncomputable def c5319M : Machine 4 := unpackMachine4 16548967497
noncomputable def c5319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccfef3fbc33f0c40f100c3c3c33f03f2
noncomputable def c5319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5319t⟩
theorem c5319t_closed : every (GhostNGram.checkLocal c5319M c5319S 1) c5319t.values = true := by
  decide +kernel
noncomputable def c5319 : VerifiedNonhalting4 := ⟨c5319M,
  GhostNGram.check_neverHalts c5319M c5319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5319t_closed)⟩
noncomputable def c5320M : Machine 4 := unpackMachine4 15400191497
noncomputable def c5320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d03340f1c3c4c0df3f0c3100c0c3033f3c31
noncomputable def c5320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef0fc0fec3f8cfe3fcbff2c0c83f2cfc803e
noncomputable def c5320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c5320tl c5320tr
noncomputable def c5320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5320t⟩
theorem c5320tl_closed : every (GhostNGram.checkLocal c5320M c5320S 1) c5320tl.values = true := by
  decide +kernel
theorem c5320tr_closed : every (GhostNGram.checkLocal c5320M c5320S 1) c5320tr.values = true := by
  decide +kernel
theorem c5320t_closed : every (GhostNGram.checkLocal c5320M c5320S 1) c5320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c5320tl c5320tr (by decide +kernel) c5320tl_closed c5320tr_closed
noncomputable def c5320 : VerifiedNonhalting4 := ⟨c5320M,
  GhostNGram.check_neverHalts c5320M c5320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5320t_closed)⟩
noncomputable def c5321M : Machine 4 := unpackMachine4 15400231497
noncomputable def c5321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef0fcc3ef0f8cfe03c7c0d00c0cfcf0c43f2
noncomputable def c5321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5321t⟩
theorem c5321t_closed : every (GhostNGram.checkLocal c5321M c5321S 1) c5321t.values = true := by
  decide +kernel
noncomputable def c5321 : VerifiedNonhalting4 := ⟨c5321M,
  GhostNGram.check_neverHalts c5321M c5321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5321t_closed)⟩
noncomputable def c5322M : Machine 4 := unpackMachine4 15400239497
noncomputable def c5322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccfef3f8c3f03c7c0d00c0cfcf0c43f2
noncomputable def c5322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5322t⟩
theorem c5322t_closed : every (GhostNGram.checkLocal c5322M c5322S 1) c5322t.values = true := by
  decide +kernel
noncomputable def c5322 : VerifiedNonhalting4 := ⟨c5322M,
  GhostNGram.check_neverHalts c5322M c5322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5322t_closed)⟩
noncomputable def c5323M : Machine 4 := unpackMachine4 15400263497
noncomputable def c5323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0fc8cfef3f80f100c0cfcf0c7c3d
noncomputable def c5323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5323t⟩
theorem c5323t_closed : every (GhostNGram.checkLocal c5323M c5323S 1) c5323t.values = true := by
  decide +kernel
noncomputable def c5323 : VerifiedNonhalting4 := ⟨c5323M,
  GhostNGram.check_neverHalts c5323M c5323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5323t_closed)⟩
noncomputable def c5324M : Machine 4 := unpackMachine4 15400271497
noncomputable def c5324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3ff0fbc320fc8cfe33f40f1f0f4cfc00c3c30f0c7cfd
noncomputable def c5324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5324t⟩
theorem c5324t_closed : every (GhostNGram.checkLocal c5324M c5324S 1) c5324t.values = true := by
  decide +kernel
noncomputable def c5324 : VerifiedNonhalting4 := ⟨c5324M,
  GhostNGram.check_neverHalts c5324M c5324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5324t_closed)⟩
noncomputable def c5325M : Machine 4 := unpackMachine4 15400295497
noncomputable def c5325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc3f233fbcfef0c40f100c0cfcf3f3c3d
noncomputable def c5325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5325t⟩
theorem c5325t_closed : every (GhostNGram.checkLocal c5325M c5325S 1) c5325t.values = true := by
  decide +kernel
noncomputable def c5325 : VerifiedNonhalting4 := ⟨c5325M,
  GhostNGram.check_neverHalts c5325M c5325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5325t_closed)⟩
noncomputable def c5326M : Machine 4 := unpackMachine4 15400303497
noncomputable def c5326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0fc7c3d33f7c3100c0cfc3ff00f1
noncomputable def c5326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccfe3ff7ffd0fcbcfe
noncomputable def c5326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c5326tl c5326tr
noncomputable def c5326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5326t⟩
theorem c5326tl_closed : every (GhostNGram.checkLocal c5326M c5326S 1) c5326tl.values = true := by
  decide +kernel
theorem c5326tr_closed : every (GhostNGram.checkLocal c5326M c5326S 1) c5326tr.values = true := by
  decide +kernel
theorem c5326t_closed : every (GhostNGram.checkLocal c5326M c5326S 1) c5326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c5326tl c5326tr (by decide +kernel) c5326tl_closed c5326tr_closed
noncomputable def c5326 : VerifiedNonhalting4 := ⟨c5326M,
  GhostNGram.check_neverHalts c5326M c5326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5326t_closed)⟩
noncomputable def c5327M : Machine 4 := unpackMachine4 15400311497
noncomputable def c5327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0fc8cfef3f80f100c0cfcf0c7c3d
noncomputable def c5327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5327t⟩
theorem c5327t_closed : every (GhostNGram.checkLocal c5327M c5327S 1) c5327t.values = true := by
  decide +kernel
noncomputable def c5327 : VerifiedNonhalting4 := ⟨c5327M,
  GhostNGram.check_neverHalts c5327M c5327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5327t_closed)⟩
noncomputable def c5328M : Machine 4 := unpackMachine4 15400319497
noncomputable def c5328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fccfef3fbc3f03c7c3d00c0cfcf0c43f2
noncomputable def c5328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5328t⟩
theorem c5328t_closed : every (GhostNGram.checkLocal c5328M c5328S 1) c5328t.values = true := by
  decide +kernel
noncomputable def c5328 : VerifiedNonhalting4 := ⟨c5328M,
  GhostNGram.check_neverHalts c5328M c5328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5328t_closed)⟩
noncomputable def c5329M : Machine 4 := unpackMachine4 15403391497
noncomputable def c5329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb0f13337ccdf3f3c3100c3c3033f00f1
noncomputable def c5329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0f8cfef3fbff20fcb3f23fcb03e
noncomputable def c5329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c5329tl c5329tr
noncomputable def c5329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5329t⟩
theorem c5329tl_closed : every (GhostNGram.checkLocal c5329M c5329S 1) c5329tl.values = true := by
  decide +kernel
theorem c5329tr_closed : every (GhostNGram.checkLocal c5329M c5329S 1) c5329tr.values = true := by
  decide +kernel
theorem c5329t_closed : every (GhostNGram.checkLocal c5329M c5329S 1) c5329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c5329tl c5329tr (by decide +kernel) c5329tl_closed c5329tr_closed
noncomputable def c5329 : VerifiedNonhalting4 := ⟨c5329M,
  GhostNGram.check_neverHalts c5329M c5329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5329t_closed)⟩
noncomputable def c5330M : Machine 4 := unpackMachine4 15403399497
noncomputable def c5330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccdf0c80f1c3c4ccdf3f0c3100c3c3033f3c31
noncomputable def c5330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303ff0ff0fe33fbcfe30fbc3ecfc8ff2ffc80fe
noncomputable def c5330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5330tl c5330tr
noncomputable def c5330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5330t⟩
theorem c5330tl_closed : every (GhostNGram.checkLocal c5330M c5330S 1) c5330tl.values = true := by
  decide +kernel
theorem c5330tr_closed : every (GhostNGram.checkLocal c5330M c5330S 1) c5330tr.values = true := by
  decide +kernel
theorem c5330t_closed : every (GhostNGram.checkLocal c5330M c5330S 1) c5330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5330tl c5330tr (by decide +kernel) c5330tl_closed c5330tr_closed
noncomputable def c5330 : VerifiedNonhalting4 := ⟨c5330M,
  GhostNGram.check_neverHalts c5330M c5330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5330t_closed)⟩
noncomputable def c5331M : Machine 4 := unpackMachine4 15403439497
noncomputable def c5331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbcf13337ccdf0c40f100c3c3033f0cf1
noncomputable def c5331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f0ff8ffef0f8cfef3fbffe
noncomputable def c5331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5331tl c5331tr
noncomputable def c5331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5331t⟩
theorem c5331tl_closed : every (GhostNGram.checkLocal c5331M c5331S 1) c5331tl.values = true := by
  decide +kernel
theorem c5331tr_closed : every (GhostNGram.checkLocal c5331M c5331S 1) c5331tr.values = true := by
  decide +kernel
theorem c5331t_closed : every (GhostNGram.checkLocal c5331M c5331S 1) c5331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5331tl c5331tr (by decide +kernel) c5331tl_closed c5331tr_closed
noncomputable def c5331 : VerifiedNonhalting4 := ⟨c5331M,
  GhostNGram.check_neverHalts c5331M c5331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5331t_closed)⟩
noncomputable def c5332M : Machine 4 := unpackMachine4 15403463497
noncomputable def c5332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3ff0fbc320fc8cfe33f40f1f0f4cfc00c3c30f0c7cfd
noncomputable def c5332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5332t⟩
theorem c5332t_closed : every (GhostNGram.checkLocal c5332M c5332S 1) c5332t.values = true := by
  decide +kernel
noncomputable def c5332 : VerifiedNonhalting4 := ⟨c5332M,
  GhostNGram.check_neverHalts c5332M c5332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5332t_closed)⟩
noncomputable def c5333M : Machine 4 := unpackMachine4 15403471497
noncomputable def c5333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0ffc3ef0c83f233f80f133f4cfc00c3c30f0c7cfd
noncomputable def c5333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5333t⟩
theorem c5333t_closed : every (GhostNGram.checkLocal c5333M c5333S 1) c5333t.values = true := by
  decide +kernel
noncomputable def c5333 : VerifiedNonhalting4 := ⟨c5333M,
  GhostNGram.check_neverHalts c5333M c5333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5333t_closed)⟩
noncomputable def c5334M : Machine 4 := unpackMachine4 15403479497
noncomputable def c5334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0ffc3ef0c83f233f80f133f4cfc00c3c30f0c7cfd
noncomputable def c5334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5334t⟩
theorem c5334t_closed : every (GhostNGram.checkLocal c5334M c5334S 1) c5334t.values = true := by
  decide +kernel
noncomputable def c5334 : VerifiedNonhalting4 := ⟨c5334M,
  GhostNGram.check_neverHalts c5334M c5334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5334t_closed)⟩
noncomputable def c5335M : Machine 4 := unpackMachine4 15403495497
noncomputable def c5335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7ffcf0c40f1f3f03fc00c3c3033f0ffc
noncomputable def c5335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff3fbc3f33ffc3ef3f7c320fc8cfe
noncomputable def c5335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c5335tl c5335tr
noncomputable def c5335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5335t⟩
theorem c5335tl_closed : every (GhostNGram.checkLocal c5335M c5335S 1) c5335tl.values = true := by
  decide +kernel
theorem c5335tr_closed : every (GhostNGram.checkLocal c5335M c5335S 1) c5335tr.values = true := by
  decide +kernel
theorem c5335t_closed : every (GhostNGram.checkLocal c5335M c5335S 1) c5335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c5335tl c5335tr (by decide +kernel) c5335tl_closed c5335tr_closed
noncomputable def c5335 : VerifiedNonhalting4 := ⟨c5335M,
  GhostNGram.check_neverHalts c5335M c5335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5335t_closed)⟩
noncomputable def c5336M : Machine 4 := unpackMachine4 15403503497
noncomputable def c5336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f43f1f0f4cfd3ff3c3100c3c3033f00f1
noncomputable def c5336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcfef0ffcff0fcbc3e3ff7ffdf0c8cfe
noncomputable def c5336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c5336tl c5336tr
noncomputable def c5336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5336t⟩
theorem c5336tl_closed : every (GhostNGram.checkLocal c5336M c5336S 1) c5336tl.values = true := by
  decide +kernel
theorem c5336tr_closed : every (GhostNGram.checkLocal c5336M c5336S 1) c5336tr.values = true := by
  decide +kernel
theorem c5336t_closed : every (GhostNGram.checkLocal c5336M c5336S 1) c5336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c5336tl c5336tr (by decide +kernel) c5336tl_closed c5336tr_closed
noncomputable def c5336 : VerifiedNonhalting4 := ⟨c5336M,
  GhostNGram.check_neverHalts c5336M c5336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5336t_closed)⟩
noncomputable def c5337M : Machine 4 := unpackMachine4 15403511497
noncomputable def c5337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcffefffbcfef0f8cfe0ffbc3233f7cfdf0c4030f0c0cfc03c43f2
noncomputable def c5337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5337t⟩
theorem c5337t_closed : every (GhostNGram.checkLocal c5337M c5337S 1) c5337t.values = true := by
  decide +kernel
noncomputable def c5337 : VerifiedNonhalting4 := ⟨c5337M,
  GhostNGram.check_neverHalts c5337M c5337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5337t_closed)⟩
noncomputable def c5338M : Machine 4 := unpackMachine4 15403519497
noncomputable def c5338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3fffcfef0f8cfef0ffc3233f7cfdf0c4030f0c0cfc03c43f2
noncomputable def c5338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5338t⟩
theorem c5338t_closed : every (GhostNGram.checkLocal c5338M c5338S 1) c5338t.values = true := by
  decide +kernel
noncomputable def c5338 : VerifiedNonhalting4 := ⟨c5338M,
  GhostNGram.check_neverHalts c5338M c5338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5338t_closed)⟩
noncomputable def c5339M : Machine 4 := unpackMachine4 15406567497
noncomputable def c5339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccfef3f80f100c0cfcf0c43f2
noncomputable def c5339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5339t⟩
theorem c5339t_closed : every (GhostNGram.checkLocal c5339M c5339S 1) c5339t.values = true := by
  decide +kernel
noncomputable def c5339 : VerifiedNonhalting4 := ⟨c5339M,
  GhostNGram.check_neverHalts c5339M c5339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5339t_closed)⟩
noncomputable def c5340M : Machine 4 := unpackMachine4 15412991497
noncomputable def c5340tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f3cfccfc0ff0ffc0cf0f3c00f000c0c30c3c03f0
noncomputable def c5340tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0340cdcfc4ff1ffc40f1c3c7ffccff0ffcf0c43f1
noncomputable def c5340tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c5340tll c5340tlr
noncomputable def c5340trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb03ecfc8ff2ffcbfcdc0cb3cdf3343cd3f343f2
noncomputable def c5340trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3ff3fe3ffbcfec3f8cfe0ffbffe
noncomputable def c5340tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c5340trl c5340trr
noncomputable def c5340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c5340tl c5340tr
noncomputable def c5340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5340t⟩
theorem c5340tll_closed : every (GhostNGram.checkLocal c5340M c5340S 1) c5340tll.values = true := by
  decide +kernel
theorem c5340tlr_closed : every (GhostNGram.checkLocal c5340M c5340S 1) c5340tlr.values = true := by
  decide +kernel
theorem c5340tl_closed : every (GhostNGram.checkLocal c5340M c5340S 1) c5340tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c5340tll c5340tlr (by decide +kernel) c5340tll_closed c5340tlr_closed
theorem c5340trl_closed : every (GhostNGram.checkLocal c5340M c5340S 1) c5340trl.values = true := by
  decide +kernel
theorem c5340trr_closed : every (GhostNGram.checkLocal c5340M c5340S 1) c5340trr.values = true := by
  decide +kernel
theorem c5340tr_closed : every (GhostNGram.checkLocal c5340M c5340S 1) c5340tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c5340trl c5340trr (by decide +kernel) c5340trl_closed c5340trr_closed
theorem c5340t_closed : every (GhostNGram.checkLocal c5340M c5340S 1) c5340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c5340tl c5340tr (by decide +kernel) c5340tl_closed c5340tr_closed
noncomputable def c5340 : VerifiedNonhalting4 := ⟨c5340M,
  GhostNGram.check_neverHalts c5340M c5340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5340t_closed)⟩
noncomputable def c5341M : Machine 4 := unpackMachine4 15413031497
noncomputable def c5341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13ff3ffcf0c7cfc00c00fc33f03fc
noncomputable def c5341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33fccfe0fc8c3ef0fbcfe
noncomputable def c5341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c5341tl c5341tr
noncomputable def c5341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5341t⟩
theorem c5341tl_closed : every (GhostNGram.checkLocal c5341M c5341S 1) c5341tl.values = true := by
  decide +kernel
theorem c5341tr_closed : every (GhostNGram.checkLocal c5341M c5341S 1) c5341tr.values = true := by
  decide +kernel
theorem c5341t_closed : every (GhostNGram.checkLocal c5341M c5341S 1) c5341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c5341tl c5341tr (by decide +kernel) c5341tl_closed c5341tr_closed
noncomputable def c5341 : VerifiedNonhalting4 := ⟨c5341M,
  GhostNGram.check_neverHalts c5341M c5341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5341t_closed)⟩
noncomputable def c5342M : Machine 4 := unpackMachine4 15413039497
noncomputable def c5342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfff3f83f233f8c3f03c7ffcf0c43fc00c0cfc3ff3c0d
noncomputable def c5342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5342t⟩
theorem c5342t_closed : every (GhostNGram.checkLocal c5342M c5342S 1) c5342t.values = true := by
  decide +kernel
noncomputable def c5342 : VerifiedNonhalting4 := ⟨c5342M,
  GhostNGram.check_neverHalts c5342M c5342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5342t_closed)⟩
noncomputable def c5343M : Machine 4 := unpackMachine4 15413063497
noncomputable def c5343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff3f83f233fbc3f03c7ffcf0c43fc00c0cfc3ff3c3d
noncomputable def c5343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5343t⟩
theorem c5343t_closed : every (GhostNGram.checkLocal c5343M c5343S 1) c5343t.values = true := by
  decide +kernel
noncomputable def c5343 : VerifiedNonhalting4 := ⟨c5343M,
  GhostNGram.check_neverHalts c5343M c5343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5343t_closed)⟩
noncomputable def c5344M : Machine 4 := unpackMachine4 15413071497
noncomputable def c5344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7ffcf0c40f1f3f03fc00c3c3033f0ffc
noncomputable def c5344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff3fbc3f33ffc3ef3f7c320fc8cfe
noncomputable def c5344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c5344tl c5344tr
noncomputable def c5344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5344t⟩
theorem c5344tl_closed : every (GhostNGram.checkLocal c5344M c5344S 1) c5344tl.values = true := by
  decide +kernel
theorem c5344tr_closed : every (GhostNGram.checkLocal c5344M c5344S 1) c5344tr.values = true := by
  decide +kernel
theorem c5344t_closed : every (GhostNGram.checkLocal c5344M c5344S 1) c5344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c5344tl c5344tr (by decide +kernel) c5344tl_closed c5344tr_closed
noncomputable def c5344 : VerifiedNonhalting4 := ⟨c5344M,
  GhostNGram.check_neverHalts c5344M c5344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5344t_closed)⟩
noncomputable def c5345M : Machine 4 := unpackMachine4 15413095497
noncomputable def c5345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccff33fbc3d0fcbcfef0c4ffcfff3cfc00c0cfc0ff00f1
noncomputable def c5345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5345t⟩
theorem c5345t_closed : every (GhostNGram.checkLocal c5345M c5345S 1) c5345t.values = true := by
  decide +kernel
noncomputable def c5345 : VerifiedNonhalting4 := ⟨c5345M,
  GhostNGram.check_neverHalts c5345M c5345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5345t_closed)⟩
noncomputable def c5346M : Machine 4 := unpackMachine4 15413103497
noncomputable def c5346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f40f10fc7c3d3ff3ffc00c0cfc0ff3c31
noncomputable def c5346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff33fbcfe3ff7ffd0fcbc3f
noncomputable def c5346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c5346tl c5346tr
noncomputable def c5346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5346t⟩
theorem c5346tl_closed : every (GhostNGram.checkLocal c5346M c5346S 1) c5346tl.values = true := by
  decide +kernel
theorem c5346tr_closed : every (GhostNGram.checkLocal c5346M c5346S 1) c5346tr.values = true := by
  decide +kernel
theorem c5346t_closed : every (GhostNGram.checkLocal c5346M c5346S 1) c5346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c5346tl c5346tr (by decide +kernel) c5346tl_closed c5346tr_closed
noncomputable def c5346 : VerifiedNonhalting4 := ⟨c5346M,
  GhostNGram.check_neverHalts c5346M c5346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5346t_closed)⟩
noncomputable def c5347M : Machine 4 := unpackMachine4 15413111497
noncomputable def c5347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff3f83f233fbc3f03c7ffcf0c43fc00c0cfc3ff3c3d
noncomputable def c5347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5347t⟩
theorem c5347t_closed : every (GhostNGram.checkLocal c5347M c5347S 1) c5347t.values = true := by
  decide +kernel
noncomputable def c5347 : VerifiedNonhalting4 := ⟨c5347M,
  GhostNGram.check_neverHalts c5347M c5347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5347t_closed)⟩
noncomputable def c5348M : Machine 4 := unpackMachine4 15413119497
noncomputable def c5348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff3f83f233fbc3f03c7ffcf0c43fc00c0cfc3ff3c3d
noncomputable def c5348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5348t⟩
theorem c5348t_closed : every (GhostNGram.checkLocal c5348M c5348S 1) c5348t.values = true := by
  decide +kernel
noncomputable def c5348 : VerifiedNonhalting4 := ⟨c5348M,
  GhostNGram.check_neverHalts c5348M c5348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5348t_closed)⟩
noncomputable def c5349M : Machine 4 := unpackMachine4 15416175497
noncomputable def c5349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf340f1c3c43cd33f3cfc00c00fcc3f3c31
noncomputable def c5349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33fbcfe30fcff2ff343f2cfcbff2
noncomputable def c5349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c5349tl c5349tr
noncomputable def c5349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5349t⟩
theorem c5349tl_closed : every (GhostNGram.checkLocal c5349M c5349S 1) c5349tl.values = true := by
  decide +kernel
theorem c5349tr_closed : every (GhostNGram.checkLocal c5349M c5349S 1) c5349tr.values = true := by
  decide +kernel
theorem c5349t_closed : every (GhostNGram.checkLocal c5349M c5349S 1) c5349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c5349tl c5349tr (by decide +kernel) c5349tl_closed c5349tr_closed
noncomputable def c5349 : VerifiedNonhalting4 := ⟨c5349M,
  GhostNGram.check_neverHalts c5349M c5349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5349t_closed)⟩
noncomputable def c5350M : Machine 4 := unpackMachine4 15416191497
noncomputable def c5350tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c7c3103c70f1f3f0ffc00c0c3033f3ffc
noncomputable def c5350tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd03370cdf337ff10fc73f13fc7c0d
noncomputable def c5350tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c5350tll c5350tlr
noncomputable def c5350trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbff200fb03e0fcb3f23f37fcdc0c8ff2
noncomputable def c5350trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffffbc3ff3ff3fe33fbcfe0ff8ffe
noncomputable def c5350tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c5350trl c5350trr
noncomputable def c5350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c5350tl c5350tr
noncomputable def c5350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c5350t⟩
theorem c5350tll_closed : every (GhostNGram.checkLocal c5350M c5350S 1) c5350tll.values = true := by
  decide +kernel
theorem c5350tlr_closed : every (GhostNGram.checkLocal c5350M c5350S 1) c5350tlr.values = true := by
  decide +kernel
theorem c5350tl_closed : every (GhostNGram.checkLocal c5350M c5350S 1) c5350tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c5350tll c5350tlr (by decide +kernel) c5350tll_closed c5350tlr_closed
theorem c5350trl_closed : every (GhostNGram.checkLocal c5350M c5350S 1) c5350trl.values = true := by
  decide +kernel
theorem c5350trr_closed : every (GhostNGram.checkLocal c5350M c5350S 1) c5350trr.values = true := by
  decide +kernel
theorem c5350tr_closed : every (GhostNGram.checkLocal c5350M c5350S 1) c5350tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c5350trl c5350trr (by decide +kernel) c5350trl_closed c5350trr_closed
theorem c5350t_closed : every (GhostNGram.checkLocal c5350M c5350S 1) c5350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c5350tl c5350tr (by decide +kernel) c5350tl_closed c5350tr_closed
noncomputable def c5350 : VerifiedNonhalting4 := ⟨c5350M,
  GhostNGram.check_neverHalts c5350M c5350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5350t_closed)⟩
noncomputable def c5351M : Machine 4 := unpackMachine4 15416231497
noncomputable def c5351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf34ccdf337f0dffc7c0d03340f1f0c7f3133f003033c0ff03ff3cf1
noncomputable def c5351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3ffffef3f8ffef0fff3e0cf8f3e30fbfcd0cc83f2f0f8cfe
noncomputable def c5351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c5351tl c5351tr
noncomputable def c5351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5351t⟩
theorem c5351tl_closed : every (GhostNGram.checkLocal c5351M c5351S 1) c5351tl.values = true := by
  decide +kernel
theorem c5351tr_closed : every (GhostNGram.checkLocal c5351M c5351S 1) c5351tr.values = true := by
  decide +kernel
theorem c5351t_closed : every (GhostNGram.checkLocal c5351M c5351S 1) c5351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c5351tl c5351tr (by decide +kernel) c5351tl_closed c5351tr_closed
noncomputable def c5351 : VerifiedNonhalting4 := ⟨c5351M,
  GhostNGram.check_neverHalts c5351M c5351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5351t_closed)⟩
noncomputable def c5352M : Machine 4 := unpackMachine4 15416239497
noncomputable def c5352tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cdfc037f0cd0ffc7f3f103fc7fff1fc3c7f031003c433fc000c030fc0fff033f1
noncomputable def c5352tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffff3c3fcf3ff03cfcf03f3ccfcff3f03ff8f0fe3cff803f20ff37ffcd03fc8fffe
noncomputable def c5352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c5352tl c5352tr
noncomputable def c5352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c5352t⟩
theorem c5352tl_closed : every (GhostNGram.checkLocal c5352M c5352S 2) c5352tl.values = true := by
  decide +kernel
theorem c5352tr_closed : every (GhostNGram.checkLocal c5352M c5352S 2) c5352tr.values = true := by
  decide +kernel
theorem c5352t_closed : every (GhostNGram.checkLocal c5352M c5352S 2) c5352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c5352tl c5352tr (by decide +kernel) c5352tl_closed c5352tr_closed
noncomputable def c5352 : VerifiedNonhalting4 := ⟨c5352M,
  GhostNGram.check_neverHalts c5352M c5352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5352t_closed)⟩
noncomputable def c5353M : Machine 4 := unpackMachine4 15416255497
noncomputable def c5353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc3ffff43f233f80f10ff7cfc00c0cfcf0c4ffd
noncomputable def c5353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5353t⟩
theorem c5353t_closed : every (GhostNGram.checkLocal c5353M c5353S 1) c5353t.values = true := by
  decide +kernel
noncomputable def c5353 : VerifiedNonhalting4 := ⟨c5353M,
  GhostNGram.check_neverHalts c5353M c5353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5353t_closed)⟩
noncomputable def c5354M : Machine 4 := unpackMachine4 15416263497
noncomputable def c5354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3f0fc8ffdfff4cfef3f7c3d33f7c3100c0cfc03c43fd
noncomputable def c5354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5354t⟩
theorem c5354t_closed : every (GhostNGram.checkLocal c5354M c5354S 1) c5354t.values = true := by
  decide +kernel
noncomputable def c5354 : VerifiedNonhalting4 := ⟨c5354M,
  GhostNGram.check_neverHalts c5354M c5354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5354t_closed)⟩
noncomputable def c5355M : Machine 4 := unpackMachine4 15416271497
noncomputable def c5355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef0ffffd0fc8cfe03c43fd00c0cfcf0c4ffd
noncomputable def c5355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5355t⟩
theorem c5355t_closed : every (GhostNGram.checkLocal c5355M c5355S 1) c5355t.values = true := by
  decide +kernel
noncomputable def c5355 : VerifiedNonhalting4 := ⟨c5355M,
  GhostNGram.check_neverHalts c5355M c5355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5355t_closed)⟩
noncomputable def c5356M : Machine 4 := unpackMachine4 15416295497
noncomputable def c5356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1f0f7ffcf0c40f1f3f03fc00c03f033f0ffc
noncomputable def c5356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff0fc8cfe0ff4ffdfff7cfe
noncomputable def c5356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c5356tl c5356tr
noncomputable def c5356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5356t⟩
theorem c5356tl_closed : every (GhostNGram.checkLocal c5356M c5356S 1) c5356tl.values = true := by
  decide +kernel
theorem c5356tr_closed : every (GhostNGram.checkLocal c5356M c5356S 1) c5356tr.values = true := by
  decide +kernel
theorem c5356t_closed : every (GhostNGram.checkLocal c5356M c5356S 1) c5356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c5356tl c5356tr (by decide +kernel) c5356tl_closed c5356tr_closed
noncomputable def c5356 : VerifiedNonhalting4 := ⟨c5356M,
  GhostNGram.check_neverHalts c5356M c5356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5356t_closed)⟩
noncomputable def c5357M : Machine 4 := unpackMachine4 15416303497
noncomputable def c5357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0fc7c3d33f7c3100c0cfc3ff00f1
noncomputable def c5357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fccfe3ff7ffd0fcbcfe
noncomputable def c5357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c5357tl c5357tr
noncomputable def c5357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5357t⟩
theorem c5357tl_closed : every (GhostNGram.checkLocal c5357M c5357S 1) c5357tl.values = true := by
  decide +kernel
theorem c5357tr_closed : every (GhostNGram.checkLocal c5357M c5357S 1) c5357tr.values = true := by
  decide +kernel
theorem c5357t_closed : every (GhostNGram.checkLocal c5357M c5357S 1) c5357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c5357tl c5357tr (by decide +kernel) c5357tl_closed c5357tr_closed
noncomputable def c5357 : VerifiedNonhalting4 := ⟨c5357M,
  GhostNGram.check_neverHalts c5357M c5357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5357t_closed)⟩
noncomputable def c5358M : Machine 4 := unpackMachine4 15416311497
noncomputable def c5358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7c3df3f43fdf0c40f100c0cfc3ff03f1
noncomputable def c5358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffffbc3ff3fc3fe0fc8cfef3f8ffe
noncomputable def c5358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c5358tl c5358tr
noncomputable def c5358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5358t⟩
theorem c5358tl_closed : every (GhostNGram.checkLocal c5358M c5358S 1) c5358tl.values = true := by
  decide +kernel
theorem c5358tr_closed : every (GhostNGram.checkLocal c5358M c5358S 1) c5358tr.values = true := by
  decide +kernel
theorem c5358t_closed : every (GhostNGram.checkLocal c5358M c5358S 1) c5358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c5358tl c5358tr (by decide +kernel) c5358tl_closed c5358tr_closed
noncomputable def c5358 : VerifiedNonhalting4 := ⟨c5358M,
  GhostNGram.check_neverHalts c5358M c5358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5358t_closed)⟩
noncomputable def c5359M : Machine 4 := unpackMachine4 15416319497
noncomputable def c5359t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff00fc8f0fe3c0fc00f1000c030fcfc0c433fd
noncomputable def c5359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c5359t⟩
theorem c5359t_closed : every (GhostNGram.checkLocal c5359M c5359S 2) c5359t.values = true := by
  decide +kernel
noncomputable def c5359 : VerifiedNonhalting4 := ⟨c5359M,
  GhostNGram.check_neverHalts c5359M c5359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5359t_closed)⟩
noncomputable def c5360M : Machine 4 := unpackMachine4 15419431497
noncomputable def c5360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcd0fcbf0dffc7c0df337f3103c4ffc00c0cfcf0c7cf1
noncomputable def c5360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f3ffbffefcfccfef3fbf3ef0f8f3e03f83fe
noncomputable def c5360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c5360tl c5360tr
noncomputable def c5360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c5360t⟩
theorem c5360tl_closed : every (GhostNGram.checkLocal c5360M c5360S 1) c5360tl.values = true := by
  decide +kernel
theorem c5360tr_closed : every (GhostNGram.checkLocal c5360M c5360S 1) c5360tr.values = true := by
  decide +kernel
theorem c5360t_closed : every (GhostNGram.checkLocal c5360M c5360S 1) c5360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c5360tl c5360tr (by decide +kernel) c5360tl_closed c5360tr_closed
noncomputable def c5360 : VerifiedNonhalting4 := ⟨c5360M,
  GhostNGram.check_neverHalts c5360M c5360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5360t_closed)⟩
noncomputable def c5361M : Machine 4 := unpackMachine4 15419439497
noncomputable def c5361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcd0fcbff1f037ccdf0c40f100c0cfc3ff3cf1
noncomputable def c5361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcf3ffcffcfffff8c3ff3f83fe3ffbc3f
noncomputable def c5361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c5361tl c5361tr
noncomputable def c5361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5361t⟩
theorem c5361tl_closed : every (GhostNGram.checkLocal c5361M c5361S 1) c5361tl.values = true := by
  decide +kernel
theorem c5361tr_closed : every (GhostNGram.checkLocal c5361M c5361S 1) c5361tr.values = true := by
  decide +kernel
theorem c5361t_closed : every (GhostNGram.checkLocal c5361M c5361S 1) c5361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c5361tl c5361tr (by decide +kernel) c5361tl_closed c5361tr_closed
noncomputable def c5361 : VerifiedNonhalting4 := ⟨c5361M,
  GhostNGram.check_neverHalts c5361M c5361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5361t_closed)⟩
noncomputable def c5362M : Machine 4 := unpackMachine4 15419463497
noncomputable def c5362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff7c3df3f7c3100c0cfc3ff00f1
noncomputable def c5362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fcffe33fbcfe0ffbffe
noncomputable def c5362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5362tl c5362tr
noncomputable def c5362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5362t⟩
theorem c5362tl_closed : every (GhostNGram.checkLocal c5362M c5362S 1) c5362tl.values = true := by
  decide +kernel
theorem c5362tr_closed : every (GhostNGram.checkLocal c5362M c5362S 1) c5362tr.values = true := by
  decide +kernel
theorem c5362t_closed : every (GhostNGram.checkLocal c5362M c5362S 1) c5362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5362tl c5362tr (by decide +kernel) c5362tl_closed c5362tr_closed
noncomputable def c5362 : VerifiedNonhalting4 := ⟨c5362M,
  GhostNGram.check_neverHalts c5362M c5362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5362t_closed)⟩
noncomputable def c5363M : Machine 4 := unpackMachine4 15419471497
noncomputable def c5363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7c3d33f7cfd3ff3c3100c3c3033f00f1
noncomputable def c5363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffef0ffcfff3f83fe0fcbc3e33f8ffe
noncomputable def c5363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c5363tl c5363tr
noncomputable def c5363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5363t⟩
theorem c5363tl_closed : every (GhostNGram.checkLocal c5363M c5363S 1) c5363tl.values = true := by
  decide +kernel
theorem c5363tr_closed : every (GhostNGram.checkLocal c5363M c5363S 1) c5363tr.values = true := by
  decide +kernel
theorem c5363t_closed : every (GhostNGram.checkLocal c5363M c5363S 1) c5363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c5363tl c5363tr (by decide +kernel) c5363tl_closed c5363tr_closed
noncomputable def c5363 : VerifiedNonhalting4 := ⟨c5363M,
  GhostNGram.check_neverHalts c5363M c5363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5363t_closed)⟩
noncomputable def c5364M : Machine 4 := unpackMachine4 15419479497
noncomputable def c5364tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3d725dc6fb400000032813d720016fb737c8005bed000f1daeb30ed48000281000000006000038003694000e5daeb333778000281
noncomputable def c5364tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b9b8005dbe00011dae6780768005da6000e02ed6d80006d733823d731dc6fb737cc771bed00000194e08000176b99e
noncomputable def c5364tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3538138110957) c5364tll c5364tlr
noncomputable def c5364trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xae6f1dc779ab9b9771de6be6e5dc779807ac771de63d73b8ee37b37cee3b8de000fb8ed758f5c80bb8decdf202ee37807a9771de6
noncomputable def c5364trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f9bee3bcc7ae6e02ef31ef9b80bbcc7ae6fb8ef31c07a80bbcaf01da000123eb9b8000797be6e0001e5c07aee3bcaf
noncomputable def c5364tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3271632035302) c5364trl c5364trr
noncomputable def c5364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3271557143998) c5364tl c5364tr
noncomputable def c5364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x6e3b01771dc4bb8c76b2ed600140018000), (unpackWindows 8 3 5 0xcdf27ae6f9bd73701ea03b40038000), c5364t⟩
theorem c5364tll_closed : every (GhostNGram.checkLocal c5364M c5364S 2) c5364tll.values = true := by
  decide +kernel
theorem c5364tlr_closed : every (GhostNGram.checkLocal c5364M c5364S 2) c5364tlr.values = true := by
  decide +kernel
theorem c5364tl_closed : every (GhostNGram.checkLocal c5364M c5364S 2) c5364tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3538138110957) c5364tll c5364tlr (by decide +kernel) c5364tll_closed c5364tlr_closed
theorem c5364trl_closed : every (GhostNGram.checkLocal c5364M c5364S 2) c5364trl.values = true := by
  decide +kernel
theorem c5364trr_closed : every (GhostNGram.checkLocal c5364M c5364S 2) c5364trr.values = true := by
  decide +kernel
theorem c5364tr_closed : every (GhostNGram.checkLocal c5364M c5364S 2) c5364tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3271632035302) c5364trl c5364trr (by decide +kernel) c5364trl_closed c5364trr_closed
theorem c5364t_closed : every (GhostNGram.checkLocal c5364M c5364S 2) c5364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3271557143998) c5364tl c5364tr (by decide +kernel) c5364tl_closed c5364tr_closed
noncomputable def c5364 : VerifiedNonhalting4 := ⟨c5364M,
  GhostNGram.check_neverHalts c5364M c5364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5364t_closed)⟩
noncomputable def c5365M : Machine 4 := unpackMachine4 15419495497
noncomputable def c5365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf0c40f1f0f4ffc00c0cfcf3f3ffc
noncomputable def c5365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffffbc3ff3fc3fe0fc8cfef3f8ffe
noncomputable def c5365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c5365tl c5365tr
noncomputable def c5365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5365t⟩
theorem c5365tl_closed : every (GhostNGram.checkLocal c5365M c5365S 1) c5365tl.values = true := by
  decide +kernel
theorem c5365tr_closed : every (GhostNGram.checkLocal c5365M c5365S 1) c5365tr.values = true := by
  decide +kernel
theorem c5365t_closed : every (GhostNGram.checkLocal c5365M c5365S 1) c5365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c5365tl c5365tr (by decide +kernel) c5365tl_closed c5365tr_closed
noncomputable def c5365 : VerifiedNonhalting4 := ⟨c5365M,
  GhostNGram.check_neverHalts c5365M c5365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5365t_closed)⟩
noncomputable def c5366M : Machine 4 := unpackMachine4 15419503497
noncomputable def c5366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7c3d33f7cfdf0c40f100c0cfc3ff03f1
noncomputable def c5366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffef0ffcfff3f83fefff43f233f8ffe
noncomputable def c5366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c5366tl c5366tr
noncomputable def c5366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5366t⟩
theorem c5366tl_closed : every (GhostNGram.checkLocal c5366M c5366S 1) c5366tl.values = true := by
  decide +kernel
theorem c5366tr_closed : every (GhostNGram.checkLocal c5366M c5366S 1) c5366tr.values = true := by
  decide +kernel
theorem c5366t_closed : every (GhostNGram.checkLocal c5366M c5366S 1) c5366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c5366tl c5366tr (by decide +kernel) c5366tl_closed c5366tr_closed
noncomputable def c5366 : VerifiedNonhalting4 := ⟨c5366M,
  GhostNGram.check_neverHalts c5366M c5366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5366t_closed)⟩
noncomputable def c5367M : Machine 4 := unpackMachine4 15419511497
noncomputable def c5367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff7c3df3f7c3100c0cfc3ff00f1
noncomputable def c5367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fcffe33fbcfe0ffbffe
noncomputable def c5367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5367tl c5367tr
noncomputable def c5367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5367t⟩
theorem c5367tl_closed : every (GhostNGram.checkLocal c5367M c5367S 1) c5367tl.values = true := by
  decide +kernel
theorem c5367tr_closed : every (GhostNGram.checkLocal c5367M c5367S 1) c5367tr.values = true := by
  decide +kernel
theorem c5367t_closed : every (GhostNGram.checkLocal c5367M c5367S 1) c5367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5367tl c5367tr (by decide +kernel) c5367tl_closed c5367tr_closed
noncomputable def c5367 : VerifiedNonhalting4 := ⟨c5367M,
  GhostNGram.check_neverHalts c5367M c5367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5367t_closed)⟩
noncomputable def c5368M : Machine 4 := unpackMachine4 15419519497
noncomputable def c5368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f0f7cfdfff7c3100c0cfc3ff00f1
noncomputable def c5368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffffef3f83fe3ffbc3f
noncomputable def c5368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c5368tl c5368tr
noncomputable def c5368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5368t⟩
theorem c5368tl_closed : every (GhostNGram.checkLocal c5368M c5368S 1) c5368tl.values = true := by
  decide +kernel
theorem c5368tr_closed : every (GhostNGram.checkLocal c5368M c5368S 1) c5368tr.values = true := by
  decide +kernel
theorem c5368t_closed : every (GhostNGram.checkLocal c5368M c5368S 1) c5368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c5368tl c5368tr (by decide +kernel) c5368tl_closed c5368tr_closed
noncomputable def c5368 : VerifiedNonhalting4 := ⟨c5368M,
  GhostNGram.check_neverHalts c5368M c5368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5368t_closed)⟩
noncomputable def c5369M : Machine 4 := unpackMachine4 15422663497
noncomputable def c5369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fccfef3f83fff3f7c3d33f7c3100c0cfc03c43f2
noncomputable def c5369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5369t⟩
theorem c5369t_closed : every (GhostNGram.checkLocal c5369M c5369S 1) c5369t.values = true := by
  decide +kernel
noncomputable def c5369 : VerifiedNonhalting4 := ⟨c5369M,
  GhostNGram.check_neverHalts c5369M c5369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5369t_closed)⟩
noncomputable def c5370M : Machine 4 := unpackMachine4 15422671497
noncomputable def c5370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f0f4cfdf3f7c3100c3c3033f00f1
noncomputable def c5370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ff0f8cfef3f8cff
noncomputable def c5370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c5370tl c5370tr
noncomputable def c5370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5370t⟩
theorem c5370tl_closed : every (GhostNGram.checkLocal c5370M c5370S 1) c5370tl.values = true := by
  decide +kernel
theorem c5370tr_closed : every (GhostNGram.checkLocal c5370M c5370S 1) c5370tr.values = true := by
  decide +kernel
theorem c5370t_closed : every (GhostNGram.checkLocal c5370M c5370S 1) c5370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c5370tl c5370tr (by decide +kernel) c5370tl_closed c5370tr_closed
noncomputable def c5370 : VerifiedNonhalting4 := ⟨c5370M,
  GhostNGram.check_neverHalts c5370M c5370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5370t_closed)⟩
noncomputable def c5371M : Machine 4 := unpackMachine4 15422679497
noncomputable def c5371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3f33fbcfe0ffccfdf3f7c3100c0cfc03c43f2
noncomputable def c5371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5371t⟩
theorem c5371t_closed : every (GhostNGram.checkLocal c5371M c5371S 1) c5371t.values = true := by
  decide +kernel
noncomputable def c5371 : VerifiedNonhalting4 := ⟨c5371M,
  GhostNGram.check_neverHalts c5371M c5371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5371t_closed)⟩
noncomputable def c5372M : Machine 4 := unpackMachine4 15422695497
noncomputable def c5372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7c3103c7c3d0ff0ffc00c0cfcf3f3ffc
noncomputable def c5372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f0fc8cfef3f8cff
noncomputable def c5372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c5372tl c5372tr
noncomputable def c5372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5372t⟩
theorem c5372tl_closed : every (GhostNGram.checkLocal c5372M c5372S 1) c5372tl.values = true := by
  decide +kernel
theorem c5372tr_closed : every (GhostNGram.checkLocal c5372M c5372S 1) c5372tr.values = true := by
  decide +kernel
theorem c5372t_closed : every (GhostNGram.checkLocal c5372M c5372S 1) c5372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c5372tl c5372tr (by decide +kernel) c5372tl_closed c5372tr_closed
noncomputable def c5372 : VerifiedNonhalting4 := ⟨c5372M,
  GhostNGram.check_neverHalts c5372M c5372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5372t_closed)⟩
noncomputable def c5373M : Machine 4 := unpackMachine4 15422703497
noncomputable def c5373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7c3d33f7cfdf0c40f100c0cfc3ff03f1
noncomputable def c5373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffcfefff43f233fbc3f
noncomputable def c5373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c5373tl c5373tr
noncomputable def c5373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5373t⟩
theorem c5373tl_closed : every (GhostNGram.checkLocal c5373M c5373S 1) c5373tl.values = true := by
  decide +kernel
theorem c5373tr_closed : every (GhostNGram.checkLocal c5373M c5373S 1) c5373tr.values = true := by
  decide +kernel
theorem c5373t_closed : every (GhostNGram.checkLocal c5373M c5373S 1) c5373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c5373tl c5373tr (by decide +kernel) c5373tl_closed c5373tr_closed
noncomputable def c5373 : VerifiedNonhalting4 := ⟨c5373M,
  GhostNGram.check_neverHalts c5373M c5373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5373t_closed)⟩
noncomputable def c5374M : Machine 4 := unpackMachine4 15422719497
noncomputable def c5374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3f33fbcfe0ffccfdf3f7c3100c0cfc03c43f2
noncomputable def c5374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5374t⟩
theorem c5374t_closed : every (GhostNGram.checkLocal c5374M c5374S 1) c5374t.values = true := by
  decide +kernel
noncomputable def c5374 : VerifiedNonhalting4 := ⟨c5374M,
  GhostNGram.check_neverHalts c5374M c5374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5374t_closed)⟩
noncomputable def c5375M : Machine 4 := unpackMachine4 16769775497
noncomputable def c5375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333703103c70f1f0f0cfc00c3c30c0f3cfc
noncomputable def c5375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffff2300fc030fcb3f2f0c8cf2f3c8ff2
noncomputable def c5375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c5375tl c5375tr
noncomputable def c5375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5375t⟩
theorem c5375tl_closed : every (GhostNGram.checkLocal c5375M c5375S 1) c5375tl.values = true := by
  decide +kernel
theorem c5375tr_closed : every (GhostNGram.checkLocal c5375M c5375S 1) c5375tr.values = true := by
  decide +kernel
theorem c5375t_closed : every (GhostNGram.checkLocal c5375M c5375S 1) c5375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c5375tl c5375tr (by decide +kernel) c5375tl_closed c5375tr_closed
noncomputable def c5375 : VerifiedNonhalting4 := ⟨c5375M,
  GhostNGram.check_neverHalts c5375M c5375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5375t_closed)⟩
noncomputable def c5376M : Machine 4 := unpackMachine4 16833775497
noncomputable def c5376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337cfc03c70f100f303c00c0c30f0c0cfc
noncomputable def c5376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcff2ffc8c03f0c83f23337ccdc0cb3f2
noncomputable def c5376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c5376tl c5376tr
noncomputable def c5376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5376t⟩
theorem c5376tl_closed : every (GhostNGram.checkLocal c5376M c5376S 1) c5376tl.values = true := by
  decide +kernel
theorem c5376tr_closed : every (GhostNGram.checkLocal c5376M c5376S 1) c5376tr.values = true := by
  decide +kernel
theorem c5376t_closed : every (GhostNGram.checkLocal c5376M c5376S 1) c5376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c5376tl c5376tr (by decide +kernel) c5376tl_closed c5376tr_closed
noncomputable def c5376 : VerifiedNonhalting4 := ⟨c5376M,
  GhostNGram.check_neverHalts c5376M c5376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5376t_closed)⟩
noncomputable def c5377M : Machine 4 := unpackMachine4 16897775497
noncomputable def c5377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f13334cfc00c3c30c0f3cfc
noncomputable def c5377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff003300fff20fcb3f23fc8003
noncomputable def c5377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c5377tl c5377tr
noncomputable def c5377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5377t⟩
theorem c5377tl_closed : every (GhostNGram.checkLocal c5377M c5377S 1) c5377tl.values = true := by
  decide +kernel
theorem c5377tr_closed : every (GhostNGram.checkLocal c5377M c5377S 1) c5377tr.values = true := by
  decide +kernel
theorem c5377t_closed : every (GhostNGram.checkLocal c5377M c5377S 1) c5377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c5377tl c5377tr (by decide +kernel) c5377tl_closed c5377tr_closed
noncomputable def c5377 : VerifiedNonhalting4 := ⟨c5377M,
  GhostNGram.check_neverHalts c5377M c5377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5377t_closed)⟩
noncomputable def c5378M : Machine 4 := unpackMachine4 17025775497
noncomputable def c5378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7cfc03c703c00c3c3000f0cfc
noncomputable def c5378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffff2300f3f2f337c320fc8ff2
noncomputable def c5378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c5378tl c5378tr
noncomputable def c5378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5378t⟩
theorem c5378tl_closed : every (GhostNGram.checkLocal c5378M c5378S 1) c5378tl.values = true := by
  decide +kernel
theorem c5378tr_closed : every (GhostNGram.checkLocal c5378M c5378S 1) c5378tr.values = true := by
  decide +kernel
theorem c5378t_closed : every (GhostNGram.checkLocal c5378M c5378S 1) c5378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c5378tl c5378tr (by decide +kernel) c5378tl_closed c5378tr_closed
noncomputable def c5378 : VerifiedNonhalting4 := ⟨c5378M,
  GhostNGram.check_neverHalts c5378M c5378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5378t_closed)⟩
noncomputable def c5379M : Machine 4 := unpackMachine4 17089775497
noncomputable def c5379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300d03c70f10034cfc00c3c30c0f3cfc
noncomputable def c5379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffff2300f3f2f337c320fc8ff2
noncomputable def c5379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c5379tl c5379tr
noncomputable def c5379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5379t⟩
theorem c5379tl_closed : every (GhostNGram.checkLocal c5379M c5379S 1) c5379tl.values = true := by
  decide +kernel
theorem c5379tr_closed : every (GhostNGram.checkLocal c5379M c5379S 1) c5379tr.values = true := by
  decide +kernel
theorem c5379t_closed : every (GhostNGram.checkLocal c5379M c5379S 1) c5379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c5379tl c5379tr (by decide +kernel) c5379tl_closed c5379tr_closed
noncomputable def c5379 : VerifiedNonhalting4 := ⟨c5379M,
  GhostNGram.check_neverHalts c5379M c5379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5379t_closed)⟩
noncomputable def c5380M : Machine 4 := unpackMachine4 17217775497
noncomputable def c5380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f13334cfc00c3c30c0f3cfc
noncomputable def c5380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f300c03fc0fcff2f0c83f2cfcbff2
noncomputable def c5380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c5380tl c5380tr
noncomputable def c5380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5380t⟩
theorem c5380tl_closed : every (GhostNGram.checkLocal c5380M c5380S 1) c5380tl.values = true := by
  decide +kernel
theorem c5380tr_closed : every (GhostNGram.checkLocal c5380M c5380S 1) c5380tr.values = true := by
  decide +kernel
theorem c5380t_closed : every (GhostNGram.checkLocal c5380M c5380S 1) c5380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c5380tl c5380tr (by decide +kernel) c5380tl_closed c5380tr_closed
noncomputable def c5380 : VerifiedNonhalting4 := ⟨c5380M,
  GhostNGram.check_neverHalts c5380M c5380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5380t_closed)⟩
noncomputable def c5381M : Machine 4 := unpackMachine4 17345775497
noncomputable def c5381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffff230cf3f2f0c83f23fc8ccd03c70f133f0030f0c303cf3f3ccd
noncomputable def c5381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5381t⟩
theorem c5381t_closed : every (GhostNGram.checkLocal c5381M c5381S 1) c5381t.values = true := by
  decide +kernel
noncomputable def c5381 : VerifiedNonhalting4 := ⟨c5381M,
  GhostNGram.check_neverHalts c5381M c5381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5381t_closed)⟩
noncomputable def c5382M : Machine 4 := unpackMachine4 17473775497
noncomputable def c5382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffff230cf3f2f0c83f23fc8ccd03c70f133f0030f0c303cf3f3ccd
noncomputable def c5382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5382t⟩
theorem c5382t_closed : every (GhostNGram.checkLocal c5382M c5382S 1) c5382t.values = true := by
  decide +kernel
noncomputable def c5382 : VerifiedNonhalting4 := ⟨c5382M,
  GhostNGram.check_neverHalts c5382M c5382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5382t_closed)⟩
noncomputable def c5383M : Machine 4 := unpackMachine4 17537775497
noncomputable def c5383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f1c3c4cfc00c3c30c0f3cfc
noncomputable def c5383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc33f0ccff2f0c83f2cfcbff2
noncomputable def c5383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c5383tl c5383tr
noncomputable def c5383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5383t⟩
theorem c5383tl_closed : every (GhostNGram.checkLocal c5383M c5383S 1) c5383tl.values = true := by
  decide +kernel
theorem c5383tr_closed : every (GhostNGram.checkLocal c5383M c5383S 1) c5383tr.values = true := by
  decide +kernel
theorem c5383t_closed : every (GhostNGram.checkLocal c5383M c5383S 1) c5383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c5383tl c5383tr (by decide +kernel) c5383tl_closed c5383tr_closed
noncomputable def c5383 : VerifiedNonhalting4 := ⟨c5383M,
  GhostNGram.check_neverHalts c5383M c5383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5383t_closed)⟩
noncomputable def c5384M : Machine 4 := unpackMachine4 17665775497
noncomputable def c5384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f133f3cfc03c40fc00c3c30c0f30fc
noncomputable def c5384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fffc8c3330ff3f2f337c320fc8ff2
noncomputable def c5384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c5384tl c5384tr
noncomputable def c5384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5384t⟩
theorem c5384tl_closed : every (GhostNGram.checkLocal c5384M c5384S 1) c5384tl.values = true := by
  decide +kernel
theorem c5384tr_closed : every (GhostNGram.checkLocal c5384M c5384S 1) c5384tr.values = true := by
  decide +kernel
theorem c5384t_closed : every (GhostNGram.checkLocal c5384M c5384S 1) c5384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c5384tl c5384tr (by decide +kernel) c5384tl_closed c5384tr_closed
noncomputable def c5384 : VerifiedNonhalting4 := ⟨c5384M,
  GhostNGram.check_neverHalts c5384M c5384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5384t_closed)⟩
noncomputable def c5385M : Machine 4 := unpackMachine4 17729775497
noncomputable def c5385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdf3f00f1c3c703c00c3c3000f0cfc
noncomputable def c5385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3fcbff230cc3f23337ccdf0cb3f2
noncomputable def c5385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c5385tl c5385tr
noncomputable def c5385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5385t⟩
theorem c5385tl_closed : every (GhostNGram.checkLocal c5385M c5385S 1) c5385tl.values = true := by
  decide +kernel
theorem c5385tr_closed : every (GhostNGram.checkLocal c5385M c5385S 1) c5385tr.values = true := by
  decide +kernel
theorem c5385t_closed : every (GhostNGram.checkLocal c5385M c5385S 1) c5385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c5385tl c5385tr (by decide +kernel) c5385tl_closed c5385tr_closed
noncomputable def c5385 : VerifiedNonhalting4 := ⟨c5385M,
  GhostNGram.check_neverHalts c5385M c5385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5385t_closed)⟩
noncomputable def c5386M : Machine 4 := unpackMachine4 16769783497
noncomputable def c5386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc034ccdc0c40f1c3c4cfcf3f0c3c00c3c30f0f0031
noncomputable def c5386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f0ff3f23fcbff233cbcf2f0c80f2c3c83f2
noncomputable def c5386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c5386tl c5386tr
noncomputable def c5386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5386t⟩
theorem c5386tl_closed : every (GhostNGram.checkLocal c5386M c5386S 1) c5386tl.values = true := by
  decide +kernel
theorem c5386tr_closed : every (GhostNGram.checkLocal c5386M c5386S 1) c5386tr.values = true := by
  decide +kernel
theorem c5386t_closed : every (GhostNGram.checkLocal c5386M c5386S 1) c5386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c5386tl c5386tr (by decide +kernel) c5386tl_closed c5386tr_closed
noncomputable def c5386 : VerifiedNonhalting4 := ⟨c5386M,
  GhostNGram.check_neverHalts c5386M c5386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5386t_closed)⟩
noncomputable def c5387M : Machine 4 := unpackMachine4 16833783497
noncomputable def c5387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0340cd03c70f10034cfcf3f3c3000c0c3030f0031
noncomputable def c5387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00fc3fcfc8ff2ffc80f2c3cb0323337ccdf0c83f2
noncomputable def c5387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c5387tl c5387tr
noncomputable def c5387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5387t⟩
theorem c5387tl_closed : every (GhostNGram.checkLocal c5387M c5387S 1) c5387tl.values = true := by
  decide +kernel
theorem c5387tr_closed : every (GhostNGram.checkLocal c5387M c5387S 1) c5387tr.values = true := by
  decide +kernel
theorem c5387t_closed : every (GhostNGram.checkLocal c5387M c5387S 1) c5387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c5387tl c5387tr (by decide +kernel) c5387tl_closed c5387tr_closed
noncomputable def c5387 : VerifiedNonhalting4 := ⟨c5387M,
  GhostNGram.check_neverHalts c5387M c5387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5387t_closed)⟩
noncomputable def c5388M : Machine 4 := unpackMachine4 16897783497
noncomputable def c5388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3340f1c3c700d33f3cfc00c3c3030f0031
noncomputable def c5388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc003c00fc03cfc8ff203cb0f20fcbff2
noncomputable def c5388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c5388tl c5388tr
noncomputable def c5388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5388t⟩
theorem c5388tl_closed : every (GhostNGram.checkLocal c5388M c5388S 1) c5388tl.values = true := by
  decide +kernel
theorem c5388tr_closed : every (GhostNGram.checkLocal c5388M c5388S 1) c5388tr.values = true := by
  decide +kernel
theorem c5388t_closed : every (GhostNGram.checkLocal c5388M c5388S 1) c5388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c5388tl c5388tr (by decide +kernel) c5388tl_closed c5388tr_closed
noncomputable def c5388 : VerifiedNonhalting4 := ⟨c5388M,
  GhostNGram.check_neverHalts c5388M c5388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5388t_closed)⟩
noncomputable def c5389M : Machine 4 := unpackMachine4 17025783497
noncomputable def c5389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03403103c70f1f0f0cfc00c3c3030f3cfc
noncomputable def c5389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcff2ffcbc03c3c83f2f337c3203cb3f2
noncomputable def c5389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c5389tl c5389tr
noncomputable def c5389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5389t⟩
theorem c5389tl_closed : every (GhostNGram.checkLocal c5389M c5389S 1) c5389tl.values = true := by
  decide +kernel
theorem c5389tr_closed : every (GhostNGram.checkLocal c5389M c5389S 1) c5389tr.values = true := by
  decide +kernel
theorem c5389t_closed : every (GhostNGram.checkLocal c5389M c5389S 1) c5389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c5389tl c5389tr (by decide +kernel) c5389tl_closed c5389tr_closed
noncomputable def c5389 : VerifiedNonhalting4 := ⟨c5389M,
  GhostNGram.check_neverHalts c5389M c5389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5389t_closed)⟩
noncomputable def c5390M : Machine 4 := unpackMachine4 17089783497
noncomputable def c5390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0df0370f1c0c40f1c034cfcf3f0c3c00c3c30f0f0031
noncomputable def c5390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00fc3fcfc8ff2ffc8cf2f3c80f2f337c32c3c83f2
noncomputable def c5390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c5390tl c5390tr
noncomputable def c5390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5390t⟩
theorem c5390tl_closed : every (GhostNGram.checkLocal c5390M c5390S 1) c5390tl.values = true := by
  decide +kernel
theorem c5390tr_closed : every (GhostNGram.checkLocal c5390M c5390S 1) c5390tr.values = true := by
  decide +kernel
theorem c5390t_closed : every (GhostNGram.checkLocal c5390M c5390S 1) c5390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c5390tl c5390tr (by decide +kernel) c5390tl_closed c5390tr_closed
noncomputable def c5390 : VerifiedNonhalting4 := ⟨c5390M,
  GhostNGram.check_neverHalts c5390M c5390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5390t_closed)⟩
noncomputable def c5391M : Machine 4 := unpackMachine4 17217783497
noncomputable def c5391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f1c3c700d33f3cfc00c3c3030f0031
noncomputable def c5391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffff2f00cc3f0fcb3f2f0c80f2c3c8ff2
noncomputable def c5391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c5391tl c5391tr
noncomputable def c5391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5391t⟩
theorem c5391tl_closed : every (GhostNGram.checkLocal c5391M c5391S 1) c5391tl.values = true := by
  decide +kernel
theorem c5391tr_closed : every (GhostNGram.checkLocal c5391M c5391S 1) c5391tr.values = true := by
  decide +kernel
theorem c5391t_closed : every (GhostNGram.checkLocal c5391M c5391S 1) c5391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c5391tl c5391tr (by decide +kernel) c5391tl_closed c5391tr_closed
noncomputable def c5391 : VerifiedNonhalting4 := ⟨c5391M,
  GhostNGram.check_neverHalts c5391M c5391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5391t_closed)⟩
noncomputable def c5392M : Machine 4 := unpackMachine4 17345783497
noncomputable def c5392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f1c3c700d33f3cfc00c3c3030f0031
noncomputable def c5392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3fcbff2f0cc3f2f0c80f2c3cb3f2
noncomputable def c5392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c5392tl c5392tr
noncomputable def c5392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5392t⟩
theorem c5392tl_closed : every (GhostNGram.checkLocal c5392M c5392S 1) c5392tl.values = true := by
  decide +kernel
theorem c5392tr_closed : every (GhostNGram.checkLocal c5392M c5392S 1) c5392tr.values = true := by
  decide +kernel
theorem c5392t_closed : every (GhostNGram.checkLocal c5392M c5392S 1) c5392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c5392tl c5392tr (by decide +kernel) c5392tl_closed c5392tr_closed
noncomputable def c5392 : VerifiedNonhalting4 := ⟨c5392M,
  GhostNGram.check_neverHalts c5392M c5392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5392t_closed)⟩
noncomputable def c5393M : Machine 4 := unpackMachine4 17473783497
noncomputable def c5393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f1c3c700d33f3cfc00c3c3030f0031
noncomputable def c5393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3fcbff2f0cc3f2f0c80f2c3cb3f2
noncomputable def c5393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c5393tl c5393tr
noncomputable def c5393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5393t⟩
theorem c5393tl_closed : every (GhostNGram.checkLocal c5393M c5393S 1) c5393tl.values = true := by
  decide +kernel
theorem c5393tr_closed : every (GhostNGram.checkLocal c5393M c5393S 1) c5393tr.values = true := by
  decide +kernel
theorem c5393t_closed : every (GhostNGram.checkLocal c5393M c5393S 1) c5393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c5393tl c5393tr (by decide +kernel) c5393tl_closed c5393tr_closed
noncomputable def c5393 : VerifiedNonhalting4 := ⟨c5393M,
  GhostNGram.check_neverHalts c5393M c5393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5393t_closed)⟩
noncomputable def c5394M : Machine 4 := unpackMachine4 17537783497
noncomputable def c5394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f1c3c700d33f3cfc00c3c3030f0031
noncomputable def c5394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3fcbff2f0cc3f2f0c80f2c3cb3f2
noncomputable def c5394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c5394tl c5394tr
noncomputable def c5394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5394t⟩
theorem c5394tl_closed : every (GhostNGram.checkLocal c5394M c5394S 1) c5394tl.values = true := by
  decide +kernel
theorem c5394tr_closed : every (GhostNGram.checkLocal c5394M c5394S 1) c5394tr.values = true := by
  decide +kernel
theorem c5394t_closed : every (GhostNGram.checkLocal c5394M c5394S 1) c5394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c5394tl c5394tr (by decide +kernel) c5394tl_closed c5394tr_closed
noncomputable def c5394 : VerifiedNonhalting4 := ⟨c5394M,
  GhostNGram.check_neverHalts c5394M c5394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5394t_closed)⟩
noncomputable def c5395M : Machine 4 := unpackMachine4 17665783497
noncomputable def c5395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f1c3c700d33f3cfc00c3c3030f0031
noncomputable def c5395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3fcbff2f0cc3f2f0c80f2c3cb3f2
noncomputable def c5395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c5395tl c5395tr
noncomputable def c5395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5395t⟩
theorem c5395tl_closed : every (GhostNGram.checkLocal c5395M c5395S 1) c5395tl.values = true := by
  decide +kernel
theorem c5395tr_closed : every (GhostNGram.checkLocal c5395M c5395S 1) c5395tr.values = true := by
  decide +kernel
theorem c5395t_closed : every (GhostNGram.checkLocal c5395M c5395S 1) c5395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c5395tl c5395tr (by decide +kernel) c5395tl_closed c5395tr_closed
noncomputable def c5395 : VerifiedNonhalting4 := ⟨c5395M,
  GhostNGram.check_neverHalts c5395M c5395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5395t_closed)⟩
noncomputable def c5396M : Machine 4 := unpackMachine4 17729783497
noncomputable def c5396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f1c3c700d33f3cfc00c3c3030f0031
noncomputable def c5396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3fcbff2f0cc3f2f0c80f2c3cb3f2
noncomputable def c5396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c5396tl c5396tr
noncomputable def c5396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5396t⟩
theorem c5396tl_closed : every (GhostNGram.checkLocal c5396M c5396S 1) c5396tl.values = true := by
  decide +kernel
theorem c5396tr_closed : every (GhostNGram.checkLocal c5396M c5396S 1) c5396tr.values = true := by
  decide +kernel
theorem c5396t_closed : every (GhostNGram.checkLocal c5396M c5396S 1) c5396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c5396tl c5396tr (by decide +kernel) c5396tl_closed c5396tr_closed
noncomputable def c5396 : VerifiedNonhalting4 := ⟨c5396M,
  GhostNGram.check_neverHalts c5396M c5396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5396t_closed)⟩
noncomputable def c5397M : Machine 4 := unpackMachine4 16644991497
noncomputable def c5397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3fffcb00ecfcbc320fc8ff233340f1c3c4cfc00c3c30f3f3ccd
noncomputable def c5397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5397t⟩
theorem c5397t_closed : every (GhostNGram.checkLocal c5397M c5397S 1) c5397t.values = true := by
  decide +kernel
noncomputable def c5397 : VerifiedNonhalting4 := ⟨c5397M,
  GhostNGram.check_neverHalts c5397M c5397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5397t_closed)⟩
noncomputable def c5398M : Machine 4 := unpackMachine4 16651391497
noncomputable def c5398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370f103370cd33f3cfc00c0c30f0c00f1
noncomputable def c5398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fffc800ec03b3f200cbc320fc8ff2
noncomputable def c5398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c5398tl c5398tr
noncomputable def c5398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5398t⟩
theorem c5398tl_closed : every (GhostNGram.checkLocal c5398M c5398S 1) c5398tl.values = true := by
  decide +kernel
theorem c5398tr_closed : every (GhostNGram.checkLocal c5398M c5398S 1) c5398tr.values = true := by
  decide +kernel
theorem c5398t_closed : every (GhostNGram.checkLocal c5398M c5398S 1) c5398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c5398tl c5398tr (by decide +kernel) c5398tl_closed c5398tr_closed
noncomputable def c5398 : VerifiedNonhalting4 := ⟨c5398M,
  GhostNGram.check_neverHalts c5398M c5398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5398t_closed)⟩
noncomputable def c5399M : Machine 4 := unpackMachine4 16660991497
noncomputable def c5399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300ef0fc3f2f337c3200380f10337c3000c0c3033f0ccd
noncomputable def c5399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5399t⟩
theorem c5399t_closed : every (GhostNGram.checkLocal c5399M c5399S 1) c5399t.values = true := by
  decide +kernel
noncomputable def c5399 : VerifiedNonhalting4 := ⟨c5399M,
  GhostNGram.check_neverHalts c5399M c5399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5399t_closed)⟩
noncomputable def c5400M : Machine 4 := unpackMachine4 16667391497
noncomputable def c5400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300ef0fcc32f0c83f203c4ccd00c3c3033f3ccd
noncomputable def c5400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5400t⟩
theorem c5400t_closed : every (GhostNGram.checkLocal c5400M c5400S 1) c5400t.values = true := by
  decide +kernel
noncomputable def c5400 : VerifiedNonhalting4 := ⟨c5400M,
  GhostNGram.check_neverHalts c5400M c5400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5400t_closed)⟩
noncomputable def c5401M : Machine 4 := unpackMachine4 16676991497
noncomputable def c5401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f10334cfc00c0c30f0c3cfc
noncomputable def c5401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fffc803ec0fb3f2f337c320fc8ff2
noncomputable def c5401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c5401tl c5401tr
noncomputable def c5401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5401t⟩
theorem c5401tl_closed : every (GhostNGram.checkLocal c5401M c5401S 1) c5401tl.values = true := by
  decide +kernel
theorem c5401tr_closed : every (GhostNGram.checkLocal c5401M c5401S 1) c5401tr.values = true := by
  decide +kernel
theorem c5401t_closed : every (GhostNGram.checkLocal c5401M c5401S 1) c5401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c5401tl c5401tr (by decide +kernel) c5401tl_closed c5401tr_closed
noncomputable def c5401 : VerifiedNonhalting4 := ⟨c5401M,
  GhostNGram.check_neverHalts c5401M c5401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5401t_closed)⟩
noncomputable def c5402M : Machine 4 := unpackMachine4 16680191497
noncomputable def c5402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc334ccdc3c4c0d0337cfc30c7c3000c0c3033f00f1
noncomputable def c5402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fef0fc03ec0f80fecfc8ff2c0cbc320fcbff2
noncomputable def c5402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c5402tl c5402tr
noncomputable def c5402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5402t⟩
theorem c5402tl_closed : every (GhostNGram.checkLocal c5402M c5402S 1) c5402tl.values = true := by
  decide +kernel
theorem c5402tr_closed : every (GhostNGram.checkLocal c5402M c5402S 1) c5402tr.values = true := by
  decide +kernel
theorem c5402t_closed : every (GhostNGram.checkLocal c5402M c5402S 1) c5402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c5402tl c5402tr (by decide +kernel) c5402tl_closed c5402tr_closed
noncomputable def c5402 : VerifiedNonhalting4 := ⟨c5402M,
  GhostNGram.check_neverHalts c5402M c5402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5402t_closed)⟩
noncomputable def c5403M : Machine 4 := unpackMachine4 16683391497
noncomputable def c5403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffff2c0fb3f2f0c83f23fcbccdc3c4ccdf3f0030f0c0cfc03c4c32
noncomputable def c5403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5403t⟩
theorem c5403t_closed : every (GhostNGram.checkLocal c5403M c5403S 1) c5403t.values = true := by
  decide +kernel
noncomputable def c5403 : VerifiedNonhalting4 := ⟨c5403M,
  GhostNGram.check_neverHalts c5403M c5403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5403t_closed)⟩
noncomputable def c5404M : Machine 4 := unpackMachine4 16692991497
noncomputable def c5404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccd0fc4ccdfff3cfc3ff00f1ffc03f03fc0cf000c3c30f3c0cfc
noncomputable def c5404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcffcffbcfe0ffbffe03fb03ef0fbc323f37fcd0fcb0fe
noncomputable def c5404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c5404tl c5404tr
noncomputable def c5404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5404t⟩
theorem c5404tl_closed : every (GhostNGram.checkLocal c5404M c5404S 1) c5404tl.values = true := by
  decide +kernel
theorem c5404tr_closed : every (GhostNGram.checkLocal c5404M c5404S 1) c5404tr.values = true := by
  decide +kernel
theorem c5404t_closed : every (GhostNGram.checkLocal c5404M c5404S 1) c5404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c5404tl c5404tr (by decide +kernel) c5404tl_closed c5404tr_closed
noncomputable def c5404 : VerifiedNonhalting4 := ⟨c5404M,
  GhostNGram.check_neverHalts c5404M c5404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5404t_closed)⟩
noncomputable def c5405M : Machine 4 := unpackMachine4 16696191497
noncomputable def c5405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf34fcd3334ff1ffc7ccdf3c40f133c4cfc00c3c303ff03f1
noncomputable def c5405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffffffb3fe3ffbc3ff3f80fec3fb03ef0c83f2f0f83fe
noncomputable def c5405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c5405tl c5405tr
noncomputable def c5405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c5405t⟩
theorem c5405tl_closed : every (GhostNGram.checkLocal c5405M c5405S 1) c5405tl.values = true := by
  decide +kernel
theorem c5405tr_closed : every (GhostNGram.checkLocal c5405M c5405S 1) c5405tr.values = true := by
  decide +kernel
theorem c5405t_closed : every (GhostNGram.checkLocal c5405M c5405S 1) c5405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c5405tl c5405tr (by decide +kernel) c5405tl_closed c5405tr_closed
noncomputable def c5405 : VerifiedNonhalting4 := ⟨c5405M,
  GhostNGram.check_neverHalts c5405M c5405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5405t_closed)⟩
noncomputable def c5406M : Machine 4 := unpackMachine4 16641799497
noncomputable def c5406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffff2c0ff3f2f0c83f23fcbccdc3c4ccdf3f0030f0c0cfc03c4c32
noncomputable def c5406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5406t⟩
theorem c5406t_closed : every (GhostNGram.checkLocal c5406M c5406S 1) c5406t.values = true := by
  decide +kernel
noncomputable def c5406 : VerifiedNonhalting4 := ⟨c5406M,
  GhostNGram.check_neverHalts c5406M c5406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5406t_closed)⟩
noncomputable def c5407M : Machine 4 := unpackMachine4 16769815497
noncomputable def c5407tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3303f0c3fc3000cc3f030000c030303c0c03c30
noncomputable def c5407tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3c0ccf0f33cfccf3fc3cfc3c3fcf0fc0f0033c
noncomputable def c5407tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258864) c5407tlll c5407tllr
noncomputable def c5407tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1f00c7cc31f0cc43cfcffcf030fcfc3f3fcfc
noncomputable def c5407tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c37cc0d30c37c00d033c7ccf130034cc0d
noncomputable def c5407tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246001) c5407tlrl c5407tlrr
noncomputable def c5407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65340) c5407tll c5407tlr
noncomputable def c5407trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3cd0f334fccdff337f0cdf033430cd3c337cccd
noncomputable def c5407trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc8fcf2ff3c8f0f2fc0cbfc32fcccbf0f2
noncomputable def c5407trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c5407trll c5407trlr
noncomputable def c5407trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcc33c30ff0c30f30ff303fcfcbf003ff00c30c3
noncomputable def c5407trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccfffc3f3ccfff03f3cf0ff3c33c0fcfc3f
noncomputable def c5407trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261315) c5407trrl c5407trrr
noncomputable def c5407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c5407trl c5407trr
noncomputable def c5407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c5407tl c5407tr
noncomputable def c5407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0xfcf0c0), c5407t⟩
theorem c5407tlll_closed : every (GhostNGram.checkLocal c5407M c5407S 2) c5407tlll.values = true := by
  decide +kernel
theorem c5407tllr_closed : every (GhostNGram.checkLocal c5407M c5407S 2) c5407tllr.values = true := by
  decide +kernel
theorem c5407tll_closed : every (GhostNGram.checkLocal c5407M c5407S 2) c5407tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258864) c5407tlll c5407tllr (by decide +kernel) c5407tlll_closed c5407tllr_closed
theorem c5407tlrl_closed : every (GhostNGram.checkLocal c5407M c5407S 2) c5407tlrl.values = true := by
  decide +kernel
theorem c5407tlrr_closed : every (GhostNGram.checkLocal c5407M c5407S 2) c5407tlrr.values = true := by
  decide +kernel
theorem c5407tlr_closed : every (GhostNGram.checkLocal c5407M c5407S 2) c5407tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246001) c5407tlrl c5407tlrr (by decide +kernel) c5407tlrl_closed c5407tlrr_closed
theorem c5407tl_closed : every (GhostNGram.checkLocal c5407M c5407S 2) c5407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65340) c5407tll c5407tlr (by decide +kernel) c5407tll_closed c5407tlr_closed
theorem c5407trll_closed : every (GhostNGram.checkLocal c5407M c5407S 2) c5407trll.values = true := by
  decide +kernel
theorem c5407trlr_closed : every (GhostNGram.checkLocal c5407M c5407S 2) c5407trlr.values = true := by
  decide +kernel
theorem c5407trl_closed : every (GhostNGram.checkLocal c5407M c5407S 2) c5407trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c5407trll c5407trlr (by decide +kernel) c5407trll_closed c5407trlr_closed
theorem c5407trrl_closed : every (GhostNGram.checkLocal c5407M c5407S 2) c5407trrl.values = true := by
  decide +kernel
theorem c5407trrr_closed : every (GhostNGram.checkLocal c5407M c5407S 2) c5407trrr.values = true := by
  decide +kernel
theorem c5407trr_closed : every (GhostNGram.checkLocal c5407M c5407S 2) c5407trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261315) c5407trrl c5407trrr (by decide +kernel) c5407trrl_closed c5407trrr_closed
theorem c5407tr_closed : every (GhostNGram.checkLocal c5407M c5407S 2) c5407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c5407trl c5407trr (by decide +kernel) c5407trl_closed c5407trr_closed
theorem c5407t_closed : every (GhostNGram.checkLocal c5407M c5407S 2) c5407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c5407tl c5407tr (by decide +kernel) c5407tl_closed c5407tr_closed
noncomputable def c5407 : VerifiedNonhalting4 := ⟨c5407M,
  GhostNGram.check_neverHalts c5407M c5407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5407t_closed)⟩
noncomputable def c5408M : Machine 4 := unpackMachine4 16897815497
noncomputable def c5408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f13334cfcf3f00f1ccf0f3c00c3c300cf3f3c
noncomputable def c5408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccc3f30f03fcfc8ff230cbc320fcbff2
noncomputable def c5408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c5408tl c5408tr
noncomputable def c5408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5408t⟩
theorem c5408tl_closed : every (GhostNGram.checkLocal c5408M c5408S 1) c5408tl.values = true := by
  decide +kernel
theorem c5408tr_closed : every (GhostNGram.checkLocal c5408M c5408S 1) c5408tr.values = true := by
  decide +kernel
theorem c5408t_closed : every (GhostNGram.checkLocal c5408M c5408S 1) c5408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c5408tl c5408tr (by decide +kernel) c5408tl_closed c5408tr_closed
noncomputable def c5408 : VerifiedNonhalting4 := ⟨c5408M,
  GhostNGram.check_neverHalts c5408M c5408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5408t_closed)⟩
noncomputable def c5409M : Machine 4 := unpackMachine4 17025815497
noncomputable def c5409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30fc3f0fcbccdf0c8cc303c7f3c33f033c00c3c303cf0ccd
noncomputable def c5409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5409t⟩
theorem c5409t_closed : every (GhostNGram.checkLocal c5409M c5409S 1) c5409t.values = true := by
  decide +kernel
noncomputable def c5409 : VerifiedNonhalting4 := ⟨c5409M,
  GhostNGram.check_neverHalts c5409M c5409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5409t_closed)⟩
noncomputable def c5410M : Machine 4 := unpackMachine4 17089815497
noncomputable def c5410tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf99316f00778076da401df2cdb6900038e4c5bc000e000de50003c98379400000000601e938000180000129306000004a4ca9c
noncomputable def c5410tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3bd23966d14ef48003b1d000e39498b4003e65262d7a632ccb32000000032817a62394b321e98ca52cc87a63994b3200004983281
noncomputable def c5410tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2102521179336) c5410tll c5410tlr
noncomputable def c5410trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3bd3994a2c800030653823bd2394a2c8ef4ca528b201df2cc99b4ef480003823bd39966d140004a5265501de01c99b40000065382
noncomputable def c5410trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3bf7996656cefd800395b3bf6396656cefdca5995b002b294a4cc00ae65293301df293123c0758072933002a394a4cc075cb32933
noncomputable def c5410tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32078038159) c5410trl c5410trr
noncomputable def c5410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1027783105349) c5410tl c5410tr
noncomputable def c5410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xccb3296472ccb32cca5294872900729499260c0018000), (unpackWindows 4 3 5 0x1de77a40038000), c5410t⟩
theorem c5410tll_closed : every (GhostNGram.checkLocal c5410M c5410S 2) c5410tll.values = true := by
  decide +kernel
theorem c5410tlr_closed : every (GhostNGram.checkLocal c5410M c5410S 2) c5410tlr.values = true := by
  decide +kernel
theorem c5410tl_closed : every (GhostNGram.checkLocal c5410M c5410S 2) c5410tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2102521179336) c5410tll c5410tlr (by decide +kernel) c5410tll_closed c5410tlr_closed
theorem c5410trl_closed : every (GhostNGram.checkLocal c5410M c5410S 2) c5410trl.values = true := by
  decide +kernel
theorem c5410trr_closed : every (GhostNGram.checkLocal c5410M c5410S 2) c5410trr.values = true := by
  decide +kernel
theorem c5410tr_closed : every (GhostNGram.checkLocal c5410M c5410S 2) c5410tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32078038159) c5410trl c5410trr (by decide +kernel) c5410trl_closed c5410trr_closed
theorem c5410t_closed : every (GhostNGram.checkLocal c5410M c5410S 2) c5410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1027783105349) c5410tl c5410tr (by decide +kernel) c5410tl_closed c5410tr_closed
noncomputable def c5410 : VerifiedNonhalting4 := ⟨c5410M,
  GhostNGram.check_neverHalts c5410M c5410S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5410t_closed)⟩
noncomputable def c5411M : Machine 4 := unpackMachine4 17217815497
noncomputable def c5411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccdf0c8cfc03c4ccd0cf0f3c00c3c30f0f3f3c
noncomputable def c5411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f330fcc3f3c83f2f00cc3f
noncomputable def c5411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c5411tl c5411tr
noncomputable def c5411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5411t⟩
theorem c5411tl_closed : every (GhostNGram.checkLocal c5411M c5411S 1) c5411tl.values = true := by
  decide +kernel
theorem c5411tr_closed : every (GhostNGram.checkLocal c5411M c5411S 1) c5411tr.values = true := by
  decide +kernel
theorem c5411t_closed : every (GhostNGram.checkLocal c5411M c5411S 1) c5411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c5411tl c5411tr (by decide +kernel) c5411tl_closed c5411tr_closed
noncomputable def c5411 : VerifiedNonhalting4 := ⟨c5411M,
  GhostNGram.check_neverHalts c5411M c5411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5411t_closed)⟩
noncomputable def c5412M : Machine 4 := unpackMachine4 17345815497
noncomputable def c5412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fccf3f3cc3f2f337c32f0cc0f1fcf0cfc0cf0030f0c3c3c3cf0ccd
noncomputable def c5412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5412t⟩
theorem c5412t_closed : every (GhostNGram.checkLocal c5412M c5412S 1) c5412t.values = true := by
  decide +kernel
noncomputable def c5412 : VerifiedNonhalting4 := ⟨c5412M,
  GhostNGram.check_neverHalts c5412M c5412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5412t_closed)⟩
noncomputable def c5413M : Machine 4 := unpackMachine4 17537815497
noncomputable def c5413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfc3f0fcbccdf0c8cf303c7f3c33f033c00c3c303cf0ccd
noncomputable def c5413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c5413t⟩
theorem c5413t_closed : every (GhostNGram.checkLocal c5413M c5413S 1) c5413t.values = true := by
  decide +kernel
noncomputable def c5413 : VerifiedNonhalting4 := ⟨c5413M,
  GhostNGram.check_neverHalts c5413M c5413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5413t_closed)⟩
noncomputable def c5414M : Machine 4 := unpackMachine4 16769823497
noncomputable def c5414tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xca0400049522813b6a3959af0edad9526bcab6b6549af2ada8e566bc3b6b2549af0003d952694ab6a000daf0003800369400000000601a938000180000f2549a52adac9526bc
noncomputable def c5414tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ad80e567a9000f25494d6ad859527a9ab612549ea4ed859527a93b603959ea40768072b256d5a01cac940002a4a91d3b52000e476ad4800391d00012b2a474ed849527a9
noncomputable def c5414tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 93659777) c5414tll c5414tlr
noncomputable def c5414trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b520000e0aad4800038201db2b2a554076aa4a9556d5aa92a555b56caca955ab6a39594d40038e565353b6a39594d4edad952535ab6b25494d4003d952535ab6b65494d6ad800037c9
noncomputable def c5414trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b56caca84b6d5a01ca16db56aa4a84b6d5a000123c076aa4a84b01db2b2a12c076cacfac26d5b2b3eb08076aa4fac20000a914e09b56806fac26d5aa93eb08076800048f
noncomputable def c5414tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c5414trl c5414trr
noncomputable def c5414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1020802704693) c5414tl c5414tr
noncomputable def c5414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1cad654a4a900729594a9280018000), (unpackWindows 8 3 5 0xab6a76d5b5680edab5276a40038000), c5414t⟩
theorem c5414tll_closed : every (GhostNGram.checkLocal c5414M c5414S 2) c5414tll.values = true := by
  decide +kernel
theorem c5414tlr_closed : every (GhostNGram.checkLocal c5414M c5414S 2) c5414tlr.values = true := by
  decide +kernel
theorem c5414tl_closed : every (GhostNGram.checkLocal c5414M c5414S 2) c5414tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 93659777) c5414tll c5414tlr (by decide +kernel) c5414tll_closed c5414tlr_closed
theorem c5414trl_closed : every (GhostNGram.checkLocal c5414M c5414S 2) c5414trl.values = true := by
  decide +kernel
theorem c5414trr_closed : every (GhostNGram.checkLocal c5414M c5414S 2) c5414trr.values = true := by
  decide +kernel
theorem c5414tr_closed : every (GhostNGram.checkLocal c5414M c5414S 2) c5414tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c5414trl c5414trr (by decide +kernel) c5414trl_closed c5414trr_closed
theorem c5414t_closed : every (GhostNGram.checkLocal c5414M c5414S 2) c5414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1020802704693) c5414tl c5414tr (by decide +kernel) c5414tl_closed c5414tr_closed
noncomputable def c5414 : VerifiedNonhalting4 := ⟨c5414M,
  GhostNGram.check_neverHalts c5414M c5414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5414t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
